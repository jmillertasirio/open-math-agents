import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 101, 104, 115, 123

We need only positions 0 through 194. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 195-position result, search, byte format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from @elisemory's parent proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The byte decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APred115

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 195 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 195 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 195 c → Valid 195 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 195)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 195 ≤ 218 := by decide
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
    have hvm : ValidM 195 c g j
        (Nat.land (unpack height code s).red (tiles g (low 195)),
         Nat.land (unpack height code s).blue (tiles g (low 195))) :=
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
private theorem block0 : Impossible (0x80801a1800200000000000000000000, 0x8222a242200000000000000000000000) :=
  checkBlock 7 6 12 0x4a89008b7300005b8500007300000000890086008c4f4200008973410000814d7b0000008500004f4d7b000047008b73490000008a7300008d00009483410000000039428b4f00008a00004881000000364700008e48731e00000034009a3a0000009a89000034864100003a000000859a0000750000417b86344fa0000000472c00002c4f0000004f3300009e2094008b00000075779d00004f007b490000005500474881000047000000473a8d00004855738c53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x80801a1800000000000000000000000, 0x8222a242200200000000000000000000) :=
  checkBlock 8 8 15 0x9400000040894d000040009a0000404d770000003741005d00007b000041754f0000004d9f0077000077000077754f2b0000008b3a0000770000008c85008b7b000000000094008628857b3f00008500770000330086008d8b754f39000000375d00000083960086000083008694340000833a475300005b00005b85007b000000770026009e00000035004b00003700351a349400007700370000008b8600262e8c42000083000000738d370000004900007b739a00007300007b49000073008d9a0000470055383700000085004b000075008d004b9a2000004738428c00002e00007300499a00008d0055000049007320373c3a5300003a004d000000003a94004d8977005500000000373b000037813a00000047004383000037000020000047383a8c425300004700535b5d480000000000943b408900008a0089770000003b00008549405b000073000000003b404f495100003a0000008a3c4f000073008300003748005d0000008337000000813700008a8d73000000733700007b4f493a3900005d000049000083000000398d49733a47534a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x8080129800400000000000000000000, 0x8222a2c2200000000000000000000000) :=
  checkBlock 7 8 12 0x730000007300004736003b200000008d73003b3e9a0000008d73000047000000818355380000005581000047733e000000738d000000738d00479036003b373a0000430000432f00003c4f00007700007700008b0000435d7b008a3b00007b49860000810000008b7b008a73000048008e8c00000043293b0000005d4300007300963a833900000000518a00008300518d73474a00002900008d008a00005500008d4f488100003a000000004d3c4f8b49000000002639004900008d4736000000008a8b00005d00008c8a3a39000000838d474a7352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x8080121900400000000000000000000, 0x8222a2ca200000000000000000000000) :=
  checkBlock 7 7 12 0x470000003f55004d3b000000003a41473600003900008900008c915500360000007b89774f00009400003c00008396000039004f00008d3b9a00008100003b7700003b008173373a000000008677360000008c000077862800430000008d373a3b00005500860000550081003a8c00003700002d89774f42480000003b007300860000833900470000475b430000005b864f000081000083009173004f000000778300008d00008d002f0077837339000091473a4a000048000086000000944d3600008600000085397b4f42000083008d005581000000833a000000003a394a8d00557352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x8080121800c00000000000000000000, 0x8222a2ca300000000000000000000000) :=
  checkBlock 6 6 11 0x7300004300004b73373a000000373a4100003a4f000041000000834b3a004f2b0000004a0049000073000000854a83373a00000000008d733a4a9f00770000004100007b493a4f3900004a86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x8080121800600000000000000000000, 0x8222a2ca300800000000000000000000) :=
  checkBlock 7 7 12 0x290000003a4100000094410000003841a0360000860000008d867500004d000093757700004d00008b0000858c397b4f420000009a0000338c470000009400009e5583000000909e00009400558c47480000004d94008d00008c7b4f8100003a00003c0000750081003c42004d4f00004d0048004a000041000075394f7b490000470000470000478d3600008b00008b48000029004700008c00838d3a4a7300000000944f00474800735b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x8080121800402000000000000000000, 0x8222a2ca300a00000000000000000000) :=
  checkBlock 7 7 11 0x393700490000470000008d00007b433900008d47732c000000004794370043000000370000949686284800003c0000753b0000009100003b499d00007796864f000043003b00003b4f000077000000008b2d4f810000770037008d730000730000944f000000737b8e8c00007700007e002d81007383390000370000968d00490000480000375100008c0000008e300051838d73473a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x8080121800400000000000000000000, 0x8222a2ca300a02000000000000000000) :=
  checkBlock 8 9 14 0x8c754700004700004d000094003a474100000049288e360000003f550000003f554d3b0000003900559e003600000093940055008685000000330086008d3900009e557500008b00000093864d0000008c9400009600009394910000868b7577000000008b3b008c75000086008b0000009100949e008c85000085008b753900008c00008c9a008e00000091850089a200008900004d0089333f0075557b4f0000003e9600001a94000000962e003600002e4f00008300008d3b00003b4f00004f00008d3b00490000008d0055830000473600008d3b732000008100008300007b8c73003b3e9a000000559a007b000083008d7300000073470000008183553800000000558396000083007300478c3e00008d00008d7300007d00734736000083000096000000961a9400738d3b00005500774f373a00004300003e0000867736000000940000000083942b2837000000830000002d838d373a3b000000947500009400818c0000490000008d260000499439000049862800000000759e915500008b00000028864d0000009600000026289486757700000094390000370091004d5500000075390000009e8e003a558c7b4f4248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x8080121800000000000000000000000, 0x8222a2c2200400000000000000000000) :=
  checkBlock 8 8 14 0x33324073000000004f6f524900000000893a00427700000000403a810000640000643542555d00003b00007d00770000008e890000797773510000400000003d3200405152000081850000003a0000000051473a520054730000546f0000003b64005400000040750000954100474f5b490000004f0000004b003f89730049520000003a00773900004986547b0000008900793b0000008600403b7b0000008942000000470086363b77000045004f00490000004b83007773525d4a00003b00000081000064003c8b00546f49000081000000004f8b864900007900004f0000416f4954000000006f00003f8b0083380000003d3f00003f4f894200004881557b000000498a0000003b4a860000004a3b0000000094332d42890000004000640000794a3b000000003b489d0000000094337b894277000000008900004a000033899400794f7b0000007b4f77525d4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x8080129020000000000000000000000, 0x8222a242a00000000000000000000000) :=
  checkBlock 7 9 11 0x55004f0000004351440000006f0000890052730000004936574490000000004f493c8800008600004800428900009500003d89555d0000005d8d00005d55009000004400000043557b00003b007b0000867700007b555d484a000000004445004a73000000494f004a6f00003a0000004400420000490000833b3a8c00003a00003a42890000488677000086735d4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x8080129000002000000000000000000, 0x8222a242a20000000000000000000000) :=
  checkBlock 8 6 13 0x6f00003f004b7b00004f008100004f0000830077390000004173867b4800006f000000480089006f8300004800000081436f357b550000003f4000008685007b00000073400085515b00004f0051008600004b5500007300860000008335470000003b4b550000868500008c0000430000008ca2a800008544390000004b37557b380000550047000047770000003547730000818500008500004f9b00004300773800002900830000000096293b000029449d008586000000968c0000293a004f557b485300000000903b5500008600003b000081008600002d55382f53000000000026403b5547000055000000003b8600553853000000000044400055293b000000004486005548534f7b000000470000003b9d864f000000003800487b00968600475377000086000083000048864b000086008d000083004d00860000008d8339385373000081000086890047007b0000430047535b5d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x8080129000000000000000000000000, 0x8222a242a20002000000000000000000) :=
  checkBlock 8 9 14 0x42000000002635425500009300003b424d00000077004731000047000039000073479d3600003900000000735d867700007347000083000089005d734b0000440073000086000073479a00007300004720000090004900009073443736000085007300004400387b003f0000000093377b00330000994d0000009d7b00385d773b3a53000044006f00000000894445004973000049880000440000498800000088865d4d00000086440000574700003900000038398100005500000000388d83000000838d3c574b00008800007700385747000047007d0000478800008d000000387b550000553f814831000000004157830000008b578500007300005783000038865d000020003849000000867748000000483a0000003a838d000077000057837d473600008c0000008c00444886000049770000850000858d000000003f26004448868b4f5352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x8080121420000000000000000000000, 0x8222a24aa00000000000000000000000) :=
  checkBlock 8 7 13 0x5b9b00454800009b00484f000041000000484c3b6f000000007d474c0000570000007757000000795736000057474c4400004c0000004c7741004f4900009b00008100007995440000520000815439000051005200007900000091004f9b814c4790000047004c00004f49888a000000004f483200008100838d000081008a0000004c00483b00004f0000004c1d3b490000004c4300490051448d0000005400004948880000004f4900004f888a32000051005400004900004952480000008d48880057869b0000004f8d0000004c4493000054004c3b0000008d006f4c00005b4f4900004c00004f49880000430000445257418500004f009b00004f00000049854c3000008c00410000000085293b4f48000088008a00005200455400000000002b484988000088000045548a4f00004f0000524400004f009b0041489432000049005200004f008854000045005200003a00885400003b0000493a00004900003a3e00009d000088853b9b00000037000052339d008b774f48867b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x8080121400800000000000000000000, 0x8222a24aa20000000000000000000000) :=
  checkBlock 8 9 14 0x2e000000818c900000002d4f00570090400000400000408a00003700403800004041000040003800000033404500000040003200459b4f810000003300794f00450051000000513a3800008d003341000000005b404500008d00007900330000455b9b4f81000000002a414000003300795257448500008a00004888000000454f8100000000524888000000454f81390000005248000079750000003d480000887500003a293b000000454f0000004f9b48814000004f000000453a48009600005288867b00008c00004339000033005b004c0000444f0000005b28900000004f3c00007500004c4f3e888a00000000514d004886008a0000009a008c850000004f300048000051004896863b0000007b390000000000009a9b2d858d4f813a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x8080121400200000000000000000000, 0x8222a24aa20800000000000000000000) :=
  checkBlock 8 9 15 0x48750000004800444f0053007d0000385100000000514f8d006f000044409a00000041000041934800518685000085000093867b00006f00004c00004d00007926408a000000003c4c41004d0000008e00008b7940000079683f7b00007d004c000000004b38004c41680000002e3c00003c484f538800003c00005b00793f0000004479000040480000009348000048444f8500000040480000944d000048000048444f7b0000000000359400383c0000008b2c3900008d00009e94000000002c399e8c680000008b0029850000858d0000008b29008d394f4853810000004194004c00007b004138000000007b8b005132480000005144000000002d533a00003a0077005300447b00004451484f00008c00004c51000000008b3a8a7d0000000038000000389e538c48810000004c8a7700000000868b3d00004b41004f0000860000818c487b684900000051003300474c0000003840850000000051000033410000003341a0854000007d000000004c33518568440000003868000000684b4149000044000000383c8e0000004468007700007e00000044688685415357 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x8080121400000000000000000000000, 0x8222a24aa20a00000000000000000000) :=
  checkBlock 8 8 15 0x4500000000819b8549000000494000007900008b940086267b00000000953a00008b3277000000003a49008832855100008c009400004300007500858600942b00009400002e005b433900000000003c83004d00379400002e3981000039005149000000330044002b9a00008d00008d00003e8651373b00000000812e000039499a00004900003b000000858d442d00003b7537000044004900008d814d4f00003b0081008c00009a00008100008b008c7b393c683a53000000440000009b007795900000003f004495688a00000096533a000000384400004849000000688a0049570000003b008348008e0000830000008c81853a00000051008100759b8a538d00000000443a3b000038008885000038004800003b000000383f4b3a490000002a000044798500000000906f00003e5144000077000051004b000096774433000000350051007d7700498e000000008b7744798a570000003e00417b000049008100007900417b2a0000000081449b00000044004b7b790000003b444f000000003c498500002d00857b418a5b4000003a000000498100008e7d0079000081000075935b8a474c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x80801a1000600000000000000000000, 0x8222a24ae00000000000000000000000) :=
  checkBlock 8 8 12 0x380000008d572c0000004c490000494b00004c00004d3600004c4a3f00004c00004b2c0036423a0000008a8d0085000000370047007300578d834100008b00007b00008d413a00000042940000008b7b86344f00008a000000008b9e00008b944881000047000047008a8d00003f00004c00483a5573000000858b00004c8e0000000094838d41571e000000770000859a0000449c3a00007300007b8500008d89000000447b864100000086750000868500000041867b000000007b8642444fa00000490000008d734b00000073004d4b420000473f00008a00770000857b00000073000094578d830000000094578d00008d470000005700738d39a341000077000077758e00000000853a0000003a7b2d0000390000413a754200004100007b3f000086003a42344f00007700008693000093007b00007b9a0000007b859e0000003f8600779d420000770000007b3a00007b424f490000007b0000553f00479e8100007b73488c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x80801a1000200000000000000000000, 0x8222a24ae00400000000000000000000) :=
  checkBlock 8 6 15 0x570000004d937700000033770000770075470000008b005b57007300007347004d400000000000554d0047733a0000734100000073770000734100005700734a1e0000738c4c00000051003377008b000041000000003f9b73473a0000004700417300004d77000057000057778c4c490000003f004a5700000000339b477300005b00000000514f9b7700005100003f00519c7332448a000000008300005100002d8b004fa044000094004900834157000000008300008a8b00001e4c57445b850000730000735b004f00830000008900008a324f7700004f00005b3500830000004f49774a0000004b420000897300000086004c3f0000454b00007900735b9f0000004445003f000000798542000000863f00008642005b894f0000890000894f77410000810000497700008a00003da04000009400004f8c864d7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x80801a1000008000000000000000000, 0x8222a24ae00200000000000000000000) :=
  checkBlock 8 7 14 0x830000418d00003a000075424f00003a00009a0000004148960000487542770000009483008e00007300834100000000427b0073293f000083009d0000004900918b757700008d007500008b000000889175000000429b857b00008b774f39000048003a004100008100003a0048738d00008c0000414975470000009500000047950089407300850000004f0083910000004f3c4a5355000000478a000000288a44000081000000553585000000770049470000008b00479b008900005177448a330000004a00473c00008a00008b000040774a4900003c538e00004400009500005144774f5700003b00530000442a00007b00007b2a0000007b410000004f85538a390000008a00004a3500008a004a3b3f00004a4f000033004f00004a3c5740000000738a00008353475b000000004a8100004900817d470000430042004000004a0000004a8a7d47570000000081365300002a004a0088000000943a000040005b4a8147000000442a0000534200008d00003400007e39003c9a0000430047400000475b4a5783000053000000894000003a000000888c42004a0085534f7b000000424d00004100008942530000833900000000834a574000008a00490000004a8c00004a0053000000493c938a5747775d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x80801a1000002000000000000000000, 0x8222a24ae00208000000000000000000) :=
  checkBlock 8 8 15 0x2f0000754f00003800000000422d770000423700000083008c4200000043837734480000008b7b4f000081000081007700008a8d733a3900003c00003a4800004200009434003a0000008e36000036490048738d000000918c75470000000048004f91000000813a00008100003447488300002500487353550000400000005177490053000000424400000000003f003c228a474941000041007e000000553b51000000003f003b518a774f5700003f00000048349400007b00003f854f00004800007d00008a85000085495700007b0000410000002d4100003b8b57854f400000004f490053475b000000794f00009a004f00490000850000007d3b8d000000000038283b89007d5b400000360000437d4757000000383b00000000309181000099008d00008d403b47000000963900009100390000009138552f000030004200000055004391814753000000008c9400007e00000096948d39000000969447340000960000003096474300004400008d0000003047005b969400008543400000003c00003c0043349a0000008d4740555783000000850000850091835300005300003b00002f000000282d00943b005b40894f7b000000938a0000007b0000009d2d3b408900000034475300008300000094834000008a0000834000494757775d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x80801a1000000000000000000000000, 0x8222a24ae0020a000000000000000000) :=
  checkBlock 8 9 14 0x474f5b00008e0000008d73310000007b86000086007775000086854300003b00003781000000373600008d3b7300000038738c00008100009a7300004f000077003739493c3a0000770049000000009c3b83000094863700003f0000003f004f867b2e00000000772d008d830000778b00000073007594007b86000000448b4f340000002e7b0000002c003a947700000086750000003a9477007b4f00008500003a7b00008377003b000094003a00008543a3000094003a4f37000000477700004900349441000000733a4b8c425300004000008c4200000042894d0000000032000032429489770000003a8155000000004383960000000077373b00008c813a000086000077004383000000860077940000374300003000002c9434003a8c4253000083000047325b5d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x8080121100600000000000000000000, 0x8222a2cae00000000000000000000000) :=
  checkBlock 7 7 12 0x420000933c0000834800004a000041000000854b004a3c36000081000041000090945783000000374d004a738d00000000443100003f0000003c83574c380000008c4f0073008500834800000042489400000038570000830057738d390000004a000000003a734a000057318c380000004f880000003a4a734886000000487b0000484a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x8080121100400000000000000000000, 0x8222a2cae00200000000000000000000) :=
  checkBlock 8 9 14 0x310000000047263c36000044003c0000810000009d00890085293b000000860037294f7b000083004f00340000890000009a960000008c00892937863b770000810000003b8100008d863700003b009977733a00008c00000089000073867736000000948600008600948c000077008d000044862800002843000000867700008d00007b00002938004486373a3b000085000096008c860000008500918c5500009600008c9d000000862d89774f42000043003a000077004f420000008373004f000073578d00000042570000008800000088428c00854f7b000036003f000083577300009a77390000000048000048833c3600003c00773a4700000000009133424f554c00003b0043000081000000384b000028432f000000384b0043578300004300910000432f00004357730000003f30000000733a380000770000774f4886000000850000730057830000003c0073578d4c000077000083008d5700003f0057430000834c38000000914f00003a7748390000290043000000007d968c770000000096489400005743000000004891813a000057000081914c8347000000913800000000434200000000a73591813047000038000089004800914f7b0000004c0000868c8d00810000382f735500003800004f4800000000438381475b4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x8080121000c00000000000000000000, 0x8222a2caf00000000000000000000000) :=
  checkBlock 8 7 12 0x480057830000004a00000048833a9f00004157730000830000839a8500003e8a000073000081007383000083000083003773000081853a00007500888a2b000000574c00003e4800004c004f00007300005700739b900000004c410000735700007b4f888a0000008c440000008d9a003e30000073000000497700008d7337900000009a4f00000077008d4437483a0000004c3a000077484a39000000444f0000484a0000004d0000003729757b000000334d00377700003700480000000000aa48914d7700004f0000773800007ba0000037483b960000004a7b000000444800009300510039430000334d774900000000382d00514d008a0000008e00484d7b733a86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x8080121000600000000000000000000, 0x8222a2caf00800000000000000000000) :=
  checkBlock 8 8 14 0x41004f00000093948d005500003100008d0000008b2d42003f4f44000042000057314c00003f00004a57000039000083003547000000397741008e4c90000000550000574100004d4f8a0000003c8e4c880000003f8b004100000049419800000086004b4a00004d41a00000390042000057007547000000474b00000047415731000047008e4a8c000000009e8e33000044413c380000004f00009400009e007d4783007b81000000004783360000474a73000094007d000094004c42007300007700003f004788000000390055830000550000004c557b3f0000007d3900334781310000470000550047810000550047007b734a0000000039818500008675000000930094757700000086757b4f8c000000754f00770000730000444f8d000044004a000049000049387700002c4f3900000094810000008833004a7b003f553c4800007d0000868b000000343f00007d0075474c00003f007d00000093008b944f8100735b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x8080121000408000000000000000000, 0x8222a2caf00a00000000000000000000) :=
  checkBlock 8 8 14 0x4f8a0000003b773a0000830057000000002d48910000003b2d4477000000002648330000930000917e00008b75774f4200004b000073410000838e004f00003b578d0000004a000088428e000000738a000075424100007b0000940000008b8e7b007329000000418a5b3f00008a00009183009d00008a000044004900918b7577000000838d0000008b8a7d570000009b8d00008d005b8500008d75000000428800009a00003a91008829000000919e008c00000042289b85000000948c757b00000000337591774f3900000000817d48000077008a0000003800483c368e0000004836004f000000360035732e00493a0000570000493a0000754f4a4700000000008c42307b00007b9100000000893f7b8800003a4800003300750000750042880000850000488e0000007e00008c484200000089423f00003a000089008542339100003c0000003300349100003f00009100338100859b0000003b003300308e8942887b4f55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x8080121000402000000000000000000, 0x8222a2caf00a08000000000000000000) :=
  checkBlock 8 8 14 0x5b37002800004d00470000470000735500009690300000557b3800003c00007751000000754730000047000047005500003b4d0000830073374b00008600007300834751383a0000003b550000003b7b005b000075473000004200003f000000007528423086444f000000002d42390000753b000083004f0000890000003c83350075773400004d007b007300007300007d39770000003b34000000363b0034424f2500007300007b4300003a00003a00003a35000081558347000000833900007547000000004d8300004d8696000035004d733a0000440035007543770000770000004d557b4f910000850000837b00008500002d009d00837b42000034000044009400434239000000357300003a00003a8d8300000000003934000030421d8300003435000000224275944700000094340081000028008500008530000000223400008e289442000030000030008942000034004229000091000096810000890000960028940000009600288e3042837b5537000000004f003700004f349675000075475b48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x8080121000400020000000000000000, 0x8222a2caf00a0a000000000000000000) :=
  checkBlock 8 9 11 0x750073868c000000007539284300003e00000083390086773600008600008300869400008600948c00001a004400003e00738d00003e0044862800008300008600008d0075002894374300003800008677000020004400000044aa00738d000094007b00008c38004486373a3b00009400003f750000003a94000075868c00009e000094750000008c940000008c49868528000000750094910088550000000044370000752886000044008c003a00000044000000448c753a3700000049930000964d000093008b752894770000000000948529280000009b883b00009b00000077ab758c000075008c0000009d00008c888e288600000091000091000000338e889b28000000008928334d00009e003a000075003a8e8c557b4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x8080121000400000000000000000000, 0x8222a2caf00a0a020000000000000000) :=
  checkBlock 8 9 14 0x7300002631000000493b00000073393100553e0000003e000083008e473c36000000947700004f000036732e0000730000734700007500007b554f9100008d0000777500000035473c00000073474b0000003c0073360000003b860000893c7700000086774f440000810000550000314773000000839477909a000000007d240000007d838100734400003c000000aa007d007347200000730000470000290047943c443600007500008351000081008c0000969c004400002d000038512b00738d0000007b96004400004b380000850073007751863b00000000558100493300003b0000007b8644000000938675774f37000086000086770000001a830000008c002d5100738d00003f00004b00513e00008c38863b00008d0055000000009444003b00003349867700003b0049000081557b4f4d3a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x8080121100010000000000000000000, 0x8222a2cae00400000000000000000000) :=
  checkBlock 7 9 12 0x86000000002d40864a00004a000088409100004200004229003389000000498a00004c000000004742000000498c00479d488693000048000000332d4289770000003a4200000044000079404f7b00004f00000000444f33497700003800370000003f00003f4a0000003f4a8c38860000440000383a000000812f007700387900000037380000830037794b00008100793f4073520000900000003b8948004300000036003a0089814c0000008aa1000000912f83008600008a00004889000089864f7b0000007900003a0049424800008a00003a48004200008a0044004c49477700008a000043830000003b00444300378d0000300000774886735a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0xc080121000010000000000000000000, 0x8222a2caf00400000000000000000000) :=
  checkBlock 8 8 13 0x898100000079004f810000003f79004f0000383a4200006f000000383a3700003a00793f73000000004f898194400000007300008e8800008b8c380000008b6f000000003f3d73324086000048008800003d00004800373a4a00008b000077990000430000008e00363a6f4a49000093008e00008900003a008b6f4873540000007300003d49007e000030440000004a00893f0000416f0000894f4832000000450000524200004a7379000000494f00795400003f00490000004a3f79000049004f00792800000044890000420000333b00003b3700006f49773a48865a0000004b480000520081000000523f8b3800004300004079000000793b00813700003a004b6f4a0000003b4a004b000000004b48996f8300003700003d3f0000000054004c3b00004c00003a482d334f8955 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x8080121000010000000000000000000, 0x8622a2caf00400000000000000000000) :=
  checkBlock 7 8 12 0x4c00008100444f6f00008b0090770000003a00002f3b004a73000041000041004c000041483b00004100484f6f5a00000000523f7900005400004c3b0000004054000000930090475a49770000004c00003c00008b3a405200004700550088000000774700554c5a00004000003700005186000090405400004a004c00000000958947905a4400004c004a000033000040775400004400770000000090003b47950000009347773a5a4973000000880000008b3f405200008b00008d0000774749008800007700554c0000004c4a00007790445a6f8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x8080121140002000000000000000000, 0x8222a2cae00410000000000000000000) :=
  checkBlock 7 7 12 0x30000000284f48000073000000890083573800004f488600003f00002f003f0000003f4c73520000000028000048293b894f0000440000850000288900002d7d00383b007300003b007d00440000009690000090410093003b940000938683574000008900790000008a57005a7d000000003c0036814c000038004300003c00384c00004c000090300000969440578347 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x8080121100002000000000000000000, 0x8222a2cae40410000000000000000000) :=
  checkBlock 8 7 15 0x2800002da140293b00008a0000004000003a0040488693000000473b0000400000407b42897700007700000086834b004f520000004000383b000040000000400000007e91000040942f8100004342300000000030004b1d00009694403b470000000042404f7b0000000000868d2f4000003b0000004b90990000004b9000009a0000003c4094249f837355000055004c0000007b007355000077000083730055000083474c3000003d000086000086774f485a0000410000400000004300492347810000004f000047403b0085890000000098857900004047000000004943368d7d000044005500000000793444000000900000908d00550000430039479a4c30000079000000398d004743000000003ba33925000079005500445238000000001d553b00003b4300003000434700004300474c0000430081007e00009996007d9800003000008e0044004c2800004700004300474c9690408300000041470000470000394f00008600003547403b0000004c0090000090793900004c4700002f0041000044000079423b000000999647408377000052000049420000550000009439005500004342004c300000008d250000445238000000384b00005500004443350041408300000000004c0090958339000044000000949500418340777357 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0xc080121000002000000000000000000, 0x8222a2caf00410000000000000000000) :=
  checkBlock 7 7 11 0x4400003f480000520000496f540000004f00006f498600485a0000810000003d4b7300004b0000004873865400000086003f4f5a00000054004800004541735b000037000000005a29304f55890000008654000000003b293a00003b00004838000048423555000000485400554b00004000004886000079815b0000004b008654005a000091000000009a9148008e0000814335556f8300004f000000323a49000000388600000000300000370075383a004186495400008a00004f00004f48865a77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x8080121000002000000000000000000, 0x8622a2caf00410000000000000000000) :=
  checkBlock 8 8 15 0x474f00000000404f5b75000041005a000041577300000040008b000000407e95577700000000473f4c000000005177543a000047006f00004900004c735400003f00475700000073475b410000007700574c000000475b49000032444f0000004c0000770057540000008b0000739400000079574400494c5a0000005a494700553090000000735b0000470077003b5700000000415b7300000000350051956f000051285744000000754f00004f0044574900007300003b00735b0000004f3b570000004f3b49000000527300000051004c57284490408a0000000040009541490000410000860000005b0000009500004f893b2490008a000079004f00003500004f3b510000344b00000000347d7900003b4c9aa04044570000005b00554f00005b00008a79570000005700557e890000577d8b0000004300900000000028405b410000000040907d7957830000005740008600000000003b43400000408657410000000043400000434157836f85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x8080121000000000000000000000000, 0x8222a2cae00412000000000000000000) :=
  checkBlock 8 9 14 0x2a005b00006f0000867752000081004400004100003a3b004f305a0000004073000000404400004000003c4900004900000055733f2a330000400000897300498e0000770000774479570000490000000045000045413f79735b000000009b734500750049000000897300000031000077007345950000774f8c4400880000000077331e000073006f3200004c00008990000000339b6f000079324440520000000077006f4f490000004f49880000007926008800006f000089000030957333000000770000006f0077903a3b494c00006f0000003126330000777900000077008973000079003a0000570000457333000036003a494c00000079000035002600002b3a457300495290445a8a000000485a000089008a00003c36000000810088360000888a2a000035000049365a4c000000000090260000003c2a899a00003c8a365700003d0000420000009000002143962600894000003c00002657000057360000004357000036882a0000403a4c00000000339a0000003c48007945260000880045810000480088003b555a83000096004c00008300000083402a000000890093408a5700008a0048004c5a775d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x8080128900000000000000000000000, 0x8222a243200000000000000000000000) :=
  checkBlock 8 7 13 0x454200004500007b000043834255000000423b0037007d0000004f77454e00007300005b000077730000430000733a484e00004700003100003b405b00527d4a000000438300004b003700520000454f774d000000454b004f00007d4800007d4a5900000085000000778d00559a0000730000007b5538000000397336003b373a00004300003b4800003b008c0000008755000083739e00000047870000004173005583962c000000433b0000850000007b5500733b2c000000433b348a4e000000350000833900002c4e7300004e5b000047004d00000039003a4e830000004e8300004e873b00000000002d833a4e8100008a00830000833900000039830000002c8c00833a4e7343000073003f00000039730000393b360000000000779d863b3c4f4a0000007729000000874e00004555810000008c91000000410000004a483a0000a1438c00008e838d0000450041004300002c3a4e735253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x8080128800600000000000000000000, 0x8222a243300000000000000000000000) :=
  checkBlock 8 7 13 0x4700000077450000008685932900008c00004300557b007e00006f00004a87007d8a8100003a004700004555000000860000477d360000450000393648003c00000000477d000000875537313800003a00003a3600003c00006f0087008b3a004555209e00004100003900204800004b0026000000473736004a0000007b00870045550026483a00008700810000550047004a37388c00000000860000000087228a8b4a3c4d490000490048004e00004e4300004a00770000414e00008900007b4700008c4e2d9d00004b004e00004700004700493a004300009a833600000000253500493a000000009a483a4300474a00004a8a8d00008b0000006f2c8a00003a47004e4573 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x8080128800402000000000000000000, 0x8222a243300200000000000000000000) :=
  checkBlock 8 7 13 0x43000089004b0000000083483a4373000051004d4900000000493a9a85000043003c8a00005b0043000000878c00388a000043005b0000004f777b00004300009d004d3c8a3b0000000000002d228a4d3c00003e003b0000003c8a4d244986000000000049386f00008d730000383fa4000073000049380000733c8e00008c00008b49850000008a00779d000049857b39000000835b000000430038878a00003e003a0000007d0037313849000000893a0083000000998a0083a900517347000000810000000083358c733a000000005ba28c004d00003700004d437700004d0000313a0000470031438300008c004d8a000000438a810000990000438d00003a5100008d83732c0000730000963700003a000000002d73009600003b8622373e484e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x8080128800400000000000000000000, 0x8222a243300202000000000000000000) :=
  checkBlock 8 8 13 0x7300000077290000858300007300598d0000595500008c000000850000856f3949000000893100470000357b7300007b0000008c00456f495520000049000039004773003b0000000055899900004985000077005528453e9a0000003900007b00875549000047008d7300004700008100007b008749553800004900470000003800228300008d49553e00000000739a8d000085008d00472036003b373a0000730043000000733b4800008c00008b008c00008b0083008c739e000000553b000000833100008b000083553b000047008300009da2739e962c0000000083732c00003b0000730055830000004787008337960000003b4800000077730000009d738c003b2ca23e0000008c73000043006f3b00000035003b43870000008c73003b510000005500453b3400003b00007343000000000055433b3730000000739e00006f004b000034008129450000006f4500002d00450055430000870000557b9e3b2c3a8a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0xc080128800000000000000000000000, 0x8222a243300400000000000000000000) :=
  checkBlock 6 7 9 0x4a0000736f00008c008b0000320000494a00004a0086476f4f0000008a4e0000490000490000003e47734e4a5b00000000496f5200008e0000003b438300003e89425500007500004b0086000000000089308e42558b59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x8080128800000000000000000000000, 0x8622a243300400000000000000000000) :=
  checkBlock 8 7 15 0x45000073470000454d0000005200320000008945000083374a73000000494a0000007300494a0000004a8b453f000045476b5100000000962c420000426f55000073000000430086830000376b000000003700003f313e4800008b000079008396403b0000006f350000870000313b4049000000470089008331000000006b3e8379734a5b000000475100007d00004f3b590000000000866b79004f000040004f5b3b0000006b51734a00000055470000008b6b000045477352000047000073007d510000004500000000a46b00403b8b007d514a0000006f004f47004d00004f00000043738c0000000037003c8b6b0000008b3900000093003c8b866f4d4a524900004f0051000000003200876f4f00004900009e003273007d510000007d3400325b47000000003b4900456b0000008c45008b7300007300000000497d00007d359500003f003100370000490000002d8b007d3f2f00433b405b4a000000556f000000790000438b3b00526b4d4e8a0000490051000000004e7d495b00004900000049314f0000494a00000000494a4e5b6b00008b00008a6b000000554b0000006b753f4200815985 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x8080120c40000000000000000000000, 0x8222a24b200000000000000000000000) :=
  checkBlock 7 7 12 0x7d87468a4e00530000510000830000790000958b00000079877d0000008b79008700008b00797d3b8a4e0000000087005c3e00008700008b7d4e8a539600004700008b4f00008b000000436f007d87000000464f00007d47000085007d006f8a524e0000004f8a00004e007d525381000000004853002a9a0000008100963e0000400000454f460000007938000000007935003b3000402200007d00818c00003500940047464e8a49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x8080120940000000000000000000000, 0x8222a24b600000000000000000000000) :=
  checkBlock 6 7 11 0x470000835532000083007d000000007d32348a000038534e0000810000314500004100450000434e00000097455500008173535200000089400000874700000095007987000000434800303b003d0000000000872d839600004b7d404e00004e000000814700003b4e430028530000400073524a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x80801208c0000000000000000000000, 0x8222a24b700000000000000000000000) :=
  checkBlock 7 6 15 0x46000000484a0000438a000000438a3400464e00008a5300004a005500004000004a5100004700006f465587007d000048006b00000000345994004387000000590000914687000000953f00009500590000000059913746876b8a004a4e000034004e539600004a0000006b0000008b3d00006f4300006f46878a4e0000003b004e8a53810000006b0079000053810000530000546b859a000000810000410000536b963e004e0000003845000047550000007d8154468a000000875100004154000000758700000000798a3e863b4a4900000083003e006f00008e4a4e0000890000898e7b0000555373 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x80801a0840000000000000000000000, 0x8222a24b780000000000000000000000) :=
  checkBlock 6 8 12 0x4000730000404f005200850000000000003f00404a954100470052737b000055008a0000004700000085306b002f4000004f514a490000006b4a00004500004500004738000094004500003955488c008a00004500003848735253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x8080120850000000000000000000000, 0x8222a2cb780000000000000000000000) :=
  checkBlock 7 7 13 0x55005300000087940000004700006f4f340000550000004f328b468a4e00004f00004f005587007d00007d4a000000480000004838873100004800870000830000488734550000008334940000008b003037003d00000000758b2c00003d4800008394404a00006b0000950000956b3f00006f005500006b006f005537870000000000b100003b40a4878b7d8a4e000048000034004700454e00003700284a5396000000556f0000006b00006b007d0000003d6b6f878a4e00000000474e8a00004e4a5381 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x8080520840000000000000000000000, 0x8222a2cb790000000000000000000000) :=
  checkBlock 7 10 14 0x4a4f00004f00006f000086514a960000003b4a0045005273008500004700003b006f4a0000007900004640000000942800003e403b4a5100004a000047008b00458a54490000730000860000435400004300860032000079453400408a00004300004300008773000089000000350049870073540045998a00004f00455247000000794500730000483b0000000075473b4300008600003b003e964900003b000049003b3e000045003d00003b008143328a00004985000000000035860000003d37943ba0404a4e00000047003e5400004500004900453c000000438c002e3e0000450000438c4e8a004a00004e00003c00003c8c4500735253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x8080120840400000000000000000000, 0x8222a6cb790000000000000000000000) :=
  checkBlock 7 7 12 0x8e000086480000490000393c00008c002e3e0000009e00540000553b000000543e8c87004f4e8a0000870000753b000000878c4900007300008a0043870000002d3e484700003b0000833e000000732c00003b0000313e870000730000002d8b00008c313e48370000004583007500004881003b434e000083000043003b87000087004f49284a00009000003900007d47360038000039000048553c00004700008b4f00008b004385007d0000004548558c0000550000454100007d000000389e004555488300008900003c487352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x8080120840000000000000000000000, 0x8222a6cb790400000000000000000000) :=
  checkBlock 8 9 16 0x7d004f4900000000557354003700007300000054870048553e7b0000000087007d96000000453173007b480000007d004548004f34000000008973990000897d0000003e950000897d3b004f8a000045007d008a0073524e000040004f00004100519600009100000040956f7300850000004100474f00000030006f000094894000003e00003e8947737b000000798a00006f4100008700004f3b4000004f474900000031000095438700000079877d0000470000003f0045793700003100009547438300008700003e790030000000869600000086963e483b000000877d007949000000003e00003e890083a23100000000910000913796837973000000320000003d7d54000000954330870000300000967d798a0000498500004900000000003e953147737b0000004f000000943b86a00000790000004f798a00007900008b00798a7d000000950031003b430000002d437900948396404e4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x8080130801400000000000000000000, 0x8222a24b240000000000000000000000) :=
  checkBlock 7 8 12 0x6f0000008c6f9100000047590000004f8973000000004b91008c856f9a00008d004f00004b000000858d8768373a00007b008700000000897b3f4b00008b00008b810087003a000073006f0087940000870000916f85000073006f0048000037870000003c004843858d4f00000089000033484f00003a00004700004f378d87000000003a00483f00479a7b00007b0000008c488100000094009e91876f5942000000398c00000035873c004700009e0000003a9400383c0000008d87000087008e7b8c480000000033473800004700003949000047006f4b3a000000948b003a000073000000203a878c486852 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x8080130801000000000000000000000, 0x8222a24b240400000000000000000000) :=
  checkBlock 8 8 14 0x8700007300000073876f46000000680000007e408b4f00000068480000468a0000004837000040953e00000043485c00000048004f4300000000485c95004f4b3f6f850000003b000000873b8b006800008b00008700008700003f3a3e3b00520000470000003a3b8b5400004b0047688a7300000073004087000000688b4d00008b005200688a00008b003a00003300540000548c870000330068480000004b483e856f4900000086400000005449000047403a0000000000008e2c4d3f00008e003a474000004d49420000009d87000087005286008c00004d0054003b00003b00004d00540000423b8e8600000087548c99370000000000473a9a00870000004000003b499986950000468a3e00004900007e000049000000523a403743000000430000543e003b00003b49374b8b000052000000003e95000095853f4600008147000000323f000047354800008b00004d8e0000950000004d944800000047950000424d8e864000004700004b004600004b3a995400003a00005c4b0000003a003f4800002c4b00479a00008b0000398640596f7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x8080120901000000000000000000000, 0x8222a25b240000000000000000000000) :=
  checkBlock 7 7 11 0x7b000089004583000000003a8145480000008a3b00004000478368000000000042964047003700004200004247455c0000000081839100004f00680000735c9a0000004f0068813700003f00450000850000870000480091897b000087734f4200003400003b0000872c003442000000423b0000008d9600008d8783000000428d00003b0000818c7b370000680083913a4e000000007b9e0083810000003c002f8100008c00008c00002f818373455253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x8080120881000000000000000000000, 0x8222a25b340000000000000000000000) :=
  checkBlock 7 7 13 0x4600004d00004d004659876f00006f85000000477349000000475400003f00490000a04742000040004900004283370000003442000000470049958a3e0000490000493f00003f8900000000003f324000468a00000087003f40424d00003f598b00000047000000a242590000468a91000085008600003f8a4000007300004d00008346428e0000730000008e4642486f7b0000007b0000000034598396000000945987420000420000008396004500000000839a81000000009e9187008342593a4853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x80801a0801000000000000000000000, 0x8222a25b3c0000000000000000000000) :=
  checkBlock 7 7 11 0x7300008a0087008185000000008a81470000810000813a000000528b4d6f4900000081910000008c4900008e00003100008c948d739a00009400004b4937000083008a00870000870000003f878c380000470049008d0000008900380000836f734b3a00009e00000039943400009a3a00000087810000002638003a738c4852530000730000320000003b3200004900738ca23a00008700730000005343007300496f000091000049007300878c3a0000004900596f408a000000496f00004800000048380000480000872c3a7353524e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x8080120811000000000000000000000, 0x8222a2db3c0000000000000000000000) :=
  checkBlock 8 7 13 0x8b6f000000004200000042403a8b4f85000000373a000037003f42000000004b3200003f00008685420000870000409b8a8b4f00003a00000083004632940000000046003f328b000000464b003f0087968a00008a81000000838700004d3f00004d0000004d8b8e4b000087004b003a0000464f94426f4e0000008700004d3f00004d007547420000003f0000003294000029954f400000004f890000910000008600004d303f000000874e00003b304f40a44200818b0000004639004700009b4f00003f00004b003f48000095000039918e00008e8b00009700008b4086a400004700000000003291399b4f000000359100000047919a48816f7b000000819100006f000035830000003583349a00003700009e004800009475000075854f00000000433a9100004700009643000000003b754f378d870000910000003f963a0000008d948e000043003300000035913f000000340000293a914748000000000000433a35914887830000004f0083008500000075860089a4000048819a00000000388c480000894f0035000000833a4b917b0000008c0000008c814f000083007b8e9a00000000397b8300870000009e8e00940000818c48000081008d4f916f420000003f3400000000344800008c2c9100373a0000002c00383a00008634424e53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x8080120801400000000000000000000, 0x8222a2db3d0000000000000000000000) :=
  checkBlock 8 9 14 0x490000000083008c269100009e000083730000008c6f4900008d3e9a00003e00009e00009e838100000000007b4b209e49370045004f3a0000003a3f00000083007b00000083007b3f288e00009e874d00000047830075000083006f00758e450000007381000081000091758b0087000000750087370000890000816f9a940000810086008700000081916f8500009a000000919e0000819a00007500738e8c00004800003c003b4300891f7b000087008500000000738d007b000085873029340000200000433b00009a853a4f420000450087003e0000000087373b3400000091007b2c00340000007b2c87004f4200006f00008d8700008c00009996830000810000424f0000003500008c2c430000873e3b3700000000008c2c4f8d0000424b913a4e0000480047000000009000007b8c000000008b90a70087839e48810000003a00003a3c9e00008100000037487b00003a003c878c490000003c3a00000075420000008a7300833400000000008b9e732c3c8e00003a00003a00002f1a3c000039003c2c484552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x8080120801000000000000000000000, 0x8222a2db3d0400000000000000000000) :=
  checkBlock 8 7 13 0x6f0000520000526f0000528973000038003e0000546f490000400000008e00738c0000890075004340000000892c003800403a42005400004337000089008a0000007e008a0000893a40004995000037004900003a008a40873e00000000529573000000000040953f8a9d0000540048436f7b000000430054490000003f42000000004b3842009400000043498a00546f4e00003c004e000049004f4600000047004f42000000006f32423f00490000464e400000004649003700004300006f3f00004e006f830000282c4000008100000037006f5249543800004000003e000047409d0000004f460000004f003f8b4000008700000030403f0000864f9d4200004881897b4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x8080130c00200000000000000000000, 0x8222a24b241000000000000000000000) :=
  checkBlock 8 6 14 0x4b00006800000048688c8d0000006f9e00004f7e0000004f4300006f4b8a320000003700689e009a4000000094000048004b796800000000408500008b684b00473a7b000000793800007b0038000087413c00008b5100008c00008b006f8600008b00008b6f7b3600008b4f00004800000086858d0000004b3800518a00007900003a4b000000003100799e004741000000473a8c360000008b86487b68490000000000360068393a4900000049390000007b390000008b7b49680000008600493c4f4800000036003c4f000000753c00003c48860000004f85003c2b00008b00008b8139435300004900004038000000404b7d0000003a0000814f4800008d00002c8600008d8143535d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x8080120c00201000000000000000000, 0x8222a25b241000000000000000000000) :=
  checkBlock 8 8 15 0x6b005d0000005d00384e850000000085009300384e417b008b00000079000046384e00477d0000003a00003a7d38000000004600384e008685416f00003c00003c860000006f3a39530000410053000000416f00003a00002e4153940000000085004d3c6f860000460000867b47000000850000479e000000876f005300007b419400006f00008d53005d8600008500940000418634a00000007b4100005d7d000000009d86415300007d0053488c2600000000795d7d00007b6f0000004839533836000047006b0000003a4e850000004e417b008b00000000858d4100008d39000000263a48000000938d000086003a8500002d4d3c534f0000008500008500a23a0034009a000000957b0000000041008594008b7b3486a000000000538b7b00008d00008a7d9d00000000007b47366b00006b0000393648008a818c000081007b00009a854668 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x8080120c00200000000000000000000, 0x8222a25b241001000000000000000000) :=
  checkBlock 8 7 13 0x6f000000414f530000950000539a00004e00004100004f3c5386850000008e87000000419a8500008b006800004800004f4153867b00000085535d000000350038000000956f0068414300008b4f000000856b000000000048854194008a6800004f00004f473a7b000000470000008568410038000000470000434168488c00006f0000006f0068413a00006848000041000000007b8541004d68409400007d00006800004d8b00003200004d00416f000032684300006f00006f00003268436b878a4e00003c004e00003c00008d004e2c4f0000009d00004e87430000004e009400003c4d00008a8d9d00008d004e854f410000940000009e4339000000002c4300004e858c6800008d004e00394f485300004000004038007d00004300004f480000480000934300009300434f8d00004300480000438a4e535d81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x8080130900200000000000000000000, 0x8222a24b641000000000000000000000) :=
  checkBlock 6 7 11 0x43860040380000000087407300008700000041850087406b000073004d000079000086404b7799000000008a794b00008a7300008900816b45007d0000003700008d4f4800004f420000390000008539437b0000000039003a00009f004f438c8d730000450000850043866b53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x8080130800600000000000000000000, 0x8222a24b741000000000000000000000) :=
  checkBlock 8 8 14 0x470000004936000000378b0047480000393c000047000000483c8600003c36380000450000874f0047209e00008b0086000000944f004325000000453c0000008b45390000480038000048006b3c869e290000007e4f0000003648007e000094007e8e3900000000378e004f7586000000007d3c4900009400004f3a4800008d00492b00003a000038003600424947870000480000473a00008e43000043004b0087850000004a8e00008e868b7b0000370048008700004f8a0000007b8e00008b483900004f00008e00493a00004f434773000000453c00004200004f008a2c00004900430000007b4331388600004300007b0081a90000000031003736004b000037263a00004f00007526489e476b8c00000000008b007b8636430000430038420000008700004900436b00009e4f8600393c4d0000730000009f758b0000428700000034424f000000000094378b39000081450000003a9e471e00000000879e3a003400008d00003a899a000000428700000042344f86a000008600009400998e000048810000004f4200003a478700000000354300008b009736860047000047877b00007b000039000087008a3a8d00004f008747738c68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x8080130800200000000000000000000, 0x8222a24b741400000000000000000000) :=
  checkBlock 8 11 13 0x544100007d4a6f4b00006b006800009e6f000000007e8b514a4f000000860000990094854b000000894b68000000000048398c4a00004a00004a8b000095856f000073008900008b99000089486800000032000036004a8c4300008a6f000000738700008c8a68473a7b000000004f856f0000004b006f7b68004d000000004d8b4f00008b00003a68730000000041434d0000480000414b686f000000730000316f4100006f004d4f2b8d00008c004d0037000041004200486800000038684b0000005400459900004d7b000000003800003c4d378b876b00000000754d8b00008b00004a8500456b4f000000433c00006b007b000043854100000000317b0085416800003600007b000087008b6b3c4d6f8600004a00370068004b000000374a00008b00008b687b73000031000046680000334a004d6f3900006b00000046876f000000516b00007d0068000000003a6873388c00007d00000087316f468a000000976b0031006f000033000000364186687b4749 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x8080120900200000000000000000000, 0x8222a25b641000000000000000000000) :=
  checkBlock 7 8 12 0x42004900004900004931870000003a4e7799000000864200810000817345000049007300004b7d4a000000004000863645000000454f00000045436b8100004f007d494d00000000454f29000000458500003900454300004e00009d86008d0000008c4e870000003600773900008c4e7b4f420000004f33008d0000380000410043004500003a4f8c0000388a4e810000008c91000000914383000000410039000000004fa19d3a0000a1438c0000004b2500004a008143838d000038008300004200380000383a00004f438c4e7353 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x80801a0800600000000000000000000, 0x8222a25b741000000000000000000000) :=
  checkBlock 8 8 14 0x6f007300830000732c000043003f0042870000008a00008d00386f490000003643734100000086000049943400000000008b399434424f000000433600004500420000004f750000757b49860000490000870000007b4986360042476b00008a008b00008a8100000041008a8d0000003900363a47731e00000000854900007b86360000870049009a3a0000003a9a0000470000000075264f410000007b8b000087004f94420000008d007b4f000000267b6b498634000000004e8d410000490042004e6b38a000000000879e3a00003900002d3a4f00000000832d4e43000000868b0043380000870000002d940047003837000000759e00394f0000008b8500003975434800008700003a4f00004f410000004100879e000087006b8638000000004f8d2d00006b41489d0000004f75000000003a4f00003847756b0000004800436b000047004f757b4900000000488b3900006b0000006b374800874e00004300006b494700004e8a8100000048390000004f9e41000081008a1f0000000045819e00008700004e000000874e0047819e00004e004700458a9d3a00000000002c429e4e8b00004800490000008e2c4e000000414e002d9d00004e4543738c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x80801a0800200000000000000000000, 0x8222a25b741400000000000000000000) :=
  checkBlock 7 8 13 0x863f007b00008b000043009e0000418e00008b8a4e00003500008a4100477b7300007b00003a730000007d316f4900000000007b94463f00009e003f0000390000863f7b00003a4e4200000095009b00000039953f000043008a4e7b7300004e00008a00000000947ba086344900007500000033738a0000008a734e00000046344947000000004700413a7b000000478c494a4f000000004f326b000043008b0000430000434700008b8a4e7300000000756b47495100009400008c000000388c9e00008c864e0000008a4e8100000041000079006b00006f419436000000418a0000790000818a6b000000794e00867b38494d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x80c0120800600000000000000000000, 0x8222a2db741000000000000000000000) :=
  checkBlock 7 8 11 0x49004e0000420048004900008c4e4300008900007700898c00000000008a2c398c4e0000008b4f00a3000000811f470000002c3a0000003a2c008a8c4e2d9d00004b00008c480000a2870000410043000000432c000091263a0000003548004300008c2583360000430000008700778c00833a00474a00000041004f8c8a8d0000008b3a00007e3c00002900008c7e8a000000830000902c3a4700000048834e45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x8080120800601000000000000000000, 0x8226a2db741000000000000000000000) :=
  checkBlock 7 7 12 0x8a003a3c0000004f424700004300000094870086410000363800004100008738a00000003638000075203c9e0000750000758600008d002b0000007536470000470000474f428700008700008b0000474a004f757b00004300004f476b00007e00003886000000378d000086004f2b0000000043373600000037313847870000004f860000004f75476b9d000000870093006b4f000000454f007b39008d0000004f3700007d00004f4136000087006b3847818c0000003c000041433800000000248600393c4f0000002d000000330000338b8a000000339394240000003733393c4a4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x8080120800600000000000000000000, 0x8226a2db741001000000000000000000) :=
  checkBlock 8 8 13 0x470000009400470045a0003c290000008b38000075006b450000483700003c000047000000472d8c000000398c38360000000000777539000075006b4e2c4543000000007b8b390000943400003a00008694a000003900004e2d00000075000047362d430000390000007b2d868b0000006b75008700419d00007b008d00009e750039000000750000009e47872d9d488c00006f00009e00397b000041870000940000002c9e2b00002c39753c4f4200003c00006b450000878c000048004500004e00007b006b00878c85310000008d0000384e4800004800380033470000002c48000000006b942d47360000009448000083474a370000850045000042004a8c000000009d7b00008d6f39004ea1000094000000832c4e0000004e878a000094008d7e8b4300008a000047000000473394004e0000008b94004e8500008b00008b3900006b47004e459e0000004700004e8b000047000000413a4e6b9e008d000000008b940000004800428b4e9e850000007e39004e00003c6b458c000036003c00006f8d4d4f81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x8080120800200000000000000000000, 0x8222a2db741400000000000000000000) :=
  checkBlock 8 9 14 0x904e85000000003f4f850000730051000000325400404f4e450000008549000000867b00008a81000000944e00004986854f6f0000006f004573000049007b00003a0000003a6b2b4500008a00003a0000860000003d9e816b490000490000867b0000878a4e6f4f0000006b0000003a45734e00007d495147000000406b00006f7b00008b006f00006f4f00004000003a8c51000000956f0000008a000095476f4f7b73000045004f00004f8c494a00006f00002c000046404e000000004090000000006f6b878a4e8100004a000000864a3f0000380000003f3c4a6b0000003c004a8b00004a00004a7900004a000038004e4300004a4fa17b0000004194000036003c4f00000000008b868a0000864e3854004a6b37007d00008b0000004146003c9400008b00006b414f0000860000460000006b8b3c8a4a0000008b00867b546f494d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x80801a0900040000000000000000000, 0x8222a24b241200000000000000000000) :=
  checkBlock 8 8 14 0x4000004d4a005300000000439659003a340000940000944000000032403a000000408a00005900004089000048533a4e00003200004e3a000000009d4e89404a3b000000533a0000340000794000008900005932004a289400004300a400003a539e0000007943000079a40000000032003043404a0000370047004e5396000000794300890053864200000040000040003a00008900002e004700409d42593b00008d00008d008600003a47420000474a536500005300009d008600870000003a94000048000000403a4a9d893b000000003200539100009d9a890000008ca200003b2e0000894086000089008c0000470000404d00004e00405900539e0000005300892e0000894086870000890000408600002d8c484200000000408a4a0000008a4a000000404a4d95497b00004000470000008794000094533a00004000003a00007b9d9a00004700007b0053007994874200003200000048653a00008900003b000000948700897b2d404a000000400000008c3a004a8700000089878a3b000087424e770000007900003b000079409487008500860000870000873b004900007e000040008587653a000000408a00007700009d00798700493a4e5f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x8080120900040000000000000000000, 0x8222a2cb241200000000000000000000) :=
  checkBlock 8 9 15 0x8d00003a4700003a59420000008a004293004d00000000484e81000065775f45000029005f00000077003b0000855f9400005f8d9a000000779400003b005f8d000039007700003b00858d2037000000004896000047003b0000455f000000472b8c2c3a4e000000944e0000000089653b00008c4700003b4ea300004700008c4e0000899400858d000089004700008e4e00860000850089a200004736000047870000471f7b0000002e0000003928379d000000470059004e9d87000039009d00003a00007b9d9a8977000000008d008c874e73420000650000313c0000009000948e007700009a008c733b00007700918600007700008d73000091000000810073309a8c00004800433b3a4a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x8080120810440000000000000000000, 0x8222a24b341200000000000000000000) :=
  checkBlock 7 8 12 0x7500004765000000008d8100852900006f3b00003b00006f65200000008d3b0065689a00000041004800008d00009e4700004100478c2c3a4e00000065940000008e91260000000030344168000077006f008d00006f00853f00006f0085008d00006f008d2d480000890000856b007b000000853300007786008d8b75390000750000940000007b866830000087006500753a4700000000688c3a00003a3000344e420000000037428600008a00008d8100653a0000850000003a8700420000004787658e8c4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x8080120810060000000000000000000, 0x8222a24b341600000000000000000000) :=
  checkBlock 7 6 13 0x8d00753b006b4200006b4a0000008100009b96320000008d870000007737750000343f0000007586850000910000464000003d770000002f8700003275307b42000040000000773a3f000000a400773f32000000009b3400002e00372f00008d7732468a000037000048810000003f8a00008685000000304295404a8b00003b00000041323a00004000410000463400003d3f4200003b008c0000950000323d8700003d3f8a00008a008b00008100974100003200003b4000813d7b6f000000408a000000483a00003f003a00408a3b0000009e3a00007b00004600860000469687000096753000004600002e8600006f008796404268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x8080120810040000000000000000000, 0x8222a24b341620000000000000000000) :=
  checkBlock 8 7 15 0x770000770000000000940000946b913277656f00004d00004d4000006b00866f00654a00004200004a8c00004200004a00420000940000435165400000004a8a002e000000654a40300000008d65378b000048000040009a4200008a007e00007e008a8765680000000068414600000068004087420000008a00406800004a6b653f85000000008b683a00003a4600004000008e3f000000757700008e40300000003b400000008e00003d007500000000872f16004a4da440308600003f007700000040008b006b3f866f000089008b00008687000094000040009a867500000085460047000026403a00000085390000412e000089008b403f684200004800000000946b2d000000483d000000483d6b3a6f817b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x8080120800442000000000000000000, 0x8222a24b351200000000000000000000) :=
  checkBlock 7 8 12 0x650000008100009049363b0000003b940000498a3c00008500007b8e0000007b3b000085006b0000006f8c00008a4d916500003600003b0000364d3c49248600008a00008500006f8d8100008d730065000085006500007577000043000000730049303900007500654736000037007b8e8c0000480000484e3b000000484e000077000000482d004e008a8d7300000075470000300000303c39490000003b48004765683a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x80801a0800440020000000000000000, 0x8222a24b351202000000000000000000) :=
  checkBlock 8 7 14 0x87000091008700006b8b758600007500004e873a0000008d0087000086a0340000870000750087860000860093480000750087000087007586349600008900008975008700008b00008b3f390000870075862800003700390000869a0000009d8700750000394800860000869a2e00006f0000759e000049000037003900004948a2263a8c940000003700006f399400000049943a00008d006b9a000037000075008d490000936f000000003c75936b86850000004100003f006b8c390000003f00009375862e0000890000899a000094863400006b008500470000008c3a4e1f00009d008b00009147004e777b000000008d75006f0000280000a200858d872b0000874765 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x8080130800440020000000000000000, 0x8222a2cb351202000000000000000000) :=
  checkBlock 6 6 11 0x85008d000089006f000089009675000025003700002849000089000089753b00002d0000283b4d87008600000000a2878c0000870000878c858d2b00000000009e20493a47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0xc080120800440020000000000000000, 0x8222a2db351202000000000000000000) :=
  checkBlock 7 7 14 0x6f0000008c00949e8500008600890000899400008543a200003b00006b85004d36000089000089940000008c868b0000008c859a3f0000430086000000a1899475390047000034008c4e0000850000496b00000089754700008c00414e1f00000089008639000087000000479a8900003b009a862d00008b004e0047004100008b00008b91397500009d000091002e394d77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x8080120800440020000000000000000, 0x8622a2db351202000000000000000000) :=
  checkBlock 8 8 18 0x818b0000870000910087000091006b8b750000750000008775000039969100000087000091009a759d3c7786000081000000432c4e00004e00004e8145000000008c2c4e753a000096000000008d2d39004e0000938975000000344e000033007500000000282d334d004e0047a3000000303a00003ba200000075a2898d870000008d004800008d752b003900008b0000009a898d00009d00008c00003b8900003b00002e334d2b00478700008b00910000008b008c8d0000008b8c004d3300004d0000008d9d8c872b0000008b8d390047752d00008700003b3943000034008c4e77000081000047870000000047368145000000483b00003b8900003a0000003ba2268c8d730000930000004777004d000000003ba28c8d87000048816f94000000899a000000004926001f0039003a949e00004800006b750000366f00006f00008d006b0000366f2829860000006b750000004e9e870000006b75000026004e00004e9e879d00008700008d00009e39006b9a818c85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x8080120800440000000000000000000, 0x8222a24b351202020000000000000000) :=
  checkBlock 7 8 13 0x4e0000750000476500004500005f8d000000772939000073006500006f000047450000476581000094008d0049006585200000008d00473c00000065858c689a00000000757794000000009d2d00493b00858d0000008747007700008b009000858d20370000005f960000410048370000007500458b000075870000007300453f8a0000730000006841000041438a00003b00730000378a9e8c2c4e0000003c8a0041000000007343003b00000039435f8d9a0000008d004500008d493926543a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x8080120800040000000000000000000, 0x8222a24b351600000000000000000000) :=
  checkBlock 7 7 13 0x3b0000007340684a00005f0000004a6800009b00898b0000009d8b5f6585000046000000006540008c0000750036003a004000003a00408a3b8b0000004730000000650073000065283300004700008a6b00006b253040684a4900005f000000373200003b00498a0000007377006b0000370049000000370049308a3b00004900003000370000778a00483b404a8b00007300003a4700008500495f45000000000000004100778a96304a40684e000049000086004d000046000045324e8b0000008a4e00006f490000003a6f650000008b8a000040410000008b8a4e0000009b8b655f8500000049005f8b000047000086003a366f7b54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x8080120800000000000000000000000, 0x8222a24b241240000000000000000000) :=
  checkBlock 8 8 13 0x8a00004e4b5400003e00470000470000004a0047356b910000410000324a65008b00000032474e5100000045000081000037876b5d00006b00009900008b3900470000005c870000004a5c8b7b655400006800004a45008700008a0000005c6b876500004300650000876b4751000047008a000000008c47004a42870000003a00006b4a47005c8100008e005c00009b6f00006f00003a00424100006f4800009400004a00a2009443878c00003a000000003c8e3a4a00008c006f48688d00004800000081970000816f39450000008d42006f0000428700006f005400008b0000688d390000004300684a473a000047008b0000003147876b000000373a00008b00006f8d3948655349 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x8080128180000000000000000000000, 0x8222a243a00000000000000000000000) :=
  checkBlock 8 7 13 0x553b3a0000004d43000089554200003b00003b490000490000490042474e7700008700000000429683437300004700004900007300838d000087960000878e42570000004d2a0000000086734d3a000000733a4e0000590000590040290000008500894b004e3b420000005900790000590000404d875700730000008700494d00000042300000003a3b484e779937000000474800007e00475500000000484a435900004b000049867745000042004a00790000004e497700008a0000008a794d00000000404d7942004e577d00000000869600005500008100837300479a00002d0000877300009600383b370000734d3a0000000000738396000073860000003b370000734d483a4e53000000477b00000000497700003b730000490000594396304d00000049770073000000477b5500005900003b00003b5930000000819600005500732900004383000093000090733b0000734d3a5348000000730096a80000000077005500962642484a5a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x8080128120000000000000000000000, 0x8222a243a80000000000000000000000) :=
  checkBlock 8 7 15 0x4a00004a00888a005b000044004a0000005b443b538700008900005900798777000087008a730000000000424a4d73000000004842770000770000009a008a3c0000004800779d427300000000323c004a73434d00004a0000003000934277594f00004a007e00004877000044004800770083960000003a004d48880081000000004f4d48000000837744000083000000394f482e73538d000053004d00000043534400000053004d00004d00533a3c88000000885300790000003f0000007b533b304f00005373000000004f7b593d0000445b48860000430000430000420049774d000089000049004a00008900004a8a3b0000897b0000870089000048003037000000423049779d000000304800004200008648000095597b434f00004400007b0083480000005b830000004f264888534700005b007b00007b00003b5b8900000043003b00815b8300004f00000043835b48000000004a5b8700004a00897b00008700880089004a83470000000031004f34480047000000430000853b000081484a8300004a000031004f00454800004a330000004a43477b00004500007b00454800003b0000838100003c484a5b5355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x8080128100200000000000000000000, 0x8222a243aa0000000000000000000000) :=
  checkBlock 8 7 14 0x7700007773007d000000444f007d000000860000904e73454d00004300007d4800007700008757007d8d00007b0000875786590000430000310043380000003a3400003a734800008a00008300004d73410000008385000000419d733a00004d000073834300004b0041000000734b000081007300007383483a00432b0000008c4800440077000043880000435700000044480000004a483a0000834373398d000043000043004a7300008c48000083007300008300000048388c7b888600008a00004f000083004d2e880000002e44004500003c0000002e392600002e444f484e0000009e480000814a00004b004800007e818300004a0000344500004800000083814a387b5553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x8080128100000000000000000000000, 0x8222a243aa0200000000000000000000) :=
  checkBlock 8 10 14 0x5b0000428300007b4555004d000045007d5900005b00000073860000590000598d960000008847007700008d008673a200008d00008600000039778d7300550000590055479a00007300550000007b5538000073440000730000732000007344360000440000007329383b3700000045734d3a5300000000484300007b7759000000487b5500000043597d0000430086000000833c00008700003b83905500007300008600003b000000832c73390047430000475b000000008e8c00833400008381003b55380000004f290000008100008c009a733a000077003c00008373398d000000430000444f0000855b3b000087738600000083004f005b344700000087007b8c000000313400007b81835548534a0000004977000000433b4200000096000000930086793b773700000057790000007977497d00007900000032487b00004f00797745000000004957000049774200000079570073000000873b0049773700000077490000570000003b4977797d000000880000408a004273454d0000003d4700003b77007300000034475b000000497700002f00003b490000870081485b7d4a00003b000000839600004788000047302c00000081a10000004d000043004f7b005ba1888a0000000055839600003100348e00004f00470000000081007d4334003c5b21004d4a534e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x8080128080400000000000000000000, 0x8222a243b00000000000000000000000) :=
  checkBlock 8 8 17 0x730000455b00008300280000490000007d315b00004555483e000000903600003e48460000a6004900003f810000375700003f008191000000005b369e00009e7b880000003b0057360000006f0081000043004d5797007b000081917e000087004d007b88380000003488000043006b00007d5b00004d009151000047005b004390304e8a000049003f00003b450000810000859100008588000000008b90854500004d384600000000597b8b00003b8600008300003b00006f00003b00003b00837377290000735100000059550000367347990000930000816b00008100886f859a0000008b7300490000850000518b9e0000880073830000392f0000870085000085830000837336000000997700002d7b00000000889386853b3700008b0000499900454d48000085000000007390839600003b004d860000004d5100003b00009781908a0000000083880073003b370000454d484e3a0000490000004300553083000085004700880000850000494700004d888a4600000049770073000000770073293b00004745000088003b59000049000000906f3b00003a0059838500009800960059000000863a370000003a558300003000373b7b485a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0xc080128080000000000000000000000, 0x8222a243b00400000000000000000000) :=
  checkBlock 8 7 17 0x8a00003b00007900439e0000006f24a2000089754200008a00008e0000450000734700373e4a5b4e00008b000042000000008648355a0000484543000000008b813f5b00000043420000008846004a0000400043423f000077454b59000000404a00003f4b000037890000000040426f004b0000864a830000006f9500004a00009500006f830000834a424300008a0089750000750089004a4b470000008e470000404800004a00004a008800894200004a00004948000000003b38880089000047003b004a874299370000470000000040483aa20000870000488842000000003a4887000048864a3e00004a00004a00890000483800008800894237000088008a004b474500004a0000400000404a34000045004888000096008e0085000083004b0000004b9e48004588426f6b000000434200000000833f000087474248000000484a00000040423f8b00003a00000000880089753a470000483f45590000000087008630000000839600008730424700008b4a00008300004a007547000000007e428700000043423f0000003042003a4759485a000032003e0000008859480000494a5b55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x1008080128080000000000000000000000, 0x8622a243b00400000000000000000000) :=
  checkBlock 7 7 13 0x420000884e0000003a00003a0000005a8b313b0000004e0000933a888300009300830000833f7d51000088556f0000008100420000884b590000006f000040424800004500003e004540000045480000008b374249556b0000008b51000000000030003e95426b0000008a7d00008a00510000008b6b42954049000000888300000000793000518a000088423b4e5700004a00000000384600007d40578a000000008a00008b957d00008b003e6b57000000374500006b00007d006b458a004a4e7900004b0000008159480000870000400000002f3248004500003800002f3e576b49555b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x8080128080000000000000000000000, 0x108622a243b00400000000000000000000) :=
  checkBlock 8 8 12 0x4d6f000000317d5b000049008e0000004d6f000000457d5b884800000049003b77006f00009600006f86510000006f00473b0000470045003b51483a000073000000004d83436f00007300007d4300000043479e00005700006f434da2000091000087a0008e30420000004d0000755b000000008b513a863b000000963a00003d5b734a0000003b8b0000003b51004d6f008100002a570000884600000081404a00005b005700004d005788000057380000004700008b516b0000815b0000004d8b000000510000795b95004d7d57400000007d404a4900006b007d00000047003b0000960079455b750000570000576b0000577d00004d00003b450000577d6f51000000007d495b000000007d81323400008b0000815b00008b00008b3b57309000000034570000007d3200008b007d345b00005b0000003a00004d8b43005b95007d6f884e8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x8080128040400000000000000000000, 0x8222a243b80000000000000000000000) :=
  checkBlock 8 7 11 0x3e4700002800455500460000009600730000003b43004451000073900000000045003b430000003b432630884e8a00000081003b00003b00970000906f45550000009600004936008a00007d83470000008a3b00008c455538000047000000470043830000003e267b000083815500005500007d0055340000552100003100002d550000002d7d00553c000000222d005534374e484a000045004400850000008588000044488600004300008800008900009100893173450000000031433e0000003144497d470000003b4900003b450000007b0000873b490000003f8500008c7b453e000089000089000026003e8c7b004548000000817b000000838b0033960000830085008a9000000034830000347b0081484a555a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x8080128040000000000000000000000, 0x8222a243b80400000000000000000000) :=
  checkBlock 8 8 14 0x47730000003175880000008b8600003f006f004400000000553b4383960000870000003e00004300797d8700007d6f3b49000089000096797300000000458b8600000087008331000000003b83402d000000378300008300754700003700456b349600003400009500003e47310000002d837973484a00004700008800004f00408b0000513259005a0000730000430047380000006f73404a00000079470000790000004f320000007595883c5a0000730055000055380000007d007351404a490000007332005a00000073513500005a470000750051004a380040000000404a0000000045404f8100000000404a9b7300000079475790440000006f51000075008b90004000007d000079007d750000007d00733290000000759500000075327d884700008100734a4e8a0000008a004e005981000000354e57000000407d0000864e0081000000004a3f490000008a4e576b790000002f40004e000000000087006f996b494a0000008b81595585000000404f0000003d4e000000009a44860000484e7389000000003d3e4800000000002d37484e55005a00818300005500005500000000758889008a4e32000049000055008a400000003400003d0045734e484a000000490000738931000048000089880049555a470000008a000000004b9586005500814a8b0000003f55000055004700814a45597b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0xc080128021000000000000000000000, 0x8222a243bc0000000000000000000000) :=
  checkBlock 8 10 13 0x890000839600000000916f434800000032004300830089880000003b0000008988324f0000009b4f420000003d89000089000083008c00893d3b000000009d439b00003d894f3e3000000087004a000089004f304200003000450000003d894f88484700004a00003a0000004f26004a34000045004f88480000003b4900003c4a00008b0089008c0083480000003f48004552330000008c4900003e00484f00008300008c484a6f000000003c4f430000485247530000520042004a00009800960000003588520000484a87000000438800000088420000003d26004335483f00004a003b000000872600003048420000260089000087009700897588470000003300007e00264300750000008c9a8942000000898c4800000042433f4f00004a00003a0000002643884800004a000000898848330000003c003a88475359 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0xc080128020000000000000000000000, 0x8222a243bc1000000000000000000000) :=
  checkBlock 8 7 12 0x48000000484300008800435200008a0000433f4f590000480000480000004f888500730000000096449d0000888500008800484f33000000009d430000006f3b498800000000836f85000000413b770000006f0088853548245300004f00004f0000004543008b004f96480000430000430000005300004543973a52000000264800524f88598600000000003d00753a88520000008889009700009500009589730000003d3e008800000000883e3d9b00003e00002d003d48869d0000008695000000889d00593d00008800000077428c75430000770000009500758c30494f0000890000370043004f29000073000086434400000089002973350000003e8800008873455347 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x1008080128020000000000000000000000, 0x8622a243bc0000000000000000000000) :=
  checkBlock 7 7 12 0x5500004100494f000081004a00008a87000000003b9b4f00860000003700428b00514457590000000033449000009837000000004900483a8c000000443a000048497d6f0000008700493a00007e8b9b0000490098000000590051570000004931009a984400003a00009d00004800493a6f8c00838d000044006f00006f00008c9d4800006f0083888600004800830000004f3b00490000008a4a00004a498700833300008100008c4f0000008c304900003c000081484a6f5553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x20008080128020000000000000000000000, 0x108622a243bc0000000000000000000000) :=
  checkBlock 8 8 14 0x6f5500004f00005500414d49000000553b0000554d530000000079570000537347460000530000000093496f000053008900009b00893573470000007300007d6f53000000435700000089735336000057598d440000490073004f0000815900004a000000524457000044004a530000003b4d00003b00004d49000035008c81007d536f00004a730000008100005257590000a300004a35539b39000000574400000079570000440089733300007d00003a9b000000879b00530000007d6f0073354449470000000043003b534a55900000950000003200558700575900000000002f553c324d0000870000003b6f7d0000004f00573c9500006f000000413200464f4d49000055000000558700008d7d4d5388 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x8080128020000000000000000000000, 0x2108622a243bc0000000000000000000000) :=
  checkBlock 8 8 13 0x883a00004800006f889a000098000059880000005988489600005900487e000049000051007700007d6f0000440000519a360000775943004d0000440000447300000044514900008c00003e00443600007d5943572b0000004400003b48000000599183000044000000919600002500004a2d9d48774300004a004d000000888d91000000888d004d496f0000445186000000004877008300005900006f0000008c30363e8800000000830000417d303e0000002d364457430000870000009d770000009d77368c00000000778d00002d7d43000086000030000043770000466f8d00009a006f00877d31444900008900008800007787008929000087000045894400008900430000438d837347000059004a0000003100593448000049470000000000918743590000008988478300000043003c00484a6f55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x8080128010400000000000000000000, 0x8222a243be0000000000000000000000) :=
  checkBlock 8 8 15 0x8100008d860000000047557b96000085000081550000816b0077a2000000860081970000004597000045770051000047003b26000047444300003f00000088260000887b47559a3a000000000043839600000043779a00007e853a00000081005700888b8a0000007b00343a474600008600550000390037000045553800004f00003a5548000055000000004751008e8c004438000000454300008755000087004f854800005500005500a0380000008343000000258355000045000043008700470091557b48963400004f0000003843004f3900008355814a000055004500390000440055003f38000000875500854800005500008600468500006b00004800007d47000038004700000000992638485587000086004700004500003a0038480047557b9e000000489e00009e008600009e873a8c00004700008685000087003f003c0047000000477b4855838800004f00430000437b00000000448b007b4300008b4f9b00008a00838d000034004a00008c00003f7b4800008300003c4a00007b483855810000008a8d000044008a4600000000390086378b000000388b46850000000038440000837d000000008a383c8d8b435752 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x8080128010000000000000000000000, 0x8222a243be0400000000000000000000) :=
  checkBlock 8 8 13 0x8b0057004b004f00000000406b814a00008800007d0000868b570000008100888b00866b52000000003f9b81000040870000450086004000960000004f8b816b0000003843000000510040388b0000008b9052574400000088004a370000008a00008a81004a00005200420000008a9b81448b4f00000000003387554800000037814a0000370000004237455200004a004500008b003d0000814f9b00003b0088863f000000488600004a4000004f0039420000004a450000003d3f004f9b81446b00004f0000510000004b388b440000380086000000393700000086378b4452578500003a000000008896007e870000753f00000083008e40474200004b00003a00000000a029954a00528600003a000026000000403032008900003f384200520000003a48004f4a558b000043004000003f000047000047773a00004200004839434a000000009a488100003f0000473d000000322f4388520000004a3a0000008900008c00008a008897753a47000032000088523f55457b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x8080128004000000000000000000000, 0x8222a243bf0000000000000000000000) :=
  checkBlock 8 7 15 0x49007900424000000036003e00008d73475300008b00000044538d00004940000000006f3100794900003100008d7353478a000000007985006f490044000000380079490000007d496f470000008d8b0000350000358d73000000477300008600474900004900008a468b000088000039004938433600000041340000833c00008a00472000000000830000834300008a468d8b000039004700008d374900008b004100008d4900008346853831535200000000554d00004400004d88000000003b006b87a000000083007941889600004d8e30000000895540000040854200007d00003b530000000000856f3b230000434400006f4f510000008b440000004d00009b00290051538b00004f49309000003c00004300004d3c53000000510043004653000000417900554d2c8800008b0000008b51002a4d408a0000004f44000000435388524e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x8080128000002000000000000000000, 0x8222a243bf4000000000000000000000) :=
  checkBlock 8 8 13 0x9637000000378e00516b00004d0000968300516f00006b00006b434800008700004b6f00003b004500003b4b38000000868c004d00004e830000006f8c0000258334485300006f00810000006f51490000006b00516f00006b00000097816f5338000000818b00006f49408a0000003b6b00008b00003b6b4e0000008a00873b530042000000003b8c5381000000870000873b530000003b980000530000453b996b498500004b000000876b4900004b000083000089003e3b3c5300004300006b4b00006f810000006b9600003e008c00006b0083961c4200000000758aa800006b003b4b3a000000424700000045006f320000453b6b4900003b00000049436f00003b0083008a8700003b3c00008c4500003b4b533800004b0000008a6b4e00290000890000429900003a0000430000864b4e6f830000004b830000830000833e6b25000000473c00002d003d42008a00003e49003a0000006b370000754b000000893e3d4e3b40000083006b0000816f00003e0000816f260000000000898339340000470000004b0000354396340081265300006b000037530000004753004b3400006f00006f53813a00004000003d3400003d814e487b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x8080128000000000000000000000000, 0x8222a243bf4002000000000000000000) :=
  checkBlock 8 11 17 0x4500000038370000386f0040004549000000458c00003787000000490000383a31004b9900008c00008c004f4200009100450000424f886f00004200400000003230003a4500000088320000343a000000008c2600003a0030386b0075004b420000340000002687004b4240000032003a459900000000002600406b424b6f477b000047004500002900006f00830000006f8c0083858d0000000000007b47006f6b8c008388000000853700008c00336f494b00453a5300002f008900003b3d00002900004948a20000874200003000003a0042400089000000406b006f8a4d000000482900006b00004590000087000000879e7b000043003c003a004d6f888a534e000000003a00894200487b00006b00004900004b00496b7b6f000000008983003a003f4b0000007b0000006b334b884700008100003a00006f0000833f0000008d6f3a2600008700003a3700000037868b388848000000330000470000483738000000003787006f383c9e0000004b3800007b000000009e203a87488c49530000004200000000486b00893a887b0000007b0000006f2900479a340000006f883c00008100006f003c0000473a882c534552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x8080130440000000000000000000000, 0x8222a24ba00000000000000000000000) :=
  checkBlock 8 8 15 0x5a7900000068000079000079754700007d5c4c0000008b00007947540000474c0000002e54000075523800000047460000007d5452000000790052474c000039000036005200004754790000470000004746540052355a90000000474c0000008b870000009487000087395a52684400004f00007900007947000045000087004b3e5c4c498a0000005a0000008143400000900000002590003b8a5c4c00005200000087525a00006800008b005a00688a00004f9432000000008b32540000795240440000005a0000002a43008740000048000087405c4c00006800794f4985000000008a00875a0000003f8500008775400000310000008a005a798700003100007987754700000079008b8a5c4c0000000047796800004000474c0000004b790000404c85000000684b8b000000393800400000008700855a00004148684452000085008b00008b81000079000000005a798a95000095007987470000858600008b008e0000790000458b8a5c547b00000000003b46000000753b44875a00008b00008b7b00000094487500005200005a00003652488139000000873c005200007554000085000085008b0000005a8b7b1f488653 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x80801204c0000000000000000000000, 0x8222a25ba00000000000000000000000) :=
  checkBlock 8 7 13 0x45005100008100008875000088000088000098810000009e8146488553000000814c000000454c492a000000408b00007e0088850000455400000000877d0000436f8800006f00003745480000000048816f2e000000818500007900006f7b88000031007938344e3200004c0000384e0053000000410046389600004e004c00006b0000004e004c003b95793800004e004c9000004100006b51404900007900004e6b000000534100004e6b007938000054004e00003946000079007d00004900534300a24c900000430054408100008700000095790000003e4900546b8b000000510054877d00000000433f4c000087000045465300007d00004c874e6f888a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x80801a0440000000000000000000000, 0x8222a25ba80000000000000000000000) :=
  checkBlock 7 7 13 0x5300008b008100007e00818500000087008600494f7b32000000813600000049000088417b00007b2a00000038003b3f00004941004f00003b000049413c8a400000002a7b00003f004f0000810000497b418a474c00000000430040328a0000004779004b0000983f7b000085530000008a7b0000984800004000440000950000008541947b000043004c0000870000446b408a3f00004453815200004700000093009400868500003c00002f3e0000460000343c417b49000085000049460000494451000000410047008a815200000087390000000048833945000081008685535a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x8080120460000000000000000000000, 0x8222a2dba80000000000000000000000) :=
  checkBlock 7 7 11 0x2f367900000000417e300000810000003b2b32484f000000958100009587000079474c0000000000488139450000000000969348860000004400483b87755300004c000000474c00449600007d00794900004c0000410053819000005200540000007553000075003e54390000004c4947888a000048004f000000484f3200009300004300548a00007986880000000048004f4125000000004852410000003f5200549b3281850000410052000000254c4f000048005232000000004f49480000520000967988860000004900870000004c4800004c00494f9300004c00004c007988752600003d0000883500004c4941477b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x8080120440200000000000000000000, 0x8222a2dbaa0000000000000000000000) :=
  checkBlock 8 7 11 0x430040320000003800007d4032000040392d0000790000384c00598500008b0000000000753854474c0000006f0000404ca200006f863f7b00007900000095877d00007d6f000083000083790000003c384c8500006f0000474c00008b006f2f00004700003f003c4c006f387b4e000000877d00004600484f5300006f004c00002d007d400000008b5900004c00008b59408500006f0000474c0000004841947b00004000007b6f000000009038877d00004300000040436f004c000043008b598544000000474c006f00006f004c850000000047384c006f7b00002d0000006f95480000957b000043004f00008b59859e0000009b85000085006b6f0000957d8a4e0000004f48004e0000437d5381 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x20008080120440000000000000000000000, 0x8222a2dbaa0200000000000000000000) :=
  checkBlock 8 8 14 0x906f0000000085414900000079004143810000000000383f4381900000490000494100004b3e8840000096000087490000003f0079877d4700007d0000884c000000007b007d4c88380000400096000000530000444043810000003100400000960095757d0000009395000095850000957d6f8800004c000038000088537d0000003c8800008100004c88383b0000003b46592587000000884c000000967d40000000408b2f00008b000000009600888e877d000049003b0000962a4c38790000005375008100900000000075534c88000044324f000000799600004549000051009000000046593800408b00003800406f6b4e000000794e00004c380000385100005300008700794e000000790000434c0053877d880000009b850000877d00538154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x8080120440000000000000000000000, 0x2008222a2dbaa0200000000000000000000) :=
  checkBlock 7 9 12 0x814c000000364c49000048008653000086000079003e000000a20048934100000075790000003645480041474c000000857500007981547b00000000000041006b454481000000446b00003c414900004554400000440041000088000075790041470000790081547b2a000000464f006f0000814500008100003b0038000040003e00454f498500006f000000454900864f7b00006f00008b7b54000054000079000083430000797b480000790000797b00007d0000005900007d83988100004549482e00000000876f480000007d790081000000002f4843007988850000006f8800006f487b344e32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x8080130500200000000000000000000, 0x8222a24ba40000000000000000000000) :=
  checkBlock 7 8 13 0x31404300000036003c40810077000000003649857b0000870000438d000000794b00008d008143407d00003c009000000000004d4338368d000000858d000041004d87000000858d0000940000004185260044814300003800000041438d4b000087000041857b404c00000044003c003843000000394800008d00008d7d00814336000044000000438d48000000438d81000048874f530000003300390000364c900000868800485a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x8080130400600000000000000000000, 0x8222a24bb40000000000000000000000) :=
  checkBlock 7 7 10 0x3c0090000043000044003a4939008600004c00008a00393800003c000049004339483600004600008a008688000043000043007e460000370000987e8500008d004300002c00493c86484f00000000854433000000874457004b00008500006f49000037008a440000004b46000000335a442b8d0000004f005a480000007548438600005a00007b4800008143000000487b493968 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0xc080130400200000000000000000000, 0x8222a24bb40400000000000000000000) :=
  checkBlock 7 6 12 0x3900004000005a68000040864d000000006848940000404c00000054403a000000005a689400404400004000003d6f4b8500005a00008500876800008a000068005a874700000086684b0000003c00474c0000485a0000000032005a000041004734869500000000488632005a94683a0000005a000000399e876800008b0000006894874d00005a0068008a474479000038000000868800383c0000004c0000416f380000006f3200006f394836000000008b793900007900004c0086008b364b00008b0000000095323a00008c36000000004b32954186486849 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x8080130400200000000000000000000, 0x8622a24bb40400000000000000000000) :=
  checkBlock 8 8 13 0x4b415400004c00004c006f4b0043880000008b00006f4b540000374f4800004c00000000519c8b860000008b4f00008b43810000004c51004f870000004c9a007d000000514b0000004b4143866f4000004f0000435a6800003200570000775a000000007d87004f000000795a334720000000514700007d54380000008b5700510000430041000000874f513200004300004395007d0000434100003d000043390000003d8b2c575a68000043004f000000345100008a5a6800000051680000480068943200006f00002b5a005100009b000000419b516800008b0000009b51684f8d00006f00008b4f00004c00000033436f000068870000003d33a000008b008700006f414657000000008768006f2b000087335140854400003c0000519000000051000032488b4f00000000396f8d680000510000364c00004f004c880000007939000000007d006f3900007947903638000000004b0036005100005144320000415a6f00004b000041004c3600510000515a77688a0000860000003a8b51000000004341008700488d00008d006f86360000000048448b4f0000480000518a00005100008b488d688549 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x8080120504200000000000000000000, 0x8222a25ba40000000000000000000000) :=
  checkBlock 7 7 10 0x6b000000004038000040419743000000004e9e930000004459000000384e00004e40416b8500004000003c0040008538000000363c00004044797d000000003c007d363800003800000077a04440000000002b004b38310000003543404e4c0000870000003c4e4c003800000000818d383600004c0000384300008600003c000083384e318553 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x8080120404600000000000000000000, 0x8222a25bb40000000000000000000000) :=
  checkBlock 7 6 11 0x39380000004e0000874c00000000432c872d9d00003c0086000000873c0000000083006f9e41384e853100004c000000008c354300004900008c00008a8700003541433938360000007700008141000000003f003697000000362c2d43879d000000009441498d0000004400004e438700000034000000335a448600000031384e418568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x1008080120404200000000000000000000, 0x8222a25bb40400000000000000000000) :=
  checkBlock 8 7 12 0x86000000003c4c3500384000007900410000416f008600000000386b000093008641370000905a5900002f00000041518d000086a000009b00008a8d000000433300004341865a68000000689b00008300003343000000519468410000002f00593d00003700008b2f6b0000006b68003741a0000000330041003f3700004100516f46404400008600004c000079383600004300000044866b684900004400005900004154004c00006f004c2c88000000006b4c8c00004900510000004b462c00004b00467900006f419e000000794c0000516f00004c000079469000006f888a3800000000004326314100000041008a4638000000463800006f4151000026004400384c400000004938006f000041000040003f0000403187510000000041004c388c8a000051004486684e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x8080120404200000000000000000000, 0x108222a25bb40400000000000000000000) :=
  checkBlock 8 7 13 0x4100440000474c0000003647004490000000810044410000008b816b68000000004143000000448b510000444c400000006b0041400044008c684e0000000079474c00007d0000794700004759380000870079000046004c8b00008b7d400000430000434000004000474c6800005a003900004300794700007d00004300006b8b593800006f007900008b00007d7946400000870000006b9b8b00000000338d0087007d3d0000003d8b2c5a68440000004000383c00003846000068006b37000088000044400068430000008d0000003f95778b00004b000077437d794e000000474c0000006f470000003c4c006f4e3800000079004c0000399038360000008c0044410000008b816b68498a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x80801a0400201000000000000000000, 0x8222a25ba44000000000000000000000) :=
  checkBlock 8 7 16 0x8d770000004d00004d00008e323a0000008d32488b6f000093000048008b9e81000000488100004c00008c384e000000488d9a00000048005193000041008b00008b798d86850000004300513200004700000043003f324b0000002d003f00004b003f8e324e3a000000774b0000004b324e410000514400000000003f4e41007d00818c4c8a00004400003d00464800003a000000794b8600000039004b864800003a004f004c47000048449b00003f0000a27900004e0000004e81488c00004b004e8a380000000094792e00008847000000799b380000474c000000007994850000950000003f2e94008c864800000086954b0000000095318c000095009c008c8a00008500000094007932864800008500009500858c4c4e4100004e000000953f8a777b0000006f3a004f000000366f4b000000009a858d007b000000399e81000081464853000000936f0000004891008b8100004d00004e818a00008100008b00866f0000006f9300814800004c0000006f86484e850000860000953800003600008c474c000000006f007994850000004194006f008c864800008a000079864b0000003a8a000085000000009332418648004c4e7b6b00006f0081000000510000798d868500003200003d867b0000007779000085003d414400008c0000859a000000413d86485a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x8080120400201000000000000000000, 0x8222a2dba44000000000000000000000) :=
  checkBlock 8 8 15 0x77006b000085410000474c000047440000000000798a5a4700005a007751000000003a00415a47004e4c900000008541000000006f86412e00006b00000041003a8a5a0000000079987b000087434e4c8800006f000097530000008e8779000000870079435d000000007d6f514700008b006f00008c00877b000000877d00007b0026003c4c5d000000002e3c4c006f000000873c00004b7d5d8e00007d00003c4c000085007d6f8a0000850000417b000000793c00008e005d377d000087008100009300372d00005d0000377b00005d0000377b2e3c4c00008500003a7d6fa24e380000006f0000007e6f3294000081008a4c0000006b8a00008b6f000046007d006f00006f7b005300007d790000435d3900004100790000004d4c5d00004c00538a8d00007d00006b6f0000002b4d00006b6f7b4738000053003c00003d00000000818c4c00004c5d382b0000007d00530046383900007e007b000000435d7d006f00008b513248360000440000008548000000860000007b3d7748448b000000413c00008700810000397b000000818c8d0000008d378548530000000000417b320000007b9b000093418a8800002b007e00002b53485a4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x108080120500200000000000000000000, 0x8222a25ba44001000000000000000000) :=
  checkBlock 8 8 14 0x53004c000000005a414c9000000043007e0000004143004f595a00004f53480000410000007e008a3800007d0032484300000000000000003a38a233934437000093007d0000002f00008541485a4359000093000000003248435a00000043004d4400002948534f8d0000004194009a00007b00949e0000887d000044003800004400384300007900384d0000870026004400004497000000949500000048003ca2000044949e85414c4000003800006b8c007d00007b006b00003500004041434c00004c00410000003c484f530000007b38007d0000004138004f5300007b006b00004000008c3500003c00003c40414300003c0038534c9e00007d0000380000444f538a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x1080801a0400200000000000000000000, 0x8222a25bb44001000000000000000000) :=
  checkBlock 8 7 13 0x4d000000414000003500003548000035873200000000002f3548918c4300000000838741790000008c0000833500000000444e874d435300005300004d6b000000004e4788797b000000443f0000000044943f4000004d008b000000006f943f850000880000464d0047797b00003500002c85000000488b00008c00354339530000000040856b0000380044004d8700000041004c6b0000004137000000009135000047392c43488c0000003848464e9e000097000000445a85000000006f7b41000000003f32005a97000085000085416f43950000004100004e5385000000004e0000000035a24e412c3200004e004700858c005a43870000004d0000946f40008b00004300948500000000412c430000008541000041388c4e6b8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x108080120400600000000000000000000, 0x8222a2dbb44001000000000000000000) :=
  checkBlock 6 7 11 0x9148000000008b3948370000000000353941380000008500913500003839484300005a000090000000004400387d433900000000007d0085432c3c000085384e87310000000041390000008a414e88000031004e4400000044003900008c4e008d0000002644008d004e852d484f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x108080120400200000000000000000000, 0x8222a2dbb44401000000000000000000) :=
  checkBlock 8 7 14 0x8c6b0000404c00000040436f00004c0000004d8b00003500003c0079414c4000004c006f489e000000474c0000430000435938000047003200007900322d00006f009b884000004c006f00009b0000793590000041004600007d54000000372600007d3200463f404400000079004f8b0000007d006f004c005488004043000040000038900000406f6b4e8a00006b0000485a00008b37000000008d4e004400542b00004c00595a0000004e4c0000375a9300004e00000000795400444000009300794e4c006f6b410000008d00007940009b8b0000004000004054416f00004800545a00000038004832000091403f00005400005a5900004c00006f5440440000008c0000008c359b00008c0000540040a0414c0000008700008795416f00000000409b8b0000000054870048416f00004000350000359b00003c00790000486f414c9e00008800408a4e430000004e6b0000440000594e00003a9b8b000048000000938d415a4f850000004e004d00003f856b0000004d2f000085414f0000388b0000790000794d00000044400079414c00008b00009800009495856f00004f00000094480088008a3200004f00008879475a7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x8008080120500200000000000000000000, 0x18222a25ba44001000000000000000000) :=
  checkBlock 7 7 14 0x93006b00000091407b000000004026590000400000003a598d380000380000434e85000000004e873c797d00004300008300003c000093388541000000003f26004d000000009000952685007b4100004b38a000008a3c404c000086000038004300007b00008a87000085383c4e000087000000853a0000002c4e3c484f53000000008300004187594800000085480000004300007d3a009a48598d0000000085007b5948865a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x8008080120400600000000000000000000, 0x18222a25bb44001000000000000000000) :=
  checkBlock 7 8 11 0x3843008600000000009385410000008541873c0000009300008c874100003446384e00004e0043000000754e0000008c4e85410000468e00000000008c410046008a4e85000038000046004c4e4387680000008543000000854e002c41003300004e00460000390046346800003a00003a5a00004e3c00003c0075007b39484f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x800c080120400200000000000000000000, 0x18222a25bb44401000000000000000000) :=
  checkBlock 8 7 13 0x6847000000686b850000000000483d260000005400488c3847000026854c0000868b000086004c0000545a0000009e9168790000000040546b008b00004d0041000048474c00000047910000599b000000a29e83000000593d8e000000483d00004b856b6f000048000048470000930079865a00004f004700410000930000389100754b005a683a00006800006800474000006f00008b59480000008300005a79474c000000318500004c0000003c4c400068792d0000008b590000004c00005a7991009a00004c8e00008b00005a7986260000860068000047593a343f0000008600388b00000000317538000031007947000079414c00004d000041856f00004700009341000085870000000000939d414700404f0000000047a29179684e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x8008080120400200000000000000000000, 0x18622a25bb44401000000000000000000) :=
  checkBlock 8 9 15 0x430000436800004700006f914032005a0000000043879b000000003332430000794d400000006b79472d0000004c43009b0000387900000000322643008b7d0000009500878b0000003c40436f0000000093000043870000879b4100008b3832684e00000093870000548a006800006800000043590000004354410000590000434f325a00005a00005a8700005a9a8c8d0000006f43000037002700007d006f43004f5400000095004c414b0000002b540000330000339543000000384c510000684f2d4000006b00005400008d4800689b0000006b6f00004f000024004f545a0068418600008a006800003200008391000087006f2f0000323800008a00008a689b4000863f00004300000043260000003a00794b38000000310000008754433c0000432c000031002b380000a0008c26414c00007900000029004c438700000079438a7d00003800003851000086000000864393416f00000087000043759e0000009386008a2d684e85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x8080120400200000000000000000000, 0x818222a25ba44001000000000000000000) :=
  checkBlock 7 7 13 0x6f00860000000093006875000068000048000039682c874f5300009000000000005a489b8d8c00000000689b8d00000068005144409a00005a00003f6800005a000093006b684100003a00003a4f000000418d6853868500000000538e870000000041409a8500008b00005300004f5a4800004400004f47000000003f005a798500003f95009341005368867b00005a000039000048534f0079000041005a0000000048004f538d004e8c855d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x8080120520040000000000000000000, 0x8222a24ba40200000000000000000000) :=
  checkBlock 7 7 13 0x68003b0000880079000094812f00008100008700819853000039003d450000300000007b00778a008668003b004d49000049000000008a00008a0086593a8826470000009100000088477b00793a0000870000008c3a47000079000059000047438700858d000000937b862600004900004991000093007e0000432b0000a432810079000000798700867b2f00008d000000933a0000003b937b8677000039000086000086853b0000850039340000008d3b0000868800373a000087000085008194000085000026438d2e534800004300003a00007b00008d81000000887b00007b818c26474c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x8080120420440000000000000000000, 0x8222a24bb40200000000000000000000) :=
  checkBlock 7 9 13 0x9b8a880000000041430000413e882b8d00004900008841390000004d463300002e00003b00498d004d00003700390000008b8d00003a00464d2b8100000043004d877500008100490000009337007e0000332b000037498d00007500009a00003a3700498d0088868500002600008b7700009d0075003e3a7b4800004d0075007700007500009b88000000000033269a48000030003a41858d00004800880000480088003e3a8654000000000000758a9d0000003485498d2e0000490000490033944600008d004d0000004d87750000008d86004985007b4868 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x8080120420040000000000000000000, 0x8222a24bb40600000000000000000000) :=
  checkBlock 8 10 14 0x8d00000000688d9a0000008d4800003d6800004c2e3b0000003b48810000430048008600002b3e0000008d0079009348004332889b0000003d68000000305400683b00007e00908100008700003c930000003d3c000093548a00000043540000430000432b00003d323c0000439a000032005400009a9d00938a000043009a8c8d000000799b000000549b43007500009a93868841000000003446000079410032940000003c4100003b003d00003b7748860000003d00939b000000753e41004600009d003d00008c750000003d007526414c47000000688a000045008a0096000041938800006800480000684600000085000037a448329400008500770000483700000041000032489300008b79888600004100003d00003d939b000088004d00004d9159473a7b00003e00360000007b008a00008a8d884100000000347b88004d000034000000938832413d000039004d000039004d810079000000810079888a00008100003d93004d7b4700004d00002b003e850000003e00003e792b7b00004d0079008500003e7b3d4800000000340046968b00008d003c8a00009300002b00002b3e000051002b3b9b00003d4185000000460041940000002f3a0041000041863d0000000000413a8c3c477b6849 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x8080120400840000200000000000000, 0x8222a24ba60200000000000000000000) :=
  checkBlock 7 7 12 0x4000003b00814e0000400000774e8b00004c0000408a00410000002b3e000000514500000040263e41000040004800009b3e00004e0000403e414c8800009a004c006b0000400000404c00004c459b00009b0000304e0000003e9b4000004e00404c41810000000000302b0000004b4140a03e00008a008d000000978d009d868b0000004b404c658500004e000088009a0000884e000000403e008886a000004d00778b7b000000888700810000459b00000065750088000000489a0000008800008848000065442d000043418c858d000077004800000029004130000037483b00007b8800004500008548658600003e4e53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x8080120400060000200000000000000, 0x8222a24ba60a00000000000000000000) :=
  checkBlock 7 8 12 0x8b0000006b493200004c00002f8b00008b86850000000081003c40000030488b0000000087947500007b886859000041000088680000482f53000086008700008600004c962c0000008768325d000000415300000041530000008c003e534c88000000884c003e4000003e004c0000000096003c2d000029003b5d37003e534800000000865d4000490000750000002f0053875d0000005300002f5d9300005d00530049917b8868a20000750000538800000053880000883e4c00009b003c003e400000005d87000041008d75004000000000394132000000875d00004c2d3c8800003c49688a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x8080120400040000200000000000000, 0x8222a24ba60a20000000000000000000) :=
  checkBlock 8 8 14 0x440032008c006b0000009d658500008100003d0000402900003d00008800004d40007729867b0000008b7b68590000810077004300008d007700000087a4000087773b00007b00007b00393d4900007e00002d8765685d00006500005d3900000075007b8e0000008d850000810000888500680044330000775d2b000000758d000091004977399a0000940000008b940000003b000075442d86770000002b440065007500003b004977000000880049006586850000395d8d37000033000049770000440081000000497739940000440000918100002d6500002d0039006549005d8d00008d0000002d4977864d530000850000008500370000814d4853000000814d5d00008500004153005d000081005d4d000000850000004d4800009d8c008a7753758d00000000007588410000876585000045007700650000007793007b4d5d4000000087000048008193260065474c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x8080120400040000000000000000000, 0x8222a24ba60200000200000000000000) :=
  checkBlock 8 9 13 0x5100810000686500000045006b8b00008b6800008800008b003765854900000040290000298600000086008b96687b00008500002f81007b0043000000870000947b2f00008d770000000094408700008d7765000000940000659187000000003b790043000047598740a2685d000000004845344e00008b0041009000008b65004e00008b7b540000790075008800009044000053003c00003c00448700000000440000433ca153756800000081440000440000008d3b000075003c88410000870000440049775d6832000000403b000036650000684e0000004300004300417500008190000030004600008d8b88000000443b0000002d883c684e5300004e000077004d400000003c4e53000000538800003c65000044003c4e685d4c000075009000004d40004500004c007500004c9000404e0000005100900040440000880000883c003200000090810088000088322f00774e8b00004c004e0000008139360000657500004e9000008d8853548a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x8080120420000000000000000000000, 0x8222a24ba40240000000000000000000) :=
  checkBlock 7 8 11 0x578a000030490000004430000057009b9036000000007700007744300000009ba2903600548d00009b00870000006557007d00000035300000006530360000360000266544438a000087008a0000008796480000007554887b00000081305d4700000085900088000090360000004100498500008500830000778d000083815d9a000000417b00009749000000350041003a4900007d5d9000003a888a5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x8080120400000000000000000000000, 0x8222a24ba60240000000000000000000) :=
  checkBlock 8 9 13 0x49004b00773a000040004300000087967d8a00000049000000499a9b8500008a00460000340000443b3a94000000003a443b00003a00003a888500000035000077443a0000003a388500008b8a4940000000008b00462c000000a0a2853a0000009500778b8a4e5100008100880000004100654b4000000000838841000000404300004b8b00004b0000960077437d8a4e00004b0000008e4100003a3e0000008830479a00004100007547004e8a7b5400000000006b40000000904044006585000000834d0000002683000088008d2a475d9a000000493800007700384e000000870000004e00433f957740000090008d0000008d380077400000000049004095774e8b00000049004e0000002d9000004938404300008d0000964e8b0000005d008d4000008b005100494e777d8a57000000000000906b5785000000810000430083404d5d9a0000000000007b4036a05d00006b003b0085510000810000003ba090008e00000038a0a24e3a0000400000384e00004900004000435d57000000875700000057464e00518b0000004e900000958b0000005d0049570065777d8a5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x8080130140000000000000000000000, 0x8222a24be00000000000000000000000) :=
  checkBlock 8 8 15 0x86000000684347000000003b0085876832000000003b94008587000034000085000000969487400000870043000087407d0000003f810000814700000000853b9400478768570000380048000000943400007b4300007b00007b436847534a00000041680000682a0000000097009538000000000087908c38000000497b004468368a0000530000876800000087682a9439000000007b68000036442a00000087490000853f0000003f44000030854300008700000087354400008100003f8768574a400000008826000036000036688a00008900009588006800000096880000007b009496688a2a00000030870000493600003600005700430000988e308c00000034007d8a684a474c00000043000036003c4c380000440000414c00004300000038874c534800003c000032004c900000450000007b4539489400004100009400008143440000430044990000810000814445000041004a000000850087004590444c000000430000439e8100877d400000004338009900004a450000004338000000007b1f8c485386520000000073008744390000003600897d0000003949004a8700003700000000954336497b4700007d008100000048867b008700004800394452000000850000940000944887390000004a00433c000000528c00684886000000682e00007d007b4347535a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x8080130100200000000000000000000, 0x8222a24be40000000000000000000000) :=
  checkBlock 8 7 14 0x4f00004800005944002b00000048440000004800448d3985000059004400008d484f53000038000088400000004d4000008c484500008800400000004a004439494c000000005986485a0000004d400000404500000041404c4b0000008c000000480000884ca1399700004c00008c8685537b0000008700454f00000038004c49004f000000388a794b770000004c4d00000053388a00004c9500004800004c009d538700004c007900004c004d7b00004c004d004f874000003a0043000000403a0000414399000040004900004000364d004b00008a434c00008a0000430000430048399f00004300003c374d0000430039000087484a0000434f530000000043004c4d365a8d0000004d400000913800000000004d977b4000484500007b00004300004d4a3800007b48530000485a86730000008100873c0000007745004c9000000049454800004b00004b4d0000000091004385334400009400000032857e000048004d8799000000814300734500007300004b850000811d00003800004d004400383700008143a14c4000000000918c3800004300007b00874d40000000498700779900007700007700000043400048977b450000004300007b00734d380000007b00878c4853866b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x8080130100000000000000000000000, 0x8222a24be40200000000000000000000) :=
  checkBlock 8 8 14 0x3f8600320044000043000000773a483b000000003b36284a5a000000008a8100477b00007b5a00004700000098814d00000047000000943f4d87775700003a0000004000773a00004000002800003a373600000028494a3f87000000008a00878c8d000088000000310000003a31379d870000008a3700008a888d3953000000438d00008d003f0000003f958a0000000044364d0000943f873900004d000000484d00009500004a007700944d3f875c5a734c000094000000009425590047400000009679420000008d850000004732403a000000598d00008c0059008600003400003a594742530000008d00876877000000863200000000348c003a8d537300003c00003c4400002800007e853b0086004700004d00003c0044000048000028903b000048438d730000007e850000475300008d00003c004b008d8a008777684a00000042003a3f000000873f77000089530000002d00770000004487730000730043424d00000030734a400000004a530077474c4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0xc0801300c0000000000000000000000, 0x8222a24bf00000000000000000000000) :=
  checkBlock 7 6 12 0x450000400000003f404b004600004b000049003f404855000000494800003087000000874000488e5432000054004c00009600003f00410000004749799538000087888a000043000000898e00794500004000004000005437790087350000008500004027870000850045593f0000004300474000004355000041000047360000435945000045004100555400000085290043004500008a004000008a008e304c3f000054499500004100004b4000000096280000008b964000004000453f48324a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0xc0801300a1000000000000000000000, 0x8222a24bf40000000000000000000000) :=
  checkBlock 6 6 9 0x950000544d000087008648000000478700793700004d00004700004c00473b004d8700798800000086470000003f0047303a0000004c4d00000047304a000046003a54870000860000475479000000323f00544849 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0xc080130091000000000000000000000, 0x8222a24bf60000000000000000000000) :=
  checkBlock 5 5 8 0x96323f0000434740008b00004b0000004b8b0000004a3900004b6b86400000400047004600003a48006b886f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0xc080530081000000000000000000000, 0x8222a24bf70000000000000000000000) :=
  checkBlock 7 5 12 0x4300490000404700005400008942000089000054874a00004900004900404a0000494b00004200002d3a004a480000003b000035483a004a54993700004b00003b870000000049319700008700004388000000873b869637000049003b473e00003a0000003b4a870000003b8742004b000089004000003742484c00004b0000540000004a00004700483a4095860000004a8a00004b0000003748004b94408500008500005400483a886f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0xc080130081000000000000000000000, 0x8222a64bf70000000000000000000000) :=
  checkBlock 8 7 14 0x3e00474900004900006f460000420000883f4c8e00000000424c3f004700003f00003a8800003a00008e32376f48000000460000954987000000003a493e000088003a4c3f000037420000004c88000039790049000000424c3f4b3b000000004d6f00003f4b00008700006f9400006f88483200004c004d00006f0000964c00004c0028303f00006f000000478796000047004d8600004d0000006f333288483a0000490000320000008e0087964c300000003237000000963200370000874c3f0000466f4800000049330000004d6f000033004d47300000004c3f0047482100003200494b42400000000079008742300000004d30003a4800003a004b0000870000956f0021000000374300000033436f000033004721423000008b00008796000043004d8600000047000000008b6f4329004d30984840000037008700008740000000003487330000474042494a00000049004a870000484700004a00004a79000037004a484b00004000004a0000463a8e00004a0000373a486f54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0xc080130080000000000000000000000, 0x8222a24bf41000000000000000000000) :=
  checkBlock 7 9 12 0x4a00490000008a754700008700880000478a5a00008700000048880000000037483b8749000000008e8b00008e00008e3b3a0000865a0000370000370000980079870086304a49540000003b48008800003b0000374a0000003b875a000088006f0047000000893b0000870048005a8b373a0000008e89000040003b0037873f4c0000950000003a4a00004c3b0000004c3b7900003b004a000054003b5a9587000097000000003a005a97540000330000870079304a378b494d73 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x8080130080001000000000000000000, 0x8622a24bf00000000000000000000000) :=
  checkBlock 8 8 13 0x3b870000878a00000030435a00000000008b2f0047400000514a00004a0000880000888b548a0000004a00003700003b8b548a7900000048004c9e0000548a00009500004c00544b00004b00548a970000480000008b543700003a3b87856b550000003b870000004000003b4a8755000000003f8730000048513700004000003000424a00006b000043000000993b6b775100009000002f97000000513b87558b0000003b0000514a3700006b004d77000047000099005100483b000000513b00002a00003b003f304d4a874c000000958b0086000000488b00004c0048873b000000000000955533870079304a5a730000004a870000004a9700004a8785000075008b0000004a3f878a00000087880000008788280000003b304a0000470028460000008b9700008a87855400008b004a00004a4c0000008b0000a100003b5487798a000000008b54870000008b003f32000032003954480000007e00874000003248000000878b546b85555b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x8080130080000000000000000000000, 0x8622a24bf00001000000000000000000) :=
  checkBlock 7 9 13 0x9b00876f00000087550000554600007d00904a00000045004a410000008800002838290000003e00469000883b0000374a874c5b000000860000009500324800000086484a4300008600000040484300004a000046548a00000037480088000088004a8a876b000000005a4600005a4c3b00004800000032484b6f3f55000000004a814c000000008a464a0000954c410000004055004a480000004048000000001e002800462900000090463b8a4c000028000030003b5700008a4c4a870000003700003b574a0000900000000046353b4a4c6b5b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x8080130060400000000000000000000, 0x8222a24bf80000000000000000000000) :=
  checkBlock 7 6 14 0x4600443700007e00003b000000393b4900000098000000899830554a330000000000499b753b0000850000000094283b00000094893190000052983900003147440000860000860047310000860047375400003c000047000089000094853944000047000030550000557e4600000000303b00008a3c554a6887000000998c00000073007b1f6800000087006800006852a400004400007e68003f000000947e0000943787853900004300003100433000008700000045998c00007b00003987682e000044003952470000003f26000000940098897b0000430000438c4a000000873f003c00008700008752000000873f469400007e008785685548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x8080130040400000000000000000000, 0x8222a24bfa0000000000000000000000) :=
  checkBlock 8 8 15 0x6b0000475400003c00000039000075478c88000039684800004c00003e0000008147546b000088000000868e7b0000007e85000047816b489e0000007b4300007b00553f0000470000003e0000443600003e0000313f3b90000036680000940000903b0000448b0000446825390000003e00003b006800553f3935870000474f0000004900448700007b0000498733000000874900446b008600003147548a000087003b00003800007b0043488c00000000344c8700004c4f000000008a4c87380000000037433000007d0030344800007b0000004891870000814368470000006800004600687e0000006800000091688aa70000330000738c0000333b000000378a68893587006b00000000378543000000300034470000340037438c000000438500346848554a000000974500007b00003c450000008a00380068874400008500000094443700008b0000002c8b4c002f000044370000850000388c00443c984839000000006b43380000000075007b0000008b754f1f8c48000000344500007b48688600004800007d0000008c390000456b811d0000870045000000000000590045997b1f8c487547000000460000008a4a87000043004a6b3c000039000000918700009e8b3c00000047000038438c4a000000388c0000003c2f4300003847590000390000004c9e8168485552 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0xc0801b0040000000000000000000000, 0x8222a24bf80400000000000000000000) :=
  checkBlock 7 6 11 0x4600445900002a00002a4100000000488900859a0000003f0087418a3900000089000079889a004a4000002a0000418a00008a4a474c0000460000470085410000470000475a8700008500005a870000868b790000008b9e0000950089a200004787000089450000940000893248000085009500008900004100458a3200008a475a4452 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0xc080130060000000000000000000000, 0x8222a2cbf80400000000000000000000) :=
  checkBlock 7 8 10 0x3f0045440052000000008985548600000048440000430000414900003c0000490031870079754c000000878c0000008841000044483100004100484c00008679544700000037003f48000000003f89484700000000308700004889475400008900003398007900000046874900004700003e000000477e3c87007930000000008c3743484a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0xc080130040000000000000000000000, 0x8222a2cbfa0400000000000000000000) :=
  checkBlock 8 7 15 0x4b474032000000003e8900003e008b998700008a008b7900009500000047877e30000000798700474900007900384b0000000000008e8c8b37430047484a0000000000483e4000550000008900008c88264700003c00008500894000009e882a9a0000004700009435790000000055004795793800888a000000004900290043303f0000790000008a3036000000007536308c47000049008a00009579554a4c00005500430000008a874a00004a004b37000000887900000079008947000000790089473240450000410000000000985537790000009e55873c000000888e000000553c878c4c00007900430000393c00004a480000404c0045445200008e0000449a00004452000000494100004a480000410000443e000048453100004100484c00008800870000004c000030758a9579470000380000008e4b0000384a8b000045000085327900498600000089470000888a0000474a0000470000005200867999000099000000304a00473700005200867987350000008c4a0000878b000047000000873c4a4c49555400003f00400000000089475554000046000043000075004300483f40000054000075940043470000005447554a0000000048004b5400522f000055878b00005200000046323f000054004a0000520000524894474559 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x8080130040001000000000000000000, 0x8622a24bf80400000000000000000000) :=
  checkBlock 8 8 12 0x400045000079680055004c0000680000875500000000403f874c4a00000044004a003b0079870000008b79000000334a007987555a00008b00680000380068550000003900558700004741000000003947730000009439000039007d47000000393b5587794c0000007d9b00009b7500009700004c473800000097008739000079007d0000414c4700007900000087468b0000003b4a4c559000000087550000550079004c4700000087558b0000477d88540000790087000079390000007379470000004a87007955000000419b00007300790087900000870000794788545a8a0000007d32005a0000449a00005a004c0000684f8a000000550068005a4800008a004a4f00000000868a4f798b000000400000440000009b00485a3b394c00004a55000040000044003b3900003c009b540000009b3e4f000000398b003b55798700004a000000404a3e00002f0000874a55000000003b8a55000000908a00798b5400003f00004a874c6b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x8080130040000080000000000000000, 0x8622a24bf80401000000000000000000) :=
  checkBlock 8 8 16 0x8b4f00004c39000000464a000000003b5a394c9400005a4700000047005479000000009b75546b350000007d4b000000758b0000794c3900006b4738000000460000002a87754c0000525a00000087750000005a4a0052430000590052005a94320000000033465400008b005a5200000046005a00003e002800460000285a3b25000000953b5700008700454100008b0087794c3900004c00007d007379004f000000003032546b4790000000872a000087520000875a0000004f4a000087000094455232000000002a874c0000005900328700004300355a523900004c004f476800002a0000575a0000005a0000004f5768335200003f004100004f6800008b005a8c00004f0000544600003f3800004f0052688a0000280000488b004f00006800485200000000598b484b943200004b000000003e5746540000900000900079000000009490873b00002a688a00000000009490873b5a4c000000577900008b59000048008a00008a000059008a9487685239000079004c0000a232000087006b0000284c0000370000417d4b00000000333b8700000037004c3b6b0000007d00683341574a0000009000008b000041008b68870000410087a09e00008b007946000000876800008b00008b4300008768004ca0000079008b000000002f8b243946570000006b3700007d7954524085 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x8080130040000000000000000000000, 0x8622a24bf80401080000000000000000) :=
  checkBlock 8 8 16 0x47000047005938000047680000390047004f0000476800004f75000000683b00000028000000259b383600000000219025000000469041000094793b00009b00009b41683900003e0000003e5700950000793b8800680000009575009400360000005731682a000079000079380000003157684a4700003e000090000088793b00008e0037000057470000973e685587000000793900009000003b68004f89734c00006800004655000079000000003b391a004a000000a22688874c5a00000000553ea2000000684a00004a4c000068004c4f8a00004a0000a200684c000000394c410000005a5500005a4c48000000404c4f8100004f00000048590000940000007d3b006857404a00000000575a3b0000009b003e0000900000889b00943b00688a00000000908a3b5a3900004a404c0000680000680040005a4800000046007900688a00002c5a4c55870000004000004037003e4a00000094000000419b819a004a4c6b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x8080130021400000000000000000000, 0x8222a24bfc0000000000000000000000) :=
  checkBlock 8 7 13 0x3b490073000086000085003a496f28000000860000943700008c00007b8649300000463a00000000004d3700003b004d490046307e9800003a00003b8a88870000006f00003f3a460000490000856f000085007e3a3c00003a000000370000883a3c47000030000000913000857e4600003900003b000047373000000085373c4a876800003000003e460000007b468900000000529d870000878500009a005200003a00003a527b208c00003900370000850099000000000030428737348c000087003c00000000308737284d4a00006f000000009496870000876f9100007b0000876f00006f9a52000052003a00003000340000004294522c00008700003930000043344a8c5900003f00003a910052000087008b7300008d000059876f000000000000968d2237000086528700008900008b497300008100004d876f9400007e008700003a00003a00439100490000008d86526f856848 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x8080130021000000000000000000000, 0x8222a24bfc0400000000000000000000) :=
  checkBlock 8 7 15 0x3b00004d6800000068876f00000079880000794c0000876873000046003b00000043460000374800000043683f004a6f850000860000004a978b00004a0000004c953b8700008d007900003b880000794c0000470000478d5400008d688a00004a005400008d008b00856800000047683a000000918a008500008a4a00548700008b0085486f490000003f00473000000047490052980000950000004d003b49860000003b47000095008c0000009533003a86493000000000004d3b49000000009d00953349307e9800003a008a8887000047790000003f3b00005247000000004d00493b3f000098008800003b49478700794c00006f0000008a304700004c004900008800494d000000593000009b004d8847870000008a0000304d4779540000009687008900004300490000963f320000003237003f004a0000430000883f598c0000470000885900004d4900008b0088000000593f00003747870000004a3700497e3098000037000000799687008b000094890000003f008700003700473a96000000344a00490052943200000043590000006f593a00004752004c8c35487b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x80801b0020200000000000000000000, 0x8222a24bfc1000000000000000000000) :=
  checkBlock 7 7 14 0x6f0000790000863a477b000046000045000086473a00004700468753000000334900570000575900003900875334000000003a4300003a477b000000863200770000008d866f4900003900007b8c00006f008794000073000000396f859a000087008500006f00003a439986534800007b00008900007900005375879400007b00859a000000000037265733003a00005900770057000049000085336f4100005300000059008d6f007700000077439500009b003457330000430000008d6f53000000774395004100008b004300004395573925000043000000338d6f000043008b577d0000008b00733500340000430000434132518a44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x8080130020200000000000000000000, 0x8222a2cbfc1000000000000000000000) :=
  checkBlock 8 9 13 0x5300470000000053000000003331537e8785000000877b4744000041000036470000000073478a540053000087000000436f950000006f005331000041598d00007300000051310000003d33596f32000000493d470000006f005785000000268a47204490000000597b0000007b798600004900005900004d006f49438a00006f00007b4d0000008c00497b474c0000007947006f000086000086008a477b5488000000264400000037005444850000450000006f947e0000006f26000094320054860000003a00007732435900007300000000868c883a0044477b000046000000009d9487000047208c00003a007d000000007d8587006f3900007d4744000039004745000094008600850000440000477b43595348 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x8080130020000000000000000000000, 0x8222a24bfc1200000000000000000000) :=
  checkBlock 8 8 14 0x4d3f00570000004d00007d00774457390000770000960000438a00887b47000000004a4d00790000510000540000793e0000510054304790440000008768000000003d3054477b00008b008700000044007e87000000007e3794004d4800000094872b8d0000440068000000009800304400683187475300004d00000000793094390000790089000030900088470000003f4700004779000000304700379044000037000079004a008700004d88000087008a54477b4c000087003a0000484300470000007e8b000079860000510053000048008d000048000048000048004c3f4d953b000098008600005300004d330079304a879400005400000054323a0000004c43790000540000a200004a00004a543300005479959000003b00004c00549588000086000077004700440000774a95005100008d00003e950086000086533a688a000000008b684d00008b004800008a54320000004a003a00004379950000003a9568000079880000004d003a9587470000008b0097790095004800680000485300003a004a54867b4973 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x8080130010600000000000000000000, 0x8222a24bfe0000000000000000000000) :=
  checkBlock 8 7 13 0x6b4600559e00004f00007b00756b004500005546880000008c00008b57370000007e6b00004f46008d3c0000000000338d375700008739904400000000440055878c000000006f310000873700006f00374a330000008c004a0046556b3c0000860047000037007b006b4300008e0000469e0000007b6b00478c55420000310039006b004300004300004600448d000000878c868b573800008700007b00007d008d873900003900000000943c398785000000862f0047430000008b8500008c86000034003a006f474f000000943c0000008700439446000000006f22003a3c0000003835469e00008100006b007b97000000898e470000002c003c00003442940000473a878c554800009900480000005548810000008d4200008d00008d484f75000000008d0085483900470000008b39004600473700000086000091007547424f00000046003a00008500008b00008b8e8c3948558700004700000086854800004700004648437b000000004787420000003a004648556f68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x8080130010200000000000000000000, 0x8222a24bfe0400000000000000000000) :=
  checkBlock 8 8 15 0x2f3368000087005100001e00324800008700008748688b000043004f000000334000000033403c0054376b000043000000006b8b45320000003100004f4647200000006b7700006b5700000057376f0000430000008b57006f3900006f479038000000000091336f3a00004f000039578b00008700004500004f516f3268000040006800000000003240330000404351000032480000423700008a688b0000940000907d006800000090007e000033008d870000404f37000000398a0000008d8737688b57000000484f00003c0000008b5740376b854400004000003a006b000040004800004000428b4345000048008b00004000003200404500004448970000004843476800000000813d8b0000320047556f7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x8080130010000000000000000000000, 0x8222a24bfe0200000000000000000000) :=
  checkBlock 8 8 15 0x324200003000000000329c86403a00000000403a7e00003a00008d7e87680000006b00006b6f9100008100006f6b9a00003b00008d86000034003a006f474253000000005700008d6f464400006b000048004000005700008d0000430057407e448b850000003c4400002500004300868548534a0000003a0000688b4f00008b6b0000000000001d4232403f000000324047008b0000004095000000004095398b00470000000046429900009500000042006b993500393a4b000040000039883f6f7b00003f0000006b0000816f91000000474b00004f6b0000680081000000354b7b6f9a3a00000000008c7e9e8700006f7b00004b00350047006b00007b00816f9a00002d003500006f00872900000000262833000046380000003f463500006f4b9e00006b0000816f8c91425300000000408b4f0000300000370000408b326b000000003a4b48000047008b000000308b004b006b6f407b00006f0087003000008700373800000087006f914800003700003700007b8e380000006f9a00006f91488c534a000000004a004b9900003b0037876b0000004847008b0000003a0000886b00479900004700000000389900333a4b486f7b5455 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x8080130000000000000000000000000, 0x8222a24bff0000000000000000000000) :=
  checkBlock 8 10 15 0x6840000068007900003b55000000004d004a9500477977000000944000009400558a0000553e00000000400000a339958100000040814f6b854c000000004a94390000774700000051684f000000474600004300008b0079543800004f00000094398b6852000000870000a000008b816b000000816b37390000009a4a40000068004200006f00009a6800003700300000008b006f3346000068004c00006f433b0041000033003b51404a4f000000986f0000009b33008b000087a068000068006f008b00006f4300008b008700006f000051684f2b8d0000004c3800006f00000000948b8a87683900006b004c006f00008b000000878b6b00008700394c000043006b6f980000006f3300009c8b6800006b000033006b6f004c0000000090333700006b269e00000068330000009e7e8b000043007e6f000000339400007e8b000033007e6f004c6b1ea00000004f3300007900008194000000949e7e8b0000007e8b00008b336b006f4640528544000046000000469000008768000068007d8d00004a00428637000000684a0000316f0000310000447e00006800352b0000420000008a684439870000004b0042866b850000008a8b4353 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x8080120181000000000000000000000, 0x8222a25be00000000000000000000000) :=
  checkBlock 8 8 17 0x4a3b005300004a000032004a2f004c00000000344a0000003a0000344a2f00434000003a004a00004a2f4500004a000081404c96000000004c4a3000003d003a4800004200003d4a910000003a45885a4700004200004300009600403b4a00004a00004a474c5700004c000045420000000034884500003a485a538300008300000089450000424c4b00000000493a4c00000000873000834000000049435a4a0000894b47000048000037003a5a00000000345a00474542537b00000000494a5a00003f0000434a0000404c000000003000432f4a5a8300000083005a48003b53730000005742000000830000004342870000832f40470000004300474048000000003b8e4300003b5700000086003b870000003a9683474a0000004b7b00004b3b00004248000000009942870000917b00004248000057000032004285007b4b40370000470000000032427e970000000048880000374900429785000048004a0000004a003a96478300004a00000049320000004789427e00487b4500007e00000049370000490000009683007b45473a00007b004042000000404700000039490040570000470000390000474057834a4c0000480042536b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x8080120180000000000000000000000, 0x8222a25be01000000000000000000000) :=
  checkBlock 8 7 15 0x4a00004a5700004d0000004800000077006b383a3b4e3700000000874300284a5a00000088002800008a5a4d000045000000838100494d00007700003a000000003626a288835a4700007700834b000000008149930000004300408a000043877d0000004d0000434a288300004a00004a009a830000004938000000934d408a77570000000000004836870000360000009e90400000008340963f4d000000870088290000364d00000031968300008100834100003648533a0000004d400000000000434d408700004088a00000008800573100004d4096420000002840000087490000003f3000404300006b00000000873f304d00008e00006b004d3940574a000000000039873f7700008700008737003600004900434a4d5a734c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x80801a0160000000000000000000000, 0x8222a25be80000000000000000000000) :=
  checkBlock 7 7 12 0x873b0047000000832e0000940000003b484300000091430000969483390000440088860000008348008800009400008343814753000000835300470000003c000000002c3f004300458300009481345348000000470053810000004781000000435300893b87000089000000433b00480000002f430000978c00000035003b43873496000000003ba23481834a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x80801a0140000000000000000000000, 0x8222a25bea0000000000000000000000) :=
  checkBlock 8 9 16 0x8300003b00470000305532000000006b88009400440000440088472a00007d000000892e0000873900002a0000813c404100000088007b390055530000003836000000009e870000387d962a478a4c00003b0000003f8a003c0000894f0000009385008700008a00870000009385948900008500008a93000041003b000000288aa2877d0000003ba300004c00434400000089280000819694830000870000418900000000009c28898a000000853344a60000444c0000000033283b0000008a872d00008a85946b57400000008740000038000083008134530000008a7d0000300040830000003b830000870000002d9683409400008700008c00003b93000000009c8a2a0030877d00008c00002a0030968343570000003634000081000049950000877d8a4c4700005700810000003b89004700003c00003b3553870000870000000043003b99004b0000003d40000040004b34482f0000000000952f4000000022403430003b47000000003b437900004700003000534348879600008c000000304791000048000048969481000099008e008700004000430000304797008557830000830087000000004334480000910000003448878396000097490000003c950000350000008730834700008700008583000085893b576b554a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x80801a0101000000000000000000000, 0x8222a25bec0000000000000000000000) :=
  checkBlock 8 7 15 0x48000000003557404a0000004a000000003d4e404f893b000000810000a1884c0000484e0000003800008d340081914a000000374800475a5300003a000000793b4a00000040004300007e854a5700003a00003a4c00002f000081485a0000000095004340000000004300942240340000007943007e004081000081573000008d0079000079403b4a47000000004b0000393c884c0000480000382f4e00000099000039000039349a0000459196000000389600003047000096970094814a000000884700003400814800000045340000893b000081914a5a538300003800830000493a00003a00003a87000088534c00008500830000003a00003c8a408700534e000000993b009700000097405700009700000049004033570000497e85000000003d2f000000433047910000577e8300000038003d00008a0000003d000030432196349100004700008a00004e8e3b000039000097475740874a6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x84801a0100040000000000000000000, 0x8222a25bec1000000000000000000000) :=
  checkBlock 8 7 14 0x4400000079404700004000008c0087943a00000040007e890000960000007996948700005300000049943a8c4200008d0057003a00000087008d4d0000870000007e378d53424c000000897b0000004c390047530000000094408700008d8900000040948e3b00003f00000079408796000000899a00007b0000003000009600943b7b8740420000400000404d000000938a8e490000003b3900002d40574a0000890087000048000079428d00008a008d003a475a00004200003b0000574a40008e00000000488e008c3a00004000004c00409e0000290000002c534c004096420000007b0000570000799600003c8e3b404a8700004900008900578700978a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0xc0801a0100040000000000000000000, 0x8262a25bec1000000000000000000000) :=
  checkBlock 8 7 14 0x3b00000094008696590000002e0000864059470000530000530059000040003d893b00004d493a000000470000404d00003a000032405900538700008c89000000915900008c53000000590000594032899400005900009d8900004700892b864200000039004042004700003a00009100008994420047534c000053003a0000344c0000003c00000025003b2d874d000000003b9d2d89400000002800874d0053000000000048403b32004c899400000000002d4000002d49938a00004300002f0043408700009153474a0000004a0000420000008642000094008a4a400000008529003d3a3b890000002e4200494700008a000000420000002d43880000004588891f3a00003a0000003c87424c530000004400408a00000039883a00000096400000002f3c0000002c2f9e00863a42594e0000003a3b00000091008948590000592b00005900530000890000855342000059000000885900531f3a86000000598700950000530000534300008800008642593a475a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x80801a0100040000000000000000000, 0x8662a25bec1000000000000000000000) :=
  checkBlock 8 8 15 0x4a003b8900590000470000000047933459003b000053000085000032403b3a000000594300000000434047004d000094003a000000940043324059a400000000403b598900003700003943003400003a8c53420000003a004700434d00004700000047883a000037008d00004300008594008d3942534c0000003b4000003a0053000000893b40940000008d53850000000030424d0053000000345347434a000000003d0000003d3a0000008642008a00002d4a409d3b89000043470000003a00402900003a470000008a2f00003a00003a0000009442409d893b59000044004c000000483b3a004a0000860000002c0000473c9e00863a000096008c004300002c394c42534e0000008d53000047000042004a4d0000000097940086420047534300000086430047000053000032960000943b480000890000000037a3893b000047000000263aa44300003b007e000094000094003a8d3900003a4700865342595a87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x80801a0100000000000000000000000, 0x8222a25bec1040000000000000000000) :=
  checkBlock 3 6 4 0x42000000493a47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x8080520140000000000000000000000, 0x8222a2dbe80000000000000000000000) :=
  checkBlock 8 7 13 0x4e00000000898e940000404700004300870000878e4e00003b000057850087000038007e000000005790409a83554a00000000003800403b8a4e00004800000033570043003144523700000085000083474a000044004a004300554e000000003f813100004100004031007344004a52450000008900830036470000850083000000003f810057404400000081007e0096830089472a0000000037260000878100734000000037003f0033a0000000874173005700000089454e4452000000303f00000033284900000000523f73005783000057003f00004900003f570000497e3044000035000000004130968347000000578500004787000057004583554a4c000096008c00000047364c008a00000045550000450048004e81000055735200004e4a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x8080120160400000000000000000000, 0x8222a6dbe80000000000000000000000) :=
  checkBlock 7 9 11 0x3400004700003b00004a005298558100003900000000008a2f28554a7300008a0000438600000000342645550047880000003987008300340081000000908300867344000000002c3b830000008743004400003b0000009183739439000000432200007352000000529400000073943c1f860000430000812e4700008700007b00818c000000000089888300003f5234000047000000008983343f2c4500003c4a5548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x8080120140400000000000000000000, 0x8222a6dbea0000000000000000000000) :=
  checkBlock 8 8 15 0x47008683000000004743263600000047364c0000004700734f00000073390047360000003c88000044004c384e8a000043000000003c93484e00550000553400003800000055433400004e3b000000004c3f00388c000048342c000038000087008c347b000000434e000045003b55000000473f0038000000434e0000455534910000300000344e0000002d38003b5599830000830000870000003448434e7d9600000000488c008300003c9434000036008343000034004300384c00003c004300003b000043003c83344e00007b003b008355810000380048004f00003c00004800000038962c344e00002f000083003c45003b55734a00003600380000000000977b864300000083860000860000374e430000003983004555480000870055004e4c8c000086004e0055000000554c333c0000450048000000004c93440000444f004500003c434e0000007b8c0000003c430000453f835581000048004e000000003f34003c45557352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x8080120140002000000000000000000, 0x8222a6dbe80400000000000000000000) :=
  checkBlock 8 8 14 0x87008900009000007996830000004987000096834700004700007900000000792d4843000000002d434094830000898e4e000047000057890000009f2f0057000000003543000000912f409647003b835500003200007900970000007934474e00003b0000008300893447554500000087410000002a005730004300000043874183000083550000890000008a380000834057000030000000389300000000344300579000000040575530839600008700002d7b49474c000000004400524300004400008a00443b5787000000003f445200008a00350000003c873b00008583000033000000334143004c4457a20000004900004b343800003b0083008a4000000038008a57000043000023579600008700000030438c494c470000008300450000008a2f404b00009700003b8749000000470000473448000081004900000057350000573b96404300000032490047000000403b570000004347000090578300003b0000434700003b490000004000983b5787794e7d00004800340000818900470000008900438100494c00008700003b8900003b00738300003b00470000477b3000003500474c00000043003d83004748555a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x8080120140000000000000000000000, 0x8222a6dbe80402000000000000000000) :=
  checkBlock 7 8 11 0x830045553200004500004500000045797d4800008800007d00007945388a4e00000083004026000057004936000040000040960000380040498a000000898100003088000000890057300000003683000083432600008944400000007d8800004900007d88408a2a4c0000000089814800004855000026000036008981000044004f96000000002d9300002d00000087887d4326494c5a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x8080520101400000000000000000000, 0x8222a2dbec0000000000000000000000) :=
  checkBlock 4 6 10 0x7b000000374b00000000004c9700878c88524800004e0000485245004a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x80c0120101400000000000000000000, 0x8222a6dbec0000000000000000000000) :=
  checkBlock 7 7 10 0x8700008d0099834a0000004f00874a0000008d00994a83480000008d2f00002f30000000000043428d305a00007b0000003100452f83000000814f42489a00004f000081008d420000008339000087424c0000002c00383a000087004f424e0000004f4200485a8800003c004200003c00003c0039004500008c38484a52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x8080120101400000000000000000000, 0x8226a6dbec0000000000000000000000) :=
  checkBlock 8 7 14 0x4e00003b009100524a00000000002688003b4f42004a0000004737000000424f885a00523c00004f00008100005a000029424f37000031520000520000370000850037294f9e0000370000523800000081524a000000854200005a0000374200888d4f8c48000052003f000000883a000000004e00004ea19e8800000000858c883f000000852000004800200089004e00852937424f0000524a4c000000004c9a480000484e00003c0000870000483f81520000000088424e3b0000420052005a00003a0000005200009097268800003a47000000815a00522c484500008d009900004c000000345a0000474c3000003a00420047489a00000038004b45000033004742000038000033970000004300000048009aa72f304700004394819100524a83000083000000884b4e00004a52000000393000008391004e0000004a3352000000810000373b28000000894a00430086300000430083000000003b2d330047004589885a3c000081000081008e52000000383a005200004745004f9e00004200003a5a000042520000898e8c000000384500004543000091003587000000459147834800000000383a00524800003a00009100000029004e398700000087280000918c89424f00004200007e3000004f008100839100524a4c7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x8080120101000000000000000000000, 0x8222a2dbec0400000000000000000000) :=
  checkBlock 8 8 14 0x3200428300004200002f8300896b0000000000792f4083006b003a450000003083008900008326000000267b8a00004000008889007b00007e6b450000003800897b00004000008889830000490000000099888300000048887b456b3a4c00004300004c00897b00000088000088480000884c45835a0000004342000000000095004340342f96000000474300009a00003b0000000079962f47408357000000009a00404383730000910000003b85490000000035003b874300003b5742000000960000004035428700000000342f9183476b00003800004800004800002f30914700003b0000008c91477b00007b0000005200009a005200005290992f837300003800008500832f00476b45000000005200408357000000008140000040002a4900897b00005700008100890000007940573083470000900000857e000087470000390000007e498500000049398757000047000040004757836b4c000049008300003b4f000000477b007300004f0000837386300000474c00002f0091004f00003d47485a4a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x8080120110200000000000000000000, 0x8222a2dbec1000000000000000000000) :=
  checkBlock 8 9 13 0x37004f390000380000008c4f484e53000000008d5a00000000298748534f770000480000454000000040008a374e6b0000003c5a0000004500488500003c000000868338435300004d00004345000000533a007b866b000000395a0000003c005a004e008d48530000480000485a7b4f8800000000404f77000000433800400000404e6b000000407e45007d0000008c3800007e00004e003a3844000000833800002c4843000000008c3a88000000443a0039484f5300008800000035530000774f0000004f53007700004383390000530000002f5343000077007b00534f86485a4200005a00008d0000004137004f4e53000048005a005300005a4f7b0000004d0044000044944000000089400000449e4e0000004100003f940000374e8545000000000085008a38374e536b8100000000403390000000890000383c4485000043870000890000004e000033400000419444856b000000003840000000003c834085337d00003800006b33009400004a3100435357 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x8080120100600000000000000000000, 0x8222a2dbed1000000000000000000000) :=
  checkBlock 8 9 14 0x4f00004f0081000000970057854c33000000002c43008a88000057007e0000579044000000004400833185000000374100004b3a730000008a364338000000880081310000430000350043734a000000007344370085000044434f48000090000042380048000043310000430000004d884c000042004338000085000077730091000043003c0000734b83483600004300484f2b8d0000430000570073440000450000878d00004d4c880000004431000000a14c7300000083734300008300004c73000073438d3800000037004f8d007b00770000003100008c4f87007b008d880000003700433600002c4f0000004300774f5a42000000878c00007700918300004a004400830000424f0000003a7e778d73483900000000004f4d910000004f7b000083992c3a0000006b0088000000573133850000008d7700004a3a73000000977b00420000390000444a73433800000085000039433600002d004300440000392c4f000087004f00779d00000097830000857b8800007e00000036977b7300004f0000008c7b733c00007300000087008c4f425a488600004400000000424f3c8800003c00004431380000002c00008e00774f00000034313800000000819e2c4c8c000031004f3c484e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x8080120100200000000000000000000, 0x8222a2dbed1400000000000000000000) :=
  checkBlock 8 8 16 0x4e40000049004e00004900004994004e480000004e2940990000000032333700003700000000334088004231970000008399734500008100490000000043870000857b9e008300008581000090734000008500000045488c000081000000409e73834e4c0000000000000000000048998c9d3877498631000000732900008100008600437300000000009385339457a04000003f0073000000373357000000430057404e4c0000810049000049480000004185000041810073400000810000404c4e4544000073003d000077000083004300000044798d0000330000447940577d0000004943000073000000448c8300007900732d003c000044003c8d570000004300008500943f6b00003f000041006b43730000003c350000736b57404c4a00008600000086444f000073000000009e883a004e384000006b0049990000003a00398800004e004200004e7344000000777900003a00004f797300007300770036003c42404500008800008879000049777d0000430049000000003736738d00000041007700004a3f7339000000816b0000000098879e008a7300006b00006b4300000081000043879e0000003f4a0000879e7e73a00000006b00733f00433c404c0000004f0039008688000000734544000000778d00394c5a4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x8080120120048000000000000000000, 0x8222a2dbec1200000000000000000000) :=
  checkBlock 5 5 7 0x7700007700004a007773394d0000009596000081004a000026897b007747 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x8080120120040800000000000000000, 0x8222a2dbec1208000000000000000000) :=
  checkBlock 8 8 13 0x73000000343b000000343b7b890000860034770000890000897b0000420079770000003b8900008900437b00009d773a4700004a0000000077004a00798630000089004a94420000007b00739400007b89000000738d772e00007300007b00774700007700738d00860000008d2f00003b007b8900009600007337004977323a4d000077000085870000883a000000424d00003b00004342007339940000000034392e00003a0000283b430000003942850000390000390000373b90770000370000343900000090394d738d000000734d0000772b00003b00883a860000200000004200002f268c3a475300003b00890000003b893a00008800003b0000008c5388968d000000003b008c538d85000089002e000095004d9194000089003a00002f2b00003d00002f0000892e008800943a470000000097883a867b0000008d340000a300008d00003a8c530000867b427759 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x8080120120040000000000000000000, 0x8222a2dbec1208800000000000000000) :=
  checkBlock 7 7 11 0x53004a8d0000899400004a000000738d00943b86000000000000853b5300003b598d000089005900003b53000049009a4a94289800007b0000738d00008d0000897b470000420053004d004a0000590000007b594700002c4d0000003f4d7300004d493a8630000073008d000093007b860000430000438d00000085437b59000000003a42870000002f00003a39590000a100003973438d0000003a7b86530000590049000059004d0000004d3a897b4788 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x8080120100048000000000000000000, 0x8222a2dbee1200000000000000000000) :=
  checkBlock 8 10 15 0x420000003087008a73400000960000897b000093770000007b91000030000000002d957b81404a4700004800400088000040730000002b87420000003a00420000570047938700000047810000390040427b890000004057000040730000400000405736000079000000000044872d40733a000000890000007379872d008d427700000000392c00003c000000733f280000438d30404a4d00003a0000434200004d000043428d00009600008700008789420000008c428d77000073008800007300433600000000893077000077000000008d29734d483a00000000888700004800207b000087942d00007b850000008c480000850000000087489e94282c000000003a870000297b00942d4d4200004d00003c3400008d734a3900007700440000390077900000914a47000088000000003748293a0000000034440043000000009e0098964400438730424e53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x8080120100040000000000000000000, 0x8222a2dbee1208000000000000000000) :=
  checkBlock 8 8 17 0xa20000440000893b874259000000424e000000484e7b00007b00007900008677734d45000059008600003a004d003900003a473000000085007300003b4228000030864400004a000081007b4200004a000037003b4287000047000000004330a14288000000009687004a30444e0000008d7300009600008d3b7700008d00008d4d8800009600007344000085007300008d00004486004e0073773b370000730000870081007329000086440000730000899400008100738d000000772d0044864d2e00008100009a26000081444700004300009d008529007b00007b00870081940000880000598e00778d00007b000077870073860000730000478100008d0000004d3a000000293a59004300940000003b598d3900009e0000003a59444787000000772b002e00008800370000733b000000772d4d0000280000883b2600443a86960000007700000000853787399400003900438d0000390043002c0000854486000044340000850000885900002d0000860000288d882600000024860047443a8c4200000000878e3b00000000853b2500003b003642860000390000282500003942000000918c473400007300003977004700913a4a4853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x8080120100000000000000000000000, 0x8222a2dbec1240000000000000000000) :=
  checkBlock 8 8 16 0x400000000087373b0000008e420000003b77454a004d4e0000008677004400007700483b0000003f2800444a5a000000008300407d0000830040775700008300008a77000000497700007700004881000000009a000033009a45932688835a0000002683007700009300778a000000268300770000930000004440778a2a00000040834a5747000088007b000000494777000000000039943f77000040007d00002b779300007700004a4483574d00000000420000000000958a49380000008d4977393600000000953800003f778a0042404d000000308d00008d77006b00008700830000354d000000836b0000834d3900002c00004928000077004d3044404a00008300003f007700004500008a77000077004a3f394d5a000083000000423600004281370000839100000000003aa28800918c0000004d8783000000003a4d37778d00008800004a00008a979100000042000048004a7ba100008800916b87000000004a31918300008300008737000083919400008700004a00578300778d3953000000003a408300440000008396008a0000000088968a31534e734c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x80801200d0000000000000000000000, 0x8222a25bf00000000000000000000000) :=
  checkBlock 7 6 14 0x8100960000003491004b320000814a00000055006b404600007d00007d4800008a46000048004a818500008a004000000045006f328800004b00006f00006f00008100003345006f403f480000870000006f48810000888a4655000000006f4881540000004740004500004600006f403f000045003034000048008a0000006f40000041463f814a7b00004500003138000000812e4800009000007d880000008b320047000088468700000000818b32000000003b378b45000075466b8a0000484a4e000000008154004846000034000000884500004e38468a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x80805200c0000000000000000000000, 0x8222a25bf10000000000000000000000) :=
  checkBlock 8 8 15 0x30004095000034000034430000454000000040574a5100008100003b4a000035000035008300864a578500000000008751324000000000875100578b4a0045000000870055003b4a4c00000000453f2a00003f4a00000048004a970087550000008b9700875400004c003000004c003e2a00008b5400003500864a57850000003200574a000000513b00003f3240000000002800004a55850079570000008751000000004000004a558500799557993e0045000097003f00004a5700004a0000813290000000007500553240000000543b4a2100000000519500004055004657798b8a4900000000498500004345480000000085816f2e0000000079450000498b7500008b0000344551000032380000008132908a00000087980000818a0000003b0000350045439634000043484a4e0000850000006f8100000048283e000091469e0000810000283e0000544e00004500005488468a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x80801200c0002000000000000000000, 0x8222a65bf10000000000000000000000) :=
  checkBlock 7 8 12 0x955700002800414c00900000900000003b4c00573340000041000035004100865785000000874c00004c00004b344700008e00000043404800540000433f830000480000898a0000470000850083413f8100004c000000553e004c4700003f0000004795350000475589737b0000000073574700004c4100000087000041547d320000470000870040863b4900000000733290000000003543003b328a00003e00793400000000853b32484e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x80801200c0000000000000000000000, 0x8222a65bf10002000000000000000000) :=
  checkBlock 8 9 14 0x41570000005441970000810083003e0000514c00460000370000886f0000003b2f00003b6f3e000000919e4648008e530000009446000046004c4100008600005700004c0000007d54574185492a000000410045007d49000087006f000054897b000048000087510000357b000041004500008700547d4900007900007d850000006f7d0000837b0000438700004300000043340037450000877d7988000000453100004579380000003e830000497d000000797d45000095004500006f0000497900004943853b000083007d2e484ea23200006f005100009100007d2a4c007b00008b000000575400357d490000004e900000009b00004e957d880000000088537b00004c00004000464900537d338e00008100003b5700004c00003b57006f0000497d33000000364c0000400049460000470000464c004900004c00007d544e005381900000004e47000047000000004e43329900004e957d00004c00460000002800469e54003b538887000000004551004600007b00007b45003b4c3f000000955700870000547d00007b003b004b4c490000810000853e0000008788465341000000570000578b0000004c0081477b9500009500570000570000578b000057005487497d798a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x8080120081400000000000000000000, 0x8222a25bf40000000000000000000000) :=
  checkBlock 8 7 13 0x3f000000453a00007b8a46000000467b00004c300000880000887b00003a463842000046003a00000000837b880000884600000000897b37008875420000003346000046425a0000005a37000094340000883a00003a00003a0000470000883a38420000425a46598700004600006f00006f00838d3a00007300295a000046003a00007b00835a450000008100000000948700002900355a3a00000094350000353a464291000000870000816f3a00000000433800002c3546429e00003a00000038464200000000434642000000984200885a8783594800000046480000468a0000006f483a000047000000388a4600008500473a0000008b290000850000887b00003800344b9700007b470000856f424500008800003a00003a003845004b460000007b87008500008b00004687000087007e8500009100887b290000960000004835469e42596b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0xc0801200a1000000000000000000000, 0x8222a25bf40400000000000000000000) :=
  checkBlock 7 7 14 0x424d6f008a008600004d00590000596f000098008a00003f003a5947910000004d3f000086003a4749000000004d3a5400000000734d3300470000004c333500004200004d37000047000000334a003a4d49863000000000434a000000493b4c0000003b4200000042370000004795490000490073284a000000493b4c7e30980000830000835400004600475988870000008800000000493086000000493a544d430000000095498600000054918847790000003f590000370000913f8300004300004700439100004237004900004d0000420088593f9800003f00004c470000544d00000046420000886f0000463f593548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0xc080120091000000000000000000000, 0x8222a25bf60400000000000000000000) :=
  checkBlock 7 9 12 0x47403a00000040474a960000000000359100008340874300003a0000008340483f000043000075000048434047420000004200000096429100400099950000004042000000004d00324042483f8b000048004b00004200886b000000003342400000753a4700003a00460000330040003a483f45000042004b0000004600003f423991000086008a00340000003f007e8b00864200003f008a81400000004b00003991000000003f4d304042000054888e00008b00003f460000a2008b8100003f00400000464200004d00463a8848000040000000003a32884800004000884500004600000000469188424b6b6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0xc080520081000000000000000000000, 0x8222a25bf70400000000000000000000) :=
  checkBlock 8 7 14 0x54478a00000045340000008947005400403b4a000000008e00834a34000000480087964c000000a04a000000009d897e008e3200000000328e4a00430000a04721404200004b00004a00005400005400484a87008a960000006f4800004b8a8800004300004047000096000031008e000000a0471d0096993700004b0000484a3e000088000096370000004a370000333b874c00000000009e3191880000009e88856f42350000005400423700004600470000993b00004c0047006f458800004c0000860045470000470054910000004600009e007596420045000075004654882a00000047005438000042480000470000003748004799000048003b4c00004800546f883500006f0000a0003854003b0000a042403a00004b00004a4c0000009479000094850000004b0000889832973700000043000000009543304a420000003254003b378700000087003e9500004a544749 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0xc080120081000000000000000000000, 0x8222a65bf70400000000000000000000) :=
  checkBlock 8 8 14 0x46003a003f0000453800003000004a004c42003f00004c005400004c3f28004b400000330087490000000000464248000042000040954c3f0000334b00000040330000404c00000000424a004c8773000037003f4b3b890000420000006f400000000091008e6f404243000040000040990000009143000000004888918e6f3a000089000043790000000042404a870000008e8900853f3b830000810000544900008100008a0000542b00004000484c00008a6f959d0000000000293a990000007e956f400000000000304a0000833a409648000000484a544300008a000049870089750000004c890000006f423f4b47000000304200003a00424c00003b000000002c4c87003200006f0000834c00473a3f00000043006f35000000838700007e6f0000006f3a473042000000004c006f423f00003a474800006f4b40000030004900000040438700004b3700000030003a00004b48406f4a0000000038400048320000008b43000000334937006f3a00007300494a544d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x8080120081000000000000000000000, 0x8622a25bf40400000000000000000000) :=
  checkBlock 8 8 14 0x5a880000003b0000003d8b4d2a40875700000046340000005a000046599b81000000434d00004d004659876f000088000000543b000075008642000090000000424c870000004300003745970000488799000048004c000031466f886b000088000083008757006f3f850000005a00790000008a0054870000004a87008a790000008a0054330000005a8a79954d57000087005a0000874c0000870000004a574c0000004a003b305a4700005a00003a4c00005700004200003f00473a4c400000005700008d00003b8700570000003b87285a300000404200000040574c4a4d7300007900000075450000003b004a4c3700578b000000003a4700005132400000300000405700004051000057374a87000000570000470000003a88540000004740519987000000003e579500977900003700004a004000548700004057000000007554370000548700007957380000400057518b8a00009000004200003b4c8700009000008795570000570045000032370000008b7e0000310045004b75420000005700403e004a4c9700008a000090970000003e8a0000908b5779856b49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x80c0120080001000000000000000000, 0x8222a25bf41000000000000000000000) :=
  checkBlock 8 8 15 0x3d3f770000546b0000003b514a000000954a000054380000488e87000041000047540000873b880000000043003b7700004a578700007700004d0000770000304d4a87000087863700004800400000006b405100007700004e00003d4800404d3a0000005795000000950035574000000087003f434d4200006b0000773b0000460042570000003a00003a3f0057300000403d000040424d4a8b0000003b000048000047003f404d3a00004000410000484d4200006b000028570000002a40000043003f00003300003f5728304d4a4c0000000086003b30470000003a4c0000280000873d00003a4c48000000003700004300572f0000009587283300008700794c304a4d5a9400004c00004a000000a1873b00004800870000004a874300004800003a5400000087304a3700000000284a333f8b000000003f3a004240000000428700000028333f4a4c00004c0000003a334800004c00000000a086002833000079000096874c304a00003a00003a430086545a4d7b0000810000000051435a00003a00003a0000515a99778d000000008d3a48005a00005a00007b3a544d53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x80c0120080000000000000000000000, 0x8222a25bf41001000000000000000000) :=
  checkBlock 8 10 14 0x48370000404a000000004a958b00886f00004a00000048947e5a0000003b48004a00008b00886f005a3a4d000057006f4e00003e000041006b36000041006b5400000089006b0000362e944800003800003b0000293500003b3700003b4d48000054000035004d000089370000000083004d369491000083000083916f489a3a000000009e7b3a00003700000000003500008b4d879e3691000000879e008e0000980000814d3b7b3800003b0000004d009a8e003b3a00004d00008300006f4d008b36003b9448420000880000900000364d8700003f003b000000890000898d3b003e0000877b3a00000089008d00423b94485a5300000000378300006b00006b83913a00000000003b008396513042000042000000003f9600008800004096a23a00004000003600409e0000409600004846420000003000008700893f374a00008800003f3b0000370000373f00000000968737304a5a4d7b0000000048778700000090770000007b003e373b8900004800000036482935000000464e0000008e893700008300008391948d00009600460000002e3f00483b000048364d00000046004b48000000433000008300350000464d48910000300000003794007e483600000030004887000000468e890000008789004300948d00003000884d3b42534c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x8080120080000000000000000000000, 0x8226a25bf41000000000000000000000) :=
  checkBlock 7 8 11 0x4a005a00005a00004200008a88873500003a005a00008875474d7b000047000000483700004a870000478a770000006b00004a3b00003b870000288a7751000000003e8a7700000000903e856b00003e00002a008a4700002a0042008a4d400000006b280000404d4a570000004d7700000047004d4a575a49000000005742000038a2a0000057464e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x80801a0040400000000000000000000, 0x8222a25bf80000000000000000000000) :=
  checkBlock 8 8 12 0x4700003900418a00006b4a000047000038004c39007352000000880000460000462c73870000460052415a000044005a0000006f5a4900000000878a4c0000004c8700008781520000008743008b5a00005a00005a0000004400489e528194390000000048435a008886850000008500440048004f5a0000006f3352000000004400349a5a0000340073528600000000894f5a000000484f00002c00486f5239000000485a00003152474500006b000073003c480000008700004900818a3300008500736b0000000094468e0000856b45000043008500004300004500819134484a000083006b000000393f87000000393f00000039000091389e4881000000483900003f00483873520000000085493c00005200004300000000833f2c94007e4600000000433730003c4a870000830087000087000089733f003c000000811f000000000087962c3f46000087529400008185485a55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0xc0801a0040000000000000000000000, 0x8222a25bf80400000000000000000000) :=
  checkBlock 8 9 12 0x4b00004b40000000460086495a4f00002a000046000000738a3e39000049000073870000490000493c8a404c000000978a0000006f8500008a00793f94000000398700004f7973520000000086414f000000393f0000950000003f4c00004594415281000041000052000087000088404c35000000008a354c0000440000003f4a414f94000000444f005286738900000000000088419a390000000079889a00003f4a404c0000370000863f000000944400008c00880044418152830000008a00005a4900444f00002a000049003e8a0000494a4c00008a00004173520000002a004a4c00000044815283470000002d4f0000430000004300858700004100404f3f0000008b6f00450000008994480000000089480041943f815259 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x80801a0040001000000000000000000, 0x8622a25bf80400000000000000000000) :=
  checkBlock 7 7 13 0x795a0000000040003f4a6b8b00000055000041006b574a00004700575a810000a1000000516b7300000000306b00470055578100000000358b000093410047577d00007d0000003800000035574a7d33000000473f0000003c6f7d414c00007d0000007d47410000734f5a8a000000003f0000465a4f00008a00930000435a5700005a000000009b9a2800004443005a5700008a000000867e9a97954100000000939a004a00004a00418a407d00007e0000006f2f550000007e3e4c0000003f9b0000003c4c000000948a0000003300004f2d28008a93574000006f00450000000095998a000040003c7e57554a6b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x80801a0040000080000000000000000, 0x8622a25bf80401000000000000000000) :=
  checkBlock 8 11 13 0x6b00950000004a3d870000477d00000051870000477d3b0000008700004500004a3f414c0000870045003f00004500004187003f320000415a528100000000a66b5100004b000000348951940000005194400000875a005200004f00003f410000410089350000008941004f454c730000003300417d00002800433500000047950000877d4c00000041950000408b00007d4c520000410047000086004a0052355a5700000000004a9541006b4c00009400000000943f6b8a5200003900007d8a00007d00007e004333000000280033004c3b6b00007e0030000000288a9400002a0030434100000035003b33004f0000330035000035000087339441514a00004000006b4c0000005140008300000041406b9400000000416b94009a0000008b6b86a0520000008651000000419400008b0000434186525a5785 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x80801a0040000000000000000000000, 0x8622a25bf80401080000000000000000) :=
  checkBlock 8 9 13 0x73004f004700007300009500008b7d0033000000872d0000009c009489356b57000000002d6b574f4000007d0000004a005500473c8e000057003b00004a7d00003c478700008900470000006f81000095873941000000003e39004a414f4c000000008e00004300004755a28700004300407d3200003800004032000043004700942e000047000095413981000041004700557300006b008b00004700004a40004c1e000047000055380000874c8c5752000051004f0000430000359400474a000086000087550000414f00003152340000550000414f3c5a00008a00004c00000000438755595200008a008600003b555a000000003941006b4c0000940059000000946b8a520000000039525955810000003e4f0052000055000000878a3b4c00000033004f3b00008a003b6b00006b003b350000008735514a5785 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x108080120050000000000000000000000, 0x8222a2dbf80000000000000000000000) :=
  checkBlock 8 8 14 0x3800400000430000007d43005538000000558b00006f9540520000430000436b004a0000000043526b450000006b528b8500009b00000090526f00006f00477d00000000003f8b00004694520054902a000054000000007d8b52000000455200543200008b469040000000435200004a000052944500004f0000529b8b8544000052000000483d00894f000040005255000000003f5294000000553f48000047003f954500004a0052000000415294000046004a000032004a0000953f48556f7b00004500004547000000524f00000000444052004a6b0000003f480000400000483f6b4500003400520000408a6f9400004800009340007b0000006f3f000085870000400048002f4f00000000373f3d004500850000850045003d486b5200007d00009b4f000000403f00906b8a8b00003f000000003f398b00003f6f8700005200003f45000000002c9e520000957b6f48554e00004600004700004743005548000047000000394f00008b00456b4e8a00007d0000000000454883344e0000008348554a0000002b4800003c006b00003c00003c46484500008500003800000038464800003800448a4e8b00004100450047430000009e88004a0000830033380000460000003f463c00007b00878c0000002d3f004700878348555253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x8008080120050000000000000000000000, 0x18222a2dbf80000000000000000000000) :=
  checkBlock 8 7 12 0x5300007d000000916f7b3200008a0053540000007d4800006f000075006f310000450000876f553400007b007d00007d6f00004000003238002587000000956f008b4f8a4e0000004300004300553c00002600006f3300003200006f916b004f4000007500008755850000000032008955450000860000860000003848559e6f7b3f0000870000870089750000470000009587757d0000546f0000750000877b00004000007b38004f8a00006f004f868b00006f000000007b4045006f8e00000039002c400000370000396f38870000003f450000003f8b000000389e7b6f48554e0000470000433f0000470000008e83464e00008700008b0055000000758b00003f55384e0000380000384e4648000055000000378700000048558b00003700860055754e00007d00004e55343c5352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x8080120050000000000000000000000, 0x818222a2dbf80000000000000000000000) :=
  checkBlock 8 7 14 0x344800003800408a4e00000000345100750000006f510075384400005500000000332f0075403f00009500000039004000008b00453f325500004100000055008347008b4000008b3f4a480000320000443800000075444b00000043000075470000008343554a000032004a45000044000040000086444a8b48347b000086000000518a540000004f48000000554638000055004700003851000044000047000083554348344a530000000087007b3100000045253438000000877d480000750000008b756b0000004675388a00000075003d48000000758b0030007d009500000037003f00552c00003f48834000003700008700007b00472c000045008a6b38000037007d00007b4f400000004500002d5347003d00004f4048344a4e96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x8080520040400000000000000000000, 0x8222a2dbf90000000000000000000000) :=
  checkBlock 7 10 11 0x4300008c004975000000850047984500008900008545550000850000008c754700554c000081000097850000450000009388754754000000444f00000096490000008b4f0045810073000000479e88548a00004e4a0000850000450043750000004c75470000003c480000002c3c45550000008b4e00004f00009b6f0047004e458100000089557352 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x8080520040020000000000000000000, 0x8222a2dbf90400000000000000000000) :=
  checkBlock 8 8 13 0x3b480000004845000000480000489445472e00000079003e0000448b750000465100004f0089000000558c5490000032000073005700000045324700000000734532349038000044408a00006f0000468b000000480000408a8b4f00004800008a8945000045004c7300003800008500000000009e2435378b0000354c00003d464057000081004f004c000032000073484547520000008b49008a000000834300000049328e0000908a540000450055000000470000453b96430085480000004300379600008a3c000000008b8e320000008600006f8ba80000839096008500006f000000738e328a3800003c000000a38b00005100000083305500459996483400000000870073990000003e85005500003544570000005500940000008b856f3b86a00000006f8a00008b8300005500006f243b3c404a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x8080520040001000000000000000000, 0x8222a2dbf90420000000000000000000) :=
  checkBlock 8 8 13 0x2e454f0041004c0000003c00004f5100005700003290007e4000003c0057558b004500003b000087003b550000003c00007e2830003b000000285744404c4a00004500000000939b793e0000003240550000004000005700004855260044000040419a4c00004500004500008b6f32000079004c000044003200866f415400006f00540000008b54000000445738860000003b003f4c0000003e004c9a000000309479000030445740000087006f004500000097008700003c6f99000087003b4c5400004c0000409a007957554a8500004500004700550000510046443000008b008600000079475700008b00570000006f51000079730000002a3e579055380000003b470000875100000085005500792300445700000046573e00008100850043000051556f0000008b006f00735100003e004457904000000087007947000095009b00000057904a55000000753900900000380000903000860000870057554a8b0045548a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x8080520040000000000000000000000, 0x8222a2dbf90421000000000000000000) :=
  checkBlock 8 9 12 0x4700005738000000735100008b00008b3b57400000004700006f000073324a3800003100002d7900006f000073324a405200000000399a4c00004c520000006f00404a00003b0000004f3941004a4c000000459400004c4a528100000000899a4c00000030008300008b3b00008a008300008b004c3b35404a57850000006f000000003f457351320000009b51000028574000003800400045000000329000406f0000457300004f00003d006f4057520000810000008b355700000079004700003100794045735400008b000079008b4500004000394c00004a008b0000430000408b520000394c8700004a005400008b00004640526f0000008b00006f008b943200003d00008a00003f5200008a000052934145404f00003e0000008679008b8a0000007e394c0000006f004f0000004c008a3000006f00330000284c3b35404a00000079860000006f4100003300004600416f000000893700468b3d4052578544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x8080120060400000000000000000000, 0x8222a6dbf90000000000000000000000) :=
  checkBlock 8 9 14 0x856f4900004a007e00003b004a0000004a5500004a003b754933870000004730000047000047878841000049000088860000003b49390000470000888c4500000086004788000047000000393b94008b49754f00007d00008b750000007d97006f49000049000000000052982c81390000497d0000980000000036949b004349758700003b007d0000399000460000455241440000004f81008300009b00006f4985000087750000003700003b4f00877500003f0000008b9b4f000000878800006f00000000528c4f9b8198853900000000529475008500004f00008885000000940000498b3b000088003e003b4f751f860000430000753000008300004581000083732e00000039450075524700000087008930000049007b00000000883f2634000000003f2688528c00000000833f003c260000833e000000524700008c000000000046941f34833f2c450000730000818c000047000081378300003c0000003c000081378328984a554800004f000087350000004100004448430000004f9a9b850000480000758786000000887500000044450000447d3100000000837d4100007548434754 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x8080120040600000000000000000000, 0x8222a6dbfb0000000000000000000000) :=
  checkBlock 7 9 12 0x3c00003f4100004e7d0000003c7b00470000002c000047387b003c48550000004c008500004c758c000000007b8c758600004c007d000000434875473600008a000000006f855500000055268e00000055470000466f2c484500003c008b4f0000004e4c0000939400004e00004100480000008b484f399b0000006f9400003900003c444f000047004e00004f00004e460000393c980000003c00469800439a48450000004c4100480000484e7d000089004a000000006f00392c45000039007b8c00003f00390000394500003f009794000097009f7b00009487834855810000410000003c000000348c7b4800000045484a5573 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x8080120040402000000000000000000, 0x8222a6dbfb0200000000000000000000) :=
  checkBlock 8 8 12 0x8c87004f0038000085480000730000000081435400007d000049754c87004f00008300007b008a00007d8387380000007d310000814300007500003c453448470000540000003c3100438700000081000030003c3b8b0000003b7d3100000047000083303700008c81003b4348000000754f00000000967d000044003b8b873800000087000037008775a300007d00750000007b2d8100738c00007d00753c48344e0000003b3c000000990000497b3c0000007345004e388e0000730000893000380000002c3000007e3e9800003400384e870000000045897300008100000081008947738c0000450000450000454334008100000034477383000000430000917b83003c00003e00008b7b008100738c0000370081007328984855 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x8080120040400000000000000000000, 0x8222a6dbfb0202000000000000000000) :=
  checkBlock 8 10 13 0x470000490000009630900000003647888e00004c00004c33004100000088830045000081008c00000088008143837d475400000000008c6f26850000859b0000830089008e860000310000008883009e7d000000004c7b8e7547000000472f00008500006f00819e008c009c000030003c003e4645554800003b000088000038350000880000887d00009000887500353b8700008800444f00007d0000883600004e00006f393b00003900553300000081004e007590000000437d0000393b8800005500008836000000005539883b000000553b3335870000470000393b410000008c009b39000039009b8800004e00470000000089873b39754f4c000047000047004e003600754f00000037000036474138000000870000454f810000817390000000879b0000007d47000046004f4e9e0000004f4e3b88548a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0xc080120040002000000000000000000, 0x8222a6dbf90400000000000000000000) :=
  checkBlock 8 8 13 0x5a00007900005a00734886000099004c00003000446f40000000874c0000430000004086792f000045000048300000484e34000000004c5a3000004e93008a81000000408a00860000404100005a4f4900004800300000008a000086793e0000485a2f000000304c0000400000364c005a8a00869373470000004e00004e4f3d00004041000048004f00005a00005a3da34700004e005500003100000000444f943d3700004000540000008c314e000047553e00003f00003000005448474500003f00005447000047554c00004f000000558735000000354700553000003d0047485a73890000450000937900003700869900003d000030994000000000370000454e48435500004700554c0000410000430000434500003000454e005a48340000003f47007900000055485a8183 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x8080120040022000000000000000000, 0x8622a6dbf90400000000000000000000) :=
  checkBlock 8 9 14 0x7900003b57008a00007d0087000049000083008a4779540000003f2f0000003f83000031877d00000095870000870079004383470000860000750086963b0000003d3b000031003d477300854800008a0000004f0037964400003b0000890000859037000000890000738a328e0000860000839000008e00858c2c00008600850000008a000000738a8e32000083969079380000000037a38b000086003c00008700002d00009555004583000000007d373b0047a396000000893d00557399008548340000300000436f00000043354400000000868b57000030447900000075990085480000003e4900006f0000002d5157854f00000057009400003d00854fa000008b0029000048004f3b3c8900000000002f0035559600858b000000730000480057863c00000000005535578b0000558700000043350000915500907900003d0000002f79550000002f2d003b3f489699830000870000890000004896004987a20000008e0000004900002c004831230000314496874300000000a04487790000000090795785008a7d40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x8080120040003000000000000000000, 0x8622a6dbf90420000000000000000000) :=
  checkBlock 7 8 14 0x8b00875a004c000055004f300000870000754f004c4000004c005a410000005587005a0000414c0000550000414c40470000005a33000040007900733f0087000000403e005a4f00000054900000006f57404100008100005a4f000000005773790000007357004f000000000055737957993e0000000093005773794c000041004f5a95470000008e54000041470000510000790000464457407d8a0000004f9a00009300003e4f7900004c00005a3000004f00574000005a008600004c005740954100008a00003c005100007900004600790000430079414457407d85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x8080120040002000000000000000000, 0x8622a6dbf90421000000000000000000) :=
  checkBlock 8 8 13 0x4700000075904c00005200008b86000000794c4738000073000035570000737900000000358973003b4c006f00007d003b000089004f7300007d0000004c4f3b57904000004f00005a4100000000007d3335008300007d0000517900008600873300004c4f3b4057850000000090410000902a810000000099005a9094000089006f4173000057860000004c006f7300006f00009500004c893557000000004c890000004c359573000095008900000089417d00007d465790400000005a00005a0040954100006f007900002800000000004c2c3f7d8700000000284c8900000028900000903f000028437d33000000283500003300833700008900008779000028437d0000003b002c430000003b437d6f410000001e00002c00004c007d33283500006f00000089284c3b00003500003b00797d0000356f415140578544 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0xc080120040000000000000000000000, 0x8222a6dbf90402000000000000000000) :=
  checkBlock 8 9 12 0x548700005500008a4e0000008a0079005573543e000055008a00000041390000008a310000540052799373000052814500002a00004100003c00414000004100002a79388a000073524c00004400000041810000000093414900002f004f738a000073873000000098009381000093002f73485a00005400005200543d00480000998e00005a0000524e4f00000000005a454f004c00553e00004f54810000380052005a0000005a4f000048008a4e004c00008700003048553e0000005a4f00400086004c0055547389000032005a0000484e004c0000003248340000540000555200009379000041000041790000003f41000041792a00524c0000008700794e0000799a00000000870079260000794e54529900004c00450000790000870079003d0000895530545a8800000052790000450055000041000093792a00524c0000003d41000054000093798800004400004454485a8183 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x8080120040000000000000000000000, 0x8622a6dbf90402000000000000000000) :=
  checkBlock 8 11 13 0x4c00000079004f00958100004f007987305a00003e0000454100000000555773790000009600754000003141000073792a00007d0000754c5200000000790088264c5a000000754c000000400000450000964c38730000577d7900003d000045404f44000000794100000038430000000032a287797d0000000040570000003c36a400005538730000009600003b3c877d0000400054414c0000950000754f0000004f7379000000364c000000004f39810073549000004c0000797d0000750000430079004654004c95885a498a00003e00007954000000008700887d00003445793800000000004396317d0000830000887945480000489400003e003800004c00004c730000004c7d880000003132383b0000880000003588000096000045323873000000008838877d79000000008973904f8a0000450000007d004f8a1d00003100890000899300007d8a7500000088000037007338790000007d38004f8a54524e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x80801a0021400000000000000000000, 0x8222a25bfc0000000000000000000000) :=
  checkBlock 7 9 12 0x470000008973009646000000850000856f4900000047493a3c000000524300009400003b00857e46000000009130003c2900003b334a00003c00005273478700000043870000890000528773000049000049736f00000087734700000000379687007300004600008300873400493300003a00003a304700000039810073000081496f94000000375200810000000033526f49854800003f0037003a000000008b008726344a00009a460000004334003a00003c000037344a8a00006f00006f88854f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0xc080120021400800000000000000000, 0x8222a2dbfc0000000000000000000000) :=
  checkBlock 7 7 12 0x86000037890000490000265200004900004200008826004a34000042008852998c00003f000043000081423700002c00003459460000009481528300008800003e3100004900008328000042523300003f003c00000037428700004d0083280000008183520000004d00832c4694000000593f00003f000000473700594200004900427e870000000000424a4d00838728000000833f003e463098000047002900003a00528c00008700008c0000008942008783344a0000003a0043420000008300003452423f0000003a0083916f5935 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x8080120021400800000000000000000, 0x8622a2dbfc0000000000000000000000) :=
  checkBlock 8 7 14 0x73000047002987000047006f8c00003c003a0000003c002f837300003a0000003a8373474500000000007e984237000000837300000000898337422800000037290000006f00430000870083373042344a00000035420000425200000042876f0000000088003a428700004a6f8c00004300880000003f0035890000474342835900007300003a0046003700528700004f0000004f75420000000042224a0049000059528700004f000081000042342c6f8c0000003f250000003f9100522c000000810000984237000000008d374200007300000098374287280000000081879100003300002900001d280000871a4237344a00003a00003f460000969c000047008700004781000000354600003a47006f00003a0046008d00004698874291000000006f390043000087006f25000035464252598300003a00003c003a46000081000042284a4d9400008700008100003049005200866f00000088870000004f3a6f8c0000007e37005900888385 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x8080120021400000000000000000000, 0x8222a2dbfc0000800000000000000000) :=
  checkBlock 7 7 13 0x6f0000374200003b007500004d6f49003a280000003700008649940000420000004a423700008c0000004d7b864930000000460052593a000000493b0000003700003b004d004649307e9800007b003a00003a8a88870000009400464d0000373b000000373b00469800004700000000472d89008c4200008973000000007b42000047818c000081008d4d6f00008c00810000003e003a8c00007b4d429100000085420000987b000000858d009887373000004d00008c006f8500003e003a0000000033980046423b00004600003a4200003700333e00894d7b884f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0xc080120031000000000000000000000, 0x8222a25bfc0400000000000000000000) :=
  checkBlock 7 7 12 0x3a470000476f4200006f810000470052000026003a008a888700008c0089000089000089469800008100000000474d424691000086009b0089000026004698884f0000810000002600478887540000000000914a00008c4f33420000473d000083000000008152a700439b00000087008c9100520088893f00004300003200009a4a280000890000004783263d00008100006f0096000042329100004246000032002688000032523f9800008800008852004a0000886f0000009b88000000304246000026008100002642523f3548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0xc080120021000000000000000000000, 0x8222a25bfd0400000000000000000000) :=
  checkBlock 8 8 14 0x6f00007387007900490000490000004c00374f8900000081438330000034000037000034433548000000003b00790000794900007900730049464a00000098464f3000007900003a00894f8800000075000000753d000079370000794926000000493c000079754a30000000007587007926884c00004f00009b004f00007579880000004a4900000095003e00439b4f00008a000026004a430075790000004f893d3054000000818c0083000000434a0000003d30893700000000890083264c880000880000889b000088895248470000490000984f00480000003b00004773540000003d3e000000473c46004c003a0000003a0048004c2d00004c3d3f4f890000540000798100730000734800006f004f000000424f910000003b4c373000009d007900000033879500009d0079000000004333879530494a4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x8080120021000000000000000000000, 0x8622a25bfc0400000000000000000000) :=
  checkBlock 7 7 12 0x6f00004d7300009500004f4d005988000000912600880000894d4c00004d004f0000880000470000894d3c0052870000004d8b0000470089733568000000005783004a00004f3b6800004a00009b00000088333f8759850000870000000057734a00003b00003b00000057734a304c00008600796800004a0000686f000000007900903000880000003c3a6895738a4700004c0000730000002f6f48680000790000003c330079950000003357006800000030574c734a0000680000542f00004c00000087006f0057333000003c684a8a4d49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x80801a0020200800000000000000000, 0x8222a25bfc1000000000000000000000) :=
  checkBlock 7 6 13 0x7300003f004200007500004335004700004700008c43817b590000490000734700008c7b000000008d1d42000083810000834300006f000087424f00006f49940000730039000094004300738300006f00004f00004f0075940000754300006f9d420000008d6f49859a000000008b75007b000075009c85370000000000942435594300007b008d4f00007500009700417b006f490000004100002d477b00008700858d9d00738653 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x80801a0020200080000000000000000, 0x8222a25bfc1000800000000000000000) :=
  checkBlock 8 7 12 0x866f000000000000008337418d9300000000439c008d5900000037006f940000000093332a434186578500004700004700430000930089738600004700003a004381597b0000000037596f0000005100003a477700003a00416f490000004194004700004900000043410059946f810000330000470000772b3a00008900875173000000413d000041000085590000003d5900778b00000085590077433300000000009333859400000000008d333d5900778b2c00009300490000003d5900778b34578a000000006f264900008b00008d0000868b855700008300008900859a0000338a0000003349000000859a4200006f00000000292d8a738d9c3a00000075240000000094374200009400435700005700898a0000006f00578d8685000000008531330000003a8d00003a864249410000005743000033004700778a000073008d868753 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x80801a0020200000000000000000000, 0x8222a25bfc1000880000000000000000) :=
  checkBlock 8 9 14 0x8600594f0000000086794700006f004700590000004d860000008647734f3a7b0000410000004500478a0000008986000000918a006f47733a004600003a00860000008900863a7300000047002b940000006f94390000000087940000899a000085009d86933a4f425300008500006f00008a3f00007749000095000000883d0000003f9b008800003f498a320000000049323d000093000049940000883a42867b4f00004f00009400008586495700004f00000086420000873f000041578500000000888500463f000000003a86884f7b5900000039330042000046000000770000336f8d008649410087000000418a00000045938c000046004100000087009a94428d000094008b00004200418839000000450000940000942c422b0000000085886f00000094003a2c4241864f5334 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x8080120020200800000000000000000, 0x8222a2dbfc1000000000000000000000) :=
  checkBlock 8 8 14 0x452000004532000081008700008100873f00003f000000833543004f0047000000430000854f3a00000045009a3a470000003a3d008b00008c4f868800004f0043000043004f9400003a00884700000043003a479a817b5900007e00004200004f00733a47000087000000358743007300000000008d6f4f42940000390000810000864f6f852900000042000049770000005942473a000042000000002b4f420081942c00004900008d0000880049854f00004f7b0000004f420000394977000000420049779a00000000854f4200008d000000313a0034779d000000417b8886268c00000043007345000000008b2600007b810000390000853542435983000073000000006f8533000029004781000000390000393a334931000073000000774933004745000085004200004381594453 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x8080120020200000000000000000000, 0x8222a2dbfc1000800000000000000000) :=
  checkBlock 7 8 14 0x4749540000474c00007e000000810000310000810057375953850000004900877b474400008100570000835300000033310000005733007e598d000045000000336f593200000057330000003a534947000000005759850000000000000051353a4573000000513a498a4720000000398a000077000044570000004457000044000044007d00007779268a49474c0000470000007700007973474954900000000043000033003d4f7b5900004f00007b5900538600000000414f8d000043006f0000007b410000413f4f598a00008a00008a474c0000003200004100734d4900000043590000360086008a477b5488 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0xc080120020040400000000000000000, 0x8222a25bfc1200000000000000000000) :=
  checkBlock 8 7 14 0x750000000043753e41000000334d007300008c4900000081890000370073004986a03a000094008a005900008a49004d463000004500890000410053430079004600009a0086004d00004900005975323a88000000459b00003b0043004d003d0033000000873b008875304c000000008c53880000004d003d3e003600460000004d890000430041264c305400003e00003e2b00007553000000263b00000088263d4c000045000075890000008c3d0000894da3000075003b773a480000003c2d003d0000008742000042757700000000753e424100008c00008c3e00007700793c490000003c41530000002f000049413d00008600004d002f730000002f9b4995005300008c0000003c498a7700008800008642593a000000007300004d00374230007e874668 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0xc080120020040000000000000000000, 0x8222a25bfc1200400000000000000000) :=
  checkBlock 8 7 14 0x480000850000303d00000043883a00000000898c9500008c000000213a8885485900003a004a00008a00008a49004a7700003d000049773b0000008c0000498a3c0000003c0042880000884934000000003c8a490000008c3c00003c00938a883a4100004300009648000043425968000000870000428500004200004249954100000030002c4800003a680000004268414d0000850000002e813c000096000000859b81485900004900590000004a00894d0000004d3a0000009600859b2b59480000003a3b00000049340000424a41000000759600003f4259683294000000360000365300593b00000030774d000000003037009a77480000490000497700003c003653540000009a300000000000599b0053ac0094009a30420000009a8a3c68000000943b0000005300779a002b3000008c00009a59880000009a008859005300005300007559774800003b000000493d00009a3e0000490000499400000000499485007930424100004800009a00880041003f4259000000003000944241536834000000000042494100596800004900004200003d000032493c8800890000000041753b00007500858c000000934200000000889d4185000049a10089685300008800008500890000003b7500260000850075328848591f00000049000075004d420000495430000000003b4d370000006f4d4948773a86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x1008080120020440000000000000000000, 0x8622a25bfc1200000000000000000000) :=
  checkBlock 7 6 11 0x68000094000000949b4800008d687e00003b0049000000493000008c48000000593700496842860000490000488c006800000088000043003a9b3b000000940000483a3b00888c00000000483b0068987e8d00003b00003b9400003b000048940000947e2e0000003b480000486800008800000098687e429b00008800003a5400003a00003a59480000688a8c3987000000689400003b0054009a8d0000006894000054009a8d2e000000004800684994000043000000881d39000000423a490000880054368d8c00000030004800007e68420000000043003a426888866f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x8080120020440000000000000000000, 0x108622a25bfc1200000000000000000000) :=
  checkBlock 8 7 15 0x89000073009a8d00000059004987750000004a98008600364d00007e000000597e8d0000877500006f000073000073000059877e8d00008b753b00003a00002e394d30000000594200008d6f000089004573000089000033870000007e4600006f00004973a1000073898d000049008900003700498b753b00000087008b490000008d870000496f007500002600420000932e2c2b8c00009100002b2e00002b460000002b2e0000810073006f002b462c0000424a4d4800008600890000003929008d0000337500002e00373b000000754300008d00003775590000a3000000750000005900439daa2e8c960086428700008b00004d87000000892d8d73000000002e4d000025004800968d876f680000004a8c00006f00773b0000008c00003b008c004d9d6f007749000047730000000073006f9b8d00008d4d88000000008d96770000004629000089008d4773000087004d00004933007700003e0046479000008d00008d000000738d3b9b88540000003334000000450075470000730049000077418d2e0000490073000049930000000039498d883a00000000493c00007500007300009d6f8d39344a688a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x8080120020040000000000000000000, 0x8622a25bfc1600000000000000000000) :=
  checkBlock 8 8 14 0x32940000008b00734d007786000043880000410077000000002e006f3b0000897300000000412e002c004a3094394d4c0000005900004a4d6f000000003d394d8900004d0000009d9b880000005141003d0000006f394da38700002e00008b00008b6f397768000086000000003b7e9b006f410000008a00812e000000864289000000003339000042889b000000758800007e684187590000280048004c00004c4100000000003a7e9b006f416800002e000000683794008600009d000042880041000000007e9b683987593f8500002800410000003d9b006f0000003d9b006f00004a7339470000002d2400003f00410000424a304d00004600002e00002b460000008ba4322f4800004d00000079344100004d480000000046000095482f004a4d8b680000770000003d3200004a00006f008677394d00004a00003a7700000000738d00323a6f4700003a0000003a739500004600414d8800000077360000904600003a004100009700004790774d54000073000051003a008b008d770000470000414d00008d776f0000006f410000510000518d7734000000006f4100005777344a00004d00000000414700003a00003a8c4d8d6f00004700004a4d7300008d008b00000093473a00008d57000000938d0000394773773c688a0000280000006f68418549 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x80c0120020001000000000000000000, 0x8222a25bfc1240000000000000000000) :=
  checkBlock 8 8 14 0x79004300008600003a00544700687700000044004c9500000000344a008d3968000000308700008d000000433c004400002600008836004a4c958a0000300000260000440090008836004a8a0000009300000044a390957779475700004c006800003000003d4800008b0000009600933586682f000000308b00000044006800006839578d00000000438d000046004c0000570044003228339587000086000000878630000057004c9000008b68794a00006800003000003a4c0068000000003a684400003a542f0000000000573900004c903330000039684a9500004700000054323a00004c0000475479000000a24790000000440000394a95000000958d00009300009395473a68778a00003f0047003b000047680000480068000095470000006844004800a4862f00000033300000008700000000338b877930864a7b4d0000005100006f42440000360000008636544d0000008788000077006f680000440068005100007b008800682486000000684d00004d00682e00004400006f68423900008d473a000000688d0000944d00004d00000039004d8b682e00002f00003a4d424853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x80c0120020000000000000000000000, 0x8222a25bfc1241000000000000000000) :=
  checkBlock 7 8 13 0x4a4d007900007700004a4d00003a000000318900773e005400000000a3878900009b00897730479044000068000068477b00004400680000004d838700004d00008b680000003b0000372c4d8348000000880000307e870000008983000000009a00372c3b9448000077000000687700830000307e8700003a000043830000003a3b68000000688394482b8d00004400008d68000000904400680000447e00003a0000946835874753000000004a00890077394d00002e0030000088574700007900000000894d390000450077005747904400000054477b4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x8080120020000000000000000000000, 0x8226a25bfc1240000000000000000000) :=
  checkBlock 5 7 8 0x7d00770000007757000057008394000000004a00778a57394d000077000077000077440000004a007d00004a778a495747 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x80801a0011400000000000000000000, 0x8222a25bfe0000000000000000000000) :=
  checkBlock 6 7 9 0x813a00000046000000468738000000008391878100004600003f00830087383b3a4e00004600006b450000750000478d480000004300470046870000346b8800000047000047383f0000464e0000000087006f2c9e488152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x8080120011600800000000000000000, 0x8222a2dbfe0000000000000000000000) :=
  checkBlock 7 7 10 0x8c000083006f00007b00003a8700834e000000359e00008e00000043389e7b460000000038997b0000850000008b357b878c88000046000026000000333c2c00003a00003a3c00003846209e00007b008700888c00004600003c000047006f2c9e000043878381000000353a000000009e8700003447942c0000004700353a3800003f00003f354642 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x8080120011400800000000000000000, 0x8222a2dbfe0200000000000000000000) :=
  checkBlock 8 8 14 0x3a0000870083007b340000008c87008300003a0000008338467e4200004f0000003a6f8100008500003a4700002d00350000858300008c4f7b0000396b00003f0039008c00466f420000008c7b000000334200008e6f83259a00008700004a003a00003f39830000006f8c00000000479a3a00008700474a83340000008c000000836f0000838d9a3a0000007b834a8100003a00003300008539280000006b35460000008d3a0000392800000035944629000038003900008b3a000000390000853320000033000033003998004b2628000043003f00003f0000816f35469e000033004b000043000000353900433f000094000043998700004347960000006f3500430000353f468300008d007e000000004f003034aa0000004f940000008e34304a7b00006f9d00006f0083818c42910000008c7b000083000000474b7b8e0000006f4b6b000099004b0000007b0075006b33000000a287390000004f6b000000913900338796280047000000967b0000280047878300000000383a478c4288 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x8080120011400000000000000000000, 0x8222a2dbfe0000800000000000000000) :=
  checkBlock 8 9 13 0x42000042870037000000007e4342008e8c00007b008100008e0000308742830000008c420000008c424a00004246000000463100008700008d3b000087008e83893a4e00002900000098428300000047000047340000009d002c4300007b00883a000039003f000024374e428700000000273a00000099374e426b8c00000000299843002c006b00000083874e4652000000006b7500000087298d300000380000006b00879100008700833730420000838100004200380000006b8600383700000000344f42000046004200002900422c3a884e00000000354246000033000000436b0000374e423800000000383f7b0000336f0000420046000000422c4e870000006f4500008a007b46000035426b88523c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x8080120011020000000000000000000, 0x8222a25bfe0400000000000000000000) :=
  checkBlock 8 7 14 0x3d004800000034000075000083893a00003a483845000000373b00000037384200003f9500006800003f408e00000075457b4b0000008568007b00003b00480000408a0000007b0000007b3034404a000000408a0000404a3d0000003b3000002900008500003900897b3b00008e0085007b4a40428b4f00000040003f8a000000003f958a8b00000087008a3700004a4096000087000000384b3a0000830000830000868b3f5200004d00003200000038918300003a4b8e000000009b91324f7b00008700009b4b00004f7b00003a000000003238343f0000344f00009b00009540878b8a8800008a00830000007b8a003a0000006883870000a2004000520000008ca27b483f00008a0000483200007b4a4f810000000039838700003a000046003a403f000000383a0000400000403f8e4b00004000000029407b4f426f0000004f004d9100000000998345370000400000894a000040003d4f0000008a370048963400006800000000853d45370000000068383a000087008b00003c688a403b00000075000083004a0085873700004b00003a000083008c5237000000833700868500004b7b3800008b0000003b8600008600890000864a3c3700006f4b000086850000006f4b004f7b40426b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0xc084120011000000000000000000000, 0x8222a25bfe0420000000000000000000) :=
  checkBlock 7 8 12 0x4000004d3f00002600004d383a0000000000913fa232000088003500383a8100003f0000004d304000000000354b2500007e6b9b0000003f00004b00004b6b4032260000003f006b0025910000003a8c004688384200008100004d00004f8130000030480000000033380048390000004800960000424b836b91000000813a000081004700006b0000008b2939004d4f30404a000038000000459100488100004d47000048000000399b00003948880000008a380000880000883848813f520000003a004d480000003a4b6b00000045004d0047488154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0xc080120011000000000000000000000, 0x8222e25bfe0420000000000000000000) :=
  checkBlock 8 8 14 0x6b0000002c968740000000404347420000750038000000008340964a000000008800404200000088423800000042404a968700004000003a88000089000035910000890000380035868800004d0000830097320000752640423f0000003a880000000088327500000000754226000075000097434a9640474800004700003a88540000000000384200000040424aa4950000400000403a00009e000089004d400000890000898800004d00003d8940304200000048380081523f0000290000403a000000004d403042000098890000000000007e423340304a4f8b000054000000754a00004a480000383a430000544b00005400004a4800008900002b000042008897753a470000009a8100003a8800003a0000473240000033000000488847523f45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x8080120011000000000000000000000, 0x8622a25bfe0420000000000000000000) :=
  checkBlock 6 8 10 0x338100004600004000003a384d8b0000006800000042004a408b4f0000520000453b00008b0000450000008c3837524200007500870000008997000029879900007568886b000000684f3f85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x8080120014600000000000000000000, 0x8222a25bfe1000000000000000000000) :=
  checkBlock 7 7 12 0x338d4a0046000000446b00008700000000862d380000420044686b4e0000008e83000086878d000000008c25380000448a7d370000440000006800338700004e6b00940000007d8700006800004225000086336b8b37000000384100006b00334a0000004e384631850000004468000039006800008600000044370000883c39878b43 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x8080120014200000000000000000000, 0x8222a25bfe1400000000000000000000) :=
  checkBlock 8 8 15 0x87007d000000863800004f0095408b0000470000433800001e40680000006b380000003c3300003d6b4000004a000041006b3800003800000000468b6b834037000000004333407d00004f00008638000043004f406885000000816f0068000000464000684f0000004f6800003f3c0000006b380000003d37004f40468b00000000463800408b00004600400000408b7d0068430000008a00003d468b0043000000008c00000090407d338700000033406b00006b009000006b0033409400008d004f0000004a4f003d3300830000003f40000040866b8b0000000033410086380040433700008a00004f8b00000081008794009a0086a06885440000830000686b00006f008a0000400068000000468a38000000424000004000008346512c8e000051003f000000868d007d3700002f002500423d8700009d000000004644400000446800003800000038464400688a3d6b8b0000830000830000008b44870000003d440094000000004440000086383d8b6b370000870000000038002f3d008a878b7d000000510000000038378b87000000873d00008b446ba0000000008b87388c00008b8a00008300003d008b6b866885000000944400004400408b0000000000863744406f00000000860000006b8b26a0400000008600943744684f4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x1080801a0010200000000000000000000, 0x8222a25bfe5000000000000000000000) :=
  checkBlock 7 8 13 0x6b3d000000874200435300000000833a000000483a470000836b910000004800002c3391437b00004600008b00008b3d6b0000003f0087940000003f29000087003f3d4e8500003f00008b0000008c008b483f00000048914700000094856b3d000046437b0000000000444e6b00350000003387853700004500420000474643539e00000047004e000000853943870000450053000043470000004d000047004d2b3a00413f7b0000004e8b00004000004144000044007d323d6f000000439b009400000094854500008700004100388c4e6b8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x108080120010200000000000000000000, 0x8222a2dbfe5000000000000000000000) :=
  checkBlock 8 8 16 0x6b450000876f0000008b3200008b000044004500004d004f0000443d8b6b4000008b006f0000003d6b006f4f489e00008800004e00003d004a3f00003f004e37400000004f000000449000000000453290403f00004094000040000038904e8b6b00006b0000004a4d0000004e4d87000000404e6b8b0000003aa30000400000009b004132004044330000004d878b0000004600443f004e00009b8b6b3d00008800003f00004e88404f6f8a00003300004e004a00004800879b8b00000000004433944000008c009e4e00007e00004a0000449b940000009b3d0000908a4e8b00000044000000443394004e37000044000040003d343f456b8500000000333f000040004700003a6b3d000000403f00008b484345000040008800006b00000048006b9e000039006b833a910000948b000000003d9b88008b4f6f7b0000004e00004a00448a00007d8300410000009444004700008800004100008c3a008b384e87000000008a384e6b370000007d870000474400008d00008d8b3800002f00000046003c8b2b00007d003f39004748430000004e8800004700004e904400003a00470000474e00003900008c33944800008a0000003c446f8d000041000042004e004144000046003948854f53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x8080120010600020000000000000000, 0x18222a25bfe5000000000000000000000) :=
  checkBlock 8 7 14 0x474400004e8800003a0000006b7786004700008c00008c9e00410000856b0000008700868c3a000000440000868c8700008c3a00000085866b8b4e380000000086879400009d0075000000006b864e85380000002d24446800008300000029008c3a000000009e0088293a000000758c6b860000008c8700003c2c390047380000380046480000390000003500473a38000085000035004799004648684300000000008737474400008c004e88000000473a000033000025392c00003f00003400000020333a474400464800004100009a3a0000007b0087940000418634000086000088009a000088863a00008b008644a00000004139000000209e3a0000930000883a340000200000853a488c00003446684f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x8080120010200020000000000000000, 0x18222a25bfe5400000000000000000000) :=
  checkBlock 8 9 11 0x4100004100003f406800004800008668003f0000006886448b00008b0000353a00003f0000009988370000002975682400008800004f4600004500009a00009386680000a03700004f00453c3a406b00006f00000000463f856800004500008c00466843000044008b00008c00008c0044750000008c3a410046684f0000004368000000466f000026683f00006b0047000000384d00003d004f3c6f0000004f860000863800003100004f2d40000000414f0000754700004f868c683a887b0000006f4f000000003f3a0000003a6f8b0000416b00003a00004186853738000083003f00000087008b008500003883376b0000004600008b85294f4000003d0000002600447b4f00006b000000417b4f8c00004f0000004f2444000000414f00388c0000004f400038469e0000004f6f000087004f8b0000470000404f7b000000383a008b6b000047006b8c86684e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x8008080120010200000000000000000000, 0x18222a25bfe5000020000000000000000) :=
  checkBlock 8 6 13 0x4032008b00008b0000004d008b00008b6887406b0000004f003d004d33007d0000408b6f00003a00004300008a3f6800007500480040003400000086540000003586004045000075004f000086004045683a6b850000860000000000329997430000003f85000097436b4500003d008b000000000039479100453d00003d004d4f3a6f00000000910000913a4387000085009a00004d914f000040004345000000750047240000004d3d00004d4338000000004f00000075004d973aa024403f687b0000450000003d3a0000003d874068000000687b47000087008300000000383a00006887a00000384600543d000000007b48860000008d87378b6f000000002940007b8b0000000032003f9b8b007b6f0000007b3a0000006f0000750000758a7b324100003746000000008b26a0004640684f4e0000430000006b433f0000870047004100000087008e83464e00003f00000000834e46370000330000418c4f0000004f3a004e343c00004f002000004f000031834e0000000000452c007b004f9e4e4600008600008685004300008b00438700003a4f8c480000390045003a003800000000340000863f243a000000479e00008e0087384e8c0000008e00384e466853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x8080120010200000000000000000000, 0x818222a25bfe5000020000000000000000) :=
  checkBlock 8 9 12 0x41876800007d00004f9500004f007d686f00000038000000414f68516b0000400000516800007d00a1000095009b8b00004a466f00007500860000003f3800005100005100759468320000008b510068406b44000000946800009b000051004800003f004468868b000000484f000000684f000037454400008600463f6b8500007d000000483d47000000480000408a8b4f00000000004f48328e0000408a6f00000038320000003f3800408a00003f004500003f0000444037866b4e0000870000387700004e0000003f378600009000688a8b0000000025007d87003f3100006b0000006b868b378500004e0000930000932d003c004600009a8548000000463f000000938c004648684f53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x80801a0010020000000000000000000, 0x8222a25bfe1200000000000000000000) :=
  checkBlock 8 8 12 0x400048000085000087000097757b000085000000003ca2917b39883a0000000000008d533b9600008757440000006b41000044960000003141003c8832004000004000008700004775000000007b303200003d3c39883a8a00006b0000007b8800006b41860000002c0000007b96003c263b40000000412c000053006b96460000008b870000006b755300004000003a8800002e0040006b8685000086000030003c3a00008800008730460000750000008b3d2d00000097754b407b2f000000413a0000008b7b0000003a7b000000883a418700006b000053870000008b987b753c000000003c7ba44039000000878600008600008b00003b008d8796000000008b873c00003c8685405742 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x8080120010020000000000000000000, 0x8222a2dbfe1200000000000000000000) :=
  checkBlock 8 8 15 0xa20051850000854a000000897500009e8500008d000000894275000041853b8700004a000040004a0000403a856b0000003b94003c0000008800008830483200000081007b00008d0085007b8700006b7500008600008634443000000085007b29000075003f000086850000002d297b3b00006b00292c404200000037860044000000a300007b913448000085000000850000004b002d967b299500000057007b9644404a00007500009b003d880000510000810046904400003c004a408a8b00000026007734000040000077483a0000000095258700510000003f3b404200007700003f880000003c4a408a0000004240004800000094400000403f00004a483d7b6f000000758a0000754700008d00004a003b8700003a75420000460042000075008c3a880000003b00003442004a30440000000044008c003c344a4853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x8080120010002000000000000000000, 0x8222a25bfe1220000000000000000000) :=
  checkBlock 7 8 12 0x4440006b0000002840004257000000005746440000570000573f40000000003744007e42000000407e81000040000000002833400000403744578500004800003400420000950000424d9130000081004200003f4800008100008e42304000007500000000a0950000003c00282f4d3042867b8b00000057003444000000009d3451000051570000813f400000860000006b003995004d300000008b9100003d8148000039004d00004d0000004d308b420000004d3a008b81407b6f0000860000420047300000420000420000420034308644000077008500004200000094758e8c00004200002d3a00004286444853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x8080120010000000000000000000000, 0x8222a25bfe1222000000000000000000) :=
  checkBlock 8 10 15 0x87008100894000008144000000009b81403a0000007e2e00003f4000007e008600007e89304200000000323b3a0000008d3a000044320000006b3f46426800007700004030000040000040303a000000004d3f40000000443d00000044914d77000000460000003f003b000075771632008e40304200002e00000096304000008800004d4000770000003b400088303a000000407700000095890000003f3b0000a432400000000000a416324077304286000000473a00003d004d42000000860000428b950000006b8100423d2600003d00008b4d776f000089008b000000008b2d9500008675960000003a40000000403200000089944600004600008b3f962000000096400000002640000000007e30007540320000390040004d468700007e00003a007e4689a442687b00002e007500008100003b6f000000899400002900448677000044006f8d000000008688000039816b85000000008d9d7700000088866b759a00000085290000853b00007b0000448c000000758e3f0000008568008d000028003f77248600000068260034000000772900263a0000008d85008c00003b00008500003a9a89000096000075000075258c94200000002c8c8e28390000750000000086942e2d00003a002e0075000000008e942e2d8c474253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x8080120000600000000000000000000, 0x8222a25bff0000000000000000000000) :=
  checkBlock 8 8 15 0x87948d0044000042003c00003c6b00003f474c000046004a000044008c4c9000008a004e00008a36000034008c00006b3c00364c88000000468d0000008d00358b7300000000397700000046006b4700370000868b2d9d00004e00008b2c00004941000000778c8a8d000041006b00004e006b8800003900004300418c000041832c00000083860000414e3785310000009d0000397d9e000000479e8a000043004900002d86000000464947000000494700004946000046888a8700003300000000858c86000086000000870077868c474941000000858c00000046008c49476b36000000494400008700003c008c8a3900008a474a380000002c000047006b4c73000000008b6b870000397700006b00430089000000988b872d9d00008700420000008c33000000946f0077414900008e000025410000418a738d00000000008d378b0039440000004433000094003339000000382d4e00000039338a8700008700003f008794004900004e3100004400494341000000380042004486000000004197374e6b8568 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x8080120000400000000000000000000, 0x8222a25bff0200000000000000000000) :=
  checkBlock 6 10 11 0x31388a00008d000047008d8a5400004300474a000000688d00004d8700004d6b000044000000478a410000008d8b4d5449000000004d9000688a00008a8800008900008d4a370000004a370000308d0000004e00473500000097394d00006800008d004e884200008d4a2c870000004e0047680000394d6b4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x8080120000220000000000000000000, 0x8222a25bff0400000000000000000000) :=
  checkBlock 7 8 12 0x8c38540040006f00000037380000000081940000868b3d00003d00008b866f00008b4c0000006f8a46404400004f00310000000077490000006b8500009e008a730000770031499d8c3800000000000051938500879e00009900006b8586a040000094000087008b0000008b6b949e0000006b8b86446800000079380000007900494c31000044000000864900004c8c38540000006b4400006b380043000000879e00006b8a7300000077007300004c6b38496847 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x8080120000022000000000000000000, 0x8222a25bff0600000000000000000000) :=
  checkBlock 8 9 13 0x6b6800008c870000004d4000004100008b6b00008b40689400000068004d6b0000003c6b004d79000000796b008c000079380068470000006b68518a00003c000000304100003b0000966800006f0086854200003f0000008b303b0000850000004100003b7796306800003f0000303b4451404f0000540000510000493c680000000000790085830000896b37000073493834000000968300008b6b00850000006f0086a00000004b0000688b4d000000688700000090377983960000006b00006b009787688a00006b006885380000003500004d878b00000000798b4d00008600968300004d2c00008600004b3c6b9900006b00868542000000858b008300003b6b0000008799000000830000008a8b68356b21514055 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x8080120000020000000000000000000, 0x8222a25bff0602000000000000000000) :=
  checkBlock 8 8 15 0x3800004977000000404400002e0044470000400000000077006b2b404d8b0000516f000000415400000047546b00003e0000003c004038544d0000003d0040003c4100005100003c00003f4d8b6b6849000000400000003c40877700008800008800688e0000880000882c00008800776887000038007779474c7300009000003f0000003d770087440000008d0044774c684f00004900400000400000406b0000003d4000000051406b3b68000000680000687338000000000087009c6840382c00004000004638790000400087000046386b4d558a00008b000000464900004c00406b00006b000035000000400049356b4c6873000000380000890038404d550000490000444d000000895540000086004c00000000008d40773b000086414f68940000550000404f0000006b4c00004086688542 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x1008080120000001000000000000000000, 0x8222a25bff0420000000000000000000) :=
  checkBlock 7 8 15 0x3e0000526800003e00005268950000004440000000006f44008a00684a527d000040000040440000950000448100003f0044404a000000860000860000007e6840424a4f000038000000392a4000680000008a0000870000008a3800407e3300798b0000300000008a970079383e0000003987007e4c000000003395004000006f998a00008a7e684a550000006f00008c000000444a8b0079380000420000008a973800446886000046004c006855526b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x20008080120000201000000000000000000, 0x108222a25bff0420000000000000000000) :=
  checkBlock 7 8 11 0x544c000079006f460000478800008b0055000000438700008c54000077790000360000548c4c00000055466f4700004c000055006f6b0000007d870000770055004746904a38000000007300000043363847410000510000470055386b0000770000004100510047773100006b55000036004300550000000000432e364741000000009d364700556b380000474c8c68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x20008080120000801000000000000000000, 0x108222a25bff0620000000000000000000) :=
  checkBlock 7 9 12 0x4000004300006b7947000000000095796b4755000000556b3700000000900086446b000040007700008600008639000077407300000040006b38004a554d8b007d0000007977005500000000875573007d000000000055003673380077004a957947000000004a39004700004a553300008b0000000028003c36a2730077004a00008b0077004a7d794d4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x20008080120000001000000000000000000, 0x108222a25bff0e20000000000000000000) :=
  checkBlock 8 9 13 0x4d00006f00008b684000000000003f306b405100003800008700680000004600796b00004600794d383900006f000000439500002d6b00000022003f957768000095004d00006b683800006b0000008b6b68514000003c00003c000046002d796b008c0000006b0043000038004079953e006f0000008d00003f9522000000003f30003c22410000316b6847730000000051736800003e790000003c790000680028004633000030000095790000002d6800009528004633734d00007900009700000000382da7793e0000408b00000000007e00793e9500000040868b384d00003300510000406f686b55000000404a000077000000367768000000224a394d0000004d38004a00004d81006f000036004a684700004a0000004a9500004a734d55000093000000a395004077000000400000360000402aa4000000368d005538004a7300003c7d0000340044774700008800004700003c00008b7d8d380000730000473f770000007d38007740000038000000907355000023404a4d794c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x8080120000001000000000000000000, 0x2108222a25bff0420000000000000000000) :=
  checkBlock 7 9 12 0x6b00000079006b8100006b00006b792a4700004200004268000000390000447942774d000000004d876b00008c0044730000550000556b370000007e00007e6b550000004d5500005542300000003900006b86304400000035006b440000774d408b00004d00004440000030470000400000309500003300404d6b000000477700008b6b00003700003900003f004430404d790000003c400000390000003330734d0000390000390000394d876b554c0000950000966b0000008d4d00008d4f770000008d41006b81684a00004400004c470000006b47000046449000008b00770000008c4100008c6b816852 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x1008080120000000080000000000000000, 0x8222a25bff0421000000000000000000) :=
  checkBlock 8 8 14 0x43400000408300000000aa000039a290407d000040000000904a396b000000426b0000860000003300000028304c3b006b000043006b410000300000004c00002d6f9500008b893b51404a4f0000000037354300007d7900004c006f0000006f249800004f00006f4100004c008b00009a437da00000004f7e0039000037006f414640000000548600003d0000416f004c000000004a0000814133940000330000893d8b00003d00416f00003d4ca000000033410000413d00007e6f46406b000041006b00003d008300000000000081874140336b9400000000406b8a8b00006b4c0000009500008700000000814133406b9400006b9a00006f00008b6b86a06852 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x8080120000000080000000000000000, 0x108222a25bff0421000000000000000000) :=
  checkBlock 8 10 13 0x3300380000510000513f400000000000793e4790000079009040540000400000006b7700408b0000003b00006877000000003b956f000033000077306851404a4f00002c006800006847000090000000002b472d00004a353340000077004a0068000068470000930099009e000077430068009040870000400000004000004047380000002d40004d4a95000047000000004a4000004d4793957700000047004038000047770000404a7d790000005168000000003f774d0000007995003f005100005100002d3f00002d3b7700000000793f304d4a404f4c00004c00460000003c007d00433900007d00007d43003c543800007d004c000047007d6f00007900006b3700000094008b906f464000000000874f940000734c00004a0000406b8b6852 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x8080120000000000000000000000000, 0x8222a25bff0421080000000000000000) :=
  checkBlock 8 9 14 0x400000000000007725305140684f000077005500007700008800409573000077005500003600400000003e2e99732a00004f000000894f00553b000000947977000000900040770000004038558b00005500890077004f0000778b734d00000077000000734f0000468b3694003800470000007d770000002d774f0000007700008b287900003000000079001690284f4d404a0000003900404d0000004d38007747000047330000004d004a3c8e000040007700003900404d0000880038004a00774787000000008e003e9500004d407300007300003d398755000077004d0000553e00000028003c404a4f684c0000680000000000738c334c000000770095000040000081735533684700007d00003c950000004c738c00007d4000004700008b00474c00001e40684a52000038009b0052000000008a893b00003b550000006b4f526800007d0000906b00370000006b0083003b284000004000008600004c00005189408b0041000000404c00007e6800004c00004c00004c3b40796b4f0000790000378600680000006b4c00000035437d00007e830000003300518a6840524a85 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x8080120000000000000000000000000, 0x8222a242200000000000000000000000) :=
  (branch 96 (branch 95 (branch 103 (branch 81 block0 block1) (branch 82 (branch 99 block2 (branch 92 block3 (branch 83 block4 (branch 81 block5 (branch 73 block6 block7))))) block8)) (branch 99 (branch 89 block9 (branch 73 block10 block11)) (branch 94 (branch 89 block12 (branch 83 block13 (branch 81 block14 block15))) (branch 103 (branch 81 (branch 82 block16 block17) (branch 75 block18 (branch 73 block19 block20))) (branch 82 (branch 92 (branch 81 block21 block22) (branch 83 block23 (branch 81 block24 (branch 75 block25 (branch 73 block26 (branch 65 block27 block28)))))) (branch 76 (branch 92 block29 (branch 122 block30 block31)) (branch 73 (branch 92 (branch 90 block32 block33) (branch 122 block34 block35)) block36))))))) (branch 95 (branch 99 (branch 92 block37 (branch 82 (branch 81 block38 (branch 73 block39 block40)) (branch 122 block41 block42))) (branch 90 (branch 94 block43 (branch 92 block44 (branch 91 block45 (branch 103 block46 (branch 88 block47 (branch 106 block48 (branch 82 block49 block50))))))) (branch 84 (branch 100 (branch 82 block51 block52) (branch 92 block53 (branch 91 block54 (branch 103 block55 (branch 88 block56 (branch 82 block57 block58)))))) (branch 81 (branch 94 (branch 100 block59 (branch 72 block60 block61)) (branch 100 (branch 92 block62 (branch 82 block63 block64)) (branch 92 block65 (branch 103 (branch 82 block66 block67) (branch 82 (branch 114 block68 (branch 72 block69 block70)) block71))))) (branch 78 (branch 92 (branch 103 block72 block73) (branch 88 (branch 82 block74 (branch 77 block75 block76)) (branch 82 (branch 73 block77 (branch 65 (branch 103 block78 (branch 100 block79 (branch 122 block80 block81))) block82)) block83))) block84))))) (branch 99 (branch 92 (branch 91 block85 (branch 89 block86 (branch 81 block87 block88))) (branch 91 (branch 82 block89 (branch 122 block90 (branch 132 block91 block92))) (branch 90 (branch 82 block93 block94) (branch 89 (branch 122 (branch 84 block95 block96) (branch 132 block97 (branch 137 block98 block99))) (branch 88 (branch 82 block100 block101) (branch 86 block102 (branch 73 block103 block104))))))) (branch 94 (branch 90 (branch 100 block105 (branch 91 block106 (branch 103 block107 (branch 89 block108 (branch 81 block109 (branch 137 block110 block111)))))) (branch 81 (branch 100 (branch 92 block112 (branch 82 block113 (branch 122 block114 block115))) (branch 86 (branch 92 block116 (branch 82 block117 (branch 132 block118 block119))) (branch 72 (branch 103 block120 block121) (branch 128 (branch 92 block122 (branch 103 block123 (branch 82 block124 block125))) (branch 135 (branch 92 block126 (branch 82 block127 (branch 122 block128 block129))) block130))))) (branch 78 (branch 89 (branch 92 block131 (branch 82 block132 block133)) (branch 57 (branch 83 block134 (branch 77 block135 block136)) block137)) (branch 89 block138 block139)))) (branch 100 (branch 92 (branch 90 block140 (branch 81 block141 block142)) (branch 91 (branch 122 (branch 90 block143 (branch 84 (branch 89 block144 (branch 88 block145 (branch 106 block146 block147))) block148)) (branch 72 block149 block150)) (branch 90 (branch 82 (branch 89 block151 block152) (branch 122 (branch 103 block153 (branch 89 block154 block155)) (branch 72 block156 (branch 67 block157 block158)))) (branch 89 (branch 84 (branch 82 block159 block160) (branch 81 (branch 103 block161 block162) block163)) (branch 88 (branch 81 (branch 82 block164 block165) block166) block167))))) (branch 92 (branch 91 (branch 84 block168 block169) (branch 103 (branch 90 (branch 89 block170 block171) (branch 84 block172 (branch 78 (branch 118 block173 (branch 122 block174 block175)) block176))) (branch 90 (branch 106 block177 (branch 82 (branch 89 block178 block179) (branch 73 block180 block181))) (branch 84 (branch 82 (branch 106 block182 (branch 114 block183 block184)) block185) (branch 81 (branch 88 block186 (branch 82 block187 block188)) (branch 78 (branch 89 (branch 75 block189 (branch 71 block190 block191)) (branch 75 block192 block193)) block194)))))) (branch 91 (branch 90 (branch 88 block195 (branch 106 block196 (branch 73 block197 block198))) (branch 84 (branch 82 block199 (branch 122 (branch 89 block200 (branch 88 block201 (branch 106 block202 block203))) block204)) (branch 114 (branch 72 block205 block206) block207))) (branch 90 (branch 103 (branch 82 block208 (branch 122 block209 (branch 72 block210 (branch 67 block211 block212)))) (branch 88 (branch 128 block213 (branch 135 block214 block215)) (branch 106 (branch 82 block216 (branch 77 block217 (branch 72 block218 block219))) (branch 82 (branch 89 block220 (branch 81 block221 (branch 73 block222 block223))) (branch 73 (branch 122 block224 (branch 77 block225 (branch 72 block226 block227))) (branch 122 block228 block229)))))) (branch 89 (branch 84 (branch 82 (branch 103 block230 (branch 71 (branch 122 block231 block232) block233)) (branch 122 (branch 88 block234 block235) block236)) (branch 81 (branch 103 (branch 71 block237 (branch 67 block238 block239)) (branch 71 block240 block241)) (branch 78 (branch 122 (branch 70 block242 block243) (branch 82 (branch 132 block244 block245) block246)) (branch 114 (branch 72 block247 block248) block249)))) (branch 88 (branch 84 (branch 82 (branch 103 block250 (branch 71 (branch 81 block251 block252) block253)) (branch 77 block254 (branch 122 (branch 110 block255 block256) block257))) (branch 81 (branch 86 (branch 82 block258 block259) (branch 128 (branch 103 block260 block261) (branch 65 (branch 82 block262 block263) (branch 135 block264 block265)))) (branch 77 (branch 103 block266 block267) (branch 73 block268 block269)))) (branch 82 (branch 81 block270 block271) (branch 77 (branch 81 block272 (branch 73 block273 block274)) (branch 72 (branch 132 block275 (branch 137 (branch 81 block276 (branch 83 block277 block278)) block279)) (branch 67 (branch 132 block280 block281) block282))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = true) (h97 : c 97 = false)
    (h109 : c 109 = false) (h101 : c 101 = true) (h127 : c 127 = false)
    (h121 : c 121 = false) (h115 : c 115 = true) : Goal 195 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x8080120000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 101 ∨ i.val = 104 ∨ i.val = 115 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h101
    · exact h104
    · exact h115
    · exact h123
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x8222a242200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 121 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117
    · exact h121
    · exact h127

end OMA.APred115

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightred115

def c (i : ℕ) : Bool := (0x108002606100200084801a0004143008004009440032000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = true ∧
    c 97 = false ∧ c 109 = false ∧ c 101 = true ∧ c 127 = false ∧
    c 121 = false ∧ c 115 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 194 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 194 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 194) (d : Fin 97),
      0 < d.val → a.val + 2*d.val < 194 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 194) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 194 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightred115

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121 h115 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APred115.forced c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121 h115
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
