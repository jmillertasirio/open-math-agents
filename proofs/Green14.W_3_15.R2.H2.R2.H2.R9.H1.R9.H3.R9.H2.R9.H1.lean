import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 101, 104, 123

We need only positions 0 through 197. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 198-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from @elisemory's parent proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APblue115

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 198 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 198 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 198 c → Valid 198 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 198)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 198 ≤ 218 := by decide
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
    have hvm : ValidM 198 c g j
        (Nat.land (unpack height code s).red (tiles g (low 198)),
         Nat.land (unpack height code s).blue (tiles g (low 198))) :=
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
private theorem block0 : Impossible (0x8001128180000000000000000000000, 0x822aa242200000000000000000000000) :=
  checkBlock 6 8 12 0x26c8b89156bb4489fa06b0be778d2ad39a95da8d052bd51a22cfd88c3c4344bd0d3aa6c8588d4892583ab5daf110612643d068d54823d068508349aa56623c23e0620e7387a354b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x8040128180000000000000000000000, 0x822ab242200000000000000000000000) :=
  checkBlock 8 7 13 0x20e86bc4fb16678bd4079869d53611e838a83ed0620d5e952164587d435062566f0f199a0cfe47c3ea0d26998390b5288310a932956705043c552a12b154796615e950694aab66242c41d5a791368a89522a97a660e4bd6683829151bc30a0c2991541a540d2831151a507074aab4578fe1fd060ff530fe832a61fd073b8aa6445d1e45a94458833a94ab37d90b22a37abc3f90d09392c1c979259dc54ea9910624b07107159d93622a8357a5448841a5441a449791f20e76998a8831066f05141a54458fe9983ab5e2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x8000128180000000000000000000000, 0x822eb242200000000000000000000000) :=
  checkBlock 8 8 15 0x24dfa8d0da8188b569fafb0f18492d3c5eb0b1faf9052a363e08d52c3e5614b2b0a530c861607ca2d5af108b839e44d95220e7539a36663c51511aa58184749c147e899132918a857c541b62a8f0fd3089915a23e56878acc52a1179292afd0ca914690709523e07151265981852ab12350611a4552a8356bf60a07f2061633941abc4587f0a2af41ab52a2cd4a10ea5063989d41fcaf58a0cdb1507f2bc2373130a2ab14abf42cc949661fe068d4c841c541bc87448eb4142d5e40d0b4555a917d891041e07252871548abc82947928838aa641951941875489251253aa45368d22a454da22a7f4191f4d892c0c81a443aa328aa0d5e9509146a068c9058f9450e70510620e6681c9420d2b198381cc7f4c88748c95f212223f434c9cc095579465e838aab5e2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x80005280c0000000000000000000000, 0x822aa242300000000000000000000000) :=
  checkBlock 9 8 15 0x10b78ccc429e222269222e977a0c222e93c6663c48aa22ef41a24435221d46d478829e246e2a8377a4c44835be55a24ca1045ca44952937be4fead489012b5362a43e5221f2914987d9d486a450ea127e8fa6dd224c216499d4788f93f878becd6ad50a1c9fa6dbb1307c87b22a5d9490e910b29b56820d1278a6c96a1aa9748568ad78a6ca96ec248088798df210d8898c8684391e6131ca5ca3e4a908f84847985f28098c8087ca25164dc4dbaa5115508ba22c10781964f60599490e6f20cfe9108720c21cfe919482ca45f2a156820c41936ad43e2269105509167903ea3c48a0e6243c43d1b41a84d6f97781f43e8ff3b4183ea0df2a1031a0c8a915879ecfa2067b113379071522644e06f93fa45d2284a520e75107244ea4f2221313da444391ea5948a1749842e88356bc5ca04a50b0d4187923e7a9b0428c28f878898617ca1602a508710f2b3a8638790f4550d2931710778835c3cc7290633f9254c4c2f94181ae26871f28356a85baaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x8000528090000000000000000000000, 0x822aa242340000000000000000000000) :=
  checkBlock 5 7 9 0x8abec82bd45086d455067e83f506a10da47aa60aaf14aed0c212aaf5486d2a5f62bd42e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x8000528084000000000000000000000, 0x822aa242350000000000000000000000) :=
  checkBlock 8 9 15 0xf108aa165f789d40fe9110ea18a86f1fe0e41c8785810e164a194a44de7f7c9290791ac46a161bdf27f78a849b6ec4c1b52a1078990b40cf72909594a0c3e483895218f72921cde175067f48840cb64197d3610636a5423a6dbb09039b9472a2e1e2350321c77a268b7d88b116616ea9414a59728f928428622454ea830835089594b961e284a91527512ae5828379073d837ca50620e16652439bc833fa4481835ced069507b454ea9b2268583fa4448aa62a08a9d4819da0e0e06b43c4df2a1788a502a9a5520ea7943a8443d1621e84a2ca606b459528b9bc184a937bc62641d0520b09212750f10d23ac24c21fd53310f10d3093086954865839ad06950730db15226f13aa6dbaaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x8000528081000000000000000000000, 0x822aa242354000000000000000000000) :=
  checkBlock 8 8 14 0x8f00db3b47c450607541bf542284818a13aa0e0aaf11e23490cec7e8af4a9d50624c1cd1e43d11419b440d0640ce68d82bd487894bec2068d90a0c494da20c829cd1b0f7a843e2a83a0c418fe8f2555e1ec3da4c4a449a86261bc50a4c84a265a5d1064983a9be166d09350a3522f11e21e208978a2e6d41c25221cc4788948a0c11e17d071798bec44bc5ea0953688b8c66d254d683122f1122a157ba42386122e8347844a4c3f87f4999c3987347c3c4b5f6094c16367f469092424a91f0f12b90a1329047c851a4a85f254216768f35c5cd20618b9a423e2e8d39a0dea2540e70f19dea8906184a3d4a12a45c7303f8b85107f17399ad1f0f0da50ca1c5c5f0da7b094c3c8acc50a69359333f8fd4244c5ea46e0a3f8214617ac6cd66f4a9311bc319fc308d29550a0d5edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x8000528080000000000000000000000, 0x822aa242355000000000000000000000) :=
  checkBlock 9 8 15 0x3cbbc4489e40d0b77bc4dd0849ca611d5054183f4e59da0c1e5070513b419ca20ddaf183894a2c3c5178990f21e47de28bc4ca6750f521ef19487ac5c9dc3c1d61e94a2e4c60b2b8490f214849849b348849847ea12753ca0dbaaf25642dba235e217dca3c522394894290722a1d49144a1d0b21e4a4224de8748848a1d1af91227881d5f6878a9f2e90fd3a9260950d68520a5610af97899c399f6754385f4db762641482bf482b9485a26f10fa788f13489111e0c73b41c3c20c912ebc5d3151053f506788789a5cb071224188f21e2150f8da0cd620c3e8fe91748831232d1225d78be40c6398850ba7335a3e1e3e434c540d33b87a0ef106f414638393d20e619d8610c29505f2c9f23e4de85989ac46cde0f942c6cc67f41834c5489a0afd22a43c87c551394bc4eadd57a84112f53e4e608b949cdca0855792d48be447886abe72e5509010894291511e8191b2922a45d0737a2522ed21a50847bb4a131b95f610f479127310e21f334789523c89c3c87be5160de87252479134ac3c3e86b4591743d3347c055e6115e43caf3e5164d91f1177a9f289c3c8988f1acb2236f511e6f44844e526990c04c64ac579ac8939a15baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x80001280c0000000000000000000000, 0x822aa642300000000000000000000000) :=
  checkBlock 9 8 16 0x93294569157eabc96a1e41d1556c242a4da2a51a838a98da0223c4d95231a0e1ef504555b1122ab1206a584848c0c937ac2c07546a6e66137031522a5623f632839589b0af8ca0c234b18ccac95a670f368578a2cbc26e5ead84c0e2a058cad1a49aa42c506af838a91093ac0d4b051058787e98482ccd0646d2621e6352892a5a8310e4660b3307d48842c14184b142c6d073157856c2c56bc612f913626640dde9b11a235621528d21ab18bbd497a2e8688b865439b436a8562af418031d0c41cc512f522a7536898a0d1a9b12a0c228562838aabe1e1fb0f1fa6112d48c0c47e964354226e1f130fa1ed1210343ccd420f689226a18787d07d89896a0e067f0d28948abdf2e90a521a75578a524dea3d4478eaaf07547a66a52787b1062b4da2b4f669119255d28d07b24a87ba51af51d226c20cd29556abc46a94c241c4da94f124c49bd61643c8c9268d11af121aa514a41ca58c856a0441d02204f71941abe0ae5089a1d4243d361ac84a850226c8c9528f44d4a06b438ad84a84214632788511f0b3d8fd21e7b419262b444c3e26226129b023c9b42984c689887ca50d80a942624c4fa49542610ba28682854188315a4f0f68087b0baa14198423e2e8599821c8952c041fd42ad89abdf2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x80001280a0000000000000000000000, 0x822aa642340000000000000000000000) :=
  checkBlock 8 9 14 0x2141ed052fab43d842d0a872f87b22e4397df69105690f1930a0a08586ca430a1c5692942bed0576b94828e56ca84398872168f0f68b6c89ca16ed08f45e1ef911617d0e6b21a729d4768a10a18bab43dc3df2d942847c3d0554b740871fe4a9112543a850f6c823e3fa1d0a21d4a0d6d91fc9908522db2a55686ca961ef96ec4c10621c43be542ad6c8879d443a2a42ce70521e41be4a90415f68750ab4027c2e1f332a51e21ef945a95bb090856c88713948a3c48887c2dca8d21e252e521ed94284791610f8592d0a21e7306b9ea1502d9829294e495a16d976b754a43c03eac51e8382b6423e1e10ad924ca521e46c42c85068d82b7552f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x8001128090000000000000000000000, 0x822aa642360000000000000000000000) :=
  checkBlock 6 6 11 0x7356a9457a0c469ea5694b0f0819068d106930854188349c1dea3b55e22c850399db2b81839c3d1a8f52c148690f7e8a503ca1e12ad1132bdfb0f7c8af20623c8d39a960aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x8001128084000000000000000000000, 0x822aa642370000000000000000000000) :=
  checkBlock 8 7 14 0x3940872fb95361cd4a8d09957883262469ed360e66152c3c898e54c8e5528851ca872268d8c9e24249b07337a95ba0489cd1aa5132af0469ba7b9987b142ef39a6e1f0b14a1ce122528542426c8b4cc4c8bbf61e207250a1234fe1fca10de990af37ca64b137890b0e60d32942c3c8dabc11a4388735c5d0b39a9426c8b1178f87350a1c22f1f43850a1d5e6b1983fa8445a944c88b52abcde22c851169987c4c21d4252c25baf90af4d8399065f03d9849139a951a07b81cbd1f07b42cea20d2242c85c1d32af78841d32af10726685cc422e0eaf39a95baed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x8001128080000000000000000000000, 0x822aa642374000000000000000000000) :=
  checkBlock 9 8 15 0x7521a85a44878479d5da16c78c3e16dd09b08b23e733289b087259f50b017cc4c41c89789ca23c8b0fa23c8091f729f68273202f912f9cbb5baaf113469ca0b63c61e7510f13026e57253ac25ba22644d0b0f0439be26136858791b43d090faaf41b75f209b87841a4c24cea9b959848783fc2e567310b3990621261039a6666e5092985f2836eabe0aa10ea2564cc2d1e3d42132b3aa3e060c27306d26ce6ed0ef96a2e1ea23e227372c3c41c4db94e643c47c0deb054692b10f4d846cec87a130b21e8490b3955f3339a0705508f910f7cd0c405f220287be5371308790e6306f43c4df20ea6376a2c224949323d5ca9b1322131999a3e1e21e9921e21f0b84cce0a21c21cdf131338b84cd0e1650d3384a270f23f017c892c1c8fcadda7311e22c47d323d9ce660f733117132362368989c05f21cd0576abdbaa514a2842151af1226dd0a511e23cdd52bd4e70f8581ccf68f20c39839c3d1ea5035a150623423506dd206a54787f49bd60aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x8404128080000000000000000000000, 0x822ab642360000000000000000000000) :=
  checkBlock 7 8 12 0x47906990732fab4f50a64c48aa7244bd43c8f5449146941897ce5323c4829e48b8691d506850a611598cbc6941a5420e7378a655aaf11f136224f6759c91721a7508926cbe224df2b08d839050d26b90ab4e6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x8004128080000000000000000000000, 0x826ab642360000000000000000000000) :=
  checkBlock 9 9 16 0x2267883798447c3e12a113621e9b7889b25612ad21e3c513125399e3095084250ea1039ca61e9b56a04478738788789839a1ea97aa3443de24991521e269922623c449361098cccc9947c3ce6a50af8f857c7d5a2a49b11e8d87857a640579e61ead4d9ec528a97aa36561fb0f09b87cae162b44690f3a90ae521626d5a23d5309152234468f71f1ca8f0a946a170f39a942548ca94997283dab5521314a9424cb9509132a9298a12644caa4548a10fe9972d04529527b39abe665147287b3c872a15153ac3c43d2b0439372b30cbd4228497a6d5a54c241ec9521e1293f97e3611e61216428d54bd4454959147997830cc5170f6424ea9b5682165226695986132f5089512afb1fc378f66154abd061ca8f023cc283509530907f54bd527050379f50f3c62613344d0b0157889a1c3ca6c0c69b11a78a1e26850892148f578829f485225370f21e416121a47e84541c6142c6d5e83508a19cd010e60c31708b9366131c3e620c69b0c28714537c050f89ce499a261be2e1127322e859170f67399a266187c254a10a870694250643abc458870df1342a94284de20a8784841a14691e299579fd5af9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x8040128080000000000000000000000, 0x822af642360000000000000000000000) :=
  checkBlock 8 8 13 0x77a343d91a0da6141c3c17d1a1e48d87ab4234752f8832341e48322a4c348f27536a843c9023c51a20c17e66419ec0e71f2fa355a0f2750731b6328d50c142342347982a0dde1cc8307b22e4460a8d99c7d5aed1323e9f61173921e26cd273468730c613c889330f39a6d4243c349cc318754d830a3c186328739a848c88c90a8d99c149588ca3df615afb06111130a6cad8c9cd1aed98a941d41851ae9419e223cfb52bd47e9190c29556840ab43a9b41bcfe4ec7541c1c3689956c543a90e10d34a3c8739a95424844da8441d32294789bc5289977c3d42733d6160834dab4a514a142ad10a4a9331ed5a8113350a9663192162854a07f83a86669982834a444785135a5412aad419330508cc1e661ec8ca2a4660e9541bec8384660e834a81fd327312a465228356bc5daaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x8100128080000000000000000000000, 0x822ef642360000000000000000000000) :=
  checkBlock 6 7 10 0x468af11aa97dbd443d42f909322a99a0c8aabd2a206445174484c4d258c5e2a0de10715224d29548abdf6ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x8400128080000000000000000000000, 0x823ef642360000000000000000000000) :=
  checkBlock 9 8 14 0x7b4abbc20c41ab50a3bd2a8d119419030ea419ecf21d411a5f42a0d322348505f4691f7e9e55b052164944188d48a16722071f4a83ccbc24a8d99a071f56bc40d2ad244e62c423d33030732b50a8d8289106f8a8691126f4898c08744a448a588ef8189111e214913dc0d1b317da94095c0d4b2942844a1423d2208947914b13784286f48a3e06a57dbd4244b142821e2a144d6690694288536ac52a254454792c52a8307b41a2a4c87b0e6fd3cab60a184fd1038aa1699206a50f20dea0cc442bd5120fd98c54d2263151de1126f98ce5628304a9e4a6224871ee0610e46cde89232455126941a448584eca283349030d2838393242c45e063c9067b48837c0d4aad7d87d9154d86f449d424a798181bd13034888cc54456770741a54164ea1067b0f6753c84bd07074a817d066f20e419ec0f27b07b37cc606419fd221f28388acc616730752443f9e663034cab5e2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x8000128080000000000000000000000, 0x827ef642360000000000000000000000) :=
  checkBlock 9 8 15 0x10940ca10f243cfb84ab4236834a81ed5b0f3ee121531b2b55efd0a91d4da46dfa3f4479211cd06a946bd425b2b50821d4a286f11362c50ea18ac255a222a915e54bc5eb0b01d4c210675429193c4da8d5087511b0f0f61e4993ea0d2a0937eac481883549ec40e571506f20d628707b3c87b22a3d9f5069b0b1928a98f9f64189b8192b10e4d9532f8aab612103849f484ac41ed061b41ed06b1479264444bd2b4192642e073112643c90cad070746aa5ea1528d03aa3cde2129b87c2c2348f5491911ea92162b51aa139ccc548549ec2a4849d51e23cb13d9be5621c4da855b03528952b452841a6d5a7b0a53987322a9b56c2c5094a254a94190720c50a96666b1321f552264a11529545454a94ae0834dab4a53d8a914a2d852c961e7340e16751422a54a3ee06284424fa2763ec2498aa4da9541ac55f051e27e94a1428322a48a94ad57887a8420a8350ab612f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x8000528800002000000000000000000, 0x822aa242280000000000000000000000) :=
  checkBlock 8 7 14 0xe544488bbc295ca2160a13ae588872a15150855ac142ca3e569b07ca84fe14b293c5ca1d49b2945a89152be5bb1309d246524147329562f510d21aed528e9042a961aed4d9de2d4f51e24e8855387b1fd6a9b3a8414da0d2852b8fe1b444bc6129b0ef7aac50604da8512f122ae914e13713508a72263c4ea9b5a8730f683a34ef52be522284226221b60ab516a1427388c4c8a8469a61a234388a144a1a2251a7311aa31133ba76224a4949129b04493a9b0e68d8fc444291b0d098bbd130776a95cb3b16a6e8b58482130536ad45a9ed3613aed1ba2746ecc5da995291522a6ead4f513a454fe37434bc43fc4d6a2154e9b3a8a514af50f93e8da1f3135383a8ff135088a8754d9f56af11e211284c54f10ee424a75a8fe7609b89ad4ea0ef151f2f129ca54cb75230b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x8000528800000000000000000000000, 0x822aa242280002000000000000000000) :=
  checkBlock 9 8 14 0x3e532af098ac55e8307aac458abd062361ee909b4e89aa7498a029b5796a0e6a72127a9323d50957a3c40d370152b7444c44a8c1f49d44a842850a204da44a3536274e95788114e5187d1da4ea02814d964146fb9888d11a42a6e27290ed538734548d51851a26574da254ae52022bca5728991623d4f952a3ca1a26a7388449cca728c369471314af5468f52c5fa6f05741885998f5588950e63951116b0999a6c4abd54e16a631227291a234da731ca394e213b7298d1aa70850899d9cdca2024341645f5391331729ce669b528e5264309ca20c41c5522244a1c5532713f41bb391da8599842a2add29d6a9b579ec2bc84a6d6a04d889519f66215ea196c4d0228c969461469153c4c518519f66210796a040faf9454ea489be26af4c887abc7c8f128d3622a1ee1e631329ba8d5f3109527452c3c915784e9026d122a551bd5de274a3011339518c66798a940f14c98e62af02953b259cbd5da18c81a444ea6c40d4a1d43aa4448c2489a9536b5136212a537846bd4102578490aa58789948a8c3189b1329151a9dbb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x8000528048000000000000000000000, 0x822aa242a80000000000000000000000) :=
  checkBlock 7 8 12 0x6ebe5130a589b94c63bc4893a3750527cad062746e93a9110d1e435c25224254a711ba3a5034e8f9206dd509fe5e8708342441a1315388834d8989ec8986310f1338a944c4f6e972884a442ea3c1a62b3513afd2029985f275069b07980884a44e220c9d7ea1c28689c050938a95bb172060ad48a1e261f2630f943cc7317784354a6306952c4dcb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x8000528040000000000000000000000, 0x822aa242a88000000000000000000000) :=
  checkBlock 9 8 16 0x3bde30b05497d0611edd859ec3181d622a10e51df1588a2506871221b5057283b886cacda830d22247d31a465e1157483a9a5ba8321a1530b1a4ea911e2e53f85920a859d32b3951e0dae522a45523372220db2f8a88522b2f8da0dde931ca394de4d89b858e51ca7f0be224f11cb178f90b3fa6d0e0e543bf4a90f9142dd9b83a929488f1122dd43a84de7f22a78a5623f4b72cec2a5224381d4876ea44e53fc2d2713080906871063f87548a0a933e84dc2c0fe7d4da1d5a43c9d1361e32b49cbc58a062a65687c5dd214f0b11522552539360551f65d1fc8954a44a711e9b859ec2053a0fb2940c479e43e95a5d4da1c538874d89b8083f9121f47f48a6de220c9085d92a560ef2f1fc44cee6f85a4552936ec249d93640480be50e11af94052626c9320218c4d90f130d248a4c9e10b4890b2266f2667b46a9c86a4cc3292625091a3bc43c4d3a45e02897288986f26d2687ca44d897a4526a912222e911228926c448890ee37c2d229354c244cca785898831cb50a81c2d22f90898b91784c05baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x8000528010000000000000000000000, 0x822aa242ac0000000000000000000000) :=
  checkBlock 6 7 10 0x454a120af507ea0e0a2430521e4150ea185abc45c8ba75eaed028c737a86f4455ea98b884a0c2744eaa5eb177d849c5410f3b41abd42e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x8000528008000000000000000000000, 0x822aa242ad0000000000000000000000) :=
  checkBlock 9 9 16 0x2b44aa0dde2b4415327b0ef56be5e23940fe917491177be477a95422264ea4439906710755093afd6e86ea745288ab753a910993e5e21bc1ad226320d356e9c43949d1ba72a84c628437be4568a112a31cdcdedd819fe5e8710e7c84dc54a572811e23d114ea0cf6a9074a74f63f542e587a0a23e6b1069b0ba39a662627aa6a6b4188f2b4819bc1eb03419ad224daa4152f58185497c7e93112181bd5528f419012442a5eb3311e4888f3c8f51c552839a83ca6dda9d0794e88321295388750eaa10b64d5069d7ea1c1f53a275228983d87b80a74e216c9140429e867b4d840d5a7b0ad3d90d37a9d529913944d2248481c244ecd4e20de9113d1849d478951ea35a3ce70f54a95bb171322424a9ccf53960a29421443a465af908187922414fa43ca34ecc41fd322660e21c8693225688bbe1e735290710f1506f4c81bcfe9983835a149552cb626e55081caa19683aa840ea7f37ab66313107424ba26d5a7b0f644c89a441427f89ab5f28721e252f9778738389143c12a753e9da2549dc1d5a7302fa154ea39883f90796a041f5f21f62a2840919c9f4ad9bbe472c1cfe18c729232d12a39ab54e6f89a65e30b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x8000528004000000000000000000000, 0x822aa242ad8000000000000000000000) :=
  checkBlock 7 7 12 0xa53b4828736ea9c528dd4d9ec3e448b761246887a34848ed2266b3752244d1a6f52822e6137b747882a4e69989a44245baa55383c5423c47895289a65ba7f3bc08184b74fe779ed370b0fe6e94a1fe2606d6e9de9d51852b9472c1451915425064543f8817cc265e3bc509132d9fe16f11133f875274102f1859fe6201fe171340bc49d50b753687 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x8000528000000000000000000000000, 0x822aa242adc000000000000000000000) :=
  checkBlock 9 9 16 0x11129c255065384accca70a7c6c309b4dea346bd61e10612a8398839cb5033d91104197e626f51bd5f62066f030c84de0d627490c0cbf470c24aa449889d4190999c3cf6f52729889143e1243deaa514a23cf69b21218c879edeaa76ec5c43d1e06d4ca9c17653094886d21ea70de87889518a30d69143d4e8d7a8a14d851a94112734688924444c3cf63c5364ac6d29546f57783d51a3d54e6f12a4cc59478449cc9588923e66a714e29d468d7a8f50ee4943298d121dc3298deaa352c3c29d1a0f58791ea3528a514a1095298cd6a302fc6d464ca9cde2250326cf6916ec2c4ccf6454da4441334da0c1d52a8d989ec4689539c1dea0ef3a8e944a6d421bc3d8da1de1b51e20a3a9bd2b2b39bd49787522542455052121b62b2f41a6c284ba0597ac1d1a0da2151b0725b09978f5089969294683fc4d433708d7a81b5333f899be169178837912f50de44a947a87f89a0a0e7298599c9d8851b4829ea494a1979fd36830da0613bced4a485ea01a61a653b9073b0a39287720e76638484dcbc1dc9b9789b3fcdc20f250fe7344cc611578c4d326f85a45ba93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x8400128010000000000000000000000, 0x822aa642280000000000000000000000) :=
  checkBlock 8 10 14 0x4ec5c3f4992628d5c8b908f8591ad952c1446526464da0fa934e90b20a45c77a629d8a83bcfa9d52a4d72bf24213a11e9d2c91712a47c2db3394151a18c81a9d7e08f85a42791661668f85b65ea06c9cd2624c529be0b175c99c5988528cf2255070feb36c88aa74a3166112a3388d90e9364be9d46c5df60be9d04ec5cfa935f83bdf697a1c465155f8a33a51922a36672fb7ec5d5e07d97d661fb155f88aafd5e9d06117e6d4a8fd519bc255fa3f5150957e87398c5df64549d1f65989598c5e328720a4a9fa6c8f24948bafc45e4ab34ea4d7283073216a36c8858288b03486998a8cde8514611aa3908871466f98b65f61fa3651a730734550e20e8abf60a1bc4e94a877da8d72ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x8000128010000000000000000000000, 0x826aa642280000000000000000000000) :=
  checkBlock 9 8 15 0x818f541aa4fa8f03e9e44aabd060ad849ec3e95a5cc5451903109368ad81a8cdea597a1c1f43ec1dea3d6023f43ec543e87d83bd4508a1379092157e215093e8b513b47aa51aa50872fdfa4ee0e11a8552ae65693045c154a106b523f050a34655a4260a2956b2f438b929526f916a2a443ab6120b543843abcb508788becea0dafb56c262a2bc6314a9305a9d48aae45490f42a94fa0bf54c8442ae51b310a15285fa94fa87850c0d5b098284eafc8488714a8aa4d6b2b0c618c52a2a9d5788d08d52c15470f7ac2c1d50e232874689321d6a20c1f50e45e1eb557ba41fd0e1f641d7e755784a50a5f9d57221cfb2fc1ccb387c240fe633a8755f87f548509cd074aabc87ae5fa10e0f73147c5c2a4f6bf08d5489d08d39aa4f645c42a354a2749522ea55789d07b429e5670f7a87ebec52a344294a8710921df61fd0929542b3568af22e11a40d53174182a51f171274195bd453a161cc96c2c8349895578a308d85a4d73070a30a38592c41a4c24e16549f5eab30f5859521462151e57c2c3e8da1f5eaa90af24e16a11522a6428c8f5338479cc9342a36562bc41cf53dcccb387a960a10e878872fd0f46bf442cfd43a1e08b37875103519bd0ea184ab420f0f82a95f2d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x8400128800400000000000000000000, 0x822aa642290000000000000000000000) :=
  checkBlock 9 8 14 0x2327b47860985367313a5383d4e6429ed367515e23c8d08fccd3623c8d12199a6e62579ece6262fb112131369cd1e10a3da3d5e4d853ced1b43319191124295c4490a6923423c35a1632469bd46e509b8190313a8aa8ca39253e536632422151982cac4960626cc6f53388f10d9c882a644dae4a9ce62a15f1508f27485868c17cce64a6309b9b89b9589b263157ac0ceb0b136214ef046a14829327b36a6e164b4414af0b0614e90a8d0714e92d11b05428853d90539a6c4c88585bbe761174db043bcfa9d5c8850f67c8f98ba6c609365050a1366d4ec2c0f7174d9de1833b136429ee172b3a92d0b9a0c7c504e7110a19ce22222610d6851a61a444692260e8d06994972454414af0d9590d11a4ec453111b058fa6c4c6564293188bbc47c9cc351a415362227306324a141a4899da3420a853493310599a142c8d26d3d83998242ced1a9b989190829a4e69b5cc5dca93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x8400128000400000000000000000000, 0x822aa642a90000000000000000000000) :=
  checkBlock 9 9 15 0x569b224c23d472f46dcab91ca0ad42c36421832b15a1f460a15cb0d4c81cd46e55c85ccac83b95b2454485832b0995788551ab662172c1256d97ac2c099859cc266167ac0c26616a360843a4d0b043a4e2a85b9442ce642d46c15cbbc21d1f2165f48843cbdca24e2210b2fa444be1ae542887042a450f0b0f621c2b9bd4621c9159c5d5a24c8b8438d27356b6572126852e426cd224d72c112f42851a1c42d3642d461c48f499a4d960b940de6998842a8c43ca451859964f643cc5ca1a4b906f34a8d82ad82a3448456c45de17236546ad4693b0de3d9728f0a3568870ad395466f5cc64478a310e4e632b32fa362e06f48b043781b27d609bdca122429a4d956a8c48843887518872661b215688288556c84455ca1ac1ae8648b94244d26cab642a337abc099399b62a45490a2a910ea736089512a4cab55e0999d92a36582910d957ab54608759a44ad46cc421d6615f153a859b64438af37c5522f585bec1665645d222140d66143873214fb8ba451a4ac39a5646a46162749109111cfb6cc2dea1664dc5c598e28708d82a1642d461bc21d6642c234d6b38c9641ed366998c8421df28590b908464df0b0b38b840cb27cacd0e8d98a448b93628c21547218584cc0c819671709137c2e62d956843a153945c8bab55edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x8400128000010000000000000000000, 0x822aa642290400000000000000000000) :=
  checkBlock 9 8 15 0xf1374bf1e2215ba40c81c2c3da169308549cad7ea706cb74fe36445cbe7924450cf27f3d87910b818859ba82c0cf27f43ab4608456630b378792630b7884dc5dba26c3c478c54c70b5f9031358689b3eb746e87b10add4dc5c4c62a09d8a8f3315f9e30b9c91706f519670b1361f4de4388ac34a310a454fa1d4f33185bc44d8de11932a747f439152cd1926e2edd48842d470d22e0be439cc1dd0ea38591722e2543e97e422544ab65470b37bec0b70da183fced0e4dd0d3ec3ee86519bc8a8a37dc8616f1728819ec43616e50fe8b83ca0e0cb218a9cc1ecf33185bec26e0607b819fd0e4548abec4aa3221cb38acc616f110302cc0e867b3f9374db755aaf1f62749b5f88d2328f23246afd063ed2213a83728af106a3378bf086b95e25f837becf139abc7897e9b037bec44bc5caa32565683c4ea414f122aad39abca33784798248a6c4891eb34689b22a08a9fe56f14d831c55053c55e755fcc6162744ea345196660c140ef32c553a72886a2a8bb94d22751a394729cc5189198c5616fb0fb1465b728469cd5a4bd0626c4a95aaf3f885b9512f14380cb159786523d669d085c548372c14085b94dea33e84db952af114628d82182830eb0b4eafd26b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x8400128000000000000000000000000, 0x822aa642290410000000000000000000) :=
  checkBlock 8 8 15 0x78a14dd0da225ca07b72a1582bf0858d937a45ba5f86c8f25f89108948c2c3697e9b6eb054e10b488831b2914eb7566f5047bc422e7344afc216615f90b07539afd129517e19cf27c8bf60a353623d3141c23c968bacc1232559a3415d363f49b8b875858ef2570b8388b91a04f1851e8a9257ace616751154d91a2362e8360afd3a1821df15254dee522a060c55ca6f85885b952af123e304609cd158bafd46b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x8000128000000000000000000000000, 0x826aa642290000000000000000000000) :=
  checkBlock 8 10 16 0x10ead8490b5fc549983055b3b439012fd26454304bf51c3c22aa139ab6170504491a9122a878af48c2cc64451510a2151a9125b0149ad48590b5f8a322d5a2fc9b1174793645cbf85c3cc2126b31173d87b29d5a8d1429b08b94f0b878a321731136a75687129d5f2d428a321646a9c8b853c3e1642d424bc0f71787a144990e0f70f8bce51a10f1f43e261271742e12b311343881c5e32af0e23d884c0e161c438c5c75073468eb0721638a6526bf488931229793c48843a45262cc18431a15670f14394c062f19131478935f81673130a3c59a161e4c525043c9613030ea31a15230b137478859ed7e061214c70b03acc4c213e667b87886c5e029b5ab749e883c3d018291722e40e268710a21d230b10a264f60eaa143a6c89884a3c286730e67b98c3e16b309143abdbad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x80401b0800000000000000000000000, 0x822aa24a200000000000000000000000) :=
  checkBlock 9 8 15 0x971117eaa4235522345493a1951aa389847926a111ea91524988d081348a146c6547138ba444a447bf62e4a48ba3c889fd2a1cc429231310d2685910273035a16069194c5d1af50fa1f4854ea662750d2328693b0341838a4420d3b152330d0ef4e848c64a95192f030a93e89d22b03428dd38d048a40cef2324cd528f11338a4244e1e971128c889bd4e22268554a8cae28c3ba443a4e6464e951c3c1c5467ac0c74c351a4347aa15210834e8e319083126734e91951ba42d8389528f24877a0cbf290da274a93e88ccf4dd389151eb03428852329d74d043991e40c730e7134b847c6442aa546464ef2844b946a91293887140d2ef5a095c3be423748f8c849dd2972a61a691522448f12293398434da2b9cc0ee5936a4d2e44c4186f3987189c643487354c348688197e52f551a362e0e68f282633bca0aa43a87d508ef90a1e970d23887141912a38888190339a5c4481662aa942a8c7790d51851a5c99a3d5211e97939a60aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x80001b0800000000000000000000000, 0x822ea24a200000000000000000000000) :=
  checkBlock 9 8 16 0x2e4768e94888bc256224c94894a2283588918c848a0e1642c11b1993964464e61453191b2741ac61ae912613285cc5064789320d1912641858c9c30a368a16246ce423507278cc5c265070b86847c2e12dd528f10e60e68d498b188bf43988ca3cea3f4974991522c898fe4e6327508c924c63fa4e824648ca3c4baf48c9de992b89325c49bec7e9651aed5ca7489913469134282151e952662a11b13b0b46bf43f4698b8fd206164550b4c90d1230b21b2d099a4f0d8bbf51a06186c5c40a52f15ebd4465174e8ae8588ac2c08d41c9cb29d8689d2157a1230b455eaa5749053e41169942894a1e8509376c544aaf47ea34e6f51ea0d6998a8994e91e23d2a23d7a0d6478aaf504742a07094090312b194c432c25f2910849c47aa350a224854648ca353a8288d91e912069d08f7a88f84a1616a56ea8c0fa735285893b097e89712efd113428853da2e1167b40e0a13a4cd1e85253053ec241cd1e46c51a3e169112709242c2cc645c84886cee2e184194d2b182ccce64348792a23446ccc8491a578b809333479a60a734b8849c489a12850953990a8d1093890b0b21642d0b0551a95baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x8000130880000000000000000000000, 0x822aa2ca200000000000000000000000) :=
  checkBlock 8 8 14 0x2e4ed06d3a8354e6754b8329b41a42fa34da734984362a0be6d0bed5043232733691a9306d398a091a6d49bd62e9153b947e885a4494bc4244859b5074192f1b7a8831071511a3aa5c488974680eb0d3487546c9c455061d49746c6c8dc3cfd88bd5ca43410695948859fd1e10b0539c248b8264329f5070b3f84ba0a73116254989b49a92efd8ba0e361071722e45c952167f419f4234d6588fe7347bd5baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x8000130800202000000000000000000, 0x822aa2ca280000000000000000000000) :=
  checkBlock 9 7 15 0x274dd0dd22e8d86ec6cca185aa8510a10b2938b951a1aa1fc3fbc6166d22e938fe1ba375aa41c6d7898e16854c825e2ee50e524ef136a54d2354354c6dd12abd0ed4289772a34388ed5e8429b47687972a5d1b1739bd42362e4553a1b4fd22b0b07ea5e2e8d7a88c9fa3492946a141a48d36a5c36836a5dfa0da850da9746bd5ca3d41dd321dd3b151028511a84be5ba12e7ca3411cee13a3748e771f84e9de52194dd0f1454dd4e94d330b6aa446a8f942e2a1eb171aa7ac2c8c90b36c550a3d4194ef0d10b3e4da1a46d7a9c41b4e67a86d6aa3522464215330b0da2325939c3488a16d54e84e88582c644ce228d223130d24e9aa20a73388730693a4e71146cec34844d0a571a4829b4e20da2453a732524ea140db533993b138c8710d2237353889a9c672730f54a5f685091399130579a9cce29746c5dca2024ea3442c140e2bd48be4485aa23e3241446cd64e91f1942c2dbaa503c9331507f42e2a1fc7c8fe3cc2de2950654c81fd0b8a9e52abd0798384ecf31f8aa75da22a5284ba14fe216327e897112fd6ac1422ad53fbb482a2a21469529da13a850e2970e21c52d2750aa58c8690ae977ec5dcab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x8000130800002000000000000000000, 0x822aa2ca280200000000000000000000) :=
  checkBlock 9 8 14 0x11211ad576839c5d2e1b47e86d3491a7311a86c4d220814ba3425d1a1c436a5c7e8713686ebf5eb412261b64e1d2814ba362e91538434c28d08d868389b4239a4348c20e26136a34e7170b98b8d541517778899aa9dc448990a39c5d1a119389cd0d0e305368389cc86b55229752b943546ac2c4bbf4369358388ba5cd57eb95093e9092166aba4234dae5488908da83a167e890bb50b1aafd6ea127d588b10fa93b544040b2493ec45aaef1ba0eadd266e58c9194548cb74ef58c5c849ba256e912142b76330b1223bc234ef308632ccee8a464277213191ae511a4edaaef8882b86d226573188f1d29146b94214758c843672610c31946b74244851228d72bbe2e731ca15e2e1b4614688d20223622d51cb1777a5d4a25c9510142a9417e2efd07ea14ae041984852fbf52e45442c6682e50fe45dca04ccc6167f13985bf43f62e8597e2a3bc73115589fc779fa4550d22a4acc4ef3fc2e0e1fcfd1fae54bbb5729d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x2008100130808000000000000000000000, 0x822aa2ca280002000000000000000000) :=
  checkBlock 8 7 14 0x3f43f87f48bd407f4cbc445c7b489291e27f4cc55ea454811628f76a1418e424483f82c9ac7742a8c3c43f946879e3314298c10a7f41832a0cdab18aa74479221071b0c68ca3cda132a31212c50643c253213ba8c43ca33ba650a634e84ec9e1a244252a3428994a4a748c55eaa508507f28d0aed0fef14c81fcf73d48890a0c1dc2c9e26342a8c6d4e89d2629909d98906819fc3da44122771427f4ca8c4e842ced3204ecc4c68504ecc4c67f51c3c48848a8d3af18a83da2a917c823d3315034cf64226431a8e2a45562851038694e9108590841851c3d0a638aa754ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x2008000130808000000000000000000000, 0x823aa2ca280002000000000000000000) :=
  checkBlock 9 9 15 0x2065f1d43e9153a87d419ec1ea6b968828f47f44c3fa27073ea645191331913226998a8831328a9067f83a742a43da1652107290f187883bc494a14fe1fca581a65ea40c838a51fd3240c839fc418fe4860ef14e98c3e83ebc4f54c835a0d227b6abbc3f8318ff3123cda227311318a9fde240c8f1ea839e4838a1c850782bc4fa45444cf618ca383a04318633d9033f88acc546f14288993c3d92d7aa141f642f110a78c1c988a7085989de260fe6383c55aa45c45532a322a51c4c9683b9f6420fe51a64d59c8da3f46d0fe2c83f87751cc50a998a8a343410b1549cfe2631549d0675085518fe998398d3a08f8a9b43560e11f059883db56423562a8507b35626fd07f8a81fe6315319029d50811598b5442a3cc6354354c6853da84429aa1fa831fc3f9543f8833687921673318a87f83a756208f3f8869fdaa03fcc62a7578a648a81033fcc4b3154c83f9fb1558a7572ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x2008000130800000000000000000000000, 0x822aa2ca288002000000000000000000) :=
  checkBlock 9 9 17 0x266426aba411742c8632dd103215bb0941a9422a41d153f91a0ff154ca0ddab91095889383688ca16433149e2a485154edaae90d507d166128590b7420e2a16c838c88310b196ea3c448896ea9d4a1071314cc54b2254436727ec556222458c551eed5c98c12b2952846a0e528cb291222b82ba765f8389115d4b1b20e2446d25b078dbc5ea27486a444c899254998ca7f3e8911fa949941f4fe264be578dbd415d321330d488955883bc243e9170a3090598498d0b214ea943d87b24e1fab11fcfaf50ce2ba1ea53182c52a45cd2f522e910d2264854263206342c653a1a47aa547158a95068f048995eaa76eaa44c91511536a652214e4c5332d454408899f6892567f2744a92d12a1dd0736cc62af14c8788a39fc3fbc4869912a8387f7caf4c62640fb3fa64798a92d1073fc55e29537ae5da11a122265e331368244da76a662af508ab550a454de23c2151ad59889110d81c55ea11ad544842913172642662ad510a86816606892624c89dc84d5224ee858a98d3aa57488d0ae8511a4c6071b0854cb5423e127a8773587711aa95391511b8aa9d3291206133034e8bd424819ac5e9dd0a2342f9ad52057549c44792a275aa770d67aa5623d7a85318910f54ca1448848a3e12a911a4ad0a2a5226137a95baa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x8000130800000000080000000000000, 0x20822aa2ca280002000000000000000000) :=
  checkBlock 8 8 14 0x1aa8941a9446a2a4c5ba3554a3a4fd3548d36a9c46dea12a1b4918dbd54a0539cd228abd448841a451ea57289092223562a507ea347eac636f513b1063f5eab139a3c245037aa9dbaa90d52f50a030c0cda8d4548abf5ea2a48da3454c544550ab911e235aa1c45c8e225af554a142a50a8d2b8b91d2215037a9c43560642a347aa1a23d1aa941a94368951528d7aa9dca0e936a35151324aae5daa30854c962252858c8a310aa17e886a94265da6acc48a9faf574876a8491122a905ca8d0a21aa948c54488b97ea24448632a4e61529186a945c8fd508fd48b55ca2948186b1ea654188abf434aa61a4d4418ea53bf5aa9106529d522a5032b8716aa65baaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x8000130800000000000000000000000, 0x20822aa2ca280002000080000000000000) :=
  checkBlock 9 9 15 0xe9589de39458c9e062066a92c24915092dd58c9cb6a510398919232a572ae426258c54d546446a2a43ce61d64ee50e61f473a1b754a11a589cc3987352b95728f0732354aa71157a887a3d4a14ab108d1fab17a841ced0f52a3c7aa9dbaa911a8a84e9aa995c9151aa8d0f50d6d50696aa350a4544550a4488946b553aa574839a3444ae446840cbef523c7d9159db548cae50a04c642596a86b173211212ca265c95e328507d97e428d4e8571a410b154eb5438a063a4e68d44a95caa30e53b4a35090f1031ccae6aa043a5aa44ddab14e86aa74275d2a31d2146857684ea26856a9dd323544289d588852c632ed13a23d4240b944e906ef368a11fa9d354368a14291ee50774e84ea8c8f6a85191ed576a64215421b4fd4e83b87eba5069d13a8f76ac62a1da8f7c84e9016a89d39a1480a0c4191e3d428c38c567a58b550a4645193223d631510a479ded54eba43e9aa10f28e2a1dc35a8cae9d09d77a2621e9d0b2a38ab550a2a44e9ea8509d42a8c4e8ea6a9dc2a485a19472b47b954a3f43ba94214fd229aa152a1a14d55294d354404f2fd1fa7d098d0e8a4541d657277ec3562831fa3087ea1e7d0652a4fa3ba75621ca1f53a4850f4290f54d0d4a8f00b71386a74a909d8ca1e853b81f5154e91543d534347a65baaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x8000130440000000000000000000000, 0x822aa24aa00000000000000000000000) :=
  checkBlock 8 10 14 0x254f123c11ecf84a4412d97a4d0523c2160a67bc4828750be36a4d0225a5bc0d2a871264b5f2918488da4c45e7b05030a3527117aa5c08cc250b0b11b20b2733b3cc640d2e222f503d4af110c2f94bc6c88897246129d1119d9118589d4cc3aa6e7d99e4e07d44be47cc141f66a4b4809f4b30942a3d26a522e3e43a9f2495b89d1035392e59c34868fd1468fa353b170fd0fa9786be50e12e9542c7e887468309fa8d4b8b385c3421c4391ab35188d23c4683cc9d1e8753843e5e7f10d8b91744a341fcfa89add2f117a897c845392747c2c127273a851c9c328ea8f3888993c166654394e2173747c9d13111261272f8b88f858873e68a1a6430d12621c8f388599268f85bd54ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x8000130400200000000000000000000, 0x822aa24aa40000000000000000000000) :=
  checkBlock 9 10 15 0x428a1349154ea1c428a14ba4c908f18a847c5632254a183b3c598b37da3e465271425b25c4096650d059e22aa745c9091586b3cd24348fbc5f23f42fa4c788f124df287166508254e72122b193488cc6df2cf48c4c8d9322cc89b3d3904ba4d0b9cc34678cf478cf37c5522f522a8c9157e823d0248bf52e16631a3e1627685c1cf90957c9bc12a513c9f28f079245fa204ad3fa5d261f64551e711157cbf47c9197d9172324edfa978a87884bbf62e692332f82c7c4665e2b4d2245f26f43ae47c87c9bd9e2cc3b4f246b3e6a3e4b311a5093a20440acdfacf328ed27476be4b31fa3b4f959b3d0a16667c2c4b8618688bacc4362ecf85a34234990819387394b3e16f17a890a141272747a754ae923e2151a08d47bd54e3d48c856943433fc248690d84be48688f7abb65e3d44382155a873fc24488479c438a454a2b48584be44384788723cff157abb52610f5998c50a5440942102ad42a4c1e53225612f50da2152648929123157a849a154a8f0a11e52a23d2626449c25eaa785820566852264650b35966ad0ad2cd0a10b41769f20b342c9c5992b81c14f984a1c2144091f2f7690b12af989847a2b0b84a440f2734c8415672742e1223d0911eed48bd424f0107193c141667323e130b4288d9cc8f48a959edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x8000130400000000000000000000000, 0x822aa24aa40200000000000000000000) :=
  checkBlock 8 9 15 0x25ab90b70613e5267d1f221526878290923e12f3e8857cc7d2647d6f055cab4e903e55a0d2498568699097cd6855983990ab348ade2610540c3ea4d5a7f10e0ff154149556841d138a9b532b75cbb40959ac2c85b3c4381fce73585a0e1d47f26a9167a4c8b87322245dfa7507b39a550e978489309393a3d0f091498cf24c8b89342ccc498e60cf39cccb2369232d47c254a222cf0a584c2c0cf52c261673073528738b852c259e9712e4259e33d2a21680a154a93126678cf08546a5c424b213942a359e938bbf57233c8ba9c464ea2328f4984ba3f214ca95d22166798c105197ea4c41ccf1fa97439150e67b53c4c456164650d4559e21a4a485bc62a59399151fa4aa1d2e3f41d52a7f0c22447f3a97c43915254ff070fe45dfa972321cd197782c8ee4e4f3157e88aa32631fe821f64bbbc329fe5ecf49ae5da9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x80001b0100000000000000000000000, 0x822aa24ae00000000000000000000000) :=
  checkBlock 8 8 15 0x12e4648510a8d498b188a74445fa202445ea42e0a6352819e4e88bf41f6221bd117a88b1113e9a60aa52222028ba15f210942a4e49d1a6744445d0af97e8691099987f9bc9c17c9999e2e4be428582ab526276232fd24e1f50f0529ccc424da5286b29414b2f889f434ab60b0307d888892142cab445e667d235f24648c9a48d113111228b88988a32f97e90142444c45ea2b51124f1708ccbc8cbe4c222ef933856c851934ccc569173ecae0a934bad44341067f3f4b31522a43a541b52a4686d08f8cc553297091107173184bc55fa41d193f5de2448a88aa4632631fe8207895b15329fc83a32ef978fd46a4d3a46515232f92063f62e898ca3a9f41227ec4d6e3f5028287e9e55a971e21647f11659a440eb0d81bc65e99078c348ac6506455193f82462b194bc40e2a1fcea574391922a7f07f464a72f4ca755eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x80041b0088000000000000000000000, 0x822aa24af00000000000000000000000) :=
  checkBlock 7 9 13 0x10d2c4194fe7d162434949ec8da1ab13ec143f47b1fae510d3dc14fa0f6851f31b0751ec76c56a6454f98b9cd5a9722a44dea027c9e1a7d728ad03f9cdca216027d548869f48a8b64552e03ab961a809f480a2682738b88a9e445a1429cbdda991093e84ae267b0fe63428638d82c4db271ca87076a0c415527d24a5c72a661aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x80041b0028000000000000000000000, 0x822aa24af80000000000000000000000) :=
  checkBlock 7 7 11 0x2141fe2b37109829151ccf2573e4428858487d1fa7f82aa48ca2a1f2631f28b8da4454a3610554a2c394fa8786a8472922123173883961b3308544cf70f21a214e71754a6424e734284650e5743c388714cc35ca214879dc8783295e328b54842aa443d52489dc48a0e2e0e6850e222c6939893a06870d28b86b941ad0134aa60aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x80041b0018000000000000000000000, 0x822aa24afa0000000000000000000000) :=
  checkBlock 6 7 11 0x3f50d93c14414faa520a3294a21b0545820a6d43c34a5419213f512a3041c0c18d0727828459b62aa11424188ca1c868fe8332852ce4fa4541422fd16570d04661b273abf62e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x80041b000c000000000000000000000, 0x822aa24afb0000000000000000000000) :=
  checkBlock 7 7 12 0xf69722a99087388a921c549ed425286f06f3fcad468509588540c9bc565e87518792a5326520640c414fd228fd7c90552a8d0a1138a9ac226fd35a152f1b1054290320aa51f281a1d460da8710e0eb052371734c54548f938a067b4b8792021fc7b8aaa532730fe19485549153ec3fa150e2a5324541cd2e41bf4998b8870872a91598c648a90e455321e5033d9fdda9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x80041b0009000000000000000000000, 0x822aa24afb4000000000000000000000) :=
  checkBlock 8 7 15 0x15c42a2c971338485d3ec194e5998e5879f42133329a1516113809cb0f4b8e52142125f42a84428e5869f53a7b1093b92e1f516a51165287294b0d0852b9cc4561e194853dc4cee2943d9339787f9390f4e626e5089a14a596c04fa99043d3a809f532244368869bc3695e8240e5e993b8a10fd729f42762a1f5ca990359ccfaa54bc5c2b899c24f614234a143e87d34a94508fa1cd3326729849ed161ec8490d3d9f41cd0f3ea952f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x80041b0008000000000000000000000, 0x822aa24afb5000000000000000000000) :=
  checkBlock 8 8 14 0x3e98c464697687d7c8f91f2fd22a653ac6c369221f44887d4343e9cdcb173890d22a5187d958ee8510a40e2a3dbb4fe992323f84347d72ce43287d435ca490ee85438394fa3b9fd3225c8c885245fa7721a435ca4292724f417ea0c998b8911227d20c4550608386c0d0e21c8690e8331c9c898750ea7b41c648a87d12781a1c869121d4ee992b8f67f76a74244fa21c0fb13769ed3a20c4360a8707293a7d4398e4e0a60df2b5188731a14428858289913149e0626546852bc6c4388349c81a4eed1ca7d248e54cc34428853d81d606124a331a15da9d3fa844353a0fb014be4e10651c2424f2f86b94e244c38a6441a76321cc808692761a8306941c64275064898c48897123198487aca449d0f4bc35ca718b8732521cd0a8cc243194621c8b1219388b8c9a4e60e31910e4583a9a5072786b960aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x80041b0000000000000000000000000, 0x822aa24af08000000000000000000000) :=
  checkBlock 9 9 16 0x11721c3f8698b8fd4ce0aa90932067b828a945c429da874ea5c3c8a942885a1502414f94989d3b476a347ebe4958a1828a1979f3094388701c4b32910938cacae212712350b41485c0ce68552a8c22f272727307d1964e4e4e6838682b882bece7210ee2428cc341964f0539ccd5215a9d3e446bd486886a35062163792738a3d52a551ac40d30521a8d5287e8ff3744cf5488414f940d5a39446bb4f911a3963211afd215f33789a1c3388547839a3432a1c2050b097c8850853990e8d76a4411f0b4092943c7ec2d1a10a5f085b96528d4c88d58bd411a732128f429131cc89a15ca4244688f265227312272a0c40ce61cc8347a16164ace508f3887323e168582a95461293f5ca8d12972839a16029908521e7d0e7054587d479270911e44c7f0fd469cc7ec6c849f68f85a4423c43e2e26616738c847916690e539a348791a7d86858a2c90a3c479f48591e858290508c9960a86842c164248a3c1058ca3ce211a8291ce6a39387311b0f24448a4c08543cbe7346a16a38983ee168f2165192f42cee22c9ba8d1f3320a28d0b4795e12a554acc22a974c84aca4436524aa5c22d0a86882acd1e2166d1263f835c5d0b47a150539c2552b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x80401b0088000000000000000000000, 0x822ae24af00000000000000000000000) :=
  checkBlock 8 6 12 0x10d1fa8320620d0220c38a2303869f449e1a21f0d3e8869fa7d4baa476903074bf4698b82f9d32740e1683408859d3290ba819073190b5aa0de2911e222c4594c3fc0e1a4448111642ce68bc34da05986a1c7a8971fe1b031d245d0307f94c2dea40ced096c9caf29075a0c5c9489396c3f9be5b0b869ccfa9914536919828819029720624e4d40a0c4b9064e4a98887f4c9d425c7b8183aa05060da832064ca5c5a25703379f61aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x80401b0048000000000000000000000, 0x822ae24af80000000000000000000000) :=
  checkBlock 8 7 13 0x4a47d3f49690b129859f5ea1d5fa8121e204f51ea7d85bc4388819c4fa1c4fd8687b07145c0c3ea1a0d3177ea0d02127869c5e29710288a1644dfa40cfe1850d26303217133190d20642e2642cc31108725e4efd3e87ea1c7e8fe7b448fd10d8bc643ea1c7ea22409148683f3e90d2325d3f5030b21a42cfd3e9ed069d041a328b22502102834e885ca50d22440a75e2a310b1164bbd4fa1c5120e3190692ce4e8b1038c85738a5e1a222830913b8454198c3192741c2d3aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x80401b0028000000000000000000000, 0x822ae24afc0000000000000000000000) :=
  checkBlock 8 8 13 0x8cbb444dda872161fced216f5429033b50ef110d21b0f3e83f633052224de4f0d3a8f148aa4444fa484857683ea2c88a328786a84434fa3b41edda758c90d0da1ccfb113884721a1b4918cc4c1dc78a148e87bd61622c8587d3990d2067d3dc4d529906b0ba71438858e25d449372265b3e842c548184f4e287226265704496d291123ecdcae1b4d31108534c14829198987ac0e530b398a91cc42d0334a0c8290397897c9e328720a0d2839390f54a2e1aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x80401b0009000000000000000000000, 0x822ae24afe0000000000000000000000) :=
  checkBlock 8 7 14 0x8b20af112e12f2745c3448a1448a94216993982953243d173314a7386899a064bc348512906f34c351648a9442a76622444e897276227b13248c2e26772520f70b788991cc4cbc41ec731327f88a760e42c49c93ccc9894a49c98cce22599b89487b3187a2c399117ea5c1fc879eca611c8bc3c7f39937206399fe4e99868859cc4a4aa7b0e63da1e4bc344883dc452efd899f48890525e1a1fc3e87d889ed3aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x80401b0008400000000000000000000, 0x822ae24afe1000000000000000000000) :=
  checkBlock 8 7 13 0x2169910f5185d439c410aa33890328e168906b4c82da5ce22148190a8b319f444874a0c82a3271368993a5053e92d106389b44b9f43ed0420e33050774c8a344c2e6e1f4898f5969144c85d3891212e713e95c3d6070b949cc4ed0f4b87325c0c66d45a844c9f41d47197897c14d20714b9a4e683938710a193a64265428b0922872736888c0c7334a0e3206f819cc2786993a0e170d0e61dc88ccd0621c4288524682772228188a833188911236919899dc0751b656214ee479790d93a0e169d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x80401b0008040000000000000000000, 0x822ae24afe1400000000000000000000) :=
  checkBlock 8 8 15 0x4548598c4c40d0e9793140d1320674a04ae24489889cd5025726a7b31c643292243439a07194082cd0d327f119243137690d0c6818bbf43f9020e6991338ca06270b226888879386310f206474c90d409cc899ee1644478a228707721486c0ca640c74ca4e6993f889a1ced0e9408ff0b12e21e7340c5dfa7d1fa3f4436672f8c888a07193f50e2143fc348bbf43fbc48ba048a4344347e7d07d869fa0e93ec348687d0fb0d74bf64e818590b20640c95cd662633da0c4c8871edfa0f74320691039c2d114c9f4fe89106408889d50e214811313d8329ec939f50f11040a1c8c9ec924850aed3183d98c41c0c86a0642bb4fe18c3e87d8890a8307d86a04899ee16a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x80401b0008000000000000000000000, 0x822ae24afe1440000000000000000000) :=
  checkBlock 9 9 14 0x3f43ebb444ddb291da7e896c2ced3f48598d0a42c3b5fa42dd3194187b25e31893a072d85bd442d0644d2efd3ea0424e7acb62a878a376828c3b946e922af5a1a14418a3838810d65d7acb43f92707b42bd65a7d85bc48588b1fc3fc2d178689144442ce71522a8bc34da45446517a0a1673119a287f42deb0d22e3b4813c6862071942c3fa1645e32410fe2072f85bd61a751ea3d4f13580ba7385bd4fe853b807385bc4889b65a44dda550f142840c2d1136bd51221a5306d204b69725211774d4cae7312e3c493c36520f636c34369ce227109d9cd2724eed86903889fc3fa26143436530335888c4c37c0cf622e204ee3d1fc2872d077a1a4f0d7ac0ce70b3ea64223053e913465da3b431a1644dda6d0633e8ed42a330540874a0481831a064f1906149c93a05070b01be23053b60609985c56762664e7f087196221ec409fd32750c22660622c40a0c409324318c4c899219fe4e1b46113940c9c818f699859f61aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x80401b0080000000000000000000000, 0x822ae24af08000000000000000000000) :=
  checkBlock 7 7 11 0x85883768ed8dc549691a3f62e285db191423c50620649a85db07047cbca18b8a13c616e90e20fd4188349a048f8b90d23c47a562259836c4486a2287039a3cf185836bc62a4545987f3e91b0b94a441e31523cda434868eb4144488a1b293e81fe1b2946a5d32f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x80401b0040000000000000000000000, 0x822ae24af88000000000000000000000) :=
  checkBlock 8 7 14 0x9d8c88346526102834bc5c23d670b1293f44ec452e5984ea5c1c61a8d21a07d4ea5cf71143846c64a91fa9708d94acd231308d11a1c4fb0d087cc5294091e204469f61b1721a47c452e23410e7146c351742c409114350e97252f151bd40e28d8c8974450b7a817d668b0ea3ea4c8183eaa64e225460a9889f52e578d834a0c30c648d11aa90712a682468939c449ce2832ba5c0874bca51a21c38a5d06a303ea2d5208d4450e4998422cea08d93a2cfaa91687122c41a4c86b3869111469711a0c65995cfaa92224650b0973aa424363285c165648c9c88893ca430a35111df0b97bd51e24c41c9c46a5c939224788f2ec6411b4d2cc344c5de12641bbd2ea0c453aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x80401b0000000000000000000000000, 0x822ae24afc8000000000000000000000) :=
  checkBlock 8 9 13 0x40c46cfe0757ec1d523a474a3d330b14210aed4688d4466e2167ea3494a22995489310a7b23246474c3ce68d26f0b0d251893146692061332942a34ca1c42fa34348fd2151aa339bb5231320a3e834c3443506a3246324351a11b1911b0d0754987d47c443e91e28e5e2328aa3d0d34c15524349683a8692ea0e1b0521a8d25a81874a3e16911114592b4788b1cc8f0e31948aa64e2350b08d4892d43526a90852f871224ae4351a226221cd3785a8e26a511a0871cd1b130e640de247c2d2222610a8d8190b47a454a03c65a852fa648687344c95a2643c9139cb6168d2524351a23c40c39c35066b85a9546f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x81001b0008000000000000000000000, 0x822ee24af00000000000000000000000) :=
  checkBlock 9 8 14 0xfd22e1ecf90fd3d87ea05f33589a441cc85bc5324a416e7b12996bb62649c41adcfd8b89cbf616811274a48385bc522f508b448f92367c98d173991740846e166522e1f285cf566814888922e40bf42cc1acba124fb0b788632272d22efd22e21ef13f616b340a44518fe4a41dcfe3ebc616997a851459a431534994318f93f6263e47ec5c7c9fb1359a04448fe990918a891103370d640a1c408f937a8c2bc9e26244fea176a144c8f12645924e46e32b1328b1041c9d2142c2dfa1fb134348c9fa4c8b265021cc7458991710e4487b3ea43137ea15da21491226243137ea1c226ed8c8429ce1699065398fd4390ab110a0aa594391142c3f47f3bcec4464e98cb47e93131c5d62830ed8c90a1fd0e18c7f106194ff4504390f31a8cfe5558a862a9d1461470b399294890b058a6f2788885859cc1c50b429171b3680e70f42c2c2c64e216161213bc2e764bcb10bf0b8ba0d3a42c85c540e625f4393a0c4848bc9d07152c87d11136a324552785a0d629d86885ca4911662c52f38839a149185c55eaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x81001b0000000000000000000000000, 0x822ee24af08000000000000000000000) :=
  checkBlock 7 9 13 0x45d190e62625b41c2c0ce4588b39cce4f0d10a4553a08139a1b1705789841c9e2e23d1a45447c5dfa857a810f27235069d0872161cd0d93a0cda21485a0d3b1552a8c21d221f2877690b21c3c616990818b88f205fab17a842bb4858878983990e8576a4494885ca50a252ed43d0d9684792721e7386c5dfa0e70b78bd51a42c8511e4dd1b88913859b442e2b0d047c2d221b487c2e2af552accb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x84001b000c000000000000000000000, 0x823ee24af00000000000000000000000) :=
  checkBlock 7 7 13 0x45481a1d19039c6c416430d3c91b42adc1f27d89bf416f139a897adc778aa64434f21670542a8c419034543d8b28dadd0aa122a1cd324383acc40ef2f43899243133d956324e48114622a1cca39ad4e1a214737d95c41946434833b90d21a41c9e072f0e6819ecfe4e48da041f521898972062e57089bee428c9edfa9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x84001b0008000000000000000000000, 0x823ee24af04000000000000000000000) :=
  checkBlock 9 9 15 0x4647dc5c7b1e28911522b19328fd22ef940acc5b9fa2cc5b98c2ce6af9838fd06340bd62e0f62e98c3dadc1d4814bbf6267d0fa28c872264a4d6226b34398c41adc2dd0f2f2362cc59bee4269328630d67ec4c7c8633f831c4dfab340903206b7206599462dc519672d8ac1de285166435e212786bc4fa1f48a9fc89839c4d12b7429072064352e7d0b348c64788a3429152148921a7d2b9fc2160640cfab7979151fcf699115368909952209f370921ac3595e4248a1c408f937a8c2bc9c19496a8e2621e4f0702663703908489962a3e515839fc456060973e9ee261ed0712135becca18e36b742a848da0e1cd1509221e428510a86885969f48a8811034142915242853da862640c2da5c4091321532730734ca0e89102164870da812070797a0c3a90e15d4241d066393848c548a9d41964221c992462b130920ab333a88aa44753da0c1d448c54baa18c8a30ee990fa4e64e2162a143031430d40914509350aa4c9153acc43a8754c9f4a1868850fa3b9cd037d95c40c85509ecfe0f31522e83ce444cfa57232287194183992f1b3ed048ba0e0733ed062644c2aa240753992f41899f4ae8104cd0a77899134b91907d25e83132ba1c8aa324543ba14214eefb039a5e6a25d0a7d899edfa9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x84001b0000000000000000000000000, 0x823ee24af08000000000000000000000) :=
  checkBlock 5 8 9 0x4383c9f5fa970794b8fd40a8c0ca5f488319cc1ce52874288d19cb61fc4a62644d0a8d7aaccb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x80001b0000000000000000000000000, 0x827ee24af00000000000000000000000) :=
  checkBlock 8 8 17 0xf61f47b4991721d629d04ccf6734b88c9648c9ec99bed265285887324d3a23c1ed5a7da4e22484909f6931628f82c25faa91524b88308340a5d262029710654a3c25d269d12607141926750eb270ea49bc52e0939648141a5ca947c1426f059389727a8f2762efd11e11f2f2c53a25df224c3e87d78a5e0a870a94793a1a4f97ea46121223692f2a4fb3d09341897479113e9229d0549f51f0109ea14ba0868525d113e8831072f2c458cae4e1265f04bc5e7b2b84c154a20a1f6228f11744424c36a0d0a18622445172f47a9440881bc4d227af1978404fa832021a47d27a4c15c7ea44a541a3e2e88a5deab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x8040130180000000000000000000000, 0x822aa2cae00000000000000000000000) :=
  checkBlock 8 8 14 0x3887197a4c49a144141fd0f0309cc7ce30d05f49c6cfaed01b47d906953fc9dda24f0d0aeed598730de59c2c41c3e9065f859fc434b33e87d2328a995da9348873045acc86917032bbb41b61a13d261fc9e8ef20649cae522cc24cb259ca6432f8286d1fc48a4c829052730d8195dda7d1262527d82a152e990d53f8d5368851aa20cde3550e6d0ed6a9fc8588690d7698d036a9d62a1fc40e1a7507f41c2c206633f9191fd06ed839170fe40e16ed214978ea0d61ad0a479ce1623e7da4e5723281c2dda6d0869f61640c86c2cff074c843a448c8834887335c5c15d32ed20e828730d2833589921a8312303769f40d71741a152eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x8040130100002000000000000000000, 0x822aa2cae80000000000000000000000) :=
  checkBlock 9 9 15 0x1154e8fd518ef28c5a8b51f71f216327795d4a87112434c2232834544c8ae15c752163277a953a1c4fd13a7ebed3351a3c4b4e21a49595dfa3bc8ca56465defd4e8ef10a434e2a3528ef23e8cbf56a9716a2953a254fb13220c51bed0a9d07d1330d14186a0c86919a3bed3a2644a9bc8a93231bed47072ccfe1fc3fbec3fc9c419218ca944a90d5292922b177da8c2cdfab547c2c8c8429f5de085a18993ebbd2e14b193f47f05f3f9fa3f50a975987f1198aa5c4b8fe85cb448656485124848983bf43ed071f683c2cfe95038a150d8ca16a55188f12eef1663bd195292446c9590734c84810de8f88f9be42894bbf56b051224b8790f20a3310e6fb839fd464648c8ff0d23242ca347841cbd0b2165f3fc5425677cbc2cc2c456165f3f8833ed0f0721a3c917465fa974ebb420443a527d869fa0fd909a48113177a260a1c4ef09777cbc47c2d4a0fb42c5442a5c7d91f0b1f623f054bbf546d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x8040130100000080000000000000000, 0x822aa2cae80002000000000000000000) :=
  checkBlock 8 8 13 0x4296a9708990a8c778fd1faa334bb48a8978683f8ef1ad2eaf112a38287f0fd3bd220fa7f4c8834babddad521a789032ccfe28c42acc528a593c36320b54c4fb0377820ca32cdf625ca338c6422aaf8196612ea38f844a8cd27f206ef7684babc86a2c20eaf81836c55467f206ef6acbc1aa835a8571cc4c4a58c9fa834e9033bc46656fd22640c731ded536a94818713f506b54b89709897e062950a9d12e478893481b5da896abf5463bc48c541a5fa1cdde892324367613a730d639c4dfa77a5d5f17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x8040130100000000000000000000000, 0x822aa2cae80002080000000000000000) :=
  checkBlock 9 10 16 0x30c347d95c86b556a2944c9cc8ca2a4c9150e6124737dc654b414e839bed468f036a750623c8691e9120e2aaf030ad48a81c50aa514b1535a8d1e1ccb51fa4aa261fb0f44c42a64d6a34b89112251c5497075488854bc640d7130fa7324269256d54bbf55e6f0fb838fb448fb0da41cbaf521a2430713b157d98d322648504c9b50a2143ecda994ac548688c945f7073796641444bf441546ed14651cc69d10a2156622a6f146853688aa8dda04f41a9445c6152a153b1920a7e837a8dda28c1b4998a835c554a634ebec295065989d4549096aa514ab331c9c07194a956a0952942cd0a5d968a586ca4252855286f06d529c62a44c5d46f5479033d44ca8c3d5214ca1450c5b86943429aa2153a0d61de5a7106328d0a44daa913786b40c368f5434b23ed120d63f9b50a730f5369120fe6d0d69d42a8c3f8939d5da1fc7aa3cda13a8f2c8359b49d4298c224a33ecda06d489d61a0fe3ed126d25e75769bd331513249c752745189d0b67f2ca661a44c45676832262243e9fce699132a337c1c939279b87521a21b033b46d21a76bece67d1f68f0fa35842c641cd1e6d24e1db1547a44ea634cacd5f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x8400130108000000000000000000000, 0x822ea2cae00000000000000000000000) :=
  checkBlock 9 7 17 0x4c8d53e5234b1aa22ab14ea0c0f96aa4489a5dfa6f11e4553a0ff510fe590fed50fb0fe758aa748287f4362af14c816cfe2cc8a91559cdd1e4322a9d0752624b5f2d548a04086cdcea73479191ab2d0fe11f3140d193ac552222a757891507f8abc4b299020e767ec553ab13183e45d3a836ce48b947156aa4444836b547ac1c3f83d47ac36720ef0d9898ceb15489151f42462a7720e1d62b0d78a64df0b0479b5aa2749128e0e274868489962ad50c6195468b3f9152c483a2ad50ad8abe5fa778b313a28cb386c553313afb0ad5191f0993683a92e871581891599fe5e1154eac48ab54449f22756228d136abf44489d1aa9799bbe2e87044cd5415fa7d20a454414aefd3cab52e23cfb1f70b1122262a40e160ea7f05b3292e8b56bc5323e46f26444845a2652652167522a115329bc4b9f6521b5157c90d41c2f91f153a817e1b1508340cc7070838d8faf93fb5522b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x8400130100000000000000000000000, 0x822ea2cae08000000000000000000000) :=
  checkBlock 9 8 15 0x415033f91aad0990ff0556a4c435324a8992548f90d23f0397c142d88fa4cff1556adc3991a1fb155884cc544a8990c2b18a98e1646446c34950ae255628c8b17ec550e3f43bcda45a552e164911221661b450b17e83ac648cbf51e08732cbc4e67621d2ab1262195630b3f919162fd0b1398ea8f23e2b5623a9fcbf1507e9193bd2ab14388f90b7d84ccc4eb150ca4e485c6492953fc1c3f9177ea5d269d04898d1e07d9b5e2990989f6998a8455326d789bc1e4489acde8f8587f42c3fc543c9151e4fef14984548f85ac41dc790f2fb8a89520e2c48a945f6653fa4c8c96222f1f2323f5f6479191f68cce4cab18aa1d3a41422a8ca0e471159dbecca2752a3f438bc60a931fa3c43bc55269712f8a9f24bc8bc7c4b9fc0fe3b9962ab13c822b19589953a875691744c2c5130b04388742cc642d127f7d87da2e2647da24fe8711206398bed330b3688756c54439260951ea6d8b9be169112e097439b44384ecda8793c551208bc7d0e89044a2a8f256112814388f05f44a1d2f1f1224ed2743bee2e112810c645d1547bee166d9c8204974ecda8f47d157cbf5aaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x8800130140002000000000000000000, 0x826ea2cae00000000000000000000000) :=
  checkBlock 9 8 17 0x3f435907484d2d523421cde47cd61ac909f4a6891113e9117e8fd0d53ec450ef911f7e9113548fbf5124b490921242d53e63efd428fd14d7ec85113e421469909313e63ed53ec1422cfa468889f43ea1df2235ea21444cb4458922627cc7c41cc2348611a4b207a6945c850a41e227d82823e7d8086f88a1c47c6b42912185111f240c7cfb056acbc224850614bd0a7d235f221444cb450e2209f21424349133125af9429f60a10a6b4b488a35ea12b42a32572420ee8fa247d04f23a169a691192165648a348c88d2151996be5fb1720e4452e8088d0ee3e91b177ea744b8859ad0a1f43ea5e0212f1107d3186b22e45c97309f50e857c87544412e6b84a1412f2f42cb4249093e411e427c9847c90b28af927a3d0a1272165e87458872226920e9984597e5610b3d0b30137cbca2be52e7d82821317429ac45c22e6b4bcbd0b2d21680a228d7a844a2c23f3d43a5c9ea230122210e8512e8d96be5aaa5085c849d09d97a1c93a6e379fcfa12d88cec23240a1e5a853c5f225e7d0fb1109dc04a245cb221d0a46be4468d211b2d7c87d234f98bbf4445213484065a511a49e8f130d3490c1e5e405f2184690fb0725af942c1440511222186421a50f053eb552ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x8800130140000000000000000000000, 0x826ea2cae00002000000000000000000) :=
  checkBlock 6 8 14 0x22e873f410e4ec7a99e871723227b054650b0b31a9449c90a332f14320e7d286529c61225422c858fa42889f4ad829050d6458449f49f116ac0d0e971224789d1f263859211f26345d0eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x8800130100000000000000000000000, 0x826ea2cae40000000000000000000000) :=
  checkBlock 7 8 14 0x2072f20e7c8a282167b097cc7c184fa41d0b2197a4c10b2149add5b0512607923526978ba747c89d1aa21ef544a647a931484f51f2916a98e163e425d5b0520e245f21f4889226b4bb544e9f23f5f6164f915b053d41f4e2d515a6a9cd2f1743835a5c398d647a0e4bbd44bab410e47be475488872b48bbd490c142165af91337e90a6b4bb556eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x8000130100000000000000000000000, 0x82eea2cae00000000000000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x8000530088100000000000000000000, 0x822aa2caf00000000000000000000000) :=
  checkBlock 9 7 15 0xad54c1430922f92663a9f2222444ea979dbf489a0e11f90a5dfa3e5211f345037907152688a9fc2fa0e7393842cf7219ecc4988f9505fa7d4283dc1c83c541f52f2112d8abe44b9fa43489cc486d062a7523624e40ceb15868751fa4398e0e7f48bb4878ca0949ecba2267b195db150faf924e769f27f48ba410a3ac5d06107059587510a214fb053b4f62a4851033f9232d1229393949c2a50610e2f313ac3424686819410a1a46627586bb62a11c39c3c1a4918a87d88a0c3f854c1511868398913ac34fa455db310fe1cc9103a89e539996d0f278387ea2e21caa6b20e61106851fa829522042a62efd41a06754bb945690f0fe55227293a858c84f912e750fe1064e626870ea972a9f5fa0ea0a3293f83fc560a4f5f206b90c4c90863144fe1fe4f1576cc41fc3f9ce4e07f9498c8b87f31a0c4186307f31a0e430525af9309547e9073f87f9383f87f419db21309f50a11741ab49e9290c7053fa1552dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x8000530088000000000000000000000, 0x822aa2caf00100000000000000000000) :=
  checkBlock 9 9 15 0xeaad08386b948990d878ef569ec8481be27095690a2b4850aa7a92b849c60add21a3686d9881fd0ae58a821612588f522e6b368633fd2c9d8858b858cc47f39c3c978214d6589a62e836ea3c18430c14f623c47a0c419adba40c415113686b7ea0cea1ec2da1e6b08b359e44588da2d0647e0675121888f106d9dc448f8fb053d90514594bc4eaef10620a7b38845c3cf21041ee025483d986127108b8286f8b9e4d61b50f0693988b1b507093ab7441d1578883a1b0312186a2cf2ed5688306d41a144f6223e5de44487129749ee063a43dc1474c4481419f41ede2ad08f9f447e2244662e999877a143bd0e6d22d066b0fd8b87d21a3ea2e06116ad131404fd8ba22ef07ea1b1740b9506755aa5c3c47cba62a07b74c54da1ec870f94586d4391c4a4f61b50f1f0f67c9153e4da1ed6ae9968f90f9439b47ca0e4a5eaed0ed8a88b8da3b4ab159d90b7aba5064a4f922c9705f8990940d2e1df293e4c67b3e87ca047b22a455f2632128581b656e98aa0d1e25225e4f0d08690d768c65b3d92e7d0973d90f31a3cea40ce51032eba47ca2a549071ee070d040e36637c9f4174b63e43d96d0f31a3c2155240cf94591503ea15db1b21af931a0cfe91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x8004130088000000000000000000000, 0x822aa6caf00000000000000000000000) :=
  checkBlock 9 8 15 0x424ea22d13428f90fd3aa0e360d26b4243e5167921245c34c56367539a5c39873448732251e4c60a1f6f50e68f768978738288991b45ab5db153c8458879ace6f51da15cc61ea8941489bb4e67d42836a3c7d21b3b11547897d0e52f51d4256733e88f1f64e11e3ec9e6611f3397c15ca9907d1d61a214e5224424753690e1d51269398419ac8922a1a4c2e52620c66b08321cd72f84a148a92f848d2754784783aa0cdb1508386844954419d4e647bf56210a478fe6307395ccc10947c5e66184868750d63a9b51f1741cbc21e562b44cc7384a16523961a22a6d07336c251e7b10d1cd068a87d7eac60a23c21cfa21c1ce26b1a284ae126d82bf43191b3988947a15f2106ad09e20d6243439a3cf6031a3e62998a9b422e82c847d8638d91724e8bd0ca08ff1b398fb20d1f159886b184f908d8e745898399ee0b213ea15daa11ca0d2734b84b9cd1e21a4366239a0c7aa1e990f53e8e6971ea45497bd4da25f0922aa098c27b2141a1e6942a3cd622a693d418e6a7a9f5621fc93c3447885459194c93186ccc47a1225ca64ad072f1f64784bc3c6b3e9092855a0fea142872a5c8f25e99cc61a7b2361c61a4a44bcf61fcc67d47ac60aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x8040130088000000000000000000000, 0x822ae6caf00000000000000000000000) :=
  checkBlock 9 8 14 0x1068f10647a5c4b91e7506d41878a1a8383c2c1247f8687dbc4788633e9fd061ec78a2a6312e779153fa0d1eed07f8587abc442dea81c34ea0ea912168687f36bd51e2047a9fc750731fc3fbb48587f9c9d61a7d83823c45cda7d399ac40a1e4787d819d52e990693690e1ec7687b369d43d86b184da7d4b836cc50b08385bf4248753ec150220c455327ebb48a905106fb98a14829053a882a15da1da1d62f318a87b1ac238f6752228286b07e758ba0d2e6d4790507b4bcf441a631510382a0e2662a7f0f64787f4cbb43990e1ce0e26439ced2e0d26d0e7073f91726307265da7d21640c47cc44b8aa0f6413683f9f607398891724f077e81fcfb0725681a5d327586a844b8ba1225d7889722c42e8294a444592f2707b31a06f512e83095c1e16488913f52ea18687f0d28f24420cea7b091264eb0710d14ce64883ac5c837ea5cfa1233113248c548287d9fe2a8f0ba20f2d85bc50aa9111818831d61a1d51e1c41e30d3aa0d02106970f141c2d22b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x8400130088000000000000000000000, 0x822ee6caf00000000000000000000000) :=
  checkBlock 9 11 15 0x8b05d45bc41edf64b8c68f1f6478897887da3e169912f42d32489171a4917ea8412f2bcc414df6652662630d8183fc0e5e2070d85c148d8570ae6d0e73520636897c0e1b0507304f99a07052ba5e42794c82661b050978986d06f39a2436a5e36fd50845a244586f418fd224cb1b0f612e3dc0e7241c8306341c0cf93fc343d9f21ea6141a3d227d08f1ec23e2e22e8f368f108e8f0fa1f278c6c7d23cbe7f31a0d221b46320a18d2d89a161fe0e7322640cf10da574586f0db0b39a25324b4b1454f922eef20e0839cc9a7f2462b2909e0f941cfab13186d4847cd1442cb1908b10ae0cc9a6f0de7f8acc42c6427c9313f5de20afd839f4e618c8392e91115369cd071b0ea3e4c63e4e618c488f931cf5068f50a140ae46d0d82c84f22431307581a2b1b4291322a464d27cc6dfa16c0f66b22a55909e489821cd63dc4e42857884b95c13344cae6b4ba2c1fe0648487278650579094444cd63aa5d16f14c883028c6e620a3318aa1425c3e4fa858dbf542ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x8000130088000000000000000000000, 0x826ee6caf00000000000000000000000) :=
  checkBlock 7 8 12 0x730e68f106970b147c1445d121066d5883d91eb184be44c8971070b48842d232921681c6d524ac2466210691a0963170998789141c2d0af51421423ea527323ef14b8789ed073a8889cd077eab4224225070b083429faf9488fd0d23d43abf5021d51e830694191f1120640d030511e40830a0440a1d06f94bad422444c2d2223c3d494c4e1a6b206479e2891e218c31a0d1e1ec47be4fe23cf144a456ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x80001300c0000000000000000000000, 0x822aa2caf08000000000000000000000) :=
  checkBlock 9 9 13 0x24c948494987b3aa5c49817e2e934b87cac49347c2422c22e62f9538892547886d6a91f35516a706d1bc24a4c3d9d4fa78a5dd2454a72264548ac051f4b91308336a4d02ad1620bead498369173ea4d2e3e4fd479e2ef84a1c4991e24d1323dd211e8310693729173a5f24340eb0d7491f78c0c7e8613a4be3f51293425aa41c45c4c818f1355123c49691a86b5626e92064350b83b954e4548f03ac1d4e8d1e2ef106435aa42e0e11ed54bb95529111218411b318ba15262371111e2250212b9889897e368149c5d2e1628306d41a4c41c1c24e2e9708d3692e25d2a2368349a3cf1548610613d9f44591e890fa2227d47a548992647822c3fa4cfb0d2531388a5c8192211a36a4d1e78a9dd2205030fd20d029308b25506252348c27d49c44479264b81f51e6107b4687b0f64bc34fb298881ad072912d778fe1228349c1e16a911e2562242e060da8106d40a1c9149a9dcaf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0xc004130081000000000000000000000, 0x822aa2caf48000000000000000000000) :=
  checkBlock 8 8 14 0x116428fa9925408d429328316623499419f41f53210a394fa99419ce167f12e1324bcbcb14191540417d0729328fd106539bc46c3ce64a4a70949947306d2fcbe2e1a52f11a7f59a0c265670f858734d5011160fa4aac4853fca60b1b06d988349b453acc424be9397880bf51a2550f0fafd5886d1f6931068789abf50921f318b8833f9cc214fe21e738b87d4cace16215090b336a6a8086f162429fe531b82a3c49841a3c20a7f8da4cda0fe832521fce2934287f272fd46820e173124e85a2f093487f20a415262167f479b42167f4790549a1485a2e42d1747a34e6d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0xc000130081000000000000000000000, 0x822ae2caf48000000000000000000000) :=
  checkBlock 8 7 14 0x9708f3f88f4887b4acb442e3623c859365a6d21e20d2d12a75858538e70711e4c4fb2fc2c4994e9194a348581f5070b48841a4420d266d09141c1c39a22978d86b04697cda4885891b1112f17348b14aa0c41a4d1e08348848a0c24507078da1f0b7880c28d4190b0758dc45266d222fd2168ba1e4c4fd889a424cda1fa1fb0735a347ea5d0612731479cc23652254ea41d0b49a45aaef10d25c8d48841a4449a1a1f51f2f236621f52708d262379d61b3b09712eb33e8972cd1b1b046ace370f0b38dbf62208d78ca478c3c478ce83085788932565a3c61b150fe539261d4931329101d51b398688d435e27f41c1c3f8fa039994d67f4692f1fdf61cc4a61afb3a87d12641a4429ce70f4cace16e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x8000130081000000000000000000000, 0x862aa2caf48000000000000000000000) :=
  checkBlock 8 9 13 0x1cc9542c879261fc3f8ea9783882ab5de11f171fc5092606942d1e938ba141423d88f286162e9fd0b0521e42853828a71fc948db0d4788f4140c2698b92b82ab52e2148a9b4691fd26d56e90f23c973f45091e1fc8323d2a23c95c3c9588f859fc458593fa160add3ec244592a11afb25c1bcbb093f86d20d262166d20e20f2989a354e77841c34869f624d07150ea4691e9721a2656617c7f21a9983886c1c948934cacdf70b21a43486bee2a10b3a8c67f08690d3fa85f6938387e9d48d4bb55ca91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x8000130080000000000000000000000, 0x822aa2caf49000000000000000000000) :=
  checkBlock 9 10 15 0x4348d48bb41ad030eb016a88d12af906b22a94c04498f981c7c8aa3e3f9e5ab0943ab445422a6b24c3491b212fa3e850871f2499325f42a45dab30479cd2e25e9705f36c552623c43a5d1511e1cd2e7521a436623a62a9350881a344988711e45234b66d21a4bdd3155388f093265067dc54435063ecea538fb2430d4cc1c4c825e5f49a65f6b38584ba34858f18392e7f0da46cca1e2fb85a4c4a8752823a845682638cc6d0a0ea8f2428c87547a5c3f8638cc1dfaa1049a360e42c4c87149a34be1fa930fd49a343992fa1a06508734796cdaa77690d07576c543b4ea10e5f206fb3f8868c6fb49c1c2067f438769ccea3b413e0e7d49a5c24c479cc1cddb0711e769b69612f3b6626d06d3188f39c54319334385f1fce7072da9daa21ae911a2068d2071508197498ba4478e649a074122903469b4598369d44362b0337c2d22a723621d660ea49c345390d36c5429e1a40c851261cd4e6d8a92d115a0c360e29c2364f2fa4d670b4883691a7321a08f869cd1a750810db2f48a4c46c24d670d368753e87486d599d51b114ba65eae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x8040130048000000000000000000000, 0x822aa2caf80000000000000000000000) :=
  checkBlock 8 8 14 0x10d3aa76295ea7113a7f0889f4479034b9ac4bcece22248f3fc14518a58683f9fa7b4e881112a31e27b8290d0a71de61529270f67d0e9779853b1112e51c15aa0a53e91e8693b2746440a06465035988153844bc5464648cc341672738a3d4b052062072738881c1cfed597a1c4886d106814ea06354388833493a2064ea0daa9114e50d0f2b85f43daa8f5281d31986a945394a7ea244087a9aa7181a5cde13b03206348a70da7197a24818712741ace2d541a5c5188f93b0328cae25c0fa5b31c9c41bbdaaa543c5c5189d3d4f61e2910789aa75489134e9ee0e40c51a064453a891031be5229dd220c1864240e530d6a9354ea449486393a3d4a1e2a71d23d8faa5105528a57aa3c479e23da45670b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x8040130040400000000000000000000, 0x822aa2caf88000000000000000000000) :=
  checkBlock 9 8 13 0x8bbec8c91b2f2068bc7c1f5268b905959110fa43c5e06970a93e830917779f52622d4f1b00ea8b97ace4e045cbd67278c8a308d2a622930a31d29346c5c3a88fc0d0e1163a63711498a31d228c54c6cbe938b95d2e0f68d1113a51b1710337c2c4650e23275498878b86f0de91859254f0d222548890faa9093779530597846926a98b8a722416ea6570be8d105598838ba1c25f055990531c2c2a61a82877953338b81b5070d858e90832b8e946c5d0b33a4e4e1ec448fa4a51146c5d0b0a94990e2a51b8584b88d54a0c38952a31de1851a54a4e2f2f7aa3c2251a1ecef1128d11a40ddf2f4392f0ef978f6614981dcc23aa4c17e4e2254e3eca30833ee4e8f2b98c93831c9c9741874c4526ef12747867538a31223097d0e097749227749a362e0c649a3c478f6a785a7444d4e44c9dc2d2610b31a9c83a1693939074b85491220ea730d548f88711a933bd29309127d26253849a0697126a78387124c2250b49a064f77cb4478973e8469ec43a26a730851a3c1847b31a9d129d8889713b22ea94b8a9479ac468d218454ca43b9461a5529721e5e9324e4991318e2e8581851a9397a9e1ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x8040130040000000000000000000000, 0x822aa2caf88400000000000000000000) :=
  checkBlock 8 7 13 0x2241fd670b0a7448834b844a0ea721a976aa1c275064481f5fa46a052e41cb31fe160752169d3b94f0722486a0e976aa4c4693a1d48111a938b849a041bc8925c4e92e8d3562e1126f85a9d2224c6a87d14efd14e6111a2353a979dc443f52e25c1b52e5191140e3e9d4686d2631128dab1743c4c4b897468469841851e2361b29548fd28c519272354f0d02354f0d939df2f4383ea345988d4b8892354f1b0fd438fa1e42cdd2539851a2ab291a5530d1521f48797a3d2610346a9c538a324c8d47aa424c8709321cc28d539b418c933f41466d21d1e8d53a241ac814684a4e28d2a60623c4794f23dd28d0e2a75190307d44a042362651c350e044a35d31b122244339851a54c34469fa8149a5e2e1230723c83912a3112a70917e9461ec7f2451e53ace16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x8100130048000000000000000000000, 0x822ea2caf80000000000000000000000) :=
  checkBlock 9 8 15 0x14a0fb294b919479c45993a7f059a3cfef910d52817522419eca58a8ef112611620fb4510d5887d4eb554b2714a6a93a9a8275628393c562222afd1de7ea3c8a94e28cfe77b55f2071869f447a9c7a838ac61aa50ee86a323fa744661af90939f50d4b8974349dc55062948b1fc1c52f2781b565e8708f11b23c51b567a85878f921ad523d0623d4e12241c541dd22d54e8fd10335498c54da4554a8310a232a52d90614a7151a3d6225ca312265162454f53891512e2c62af57ec6c528f58a8f9308f944d4e1f52f0d226294a7488e2d5378890b3388fa97024962717aa941c5ea651f222a69539152cd220e3155286b0e2a547d2f0d1195187c9843eac5062cca37da3c778ef4ba2a25dfa3bcfd8f91522aa558a742954610aa5115294b72731891106a525ce216c4ba0dded543c5c144f507f419b48d9f2fd518d50ee0d67720e770d21afd041a2f157ea24227158690d6abe5221fa890fd898b31f48ac36521138acdc455e30f1aa21b1578cd48a8fa1f5aa8531a449d3d815cdb1b0dad51156a83dc561a9110a0c68bc54da20c7ac561a8f0718687b47a9c518fa8911249c81a0c5190644c54b29d52832b54fd14a8907d7c87d528a53da3c263154187d0924ee2a83528fd14b153da75630b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x8100130040400000000000000000000, 0x822ea2caf88000000000000000000000) :=
  checkBlock 9 7 15 0x29c5381c4aeb326222cb193a0d1e5d1f245c45a9e3624c97c5d190c65392628c9311b98c5e7b0b479b4195263ec8f8ba322244492722ea3232631313aa32932c849cca8358a3e169d049a3e161c413a9ea0d1f0b8a8166759acbc40e528c83e98c71a2ac40831f5628f3186946a4c23d1a2cc9397a2b171260ea830da9347c2e4e3e50322e9722a8ba1640d3aa789c344b83eac447a4e4e468fb1628f10d4b88f10d58a1e4e710939ea522461a5451e8d8b88322a4ad0a9308d42a2b2916623652435298ac5c0da4891a6f868b347a9e16f509dc9e221131f1120fa9d93bbc0c727589062748d44a8d0e058a1547171ec4188551a1c7788ac2c1b622ef97a4c8b8b145449cbe16274894688590b9990b4993c499f28577cc42762e8584ebec46a1c42c2d460fb111df2f49c9d1e24c9110e20e2eef07d49c9d2e04ec9e2223e2a11f2727649cb7438b91549e166322e456171312236848c34319b6160be8b0da9746a4d4ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x8100130040000000000000000000000, 0x822ea2caf88400000000000000000000) :=
  checkBlock 8 8 14 0x8f0d547a9c1fd670b08196d4e4b89759822e638aa9c44a5daa870d58a9152242facd4e3f50d07d0ee8d86b552e931fa1d4938b849c5c2253a6a8d5378789be16434f10f946b5526a748831a8c4b8d5519bc7e84d5ab1553846c44455fa235158688d6abe5473b0464dab116212e8f97e068d3f53a25e1a1211132d81a8dab1743c4c25297a184ce4ea722a23cb193a8c28646c352e53cbd0e10e3e86d4aa3c4a8973e8951f4b1939fc2c64e23c973ea352624ca308738859c0d1a970e26512d0bea346837851a24b32fa35261fa9353c6c22a6f518690fd34a4c7ea4487a354e1272714134bf4910be87843a8c30a4cb32ba352f0d097988b10a344967297d8b1162950fa930b35386d4aa1e4e2cc25d466f7ea3e2e454b3089112650858d9e30f31a8c3f92a48a3c1bc8d868899bde248a9e16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x8800130040002000000000000000000, 0x823ea2caf80000000000000000000000) :=
  checkBlock 9 9 15 0xfd1174e89d4592f2c51e20f3b414fe0fd0a2797ca3d0a7883ac1420b2f248f97ec5c9d899cbe2e9d15a4be4ef14b850e5e97040a752f1712ef90977c83e93a978bbf422c853e847c5cf17c81a50a7d2b43f4fa814bc150e2747cbf5230912f78a224243e9133120248c6e2e11b1145d2b3c44bd06468978bc6c12f118d905789a48ba45524151120a852342160a0ca47c9e22891028dc1d62f5106214fa25e8344424a22444fa974e88708347cee0210a7d111309191131721d0a8f7c82c8429525f0a94193e5e858617c9b47c91158836cbc2c9634542895cbc42962831f206158cee5e85cdc9e7d8291104065e838bc6c85893cde222227d8282231b36aa41b51b8ba1445d114ccda9b93e5e8f7a8184b1548184fa548fc9e26f272a5161841f46d9b9064f478614bcec4589e9f4589b43692730a748b25e767da1c9e91f4392788c0418425a6188a3c979d8224fa1b65b1143be5aaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x8800130040000000000000000000000, 0x823ea2caf80002000000000000000000) :=
  checkBlock 8 8 14 0x4253a1ea4393b162215ea4399e87171f21841b6768582a330b5298c4250e5489d3d487369f21626711a4888d58846ac5526f0750b18b8da6f429052c5524142a60b098cc2c2c49d1623553b2f0b12129d9d89ed2e671727a1d4a8303e5e26ac143564235622830819f6127c8892128323e7d07d15b1f84bc60a11141a95ab2f0897a9097e8753e8fd4e86d6ac5d0e9708f0c2837c8834e89d08587a3c6a89d13ab19388f42a0d4a40c84830cb5f210a910f5429aa40d3a831f2416328f5298e163f40d590a0d2e06131ac54b0506a89d2c64ea53190713a2c51f2741c447c94a13a8911ef909d2c51e2764ea50753e93a09e7d1adaa9741c5d0eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x8000130040000000000000000000000, 0x82bea2caf80000000000000000000000) :=
  checkBlock 7 9 12 0x9486d06d49a168f4e8934bc24499f228c3ea7428e3e49ce2ad13a29c455274bab4e24547d0fa9d1034b83e60b1f40ab4ff2f84a1c4784a4c2106129307d49a352e1f30b5388703ac54f70b20e85a9c1d47d3fa4d3a91056a75071222447f4e9ec41a5c20d2e1fd47050a33fbe48390711f3e83aa2d5a973887cc0c8b3fcbd0e2744e883275221d420cf69d47c5456be413a918ac4c4ec1e16af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x8040130020000000000000000000000, 0x822aa2cafc0000000000000000000000) :=
  checkBlock 9 9 14 0x459528f10f1fd52f50754786d1ad3213d03206a5828368eaa13f891075509fc3e88f1fe0aa998843cfaa97aabc28dea11c50a0d5e0af86c9e0646429e4f0d28c3ec47a9e4e0651d64f0d508fb1bb1907d29e4f0d0ea21a7dc9ce28f52abe0a28432885509fdda870fe0fe8d2955208d36c4c8d88d549fd2e23e0a11a548a982a941fd1a0753fa352e1fca523552f597a4c4987e94e285f610d6e97485469fc7d886bee8e8f23610b1b21a435f6753fa4d2229441482bed4a8f06d44836a24ee1b4fb47a64215424dd2220c416428f2454a24448a9d32635782fa440a17d9cdda06d4c9dc528fd28d427344890bb4358e651a14215469131899891232455da992acdc21486d5e66fb3dabe260733c61e6307b488a30e67b10a123277d92d3c61e634683ac6c3a832c6d0a5f05f31a440c72778a52fb49aa4319321f663518852344989311a7f8dca49954a3c21e49c6dba43c78a35461358d9e30f54a9c23d4a08f97bed3221e9129487a64c611ea51e242a443ee5286a06993dabdeb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x8004130020000000000000000000000, 0x822ea2cafc0000000000000000000000) :=
  checkBlock 9 8 16 0x3d4454975694f090569fe12f93b4468a54787ac3c235ea7f046ac5ea4885752a3cc70b14a3f81a65e1332f3697c58a5e0d28590a952621ea50fb93a1e3f5eab108f7a87348a9c17dea17d2e1b47e97c20cbea547a4e2e214489270908d24d0a1fa8d0852fa4c46c3e36f5033a42850bab125258a0b2752915414a520a1068590a4e123f43d9fc7eac4938b10be852649e518853481f56263028a14be933fa0c3f9627e8733d8a517d26fb7aa3c3f9320cafd8488dc3deaa785aa4215521ea53aa5322941b54ea94783aa441854a8f7c8508479d5227f768a114b191427f0a2a64ca47c54294ca47c242461af909128e2a06586a4486a84feed4391b1dc428f987a3c39a84428a71525d478831066b3e522a50a7939155483c96cae237272a4850ee47a4682990ad4b8d21a542295f214b0925e85948a2c643b9c4454ca630f222a6548a643e522a512229491319faa18685398c52a0c3a9fafb47a1e2eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x8000130020000000000000000000000, 0x822ee2cafc0000000000000000000000) :=
  checkBlock 9 8 15 0x4ba348697d0e21c235f623e16046ac51f1743a15eaa311510afb4c8754888508f3aa4442ab4fe10a56c543abec34840a15423e47dc0c1ad0285489fd0e43489bf4428a17e889bf44b5faa17c98e2e1f61662a991052b532f104d42842c54ea24440a15421e30504de1b15489d4398f128cd6854c98c1fd0a1427f2462a10aa124506243337d9ec1d4e6454f14c88112d51a443c50a244454da739ba64c610aa10ea911e28aa64489153c4788f12b95532fb3dc4c4b451c6d0a23623c47c6d0a4720c7d9ed22f585abc0769fab11fa8d7a8b152a3c2148d7a88576a1a0fd588fd46bd458a951e8711e3f43f5628f0e64794e8d7a8b152c2d4621c1fd22244f70b13218cfd4388dbc48d8fefd1ec879e29985bd44c9f23d4fd10299858509fc3ed330b3d9152843fc6494c5d0eed11207153a3d2208385c6c8b90b47a9cda112488851b62b0b7a885c548b88abd6161eb1542c7ca1d4e9186a955ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x8004130018000000000000000000000, 0x822aa2cafe0000000000000000000000) :=
  checkBlock 8 8 15 0x2243e9ea2a5068f0fe9d14621a154d58abb53a0508a16ac16427322a1b450b5450c560a1f67776a8c4553a0a7519e450c560a10d53a8ca122a4e61a9d7698e4e0791b68b15388509a4898a186be5fa1423ed3a1424e9fcf70313a38a0c1aa7f0e26ac54f240d150f938c343fb54da2842a9dc3fb553aa397a1c528616a9211424d449e36652961b390758083294b45869240f30d8a88dc9ceafd1fa1de021b662d54e8753f406187d0cfa3ba744186187aa51e0dafd0a77ea24de1d47ea241aa557ea84a5077298a139a3244c79101434ee47c9c404ee938125153294b2741cec354faa13183187d8996c298e6fb0d54568e837ea750f17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x8100130018000000000000000000000, 0x822ae2cafe0000000000000000000000) :=
  checkBlock 8 8 13 0x651160e27ca2e731f30d25ed543a94465f28a8ed6a915224065859b62ad50fb8a8d5224354a13798e2e3e47dc5616ed5190b3547d52a141cc37c5c0c70b2ac5440a5aa288bce4faf903d637170a126e7131a723d51f0b8a89bc548aa2717256206270b7ca8d0afd0ef42c8592d439b5aa13136a0ca30dafd0d54186aa628336c2c1fb3b518fd1faa341a1e2a1df1121a3f62aed1033fcbc15420cdb318ac2cf60eea30833686351c5c4ed174191e4a4f70b1158ba32106368fa8a98e170d07d4388f1470b8ab554a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x8000130018000000000000000000000, 0x823ae2cafe0000000000000000000000) :=
  checkBlock 8 8 16 0xda2151e7d1f24ebf441d3a3f60a3f418c833da7622d514a3f408580a95aa9d418f90879f50a4053aa5478fd106a50a56aa750f171122151e09c9f4c69d143056a8a97ac2c7e8693f5aa1f345216216939b4c61b47f8a86f216630922169398c9a730e68f2163db564331082c2ce607f399376a87f44cc642484484e6897e9f50a0fb8abf4262a13798c7c8f928418d431b37c2c20662508f947a1c3d50a19432a144c50aa18ab554641ca1538831aa419b44c61b1510a1f43e9b5aa464550799c9aa28ca142cc62a1fa731fa3f8ef371277e8214ff318aa0e0f0b0fa6a8d50fd9da3c98a841fb3b518fd1faa3419b62a206a10a30fe51c9e2a3bdfb3b83a1c1962a44cee3f91522b217e9de2067f9788c83fd1e2b3125a23e2a1cdf635431c55073b859ed3aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x8000130010200000000000000000000, 0x822aa2cafe8000000000000000000000) :=
  checkBlock 8 8 13 0x14e5087ca163e3546ac543f5ab1f7d87ca048ac34df3b2629689fc84ca274739a85f3e52d2750a10a36c84fd6ac5c6a820cbe44cc444a3d0a46c85863448638da3e2af501bd02f942817c8a9f26f9da15da22afb2853a4541429d8bc9daa10b9aa3422efd2a223e2e7dbb62a2163b4fd8ba3d12857a847e7727232f921b1711a8510620e1a215aa4641ccc70b214464cb0d3551e9d52ba47c89abe438921379aa2b4e61c62aed9d9150479c4d55491a9311e23d521fa896a8fd4683c893549947ea34e70b7a831c2c870ee8c9aa4648d85aa54add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x8000130010000000000000000000000, 0x822aa2cafe8200000000000000000000) :=
  checkBlock 8 9 16 0x4ec9d9850190a947f1aa0fa3747ebb5f68b2fa1247d192428cb74486020da11cfa41d1622ef52a1c22e4991720c933ed140c6593e90f90c0449a2e8c88b98c931172da0e1624c43846a1c3e91a9399c9e1a0b2ef455aae921624e6324c24a0d2d1060c28d4990f20cc73942e1a23493c84d580b754a8f1ea2427b528fd11a444f6f50f6222591a6421ec8d7a9aaa5418fd1f67a8f56aa952612a17c953f6160e729255aa3548a873949c47ea3422e45a0cd59884688aca4ca37c2c2486f87c5ce695020cd2fd8b83f9c4fd859f51e21642daa46cc446882b5435662694aa3d4ef51219d906277210ca19e42831aa7d8ae19d068798e2e3546a9f66307d9c60b33082c84d20caf54a83dc34f54cce24c4f56aa0e162346909e3487182a033b1aa416368bbd40e6fb9984a93d062346a9a6632149a95baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x2008040530008000000000000000000000, 0x822aa2caff0000000000000000000000) :=
  checkBlock 7 8 12 0x24448a850d1d242894c344eba522990a728490899274e6e9878a121a1ac9d74a45067b1374151e1d29939c9c485da1b4284dea3428770a19b9ec968d2485da6f48c4c455069684362a4e91150a0cf616c4e83fa8532739392d2644e9327d1153da5aa189c1c4e8958a374c3c3a4ee51c550a13a774886912b748ee9d41842890a153a274869a52263264f610a730913b8914798e4e21511121489a626a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x2008100530008000000000000000000000, 0x822ea2caff0000000000000000000000) :=
  checkBlock 8 8 13 0x7d9e83b98ca376a141fcfaf10a720c3f9f424263428fe7b9e88529c1b4df2176a4428c1cca378a15322642430f4ca14f60c65f76a7420ced14e94c4d224a487a6a20d0a630d242876a1522a10fe1426387a74f623c509fc29cda9126289a067b031a44ee284fea30da1cc42a8c42cc53b0f010b3151c3c7b4ebc533150858a83da266110a3793110a539be2eed10d3dc5522f90998a80fa699ec841dc5198e7b154286345481a2b0d48831a3c1dcc69153842c844190a2140ef3142932730c6a387c553aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x2008000530008000000000000000000000, 0x823ea2caff0000000000000000000000) :=
  checkBlock 9 9 18 0x4c85b43d3a7313a8313aa324296c4c28c518833f98d2228c3f8e67d4cbd423ca78784ec844c8854d53b0f3989d4183fa6487a5a917a9214b6267b0ad3d87b4189d246120f69d132ad122a79883a9525d1221cd32424f69d4789d262990999693a9189c540833dceca71d43ec4d22f91139681fe6289ab4358793f87f39a267d4c87505b20cff3126e419ed3b0720a4b496a6496a75e22754a07f96a8420ca596a45f22228311e4ea9443e5af93d836a3c18d4a4b4f69d03d9fca1428429332d54c141fd421ec750ea8548be4106214419fe5a1033d3e98d224b4358fe7d07f3e9cd3221e4187f8398c4850f23ce6419ed3af1988368fe3a92d8389698c4b60f293da44428853e83dc3c3e9ccfe0c67f83a6494818d0a819ad2223c4c9ed52a57abbc90a5a5093912d7aa148d94625af5429bd22214ef4e851d332178802495ce64f09f0d3e86f538732165b210a349d1e1f50a10d51a9cde910b29d368833c49080ee6f4cc85e3133d84787754c8348cc44dcc60db313b899146a14290d48498bc523138a84ccb450c544c93a27418cda990c610a634c89b98d3a7f08386a462b3122626415a753f8319fd321335348cc62af183810b1b408f6214538f11fd06519bc214419be7317988f145626910f61ec8dcc50a44e2a123137ea85f2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x2008040130008400000000000000000000, 0x822aa6caff0000000000000000000000) :=
  checkBlock 7 8 11 0x454225df2d4a43d8ea1cc7b4c9210e3150713b906a948c348a886cac1de1e41c86b621e3d1324494e7325e833da7448436a1427642893989d2228f10a4790623cd3211063a46947a44c72712d889114e890c34d20da1b4a3429cc152998a87b53a76331307742a067783aa245192d81a6451ca4e61dc4be527b0ea4a6066f12228e5e1dca7146489be0699868a3106549ed1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x2008040130008000000000000000000000, 0x822aa6caff0400000000000000000000) :=
  checkBlock 9 8 16 0x4e47d9d5421b4ed0fe7d4c9cc9b9e288bd44e92243d2b1da1f65f4ec84e621e997a9ec4e89d5089d12938a461a29c77142275d30f2141961a1b49d74a4532146444e686a84139509cc852aa6425236d0e1a7490d25a76bc5063c4a751a44de0fe9912986a442449d78c3c3b5222453a8309d4c83b5121bd4e992a8d2733d8a9244488fe0fee939a664e1f69d0da550da1426f51a143b5323b4f634a242144ea64ee10af1274f62530d0d696a1a76bc4de91898479c4850ea4b50a7b031cb5e21d61a6f08548aa417c78a242451e788479fc478de91869d4ba25a7307b3fa3c0ff2d9cc34da997ac544e873152226fd49cfa9d50878cb5190a396a4f0d27249e1a9d0839c87d8987f0fa1d4419f672fd93a32a14083c4fe7d1464b44e9fc2f9f4b30d12d434aa1fcfaa14c851cb43a87f4cce496c44768891324ad427f06d50a8ce625a91133398684b5069125aa378c5425a76a64fa28c42834bf512730ed8ca0543130f1434899d52222a7700fa733ac36567f4cbd4de0de7303ece5424ea0c2750696c44099284de7d9fce62744ea45071509d22276a64fa274275033750c4c21a754887d22a1f497ce4eb0d4cbd4f707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x2008100130008000000000000000000000, 0x822ea6caff0000000000000000000000) :=
  checkBlock 8 8 14 0xfd07b7da4407f31bc6620ff3d22532f5081225f226f1b23e2a1ec2887b48c541fc81378813d88189be542454225fb171e20f6f13f8f11ee2a630a346d0f988879e33d8aa65ea3e49bc548dc5c7a88f9093723e2a2047d7c98c7c84798e2aa12622443d4fe7313181a331b8aa65da85007d4cc8662ed428a121e9898c1fcf60853bcc4f187898a8d0f8ba662a9d23628d124891911e4ed071b06347a9cda20648ca4051ca4ee85244c625e773ed0f4cd0c51a1e276832450f31c5d3a49c0c71747933151064a62a8987753a4423c4188f3e8838a98cb29d8683eca494a441b50a05d9494f0d48c55eaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x200840013000c000000000000000000000, 0x823ea6caff0000000000000000000000) :=
  checkBlock 6 9 9 0x309313b931409bc7e8732047ea2a6f1ed0aa107f8a9153ec3ee42830853b9d4f69d0fe40cf620af18387707b819fe2a99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x2008400130008000000000000000000000, 0x823ea6caff4000000000000000000000) :=
  checkBlock 9 10 16 0x19483bd48688304f24bc66a45dea6f1e27b1120d67d9962a46e2e0ca3ec6c1ae2a7c9311f60ef10fa419ec1ecd63e51e8131a14409e2454f13588abd6061f21ac8abc50a771137e892454baa71ea21b438a9f2434a19b66e8f318f11f48a9f68f3d9d47a87f0fe4487f224e61651e11218d1f4311798bedea6d03d6730d318434873747a462a41d2710798c144883b8f67f2466315788f107b398a19cc2b94337c0e1a1433d606399bcf21d4378206066f96bd5222370d06390c15e3310e60639cbd52224e6306349ce70578c1cfa1ed070f61fc733ee0e0fe738acdc0e67f0aea398890d0d0717c7b48bc4968fe25af58d84f1fc910fb909ede207f39cb41fe0af1839f41fce61fc262f539bbc6f8d83b9fde28942a64478fe45447a45fa2643d8752ea4483a261230793bf4fa28c9948441e328288f908a320a8386f0c6a38d9cc8f8acc4899057e89098c6f8d9f422a6f8d91547a450aa1039c5e623c43f91f153a890cd41cca37da2407751c5df61b4eb154c9350ee3f946851b48b9370753f964854cc543b9062850a1e27ed6424f357e9f4ea26a42c6453c543c4fb0d4cc1cc61d47d87d9ce2a1f69903b9d50731c5662133213f4484914cc56273503fa2662508fd3e8751fa63418752647f7da14f69d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x2008000130008000000000000000000000, 0x827ea6caff0000000000000000000000) :=
  checkBlock 7 9 13 0x4250af92641a4e62863221303948a924220e2f0927b1947a94174878fe8510f429d43ec1c214f1318831f6527b48887cf52d41c39a24838f61e25b10a44c3ce621489048c6cf1878f18398cfe23731819f53204cc3ce75b2370311e9111f0921e8191e2648f123293daa54af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x80008004130008000080000000000000000, 0x20822aa2caff0000000000000000000000) :=
  checkBlock 9 8 14 0xee7314229ca1869a4406061012486d56a745290d4ed3a7741cbc0fa9d28450c0ca6286a70eea50758a91598ab4829218aa84e6d510a2154a0da3ba0d221dc41cbd3b1913a244d213a7302aa453b156a82861a9d12248490bb53ad589880a629d05b40d3a478850b67d5095c1254e0caa747942691224c53a13b4353a76484910c24e94e5b50b564e23c23d22991069d13a848a52829d9084795e72493e6326310a354da1aa6d4c86120d030e60c661a286f25c3792e85849ca49528830ea693e43e5068f22a18c4bc9cf930881c54ead5489c45093a8f844a446a88939a842852e12ea112e18d42836aa765609d39c85f60734ea5d1905b4e842a843a9429d3995c539422848f418484aaa1399a43a83aa1a730858a98d421f46b12e7328a4549780a0d3ad5a1825cea16daa9121a1d5aaa1142328fb25d0a1ac449429772819cd475216820ee5b6aa7626fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x80008000130008000080000000000000000, 0x20822ae2caff0000000000000000000000) :=
  checkBlock 9 9 14 0x25cf914a7cab43988107539a752e25cad7cbf4294aef51224e89986141a44488419d5faa17c8486029d5284e9f4ad14a56942730ad274fa185420d69d1c4ad1a4da28480a7502834bb544362a28428df68f7e88aca42449d44bec9892f0d13a4bc665e11f99a26fd04288548d1666ef7c9150fa9710d8a9f2632663e54689bf44894214220d23337cbbdaaed1fa7a8a1132f509794bb50a4a4f51f249e2b0d5287ea1420e5e7ec548aa953a1152954e5b039a7542971152154a22a5296e4e63035a5d222462a7114a4b53a3b425c6148cb5f2ef6aba44c93a2648aa74c60a139bbd034b84654a8f96c0da73529397e850cc5defb11213afd509310db2d4644f5194ebf6262647181a5c206634e831a854a285034bd04ae40c7da0c4b851c354b192062254628c972b9c65e25c3a9128f1064792f0d039a5dfa25cfaa134813a53a464f151423f438bbd0681a5c4462644ce214e25ce2730a744cb6639389d77a95aae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x80008000130008000000080000000000000, 0x20822aa2caff0000080000000000000000) :=
  checkBlock 9 7 14 0x21442c5426440a45f63e627190917d8a144840c4d2e284428734bab4d247d137c9136abf452915122a529daa21445522d50d58a8fa0a73d62b0d48a94e2252ed8c8f51f23e4891f2a18da15fae9132295064481f481946a52b9c41c54b1921e48aa6520da630c6a10e2890e20eafd39a5d0224448aa42529154c54489fa3f46b142733a8fd1fa39aa4fa971224b848cc63225c9154a961a142fd0fd48c7c8fa949589110d5094f2b54cc42455221486a454b136ab944552222653a45aa244948529230d1ab0335a5c4892e25e2735388529c499083a1a46320752c9cc318f5225062828329c899f27586885454959ea899d4a76aa44448fb8d83e506489d61a215136aa85fa0e66aab497065212d541a4425e2644cca25d3112ef58d9132443962652a5c0d26548a0e1a3d481a443d6069710a40e1240dea21b1b50a0daa6b10348a9d52dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x80008000130008000000000000000000000, 0x20822aa2caff0000080080000000000000) :=
  checkBlock 9 9 16 0xbe878fd0fd77be4dd4191537487a9d1ea110a878769ca8f3686d3f4d511e20e62e58a820d1e6d0b641bf4237277e915106fd50d04478a123c837eb55ba9d21e10ad507186c546abe48993a21b276ab74ee286dd0da6ec3d1e9121e43d3a40c69106d5488691ded508321a7510aed72a84769ca6aa74da3a416cea42bb48988f20dded51d23f5aa10afd76a85f2811ea7485b768246969d3b4428913d51ee58a88a8e54553a1b47553c9c828a77aaa41dc4ea3cb6576e877bd4869277ab942027d07d4e89d4287d23cda21a7714e8f488ce96274910ee3e8e52754e8f2db768243c4e8815390f479b41de1a147270da49c479b5234b43dd223c538e93b876a3e4e9172c541014e9f4e6404910b6435232708548aa4ee2a42027d4e9524c47553d0d1edd6aa644891e0ef132a4ef4e8772d8214913ba750610aa320c1f43b96c4850a4352254a0dca16c54a0dba9d087a647147a9e821dc93a566e87d4ea3c869ea3d44ad0ae551c3cae2146e87110638b748aba61a910309f61214f157483a9f50d0a387cadca43c39a9c4f21e419adba8f348dd041c251eef7c87d085489dc8f12228c53943434796c09a9653a774284e9dd2245490a6269479470f077a15423747ca1aa1d2c42c6c4a5eb034886eaa44850aef4ea0daaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x80000008000130008000080000000000000000, 0x820822aa2caff0000000000000000000000) :=
  checkBlock 9 9 14 0x29450d0620e1a9d0fa28441a961ae51e27d841a961a146851430d6ec141e33106d122fba2b760620c3b93aa38a90328c538a74c93a6d13a8195a20f0341a5c9c81d607394eb761aed10d728a12752e3742852f0714a8b8191522a29e1a3b850c3606dd51b544e877769f20a5729d48a9f69d04ebb4b26ec9d09418fb262296123e656dd0850da8b8a8857d9293764eed518489ca4083bbb53a8309d6e82b61a4ec54fb76a8c4e92e24474a745293a774187737547272ac644550d122835288b08f41946a51463e88328d4b057283954a8340c45512a307512251a961af96e8f9122971151b5ba4c8489bd4a212491e2ad24488a2a2131f6e9b52e0d630a5d161ba374ea9107545a5e4f030da0e98a9b46b4894a836a9c41aaf9458769aa911ba455da375aa990429f6ed3d9baa1102122dd6a89237542265161b49d13a42a84769056ebecf7431ba4588394df727818ad032a850a7d8a12b4de284ad45bb44e8d53b49d508a73689d3ed12e51422b4da285da7c89d22aad0dea1036c24f21bd43036ab75467f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x8000530008000080000000000000000, 0x800820822aa2caff0000000000000000000000) :=
  checkBlock 9 8 14 0x2744eab43f93b071222453a26491388992b4fe7b0fa244e2970fe1fcfa25c7f56c1456be41fca1428f91321fca131c163e284a51060c71f3da7622ef10d5287f294830f63fcde2a245130a59ac55f2294147278a8630e6ef52a7622e9050a166e274a1154a38f87cc7d2724f2126a4864f15868a309d4889d9b9ec8abe4274a18a828d0aa17cbf62622696bf47e9dc0fd4e93548c5506454fd8998cef83bb48684ecd44ddd3278a913146471fa77a0c938513f9faa71de1fc3f98c838392e7d1fa3f4ea1d4fa1d435907319f53aa113a274a720e7393839984399069d77a962225c36a9c368fa7f07d779278a8ef26e7f3f60ea1828fd43412337898fe93c548f8838a8fd89c1ddae509729d0d10d90a84e6284284778aa74488368ef154ea9d4606b8aa9c0e71305548c55da9d11e529421f4a14e89d1324ea8c36836d0e3e8389ca461aed1430553c9cc60da6b2640c66184a94913892109144d1f50be5fadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x8000130008000080000000000000000, 0x800820822aa6caff0000000000000000000000) :=
  checkBlock 8 7 13 0x3bc7e9dee51ba83890c4d157e9deed10d3e95a0814360e7d24e23dfadd12e0a17e9cdbaad82825dfb130dd479e23746ea3cf190c54369276ec3425dfa3f5ca1d522a122a41c977eab5da690734e91513a2762aa5748398fa3fa7412f1f4ebf447d3a39bbdca12e142733fab4428613695aa507f36897224fa4547e9cd0d5087352b94538e5133153887310aa17eb760a27507090a1a9d9bc4c083a154337319fc215422260d3219ba84e64551e23f150faa0c4d3afd23e83bbdda7b1da434428f1454feed02727152c3522dd9a847c5489a2aed0a13a87521450c36261d4a123e3edd7e8285fa63445def9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x8000130008000000000000000000000, 0x820822aa2caff0000080000000000000000) :=
  checkBlock 8 10 16 0x408ed4ea0c40c992454a41c8394d0308f4183ac3606a51034ba7607586c453b52c15ca11e4edcaa513b72a641d5220ea9120d1ef96e9c4769ca28486a744163edd142276ed4ebec15afb768fb1426172a2ca61431f3746ebe43766e13282a85f61962aed22a13b3172898a8486b760a2b49d23e4349d8aa84143216e899132e98a829ca182c842661a4ec56627acdc4886e8e598c154229c35a14ad4c9bc2644ca14568dd50c1642fb76d0e067f08347d3a13a831fe1a13a7f98852ccc2530d999f5ea11186ccc88888c34fa832065391e103249d61a43cfb31828f5087a649799907291320fa9972824a5e424a6630d0ca3ea1a41a3dbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x8000130000000000000000000000000, 0x822aa2caff8000000000000000000000) :=
  checkBlock 8 10 17 0x46842c85fa9311a0f6ed1aaa723e12e25e2a909eddafd4e8214f125c6abee76234973e62eed0853f526dd51a1c22a82c9cfe07554a4c3786f4988124d464ea9e164a447c49c458fe61949c526973e824e4e7111f3ed4627f27146794b9fc4b83a8db1549ce224c81a2a9722a1b50247c8fc54f2a33fcbd0e1ed1722e82aa445ce64ec1ecf92529ea9a7c8f942cbcfa9325e1b40ea939ebe63e8778821cf60750eb4595a1e2e9d7ea5dde1f2fd12a14e6f82aa44993a152934bc5c042ca4b2fb3a850c1552254932044ac95a850a215154dc5092987cac989159bc0cde3e442a0527055190f1bc37a4c3c86d8286f49a8c3fa754f0b04adfa978f91997873206499fdaa3f4a735410a81081429c45087925240a1497958817c9fe0a1e41e62a4b9f61e481819fdab2f51a1dbb0910e1c43987338a1d0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x8004121400000000000000000000000, 0x822aa25a200000000000000000000000) :=
  checkBlock 9 8 15 0xad1c424e1a1270d5a88156a6c4994239acc406060de894987312709509668f081599131662056b09166244ad09597d66b584a4e32203130911229389acd1a1bc44e52b50a137ab43791e1bd42894da5c23ce6204ad154498f6878c9ea40c1ec2555a8184d0c206130d4da9c19c56c0c2b65ea34388122e731366722f0f14e1cc97a050e2cc40a4cfe07f0da37a9d032f0e6a14dab6124249912a80a4c23e1e1b47f13547a6602a71278489ac0532b37ac1424439923095081cd2250c255a24c49a4443487bc4f624526b502b926478490950ab5361f439a4c1429384ab4102f17ac3d4644d0928c2049348ab5662cc519ea1465b2f89310949a84508fa284cea31e219d46b33fcac0ea735087351851a0489c3566910a38482ccce51ca42d946f12f8a32cc78840a46331314628c51acd021d4b328527093fab50e086bec59bd68e28c599fc7540a44599e222af17ac3d1e286598f18783fa6c28e86875685f08151ab52709026566f187bd54f0b1461d4ad28d0e12256c2c3c54228d5a874d83fa845189b4b90b3fcac4488990a4421c439e6422844d8fe3da1e52ad8982652691216224eaa712244d0b4cacdeaed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x8100121400000000000000000000000, 0x822ae25a200000000000000000000000) :=
  checkBlock 9 8 14 0x2130d3e49a886a829d7abc44e885498479bc479ed2e126a309378a6c24d362149d52a3e161367f11ea57cad44261610d4ba945190d50c249ac2e32212275097ac2de21271709347c2c23ccf508439270b5aa944e91e4d6324dc08947cd66eb53c6170909ca829d8684e9268f0939b90d78937126f147c2d6af59599c3b4fe1daa14b845d2eb3093bb5fa5163245e3ea1166274f94b88ba5c24e167f95ad50e3f44ea844b93ab5073499e22d423e6a4dd26a195c2e122cdea4ccf913acf036c96167c913217257689733c47c2445ce625cb610b28a3cdb258ca848b92e8cbec848ef928a712792849cde568f8588f1de777cad54a750a309b146a586c245987b1469b5390d23725266204a751a6d2ef58b8529fb091e23c51e3c54ef5858a522e1a4ee1a62614b2550a6c4944abe485c25360de9b1f54a102971e30b7aa8d9f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x8400121400000000000000000000000, 0x823ae25a200000000000000000000000) :=
  checkBlock 8 7 14 0x3fc2ccf12685ab4398319fd268583fc1d9e9109b4992b15a9b08f85bbce61cc47a4d0b06349b3e4ea523e24495a5c3e55a9309b245fa1d4ad0f9569f4918ac2cfe0ad3e863489fc3a893568f9126ad3e9229713a4883fbe55a9b67c4c678cf09336a2423d126750847b3d292654a14e890a567c85ea1a467815cfea343a8425d0a28c508694ba6c4cd2eef0851a52f2794a955b0508bca54a3f52e5983bc22eef94a854a1e5ea8f1157e87b77a5c23cef52b3d2233c12ecf89a4451828e52ef4ba955afb0ad5199e33d0b2b54214e4ec28e2b0b43853be4858930fb0b7cc540fb15509d4ff2b1f225d268685092ef913625cfe9302845b3e9fdf30b8aab626f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x8000121400000000000000000000000, 0x827ae25a200000000000000000000000) :=
  checkBlock 9 10 16 0x212630897ac441fd0f0ce0db0519c3f50e7539839be481b3d226f84a84202cf25282becde3e48b86d2450f859157c9d4848369230931b3d4210184c0c339253d44dc9d95a1f0985849ccf096798d6aa50a5828ad4460615b050a53c6121fa75888184de52a850112aad829cc5a8ad82cbd0e142829ea43d4a43ccc3f437c161209582c255a2443a95a48a1d4a738b8b53f4415118188724482c0d6a26b2940c3e848ca5f67356c2445c8ba066681bd4488874148ca44e6a567a5c479e27a8ad67878ad4a1084a14f187a3c15b0509552c5d2e41482a95427b12e4056a8707f5087b48882a5c8489782a855acf998b515b051422d5374782951eb57ac2e069b0818284da5dea1cd0f10f3f9112953a8f0e61e27d8790f21eb547bd6160a184c1482a16f1050c268a1424adeb378599c78c04849f21eaf18085092e1030578c255a2d4a1256f5859fc143098b8b50919aa8478bd6169d438a111e80a945287f56923371fa04b349fc734d8439030552a5c4389d48887569255a840a3c21d430b8c90325c40c9740a9419d0ea12b60a07cc5482a049d4790506f0df074399d432b405e30908f528813c8a584a02455e225c84a3c858f108184a3e0a671e3015abd59ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x80011a1800000000000000000000000, 0x822aa25a600000000000000000000000) :=
  checkBlock 7 7 12 0x3943a9caed4249120a275da0829ec8d86bb5ca9b136122997a8ed1ea81728729057aa04994a8ed0fa42d3626dda42ced7aa0448a653a3b4e508bcd4e642e4e4a5ca9120a255063e5223b4489db1372a6d1aa31024a8fd106404e61cd2f050e6ed4689287f8891147bb48881fceb4176a4c7e88326dda8d4eae43e61e8483dc45ca204a37a84990b479d48d20a0ff0d4092b2030546a5d72b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x80401a1800400000000000000000000, 0x822ab25a600000000000000000000000) :=
  checkBlock 9 7 16 0x2330d11e3a51986c5c9389777bb493828aa61a3bd273e8549f62211b36c9e0a2232710a454e3297687d0e907340ca5370d22a86bb48b410a0c5c88bbd360e94d9cc87a5d062540db0d4da054621441a54948592a6227d081416528c826e0a8554c342c89777bb6621528ca5e260fa9b11e86ba5ea57106415020db054051e444a10da3b51e80c1536146489cc82a05de1cc8f2264064e71089bb447c047a08598c368243486c9e0a9b22e5189128d2e106a31f536ef94893c344a536284f52532786c5dd210a9b25c10b0549e1a8f549a489893c0ca1c4e321226b23e0219c43d0a1cca313642a1e519a663410ce8988541cac20e4ee986913226693a450c6447c0443d2744e5212e4549e3223ca354839952a32528cc9dd30d8b81365526e6186c6430a526911e17c949cd46a911e28480a3cda9487111e8d90c286869b8c95327829051064dc3411f059088325c1dd1e370e64ba8e526976a3411b054450223c418ba3e9c4389064143ea26184df0d34a365224e2bcf449d030d127869278b92782a3632b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x80401a1800000000000000000000000, 0x822ab25a600400000000000000000000) :=
  checkBlock 7 8 14 0x4a41fcd3110938890d76a849487b88aa4204d24a4ed46a8c518a128d1a23425c3e9267346a8e529121a8288544c1a60a3ea4dda4348cc14ed4689544c0e920e2e5720a89398768e92b9cd2e07348ca4ed89a35464cc50c4c1f6529510d3f9293c52b0554a6c88886902971e56af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x81001a1800000000000000000000000, 0x822eb25a600000000000000000000000) :=
  checkBlock 8 7 15 0x234ed1da09b76a053a12224efd3b64a9b46a8ca909d488832770f2b83b9cc205069b028d028d41c9e1a14691077a0d3a7da1e5714113a1b44e9cd468d418a3878690399b44ea8d1a839384da1f331a6130d126419f6454e204292f33a0c3451a1b0f4dbd62e256851273398c49e1a18e1e9b09d42632879210db278684968339042c5d3b0f7aa0c8c9194188343cfa22a8349e1a125a0ce44553b0f7aa8e1611e28cfb2bc541a64e10246c9cce051cae829b1173684d9b4409cd4645e4e8d41c35daa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x80001a1800000000000000000000000, 0x823eb25a600000000000000000000000) :=
  checkBlock 9 10 16 0x11a910fb11042d029d84824617098a840894c0e4e8d8291710a4890939cdc8ba169d7aa945a83ea0612245ea2451b122730f53e8f54ea0d4a26429a0423602a55ca5c7c87ea46661cc39a74368f54e96442c9d7a9f5069b0831cdfa11b053f44c850c151b274d8b584885a0c85a444892a20d3a997a88110b84a0c0674ea0e13150da1b44b9a498c2d0620440a0d0146c141cc813490b48a02f552a8c274ea23c9d4d881a34f511143505408997aa0d4606d28d067301b49b939272b828fb0b651c15218b89b88a3c435362064dc85ea4464e22af521a9b2bce4938ef0e68d4b8778714ea0493a3c2048f34a35461c43e927389244d9de5710738816d2e4ad46814d895a5ca3779a449cce10a69908269cd468d41ca40a332a0c3bc9b9bcacd299528732063987f2b87f03fc468327478418711fceb41498ef4c89320c9b46a744b9024544dc351e49c8d08d869272360b2b11a95a5cce4548a8d3270e2933a905454388971246d34c9c25cd24548aa2ef52c825e56692661a9b0ce41c8b9030a325a0c34da8d41a9572ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x80011a1100000000000000000000000, 0x822aa25ae00000000000000000000000) :=
  checkBlock 8 9 14 0x1da20d6a7510676a3422e77bb5f60aa811cc37a0219c731025f41a360a0818cc450b10b418ea9d10128c1485885a0d3af55aa943f4ed4684bceb112356a20241ad482c643983b8be69338830cf0576a354a1fa8d1fa295dafb10a03e93cd27f88ad55a930fd3b51a202879da8d1daef52925234a514aed5688115a7f1138787f95889cad1a206230d3d40e32111995a061a4050f46c156a970da869fa1fa951fa8d10a42d067aa961e24c4361e811fa9506f24e0221442c35068d0e620dda20c47c051aa582a6c10688c152a16a20e0a95095829da974381fa917dbb441506b51ea7e85a9065d21efd82a5502af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x80011a1040000000000000000000000, 0x822aa25af00000000000000000000000) :=
  checkBlock 8 8 14 0x10f23456c4456a1ef94245187b42e22e513a3e49d568934461a10d40ca41ed2e42d471172840a747cc350109d3a86586ab6128706924e818690d21a8140546f52164688d185ca24e671273eccf4331872c6c848e58596e0640c216ef2ca148c84e92ce58591a5b2223963218d0b2360a0c6594299d060c64151a8f031c44ea7aa75261260ae7541a741ea7d2744e9cb1141bbc2048f72a352e20272a344ea12808f525dca7d11e3d53a1cb0b2748d40a0d46a50813684a616e53e8808832b64e87518890fa3e55a86a1d420fb29414f91ea10b88b94fa814a8a52048787286941c36521070d829c52eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x80011a1008000000000000000000000, 0x822aa25af40000000000000000000000) :=
  checkBlock 8 7 12 0x3ec40a44122fd7d8488917ebec0c70532a84eaed0a311940a45060ed48bf47e9367d4b90520e89bb42650576c3542e51113aa8a10b7da641ccea1065d40c15ea1f2832228d9051f283399d43e8f9418f5878f948a05fa2841fa7307d39a052e5095c0fa751057e8fa81419430b72a5420d0221c85a0cba20c1433741c2c2848141c9cda12b0520a1466f1f47da1e839bc2dea25c1b50b4184ba54368d285a0e0a7303ec2d064ba05ca20c1a5070576a941f61a768ed3a8835289503dbf52e7512f4b94212e7372a963220ce521b391fa26c52b965286a5e1e09b9d52efd12222e977ebb5f6ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x80011a1000000000000000000000000, 0x822aa25af48000000000000000000000) :=
  checkBlock 9 9 19 0xe6309028d10b8c9daa108322e9086506b34a068388bbddafb0e50c275318630b2399a40d24a99e9a06933d36424dc6792c2d0623285cae12212691070b7a9412568519c928c68376850d0c398dae52363386d0d2286866741cac46ce6485070146c144e8a124a505ea3b656693189523c20c91485f6ed039b94809ca6d06933a0d1f0546a4c3993a40482922ed0d21cd024786b08f8cc0c1852a732bb951a11b1922e88bedde971ca1b474a168d8c842a744b842a363623502e58791b23c4290139840cad1ee51caa10e697097408e68308792541cdcdb09049a3d0f21e1cceda1a16839bbd60a9b1ca1fa4250b4ea047e88d9423a6531372a344b894c4d1aa58c8831ea950348d6834084aa0cba20c418e540a6dda12f0110740a0d1aa582a8c10e1bd370d4690b3954a1bc931d421449a6e130d7c843c4c1f4913fa4c7c8469846f86a6dda13a4dc440caa1898434714d89724e17493359cd22e594a3485894cbd2e5089723446c6c8589e4a5227372a96323f4a514a435f31303c90b0d7c87712e899f30d46850a148322644e36e552a6e1e212fd0734694aed222849097e8851d498bf4a576a5df6ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x80401a1040000000000000000000000, 0x822ab25ae00000000000000000000000) :=
  checkBlock 8 7 12 0x4650293106406529710208194a463203ec3503291fa21a873dc452e11a9707d235114ba1d471321a1f5021fa81448449a546f50889f41f52ea340893c343488f46a4c8688d2270d388435068134a5c8987d07d34a352ea39488f11e9120421d1f0d0be8d046d2e8645c91445061070d0da46a3d264443a91a5724c1c61a834bc9c28d03138ca94142751fa8912e1f52b29436222544b92aad4349487544bc60a06556ca43e8ae1067d858913f481906ad8c912950f6818869c488bf48c9ed0697113224922168399844c143892a42cfb2978a8d020fa8724e20d2e49c7110b37c650f0d0fa0fa1c52f0d9483792f0d8ca054aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x80401a1008000000000000000000000, 0x822ab25ae40000000000000000000000) :=
  checkBlock 8 7 13 0x1170c651cac26e1a8788526c51a065681cc43a90d2069142d021cd0b52825622651114d84655a9b3da061e07b42d5a81081a055aa32540926d8ca1634a960a8314a4861a226757e8952455a0ad3d8a51ed02831031387886a04528a97e8a51130f3f5074340e0a970fa11943c155a21c21cc67f7682b4c31110b37a22993b4428850c67d439273a506a586a8403f9bc813ea8d034c84a89551c3c3e9463a52b0b23243c37c2d013ea66522848525442c044183dc3e62839750d82850a1499132818a12662b0701fe4e7d4cc35daf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x80401a1000400000000000000000000, 0x822ab25ae48000000000000000000000) :=
  checkBlock 9 7 16 0x56a444d84dca48ba06815195c1cce240d221b6221ccaf271362048f4350b043cae1a4cc91938e989ca6a224448a06a3226206a335a1a3911e51aa428d3589ba4568a949c3095293cae1b1709b74c2cbe8d15a2b4a2a1a8d14618444cae71568e924438a8d1b29a88913aa5c27729428e942c8690d74a151a434a951913038a6c9da0d471710d468f513b94c35064648d0e94d895ced1394c3546814bc3c90847a366e1434090d34a6c28c40cd31176bbc86a365211e751035192e810972bc3426d463089b40ab4378953989b1365f40a363226c9310b0d25c4b873518730d2a347a35520e69b23c4551e2169b3990b290e64bd0d368732bc644840da718c9525f3986d0da810d24a9cc17c738cc35361b495a52690e6a947a34568ad948869c63295a5e4f050779f489a0a3ea153643c879f52e11a43c641bcfa1a5060da993a50a9b23220d3697868ed12125ddb0511b191053b4978e946903859268336831ba50a11a83444418909b48d8cc14ce20a76922834bc9d1ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x80401a1000000000000000000000000, 0x822ab25ae48400000000000000000000) :=
  checkBlock 8 8 14 0x21af11e28125487840c3e2e1e5da21a95a5c4ae1ef182a34888a109b3a44d92e1269774c96528d8c895a361f1321a444994b81f62a9978bd48783291b0f4b8a12548794221e7b4ac14435e2994daa44688d4b839a344450e0a19aa363287a8c768911230f46a5e2611982a041e61e049a165254c360a6921e43cd21cc548930e67f34c360a07986c15da1cc1fe667910f48a0d027b1298c810a8186ca61e45c94caca11198ba6625e570d82a3446881236322044190e204a1499a440c2c24c9795a360b2711a2048d8c851e1a8d87c4d36ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x81001a1000000000000000000000000, 0x822eb25ae00000000000000000000000) :=
  checkBlock 8 8 14 0xfb232245f62750f4dc2c7d877bed0f3e842df642d278ca0c4188343cae974eca425e4e49e161028d4a44ba57098c91310613a830ef1394a6e1f0d0572570b042d06165b4e8275069b4b88ac2df6f51de10a8d86897898830e689a34908838a88aa0d2eef7dbb421e971264250f4bc354aa91222743e5fa8d095426164a441c261aa58c8f909b3e5fa8d11a4b8838a87a8fa9b23213a574da0c8d8b84553af585a961e12af5235e2a31fa08344cadea08148a1e957c81ee2691142214fd48bedda09184c2c93c347aa1b0f0838690d10d41c5e1e970ed4888cc9c9741a84858419f65211741c2dea76bed4aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x94001a1000000000000000000000000, 0x823eb25ae00000000000000000000000) :=
  checkBlock 6 6 11 0x4544281dcfe99106106633fa84eaaf08d83841c9e1a1260ca3aa0c57939fe2a4542566d22a9d86a0d360773f9d55eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x284001a1000000000000000000000000, 0x833eb25ae00000000000000000000000) :=
  checkBlock 7 6 12 0x8a9fc9923494863378349cd0620d1a133151325cc448884099c909ce62830738ba4220c998aa45dea50fe7e91a19c9120c488835ca354a4548d1061227346a94244e23f8fd1fd062451ab956a4c498f64a51a2228a9e5fa15c3a92c88cec265226b5288329422a697e94a122731fb1346ab57297085508ad2152245c22e733c89ba37111e4eaad15a8aa45faaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x84001a1000000000000000000000000, 0xa33eb25ae00000000000000000000000) :=
  checkBlock 9 7 15 0x41c41c444b841a3d232912e20d369910610710f133199522af034c4cfe12624d221d434a4cfb1314aef4b822af927c4c41bbc14a69949157cc343da7536085898972161a9b57ab412e8f2e54a1fa972855e13112e215272147846a8652a5046a4c19c8111a8799a5d4ab9958810ef24277a6ca339927242ef24e4850a6310a0ea737a9b51e10242946691024dcd2ef042ccca386a3421e669084951c9e52a51422849b4288512e319a54aaf13611a8707120667270d246a4c9393673071206661174acd238ccd369752ae50603dcce1a7910208599c3486cacd3292362048d3c8a13be53270779ce4251a620d30d0a334a6c5191b4b883204d2146652051b2794a9450a36284fd838a30814dc34f2076a110a20d029b94abc3f43fa0c1fc7340a35261e43ca352e2671712e2364f0d4d84192e3fa4c20d36811064d8694ba94399273f9360d3254ba36520833fa4c3ca5c1cc83408869a4f29b88ae55b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x80001a1000200000000000000000000, 0x827eb25ae00000000000000000000000) :=
  checkBlock 8 10 12 0xfd11b0510210b40cf440a3506a51fa07f15a8782840c1656831fa5687346a5d36234478ad4b8479b494cbc23cb24d9a50623c834951b0552c9c4549d4647c8e625d1550c155a15b050789f62af95a83e60aad06f25c7c88f2170595a0c3ea06ad43ad50245485819d3a838aad44083799d1e1741ac40e568f9e9b50620d5b0552c241cc8123c4091e0691c51e2066d40cf50709529057890111f0508924a23e128795a042168311f0584a956af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x80001a1000000000000000000000000, 0x827eb25ae00200000000000000000000) :=
  checkBlock 8 9 16 0x8889d50ad436882c9c93c0cc62449b8808cc416570b849b5063ec11aa1109a5ad64e2842764eb51bd0e6313a4150b19884a22b510934838903191a51b0593842e12b521646c150e833382168384bec808849093a9a50b4182031936a0d1b0539a9446880c155240505039c86028d5288085f0a5bd62e8299cc6a55aae45a821e0a444fb08522aa143c14d220c8c887164fb829cc7da74eaad10622a88a0df240841be5224147cab47c87d40a0c82c0d0eb584905222817a8b524446890c544391b055688d2b5227310139834c15023d444612b53e8444aeb525ef54e8a1034a4613150e65084984c155a835284c9054094c48846a9602242a5222fd266468872354b05569cc15ab5889ea23452ab60b035ca5c78841572f5244425427e8972e43f8f6a182ab6664648b86d2c9430509d50ab5069b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x8400121800400000000000000000000, 0x822aa2da600000000000000000000000) :=
  checkBlock 9 8 16 0x1d30d0daf90a14d8f91ee2b4b0993dc1418d1e9384cabdde750ef4b88d1c5462649988d98ae60a49c4cbbcea3bc9b2353a83222242fb4789b036d0d367b9c88f29c7795c428ef26cde691364c5de7b0f64ccc28d949050db2726c1b420676a34d9bd72e50c649cce12731a3d5e2bc7494715121748e936a15064949392574bd45794628c6f2880d6b913a8136c952131a0c494e94186d479d47c89b8187c8831d24795e6f26e07253688326c7b99cdc24e9098d1e18d46fb9c88120c136e92e5066d102a70832068f929d49392744e1a99cdc1d51e485325cc16570b0973889d20a1be1a6d0da734d84dc3436be49389b86d2d058b813c8527437a3d366d8588bc144b9c4368479b6570b3a89bd04f907111b278b92722f3985a3c3893646836c2c1a4e985d0494c151e8506d8586d4da7434a5d06445054e44b88d51889a0a711218288d26e226939ca44d89b236530d01cd47151461ce830538936b90fb829054789b1367b9c87114626c8d988a34b9a652252829c49b5cc5dca93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x28400121000400000000000000000000, 0x822aa2dae00000000000000000000000) :=
  checkBlock 8 9 15 0x1bc88a0640dde4e4f5094a8cdeb92429c86cb95428d14232891284a397820e52e946c9c3991528c9487b4ed1d061d43da75222448aa4e831cca372bbe2e4ece51ca8306d21506365ca8d06345d0610ad945dcb2749849cce6306ccc5de1bcda49cc6730e98b88698e4e8aa0c454ea4451509d41c344ed07213184c5d2832631524e9dc362f3922e13b398686f18c990b21ccca9d9086305b41a7434ba44e4c6998aa444f5398690d45572e585a3c15e5e3a44be8291394be1733b07348894b65ca5f4688310672c0c51c5dde97047a0dde4544c91f210d94186f5190d485cb170e6242e53dbbe16af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x408400121000400000000000000000000, 0xa22aa2dae00000000000000000000000) :=
  checkBlock 9 7 16 0x11aa304dbd4de57c6c4b8970f5a39d50695890bbdca8f085578929b41cdde3be423187b36a0c20cea1b54f2b3951f0b11a14e6f3984d833a16168bcace547a4c40d2e578750eb2b0ef28b9425dca5715a4b9067b11f399468d1de4d92781921579032b4e5185461842061b2712781946ef24cbd0e0de25e4e7111a538834788f28c46a5e5e6949ca450850c2ce610b36a855e4b82430b479cc9708742d02a3418ef22e85a528f12e42c7526ce61bc486161b4859d5427347a4c4d88f8a887216730379ce168f9090b3aa9e56434509261cd4e9b22e4bbbc285deaf10e42842cda4350b21508934bc9dca991ea21c45e4a8f8589b02165e934d846a4e4e49c498df2185a3c4992f4da9e5626c9711a859bc8b89345d0b9392142c45d27279584ae4b0b7aa3c4386f85abd0626c4da9c8588ba0d268f08f469371f087468af8589d9272788c1dcad914642c8311a9b0859c52626d06a3438730754ccac4994645d3645dde85b9449a3445443915889b249c9e2e0593aa1ce649c81c2d468347877a8c146e52b8a30e29b146ef97881ab51a87266518a3948ad46a4d2eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x8400121000400000000000000000000, 0x4a22aa2dae00000000000000000000000) :=
  checkBlock 7 7 12 0x4dc351529caf11e23e2225e1a8309b2be5243533030e63655e46863106974d8832427307341c1dde0ea830ad4d848a3ddf0397a1c20d1a0c286a3d369308ac94ef0ef3664a8acc51e0f66d24ad90f9369b2831f26ca455e09139a4c7ca9c8a8e993a3e5624c92b64455f2495b2af56915445cb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x8440121000010000000000000000000, 0x822aa2da600400000000000000000000) :=
  checkBlock 7 8 13 0xa71fe17130fe3bc7f1f50e24ad922a49e4b1185abc45c26e3e223170fe8586cec40dde970869ce42444ea4350aa157973050859fcb38988ac2c972cd721de7b11e3bc90c4cf61465cc5cde4351507d86c85430b57bec24c5387d3f8a329c539fe2b0b8987f081cbcfa8724f0b5781f4fe4d9a428cff2f12f1670d3ea4c21c7f03fcaea21fcaf49e727d8680de7f28cfb518ac2d72f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x8400121000010000000000000000000, 0x822ea2da600400000000000000000000) :=
  checkBlock 9 7 15 0x11578849afd36a721612edd7aacc13185bc53ab912e59849b744792742dbb2b22a25e0a27453c2dbab37a87f049db2dd2267aafcc60f6bf77c5c2164a18e2a22a635f88114218d7e8f24ad98283797e7f78c2c3f88108a9cddefb1b2dd8b859bd51520629c650ca8f319f6bf3c61739578af08d47bec11e6357afc0fe635f86d5981fcc6f10c63fafc328655f9e33957c2c3c57e935c9d42354641485b746e81ccdd4ea3e16b37a81fd467d087598fe8d07a91a8f8587f4988d0753fa4c0753fcc62b0b7889311e8a8f5454b207598c55e30b5fa75728311e12697518652356642c3c9ed5e21a53a1c26e2af5087478939961a0fe753dabc4550b7a89b45c3a88bc9dea3f9372f085a18851366f49a570b53885234970a723c47a0e16f55987522e3e83f9ecea8f57cc415f278b847ace1623c4da0f2f15e7b08f59c2e4a1670b24e46ce44d9668586b65ba91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x8400121000000000000000000000000, 0x822aa2da600410000000000000000000) :=
  checkBlock 9 10 15 0x21c338d27f216a712f2345086cb951a7f56bec518b34b8398fd4ea857e4846cc34f12cc85a2a1fc8d42de2a37283e5e2395f6a10234fee57d88d78a5d5a07f8ac2c454fe85ab45683fc54ad22ae585bc43f8b38587f09d6cc2d5add4381a4fead0fe15a7f8ac2c5092e36485a849772bec21686b65663655add48c4c1e305434789b27d0c68d2423e839a251b177287897ee51e2245ba49c1c5b286a2ee55fa154e0dd3ba743762e671e26e885b74434d2a14385091b85837895a84c220d0b2f949a60a7f091365baa756a6c4e840b75221b4dd1ba0f28f06d47a24d9136dd95a144d931859029153882a5c4e9153f89d85b7566f509b4687120c3a8859d50625673469fc8a8fd46a5d5a1ea42cea46a741d60a4bd064151aad22e1ea1fcea834ea3c598fd2cdca4687aa0d3a4bc829fc3f9118bbf48d56a5df60753fa743990d15c8d4b9050833abe48d3fab421cfe1bc7f56a8c1153a9fd3a11a9720a3e48722a7ca0cea469fd5a10e7f07722a9738ab5472f2661bd46274a34784e93120d5b150419d48d56c1456b94ff0b7883f9153f62ea3039a341e2593fc2c388fe1cd1a85cacea08ac2cfe75136494ae8b83a9fe16f541a757eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x8000121000000000000000000000000, 0x826aa2da600000000000000000000000) :=
  checkBlock 8 8 16 0x8f3aa0c1851e4ba345092ead09710e858974c9f4ad5c8ad2d485afe131511e8c8479d50609dc2cea1d4e68f0da35a8c4248745d014788590e8f216af35a0c47d0f3da5c20c812e65645616bf9e94325c21d1f0104ba1e0242c732fd066b10eb94690943c399061cd42af56c142451a42d191428bafc8f1261dd6a12ea112eb50851470b5aa4e6e11e4b9d61e7d8a811a93488af29e1e20c419229315e2349a0d28324652850a38590f20ca34dc556a122a710b41922935fcec4989348a1e42c87a9c935ac4e1ae9043c267a4dd6a13725080a5c9b937849b5373d20221f2b10f01479014ba360ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x80001a0c40000000000000000000000, 0x822aa25b200000000000000000000000) :=
  checkBlock 7 7 13 0x16e80ca41fe0e9312720b0b51885a8e1e40c931269d48c244e8971e2a328481926918488d93a930ce84a02a3528f109d49a16917abbc6a80fe5994a8c43e52978690f12f0d7c8f942c3f8935ba5c42d470f8481ed1f190d523cfef948825e4e4056f171230b7a842a4c5ba5c215470f16e8cc044060611e35c6489add2e49c5c8188f51c2d4add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x80001a0c00200000000000000000000, 0x822aa25b240000000000000000000000) :=
  checkBlock 9 8 16 0x47a0482a6c409350408e51f0b3e882a148112e40a45370911b20a8f4d935246130109185a4240d0b40485a4652f50d53c60a8091909942c054a46c11b39c5526348a1455aaf11258d9252342fa4c1267346a742fb55fb174891706750c143c542f90810409fd36a1958a50f135a05230b849154444091b0b21283909456064a5338b86a9e26b206205e292a2a6785a4484c05eaef22a23d3a1e4408814e8f3417abb43c61613b0d528d54646a9e30b848389029d0f185c24102ed99a12204a585bd4ce119529aa888f135617092424d84da0616354205366aa5e2ef587ba47a8fa26e1229446c3c424a54dc050a10b0909980bd5e2234a53d44ad03098290926c42a94849153c5eb0f06b789091eaf10f57899d0247a461624a6f12a73137097c88abd5da2640d69978a441bd0d4d8f909994c54fb130932c92b1370b4083591e40e4b0b48c2442e1e234998090948bd5aadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x80001a0c00000000000000000000000, 0x822aa25b240200000000000000000000) :=
  checkBlock 8 8 13 0xed0917a8ed5c83a87b48ccc828ea3bd22734dadc1aa93489390f649a44e984a8424d220a6b91cc1fd7229488ae4ea3f47f1ea8d355229306a9ce66355260fe9350a6dde43c7ea1ef50933a8444e61cdea7524a11b257ac3d629b232859361d438c6440a5c4091987a6ce61d526a5749151d4819134d8814b83984531c9c464e6973388c886ccd3623c9338ce44781b52e59256e94d95ceaa50933c831c54fe03fc551949e568f1150e631c9d1947a94ce1de24e4f154641651e18c71498fe22c459cc86bc537413aae5da9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x80011a0900000000000000000000000, 0x822aa25b600000000000000000000000) :=
  checkBlock 8 8 15 0x3fc147a8349fe1a1f50d8887f46492c9e0a811017a8853d6524060a8d085c34fd828fd041a0475a1c152a10d216917aca48690b22c46c34c34be45cad0a204879c4809cd2f054684351a830d211e69235167576a6c4191e0f24e5370b86893c3415d2b19226206831fc9b888831134d9ce33417691112e222959d49ca0e83a0bb52642c419261273fa4d6a12647a1a830ba05d39c4d26917aca48c9061d494a72f52c895c4d0d4dbb51a9d04da761a4449b8296e022cdf2b5ac34fd0ea8191923701398970e683ade4f0546aa482843e220ea613e91a7f0ea1f5064468a8b1138790b117051171141bf482846c15063ee1ef54a88507341c5c40cea1fc42a0cbb0b08b09c9fd064f3ac44119494ba7341883858879069588bf40858687e9762f47418869cd0b87bd53ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x80001a0900000000000000000000000, 0x822ab25b600000000000000000000000) :=
  checkBlock 8 6 15 0x828b13c488bf4444ea0e649a3522f54e880936a53f4234fe3c66601e9654a9b40e5680c155211a3790388aa44144cc2c90146c14be85075828854ae024f52a4c22e06414829fd2624c3bbe5222043f4ca3b917444fb11a42c6cd69380a5d6aef1361cc1ce2a8ca3c19d1e4a51941a9420d2e930e23992724e714591506d8ac9d194788f086964e68b4d92724e5b2328f0e69b228389361e30d959d44d92e3fa0d264544988a91506164e32710620ce23ac6423cea41a6d4b4102c9fc47c65061cc8abc5364ac1ea1d62a593fa32834c88ca3c8a9398ca0c479069b5295c465164649ca4cea4189900d4fef50daa586ce4fd2c84e4e6750459ce1a834da353aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x80001a08c0000000000000000000000, 0x822aa25b700000000000000000000000) :=
  checkBlock 8 8 13 0x8124c949f2971f286b6421add3bd2e0f94152e42d42d90f90949a506d54bb76561f20e2836aa5c338fe1c52ed987c241e2f9778711aa46c044b92641c5dca9103eca5ba1b27b1ca44dba092d921ae53e92245d030fad946ca425250e1a831029372c4443d036cc152ef50896a89399c1ab1781a45ca1aa85c25ba235032a481bd4a292781881223278c96c3188ba165b41b751e0ce6aa0c164fa1f4389664e1f48ca3c86c444a4d2d541b948990910b43212124ae81419130e28484a4cb0d204d2425aa838bb752ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x80001a0880000000000000000000000, 0x822aa25b740000000000000000000000) :=
  checkBlock 9 10 16 0x87ccc43dba83048a15ea99048b5536a11aa418f120a3be22d5458308dd3f4d23d4fa834b83a5aa915088bc0c464da7305d349aa354e94688ab547488f349aa5b1d24a4479d319349aa469ce2e8321e07f278b84d9a487ca67613936c5c36922ef8d8694450543c11e4b3490d6ac5c3565222f0d24448ca4d33b21e4a8698682da2e690e98795d0249d1e252693a5ab2b4182c9f4479aa831021f46d478949a5aa45c244b234a3d07270ae3d4da0d541c5d227381a5d4ae51327e90b8684acfadd8480fa7346b952237440cde1ae4ee51ba10d818c333729cc24423e1ae9122e511a34a0a4ce2edd39a5d4aa910d21a8b4d89724c348833c6161070d7687545a6dba0fb031170708189a4441841a048f4886521e7d21a479a435a352f171063c48343cfe23c9b1028348c2c6e89b41bb5ea10a3a882a1a47a1495a2644d2e754dbb42144350b054db9542222fd1160fa8d72a4552132dd4241d5ba9b10b3f9164dbd562d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x80005a0840000000000000000000000, 0x822aa25b780000000000000000000000) :=
  checkBlock 7 7 12 0x1f249a1ea30fd4e946e50939594628c95a4d3a27485ca485cac40c3dbb0922e498932043f5f2dd8488b24a78a0c174fe934e89344d4291046c051224c2749388a2424d121f48f9389720ce244c1860614641cacd30d2070146ca5ca10b34ca412e7111f2794c048192e5192510348a3c42841cae06a385c25baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x80005a0800200000000000000000000, 0x822aa25b7c0000000000000000000000) :=
  checkBlock 9 8 16 0x87bf44466ee51f29112211311223137288286f1ce26e546a6c3c8793e888a05060619cc2d222361ef521e418837a8e5088c9dea1bb0b8499cfa1038492a41c2d223c489b947321241839c45ca57073889fd36042d17779171230b9896485ba506f50f58b8913962603c97d22f53a6169b468e5245269d1151fc8d728729d28d48827616f1089348c689b94828e94887d2268572a3536a110f6e83ea5c1f5265f1d242de26e9ac42cdf13488e90faf10697687d0fa1bd2a77c2de2830be3c4de9107909174a16769b4be3fc9c4542fa45bb134d90d1e30b2268b881ce44a606f185a4445e170f1e245c8bc0cd7017aa648592180890a74369a446896ca61691405ea4544791344a7434a1a1330d25b174d9153d5de8376826e128a88324f0945616455da6d22a1b4698680b33b8bc2e1e22aef0f5253212ca34448732b92e9b41a141f49924a88a047a26e8219c33a0c409130f46a740cf0b22aef4e89d89d7ac5c1651735a4e069909ad0b0b46a45d23a48bc0445c164be8342c341a50a21a6922e571173697d064fc43602505d31739a6c95834c351a13b1106946c35363a41f6371177cc4405124ac914686f1021cd132d4dc4dca11a21a834da1426e129d0911029d7a844cac48c9c41922851224b47d95c0e130b1134ebb5baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x80005a0800000000000000000000000, 0x822aa25b7c0200000000000000000000) :=
  checkBlock 9 8 17 0x1fc3aa6c25d2218c2160a8d2269125d3621e405268d1d24b5de1d2734687147c5c468ed38a1e4884861a88bb487841a6cb648ca4d243c8d11a454da0da6b49c9dd29752b947288b0f13fa4d221e4889d444516630fa1d4fe0fa3c85f3fb9622930f21e4ea1020ed88a049e630ea20413d031131cddcb134d85922485a424c8819649924d22f520649893243134d91140c11b3981a5cce3d439a34484b288a6c8a91522e8aca51124838a6642ef41bb426c4d8ef26d02489cc9983e97cb63387d205361dc73216264918acc5de831e92726e8221f25216f50e685c851ae909b8a846a6e264544dbb44688d4dc4c20c934562281bbe5244c7791f11448974544189b4089b10612536811ec45d2e512e4c53626c4ad0a49606838584ca131725226c92a0e130b7a84b99c90a0e8376b754a1fa8329426426ca5909643f62e7d41bd4102838590f03f9ce1e49616837a87342c8a8e610f318f616455de83528889118a9d48891522b313d5098ba16834dba40fa834d83ca6dfa0fd8b92985a0c1fd330f7ab75629d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x80001a0840400000000000000000000, 0x822aa65b780000000000000000000000) :=
  checkBlock 9 8 15 0x2444882360b2733a040713eac50b2166784a748d93a9309d49909275061a454c06221f46982a5c85812d2e11b274499e0a25c819094ba049388d2fa750623602a31020fa4ea4c2ba3c8c8ba833189720c4651e5d1f4819032ba74e20fa970718ca1a8f5489d24c8ca3c44d52a32064192e0ce97519c51a2a425d07290719389d1c63254d048c886a3d5246451aa52e5712e8d929465022a61a691121bd4623c8c952a32e840dea206f54eca428d3b1938a362e102499a42763223d5341888a91f423cef818ef4b8970fa8f5495c40a1a6911223cba8d1192a51e1068134847a0c49a5d1b2782b9412747a8d02394a30855195c3490d426568331901226971074264e83047c0509a289720c8f8ca8ce218c970ae84a32a35481ae4e5b2442b9195890329a4ad63272da74418496071910640563272da3c27632930d208134a0ce25344191f25106718c91b54a5e2e214912767a9251c45361267938711dc4264e4f81a74849032068348a3c4790a426060fa4499c86a1283958a91073b87a8e16dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x80001a0840000000000000000000000, 0x822aa65b780400000000000000000000) :=
  checkBlock 8 8 13 0x970774bbe47c83e4fe932527ca5e1b2b21a1fa977cc3c7c84ec44949f32b1f30f86b642365224d3712e7b88b94868f91f225c85a762281102b17790b1fa51be5ba2c51741c42df2dd10b8290b3bdf227562d99587e946f9216d987c248591a0f125e56937c89713a8d13a274fe09320cb29d46ca5ca42c7e849c6c498fe8189be5ba912221ca829a5261c437511729227f0e588bbd021ca8294c2447d40a4d1a1067791124616811b224ae508b81a46528d4e8e511145a1e0fe86ca5ca3bd0f1dee50e288a1f0b3ea044e90d42d016c8972264bca5ca8d518479f442db30f077a0483877cc62e594341c62e18d09889293f5ba4a5b27d41a7562f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x80011a0810000000000000000000000, 0x822aa65b7c0000000000000000000000) :=
  checkBlock 8 7 13 0x3fa330f085419f4858889ce1efd4ec243988b82a1e1fa730469ce0a8f11e879f42161a8b90d87a640fa7184846a0485869271df07a382ebf47e90d39c3e2e10d0c6597e9032726624ae942c3c818e9409f6169d41bd482840a57131cc9986ea3ce68b135869ea3a489bf6229d2361bd1b7e87d11988bf53aa93a85f10b4e89d7a98c7a9f23f62224af5409cc12586cadba12b3ab75f313878730733e8752172786b74374c2184733ea5439886a1ef540a2c7a927093a05d2f586837438a1ef54093c7f85840c9c749d44a8eafd88a75069b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x80001a0810000000000000000000000, 0x822ab65b7c0000000000000000000000) :=
  checkBlock 9 10 17 0x14a294fa8310620d36fd222445552129b212a522a2227f22329aa9290f3314d921529645293b42e2222267063889fe8e7d41bd42051141883444e62227343c4688d3f666234652670f8588d4544a48d3f4ba40c5c8785d938773fc44e63f4889fc889fa456170f3ea0dea24e5b075999cc938b687836c9c93bbe2e24e713be2221e4f21319858939098c98c39a361a49d0b087c4617097aa0d4a0fd14b39398399fe221fe167511611b171eb111fa7a9c4e70f11a1fcea4950942dfa1fc0ea7faa87d8787f96c462a0fa3d2171911a8cc354a2048d1c43fd1c456221fe170f7aa0d36e903ec1dea4648a88186a0d362329b2324661a83528fd1fa73115389fa7d1ea49c8d86a9439839a0d4a8f0e62043c9ccea0e24f13598827c9d0252c35069b8b80b3311fa4d61e7d41bd446506a521e49c1e6621c54a3d4494093c7f41a6e16dd0fd4d90f11139a740e715878889fc8b3aa6c9988f43536a57484ee02a503ea74739892b8992714b1380a6dbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x80001a0801400000000000000000000, 0x822aa65b7d0000000000000000000000) :=
  checkBlock 8 7 14 0x1110a385c2426cea28d0194c1451851a3e324261ae921a488c610d233050d31119ccce6222e90738ca464e09d989cc39a452e4650513b1708da1a434291e119888ef828cce7331133183493c44cc64353b8b95ce70f4d887c041ad0b0d2022361b17136399131120a244890ae819151a60a852e80e657828d285868479a44b622453e82068586ca48691e3990b0546cc48c8892b891464d22451a4650d8b88988c4d46e5216939013187291b17122233172328bc14829232772ccce646d05101908469de1e21246ccc878e54695e2e39446c3e0a734b8631cc89c0408534c366644c429a61e21b0f06986cce2e43c348e7330d32782b95363950f44d0908f202729cd1b1908d8ca54428892164e21e4a5ca85424ae0e70f12b9490ae50ce486032746c142550d339050cb098788f11f0948c2d46dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x80001a0801000000000000000000000, 0x822aa65b7d0400000000000000000000) :=
  checkBlock 8 8 14 0x7588bf47e83b8ff154cb74948509d622e507f32865728e543dfa0fe8590b86b7532a303991f336ec2413539a8c44db30b1130ba1ae027394b9439a16dd4688f06f51c2d32910d2176661a62605d4ce6e4a626e54a84ce522161b0f027a144361e73a190d4444788e4a4f14a90d2250a5d99b941cdbb09828778ef8db6474844e82fd6ca749393a1e4570ff273988922c8690d4ecec1fe1a7b08b1cd3a1fe1b279983e9fa869ee26e51e24cc43e8617c3f90a7b1163dc46670d21e8abc5ca23678a543c4fa46c22e670d3c4d2e593c14ea14646c8aa1b2b89a0221b3321b138b82fa8c47837a8de29185b75329b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x80041a0800600000000000000000000, 0x822aa65b7d1000000000000000000000) :=
  checkBlock 7 8 14 0x4344dc048ca7486b944190d72886a0c8ca748cb9682450814e884a748522680a1345254e21070f0e2e58c84e92e4189942cac4193a21a8172d0536571ea3d5194e87321e950e69d215ca8d1128490f1031972c144a50323d0a19c85213034e840e329d24b099584484d95d030909b95a161e40cf508f42a070948c2c4484650249d134127244a3441d0d40a0d3aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x80401a0800600000000000000000000, 0x822ae65b7d1000000000000000000000) :=
  checkBlock 8 7 15 0x94c5488888c6e2ee908528cd480820d0a698689aa43010d21a5d30d8b841c35da8d080a1a819688bc34590fa4050d408b32908586a22e9a085710d21b172ba14434ae39a5cd23a48bc0417476a52853484ec5dd30d46a6c45656133499a4912222c9221a52a830276064943c9620c9539a06320e676a043e82b90a4940d04277172b90d21b05428419f42048395bb52e694d841c551723244bb4829d276d04244e6204fa26c85205da697784ec0ce906942c343984d9cd3a3a64221439a761b171032e90b0511242bb51b31071948ed8c84d9648ca1a810e2892b89b06d3b503193487d2449085f8cc5c42bb51b1311a282ef4360626c46a46262150d22a99a260912fa3607291293890f10a21a574bd05362530d46ba62e1d26909d3890d2753677d0622f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x80001a0800600000000000000000000, 0x822ee65b7d1000000000000000000000) :=
  checkBlock 8 8 14 0x9592b17cce834ec2420d0a1cc39a351510194a164e4ac40842a06570b84c148490a08d2f9653a2130b0819cc0e25946a74bf294892780bd449d1e2541c6568f8a88911e4495c8d1273e87d4091311b0744cad3a2328f256479a48cc548a8d215d121a4da8508f3687310da999d029d41bb4122ef4653a1229d3be2e2329d13a87a1426d194ea0cae212838586f1a445d370f09d0d28546846a75368313a8c89d46a160b29d3390b26c23d0a17d3a8d41c9c09d4da0e662329b95c261a42c8a846a142364e8aa761644434c2e7e4251511a38a14454b22fa762e8307d205364362e11742a2a9d85c3c425021b49d3884ec2d1a917a915266456569d22a26d0a1b426e1a814ea0ddae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x80001a0800210000000000000000000, 0x822aa65b7d1400000000000000000000) :=
  checkBlock 7 8 12 0x10d3e47cc3c24dd213b15256f110332be5ba9106ca0486bc5da42cf921642a048a8794286f4a886885255e30b938f92444090136c36272b11a255f28b6ea6c275de458ef234409df0b3e876c351113377c2d36226d911577c2c468ef03e9bd030385ce52225d0b10b4ec44dd878dd1ba23517819ae02f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x80001a0800200000000000000000000, 0x822aa65b7d1410000000000000000000) :=
  checkBlock 9 8 16 0x3b4408f987b74408ed46b941b2f96ea446c8f1768f92167cbc442cfa830398de617ca45ba0ba6e9da2acc42b8fa76876c662669728831fa3c9051db13408970c6733eb951a9b21607d6cc2d0608f6cc2c1f4de0fa6f2390b4d9df2948a1e1ba3ec4c3ec45ca445261f4205b28343c3f5b244e52e546bd4768779f4910733fa6c6e8d92527110f8990f133a0b962f357a8ed1cb17042b7442b9652365db2b1ea1eb0f4ce221cddae921e214394c6739888998c215cb177ad0536570571fc834d83c5d2671069b1032543bde33533a45ea0f18799c78a1241a6c3c4ce916ec2d02194779d25f44c3a5070b106dd032a4ce6e505941820cb3358591307f2ca0c8191338b96521d28376874a0c40a6ae51024191321a74a05cb2920e6e874a0506ed398d942c6c81fb276ca0e17351ca42db20be83103032cca522f508520dd20c6790ba21a7495d02731023c9d285728850793f417d22f56c9bb3585874c3c374e58795c728778916cc2dea711ea1c5ca394ba3a487a2e57409ce521d30d0319e61a89b95da9b46a7411ad94b5da3b469235ca848e54890b43c34912428634e88cbb626e51b23660a768898da8572a3536a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x80041a0800440000000000000000000, 0x822aa65b7d1200000000000000000000) :=
  checkBlock 8 8 12 0x1192330d109a28818c839b9536452564790922684d14e223c838c84661e86a0c4661a46626e54d95c87a8a21ee58ca34868998c826e1a83232e5a084bb941cd064bcd40eae54788126438c25071910f23244b94e64250d41a6cae126910718c912e50930712b9cdca9746c5c46487bd48cc844784296440a469a23e4b094190f0894290f1f47127a0d370b12e4a51941927257134344993620f2726d0645a089ca27191069b2b899a064b99c40c7390a0d1aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x80001a0800440000000000000000000, 0x822ae65b7d1200000000000000000000) :=
  checkBlock 9 9 15 0x1072b059033cacbe9141c2c2123d12194c0d062070b24d22f51de464930c6839490909b3990f2644dced0729444ae23c4893243e22245098ca0e1626c8ba3446a131911a232734d91913745425068111942d0699869111060e31743d365709125e2e8d1250cb0910f888f5070b7aba48c9222371943c7ac0ce211e19d0663019d22838abbc246320e6814dd048a17c8a9ea71206ef26a8ca3c20c73389de97074a05138c87151519a0a6cae26681a1e4364e83136464e248919749cc1ce1e9746874bbc39c642053621a9b74881102e98cd04389de4651e0ef3e9cc38a0d2e10640a2719119398851c507414d95c8190d43e324488c9ea9b435d224c8c9d2734ba362e1de5904dccd132c93374c642053623cb21064cd36818c883136811031974d0622e50ce4b9263a43398c40c648ca2aef41845652ef465ca0b30322a81a3c20d393ac641cdea44515419262227491544e5259097898f58aa164e22a5944e32710631d473479132730d4291923274c4495c4ce244d129b10674883448818c886a0c3e91940b953645a08399217aa0c4785941a27190fa4b44660f330e52c9d32141bbc44440a27192c88ca0dd21070d1072b10a4bc4e829b2b8368e64b99c21436c1c2cc0cbe434e939a0c83a1a22729464e242b951aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x80001a0800400000000000000000000, 0x822aa65b7d1240000000000000000000) :=
  checkBlock 8 9 13 0x8ca5aef0d239a4c24f034b6325d0e9399268d0d23a51a464e94086e838ca51a3a5191c474a34da73499191b441871399a51f1709b234ed3688d44426c8d86bb6421da7111338c3c3891a9108d48845446c367689c85da5994913234ed093468ea4a6267114287c463243436a0a8d1221ad1a20d36854444ad1e8788f204418dd89a6cb61c48d48ca4769223b623193487ac3441c3c1318795c469ea6da18f510d879a50608d3d4da7349c5c4991b86c45d297 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x80001a0800000000000000000000000, 0x822aa65b7d1600000000000000000000) :=
  checkBlock 8 8 13 0x24c097869d5dad913a12624dda7f4bb95091ca910829d42630d44d0a2661ec8298c7ca4e570d0853e50d95c4cead9768750ea204899133f9d48791b296cc346ca2a2350a25c18d0a3a61b2b234eaed4e89d11a8b0818283f9029d888d909d889057890d4294ddb331220eb112228abb48d4ea4c3182dc453a25cd222c3698d02215054689102f9fe2246a75272708d4e8810f675276224441b4f61f5196ca046c91a9d76c4dca9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x8000120cc0000000000000000000000, 0x822aa2db200000000000000000000000) :=
  checkBlock 7 8 13 0x1fe521fd260ea499fc485293f9ee26a11139487b499294244ba46029b12211278c2449bd52e3d48c942f135536ef12e23c975289721642d0d24c85a25aa1aa8984a6c42e06a5958f912e21a7b52cce1ee90812023aa5c9b8987d08f3da6d261133a878cce1e9b03aa1626a585894a029b112a50934b91387c25f243c21b133a88980a6daadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x80005208c0000000000000000000000, 0x822aa2db600000000000000000000000) :=
  checkBlock 8 7 14 0x21f1721e45c8ba56f941b752f0907f072c34ea5b818751ca7d0d23e9fd263a62e3a61210d3aa5c4b94c42cfe931293dc4d420894991522612e912683b954e910989d52223e0246c4560a1b5e30b1fa1068982ccc8589127a4dde22f1508d41c4422a9178c2c4b849c2e5629c44c0c9348c9c8b858c5d0629d23097489712e2454e2452731729131268988ac2dfa1e497117278692745445e1b1324e56750753e962226128307986884a2f3347c05ba9b10640480a6d1220df20f69111e44a1e6324e4d9230321e8a92e2351242c868e23ea6c21b114d99c8b9b562837490d1224b83e98d0347846a3c9712e833588d53ca44cd1e4b8974188d53ba5ca11320c97949a44792e2426b42809a612168b2944c044292e53927215122670f22701112838b88585c2426e5625d061849b89be5baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x180001208c0000000000000000000000, 0x822aa6db600000000000000000000000) :=
  checkBlock 7 7 11 0x93216f1048c0d1ee9117878b10f14a88bc6cfa6141b7440e168788d21e6341b6441848a3dd223c836ea9449887ca52e4a458c34f14d830a0444a6c975290d08d1f6529b6cc4c4b9e212624e2e971e24ad2e8310b94895a5e2f0f6e887a8488a5c25cfa0fa978690f47a6db309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x80001208c0000000000000000000000, 0x922aa6db600000000000000000000000) :=
  checkBlock 9 8 16 0x4ba9492bd4528a525d0f262a97ac6c25d1e8683398d4a11e8d14b0d12e25e2e12f0d4d806358c364e6721a9752d1d0612ea508d4d89712ea541a3e1ee9041c92832c6124c446a5c58c6c4ce1e236028f12e25c7b41a030d4db64434ea0f30d468d911a2351e613d88306993c0d2e10622d269711b3ea5483832a0d2e20d2aa907d94a0423647aa50611ee90814b9a5268d7a88d11e6308d548714b854a35d22a497778a90ef54a5cea8310620c972f88d4d874a5c3a86931a6e4f0352b94968931315888baa54a838d9e20879f43d4c28d98a6c40d3641a947a8835299408358c5d4a2444989181a6c41922a594a3c24419d06a593915058a9507277ac34f174849a6c8112612a2529523cfa837a8831198aa4f0d21e8f4dac40ea854253626e2619c1d4ae1d51e8511ea941a95ba24c4184187b46bd552435427d21a3d47aca48f1070d468dd0f62d8ce41c3487a3d6211a44c8999cf70d12643562dd3aa6db30b16221f2d7a8975284ce1e9b788186068d0fa23e322528d2c91950cc43e91e206714b84ba0c1d4da434b28f8c8819f48f5484d98c9588f54a0cf620c4bc0c4186181c6420cd6a946a95ca07140cac4ba363c51b8081ed62a922e970834bc3cfaf511e7888f3c509449331d440d1e2161a8d4ba6db305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x8001120880000000000000000000000, 0x822aa2db240000000000000000000000) :=
  checkBlock 9 9 16 0xeadd244216f111a41a2dda1072b3c4869030521a78bb4469f289a2dba9b0dd11ef10db033a90341881a6c834290d086bc48f4d8813c5266d04f4992d4090d78c1d221f48b0fa931019391624c3ea0d0add0dd49a0620c41c3cfa97828971bb390dd12786c1cfe26d168376bd47c87576a12434f948913244f90e54bc1411b0d2168f21a671cc94a1a4a486c64ce51446c34eb2b0754ee1ae598842c4ce50fa435133d9d52eed4da84889ba0f70d4887b2263743dc348f4183e9ec0bf2d9c8651a4dd42a0c20cca9194a343c4ea4891e3c478c1c3fb75069922e11683839291eca1a068d4b89922c40445a0d1b1b6ec15eaa910b3a90a132f96e8a11bb0d76905848f941423d0d44df2ed06320d137c90d20ddadd4d886c4c6e90739c1423cfa4c90a3a46ea646ea3d522a424e1a4ed170704c9f48d5483e91b1b45b760a1f49920e8b1168576a0c11ea96e89dc6c3f8a922e738db760b0f7aac442846c140ca8d214fe838387a8fd42c2c4284ace20af2b19ce68d4bc144691220a8d4bbb5361ea8d4441cc154e68f20d1a11610a7f22d068d8383eccd0320247cce734bc1552b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x8000120881000000000000000000000, 0x822ab2db240000000000000000000000) :=
  checkBlock 8 9 13 0x42446d0604bced4a832e61ef52625cbf44788f32a1e25d1a2c50f2430d52ba41ed063292a43cea20c1cd439388325e36511065392efd43d1a12a830733086b93a3c12e25e2e838d91711af547c3d4ae517209110f528912f99e36265e2837a820d1e24f0d46bd43d5194190310d8ba0d1ea574886c4c4a43fa6445e3647ac506f510d43cf624e90c5c436422132b9499d06a56ec2c58883c85ea1cc40cfa1ec339cd1a972162c44ba54fa17c2ca14359cd1a83528254daf57888d10f0e68946a5d7226686a3c20d2e7512e8690d989ec22e734186b1cd1e1ce1e8d11e4b8750714797425c8a41c97206a5389f682b97287b20c256567d107090ac6768b419174044788f46ac430873588730fab145a0e36f5046b951e3d887a3cc645cb108d4b8e547c64e620286c5c4a9278da2492a36868e6b141a95bb05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x8000120880000000000000000000000, 0x822ab2db241000000000000000000000) :=
  checkBlock 8 9 16 0x2e44da544a61ebd0b95e88da265ea6dbaf917a418835cbb482a0622a81a457a0b6751229b50b543c4d54d881bb41b62ad55c86e92b768690f588a04d53ea0c3b4d24151736c0c40ddab90ed1027d1d4e681a8441e4243e861de59117a1c64b9828479a48bae43a51a0da8d7785c9b62e6b6a85721a434d222ad55c9b43690d3490523d72414869298295e432b7686913b8d869164e6ef0da1b5ded541423cd23d85c9b5ab171de08f2c9ee0a75086964d61a4d52e4da10d4167721069369d656ed418888b96aa04829f43a50d50a0a750ea8fa2e0fa3a9a64e0ae1f4836aca5055cbb48286922eb9769b606a54b89711549ae41651a1cd4ea508d5289704bba54222a809e5729b3a839a941cd4ae953c5d22e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x8000120c00002000000000000000000, 0x822aa2db280000000000000000000000) :=
  checkBlock 9 8 17 0x1d41153e9fdaa9129c41c4dc4c3fc2d221728d0f546d727ec043ed62122b9398404ae735288cc24529d43f573014bc5c5c81de2a52c248394af54887aa6c911e242417c9b7a9d41e2f5388ea918aae4ff0b0fe509227ab55de10b3aa95d22c41df1739a941df1739907253153fae426c2e61b2ba08b90f11e31522aef5c9fe167576a74355ba1fc77c5c778fe7d84885c242161ae910b42b754a1aa7c83e94a5f264f98b87d03ec56127f85bbd723d40858ab557211af52947cae62eef046b55ea2154add8087922677077899f41de26f907d7c8f52523d68315212a523442572f98b87894a3b84662ab93c4bf0914a3b84a60f39173153c4bef585bbc469aa1c54a42492bd44287d6a97c7c9098a889b548dbd5e27785b7522a307f6e8f945c779aa85a8e120f121617092167c8f9749fd3642d050faf92161f48586ba47c88585b754a454dd0d56e88f3fa6c4b88525dd22330b2164bbe5baa53a9093744e8f977884a14f9112d56ea6c8b9f24e81d50a9b136f96ea960211589a8484a5c89be43d9f29b10794a124a5093d853627157cc2c4e91a13a78c2413b258a94af5859097cbbc409f23f90b528f905d85bc43c5f2d54db7522b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x2008000520800002000000000000000000, 0x822aa2db680000000000000000000000) :=
  checkBlock 8 9 15 0x26c2fa440fd18cbef51ba368dd31a6d06b1091849321ba7d1d21d2635886e9f5328376a943c5363a52210a6ebd49b589fc1a5e24e84250a695280fb314297d7211ae90dd239dc4494b2901e915e23b8773683bde27d1d21e4e9789de2a1ac8a9130793e88f3b789ddba0fa1be56f13bd423e5723f04acfa5f37417e2a6e82cb753a537883e8778a9157cbc48a87778b748e214b925a1b5e2f577a6522a30de414da5c9092129b1f2a522ab91e80f64f4dc1426e0a850de07d5298d0aa33484f1fc9d11a3c62647834a14fe9b0feb93a895b74b10d27781d26d4eac48927869414fe11331416129b21234a94b94184d9f49d07b4dba4294d623936dd1e2ef09b3e93a12778a6ca574ca424ef13bc9e3f13611589a84449baa72783da84262dd9f9de9b3f9d522b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x2000000008000520800002000000000000000000, 0x20822aa2db680000000000000000000000) :=
  checkBlock 9 7 17 0x45426c915090d5c90d21a38a3411a91348ef5ca5d4ae502f9fdca1fce9488ed07f72c443c4eb154d880a13330e691083428993e936405de1ca71136202dd388ef319648391a44d0738a44e6202dd3952f4512e809d204d93cfa591d28d72c44374fa26cef39911223074181b53644438ca4e65972bb54a3a43a62aed136528736ec047a94a0fa74a95de12c52c453610af526cfe8358a744ea122154a9386ea74a549e02454349121a50aa57289d1421b53a20a975cb94fe3943762691122f5085868858081a61a6b48885085319a486a448972a951aa30fe9583c4fe9d728a313a3fa0e1222a9d1ca9712e4e897729d2750f64b9d28d11a84be52220d0107d0e93ea1a7b98a449d202275cb1103ca0cc6f903e62a59789ca106f1404e5448834050b0504f488852f886a443eb94d209d78cfc88bbcea262e51ca7cbbe0a7f4d844a0c8689d8890644b9494886a2b2b4190d405ba275ca9b0e527622ef0d277a5c3ea02728e546a8d4a4044bc1480c441f4fe1fd3628c3e9de9782b9572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x8000520800002000000000000000000, 0x20000020822aa2db680000000000000000000000) :=
  checkBlock 8 8 13 0xba4154210a3d82fa34e62e4914bca54ae507f4887da45d23d4e91ea3d4fedd58812301729d34508338a5d4a3a4a11d23a52ea51367588a744c88d7290d25c1f49d7dbbc7ebe522122215016e91372ca4729f239622ef528974144b842a5e36fd0309f6563e416533058aa22ef5ca8c0fe9d3a84eca5ca1d3152843ea1a9713a72c4c4352e74a34f94890522a9121a2422fcae0a851ba10d3ab74bf1303e626759f9de7f4d842889984a30693ba5dca3753729529110fe405470507d4b87f4d8a30fa225fa9782b9572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x8000120810002000000000000000000, 0x822aa6db680000000000000000000000) :=
  checkBlock 9 8 16 0x1f44d9727f1ea3d5151154d9b436a95d2294f56e87d09497e2af51ea2325f8aba4455eadd3fa0c4c87487f858e98bc55361de1fd173be63155c81b62e73528e91f4195d2117938c6e977a940faa522efd31ae43a4da45d0b318fd095989b4ba9b0e92f91507993c2d364548a9364c6165f5c9fd06ed13a4154a45c7f20452a747c93a4154a29515415ea5913a45c4ea95ea455f2829f5063e6022750d0fd30be493a2a7ca9411a7b7a83fa753609d84c654a46c86a2aa57ca0dd21fca514a1178da52610fe7e937157aa0c408834d94af96ead45a89d41452d137c893d34e985ad53611b055c90542c828f98b9053f6172b041e1a654286311a1450a7f4e8b50c618dfa853484ebf42290731a14fa08f4aa142153a46e0e6e9fe8e0630ca7d83a1424e2fa161a194fa6e9fe0a1f483a75daf50f53e86d0c27d4a90d20a575a90d0c63d4ff0b4ea6c3f50a1fa2361a8512711a4e97cfeed08cc360a4ad3a3d47a92a4298ca090d42c14ff0b83ae506d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x8400120800002000000000000000000, 0x822aa6db690000000000000000000000) :=
  checkBlock 9 9 15 0x42e2a0613bcae3be167d1de15c36a34779f4be9725a4d9de1de3bd0a578b9cd4a1de7ea5c26c993f84d9fa578b8993f44cc2ddf15094bbcfa0af1739a95729d09d50883a7572d909b42c1cd4a41d1a14b17232ef22a4c5152c9367f85ae41fd154d90d0db0b5288b1fc8a91b1708abbcff0b5ccad3a1327ed147c8869e27c9fe169b09b0e67896477873468ef1fe17074eae5b2751113a6164d8ef1df0b4c81c4aeef4b897136136a58b82f9b26326e1626c83a348a91526cbf0b3f87f03ecadfb174ba75728311a4e81a52e25db27f1128d5080ead924a869b43cc553aa14d8ef1a482a1a6d10a1052bca4e621442c344a8e2732251aa3115388719491126c444634d95c434da8d0e277a8246ca4b29d528a50de0af151cd4a254fea31de0fe93c541e5370da08a31fc28e2aa522a52a6cef2ba75722744b87eb653aa108d39a2a9b0ef1a4e61a50d3691920a8c95c414ae77a249d90522719428ef4b9a41c6568d51839946ef10b191de26cef2c8ef7d84944e32570b28d4ea944cc4b9a422a8292e715295d462948aa8c779fa970e628e2a26c8abbc38c654a3bc9cbf52e574eae62ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x8000120800002000000000000000000, 0x826aa6db690000000000000000000000) :=
  checkBlock 6 7 10 0x3a48b90b6ec2501046c35d2265ba91050c94979d91725b3b8d87d1d496c05721370d2444d92251c54977489122651a2e1d5361d448c96166125dbab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x2008000120c00000000000000000000000, 0x822aa2db280002000000000000000000) :=
  checkBlock 8 8 13 0x3ac547a844c25d2a5044d033fbb5722e5120ef3d4cf0352a6c3a85b40c3a8f533bb54a43c4490f225d2a55383abb4851de5ca2413c892128540dd211e6d485daa54d98c3a50a2951e2e4fe2943754b2b0a581bd4ce08552ba40954090b095285f7ab761e132f105f8aae4295d28f0fa409de295d29b1ba071205d29d528e926ca51ba4793613a8152cae123b50712776a95ea671ba0f14abbc429024db74252816e8e94ea961235474937377ac3cc6a312b44d464887c9159acad362750f3d452a060faa331a6dde28cf5078c26563c4f587a6c18d0a1278693a9b02d9466342a068f958f587a95d240c4250aa30a314b0f849097aa6c0cf0d4d83f94aa3089848a52247d3aa6e5614a8f1e29b1ea5287d23d36a38798c528a5538f50f52ba943c4ba4354b330fe1f2d53c523134d9edbab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x2008000520840000000000000000000000, 0x822aa2db680002000000000000000000) :=
  checkBlock 8 7 13 0x29c4cc1bcd343253090a134c4e569b1424a5152e89b09e359368313648c4cfaaf04ad469d8489d4891341c0913acc4faf957a044556243c87a24455064ad46f9529031f2455623e54a6357881a6c87a8d72ef1461ed2221493a344ea4eb11121d43a9f5220de8995a12f14d90f2448798c45cc2184e24da0c4789d4185093b1587ac55e28c58a6c4555f0f2444e89d4889d58a0c578af8793b0919dc3c58a15062341f62a9d0674e90a19cc68951d6c4489b93843d468d29d0912215d0693c350a6909109ba0cc69d84c0d4ae91624254629d2229c750ea9112241c240ce759591748c4c8991340c538cf273a86941ac53608520d36690419dca3428892452b81c248788f112a33092581be54add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x2008000520808000000000000000000000, 0x822aa2db6c0002000000000000000000) :=
  checkBlock 8 7 14 0x1131060c7133fa744b62641c1c89a5a43c44e7a7550be44843ea2b0f9583f9d43e9153a8fe91899ec7a8959ec8787f89a84ea28c0bf1353a465a22a205470f2063fa444ac8a9fc40cee913785f409d4fa1fc18cff130913b8fea31469ac55074ea643d6063e47c9e22066e751322654a3d44cc54fe2549d1f2a50fa3f8814ea6452bd5470f1e241cf53c53a1b436a6c7aa75622754a8331848bd407d78887bc5ea99a198c52a0cf6ef0788f14c9ee261ec3c53a5c925263153c532631f3039c8950da9d06d41e5a0fa8ba745c9b44c53b159cac44790a3d53aa50b14d8b910a7d4a9bc3e86d3d4f2529ed06ed1622c418d468f4e9090f10859dc55320993bd173ba953a6313a07d4ebc43bc553223c850814547a9d52a8e1e1b443d3ab10632148bc3d1e588812764e62f0f4ea95060a751a648694ea514252871419ed22e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x2008000520800000000000000000000000, 0x822aa2db6c8002000000000000000000) :=
  checkBlock 9 8 16 0x11a454ea9b1ba7a87a99d361d285042c25ba26c8d20499748f44adba4e5eb032223764226c88ccc6e9332198881ce5eaed41a943a50a43d4e10f7a8dd47ac4fa23440a9c13cda4ac84a0d2d8a876902796eac53640c40e4eed206485da206674dcac234dd53c3c215ba4844c90f26cb73116240c25d213626cce26d1ae9ad8dd3d60626cf51d26d1bb2176a0d4a630ed2123b626f17c895c249b0c2916e8375ea0ce2066744bc495b76124d98d3a0274c68978a6d421372d1f2913b572142fd244819123c8895086d0e9448e91fa81a24dd9598d3a9b0c61a40c6e998a74da0f2fd6ebd51a036bc4ae53a6c429e25cc3c1bcef788853c4dd7a972831ba5c88d11536c4c6e9e2f553a453222a89132262890ee994ea0c204da0da46c3c4d91a83428408f43d4b240a353ae90ee4ae061dc4ae13034e92b42b7440c2048d4ec9dd208142ba44293a8f0fa368812b99e563e44cbd484a2a0b28d4288544881102852353ae921242b761e630f548909245ba214818ee10a7aa34749eaef8b8dd4ca44d64542650a83769bd4aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x2008000120810000002000000000000000, 0x822aa6db680002000000000000000000) :=
  checkBlock 8 7 12 0xcea50faf508abd61a0faf521ea547ba45290f7a8a50c629626295069b8683e94a8347b744d8892054a08f8790af522a3d61e23d06a574842a95daaf142106af136f5868af0a52c953330a95295e834781f50647bd41528347a943e86d8983f94a613a852cc5061fc99c3d1e9b6ead42d61221446a642661aa916a09e8354a3dea1522a6668f0ea4ac9993344e56419856a20a3eb743f8a69b5139593141ad5530d4d89b11ea93b4318958a3cacc30d4dad55ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x2008000120810000000080000000000000, 0x822aa6db680002002000000000000000) :=
  checkBlock 8 7 13 0x4260aa50faf532a0c4d88aa0dea26d4ae907d4d886a943291ef541b74204454dab94a9361368374abc255ea194815293626c4d91e21a9b2be072b057c6d3632833a951e837482a52af52942267f06198a0e1a47a6dbab51723d6061023d5729507ea54eb135787ece416c5a9f2af31cac768b542657034d8811ba195320fa869ba650fa8f54bd4434f90eadd5a9029b1022052aaf07d07d57bb4da254af4dae506d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x2008001120810000000000000000000000, 0x822aa6db680002002080000000000000) :=
  checkBlock 8 7 14 0x2743b5271524b50f9d8ed21b47939fd3a1321db274e97e0e204166621032725aed3ea75baf507d7687521a850f2255fa13c95769b493a564349521a4a9eb27214ff074eae45a820d2aa91172523b663274192d879f5ba8f13a28e51dfa9d14786ad49289541bb4da1848f7c87d23c4187547ad4419ea51c9287d2da0e4e1f44d64e8354a069d6ea6c3e87e9d421a5d3a83fa6a3a5db277aa0d3a25454a743ea6c1da955c8b50ea5a8957693c7eaa53a833683d4fd4a8f52a53a751291da49dea7d0ea4a895769277acc493a76a38a9464ed36c353a838387688347a5420d0f30ad5f2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x2008000120850000000000000000000000, 0x822ab6db680002002080000000000000) :=
  checkBlock 7 7 11 0x2945094aaf0fa5295e8101f54a838a841a95ea9d13614a1f55e8f15e1f61a9b95a1e26c4d91557a74f92240b29b8686721b17478869eb2740c8492794838d550f88c553aa541ba4096129409f52a4ea0dea23c16c67479194ea0d4a06952a0c3aa3c8c90f135868ce833ca7536dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x2008000120810000000000000000000000, 0x822ab6db6c0002002080000000000000) :=
  checkBlock 9 9 17 0x3a43a61e253150dd2524cc54b331434428ed938ed8aba4fe43c769d27f1d20e92f9fddb151112662a77c1c9491543d327eb74faf51ea2046d434436425910b19769196e9274244662a24e8cc55da6d2529d9177ac3dd2a514a21a8a852cb422f259dc56624f36898c5428a55fa0289f52b313fae40fe835c89d9eb0f0ce2332141bb54a16487a6446506a56ea3c22b0f7a85099c2e52a2f85ca2e4f0f2678a86752a0dda1b447884c650715094c561ea574881227190ea3e8753b4da0fa7a93c989ea7699d06796ea6c4553611a8309d88c55ea46493c349b045d3af541c3d4a26c4e83ebd44da651f0f0254cf314e84a87f3f44b3ea3c87a8e494fd0fd98c3e6a9d7a838c9d2b11e1f53a0fb0d9399c19d1e3d53b0f52a0dbaa907d4e85c9f441a960a43c3f8fa5cc541118a9fd064561e9d7a85c87eae48f2883eae4da951ea4288c972953688c9643e9ea790da47ae62a4e45cc9d3b83a7442886c8442c653aa5768a51fa5287f2953b0f13621487bd443cca42c541da658a9b4928ed1c438c64da4a53b3d61ea54ea0dd2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x2008000120800000000000000000000000, 0x822aa6db690002000000000000000000) :=
  checkBlock 9 8 16 0x31ae418d720f1988f93fa6db23643188c91e5c93a2849d4298cff150077a8c36624c4b989c5493b64c6f103da3c656c89d1318cbc44c4a9973198a9b40db318a8f223cb4885a9cc63226319789fc78b64c623c3c9fc18cf29b3c60739579d4788319fe2a4cc14731c54fa0eaf12c9fcbe1ac650ff154480de9595bc44ebd44a93ab951a0c254b98a81b51f1574861207096e8a345428c83146918aba55e26c8aa0c95a2aa308941a0612283112a38aba492a1e21a9b21e8f08dc3e76a3137133087542606dd5a893a3c2242b9b444c151f1504c95c2b8da8f42a0c3d83187c93263479b62a1153da3c47a1506af10a4c8751ba4b2bd1e0ce3ac0d36225135189b1198b9322e477071279643891a850e233a6e73332561dc672243bcd63ba666321077448e228835a044dc544dc0c858b8774ca8d0609e8a8650b2499ca0c1d51e3a422e4f8aae5062e5366d02ba4e8f08992a6cce4ac748ef42912465333124a6ec9c479193bd0aaf41c844d840ba438a2656a331a75daa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x8000120800000002000000000000000, 0x20822aa2db280002000000000000000000) :=
  checkBlock 9 10 16 0x3d4478976c877ccc778ef6c96e72af1136e91577915434479254b8974db756a4ec8c8a12d8ef464da73232464db13090a2663428fb12f1372840a0c4b89709289398892146d40b95deaf76a940ed4c91af5419011b30d548f50dd4d88f294b6f95a84cb644d8a9868349eaa91067d2951edd11e294e63647eb74ea2d5061321d536dd89be477936ed57ac424444c4d420e927912830d27493b26d06975290f2031322a7a84b8ea91287156e9c43a87924448a16660eadd89a6c3b6620ea4561f4331bbc42885728e57e8754d8730ed98ccd2577a845386ec85091d2e51d3151ca48cd4e20729cd2e488917c984488993187c9b41b5224f419addea50c2214fd3bd4243c42c4c202dd8a9c43e9daef4c8fd1d43f62b114dac55e26c4892e24537090af1d5362bd4a2be1e630e24d830a449b5788d2669b98825cb1579c458a6e1283038a9441ced5e2250114b29898e94bb9429497849011231525e6a14e4bc25fa424a3c5498a145893c4789e51e2a42abc3a8259a506974db756ad521e25dba11edd7a810c9786a6e26bd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x8000120800000000080000000000000, 0x20822aa2db280002002000000000000000) :=
  checkBlock 9 8 15 0x29c6ca8c26df2af1154182462a615188aa448aa1ab574846d36b56e81c48d2ba149484944e3221481a6c42cacd24549cc6439a2a9b5c8ef1731535b94868c6af76a942e4994181018da0d4a28e80c6deadd36552364418dd11aa720d4a20643506e937536f95a87e9d48a9fa4355283106d90a5418419cdb20734abf4819069b6ebe41fab94a86d204b94dbb55eb11425c88a9128311a44c4d4a3bc538b977be453853b96267aa34122b93588aa6c9153a64216023d4f9488e51ea8d1222031b202fb0637d97d0aef3588508d3488aa6d72e576a954620ce520272c4c4c94aa30a548841a062462674a95ca4d5ba7112afd0ea53836b94e63b5f22047922a1d54e914c83c9d5112e5629b578f926c21546b922a224914ac38936b184ba44d84dc4d12136b914e4dc4d4a1464dc4e06e514e20d3552852c0d36dd5ab54469d23d5053ec529f66b808d51294b572f91eaa51f23d54a6b48826e03030f580a8d6abd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x8000520840000000000000000000000, 0x20822aa2db280002002080000000000000) :=
  checkBlock 7 8 12 0x1e62a3e54a8326c1dd5e2751a43c7dc054aa30a3958449069b11e8789d41abd620ae1f5469b24a8490942a064548acc50995a0c5389dbbc77abd060ef2ca15470f52ba411eaf2029aa6d621f28490942a062bc8595a0c426870f0a723e4e4dc054add1022069b2e51240489ca486ba480ae44d8895395e23c53937437489b5cc9c7492780c0d4ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x8000520800000000000000000000000, 0x20822aa2db2c0002002080000000000000) :=
  checkBlock 9 9 14 0x21e7d6ebd4359d23766a43c5f778b6a50ed7a8388db271159a9259396c9d8e5369cd4a8f04c492e54488946824a0481a3c41884a04922064a5b0ef808389128d729cd4a1cc6e86d374e67513952a0c23dbb0158a6c44c9b2d8771ba28a1e8139a9c52932264849154ea95d208142bd43d50a4e844c552111574a74f577a961e172fb80876ae440d365ca2429c36a744ea25368d0694d90f077a14befb1d23a474a151b3b3589b0ef28a142ba34809d2814e91511f0f3bc4ea3488d7c3ee5a4e93609a9d4695d12224409129b5ca95caa31421d2e520d0f4e8e94241ca754dae4da4244abbdf2214878e951c5423d134eb743a8f54e9f2811367c87d6ebb5322430913ae93944290f405ba13b131153a50a102949653aa372cd47488f809012272111e44e432908f90ba5cb2704eba44eb96861ca9521e205d29d3987aa2a4293174a750613ae90e94eb952b51bbd4a1428508541a269d0834d9da6d22213a8343dd21de96a75db1511e1d29d87a0213ae90593a53aef41a947e88f203139a89b769010e28352b7562af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x8000120800000000000000000000000, 0x20822aa6db280002002080000000000000) :=
  checkBlock 8 9 14 0x5ca74a313a478dd9c8d97cabc4262a7481ce2aef5788aa1ae915e0ea6140d36dd5a847b941264e830b6478e510a834d95c8d10a4491923c828858cd4cae26c4dc0c35a14d22149c89d42cad1aa30ef242e94e87d215ca274ef27242a2650ddee52b84661a47c47a16a6e5349f2af76a9426ca5136b95790d099106a947a6a52abdba12a47abdb220c226737eb6477a944d9b212b137eb744785b0b6831ba8f52847a1ae908f30a06dd4d841a543761a9b0ea41a068f57ad5f20e6a505739a6c26c93a3249dd2a514a294869b662255b2b9086a32435d327529254d96d3a13677a7410b1529486b753a7703cbbd3a5c89505d8aa74da23c256724653924ed986a75ba2148c836c55d29d52d0c24a9d6e9370357a0ddab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x8004520440000000000000000000000, 0x822aa25ba00000000000000000000000) :=
  checkBlock 7 8 11 0x10d819d4588819f513011124d8f126c4488967a5e069110e1fc3fa1c3c50b7ca44454f143add423e50b0de3e4fe40526cf1f2875191524af91e25bcac85a447c8b722e5b9bc7c9fcfa3e61b014dc4c96880c0c48a4c3ea06cf3f880a4c8090f7c844c05267d5b90110b67885b3e1e4a6027d5189311301538752248bc048583a9551e22e6f4ba453709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x80041a0440000000000000000000000, 0x822aa65ba00000000000000000000000) :=
  checkBlock 8 8 13 0xf1232971e2b304ba1f298690f07f428b74bc35f207f2da5c7ca8e0212e86be44b8a3839f301438970b38ca0523131663a8f942d461fc2dadd2e3c442a8c978785bc5c3f96f2f28e020fe5ba5cb316e858f93aa844bd465b91301439193e442de2a148c24165131670907178d0cfe425135b889a5c09784a064ea38084bc9c8090149ade2e11e4390f40a8e16f50854987d4b90933919116b7878852248c914599264bcbc499470711247842a0493a42715188dc9d6657808404b703081a3e329724c2447d9093ac051e49acc203134bade2e2144ad668720659a3c87a8e16a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x8004120440000000000000000000000, 0x822aa6dba00000000000000000000000) :=
  checkBlock 9 8 16 0x692030312f4b91eb31668081d502b389859844cbeb3498849d51e4261a974889124e95acc59c4c5552c64093c051981966a5479c4498499be362130f2021d52f1310e938683bc3c971224248da241133d849ee030308580a4d1e9b1014790110d80c254a0df2b0f64d9194bc06261ea06743c244bd02f54bcac11e9b42820612854bc0526b711923d364654a0f55390d3c5365b1463c5198989307559a061226d257acde56063528b329d0278c243c62a84bd61e2cc0ba692129378a6c3c5421fc425430359a1c44909509669991914240c25e28f48c2c538488a387a151e10a894a50d10b01097378a1479d5362530f049a1546126b74b83fa5d0143887adc4ba57255299425d220fe932944d8933fa450a0ea87824cb2853f9f4a5948b70fe9143e8b0d10b1fe568789b216918c84da4d0b2de1af18990d05d3f95424d0a4bd174d81f5270d5ba5c0de974d91e435e29110d4b94a2256e2e844adc295362256e9742c3e12f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x8100120440000000000000000000000, 0x822ae25ba00000000000000000000000) :=
  checkBlock 8 7 14 0x10e97086acc4ea4c86a22b71e21fa937c9bd2e0977ca844b8cab31f24e8936aa6c4987ca4d2e7d3fc4c2168f428933ecce24c4362e26df3134ba9410a6f338b31662949549c9c59877c254a85478935b8a513b1321a4ec24434fa28c93378b32751ef514a2748f7a88f0f69d8499c5989d898b31269d26a86c6612754b84e9e25bc242dcb628c33ace6e7f16649cf54654a11259a1c8194643bd449cce1c49351a966e8f8590d10e2952e5b91b7e84ba1cb716e7f86c4df216e78a1c8591208744add2f092163c4b78992542c8922e9784a6dab2b025d3a9b8484dd0dea7c8a313625d4659c24528236369751966f58b8529e3090b311ea59284ec44c278bd616354f90d53c486a9613330d512f0d7cc4d6f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x8800120440000000000000000000000, 0x823ae25ba00000000000000000000000) :=
  checkBlock 9 8 17 0xea3c43ea26028724c0c625d26898089d13acf102978ba4444a1e0c223e0a6324e02044a14874798c4788f27880c6d2e937c840cb5171f68909344a3228c19d128f80c164ea50b71e293428828857ca16931e24dcf14b51547b3d4626b0b0fe9d093978a324e2e1266d8583fa4ca37ca3d3609333d0a8f1269701b50a8f49817e5e85a3d9ea35282c48abc54214a43d4c51ac51e2848f7cb3c26c4ba1c4ba752619e9751c5c9ba4a24a870fe9b4e810e9347cdd0a10b1578c2cce0cf49c6424d1e4dc21d9ea18c84d8a149c55e30b19e0cf1371549a3e6e26c3ea4de2f93a8a522afb09acbe2af125ef909d4988f2069d07f4990347cdc4993567bc61610a26e2a63126a4bc5f32b4884d9463e5e30b04dbe51e78ade1e126465468f1269d80c2422a8f499010979588d8dc3d462dc23c47936b731927018888f093479e31522a78c24529413c62a3c6129111e4d89b295470f85852c24f116e2254a8f14a8b96f0f08f44c060a04ba4a8947c14f11460a39ba964b092121e28f21e16424f10934264e4b9e28f8299c24ea38b8a344444c151e78c0449884a94b785a459ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x8000120440000000000000000000000, 0x82bae25ba00000000000000000000000) :=
  checkBlock 7 8 12 0x42c94c0440d15348cf047936b74b90167c0c16ea1838751f4494b80b27f50c1d9e9394a444d89b136918a92b1369116e95850adc7f48a1f1507f122b7508a153c1e5226c4d9f491126142915bd140fe91499298581fd42915bc55f31321633d1e22a49d0b67a8cfa25c8f0b32f42d3610b67a8e1e1f47d8fa814560219e206cf809fc8f83aca606b707b206cf47a7442cf92a8b74ba6d2309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x80045a0400200000000000000000000, 0x822aa25ba40000000000000000000000) :=
  checkBlock 7 7 13 0x1032d8994bc0410279265e30b21a2b6524543ebc4914ca6c43c164fa90c050a15b298590f13624a6f0de9b9ca45f31321e569012b6064141f529809014895a5d12280a0a819390f11e35a44ad11e1ac8f92a06162b41bd2e204f942d1e914dc2443cf243d01849090fb0f21f0b7890f10212e814dc2411e8184c2d22f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x80041a0400200000000000000000000, 0x822aa65ba40000000000000000000000) :=
  checkBlock 9 9 16 0x254f245532f12324391940c21de30797bb42651b42842a35158289942d2220a9712224502470daa156a6c434fe808859f2850973fa17152c91507f4c9f48aa843e87d7cc043e5152c942ad438ed1da85c540ae63206524053225c577ca15361030b1253785164a85254e6f948c4c2850e1fd15938405028515b2f4d89b1370f09b50ab60a07d42c3c215e247a444895a8711e508ca26c26d5a47cb50a1370f2b60a818589596442ab443d0a11e8548c2c568929bd229b7cc24426664242662af195884bc6020f1439f48491578c3c23c35bc62a1f43ea0612918582361e7921f0982894c54478f24ca45daf509b858ad1012b53623e0a5721e56c2d0221a11338bb55a4bc2bc0480cb4b3290734da648095a15b2f4d83ec3cad85c250a23d0726489c648c833a048f84c2d22a505090f15568569f2790fa2b617158988f0f237c55eab11154ade22b44cc04915288685b43ce65f10a7f1023e5151f29108ac66167cab66e87898f924e49cad8289110a81a1e5e0fa8710aad056a14e70f85a042b60a8c87d10ead10b0f85a961224442d2247084c164e1e3012451a5b11578c3deab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x81001a0400200000000000000000000, 0x822ae25ba40000000000000000000000) :=
  checkBlock 7 7 9 0x9b046a6cf996a5c0d51f502f585bc429478c2c8ca172b84843c2dea6709b2344088146a7426e1a46dfaf98989b294d5444789ab0b84890cec469cc3f5366aa5c274d5909371125609b92bf51a78c2deb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x80001a0400200000000000000000000, 0x823ae25ba40000000000000000000000) :=
  checkBlock 9 9 16 0x10510243a444092710f0b0de25d229b3e9270634388148c2c4293a2046f25d229b47c244688d96c974d93512b4bc549a93526d232984c041b4fa1b49d20625d369147929203059092b0c223d3a274f29141448a6b2985882a350b073908fa9587bd411f194b846e4a977e901454356022f91a1ab151aa875086ac0443a852f2978895a1c8f10e3c50147a3423c7895a872da848288cc1656234731173492e36974d84a50f2d06d8ac154a0ba4288199cde8f2560de853cab41f48ca3d2224c829f55a127338f926cde3e486414fe8f95847cbd1911e4a55b0581a5c01fd2e9342cad0104ba17293e50a3e50b8aa44fa049c56a242ccf2b40442d0a3e50b8aa451ef110b464f14384ec9478c148587f7ccb44560e930de1a50e1a50b40a6c2748120a479bc974399e5610f152066f0f29d0949f32b8abc5220c2930979a8973ca1c495059390581a055aa1848516064ba3c4ba068282751f2b10e478be46a4616091478913e92e07d2fa444a88f489a4df2b08748c2e2af17abbc8a8a57a83f4da4cc9d1311e2053689c6441e528988dc944ec4e32a12428a89b256978c84662a4a91c214fa5b0632ea860ef14889114a0e6694da5c245431303e90a694b83bcd28552c155aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x8000120404202000000000000000000, 0x822aa2dba40000000000000000000000) :=
  checkBlock 8 8 14 0x25c8587f7cc4c1bc80a5cff091194b81f27d3fbc4fb8989125d4a3f448bec1f271379193e4255f26f3fbc43e5e246522975cbb45088ab54234e7174b81de5e97528f13ec3ed22971f2a10f17cc1c3e4fb43830c1517378f908a97df2f14ba161220a7cbc421cf98a830c5417d627ca0e85959153e5e27d9bc84845612938c305789073e50a214ed0fad548885414488414be871bd0b2f08582be62e975cbbc7c87d8f9379c50a284974882050a7f06d438472f842902472843990250a1cff0b848399c49125d4add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x8000120400202000000000000000000, 0x822aa2dba44000000000000000000000) :=
  checkBlock 9 9 16 0xfb09212f9025d0b0520a85bc4215f21e62a3e5e28f21641d0ea18486aa16f17a87ca0e3e5098a9bc4be2a8586f7cbc4215093e8a2c243e46f4383fa14bf158287ebe4215f24cc162e975cbbc788f94bba47c8859f6120fb0b7a842dea7f1bc424849fe6e3c4de7d07f3c87ca167984a850e07f97c248491a50be52e42d4edd119778ef3c616216a1438dd528877a8ef3c5723bc47c2c7890b50a1c6e92ea5047bc4dd85bd411e11ea7c54df05778ef08177a5e2eb99599c848f54b88aa5d090d578bd4275f610b150a543becf1379090faf11f2455aa8520a20b154cc5d2eb9778f50de0fe7d89be40de7f3ea1242446e5ef17ab55bb010f90769ab278abecf207152972ed3543562a791aa4641c4855cbbdf21c4f2f11aa8c85f8586f38b747c8f97690720f0977884c2dbaa1438235f2dd0be898f91f6b97ebb44289922a84a157249c811327aae5da3c450de25cc55aa0e6ed21c958818cc24f51ea3ec8a10e84a15f2b98bbbd2e91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x8000120404200080000000000000000, 0x822aa2dba40002000000000000000000) :=
  checkBlock 8 7 13 0x25c4a4fa455f31322a4091f3cc2440a9c2843c52f0525a8286f78be6121e47cbc41e622975c83c94309858a12327da0a41d030910914324c550a06f95c54f20df157dae562ef06f06542a0437be437902d58488ac4c0196534323a1503098581e2f942cf212f36b541941950a473fc2d0309538d51f24851585c4d62dd0a110add0d2974d840b754a22e58bec7d96285b743f87f7c87f85bc6260ca792442c4fa4b91525dfb051fa58bec45445c7cf2194455f27d12e793fbc572ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x8000120400200080000000000000000, 0x822aa2dba44002000000000000000000) :=
  checkBlock 9 9 16 0x18c3690a4ea6c4686f53be4528a114ab98a84bc24216523c613153e81bcfaf114a4148abc4ff097c8b96a8f910229572970a525e97a2852ae5f3052329d11582ac62e1e22843e5e27d84883bc5eb3785bbc1949d8990d4b90b78ba409740a332f849130df097c8812c4a129daa42435612424849327c9f4ff3785b74425d214a2c612e93b6320b982884be5626f10909b5cbb44d881848d55cbbc7e8810fab91aa425fb3377c14c2979583751e5b1baa51de788dd0b3295d28f1e250bbe57090b34087d2ce5220ef11e2dd95bd616670de1fc9b4b88ac147a9aaf111f5ca5c8490535572fb0fb4e8b9030a5d73150264deb98abc60a7c8fb3c5aa5913a49e0a22a25e4eb97dc5dde25e52a151512e89be42344b94cbe4782c90309212f597b55bb011095085cc050b1425cb55f628428440cbe525cbedda42445612455eb0b11f93a163e4b31c50aed0de25cf950b55e2284ed0f1378d546be43d5093b842bc4d52fc2dba23c631f6528454f250c248abd6161e250c54f56abbc23e2a3d4be455e250bb53a91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x8000120400200000000000000000000, 0x822aa2dba40002080000000000000000) :=
  checkBlock 8 8 14 0xfb8a96212afd26d2eb90f91f6b926c7e9ad2e910b90915cbf448a0a9b4bab44b84bc644bcacf5338529ab0914a236d526d0924afd4bbd61ee920a4147c8a14a61e2060a732c65625ca189b959630f7a90502f9eb1519d628f0f9354f58792f1022fcae0a17df61eb0135a5d72ef0a1936dd848f15c8dd09b7a99c0ee8528450a6dbaad9b8e91295692a50841542ad4d86a9e2817ab761e14ae914a4d9f6670ee2953b0f4783c4b12961e3e48a9e5230921e05f48c1de2f509d599721def1374fa11a6ebd4ce0734abbcb302cc14fa4a8a140b743c48d59909102f16ebd61e7f166508b37885293657338a14883bd429d7d8508b3788736ec2452966425baf587a3c4781fdbb37958e91aa4db74425aaf587a9cc70b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x8100120400040000000000000000000, 0x822aa25ba40200000000000000000000) :=
  checkBlock 8 7 14 0x26c126a58c8937686d67a5c42deaf11124b8933b54a0952950250c6478c2e121662cc9394c2dea1271742c76a943f4d54b8272574bcb6323c61709216f59599c858cf12e67c250e33ced27e4b9dafd049b3d4233d2e284971fc4e542cf89a6c6788109320666ed9ca940b340a5dfa95a17098c889bb51146467bf5f63d4cf2267a90b84b55e27504bc954252897137437a83d52e9b2124254e0974d9ab090977ebd66673102528fd7aace2e22204a9ed42815392559892a853652c242951e22252ccd4e12539c6c7b59bd61629488925858fd0ff0b092bf62e49616737a94ab30f546839a052e0fe7524b1350a6d9f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x8400120400040000000000000000000, 0x823aa25ba40200000000000000000000) :=
  checkBlock 8 7 12 0x2948a9177eae41fd727ed048989344d4b1912e3f87f679150fe8ab3d36a114242ca14d90b10f155cbc43bd190938cae62e464779278cae59e11967ae5e20b367ae48aa840937eae449843bf573198b8a511977ae59e979599c8984db3c9344d4a29c67a6d4229467ae44659eb31ea4654a977d85510b2aa6c6787db3d2a24c9b86821cff0b1e62ab9789d40cf39a1d1e09926e1607393c559e454cf22a933cae5e233c2250e4650367a3c3a87f42c8cc550e1d52524b1567a4c42d2642d0e075929fc1d4feb30f69b67c4d4291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x8000120400040000000000000000000, 0x827aa25ba40200000000000000000000) :=
  checkBlock 8 9 15 0x4ac439268385b26c94c1d9e9107b498931270b43c4c166024090911af52128185a9c24e2e789171d449a2efd22af16a8cf08aa4c498938ab3de2d54892d43c3383abf63210f88a3c206562051187a5cf625d27170ea455221fd0e454879ec930933f840d125b95a1d360ce48c548a91539cd41ce1f1126a4dc368ff2b8aa4d1f0b12e4991124cea40c970fe78a4e560ea934d90326c19c7f94a4d22cf848889ea26ea149a1c33e321178cbf41039bc56163aa1f0950a6d62203092029310e4987b24e2e26d9e9752880bec294fb4be029707ea33014b88abf5f69312e234466024054a9739852bec8491908d215fa8ccacce24efb80a5d271708aa3df624449c55e223c8abc5eb0b05291a0e68f8c99d2e08d49a45f678b3d72ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x8000120400000000000000000000000, 0x822aa25ba40240000000000000000000) :=
  checkBlock 9 10 15 0x4dab481be4f51da3b4898ed399fc1da6a9ccfe751de6a9da9150873091899def907f0fe9184b541f2b90f61f5f3133f83f943134dbb55a28476ab41da9120b095087c89b6a9bc1fd72ed56c0e5e8712910f1512f2648d8f87f8aae55a15a8d15a7f15b090949430508543c555a10b054541fe0b3b5cbbdf20d67da4410d42cbd5a0faad8984892f21cfa1327d828caad5c9fdda1df290aa9d41fc927d94c1ca705f1b5321dc2f9fc8d08fd160e3be2a7d9493f030cecfa9184ab5aa931155c8812161e14240d367b10a9308d45526b956845522ad042ab60b330934888556ae41fc9b2555a47c4a90b0f12aad84b75f240c2bab447c348693ac34e62148721a399fc7da3e26e1a7581810d2297d0aad49a441ec2ce52f9142751669314221c439fd6747488429423c9fc498fef90ea90a6c1ec99a52f93f82fa15269156c4c26444d661b533152552221c3f95c3e50e9520a9912a3e62a9156ae5da25425303838e61d526a122a23f0140e529b23e81880a465203e6067f439e43d81e4f61550f1f3f86d49a455b0920640636f56aadc9989176881bd4455dab91091d30f1de91998f5414752341d5aa46dde9139a6d6e1d476894bbdaa1ab293b60691082c0c1fc674392293959359c85bbe5ba74c2542cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x80011a0180000000000000000000000, 0x822aa25be00000000000000000000000) :=
  checkBlock 8 6 15 0xed1fa1db137aa3420e2244c41c5dea44ddaa508d7689b244768ed3aa34496223f52576a5d5a0da83073419134bbb54b19095a6c2154a97041a36530d569117e8b111a11a734ba16a57ac3c578fa21658c9425d36f542825e560837a9648090610b2b7ac35169b1013988dc04974988f20e931fa9793aa51a0593ea0c257013d5063589b40a343b5060d62ca151a8b10146839a3516a91013e84d2144ae027d2ba5e1cc1acb28546a5d4b05010b014590f24e8dc05528d8290d122af76bc45483ec1439a2d4ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x80011a0160000000000000000000000, 0x822aa25be80000000000000000000000) :=
  checkBlock 7 7 12 0x25f0d3ac4410a5d95833a028521a7593c1526a9085c3c859450d3aa748ba0a40433c151e19c4160233a3c80a4c44415e03053392d22f0595a0cc64a48092797c449489d44c4189d49c9c899278b98e23250d3058c87aa142068f41cad0f85844a27010da87888a4e032508b3e845cde560ea1a4ce9393c1552a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x80011a0140000000000000000000000, 0x822aa25bea0000000000000000000000) :=
  checkBlock 9 7 15 0x8b41a1a750e240c2ca0cba8d24e41602a907d8290520a8596c8487d2349b95e0a63085bd43ec14b70395893c14459f743111369eb0380836c6440cc618cce22c818c95c8188524b032dc2c2528542c94c0dea242674049597e0a40a3506a5097a1a7588841ca51a43446a1b05042c351a16419d1a8f03a9fe6f2782cac1d62210a5d10a8d0ea2151b2782c05522743ec143bc4a4b28d0b2779bdea0b22151ea911633a360b2b0d22129d8c9172421ea5942c151a83152968fa20a8546c054a06f54cac778869d55224a95152753f87f0ca3aaa41d4fe54c34d31156a4c202937a901202405def55292d2944cd138787f95889cad1b0d0fe44d1a29506f594854ab4299270d2263f83e95e5a4061a81113369022741b5072744e4a7790154a96221273e9a43ed04434a925849502530ce9310252a0e4f2b1530f0a541840c347d235270182a5c8284f5683e81a50b82984ba83408ad1070510643c8690d34a0ce2814b892ab42890e42d06869d53aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x80011a0120000000000000000000000, 0x822aa25bec0000000000000000000000) :=
  checkBlock 7 9 13 0x4144ebb4295eb0f0fd1269d76a444987507f87ac53a791261318cbb48885f7691109eed7da4c429191ce2e8593945cfb889117e807f2ec94e70b3edeab14e8fb0693e87d85c1476a2c17ca09cc8bbee164c5da9d52a0c275daf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x80011a0108000000000000000000000, 0x822aa25bee0000000000000000000000) :=
  checkBlock 8 8 12 0x45d0f0fb4ec342a483088c9d0b419f52b05035a54d224f191113c9069b8289113a951064a841a55167f7d841c9c2564b0508349c9b4ec3409b9398e5f1978bb42543f55a4abec14d5a978883e90b41a560a1bc465e29d232254d2832444a9063b8fd7dab5da8706f25c4b8837d8fb2ea45da43c245f6f50fa21673879271f485bf43ec8c984d249e165d41c147d8974887ec1445e4a0d7278c9f66941bb52a8107e8879ce0a6f1f618cfa43cfb7a87dc5c9993b22d177dc443ee23057ea0d2a1cc27299c461a3d488a161762e7387a0c272830bafd88bed3ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x80011a0100020000000000000000000, 0x822aa25bee8000000000000000000000) :=
  checkBlock 8 8 13 0x42c8d0834abf4788215069d528a523652f507520493868837e90f0ea4b8fd41d0d2a434f120287a5c879274ae021072b0b231a3d26854690115211e814bcb40b2479a41650687bd4478959a6430142a354b05040c962643447a444c666255fa0ff2b86a0e322943c88c9e41bd1e73459d42351611b0d9588d38a0e0a11611741929d44acea0793aa0b2b46c35e2ed06d529292664361625420cd2a54bc44348950d2a54b852a5d1aed8c852ca420d4b1187ab45690b2229d3f485c35063d48990b39a34868fd8883aab48894a9d85a0e1e1fa3aa0c2354a234ea2548d41a2e0ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x80011a0100000000000000000000000, 0x822aa25bee8020000000000000000000) :=
  checkBlock 9 9 15 0x20a730ea8d22e0e6fb889ea1842598c3ec443f4de851117ea2e0a830ed3a911255621da754688522275088a5562fd02eca51a22e8358bd44650612b114650e22ef546bb5f60234eb0d2cbb5e29d26645c45d070b0838c88ca0d3aed7d81a4fa63031a0cfb0b1010593185941cae4e404319072b05941c2cbe8d22e0aa501fde3050fd8ba0a6714a24e7382c051aa907ebee224c47f0718c84f4187f2324f9cbec263254660e25e7586bc5da08307f89a45eb29232418388fefb489393c4b2ed46846a744188d02ca36729d76bec17c46c7ac9d29484ce5946842a351705528fd2020ea9512b34a94de4642c91e1d46f2fcac83c051a05f78833a425942834a16024641fcb2853aa364f05548ed1a49489176a34274a9888a97e88c9d494873388833a9a44aa343bc8da2877ca632910fe8c83fcbe5241a75dafb56a4c778fd4187787133cac3f48a834981eb2933a4c2cbb51a1f64452741bb425a95ce62640487a162e0e70120243a160a465da8d20276bbd4a1fa49e0a8d073808809f64ea55484abf52524a9323449e86a504694b31436662962644c77c4497c648c8d244d1946a5443911465dea57dbb55a97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x84001a0108000000000000000000000, 0x822ab25be00000000000000000000000) :=
  checkBlock 8 7 13 0x950da1fcf24c87f4ebec3e4873f8b71bd324e90325f1909b0f27f4e92f4cc3672f10454d2fd22a43adcfa3c4d54d88c8d22dcf93fc548ca2a7cbc4455191b4de465f26abf52a45486893331318cbec24f0d063a1c54fef11274ce327ea1d3a830b73e52a1f2950b741a067ab5421c817cc652e25c45d06b70fe44c871d56f411175b875256332f7d8494955b9331522a1f6b741967071069789908b4aade370301be37315b8989d4b38cbe5e29122a12afd34820536fd276661fa951fa3f4f248adc48a652e25c20cea9512a4d9e41ccf24d843ccd2efd8289110e254ea9d0ea4c9220b2574e9fc4890efd1324a91320c349e43c843cc4d2957e8465072f48addf6ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x84001a0100000000000000000000000, 0x822ab25be08000000000000000000000) :=
  checkBlock 9 8 16 0x1030b7419052451a9b0992268d3f915778ef24c77a948989c9b5133f4b28d3386d0ca991327f26cfd418ad04acc66667048a2c265232b8aa3cb30499e66212736a951e9707f9795a454fd2228a9fa4598889d0c52cc51a2b44a95a24c7941cc52e17c338e622a7529662452268d59d2c1fcada192b07f3aa543c87f498eaad988a50fe1fe571586836a0ca54b90d2447546a6e321cc7502dce6068d0738b8731327f8887f8a9158c88d7ea0c46666464469fc446327ecc5062441ccfd4a99c839ea3bcea5912f98a0c22cbe3d4b28d9c81fe232f0ce3fa0d5a931de4994a468871263ccc449bf506232ef10377cbc22a4c77a655a9704bcbf4b1153a85752cc5067e8831fa8ba329110648875499fc7e9651ab37d850523150ea1d49da4e2a2767509995c54ae7f24a106991d61a1cc48891318759da56838a80ff1541a652e2821fd0695a443f88748c1c22a753fc35272709912238a4c4ca4f4b97c6420e0ef0748acc23e4e25c20c939c9fc99a733125727868959fc49cff412ce0e5992a3441926123270832631995cbcea4548aa0c8da6216c958774594322c8acacfe83979391318dd051a7586a6de29d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x80001a0100000000000000000000000, 0x826ab25be00000000000000000000000) :=
  checkBlock 9 7 17 0x4ce0a1631142c973c44d8b188bf4529e2f54e812ead7dc4444602223014ba940937dab4d2fd0fa3c51a11649adc24cde750d21f52ea512e2dd160753f92f2749a36562dc216429309342c9c4b89346a960208d5ba5c454f29b069398fd0fe7d9a4de22a694b890964fb1fa1d66e4bc9d1a9356c1424d5a16e917e8499fc9ca22fd7d91512626c37a4cba22c9325c3789733c851b2b0fb4b93612b3796488bed2625c4ba4e4ead82b555229412f7a87542c8d15e0b2b087828889271d60a6722e87015298c5488711180bed4b0308288ba1442c148bb55f248a04a599881116a510210e8b5295b111025295b0581a5c789f61168711aa9829116a87d0633fa3c214692360a08b2fc15526f1f222f0511582bc4fa3e42360a8933a5e5625a408fb050faf91fa8d22a1f6227d86b4ac42c9e0ad511af1045cb622087a192e1dc6b45cbc42a360a454fb445aaa507e916224b47da344bc9e0aa98081ac8142b5411b2d4283ec55aa21c8aa15faf94887f45490952691012028d429012352e11a2352f2d465fa1649b9f5098abe42364211b2122a439dc889f295a1880c548522220e698a9fc8ba4e0697cc565645e66973e87f10a877dc1425b157c88112e7d25afb8892b149a19f641cfb150fa7dc460ad556a4d6aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x80005a00c0000000000000000000000, 0x822aa25bf00000000000000000000000) :=
  checkBlock 8 7 13 0x5091a9112221f2950abc44a02ef15211af181856c05074990d1171109712f3149e1a24493c360329038c351ea95284861e868f1858ad4362215aa13c692690d22067121a693e90d25c4350e712020d28b0d297869f54a3c4714b4879f480ab5232957b9442d420e30f026a2cd24088b205f28324e12204a58ea4a494be55aa10d24488110286a52204897ccad06256711029356c250e116b11164b88b878591a445cec9741ca447aa489897878958d235a144a48795a5d07091064b841a3cb244c834482052e831071722625d072984c054a424215068b03ac347d212ad999172560d6698bc2434be48692b21b178491724a869a5f26d12b43cf934a2d0697097418ad20cf20875690669949211067921e10a6341ca61a20e832530f7884ae264bc3c4bab44c62e45d0f10f98a1487a5e56837ca855edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x80045a0088000000000000000000000, 0x822aa25bf40000000000000000000000) :=
  checkBlock 8 8 16 0x1f46b2767aa2c7aa26630f23f92c415fa751ea3c86b8384ce62f93f62e4ac10af99598c78cec788f94281bc2398e56f92527cbc4c3313d61e8307b4288b9ec3ca2663254214f6978787904298cf31508a9fcc676bc4ea1a43187c98d2a45486c5e7679031a56520ed90c34b217d1718cf21fc95c3df28521e83bc506a120222c973e8ed1424188345ced2cce444e1e43c45a630d4182568334c8603292024b9011170f3e89741c250aa51164249708998d0aa107f98a269587aa42843693620d42698a91320c9b1054550680a5c8992141a54f20da9b079998750f9958d66d41a5e120349cc99c2484c14f69754ab40f2750d2414166730d3ca0d423f52a0838a9a434bf41fa7d8091545c3ec1506794d845a5552b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x80005a0088000000000000000000000, 0x822ae25bf40000000000000000000000) :=
  checkBlock 9 8 14 0x29420e6291098c452ae91d224552e510383899a2628e8781c1c839e446e0ef948840a8a790838a92b89a45d2098a0d4a1fd0b0d21a5904461a872a9224aba43f885244f6a972a8412d8898d134a8456226d244349ea4b4f20f51b65a6148a55064cc83212a911639834a2a6d24506a54b8970fa0fb1107d97cac2562f3b3ca0c44c7b1065d96895d143fc54fa91509151d242840ba4731bd16a525625a4ae764b6626174a543984aa9445895949a445d2b52ba5069715a4b8635492107d30c443d91741cedd2a172c3c42cfa1067d0f63ea5c41a555a25c4a8954b8ad50cc55305122252837a8e9207071eb0b1d2e521641c41bd6069196898881a0d230776887ca4f912285a1ee90c641e0645441c1c7b10742d06819752241ce972cb4729067c9278188324f0383bb54221e81a4487a0695050a465b0709143cc685ba552f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x80005a0080000000000000000000000, 0x822aa25bf48000000000000000000000) :=
  checkBlock 7 7 12 0x41536a10793a48190e499daf15083495a50a5c8b9e291042d42f1488829cd2f274d886a5c9d90a3a517398730e683458e912a2564b14222e533b3487d74a0d2f0f52b94879e212e44c3c4c52ead6e844e1e425f6e90fe454734bb948a90b748630e6938388f20e935091a40d2e40d0b25e12f1488dd0dd37a54749ba8f2061ca8f39a5d4aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x80011a00c0000000000000000000000, 0x822aa65bf00000000000000000000000) :=
  checkBlock 9 7 16 0x7cb744b8ad85c34568dd1137cc34829068f1ba3e65624c819272744c9e814b8ad10595c2c4b9064b60a20e8342c4192ef96ea042165656c35430910d4b90d3e6023747ca5ca14355a2849723d011f2ad84a1c3748990d2b8e520d267d20672a1c08781b96528d21a49d024690140d0f054bbd46e8fa43d1610b9399c3e8f5212dd42a5c1650a6322d063d47aa2c8712e206f53ea0cca4ee360fb0318c44472a8606971033ea2c0fa871ba92a845362e082ac5432b319114961667938234fa495425b22e06222349f4dd12d8b8a6c5cb6374889f4af2721d2e83408e50a98086d7285b2b8459d5626305b7a8f549e0a09795c14ea3d6022351112f2711a85bd5cb030f5829030fb052b85b4682596e1649c8b0dd3aa5c0db032dc2c8d409050dd84a0a570b70b508858651f6565b20a81a2d628347a9444c6e9a4fa4443e5ba690ea7cab61a415e20f70f44c868f918656434a9cacb63da0d023948b25c890f53e81f50f270da394d29740a0d4a0f6f90f640a5c45c4bcae4a751e21ed174bc3c18d02e50da1d5e22126d20a7d21642e5249e0a58c343c60a5d2167c8f12e90936c95028310d7cab542af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x80041a00c0000000000000000000000, 0x822ab65bf00000000000000000000000) :=
  checkBlock 8 7 15 0x4b8ad438974042d87b44c934bc248086b24d015690107d34a0c0d32b41a843590610a6949ab612871061f48384a26f594a043386b4b88114286a5c24d0301085252a124d02ad438851138691340a5c25281508495029741894a4d5a8784831c6cf110620d2a3c5121f48515b130fa78a0cd29721e869e2a157be4254fe0eaa14388922621c42cce459a507297a894a2c831f220e1aa157ac47a844ce301a288f8c87291e6304298d5e4ba0e5e22c49d123951e630ce1951612b7a964459ad0a4ec869ca80c9c40cac40a2d2e832b884a4e5798c89a5c87a1221aa10ca8b9384595d0a4ac6520487a1a84a2d2e8334838c048f08923cc68b23241d0d93a0d6218c406269711e5790d21272a3c4099c86abe4e2128f428810e28491404935c34ca409a52e838b88f2562128143871424e54790d3392b4348f42a0e16a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x80001a00c0000000000000000000000, 0x822af65bf00000000000000000000000) :=
  checkBlock 9 9 16 0x10324c88a5c1053aab5424043e656834ba1c3e50624cf956a445483aa0d2e4384bbe5228f0da50922f108907d3a9068f828631170308b8192e830c622e0625a5897c58c546d2169122c35a5d068f84a9412717203114b94a20a5884b50597a0d0352c244ba251e78bd43f42c90e4987d19d06ad40849906ad106f14690d1228d0484e30d9490d25494a0622697a91108b2068388c3488a0424e8b0ae8f3189712e21d167d1278688595dea43448c9c25caef52ca3e06202405232710b7a8812442ca3c40a1cb624517030570728138a5d072920622c21e068f2e8408d30d8888b11b2da3c25d4225d1f03048a3cba06746a1a5938a228393c644588d1f44bc9d1ea952886888c354a690715288283dc465a6d2221ee0aada2840c1456a22a112e1064988a961a78c641ecd21a4fa0f67d276444fa3da0d022065903dc0c175070b7a9f48188598485a4b0340506ad48841ab44c4bb0503ec0c7f319170c2ad1f4959ea3587d2b4df0b41a052a21c45888a2e067d08b81825e1a7d0aa48c2d028352ca55ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x80011a00a0000000000000000000000, 0x822aa65bf40000000000000000000000) :=
  checkBlock 7 6 13 0x26448ab42455a1da730e642c85a3dca76a454a4344c90b529ce1e07aa570b0a2b14787345a960a8310710d41c2deaf121e768f910ab1848f11da7f438e510e504f949bb5222049152a84215424c87ca149921aa14388690a2b50ea184839a1e3b52989839a0e1645a65ea2031742c42c8e40502870e59986941a3c43c41cae12768b182a2c4150147aa54add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x80011a0090000000000000000000000, 0x822aa65bf60000000000000000000000) :=
  checkBlock 7 7 12 0x21b1343ab45290d56c645084dbf63626c41bd41068584936ad86c3c46839a3441abdea23c36a0c1f5062068323dea8b2a450824a36a864e811167341abd4b0510d4390f15af94c847c2dea087bd5069b1ea82a951611ea55484151607d415167341a941d61a21a753ea648d87521c8386a848290520cfa0fb0d3aa6d5edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x80011a0084000000000000000000000, 0x822aa65bf70000000000000000000000) :=
  checkBlock 8 7 15 0x2947ea344cc45292121f472a6d1a1f4394faaf4cc34728a910e4d8439552957a640fa9784be61aa114a0a5348439d4f6978882bc28626913291310eaf08d39a454aed0af14b034b93146b965212224526ed0e624e39bb526529368d8d89988395cc40eaed508753b52eaf4261b1910610639a96121338ccc5ca1cc7cc4e362bc8987f15ea94cca44ac399ed0a5784b84d9a50b338489b2bc4b9368589be61b0f132264852354a243177681962687084a269b34850a6dda0e69b528ed424a52ca14034be4cb1343850bb48d4d919087235db1304f42c254a9714221d4a4cabca99484989395a6c39abe36dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x80011a0081000000000000000000000, 0x822aa65bf74000000000000000000000) :=
  checkBlock 6 6 8 0x8d3742844a6329772a44829296e9054b873232970e64bc148292780b751ea50a10fa9786872a5d4a22c869f444a944bc15baaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x80011a0080400000000000000000000, 0x822aa65bf75000000000000000000000) :=
  checkBlock 9 8 15 0x4a5ca9b10147895a6c206e595a3d420b27320295a3d0643c4188347cae1220c4d83391e8d20695bb507297ac14318e619c63252859011662e734184198c3b6260ed8995cc71b023d0cc67321e4cc13cc640494b94e7432386350a0536266731ea8092717cd6832048b9018d98d1edd0d220e737693b87898c3cf53b51a10325681a0e52f5829190f541c1c20e5643c99a568334c2446c141d48383bb5ba8b08f3a4ed43d061da8f50a44468dd4c8ed0998bb746e8dd4ca2d06234769a536234878ed226dd50a144adea819f46e8d649cfa3b44250add348dd21516831133e8991da6e9a5066521e2268199c8b2b91a2447a9033395c6e9a43d4ae4c90f3b487b74d28b418ef0d287a2d36739488b2227aa0a73119376a61f6221cc2c9d24d2227d0fa415ba412b88cb944ee2edd34a0c6e897c16064248295d06a1109828419ca20d137acee529b4084bdcb1142488927819db190fa3692b40cae4ad037a893c0e5e2068546c1422c2660235c5ce642484a2c35c5d06dd47a5c11772a1e829cd2e12e45964e546c878594b880c5ced4c9cdba06f1da45e031b39b75122450b0976e9a41dadd83a1617c3a4ed0d6dd34a5e2e1bc464ed1dadd909a5167321e43c1b632692330b72a0a8141872a0440a26970e585a0d42af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x80011a0080000000000000000000000, 0x822aa65bf75400000000000000000000) :=
  checkBlock 8 8 13 0x89a44868918989146bd4435ea22e7357b941ccf572c3c839294361640c4b48541896a0c6d48c2d1a0ea8b21aaf20e9176bc43e4256f980a14753e843c348090b7293c4990b41cac958ea3e61e8b4d913226ed252879271cdcb0b22e409e2102e594a1487a2c47a1e4a626977a9293e4448fb0107d86878c941f6730d769d49480e73b3eca61ae557b7421c1d42ba0e0a2267521a78a0d2e9b2321148723293899034789288342c1de2911221226307b82c3431906f13aabdda08f92bb47688d92186a160a9b2321f60a49c49e0aed86abdca0453b50a671d421e21b2b41a15f210b41ca60b0903b61a7589a1c44c633a9057284c8632bc3431bc5061da20a6d40a0ce521a25642c35da754ba6c18c414ea9b8d884be4ed26441506729f4769d61a1070d78abdbaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x80041a0088000000000000000000000, 0x822ab65bf40000000000000000000000) :=
  checkBlock 9 7 16 0x20c44df21a5068503ecccaee507f3f4829f30f31c6c7c915049e86691fe2a83a0ddaf10f5768f94041cddb153c886a6c1962e2030d4dc4c769178788b226f921f17809cd0a08b21602879cde203f9f61b3324e2149e215167307d8684049dc36827d39c5dca991138790f26c1d52a1d536638d831a147c8993e8f92650b0f1da751da8320ae58683b686630d23a83fa1aed31a0de2a107d4590510f448b329398ed08b878ea1d490bb49392734ca434c25070d0634595c0d71722d0680869879cd0a0fa8b1068286920b41949cc438693e88510a399a5061f4972021ccd2838b9192860b0d72a947d872a2d2a1153952e5310d729ccfa0d67d086b94fa738b83e912730fa448734b8e50fa4a95c4a9a5172952850ccc4ab9442666045cccae957297472a5ea546c0e2e54588b52c360aa9034a6dda1a54a3b5320a94c9fc1ec4d9a4a589a14768a90bb2f0d21a62aed4a94a4c9942153621d4a21ca94c9ce521faf926c4b8858b9ce36ad07d80841602419f5365291320c2767322b138789907352a2602a9949070fa43d2a8b06d458f29b0ea0fa634dc4c80880a95162247ca027d4c83f6027d4d9ce360d220cfa4c915509b41ccfa1d48090645cea734d90f20c75509e43e8650e67d4caa61ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x80401a0088000000000000000000000, 0x822af65bf40000000000000000000000) :=
  checkBlock 8 7 15 0x409cc40d0b94a5495a161c50b8ca9486aa403da166121692c0e5319408349cc2164721719949198283697e2e814d905122879a415a918c88790543cc2465232985a052a4b5050de0df1934a2c85a0621e69459cc868918b8c6859291ce1e82a054a83086a335315252a2d0f054c150fa1c5ce621e810e245d0f3484461e6940a943b4f643cd221e6939ab5062b48ca641cd32810fa20a7d0e6835290549d5b0d0991071940a46069721614a6d16c3ac443687b56c168a2049742c3a425dd26941893a0e16a513128a264db392a4eb110ea22f3393bb4296221da651b55a54c161aa11034c88b8284664a4ca85da122a920a265daa142887881a0e1640d33294148c89728648a0e4e82a0e1332f81bb52af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x80001a0088000000000000000000000, 0x822ef65bf40000000000000000000000) :=
  checkBlock 8 8 15 0xa13f48c9fb0507f4a81fe1b0350bc45290d7d92f255e3391ea3483c92734d0d053ec93c0c1e62a4c44c60739909fde203dc0d0a0f93fc552af15088ca721a62b0d1213d67239a154a831194b83f98d420bb2f11625506697d85b03e48a9512b1931936a106f45bee3614303018d07070f992c0d4285034c66862860e03c98e6208531a864f1525b0741834c841bd171b031a0d432781a55e29112e41848a5c764362e2331523242a844393640d2e4a9e60a2540a52ca8626850f644ca10d295428834899481c6c8a9214b829a5d320f24e49297252a142c35f6ad115488911f6b17a876a0c106fb34a444a65a12e83106b17ea04f14a850a44408a1c9c76c5495c261a3b48148a0c949ea09741c5e1b0f097107157690940bed4ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x80001a0081000000000000000000000, 0x822ab65bf48000000000000000000000) :=
  checkBlock 7 7 12 0x468994ba16166255630f11a4b84bcacfe25cb387c341fe6b0194b7424c97568ad2567d6ec2456894a5a9907f5987f78a3449a845691a11e998b88d0734cab5269772a441ce0a7488790d49e0a8d7289398c909cc398d632887b952746acc93a66224e63ecb10d639a3567056e880c147dba41d27346b942b808d39c16633372b751e42480c1423d0943e1ae90fa48b941f62620246e0a7d1ca8f39b752ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x80401a0080001000000000000000000, 0x822ab65bf49000000000000000000000) :=
  checkBlock 8 9 14 0x39a344b95a1cd1b291061a5e2465faed1175690145c08a933286d47c55323b5421428d043acc32a5d5a1066510359ab51b2902b5269713641d26a18d897099a1a0cfd47bb6321661670146a644c8a11669983c2c12f41d0e328188ca860eed78c9c4182ca0c8f4c828659a0e06ad1071710739bb41d2834088325d1e2cd034b4ad0e94195a970b356a365212f1b12e41a3ddb278c88108bab52e08d74ca5067387a942662a3a481a662e2361e22a468979b446ca48a93d236532d85a65e2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x80401a0080000000000000000000000, 0x822ab65bf49001000000000000000000) :=
  checkBlock 9 8 14 0x6f11a2347d34a0c1bcc71b08376a0af11da4351a2d92121b3341896c542ce56dd445ea991032489b166731d299850e1ae988890a65db270b33989b4ee530f10a9789b08198d1997c9caf05419273a4999670f21aed0b220c814290d8cc151a13647c6c999670f121348b321e730b334a16621a64f0d106598592cd1b056ea940f269234e60f67ea0476a0a4161ef11050eb1122e82c3502415e2a10f60e70f3b4d2ad4183c4d243d02830234ff438683fc3606234499f62e20c21b438b9ce1e7887f11e0b68324cfa2346d39c5dba997a88b2648ca0a6d08f414db170998bc3c08bc34d699369176e8485331787cec8a90d768349b423dba9911e1b51a6b8b86d0da8f4588d1b5df1b0dd41642214e91c61e0dd90c9c9588545a1f4386905484369ba1b4dd34c5c8bc3c4c88b9c5ba0d31787cece60dd86d4c444999dc3c444d26d40893c3434b740598c9ae4e6d127388eb2b47a0c8c897c36221cd5a265ea102831a48c9322334121c9e8a20b0d464f536c0d4a97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x80001a0080000000000000000000000, 0x822eb65bf49000000000000000000000) :=
  checkBlock 5 8 10 0x82ccc3b4ea1f2dd3b4d23e48e74a0c47a061bb157aa647c89340d2220c10af941b7536a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x80011a0068000000000000000000000, 0x822aa25bf80000000000000000000000) :=
  checkBlock 7 7 12 0x13110b1e64e13c4364f0b24e79419d41ee222227512b85a0e4e10b7aca5e2810634e91622e022163891d0620c21681102474195b2721680bc50ea31ca7887f1070b7c8e515af94385d10ef93a8f90ea12b92c2d072721e4345d1f32541bc502a113a439020a128d02425174453a830e5948a340a1e4e13a83252509028722e320f541a74439842049d95883a229d72c9e16a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x80011a0058000000000000000000000, 0x822aa25bfa0000000000000000000000) :=
  checkBlock 7 8 12 0x8186c9c50a2c4594221b1110d3fcad3a7509acad0b5083ea94953288b24ea3085bd4ba3ea541098ca172b278928fb0524b0d93a85023d48c93b38a224c4f5858869c51945c409257ac2e564f0813890d20e7149616434a198e2218c2fc5c92a1a18e2f11a38375198698c17535509ea495352061b0b95c9d3a830834a8f54e8204fe1ea8141a54c30f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x80011a0048000000000000000000000, 0x822aa25bfb0000000000000000000000) :=
  checkBlock 9 9 17 0x4b43ebc41f6520bb291f4d2e5125349f2ad1f21fd1331837c2c85c44216f52e90f3e98dca10b7a92d3ecaa5d0f11be167d41a04434ea0da834087b1ca43d1305921cd23da0e1b2908308332ab4d24043aab43a9ad35464f607b40a0c4a5193dc4dcb1110d3a8a626af10d23da05070538a5c3ed062b50e25c868fae524e13d5a793a821e16e51ec1dcea1ecf18787b0fa4393c0fa9543c9dca631191f62e9c4f63d44b61224b092c9113e91186c9c7abc6168340a740834e98c06320e4e9d92c2c8689712f138787d3c50941ca50208186c942165d7887b24f0b40a0c1f441c9d02e5828418f13ac34ad0839295b0b7ca8480880c164e405e223301037cae168304396e0221a7121a4ae0a6910d2130595c2d07270f9869ea20a710f520f271be570b4187d80bc502a3084a7506226a127880a8c34a0c3950e28488a7506639388b10f1310e6309734a0c728e520e0aa18c87acac948834eb940fa8143984226634391125a1f54681262444fa9d41c9e16a50425072706941c644b844a7507175283aa84950ae434a3789fdf2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x80011a0060400000000000000000000, 0x822aa25bf88000000000000000000000) :=
  checkBlock 8 7 16 0x23c47a744190e275124f20a850dd808e5948206032f25f2d828e5072840503059596cae8f2023686d34a4c22f05444ce23c37602670693385747c16568320a1ba8180a8cc72709d3a8309d51e2225f4190e24c878484e872a74ee93146878984ea4c1465747a044086d2051e45c2ba053a8314687938495bb292022ec14aa0c28f09e8321c4e90f090dd13a77498e543c4c478416568f408813950e1ba6724a11e6d82cad072731c642252788896833c9d3b251f64ce4add848857a893821547099ba3c3384ea8c51a3c961468f11ef52129bc9482c1e4e8395a1e11f2b10f0744c21c34a0e52f572c2c888445ca8b2165206751a24428ee2246e994ce932222fa2e36222e507d51c9d1ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x80011a0040600000000000000000000, 0x822aa25bfa8000000000000000000000) :=
  checkBlock 8 7 12 0x5f11a1037aa34de8f12d06f47c2c1be17297a88d97d07829f42350244896a1694bd44692e83c14fa671ea848f58186740c81c944691e858584e881779962210377881bbccb1106740c168e42c23c9796894c2dbb0922e5050911e852530385bd411a671f502234859f4468fab111a37a051f0595a0c3e86e95c8d40846bd5190549f65b1108d4b87d23492a0506235eb0547c041a632466264c485ca5ea23c89a76814b8459f488a3d52e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x80011a0040400000000000000000000, 0x822aa25bfa8200000000000000000000) :=
  checkBlock 9 9 16 0x2326111a8511a234c2e50e554a2c25705808811b5ca338e543842bd47aac48749e8663085ca5ea3d51b8291b22cea0b6573d4a0c95118087a97c889ea6f15246cde8b0dd31905446323d6164145d4696dcb0311a23420b4d4947a274a6a3632679387ac047ac1445dea42c8d82cad0a2344964f0b4144e8fa2fa4f2981846a162350b33c9c4648d22292c2cb645c0d024144b5052e8e56e95c968e56ec2d420ca24f0b2061eb0b11a3ec164f2b3196c2360a1f4c61f48d375024299c77a2d6283256115ca1f41b506226032d1258c90154b74ca2144050aa90c21f6ef4288554cbc548c20b30542a34779523950508342bd51a67478831f43ba341f48393c5d3a9308f4190e20a4164a1a6228393840c4492a862623c47b944051e854682060272a0c930654087d23e0220c41a748f72c45de072c44fb29088b952781a3d5297 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0xc0011a0040000000000000000000000, 0x822aa25bf88400000000000000000000) :=
  checkBlock 8 7 13 0x434dd21b431664343c4de7d51c2c5192e25e1a12e519c486d1e4e27440ce240c174faf195a8e168324e3747d21c34a1a7f4b90b0fa434fe9751b94102e58b880906a34283ea5c788be47881c1cf13ea8c4290b7899c41cb24390b40c814ad468312a4785928cba1023e8873da5ca338b96528d049cfa43a0441a1e3e90e7f0933e90e8d4b8970868faf134c9c4196622e1a49c378831bd1f0b3ea0424cbe8d11a234818b8810be8d95c05470521619d0b21d060fa85c9d0321221e0624e5f8ba16834e846903479bc12981a3cfa8120a1027d20a37a3cc2671160e3278590308f0ce819c4fa8195a0d46b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x80011a0040000000000000000000000, 0x862aa25bf88400000000000000000000) :=
  checkBlock 8 8 13 0xe5042be48d56cdc1fe229d056a36520755691b0d7c8812527b1f27f21a3aaa6229720211aad11a58cb61a2c485a02f96e88d2171172a8c33840a74194fe9388849c35f2b3042e2281146b1938222817cbbd2e28c58824d5a694bbe406740a8d63278681a50296840a8e172b8290b12e28e16f96ec240f70d4b8974e87b24c4991a977c90d3e60224b110b32864af925210a7f7c89788a5a4a41c52f117dc3488a755a06942e1a46ca44992e2b632232973d8a385c45ca24c9d0e21c56216325858a32169d88c9c4e87d51c0c6e834bbe227ca5d01097059cdd03518694b9949d88851927251f451acc3be4aa11ba50ca44994244d2f0d7cab61287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x80045a0040000000000000000000000, 0x822ab25bf80000000000000000000000) :=
  checkBlock 9 9 14 0x9d1298690b7c8f98787f10a6f1125b80a8c4988910340c9c8bbf52e3f50b2029351c243f8752b5f22166f09abe4fb010fe988f950ab54624c3f52641a5c85889204fd41886c9d2980a8c3892613a81a0546ad84a1c42d125490181821c7f85c0c40c7f85aa6120ee4547d9fd5aa91353f91356be5264051710e24e7f408568fb32aa5261fa818b88bbf5f3094ba444ba1621e0a342c2d072f1274b9a6521170f54847a2e9120640c27606834881be568508395c0d470b1120d6a38789323c49a2522a9848408a3448892122ba3cc72724e41927819094b9c602a524e0fa632848aa129d3f92713a4252efd8b820d2efd7c90f20cad031a0cfa9d0fea10979488aa841e62a91202979a90927484a5dfb171062031348903284fe10d1f666977ebe4f624451a2a868ba7921a4c4a32ec2451871418419c4a156ca4899133f9faf943845a1e0694b9c507290852c89738c048092938c254a0fa8b22a438fd41a8c1e66a87883a0d0f3f881a0c879061a4ff2986a84164fe21e4e07f3e9643e9e66a7ea7562af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x180041a0040000000000000000000000, 0x822ab65bf80000000000000000000000) :=
  checkBlock 8 7 13 0x50a4c0ee9307b98c3dfa970853f9358090f40c9740962a310249833a043fc352e252811465092f0d081508854652e7595844a5c4d61a94a32a380929146b31260ca7f40d468156a1c25cb38c87e8ee970754ba4e36206404feb30fa4aa5d029108108142c3656252651315689748a062620481892975220f194a1d66a114d7884ade28310281ab50ea3858245661d502ad0a38790f26e91998ad89a5dfb090216670f3f8ad8c831cd4fd0777ea5c571125092ab18d8b12841a47d2320fb47349d5fa97868a107598a370f146245259a9fc11b81cc48190eb348c65e2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x80041a0050000000000000000000000, 0x922ab65bf80000000000000000000000) :=
  checkBlock 8 8 12 0x117a3a7442d0d28681c65060e28302dc9c7d95cc619d071780a94409124050e08180c9c3e907157a847c6438820ce28780c9c47912a95290d22a8713a4a502276568782526113a94cad028343bd43386f081a050687958f587a9616a30e24488aa848ca951613a4ac644e83ea2d471587838a94388715292a650fa4390d1649610d2498c43cc67152a750611671112a5808a52544aa1a0f243632630f631cd4868869c632a54ea0e2eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x80041a0040400000000000000000000, 0x922ab65bf90000000000000000000000) :=
  checkBlock 9 9 16 0x15c328af25cd2728ba2bc579a422d1386b942e88f4bd0b0131c9c44d0920e25c8123c8a4d439637272bc068a09d23d2e8321213c24abe1a25c43acdca28c5788f4b88151cee03279781ae26097cee1b2741a5cd271106494c21668b12725c9283349254088328650dca80c9c4b86b1ca57acd0f1338c6412e7d86834a2c930e29784844cd30d09334c24ce2cc2249797a8e1e1266511649c1c08935a148491225d1e715188b5995e02059c9caf0108f3889322cd30d72aa48688f4484bc04395ea499492925e6a1c495a845f0ae434d267202868454eabc2b909599064249110701252e52da3c425250e5406524bc48857809ae127141a5e4e2444091340cee4c42490d8492c9589d29b0d3aa4b2701dce30d34abd069721a27506930e21d6021d4810819ae827172a3c1ac9d488690ae9d4183a9852619c3ac051eb38c844a4c1c4fa49a5c25e6625c4bb94ae8f54c5c7a8858b903849031032069d84a0d2243407141c9e52f5729410e285213030853788921a0ce3895d3a59212436068141cac2043390aa9849ea2566f9dc3c23d52e551833a3c34842ca5ea206812068f24a81a761283051cdd0e19c389464b2132710d339092068151a1d072b43c10f29868878984e8d3297ab95670b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x80041a0040000000000000000000000, 0x922ab65bf90400000000000000000000) :=
  checkBlock 7 8 13 0x3f9e2b38588ca44569670b8984b9473340428e02274535e2a385c24278518694bc35ca80901838ad1134bc43676a3808a356c9c28de214227b2b51bc50621415d0aa356c2e128712e1ca978990716628d0a404e54bc4cfe42444d0e44d4701226e59389d24e2cc37cac38b95e225696a4e2cc5985da8cade28311e3eb950ea385bd65281 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x80405a0048000000000000000000000, 0x822af25bf80000000000000000000000) :=
  checkBlock 7 7 12 0x21e242a149e1a206a1063a5c9c4bbf62224f0d828f11e21bd0ea10fd2b6429185850c8442c7f37a1c48911509d692692064190111141ced5a1c52d10b819f48992e0fb1340d0f80ab5222267d4e83ea7485a440fea33e8ad489a50e24445c9c439230b1224350e40480a1a1a52f3b419c54b29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x80401a0048000000000000000000000, 0x822af65bf80000000000000000000000) :=
  checkBlock 9 8 17 0x568974e89d8590b1fa4ea0ca3448319643d8164baf5859f4206206694191c496067f8cab421e471230b2e90f3e81bdeb0b15a25a6f85c4c43891216ad92c0cd612256c640fa5d7885d12d2e9ac08e6b249f5eb0b41a548c9130b2833d480a6a7d38a5c3d8978181edea711f41250e953181f4e27b1e250c9296522434fa20741207257ac2d069d11625b0b0de1bd5b192489d07d276570f13a086833e9517ac2de2a394a042330d5087aacc7f4e81952b292629d21a42c568fa9594840e172914650c34de694387d43406930c661aa121a0f698a0c929d3a86103ec2cc21c52e42c1f50e42d06494e89721a859a4ca15a18c713ea74f7292527e8349855a1ec3dc4c41c0d2e1d54242ca28a1989ed3a51c64858972166f8187b1ac27616a1419468940c441f5e242c891fa418870d685a0c93194081ec6940a0c86834c364e434818cc0d2e49d03216ad15a1ee223ac6434bc45687d44888c3441ab632815090d12986a161b4ad8ca0481a1622442cfb2940bc5470508c9c50e0bb191f5161eb0b1c51222c3ac440d3113e88321ce32910e03aa2e872f42d4188c661a21642e330d1420a29d61b11216869c6326d1030c7110834b9c652449f5024442050727081418ef0b12e20493a0683859c4106b338a24888819dc872b8b385c653aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x80401a0060400000000000000000000, 0x822af25bf88000000000000000000000) :=
  checkBlock 7 8 14 0x834e8a91068d819750d046c660623d0d54c1410e611a63206949c354154c442b831a1c711a4868b301948206912ea0c11e9d2c9c4106692e88708d2ca3ce30513a0c30d2749f118c84851f0513b072521f48d47c0512067869d482a0e868504fb1b2ba6e8b02ba2cfa8f54c9c88854c4449a07298688d28c44632934ec4c23c88a0d139491346889033a068335ca616f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x80401a0040400000000000000000000, 0x822af25bfa8000000000000000000000) :=
  checkBlock 9 8 15 0x8d444468ef13a2590f19319847784e922469744ec4633030fa23457319290fa469bc224de8b81aa448838c6e32405124349588d82d2cce05795c14d54585489d8c91b4b11197a6e8ba19192172b2460624424486c5d052c891415160ba8b97a231941c9c4890d13a86c0ce249c0e25b40a5b0385893c340d68393c2c23491939278689125a8185c0cb222c85c0d12f50618691e0ea831dd3a1069122413b292e8a188c6420e1a6922643444c44448fb2993b54c6232117194e974449010c30d94b551a11e4453a23c4ea0e4f1911e6aa0a89778d52226aa24339128f54a4c889064450243477c45aa20c8990335901434f507d275ea86c9d06710d63491381886a4daa8d9484349d21a4ecbcb28309d94c4c3888b40893c34d3118c83e87d389274783e8d72745c0c6aa4d529702350b7aa0c4588d3bc77bd5065f08c97d064a5ea8f2c88d1130be694688185ca420492092814788d89c64de3bc2c90e204fa21c43cacd546ca438c652e0e30108b25cfb0d1aa44897234fb310973e86744c4d52a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x80401a0040000000000000000000000, 0x822af25bf88400000000000000000000) :=
  checkBlock 8 8 16 0xad15b0194a043f92e10b59aa5e222e670f13facd3a8d2163c48ba5e062b4fd1de459530749b542b6223553a4a4948fd4087e9a4a93dc452e22285a0425d028d355464a43a93a52d271159931232690de2253a8d13a51b544d5670b09325e529b90d7e83f4ad49a06324dc40c64de21a51ace1643434a5cf6274fd08950cb4a36ac450e25d0b15a4b89707f59a751b2925ad548c4c3c4fe21a789c44e871869fd2e10f0b07186a5c2750e274faf151897126519e44e8873c5470b10d0bab349c24c3f975669121d3a44c1ee268111392a4d2e2265925a6f10e44c8795a5c21e16f151ca51a10b43a741461ee6247a1d3a7901f6523f512654b84a99546690f2518831f5290934bcc2894ba0622f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x88001a0040400000000000000000000, 0x822ef25bf80000000000000000000000) :=
  checkBlock 8 9 16 0x416064ed0b2169112d4165e859628541c2484aa423211a7ac154320a849b6972721293a328731858a754522e42d0e40492c151193c650667080c0c2c6128388903212832064050941c9e0a8b088c048291180a2e063d5050164da8f80c641119dcbc4bdf615cfa8740893c14369ad1e4bc38c453b0941a5c9592f4e88488d33a3e024249d7a84b91e4ea0c448890daa947c06221273699c3d441c9cce8d8291b11280c45aa930de1bc31c9d1e42c2fa76120de81274276128f7a9091193d51f051098a909549bc8487d11a8f82a5cce42c4392e21c2c4972b938b140c58cad1f0510219d12f522223c9d21503858858249c4fa81040c165e20687859628f0be19e169d95c250625c12d0e5891a812121f4468d7274b8b1425068f35602a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x88001a0040000000000000000000000, 0x822ef25bf80400000000000000000000) :=
  checkBlock 9 8 16 0x23413a8325d1afd11212ef18191540480a5d26d5216102691470b8887ec5d157c88aa8d6242c1473547ac41e2a32162af91260e25f47851a3e2e23c5892624de31597c16562c60227481a8c455f2408814ea4d5a2c458881a8c974090347851c2c51ac53b11097284b19284466ea38abe43c54611e9d5887d284448fa2247d51942f11420f2409628351a3e0a08f106a192cb5f32b4047da1628c9322a79146a17c9051f6852227c9033e942a3408205f61e54285c453aad4390b08f96892cb48bbf52e03f9762a40a4d5af948c24518851264b9f51e3c4878582167943a744b9a4849464245742d3a8114701888419f44bd130910940a3c24d1a4be12f10813c5130108908725d127d9687d8487d1033ca1c8590b43a04164f20be5944a351e242486626906911e3ea067b0908d4b846c9502897888110e8d0fa225e22042268a10b458ba4a8d47cae02a38282e85d08b84c45069d1022628a9f51e4e8235030533881117112220fa8f2762b0b1032126f4793a2070b11b0540cad063f43ea222360a8f80a8d62f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x80001a0040000000000000000000000, 0x82aef25bf80000000000000000000000) :=
  checkBlock 8 9 14 0x217031021ad1a971290fa4a53aa18a81f6529d11aa983a4c10e40a0c8a9fc80c9c21e6a828898593580a8cfa09320e562061f350ea51c2c1f65642c85a0d128710e1fc879a88345441bee160ce3ecad271063e9fd26914ec2410b379a54220434887ca440a630b41a4421e20e16494881bd070b34a84ba0ea5d0ba7b253010630c7159a915859028325242e13030910879a902830f684c04e2971157ca4e244870727c8c640a0e160f9206168383a842c8878588780a8cfa10643ca4958fa07b4888741cac40a8e6a0a3409f440a2a8385c253aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x80011a0030000000000000000000000, 0x822aa25bfc0000000000000000000000) :=
  checkBlock 8 7 13 0x991f6205429d13afd0ea42dfa1d4f94cb741d4a36e832a8c375f21f67f86a855a8710f1f41ed0739842c3c8590b879cd06fd4e81fd117d88b9d5063ecfa9d1461950aa156c2443e1610a8301fcfb0b41b75463f41fcbe3f49926b1739c2c3984297c3385d1fcee999ce16830fd0fe39c2e1e1fb1705f1ce1f0b41bec1cc41a57273f62e0eb3509297d072b26a50c1fe873539c3e16dd4ebd44e8a307d5188b0faa384c14828fb4e90503ea3e56a305f21411e867387a7616f541841c148b50895a8c8b10623c47c2cea0e643cb641c95029d04ae168351c140e693c5d3a25683092a0e561ce1e9d85bd5baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x80011a0028000000000000000000000, 0x822aa25bfd0000000000000000000000) :=
  checkBlock 8 7 16 0x1092942953af509d295ea1749976a44152754e8a54883daa4ed4cab40f6859cc1ece648bed3a24499132fb569e4488e50aa3f5f6ed1313da160fd859cc7ec261e45cfd7d88cbedda752161cc85bd61e1ec7ec2445e16f57da053a275050d3271113b53a1da40a44d31924e232873992710e51bd50222efb232e54ec2d4a8321676820d0f85bd41230b7aa644cbb53af107506385a0d294088352843a944cbe4216877c80ab3585a1d330d5689112241a7421cea13a7b2b627191198383da44ad89887119329d4c2245e27f768a521b0509d89843c4e323fbb5caa114222e8321a7a9fd3a0a945a84910569fc2b6269176a74f61daa31e21da7586a850e10d9ac045689d72ca43abe456889995ca4062ea94c89d21c91105419054384ea0c84a0a8731c9c1cd0e1da829a51615aed275231912245aa54add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x80011a0020400000000000000000000, 0x822aa25bfd8000000000000000000000) :=
  checkBlock 9 8 14 0x48bb44e84b4e69185bd443d223d48bbed3a09334a3c11f2b34a8e4e275030d31103995d3a116733482ca74349cd22ed2222831172a0b2720b098c9094644947d0ce1f6132b4783e87d84cad47053942f91711ce624e426568f12995a8e0a1cd2945df6f585a0c438ed1da874890545a8422e40bd53a48848c0535042ab613290d225e8151c1472a1204ecacce838b8831012ba8e0a63938811da829a41024951e83348ad76a441dc84a0e4a3b4ea49d0248a744888310620ccf2b40502a38c84c9cc43a043a8d2106f572a3c47a26204239cc8f12547a0e1210672a3dea91073879137287ab951e2127aa565f256495ea72c9c819032f895c95039399c4293215c852649e7341a74568489cc94bd5ca1ca8f091569ca879b84893392c2442bd419d022063e97c8199d3b2b2b4e541a8e160ba1ca8f244e7191221cd0a217372647d20a8547c9c27439a463280c4d52dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x80011a0020000000000000000000000, 0x822aa25bfd8400000000000000000000) :=
  checkBlock 9 8 16 0x419e30b6ea0411f016ea642455a13afd13a07f24c739aa7522ed1524e8a94c854c466e7e8439fc9927434a45daad048bf53a13b11569e5f61f30d07cab526ed07b3f886bb5ca28c7c9370f6fb769fd5a871ca141499d43a90e6307cab526494f93a9fc0eb193d9250ca3195a9324a7b3fa069d76a4542126a11da9d0e53895299094be50a1954610b72a8d322b47ca0410a7f3a9cb0d50a1c7e8814c8499358dab4194e2997c87f1253d86556c6492899204569ce6af976a45bb13085a8c87408fb10328652216733ec7dc45fa10f39c2dba814e80f2733ed3a75086a1c48a4d422447ea4dbaf956c2410f42bec4881f507292570d42bc44a440cbef141a1e10b2972b761613342906214733f5f649c736e81fcbe4cca1c5ce70f0f187b74104be518f137407a77a1c3ce6838590b10385bc44290942d06dd94a041dc8326a969067307b20e6a43ce6fb1224ac8141bc4728e59487520ca30ca9110f729ce6a28d02dd85a6444d2245d0607340923130489ee267f6ebb53af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x80041a0028000000000000000000000, 0x822ab25bfc0000000000000000000000) :=
  checkBlock 8 6 13 0xa11220838ace4fe0fe48c56329d1ca488910ad245da7f15aa9508488913f91522a3aa4632ed4e9ec8c885465091152e9e4ed0e6f9518ad10672c3476bc54287075226ed3b889b94911b436922ad438226e53da740ea7b0eb0d4e8488fb15b013ccd5278ac5c78be4e221b331161ee270f10a13a8513a405f7133b90d2569d22afb44cf71754a644393a4888308572c144e90b29101519220e534c3484a750644d054398e4e1093993a8502bc4dca84a1c435ca848d28310a3b89d1dd07172121a50b05389031132650572a1c20d0534a2c1a5da918c8728694148e85043cb29d429227710a8c9ca424ca404e582a2d52a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x80041a0021000000000000000000000, 0x822ab25bfc8000000000000000000000) :=
  checkBlock 8 6 13 0x1fa0bb2972a34948f23961a4a602991270926a788fd3f87ec2e264d4f111642ce68f11985c4d32910b11a51e20a8f162489ccee0d30d11e23cd305428414a372a3c4c9dc3b92942cce8286910f94c15ca8528847c149112b21e858692b2160ae54690141472a424050b48a3c244ce2388f9ba8e4e28c1ca7346926690879cc72a8d1b19122809017dc5c465cb0b89880a3c458913b91e24d0513a49cbc2744e9ce1f0b2792f07387c2d47331014795e12a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x80041a0020200000000000000000000, 0x822ab25bfc9000000000000000000000) :=
  checkBlock 8 8 15 0x9d3c43ca343c50e991da2347ebe61e3b4ce13ab13f8769f23b53a730f942ce6991f2674887ca044a532e522a5688ca65ca4547e9158cab450932e5858195faad0c24ca45f33743c4c2b52710a20c7d4e88756c2c20c42c2d0e06795a1d5b050854383c90a8710a7ea455af940c24849da07939c3c2443ec9c879ccce838581e4e70b122813b51a1e30304ec953541b950f10f252e5859da8d4c847a2a829e487bf48a84c87340a0c2f92d25b3539c3e169d58bd42032711e8d42824e8397c35092562044191a7387c653a44c869cc43d1a857289921e26506f5046ce70f44e3291132265ea265138c887c66429d1220e632a1d5a10a5f87849ce68723c464592a87319d0216433a069a9d08f42ca507092324a5eae58584796415e5647881cbc2072b41a1f0b4090b09232e58288d0e64889189c65daa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x80041a0020000000000000000000000, 0x822ab25bfc9200000000000000000000) :=
  checkBlock 9 7 16 0x127348939a60a2565d21442c151aa50735693522af144c4d5e2f54c9214654a91132858810f2b105f24ce2998683fac5fa0f64ccadda21685848733f41cc92a0493898733b9137ea340ea7b89a061d48d39a2a992323c82f9e4399e23f5027f468e523c1cb1939c4d330b126494929d4f60e7254685b23532ed4881edfa790f28d0e64d522990e520532043ce6fd409e4878f13d848b950621ee539a666b0b10b216e525e24d0b3f9651a20c3d90639b9444cb6394e68d4cca41fb351fa39a04f24c843dfa7905f1ce1e998590b2648a91585a0e52b1226204455227b3f839c5c4cc4d1aed7a8f54242362684d142670d93886a0cb72f2560cf13878236267172c6449c8c9cd060ce8f24e3387113238ce4e6832b90f1ea213398ca4e830e28f97848c651a3d44c84696e27191ea40e3217e4e33a0c932087524e834a441bd48791a1d51e0e62dc9d071958c5c1ea849ce1e3d5ca0998c9ea216125f0718492220709959cb27206213032f83892249657099399c21471246123d442c261e7289487190923091ea4fe130f3949e1eb0f589cd06039a0d230921a7ab951f0b073113429039c9651a0ea16d3339127138cbb54a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x80401a0028000000000000000000000, 0x822af25bfc0000000000000000000000) :=
  checkBlock 7 7 12 0x1b47382a8c7e9ea8c8917681f90d1ee621eddb193aa7424f0542882c9ce212782a326920e7ac2ce622248cbd0342c466221c5199788acbe170f4ea9440d3a1f42464e87a062444b4a1ca606f5859da654cbc482905568991f443ab62241c2b4853fc4dda464a90614393221c4c994eb1108331856c660a3a5130d6851d28385a941d632ed86905206ed7881fe27190b254859418418ff19769d53aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x80401a0020000000000000000000000, 0x822af25bfc8000000000000000000000) :=
  checkBlock 9 8 17 0x24c13d26ad09d7487d80bc43895a1fca1964ba2b446532f180a34214fe10e27454a14ff351d23a51e1ad0e9978c2c1ccad15221c3092581ab44dcfea911b2fa4a548439942a4fe439755a7309ac6cbe1ce4a9d9489d137568712b4438be999a9cdda910999cc5482a633353b8a93fc6c4eba5230f46848c643fa5a40d0f1108d5190e10a4dcfe8907f8d846c94ad4ec6522ed50c4c44a0a0e623d46692060c6e90e65d4e95a76a46323a486a6415ce29d2069695a40d3a9113b110ae15c8f11e8534c164e4352b0e643a444e913489c451922e90e617d22ad1464dce628d3b0b146868a35689d4a451ab626ed2161cd0b4e90b1524287389a74ef0f086c0c732e90a4d486c0c34a15464ac85548909a4850fa23ce6a993c151a1128c842c351a8b50a948682fcd48d29442cea4c87e9ec9792f8ac2d07114e90b22a4b5292529d1155184e91c489468d20e525d21f3585a65e2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x81001a0020000000000000000000000, 0x822ef25bfc0000000000000000000000) :=
  checkBlock 9 7 14 0x162f521e40bc4a101ce32ed48885bc5ea8d0b14261a76886a165f878ed2447ac3d1aa50754688d52aa41e30b7a81ec7f48a85da22a76a444550922cda49ced488859ccf52330d8791706d40bd4ed7da0c3b52249d0906b31a148141a854aaf08881d502fd85a0d62146fd2230b21e2533943e1622e8122eb17ebec264234fe8185bc44cc8b9d494ce61612741c2de208d11a8158bf5111254092521246a056288c2e1e737a90b226712161c5e224d060fe8d0418fe8185bc5eb291260fe7b5084ac3f9663325469eaed48897a44aac9c555225892b84c2c4ae130d12f8abb4436321298c9cc4e4be2131711ce6f585c3c44dda22e42ceef587a348c92923e160e684c2d0612923499a2e8339c2dea08bce5152f890a66573991a89c65dafb528f51ea8308bbf506ed1063c5ea10b87bd6222328376a047a90b3d6221eb0f7d87b0f6913d43d61f0b78a6448836c54912130b23250c979158bbd6170f08bbd616fb41a955e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x80001a0020000000000000000000000, 0x823ef25bfc0000000000000000000000) :=
  checkBlock 8 9 13 0x267391392ba644e45799a04166724ca442ca4a42a34184734887f0a594875296829125248ab423271264fd48a35f6224931267f112469252b6322349295b194988c9198aa4c7b234fe9150c4c265220f70d10b17419131232111720e7341939265233546bd42151a1cc39ab456843a3522a1898857aa8c7e8fe274fd03da74fe7ec4d5a0998da75e2102fb1022160aa31fa8c88b915023f42b66a454eb193da74348914ea950620c0fa9d214f67ca442454a274ea2449d5689d090c94c28aa44ad89c644653a465062748713a754883a9028510e911193a8f69d569fd42af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x80011a0018000000000000000000000, 0x822aa25bfe0000000000000000000000) :=
  checkBlock 9 8 14 0x329fc258a5142f945b741f54a2567d4a81f4e6fd7d83ee6b0b0fa52c15421ea7ea541fc734a886cad3621d4a7ac142b83fa6430a6e1a07d37a5437a6ce6f96e9d40f6dd4d8376328b1ba9b308a13744e89d6ebd4c61fa27486c5deafb1323f44ca2ef54e9e42a61a4590d12b171361bd2af9989057ab74e62840ca7f4961add13526c3ea55baf989c3c20a814d9111f4969423ec9c349078282e86d439dc37a2e6e0fb829a502fd0813ec7d8287d42e1ef54a87d23224b1942e121b47d0da18e4aa193a0428e167307d8289585bd54a4247908150c944468a84a1e1f5097d9949ca1e103193885d3ed198581e45998d0c98bee227528a4250245c95889318788b9d49521245cea1752a737dbf4175173987142c8bc3df6f54e850c147c9d45292a6506f4d8328bb354a905529cc87887869310cb0d3d4964654a1fa953d44e4c64e49e3987199cd4a58ba75ba83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x80011a0010200000000000000000000, 0x822aa25bfe8000000000000000000000) :=
  checkBlock 8 7 12 0xe22853a9b03797d1a274379027d6ebd40fa46bd60a6ea943f51a11aa11f27d6e94a414dd11a6ebd4374faa51ba1f4dd7a82360a8f529be566710b1fa9b4e94a1fc40a6d422043e91a4ac7d23502a507d52c242151621a850fa8107d479362151aa595bd60a0f995c344e8fb0b0fb05046c860a11a40c9c26d022053b2b85bd44651a25681bd61623424a4a8125681bd60aa56ea0c4e94a3f51a40c8526c4690a0ca6f438309bd370d508652167e8737ca6c8987385a95baad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x80011a0010000000000000000000000, 0x822aa25bfe8200000000000000000000) :=
  checkBlock 9 8 15 0xfb45c8b4190b22dfa9d0dd2360a4162e06f429f65637485916834c88587f40d17a3a0c0c71742d06dd4ebd414240a365654842e567d84842cd2831068d22c45c1ce2e8d42d06fb7a842cf54e9d44e481bd53a836ea9420c399be0a1053e9051dce6834a89522239d0c4a43ac343e8eb0941c3c44df21bd3510f898ae7586a855a1ea3a90b1bd5a7312b0df0b94895a16751199593585c9e1a830f67c89ac34308f6f93a9432855b136e843dea8d10f82a946e88f11a295bb333088d1ba8f1bce67507d222612b86ea940619598e0af5408990f54694a774ec52a127a89512a999dc3ce6834587502b687278890985a0c7e8733a8737a8f50753d4f67346840c34849fb110737e82ccd481294737ac2d070f0810f3351d61aa121e7a9258685292d495ea8312508127bf47107f86cad0656c9c3b8409ee1e569ce16dd4e81ce6221a7b89b75529b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x80041a0018000000000000000000000, 0x822ab25bfe0000000000000000000000) :=
  checkBlock 9 8 17 0x2848c9069504c9cc1f4593fa8e1e21a7aa2b2b086924c6874188a8f61c4ff0f13186831a1cb28325821a491f4c6031c9e5f0d464e28352a74274fe1bd1621a434254999ac56627321a274194e6992cc4e1e1327f0fa65116a580aa4808a9878a10869b6563d519818f53da750622444a5487aa426c2661e733e89b18d069d152136419e486936a93e87320d2a07d4d8951f4869eb3339c3c4e61a1f4f53da0d3a399a84a89b4c9fa7513699899254e70f0fd454a186a0cba10f3e90d3a87341a6c1d4f20fa6554a643f4ea1cd069537859139869244368e71037c04e6a952c5c81a4e254833788920d0d206939b4f20ca3e8949f5364652a718a90f21e737e89b2544489b22ce30154c140e70f8d8aa13c3d93b419cc20ce6a3037c3c37a0ce6957ebe43d450834c342ea0d37213c82e8379650e7d07d948419f445c9c379fcf2a120228cfe1467f3ca643e9174c93902ea84319f6568321a276831bcfb013ca6e2a0f3010f283255057e8832527f147270da3aa6c3e9130e2998782c9f43e9e507353f44c90743d292581f60e830e70f9a88352bd53a22c9883b86d869cd321c516262fd4ac3d52d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block298 : Impossible (0x80041a0010000000000000000000000, 0x822ab25bfe8000000000000000000000) :=
  checkBlock 9 9 16 0xfd1fb0b9a9150c717a3a0c868733a82dc9c7324f29216f52424587105b93966731941a941c4e646616296520fe3da2b13259171fb1911585902793a9311350eaa58b8529c47aa06524928e1157ec2c963d48cbf4d5409e50620d292523ccd4898610ea7998c6440a16fd56a6c1be1a49e0209d3e91639cc439c4c8788f14a739383f87352ca627014daa49c95243e0207f54a662a2a4d506a9bd3315859f20d5264fb0d0814ea847c87335483cacde671f301039bf5033789d1f279988f950ab50e1026f1029d10213a7f3e92c1f4798693a1f41850e9d0f20fa3cc553b2b2288aa75aa8311a414f24147340ab411f1b2d87e8fd40c2c4ea171510245c15064a48ac2c8aa1c1031982cad5b272325487d8a9f21f515356020f29d0db150da7ca855b134d8206562661e8a88723c8d82881a0b216a9e43ca1efd1153e8ce40c4b6173507d07995a1e1681418408991366309b3ca06630b87a75ea04796493a0e5f2910b41bd487838c3cc220d0f85c64234de23c4691f0d0df053388b20a8d2261e2270f08d899bd0580aa54aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block299 : Impossible (0x81001a0010000000000000000000000, 0x822af25bfe0000000000000000000000) :=
  checkBlock 9 7 18 0x14a8d284509163ec7f356223f5ea42c84c34464b67a85b3bdaafb52a0ca1a16222752943ac261a51c81425fa223430e30d0fe1f54a42e22455fb312162961b091fa1318ad0e221dcfd45616f5878a50eafd14a42dfa3f5eb0f4691510986915879d48c9118a91584a0d429b1f64daa4859154d9152122130b8aa754a454216857e90b6ac24354da1bc858688ac648ac2c15e2a9b4ea944e84ea6c27502fd8b9153f44c9029d85bd61e152a53f44d9135287e88196c344ec2deb0f4681f50e87c4442a230d01f53a6789b5542a308b25289a7445d134abf43f6164450b4ebd407f51c453a1f4818684281f6228998d3a7f6aa861e3e48aa944251510986a94be0daa53f64a9d042bd485b5546214d507d2e902fd4a86ac54868d585a154a50c25e63a28619887d85c448c9290fb3185a944262f0d10d4262efd0c24cdfa0c61dd178ad0e22454194ba18d4a8585bd48a845622633f91512584d5616d54ec3c4090b7a836c554a4c50b2168ca94fd08bc2cbe22b0b45e1ef54ebec216424c622e6342c354a4a4318614ac4451622409298a90b0d4e87d0fa1fe1a8522a26e2221f0b26e769d6aa8506af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block300 : Impossible (0x80001a0010000000000000000000000, 0x823af25bfe0000000000000000000000) :=
  checkBlock 7 9 13 0x14b190873f50652bec20488c5612115509fa838ca6c8294a4daa42b5aa1f4184fe2150e10e4e9f62aad8488308150ab43f53a08aa7612a156a6c12b33a762aa58c847a343694b1506f52aa47a8a58483ebd447a948186a9f62a873799c5288890b093e8fd4084291af52951e3d5aa831aa23d4a215eb010796a840a0d4a21c3690a7d11143a8443903184fa4ad03215428184ab60aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block301 : Impossible (0x80045a0008400000000000000000000, 0x822aa25bff0000000000000000000000) :=
  checkBlock 6 7 11 0x2029115a14642c042150943a44c7271011069794840c81a0e421dd33014893a45c56ca612711160ee45c3c40cee226778ba4612a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block302 : Impossible (0x80045a0008010000000000000000000, 0x822aa25bff0400000000000000000000) :=
  checkBlock 8 6 13 0x1f40e689c3e6a79056cd52740e0225f038aa4424443cfb298aa741439ac3ce681bc43b94b12e061dc46e02f122656a765240c45a066f089ab52278cd5f207d4ec5481bc48689d8ace4819131acfa9108a9652222a489653aad769fc769ea4cc20bb61a45c8988b9ce72ed8a9e2214214698ac34368f19a8f1378ea7d808454859885b3ec4c37916a3488809a41ce2a45542790f989a455a9b04c676731473bc4e1e43c44c69879ec3c8de7f569034882162638c3e1a24439c3de2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block303 : Impossible (0x80045a0008000000000000000000000, 0x822aa25bff0410000000000000000000) :=
  checkBlock 9 9 13 0x3c41e60a46c1ac6f9cc4df2fd22a4548192f272129b258419371512e41bf62e1179cc940c69b3cc55da9d0831f26f10620e0610a9131bb4fe3e420d393cc5445cf921522634da841e536136794b83ca6e121e50909b0f27f8abb53aad087a0cfa1c49b206911154d9fa454919a9f62e0f2911fc3ca6dda1e41e53a830f998876c4cfa1e53a9113a3b4ea10a3abb5227f0fe274428858292506027c5d0715079769f31348a6d420de8b03f974e21dd3a1cd2e2150526a6302b9650b1350c3c40cde7e9038aa45522127ca44a1a06970f9818794e9fc425220d27340c999038bc241be13054baa445e2a828a91f23e4a92e8f934a46622a441c540f29141c5c1a45d48c4d429b569ec7e8349db034881bc6b7ca46262567d0b3072064a9073f5064b091318953fbb53a1225d09d9a92b435074188986b81bb4898ed4ecd5226306f1ee061db130853e4df03489fd424a44bc0481bb41bd2e1f303489c428e2a284f9898509a4f9819fd5a87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block304 : Impossible (0x90005a0009000000000000000000000, 0x822ae25bff0000000000000000000000) :=
  checkBlock 6 6 11 0x4550b0e2415362464a5d1093f90f85a74215ca488712440dee985a6c8790348a8426dca206a148cb4ba2847487540d430b4e9ec818913965a25c3a61e989dd3a99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block305 : Impossible (0x90005a0008000000000000000000000, 0x822ae25bff1000000000000000000000) :=
  checkBlock 9 9 15 0x1bc48974349f27d093c960eed2163c90f7c8f92e881c6c3d4f27cc2e5a3a50521651be4fa1274887ca44ff0776a040f5949da9181881907293e60e0e67a9bc186421f32d26a7c98d228385a1c216758183fa55461369128ae59688a89e26c40c2cee7325285c0c21e255ea6f0b69b9590b81a8cfa1ca9b0ff031ca39493c0cff0776a643c9278492512b2712a7f4390724b0f21e40e4f094090328d3226c879f487ba43f9091fe4a870a39a8714ba665212b849d420ee5939cc204faa32128189b5187383828d029b1f50f7a881749e4848773d881a8d0e424749ec1dc8e3aa1cba04f489f425676879a8e927211d470940a0e16265030998a831a449593c1dda9d09d989293e50e1e4f90155033d28df331878e5938818814e9ca27522630c67b25a1ee6a4092f1a43dcd43492a6f0f99e93a8198a0c0de3e93b3141932164811bc4e83e93b2f98a0c3798d0ea38591b26a3784bcd5061f547150de1ec8110290923314188151c2d360ea9b2526f1063e522265caed040a74ff0f1070510593c0e4a08143a741ee6a76a444ea16e5013b2b94c566a0ff151032d06321e6a40a76168312993c0e0e135959f443cec0d6632750e91132e52770f05d439022648151848a74a393c2dd2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block306 : Impossible (0x80405a0008000000000000000000000, 0x832ae25bff0000000000000000000000) :=
  checkBlock 9 9 16 0xa522a1f53a4050b52ca442c85a053a13b3b2221462b0b52ba488a522067f252950859cca33488141a6d5a26c9554c14748874c891548548e90ad25662a909acee027484acc55317a19cc749fa838781b536690e20da9b34ab4399faa982a5c0a342c4e161369d4362210b204a542c365a03f98ceb110fe10a7f89c2c40a74868a514b0d42cb4b207f76c342950d76c840c3218687f76c4488888c9c4d89b3fc4ddb492170f088984fa25c3fc9e1b05348a509e879f49389b8b8a9c4c4094b2d85c342165a43442c4d2d4dbb532434309358a927868634ec442162a0fe14b132d947153e8814e87f28c3fc9c42c4e1b0b13224e81869271029b8b89588cb4409158891114b1585c3dd21fc42c349d09712e25e22752161a1d43ac453a7b5487d25a8104d27502590ed86886bb64226e2245511136eda490b8783f9860a6904dc2e561bc7b14a819687f87a644e92e48aa55aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block307 : Impossible (0x80005a0008000000000000000000000, 0x832ee25bff0000000000000000000000) :=
  checkBlock 8 9 14 0x40a6c4d9ea911071f22750f13488831f220c63838215f26389a44ad3f82161a8322a13c90c56260793dc4d3aad1f224218e2a7b89a45362743fc1c8381ecff079489b7ca465aa10f6099c453a814187f267111158582f8f69b96cec4a64e1fd065189d0633fbb62620c7d276164551324e3b6268796a454225c4851552a0c2750610a4ec85eb1714a25c4094a834ec4428ca14c8a12641f542142814ec46867f1321f53a20546849117a817c77888f524a9cc25029d0d28b92a4888514331863244be214ee3d4ea9506102a322a4562e8350c2c4583b9cd134c89d255094b91350aa61ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block308 : Impossible (0x80051a0008000000000000000000000, 0x822aa65bff0000000000000000000000) :=
  checkBlock 9 9 15 0x3fa6b1b3d486a841233145c7d8d90f7889710687bc4379e29b5084c52b1b56be498889d0e3226d1920a6d8d9197887d24e41e82831e4914e90d15c20c9192a75421fc2562719136f956bb4434a9828f1075869e29b142ad7c88c936831ea26c7d3aa448ba26244fe0eb0d123134da844e89d3f84ea8536ad769ec24e833941d61aa1828fd0914a8951fa7356c4df21cd131428692783a0c8389d89a4444e323bab5da8704e9d66a0f21ed5b350a2c34f7138084e9ecf12b42f89d86b965244d0d7c9132b44e87d86b94568ee519010fa752b4254de5715a3b9ce26f90738687b276264883bc4d5aed3f81be1ae521e952b44049521e28626ad9a84aa8c3a8ad278e71337be43a8e644c8b86bb53644c1dc8b3493a07f1ce6e5d1bcfae53c432838a744e9f5ca396031754a641224ac4dea80a0a0d67320a51a268707334a0c399221db1343884a750663938459231b0752b8d248889a1d5a4a422e9522ce66941d0c08334a555a0419a52a732762e245db318c88b3942744ec4cee40480b94e71712e44c1552a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block309 : Impossible (0x80011a000c000000000000000000000, 0x822ae65bff0000000000000000000000) :=
  checkBlock 8 7 15 0xed21a6512a7303cc353a7b2130b226254993989d0734d93a7507385a95070f21a4353622325226489113eb953252845e4a22e6922efd26299c34eb1121a256623f626ed106194e6a58c8329dcf921214a8314b1372ca42a64a0fae54ca744d43980e713728659a94cf6a94c83f4f2757cc361e9701dcf69a99499a63190733daa4ea0f654854cc43e9948b9e4eb114e81ccca3fc4421679889d43a8790738b9952e12e1dcca7b54cd5324649521622644d333291345cf70d1cd2e1e43992f130a93b8798b9ed0b4e9d5fa12a4e9d48d922a512221d2a4e9541ed2221d2b1313a4c83ca7476254993b9fc06f399a52a2328b9cd2e22e732328ba5c8712e489ed3afd76bec2161547d0fa6594c353220ce552885cdc1b4991d5362624ccb6170d7c90714b271461f7131d9fc1d5f21d61a8ca6ddaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block310 : Impossible (0x80011a0009000000000000000000000, 0x822ae65bff4000000000000000000000) :=
  checkBlock 6 6 12 0x2227d0ca1cd2e82bf40fa973a87d9ec1966a1f4ea974c81ec734b9d5fa9d1132744347ea2e868987d829d41be1a44e2222e730fb1387a652e50b943982547d39a5dcaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block311 : Impossible (0x80011a0008400000000000000000000, 0x822ae65bff5000000000000000000000) :=
  checkBlock 8 7 14 0x2750520aa108b8c6953492e20c729066350c9c2850936a020ee0da95c9d0140880c9cd6405f669418972844bce4328fb4e9420e993ca4889d24a64f4734a0c4b8fb418838b946917683b89589a5c369114e85d4448bba4748da76a04d28309398c76c4caea172c6407d285032b4190f0738ca0e124d4950e69d10f4a8358fa8141c14272918988bc3ce64a51741bedea0ee2565224e7acb482a8d024653a8308382a85cb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block312 : Impossible (0x80011a0008040000000000000000000, 0x822ae65bff5400000000000000000000) :=
  checkBlock 9 7 17 0x7ea0c8cb9472a1c4cd0b418418b3397d87b2269743c27317398730279c4f6834bbedfa1ed0b0e70f1138c88338a5dca7508cc35065047b21a834b90f0f6837d84198ce550839946f510f7e8fb09539c3dea791ca43dea3944ae1ef52c8f10239dce678bd6860aa4e64e0eb397abc61a22efd22ef57da0c20de21e2830c649d06752a9caa18587f1425504bc3d432501de864ace61620d2e1070b78bd485a1e11989c3d2ee5948971338c8557d8fb85a0c8784a8ea734b9190fa4261625cf6fb41bf48788cd0c43cf68344d2ee588a047880f67338cd61e22e731f60e6fb3c616751f651a45ea0f67372a6424b195083e87d8dc35e20fa732328ba5e7245c3edfa8107ecc4ea4643f50e3abee223c4fd83d0426a758c8fb2328ba5dfa1dd367b4187b08c9ed06fb136439251258c9d4f626c8793a8420ca34660ef1488989d47b25c8993126e1a227258ca85caed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block313 : Impossible (0x80011a0008000000000000000000000, 0x822ae65bff5440000000000000000000) :=
  checkBlock 9 8 17 0x43616fb3c485897409e2911e2328fb7a87d24e1367386bc4eaed117399ea89b9449e1a4883187f18cca45c7d40d1c1fc63929e2913a83ac144660e26626ed1251369924f05465db0d20a43486a0aed3a893c14fa8172a844da2211140cb41a6227d4184d9172565d2567d348508a0a860e7d85a04073a19a4da20444507073e9d64e1a42a8d2732444ba0a7da3625c8ba0c9b11921711a19193ee2e790d24da24e6751177d8973e91387845cfb411177d88b92f19049a0c9e0a691177da4f0b10592be5061f70b12ef948a05fa125368fa751f626efb3c616216f125c83896ce4a1bc616839487d1361f6168310b3e8a0c947d78c3e0a810e6788fb3c4ea997a93112e1f5eb05102a111983bc48b9e222e734bce41f6fd8b9070fb11a087dc4418e871907393849503277489b1f60a41de347349171fb077ca0c25dfa788f125c3ee2e8ca0d021432711941a042328383bc4ba232f151a45da4640e6fd88927063939adda1f5298787d1338cbf48388b9cdda3f503278290520a730d239c443d61e41e0a8185a0c829137684487ec44ed349ccea0f51c62e3a505349cc7ea0d029720a44c9176835c14ed40a85ca95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block314 : Impossible (0x80041a0008400000000000000000000, 0x822ab65bff0000000000000000000000) :=
  checkBlock 9 8 16 0x48c4c72ca4949da2b4358e6e52b8ed1232121a2160a94b94d22148710aa30e58692141c3ac353a8397842b949110628c40d069d245db391064e8275072144dcb2909d41a524ae0b0931c9c20e1a514e62161243c4192797c35ca12e593d48785951c0418c21c8ea397c8456c2487a740d656d14a195a9589893cbe1ae52b90115b091138684bc364ee53484189720d3b0d21e48c04107297ac848790d3d4ad4190f2452ee509720c4bbd53a133014a4132977aa75cb350892d891275061ac731011cb0d34a0d2f278b8ad1a4379068925709256878974ce4e10686c9cd21064864e7344b960a710ad8281de271b488489dc878ea48a0d3a26489913438994595c1cd0626516692524887341c5c568873886912a8b41ce6103439c61b0572c641f516022e770d424d27307342c4e1e2270f8091308599c3439a270f7290321e6312281a5c86a12214d243e022870f729ce2e1cd094048784ac650f3989786b960aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block315 : Impossible (0x80041a0008010000000000000000000, 0x822ab65bff0400000000000000000000) :=
  checkBlock 9 9 15 0x1150f615e2b0f0ef0125a1ce2a436029b0389353e90b01398f50fa42c541fe570f1ea215170151bc43f8e21ec258f67f0653bc661e0e31556a7444d0e1cc8783dcd4e67d08b1ccd228c3d9ccfa3d1137a84b8f7353ea74e22570f21a45c9c22e86f522a14686caea6434f7133f8850e6518734ae1e1ee267d03bd1cfb0d4db944c4879314292772c36661bcad1cb3306f568ee7f0699d9170f3987b2b456b9442829a14730e6693b86f0de773dc3c0fa571ccb21f4697282762a590d2e5288ad0f61f49516498ab4af2b379fe26a90f24882ba5c86a268c9ec8a8f64555a734e865434879011133dca66a7321a16c971ece69d7284288572c347290a570569ecf2428ad729cd364cd0f1221231580c6c1f52e45602276738789743dcb0d21e4b90f07d87cd4e639487c5443e1a2b6624b3da755317073262ad4a87d0fa4a9bc868ba9b428751fc51a6d2243c245161fc4da14378fa9595a8c256330378be41fd3a13a7f7884a89d3e9fc429e21b48b39a6e7244c7893a7f26d2226c7f0ca912621e48a8f6753fa755aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block316 : Impossible (0x80041a0008000000000000000000000, 0x822ab65bff0410000000000000000000) :=
  checkBlock 9 9 16 0x45498c643f9fb1b2323687f3c9311a5fa1c5090e68dbf52e46d36ad1ca84a841f439c6dfa1319ac6d19789091064dbc54209522e977ec6d5af9136488730f2369231b2844b8fead8a9314643c923150fe49522a178883c9424e49e2e8305b938fe7d2c8833cc3486c641f45120cfe26c850fead3c925041cbe62ad8cc543e906232591e441850906591e4c621a8381c9cfe48bc53aed01bdf67106f39a6c0969b428972063e93685728949cc975683eca43ec379cd2ead84aa4394a986a860a2441d4c6f1083869e29b10a1e41bcb29739ab5f246425e2e790758c8790f26d4da0c1368ca0e7222b397a87d1e4ea9109d4189d4884293a913f81e43cc353a8313a914da844882462b314e8910f29d3f873083a187989a7536ad769ec1b4fd22a7ea0c8c90681b9442a32174753487e873379a52e0ba369e546ad0e586a860a20731123131220eb0d78a8440c3f9fb1339ab5f21b440cfef12843b8399f67f81a74224819a5e212af15084860663051c34a19e286c0e4e8c8319391392498e072722cbc8c9ed3a831193e44a84a90b033fa85e244d030f581a8c225ea3a9ed3a91226276061227cc4e320f69d3fab5da87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block317 : Impossible (0x80401a0008100000000000000000000, 0x822af65bff0000000000000000000000) :=
  checkBlock 9 9 15 0x455466f12741cfa37c141169996c444391944cc61ec5324e6310b133fbb40a342cf61614a6d0a58996c2654b2d13952c2e3206d21628d367d44cb62209b3ea22890db198289b137111369912a10727529324cc1fcc60fe6334c9c4c8a525623139bc65da810a340840a8e1623283103358853188541c2d4a07f74a323e8872328b529845483fce4a93189398d0b22f330f685c0e327588820cc72740c4092708b21e4f3340e231907f214eaa98294312e93841c9d0382c44164854da6422c88a0c889174ccce4f1976c348c87d4c82a4813e92454a160a099869fd190fe4088cc350541c9c4c893a661a10ea383cec4387f1330d93c0ddaf1063113319ed0b8c90b0c6869841fe1a12e4107f31cc6325907f43cfaa909e434e93186325e1e1d4879363a6268198d0b097418498188197e6217e267b8ca0622107789134da244886344e4a21b3344c408ea4ccf73188c65da9d0878287f7683b4a6871ed3241476c4421683098c1606a3238693f8691ec76a17374dc65021070b137294c3110833086d0da8106d41a963254c1426cfa4ca0a20441c9e32ed8681ee331108113330a267b8cbb53aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block318 : Impossible (0x90401a0008000000000000000000000, 0x822af65bff0100000000000000000000) :=
  checkBlock 8 8 15 0x49c692323a4fb0f01842ea6cd2833e90f256a374a4e0a396925eb0b1021065d0de42e527d348a30fe4dcc5122260f051278aa322326983bb424e122e90e91d2914197e161c4a30fae907b4192b51cc61f29408488f71907f938838cc345190707041a1a7f93c0dda9d09721487a2a2564e7582aa413a3f9cc3786f7aa8e2a074cee56a3879272760621e50dea7723225a7d4acdf0310220495378409f4650fa4a9bdea129959be06a3859274649384bc9e770d0a33fc1c0ff2786c0dda99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block319 : Impossible (0x80401a0008008000000000000000000, 0x832af65bff0100000000000000000000) :=
  checkBlock 8 7 15 0x40c4c88913769b420d02911dafd1029b122a914a204f610d152fd88a2c44527369fb17091528811164862e40a94d221a40a74f683a184093aa50e21069d0d30d93c442b65291818e90e64ad4c888ad9aa1c39929102eda99a4389521fb114c44cba53a1cc94a22993b55a7b89c644443d4568a94ecd5322333521b415292d099569ec4647ed04ee0db2d3f517372621033109b255ea6da083e8e215d37173da7623433980f7194e9d40c2e93d8fd4aa047488b902698ca95064ac27632e92323a4549dd327b89c3c56902103531522a54a8b12a2943dab68a2b60286c5c448a998c3c4095a0e21c5026952a0e8643493c660705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block320 : Impossible (0x80401a0008000000000000000000000, 0x832af65bff0108000000000000000000) :=
  checkBlock 9 9 16 0x38c643f632810e6409a4818369a52a0f6734dab40d2ad224e20714a95c459a632a509b8682b536a98786321a40a8e562551921aa981cc4928fd88831a0431c9c949adda8587728a8690d988fd4347ecc5da7542c3a50210e489d24566a632669b989ed3a1ec4a9a485881a8c81a44436569b1367b42e520f69d1372588a040ee26e2e813488ba6c9d3dbb55a4344461a439d48882871176c34ea9d2069120606f25a54e62b451bb481a4431a2d026942d4a0fd42ce656822662e903dcc632754ec443d92a0c6225192d9ed3a2b47b15a464ad3da6d0b11942d2a1194d9ec7ac2d3b113088b95a69074a547aa74ef0b39a04222e911335111749a4e224444517398812228b9ce62698c83ec5494a2e40885253154eba4455d2f585a961e22e730ed10e6b8c8fd87a047ec2c023c64c2813488590b8c861254d20f71976a05361c442c85c66068151ab41038ca2cd20e207723a2e958c9a483c2ce615a4451719087272530b40a960a83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block321 : Impossible (0x81001a0008000000000000000000000, 0x822ef65bff0000000000000000000000) :=
  checkBlock 9 8 16 0x9294d329d29428d0a10b51a653af115206345cf2f54e87ea545089b45c9788a750221613b54931859cca38892986a744da160fb1507939a169d88bd5322843ea744e8778589d54c448b9430d13a8689d45e16f552c3c408fd0d2464e694bb4464a37690b7890b13187be47d8491f3318cbb5fa814a9192430b050e1e9b21f0b8a8329dc38a2efb7a9ec225fa3f5194d8fb4451908a5943bb443478c2dea1428ca6c15543250184ee4b86125cf69b42e1ef58889b1f6450fb464aa7a9edda814e87688cbb4e622225f1976d0e1a42c1a6330d8490b22e889c4464d23ed11859ce2a6d06f18d0f5088bc2c85bece68512e4a43ecc47111739a2a1c54142bd61612925e7745deb0b7d836a130d04f36bb484c2e329d52a0c5192725c20ce21ae16fb0859f7291f71741a754a102f97e878c2c3ee260834ebc6172912e329e242c25e5a81216f13e8f14ea6411741cbc43cee274e30b7da95ea3e4a50f69d0a534c9c7c93212741a0489a96329708528d1304398e32a53284d9ed3aa10a5275068985287b4ea0d132a8419a43da75fa2752f3fbedda91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block322 : Impossible (0x80001a000c000000000000000000000, 0x823ef65bff0000000000000000000000) :=
  checkBlock 8 9 13 0x11507b9987b41c34454de24515252853dc4c9e9b1024553a8b87ca54a599840a443f62e69939213f48689d10e952966333242489f2888489ed361d49d7ec4d2e46d0d146418a320e4e20c913fc543d87b8aa75431909b3483f9334dc34f224e8d93146cf3198a84651b4b91714707429a40ea9b349339888328e0e797ec14454e69988dc54d21224ea0e5e2548dc54910e61227b41a74aa253150753da76261024c93a7312a4ea0c115509953a1cd023b13a48841a74ea4c9dc252693e848ca4488914c9a488a432f1324e887509ee87033f91b10a811191e4914088dc64d29524222e4a9a41dcd245cf6793988b9ce369722e1cc790ee87204ae0ea328fe793da75fafb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block323 : Impossible (0x80001a0008001000000000000000000, 0x823ef65bff4000000000000000000000) :=
  checkBlock 8 9 13 0x1f23e4c21a64e810c640a948a94a3da741eb03978817e9364a41fb314094a8311b35c4e3297087272a514a4e4f69d41a2620420c8dc0e5e951061ee069d3f91b2328107b0f71541a75fafb0c60f20d6879491b10f138c98c428ea7f3289b10607993c4d03318792e86351a1c898fa3c8fe26f134d9193a9ed3aa10814a81d64f191438cc6c26d0a1e5194e8255425d43a0c4d8958ca8e2a0952ea731911727087939197da0c4a837a54c6a38391b2724c8978d83fd0497c948383c9e06f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block324 : Impossible (0x80001a0008000000000000000000000, 0x823ef65bff4001000000000000000000) :=
  checkBlock 9 9 17 0x9d04d9ccd21dc7b4ebf41b4e61e41cd2e697e94b0507b1e4fe06d4d8fe794653aa108ca64921f43ea748c89d8a8fa9508cd0cc61330d81a84fef109d45e6612a9d0fa4e8309cc3d606794a9fc1e50212a734ebf5f61fc1f49522ce681a6424e7d398793fa75e3390d21ccfe07d459cdfa4547d7887e9cd29112464d2f143911232a3136f10f2a984dc641de82730fa8ba5cd20694bc65f2fd4081e5fb1503c9fe2af1125788fd01ce86fda9c9e321fb15266455fb191e2453cd049988cce5f62323c9fde32f1ea7d8a37889b3f48bbecf122a044ccea40cc6464fb7e8263117dbf48a20621a81c84a378c9c318a398c665e87040956324643b85527bedfa1e47ec64f14d9ed3a0955187f2564af122283a321fd19988793ea7440821642631fde21e2790db1906d3188a8112131a1c8c8974d9ed3b4750842a841cd0b051398690d28e2a1b4278c6494ec654a83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block325 : Impossible (0x80001a0000600000000000000000000, 0x822aa25bff8000000000000000000000) :=
  checkBlock 8 8 14 0x46426c850e6973491b051024bd194b8409b449a144390a205070b0814188134840a0e167d82c2420c8388d899bd222160aed1024d89b10d95ca4488244e6694a8349cd021cc828959bd178c9a53731418850405026942ca44290d94c14408e60e6692a873488811226b89c651a22a592322566d10538a1438833a1e568d2c89b1054da1495a34d2570d2164698a8ef23489c6522730d2d54bb94888489cdca3b48706b398239cd22092e524eed0ef39a452a8312e4d4e62371376a3632d90e23b459136164ae40cae523b40e640a36360b27310e27e7323a0439c4e171948810324a060b191314288510110a592b9c48195ca5ca26c26d0b0510a0e659438859486f0ce81a4426a5a8540c2c06140840c96070b48b561211346c644dc241cd0a15c730e7138c89184c2c4d8730e66b4688d48bb5b2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block326 : Impossible (0x80001a0000220000000000000000000, 0x822aa25bff8400000000000000000000) :=
  checkBlock 8 9 13 0x737289d396568312a89a0a28473728426172b6e882c2dde6f1053c88590ae50deef5086a9f23e5310736ac26173f12a93882c247c9b47ca850b2b6e9fc46622446162161e65aa16a8f96c842a0436850c54f2d56e89d1022050b05086bb63221a693560a1aa76a8626e5085848813547c9ab093c9050973cb5686085409e6621aa35485409e542dd959051056acac82942102a14ec25de8712a0f32b8284889795c3c8c91910b2987c5c4ba6625e57050798690d07986cae0aed7290d0de858e576c65b206f8786f85cfc309026a8f32b6e8d91aa3b481428ed6ccac6a8734ba464e36472b54869420c2408e5374a66f1ba1b27695e1a979d8e50612d9be172b0e64b8e53547337a46268d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block327 : Impossible (0x80001a0000200000000000000000000, 0x822aa25bff8420000000000000000000) :=
  checkBlock 9 9 15 0x4a4d53648aa36ed1156a83cc2cd5408813549091983bb51add13a107469aca14891510f110a924652235110794561640ca948b55432d11a13b113b542102808811ae528d22a4bbb5231908c8fb2b46c3dca10f0d10ef907ea4486ca51b2d076a84379cd1a222971da235cb311daa143c65b21b43e5fa8111a1fdaa26efd252d97c9644088d3547e9b2f92ccc4365f2214811b28d768d58aa848c919409aa12f1b204d576840daa8d0e621502fd0e61c49aa3636d97ca45bb1303992943be52e22b0b1378abe44ea0542184f9214349cc8590b8aa52174855088524ce68712640c7c9e48543819606873e84ae062165b42a1d428182838be489b548c8fe810853f502039a0c6f92c0c936aa4442c85cad0a21679085a165681a060a49492a0421617297c8819fc948399641664a814e81cd3a8198c2daa876e83f52201fdde659ba1c42c35421fa7324a42e52876ebe5b309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block328 : Impossible (0x80011a0000020000000000000000000, 0x822aa25bff8200000000000000000000) :=
  checkBlock 8 8 13 0x48c250d0e586a34898e6a5052c2ce64c424662ed4e8932624c5da9d868e5468a50e598c341cc39a964a07b7ea7499c34eb110750fd444eb31998753f626ed4bc645481cb0d4ba365211a2267b3aa5df20f942cfe830e546848c6c1fe6b0d7cc4cde1d425ce625d3b250eb0988889a028d10922639b96529752c3c2950a29485465da2267f39442bb6362644cca41f4991d6721b42267f879d52e42be489875499134b87d1d43e4ea850f93aa5cae1d4e58cbb61a0ea8c84b9ee26ed4ea842567ec2e4e29424ce6f98487349c3d8fe2952f1309e4b9019391e86264529da851da5289534a5ca925244c857c913094bb54a852a4af1b04de266f226937c8a524c7686949a44ee731da9d9888d0f652a147c87cc4e571b09292e7b76a7542dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block329 : Impossible (0x80001a0000020000000000000000000, 0x822ab25bff8200000000000000000000) :=
  checkBlock 9 8 17 0x6aa5c1d4278f6811023f87f3da4e12a10489ee520ba7b07524288a1e26d53c848c543d9e40f2833aa5c20e2aa10ea1d4a11023aa0caf270ea0918a9ed43138cbb40e70b2631928a1ec87a56621ed0b07324c8e50a1613294081fd0620d0e49cbc418853c9ec4a41e663193d87950c4dda1e43c9ec3ca1c9308707550c54f2ed0ea4092609239a0663096ab7424d421cd2e1431112e858a124e5305849092663987384ca49ba12931221e448a86260fe6982894975318482432f3f9226944c22a7f34c143486998c2526d50e61231589821e6994a540ff0b8d842cde7f21e3f9a6521fc48a4dab1598a65baa9216202791278cca446926234dd89a6445d1aed3993106f0deed3087939a348583bc4c8c9cc8394c3c0f2734693285b7502127270d3156a843d1b130690d2a541828632ed1115090a43a943741ecc229c3e567685b2530d8ba36265722644dda1e489bb4379da91468690b24ec9534c554a7303d8f305398829a434a9506d54b80f3318ca0c0e719267113d83c9ec2664ce1e7b98c65061ed0b07b8c83f9ecf31150898c643f87b98ca5ba810f22049987922e4b9854211725cc2a1899ee32ed08143b553a097399a437473948790733f9a61b050914b8829a542d51421a4916ac4c6a9ba4341fcd2d550a4c1cd136ea6552e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block330 : Impossible (0x80001a0000408000000000000000000, 0x822aa25bff8220000000000000000000) :=
  checkBlock 7 8 13 0x7110343c648d0e2234fa2148c8856e9c48d3586909e710d28c92738c3506570374e3134ca3610f3e9648791136a6436906698a91901ad33293b6321c4956e9a48d489cc48a1e11b0f348ef07d50c9d32d50874988749e52095349943b44ac5cd29139843cc32940439b947da2640cfb909138cbb51a08797a4c1f69388bb4428d23ecca4647dbb527291117d88d1da953290912b17232ed489cdded9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block331 : Impossible (0x80001a0000008000000000000000000, 0x822aa25bff8620000000000000000000) :=
  checkBlock 9 10 16 0x8cca4465ca6e839b76362024051939b9652990838c9196cbb40654c88749cb5cad51264a4fd7d88ccac7d9fa254fb286327b4380f24c9fcf6ed245ba1e45487f86a1e4346e9a42ca150e0de6b232931263e9cd23290fe234399fc4b4fe4686546d530f3e8439a410cd68d0b28188d3b9cd2204b11954a4ce6918ba64286321423dcb450a1d3311122264fa122a18cbb5ca1da7f1da8d1f23e5fa08d7ebedda750fe7e87ebedda8508d11aa906554c3d3206522aa62276b949a8ca435ca39442c3472c0d1a0757e8e5988750933abf5f6690694c63221a757d9ee2224c1a41a50a7f26a8d94b75f2434fb26a888499fcfd7ccdc3e526222fb8687f4ecfc6ec0dda872327c8f90fe46bb652099808dd3edfa8d4a46ebe41edf63ed1a1fc8d4cbb4e6916cc4c398075239ed267d9ce0a1fc1ccff05948fb4e8d50de495261f7330e66f0fe069989f67748a4daaa96e9250fb7e9d41fe4a3e91309350c950e4949292532a44e621cdd9481d489a1e6a7f13344e1efd86be5b309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block332 : Impossible (0x80001a0000000000000000000000000, 0x822aa25bff8228000000000000000000) :=
  checkBlock 8 11 15 0x1253390eed4081c6524a5db130be4a5da46c164beed40c9c938d673468939fd43191324648d52b74424e50ce3fbb52225f1110e830731ecfeed7d86a8fb1d50e49d190b2d5489fc48b948c89bc55aa4a47dc4612ef508a13546aa446ac25ba9d111267057d8369ec7e865999a41a47f388329fe0ad56e844dcb291ba991ca4c4fb1f67f6eb5522a913a1faed12976b951a07f8c9194ebb5420e32907372bb4444fe548697e87721c27887209fdda2227f2a432952fd06548bb4de0851cdda9146bec11aed3e4fe3e50e3e47c832a4f294e88c9851aed48a8425265768fd0ca7f7c88d2744d632ed236928928659ac6ce6f948b762613b11043cdd0d3f892bf5baf98488d374438ed468dd3bc6ea0208a6120e8bc65da8d39a454ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block333 : Impossible (0x8001120180000000000000000000000, 0x822aa2dbe00000000000000000000000) :=
  checkBlock 9 10 15 0x9d994a522615d4a0fe9310d3aa6ca520e52a3447d1a1964a1a54a978c8a514a9b08352a5c4bbf61ead109136468b142c355a728ad394589121d5662b447aa54a8305494b2d7aa361e78c2c235361fa852060aa73479014188bc04418fe39cae9a8d5482152b3fa0c1f4ea0fe83498418933fcac0de8339a2d1aa98387e94120d02af2068510d9983ccce021fa808ce7325f039582cc0483899926590e66580c4449bf5528d4b807f95bf506850858fa7541aa4949fa434fd42a5d6623c598631651e2ce162c4fa8313643d0620cd61ac9b40a341628f3e90f40c4d9032ca151a8b0b30ae859f50610f999cc818e68b0590d6658886b42a0d1aa924a40c8f92b3d53673269034288140c809ac2a4924588f41a06573e8729f65e0658890b010812a60222c8bc06227340d1a9752c142cc83b94fa20d1144c44d16572227d52888a951a2bc750e51cb0d83ab41668f39a94444ad3a87344d4a8d043bf55a2464a22ead72823d061a55a47c8383ccc2355b1352a5e3220c3fa3442cf246a6c728e511795a4d663f51a97058a3d0646881c7c95cbc8d4ba960a10d85a440bf0722522af0759ca344d91a495221d47f24a9183821d23254bab5e2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block334 : Impossible (0x8040520180000000000000000000000, 0x822ab2dbe00000000000000000000000) :=
  checkBlock 8 10 13 0x24c1066d5293b8694424e1a436068722a49c3fa149186ca45295e205068184790e8335c5c369034a8712066d52bb445915548568fa11e6f1ae2e734b8810fe970fe3aaa42bd2e25e522a4eb2b0d61033b0e2755781ad5e97276a594a2c578918a88f11eaf2052e2944551eaf11e5788f52a5cd62a4eb1741c3c26c1268586aa506126ad136af126a98a8930611f506af0ea4c66620d2a0ff410fe8349aa60e0fa1e43ca1d5a1f481a19cc43a0c49d0d3fc0c7e894c84778fe7156a4d2f0510e22a9d9ad062524bc877696c22e8f07d80c3cd6834b90520e9309d9ad06a507f21c938aa0e91045c3c7f418a521c43c9e061c441a452697568106978b8418654b9fc3f9269194ab48a9079989541c83974fe038a5cff2956c14296661064bcecfe45c3acbc528a54bca5273887f49e170d105838934bbf552fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block335 : Impossible (0x8440120180000000000000000000000, 0x822ab6dbe00000000000000000000000) :=
  checkBlock 9 8 15 0x9b0fe2951f2714a16d0313307106a52ccae2330726249cb624e0ead2cc2cd06a597c140ff2722a1fc3fcbe4e24d0f072cd3249c9390d4665f075683791e8352bec8a84a9bc419fc20cff270fe3a84bdf7274ac1cb34c87f12a0de654c8872649397c1d5af112a0c25f56840d6685a64ad7d8931b48a8db0b2169b22a2169311f20d268706549a64bead2cde291034c0d2a116571161e2733fc0c1fe3e40c8fa066d8a87f1153691f21b2f3fc0c43a4df610312621c71819fe532f829f53223c82cac22c954788f25efb35a0c9787111e7d8f92d414c3031328c87da3d0622afb819b54a0d30d21a4ca448bbf47e897a0e524cc6c1fe5640c818949f5327f97c143f90524410729349fe060e29922e98bf48c843c649997a4526fb083978993f89313281887265272f48bc55a08b2ba64818fd8d883a3f154c8571267f3f60a1a497c144e63e49a641a63e877d9f566970859852241d1522f0b4a8458993fd0c3e9074aa0e0a40c3a90b4a9034391940d17071bc1b4ad1fd2241d1540c8bc2d2a837d83aa441d43a9fd320ea6321683286419fd2a1d50b1065f48c548188356822cca754c8912167f4ac1de21fa7d03f5f69534a0c43895265f648c0d2eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block336 : Impossible (0x8040120180000000000000000000000, 0x826ab6dbe00000000000000000000000) :=
  checkBlock 9 8 16 0x21ea909154bec1fd06b3037a6de22b46f20cfe0b31f49efb1663fa0d260ad77a0ef157a6423d06a50835292626449932ad1262b533072cc21b074c9661f68688f3ea0d4b412b87d87586c1c819261217da4e0ead21ab312123c90c9c3788f429219395d06a59787f1faad20420cb31fc3fa14fa56a64484934c92a1f54a1fc953c859c3c3e9fd0b411068787f24f0d10620c438e3033f885499f4106819f4fe1f41e9c47f49ab53222c98c0d4a126710d646c933ea65672f4b89308356c5441acc56a5c106855283fa3c778fe1fd663bc7f0feb33ca4cba24c599d43aa961a23c2cc714192ea5116753ed04116ad8a8835281e56693093c34ea1d56652a2e6615a8312eb31073b8789709325ce225d66573fcbc81a0e1d507295062cc41a951e214838fd599fc8387f599e4478fe8349c2d52041a04ea9b1525344386141ab52a254549f4ea2540fe73379f41c4fead4cc543a841c2d2a07d859cc859fd330715a106819790f50c3995a9935a5d5f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block337 : Impossible (0x8000120188000000000000000000000, 0x822eb2dbe00000000000000000000000) :=
  checkBlock 9 6 16 0x1038a90315b054590f15afd0e683b540ea9b41daa112754a84db550756c14f225af53e443d2a4847cc7d5b05788952b404ac3d13337ebe44a87eccdf28095b0522e21df20e71709199be61e0fa878287d3f43ec04d6d54bbbc12a7f3783cc0df60b61e481c1cfe9510b3790722672997888a9151ad0e7d0ea9b03e633251621f319929b40ea8b1f25898cc24460a2c5f67f8a8fb1f73920a22f0b2c5f7151f643a5dfa22b2f42d391f240e167f78a5506117859317c9843550e4c8878ca5c224de4c88710e5b22cea3f49c875a0c541d5170eb039ccbc41c2d2afb103859032f86f44883941818758a91481c2c25a5d37be52af1488751fa22e2a9512221dfa97042d06953a8513c90b7ec14418fe20c419e5fa4c92222d030fd289228383891117349052bbf52efb08b42c459d5360f94196c839f27f4a88392e2da2c458f9379fd321066f103859f27f48bc55aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block338 : Impossible (0x8000120180000000000000000000000, 0x822eb2dbe08000000000000000000000) :=
  checkBlock 8 8 14 0x4a89907321533212868fc3d1a07ccce3e266429356c1421c9916649c952220c914a8871e499206278952643e5329324ccc21d2a20c3590e8b4c87ca651a5b10e4c865469fc21c9910e21cb28d3f8439cd150999791a47df26549a455aed0a51e2f521221e9752811e8990a35ea12e7aa347d83ed126546a4dfb1108529443d128d39821f15569d437a940e73352a35162b440cfaa512d4a4e67e8a1c46023f490c0450ce67ec3d128d4b8fd0ea95101909fa8d20e0fd32a352ead49c1408d35c3ce611b111fafb20643e0e44c1516484fd1123f60e8d0798abed262b44b46d23446a24e70f21e08946cee2efd22e45d221218b9ce1ef523e1cc47c7aa24e68d87838a4d5b054bb55dea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block339 : Impossible (0x80045200c8000000000000000000000, 0x822aa2dbf00000000000000000000000) :=
  checkBlock 8 8 14 0x2b41f5f2610fa569a44a5093888b569d66621c42916692122132b10d84c5c849b435a2cd275045cf6857c985069710d45509079869b5060f30d2030922a3ca1283318429c4848d28b94894c241fa84a0d2e69212479e62e49cfd0f31503e9a43e9e62a831150c7173cc05629b03c8699488725d27869497ecacea0fa7b0c68f0a69787858a2b2b0f286c5c45d07096a162f3130be486894ac475958853f42627b30be62e59030be62e8688506994c5486a2a7521a1a461236798aac6560d3290d246de24a497a37317c9861e6341843887279a47904393e52f10fe3cbe55aa112e18d1e08f8b9ec6310f137c87ca128f11e6322c12c979489743e120d29711725a15f2830419c52e08390a14b210729042c365e7184844e8a617cc04d610645ca445c0562a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block340 : Impossible (0x80045200c0000000000000000000000, 0x822aa2dbf08000000000000000000000) :=
  checkBlock 9 7 14 0x10121e42cce12931c3cfe1fd26a1012e1e699490f7c8459a48111640be50648527092021f28156830be48b8793f86f959d4949e224cf17cab54210219c33c05129307da24812fa0c4990d45c8980a9c0ea834b8405e28149ab6128709724cbe454de24d130de4ba4f0d0de8bbf42d92e4251337cacea2c47c8c6a10799587986c24458d278889849bd0611e631122f9153c4df1303cc34f12a847a252f09809091c4790693c4eaa156a6c11641c856244c4788b89c3c4792e164459a66283949131168791743d0a43c8f9da0c47ac5521bca710b07194c5d1e25ea944a0c8987129c35a242272d25e85c9512a925c967dc3e1245c2bc244386f44c4c85a1a8b88511e6110b0931894a248b89c3c258694b840a3d0f84912837c8970978681f4c28f10697a29c44850a21e90a15274796410f133ee4e0419c6372942a243888121c97a28408834bd162e08f35a141650a20d2e7128a8994c2430be602a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block341 : Impossible (0x80405200c0000000000000000000000, 0x822ae2dbf00000000000000000000000) :=
  checkBlock 8 7 13 0x18c86a4c53a0621cfb4987522c3aa4d530711707178ca48687d948f1749d408729c7e527f818439fc8690d5493c4355b2949a5c818279e50b4992e3c450a5c3c51a48a9c788f13d905369229398a6c8889721c81a344392e7d2028f94846a3d5222c8ba3c2a4fb479111b43e8db434598c1a4e94b88d034ca5174690f9dc3552833590d1226309ba581b5174331ba54ea50970ad30886a5ceb111220d6444ea834bc3cf10ea78d24d226c9109b21a91989ec4883ea1b030831d61a8b34a5c4b90e4784798cfa22c4787d4598c4ba0cd6a594811e3e985233110d22d0644443c9e06970e24588f22287a2cc61169741a95d2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block342 : Impossible (0x81005200c0000000000000000000000, 0x822ee2dbf00000000000000000000000) :=
  checkBlock 9 9 15 0x21b0f0ce3f926a110d3a94e2568929e12870a72d9157d91221a43478c7e528bc0c10ea186a4d2e1ec891264a485c54fa3e51586a84454f987a9e261267520644c5c96a1aa922a44a9e129111e379034b8379b48b216063369be26670f252cce9311e979138b897436827595833bbc3c4d27505f43a168a817d0e978891a891121168937c250611e7b25c8924c44a9c49c3bd07154987153cb485a2a455261eca7206859d51af148a6c8486d4b86d0b28d54847cc48a88ba3552efa388f22c3d9169718c45c4c1529725a1245454a2e768387845c3c4593154a0c439167d06b88844506a933a351218c6f08b27836a2cc62348abe6270f53a9414a8f052a2e66978788727a779f2256f931a844391622287a2c22e1f1511697529153bc528a59d98d426b0c67c9fd06047cc4f62527b106f99697444e5218c899137c9ee2a18c1548f319ee1e7d2260bb293d886ca52d3c494889ca4c70f8a81f626610949f62715227037c9fd22af10d4381be26674d84da2e6d0ea849f42be2693c3444e1b414b6564b44c53654c2486892a6c7d436224343ea1b11a0915425f6a51113687d509094546d2228b52abd0603e98506af0712261b48b41c54fa23c8b86a961eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block343 : Impossible (0x80005200c0000000000000000000000, 0x823ee2dbf00000000000000000000000) :=
  checkBlock 9 9 16 0x2250114222aa17cab444c8281ee067594a5c3a8da1fc20cda75405268156c243d87b24cd222afb22a1293da4d43135488309383845a170721ef989a9d1a25c10e7dca454a5cff030a94ba4c5486f1f687c541bcfe49c1c9091f8185940c873f91f499ee5206f0de7f2c8a71167f92ca44383fa8653157cc4c7c8711647b22a5d9490e2525d1137ca166749889927290e28753c255a912121ec44cbe931038f9292ca352225c890b225d128d808508b225d172911f38c243a94204f94827ca4ba7b48a4c4587b0def94691f44ce21bd22a756a6c0ea43d2f2950820d4221e7b48ca5152e80d68b2a894a0d03849c445a6c1218990720f1381964f641cf902ca2cbb2906f7ca1cfe910870b2751032065d3d8593fa465210e917ca855aaf0f1349621fb1b285123f41072b44c144888d41be666036bc482a14be22b2b46c3c51582c2cce8349844835a24b154a0c42c041168912d8baa50626c4888b8798c1432d2262e21d2e837ccc54a04c4fa8309b106973aab41d52f0f88915789a42069b36820506a1839e45087d4b88a98d1e0873ecac3690243cb4216561f5421f523314188525d01052a849710252cce8a8335be55eef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block344 : Impossible (0x8004520098000000000000000000000, 0x822aa2dbf40000000000000000000000) :=
  checkBlock 7 7 11 0x41a5420e2e0ea41ca5431511e0fb150c70d418419f60243c349150c28a98cfa83272349d542792020833ea843aa567282bf44187122e4ec96730d27a834c354a834780caf53f8f54598c988697e89891e617aa0d2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block345 : Impossible (0x800452008c000000000000000000000, 0x822aa2dbf50000000000000000000000) :=
  checkBlock 8 8 14 0x26c3fa8b0511626c9522cdeed909e420d2e1b49b106a1348730d645a0c45a6c4ba84f31504186b3d9c439906754b85309594c35c4e528b129458691be2e8390512194a0a4795a0d2a1a434a0c439c49b10e349171070530a54da47c7cc4c3aa0c45cd23e4e60da751166b41a5c16e869b3cc244588b418278870de3a9ad17293e4e220e7ca2cf21d53621246d0745a0c424d614c37a2cc24a5da1e5f3134a88722a279d542f103fcc487954d20fef10f61fcdf0921305061849e5160d3212521ce2f0f041c5cdb091091b4f7050691ec1a6628323f098b829a6222f33849ee0a6b4b841cc42267f94bc41bcfe06b2e8c329458959846941c252aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block346 : Impossible (0x8004520089000000000000000000000, 0x822aa2dbf54000000000000000000000) :=
  checkBlock 8 8 13 0x284f6415160f582a2d2a0da1c52b0545c7347812e0a8f12e4243f0791f9cd1f170958990982a2cd610982a3c4860a89a54256264260a8b3fc3c479ea23cda4c48386f9891f0911e4c4def54a8436770f212839313d63626b3125ef51961e9526210b314aa84829398688f1428510a34c34a192b059884294a8f25411542a3c970d8489512a2630f84a3c4ac6deb1710987886a2b4727699c3cd243cf54252a3d408f0f31a560a8b3584a8d28b12f878a11fa950839ad2af58d98cfe83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block347 : Impossible (0x8004520088000000000000000000000, 0x822aa2dbf55000000000000000000000) :=
  checkBlock 9 12 15 0x1173b0f13c92b84838984f11093c652f98998c4292f3f847c5e664b1ea8f8f50df139486f25e2e45d133c81e5366344e5645d3125689ca61e23e89c25057e844dea43cd32907f43e5309789d42530f788fd4250a424ea0fa194d7073c87aa721bc45c8bc3e632b7ca14949da18c7982c842528b87bc4416663d62e1217aa0b4322c9989d851a1a160a20b317ac5e1e4a4970de414ae8ea52e0a9dc3c8f310c6252f5239174386310f1748443cc643ca60a1d4874b9f6570930a0c3d8214f7170f1a198c25cf130cec7c92b13031be50a59878478d225c9c954769a4f3150f24e51343a0afd0633f89587bc4ea41d150f2828857c89ca0b153acac0a61d4d73b3c8790879865a1ee8af942c5c2161a1d6561f2790ea851f2618b9643c894cf50a1e42ca14fe10f348fd3ccf4ea0558ace47690f1f4698a89dc3c43e770778ca40f30f428f114587a1636f93098c828ea3c41fcc611796985f2859883f50f9d98c3e4c32b83a5506a106f0b67d43895098bd62e8f11394a2e1e0978b9cc4392f22f33479c42ca2e3592e7d8080fa47c2445a2e284c6f9878459f487a3e02610738b8f51ecc62124c5f212cb31707aca4869f3418d98d0616420cd3210c650d3349c90a668998652097279c62f09809ad0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block348 : Impossible (0x900052008c000000000000000000000, 0x822ae2dbf40000000000000000000000) :=
  checkBlock 8 7 15 0x6f1022072937c1c2066f94a0c0e220e2d2c907819bc83949ec3b60e05937c4df222c7b0de0de59459765208b37c4c7cc0d0e7f206245061ad0307911f29a44df137ca5422c20e8b439c43b642879e4e613b3abbc46cb64ecef87a2d0647c48c247b23e7581a5c0f3150f7030978fbbcea9b07f1f2838387b0fe878987b1f2871d87308794c4c9e47c9787b0b27594c1c3ac9c246520de877cc4e0620c0f3054b881ca5227b12582841986527577a840f6711e52e20d2a41d151138392f0f45877c3cea1d49506f1ee52911061bd053d86f40c8383a2cfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block349 : Impossible (0x9000520088000000000000000000000, 0x822ae2dbf44000000000000000000000) :=
  checkBlock 8 7 14 0x7940c3bd070f2061163fa4626f908b3592e42d1b7c90910331be48490b425f25d252213037c9fd2241dcb2d083348793f90348823d23034b885a2644cfe917cbb47c8f93a5061a4e9728970972a9a48a9e4ea12243cf7290913c887a0c9174c5487843c4d22f92e88dcf4ef095319fc40c3d8f92ebbd0a4c52a610f620c779d27c9ecba1f2951ecfe9110b9c91574b965a227072062366340e0e8310308789c54418b651d0f07948832267b22641a543da15f21e48191541cc641d1307b4bc0cd3293a8f912a41a0707044e530781d1cfe9110b1253ac548ac1cd2e576a840fe8310aa18a8779d52e122a11ca4891e24543152e921394284953790722a1ecde5d48891729fe5aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block350 : Impossible (0x408000520088000000000000000000000, 0x832ae2dbf40000000000000000000000) :=
  checkBlock 7 8 12 0x1f440d2ead01f4b141a544aa860e85083a0d4225c812567556915285622b44855a4aa5c508a17ec1e767912e4c4fd4180f745428854acb54256be420e0e23f0f2b52e20d2a1d4a112a1d5fa839887511e23c929d4da837aaa425443cc297568434eb072540ea8510a434ea8383a8439875419fa9720e4bc9c8687ea0c7ea850a15a831fa974acc552e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block351 : Impossible (0x8008000520088000000000000000000000, 0x4832ae2dbf40000000000000000000000) :=
  checkBlock 9 7 16 0x245073e42b4fd0ad9488f12a6b4c62ef9999150eaa922e1e43dcee22153113aab4e69710a7e88f318790f27d152ad25a56be43abf4e6a10f218dea1233d06342cb5f222a7d2364a87b4c65af9508349b4f55490722a3da5c8a92f01568f50857e9a4117969339ebe50a3d552a525a22a7e9f622a10973c9524cdfa2a5ea4cdf295358ad0fd88a847e81b4fd28cc5eaa93a8951ea8a94a7d11588bf5628325a45e1248517444c64b5f210929ccc834b88a92e6d52812218d1e6136836a4447cc62a4344a9b54a83077c45060da7b0de6b8ba5d5225c4bc54a90f20c6611f4a59da0c1de7b968971de4b9ecfa3e4fe915084aa2aa50da4b52a4354aa907d41a8562e91293a4ad0ea22ce2a93988f1cc39a5c4b91718d4ae90c625ce61ec631ce62a9508a512e650ad908ad88a841f4d225c955693b08b9dc04ef52ca44b897508630974ce2f3108b8a88b39ced4ae91d2244f60a156c460e2846b1fa869d52e1df2d4354a45c4acb50d3f41852206b8ba84d2ad98aa506e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block352 : Impossible (0x8000520088000000000000000000000, 0x84832ae2dbf40000000000000000000000) :=
  checkBlock 8 8 13 0x21c36aa48b91720df29114aad10e22e6d54821e0640a5522e923e123037487b54b943bd522a54a3a438a94a9728a9569ac7288748881a454aed07b20d5a2144a83dd150a83245f20f207b42cccc2f912b1135907107429ec7ccc42ca9420ea544cde3bc85107aaa94f640c42a06830ef8b885989edf20c7072147ca54fe917689512e418ef3d8f93fa45d244486a948890d5296448881a552ee90f6455112293b85aa5caa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block353 : Impossible (0x8000520081400000000000000000000, 0x822aa2dbf48000000000000000000000) :=
  checkBlock 8 8 14 0x12981bd4e5072a3ce624435a3d2e13b46a2c39c5c74a1a4348d98b948888512b2d1b4859ca255d28d9889ec4446c5deaef08ba7715748953d442e4a7aba51a8910d74ac5070f1152c4968951b496a3419d2a892c6630f41889c3c3691146a0c4550643cf546a24b17488f098a5b0f4193310f9da0e1a6b72bec12e899c61e25c4e65e8f08d90c3c8782ca3d0a48497ce50f46cc5060e622d068f5884592e8bcac4acfb44a0c4a885a2e8f41c840e68f1ec9622df622c39a3cc222c18d2a6f08b7da0d130f848256531322c1ae168304ac4cce41cb141c8441847a0e161cc588732c64222612838bc3deadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block354 : Impossible (0xc000520081000000000000000000000, 0x822aa2dbf48400000000000000000000) :=
  checkBlock 9 7 14 0x911232945c23c3a8759d88d8ba5ce625c750b190cec468ea12f219d9cc968235127398c2c236631741c3c4792e4849749881a568d11a23d264b92585825d272195921819b50620c87a5c87883a0e428d39c1440e2e22450e2e9721626244a0e2e8d0da44839c5d2e29d1a91878469d48ba0c3691a917dba4254fe4683be0b253690708996a426d10740e421fc97c0e3685d1d0625c4187da54ea24b05399b48986d418485df0539a361e12720619526fb83ca4448a73a8834b6166d20e20f294983aba54e8d48bc41fc1129795a4cce0c71b45c58d243787d98d0b25705499b43f8631218291526850fd8b8533393f3fa350605f4999c45c7f4791689c3c4b92b11f214687dc2d2a09790cbc7ea3c849170f3588da3446ca442c65469165111e633f86d23c3f98d26085c3cce9558a0cd244c4991242c539a4cf2b14e4788f263098b844cac45d0e0b0f0de1fd2e0b18b89e8c258c5e1e694788b1131746a0ce6dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block355 : Impossible (0x8000520081000000000000000000000, 0x862aa2dbf48400000000000000000000) :=
  checkBlock 8 7 15 0x1b50621b174bc3c4961e43c9303fc1ce222d0382a5d5af109722422d4e69958970fe8f11e339844b898c5cf110b4292e7f4792e1e1a4970d2854187b0e30520a9321e3f87b0da691ae2e1e46d82a5d5add0937d849c1c15a114ca7f1c526970fe4988d95a7f21a56a4e0e46842cea319fc4561620f0b3fa4d420e2934bbedca11b44c1c47a3e74a0f4b22a40c8398d121fc89455264548aa4d5afb1073f845c1d4e8d20e24cad0ff07a583a8c67f07f85a4df6a11153a81fc7149ab652977890f3ec1163fa24a14b4ba08b83a9d1a11637c5446a067b0fb3fa4c3790746a9d5a252753ee16f1898fb1124bcb4418754b8838584bca65a1070b0e21ecba1cd4e25d272956bc61291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block356 : Impossible (0x8000520080000000000000000000000, 0x822aa2dbf49000000000000000000000) :=
  checkBlock 8 8 14 0x83369bb091124a4ea1da754890920c3b4ea9197c0c4a4ea4989507f21c754993e0e04a96e527520e8fa1e06224769ba754da844a50e11b29498126523c9d5364143f83fc7cf67121e7907f22cd64a6021f27f4563e1151268b0eb0324ca5f6106829d4f28711f23f053ca6c43c8193cf60e24aca47b2023992981a1cfe1847c9b5269184ab4838869fc7908fa1c973c9150933fa5e52f1093126973f83c60649a5e52fb568f11e2434751e2ed839e42b60e1268abee17490fa434870eb174bba5422b420de2910a13aa5c10b368930eaa18abc52240c819d52f274d8731291de8aba6768323624f39868632768322a619492745411f3386a2b2976bec469420872c8819648b56a36522854e9120640cc21cd224a48ba0c949224a606fb348fb74a5d4ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block357 : Impossible (0x180011200c0000000000000000000000, 0x822aa6dbf00000000000000000000000) :=
  checkBlock 8 7 13 0x42c6e88546c3410add948479e2dd434c70f1ba21e858690f0858798cae235e28321e375038d92f09e9310b43cb494c3e1a235e2ad041c2dba40c215bb0f0509bd0f6ea06838d90f07d4ba068347a9410ef156822e1e10b0f31a529b046a1424cca50a5cf156a1e1a25d0b15a08598c3cc60d2ad43e529b08522e3618435a148b1429740a943c55a876ec4c3750a23c94c353608b40b754a1424da1a40b746e90226e1a9733892ccd032070b085b765282882a3e2f2b4189690b4b5bb290318634a4d2854dc361e21421d0a21c9726d0f34c355b09061478ad21e6110d23e1e56d2c44884c35021f43ec34a697998a11023ea3c3e85d509841f51e434889f487a570940a5cf14188bc344bb7486c3c1029786c0426c34a5e1a78ab626af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block358 : Impossible (0x180041200c0000000000000000000000, 0x822ab6dbf00000000000000000000000) :=
  checkBlock 8 8 13 0xf11e2ad1062154e1f5624b23610a8f3c47899c7891e46cf133cce1e18c45e1e45e571b21ef14198485847a162e4342588f3084d91e6142c3cc612c164969741a942052e22c9752837a844350f3f33818cf73112f3512e1f50d3c53626c4b9f54b298783ea5c4350aa50c62c61a9b808252a13f92949a0449942f126d5b13045ca6663c61625c47c362e42c970a51f44d94a8594c344b94a2249320d0e8195844d0aa526c4c53643444a3d4a22485113174b8897892e1e08594a0414e24cbb29102a143bc55b0907f5090943c50c341ee2e216028f12e26c978694e660698ba5cb1202948971f5011630d8b8b11f44a8612952f1798c6c14a9714a8507b98984b18b9010fab1162a50612c62e87cc6368f3c50626c4d98c1f53645ca450a1e1f48580c349483f92b3156bc626af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block359 : Impossible (0x180001200c0000000000000000000000, 0x822af6dbf00000000000000000000000) :=
  checkBlock 8 8 15 0x1171fa3f50a8ba0c45d0a930f2489268f20af11062250b8b820cbe2448343cb5021ad051364490e630fa8347a9422a8f9584ba0436a3e662568f14a1851e1129740cb434911409111628f439f5062c49111b23e1e14a893f523330c20ba2254a858b8910fa44a5d020fa8125a4b52a5d0953eac51e78a0e62af21e21d0f4490f20d6215e50ac50a21c889f488a252e42c4565b17244438fd589272b1fa85c3d1e4548aab5e3090fd1fb0f20644a4448a951e43c4184ba1e670d22a25c7d4190f0f643a0e661f48ca4496a2b2b8186d1172c50645cb110f4599843a2e830ba9112289106b181cb44bbf6628f578879f45092626c8714258abe561232987c3626e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block360 : Impossible (0x4080011200c0000000000000000000000, 0x922aa6dbf00000000000000000000000) :=
  checkBlock 9 7 14 0x11af123c11f033a847c0d1a9700ea8f0ce418ea81389f50f4bc2423e4a4365623d0b3c48d87178a34a711a78aa51222c3e8a780906938384a61b0310d3ea4c8690d4382132b2ba0c869070320e933ea041f52681a352ef51623c91e788834488716240a0d421021f6522061b3303e97d0223c813da0d2eaf11a50857a2c47d0a9b3187a9f4959d4e581845a066f43d063d43186f81a6c43caf859628315281831a1437c0d361bd0f4195e360e5579ec46a371706d53a2c284da1ca80c44fa63085836a8562af9390f2bc7b4ba0c7a8f549e5647dcb034090111a8dc5c3a8da8b0729b48087d49dcaaf9785b2bd190ea1f4e52da1f2f2b89b12b849ea6d03eb949e395421ca5b43cc2af3d821656879f5626312e1b4973a8af5883d962af3188125ca942c2e8259ad0a49d023d5528d0fa4686342ac62e2c516831292373d7a8b12351b4244692f8dbd6564651f72c0d1ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block361 : Impossible (0x4080001200c0000000000000000000000, 0x922ab6dbf00000000000000000000000) :=
  checkBlock 9 9 14 0x5f1268921e97a5c5895a872124690910e40c80a4cfa894bbd44686720c8b448832c612a50754b88908344cb68212a8358abc52893206af15e7ea26627a8af43c5292e295072f8484ce32232af29506126832322be7a759589b0c641abe1e6d1124b883106f5112af4080df2b81a254a29415f2b8192689589f44992b81840d364ba25ea2c48952a368a8f12f8a88d43c4851aa97a846887a35ea8908a9d55b094d8ad2255ef120640cea1f43ca3cf111e232a12b8f121b0f21e4ba3cf67510d0971f43392e7b56ca4b2434f28d9888f0ea435028b13649cae63093a051649c8b0e2973aa0c12f418f90d98c0c4688190e8186841a373d0a74788f41cbc23cc222d068d93c642067d4b8889f51a0389f5069722e3612e7d23440d2e758684b8c28d08335c9d1ea9528952b44aa04970436069738840cfa8106b3ea2c1767a2072786830c0cfa8f24a940f6ad4093110338a9440ab65212e939c44ba4e509d441d424b83ac454a8186c655ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block362 : Impossible (0x20080011200c0000000000000000000000, 0x4922aa6dbf00000000000000000000000) :=
  checkBlock 8 7 13 0x434578e5879ec15a87508934ad36dd0449096ea1c83abd4281041ab52646d0d06d72a1a754dc440f621506f5548f10e986c444790f339ec7a9e2894da34819067787b20d5e4644395e834784d91947892a32dd42c3c57c4c7a84d85747bd5cb030de5783ac0d1e40d0210a8f54a0e521de8f07ab951f0307288587bd62e232e5374ea838da948690d40cde2849323c40dea26dbb291365789b8c893a6dbb0d958af2362be1a6d1424d854bd51e2848f579ec3287ac0d0240c8547a945289b1fc8f7ab750611ea526c4d95e2154a6e877a94dd8da0e1eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block363 : Impossible (0x20080001200c0000000000000000000000, 0x4922ab6dbf00000000000000000000000) :=
  checkBlock 8 7 14 0x40c5884550352a0d5e8f0a59689115e52a0d1e20c45d4b0f8dbd446bc42066f43d36579032069b20d4a1ea9524448a9443df63edea7d32821d621628752a0c2c44562e1f562a541abc2366240d4a0937d9f62a106fb7aca51e11af5226257037a9ec4ae0611e8344d52a54661a1314a5ea8d78ba443493c45ea15e3c4408812a426e86f19fca51a43e22f53d810d50c4506af222f5838869ec43529748fb036ba51e6b5789123d528321a4345794f297ac0d4ae5024d5af114313438899bd0f4d90d0fa42478a0c72a9c0ea3389327e533fbc612ad43ca50221a7f12b3fa1c41844e2a6f8690f47a6c24d0794a1e1298bc6c225294aa0443a3d06f558845d0b0f094c3d0a9b21245e328f04dcacdf13102729621bc3a95c848b23aa3d0a252f51628f54a0d4add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block364 : Impossible (0x80011200c0000000000000000000000, 0x24922aa6dbf00000000000000000000000) :=
  checkBlock 8 8 13 0x46ba494c1c578ef52c6c8d87d2c55e0fa97232a952d1c23e624a494a5ca99991b07d5794a970ef2c676a941c3c11e9b468af08f4da34fa1124698446aa44188346a3c107270fa9746a054b012b420c4d8af32ab6520af0f654a95062954d3a9b51f2512e8084b9c55a1269707d4bc045388d09e694bab50e263032066f07b81a5c37a0c4bc0440c6f4693128622e66972bab53605693cf69b0fa20c45c3e93ccaad349010d23da0d029757c3411e8d86834c348f4b840e330d1f44b90d3c9d4748e94783eba4d23ca366211b1908b46ba4548a94593653c6c2354e12e5b0d6873ea043e853c0d1a0c24ba355207d4096d03202549d28393a3d4a07d868ea9b0569a48f24e8b832c347d9da0506970438871d5067d4081b47d3d98c3685b20cfa8147a955ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block365 : Impossible (0x80401200c0000000000000000000000, 0x24922ab6dbf00000000000000000000000) :=
  checkBlock 8 8 14 0x1d48d1268f04ac0d1a40cea970fa8d91b10f0d4980fa691e6831b1fa3ea3c3483da3cf30d3a87b1268192ae910d3a895749a41ecea7946cc422d0652d2646c934d84bc6d2a12f1b12e49c350f5487d21b294080f68f54a0c504d24348f7488f54a4d1af5136479162361e21a8123e9623d521bc5388f29d171b0ef29d1621a434db192a51f433191911ea925223d2e235527b07194ba41a4a93e8349d2972a61a75419291022351e7b0693e84b85f41936692a44391f19869d420436a1a8f8c9d2a7142748875384ba3d372781a944b89525d020eb0d1033e903869ed4a07d4b98452c341855a2944b94a75868ad87ca4d212a97434869d43695a08381a1e0e18420e5a86c0d2e8107b96849c1ed0703249d61aa58c90d0e23ea95d2af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block366 : Impossible (0x80001200c0000000000000000000000, 0x24922eb6dbf00000000000000000000000) :=
  checkBlock 8 10 14 0x152a525a0754ba0dfaaf0ca25d522628387bd48795a7e875126ad4390952845a94308752252e832370357844a0c932944987d46d06977aa04212a52be1e206af12e87952f58091702fac552f512e3f4ea2131558abc45e121c4b154a95068f22a23481a5c40d2ea547828437a6e7e234509b4a94bc4c4790e0f7134ba961a1bcf508b97a94294fa650972c55e235ea0e2a924329054cbe4e750f51172754ac54a1629b152579ec3aa5c548a93387524ea94b89712781ac55ea5a3c34235ea2555e23446875509631712f8a8e258aa54a3ec17cfeb122a3a83691b172c5521d4a94ba94454da1f47f58abe8e8f4188aa9420cfaaf25296858bd43a8b13e91aa50f62c54aaf41a3e1ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block367 : Impossible (0x80011200a0400000000000000000000, 0x822aa6dbf40000000000000000000000) :=
  checkBlock 8 9 13 0x25276a4436a1612273215da8f0e642d522327a9b41b4ed399d4289dab122c368b13982c4fb037aaa51f05073729058491b11f0b7ac3c17d061ca831ca2dc7c829cb0f3986d4087c9ca1ec7cc7dda7348a8417d061ca830f64cc7c7c841be53242e370f39833c3c978f643df2a70f980a1d023d47521f0b08e43cf90ea693986911725a02f92dccc164ea83478f50b644c4c89934ca61e10a8320a419cd1ef90216531f89bb5160f539a3c2f9193d51e83039a0d1e4bc484fa42d0b1b7ac1552dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block368 : Impossible (0x80011200a0000000000000000000000, 0x822aa6dbf40400000000000000000000) :=
  checkBlock 9 8 16 0xf109aa85f24a439c9417de29725607f4287f8dc641fcc6252f90fe3d9850ef148a85da2640fe871320ff291e523257c88526494a4a9176bc4438857683f92948c941ed22214498f61cc429ed0e9178bb6961fe1ea10fa0e6698c8928873f9a448bc5da07f20eed4380ff47439329192bc5f297568284fe25c174cea142be4284990ea4ca5e56ed076a147cbc55a2b5321d41257ca15e2ad508ad1422648510af156be52e876ec4c82887a05f220c87a9c7ca0aa158887a14928419cd0a7507d958929d48590b21d028594c14415fa10f20cfe730fe87a050af96e828421e7f3ab765273048a1d2e5891787c355b09086a0de220d0f6e843506f14890f25e87a0620e961f480a3d0f6ea5c85846d03019790b4be1e858289588512e8f41c1444d1644d2e42d06dd7683c4194e6dd41a6408f86c2d0621699132973e89083fa0e52850838da65bb05548991033e89910354a3c1f4fe4c8a90a27d47c9d0b05082a1683498ed45883132265067d54b7562f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block369 : Impossible (0x8001120090000000000000000000000, 0x822aa6dbf60000000000000000000000) :=
  checkBlock 9 8 16 0xa514a42616ad15e1cc8b2144786d11e8598c6d4aed13623c89a2d4a8d07b7e847bf4f503be36837aa96161cc9b053c250afd7cc3c578930a93e91a8f435ea11a990fe9307f398459cc8586873132949f42427322d1b0d5484692b194fa7f49a0c075399f532af83847c25f221e6311f2b1450ed47bd657031164284590a733d61e8d11e4241f4e68d4587d23242a344451a41cf53e87a9f4194e68d47c6d521cc8b1da3ea3d5e8352c144655a7c8ad7681cd0ef98490d1da871f2828f956c247c91b76839a9d0f1d40eb2736a0e0aa54283e8731b525418399b5daa557a843993224c9906556a1df22b5da0949f4e647a641d48591e7d4c84692b3ea0d27051264c84ae0a6126506ed7a8832520fe838388f24c30a0e360e6185071b87bd486a1e5285529626f907d7a839a9d4a44c89c6c46c34ce20ef50e6a541847cdf1314b1b56bb516025273419f5324a439a0d1a0e68347bd44188347a944692120e4587f95a0c399260fe8f0fa479ce1e234234fe8f11e4c9f5071b7ac15523d46f0f50e67d4c849cae63236939cd372b08698e5e4844788f39c6deb0f07d528750ea734d8a50fa735087d08b3a8faa547a0c29452c4e1e1f447a84a541be44147d5088b22e45a3c8b9167352bb55edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block370 : Impossible (0x8401120084000000000000000000000, 0x822aa6dbf70000000000000000000000) :=
  checkBlock 9 8 14 0xe5057ccce6a50579cd4b070977289752a0f272620e66f528af41d2e0e68d50c4c142af8381ccb72910b4da8445a0d4b1b09397848b955e1424babc949294b8439a50a46d0725dca9193c3417d0a0d653a15f241c13c2f9fd427b1423c88d42be69611b071424c8a142be4de2771f1fc42a3428f3142be52e4bd0342c3f9264184c90e5b216832fc1c40c990fe86a4e5e10f0d10e8546a5c21cf64b83da0e1430732a365212e874a41ec32a1e52f99286f14224d2e871f21cd0e8d42c4d222170322608fa165f31819ec4c8792350a08b8fa1626f908b9988fcbe060f72589a5d360f6912644c92e7507b488ec1429d9ecf98993c264754b9f220e0e144991f28789a2d5ef108d90845c7c8f84c89946c7d1673948f910b4990b3f8f94bcfc4289746a2de23c446cde21d290ea970ea6f50c4d36137131134d9071b11750827a84de1663e732520e71f10747e52429be268b23e839218b89591641c1c5087cc9450c1c21d434f37a3f1394a5d4a46c3c4734389922c0a57cca4e6132f978a1e961d418516a508b8f917509cc5088b4cbc4de1d43a88b4c9ac3aa84294f9949e3254bc4c3e63620c7cc4de2296321a445a64a112e4188322ce6a594c1d5edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block371 : Impossible (0x8001120084000000000000000000000, 0x826aa6dbf70000000000000000000000) :=
  checkBlock 9 8 14 0x8707b234c2a508d32a652907d32936194469f40e6e53eabd330d040cfe9739810346b96521ca3acc61a974d89b03a9ec72ca50d34a5d5e07b3491394a5c4181a4f697234e6e552c644188b0d2970a523662e5998e511aa58dc3c9a9fa72836abce54c8e55291b39427e8d428a157c36324c4778e6a50ef52c6e1e02a9cd43091314d8578484c6329b4687352821e7350c241ce1ea52ca14a911952c6dba136dd78c2c244a18694a08b0d1254394a97849171324a50a22e8584846ca4234a13f897234e2991165388d94a16270d8788195f2509891a7f43824cfe8722c11f37a460610a8b27b0343ca64b137881a50a5787352c3c43c34a950b0b0d228446932659a826d0a699289912e429a54b1308742841a5c39a154b09053a350a14249532735788b22e85529350fe2164b2907350a4a9989c6c8595e08d3fa1c5091657a532589bc5baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block372 : Impossible (0x8001120081000000000000000000000, 0x822aa6dbf74000000000000000000000) :=
  checkBlock 9 9 14 0x47839929879f52eaf0453e87d0fa8f4b87d033bbc1192285133cc5de7341c6ca68e993a3d1aa50e56e88f03fca48f72b75ea2855e252f5818dd3c478cfc7a8996e9fc52abe2608ca3dba3955e11e8d11add0dd47a95ea73878f10eaaf23210b196ea9452896a6a77a963643443d29429074c844cd5d28d78847bf44fc8f0d26b42ca411ee54ace64acfe9922e264395326f9491ea56ebd5070b0c64052f8d90312e8f11e8308f41c6e4e0734c9f44460f0d1164bd1e4493243483368435ca993eb7418e5ea51061f52e1f41c51e10d4cca4fae520dba12e8f20c42d071b52c9d5e08385a943e89320d1b07097a14a52364211b2142d06dd08b529016e90f15e3761e81a0e1622c1cd1e9302f96481a3d0a40d328311e3f86ea661e215261cc90c048b419ad1b1b045a342147346a4e0e097cae06991034ca352f0d10642ce641e1a40c45a0622cd67346bc5eb05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block373 : Impossible (0x8001120088400000000000000000000, 0x822aa6dbf75000000000000000000000) :=
  checkBlock 8 8 16 0x2047507d95a2436a160ef47810eef47c2cda1b483a2cd27312223cd32776917085a3ce6e5879171f28b06b3d9f242e4e8f1168982a0c76901222e543c3d8ea204997283d9d44cb96530539841d17769ec1df07465da21df23b4d2730fa7c8f92227d82a0506202811053abb40ea6d1f6823d9f23e47ca660a414e5769cc7c87b3e60a414445192cccdda8347a5c8c8264e67d12e83843a047d4641f4f7073991ee503ec1e8a1b63283829170c70524e42c85c5c7ca16ef398858f6749b51e8310e1070b47a4441e0a4151ee576a844584cccd1b8087d728449cc39917332b80c27d1ea754798e5e22450b942e88350ca425cea4487550a3cf608941c6c3e9121f4459131b8783ec4c4c9131b808459a443a25067310645c45917809174196e668f7c825e268b1164798c39ce41ce6222c7b828459cc509171b83a0ddadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block374 : Impossible (0x8001120080408000000000000000000, 0x822aa6dbf7d000000000000000000000) :=
  checkBlock 9 9 14 0x76a0b2b45c46932508992849122248a34bf1f0ae376124c87523e81c15361ba2270710f2576965426f08d30a3213b43c1c72c5ddaef21e8190f28487a0c3d51f3e89b46c0e0a12b429f441b75f21d4a109b2851995c4c7ac0c41d1977a0dda3b44389976b75032061ec3dc4d0376a8410eed77916833290712239488c14fa06992be5ba395033e4729034d887245426f222728878cbbdda590ea72a1e41876964de4ecf91ca8cbb5de8b39ca43be5a8193b40d3643c3dcb5060e70f21e832021ed424dc4df2117010de2347b8f92b1bd360752dcace5509cc8c8e58fc0c41d426ea0c8789596c4acb67aa6c95a84e643d063947a8998f9f44da36072982a043a8f64c8939b43a9f5062360625f0f11787c25f20814688b45dbb0110f45ca49587b1f299a192b22c45ca6667307d1d5023e5161acf98ba0c426428f8e5468f53e472a365303828829d43962225733829cc466224ae0a23311414da2227345a0c8fa527ac0dda8f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block375 : Impossible (0x8001120080401000000000000000000, 0x822aa6dbf7d008000000000000000000) :=
  checkBlock 6 6 10 0x21ce693bb417499399f30f0429d273768f5878ed53a3445c3bcf67ca1c7c9071b11721e168f10e1de8739839a9e3647c65daa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block376 : Impossible (0x8001120080400000000000000000000, 0x822aa6dbf7d009000000000000000000) :=
  checkBlock 9 8 17 0x47841ca4419cc8f4691b1cb0749c3791b95c4d42ed046c6d063d5cb0f1124788f11ef58190f2643e4be3790f2bc6c859ca8785f369cc3e62e3d6061d6568f41847c0c43d061eb0320c43c838b9ad1e590d61ad1e1ca8f26e0617ce68146820e42879cc3a907251ca1d4e539c7c394e7071ca8f8859cc75031c6cb6e525683478e52570b2568dad8729cc8383c9c20cfa4ac839e91f2064ad073d7cc25430508f41a2621e8f13641840cac95c961f298492921e7309497c8f2ca0dea23c47a0c83c85197283d936812168f03da9d0221e6b47c5c10f40a6d321cb27047c047597a6cae10f4da04f6632162849b1427529cb64cc3da9e3e1ecde08d7ac6e1e10b27ccd1e730ae42ce539a1e4785723cc6838284399c3991e83117265070b106216693984198e3618d1747c3c508818b8a1949014383ec050f4dc4c4d87b26d0223f053986f1cc8f4184088320b332d841cae172987c25f225689a6c37a0c17d361f45722e319bd071b13220e0e42c1d4b641a844c84f509bc29cdf1f959cc18cde18d068f76b7436a1e26c730e70f469131324d96c40626877c87312139a0d1325629c949ea1be267510a8383b75da3746ec3c3d90f1cd1b3308146a0c9e887be5ba41c246e88d418751363a9068f81bd60a8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block377 : Impossible (0x8001120080100000000000000000000, 0x822aa6dbf75400000000000000000000) :=
  checkBlock 9 7 16 0xfa4889b0f6919aa348395ee50733a8929d6123f426e5678841a3ca19cc39a1e8184ca50add22622f0944d0a21a85a1e8510d42d0f42a0c21c0e68737a1443a5c1750a25d372b3384da161f1324a0b685a2e672521ce568321a1f45d94c3d0b0908f418faaf6ebe44b92f1ca8f1ca4bcea976e945031ca61e0339cd0a810fa039c94c2754b8831069b0833f9cd0b2995b76120f61cd027d0fa485330d13226c97998634784a4c27b3987f4347c9cc1d4c68f4188f1330d72b755f051d241c8388d98b95fa4bcfd11a869b44387321a933aa5c07349d0637078c93510e24d2f2512583a1642c23cda4bc368e857881fcf62347f39a1c429174b8eb2b10732846c5c83c6e324941850e21ce61bc4a4de1d44ba1cff473da15e29189847b7477a0c2366a8282d906734bdbb2b21ae50ea0f6750eafd0c611f0d3a925235e285988857ca4439441a161a818f110d9d9d64e1bc1d4e72b0de3aa4626974d88f3bc414e6319bc3da5c82878cc43bc6d85a3cea1ccfa8312e25c4ba3c278c6f13aa4483a0a233058693112e7547b955eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block378 : Impossible (0x8001120080000000000000000000000, 0x822aa6dbf75500000000000000000000) :=
  checkBlock 9 11 15 0x4186f24477a0c41c3420e8348881a0cfe21a751369136a35e20da6b0ea7d2068d0ea4695e0e6429f445896c3d2b3fc35060429f4fe8349c1c8690e2567311f011d48190a833e83a875369cd0346a5e0af508d11a6548885abc40cde4bbd40fb297acac22dea8382845897c350b9cabc830654584bc344bcda9b0de4ba3cea0f936a9c318da7ca6d0a9178bb44160e3d42867d43ced0da11f2bcacfb0539abd2ee523e4ac08725c3602851d4fa3e4e508385889be449cbe1a5f20a3c48309f137cc3c23dda3b6268b4d841c9c8d8de4a6567321ef11e292849b948194a1407f39a163626c8d846c6e1e7310a4ba4cea24c24e8a9743c50d0b1b8088d87f879ac4ae527d11622cfe8f41c144590a22c4da16361bc974788520e8b41bb5ea2024bd177293c7284393647c043f91ee52dc9c4791611625cfb0d29ccc1d425343729f61a46c7a91e3d4ea1178d845448973ac9cfb010633e88f8bb96827320a80be426c8f3191625dea1eb2f9cbb55edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block379 : Impossible (0x8404120088000000000000000000000, 0x822ab6dbf40000000000000000000000) :=
  checkBlock 8 7 15 0x21a57045a3c7399a94348ca0c23c98e3647823cdaf50e63d65f394c88f50c548a8f23484acc43f9a53250bc47a8d21a47906397889a0a141a60e7a9f6658d897c147aa431708cc8517978f234c551e1121fd0b150ff077891520e868850d315478850d3250f242c35077898c0d28f8a90d10a908698aa3e8f17509214341f2a135a3c3586b20e7344ce54a23c479a4328e622e509ce2a6d125509e562831360ea695088995c41c6d2a2644a8953484aa0c738ac6cf22950520a0f72189834a54ca037c4e42a5024a9642a139ca4459f23e49b1f2a13989506f1ad2b1722d071b428133293988b41c549d8a122d07071192644c92a4852e4a44ac8517532b89708594a84f62545084ca2cde7f7cc4de2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block380 : Impossible (0x18004120088000000000000000000000, 0x826ab6dbf40000000000000000000000) :=
  checkBlock 8 8 14 0x43452843a1542630a52850a10ea17e9cc9587ea3c52a2c868a145ce72b99c3c4c88688b914e73304c9cc9799a950b010d2479e2214f10957e9a54246c7322e80a3c39a254a1f4478a11f4e6fd58a0c4c94a08531c342161a2162e73508a126c1427b429057ecce1e46c0f2998d84ca84fe73569252c4ad25431a1a294479862e11e630e647a361748f30c5e5a8523625439a84fe0fa7358bf45692af141cc43f94a08928a873095aa5398528a5a99cd064ac41a3c39839cae1e0f68f41a8445c22e528b9ce1e1c43986b41c5c41c150aa514aad99c244c897043a5cfa44c254a085869143f4e687509334d4254a584845a55e3290184c685509324254a598784ca96024247ec6c4aa1ef1132509fd5b13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block381 : Impossible (0x8004120088000020000000000000000, 0x926ab6dbf40000000000000000000000) :=
  checkBlock 7 8 14 0xa50a51cd12a10738d83ea2c8952aa44a9424b83d4ba951f6a12950a224f522e3ed12a5548a12a61a22e7da54a532823944a510a84a841fe36a90ca508f542484a84a9294d6395093ac5d1f2f044a9552284a9868849ac849d4a50a535aa51e7b1121f43ea84f28a88b942730f28f7e81f54a8b0fd8da544a87b3e88b52a3d52b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block382 : Impossible (0x8004120088000000000000000000000, 0x926ab6dbf40000020000000000000000) :=
  checkBlock 9 10 17 0xf2950da990ca479fd0909522d521f4072a29848597942284f7091217aaa51e262a986c3c1e532528b10fe9921a8f54c044a9322b8a1116a90fa4587d3fa661a47c1ece2a507b0f67152c643f87552a6487aa51ee51ca5488921e631121caa510aa11124baa6532b3d87d3f44c91f4787f23e3612c3e952990991bcfa9b95c3c3a87d4c88923d5301589291361fcfae50fa1c61aa91caa11ca12ea922e52ad0a9808992a5211421f5327f72d0421e127288f0fee55485087f54ca55a21e56c24908e21c632e521e72aa54a7b10f21e43cf2998a88921e8f54ac6867322e808997292107b56cbc728a9232e5a08a512e7daa4f658a2e521422328b51445a9532e514a1c5622c64e22c52a3c7f72aa61a0fe4baa490a2c4c8fb1f5526504587f3ea65ca0e2e52c41fce53ea65530d2987d1ca1f49754ca41f532132e554c34296020ca22c7f83a6493ca4508a55490720f3b4cc35cb41112214e515a8b15a72aa652284a9869ec465fa2248f54ac4e733 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block383 : Impossible (0x8440120088000000000000000000000, 0x822af6dbf40000000000000000000000) :=
  checkBlock 9 8 13 0x10320a091429a5f6651f681a5c06d7d9a50645c94c0d2e8f08cc844b95e6212e85c65220b6630a2831230710a81a5cd2f11037d847cc695122286952dc9de20cafb0fef1839050e61d51f034ba643f48a83ac952af13489990b170ea42c34f10978b9112161a10f2f78c9e323c47d8fb3fc9c1f61a21c7f78c1c36a06974ca844b88189982a5c8c8d2831074ca84e640c971178c90a10b1934885c6412632693aa0c1066d242858c90b3ec1cc319ae428521d32a1868871ec850857d9a48587b7d8fb349d43ec691169907b7da46069702667b8890b42c5c9387542c36320da730c6859d532a147a944a92e28491142284b220cd2850853992e41c9e1a12e5289712ea53dca4a1035a2cca15cfa99828971278a86940d2e6508b99850ccc50a0cd642c41a070708540d427b3fc35f614222d32731223d89145a0c488509ed073fc0de2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block384 : Impossible (0x8040120088000000000000000000000, 0x826af6dbf40000000000000000000000) :=
  checkBlock 9 9 14 0x3f4434eaa912a26d02ad0f62b6020a93dc34eaa50fa8a840a6d5a1ec8f54894a2c36a3c3e9d54b0f21a47e1e2945295a1d486a94ad36c64549320da3ea9445cf6ada2c3c3bd4a1d497a2c5295b178c8a51cc8ba3e1e83a18e908f5295a3ac66069720e1f4569fd021326d8a8c215a21d4a07b36a951e611fa0db392a61a758c84b8ea15a6907545d2e7b0da8f30d161ea10fb50877a64528f137a1ea13989520e8110f77c442861a205de0a186beceaa5418a543452a0c20e0ef1106fb9383a54b1708108112a8f35a962efb22a4087f41d32f17ac2c206574b81f4f61ee2a9b25d5a15a810fa21f453d86156a5c819160f685a041de81a061675419254a25d291fa12a49408851d61aa128a12b29284508a13da0662ad08112e6d142ad3d84192e711065d10640c9730ab65245d271270e66d41a04a110a49ce2509d61aa58c8ef11e2854a09752c64e74311621b0750ccc25e1a3c486c1c81a5caa217070e6973e903206970daa10c681cbc11986a84e70b529d43991e788859ce0e7f4c85d12aad12a20c7b3ec549721e11641a565a1cc970ea833ea94458974c89711e83083428e31952841a94419433343cea0a1989ec4c8eb073fc348f90d25ead21a758785d28643607313fbc55305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block385 : Impossible (0x8100120088000000000000000000000, 0x822ef6dbf40000000000000000000000) :=
  checkBlock 7 8 12 0xb141bec2c49987c44508a111efb48bb423d6243c970c64650f12f3141a3df20b141becf10419f61f117a84b858cc6321538ba4f151fa977da3c127aac54d23e49712e41c6441bec319fd1e9176a543e48abb4769278aa130d03b6870d8aac41098b9b436ac61aa9419222c4f94a4419de20cef88a3c98bd448c361e04ec85cc6226d2c5068f022b17479b50608f8ba0e16f522a0d2831428f48bb5f6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block386 : Impossible (0x840012008c000000000000000000000, 0x823ef6dbf40000000000000000000000) :=
  checkBlock 8 7 14 0x8b41c9c50c4c294ef4287ca2d2e3f47ec9c428e6a1142f98983acc4ef1f28b41c6c22e2a4881254a7320d0a4544b906851069193c343d8194ae994b87907986cc50a3bc8dc64850f646636798a91b7ec1425c8b899191214b943134288b07f459ec456424549734a144b94a34a44ca2529722c52c0c7e8fd122694b891528a506935897a54969732a0e3622a7b1131326b90a5c3a8f2348834154a2951550a14858214b2a13da461afb1f2048a84973dc4c4b932732c87f0fe3aa0d2a1ec42a843fa5408594c4cf63fa44761cc4ecf6245f3132784547b909cc484a27ca0c9083fa65f60654cc852e10e913d895245f313458419364a5221232983822e632f4b9bc3c92950885489ec41c97978a123e793d9d41f26f488949ecf9508a1a19fe06f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block387 : Impossible (0x8400120088001000000000000000000, 0x823ef6dbf44000000000000000000000) :=
  checkBlock 8 8 13 0x870819ed1ea510e8914a12e52ca452a24319963603da964a18d0af90f67f2251ea106d8d8438c66d4794a21c479a447a9486a26754b9151062946531c6c4552742c341d5fa18c124c6834285298c1fcc68393a3d4319089041c0d4a550ea979784495489a069712b5534829444824a254a6581a2c1a52a528970a537a262e25c22ef525a240df398184b4aa94ca838d8a11427f86885bbc8b14214b2f1e517030438d26d25d2a17cfe8347bec7d92e4553642c7b0f6632521a4891ee8725508948831edf21bc7b448893a841d133dc0c838833d8872267b8c83d985f263a3a850a129908ea691033f90341c1c85a0689be47c8d23aa5c1bd0e3a889931819bc2160643a5e3e25b0322c21e06837da252af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block388 : Impossible (0x8400120088000000000000000000000, 0x823ef6dbf44001000000000000000000) :=
  checkBlock 9 8 16 0x6f25c3491b50bf477a868188ca85fb0512e4487f4a889c0c839fd42f1073528fd14c1b5ea1b54a4c847a950b037d844a5e40e169978ce43edea349052421d6727912e18c69a0a141f6694b91942bf442e0a34844c15ea0d29725ef57d996364147ed043a9191e47d8793f9eb032887910a7d9a4db153e48b8fd7d8fd3aa5d1e1258a9a43c8694b8693ed132120e7c8f93ec328517dc1caa113411121e51f15989fde21a434a3c8591efd07b92bc4828e67d0977e8f91a51e1fde2951033f60e2328586885242778690d286c2e2a6d398791b4fd07ecc6821e62a851198a8d22530522a9988585c66629547841d0a7b0ea83c0de3475090b28410e332ca5c3e54315107a0898c661a4142886f85a84e618c45e4269092a11d51e1f68f1f64b8e618d1e6b2267285528144349f28547a5422c93c561a0c68f42a9423d2a2148952c14448f5328349448547881a548ac34869128552bec29512868416062262a6d398630d27ca54a547a856283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block389 : Impossible (0x8000120088000000000000000000000, 0x827ef6dbf40000000000000000000000) :=
  checkBlock 9 8 15 0x3c478aa4478635092f2b078a662a42440a143e52f2999c3c16225df23cc25022a41e442d0c1b687098ac2c40a6242e124c50935be4b147898c3d2d3e48aa5b0b78a0c3ecea588832a41f65f41ac51e22441ac5f23e43a96223c85047c5c9697245f3330a98784ba05f63ec4dc6cd223c44c6d6223c47ac60a43c9721e4ba0422f3d999628f7ca0d2afd1622a446e163f56295888992552e26420e8141a55e22a487a542a68681a5c0ea7d3c55225243de30b2c52a8382bd40fba18b195a3d0608ba3cdb098890f122a10a13691245cb147a0df21d454c2c85c6c8da5dea284890e2509ec3894221d06f90752847c9628384a0443c80cb41ecea7d4b942214888653eaa507290359cc3ec041c438c24f6754b942216a910a5d07b3e68a6d2320db0b849d442ac5068f82a941cd4a2a487c247d84bc254b158889709b408a9102851424ba965228503789ec838735289b285e30b829090ca87c548abf41e31584c2c54a2a3f41ce124289754ca487a06f13d82854b0920ef185c14eaad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block390 : Impossible (0x408000120081000000000000000000000, 0x822ab6dbf48000000000000000000000) :=
  checkBlock 9 8 16 0x11525cad1068f1cc4781661e419fc3f83fa161e56974e6dd0a125c8ac2ceaf107d2568d41e4212141a1e6d10720f019092587a35e210b5881ce5685849fc4a8fb1068f083479f49558841cbc3ec733fa350b210992c4469b442c8d24ab12f8e67f4184c8b34684791b25589ce1e071589fe520fe8d4a60210a8321e166831ccfe0ff0142a340fe8d92841a3c9508f419f4e2b190c6dbaf511a23519398f50485124b9f48d39cae06214888459ad0a8912e4a8f542cea0ae8b589f41eb218889891e592c50a8d419031de8da1a98a0c4a92f3bc97c6cfa23e1a434ea1cc39a3c4350a47cef398ef479ad1b330e63bc80c6d0d236869d5060ea46ace630f72825d1e7b11e630718c9cc22d1e319193984790f46a2d061072f25f0f599ac15cc643ce64bd0f25e7108b358e68541a24878fb20c950b3809068f38ac42c4c625c4ba0e5e116e520d2a9390f12e5988546887a3c979f69288f38a0d63217ac6c39499c860243c31906e511a4a5cb0197921276235670f29a59b96623942cd1b2193849ce28f16649e4a8d58c35baa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block391 : Impossible (0x8000120081000000000000000000000, 0x4822ab6dbf48000000000000000000000) :=
  checkBlock 9 11 14 0x87ab484a94295061fa6b12e1632152a0e36f51628790929452acc90c5c22a835282c4ca833ec3dea2961ae907ea0c39ace364343088393a343893b4b8f54b450636478e6973e859cc51b46c3d4ae51155090f8887da0d4a111222a58da0c94bc5ea234879f6a516620c46acdf6f5434262166919aa35eaf1748838ad15a7f4cbc410649bc60e11b290434ca5f49a6566fb073468ef3ed060d68f93a944c846932b38d846acc1fe530d0fa5288d265668f7d84187f42a649a87da1448d0c53835a14feb394a35e2f57284c9fd0910f92843d1298c6dfa20cf106b42b965212b3fa0c1ce3678c3c43d664551e455e220c0e66f279fe52e54c8399fc4ca524a88f7e846acc3f51a8f11e9911a95ca4fe831061327d598b38dc3d62f5073394de2ce1e4647aa648c9331721258acc7ab951e1cc39a64329bc1be530f232909ca424f5394e68f2563986b43dea8910f8da1a2341eb0f59a3ce6b141a95bb0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block392 : Impossible (0x8040120080001000000000000000000, 0x822ab6dbf49000000000000000000000) :=
  checkBlock 8 9 14 0x2843a5427320c52886856a3459a660e83788830a183a4c7884a5270d978f110d3c652ad3f8a547acdf7271328d84348f8a8434ca9359a6423566a57d87b0da1b53611e379065d234fe40cb3538b33ec59a0d269978bd44791b23c56c363223e86cede240c9729c4288384bcbde3250fe438ea46a143483688f3aa0f418dbf632a125207f34a0d2e1168d11b297886908d28526234872d9174197c3490d4688b9a50623517083c34d28749a5e32ad01fd0a6914e83a3423cfe11b34c3526978c89342d0712620d1e977d90d23c81a16a721a42df64187d906932f94d36c54858a711aad868fb8cc1c3988311f033f8fb1066949a5de299938990a120c9a838a10a159a9e1a20e7329d5a0635087583c6c4b9068f12e2854f0d93c6425b2912731967194788c96650c344b9428f3abed4aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block393 : Impossible (0x8040120080008000000000000000000, 0x822ab6dbf49001000000000000000000) :=
  checkBlock 9 8 13 0x3f4daa107b43ce6ad0d2810ef8187356a3481881878fd1fa7b11b308fd3cc3d42750fa0db030e681ab51a1e2790fd8c88f0e63f47e9851e7b3ca84eb0520a7783cc14ef5688ba848dbbd061e222e7b509b456c9e06ed1d225e7d2028d4cbd441cf6504d62b46d4c82b5426121a93a366d8c826676ef0ad3a5de46d193a4da23c754cd0e1e43c8784cc3e36ef0da1f46d27721779cc868da8f0da1427d879d506056a84c31907323c87272758c9b606073309c430ab43d8ef444428779eceb2f419311d606590c22b483223032c823d1b0321b2193c644591e11f433987d1ac4361e8340c9da072f3aa660a2851720b451114ca0a8c9b446e3211a57276ef82c843ea5e265de45c36a84991059d9191c4daef3984850a59119429a435875368fb90c9d1e831072c88f3487d9c4398ea5911e69116414ea99938fb1a422d1e414ea9936c0ddaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block394 : Impossible (0x8040120080000000000000000000000, 0x822ab6dbf49009000000000000000000) :=
  checkBlock 8 10 16 0x2b439874a3e4e24e36c34ea14e610ad8fc9d1aa508d3688d568830b346a65ea0e634cec3e9d420d021d33b184e68d52c3c1bd5a1e24a55a4c95e2a0ea23281569325710d87a35ba08fc9c9242a04a7206206491ba854095c819271159395d072f15a254596e9ec2066156810a8390966571272da04b28d22223416d1a8156881a14418f60b66146ab499a86dd9488f4bc4d90e8186831a3cdd1293ee3e8d93c6423dba10a839d86f20c41c9cea10d0c7272ba0e5e9952c141e43c9bde220cf12b447c9e2a2cc9b12147c9c2b8599a4e60e71f93a344791a1663a90a83059ab4852ba34b2266610369bce623d0b0d0e641c9e3210a93a0d33052064542428337c36762071f0d28f93bed4aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block395 : Impossible (0x8000120080000000000000000000000, 0x822eb6dbf49000000000000000000000) :=
  checkBlock 8 8 13 0x13387a542670f4d91526c8a9ed5b0910f4cbd421e40a6c25f3382ab6122848f925498950939fc94fead15a106a10932ce3e2548589ab50f0908343d2a5691343a6dbaf90f609e214767f23e2664215479264fe8d0be49895154fef95683f9a44988f349d48d0d20e64ed2624e5e759287542a8440c99119439329397839a067f24d1aad08d0beb34c8930fe7b0d2438753da541fd0e3a966855082cd2546ca44690a22af90ca8d0e64fdf22145946a1c767f0877c9254689f995329356c4d222066f04bd293ac0d231f097c0c8548a844be061ec5723642117332072f0759791b272d88d48ab536ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block396 : Impossible (0x8040520100002000000000000000000, 0x822aa2dbe80000000000000000000000) :=
  checkBlock 9 8 16 0x38ab49193c340574cbbc3f9531f8a8429c4a91232786cbc3be2a52bb4133157788910a15b0b256242949f448492ad85bbc1a44be567d77cc62a6f51851c2c8a9272166f21a8aa0e0e7f1068a9128f548fd152779217e81a6428fbf42f9318fbbcfa256fd04c9f62a98bbd0aa323e37a4e1328b0fa1f48b38cac1a4e247d333b77847cbf1b10e389333b3f8ef51ab52f051221950503ad060b075488695aa91320ef429526594a8c7ec1e1629418e163bd122171510b455dea5378f2a3438ef1e41070d9491582aa51e15243ab44043f90d5488a99533290caed56a44fd1fa5491b77a8d2efb0a93ec3492254a5c34a961a12297136a580895bbc3bc87484fa2423ed229756c044590710e48902973f834a5c3c8eb4154c365e15b2721aa9051a1e628da24909027d9de0ea7f54c1c83830bf445a1cd23f41850e7d40834cc47d2a434a62fd44a5e0a1fca90fa2a5fa890d290a9616b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block397 : Impossible (0x8040520100000000000000000000000, 0x822aa2dbe80002000000000000000000) :=
  checkBlock 8 8 12 0x16aa31520833ecbea55aa3c2456aaf14628d1e5784d9cca34b8af25c51bbc51a6d3228c21aa97d8612a56a8f0549ad4697529bc5a844c1490ad425a82c5476a0d327f5188a94a8306f44c1452ad494a2afb031a956b274782429983c14b557c2c23eef3f62e26d064344d8779fb1776cad4623e7f22aef076c7d37178181be2a26d12a30de42c832660eaf0fd4a86f5689b4189b23e215373b518ef20606978281cdde2067f039c7cfeef56a5c8a9fa3b49cc5c989318bbbd124549723efd098bbe3f2f1122266f8ac2cfea37d8869038b98c8bbbc90c2c294ef81a5c778fd0818f9fd2ea312e3c8ea14b1f1b44b91337bf5129b1461c4819fe0e1df034babd6a87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block398 : Impossible (0x8400520100000000000000000000000, 0x822ea2dbe80000000000000000000000) :=
  checkBlock 7 9 12 0xf5122454245df1729662098cad121126d4d832912ef48c5e3e870fd4894a93040dde9143abc3f4a508fc55de878b84381628736cc62b0b0b1859151131743bf50621c43a2d5a12e4c9bc77a4c3bd2e42d0d10632a04da42c77a5d260da6344a1d22fb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block399 : Impossible (0x8000520100000000000000000000000, 0x826ea2dbe80000000000000000000000) :=
  checkBlock 9 9 14 0x45c25b0b4290b12b8bbf5f22028510b2fa662a24c22c95a1d62ad1014390149a24f30515a26e85c552614a17d2622f0f246626f4791111144c5c24f178a893c5dfb010897ea448894a24449d626d8aab50efb0fa7d915225221e55a04cc560a7d0fa9110148ab52611e6d2944c9ac48901829f64043ecda8144a1e2e9708914af514a9739823e1ef551887a3616038ab623291fafb22a454448a32f9bc979587d9bd0711f90a2a069909951a9756c1526a908744507828569cc5687d2b60b174babc2026d4b9011ad4a2430126caf202a33187f0f94294aa30a53184dbe45298c87a8e628f20a244a37cabe161364bc843395e4d98c2b4888a58f835a950b014b88f4da17030894b88acf425e7a7d8813ed13178090325c36c550b56a8d0e4451522a45622a910b20a7cc551e28c9b08f8a8ea873792f2b11525df29122a7c825d0e7d20e1f62a7988846c45f63e47ca8c448f9204fa46a5e0b010878888fd243b877858be7d8288a92712185c560a7d83843c4488a422426122a9088e3b9a48d3ec152e44488a5c1d4b221ca4c14fb157cab526b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block400 : Impossible (0x8004520050000000000000000000000, 0x822aa2dbf80000000000000000000000) :=
  checkBlock 7 7 12 0x24c286168090151a1c8b84c62a6f858895387924f29262fd206898989bca795c54ea0671fe2a692a5061128f040cb72f25a1c3f86f8bc4e029b0879072f07b499a65220d27548a749c45e4e10f27a2843c9e6a8980a945290322a38a0c93915106a33cc065e4044190320d360fa9b80d241dc52c9cc620c93c0452a74e244d274dca62eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block401 : Impossible (0x8004520040002000000000000000000, 0x822aa2dbf90000000000000000000000) :=
  checkBlock 8 7 13 0x214979fe53150ea4ae530d08548833a1cde1e2429d4ff0b091122858681fd228510a5087f8dbc616f90489dc4898c20cad34ca62a22a20e52698689123c4798e16a91223f49b3a8a31d43ba6e524c47ca6c318f11e478be4ea91136ad8584d9d4ad136891464d8a110a78a4b3f3f895bf456a6e76f9091112670f2a31364895a69378793e4911f2ad3fc2d0f131122b55217c8f10e21d2e898918fbf5f210e971153ac04408349028748ab44788507553a46622455a9b15a10a22aad3b8418d2654bcec1dd4e6348aa65e0fe9b2a4205064d8de21c439bd4f2b0832784288992898cfc78cbe2a4f538f10ee9b07731aa4fe9110e26c48a1cde21c7513648bc4a93fab6170921a44e022442152287091439bc42a3e162249d112854d891106690694bc2552a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block402 : Impossible (0x8004520040000080000000000000000, 0x822aa2dbf90002000000000000000000) :=
  checkBlock 9 8 16 0x2a8895398c3c512205174bc0c5683e4fead85c4c25d127c81230328e867f14e4b85392f21808a356c9e5e2441e26348a9c2b5034e912a385822d5aa306348a9cba25c5190128e067f0977ec5c1e263539470b3784b9d44b848a1b01146ad3f89727501146ad93cbc4b897a9c979384ecb5fb170830fe9d5186328d4f0b40c247893a518378fe16c789be571321a8990d42e13033a84ea8425a1a4b88937c250607f25cfb091038b886c265e24f033f884c9c84c54a3c5d3a790963f9133790947a26021033cc244e90322681c2cfe14628e168bc24df434c43c87f349e242c3ac4df2a156a6c1472944c23e4e4d92794c5d1249c44a0c2253622431c9d2225c9b2530d80cbc4052e404253014798e4e24e894dc5c11325418a748c2e124bc5388347c2c11f0328d129b7ca945188331897106a5388f112244ceafd7c8a310d48a03030f227506435150f284c9d226306b212754885320d2e20709529c4215221a44955b0949e067f979031018a9094ac52c064e630a512e759483aa449712780a96127109741a260c69112e8334bf62eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block403 : Impossible (0x8004520040000000000000000000000, 0x822aa2dbf90002080000000000000000) :=
  checkBlock 8 8 13 0x9722606793a9cc69112780840a4e3ee07012b9350e2a92129d418891f287a054e23c8311f0111e11f0114e4ea464f093e55e1ad032bc974d44ba6c8988925e12a937a9412731a9d2227620d22a906328c9130842a0c1dd460a331986630f9dbe481831a2e4ea0d22244fb25a892528b897a8d12a987c2487a4ea752c2c454895493340d3640d3526c4a48984aa54a102fd0ea912124ec94c2552a510347a6d2e1bc31a954e4049ec5423c52a5e5223c972961212e4553b299a9c43e52e0d3493e5068989784bf41a5068984b3c8ba2067907d389153ccd53a2b54e9b57856c0c2a522206f952881a9452c3c789152247f548999072581a46128f0fe52a9e167b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block404 : Impossible (0x8040520048000000000000000000000, 0x822ae2dbf80000000000000000000000) :=
  checkBlock 8 7 13 0x509ec77a069743878a4448a96161e29126c3d87b509034b9030faf13f8a13aa1e9269103389111fc97111203032069b4b82b4e227536918989b98c5c4e8f148c2cf60e24be1a8711311e43c9cc62071f13b0105d274f643c4c16cc72738c5c8988349c6940e1b0b52ca418d3a22277c0d2e444123133888192e9d4dc5c275230b3d89721f1112e93a170d10b3192e1de630c71f88a7422f4b22e85c9cc621c9189a9d4ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block405 : Impossible (0x8040520040400000000000000000000, 0x822ae2dbf88000000000000000000000) :=
  checkBlock 8 7 15 0x10b444970e20fa9326e1a2162167d49c9d1e24c3d877499a52e4041ed1a45848c350e2348ba1d7c4052d8bc4c19c97a2cb248a4c2447143823ce21651a613dccd4f290879883d9de9b0c683a9d4223c77936871367b3e88f40c47a9d1a06389a067d2068f11798a06479ec3391789a9d3a11743bec2d88f3bc33a6c939defb439f44a4c281a3418c53ca62e08331cec51bed0e9d80a244b91e448479ed1a0c28d20649c9c28e2e1a5269786aa4859174b89343c8d1268782aaa51a890f623c978f9174d88f0a29c4c6a721d129d8884386d49a9c5384bcbc8f49c9c8590394c4e1ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block406 : Impossible (0x8040520040000000000000000000000, 0x822ae2dbf88400000000000000000000) :=
  checkBlock 8 9 13 0x224839121354ea24c622e9781a1c868ad07f4e9e50b21642cfe434eaa9838fd4490d21a21aa983cbd2e9310b10785bc52613afb0fb789ec3a95a3c60f0b112226161130b49a9d223c48904f7e8892b65b110f1838789bd130b11242de2a324e1fd171119b9358bc7c8883fc453a1d437c2c446167f7ea85124d47f24f0b26a8bcb490bc5d2a743c4c8687f1e289898ef1760a13a44d2c508a5c4c8344cc527146978887794b478ff270899ed0d94886cc60aa91061b436a250e0da4f5388f9e269082bc482aa6627b0f1348da833fced26206892266f14e4ba267b2061dea320713448690fa0fa9d88a265244c9714188a270374a1e2e43474c449310e1d3033f888c0c9347a243f9e21fc1fd5221de33f3d8499378891134a1c6f1e27f44c4e169b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block407 : Impossible (0x8100520050000000000000000000000, 0x822ee2dbf80000000000000000000000) :=
  checkBlock 8 6 14 0x7f3d9034383fc4cde9b06f11537a8e2e1dea3859033a885a748693a870a342e4e1d6129b13a13a938aa1a435520c651c5d0b33a951e4548b14a05d8a90b5298cfa42cf68f57cac1124f0daa9888934b62a1531121a889114e8fb8aa1c3889d0c6858581c53b11779528f09b22a16552933693a4443ec550e0c62c9f51f315290b0a547c5c96a0613aa54c51f2b8486310a4d91103ec44c2874e9b42750e1098b9bc51a1e571521249492c561618d424444c62285a75367b25e2162e21a8a8f684c5c81a2a873893122e87778850a395c54438c7312570985a955e830a384877818e768322a9d85a3c86a9d4a1df170f61428326211ea51bcfaa3131319469d8ac2d5f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block408 : Impossible (0x8100520040002000000000000000000, 0x822ee2dbf90000000000000000000000) :=
  checkBlock 8 7 12 0x1dc3fa1c0ff152a4ee77a6c3c50911a18ceb2f4d86d26e7d424468db2f19d4a2952e26c7788f3be6f0b1de4d9d50f2b0f197889112a98887f22aef858a91428722a3ee165088d22a6d54a3c27477cde5e22444aa62223c8722afb85cc54a2424ec2c21654a9478a1c9797cae128313626cde22a4352e773f915106a523ea70fb8a9fe762742754a8313a2249793bc4548a524299a5e4f0d106539364355220c973f89795c265e11b0d28e234869fe6f137c86f1f252a9c9d90eef0f67c9fc1dcef8abec3e8f644bc61691 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block409 : Impossible (0x8100520040000080000000000000000, 0x822ee2dbf90002000000000000000000) :=
  checkBlock 8 7 13 0x1130de1de894ba8c185460de9b1de37a8de30b11312f034d89722681881cbc2d90337c2de29b959d442c2666d88a5d15216f1448a10ef51a254a45c28d122253b0b1124bc47c2d3b2b848285f24bbbc6f06350897529ac84897295de9d57a0c0c68908984c2c778f65d4e88910b3ee06454ba9d529030ea8bc248d4b90b1130911252a2a42de26344d4e08378c54a525245d157ccb4388de3e4fe5389706b9abe65b0d02ec261640c5d52a755e91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block410 : Impossible (0x8100520040000000000000000000000, 0x822ee2dbf90002080000000000000000) :=
  checkBlock 9 8 14 0xde7c92e910f948a5644cde9b1032751e10986a14424e29d5789d0ee27506af48877a743bd06af9589d11246a9c262ef22a9d57a0c44890bbd0a54a8e1e4244b8869c55e910af418972bc90c6d470f10347a242be1ea737a94488894d84a60649d1a28c83122455099598d3a8f07d22a84a0c848ee9131abca71154249d1069147bec267174240ba859ecec0c73b8aa7506538488914ea0c41841c5c7722a639e94e85578368c62631512146aa62e8f13a1a50aaf51c3d4b0b04dc2414a8321aa666818831069b087a95521069d4dc252e4cd4e20c9121220d2e115879ac52a752225c8aa466a7122a4c498a13114194e9b5781529da0d03528529f429452a45061233781a76128f29c22a9d4186f1f251e2a5d11e7f22a9d488508849c4a14ea0c1f49d9087d1292ea762a917888513a1fc4ea9522630fa5088ac5cd64253a8387abe167b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block411 : Impossible (0x8800520040000000000000000000000, 0x823ee2dbf80000000000000000000000) :=
  checkBlock 9 8 13 0x1120ad78c0d2e870ad9292e15a978a856c1cfb25e029312e4565616321163150f92250ef18583e61645c78c2d0687998890deb112e8710520aa95884562f2b112225e30b43a0d464451510b33cac859f23f91b42cde910f98d8369f2f18588906d2261667438691e2f92a44281b64a5954c14fe8349895ac43a881c455a20711454f204ba8e2f2b028e2e5b47c05128724e4e9b051a1d1208f25d273b548a322e45d46a98788f24c41a1c147177dc9e02083041cb65e6347c2c4889741a1c30841c2d014789120c8b439074452e9308347896a1e8f3188308f8598d2618c9728c8925b0b8b9171122052e8312646a450f317ca9411541a02b1a493128442a8c51a95f2136f940c50848906f952828441a6d62529a41865a43c519854af99898e162b441c1c56a8c910838886b8ba5c4894644506858911f4a1839e41d4489aca1418ad4063e14a13d2e838882952e14b3325a92cee9683106a38b896a0c78a2b351468585be50eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block412 : Impossible (0x2008000520040000000000000000000000, 0x82bee2dbf80000000000000000000000) :=
  checkBlock 8 8 14 0x1150f9454b2509093e4eaad89a4c4984492c934ea3c3e4fe14e1d5426f958455f26f568478a723d3b2b07f3e502ad84a1c44846aa47c93aa120e3d88ac4df243ab4fe2a407f9a8838abecf69d4788ac4c94849ca449c555af92254e9107ca8489418930ce2da244495b0937836a4c979262354628e126f5389311a499466f15224d1327206263154ec251e1bc438891d498a9cdf2b0b611a5b11aa35388710e933fab6269b146075439f4142833aab5f24dd0f121454204c731488635089b07d2ea84ea22b094ea0d033d837a134d3e44dcba2b42b65291378914247c9bd0f158987cab49d091056a866f293dc540c27b3e8f9568f920440ab5424ea0e0eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block413 : Impossible (0x8000520040000000000000000000000, 0x2082bee2dbf80000000000000000000000) :=
  checkBlock 9 8 15 0x2125789d4889b2b489936890aa556021552256c249642426e262b6127b051cad064e827a6c7f56c5441c1cba146ad051c54ba9b1152e8833e87f56abe0a1371321257a0c46a444d913284813fab5f22531513a81c1c20d354495a22b2b82844c064e9b09b24a096495033544c0492912914e88aa6c970fe53a440daa33fa055b0910184856c0e0e40c22c40a0cfa569c52e122569fdf2af97a1c80883a8483a2a595684a4a18aab5f210197a8c80929568d27f848405464ec24808f9508f92855a7f4387f40422d071ecff1308311f3ea352e0614b9f444d528d0ea2e8f69d07b2e89720f13309132c88a9743da4e59848771948a8f65d54ab4ff3b0509f44a44a66e43c5626ad3f8a746be409756aa5018a897142569f64b9fc4a47f56aa60e0fe9d1f24b88725e4e4944a4cb1554ab6132f48836a0cad24e3aa1282a028f23e0f709455052268fbe55a27491809fc21ca913b299587f1225f569152a4549f2ad82856c548a913019383f9229d0fe3e5221d4829b552ad84cbd3693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block414 : Impossible (0x8000520018000000000000000000000, 0x822aa2dbfc0000000000000000000000) :=
  checkBlock 8 9 13 0x28c0a23cc54a54e8f62a51522a3da740bf3154bd6168308abbc4aa1a2948885f529ed3aa98b8528a584a5428e2a7d054bd54a21430aa43188b985528a8f4f69d85ba44790249d118a899838fd2050b07d4d9ec0f26d51a1d0705106878833c8428f28382842d067b115858790f2833dc3d3a20c0fa634ae73177e87ea2b0b09d3d94a870fd3ccb5da0f618c3da761715043e167d1da3da148590f3da767652a0dd2a104790680a744194705294ed12a0a137ca4405326d8a841a8c5083f965466f3b4f24043cc5428d0380c9c80901819fd3b2f4390f21e1370189cd44dbb4878714188f10f7aa0d52a50e21d5360c2a1418fd106a94a9bc21afd508a50794ecd41f672fd0c239a6641aa51e0fa9d0f27107387aa5320ea419dd367b2723a8a58086f2943794b0120cc6264a53887d03a9e5426f7ea1e2edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block415 : Impossible (0x8000520011000000000000000000000, 0x822aa2dbfc8000000000000000000000) :=
  checkBlock 7 8 15 0x85a747b7a838a754a8f09d8589d7a88bbd424c7b7a87152a751efb03dc453a51a0a146033895965470b3787749c85073109587f9da0c41a5526fd4d89d106fb52bbc13a5f499171a445a54a38499661639a741a52a0e7170f73b90c3d1e42c0ca379cd2b0f539050f637c5c37c2c4bcda03ba4e0a6d85893255ea834d88bc3c34a62831218b834cc4a38590b2431787bd54add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block416 : Impossible (0x8000520010000000000000000000000, 0x822aa2dbfc9000000000000000000000) :=
  checkBlock 9 9 15 0x3d50e11b42bd4fe8307497d0ea10991e42fa0dea0fd4597c508a13c9fc85a942787d808406427d3c8fd42d06f543b74498ad1d4f62231507d3cbb4e9438811025f0ed8183ea0c8bc05ea226a12f9e40f53cc0c8aa4e5e1ea79859fdba9b0858749f4f6f50c642c38ba5dea5418f522a3f474c2c16d2a1847ea2e8593e627b7a9150c6e93bd4a837d87550879093389daa509098d0b2c90b20687c8449c04f24050b2161f66a45ce70f4cbd5ba8f2164acfd11515aa143c9e0a252fb52837a150b415ea20c1b50e7789d7a8a556bedda0f53ec2c1153e9be1621c1f62a7aa124249d3bd0f0b41bec02750f0b33c5626a174820c993e94a9d103050899e55aed10181881c054a0f30d06d4187956c54569eb034dcbc3d5123d61e264a544c7ebd4de17c286267a9bc2843ca6cde670da52895a74fd7aa0c3b53a285133cab50f0b03fa74ed0a13795b0b4387d29d017a90b52a4dbaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block417 : Impossible (0x2009000520008010000000000000000000, 0x822aa2dbfd0000000000000000000000) :=
  checkBlock 8 8 14 0x778751470f31a841db1b4892b3992b898244c685519bc123037a87a89d2b5232d0ed37c862626e914ad0f25687a84568ad9084eba61e730568ad37a465a122569bc56bb64313989ec1f61e959de43cf643ca32583e85f4ea443e93ae513a1f49d77c3c1fc988fe9d879cc509223a5ca2743e93aef87a8e6a29c2450f3eba43f8e52465a1a47f3e87756c4cde2624b5217298c28d224843acc55a4b521729dddb1513a1da6f0b67b48876a85ca2743f93a872565b07d9595a7a9bce6056cc65a81031d4e622865aed25a51e6226ea79583e9da91262ad3b9214b5ca6f89c1c478ad43ca350846cde91236568812b61e7307f3e9daa39887f0ad50a633d27a810a19ea5276c5626f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block418 : Impossible (0x2009000520008000000000000000000000, 0x822aa2dbfd0010000000000000000000) :=
  checkBlock 9 8 16 0x2ea1e8313a48ab482a843b4f21e53a39496c154215a20d23310a19bc4cdf070839da2606348cc65a4c5137687513b9ec3d135092b26313256a30a395884cc6266f56be4478a721f432567308148c4e1224495c25d221e8a9297ac24a390f388551c48a9752240ba5064b444d232141c23d227489184c54f24dd0f04e8f931cacef879cc276420c24ecacef878ef275228307f3a841e2b353b5220d30f2562761eefa183f9d44e8812865d319df0f3987d18c879d49d1221a4ed31c1c34bbd073110a1da7f3a92d12174c55ca2742f9743f9bc3c9f2ed48c4d4223c2450794a144890f2429150872a6c1ce1e8f07550a462a0de911227f969748787f11e1d4e70f508a3ced030e942a2b0f41a75521030f3bca90813c887a0d5243c3fc4e129d1063bcfe9b256818ed1fe262844253a35a0e76284358fe6f20d0394a455a7b0fa28e121f5093c85928d5a2745093ae50b2379cc4e85b508950f2a137c4c4a50607f3987f8a9d53a518387f0fe05d48a0dd223cf29d13a20683206912e84ddcb137684de26ed3fa84f620c489db1314e1fcf628e2a1fc910911f6571589a843be2a0de84cc4454fea189ab5f287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block419 : Impossible (0x2008000520008000000000000000000000, 0x832aa2dbfd0000000000000000000000) :=
  checkBlock 9 8 14 0x48a749909525a993991574be4275d21d2957c86d077c44da6b0e556874c5cef35a442a5ea0c2a915242831a06123d748e50f2e98aa74f622a2467a3eba41218a8912a6627acf5d3170694283e9a4f6ef0a97288117448a3c857488bba445522548f4f69d52a0c8792a0f6a9254e67a881136ad06d47aa5061364a9528372c14528a9828438a5428309ec41a1d232d7c8a9414294c210e5298522f922a4561e829f41067f28e2a21c9b2a65a1527b87a766240c7b22a455fa830fd7ca441de819fc918aab43d94a3e6620f620ca3438a321662f948cb5da2a451c54227153d86352a440c6855291126442a962b0f748445d30f0e987922831221fc919bc4c28d139686f414d21bdd2870fe0c67f41474c3cfa4b4de4b5da9910e3b4830f6379db138a9274ce2249c1da99a4c4e5a4860b071139c83d90f132462a4ce220958996c8a88590a665a4443bce69910a8a895214fae987a95caa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block420 : Impossible (0x80008004520008400000000000000000000, 0x20822aa2dbfd0000000000000000000000) :=
  checkBlock 7 8 14 0x80ca49c86f8994e264246724cc053a2129110e808774896e4e63087a3c48ab44895a978482d92f099381a603213e4809f2910de2b52e06f25cc240e034548848a0c4889730c050a12e9193c24d64a441a424cc0440d0620cd63d85b93c253a710949c65a21a262854ea0c41897139819bcc291252988851072b9692986c3e124a44293a488428c225c834ed0e1f2109d4183d985224c52d87c25eaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block421 : Impossible (0x80008004520008000000000000000000000, 0x20822aa2dbfd0400000000000000000000) :=
  checkBlock 9 8 15 0x7925223cf29b08f1064b3cbf47a8921fa7d488478e225d364b3ccd4488479e536ed07d488793b53a20c911f47508322a913ca744889da266b9a98dfa3f44ea441e4914e89d3acf536a11094d5224d4379019a9ad2e24448cc41e53a48a8536ad0de1eb0f47821a4b36a0c8193182ab440d5a6f4b903262869ea832064c4f5419bc485425d20623e6f84ab5224c4850694c481bd47acd5068f01ccc4f54d50641436cc50956a5c4255a13344e42a12e845642a10de85212ad3484b4df093d60691359033f448481a3d06f51fa7a820e42f53ccd53a04b85d479a4e61eb3599c3c36ab54ea926a4e49176822a69489754214e734044e922ed5684554e911223c8911ae029d13a48c4c16d428084ecd4ed48c9cc61f29109712e7ca44d6ad38875122538f94e4ea122a731a8441891122591e66a9d7ea1c0b6a1c35221f4538fa910f223cfa9d1014e87d0b69d48c4e6a404809e44b880c54fa4055a504ea912524a5ea0f33501ae1e639ac56029d3887685b4885b0da16d226340e2a7510a1bd22a74d8436730f03686d56a5c9640cf54e87ac3cad1ea9d9a9ec898917a8f5539bd5299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block422 : Impossible (0x80008000520008000000000000000000000, 0x20822ae2dbfd0000000000000000000000) :=
  checkBlock 9 8 15 0x2a43d55303152538ef5683bbbc4ea12a9418368ef35aa4549d29d0a5548a91dea535a44ad99856a74245eaa9819ec0d69120674b94e21ea6b275fa3b4ad132569cc1f333359d28377a1c4e9465683da0dfa2448522287122a50f61850e295226b7c83d9314394aef1133be523f443852984f6ef7ca45da1f2871ec7c8f943a45d2454204b62054731093a265b31a9449cef358518815298d4e991464892ee9226988ad48aa5caa11093d89d0f6975289909d52a0e2a2447ac345092e1431141a74444da4453a3d484c452f33099a746f4ba644a87ac344247a504a0a14713da7506a55482a4549ad223a42671198aa53a7b1d24355218ce91117487342aa53aa522a7e839a673154a8474853a627b54898aa50697728f914a26546a11f210b3113174a754a830fd0f274a75421fa5682a51f154ea845494a1e4a92955a2a4ea1e4e91f43ca848f4ea5ce62229d06b488a94ec544e89d54a944e9dc970a95295a0f3354ec95061317ca841d29d40a5c4f5323e4429524ea950613a7d0ad3995d2e55999eddf0f10f7e9061faf950932090d0cf29706d1ad114193643cad4baa4879ea40a644188a9e4a956a84f620c7c906a1264ad4384dab437c5450d03389de9703f52f110ad5092e2b623313daa5cb05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block423 : Impossible (0x80000008000520008000080000000000000000, 0x820822aa2dbfd0000000000000000000000) :=
  checkBlock 8 7 15 0x285e25289d28452847489adba41c3c60e85048c1ca6dd4bc0c2b47715a48c0dbaa322a769ca2744ec1cf97891513a27478a44d70112a164694c52241d154ecadba20e9d0a72582d92d3a264519654add1e20ee4794340c8e295426b0b69a907768849dd4a455329d0a58686d519090997690952c344c89952c0686a76ea4440e0e1230709183c0d42e59398c1ad221d30372a0a40cf91ca970fa990974187581ab5e204850aa580840686379ad226312e52a0c122990a580c24d63a89793c0dba71081b9449e0618c93c0dcb073e542394394c69d1ca42450c9448895329432781c1c56a06f978853a642e93291115212f156a8c0ba6b568952b43e52214709569745092a1ac954886949d5aed238ad1d456922991224c84ca44c62b5474337c0dba7f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block424 : Impossible (0x8000520008000080000000000000000, 0x800820822aa2dbfd0000000000000000000000) :=
  checkBlock 8 10 13 0x833942b48388bbc20e224547c94a917483a8c26909d8aba5ca2948a8633f8e57ec4c7e872c95de837684898441d3a41c448a81761af948ba43f488bbe0e44c778837cc1d22ed22a749dae596a8441932444f920d42242795683f52e25d5a1fb1f205426912e9972c144e9275687f8389909d488fea122a27477a460e833d8399077792d2e20c41a42970fa991060ff0740a844a92e7787b3fab60a2b4838ff3502b5228383bbdf2264ad25c7c89972c7c56c4c938ff0776bc43b43aa8480a94809da284ed4bab4e640480a0a7691d4610735bc4264fa76a7441de21e4994e8195331553a4428c9aa74a58093741c14e999cc3523273189126422cd6ad20214580986127ca94e24246d106a107589828d0a5d50be5fadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block425 : Impossible (0x8000520008000000000000000000000, 0x820822aa2dbfd0000080000000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block426 : Impossible (0x8040520000000000000000000000000, 0x822aa2dbfd8000000000000000000000) :=
  checkBlock 8 9 15 0x2644ca067f10785a9c438328e2a910e3686538a640ca7194c352e15250c54508998391526450a1c8aa16a72f91c80817ce232c5497c1d324548a9c55297788509fc132f13fc1c6d0650ff1510d94bb67625250c365e977da4c04cc2d22f1216369292647891a509ed22fb4983ec7f488def11f6a103c4fb8ac2cfe3c51aa34381fc838870e63fa662a6f48bc54f1310e25c21e2b0b0f22444cc5616245272d5084b9fd170694aa4c24d524bc9e0a27451c145187b89bb44390520cfe9305b4380fe914c89d90cfc039a4532a737887122993fc56270b78a6c2850e11577bed2622a107292850efb29d221268751821a7d9c52293087bee2e499a443486c865a1f6937786b40c1b65a9393a652ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block427 : Impossible (0x9000520000002000000000000000000, 0x822ea2dbfd8000000000000000000000) :=
  checkBlock 8 8 15 0x21ddf2914e3ecfe42c50dde7dca49792f53a662aa907f4b60e8d1153287f43a842771554892c1c3bcca1ad53154c91f1df1523e47cfe4ccfb97c1e5211f23e7f83ca432a65da971153e48a9f3295186e96422cf68a90b4caa4264a337a9d22102379424e9fd0f1307c9b48f97d2e11f13cca91548f90e28290748aa454a0c3b93a1d41c4ea7d3091f22b27488710ca915491f828917ca5cfe0ae9391549cf922a6d43836a1c612032748a5c9384b9c6022049d25d0e3741947d93a5d227f107a6832a9c534ca9794aa65e0812465ea30de4a5223743b90f2f51a9c28cde0cb131227b043cb627157d8752441d53a876e9fe17091020913fc250644c2c9d48750877875508948834ccc490c148f9bb09978830eaa1859fc0e70b37a9d529b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block428 : Impossible (0x9000520000000000000000000000000, 0x822ea2dbfd8002000000000000000000) :=
  checkBlock 8 8 12 0x14220c3cc4dda1fc9b0fe0aa7f48c244d87f83bb52e44c3b4be9d23e4b9093ed167f5183fc0c53a8c3790376841c55034e840c144a62b2751a6c1e420cda1fdba814d87f0fe9109b1fe066f4b86f115459e47ca04379153c87f40a6d470997a1c0a11e4ea7b3f83c931769025b3bc899de426067f43850905378831bd327f548978753fa1c0f7134cbb421f0921ce6dd073137091361325939c4cdea95389b06ecb626416126f0f91229b53a341653a275224249b1fcda1da7707f89ca5098a8779fc3b626a77c8791093686d212793b4be9d07697e4e0de9120612a711a5088184a067f6ea1d470b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block429 : Impossible (0x8000520000000000000000000000000, 0x832ea2dbfd8000000000000000000000) :=
  checkBlock 9 10 14 0x11525c9b20a4984ba84fb4ea1c3ed26a51221d5364b9130973ca6d0e21c4ba9421d4a21c934ba442531589a75f6ed1020eb0b49842ce63c92629c49839a9e167f40c250e10b849fc1fce6a74882630940c5c930849e4409b50f2f093848ed093a1d0309988793b4975097c08184c2c933a88190385a0481a167690121709409e50e7f4d881a6c4887384a9c1e51a285363b48d8f8a70f21e62a9b294538814d81b6067906f81a04ff099782d881a0612424ed2fa741664e22a910e68184a9c0de81849151f3131153c84ec9d03099f81b4f20474ec950309819fe16871220e691438974689d0778289d43c24fe935189314e49a643794e29c7f3d91306d98a640da9937a9d264c4a70de3f9ec1b4de2432f0ef0b3fa4e0a9b2065386f12a4da9e1607782a6c4886f0ee9b82c2c3483b98492a2a4951541ced22972521a495828691b53622a35a5c518e637c2d22a749c2552dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block430 : Impossible (0x8400120014000000000000000000000, 0x822aa6dbe80000000000000000000000) :=
  checkBlock 8 8 14 0xb9172375327f0dd232a13f80ff1532bed721e43c9158ca8413cf2dd4da1c1030553840a6ca511582ae6162943b9fa11685c55f6b949879136dd0fb8a88ca0a0e31946a950b0d079509f642d190f29b6ea741953a2565f1fcef0ef3e9dc1be768b13183919277318abf60a038a2e2a790658aa75f6b943a8c49936042cd626f92cc42a950e2cc42a740954ea1e629b2164590b8da940ca5f0ca52a8d0e10e8b46ae6320fd5c9fc1fc26a653fa856622d4a146a55ca1df622e9b9cc1f66551a7442ce621d3a9b10e51a95bad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block431 : Impossible (0x8400120018000020000000000000000, 0x822aa6dbe84000000000000000000000) :=
  checkBlock 9 8 15 0x4e89d90c644ea6c1faf98da067489521aa58c8409b5151b2a58286ca84651430d23c50e720cb270fa1b47d32ce5b207ac9e4a798a8f50a59088f92ce6069d6e8812e440a84508810dab94abf414705204b936a6cde08cb753a2329d295426314a2951e1319cbed3aef13a9b3dc5c2147ca54214d947a96620c24650a46cda9508f6ca960a0e9369b29d03fa3cc24e83ea74da9512723db2a50d90e98a9b53a1f3311d27d428214349851e4e9443647d4e9b52a3a436a154b475089545c811316cae44d8399b41a48939a152a3648ca1547051461cc81051174da22e6d6cae52afb085528519fb173989512a1cd4ad94090d2062549b8b9cc4aa0662a13788f10a204853654aa114a4ec7ac5c8bbbdf650a744ea6cf70b1150cab99288f1de6d2743e66247ae52a1ec90c34d911792a754a1defd073262493691247844bf4d95ca5423d1906347c2db2a58284c53a6c851c56221b452b648ba75d30b13a49c4e9de1622ab98bbf48a94a1eca54784acc5152953aef05cc54da036cee1677c541f5de654e877c2c81ae52a0b6364195469d3bc2d4b397d83a51e9524e39a943e8f69d50852895030d0e2ed94788cc345086cc346147c5c8389cc342726586b664f3b22e10d9c9268f034e98dba87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block432 : Impossible (0x8401120010000020000000000000000, 0x822aa6dbe8c000000000000000000000) :=
  checkBlock 8 8 14 0xdd28c2549d3fa4c4a9024943fb746ea553b0b0854e893938a37d8dd0a310b6e93cbe49cfb77a750e0734ec444ea4c12b93c14fb31877a1cb3518630ca59092c9cc6dd146234b318e72fb4ec5c20a7d12528a84c610e81518630dd938633d8fb4ad27170e66e8fb938dd3e85946a1d3b0b47a94085282429961693126b33f846881a8e16a50fe29431a1616b34785292651c2c3f90b12a4ec5d1f477d841c28e4f0b2fa744952d4c449a76167f013e631b8591712540d3b0ba3a3dbaf514659882c1c12b39839670b4984993ab307d4e87d4983ea7616a54783ca4c52a3c194be0faa547bec2ce0a17d3a2047d52a8d0eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block433 : Impossible (0x8400120010000020000000000000000, 0x822ab6dbe8c000000000000000000000) :=
  checkBlock 9 9 13 0x29452917748a5256629b1155c87497c3c932dd262455426ea6c598652f89dc54454beb322a59ce5f6b9499fc265ba3754a184fd0be7ebed7218cef1de7ac2cce1ea0c3211ba6d989ec8a8a514a86cc486ae6321e5ba5f0f61d2a52165092b318cbbd36870873c93222f2742c1fe17152f88a93cf62647487fa3c2d660872c9e43fa65ba194712764364e1ce165911a243031038ba1a8793b748aba4166724287dc5d330654388745cb32193c654a1fa8722a5f0737ea2ab326638a943f61622efd4381f5fa1fdeb152f9173d56612643ccd4afb5ca3c4d8852e48ca94814788aa0a6d204074bee2e8f42a9442bd4369fab98581fb0536a048a90b77a741f4f2132dd4ebd422a38bece9868652224364f191279c91523cef7dba53aa507927e7e8fd379b62a1e60a1372b2630b0e29fbed4a22e4365626339263158597c42e2a3ca3c8a865217158b87ecc45f2951efb4eae50ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block434 : Impossible (0x8400120010000000000000000000000, 0x822aa6dbe84000020000000000000000) :=
  checkBlock 8 7 12 0x9b10ea508cc2cfe07943c5536a104cbd5262850edd105528a14e846a4d4e3d428566415370b03eb75ea41d7213a9b11a415baf52383ebd49b2e4de933fb6410e8f5289287152c5d7242d170a54da1e562168708cc2d178aa6d4213647c5c21c8cc54ff0b6e84ea94dd1ba2263f6323f45cc560b1711e23d4a2950d899157ac2e566f5188b89d23e1645e4ea522eb922edd09326c8f8581baa37a9363d51f0b14282882a95471737cadb267 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block435 : Impossible (0x18001120010000000000000000000000, 0x826aa6dbe80000000000000000000000) :=
  checkBlock 9 10 16 0x3f459b745a95a930599fd0a42c7510aad7e96a195171d49a8194519566a499ce52ad6ea1c4ae160934d420e172539cae0a26aa18784388b847c2e6f2b43ce6a1042cadfa5392625625afd41a3cfa43c152a29c3787d49842c2c329bc1673728cca9343a855a085499fc8588595a1e8f21d6b090dd81830c3499882cae068f5a8899166110d5aa0c28e1aad10537606434dd56cbd0e1b441c141f61a2b626dd047d2c3fc4cc221a3fced06b549905142ad0ea24c7739a060ea7389b744151a0e6dd56a8c8783fc34868756e8fe8f0ff13308829ba8f81ad6169b0830853e91a8f11a87a9c9292b4965b0982889ab446a4c85840e16830b2ad43a8dba081a0d0f0b0da85a568791723c4691f0f30cb44190f538429f48d47a13052261072508392840e4a7598a3e1610b40d1e754db756aa511e398418ea8108741a1e735086107d3a9cc7ea843e8fd4962e838284a9255090625b2584c2d4a4344dccc898a341a1c4788f2544a9bce7176e86345c3bc3ec2d2b4193c45dde047a6e1a18e0a7513196a0d0f859856aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block436 : Impossible (0x18004120010000000000000000000000, 0x826ab6dbe80000000000000000000000) :=
  checkBlock 8 8 15 0x15b0b041a044ac56a9cde738582b4e70b1251fe5624a7356a1e26fd26a10e7d2a81b43c9d61b390ea44d2a7313647887cec5092a6f39c5dfaaf10149880a8d0e22e23cc70f07d1e61a830fe031c3d1e5d3d88723c8308f50a8cde20d266111f030859fe1b134d87d1946110b81a8c8b83a9861a9b14621e61858611d5361842070b24a0c8b83d986170f98a3c24c18d1f0f3090b81a9d4a26c106614dc341367720e6681a3c7e8a32328340e5e8712a20303479fa11e4198441a03034dc5d5eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block437 : Impossible (0x18000120010000000000000000000000, 0x826af6dbe80000000000000000000000) :=
  checkBlock 9 8 14 0xfd0ad7eae40ca8756a1e10b41a944986d4397214a4a5730b24c368779484994c948da65409728742ab60b0906d20d420853ea0c3687d50a960a106a10c61b447a1d061470f20d0b177eabc7e893256a347820d0e499f40a142bf50e81085257153e88745dfa8f8488ac6c829f420c95a3d0a2160a8d5285188f41d349dbf4255021d48312b2160a7d47c2c519fa20d11106fd47a1d5eb508ca1e8d899155289529407d42c554a45c11e3bcc616957ec3c52851a15fa031c350aa513b28d0afd41a855e24c28c434ca7f466568708bcb485bf5038d90322e46d0b7ecac7ec3d1e21f0d89a6c8d9032068f4688746c1950e4ac85c3d1e7d8a89b0fa8b0774d91620d0f51c5418cea2350b41a1443d371386a9425a9b10b3186340cf68f3e87b14a6f4487e89b2961a7b44c3f50a262fd85a8e1e21c528a586a631712a08543e16a51ec30a1cfa8f41abd6ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block438 : Impossible (0x408001120010000000000000000000000, 0x926aa6dbe80000000000000000000000) :=
  checkBlock 9 8 16 0xf581b743746f81a1c22d4a284feb3040e1645bd5ba598b53754a8f16a2d41ccfa50a560e254a11527a9f54a21c37c5dbaaf06ec0d361eadd037bd5baa32ce1607d83966234909f5baf511ab91ba374de6749885d045488510b42ad4fa2665b2a43e85737a8c858be671025c86350a151aa50499f5eab34784988d05b46a3d6aa508f7a846a3c24d1a855299d4e294528f6374df17037a560e23d4b0b57cac598a55c88d3748ba06a53788114a6f5a85c87d6e9366f1361f68d08d214bf0d24e329f42f8fab30958d92517ccadd7a831a152b06942acd72933f84a90d21a7d54bd418e1624c8b11a254d24a4faa9a3b7424c18d264c9f5ea2a4751f5bab315212628819cd2638586f0c6859a552853e85922e4edf7112151a040e4eb385a8c8588d12525a3aa5baa5478a5254435ba12a52c9e0e63092c9c47aa54a2850d0fa4a94a8f6e812540a848f93952a504a94a6350b76571711e284509273e86f54a560e0c64d11e6511b21d2a3d9b47d52c2d5e8320e868f5434c621af55983d51ea90418e73529dea43411f3508f9aaa636f557b7407354a3dea152f53dace2e1093d50a7d2528d0fa42418ca947bd65aaf04d4de7304cc6d521d452aa64a8f7ab742961212d3e852aa5ba8f7aace170f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block439 : Impossible (0x408004120010000000000000000000000, 0x926ab6dbe80000000000000000000000) :=
  checkBlock 8 8 15 0x87224434de23d0e404809bc43a02937a9e44792b0832b431c3cde47cc617150830fa47a2616fd08f8590b0838aa565243c92c844c9f61a20d0143441c2e4e42d2112f46cc40e73538a4f010671651a3e90d3889d9c60224a42e4e6722e8e835289b06f4a90f11a3e9bd4659c2c3ece24689b4aa4c43ccaa70379c4fa0fa38cbd4a0be6f25494a943d833acd2733049c6e167f0ca2947f9283d9f481a94e321a390b03fc2e4a24b3590c6e1e099cd54307b379f44183534a94e32180a3deaa92062944d9844dc0d060794c9948c9033ca3e2a21b0121a206f51f4a547a0d520e6a303192c73519e42254607d4d4e2a33ca0c0fa8351932041a8ce24c9944187520cf28f97c542551efd438a922a4355301142868792a51e830a9153017d90d99cd45489b264a9808fd3a9150e6fd21a3f52aa9419bc0df1b41a962eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block440 : Impossible (0x408000120010000000000000000000000, 0x926af6dbe80000000000000000000000) :=
  checkBlock 9 8 14 0x1b50f1510745cfaf521e106870da7d5286d0da42a4c42cda871273090ea556c2412f41a0642a1d5a425fa8110124d1210685529fa4bc81a24a53f51a8f043d0aa53e88888510a7d22cdf4910b90842a2a873cc1c0ee8537a955ab90939f6a54990b2664854a8d9488306f44890a2227a0cf6f507b4184d99c05f42c2d06a337a944dbf41472712620e532152a351ea9083235ea22446bd4184849b50ea551842c24a90f2548a984c548785162f4d7a8909419bcac81c453689098a432b44480a1512033904a3429bd52a512b4d8a324c85c0c519268189354bd51210b2b10624a594988120d47270a324cce8902ca0e1620ca304964e598c99d26a952a3424c87449171159ba4d36fd47ad42d6020da95102a541851ad44382950e835a85ac045a9d41e50e83479727d11e23d06107272e62afd8b821e12a50a35aa0452852c24a911eb53a8a51523888552a3c81419f616af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block441 : Impossible (0x8001120018000000000000000000000, 0x4926aa6dbe80000000000000000000000) :=
  checkBlock 8 8 11 0x98aa4ea7b41bec9a8fb3a821d0651c960ea103d9d55207b3aa0df61d41eceb351253ac1d422e4630b937bec37a841f4968fa8350c1d2afd03da74e623c950751ed529d418494e94eaa54a13aa949c4793a13b1752c3df6f50c62229d0e24d9ec749ea3be56a54188388f98a0c1ed1e3688d9b5d32504198d360ea41a6cf628e0f0d14a4d87b41a1ef530888a0c494929751141a741d51e3a48f24a7aa7506a508891183a74748c6a541a1e4eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block442 : Impossible (0x8001120010000800000000000000000, 0x4926aa6dbe88000000000000000000000) :=
  checkBlock 8 7 13 0x173193ec13a9b2e61e2e5f6fd07f418a937839a744eba41fcc68ba0c548834ec3df6f503aa7499ad61e0fb3aa74b58488189543a0c22ea941bec20ca99689d106a998c3dea7b1192330f88831906754b420e4e8184193d033aa764a4cc2352a83018d0a7d255062a496c5e1efb24a94863879291259390e9ba0e06b57aa947a8399721edeb0f418931d421506fd13a2661a0a55493b2d1e61e0e7171466907d499fd06f57dacc9390d818fd8790f5289b2647da069d13a398a5348933f83eaa48b91724c635485298c81a1d3a670a9499fe8e831322664a1327f39852cb452c95522649d0634c84b45d3a73132234319944a94b171326f3988d8a5a198c348654ac5d0624a4c99566a99ac3deadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block443 : Impossible (0x8001120010000000000000000000000, 0x4926aa6dbe88000800000000000000000) :=
  checkBlock 9 8 14 0x49ad409352a756a9b15222e87a956af50e95a8832d4284e6ad8487d0fa13aa933b742d60e1f65f06554a75ba837a88521a2b5f7075c87da4c09954a0dea1eafb5cc1c1f4264e6837ab75462325090d4cab481ad40eafd3985acae1a1332b2b6261d41d4e7311467d7ab740daa14e89bc356a20dba37532930e63d606374ad15a5ac34de0de7ab761e7b4d8409baa1212106fb0dd39c3dea1ea41bed729d15a15aa110f6e8949d5f6f54e9ec3f50a1f49d05f0be9d41b75ea0fd428857aa0d7293599fc4dc9b13789bf5423bcb509d3d48cb74fe9cc0c1fcdd29542b33a8ef1ea528fb938fd296724f1426e8a19c88c9ba4f2f9de9b1de374a52786e9bc374f21247736881a95de9d4dad43d61a1f63d5bb274e893a74a55c88d2d47ab743d4dd8188d39a94de3d5dea341852967091730d1662cd460f69d7e9254dc81a6e1aa11662157228c518a1599fdfafb0599fe262960624e9d7eb755a87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block444 : Impossible (0x8004120050000000000000000000000, 0x4926ab6dbe80000000000000000000000) :=
  checkBlock 7 9 14 0x24c3784a62a6f51a1c0a344cde871fc1250e1e43cc4cfe75262838681267998a0c4c63210e7d3c9fd3a207154cc4954699c3d1e9b08f3a8ba89893a0d19102438dea712746409f2738aa5068f86a940d28aca4de0a9949bd4e09ba1c94fe09e0c32951a043ca744993a7f1299d8fe1e42caa68e2067943894aa54a8f4186307947a740c68f51aa61ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block445 : Impossible (0x8004120010000000000000000000000, 0x4926ab6dbec0000000000000000000000) :=
  checkBlock 9 9 14 0x24c1ce6e4550612741cd439a0422a792f9ec8aa4d66f50e62b6061ce264a440cf2757a838a0d269b09bc54fe0653fc555a10719529153f5ea1021fb313d4f214a493f48acbe568309224e2a5283f662a13383c8ce204792495a832d97c89926143371d4ad819fd36872063f5ea528389fb3510e264ff471153f9fa931ea8ca950618c1cd328a8734d662f5232a587a3c1f43e9bdea5384e97c25315102f53fcdc398a11f62a5283c9f5ea6f4384a62b130c643bd40db158694a26c4560e87898794a5ea6f3386d2947ebd44e8810c29d928186629d8a919529150f2fd2528a9fa9d25225e5f2053b2b7aa1d0614efd11e4a48f37c54a51324d41e49939a74fd454c6f5879253f43ee53152523f48a91540cfe9d43a6ca556a8c2542f88d2653a831061f51a1bc9332a8c7e81f50735065879ed3a0be831069d49acdea1bc43d3a20e1a5121a254e6994d83f8f7351fa6f2341c43f8f67d9a9269d1320652fa4e66454264be933f91598d1c938349c5317a84986f0be938b99ca3a3a9428c678a8634e94a13b250952665b350fd3e925528928a1c6dfa832666b317ac3d1e1bc39c3c2ce521471b2cc2647ec5e6a28cde8f87bd54ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block446 : Impossible (0x8100120050000000000000000000000, 0x4926af6dbe80000000000000000000000) :=
  checkBlock 9 8 14 0x18c2a5fa869138ca6c4dcfa06f9b9f49d5183da75363bc36a8c518ff0d0a51dea39ba743f8ef4e9d50e28c9b2755e24e869037aa945289340dea6f0f64254b190fd43889454877a8f510343ccd4a0ba7d21a4e8faa522a7b57cdd1f2b0fd578f50ea13d2736a9428d0a938857aabe1a0fef50ce2a50977a94294ef43a8c368439b4895184262a3e87149c38c0c94a331586a1d4aaf32806777a4e2a87109778fe9b26e4250e4647d2123ec462aaf22226c4d98484c0c40cfb1f62315579ec3687d4d903136124a6c250f157792740c93c341f64e81bd48b8e315103454c63d515389ec13e2a13e063be2e18d0d06551c54da4ecfa8757a953a2567dbd4af07d2229d4384acec40cfa1952a877a83888a994c69d579ec1525946897c9d034e86726249d09959f67d0ef849192632b949310e3553ee229d8a888aa52b455278693108ac34c695cdc98bec21e564ae6f037aa951e83054a951a0c27b2bca54ea120a3578a528d1f290419ee221ed5e4c49895f2952a762a13a9b11e8aabdfa0af2950622a5798d468f08888337aa6624951152c6c8a8af3da75eb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block447 : Impossible (0x8100120010000000000000000000000, 0x4926af6dbec0000000000000000000000) :=
  checkBlock 9 8 16 0x368e213743bbc7f49c243f9662520fb1198a948a9664554a454f6f547c3c0f61fd66f587a34398a559a1e24c439174651ea54188d7e88aa3c45ce64bc8d59c3c3f9664541fcb3294454fa7b1e91b3147a0deafb1662cdfa07d3fa4c84c462aa109d13b094185989321e2a9d09d84a0d4211ea511af50479de9d529fa23452a75ea877d83693aa511a84bf4102fd468852342351e8abf4def587a8c0a54ec250613aa504ec9612fd1fa4e83da63113f43d89d98d4a9d47bd41665394b25445ea8d8789d10623cfafd10f518b34e84e91b111fa8b90988a2a0fa4abf49d1fa8d98a0d1ef57daa44a49d13af53f44a4c64e9faa1878a52568490e3f51e1ed3b1513a0db4d1529d84c6494894a941f623314e84548a9ec1de2ea531a75ea45c398c62565731455fb0f0da45c87398ef4788ba941b53b52a1d3a2549ac5c9ac55fa23ca522e0caa543a744c62f0f7abed06af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block448 : Impossible (0x8000120010000000000000000000000, 0x4927af6dbe80000000000000000000000) :=
  checkBlock 7 8 12 0x274194da4ead45784991e9b11141abc20d261fe22874e898a7424caf2953a8f0874ea86324ac5292b3ea3c9b84d95e43c4449903438938ca95069d5a9112524a45a9f51e24caf0932872988a72874ea0c4a48751ab5f71523646d4622aaf2224caa51e468a51331515e12a8f05f295528aabd067b4e840d4a8acdc4787d23c4ed2657c1c890ee15f0331884c0d0ea59ba0c5191b4451e468a54ec3d6af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block449 : Impossible (0x8400120100400000000000000000000, 0x822aa6dbe90000000000000000000000) :=
  checkBlock 8 7 14 0xef49a1c25e445defb15a8d43b6410b9c90b6cc5cde4388f2b41bc438690aa952068185a3d06d911e1327d11e5511e459262a1c41c6330b136226168741b960a45c85877c5d0b8ab944556642cde83083368832b5b2071499bdca877da8c3a94617c754d84f1c4456166d4789b0e293136834688b3bc45d06a322e44436947152827288710ea38a88ac2e722d126222d946846a1c939387385965068f7da74222733bdb215aef36444ce220536365dee5518611de468ef0e68d33824cbc9b41a74504ef10397877c0caf2d038cbd0689c64da45c2331f36a6d46e525e2228cab5de28d2f4d903232ad46b650e0ef38ab4419de10638c648d3be669d0710e2829f67d77b94348ad9792b05f1a632ad4688cb9488843bee32ad77b652697 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block450 : Impossible (0x8400120020400000000000000000000, 0x822aa6dbf90000000000000000000000) :=
  checkBlock 8 7 15 0x6c94612251836a4d3b2f1460ae674e8e61b29342c5d1e1d448a74454ea8704ea14f6214c7175784886b42c3442b6408742c35caa713242831a150e8babd420a72da7420e1aaf10d42861519b28713a9313a57c5dba1b24e8ad57c5e27191160b2574388b4990324c46507170918ba9d3a0dd868e5478897a8858ba1d468d10d50839a45b23ec8537546284244f56ea754e232fb2442ba8c1d4498be671ccb24289317ca31cdf69d09d51a3421ca36c851db24ca0d3a2641653a8348b7424a20546d913a10b476cb750625b312624b411ae998c5ce69d13a6c887488879ca8df6f5478d922a91242ad13a2751e23c9d429173d8d94391922a4495a8582823ce6877d839b648a8879cbedea831b21ec39b6439a15060f942c352210b2110e910e6d95689bb6443a448aab4214878c9b23ee1ae589a855f0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block451 : Impossible (0x2008400120008400000000000000000000, 0x822aa6dbfb0000000000000000000000) :=
  checkBlock 9 9 15 0x1170858ba3c11e9111e8531c6c22a9111e8531842a462f0d22a750873988b90e5947b64245021df111d50e1d4748779d622874790d42a74255320fa736c81dd46855684cc35ca11ee508f8ac6472a247283e9bce693b65070511739886a8d22244d95684c95a3aa541849dab49db95467710d8b88115a48a8cee553788a9ec4e8e98a9392728f4350e0a39cc344089dba62a429ec3a51e4e61a872ac5c4e84ea1d4609d43a8c8ba2a1d44093b1721caa7b9c8d95688915a8110a9d729dc428e911e590e947c550eef41bec214e618c264c73747821c31a3e4a6113245cef929cdb21ec18d1f150f60932131a1421e4e11e8739b650610a40c31a14df1b2323a43e4c6858ac3440e6e1d537429063d80c2818f98a964c7253a431a150e8f4881ec872ca144288748c54778838db655a36488a0490c341b2810c6878383ee429986c9c364de464d931829c0b253cb4c7370a74dea7113984ccb60f19408fb86c4dcaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block452 : Impossible (0x8400120008400000000000000000000, 0x20822aa6dbfb0000000000000000000000) :=
  checkBlock 8 8 13 0x91414244e5508850e98aa44e54198c7da1a12272a8483b768212e509cc729f6830f93950620d1150c1c72885394f70577813a6b83c0c2250705131818a305981a0e1afb15a3b8569233b5190d092c853a8981b741b2e520e91508486062729986a45ba631062742850a2662b0d488a356841a8df61b22b5f61228372ca43b8dd5189d10610aa18aa44c70d93c665e870ad7d84edf66ea0c20df6a39788344c72907051214884e4ca9d364489b26941b74c63952114690bec729031315a519f2870914b89729c25d0ead3990d2144b885a1bec21687334184bb946cab6267b12142841a15ca1ee721ca5b122dd0dd6c9ca83938d9122a139626638c8394c6399ec46cc68c84491e7b82a0c364e5398f90d99689d999ac244ad7ca1d06970e513a4b95a4a45165242d0dca833dbeddf17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block453 : Impossible (0x8400120000400000000000000000000, 0x822aa6dbfb8000000000000000000000) :=
  checkBlock 9 9 15 0x7749a5c243191dc468829acfb389052327120a8d3be364151586a4d2e17c4352e1cdba9343a140858ba4d2e0e30d4389708c9df2f2768d4ba4c42cca877d8f921dba91046a4d165190d20ca1042c3450bbd268b11a1df297d88523442c3632a34383d92240a354e29c8ca4c28e330724e89843a647da2f132364ac236770d46e0a237193bdf693909191a5465712215d3244c51a32233214cc1477942fb8b88d28c77bec46e0a1bcef0e277a65f6488379a54717499cd2ee5032a4526093a4e0eef4b8852669721645e527346c22e8d948a728423443942ef83a5d1b45d272725253839a35074b90b22f2925d43138c842cde22c859cdde2061de7346ca546870a38f849cbe4e277290e689c651a0ae930a30a397a4e531706510e468ca93069328f6469ce233b77a5df623442c9b49cdc4989345947290690de3d984439071ee5265061838918b9cd1a1cd36970938391b11b1781a9dbad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block454 : Impossible (0x8400120100012000000000000000000, 0x822aa6dbe90400000000000000000000) :=
  checkBlock 7 6 13 0x3ec0e6829fc1fc719787132a455a51bc41fc3fa5f075690b166fb0fe03e9dd5a5f2ce16f148887091858f13b8f14160e4a9bd461053ec4b77a8c15ce207b19414d219522ad4bb9442c56c1c97a16f14388ccbc244bf0b10b2f90b59a3c7891517e5e454464f17297e167f418713bc394711caef2c9fc389de1e2e51ca713fcbd2e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block455 : Impossible (0x8400120100010000000000000000000, 0x822aa6dbe90402000000000000000000) :=
  checkBlock 9 7 16 0x11afb4ea3caf1f63ecaf1d52228caf1223bd4697729bc479060ea59a3de201153f98cbe2447359a0df603f98c7541cc472825a1d6627d2f966838a965e28f4e82562a41c89c55f6254959b43e86d4ac1de20ba0fb07225ca95419fd46233150394da395471737bec1f2ad112e53b8910ea0fb0d83b94c60eea3041e5a8ab94fa12d72a2a774898cca0fe4b47f0ff077287f22ae508cc35318a9d5226315a25b137284c486729d52220ee5519dcdef157c2c146830f93f90b1f27f57ab5e20ca25d5ead4888d11a4648d4b84ba3441ccb2f78c94568f106d7dc5cca2069710d9388f99632f197832bec32bc617150970a38591b39272234da917dbd53a1463c53a9708c9b52f1724e949154a60a0feaf0da9b7884bc662e691157890520e4e61af120686bee4e12e83115958977da8c1ad2eb3267278c851bec8a8fb51a5ddf2f16622aaf828a30a32ce2a2cabc4e91551a0c22b13579466f7d8b3274979150da6fa3a0aa307d2760e44966af78c2dca87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block456 : Impossible (0x840012000c010000000000000000000, 0x822aa6dbf90400000000000000000000) :=
  checkBlock 8 7 14 0x89a5c3960a245ba9b1660f240a2c1ad024ec0cfe4cc770204de7978c0d3613a732cc9989d89a5c1b2737dbbc4889137a6e2e7b0b320e7f729b2166e58c8484e7150b350b960a1fc489bc276423f9cd070918a890bbce67b0e61cca13dacdf60793ecfb151f20793fa427d8a93126cf64548acc472a6cdf130f7030e63ecf6b378c2c4b88b9ccd27888b2cc59872c3489a752f178c91309d3d8fb033f8869cc48848c55e209d83becf1399dc829e3030e678942b3859051f24b8fe25d3a730734b84a52e5312e7334c9dde87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block457 : Impossible (0x8440120008010000000000000000000, 0x822aa6dbf94400000000000000000000) :=
  checkBlock 8 7 15 0xf10a1819e27f075215433b1134b83f9defb1de2866651c149387d3fbc4d22147f3bcf60a151a067f4644360e097789f70781c9e5e871368ca1a4541ccf6ef7d8fb26c86c554240c89c64ef4bc5c4861a21a27546599dc8f06d3bce61dc15caab3899ec245154e9132ce6e0fa77147172ce1a8710d8b8775192110d3bc56266f7d81dd12fb146868a37d88698c868913ba8cdf151f61226383c9c488fb276424489393b908911f65a6324e9092151cfa13a32c852d489de2a4644ecfb2d8382466f2d59c4de21b451911779f44dcc64a8a34283f98c113a1d443fc34e618d1e6d3486d2263bc63444fe7343425b1331bc4fb150439a4868738a927828d9968a31fde27d3193777c1c4290e0878ccccd9398fb869210fa8578acd430b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block458 : Impossible (0x8400120008010000000000000000000, 0x822ea6dbf94400000000000000000000) :=
  checkBlock 9 9 15 0x274d91367d0a11fcf58a89b81cdc970d98289b24ed96ec5c3186326cd244c18cf210a3695ea3311f4fe0b3a18ef23e626d8c91b495b22853107d10aa1398691e51e7f037c5c92c1cb339b660a41d1306350863379fc4c4c6d978c2c23cfe4d89b3e83d88a9b27377bec0fa5b4e82dc9db221536dd8b82630d0db158b83d9e5de7313ab312783a6224f0d3ebc617391de2cc3aa27178c8899df0b1192cd0e1fc8bbbcf606b21cee4ea8cb385ce5f60f26310a262753cc0c29e5e4ea1c8d9f21ee0e598b3328379dc28cde6306f319fe2a1eca32cc2cccb154e893c351906f3b823e1a3dd0c0e61a24f0d9aa627d31c54ea17c31c1cb30a3318329ac454ca434ea633b94e6f42c2de24548ac643a9fc47a6c1ac85868f67c8b31f209d29de3432868586842c36066309d819fe5e87065274f2379192cd030b67b3e6724dc5dba91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block459 : Impossible (0x8400120000010000000000000000000, 0x822aa6dbf98400000000000000000000) :=
  checkBlock 8 8 14 0x42c8d32b741ae2e40d1a9705f859f6216f11ca1fde25f4181ddf6650713bbc44bcfb729a52e9311612315122f1095789bad907c9f5b2a13f848bc54e1b2e50fa7d87d789fc2a8e51cad945a34365ba0fa72a843ebc4fe9313a2327b087444ca46b641234d3891ae57d846b65bb174bc4c10b78a462a1fc49a1612f1264a9be627f3d892c344ac2c4389585c4df2f10878984a9fe16dd6ca6c244e23c44ba4d4e04bab5b3171f61caf137473488fb3c5470b4385188ba751efb089a45b245d3add0914390322c23df620c916ec5d3a8d08f6c841b6422a650f6454d9234ea734ea3df614e9d11ed96ec2deab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block460 : Impossible (0x8400120120000000000000000000000, 0x822aa6dbe90410000000000000000000) :=
  checkBlock 6 8 10 0x3f48d075468272754697df622a1cb1378966161fa85becf10b23a9e28d4783f838b65cb1907d7e9138c8830ce41bf48d2fc5d2e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block461 : Impossible (0x8400120100200000000000000000000, 0x822aa6dbeb0410000000000000000000) :=
  checkBlock 8 8 14 0x22ae510708f2931f389078587177c549572898c1c4ab941c495859311849534c555a6f11f0414fb077295a7f12f72842ca2e5839e48e1131fc8590b319c62a20b0b83b9442dca951153e4e242c7c9c5223fab4def110e4892f4548ac2c42e2a8f21c3f91523e169510b25f1f3f847877c563e513ca75ca22c7f11622c431166f3fc1d5afb1f245dde3c62a1f646c83c14fb38bbc8fa3622e8dc14d2fd7292f232e5077beccad91fc49dde869dc7e93122aef728889cb2f7d92f1fde27d1fa929ca1bdf62327178a455a97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block462 : Impossible (0x8400120100000000000000000000000, 0x822aa6dbeb0610000000000000000000) :=
  checkBlock 9 9 15 0x11a44b6420b331fce21c5224951a3c443bec838df2f10e7d885a1de2911170d319415fa21d052268b93182bf4fa4a41dcef1c65f190e2f148a5dca3949287f97a16f10f143842de2874888d1cb0d0958c9064a51110e93c64ca2551afb24a4a885984eaf13fc1c45e523be2209143bee329290d25e911de2526543919022e332f43994e24bd22fb72a5db2ad030c643c51e11e596cc2c7d9e27f3a89b3f4488fef122e8c8ce464fd478fefb72848848ce5f6789d51a1fc3fc2c1fcea23c7f4190b23c569de8588347bf447dca10672966167f28bec12a2632f0e241c2e561072f13b38c2dca513fbc62a11f4684191a750ea1f51f4a885a0e564bc8aa1b0b2168372945e22368308a96616750913185f1ccea0911e965ea8d2b44551f2891997886a2a5985b95f67f2161ca569fc3f9068ccbc3649e3f8831fcbf0b788569fcfd06322e32394ff2f07f39c2df68783872b64308f28f856856cee2f1f7dbf43f4c2394f2222ad22e45db2e57dbbc6c872c1c72c7cfe44c830ad226e52bbedfa2b4e577820dfae51defb019cca8c8ad395f6fd8f821dfb2b1cb19139569ca6cbedde578b832ab43cb642b4e56c9c44191b3ed19729fc36515568d9038c65b2fb72bbe5e510b20f25995a352e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block463 : Impossible (0x8400120000000000000000000000000, 0x822aa6dbf90410000000000000000000) :=
  checkBlock 9 10 15 0x10b1a4364fe53c1c72a2e10d34a1d4221c9d45d0608e46a9c28c7f8388536616877897c788f1728f15190d1b241e8a72a36194a11b2429cb2986bec3b82161a5f388a127643c345090f073fbc65e1b27290e1cb0d8bc64778465de09e873f9965efb3488384578b644be1a83ca4429f71746a5c3e5b21f26f1ca3ac2de27d87c9fc46bc43f8d97e9e2e50d972c5d2e1ba789193762e970f17c87e994e56c9338b8813c54e8d12e25c6c92e8d7d87b3e4729f26ca35e23e478b66167f488949b2973c43e5226cb74365f6fd0694b9f27d8970a33792ef9789fc3ec0de8594b74e31707d9c4911e2a3378dd3ec7886cbc5ba6f0a3122731caf1378d97d8519be56a13fc2d0f1322e42de20ce3f8670b27f8aa84dd4e83a9fc0eaa10913bc2e63190fe1fd0a1fcf64bc3fc2d137cbc4236753f81d4fea189b75b29b13a2752e09d13a46b74be9756856bc4394fe10e7f56b646c9229d8588d1b246a1642e720ea7f3e82fce43ac2d22fb10a9c87f10b0b6cb75eab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block464 : Impossible (0x8001120000000000000000000000000, 0x826aa6dbe90000000000000000000000) :=
  checkBlock 8 9 13 0x870254fa733a8399f5420fa5090e734192b84c2c4044ac4d0edd08584892cb616236af24c2465e10e9113242c3c498d24888751a0c1232541841a161f0947c2dbab3048a1dde45c42cf54216685122a301ce26870d3294b89753a344b9320ea9750a6dbaad107276a3c2e6e4450b2170f11741840c46034b21611eef8b885cccb387828d0f3b809843684050eef928a311a8188a5e5a20d010874da5c46a9c22f014385190b2b85a3c25a9298616af1254bc260a2bc878af8990f9793c40d0624b3110a4960683166216630f47c2c95a1687a3624b0b08585c3d0147a6dbab5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block465 : Impossible (0x8004120000000000000000000000000, 0x826ab6dbe90000000000000000000000) :=
  checkBlock 8 8 13 0x12e0e68738883a1d229309142447c2d0eb30ea4b91e29c41a5c8f4382ce5687a63171454bc40e8a8f8ba4632af126435131229321e86cbc9e4343a90e23cc62ce2693094ace4a166479844992b2f8b3438874b4c68598859a0627178c88309132cbc86a12b306132861519bc2050a21c6f126854888587a9c0eb250c6508a13aa143ac0d061468710651cee8e06317662611313a820e772f244c68587a3e16101308809850b2f10651a5c1bd4f1b0873e8872032f0973dc3d0a113308af1709399a9cd20873a88742985430d26218442842e76613dccca38792d2148980a3d36b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block466 : Impossible (0x8000120000000000000000000000000, 0x826af6dbe90000000000000000000000) :=
  checkBlock 9 10 16 0x2148b88582a5c1f5314550a06185c3cad8486d0fa6b10136880cbe0a87042c144150b013e82cc155a934bae42128f8a845d0210256c5ceb0908b9d51e858282b48384c14358e69988a9cd0f174b856842a0cad84c144b88f41848cde171550abc23c08595c6cc2a3085578af20c0b28522656a34798e5a106852e44da8c4250620d4625e6310a839d90f0de44a8d368f09120c42a048ca3cc6af858234de44a3c4ed1e19c9b5cc0457a4425d021b484c551e8311e5c83eae6024051544a8d0e0a183a232d4242465a8a93b12b96c5d2f1b0ea829019690510680cb50a4b50110a8327844cac42a0e624ae128f20221442a360a026c9a8733a144b8359344b8ce6142c065ab949ad4468a111910e31a9d429122e8c9194b90b45c4391e8323245d1e9150c555e1122251e8d27626d2642e1e2bc5b0973aa573726e1472985c3cfb1522a0db0b14e9b0a7348af14e2448357c2c48a349a1268312629cd3519483791f0b09347a6cea850af9b88f2be1614f0f4dc56762bc49a6c4ae82122af859266989c356ae9 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x8000120000000000000000000000000, 0x822aa242200000000000000000000000) :=
  (branch 99 (branch 91 (branch 92 (branch 108 block0 (branch 114 block1 block2)) (branch 106 (branch 90 block3 (branch 88 block4 (branch 86 block5 (branch 84 block6 block7)))) (branch 90 block8 (branch 89 block9 (branch 108 (branch 88 block10 (branch 86 block11 block12)) (branch 110 (branch 118 block13 block14) (branch 114 block15 (branch 116 block16 (branch 118 block17 block18))))))))) (branch 106 (branch 95 (branch 73 block19 block20) (branch 90 (branch 87 block21 block22) (branch 88 block23 (branch 87 block24 (branch 86 block25 block26))))) (branch 88 (branch 118 block27 block28) (branch 118 (branch 82 (branch 95 block29 block30) (branch 76 block31 block32)) block33)))) (branch 100 (branch 95 (branch 103 (branch 114 block34 block35) (branch 91 block36 (branch 73 (branch 81 block37 block38) (branch 133 (branch 87 (branch 116 block39 block40) block41) (branch 55 block42 block43))))) (branch 94 (branch 90 block44 (branch 81 block45 block46)) (branch 103 (branch 92 block47 (branch 110 (branch 87 (branch 91 block48 (branch 89 block49 (branch 88 block50 (branch 86 block51 (branch 84 block52 block53))))) block54) (branch 114 (branch 87 (branch 91 block55 (branch 90 block56 (branch 89 block57 (branch 84 block58 (branch 82 block59 (branch 78 block60 block61)))))) (branch 91 block62 (branch 90 block63 block64))) (branch 116 (branch 87 block65 block66) (branch 118 (branch 87 (branch 86 block67 block68) block69) block70))))) (branch 92 (branch 114 (branch 91 block71 (branch 73 block72 (branch 67 block73 block74))) (branch 118 (branch 87 block75 block76) (branch 119 (branch 90 (branch 73 block77 block78) block79) block80))) (branch 91 (branch 87 (branch 106 (branch 80 block81 block82) (branch 110 block83 (branch 114 block84 (branch 118 block85 block86)))) (branch 90 block87 (branch 84 (branch 122 (branch 110 block88 block89) block90) block91))) (branch 90 (branch 114 (branch 87 block92 (branch 82 block93 block94)) (branch 116 (branch 87 block95 (branch 82 block96 block97)) (branch 119 (branch 73 block98 block99) block100))) (branch 89 (branch 114 block101 (branch 110 block102 block103)) (branch 88 (branch 87 (branch 110 block104 (branch 116 block105 block106)) (branch 81 block107 block108)) (branch 87 (branch 133 (branch 106 (branch 114 block109 (branch 116 block110 block111)) (branch 114 (branch 82 block112 block113) (branch 116 block114 (branch 118 (branch 86 block115 block116) block117)))) (branch 139 (branch 67 (branch 110 block118 block119) (branch 55 block120 block121)) (branch 67 (branch 151 block122 (branch 106 block123 block124)) block125))) block126))))))))) (branch 96 (branch 94 (branch 110 block127 (branch 116 block128 (branch 118 block129 block130))) (branch 103 (branch 95 (branch 108 block131 (branch 114 (branch 82 block132 block133) (branch 116 block134 block135))) (branch 108 (branch 92 block136 (branch 90 block137 (branch 87 block138 block139))) (branch 114 (branch 90 block140 (branch 87 block141 (branch 82 block142 block143))) (branch 116 block144 (branch 118 (branch 120 block145 (branch 125 block146 block147)) (branch 81 block148 block149)))))) (branch 118 (branch 82 (branch 95 block150 (branch 125 block151 (branch 130 block152 block153))) (branch 76 (branch 114 block154 block155) block156)) block157))) (branch 95 (branch 103 (branch 94 (branch 90 block158 (branch 81 block159 block160)) (branch 92 (branch 108 block161 block162) (branch 91 (branch 90 block163 block164) (branch 106 (branch 90 block165 (branch 81 block166 block167)) (branch 90 (branch 82 block168 block169) (branch 88 (branch 108 block170 block171) (branch 84 (branch 82 block172 block173) (branch 81 (branch 82 (branch 110 block174 (branch 114 block175 block176)) (branch 76 block177 block178)) (branch 82 (branch 78 (branch 110 block179 block180) block181) block182))))))))) (branch 91 (branch 90 (branch 94 block183 (branch 106 block184 (branch 124 block185 block186))) (branch 108 block187 (branch 84 block188 block189))) (branch 73 (branch 94 block190 (branch 106 (branch 133 block191 (branch 157 block192 block193)) (branch 88 block194 (branch 118 block195 block196)))) (branch 133 (branch 94 block197 (branch 106 (branch 90 block198 (branch 87 block199 block200)) (branch 88 (branch 61 block201 (branch 55 block202 (branch 108 block203 (branch 90 block204 block205)))) block206))) (branch 61 block207 (branch 55 block208 (branch 106 (branch 90 block209 block210) block211))))))) (branch 94 (branch 90 (branch 110 (branch 106 block212 (branch 103 block213 block214)) (branch 116 block215 (branch 119 block216 block217))) (branch 81 (branch 103 (branch 110 (branch 106 block218 block219) (branch 116 block220 block221)) (branch 73 (branch 86 block222 block223) (branch 67 (branch 86 block224 block225) block226))) (branch 78 (branch 116 block227 (branch 118 block228 block229)) block230))) (branch 103 (branch 92 (branch 108 (branch 91 block231 (branch 90 (branch 89 block232 block233) (branch 89 block234 (branch 87 block235 (branch 77 block236 block237))))) (branch 118 (branch 87 block238 block239) block240)) (branch 91 (branch 106 (branch 90 block241 (branch 87 (branch 110 block242 block243) block244)) (branch 90 (branch 108 block245 (branch 110 block246 block247)) (branch 108 (branch 89 block248 (branch 88 block249 (branch 86 block250 (branch 84 block251 (branch 82 block252 block253))))) (branch 87 (branch 110 block254 (branch 114 block255 block256)) (branch 84 block257 (branch 114 (branch 72 block258 block259) block260)))))) (branch 90 (branch 108 (branch 87 (branch 89 block261 (branch 88 block262 block263)) (branch 82 (branch 89 block264 (branch 81 block265 block266)) (branch 122 block267 block268))) (branch 110 (branch 106 block269 (branch 124 block270 (branch 88 block271 (branch 82 block272 block273)))) (branch 114 (branch 87 (branch 106 block274 block275) (branch 82 (branch 89 block276 block277) block278)) (branch 119 (branch 82 block279 block280) block281)))) (branch 89 (branch 108 (branch 88 block282 (branch 87 block283 (branch 82 block284 block285))) (branch 110 (branch 87 block286 (branch 84 block287 (branch 81 block288 block289))) (branch 114 (branch 87 block290 block291) (branch 116 block292 block293)))) (branch 88 (branch 108 (branch 87 block294 (branch 81 block295 block296)) (branch 110 (branch 87 block297 block298) (branch 116 block299 block300))) (branch 87 (branch 106 (branch 110 (branch 82 block301 (branch 76 block302 block303)) (branch 120 (branch 84 block304 block305) (branch 114 block306 block307))) (branch 108 (branch 110 block308 (branch 86 block309 (branch 84 block310 (branch 82 block311 (branch 78 block312 block313))))) (branch 110 (branch 82 block314 (branch 76 block315 block316)) (branch 114 (branch 80 block317 (branch 120 block318 (branch 75 block319 block320))) (branch 116 block321 (branch 86 block322 (branch 72 block323 block324))))))) (branch 81 (branch 82 block325 (branch 77 block326 block327)) (branch 77 (branch 108 block328 block329) (branch 75 (branch 82 block330 block331) block332))))))))) (branch 91 (branch 92 (branch 108 block333 (branch 114 (branch 106 block334 (branch 118 block335 block336)) (branch 87 block337 block338))) (branch 106 (branch 90 (branch 110 (branch 87 block339 block340) (branch 114 block341 (branch 116 block342 block343))) (branch 87 (branch 110 (branch 88 block344 (branch 86 block345 (branch 84 block346 block347))) (branch 120 (branch 86 block348 block349) (branch 130 block350 (branch 135 block351 block352)))) (branch 84 (branch 82 block353 (branch 122 block354 block355)) block356))) (branch 90 (branch 124 (branch 108 block357 (branch 110 block358 block359)) (branch 130 (branch 108 block360 block361) (branch 133 (branch 108 block362 block363) (branch 108 block364 (branch 114 block365 block366))))) (branch 108 (branch 89 (branch 82 block367 block368) (branch 88 block369 (branch 86 (branch 118 block370 block371) (branch 84 block372 (branch 82 (branch 87 block373 (branch 75 block374 (branch 72 block375 block376))) (branch 80 block377 block378)))))) (branch 87 (branch 110 (branch 118 block379 (branch 124 block380 (branch 65 block381 block382))) (branch 114 (branch 118 block383 block384) (branch 116 block385 (branch 118 (branch 86 block386 (branch 72 block387 block388)) block389)))) (branch 84 (branch 130 block390 block391) (branch 114 (branch 72 block392 (branch 75 block393 block394)) block395))))))) (branch 106 (branch 92 (branch 114 (branch 73 block396 block397) (branch 118 block398 block399)) (branch 90 (branch 110 (branch 88 block400 (branch 73 block401 (branch 67 block402 block403))) (branch 114 (branch 87 block404 (branch 82 block405 block406)) (branch 116 (branch 88 block407 (branch 73 block408 (branch 67 block409 block410))) (branch 119 block411 (branch 133 block412 block413))))) (branch 88 (branch 87 block414 (branch 84 block415 block416)) (branch 87 (branch 133 (branch 120 (branch 76 block417 block418) block419) (branch 139 (branch 110 (branch 82 block420 block421) block422) (branch 67 (branch 151 block423 block424) block425))) (branch 114 block426 (branch 120 (branch 73 block427 block428) block429)))))) (branch 88 (branch 118 (branch 86 block430 (branch 65 (branch 87 block431 (branch 108 block432 block433)) block434)) (branch 124 (branch 108 block435 (branch 110 block436 block437)) (branch 130 (branch 108 block438 (branch 110 block439 block440)) (branch 108 (branch 87 block441 (branch 71 block442 block443)) (branch 110 (branch 90 block444 block445) (branch 116 (branch 90 block446 block447) block448)))))) (branch 118 (branch 82 (branch 92 block449 (branch 89 block450 (branch 87 (branch 133 block451 block452) block453))) (branch 76 (branch 92 (branch 73 block454 block455) (branch 87 (branch 86 block456 (branch 114 block457 block458)) block459)) (branch 92 (branch 89 block460 (branch 81 block461 block462)) block463))) (branch 108 block464 (branch 110 block465 block466))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = true) (h97 : c 97 = false)
    (h109 : c 109 = false) (h101 : c 101 = true) (h127 : c 127 = false)
    (h121 : c 121 = false) (h115 : c 115 = false) : Goal 198 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 198, (0x8000120000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 101 ∨ i.val = 104 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h101
    · exact h104
    · exact h123
  · intro x hx h
    have bits : ∀ i : Fin 198, (0x822aa242200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 115 ∨ i.val = 117 ∨ i.val = 121 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h115
    · exact h117
    · exact h121
    · exact h127

end OMA.APblue115

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightblue115

def c (i : ℕ) : Bool := (0x200044122000840019400120104202280184011800201000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = true ∧
    c 97 = false ∧ c 109 = false ∧ c 101 = true ∧ c 127 = false ∧
    c 121 = false ∧ c 115 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 197 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 197 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 197) (d : Fin 99),
      0 < d.val → a.val + 2*d.val < 197 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 197) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 197 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightblue115

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121 h115 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APblue115.forced c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121 h115
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
