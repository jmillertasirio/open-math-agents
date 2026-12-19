import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 99, 104

We need only positions 0 through 208. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 209-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
automatic closing steps and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcase99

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
    let pm := pickMask g (tiles g (low 209)) s
    Masked 209 g pm ∧
    ((∃ p < 209, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 209) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 209, AtBit j (pickMask g (tiles g (low 209)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 209 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 209 := by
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
    let rj := Nat.land s.1 (low 209)
    let bj := Nat.land s.2 (low 209)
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
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 209 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 209 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 209 ≤ 218 := by decide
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
      let rj := Nat.land s.1 (low 209)
      let bj := Nat.land s.2 (low 209)
      have hvr : Fact 209 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 209 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 209)) (Nat.land s.2 (low 209))) 0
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
        have hx218 : x < 209 := bit_low.mp (bit_and.mp hrx).2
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
          have hv2 : Valid 209 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
    let M := tiles g (low 209)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 209)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 209)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 209 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 209 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 209 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 209 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 209)) rStep s
    have hs1 : ValidM 209 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 209)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 209 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 209 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 209 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 209 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 209 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 209 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 209 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 209 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 209 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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
  | true => probeClose 4 4 g z.size rounds (Nat.land z.red M, Nat.land z.blue M)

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
    exact probeClose_false hn 4 4 g _ rounds j _ hj hle hvm h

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
private theorem block0 : Impossible (0x200080090a000000000000000000000000, 0x22a228240200000000000000000000000) :=
  checkBlock 9 8 17 0x2955a48c54a95aaab1da56876a232315280a95aac90d5918ad12397a154a29ca52b4a160c146a852dea2c53a88a3c588b182ab45682eb865e0ad8c94e9d4b62690a0ad510e4493a2754ec1508ed41496917434bc89a0a25a87a184ecb4a197b55571520a455624de2220aa123582222ab0ea27562a10879b95664a0af90439d54282b055b0920a1157a9da8588888bb4a54543a91576a0af95683aab5053d48b15a9b10537a9d821bd113b4275f2ad22c12a571224a9bc2253a4462a275f28722e86ab20a2546fa1837d2c37c8ccea76a829e5ad5162454d3110ad295da8aa0a6aa14276627c9824154a45562f515a6a93a448630e66f53962a147c3c2655a5c9362b58211e23d6253a2aad354538214baa73cb060a30423c9391ac4a71821824f214899690587a951a0892c65e7711258c4488a5a5284bcda45c452d8aab4454ee14aed0738ea2a8996850d2b23116a588b5556e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x2000080090a000000000000000000000000, 0x222a228240200000000000000000000000) :=
  checkBlock 8 8 18 0xfd8f843c7d4607ea84df0f08520cda60947051428fbfd4e050e1efd3963e9d10ab116254a4c908c13e50f47dfaa79d96c234c97e8f1324935480da9382ba56252811ae9354c9304f12dd6c609f28343c7081d52a589b4c12960b4b53829ca582d2c70c3d466b0d625e6f1aa6086f42a226b5389192f6a90d334981ae0b4b12653c8c214d653c3d472b050a262a3c428e0a354dea54988ca84830ce51a770f15a6a94ac94ea2c6a87cb562a3f43e5093547c9aaa34385b45c7c8f88fbe55a087d0caef96aa853a061454ee4e82853b1543ab4e9050a1d3a050a762a84a1d5a72a8d623e4e9354449021a5226f0d52654288a0d4eab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x80090a000000000000000000000000, 0x2222a228240200000000000000000000000) :=
  checkBlock 10 8 17 0x76c65f260bf45293d539621caa576c142942b4ba4fd92559ec3852f539620eda5a4e3f4bd1ae5829f206a8275aaab76d2cf7190ab2b5da2152f3047f2967b53c15fb1f0f90fd354c1308f94450a7b1fa88a3d4e07b53b56523f47ea6c13a5b7c88745d0ca71ea03cbe556d53042ac852e5f2fd4e84450a87274e5588c13f4f906b3e5aa32479239835f0852d85b5595d4e7b8f88f2226a8ad13a4aaaca77e9ec10b052a6226aa943c8ab23ead438ad58be5db0f1e221c519d29b5088fc9c90b260218256a2c9b848498a77ac74153216ac5484b25fe1da3b4f97a850be55b3914a455eac1051bd63b25047cecd6294a345b561f331155599229c24a6acfd157693d4548d29cb104394ea99fa2aed88bd61e093509e31547443d3d53a2b1113b8785395a7b64a2a2b4a932498a2b1155bb5fa26e55cfc78858ab543150b18783951b0f3265229c7aac4163479bc55571110f2adca74b86123f5090379ee4229d1f7eb241e54ef11427a9093d4fd39622ab7f878a948795698a221271d49498c3cf6528911e5823c456c2449b94909ca7b294444a137b06520e664cc41ccab3a87ecc61e7b29443cba50b063ea70748f649d468d2b61223ee923f1172ac45682e51647c44ad11eb121ea7378912c55608756ac49490a8ca12a750c544a962297213f414f113f61e445573f3d82ae22e53f66209137c8424e8d2ac8588b954a3a4ad2ae2aed82cac23aa1538274f15682155b3910b1176851c7ca76ac3c1569d56850a3eab51847d3a23e9d56a22ab588a115aab74c55f223249bb43a54ef11268fb94284f153849bc497a84954d8e555c55fe29c126a329de2648a747e96222a7879ec419e2528a964a6c03bc468ee5275320898acb43b4e53ba234747d464449d29c87c7daaab808ed1d2b113f8a982968b126ca372c7c1ee5e49442947115284fd0ae522274c552758a4c10b250f64f50a51c465a2b58230496c044452a5890a48bb6420855692a50ba4a335414b2b509573f0e94a94a142e92e4f9429232d14228506c18a8d514a9311aa1304a682d9933d9293d4065f2d78a9e0b23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x8100090a000000000000000000000000, 0x22aa28240200000000000000000000000) :=
  checkBlock 8 8 15 0x1016095b1d0852855a12650c75156acf410160bd4d98e9013d455aa62a21e9b14eab92cbc2ae9b56a5e26a0e552d2c8333a5e9b6a87d2b60f210d5474ad0673063af55388eaa5b2e90a6c650f7686a9faa70d58ca0eed4982360aa75086a8f260a9dea1d30524223aa974bd4ed14e29d423a5523b5055cbf5b32b06ac04569054cd0aed046936ad3c9aa74a9e9220a52a9d42202a541482b54e9105529ec20f059490776cac728a514a42c15820f275414a7265aa74a6d26053ba50746c151520aed6cc8c5481aa7d2d9fd4a569561aaa52aca98086b22c2d8f2748d6a74287498295956a75085b14a7491511552a0b296085493f5735d2c94cac41d66525072354a8b49841d1b054544e54e548851730546bf5b313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x8000090a000000000000000000000000, 0x22ba28240200000000000000000000000) :=
  checkBlock 10 9 18 0x7b1b222a9d85bf429d2a9096242cc608d53a6685ac442d662168d4751553bf412b3329d2ec110b598a93e54ed53a899a029b03f67a4d5b285106a98da9e2e08a99e16fd55c3c3664229cc12c40bb3542b6637050d554887aa636035a373d529524a962858a81113cc6d0b46942a77eb24107191eac9a69251b30f324ea2331f0f2f516252b660a47cf54149795647e0b1520ad98389d32487a0ea912e2e60a93232838ab2e4c982c7c828a955b6441427573198f90512a54aadb31b24a2555647d0764c2dfa15664c54fd20a4cd2364895a1e792722332b7ea3437a4642d238a92b1bdfa2549b4161ec9a4a1446e0a918b345427af92ce16fd46d9248515192fd061459dd571f5688da5c29ca97ea2a46c3ca5e431914a29c53a5d530f0fd8580ea9b5492eb34289d05b539664bc6e3e7ab25aaed055ab4f5192d55384bc8c8f9eaab232c97681831f4460a0a991a850544482c7daa415eaa72c4828ab14f194163e7abb6362b41528d8fb551912346e3f05848416924163e2970589a9c254a98f826a952b60b1f8dbb5fa1aca722e9511747d1af51522a4b18dbb42acb111a23e8d25556a976c8c46842aa5db1924660826c7191982a74291b25695848a5c6c4baadfb056cba4235620b31ed1a4bac622162e93f50b7a84adfa7b14e80a644c92e1ec974aba5b20f6932131f46c9b0992261604e4da7726c73859d2996caac2adb2213490ab86b66660ef49182d98589ca5c9b0849ec9797ace3e3044bacc8bac5268d9191518c589d4859fa58a644942ace64b90b2b5388d1570b58a03112168890b7e8a729582f5116858909da858d829d1b2b4062223aa76084baac9587b25e7e98982a77eb661e3a4d50d98891187cd4234ab25cf69b0a5a9e3e0ab3c973497684b90f4c982a72e5b2fd23e47c6aa4ced46852b04ad1b2e94dc8c3b656919d23646ca232b22b1f9a829cab95b64ed06aa9d2f1f7ec6c23e0e2996ccbd113a46ca228fc6e6a0b9a494b46e3e88a9c6092e55972d97ec4e0ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x80010090a000000000000000000000000, 0x2aaa28240200000000000000000000000) :=
  checkBlock 8 8 14 0x25a64bd446e5a096a56470955b547a864a4e70a84559e2a96ac5427c8f4688a9bd6624ef146450a464bc7d52931522b454bd61229ae1324f519259956ad8aac411e4bac4b3428b34891f4b43d6b6999198faad5246c2c47aa54d524552ab0974284b9f5524895b19146215624886356858b865656d1f8dc143552d9da362b64e20c918c9c2c98a84ae0b1f04691d46d2b2d558858caa4c91151318fcac55c6e0a2369f2ccab0de8f64ab5faed091c151a1da855984692eed2321ac8da8c9325d1b055891d48d1104ac8d1a4bbb552d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x80000090a000000000000000000000000, 0x2aab28240200000000000000000000000) :=
  checkBlock 10 9 19 0x2c61a9d41424eb3828a90f254cec5c942c94e82e61e2aca32e5929d8a824d6655c1421526558ab4eb26163250f80bf4266e14ea2a7e83651a51d7d3b46cf91262553ad508d51962859170d95891a6ac2cf9928934191514ad927485ac52aa109aa54a51aaa944854a94f908d54b553a25d152a562ab9688fcec0a94ecce5ed504ac7d014482ad528d58c449993b58be4449011333ca5d154e86aaad01202a35488d2428a9529d58b861e46d2112e12f0f95a3685b660a2ccab084a2aab4a89525d530108fa165a8aa244a87928dfa2a6129310a54a2a2351b84ac592f525a24695b051a20aa52a5ea4ac89a941132f27cd6a96a8a51060ab97aa626d511309dc9d532f415aa938a882a941ea7d52956d5808264f98b859a160afd152f5090bd62e24e459133585d49a360aa56cbc4126832e4c94e9153c55a0c69f12b78a4d520ad7eced3320c2951e4581224f9dacd070f23224e7611e775692b4ed52f115a0de33a4c9f54b24d612625c8d6ca741bd2642d3ea907ed24b94451e4fab4f21eca927ca548c5289d22d5a355530f0355153aa5d52c925a0f254cb49f7e854bd61e47cf51274ace28583bc7d532d10b46c7b968a0b5552fd05f1ec1fa5e3e8889d0e2a97ac3eb2ab4a92b1533b384294ad23e768da463852f47cac90d23e5e959ae1e8d11f9583649e47a1f3b21f2b97a362471b4fa5c9983f51e87946561168f17c5295242c3e76f106924d2a0ee275c2955c88546c8dc7c2f8ee1ad1f3b56b2404a95cee46bf67699a361199d82a682952f8a9c6eb2578f83252a574442be5f25e769196c234f20e28a91b394e8469ac4a95c6725d52f58788dc7c8a992f54453eab51849d0b3ca2a13f2d26270c7dfa952cc4688f9267891b22db27d23e4ad2685a346ca221e5268f4f91f11b7eb6447a4c3664e4ad1b7ea5546b9111215b243c5c9b32b12d49c8de28d8f122238ca41269722de2b92144ed2346d46d993845a36d98c855c54d985a940c7354fd1b4ac3b90b0b8a88acec28cab4a89f45c7c27e168d8de87a15fa11e469173b0f264a15e2ad82855cfc8f12d4b9471f11f3d51a4ac8ca1a40cece111f95a369da0b2d42846cec8cb8470bd4ab4e80be44cecd68da8c2265651aad530f0939d847cee1e49c9da570f2a5194b8892a497274f5558951068789554a149d0ab2a8c654dd44ae9a4650b2a6772f648c91b417c838c91b1559270a160b1508f1c6563d84b9464615f47c2c9711e275064bcee3218c0f26b4792f3b8790d4948dd05112365292f1927643d2795a368d073479670b82b6562ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x200000090a000000000000000000000000, 0xaaaa28240200000000000000000000000) :=
  checkBlock 10 9 18 0x29d428788fa1f2355b5413aa19691b8f84392a9d2964aa9e1e2e4da2e4a92ac4ad134eb262a2742160aa113aab2e5f214ec903cb24ea9927429d4224c53a860ad559bf41b258a649d5994e2cc3788facd331b35424e93539663654a4852d1273d3cb060a1dc225631109e8793ed925e87b55564449923e8d11347cd929c934c95b0515aab09929cb93c95a3651f44e0ac17eb94548478a926d0b3123a88b054e29c9d598a926c6a90a254b12251ea706b4d9aa274d947a944ea2229e3621daab34682151ab129409f6ca154b1b3542554e11647c3d4ac182854a1c47ac46a9b2528294ba46a3d63251b252962951aa0e68d9bd17478954f91b8f8852366f97a9c29c9b27cb18d92f22a9512aa50736c8849762a889158dac51e6a8d942413ea98d9e48711d3a93952a229560cdc4a63611a8f84c14598a52c4d50c135552871628f9b88f1669d0a597a0a43b64454a547ac64a0d92daa48b262529828f4a854b547c9123e5c2850b14292a7313a3c8da1e5128a905608d57c8c12154a8f53c3d42040a748d2a65e11aa129d1513a54ace1e6713a0ee955483baa49d8f844a5b2f416127e8a7024aa49d4a94e89152b30874ebe44ea961ed5558e1105529124bd0f599631b2127ca2a05d42c55624b496c6c476223686b1492eac50b1552a3c15250a1566fd098a55522a4a78781d52a969b446accf9848848f2a9285fad564bd45895a2b4753854e4d888ab50e0fd8fab5f212f8c9b2a52c46c8b11374f8da86a96368f12afd0e59d88dc650aad1fa46c42a3ead919e60a4c4214ad7291b588d52b42b516538852751f3b8783650b1b2b60aa5086cee5e0859d9c243cbdca46cfd82887052d4e4f358de458a93950f2f1371b87acc43e361371b20ae5478e5569ab23468950f94548a9f30f88852c8487bf63ead077969ea4644abf51b8f87ca471f08d5694a48d2b110b354bd61ed555859a6c8b27cb112343e364997248c24d3b153e44ec6d628f0b97c846cea4991aa92e566fd15223d150f2fd3b84d93f231631522a7ebe443d36b3429211f2fd8fab48a83fc55363e49dc555a3e41aebe1ae772f4845493a955387ea3421e6b46aa5663d50f0774a9231f55b5592ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x800040090a000000000000000000000000, 0x2aaaa28240200000000000000000000000) :=
  checkBlock 9 10 18 0x1aa1c24d8aea30aed57adbc355e20f73f17256be4b37e92f364d58692d4bc90a5f111f2d57a9ac20a8d2ad3654a320489364f3d9ad66052cedea6c8a39782951ef53664a3851988854946b9146559ec4eacdfa6b9f89d905889ea1fa4da8d21414af6f1e2354a3558549ab3b4b4f5649ae2b2b48d1b2221499fa1cf925dfa22c7e966448ad2e53d2c5f287a19391c28cc442acad2566a8cb544e842a6c8b10e9d5684ba2aab4a89d2cd72fd3d8f53f43566a055ce4ca6d06b5692a5c9edfb3f0a97e8fd4a8fd5cc547e856bf692192fd44572f9518e13f428dfb3b09d7e8fd4a864bf57315958f9416460aeab4641fa6d2c47e42946971053f4be559164bcfc2f83d92e3f9dace371f27e8887b28c1e52e4bd668ac65fa11988ac44b992a37c87b2352f11570c44549f2d57a851cec2f87a97d46338d5276853651f5f01e4a633a14f11fa82b651f2f252889053f4a39d86aa5c9db24f197c56562229dcbc4da94549061fa8f97cfc3d8fd9d84f5eb3b1fb0597ace361469b0a30f3253650af10d986a3e11b6cd3e4b051466a911354d30191a9c8f859b96220e31f156ad15a2c54b1114a55b55f24bc4bd0d9da14d97883caa42a49b9d8b170c6c46d628f096a35350c93592ea99d90e22a2c52ea9708792748aaa556a30894e4f94e8a52cc439571154b55eb33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x800000090a000000000000000000000000, 0x2aaae28240200000000000000000000000) :=
  checkBlock 9 8 21 0x122a144889c7c233152ba668fa853a2754ed51360a99da6a953e44bc4d5613b3d8f942a5d7225cf92967b5393f05b6aa8475204952a4c917264a3e153314ac549931350a762a11f89a5e02fd050e468da5e3e1824a89752cb6222ad0504ba965b116c82643c9330545d0a4ed1d0999ac15118fa9c8fa23010975582748f3d87b2052f3f4c44c8994ab054e27e992e44cc144cc4566d97eb9411a4bd527cb5460a431103cb062efd538709faa309da18f67e9465895c51854a26227e9ac2067226d82888a9325faa78a886be511414b111d8887ca75ab370d58e82b90f43386222a4e14e962951597e9aa6088297c5751a9e3e0f71d09d26ca7284a58e9f282b05b22a423d1b251531104ea34a99893b8890925e9b82857e5f318ba9c2adaa384fd88a0a1c2889ec88a8d4f1f0fd0a764cbdc21c2a72c623150c17e814b254db060ad99590127e1533123a6f9d882b04889ab319792109b3c91285085234d541aa62e08d42953351fa54c7426d0b056c852c14d545e02a71622c66a15cb14049ecd4fd38622325353860b1f8d89b3244d562e10a1528831ad173854e58c442631d45d1a116444d72f2554a46c889f2711178da228d58a3c086ce4894e9ca8d32452aa6624e62a16229d152c5533b11280a2aab8889d13b42c45f22951546c2c51a8ac462e4048aa74254a14089746a9c3e4ba25cf99aac5c2a303c94a9b2a63a26ca9142a54762214f3514e9b7cb04262a955a0224a4262e8d262e110e52aa53a2a42ccd72f15270a5418d172251a3e49770a8d4ed599bd47298224e47552a16aa024147e94a44daa3f44a51a7ec147eb565629556a122e4d95615682cf51595bd54e23aa510552a6429cb92a50a29c9746bf5b2f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x90a000000000000000000000000, 0xaaaaa28240200000000000000000000000) :=
  checkBlock 9 9 15 0x13aa18ab549f94e80826566d525c9aa2e2154e354ab25d3b1f0994bc065a29d0111f5062a9d648b34542cd1a6a8958a84ba34d512e858fa9e0afd25e46c8da4651b852e1466b12f609aa51a2c2644f94ac1938b170c6e0a13b191aa25622e127d56364265b31114e29d72e11b256aac405aa889b31912a4c8b926497428b328c499322cd1a16d1b4ba9e3e2ac9710a47d32b3222147114a97246b05b3057eb9424f2f7282365a9730448d1a5695393846ac5c309025e5a934685f25e6a21ab193b963e10a4196249c9c58c64214955389725562569fc519aae18a935093588969b49953c9c49d4e23f2d49e462acb14b9828d09525cc1539565985992f2758b95b2284c922cab14256b55f2414c90977088d64898a34a12ac9aa5c285824ba4cc982a9c156952b60b1508c9828d8e88d25c4baac25ce54cacc46b060ad97eba435856a2e8615b371272b29a2e3e4d5415173f4ce354aba9c3e48d7e94ad901d54a4b94ef94162a152fd295b27f9f846a9c12e5b49cec7ecac6c94eab12d5586b2ad4e23451a95b24f1fa7294a569010d655a9daa6f978a51aa72869354853f87f3f452aa52715082d2d2b2aeae52cab298499acab97a9c14ac112952b54fd49c053ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x2000400908020000000000000000000000, 0x22a228242200000000000000000000000) :=
  checkBlock 10 9 18 0xa5ac44595a3650aa529c1edca57849a36e545877364af27883abc92b64e629487cbd07262fd0ea2bd4f1b1623a9212972f3f49dc6d4e5518d0a990ff21a4c9c32f8c84e9dc0c6a99d9328525f2358a0a10a992b5fa24a43a732f09d21532b11321c29d14e99296275c26b15a8797c642651f8dc15ca09cc6cc643a0a852b45390e3f60a9908b1166b978f60f942912a52b496aa50ed5073274a94c95a1327ccb4a9274e51525523654a94f542ac61e8d08b908ad43a0e24c6ca6424e969d58813b254c9055689d6ac84243053d52209a9ab39588ea774e9396c846b549926d531b0a9338acaa65a0e68d9169982bf63e15a912a421d524ca0afd0a9394ad438a990963112226aa363886d2a4265629d07b4ea373b4763e0734c9392a54b591328fa231d9287e91f4ed660277092c14b14c8488e68756b646abd61e10e13aad9084ca7562771fa4ca4cf57faac6a813931abd36850d5469221bd0aa98d8ff2bc95c3c3e925709731f7e83da1437aa42450a14e6f54c3c48c542a4ee2a50a2e55efd1c22b4a92461e07b48a14d52b62a12d54a348b21e54a969b172937e9ae5e0d53a92648aa41dc2a696af3a87d6a83da028942848912852ea640618a952429d4ab4d932ad908928fa2652546d0b2120e56c5452caf107579cc494ea854cbf60a2342a296c55aa9358b2421e277339695ea54284b56264a4c8b0296728ca4ce29d07110ab149b660e24c49c940ff8fa1a4d0633bc065e1dc8b0eb4b1267fcce4a851fea9031a1c8b096c05114492d589ed0a24a774e8ab3fc9b21d530f1070934e8da27c96960891f53a659c87d54824e6e83c950f4150ad94c8a501f9dd569d12d2bd4a09b49405324ac2165eff4ec841b4af0af8ca5a85528f94b407c8fe5e83a4e7621e7741d57194ec55aa149366a249432d2e5a24c475ab39365161ab3922d5e21e49cb4444f654525498eaaf1051d5b244833a24f649a2d0a991b21569b264d99689957aa44e4a92148b4c86ace438be44ace2d910a994991f13293045912659c952d955a75fabf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x2000000908020000000000000000000000, 0x22a628242200000000000000000000000) :=
  checkBlock 10 9 19 0xea9b22c932845a8bf4160e41c7fa7429c88c3dfeb55588ac1d6222d0908d97ad448a2b0706b1e54e27655a6c45a9d6a5fbf5927b17e7ca0a4140f72d2a4d98dc3c5484e9425d435b2bf5884592f57cf41632596c1c57c3c43d362844154a8b378879fe3f97e2fd5e9b2c48d05d2d60aa53dc6c24c499e552508a124d7efd64a14c111a588459351f5582c50a5594f2d156a964a0a4b41ed36c11567fa757e092cbd572d414589174eafe120a75089354aac8f853884a3552449ae5e14949aa5013cb243c94260827a34ab3fd3abf7e844aa4a52c45f8a955a74284ea5283d9573d2fd3a5f0a94691622cab4ec9411d3b0111a5588d22cc11166b9788d82962a787b5441c2acc952c36428481dd569d2227b8a91b4544691550c8c16a7990a124662abf6a807589a853a84b54997c84ed2c44593154b4274a1294a996a0ad57a864aa423a790793da9d9255942548828a922d7e7529d328d049c7d2f3fc50c54449523cbd5569d03d57e5d445364247f5089b22d560ea9b648a709a3b95e9b0ee5590257a74e21fe1731f296f54695ea711a9b0f21e55657a74f6b50de44d265450e23437a228711398a4e5a47c54c44931119784c552938fcb55613737abca715e930a724d324c5157ca860a1dcaf3fc8915e49d163ca4c248934595e1fc933ca857e25a5d0ab468a91e5371113a549dc4d93aaf10ea15ab55fae10b149845c1d4a06d97a0e86cb497a36e11274987d57b55321269913a4c8349c29982ac45886d1f5328793ad53c82760ea511f21d3647d3a087448b277444af52b556a444d943c275621dc934e4d9093379b327978d987a644e52749a222748b2468294e934465e87b55561269943c24c88926ab4c97224c53a2220b1f49a654214e4e88fa9c9d3da343c93aab5ab8424210a6f538979bd269982882a650f44556224932269aa233743c37c15424d44e9dc46937112bc1451144a856ad57e8b503cbf5075a9ec5588dc3d0ab17a87a942fd20ea504ebf5ea2c6224e439c84399e44eac53256aac86a125a811b9c88939d25322c55a775587315a8dce41ce271550c8c8088ac443c8e6992b55648509495016a897c851110a10a8d88c943cc04f558c3dfee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x20000000908020000000000000000000000, 0x222a228242200000000000000000000000) :=
  checkBlock 9 8 16 0x10d28c6cab482c1c455018395aff14a7e95a14aad7c9070a746bf4ad82aac20a9328d4a5a8b54160e45c7fc54992ac42a4ca7405fa56b2421dfe3fc519ac3e509a18c97eaac2a5fe438a955c55120ff35916a526452aae020afa39fe3fd011fe5595efd1fd5c3fcaf9d93b3fd161e452afc6f55d0c671339da460a97f95f3b8a822d7eab3fe030749857a4c8b3fc8faaca353b548d8a1049c660224c49b65fa992b55620248d0b07444992b443cfd127053c532ab056a361e265074451b82ac5fe17e82a4c49a22ab022e530141d0549891c9c91c6556f108d97e87cbe02fd21e45a369aa0a415faff6ab94265fa46887ca56a56848d3b1515a4ec3df208e9de1e72a744456a5688d464a14eca5fe15649a744361e43dcaff08aa148d569b2234ab11a10a8d1fd5b3549dcb055882d513150ff3c4fd5aa9cb16488dbfc43dfe3c4a0a1eff5390f3fd63331274ea0a43de27cca49788c8fea12a50e4ec5894254cbc3e53a78992af4984b53a7115a4ec64a955c55aae908b438d541d264449320a49a22d55584bd3b1522ad50da2d62b057489dcbc126a12ad3ad528c6ac25f20829931f1fa0e930de49887296a78fa031709911aa1978274a74165ea124e2a5f8bf24c2d65a88cbe0222a9d14e4ead49b89ccbe5a0ce9382b563eab7e9330d2415271522afd1fae921a829012370572a648f8b55f816b15484b73b918083a4d069d9d8a71029d50c563246d1582b55fee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x200080000908020000000000000000000000, 0x2222a228242200000000000000000000000) :=
  checkBlock 9 8 17 0x2acb110a6a9fa3f65e5f962c90649ab3d2ad4e2a56219258a14c1356030f12e355362154e58c143d652234f56a87aa74889eab50f53f56ac908d319322848c9427aa742362250ad4284853d51aa99eb554e354468976ac24464a11fdaa7a91a9d06f6a91a55aa562e920216a829f66aa18214f69b5f83d94e8d04cd1ae94ea029b3f55620b0127a4544da757f430bfa68bf3a50f9d9333523efd6a9230831ed3b3507b4292e25c47cf641afd2343e868d1fd62e50e94ba323a4998ba4051935d349964882c1ca90d5295522c62b193a413254b55064ba1e9191525e0a2347b26635ac556770e94151a3a5253544ca0d9209758883649ac829927f08ca3483415624ca9cde1066b1fc3f50620ae91624cc651aa73da1676464b10fd5395283b243599282a5c909158289d2a562ab8f85291a235aa2ad17475211aaa974c3d057abb4768e53f45fcecee1ca8a9db073563e3f5422848a880a64e93b91550cce4623e74bb428e8fce562444978089d2851f8ab5632132b13b46a8993a4f5768d558a5c9da3e50c560ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x80000908020000000000000000000000, 0x22222a228242200000000000000000000000) :=
  checkBlock 9 8 15 0x3557ef103557efd78870afdca711e270ae420ea578a12222a5385ca394e1082d25aaf10896a94a708bf729c47092eb98fa4c43c87ca484a1ed57484c8e94d9faab0930e31f5fa1ed5728d520ee5424fd70a74879aa6081767ad52adfa264d54844691f7ec15e22ac23efd82b55ca3949920ad50a182a3efd70a9c25ea98783d51a8ca741ae5ea91265095a0389b50e936ac25d23546ac25c220e88a3441c84ba51a70afc4a51b0f1079fa6a70c15cab104ca5c6aafc5249942c94a78c9050929548b29d0b19274f60a8d6ca79786b3d89f95b979aca79da142751a548a9485aaf5878990b68b27429d1a264a96a88708d4b9325547c8b64a1412e4ccbce98c81ac9738a757e82a4dfa15ac922ed520e9311943e8643c32499429542fe3287a2cf683cec3f54341cbf45c7de235507097c860a08d4cd261e8521a5590782a4c25dfa41de220e715fc7dcaed2428a853aa4136856ac846ac54aa156b1136bf1625fc3c2a453c65ab214e8d54a4c913b14e3da14aa0f6d54ebb4a189d4d8a19983da34a953c3c1530d2d55709748549da5aba49d926d50a19f8b14ec5447e1a74854a4c9797e58c7dab0970880cf4e914a1e5053a5aa93016d1a7b82882a34b574a9c6a829d3325355072abb5e211a70a1c43d573b90e9b020aed4697e7bad87b41e76455425708d385560d59097f573a5373312e43887386562648297e710ed97a0a58a344cb84f6109294399edaabf415371f0972fc494e99da57353890512f3a4b12dcac589e27b2ad1a2724b9570717e9ca2a4bb55c21aabf21ce91826accc5b4da4dcb23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x908020000000000000000000000, 0x222aa228242200000000000000000000000) :=
  checkBlock 10 9 18 0xd6d53d4b108b3d89b1e2430892c6925cc7d4635bb4649052c42ab24a7768455eab10fd2766b42a221535b153257abb50f2f08d0b14394ec904bc7b37a9c879eb55ea365e22648d07ad465e519332fd360f5a88cf2f35a1c3d4fd3c51a5f86f539eddb171e2445ea1b28abf4e9828e913b44bc48f88d53bd5aa45c8ad0c47c8b29e7652ca78b9eddaab1016487ec15da234c90fd428a53255eed53828c8531b24404a73250a4cc31a9d52d5046bd5aa0dea764ba40e94697c57a6c834287a94e8d3255213a6b13b42a7210a4ca3552a73784ea349b3f47e90a9ca9cf6ed8b84bd4efd1fb050d982ba474880a3efd3a592274b125e8ba9d016abd4405058f91f29e223f5b24e474aa5ea415333f47ea6f1f29e7606b37aa5398bbb5571b07b2adaa2c4518b512d42a52d52c51aa71369989d098a353ad553be50974874b242ad424063ed51f2d914a3a50528daaa77893b2ad1b50c3250e3a5569b1d213251a1d368d9573304b26d46354ad21d5610ef1404bf272929ab353dc7c46cde1aa4293b351e245c6f42a34f61c48d55a9ddb231ea6c8d95f87ebb43b4e292b84d60bf4c992fd1dab98f86488d274d67f1153c51f6a8fd7088fc141554a4cafdda7b8b84567f051daf11d2729db2f0f1649c23c5db170d5789c22c4378ff0513a459393565e88a2ebf7686a992e91aaf11927892e25cfe192969e317444de3f511455175fbb6927106ab25ea355e24143f5932f08b4c93a4694abf76c941c27e92f0576ae5261d2c91d278b5482b848f9d2588a92361e3f472a34a95fbb48f86aa4de20936aa75d247c888b18fc3c22e3e2a62227526bf769c42fde21bd0f7a888926bf76c95560c9578e15f9ac2c5016485093ad508350b25d2142e940445696f5709da7f0a97aa2a3d5da276ed1aa70afe661fae112e24b3b58bb63eab8d84bcbf55b94e93c4d90769d30f0b1749dabf55ccc39413c52afd057282957e3f87bb43b60af13d82fd3aed20af155c7c76a6610576b942360af18f87b2ac6abc494ba425b2b8295674bb476d3c14b6ac05ca395db2f378729da49de305578999b2e93b46aa022144bac53311a38a75dae55fa4e4707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x2000040908002000000000000000000000, 0x22a228242220000000000000000000000) :=
  checkBlock 10 8 19 0x254ed12a5a98a691417f9e448496a547aac4e650d4a12f2ea94951124aac62a12ab112a1b4af5894aef12a6296d0957795e4fc7562ed9183b4ffa492f486023fd2b432968d8af7689d7fc8e0e2d49d18c29d072256a13e7fd347ac1d2a737e9ec31905069888696ca54a7398ff1171b0ba1cd2a89bf43bced5887eabca1445c2113485de80b865b4d4492746c09d3d9dc8924eb22249534ac41de5a889262755ee12360ee6c94e960f3594743c95e4e926e19c888b84e6ef2024bc7349873509014a51d435b2ff06c9cd6215f393652a272d98d84f07377a1b211398eac622ed9186cc9ca7384a5bbc3660224e1aff0979dcd9808d97f890d2c9577c6c76c454a29262942531ff130aed7cde11d909dc677f86757a4c162af808797689313a49943237fce452e46076952c5262024993a77202899be5e1a4a14f83696244e0b0124682bb55f27222499423b53e3f44aa4c8920aed07776ac55e50c90ccc2734b4ce93237f9ce0e990a1911918509b62ab17782969a125509ce0e255338ad050f099628952648d5887911ab150890a86ef44d0d6cc8dfe23252d0c0f6ef3e94b234ec2a8aca7e0ea6a2a52c4491858a562a52b65daad222839131124ac8c24e7d839124e491c9cde934465e87844d3a588431cc934ac8c4aa944d5213ec1d5e1264a821d2da6c4c9397a249692d20a939784c96a50c155f0743dfa1124ac8d2d0894ac442972d83a329325a456230f099246425890120e994aabdda4b4ed04a95789cb50f8ea0288a241dca63b5213984aa4273879264b4449dc93978888ee57ce49695f4b11257a9688c3cf64b4a1446372322244e9652ca1a230f14288c6cc2a524621c6b2c5261632324dc2113238e92d1164891941527570db2f89c55ded5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x2000400908002000000000000000000000, 0x22a268242220000000000000000000000) :=
  checkBlock 10 8 18 0x485391cd2a7914a4ac542b225a9f43d62734ab64415ea3d5fe8f85892b393d8a50933bbfc9f12a4f926b141429526bf1624a9ee2b0715247c4397e77152d94e889234c62a4c922a8382c71f9897c57c1cce08ea2492204e14f48d3fcf31f23e87c4488b64f6953981de0ea929c0a5d0ce6792a60e95035d2e0e384f912d41482708fb078f92b7f86cd0c4e8fb075f9c526fd12d3b8912a55e4154a12a12a6754c8cf98884443da7283d0d3321e4f95f233ccb49d2461f5625292aa98d83b9ec24d3a54a942a68627452aa4ee1526357c6c12b39a56462955311908458c5889524d1dc3162257857afe4e548af0af5fa43392a6866325a87820e44c7e5ac53b87522425a32d0d0744a555e730e612d39857994da952fd122623eafdf225457c141be4ebf83a4dfa4941954b2123692ac49194a8d9fb0504c69693952757ea0a2a47ca4649a764abf088a26b21ec2193d270da3d95949e229094b7e9ce6215e45952430ce9352a55b2990738a9fa1f221c40ac62a534ea7624420b2546e6252c8482a0e6489ca62797cbf5238f87903a9e5f28abf6220a545c84b121c630be7c9fe21d153e61f3305f486628a92522247d1a87087cd51a4fac5f27310e1cd2a254a59084c91a4acc44c91a4ea2b1d58c8db2ad0997e8774462a1f283bf5218f921455de2948f9ea9d5f896a22872fd1509d43a5a5fbe61e2c443e72914844cbf40f2899e96283aa47e952244489eca5909620f93cc3c4cbf5155fd0cc61f28aa1cbf116af99805fada253141cf98f8952a55efd2628ac6422d5e77b2415d8f8f596d0e7223b438a87ea5a7921df30f3990f23aef10f262ef969dc469625f9212a52b1123b1f09d1f532488734aabe4624421c7d58a421f55e50dde14a610e29d13a64c1d7f1526222d1283896a24c9297071324e94ef98f92120e955788fd0c3093193c1d155fbf526d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x2000000908002000000000000000000000, 0x22a668242220000000000000000000000) :=
  checkBlock 10 8 16 0x10f0c99c8c911ab139c24192892c56b150a949d622c4a92559282858d0cf6504bf1494b52ac9099927294eac45fa224a9ee2b0710f0e68d073a58772357e4a8953149d3dc7446d1262c468641c8ec54bf49829d6a8924d1564bf447d125884bd124f49c57a5e5fce5222fc4e57e57ccd3a0c71f1bcaf5483e51206d1f592899ca447c88714e669d0872441d4be9512a899884ea1c9552aa61e162978b196a1e89049a54c5224a93686298c2fcda934693b310fa9688d628bf4ebe6122a454a2429d4246844536895498c5381ad351ca24c58f95e10e1ec12513434acc61e649cc47d2f325122fe0e937eb544568646c13ac5294e30d09d2fd26888f7158385298b2143d321394be5a2273748c9310e898935fa962a24a8d23e9d84b55077c88aad4a59294e4c917e5892a7b8ac1c96857ccd3a47caf5483e6866f4444e53a54a961ed57a84dd424cb54a722a9086f4e4a93c8893e430cdd0143a7425e5fb55120f2b55398c242838f644532950de50e1ed544850d121ff1f444f69513e4aad54e7301e622a0a2a155329525a25a8b5fb551211233a54d52d54e2852d16b1f0774aa2a7126496a3ed54ec4c3d5134053a3fc27553074a89b921a1a2424abf414f30720e7ca74c938883912954c91541c1532d535314484c8fc50994a77c87983c7c41d2aaf0f9254894568650c57cc60ebf6aa4dfae1095848d905d255168d95e91c554a13946e6e96d0c6cc8d8a12182952a52349d1c217c7b909f223ae13e53a295526cb15320910ea8ca2dff1502853ab18ac249096a84a2b0513213ac5878c509ed0d0e829cd13848244e64b64689a1c2853ab18abe55a48c80a467b4441dd5252e0270a9437a6247d4a4e4c6284af4b50125e9b9531191c6c22672399010a92c622254b17acc4404e19083ba1d52a5043a24ad29e5af9a1911089299dc445014aa42732231b04acb4f24893a7b91c3c9096244487a5a73438888a158a245090557a46462c42c4da4893a35a632f0af58a5a91d0d2625b4b13a578a397516415275713a3865b2f89c55aaef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x20000010908002000000000000000000000, 0x222a228242220000000000000000000000) :=
  checkBlock 9 8 17 0x4244858a8289d24e2aff21a8284993aff3e58a2c487a1a88a0aff1493b92654d2f3fc9f88c05ca991124e9620a52dcbe5a498c5256220a184b14a50936291905797a84934ec55f213a52c550510572ac44168e3591525d26c577a8c2fe4649a22048c7c935294247c930faa14ec5443d3a48c25f24544e9232469d22e2af977b547c89d4c839a25aa13f82a54d52624fe0abf3fc6abe4970974a96a6aa9c4c9aa7f8da7c89ca04ff264934ba7412188cdd0f1164ecd42a916994a82ea74879cc36a5a4761ea96aa263e0cea9034a8c932a6768fa2453912349f254b54b523e175421ab1f285125049309e51a85f24bc50a82d554821d432f126a364a762a13a5acb51f1264b63f1d11f9bc440955fa4e6a4d63e88d1c87a3e888b596cbe02fd06913287c7d2a1f315425aa1fa953552611d8a8970c3157ea543e52284b547ea2a11a714bad54e2130521254b544a92e3fd054b51ab55885a9f2fd1f2d54341931d7e897a849383850a0493273237cc553ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x20000100908002000000000000000000000, 0x222a238242220000000000000000000000) :=
  checkBlock 9 8 17 0x2c44fa3e244958a861236b51dee505a9f66a568a3255df15588a8a3519455b25f04bdfa77c7c3c9221e53207248e527146cb4935388d2d48894ee511f46cb4935884c9468d0f1469fa956ca5c9a90d112e5469411531d4e90511a285e23c56a72a9c21b51469de8c92650a76522a44ccee50c3c444a124ce64b9dee55890d1054b9131b48c16a8d2b54e44bc482bf63e3f4e5078c14e52fc8c039a666a957e90f72a240eafd2553a23a7e9d4955688d2b5ca976cbfc8a88aad48ac166a09d83ad6323fcb50f14bc15de2745aa3a4ea5c9d890a266e87830a74815696b157eb2458a2a23e2fa9c46a1e54a25e20c98fa248a96b057791723254ac478ca4274916492622c8ca4c511528997c560ed509d6aa1a8285192256b5440a46498c924d2f48e3248dde9d8a8ad1378ea4a9d09308151912c9232272a120497225932f4ec55faf9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x20000040908002000000000000000000000, 0x222a338242220000000000000000000000) :=
  checkBlock 7 8 17 0x4be468392653c064e634648d2525392988bbc14b192c602454b177a8c2d92358ab44f8976cbf46ca0e18a930ee539423f5b30f0fd235b28086ca5d4f051def14c83c92e51ddeb113350a22c529c468fd234b187b655aff26e43c449232324c9ec164e0faa52763214a235262849353a03270a5498932854f19788498b588c05fa12658a2b053f5ded5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x20000800908002000000000000000000000, 0x222a378242220000000000000000000000) :=
  checkBlock 9 9 15 0x115a09e264bfc29d2e8a91562c142d92625f194e91af91fe7c824b277cb658a1263c63e0979ad05b22228925d8aff0d99a93a13149ce67943d8af97e897929528969272553bc44a849be439a5d8afd82a641e2a52352645436a2a4b8359266d97c244688d294a197bc41b4d21a5424cbf58a3f4931b2127238aa741266ccbe2aa50448fcd6222878f8fd4145291af1498d907949bf5050974994af19788ac7c78a4e46c57ca8c50d2f46e2a08d53a5c8ec55fa12f8a9fa21e3ad9788fd1164ba9cb16484592e97c7c4be7e25e13112a622a52a2e5f2d2c428e4625e8b3694a10e97c7d2ec58283a9dc2462a475fad9046a858a0a5a1c3cf148d2f6c95c4561e9184bc55095888b27473048d2e4a8ac8db2078a8c9d91a1c4be727f8f1274d991a5c9aa22454a3919fe7362c7c408794b943398d945a9df2ad23a106c529e463142452925a45a9c2c8f2348794a95ac536bc4126b12d49136c560a8887300eb3f82a4c9d36931065a9a1e325e31d445131f07912d97aa49d36854a4c49cb41be629cbc49689c9761f1d02ad1e831144b14274a197c55fa1439da3e9d0648a79ac3c49c163e1e450c150f62bf41327d578415253ca4caf8f93f5393f28c22526509258f9e44be768b14aaf62bc450a3e4e8a5a744e926a391c55f2d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x20000000908002000000000000000000000, 0x222ab78242220000000000000000000000) :=
  checkBlock 9 10 17 0x364a32b50711f5291a1b4809b2a597901454d9495464b55a0af38a948d12996c051583c9c3c8af4b44b4af2d9173b948971b2a5049943094687152c944f93b948f30751892a131f11a43a855ac511f4a86d25d155385197c454ba509b42e9e58a31497a544bd2b1525db2fd0778a98a0339de2aa53152620e8d2d4c509ea2a69365423652a5ac141b292a54b5829c5fa1dd050955384c682956cbf5323151d11aa11dc2363a629fad956bfc265b228ca72660a126539b29915e1153eabd266ca8d4a11a82a4caf23e498499d43a8da8150bf42727e9f52650871092c263f231258fa4d1a1f48fa348b0e244abd4aa3628929fa7112e4596c24a794b91628c43c5c92915a1c8cb622c47d333ca1c8d50b149388aa4a8b7e94a4683c8795094652a1c8b2358ad956be48a91f5687120a20f054c857a248b51a94b508b2dab64e294b55482254eb57eb241dc22d2d2ba864e05d3bcfd2d549fa475154b50949c8ea2e7cbf63e13d37c9d190839f28b4264e8cafc52952af0fd465421b5522332f3e54b15084d75f254a8e938968798ea2a89142f92bdfb1f499155349ec9c5a89352c644492a5abf6024b445a349ea5a568711ac6d12f36a4d1a45c9c4994245c648b9f22548b284b597bf54e0be8b0939be2e9192f12a52afcd32d04b4abc26467c9cd1a03e96e4673448495f254a950f1f08d4c51582a0e22c8d7c88d4494aa106b549160832fc8c35c1ca54aabc5084bce2379055fa54a93687ca5a84c7c6f212504697e86d426521b47d7cafd125788b2bd0111af952a4d8ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x200000000908002000000000000000000000, 0x2222a228242220000000000000000000000) :=
  checkBlock 10 9 18 0x2249797c04052a469770cb4d5444d980b94648a348c48e5e58a5e0ae92426a8d58ea2e23ee145c70a96648c59c853a265e8b89d31447e2237a2552d5988404c57099238552a3101489394e89d54b554a2866328c6a8ada24c51ad4653cbd2ef50a1bd6727e8f520c7aa8d5229628d53014147ec44af0a97eb667e47c38c4451bd5055286b0893847f1f24228e7f114b88fa1b3f0d5152a3365eaa59d8830e9355ea579b2a9276106fd6ccfc54851aa4d97aa0aa58b8d91b32515f0d15150c414a93bb854625aa33555e29e230191bb48082d6532725c8ba0212a7128d62c9063939521625fcce762a62ed57a82d5071525ce513a8f8b527562c922a1931747499c8d3a45497246a958b55d2135475aa7ea0ae913387a3a94a0af5064a8d058a883414436668fc3dea4549ca2a3d50d326668fa744555228d3ab174cec1ab337495f2370851a1f33017e469f2d86b20a74a672387cb428d3a0a674946775490f26a8cc15fa24a505054aa8e771f2a64ee3e45c96c153e13a106a39dce40e92ba8e76a925e1ef5162225463b83d813e496aaa6a6831fa314fd8ba8cd62321069d27dc262ce470c5474aa6662563eaf76c1c748bf3a6823a63224a80bb4bf29292a02e124ae98f86c9e4262d92c4f288b944e9124b96ae9538a70ad4e4a976838a25b24b89ca245aa5d4ee931899136c922a365da14ead728ed74d047295a7a8475ca7aa247aa5dd30f9984e662d91422b4c56c88a9b2ad99b94133333b942e106c9129b25e66364a125d4ee991898b641fa889ac6ca9cf629d32e518a3b8c588942e128e53a2a2fd4b4160e18b4b2a5157ebd41dcc22d4e5889ea0f53d8d92d4f544a9d47a5848b646cb94b509ba1a6283bd67208941deab13646c9eaed54ba506ff09ca8e1e444f503f358244f72d7a8a92449d8fa8c2beb6538a788c8e023a45698c8304a91a4e8fcd68fa8c4b85495e6b29d073b7e8b13a47e9112c4e91eaeda998c7a8d63b54e8348d920a376a3f0f1157498a39487b15470914a4a8a992d396465747d3224652cb4f52bc7aa224b65e6b51c05c24dc08335b14ed29d1f9dc3c0ef298fa3a7a8a709758ad6220a744a2a8347c7aa228fa8e5e4bc18a794c9364e95c2c54e5a92a3c9cb110ae51906af91c044852f318989126b112a7455063148fc441ae5a579118fbb431515358978fcbd46fd6a81dc74a5e3e0977498d4f411d23d63e0b57498d4ec903d499a5a24326867b1fb1553a0c454ed23ae9265b208ed0dda62a2ad953c8dfeef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x800908002000000000000000000000, 0x22222a228242220000000000000000000000) :=
  checkBlock 10 9 17 0x3a5365b20a415d2931ca20ae543e2220a3fd058a9e31f5684988972ac4454f18f89153927056a90544425e7e47c937c9cb1509d3b63e6cc3dd25321e364f98881da13b3d62c3ca5c550e12f1558be43953f8abfd5a29c4b4917688f87724e5a50a762af913f72bfdd20738ec7ca7242c512d8789d13b1574be48fa7a47441926af9084ec3c8f95ef13952a2d47912aaf2744988357b9563016ad0c276027c8ff629ca052c052653bc425d2658b960a126ff2d51109fa9de224e2b0574821d2e4893b1522a72bfc4b81e4ee7d6294e0f2c596c155a13b150917c862bc44992315368a718a589225391a934bc1412648cfc9d8a89ea4d1d47de225c8aa424ea4d1172c05ab2f04ba94369b248ab49d2c4d511f29d3ae98a8475156ca9c1f29d569d31f7f9213c4e503e54a4acfe2a385cb112968a8af78858abd1172b560244496894cfe22245d2578ad245ab1514a12d5692d2b48d74895264976ac7d4e0794a91ad562bc488947768972bd62e582827b4343962f94142765a6cba49695ed515e6a8d9456222bc77ad95c7684550e5888aa1cb19cbe50556810e58c7458bb5f2d9416223e5057489d2b4225e24ea544893a76ba5052c5ab1f0e93541e52a4e91a5b9685b08d2d93a578f879888f96ca9e1e7b0798f98a18a4ec548a92f24e2287b948f92158a3aed2221dc1cd2a3d9223c50747578f18f83694a7d25c90a4a4e9dd26d58089693a57a4f1502c5da4ec54c59c8ed09d96c55d24b4af6ac3c78878c74c513d629da2627b4eb561e3b4c527474a5b0f4fe2b1f1b210e7d4fd2d18a52abc05343a4e7d2d8ee9d8aa4df24844b86a95b3f2be2a0ef5b404d572ac428f213c8d58a92d4944a4794a9424191ad578b141da794b92d1f2af8a86aabca114321788770d557a54a172a4e0aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x908002000000000000000000000, 0x22222aa28242220000000000000000000000) :=
  checkBlock 10 10 16 0x26b2f1494b53288b84d518a25b0d18b0118b3951862c350120a5f93b1f6abe45a9ca1cdb25388f9ed2f28d2e2343da9d360f61ed631f70812f0553ab51509153b544b5aa25a7d244539063ba6c4e52d8fb862a9d7cba4a49b20f26ca9d1f8881ccaad912e244f69b122e1748c509d8a84eac53d9cab5110c55f94653b5449d470d25a2751a45425cb69d24536e97c92d162af0f625e5a294953155e8f91f92a8c549cb1115e8898ad580bb43660a64852b64c920a579b2ed9288f8a55791a47caf92bb48f9397c91f2bc9723e57c95dac5518c9414979154150d7cb1453e4a494c511d9fd0d058fbb40794dc95dad95684689ea35b351325d215198b14ed08d62a840754c98e022558aaf0e912a4693caf2964a9d27729c314734a88ea25d297a183a686711da8d29cf62a454a12953b50112a4bb15471f6abc42770d314d54e84d61a9d1aa47ce20ee8d2864ac58482bd33354642c4c6d53144cd3a4986d888731629d57b85ca434e5126d50d54361e72ac44bca44b5aa0ceb5588e12a53a4347087115b492552e2249524d52d584c7dd21930d0f24a92d74b54938a507d4aa0ad5578a8c14848794251a2967712a8d9695ed58fa4c1d496c9e0a24e8ca3e6d0f24aa0a7d6ac041c496a6279ac8af94812e8d414e223e8d569e4ad8932bce292a8df215f0511a549421bc4264b1f404af499e457a5a109aec7caf11a84a532d3991f2bd26956ab15e21d27349c389624aa34b3a0ac51c22550557a441467496e5a25b11326661d32d25caf8faa411a54ba63e23ee92c45289dce5c293a8cee1463da6658b84a947d5e9d09695f5b398549ccc58f9063551f2bd261dc3555e932b64c63e2bd2641d2d2a079879dc1e4be8b93f1f24c8c98aaf51843ea296d6c9347c8fabe0af10952244b43dd261e772fca58815889d5fabeb621e3855e5fa766615cb1354828b125546af2323c88d6aafd26e576c1c202235b30578849cac70c05ca3b447d0576bc43154225d26e59282c5260ab9c52ec52d612e1046a4e0a1e497c24415098f9ed8a29695415daf10399dca10ed2c4c53b943331c262a4d32e58396313321292c7cee1cc9e9e542c514e62a2ad90734f5057888fa74ee2326750db2ed142213313150d6c8d9274b124ac599b955a1da7729c9994ea121224292c353a2349b72a4c1529d2d61a5251d8291711b05474ad78c7c24d065388493b5b29c4693553c355a4a853a12499e28d82858c351d2544e92b21242488758ec3dda017d6ce6419264ba344152a9b72b65d2ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x908000200000000000000000000, 0x22a228242222000000000000000000000) :=
  checkBlock 9 10 19 0xaf18a0f2649ad623b6720a764bd42c5ea5299291bb5530f0b174992324405ab177a82ea0a1625fb954a1633f20c4cafca58b85fd6e4701709112c4f52bc385625c8e13f55f5b10aa710a578f52bd390b146a167e52c5c9282e6b6e180c8dda0bf80b84c91392bbb417caf829155fc5e0e20319162e104bb554f23779ec2b5ca628af2fd052c413b178aa3ee964862bd48a98a99cec579927ac5dc20fd3952f1f364832bc93a4a468af41872c7d2f0523e7a95ec92968a8af64c5c11d9aa4e4698a16d532d11ad92beb699c8dda9f082c7e761e2d52c422ab17cc8cc9064a74d91159fa1e455f2b17488907923e8794ac162b54c9365e33b070c55fa18ad578806772c8d6305355df2b1d23558a6c8c93bcc51c30f97a2d0e1826489da56c16abc408d49e0ab113ac97484b94a4a952c90829ad3b60b55e31f08c915629f445880a949929e324a8809e45b7e87d2147962b55e2354e964abce1015e7d2dcec939fac908e22af9406324bdfa15ca487d2bd172f0a17cced8ad5788f928efd70afc414d5095c156297978e51431591bbd261195291a930af358af022e9347ce24196d1ac19d85fa4c852bc4990a57cbc448715687120ca56097f3b45b14235122949523526c915e1fa5b4480f28d60a54892a48cafd264b445a145f87360a4c14a7d214ca41abd8ad502fe33013f5aae50af2b5aa15aaf6491925c5693ac958ba43f44999288c05726287cc647c88572c15621f280a4c4a9f2c55fb853f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x2000000908000020000000000000000000, 0x22a228242222200000000000000000000) :=
  checkBlock 9 9 16 0xaf2fc444c15a887926c15f8a111560afdf2a516a5282d4af9e98c929338a9052fd4a8f8d8a91f27911b2f07b5aa54529f2214954762abf88843cc6b514342c55fac91420f6af64849c7b3f526af2957ed508abe411591a1db2c1508c15a893284b52467aa031b1265ac55aa48c6ac041d64649c141aa5ac06471b1231ea2d60aa59282d4c6f58d89696a54cf52188c3c7cc2592ef087508c15a856a3456877a9582a120a438ff0fd8fa22579fe731113fcaf80c8cf621cff3bd4ab56ab940f6d93155a1ed5e18cff538af18aad7c80e6429ec8dc8d32af07348c993dab60a214e5082a94c60e70f7c843a143db94264f25292ad991ab51a24c4ac543d89d46d1e1227d2a41ec9391912854c8893e5fa48c152489d47b21643150918abe5aaaf2424e9392a4a483dbbca757c86460f67721490a0aaf8a86b0428e7257e9e5f2ad6482053ad503db647921646214750f67cbf43ab64c6990fd7c885a08993d86aa762a9313e1b532a910a498f524df20c68516d5204d4043ac9642852a53221f3313b9993349d0f54cb6222653b2740b26d4993b42a23156aa957eed0e54684964644a1c24c877e83fe2a876aa84214958a94a4cb255212a3e53305042c55f24c93ea10a97e84ca36ed0f6fd428fd4eb255e3e4429aaf50da7c9123f91549bf4314ed91885264c5318f94248abf526af06a9b62a45521031a65db2d46d0aa508f7a93214a8f14a997684298dfaa95f8ff3252307f7aa94454f597a0a631ea0c93a98dde3be368f125454e57f90f267157a95348ddf1114a464bf14f237fa0a21c246712863254a95ded509a4e83cc44ff988a98abf56ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x2000000908000000000000000000000000, 0x22a228242222220000000000000000000) :=
  checkBlock 10 9 21 0xff3b4ef111266ef58b94029622b99790758bb5b272c641cb073f5da7c8d908b83b94853054a1fa849b43850a72a12b9080b95aac1538488fad51074ab943960e255aa20eb9255fae1242215279785265ae54560e264c512ab97ebb55e10a5cb94769b284c944a97249c9389596bb5b290852cb44a90a7094a5cbb5cb0703ec55de7ab55623f425ae5839077ebb4c11250f6fd6284c9edc27c982a704292afd70893a642664f0713321099989722e4c583bf5daaf121769ca484c5928ed10ae54860e24ee53bdaab13c87cb5414ee13e5fa84ae4c10797a9de3960eb146c146a9fa7284154af93547fa0ae5608f513a4f5137e8779ff1548d076ab8552083a549d2964af51f28a94a88bbc0e72341dca7ca6472915779ead558a846089d3041d48745d8288be54a1054892a608c17eabca56a8f92946c90a4ec543ca7d1109d948af24e9d21a92a2a856cc1cd55883cac4a51ab0914252c543161202874749cdb2d06d47abd4a50c55aa4ca0ef9404446527cbd41ed072243286d9390ad50f644ae493a2a29a6f15d0a9557821327454da3ca3c449073cb5542fd708fd0f6791b20e21c60f154793214c92be5157ea7422a859684966238a644e4b94660e6ac553aa52220ff6a90a7b224f22953a1b44650b2d0e208514a7124ce499c64b9838876aa762a2144a90a2164a9912a42c444b4fe3090a1c4b9494f24e499214a686d9d933274ec1db2b11326a8f625e892948fa2e7b4287c9fc991edb2314953546a92a9904cc1c8932a821e44e913411126547c9c1bc6b44882c9e0e264f6857e8fd0a52c88b44a14293439b86397a4e91a668f1f25291958b562aaf76afc0d69d8a8479e5130794eae4af0b942afe0e0ce57c444a9625f8385174354abf57c1c27a6d236220fa36abc4aaa4b16ac240f2a92be0e8abf5ea054c454ad51eb0977857952993544a90a21a7f4e80927b4aa7452d2f4aaa438851548674285fa3c854eac4162bf2250aaf838979ac57cda428854b447a7676b16ac544853a539120773cc1d52455055c9052644e972af5fbf5dac9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x908000000000000000000000000, 0x222a228242222200000000000000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x4c0128000000000000000000000000, 0x22a228a40200000000000000000000000) :=
  checkBlock 9 8 16 0x264b759ae4146995cc8c0a1c85deab26cc139837a3e8723f215988c9bd1f51895052ce51b8f8dea35c85bc4444c950d1725b95652cf44ad25558a55bc864e29430492a25563bd720894ca3c2fcfd6604c9b67319172f19ea1c7796e136f15ca545b888a873f5593f598265673f48e1a2dd2377c8414a7321dde29437a656625a78c7d822329911f23a9486bc572a38ec2c1e5565b93224e8328d5a21646e1a12760a232142dde42e926911f3be423a90d4464e9908b22ea32ce5e8d84850b2f446620934291697a228fccd1b93c654a263271e21334d304930fa52ace56504b716f3111952966609e32f99c7c99a331742c2649347ca34b9831b5cc1418d0b3bd565b84bab4bf2dd3622e559ac25a51608ef55a1c24e32608934cc148fa1a47e661d646bf52847c8c26e73172324b53625d6f1f0b71de4b94a60a4cb316e7797f3325e51d0e3e8bd150b13d858934b8979f8bf21c992b54a24d1727b0b6093d2332f21abf91c9d7301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x1000d0128000000000000000000000000, 0x22a628a40200000000000000000000000) :=
  checkBlock 8 8 15 0x5d3b9b48a9f41b5de930da3ea243ca0ab71aa087378278a6978f91e6d0f2489f52624e9c9e423e4e8aa3f053aacca1886cbc99a8e1e1273d28e160ca4993297456260798f91e9308f97c97c9cf25192f89a64ab59a743aa32436124b51248c82c7cb628d0b1391ad1651c4cde0d72f4156e0d72f42c85bbc4d81dd469d14648cb5130f5591713348e12931d448d114f4ba23f4996a257ea50868fe4996e854d842a4d4612e7d4353e25c102a3c2c51c8e5a8907b428ca93282829d5324fc9f97497a332311259a321748728e46992269f11e3d9135992e934e87d2042a30f5191e5b8972de823da144167a2661a750519363d9e90a2165a890ef3797e5192e1d50a9304790e41224d64d43ece519289230fb134ba754ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x1000c0128000000000000000000000000, 0x22a638a40200000000000000000000000) :=
  checkBlock 10 8 16 0x4a42b4b39792121e529901e5128aa750d558975a89748d5ad504fb760a20442d0f11286d54e8829d56e21d055697e1d410f3f368bf48d124bb55055aa6c9097e1573320a45a4c3aa826ad24d20ab6e927334ad2317e2ad669d8c8dd4143bd569312651d6643a75321447521c77aac2acd63749d43ad43be66bf44a9424566164912044dc443e922d55583e93715122dd2322232742e3e87acd32112871f424d32b309944922ab6084ba7c81244097289c4814fa1c489364cc9b1f53e27daa20b15375327f1022cdaa16655a447d4ca755a28b114144a4ea82a6c1ba8194a2226e0aab12949847cfa9359b556a20a69224991129c932166899a85ac44d54164e711825597e037a2d4343cef2f59c644893e37c2c2ae1e4fa3e56915435192257e9b52c4c25d562269e9f43e9569d5a923568ab0898589121e5e12e9389ad4245563749d5a86b3752356a065226c8989385aac49956b322648e1a08144a4659c9c974ead421d3e4b91342d2244c973f87916a9126c89a1d3aad6a93348c731ba9ea1b2713d85a1a6e96f392b445c97456d242cef2deaa26cb70ab90c2dbb4d1270e3192d5159e88920444d7e45d6a714e8912055b3521a10f19568974991212344c935f9c44b9029b4eb554b0903d9669d4984e9453e0a33ecfcad09f3a87d4995b2316a28cfa1fd5b294089704b9e55a3ea7cb318259a4e0a47d1742c499364b6171324e24c9d4394f51d043a95a24d3a24e851f52d9089d1d52224e851f5832912e1d5661293a97583054c835a3c9727c1ad05498ab192264288f27e4f0b10e829124e92e21d055a91f24c36c8d135fa6c8c91943e8a848991270593bbc3590a4badd4ab91ba5997e2757210badaacb9042512ab2fd3a226b56eca502374b516a113153755659a76223048997e9b06ba1adc50d118792195bbc8ba5a24cb33bd0e45d4689c2d4af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x40c0128000000000000000000000000, 0x32a628a40200000000000000000000000) :=
  checkBlock 8 9 14 0x112ab0a34492eb92cc376224b89b25e2e1fcbf89ad4044ce63a8d529c24761e4d6121c223556a52ce220b3498ab2d5030904da36dd55899cfcdd5a9671112f5984091a59ccdbb1394a742453a7796e5982e926ab2ccb78e8dd0ef5596e9509097e5f236ef26d5659a7622112ab03ea253955a74b7709111c3394241c31b9ca129d0e155a254b150e6998b930460956a54996627cb92d4949022cdc29d1432ce1e11249aadde182b52ad0ea59e887aac1acef559cc39936286ef27cd6092b5294c1156b73e8b72d51e934a93b3bcb92cc6e91155b04708733bc8755966a50a55c91760a4c385723751555a754622a454b56e982ab093b7515305565281ad134d14ac15ca7e270b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0xc0128000000000000000000000000, 0x32e628a40200000000000000000000000) :=
  checkBlock 10 9 18 0x1cc568e15bccc2dcbf70c6c9a86aa7c3ea655a0ba9930443932a155c4c29487a6c939098fadcab3982531d95a128f27e661729f8988f91e42a948d2ac4790a5ca26708fa385aa995986ec24b90a15b956732573304cb74c128556374b90d650b053f133fc2c425ba2e455b745cb04b389838632142bf4dc6c1195094a6f5993e1093ea54a5212a15fc4e2a16e7326c3866216eb9386424664f63057528c1376c71b2cc0738aafcc1508e1425662848d2148b11d8cb04849118cafcb5528611c2755cccc59859b849e0e14c942b3374ca3062b1308d5298212572a38f87083e942ab89972af9fc7081674da0a64e1166b99389b46e321672786a3c609729f2c689a12282b90a09d5724c942c110ab393c7e16930b552820ca35595a5bc6e2a23a93c7c52851c763f3323e14aab8a855c55299382ad2a50c55371b4985ca4c226362fe2aab02fd4d93a2b3346d2645546a54e8ad4cc232a58a8b528e3e0a55cc7c1c2ab4c89b385424654b1595a4e0a2dc4851939a9411363286a539848a244e93f39a95268a8529cc4553a2867e8751891839a4d4a6910e1568726c43a94e68904da24ab43ce56a267051363da4d6e2649d1d5731d04da256a5180819cc74db3f08e9ce865a93a3e9428927f15558950958a8f6935b849aac2ad266127a4f6428c84ed3750d575d8e9cc28e6e99c554b091053184a9424854a8939814a77398a143a2546286959429fa249fc544fe428ca56a50d650a56870a52e8f243843924fa415429b4988f085918f249a6c48512a323225a9382a9572e185bbc489365ca1212b4dc1447e670904fb549956957130ef5593660855a5612898a80eab9172998ec7c157159597226c26e56b98f89b2525cc9e2705049e7ab52ce267791d29aa12462a22a919671d227051238eb563f094990d4dd1f13f3996a56a3e9189986a6c8f8935589922566182a121aab5a8b30ab2cc8995a1b21156a34889312a82adc44a0ab528d371d22a60848d0e49ace3e48c51b053f13126415424f4955b9664f50509527a898ebbc8fc4d6a41489b555b0911227cea2b456b04b38286d30442a4c3063a3060a75091c7d1311f518fe4ad1c8f91e3ebbe3a894cae616f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x1480128000000000000000000000000, 0x22a268a40200000000000000000000000) :=
  checkBlock 8 8 14 0x4cc7d5b0d0b34c81fcaa9956c042c844c7d564f9465f899608a356c2c569018f8ab2cc4aab61612e8ac84a3254b720285ab64e9108aa0282a648283ccc5275f89f4ac2d5622a9913e4ac2d6e0989e61a9f12328e1a48e0282c7c47cc627e4651c2d5a9b1251d4878e84f9e456a8e1a1464fcd456c94919d45189f3a96e48c992dd5b012663d9334b88d59824d3e59a3583058f84b4fa136bf3ad543a8792453e51cd44fa3a23d438ca543064f0585ae41d48323a3c92b4312b0b4c93e126bf20a791313991d0d71941a2a1326d22526951264c90546b0556234214ba4ae0a404832450e995988296660a64256a24888fc0519414953ca6c2564624e1682a7d7208b306763e4c1a198c10f3f8ca4e82a2a83045c650b4d93d21c954fc8c2351648acd5aff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x101080128000000000000000000000000, 0x22a668a40200000000000000000000000) :=
  checkBlock 8 8 14 0xd2a9049acc973060a40a1412e608ab27e1226d522469f5c9d63a2267fa1c899133aa6c0d6c14f92eb98289711d868fa9b2e421d2e4cc438fb133fe2a7f4cab4424425de970baa930489adcad0c143a26ab8e83ea5c94897c263aab4084baac2a62a3e9724956660a4e0ab509344d5644c1e4fa935991d4241f522ab02c9d4fa48847afd129b5a92742c873fc8aa16910fa4b9321e44c9f448c9644e4f1f4d9d425e878484563f3350e4e7f899899fd5ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x1080128000000000000000000000000, 0x32a668a40200000000000000000000000) :=
  checkBlock 10 10 18 0x59c3d0916e11a95878b748e1212a8d10e89982ab7fc740e95096a54946918ea4a24659c75fe2472d1465a9531d84b5415aff1ce763d52b41843c7412a748d539ade3f093d6662b41526f51cff56a64245aa26c8711660bfd5a9f091a38ad7faac5a92a354f956ade2603a56f1328ca93052b1d26a7f8f907533c756eb52642a5224761244dfed544c544687d2fe3a5142cc284fe4ab06563e48b2ccc189c75fe1228ec96120bf44c4daa49c2cd6b2b4244b967137a82631d7fcac9793e2d5f24749f60967138280a18eb05fe3e5364752b075609f29f5c89593e5b9ec2a5fe2a57243b052b051435463a11a5c88733966459831d7f85c8b949e6691c76121233ac745fa1254626f986892a271d08b9896660cae0ab512d16b1d1ec97989662a331133232cdfe2d499a471d84b563e1528fc252b3fc475525b91d369831323af51fe424f948a561f47c9093e5df4d0ff549f28497424e7d3fb063ab51362ccb72d4a98988fc76127fb562a9304263ad5369820998688710e6d2a63aad10eb51565c952f50f51531d3da2ad59e90d1ea3062aff042c555a7aa7e260c155972f52d417d4255b557e10999c7425687a13633985bc9e262dd4d99cc489899bbe131513244d3ec182848aac9f16e489cc4fcc139d0c1aabf558f53be769386090e9f2dca6264ab21cb739ccc2d51d17f05354da056a7d531d16f050ff56a6496a12d58a84151a4caac0755ca360a454ff05d82ae55a9f60c4cfe08f50936226752055660855a1c9546c744a8a1a54b5948b50ba60a563a4f454ca49cc751af5096c762614655c757e16e5fa8421d36b5146a933854c7426d6e55cf48e9ff1308750956bf3a8a307fa6d6e55c4c51afd22d544813eb71d4c15c8476131503aa7d7243b052b05059c1442a355209596c74892cd7241428d2b1d60bd4948f546860cae0a0ea8927e89a1277923a1974489423e8b9424ea4682e5de7acfc9493d5499d092ed34234ce206133920a438ff21c7d5092ac18ead44e454bd5093a8ab2d4bf17f2744cff11341552f5958b72ac55a6489912a12cc194a17fa124547b2246f2aca13988928536a90879f91321c44a6cce84ad63a28c3ec4c559526d17e7b17e8948b55270b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x1100080128000000000000000000000000, 0x22b268a40200000000000000000000000) :=
  checkBlock 10 8 19 0xe14a4aac7414a8c9bb1d9e9254344eacca55886a93a52c946ac648681b5ab6992a3a294d58cc9ca997bfc52870d8d2e1c29b548811aa6ea4c54a4258ade524952f1aa4951952a8e3a06e9aa86dbcc32f10d59ac5ff1f26a16b1d08c9ae3aa504bcbd0249c892754ad5a89354a43d5272727e9390f2f14a59ac4eb170b1156d512586b864e3853614a6acbdfe156a324e4f5eab138490b562e9ac3c8ea5270856c948a9bb4d2c421d4a6eb8492825d265b9c279a69ba8aa32d50972a4ef4644bae65e5f852bbd471d8f855cf4e12c45264f2f04ea7cab519632987825e328a897708753849aac4a55497c58a1e5f88f4fe864763e73025e869ab54e22949d70a1c6aa2a6e97e43d2f23a6e9aa8f0b5354dd3591ebfad92f43e87278bccc3551d5b9c22448f38429936708dd59a1d4a29a8ec548111d52ad4708e14b51d2054add17e5ab55121c2908e14384490d7e598b323b27304a690e70c5546a50e140a4211552acc9f518815fb553a0b259a94d52d4294e1355fe5fc34aaa1a8ab746ad742d4b34e972810e15296a385aa97499275752526a55d394bdc23ec5496a9a86902a510d52ad44e64a2748bcd62aad045cc73522f272dcfa528931b4368f2a31398aa75c2d558c8c59848e5ab50b55166656b741669d7a95a5a87accdba75948b5112f529a9183ea74b59ac556212f9a92f91c542a5238ab75c21395365af54342753d2b44b95a7da7c549a83ecb4650e256a72a69b61a4b54d7a854a334d4cc534872ac932ba67352d28c859a2cb72a65ae18a84e952574cc96a7a86a66e16ecbc97a8624f15a4870c54a1c34db2312f3689d05f5acf5ea24e574cc756ec5d4a15a9aa1b231232334d436722870d3d64ea50632dca6b8672939238fa1eb309d2d65245e8a24cbf48c384b730a66a52d4ad9cb748c859cfb4f9a8b74e50d2325bd34276325acd65f156ac4c24c8f304d67784ccd65d30525938ef3055249ca91021466b529632556893a73292944494ab11292fd022ad4a21c7358c942254a49521939525fc756a1665fa742acb34e96a3aca45a9664eac41ae6a40855a9a77cce4a1554ecd64e2273526aef2065aa57a8b51d449d6a569531d152e11214b48791f3339859cf42e95a51c74a4a7ae193952a56e94324a2b67e10e9d2b666610999ae3a4cdba048d55bb2144d6a0da9328ca5589cc4ce428e9ea928a54fd230ad21cab3c9135aace6b2716a0f25aac4fa146ab2d5132465288f59ac499a468fafd3a44ca30b32950eb156ce5ab0b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x1000080128010000000000000000000000, 0x32b268a40200000000000000000000000) :=
  checkBlock 8 8 14 0xa9088c54da9511b494ef8a9112cdea9d236919fed516619cb320c24cfa439feef8a886c5496821ce26d86be54a4343f8935b94af910eef0e622c8f2762a3e61a755a88b24c41a75ab39049507154e827647153e43e9461f553055291524648e2aff6a84e8f32727649a66a90799393a27449a95522dd278ac6c456923e66713112133a69f49d4462a2743e91ea952c2dea9f08359a461fe8b5283e8ff9ea960a3e43a4ff39a2cab5a9052750d6a8a9166558f94bcb39d854a96364f166e912d274e29389d54ccc2548f1aaa3448a35286aa247d275670b7ac3c27c5b9b4b32964e038a1c8b529b62a0794394b3926a1f56f157c843a9505043a8ca152845ccc85a8cfb1577816f1f4a517230ea9292a82a5221e2a831164eacdfead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x3000080128000000000000000000000000, 0x32b268a40210000000000000000000000) :=
  checkBlock 9 9 16 0x6ea3c9d9671f0878fab44ee3e4966659c3c1e666548a989a7c4de662549b56860c4c3d9130c254ae582ad16e56952dd4f9fc152dd479275f893cde3e454c118254a9460b753e9313d5296a17e5b96a912b49cc75aa17ea514b1523a568ad2cd3ad58c807350c767a5fa42a513a9ca1e4d63ab516610e9d070a4d22a55fb54598598ad0e14d2aad9291d2b492c9c1cc9398a54548b3878b356893a3f494fe3b3d063a1870a451d49afdbaff16a17eab4e9aa21cab52835d55133a84c5032917e9ca2610e8f2fe6aa522610ea55fb552213a894c44eb045596e5c9132e4b72a4eb291462dd2a5c8ab2e53a54c443052a1f553050615196e6090528cbf548bf28647b053aa54f888cf4d526659c144a8dd8886b1566ea8d4a102a36aa24444a59e92751a761ef504e922630754a8915a9cc4893aa355844ad4ad2556e0bf4ec544abd42067221cbf12121c9539952894563ab54992d3848aa74224e6415470f087184bf49843aad462428290eb51123aaac2247555d74e628c43cce2a28cbf4144e899a3f052ac7549974499563ac45531d2b54aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x1000080128000000000000000000000000, 0x232b268a40210000000000000000000000) :=
  checkBlock 9 9 17 0xbf399469b1feb72a428ca1a18a199bbc4e67a272f99685fbe41ce8699bbe3ab52762a42acb52a57e73a18619185ba9488ad5f2dd0955b8914756a27d5259b541cc56a0dfe4bd0506aab5565ba0e36056c460a11d9dc152f254e95bc7cf53be66029a556e6086ec15529f1565b89b0fab721cab7cab626374518dd5f9d29116a6e8b57c88da22f53e54a6ace46a8a507da4a671b44dea9f151385f213d52ccdde6a9ba74c75131501fe82a3a7530a84a96e83ac15aa3bc829ea9f1bb1d4a87c9d444df27fabe99a447fa371d5a8dd1f2b53543e61a6a8b53fdba7507ccb50d5a92f05a9fe8670be5ba11b70a94a96aa44232c10e24d9c254a960a295aa2dcc12a5ba9f15db185fa94d52d64e2d5f21d4ab21ca912a1d5271729143ad5de0b943ad4e12945096a529462dd193852e45d5293c1425ca952854ae5275abbe6626c2a65eff25ce13a6471d8f84154254b743060a950f91c2a55f9d29114a295825b95209b52c6cdd0a6c164f33aaa7c0e18dbfdba10e8997ef95a8a96a91b152f521af952ce48f80ba7554a9426f4d4164eb57784bc7e46075548a35596aef376371d8aa4c9c9433f94324d364bd3b48ce18688909fa1b74529824e49f2a5ba29470952dd8da4c1e44f97a42b30bf52a522a49b6a9c3238f8d520cb32fc4186b1c2952fd271b0ad4765e2957f238a849d82ab2cc0ca48c9c979a8bf54a94376728b8a52ae1f11097242899bb2755966444a554b541d4a527e371522a1666ea4c89aacea2d46ea72ab2cd0209cc45baab2264aaa4b36aca5ea12eb505496a9b246371523e4551d8d91d09b8dc4423a938acbce93a8f540aac0a38eaae36e106b4b9165f9151528d8a6c9c49d725fa1e671d49899a371d23b1551a95de9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x8000080128010000000000000000000000, 0x122b268a40200000000000000000000000) :=
  checkBlock 9 9 16 0xb313e485665bb54b513b1515296838a2e2a2a567050b78a96af902a61a7545c22e2b138090d1199dc55f2454b522a5abe41f51e1471b42a22a982a942955a7c9de096a8d4a040cac6f2365aa559a160ab90852a4f942e5a2724c8ab20d53014e80cb6154c544288f54a944be2af98691510a233152953b01435aa1ab2d0def90fa96c547c896a8d7254a960ae1095414ad42a2a355524ac8313a2dc80a2ae12bc8c2744ea64860e16ac848aa74ae0da8514a5694315274d71345821882d24d7130791c29d2189d35a0d0b4f8358958a9127cc4d562772111a4550545a94295168a8f2ad0859dd3252886c64712dcad29516d51165584c957013a4234995c9523ec34ee9d59bfc27cba0e6ab469aa1568d354518ab46ace421419ea24a52cc0e141ccd0b4f96607d2ea249987985acd463847116651ae4f952cb50a294385d27d0a374825aa370cbdf2858a8a507352a3c1cd1aab5a88327c85846a0e668f45411e852d451b565a16a96a22e9468e928cfa890673984b4ae8923c8d51a948a9d244886cb44150a7d47885444e946acd5222641aa422641d1dc2e9051a3c8d5c952a508310646aac7d3c9d25290b234835c88894a8d26685a3c4ccbe8354acd3af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x8000080128000000000000000000000000, 0x122b268a40210000000000000000000000) :=
  checkBlock 10 9 18 0xff13e2a4f2f522a385de305ea950c199a2a1eb2559c14608b70d548aad6a12e559231307caad22ff03ca5d6eb9568938e6a3166828709cd2751c2c20ac122e4e2d48b9570b3bdea1732d375c3330b9938b95b9560975ca148b245c31352870b54f516add0a56096a0b552a3d72152ff2e454bd4f33d0a970854b847a9e536374c127a294996e95a55ccd239385990617537430a52b51641936598f3237fcbc49ca947d663d4e18585a982b93d454b86670512220b452d415285829bb512a848a7ca18918fa6cce14786a3e9b2e4b33c82dd4a48accad0e2b5458a512eab15a6ea7d83133ac046e9133a56a374265bb130ab898899feb7294b35abe44cd5212ae13e511558709f3135b81398eadd673b0a9b39671312d54a4e77ccd4af58a88aa552115612d2a546d570bbc23cab5293e08d55c44d53c824556730e66b4a88d11e9f152599c2a505293ce693831aa4ee4faad46f585854cf4e11c32d055cf47083daad2254cb54af5152244f5558b31f43ecb54ab5115529223fd6ad50b094ae1548a55a8850939ad1352936b51e4a95bb760289121709463a441a261728d24a9959c3470b740a997c356691854a94ab252993741ad56e189c54559670b7f8a0a6445556d526c4be464848f1ac8b2ad660b33ba6435aad46a508122a914c88127cab15691465aa152994d423315436822266a4d9526aaad4b130ab4090d45455966914ca220faad12742d32b36a8559529a9ab130f62d4ab3bacd4aff10d3a90d4c84dc9428d3654c349952ae49793e8984cd0c51a26a55c9aa29425e8989c5497a261f51f8ab5556e180838ae4a925a5486b28c96ba63a28ab988a343a5060e94697d6651b5427d722d65e5984bd673b8988d51a9441835a5c51a7d72e10e22233927288c9c1d2b32fa5d1a24e8925a88a5dc225cc1294444be52acd52ab0a93a499c4428f4f998ff89b85561c31328cb30e12ae26a952c5413640982ab8888aaadc2112713840e28955a8cb32822829a9c4a9558b970c4d4a272890c6b36ac0430447ccc4ee662e4319e499aacee47acc959e8a52e48d14ac10529de4eab51c2dea9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x40004080128000000000000000000000000, 0x922b268a40200000000000000000000000) :=
  checkBlock 9 8 19 0x2a48e9620a958a0c4784d94a5913643a3d3a9388cac14a76d46aa7c9010a6a94b144602a912f8097e88b866653c86841c9d2699a7c49cbe57171524e4e613aab2a44590d4eac506122b713ae1162a959bfc4f893d1d62444bf12a074a6ea711474e14e9daab2dc548ed4453a4a95b1fd3e17cff3e6a6b1418ab0bee14ecef998a92dc4a9f2ef25e2749797ea52d623272524a85496b2f27dd22957e9b0b1949391625aa24a99ea4a1c2bf254ed2c52f4a454c7662ff499271deab0e1488f98ea94b127693a7d471b13a4754a294d2156a52d44e96a87449522ac559825a9cc2acc12a4ea2dd3e1c32b27d1d9ea4d2a294768ab2a53952a44498934795677c74768896088954a7d46224a91662ce7e09d43a4ddf2b03e90a6994912274558ca7d54a7d620ab4e96a0e124a4d4b3914623a754e96a58ca4444a599946a95fc2c3752a24c4ae66a49feab4e8a91d254a545b91b30526b509b42d565b952758e824d364748923a914056eb57c90109f3ed344dc745597e3fcbf8596f391363889f1f455acd6e890932cc9728cbf9ca0214455ad63aa916a5bbe54a14a8b2ac1fd5645a742cce9a7cac3e885d1e664ac9d4b4a974a1a9f0f92d56e5493b015889108b74adcbf0714a4891224f926e955a745597e245662cd12156930fb017ca949593e133449f27d3a50d4284fba53ab1101484ca5acb7202a596813e7f5b9f4b36eaa5c313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x40080080128000000000000000000000000, 0x922f268a40200000000000000000000000) :=
  checkBlock 10 9 17 0x54a6cbf15a870dd2fd5246d0542d5a9f09f35a42b712226e16809cc27c9092aab354a90d54fac67e07d559aa54886b8562432fd3a1cc8c856bb4dd5b97e2752158a2ea62c43589d3faac5f9529f13e1f556ad15a5f93e4bc555da70a556e1f49d09f6a93ae158d4e36830549371d4a97e708244ee5089b5fd6e3217e4668f394c4225232f8f91d7783693aab2c42fdf26ea448ca7ee62fc9123e3853b4716e5889d3757f390c18ca3e9fa985253f2717e588ce495194e983471ba1626770a7e9389513970ac46eafe375385a4c22d62116b121e72152509cc8b0be435c29d418a94884190c9396e8ca2d5a1cc4649fc35232113986886cfd5ab185acc868f93b4b12aa363b49d254465da465f2b1568952fc3853ab114a5a9662ccb72d5261824ea94b55fa446ea3e3749d3b4bf4184eac5329f02b93a8713a957684ebb45bbe562adaa8b1142bf143190a55f95a58c7c132b1768b128420d629d70bbe72153512928fbbe3a3e54d045accb752b8422cea499ba568b34ea646a87795c935289d355332112627c18d329d5696614af95aa1c136751de930ef49a7449b054abf0b54995a354ad14ab5458991164c90e49b853ab180c8c3e4ab2d427557514d893262536a30554858ca52f52c5a9ba4ec6e6a4c61617ea9142b3708a514a8b1fc9b070a957e374a1549665aa4c2661a1b49970aad222c4d510e47d4786a941626d5290b4eb842d45299c529368b14752a761a0f952cf49d708949aa99042a656e5993ae16e9d4275c20a9529f26d2a298a661a1d46d3545997e549aa996ea46722fc52adcf9070b7448b54fea9105529aa4ed242c4a96a8c16e855b7490a3ee14ea653e13e5b95613271232874587d2444f956718d9827f16e10f192dd1685ac42a5321327d9488cb55ba9d5695119cb7136509663baa426d6a5696e0ad94c6cc1549fc508a156845a6c50912b75abe44d947858b342d6e46c60a4c8954844ce4a99ab763a3849316a8ea473d28e0f9709365495b4b1c3478f88fab64739082dbe3e47e9e4868ea5cd44d8872a9055a9ba2ac8710e990dd54a32594e83853ab12dc598abaa6b348dc24d96ea510e82ad42c5f24ca32ad458992ac43916a560cbe0313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x40010080128000000000000000000000000, 0x92af268a40200000000000000000000000) :=
  checkBlock 8 8 14 0x51a6c4b52227d631902d4ad4d96f0191a364d42d6469b133979d282ade3e46c1265190ebf5295a266872fd6b2377c742461a3e858a033d8c849912bf4d9052ac82957015b8b111b3ea1a8ea4c0faa1474b1112ab9a9fc448fe1fc8f8a12457f1b49a6c4887d2248d916938ea02b75a8a52ac52add191053893675047d828726d3e22c915b9fc46c8dadcfa16e8552ac55b1313e12d92a273912d5fa449f4988b0fa1d4db3927d6206d5f89c9b56259c8c86c4e02e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x40100080128000000000000000000000000, 0x92bf268a40200000000000000000000000) :=
  checkBlock 9 8 16 0x91b744be469d0ab275124cb548297e419054984ec4535356469b10d23f534984b60b1f59856bbcb3222c11125493288a7a9d998a911ebf23287182274c154c5c3be9697a2211ebf2cdaa9991a94549de24ea92dd660ad2ddde991ba5691128c82c5c8fa4eef52aa66614d1d45293a8744d242957e569662fd36294d513aad779215ba645693a17c1765e750bf28cb23aa654aa991c745293a1bb3f1669d8b833d3c8b4b5273551d166dd2763e096c154a6e93b3317e8293a9310555acc4e9ba82c5c82849d4d1e4bcb18fbbe562ccb72a45f8a324ca7a4e8b58922d50992256e599464394d434a6a1a8ccfc54cb57e4e4225464991ea958a944d94643847ce49ca642651e97926a958a7646e10990891be5e4fa95522c4a9708b52dcc1038d3d2f8ca941a4899a8895b8d53748970d9cd64d421d2e35845b84b7b38df4f1392644b956a9b39335b85895a7f45889264a94e93560cbc10aa52b5160b73f962a9968499fcab4ea7cfa0b76acbd352c45596225e9d70aa414a96916bf2764615a8b2a49d97a661a4e51914a6e8559dc8b25d3ae109721c93b38516c36b0e1b79265ba67673b93c3842dcee51a94939682156e70926a521d166f598ad2c4c1354275aa5292d2ce9d375c3390ab4e9621952d25e709569d4744293a709f54a1399a9c29d6a9ba8909d7096e2dc9b24696b86a651824d3a5295a82d864e99093a64b125ab73e92225c992d4ab12d3ec154a20a4bcb4dd12e9d70aa63f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x40000080128000000000000000000000000, 0x93bf268a40200000000000000000000000) :=
  checkBlock 9 8 16 0x28d3628d238e83aac45489d48855c84b1266bf95a949e89155849aaca52857e10f2b58b55c22c44cc342ccdf19242519628f2fc90856a8c21cde479de4fac44f92b49946bf2332152cc44354624a86a574790824e564fa957f2726226521222bf958a32acb72fddf1d76c2c4cc5fc2d260de28e992855609756aa53e22c8e93256c7c54a7d6e7f1424291b22d2a4ad1d5aa4c4bcbf958d5214a94f88556ac44d57e27c2d4c19a932ad3f8ad27d620755f9fd0b10b3fc7526878985f8375564fc9d068e856a64ab0ad3755255a7e267f0832155a5b946ed08ead49f8984fc4d0b474ce16e992d48eaa65a27c2fe562553f132567492f0dabf89a171d8da4d362cc548a95fc4c7786f3bd52088a64b32d116264eb2725e5fc4e560bb192a53e42cef1de2fd3660a648f9660eb1346e823be425053108f2ca64daa98ea4c56845cc5213048f93152656752b53219c9f2362368551966ad8cbb47794d3b41b51622c6742ab632037a153e7d54ac54a1569511b95a9412a50d36566aac49691b8ca222ac6aa4e3a2cd2b474ea24c9f1fcb72c50a9906d589560b336a4c41836a4e564fac4a16aba44f8d509f898ce8db74fe19c9593ea5036cb6564f8674b51b8eb5433a36dd4992b14a7d58aa5c305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x200000080128000000000000000000000000, 0x4922b268a40200000000000000000000000) :=
  checkBlock 10 9 18 0x16add27ce9052ad5ba96be4214a96e83a5fe47626b57c9de6a825d0ab92ac4d92e12aff6eaa44da2212e7c9bb2f898e9136f92a48ea7254b75feb57a85abd44193eb9092c756af916723ca126d52dd0a91524ba34b55cb060a136375c228a968ea5993cac2a572528b960a7c435c20fa528a59c83a9570d49522b589be4ef04fb060a44488a24a56a93917e88a0b2b17e7c91292a45baff8fa4c4765e2ad7e17edd9487f14a2acb94ba3452a2e55aa4748e954b84226ab2e52e5a817c9b9caacb56eca62204e55654a0d137aa24c11c23e88d03eafc9541a26ab2d5eadd02456b2574a2224c24d4b116ec7dfe86a740ce89a4e560a3868853eaa53e56823e4f52a1452ad5f2778b516b05020c9f4eb863288a0ad57f8548852a5127ca0c11a88aa5062d42a526ff44d120a4bfe268b1133fcce9352cac968893e452913214293a10a834cc1f5fe88a2419e6622493a3d26a554a7deab10e16a8b517f19475ba09b2a4a57f82a622589573913a285531d70b55de054a7d46b115207570aa53e8ea4c1271d54b7449d2627cad47572c18284e5fe1d5564783ca24c14fa0a0a944a7d62630534f84f97d3b55ccc3057e1053aa3c2963abf0f29f9390a2664b035afd3e8ec9c9e1722c552a53742957e82c9cca272a527cab1c32726d22274a92d40a9a1d75278e93e952c44e4b5529ba474752ad82bf7fa4c2754a4493629455926c12a63a4fc55982ef25258d26bf48835cec489623853b4e847c9d3b54a94205114eb053ea37ac2c15a60ce413eab24ac151c9c276424a96e5195a9b055a454615691304ad11f1ae42588913049b51ce662157214e4c18e8932542451e4fa8e4ea5092a4c9f29546588911622730d47d469d0a392b064eb9858ad4349b1394b49db054658a9460962b97c81332760a428ca948892b04fc9d271f60ae60a3743c8974ea7c24539859f2ef12ab72427c879224e93e50a4eac4146f942d22435114eae451882ae53e42c4ea7cef5584e54682c2d4ac17a83cab4e90a24cac43c9d213e5595a793a6729113e1ba95091a1ba556528955c8e909352c65629d04d945122952617c9348d621628304ca4c8342922892956f2114a2653e0fe4fba5564143d4fe1fd22ab20aa549b05feed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x100080128000000000000000000000000, 0x24922b268a40200000000000000000000000) :=
  checkBlock 9 9 17 0x13d59ac454882a7eb3589f47a812922cd5227a932ab6089116610b59a469958bfcc13d50aed059bfe9a9187aacd628e832b040cac148aacb14741f566ff0c15596658bd5da9d152136a98293a2acb31227ab05dadd02ea4d662ad8248cf558ad410593b76321548b20a8520ac1348c10aa7796e43a15724d54d10b45e4e2ae26dd0ba549325ac75120b27125abf20ab9086d1cef5f8872247a9c5569104dc2cef4751210b055cad40ce775581de5b1d4c9330d2671332d82aa4476168c8829dc7154b052623a892a44d51d0aa4d8e32f136ab44a32512e4869276e9ea8e84dc74ab448a6c743d8fa0774dcbcc143ad5195cd641969a96849cee3dbbc1945f3b8faa98ea653a13282bfc4154d45cd244932bf0d659adc1c5190a321e7e8926556910ff8c8a323abf1feb34483b926bf2cd329d117414d20fb0b3bd32c17683b4a28946505086c14d2b91192ca7421a7182a9aa912d44a0a54ad562a503c9f556215661ac5bc646926424c6b329ba91528899f444cff3eacc7f8ff5994a855884da32232774ca9421c7d2449952859245baab14a7aac4132ff3e8428fa9952acd3a21a9113a47652591ba59843b7523898b37f9e56ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x80128000000000000000000000000, 0x24932b268a40200000000000000000000000) :=
  checkBlock 9 10 18 0xa952a4cb1959220654993aa98eb85aa10a73087305460bf3f1ba8f59a44558955b833cac9f13246b0459932266892655660a454b310852754a10ea54f8a50e649adc27e568faad232710d11b31559ba26566294ab21ab34e9831d76c2c24a4fc9fac4c13b656ef888459669716add0b3558fe294c14f8dd0a955a957e27cb3055a7e66dd94a744f9474cd66b189bd4384b90a69835f266c653e662e43ca6d3e1c32d2948b37452b04469722a5c26e99c60952509aa9faccae3e8b91747c8fcac22e6607099d1e5b919459cc938f8a94fa9438433a9656b3588126b798919529820b74d94b31305df2b768126769ee9a79374a52cc70a623b54a59cb452b0414b4d8fa66a3852ac4b37099c86a56778c14c4dd9994d10d0cf2b479dea9256c149c74988536a21467d58aa54a214a8aa5ba06346ae4933b5829f85c144fe1a222869673f7a9823060a256b33062691810a939585acad6689a470d01de2695aad66f54e859963528952d445acca511ac1828b36a90d89a4c28e89a944cace1a6aa763e16648cae4c83850549a952333cac046aa49d86acc89a3882cc42761a274857a8a3cfdaab395894c36468310d9894a24e469f588599c2d5055a35265887f24cb36a8ab2d45499c5acfc24cceb15289c93207754932ab49a944ae332307748acd3b0d8584e92aab2c48c93ab316e6084e9328d46566910914c962464992454a6088916e5f88558cc5061e448a9489305264fc2767f192dd672b0ae232b1474c123246acd2723052aace649d1f0a5a69829fcad264ad27304b19192b24a4294a9159c2ddaff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x2000088010a000000000000000000000000, 0x22a228a60200000000000000000000000) :=
  checkBlock 9 9 16 0x7cadcc187a3a64bd43d61e558b784b7460b942ae5e2bdd211f2e8753ea94116ff3e4faaf0e5528996e8264baff3e4faab60852b043e85b29a5f1f0979753582882a6c917cba55a3952f1e27ca94205ea6e8dd1caf597872aaca592a8c879f2285ba294a90d6146674d906a17aadc1f5fe132af2dca1425ba7ab04e944c54828f14244cb9512919f2395216e872a8cb714a8b0e954a5e5ba6e3e294af0a54e516a33a4284a3368a97a8a16eade2a930ad2665215e559729922aad7288a94a9143c8ab94284dd9cab48aa2208940a23296e94ac184823e50ce64aad10f2b612dd0ab123255187d10e5193623f3955a855a2727d156a160c55f247c1ad5e70a3a1571d11f55be52587881234dd295caa310f7ca22c17aa743e61243e0a16f097a85b88b74cac4ad0f5bbd44ad0f5ba9406750ce5469d25e0fa82be63e84845c24871f29d5081f6568b07d45956f910545c25d2ad8a9051157fa6442a720da898aa8c8a8424ff3ba2e3ead72ac42955a0ab50ab58226aad74911156c1728ab26c55ab5f20ab72a72a30ab88a568a8ab72b05ea26c55b04e90a120ae94d92755ab612cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x2000108010a000000000000000000000000, 0x22aa28a60200000000000000000000000) :=
  checkBlock 8 9 13 0x8eb042cd4254bd4578c151b9442899728ab23a9b494b712b394fa98b054a4c424f2b82ba42e96e16f4d529f30d56864a143f9274d94643d1d5ba9426d3251b95122142850d9795e51982a518251b95271500feab2be5e990fa1567d4cb05ca5b83faac50d0d22cba9b0e24d8389166b10d45a1e9b97a8ca68869dcb34590d25d36b70ee2648b3eb054a22a2949b3f9f44d92f8a94a12f848ab4ca94ff0d2cc8688ab2505599821364092309324b9529ad5b0101167f55936770fe4dc944065e57a8c1d4998e92f82add4ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x2000408010a000000000000000000000000, 0x22ba28a60200000000000000000000000) :=
  checkBlock 9 8 15 0x9b10652d9f394ac0c64da75664a8cf52895cd52158b9457852952ff14a54c551221aa90b97fa6d2625caf0949d45d57a0c9b4e90f1ca8b1fc3fabc7722a454f943e1a3848d50a0d631b0ab33e1e294dd33dca3748533c8910a19f0fa09c66a3744ea94849cacf4688acbc8a962255cacf1254be2a6e99f0f708b11628092d11258992e18acbc7289e3266a54c7cee4051501fa962b1f13980a2b0f0e51ca972db3d36a31522a4b14b9f211a146ab4ab3ca990858d1e12049cad6259b840ca50d1c9370aa62ae915e275562ac97a371f528679dc80be45786b5289d225567fa185f53cff0975590f0f0774e636274a3879ca8ec7c445124a93a4154b0109ca749755946294729f41f5069d38884a944baacfecf9a813b1550c7480c1425cab3e89307f4b927013ba9552c1090bfe3628e64c6c28cd6215370f0778da4e3e2544ba940eea545b04a980841c8443d2f092561072b43c9729636a95884ad2a1fe932bd42750609d295284a93ac741267d50be437493449522151f3a4a14ab2423a8933861424a980a7625f012842bd123ea03411531d3aa9442895192852e895a3687a161a1f287a14e90caa93eac42263e7490f3254611b42a25421f412f0d28506855892b1421d63f1b54b862ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x2001008010a000000000000000000000000, 0x22fa28a60200000000000000000000000) :=
  checkBlock 9 8 17 0x579064dc6c8da1e9912728a55c3cd6a303eabd064d8832cd3214270936929ad460d6519f44d556a124eb360c54878b7285b206b51ce42765589d4cce4c98fc6c12732c7d470986901828c92724e4914763699082c7d36a307f8f88c9fcfa50b0446e0ab78aa9449451a14c167867a1b3509b9cc953a4d418c9b9ab3c26acf2acb10ab4749b9aa76730d4161e16267cd41fe729389b8f88fc9d624e48fc9c9b67c942ec1612156670c935a8c7f99e8fc6c5990f5891b6789d2cc3a5468dcd458b24c680c9c13a6799e4a2863606748b3dd24048d8609f491509669d3a4cf31c648d91b8c8872ad1b8f89ace457a3e93c6e1a10691749fc8f90520cfe28c51c951b4e87493b6b28c1fcfb1b67a6c22ca558a02b78aab447c3a90acf9c85c95e56a0c9b28d3a1014899f39272516369d8781571f43cd69d33c26e4a82ab449ade121058da9446e862ccab2be4e46d36990a5559275799e4da8c428b394a0a528af43c59a2c215fe9b4caddb2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x2008008010a000000000000000000000000, 0x23fa28a60200000000000000000000000) :=
  checkBlock 9 8 16 0x495325bc34e9060a4e0a24c23a229d6ec6c51d0d948ad2a4b74156214aad1530530441582dd80c3c2ad824c91186817d1b3302dcbd114c96ea523a16f334750f46b060a4442e4a19ab04284d695adc2bd8226d6f0f11d88a0b1b6eb64829921bb514644650d558a14347f1167737445a55372f20a4e9bb1b4c8b31294e9fc404b3459568dc64a903aca51d21ac94ea6d5a414dd15a25c8daadba1164cc7755cbc3ec6cff350ad20aa545a3655d1b1dd571923282966a9608931170143c3f90d2cd168d936265056c830491a69668b26e02a50fe64847cc28b80ab44c95e4d50522850a4d6664b756f151155897282859a751f294d92c6221628fa348f88fc75672f0a52c6361fc9755d0c8a901888a1b6501559015c9669b4c8a59ac374a53faac14a8aa46022528d588b14ecd44e5158093a9b56905374ab1b21ad5624d668d11b498529571d6ca03430112756ea4d5e5c915569055288d9fd0123425d12d955cd582e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x2000008010a000000000000000000000000, 0x2bfa28a60200000000000000000000000) :=
  checkBlock 10 10 17 0x2651d041cbc549331d3eadce514ac14c4728a49755b1f0c18e8144ba83578a95b84a9367526457a3e95848952c19a9755ae903a65ec13765209b529665bcbc5993274abc548a12656e2bc3baa47f6094626d4a16f296ec762a8485296657a64a30b3978a32ce3e0e2b357b05ca930a55491b0834a966b7106e98a8a528c990a5454d659a4a8dade1e43c59c24142639a94a12a7f06f97a3e87a2d6f15568a307f52ab486c6c8f92993c45cab1054a55821c29b3a4c18d8e946e3a84852cbc4ad492e850936752c66ae908aa6cab2ec241dd565188aa84e91530d4dc6d5a10e9b05d4366a52ab484c9497b042b486a15371b8785894b110d68da8c2448d9a8775290d8d91949e22ad232359298fa62c172b3c4b4e94ccce24a35ccc2965a8a9bd6e1bb293a51b978e93048aa94b30a16096edd5791b1524aba452b059e1d2cf12e2de5a8db042325d97a4a22a9b14997aa532116b35b95146582a52322bd2f5b8c18aa36dd8e826c8b52a645285787550b7485234a59ab0426dba5292559ade1e23e86a8cb3099529564bccf51c6c26d4649d3311041aacaf2e4a535a3e2449959b05cad90e5274a52bc097708fdcab3458e512a1fd19166e1729744e94327a8ab85ca810a93ba955622a2cc7d6ca94415155994add4d896a0aa5254a1a4edd1366c9275887f09d294fedd24e86b3d565787126c82a5ae12949795e9d59b962247c8faac232a597a3e8b11533cb9729ba1c54a4e482c9c70c54455ca4e94a8b14a1f53a15e7121ee14aaae5e29445b96226b01dcd68b52848ae41de2a4ba963e14a6e90f2f8784e4d63ea959e9b51847e9b15030c54d93592e5344bd1f8a9dc20b2f37acd164550d25d36a508b26db2455094a826e4e4bb654add5b88a9b2af0932654654c7c4ca740ee976c86b0659a81966b2d8f9dc5ba6a8e9f62a05b6c9ac1534d8aa1e9386ccbe5b1f82a941fd1641445a654616c8b1225185b9d52a6b5793a08b5ba649d598912742ea229955b7493a6a06d34a26222ac97acc95828b328c1b4fe59a323eaad3226a7d075498fe48916559ac459567752b958228697acccf29459a1b050a54a5053586b8f88b1229b59b740c293a2c9b5281869a64a4ea56ec245496e1fd3926a54cbc3fade3e0a5a78998fa6b392124c95216e8b64cbe1a19e9b2a4c11924c8c6548554dcbc1851648add6715088a1c8b9388328c51d2c2fa2c13e5e8799eab318519ac4c90f2b1022653a58a2ce222a579ac4185d2c4a535a2c33cfa35a1aab3f88ac7d0f1fc9ca1a5987f24686cf4db955b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x20000008010a000020000000000000000000, 0x2022a228a60200000000000000000000000) :=
  checkBlock 9 8 16 0x7f0ad0b71fdca4e952934abfc07f9e92add7f94674b6486a1e2dc7f052c6552215ca6ca544e55a54ba5feed14674b3c13952c2452b249528dea1ba7f828a30dd86c15b206eab48f22a6e9742b54a6ec34ff053e5da11e1531537525569461cb19056c5612dd2e91d395c20a2d047b56aa521364569b2e586c145184264e8aab60af967cdc4a82acba5bcbc54ba62a7692f08abb552e986a1e2863e8a949a546e898ab4b73c872ab42b9317292eb74a88eaa4ad74bb4428ed4a9d2d97f825f5523c2a6928c974e13a4ff1514a8a9ba4548ab74ba14a6e9fd2f43e1aed152529ba132749fc8f8a8dd2a61ad90e9549425291e0be3faa43ac555a4b472cf45c952ed1d23a63b152e852b943aaa4d90ad54a4f3d1ca6c972514ab25d52ed86874aa5c2cf82cac12b15119484f2484ad454d94a88caa4ad74bb4529722e4f227a90a64b90f676adcad4ab95fe4942e5da22acf56a8c56ba5f2172e525e4a8f243c9d518952a4c974d7c3b49d519d23a425cf70f25ae508aa14e55b952c94a95c5c8f2748b9254793a4ea0f69528e1e16e9528dca6d7a872c542a4f647946cf3e4529564fd5a22a52cac5c87f52b95262b4e5153157690f244ad15a48aa42b4b947c9c5c95256c259e5d075549b2235221c55a72867ab433e326cb966e3664a39472bb454b3cd95cc3422b2b395262e487a54e567b860b1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x20000008010a000000800000000000000000, 0x2022a228a60200020000000000000000000) :=
  checkBlock 9 9 17 0xe50e586a14ad0ad60c9dda24e2e61add305b207f56ba472845cff5574a3a2b5ba5d3862a28c49e3a8c8dd455ca86a94b1127454ba0c6469728586ab59e0ed67ab4af07f24d5e0ea7f33d5b15049e6ea56c88cc9e2a119aca4ea522aad67974295da6c896a1456962e53659f0d0952c62a67b8656182a306ea856e1f493122cf3654a2131511acf5697421f21429454891923327728a36cc345b867b948d58b863f05212212dd0afce6121ee1f334e851c345292a4e6670f7685191749a94434fe9993387a5d62444192729848552a62b109d86a0aed14a7696228424e129521272ac56e21aaf28cb170c566e45482bb43b54a57982112e18aa7412685448e50934696e11251324fe855290f4150d4b90d8aac6565a487a22dd28ca10659a8f6394c9255053f843ce5afc849528d0546a944254a86933455124351570ac4499052254a0972b256e542484c5562b78fbd40b97699e6924d463b4429b2494a54ec344b68e64a1ef55880a174a15070d20a27642ab5d213b8c9c245d1c5694a4593a7f58c5452b6420d625c94aed1da6c858ade66093a0e2ae9274748ad29516b13fd7c28e2a29429475a5a0add6c9da126ed748750851f5ea4ea0c768ed2762ac958abc2e53a6e915214444ed26a8aba4c72722b191d2589fd5acf9b833d5b051153f876a2b3767ba414a6124c2b502631c49645a8c454a54e8712e61e11542bb424a5f2e4fe9d6492513b1522b392e4328b94ea130d56ac63ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x20000008010a000000000000000000000000, 0x2022a228a60200020800000000000000000) :=
  checkBlock 9 10 15 0x12122ae93e42dcf92c4e97ac24509522655621497156a944bfc9a8e9769f284876c84e92c5ff3941428ce97c8ed375fe14c6c945365db0d3860a911278a8ed33e0a29b152a5fe33e121da6790958be4ff9c811685425f2b10a3245f254bb4cf86ab40b7a6a6aa51155bac5ea0cf24d4a1b2a52656e425465d2be8ca4f0d0b758b860a24c3651a93a2c286854b926b12b40953f86eb650945a9493264ba29458a64ad9caddfee506c963053d66611558bd50520a0869d55258bd4549630597a4cde0c14e8e95491510a8958bd40d942a4d525595a12a17d5ae98a8568ed559b2e960c14569324e8429da9311586a7562f93f8042c5522e9275da56be404aaa5d2ed308ea58891070c54d974962953f8e94743a4c1aabb527050f9224449f2855884e92a8520aa9768c92544355264864a14a95bac45484368e64a15c2e98abd55e25c5bc544bc34e106ec3e66ed0b12a4ae08ec54a92fcfcaf99b644b9c23941a56297374559524bb05da15f272a5b215a4715a4c92f5b9c27d12a5688cd1445c9ce19bba62a7f0b121a0f70d2867ea93782230d9f92ea921a4ba2a70ac4fe1829557a4c50e5215650aa4b73865e1fc932c49d57874b8454956ed1125c8935496e2a515445d2b18684350ab112f4fc74a430d54956ed828851da829633387bd449cd96e8769b27b374ba4b894bd494962e53745695624a559456225ca92b4ab74bb67213a7493d58bd45cb942c47aaa5d2ed44bfe5683 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x200000008010a000020000000000000000000, 0x22022a228a60200000000000000000000000) :=
  checkBlock 9 8 17 0x1e30922a7895222dda1d53aad03c62a489d60249adc3c4499ba56bfe2a0da54a960299202e10ad8a852a2d1ecf2023c472bfc529bb015ba2276c8421e8f5c8933fccf2e4405b2b76e8809b299444b9121808ff425b2b7728424f1494eb012763a9e2ed0e580b3d5a790851daf15c942394f92e4a94c89d0e5809dab30f942ae6221e33d08ab25532f1ca454f13abb44be027c9de1099791f013beb63e50925f158fa7408f72a2a6d2a60284b3d5a87072c7c22ca9529729908aa5a72d2c8acbe3ead097a2cfa8f926b7808a52a43b8aead23e375120b6e549addfe95086a95e23e5de8f81332536b947895272a2e15532a5809154fd0f0871ee6e21e1e21e3e2951f0122a0cf151ee02ef4e90114a274e514b8a8f6a580c7db20a580a2a88a3cf9086a1e4a21e870f22b1f0a53951f80bbdda1caf13bc1a43b4aa455ca875692a23d4b0167a8c0a990bfddae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x200000008010a000000000000000000000000, 0x22022a228a60200020000000000000000000) :=
  checkBlock 10 9 17 0x5465f1d16e70be4ed0324ea4ca2d6eff14a22dfe1164a89951a9602d9116a58c12c4ad0f626479254930a53a932b145addfee50932549721ce909327a8cf63847fadce945c2429f331bc3c90eaf3d99e2b42556eaf1bc97b3d161d30d22a1bc589155496e939786096e9357a1e2c4b92b59f01072cbcb749a1eff95a0c4ac28ce52b66f090b744a5628dda25ea567c35e20b12ddc2e50e12de5f154b44999f2143c8c89d395c24b2424a95e11595a76322bdc22424a9d4935b9ec2bc93ac4e225e9d1dab18c92f2552109952a242b5cab15b84aac444632a56788acbcb122a70d1ccf2de5628c8ac64e114a568774a839b950958ade3e8b8084395a7096e749ec09958c567a748e14250f8fa2df28f074c348f91f2bd26f923e3b99e1c4e14998256c0474a865bcecb61824640f31172b851f013fe561b31d3fce121226602404bb210f9405ba1194c89d70c04f1729e44c84cc05ba56891235da8715ae93d8b716ee50b772a648c96e49c52add32275c267c0476a222de03213e4405093fdba1fe809b2992b5ca7907cb7532768579ba71608ed56a1c1c315097b3dc27fb953214ae53e4ed478672328f56823cea2647156b94f914a25c49ca49972bfd6eb122a3fddae945acc0ad444c14e962163391224e94a51b0445c45db0f1165694a274ad13aa324a88ac696162ad74c55f2016f398fa65ca76c74f10931822956f2116e953d8a525e990f69796e95067568e55bac517157f8e133c456b667a8caf11f4388aa652645449a3f6347a1e1da56a3c972b18251890bc41332f32c554a43c6091e57c5423c998aa755a0a321e1f4f3fdda4644ec3c24e3eff0a32dd7257b85ca7b08f5892f0a347bc49512111e894669a6787fc7c8892f4863a8f4cc554a43c7c91e3fe3f15569273fdda4645889549a64276aa590b7294ad979f44e5ff1f09d949326781dd3267cbd11938b1275c28f72a2e02ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x2000008008010a000000000000000000000000, 0x222022a228a60200000000000000000000000) :=
  checkBlock 9 8 15 0x1050f54163e11f82a6563111ea1f4a976ba4476022cddac1252203054c8ed3d5d22cc559daef60cbc869053d44460a86c7d262643bcab88bd53a23ac1496022ac1d4f525556a9305da7b10186846ca446ac452c060a4fcb347c4a62292ac4c1273017a8a9254a53044650a4a94b4d0a986a3a7515260ca452d3f9793349e4a60c15dab70b7458dd494c104ec355a20d6eb115a60c0459a724e852a42855b890ce582ed35876a0aad444769bab70f54e9da58a0a3b56eb399c3c2360a12141532a5052d34c12ce3a3bd252ccc182ab60208d3d96643d054dab5daf10b34e92a4154a1df015592910d23652b1428ab2c4b32428fbbc243334e90d8090d58c940dd52c7d122cd3a1662cd36dd8093f286b358c453212a710f255a6c78a4e24f116e9fc4a4998086e9664188a744fe1e4161aed1565288b59ac55a0ad3fa2c4a95a4155e55bbc484e220aed46acd82136b926499a969512a4dc7c2e4952b6522562225d4a43521136931fd322675d4849749e0b010a59090da6864a6c25e82a53a86b2565212786ae490a1f2f82bb41b43fa5d06295de25c35a4c4b94a25e0249a2d66b15bb94274e9142c155893a956e41457b9457b744cd278289f8cea976ba41d23a60aa9768af728a12e5bab741872a1e4c952375055c81edca954154b113a40bf1f0aa729ac93a59211ad1f45add36d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x2000000088010a000000000000000000000000, 0x22202aa228a60200000000000000000000000) :=
  checkBlock 9 8 17 0x6b27258c7d6e14a54bb582214255524e9ec76b04a5052d0ddadd106529ba4e53f52d3a2949b20ca109d33ac50acf06d2c4609ba9d8f88776c3c2aca5304b79080e12ea250aa1047ca56260a7444a94ce2c45b9433f4982153641a1cb110695285531504e92aaf294ab8a84aa2a7b0a4d2e428aa959e2344a62a67a7562e588bd42649111ec15786f4455204fe92e98e974a2cd51156893c44264a94a95ac1528e52a4f10469cb218887b0734cb956e74c7c142a52be22748a112988b756f1549898c843694ae516e74852adce93e8ab0e9338fa8b15616e7d45cdc37a228756c556208faa67e6ec44c107aaa454a94dd8889b294a95b8a52dca960c844bca95b8a98898212ab1304a2aa44d89b244a9a2a4ead74c544545c94a56cbd6e12ab72acad039a3c9b24cd28ca96222b41a6b2a560b95da22aad0a52c4a920d0a2b4851424aaa62a294b12b5cb110245532d22d2a22276cfd2d569e2e9025a3cb95282fc451926e43c555a1ed5222ca12a556c167c1447ca52bc952a62a28687aaca572844ac4cf21e8a9e24563247592a50b1294958a84aac43d51687a95cb114784bd114ec547892f4462a485254460aa51393c515978ab29622e54c81ee434d1ca1ed52a5099152f54a88946491264a95289526458b85cb155b8174eb1d23ee51ca78a942328b2de5e23a5147882c9d1d8fc544784ac451547c76a3dcacf569294d48f89d2b62a12aad2dcab72c448c88b2548f2662a0d669254b99a85ca5622a524287bb421c5ba54ab0954394549d16ad8f8af06d3b4e6a52322e6caad47c158301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x2000800008010a000000000000000000000000, 0x22202aaa28a60200000000000000000000000) :=
  checkBlock 9 8 17 0x2dce11365498270b3c90894b0521768dd484a50295dab35ba4f336c8c167c9415d523753f0c1454d74f5b9153764e12a76a62b715327588166ed234dd47e969fadc4b66a5488d37452b044b93652bb56f4f1364191f26d6e1db5945d2d47c9db22a4216d615aa93da6293a6c54b859f111153742951e2cd271ba8ac655a4a50560845a54a55b9af061bb110d6a1ab43da86c10c13755eb708cc44489cab71cb69528e53b4a7c1582192b74662a8f111729ba59c5698335464a93d91920a714784591eb14156eb3998dd454b71359cb043862a768b36ec463e2a42cca5445ca29452acdba991062227b0f691295661113ca2a5f2a43683e94d52874dab4558ad41952c167c048aa660a56e91a54a248a859ccd1f54bb43588faacb92a53611f46a2a54aad669d072aad2a2cd3acf152384a98a9da414b3998e18f85ca2a9b3859e851368a91570a3e221ca809da2032f495118a9ac80a7e6ea728290588c7d6e23c55bb423e668f99f3520a59a3ea91421ae3eb760bd445452a2a76ab476b04d64d447c14528b3295da8aab42b4ab294a976b0666136a5082a34ed3d55657b059ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x2000000008010a000000000000000000000000, 0x22282aaa28a60200000000000000000000000) :=
  checkBlock 9 8 18 0xe524258cfc8aba46094a4e8e16e85493ae18a853529a19c2952cc23566dd72c44528ad43956498ab3d8499c4a9598529c43654a9508d5295ab9478752c430bb454c543b4b19684da64478d64dae526e511e4d89b7688b2e435b054a6e921505cad95b847a4c5c9bab7264499c34b15315978b90e1909b2dd152ad16e708e12c4b329526e5888a908b2f90ead0ad2465a2a86d24487459829525a938b12a4ab7692ad974c14026cf254bb4a5a6d8d275b99e6e85b95252bb46ec158226c59aa488b842dce1a682dcd74f476233310545c9e2a3049d14d4762a24eb711d47b060aa516e13271132b759b75b24141bab74bc845295a385623d4e1599373911e4b8ad4d91170d2ca794f5b8ad105a2a2ab7479453d567332722de232772c044be2a749b20e5182a91292a53ae18ac45ea222b111196a4ecf182152e999bc43c4e14c9823852712a33d5aa9888589532d11e70abc9398298a22ad74c54232c10fe67ba51141854c44c13a52f5984aabc88926b12cc4b64a2325f8888d2671960a951ed982854a746496270836a94192a54da4e70a76228f14a6e8b14ea649c932548479069d0d6af64ab43f96654b04274a54789d374a9294b34c882a949d166dd60b640f655a64af30421e7250e4ead41899294b90fe49d9e8fab5360ea5113a4c94a6089d534a2af0e12884ec94d6b124e2666b3f936ad058ce5273f93670ae51ee50af52821a9b97974e54c88f2cd8211e4d9ac52d365794b4151e7f56bc60317 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x20000000088010a000000000000000000000000, 0x2222022a228a60200000000000000000000000) :=
  checkBlock 9 8 15 0xa5232af6088ac744553a7cc054649c14ab9a6c1451872a02a35bc54979f2828f94158274c263e0509631547cf149addfe23c515caa320216e51c7dcb0520a80847947018f857b05ff1520a1daaf284a56096e04098ce18aa53390ed3866a94a0b2551c3e96182e54742754a49d62609d25bc2460c3e766b056a3b1514a262ed5b93b474e197b960a294f513a60c5452a8ae5808ad14650d5b3916e5295b1523a474ad82aa46085d27282a3d5a51d6c5295a20a64a1d533b84851c754b0ed1f28aab50e5ba7a23a9d3b48a92935d2d47392028e9da3b60a50d1f0893b49d578e1415466ba5c961e1d2992bc8300f2a9244ea952260215a52b9448c55da49addfe7b0ad609d24742b65e60c5602232a549467891294ad768ed2b602c109aab62ae98284eac4dd22a48a02a515ee914a6eb044bc874e8f9454e958a02ad0b2234dd488b156a8e121d31d08eab62a132b710a8acbdcb05082a8ca56084ca94ad28cb712f5295a519962a29a60d1452bd52772c0428cc13a476304b73a4d611d9cab482b048eba6b623cc108f938aca7672ad0e69cade77098f8ed09d1f2ed43962ad2dc76a2aa59eaa311d47821e4f5911e35a8c76c14b1b591f2521dac1829ae97258784488f9dd4b2f15ee904ca134d809da4547b579424eb048e84e9633920a80c9cf18483392a20d629d8aab4097c7dca2562b5b3b872ac4c132484a42a53584a9325741addfe8b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x20000000008010a020000000000000000000000, 0x2222022aa28a60200000000000000000000000) :=
  checkBlock 9 9 17 0x8d2a4e12ae22f507b2dc8724e5b9c2b18aa322dce184be45b8304ad38d0cb7384c915a2225bb85ca793d876927425ca71132e112f2c51eb74588a9ba990ed549bac12b557010f64791a548479ec4b8b147a2c22d4a499ad6e0d92e92676b0454a12ad08b1ed1e3592eb716ee1978cf3b41bab76c99f1d404ad929011c22dce1a5b96230525e3a69610e82b0456ba42b5d24463e7c9ea2746e9c4a9386034b3d84799e7b4bc3dc7e7625e6095a305113dc7c4c905568ad3d5d2cf55c5c15aa14388715a79080ab522287013d53a3b51a5b9ac7ab3ca29ea7ca0b1f3d88f24a8d0e54260278c6478a0a7ad3cb711a47a5e20b1f5bd2d162325b8a59ecb78fce676112a507135831952f53ca74789254460a9920223272c05053d8769ee9e4063e26497a0c3c69e671da87a1ab48c8a597ca909d2f8cf4f11a4e90f1f3d835a1e5e1da7aa1c97a1b05570f24a6ea02418284ef2f609097481b54a770e527a4d6e494394ea4c8e597c74e927a3b51a4555217d6f1f1d208582c7dca3a612182b78ad6cf604055b094565e5b9dc978f61153bc94dd5bd3c0eee54251a938f6494dd14b0125e0972f72d6d6f1f45889083a195280a3e72a747291208327cbd214e8a9414e558a644891676897cd5274e88b20c8fa3562ad11f9092e152ed82b0458ba556ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x20000000008010a000000000000000000000000, 0x2222022aa28a60220000000000000000000000) :=
  checkBlock 10 8 17 0x1caaf33c4167e578f5396862bccf3daac7c893ab602193110a3449f2394ad6ec06960ad6e9cb013d4f62b66e9d814a8d4ebd4f114a7c897c5d276ec044a96e29435b047a92edd97852bd4f101fabce301a59ee1e8f3fc3d8849fd825894208a9752a3b5230514b1ed3a50be42e92222b270aa174b13f994c94ec055a3a4a5064974fe46a1ead4bd162c4a50b9279ecc13a52609d2948d3fab43991a2450113aad3fb046095b4308ab042951584ab4ff2f22211a896088cc555a27495164c10f94e91aad879ed560c68288ca9676558bc1baf93d676459570f042502f99d88d8284ea048d2555622a72a9e425019cd6c93d2c3d51aab258394c682d2c3e53b3b15a4692aab8793d462148b1fc7fa0a808891fd16b102260284d353b1094ac14fe20a404dd908fd0f45a94932849d8969f4858288e92a87c14adc047ea35b85095a49864a0256a121ca5123489529fd6e2765510a5698c12a42b960a648c980a12b7519ac2784f2552e2155a415092122b60a8d10567a4c60a2274a5d52294a914a54bfd6e2a5467b08d415824c8e5264e9589352b635c9d5a0653f8e52451ac1264325d272932b1272235ca609198aab65e1daad3d852be45686ea95b2222e558c1435ab7011f2264ad15a5d162e18284762a9ca4e64d6e027f0c936412e5e82b96b6ff5b9468b0993a47a9bac128c51c24768c1264a35287fb04a36eb663a06d458f2991192a45ea30996e8a303f3fa2c9752b06021b4a307f45b044652750e929f8f9406730956aacee06ec2484a3a3b5d3157c927364a7a1293b94519352de5f158091524ee51b272d3c47612729760a43d150f587a2e2de2af90399454a3f91d23b254464f01060d44e9468e508d5195a52b064e294b12b4e55bc169618214a5bb663a56c1423aa52b60a6496e749eb091277cc3e766b0809f21d4e57aa7572212424fe46bd42e8dd25e421cc39a5d2b013e4424d99288cd3c731ad8246622454971cd6f055288799e4662af925e8296e27309456b6a5c055a7b1112768e8dd87a22f914a5895b0505298497456b7019a84dd258abe43b54a26ead395630508ea94416b6ad2c64a1ae23019384553980cbc7cba5118c86e8dd5694af90ca6e89bab4e97689b8d690a95b2095569449758c145292a8ea1209752b652724e82b96b7015ba2d1f1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x8010a000000000000000000000000, 0x22222022a228a60200000000000000000000000) :=
  checkBlock 9 10 17 0x4a98224a7294aad5888f097a0d561d27f21d3647ab4c167c245198227452c9ce1928c9162ed11e4dab5d209b3864a2b5d315172272758a82e562b772bd61a182748dd4956f1d25f212b422d2a6e9822544fd49a6a963a05da4cfd2f06b26e7e06b9fade3ae905d3fb055b150599adb2769de29214572ed09511699a0a2ab108b1ec9159936d95b877adc8c9deed4565ee5828e92b4ab3942363a72b655911d93891519ca56982a503da9452a45b2588b14bdca56adc70858a0aa5938244c992c9c9b0245572792a9546608aca6c4d84e96325416b32709ec9e4a52d0d5af90b17487cd0d82224b15b9432ddca1155bac592f511d3249152905609d2474e50cf8e9ca8298447a87272a4439ca7496339568a9474910e945ac56eef84c7c3a61a29411f2f52c34b3679b23a4e50c141993097a84bd4b1f084a955a72ac424f253063a72b660a1229d37441612ad1153664a6095aa523e2b4929469b49e2ac97cc5c4643591e1eb212c56eb302b335769c456b75f211e712dc26ca95c86b6ea8deb1f03755a9d8f96212160bd5daef9c847ab4ef3d4d901e4d6f97886e93d2755af9868479ac242dd2950a54adc1466b47952c17a860c851d162f977bb416edd305de14add084a25bab723a4753a1532176b05ea3747685896c3750aa34eab44f5ea3bd1d76b05f31f1465989390aad3c4f54db3e870f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x2001080108020000000000000000000000, 0x22a228a62200000000000000000000000) :=
  checkBlock 10 9 20 0x26c7c8bc4c33ca68cc34324a544846837d6d4a4d67bd4264a5136c911a8f02863a7d325325290eaf4488d26435a959ee50adc651f52a3a98a0213b4cb9472a9572ed1924254a21c809caa3768990a38ea95b23b4488f28d2958a212a50a5394854391d51bb41194391789c754a42b644091a52b1672ad2027a9059b84c9e462c151e054cfe03211ea62c4dfe28443c7e7fa6c7298a7908f4ece623c8ec3d372108ed2d364ee1ea30f53163f13a192918aab2e47908f43ce643d364c4ff2e63f211ea3945cbb5291ca998fa8c4354a7a92962956116f57fc4e72b7044d1a28c8e8a1579ff134cb95123d4143052365628627aaf33c4cb98ea02b50fa44d1a1f53244e0ae549833a4c56c143fd568d6287d395150997291a82ae4af1155fbfddac11da1271524ec5829271131d5f83395f3d24ebf17e13f98a4f212fd4a1cacf24d5e7fd242bccf2fe3b372689b2425fbfc349362655e21d4acf2f89904cb96425fa9417c90a94a6112693051f271daff38844974813b4930c55685f9ed9295847caca39385f9464d19e49cde3a9b26213339324ad17f279685493451cde3aa50a3c749a5f832a1c9b498a567c248e8e590bfe3e3fc17e9ec75264c58a67cdc5494a9097e20443ab50f6281f4a98ecf5216797c8484fd5a90a1eed7f9c63214a54c74529470f112c9193490273294767a4a60aa12959e5f97dea52c33c74c91325293619546e508b8e9157296e26592ff14328e3a26ca51431d4acce29592bf1393695e304af1427f8de57b9494932c9a18af1bc8b3396e9314a0cebf3fe5623457a6c8b56b162617e5191e890cfac834a4dda49c4399e19f3f4dc74da2729310ecf10e51a24fa9903eabd261f424d7e894dad4c524e89889c6422cd67da6821e12649ac5aa24439124d4d6cf8e8a32fc8910e5fbfddaa514a089abcd6a34589ca565788722dfe6b4d91e4158a4cab602d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x2000480108020000000000000000000000, 0x22b228a62200000000000000000000000) :=
  checkBlock 10 9 18 0x913540e31f48ce44fd6f2b0a592922214a964abc14a57ce42fd5ec9928a56e821593253752260cc43560211e5fd7462a026e9aaa995c744ad39488999dc8f9d52b428236672b2732511fb4c058223f474ad1d3243250a1449cc64bf4ec05aa2033f192809631f05f0d7019fcad6eff056c646a96f2b9f856b552515a6f4797e26f0d1469097f2557810b25355115fa64ad0a3355119f9394953347819e72d5445255fa9428d37a584c94b393257e82abe6217f371924457f2b8e8c123a929ba49592a32c4306724455264afdea09956ac40553a9aa99304f6bf7fc544648ccb56e6085ba3ea52e415aa5588ad0b152a6ab951c667224213add8ca95aa1724ca742873943b044385ca74a937547190ad2a52d25ac143856e72a493427672b937421d1a6ab05471f8e82b522232d554a2a1332560a1c49492b5460a7eb795c841aa569dd3a5488b5bac5fe294b14144b48d6497280917414b123442a2ec992a8c1ae72b70a955b0428d1dad89d9284eb04c980b5425701428a354a2a2ac9d60c45eb0f15a0dd90a0b2b21f192431f5b896a3e4a15b2508f28cad92a955e2dcc128d722fc1255f9d532588b124a8cc8475529733914a5ccac1253754a5ca8cca55a4423c51abd4a2c62aad98896b74ad22256a9414a549ee222a55a2ad834b0a595a1b21032c7d252688fa957223d1f6ea8c182934e9524946e9d532bf8eb642c4a39c8559eca36a9052c46f119a1c3c22ca31f5b899122b724a10e3ea333943e3ea35c89c93d484a36ac6457d320ea9935593255788911595c844648d4c8a52662218a992ac4ca358205532a65aa87052983498f84ea24c911a992464a1b34324a86d2c478a5266863263f395ca8e3a2acc906acac43e5699c96b2870959ccaf21d152a93348895aac8f87321e4a80a6582272a53040aa5743a02996a89db24ab29422c931ccba995bc842a9722755a22c45a656e0a2a524c428a18fce643a64c96aac5fee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x2004080108020000000000000000000000, 0x22b628a62200000000000000000000000) :=
  checkBlock 9 8 18 0x9c99248afc276b6162529bac992a8c47952474a91bac92ad7e374932a4b195c440a9a49d4c958946898b17fadc2a6921128116b139c84e8eb49494dd88b0452852846d6d924d67828cb196cec2048d51ce4ab4156e4e44590e5bc7505608874149d2c4448852359e19e44a942249167b245050ab196a2a28717112cf4ea8c3aa0ab73064a12b9eae433cab9e9469d1568093d21ca39caa49e87933cf64788f43ad40cf2b9e96251c5427556c1888a528c52c04529632d0ab0ab338f6479e492a02a39ca7414739adaa45093a54b05ab0f11f3c8469530f4397e126bf21cb110552962531625fc451e26a9d2342359ea514ac920219ea52c61e2948d64c9433e1e6493b11518b14fc8796243d474344c6ea72648a33d8a348c7d6e27423f5927e8fafd1333ce41bacf274a951a0a58c3c36879589ba227394ec04529465487d58b25aa4b4227473aa1f114145187554a024eb55830909d16a256ab52a1c4e90e4ad3333d27898a52849d58a14439628f8895d274ada0289b3c57a7e2b68d2963e6b11a2668510a39a3562162850aa679628d64c94588a52c42947a9dae857d0d1313680a271f35c45460649d5421167552946469ac5294249852d251a62ac56e524b90a14990f559d4112af4991321c49b754251c4582e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x2080080108020000000000000000000000, 0x22f628a62200000000000000000000000) :=
  checkBlock 10 9 19 0x5053a299d52b06294e4eab86c84dd091708bf4e98a17e9107b5f9268b275bb15122579160fd0e2ae5d22a1d67290c4c26cf6791e87524c1332e9e46f629ba872663267a86c840ba792867a2e61ab12989da57212af1307370ac556e521a6ea2a16241294529a5ca05293a7586c84dd4545053307195a1a3849d92d1e42129abce424c9daecce2614cab21c4fe1a6958b9532256e50dd47e133d04eb94932a50d95a3f2112199a12bf3dc444958a06d27673093944e4b5849ca7909cc54a916a54c24ea7298a879e8a548c91992396af158982947d45c5422e2a4ec24529094448494b3943b9562ad2126e95a62846c94dd15701728b524ac504c91b4d1731d95a3ee5908112a1116ab116628c543a647e15e2de5799a4caba1b962647424d6b0922240612dd5fb0406eab6333b15a6484cc8493809cb3f11d4390d495ca21d635b11d3a81f67a58c35922734d4353d8082655e459833948cad47445b262a11622e7660c84306428e82fa2e47390ae294b1264be4384749ccdcb13ab8bf2a71f13d4e50f0f0993c8e62fd2b45c9c588ea292e53850e484bf384849092b5624498a875282b9dc2b5ca42880c858a44a1d32133212fc9390a874ddaca6272609254ec044d95a2b49d5897f091259c879809690938eccd238989358b96863148889d80a2a10f49523809e5cb3d10f2643acee4a0794c93b3f809392a44ec3c928474f2992949d80cce568fc844592540666325394762a26cc984afcf6d522a0e6a522c45b761224c64a148b72909142568c522c934cb94f21cb252ae9f9ab0121a29b014458a14b014353b6a8734cc39b148b24c2023ea6ce6459adcb2b1aa72886b94c9224c59d8d53950d93c7e423144ee1a80982d50609d5bb1589889a84629ca991ca5ca4c08d39b953252a2d62b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x2100080108020000000000000000000000, 0x2af628a62200000000000000000000000) :=
  checkBlock 9 9 21 0x1a4a287484355161ccc94c922cf0d9629ca10e9b294b12fc6e89b72a66223649114b6c821dcb4b4163e122ab25687878792a50567a6d5a20a99132b9608264b58695b1f242cf2fc2d5caa56a94c588395720dac5324e54d94a5694c6496282852c15b272d6e4a0f2394d2872c4bf888b50d32116a5794ae56a8930da3e9aa6293a6ea65828f0366b648c154a49505569ba6aa8c2153648895a94de162e5485054785698a82c94d54ae1e28c4ae4258a0aa52e482946918fadc1534d9f8499a49d156b56a8b5414398965795293b142bd324eb55821463150e8f0a31e66e95abc6eafc628dd294ada585ba94c539843c44ab414bf54cb462943528dd60c841e58a2b660a3ca3282314ad3cd2cbf15f059283aa3c96a1c1d51ebf2dca314621d7f1f4ae23276cc740af8e9d499608a593cbf33c8c96a085aba4e9328d82af6a96e4b4a512d56c3447e86214a588b748895e0cf115fb15056c9270609749cc8d114c94a4993c60a442753222d4a49896a64a52b4d5132a33781ab5794a0a88a4ca55aabc2465a13c918fa4ecf72c4c4396211e79156b14c85894a2653b395183693a9923c529124ca1d1313a4e54aa38881867b234451f4652916252895c35194c9cd3302c9f54a0da791d5624c8b126d134ece420a3c94d324e8b14151f276ab847286d17f1d2756a49c52b94dd51852b941aca352b756e23ab5608a50d64394658c9452b9449d0264ad55a1c244a7411e6ea1d13528af1ed3a1c23855e9dae9845a847a8d620f46d39443c74dd529cc126b12269a6096a226b52c4fa1c3592fcaf26c2be9a5fa6b134e83ca8c30903132c55b3904da8eb68996e1f49bc746496aad374724dc9e2c4518cf58cdd13abc9dab09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x2000080108020000000000000000000000, 0x3af628a62200000000000000000000000) :=
  checkBlock 9 10 16 0x8ccdc1e522244f64dcac14c84c654a265726f084cdede999371ca3ccae4e8f09da94b99091d7287384877099234913b8d6122734d97c4dcdd298792c4e68f93c7c1ba5ccac5cc7e42234dd11aad8485ba4443b7444e125cad4939278fa26e54988cc558a132af2e45cc7d1911d4251f4acea5cb75b2c1075314578ea11a995251962d1d220c12996f27958910a3489c28d2c48ea945291a4882ad6e609d63a732b42dd264dca58e8b733c5b91e75488b556c9e120a3d464e8485b9965a9124e9999f2b0a89ce3293826719479467384c744d833a654a2bc4cafd22c522615691474265225cb064e14a9184b75b20e72130467ad414a8f304ea628c504796e57d2e82a56cc742dce6ada670914152d3229456d4ad9314b147946121a5ab71f4ad6f2787c94578792a5c224a6ec9caf152e195850b763a2d4992a423cb793a762933149d5e2de2623299262a970cac899133054229294aa26d31532314dd54c745796a1ec8754ab62a2d4a91528d37433c7096a9354c743ca2a5491533d6aad8484cabd0921257c961e0af4dad4a108b7091337a64142e142692578e289a4c8489322c8f70ac450823626ad2e8a3232a137b3dcad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x20001080108020000000000000000000000, 0x222a228a62200000000000000000000000) :=
  checkBlock 9 8 18 0x1095290d14a9b64ab4c104590e55c654a116ff2bd36d510a1ab1f568812154ab70b91371d7284db94a523423a9b5291b255191d394f560864a34868ab8ea956e304a30349dd4a49d466b14119dea7fa6c42686ab6a86309d90ec9528a54c956748ff6aa6ca914a325aab78a84dadcc1146e513613945a648f9feab5ba94b5051cf64e25293afd365bb560289084afc80abdaa3a411aff729eac12125f86b26cab8f835abcff26cab80b568608752a6ca9354548d540536af338234c94d956f5354999ea6abfd6e930f9415360fa4dbe49890548c94a28797cd0d1a464f95281fe8d7a95e87ca5057481fead7c902971397ca4c7ca0a15a2acad72ca5057fa35822567f856a6c9380d5c418d62fd561fe3cab537430874d8f541526203175299daa122972aca5122092be5053c9ad5a9b1bc2452e529564e41f26a9e48ba0a2aad20a914dc7c56839aad055286b24b1f4dc3c4ed2e498809e5366086094b0f2b556ff5bb149291510522aab8f8ab26c55933394961f1d5b84152252add8a1254dadc86a2a11da196f0f13626d5ef992a640874d96f1d3151587822d6f1d1365bc94c57ca955ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x20004080108020000000000000000000000, 0x222b228a62200000000000000000000000) :=
  checkBlock 10 9 17 0x9b4e4834ac2964dc7ca1c9ee229a9ac9d2134a5ee50ab4e8ab62848a3455a759e23ac532413aab8e9f2cf2c44e89d3159e58cbe1e19e3e536588cf4bc9370a745ab162a0934d96233d2f70a7413aab708ea0b5948932ae3b4f19f474be2a2c61ec53388d11acf25a7c99315096a5ca92756249c8d15e9d20a64a6d9f0f42ba40e59acbcaf52cd65486b11620a3951535d3d175799c474d6459cb2f628971123e4894ec04a1843afe5f2711d3aa0aa912e47cff112975a905548f94453ac555b04162e128a55982c5ab88fd0455c444d8935595f4719e1cca9305568303cb3d3a549831d13a5293701a18cf1338f97e67aac608a527556c50cf2ad3ae1338ab1d2a911674b1452885284c1274d60cf3a51a7725a60a1d574324e33d1a3a41f53a52ce58a314b154cbe1e2c409355916c193a74a510f4e99e8d13a9b09d60aa612d5087a6c915281f90e54a1e57a945290e8795f0101931d8aa6d4a394c946c7d121019398c9b384204d64d9c28d11f358de43d361ae2e12d8acbdc2a54e892b94459922151572cbc2b9cb1f08d439352a60a2a48d3a6770f589270e544b8437a343a4de41902107150e6e57090f3b1629394a2249170837a964844747e770f4241cc91928a59cb951a6b0913951a27480993094089d5781e63aa12950e9b67a8c4ac2a6566f5884b9565f62849912ab49d4b156c58f852a2cc17f8a10d628d166f24c1429724cd65582c5466b4ac628893e54a8b37cbc9ca5e474ea4bdc222ca9306760c14986762ce47c8893e4c59cc74c9a594193c7c54926374c92853655880a94b145897c750160bfe2a192b12ac4b60258cbc9322a14a8924d0548c7e121927523a64a5e74cecab1aa244a93063b1f06b22c9b3aa0a295570110997874aa692142852a506b11153783a9027cce52f3a52e3a49791d74ced054d8c155b161eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x20010080108020000000000000000000000, 0x222f228a62200000000000000000000000) :=
  checkBlock 10 13 17 0x8f9269b42cbc21ce14492f58a8c224ce80adc09b86abd2610193a4d8270ad42949b5b89326457ce5014296a10a932028ea6582c528e20248837d1d4a8b0819ca02ab97858d149b38448a732511646445906e15899e4d8404b6e152cbd46384cf2bc2adc24d99c489364655e93748499026b2644c91655afca3125499569160a742a91610a43b3d5e6084ea2c4ea14761222ae5e609c4244a535957192dc9b1365794ac533887314af1624c936558a3264b197a74c13e813a7d14691a096b391221c44394a57b1448add16558ab324b54dcbcc180ab40876798a4e8c94d93547556b556825cfa12eab43b158203c93a6b26e875b067cd4a533aac4e855932872bd8ac109d52852a761a07d58a74c126e2a132529369d10acf6ea8c156c1629bab79c8a12449d2dcc122a6e94a8299ea30cf0a551a74c1469153051d8c82b4d6ff62cec438c12dcd62953b2387149cb71158ccecee8b0295464ca262a2644350a8aa0a5ad6e02264b76289d22aad67a6c4e9337f89d5288a98a67ad55a5b8c52448a9331ad8ab560aae5e0af4e96b0d41433d5a4e96f1509b4e96e16ead828235369d11ac18eb15d30f1225288d6e8a509b46899ced4add4553a09382a34a55b88d0938aa75824349126c26a9d8aa0a4bcab4394ab112f93a72273359d88acd5275592541464c5536cf56c244ca222033d045c553251a6c45839c748b5583ecbe0ab7528b716f0f02aca548cce6a5b93652d2f304ab93c9433e6a4d89b5b82ae4a9784887a966b264b726c8f99eab93c343064e0d33512f3a88b52a85364248b5bc555a156990cf2955b350ad15acf3584893aad55c9c568992be82265229b07d5095a116992ad4ab76e852ab43c926c11273e911295161d47355856d0536990735288ac7d2f0992ae868aa5f0f4dadd8ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x20080080108020000000000000000000000, 0x223f228a62200000000000000000000000) :=
  checkBlock 9 8 16 0x384c511d5a84453a993a61a13274983471d31d4058a2c501315ab5703c916b1405aa2a2912ac40536405567912ec162adc1c275324ad92982252dd31424516e1324275368c98aad081384934d9062326b132409269b5790148c4ea031913380906e145b548cb06ae13a57ce44991262a6c25c831dd3aab202499194ea2c2acfa4d89b578712029b45ab4404fa70a763853618a6b1024990a9b5784ea6a9b0991329d80927190ea1d6722d435a7602e145b546289123254a4dba20a932644caae02c1978dd048ab4a580926295aa8b11d157016eb056f151623545163ae9629198084d8998691d08d4da3329355d29d1524d9ba4553a4489b4acab08b529566b2755a6082653b196ac046a88ca2e2a468e94e90521ad53a552b115e4ad0e21d564b8e926536c59784d9566322c80962770b1459013a5573310190897c047d3562a234a1609ad6f0f0b1274438734db15114c95a0bf55888a34994392ec560858a641ab3980892a6498a46d58aa6c4e464c55339282c5019c8a18aa2c2862a9b6ab844ca2a88982c5ab80b1809c35bb49ac274991aa4ca4e3e2b49980a6c11a7d15a9b3865258aac47e021cc709dcad0eec155ccc80c3e86060a4cabad90141458a2d2b38cd4305262953a265628d036a72b12747d4062a06b80ce44c89c9336945c55aae10972c55a609320d6c155b165ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x20100080108020000000000000000000000, 0x22bf228a62200000000000000000000000) :=
  checkBlock 10 9 19 0x24e7721e7095ea313a18d324b818daa88c9ca951c7c3052e338e510282b5482b055e5fa4c3387d0de851aa8951b3c2893a1028294acf4886f10fa1b252e0eaaf4151f6082d62a8714a57a746784ea1a713155e936a870a5ca55b8e122ac91aa3862a72ac4b382ba2491708eea514b1f2bc93922cf24e12c6f414e2244c931c3c305aa52add4614ae50cf4893a4bab4122c52d50557b042bce5438634e88ab852733c304e262abd26d506798d171299cc3e6a1ab0f2226a95ecf939c2a3a59ac33cbf338a521ce1091384cf419271543e5e43d6e0ae830992e65e9733c204793397e67857c565e932d83e94a439c31525e295aa6096f0f093a1d4a4e862a4ed50674bd8ac149abc21d5a097a4dcaa56ab3cd72b09d589aa498ad304d597837ac5462fc4c84cabcbf6a849abc770e5499324eafc6f38cbc3797e2bdaa21ce2a3938931324993abf15ea319d0f1225781ad466a91c99528af498ad1bc772bc4eafc579262bcde3b857b549d5f9c6b643c14a3ed35aa56c56572f8c91130410ed54454a49899274935fd5c2da1e378995f99c609625285290e82c55aa295332f6282441de329d31451cde4bb947e5fcbc0c91ad4b1522ae52fe5ea32724e6128a90949c1ad4715378a35fb55c206b2662aa50979ca671f091949322654a0dea5979ab0f5ba2c294cf7290d03a99d0a45c54d921e4550d6cb7467b144b4af938af28695b3dcb114c8991394cb949d05b9787321d9e5f90905b8ac7d160ef2f87a954612f87b1416e463ca22d904b682d939428e9a4ca0b158f8991b28787a9421e2a25e84c342147e8795e4cc54eac9272a18409b4910d6af1228a9dc2152b3ca1e5e15e812828aa1d46cf568a094125e93c5491568971b27962c7c829051b299568a51056ca65ba4bd8b0f5b84998a24d0a67a645f95eb527424f475f99f2b0869d48924d6a13aaf126bfabc24415325297e24d6a2feae126bf33e56e510a0ae5b4e96a1129d414b53263e20449a64a357815b09979465b6789d24c8910a4e916215126720a274aa44cbc458814ea8d7f156aa6c4dd27728a531448b651518a27b194b50570b965e13688a4e11143b658b6b252245b3432b216b41a1c3c286914183f4db3c4892e434d94552743ccf3889721c6910ea56284acfa8a92e5b4dcbd5a2a44550ec543c274ce62afc8e93249862aa50e4750548cbd8224287849d264d932e567d0c3849b8aa1209d41d1d1f5f8e524d9e13a52b15198799c13670c2421c9970b967243422e32e50ef0f9389320c9926c9d0875fa2c5aa262b2f6a8a5212489090c135c56662464f1f1224154a116a53058a6ac3d6eab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x20000080108020000000000000000000000, 0x23bf228a62200000000000000000000000) :=
  checkBlock 9 9 15 0x25e5bd1c8f84595648a572997b9422daa474c14d460932e50b6295166f9791f5bc544bd5a6a92b354e942852a8e99cbd522dc0fb2b43cda4ae5ad516e748872950aad8a85b8e274a0c49b54a512f5196e74c3ca7a2a4bab6121c2939bc931c2a314a9aab456a4f1109924dc2d572ac456d6e0ce912bd825a8a9122b7748872bc9b244235d2b53042ae8e99aa65e2dc48a56245192656e244992a4b556899244af60cbc21d52d5091264af24cce43cc15b8992045b9269197ba62ac51ca23262952ad04ae2a9162ba454855c550f50b54ce115558af425154dab412254c558a428ab21e8aa6d5ae90102878acac54aad422ad2642536d59788d10a1230993915396966b1024695e2128a90aad3950e9b51b3c1dc55b755221e8a926dd4d8ab24e9b6284554b1d042a9632e55183ea1455aa4504ce96a131512e48b149594787b756e264c51564c96edd6088ea8c156678e84592c45aae1eb70812454a0da936092d0a55bc3d32c52328ea561565b94747938b78485c936b787b764a117334350924edd18a5ba5a93cac49d3252b962208196a449909125c75d2d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x2000010080108020000000000000000000000, 0x2222a228a62200000000000000000000000) :=
  checkBlock 9 9 18 0x1727708d4e9628f0af8a9e293172629c31f06ec7c294e18aa13253a51e47c70c9458ba5461d28f1154792787a8c2b5467495c2c509479822e484a95471f2dcec4bce9b19464655e234d9316761b26293a791158088d465da6c8992958a8710e8793a57a8c8aba66616ed905694a4c93b5b97946385d2222a55fc54f12b87f9c2790c536532384c5122ad2651152a1c849b2bf1b22dd1212256a1f3b4ea8e3e17eaf1293857f0908aabd8a5bb64f1499ec386b6314f223d4609d3162a992357e1dc056c56032f3b9d2ff2bc8f23207b2f95e879285f43cff74d3c7491e49cc557cde6649c2b4c12de2aff3c4af03cc967a4565e2b5112dd6217dd34f2b92f3fc314f243abc13a71384c58aafcb7499192dc43d1a2c58a5ba944d4e25b88778bfd0909d4c96e84b863e8b02154a5ac56020a38aa953a3a474c54f17688aa64b76c86c9e47693a479b23255ea325a4ea1ee90529331547afc1c315338d93c889275460c587d252574852933155f8be8e1d4991328722a2b55ea325ee91b228e2abf2b8a5264a12d4c906ca5d5a5a9e23c58a7908acbd328887536445b155a8704c9e25b10ac93654a1e28ac75da2953aa304ead612495118aafe3e1b2789e410b2d42479479fe8711e4cafc4e9c28eba5269b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x2000080080108020000000000000000000000, 0x2223a228a62200000000000000000000000) :=
  checkBlock 9 8 17 0x16eb14c93a5b21e78cac43876ba4b69b08302c532b786b942649d4192e1070d72cacb610719374264a55bc045bd3c4bcb73a64278cad160d54ec544397f013a43a6922fe02c54d8ed3143a5e284d0c50cb61db392128aab4e53dcec25f153b4dd9285bc55092c6024947b2de76494dda7a2c6ea428084cb148b438ed315d20738aa428493ad52657e9bb785b858cf5ab0d18a76bc45889b1164db54c1809d30904d9d4e12643a89b49cb74c889274d570a2c879786a8835ba2d625fc56b657043e9f3b18a274c521e7a53c43c065e39426603155f9d35b3d876ba5250511c238872ab56f01979dc849273862abf072ac47b469c25bd3d173312f5b92f628c96a9ba26c7b4e8438e14e9db2f2b4529bab74583dafd82137393044db54b705bac4bf3849b9cc050d07096e8b9785ba2d623557f157284950e62cf5e21015b9926a90f2f1ba275aabf09ca951622d5a50daab184c7c3c4f2748af15f093957e0df5b0e246cbc22a78a663246890b54e9709ec588fa48add160f6bf21ce91d243a04578af6a9d215d6e5b4d83069a9c9ab6309976cbcb7090a5e3a0d52dd2fae92f3f86b942d890cfd1f3dbc65693 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x2000000080108020000000000000000000000, 0x222ba228a62200000000000000000000000) :=
  checkBlock 10 8 20 0x60a1c729aaa38f851c7c2e44dc7547257684c94aad3a5b211a52a3c52add8a1d29b057a6e4a74a8d9e3646c98ab706ca8eb610e9da24d93163e23e8749c9456ba61a47ce91d293092ab2a511d19ce552b554674b3e12f10639795e50d266785790e931399492f43cd533d4a0d58aafc8f57d6c0ea4b5797e5b9572dd2608aa8d5ed567cdd1627b0f3546485d21c64c3d1e57cbc8790e57851a3e8e2bd0d3724c1439e94d2f0789ca996aa2256a3cf226f1112d6c8f2ad43822d4add4547894a8a95ad551b3c0998acbc8ab56b60ea31b551149afd3613643a94cf04b4c94d95ea949d4a49d8a992562a4c54cadc152756296e0eec54cb041e53a5299203da3a6c7d274c14cb54314ad1825b9aa89a48b7222c55045b95a62cb4355365bb75320a53165a569ba5acbc9696b111bac1548b52945aa246e87721d115288321d5acf64c544c89b24a990794d946cf56893a427509997a225bc55ba2dc8717e43a4e23e792fd369962822cbb2f1323da1c0fa3f4d90e2dc6ea6d3226d9ea352b64242b75296a294d956844a64529125ab3daaf18e88f9ccaf26649cd452aa4b710e569826a84b21caf518a95fd6c569263559e0cfad97ed5126679c64e16252a1c52922cf8c85295ab15ba2c5b9926784e8f4976a8d59086499ead4386a94a64d1c50e5e571aa64c7c5689bd5d1552b3d463241e4814553ad55fa6e1224c19e6d578e62d50e8b13a1328b26e5e0d52653aa357d6c15e9928cd5ad926374c52d51615e57146579175b4dafc374c52d50e1aa6d275622645ab55115fcac324b513a999789d07554ad4c58886ea65ab1d04797e435335b099466b6d54451727097b745897e9788f9288ac961a26c8b6ea9546162a55b82bc45cbd3aa32fc6797eb16ac244999e8f849b54264f25896e5617f2f27e97cac07e879784ea8d5e28d7f330794c93b1f06aabd7e8fa4cf610e47a4f2f2bc9311115f2f4c8b16a84395f6751b3c3552651afc5ba131f4594733c9721c6793a57a8c44922bf4db95c301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x80080108020000000000000000000000, 0x202222a228a62200000000000000000000000) :=
  checkBlock 10 11 19 0xe9222609d34707aa162218b117482a50e4bb1583331aa126c13558a444202932658ac11364b94a4f50d588996296351c8b49b564e3d46a83ab55370138493ac4ed099304e93894792892a6452b5602c5b594c47cae20276c64354b655aa4c5498438de26d26850ae09693438dea9057a1482a62a94991e7f2f04eaa622275aa314ed6088fa0276aa40969eb14ed41972808d560d743069a2350a355530549839abc6f0d54d8854e9da5f06f428af53c471bd52931ae7e0d53062282d7c21dea609da749aaa9055a7622e10a9389113a50680a4ac5999ec3c8d58098a3b4c50bf273585494a7b22c2c4be9717280c9e3e414851016a8e11365b629e43d8691eab92db042447d80a2d2615647582c52228eb548ea0aed99adc828ad4d9da6283b4b1549564da1c46443a6e723152e43978f65b8d512e52c042dd16ed1da829d291101978f626ca11e56f2118a80a7e6e89b2ac97978f69d1ba2de022ac9762825f294851a5bce45ba5e9776b04d621c1aae94a45650e50dd2ed4151a20288cf4e9415527b1013c854bb562244a9828c512254bb5d2b799c3c41492ad51f4991d304b520a52ab42250e8293243d1f38a32415214fc2fd32934db5602465052fc11a45a326b43a0aad08d21f3d43a42464a55fb5449a3e5f90f82b05da4f50523287b0492a1e82ba4494e90ad809ee3229e972961e2b50f82b558af116a5293a8788d314e625e9d14a4ec7c3853a52c06721a4324d6a5162498d28d26c23652c54287698a49a1c49c9386c8421c932e4e186ac4286ed274b1469c21ed8b2f1214e8ea9482aeb28d58826725ac90d58a3a7326c8762842ca4b147d33498c5272e113f49e0a9b80c45320f2ab25e9d09acbe1e86a0aed01ae1f2f1e51a25d32c512e528c512786a0a5125f0143ac55a20a713b412f1f4984be4a90c3d0576a344bd2e24497a1caf4987321c934049755932c5609210e24453a20b4912e7149c7c88a4e9a893c35c2b1090a5e5fa349b86a3aed04394d2e4c8f14d45053282c9ce20f6bf21a82cfc29c9d36435c3016a82661a88cbc4b90a3e91b214141acaf1f04da64b93ca4210645a64972226aa6e0a2e4ad0b942916a53584bae49949c0443e826489943c6b25e5e21b3921e8509e979092110a2e4994bcbe0aed09b4c86b978948f28d12e9990b141ccae4cd420af594049ca951653c354be6b06a97e4f1f4b89c9e486a224c9a4b949ac56ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x80108020000000000000000000000, 0x20222aa228a62200000000000000000000000) :=
  checkBlock 10 9 18 0x939c427e24ca572ae56e21a9e9a4cf3041ec854e852a4dca7096edd88bd4384e26e9724fe2a0672f9baa511e4892eb96c89924ed93742968a76ae5ca1ba911266cae4f5608e1126678b18c9c2b916e70b745c9c34b07137697159788acc4a522ae13d460a2a6cb744fcc1498dd679b2b988915136f105acc536395c34908f70872b849b6797c5b9210934cb94b5709c48a8a967b75ab051823956e25e88a1c2d50ec5354b72226aa6c414bfa6a2297b645689b6abc63a15678b0413c672ad826a92d59d1e354e61263e91ec13550ec50797289d6aa6c829ca39536b77a85bd14888996ac743149d43622273635b90d6ab95c2087a59624360b1110e4b8972f8890e127a4c82a6c529324da1ed6d509e58a4223af143d0ca5962829821cacf26b158885f1d42fd214162a15a7967a6daa8f0971cc8b1ca8f58a0ab793c042b6e14a4eda88c53b4dd06ed2e5e385d258a74495d254874cf4dd7098aaf306220af205ab3115233caf3064e2d5c31112d708969828f93ba60a0d53597e9b192a93145698226dab1d057d2e225498a60bd44c8dd276222bc6ea75aae115e5f82fabca6414c116282a151f27809154cc33c57c94b913252b14c147c9c18b1557a3a0c5479e4579830511ebf93c05b233cad19e6cba45698a265aa47462b04af15e3d63f4b4384d98b4549cc1047c9c9b8eb557f0118a768f506ca3eb667c9e4a33cd913657b15d233c5688d74952c56ac15e317035cbd1130572222a912f429ca1ac853956eb958826d4a1da6ec453b5bae414b2d16edd889d3276c83a69241cc492911354e947835a3f2d3556f276285794a2d6222a5aa2a5d3312e527678979824b13a13a489c4d64d80be794bd054dab4d5679ec0cf3b50e35a6e4a608e53b5055bae4295aa60a0a5062247cc12588f97d563552533d1729658c46862c44f64b0509d25ccc9aa0a88c7d1e2668f10547c7d6f27808a2ae527057c04d6629da82ab41128d5cb044499e76a024ee421ac4c8c53eb3d5ed5136314d91aacf57ba5e24bd391dac10b7808b12a5da62b5411b2f2dd6225e4dd44a91224daddda1358ae9050dd2325aaed4688bc44ed40536202d5292e96289b039a2ce55286ebb4c54d91cab27625ca5628589825ca5ca576d3d6e6b0275aaab03cc44e94e9ec415623d88b92d3a8f4686a9d3430f61ece93055711548872ac8095674d0c3550125a3d8b332026e9219ca0a40482add824ecdd415aa4d450e7eb9376231f09792c4285f4e9927b4d87b1924e88b9ecbe9b49c274ab41b15d214a3d93a8d13a15e9d41a02c56ab3deb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x2000880108002200000000000000000000, 0x22a228a62220000000000000000000000) :=
  checkBlock 9 8 19 0x7a9ca1ca7d6e89d2868922d4a770939b8e53c4d9424a114a7a9aa42522426024744b6c6f511190a12e172a268633c20499369254a9aa2046952a24a60e53051aa1091848a3a1f4372a54d6142242a53d4d506ca131d529da6ac046aa451343091122a54494c1caf55094a6b5b8890d549a84991b28aa12a50f5354a544c3c44a124254b011ba44932286893752a1c2d52dd4ae53b9cc909e28f9213d4f1a18609cc8e89d374d5a39ac354a539adcbf4895a093239cc409ac51ce6a112d05291e42444d92965b4351ce62af43222369e252d2cd68904f455126e94a7772c4c6a9ca1c54a224b1404e53e8d9568a514a375266caa450962224a54ec3c5293b010fa2251350b945894a899e2ad3ba1c12a892d86a87d2260224c52a24c172d0d133991611552a248a87a9f459448894ac3c1eb4344876a246ca952b0109d408a51b52a0952949287de4474923064a4461f4309d88a8512e50ed294c144823b432ea24409aaa54a83e9754291358d529429495aac046a9252054a112a5354f645a457eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x2000880108002000000000000000000000, 0x22a228a62220200000000000000000000) :=
  checkBlock 10 10 19 0x2a5aa952640b68d9b52a4494b182bf4883956e8d95a95058b94da993bbfc071609aaa95282e95a6e92176b54c148a1c4d82bd826b264ad1aa5699e9bab872b54309e4849ea57ac6362242349d7a9c248cec1dcf23c57eff0993dabe8663029a951211c874a8908af3fdcb430ea23a76a94c502ea968662943709fee59087698b0f10f98b6515159a19437f8c545501225c2e54ac45054c86ea1c3a923571ec2bcf203aca58a7abc5094390990d0d82122e14742551252cac7a9dc4ae3a70a1c729c35309dbc6a7571ec444e18e88798843aa54a3051d19e60bd44d60248a95e210f4ac741e49567b85ca122ed21ee54c498abc4a9ba6784a9a4a918a9952c744459ee190d0daa1ba8ec244091215e895aa6c3aa347f862a24e53067a790c5609ba0c53b912a5264912982fcecaf2af1d1da305caff958a54d8888ee1bb090eaaf35a9452a642d4dd396128d246872104d9d69a6ac156e7311dab8ffa18286d98ea2a7540408e952be864e521455fe485c2e58891d14a1d49176abc54a2a455caff8d8af1e27283ca1d36531018e9c223ae16e847522a5788e172d0c8a91d2455209170afcb12955f1b6a81438eb764258e0b093d47296a48921414e6414730e6dd454ee9b0e508e7d4549b4a89fa568990bfc122573682d4ed314d73d18a4fc8ed0ddb2144abd6e9324251c77729e2425393c55a23e5fa2c4e5222b54a876092b28ee512295bc5aa1ca6ea848a94ac5139729bb110be1156294c9c97d162449b2947d3fab46e911295ca295e2045cad421cd8b4724e2ad515a22a91a586104a522e52ec5516364e6264910c5a3a568b29b06ae07588c8403fa26cf2d4e622e53c47aa12425220f14465a44547909cdcac104b52689294c1788448fe3bcb44c87d6099f2172b5484829cb4c178ab6861474ae23212428fc24234d54486ace51d3a8892952256bc424ec6484f1424374f190905376124ae2a7508a9d4d960a44e612b8a9f48ab1517571ba3662a788f11e2f59c844a2c484ea733652217c22db27756d2d6f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x2000080108802000000000000000000000, 0x22aa28a62220000000000000000000000) :=
  checkBlock 9 8 18 0x2a484a6caf3fc212f54050e2955e3d515375ff33079989125286ec144e6628ea4eed6c837666673b62a18a9b24e8abfc4d892b651557a4eed88853122931432987524526ff8d9e29901224f9ee3678bfc789da6ea1c7a9097f95e63a186b057cc68e7fcac2258a3e8d60d6a53155e5252518aa3cadfe7b46c438ed5787899c4264a6e9edff430914f87d3b4c5458f523a48a02a51ea8e8a14fa02c54394c5787aa7e862bcf53d98e660f1529ba75116c509d9c87d1eb394593e404f54566e14af1484d913ec57fa3e670a5788f17ad0e2621ca5244474ff769ea3144a58a8e9da7578d0c5788a8a5415228ec9c3a922af7a84e5ea75245ff1b49b041ed1b22b13a383751548c6d26139b195f3313a49caf608a5272c137522930a52269d1826ea4d23097a819d4b3149c869bb1d0af2966649c55da244958458ff47898c6671229592a7b1138e847656931eced3a87a9c444c4d2343788c1294f14241bb4789a12295e2671e262a427b80b5444dea76850bd476a655e0c14553af51e3133744e88aa746b57a266c99e3a24e89a34d5226dd11a24f1b103256eb64294d64589cb04a53750914b1549bd4529aaf148893c141828148bd4ed4f82653a4a835c9daa9124e89a9414a6bada2686abe02a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x2000080108002020000000000000000000, 0x22aa28a62a20000000000000000000000) :=
  checkBlock 9 8 15 0x569ab050ce112ed416371f0ce1ac799c8a509f358f2ad079255feb730815c43a7cf7111ead5548879ecff29427b1d9fb54879fe3dadccf7885aa125698456bc44c44ca7caf3d9123d457b54ad6788915acf9e9e44c880b3cdd6ac84c7430f22131f1ca679fe33c753153f434a84ab84529bb0524e8fbb44850f76d0c7f8d93fc98bb52b114c86ed0c4c4be0be753b5127921e26252bb63e0473aa252b579ff210918f95f055b83a98aaf25648848656a5339213c47f2222fb3cf61225f5bc7c678af76a127a9017287116a529ea84c0423a57974a567a55e3436a9cc394ed578fe7f895a4e8fbb425686ff88852c7c476868fbb439686ff8d878cac4566e414798d9fc9ba2aaf6a825686ff26e8a86b08e730e72b4dd12af5ba4c4844eeaf157f84de72e549c375caff889e20fe4f99f0145419e2aff1fe14d4a8abc55a20273286225231f1058aabc1439cb950949e027ab3daa4e439c9c808f1a5d042d4f544a4403c9ce3b0d086ce55733c5425267484798ebc696ff0be15c674987fcc51539abd6f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x2000080108002000000000000000000000, 0x22aa28a62a20020000000000000000000) :=
  checkBlock 10 9 19 0x414f58d9013b4f110570a12d507897d4a43d1ab73988491d3d4d578a1c788ad2dcc18dbfc5094a484f143c87b3daa42480bc484c858273a18294dd339cd27242ff354b74989f2129112209176a12892796ea51392561e849e2f508ea76cf528913c5ea21f5350c4acfc67cee12730ed355223e8914050f27810144a95354895c2bc3d9e12a4e982f512a6e982914fc9d46088aa4f64f2127893d2d54aff33c384f58d88933e866311129833a94ffa184a912531949f94a4059f436a8f50ba35a9480bfd6e730758d9e22868d995aa3fd6e93021dab010938e95b058487b0589db5b2561e10e78d6e0289375ea364f1125808ce4f0f5405123d53b49dda2324f4ec3d4aa33bc7c829e2306023549948852922c13550e0a580b05112b516304444a5b9583213c5fe3959e2a4f12b46e95a3fd8ac14f86eab5110f562b0422c1cde2a56aa2206aa2d42c560abc728e5364dd888e5454f15687aa2a8b1cc509b21cc9f6294d82ffab89d1aa56a84a58a5788454f1abab5fe871e2306961e2c52c5160a13ab048b7f99e2b511374cf08762b053e53072bfe22678469b2a10809f5324590546b15822bccf6a9ccce19490a447ad2c44a0248c9c3d4a544abc375426c8794488ac758aff021a5d52a44a1122ad1988d2243a922a1399fd6e3fc244876ea2a67850bfd1f339fc33d433e9ba43a7c7292282882974788e6814453e2d40e6812253ec55783fab4e57f81cd0eff10e569121ba8948a7ccf2991f0cf72bd415e891f48d13f3372bfc11b1d0e6e57f91d394475ca7abfd5ef10e6a58f121dfe0ea5aa453e6794e86204629cc11aa139d1c21ce63c526a3abc7f33c78813eada0bc6971f0e690a2a22a94b9494bc6964a462b64284c53997e66ff33b04266631cc7e40452d22f1242296c1245e3438f852849bc5834310e28495398c14999d5e0e71749d9ed50f1a581d4a539a02891e2a3a4e935782254b3914a0eb153c63a56d2c8a86ec74adabccdfeb70d9426027a8890ce84a94c1788729257a9e289222dd2b4c14f83562a2029d5296e609f48a90152a54529ca304a5255e24749f24a50b952745dea895789093972a124747c3d53e56a032767a8cd6224a50994999c2b4b7849397a83569a415b23d612a5376022944494b3924e27b55e31f0737282969a6eb962223a72ccc1d63af14555a0f5a1bc4455ea1e267528f10b54494a88c863a3c4dd56d2c4e62a475e3335bbfc7295a50d1f6ab3cef13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x20004080508002000000000000000000000, 0x222a228a62220000000000000000000000) :=
  checkBlock 9 9 16 0x9127d0f13f090918f893779354f8b78789384aa480a1247cc52e8ef49862cb48b5bbc42929c9e65a16e5f26d5247d012c496aa61225ac5405e34d0d65f9521c2672450907f48a24939529d8f84ec8509212f18081ae7244a7444aa496a02f162a949c888ce4894264e548549d53d0a9ada749ca2249e1278a263e23b213c50f0913e93b35111a1a3f2712244ade0222c3c95d4850f8ea849d21e938e678a244385f21d1249878a668d92c4e9e33d27b1141aa58ac1127488574eb2727e120ef4be3684aa4609224e444a463684c7d2623e28f3388ce4a912b9cca449d353866652c3ea7a9ace6522351f54c84127439492d49e3f094e8911299396f0980b741468e9ac70ba52a111316c70d47542588a34048d4b4dd488831479ca6c284f21e5233505f3c8e2c50833c84d9e47f1dc7174b85270912968651bbd3a23aa1244246729d6084a826b433594274a54b1909e41cc44a8cd641a44338a54d427b84ee5182664f28dc35d41a4e9d12744b061e04ea44fa2c61a74cd416c87a8cd64dc9e12cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x20000080508002000000000000000000000, 0x222e228a62220000000000000000000000) :=
  checkBlock 10 8 19 0x5b94a60822d46ef2a4b78a88a98257d1cb70898aa958a30450d131f1192a4ada39cb1584bc454a220d254bc58a42484a1b2912672ac42b5e2c5368ab8a15f9c293a3e8d9de16a7d588b1284a926c9962d1c3f936b7046d5a548e662a6c568a9465623aa6491a396e2647d0ca3ea447791b5fcac489531d395266d8a8508b58a85fa451d8fa4c24de2878930ba8ea855e4cb15821069b88dd9ce3472dc51e1214648982992628f942a98aa4dba1c2a11529b152385ca950c2949de91070b952a2b522254912369b3a8519224db9454a3309468951529b0ef949ba1b4ad8aa444893675122419369f25d1c1c2e5a4949848a4c248ca4ee524e08d254be50cf66f1bac95d304748c194c3c4dd422a5363bce148c5435927464fa86b942a65270a32464e1a4c268e5d152568b1285063952b110ce4ce5618b33979461374720e1218aaf1dc489529b8d834a323ca54912d48ca85ca9367c14728b58687f384b73082d4fb3d475e22744d9c2e53c4b7a692727aa0a3ae14149cb1438a5e86a324353627299275c213e7d0b24be329d2c49962d1c2c4fa0d63ec65094e843d1f9999cbe2d51335146465279791f44a4c4248b5a98ab78a82fd270d2751f3143c58a1172f4cc7f2131fb98fc39512489163f838a74930459465e8f9fcee17cb74d85f3151f5fd1c21f1922a894e89d1a43684e4b2c54ec655e04eccecf2f0feaf17d0f7288aa7493c36126b1e21fd162443c63e7f4361272ab54a0f1949ac7f0d61acfa093359f49d3889d0ca5a8f27d3fcd414a77a183f1dc24c9d388fe979466b3ec9c3e8359f4bf528a5028cbe2a7d4ec645794a14689294913eadc0d7191f53a2fc3f9ad4ac56080bac19aa7291252b52549aa7460870a64ce8c863132e1518992d40d73325a748cb065e2b56f150a19274d9c34724cb794a2f096e88ea543752a91294b510648b04264b12d43ea955e4649960c540912fa2a7d4366a4bdc28c897c351f28e4f090fa4d4fe2563221a5350d154d8b12650913315435c21d45f93b9415a44cd52249c4a923353887d1330d7089562c3d9f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x20000880109002000000000000000000000, 0x222a228e62220000000000000000000000) :=
  checkBlock 8 8 16 0xdd13988bd4910729f4adab82e96b27978ff3d43ebe6361293ebfc07d4cbfe529ab74f52d513151ba10956c94dd26a1d50f7ca22f58f84094b093d443939409fe52be62a9d0b79488abc44b839ca51a25d32e57f8ad0a1578a92865652852a1d5af114b0f8291b0fe83094a3e5a9f4a59aa2a204a578ab422c9d9a9434395e52c3df21430529429642789d4509113e53a831f282c3c88b95eac51ba24a8aa1ca55688dcd4a294788b942bc72a64ad6e94b157fa1e22aad046a1e7222a872955ac57cb640a39cc545687d8aa0a917c89d4143e922b5106529153eab61212e294f94e9d451a0c40a0a52a445254a88b95eacf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x20000080109802000000000000000000000, 0x222aa28e62220000000000000000000000) :=
  checkBlock 8 10 13 0x7323a49d1b50b642033549d197ca7423b058f90523af98a84be2b0580a944662a6c83aa4c47531285b28d7fa02e506c926918f89311ae503aa266a72c544d6228c88d266628fb65fe4149aa4e7f2a602dd14a295013f81ce3e3e91b3fa952624f391024d54b0913e8e9518aa02f922247c7d52aa53af50ba22a5d509024695e0871fd432b4754a09f54a1c1c4fe43a96020a59c93f1b040a750e3e91d4054b153c5f21ca8d1129f05323a3685d469ce664cd214563e870891cc9e224735790e937f88a9e28ea021f526a5139408a921c935291d27c80a3b157ca741ca8ac749d439053e51622b1d23ae549a85eac5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x20000080109002000020000000000000000, 0x222aa28e62a20000000000000000000000) :=
  checkBlock 8 9 13 0x18b0f15a4d5156e8997283aa22a92749962c042044ccd651cd4fa4e450c9515568931e48789d8aba443e6a40a2249a1c88abd8af907f43db2092c26526ca459e1226d2644a59e53d0f33db28d728244ff1526635c042855ed96e867a02915690f1cc2fa8499a7c9304de66438d6679754240abd8b0526a3f89f939522a4b73e62a1f3431f6020a188b9407f50cd6728a91193a759e1b48e85d458fe9f0e206d579d526a90f18282a55f1b0f99ea2305368549a45d3e4729f2758ea844b5114550245443e82817ca758af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x20000080109002000000800000000000000, 0x222aa28e62a20000020000000000000000) :=
  checkBlock 9 8 16 0x10f0e5364ad43854c74e52b44763e9323a87967285cad911939526409093651acf52c140ea7f5296e4556a274b52dd058783ead447d3a13db213a7f8aa963a26b1521c9ca955af915a1944d63a2ddf3153ea122a4b716e6b07f2a445ade2a7d078a427f33e3a1fdcb431352a527116b78ac7d4b011ba0693a91d1f5e290ad4dd03a9a48946b943a63a6ea76523750524a8ebc4ad4863e09aa52d49d3751b087be65e4cc4ccfee5476373521f190ba3e9ba4eaa48ea1eb78a82963af143c5b8a59c8a51f48722d0f11f2266b3397c54499433fb9602282234b77ca028ca9456c5443d1b0511d2b4fe1053295b3523b4346b949aa364bd1b2dd198a88ea3450a3698cd5cadd6cbfc2827c9d672484a98e87c9534b878374f13ace42dcfe54c743763a2dca93aa242a41f2a1504dd499d672294a987a3a9d8f8a92dc1e2a53747d5487d2d4a55bc745ba4e87be62a4441e52644ad4374d2a91113aa741f3433f8755b89754a960204bb94673fd0c528671f4a54ecd59ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x20000080109002000000000000000000000, 0x222aa28e62a20000020800000000000000) :=
  checkBlock 10 8 18 0x8b264e921c0f2b73fc049d0c639b3c2d49d396021d2809015bad42062add395fe27474c748f96f117aa2436662404cf274fa21e4143ebe6373549e3e3e43fcfe6ccd4679b31974ab44747d2b5fe3748d395121358abe40c67f3a9357cbd53a3743f90e8d13b5295a4ebe48a8e655cb746cfeff6c87cc6c9f67a840ce819489f14a43d0ea111f27de28794aad828f115e67d2c15315309cb3314b391b3118089d07f22d4a43a8427ca6ab94aad0965b90e8a84bc55d27d7c84c91a4f92f470c616a534b89727c8d394e73311509f3992f3329829a02871ccce4056e8dc7c21cce2431d5b83a4fa50c743a4faad396367f7f88722c970e940a744b874a053a529f44f85d204e52dccf8e87546ce588a2427c674589d43a85eac514a488b73fc5a8f98a96eaf498849d2f511f8a87128c63879198ebe53a0f993bd59e2527504ce3251c553a4556af91f2a5808b507d1fc6ca35caff08ead442652dd3a81fdcadd2d62301266579ca1fc80ade3a13b3509f8fa032708dc7dbab788bd512090a2ad97293a395156ebfd090fe3a94af919e4994d46839b649343c1467912444f919e63938cf274fe1158ea256ef550852c1440a6af911b9abfc0752466a47503157ca7492a2a488244ff395291d3944e90f35465fe84b642e85a9c52225c9a9029127df2cf0873882460a5d25e6910e48a94ff015685bca456840bc53e8795e0818ac6487b654b050fa21d5a4e86ca74931f41fd2743e32195156ca1d4b0111a25e8d85387cd4b74b9024989793e87cd51116a3c53e8124d0e10149ad55e0f1469cc7f20221c939ca9f2f23a47526af43d4af922a1e3432361e23b0f02bd124f4990e4b94c454f14999c87ade96294475d272a344fa96f1101309cb15398b7256365158ea0225e8925e8d7291c25e5e04752a4c811f4873396f4f0ce5b97e662bc3e4a53f93a611267287f2753f4b23a72c5444a5e36ff03eb3c3c8e540abd2616a0f2756785d72c745a93e4bc4512057ce4f9398ce871fc2e9598ea254223af922a814e843ce46911d8aa1ef952bd58a6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x20000180108002000000000000000000000, 0x222a228e63220000000000000000000000) :=
  checkBlock 10 8 20 0x4247fa0ab52b4d9019d3e8796e2349f2055af1828a3c845a9b254c3c43c9f2b4ef82bc48ec6dfec511d788b123ac516ae17a8316528ebc446cb7708af13a812de52274778ebd425687984a93e9b28e8489fc1f5632b43d6a0b78f9fd5a06157851ccf4b22d1b4f9f52d16aad4749d881988ce96c3d8b052fc5422a8ec3de28684ec351d0f12349d928a0c842be62d98eb15fe23b4b017d1a9d2d653391c2474e18f98a58c3d090e14763e62962a92824742aa3652f112978d3412ab72a4c58e9514a562254c512d2e9029d70c55ea892564d4b72655a2d526384952b56213643d1a956c84f95b15364454fa40c3c46d6a6c9ac96a3651cb1adca987a6d8a11b0511a82ad46cab416e8d82b15e2163051e24356249ad4ad23a9091f86a744755a4aa0ad907d568ad3f8f10fb1b8f8399c2793649d3592146d0f4db15fe234b511a5196b5b5345aa4c3a91a70a744fa1287ac41030f4449f3896e0b52751a712dcd62049d234754db142d4772dca39485ba54c52763b157a925474708b59aa23090d9568f162bfc5a9622562a1f4e125af10b53856f0f62c15de9715a12224c5d309624bc24175224db641de361267733946a91222c475548575c2a98782be567d43c70c7426cef384fa96a44384ba46cfaa98a84dcb5b29521e8a858a2a8c9de6112e9b849514251b084974fe779371548ab423a9b43d2d54821eaf3ea54174faa98ab160a08d44870c7470a352a50c84588f3094540fae14aa444265e234b1a89464448ec3e862728aa0c9b6282ed0c17c83a399ca325c9c9021dc5f2792f0f25e51c55c29d7ab3c112f59c867c344e63a56b144a51f31672f54e8970533ea7c86886c7c46926c533ce4ad5a82058a3fe1a475ea9d21a8298a5bad61e09aac4fac53d421b1b2bcfa56a1eb518a4bce12851d464fa28ce11431d49a762af9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x20000080108082000000000000000000000, 0x222a328e63220000000000000000000000) :=
  checkBlock 10 9 17 0x1e2424f12a5ea16af17f9d44354a3e56a0b52a63b5b16af97ac3c4754a5a82fa54a37aa442d52241433bfd5a50856a64ee4185697c1a55a973587f886d1d1d789f2a515e14a8ebc4ff3a922b51fedd12a528af5a8a52a4ea092952a50d4190d0daa92842e9f522f544c541b4f9828952a4f925dea1f2af13948536ff5a9050af7a9f2b51eb21425ba4144a952f53bc6e81e5f29b0f17fa12755ace47cc747a96a918f91b15e3e9c229a7538446d131d7aa547f8ff50884a84993688354b74414ea77929384f99c90d95905236f50faf98ead62a9316a47497529ba14af5376122d4ad295e206b78a124b428cee549f44d4af19cc26b8aa94295e247e2aad1214b889529f22b4224d72f8aad457a3e25a4149957cbe2a84b76663e44d4f98f8a5132dd3e55f390e10d6a53b8f9374a53f86e94a571fd5f2f4464e0f129a948312e25e974a897529ac5a828c73529c27cd0dea2d61a8987c0425d013bc29687c35fe80c84f93c852c048095b052248ebe420aa120a95418f94952f8782ec14458faf9569b62a2369712e8a8978090f12ee12bdf21cc57a4c97a5dea6b02067223512977a856c549c95b0f7cbbc234b23ca02225ea46d0f7f91d4548fc3df29b5a8808449d48d4e5017aca426cda11a9b4ba2b0515e11a714e61e2055af911a3a8234e66b0ce9b87a020e27f2348b56a95e2c50997c880cf44be0278cb4242f17fa224bd118088d146892849b1adf31d0d60d6814d88dcdd4305528971162027f2f88a97c49482f941a4425d257ca2a9b0fe46916454f99ba955a23646e2a415152a4a139bfc115779b54225d5a9b11254905264829d542af1fe0d6772860a0d71d2b5f20ee9925c9b24e8980a95ba0fe991129321e889cc4049ca2af92f8f910244d05158f90523ef987911264ad7fa6c24dfe7c9e2434f14149cbe542af0893f92e22c97778732349735839a04894da958ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x20000080108006000000000000000000000, 0x222a328e632a0000000000000000000000) :=
  checkBlock 10 9 19 0x14906b20c9b1f4ba25d6b2f27c1b62a22b272229743ac45a94a22c3e96a05ad1cbe7d4fc6e2ac50614692e18a3164e8d0d6978d852c9749d1a46ce26b24e2671549e5e834888cc54a4a3288b944b893a8d1a3fc254a1e5093951507d849ca3961a256794553f1b4db3c2662a17c9707d41b3d220ce4894a6b20a465278aa867d14a43c4bb3d159a915414cf2951193c34e247c8fa226719e528a53b9074324e2131f9988b3b8cf375072f3f85321f4b129295ca7d23a82a2b1f0914bd2e4254a39450dca7967c353609972b3c3593258c5487088b959e6c9398aa6c6c916a562c04869294158a3154718a92a062a0c53c8d651923474b84265f5149d191093590f47c84a5d36122459324dcbcff013144648d8e98a474c580b654af102c64f0924ed992893b3d015a8b5136d927286a0af1628392d482c240ea6b106b14e96b15086cbcdd495396ca2a0ce51a5ed9454968711b5aa120f2c56c8b536682109274fa6b21e2a9b0b5678836c93a1bad9454d24a4869bad946a466a3c497c7ccf067c24f192818cfb3526c918a88713d504f24ea6d8b3922a424629f53a9f033a44809ac773f86b0ce4ea1d8ab540812e4ec352593a12d91b284a6e2211f4bcff152361366722de2c510fa1a4aa789b2341acff1b0ee8b9cb654af90ab9fe760e56ca2b39a58d98d89d4040aa87529ba86b640ea52b663af1052c6c6ea0c78a36773f86e93b2936536e5a1809126d43397ca747c93a58c3c5883fa5c9b37602e504cd3af99788f8fa7f276371508694a679c8e5a1a2a14a439dc9b979154e636d99a86cbc425e7f45c5451e2a9c9b31b8c92f13b1139421c976c96a72a5e92c3c294f93384bc14f926cf272bc4928993e53a72c548a8974f87c8f29b5ac6d8aff2ae97a3646c1f62ae505d94a23091027f848a3b3924a8ead63e204ff8abe53a1ca8712584be44bd0e07fce53af9424fb15588439452d11d7c8889fe876e8519dc8752d0c4762a22b096e848be6731f14a25309455ba1253750e48cd51522aff295f2a16c897942e50b58d8912062af909b244a325e3e1363fc6ca350c259e11623678be4fe3e499414534b9f41e2ff4b90f1027fbc5157ca1c7887f2347c942876ca958aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x20000080108002200000000000000000000, 0x222a328e632a4000000000000000000000) :=
  checkBlock 9 9 17 0xaf101849cacf1398a9c2528a57a88121e46e3211e4eaf11540a7df29d0f94e84fbe5eab1072a349f7a857a0511102f91117091a40bd53a47c8aa3e80c3ccf10d4561e43c91395ea788244e597b86024f0e2af52a243750f7c83eb3cf9394dd8282353a6d23e1741cd024f8795e8915edd1ba2451a3851572b3deaa1043d1b8a9ca6cb3e0a27d0f394931c29d1158e8911e61e22ae172b3dea2bc6e94a67a043d50f82891529c4849678aa1ee1446029514a46d1514ad98e8319f4872948ab842750e10d52c55f24f80850e031912e27a2ae17287d294a91053c5531d13a3883e9bb2d54c063e070a54a97a8e1728e122a80aa54a891eab107152870a2438a95ea2248111b2d8d6a57ca761e771ca8089121c70a2a395baf5266f94e84ec54454e13d53af904a9cc912b90e0f53e50e48a749e8987846be43e53add1c213a4f43a253e1014a8f94e963190f94e9c55e37470a54b122a889baf91153954243d2a14309364dd92872a54b188c142753e87886a869d38872c95392740bb3550a451a4b4286729d13b210f940c544e8e6276728ab95c2f567a0c122a57c895396023c4469ba52a447a9e2e512b0149852c7c6e8489c54af51ea8f846a4f1f84a024662af94e84ebe44bd054242651af9488f957b75b2bf1ea0fa365ba82c268e1ba4eb84f5679153c5050a58a896c551f4e890ca5154999ef58e89ca74dd1454994a33c4e94ad96ebe467c148fa6a948529ac35c7d3a25c4b88f1f4552613b394bc9767bd52208d3e4a58fbd4235eab107c94b1f7a87cce62a9d8788712f43e2a6c962772124e9b258d1c204a57aa1e4553a25d6255db26b0245024f25eae8d813c97abcbe0a12329455ea9312f848734bdea2547d4bb3dcaef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x20000080108002000000000000000000000, 0x222a328e632a4200000000000000000000) :=
  checkBlock 9 10 18 0xd90ea933962a4b8394af49c542855e72b65ba0e5708fa49c54c53654b0518a3159e0eea533c5f9274db75b243caf4cc5fa740fe6d3654a4897e57a2e2a2943e94ae111258d9e8372c044e8d962857c54c5375261264342dafcef4ec544d98a77b649152be48298a4344bc14c58793923486b84c53bdca2450f1065f9df3d1ba529160f9386dea54e9dc20dc277b962aff00fb154a9b4978283ea5c4bc04938ff77a33157289311f3ba4e5092a394fa86c541535b3b97f0111596a3ad952bc423aa514b0d78852bc4c51bad98286ea3a933c46c92278a3aa57c886c844e49143c953691f434c54ec541167752bc43bc9d94897588284dae18a870c549762b95ff2510d7f893b743163af93bc50c3393ac599bfc2959e10d57c9dbb016c826db258c148686ca949b6e98a09b6ed0d0d25ac567c0450cc599a724b94a50cef4cdbaff72c4417e93364c525ee51ca62a5c47ce5498434ea7f629b2a50e5498939525d11da8c35b2dd828c54543162ae10a93854a152c54762b0515219d472a4918a9114e9112a477c55b2dd12909b9cb6499a5311a186ca2a7f097949b28aa4dde2428925d1570870c549762b95fe12667a44790a58685297f396e98a1628f97e8698b394762a9d0ffada528790d48a4e8a8dd454c5136a59cb65f31b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x880108002000000000000000000000, 0x2222a228a62220000000000000000000000) :=
  checkBlock 9 10 16 0x20c28e3f350c5a1c745789b35457d0cc649c2fd4322b5743d27579ac3b5ba274a1608e27f418579ca6b5191d1362d55eb7094cc4ed54b5527110a526caf7683a5221ea70ce50656d4c3857e23aaf7496e930e1938a50f548a3a9d57a8e2a2c4629c25aba4a387be4589b21f456cbcb116a56ba44e9d26c963433191522a589b3112dc1829d949b28a9ac4a515608d92c55a7f4184d6728ec546ca2a23a6d24430a2a774d888a3b153655eb74989333c25d9e6cd8c678a52c9061064f25d2233d5b2709d36448a3b1535915374951b213e2a9149abd470923e052a555b1f3b834ac47295ac54b8b71f28887b25e7a7909d3663a4887f1ec9756ba4c618ab708abb4e51c22fb14dd4c88acbcb13a55a7f418af384a52547c9c2c52726c8a94a897c557edd13d484ea41922ed062a2b2f2e8973c92a58b942a491ae96a7c8c54bba4454a9374ba1ba614552a01e4d6754aabc91279392871d08b6eb94ee4badd26ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x80108802000000000000000000000, 0x2222aa28a62220000000000000000000000) :=
  checkBlock 9 9 15 0x3163aa92bd3b0991c27495eb18a824e91609ad0d3a5b205d4d9c3153058a830839395ea30c5529ba7095e4d85d4244c9d2e112b8e9c274abe2a122d528c4ddab1504acda998a98aa508fa35224651f3154ac193a4c2742a58b0518aaf4ee6624426e22409ba444d560a74455d2b111198a2a60b150609d6eb541fe0a454c5938a557b05261c294a44e50a538884a951a9d51bd4528d94d93e4887aa74d90996c982c513a4451d62c55062729d1c213a48a964e36479245361c4a5252dd57a647a823a447ace64e294c557b0526234dd1ea9d2761ba6b13a9f93c7c2451d529394753b1511a6e95ed951be40f6dd6c8c13849f628ada2c6e91a72872a45b22658a7b0956c9c222a9927d8a53998c520a365ba3e5152758a9909d7a89d112a962ba506274a53141c53a26db2dd1f2e907aa74dd1dce209d489ac529dd1a14a4e9dcaf62b0526ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x80108002000000000000000000000, 0x2222aa28a62a20000000000000000000000) :=
  checkBlock 10 9 17 0x1d297c54364939fe7e91074a7e2ae10f61aaa1314708f6e98a81ab1950b14ed3a582af82822ae949cfe97a444e98ae1040926e98a9da8284eba4b162abdf2354c12627ca2a60ba462a2b2f0f94148650e8e17ca358e6604b38ba462b04fe9f09d589da628c51216293b114267224e4e1ec829113a5dac15492f2c488ba4a38aabdea24f3f43c749ba6a88a9b2a9182c58e8c193abc152af8a9bae10fe708306be97c450f9c8dd06096e7faf9313061e5f54a2a939054444e889222c12758b3949c3753a182750c1279d2d56289f22562a904eba449cbe231557bd476922264ad3a53a264ad7286e912e51ca3155a74a74c213a48bb44ebd43e9c244b941c33d35b767217d050d96eab4489b2b79389d11274bb4c520add54bfe568320a3864a1aa976e8b7384509baf5319053747ca44b7071375f2a51224aa1ef55182455b051f343048c949520acf6a96e930cf5281f495afbd53e3d45684f27ce26ebe50548a8e4e2548927c970dd5698c2755a27cad30874982f524aed25edd9c856cd4b78a8608a72b182911829f0c63b458c94dd9c93ead4bccc937f851927050a3828a37ca9412e5498e1ee106324e931114ee6649ce4ea254a34ee1ef507d9994a4985ad0c3ea86631123e897a0ac152a4cea1f425d8a31ccd5aff3bc7c09f44c250f7a88aba5f2314d90e1adc54709aa25d5acf82856dd20af3daa5da62bd47499ef915a25cf20d68fd2d2725d2a3b4c53649774bfc374977a89d25dfe2246b1f27fc7ccf12e6784bbfcf592cf4f21baf59089733c27dea7f87ac7d2e7c99e717498e861fe7c874ce4a9768a96ca2a3fc879fe5f0c554a7c860ed3e53a54c3caf5b2567f85495e87bd410d126ebfe87470f53e4f21cb151ba22b2756cae0a445153fd051f254d0dd27f4181b4f26e88a99d2aff4341bb1d9f8ed57811e4e70cfc93952ff0a96eabe560f254cac918fc14488f216c910797c9ba8a99c777f8f509523bfc5a9221ba62cfe0a11dff2b1223148aa54cf3757adc1fc6ea1aaf7a85792b8fc54dd1ca48848cdd2b54b3e0ad515e1063895ef51ea82c7e2a092bfe731f455f23e50967ba5269b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x2000880108000200000000000000000000, 0x22a228a62222000000000000000000000) :=
  checkBlock 10 9 20 0x2a5123c4c157b5422ad5788d582905455ba2e4264ca82abdda9103c512a56aa0a6ec3c265726787733c8b528678cf4154b6303593c52a3d26b9258d509347912679321443751ecf6aa948294ab720a4a94a414953c84caddcab93981dd4b111264494245437a451ed5029b3ced8a9e22a5156cab4132e59c93529622b9438cf2943d94a1cd9ed51b216ca18a8cf549e2ad14ab9078a25325291abf099449da234a56cadd3624c49b544e9aa8dafc1e289275325b94a224a54984ea4ca5478f6272ed14af15fd0c1452a1ed154ea0a3b56e4547b6a925116934154a6b00cea17292a894c8d52856e9b57c742fd5e6796226622e6e4fc8a92b3788a4a2236722d25a6854c450e2247d67c754a2bc17e93529624ac94c182852b6421e2a82ac414b1db188a94c8aaa50e2a49ba368f4db3d5a12256a3456a945b9827322282c542dd4a0bb1d4999ea96e89ad8c870f6af0f62bd1221c9b67ce414a93578d924d6e679cc2727d67852a7a82a7e935796e2bc87274ad58c5449a2a4499ef172c240da57a256e5f8d5548d53b58221c9b1aaaf4e89d2a4275265f96e29553150f68a94a254a53551267bc63a4e494a0b0914a2951267bc46a84ea6caf94c6d22274b124aa50d58fbc602304b12344cd155497205360b54a52bcb9448a19728f26d3a2a562870ed92963058783056e6b2949d15e398c643a4c15e854494ab1036c44a560b3dcaf5222245aa0d52563a80a3d2606f47a4448daa82c75016791d0f5475124ec3c48d3a24e36e55c91d294934057e12143daa40505485ca7ad8c9c86a9f48d2761e14dca8758824cb142bd43591e225421450a08992a4d2ae521e225ca14392a457ea50954996250b5425686354a535936232e51e4914791521c43ac5429d57b84455ea4551f043b0512f16a8e113a5b8abccc5793b476ac5417e6d284a56a813946ca56e52bd45494747cb733b5512f11114c890c45ba8a93ad98e882b044550938505a3c947ace41c3478a87d284891ade2d5488cf16247d9f093c46e94a48cdd3051543884a2a871bd9ed956811a529ae96a1b04569726f4cca58fa50a1c9e86e91a8959e52928d92965a508991acb1057962678a88960a04a51ba93998a537446932c1a1d5c2c477a18709248b3e92511a295634d414e13587712570ac4c150d1c2657233c4e50eb10999cae4264d544487449b2c13284965ac148c7dcb13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x2000080108800200000000000000000000, 0x22aa28a62222000000000000000000000) :=
  checkBlock 8 8 16 0x12d1515ec10a53761260a2a49d152be3649450c4cdd6aa4449e1224aa54563625489a95829f0996e81332748a125cb763613e9523582d90c90c93694a9170820b51529ba911272bd4a6e8f6859691760893c153914a6e9829f22ec98488e922812944ab844292a12ae152b262a234a514a24e2b1d0816a8dd4694a910914091a4245cc5d4a9f4ebd456cb91e895304475025299248c4daa86854532869ea1c47d60a94950609327d2be265292a1b48293313488993d46364b55266cbc4296622e48aa3f1149445d4ad514a31845a6caf49532678e90520b271397892593ae4f54f80f331929278a9e213b156aa6c92abcb964bb449dda1e351528952269f2642bcf6a560921109529832792a2223aa526caf21b1326e22491274c227672304a53744d94a9d93c2421293a6d1260835c5c9952bc5ab01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x2000080108000220000000000000000000, 0x22aa28a62a22000000000000000000000) :=
  checkBlock 9 8 16 0x52a46ed0a97a819de2b76a9ca890789caa5325da0ce144990e7052da95b219243ae4288ed3d4ceb744d04234da912121016a8953b6823d4ed35522b72a512404c906acc5e272a12ad0f164ae4f63f021caeb92dc9d7a8a51bae1092b85725ba2ef5808a50a5929196ec745494a2a5baf5768a513b21d05276829ad4aed2740a2a52ddda891325b8f544a443b4f538a023b49d5c8768ed569ea54b248d1f9ee3f0f06eb654a648ed3c46a90952c055a078944e14485b4e8962745b43a95728f07b6a94a78a02494dd1156aa1c43636849cb1f44c10f2d49e26494612a6130156b3c3950f708509925bb94ad0a167b55e20c986a249291e266471d24278a2f31768509cacf1ec1928994addea394f507d3da2a64a7439532d90a12750121298ab4c639932404793245693a3f3db3e6e1aa9d364890508d28c98e6e192a193b3c11180a24cf729aa99094a25ea6aade26af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x2000080108000200800000000000000000, 0x22aa28a62a22020000000000000000000) :=
  checkBlock 9 8 16 0x67a558256c74d54345c88ca4a6ea44ad528ad15a78a36b90a54895a64abe6214a951129198215b3b21ce552ae439952dd8ebb45c94a182a5678dd43e12394dd33c6ec3dc23048bb6467bc424aa5ab8d587c246eb850e1832112a21d4af115114b25aba1f090d584889295cae157c041835f8d99e374c18789322449ae4cf1ca1ca9f52a6267ac452b04e6224b14ccf133c98889275ba4c49d60c3d0e1264090e89254a5126c157bd484a2a0c192c9d3e24aa5172dd23a4751a244b96eb05b2354e55891d2670918273099c24e56a91d60a1c60a3a4355b27678af3744e95b2d14a2959e23aa533cdd82c9c233234e99e2e4b196b940c13568687aba4e21c6ec9d3e162e512752982d5578374e53550f570ad929aa6ec9d9f09808b1444d546c396226a9a467a54809ca67b04608a55c8dd4151b212b90878ea024fb0526678a521296c05625311d57858c952910e57ccd1b84858abdcb437a8d50a96a84fbd47a9ab0160a4c1018ea955ad911d14b0160b3de3371ea529221baa56c83b5ba8d1ba9f05b43a95121ba44bd478a3632a95260916ac159e2124059e8710267a444e4e57689cbb4871daf16c91b24f0167a955a1aa56c0467bd41c53e929ea4e44fb6412e1e4f9c4e576a02a558843ddadd3c50119e4384ebb53e910872460b0906d4759e475b223acf7884750239b649c9c5da19e82c9e02a510e348952753e3b49d529414986aa1c4aa0478a12a567bd58211b76a95051e2f509d449821dc6b528b11caa52d9053b5ba13ea51dadd6493c529394852658887bb5213d4f19d92d3c50f0d9969e29089d2a61e5b1e50e2c4c914a498a537476b053e6b93d04224dd4fa45731f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x2000080108000200000000000000000000, 0x22aa28a62a22020800000000000000000) :=
  checkBlock 10 10 18 0x42467912f51ea4f94ab723a8484fb3deac10ae215622948493d265b9054fae446d4a47421636e56c8c116ea521e6c82b8f6a5324b772ae5da182a50ed878a59cae5e21cb2519e1c54a4fb0460a12789cab72b24251ba1a2eb97acec20b095287312646a44a56084a8c1528bd72425052946a95a4694ac1679094044054a48ae4284ed4994a43c9146b049e21e80ae4f510f20b017a876c3d015c8fd6e3746ca12a51013eac411b0924423612a54ab040f18491cd952ab4255ea18dda4154a102651e5823d4ed6eae53f27122848937a85104396e1eed36493528911da87043c65da6ca94c956893b55053d4214a2829161452621e5b1950ea55889119250bd4b1152489ca52bb4489ea731ea528a58786ab74a526602648ed1268929523275b8b121e4899272bd48d9b272bb4f104496276ce5259d878a6431ac4a524c3b505374d93288948ade4e21eed0b63c9da82c950f5b11d2790e224d92b5e221ce50e59ca373b7683c90f6490e89295eb4316e50ca5204b107a9da6ec3d12b7089528895b9ce7609d49a94878a580ade4e6b5c9dc244a56089329572304933392149c90a4e655b8b91bad51828d0dab11ea3c4cab71f92532480a0a49a942454a41526c12791530453505384b92dd4a6e8a5415830105cce5ca8a85c91e4e8ba3ef514a112a52556e56840a548d126a560bc53e192e509f2dcc994bd42c4b7324957a9aa3560b1509f2de767a8b782a9452849a55aa204a52b4d57894d7a872a02952860ac10c9294d5788f14251582d1c529aa2942948e9f7a95a808529829f183012b60b2745d5e1aae523f094544255b270e59ca1256c4b5ca90d2e3e1264f0109cc252760bd59e394458e535512355ba52852b65095bc04529922a4b76e86eae5caf514a2e4ad10ea59c8892dcad6abc4ef13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x20000080108000220000000000000000000, 0x222a228a62222000000000000000000000) :=
  checkBlock 9 8 17 0x47c7e7ca1e21f415ca9421e57b74974a91f1c30f52adc06786bc4ef529aa1e2a521c325e2b77a8215927c8faf51ea84b552208d1b4a692e957a9aab7748e10cea50f94cabc789f2bf0a5355e211d4be7670c3c64abc50878a559252c7dea2849120c7a9bb0f77ade2a16e245ba72c3c72abc2bd32649ca6a87cafd4b0d0f5434a97892f354b72a62a48c7e028913b7c85697f016a91522a42be4ef2e50e3e4ef47d1a504bf52a742955a4c88aa948d1f23e51552ab44554ab78f8394f96e8894aa655e3e4405ba995f8a514a56be5ded9023c049752843e5e749ab05087c14da43c714b992325bb0143812327214e97ca341ab152e82d9931f809d249505455f2810d63e505488f974905214ef2354a971ca82a02414d9a08a5272869ab0121296a1e6ac1427592f98a887c15d287568d52b43190910b1556be40879ce5a7920d2a1434f56c14649d23e86b50895023c3cc935a86a64e8d51f472a74c6f506a9f50d80a655ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x20000080108000200200000000000000000, 0x222a228a62222020000000000000000000) :=
  checkBlock 9 10 16 0x634091ac113b52ac4122c12c51a5292129aa53d4c95bc7c2048d608e123438444c554a5758846bd44ab256f0f14a234a5569bc1f251588a507ab5522c1028bc54a60add122949d56a7c378609f4954987cac4a12b4c615a9f294455aa52ac493938f941482ac4d91626489549c06323644253e3cac4c1101529ea376529da2429602955babc404c95889dac63270856992b11ba0d2892c5ea1e301203152454ab78f8d910e11580c654a25ee570ac424e6b809b2b7378c10ad4393252a748909929512b720a215ea1c28c96e6ac04384a597be4f58a8b7324ad09d8abd5d2b1879dc489c24e8829ea7cb856201856f150e25bbe5627d08abd48539437a7562e14f8d916256a7c6e886a2505808850da06f9bc162ad5589b2b757a0c4c94a374f518c419aa6ec556e14a4c8c643c772b50ec14e86093a56be5b21aa4693b0f0ee3787743ab482a7221ca51be2ae5109829058a9ea03c94d0ead3d5f25292c4166610ead299053d4d5394d66303e90e41a74a58ac8d621237291c4aadc2151572ac526ef132264c14f8107277ca329f13b6491f4689499d3e3bd32914e8185228d6c8c111923929414c120a777293e7d13a46a1a729aa355320dea1374c11dc9f82a447ca0a244fa86abc779f28084893e7d8ab8526bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x220000080108000200000000000000000000, 0x222a228a62222020200000000000000000) :=
  checkBlock 9 10 17 0x1726b091609525bc7c2e5829f2bc27ce58f84f9ca7128416cfae18aafc0fa9f395aa568ad1cae14b840a7d0d085879dd4ab10bf7287747caf528e560841d1d1d172e56eb6443cfa608714644fc9d5e1c4879229394a8d0e24d52746c7d5acf162498b92dc918f8b72c61e04fabce18aa74378ad4f88aa75c25c95eb1365062dcd90b938562119384fab114227e4e64851cfa9f32632af8aa742c61a8aa322c4d982858c55c2a513e3188fa3315294b95889aa34a56c9352331536442abc9108aa0a713ec7d9ead1395b92614ab92bd3a678ad6cb74d62521c315529ba9309294add8f88f9c44f993198aa746e882a451ad95fbe4648a92dd3e4a55e1724694a2770f22ac927d6e6b8f894a7c5b97257a0b2f17294a0b1f1dc47e0a22b2770afd261339acec8d06ea4d5e6a91a4557f293853a43c4550a5291ac912e5291a70a2ae5115729dc87894c9d334f882be55e8358bd40ceb1162ad2962a1c329445ba2e4bf163150e12b4a558a5dca0339f4914753b150143393ec556222a7d67ab449887ca51f2b53a132af295b267b75f22c45ba3e2852658d342dcc64e8b912da1a5f1d49962495cb2905bc551222ae5588589ad2749b85eaef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x20000080108000200000020000000000000, 0x20222a228a62222020200000000000000000) :=
  checkBlock 10 9 20 0x47cb749c8e9caef26a9396e779441b21ab0d80c9e9e8f87aac51b170609c54a2556e234b76c88d2dc3e97252d3c879cb0d58c1402154b2d97c3e024556e21496adc971014561e6f13a9f58b8411b2d7287aa0d0114ac10e252a0a3e4e946ab441506d92be4e0e32712f3060a8d14196a1272b861ecf072a7ca5244e246884be470c04d93bd7210680a7cef234d914acf60885106429c421b0552a3472bbc1d2856788520cde4f8a52352ee15888522a950a596a2ab10a582b656e4b0b7748469c277c2542080d0dca82cb46cbc42867278c241be327096e2dddf159792d8b89aa7ccf1e28d3bcb78f87a871386026ccb4809b2f11f28295e3e44fc1632395de3bc9f70c56de53caf1aa828d99ca4482a7c4c5478282bc7caf33df2ad1f25bc064e1aaef2dc25ca527d630503cc056e4e8f53944ec5562e12327a93d494f5414e21278fc14f5469c2cf87d4c408c95084159e8d27c212389f2cf46a442029d33d924fabd5a2342b59e816084ea24911f478b24d95c83e973013656e15a4249d455aa3849772c048a84e9f55af913e235c25cc146483865a85274f94148acbe1e2149772bd562630f927cfa779ca3bc9f7086f3849f3bd4a09f4e922f914a22a6e94b2f80881294c97a89d295f2711297a9397cbbd5e0fa4f27caf1027ca0a711f28d6089d374829f2711ca395397aa0a7cbbce15c813e024f9f4255e2b90dd354c694abce15ba4c16f294348fa4cd9788a515e4a5831526a70b943a62a72ac4948ad749153061e445cacf16e72922d9828dd222e514a2bdca6e982930ad1f53e2459e192ad1f4cf5793987852a86ad444c103255acf374c1318c149abce3352860cfa0a0a94c3daa88c9c395aa5cb860214574a750523ac10b133cc109f6796327568b13049108177abca53853b1513a2763a8088d294af56b645295af17c8a5454b72864164e4748ab256f1f182828b924272ac5c30f10f5b93a222e558bbc3e4de5baa62c4c61bab9129a7a2e829c464add26af0934d414a4787c9d5e3944aa4c3ea9582cf7ad2c106afa389f354ad8491516ed53a61e042a95c32f72814a8d97b95b204262a9f52a1ab720ad978857a944e5ba47d3984838ce43e94b193862a9d10d41612294a28af1f63270a762ab10246331556b3c3891d15b1f33d1ad97c82953e3061eb71723c4c14246e98284c3d6f1f1c23854a0c69f2958246a74cf096a152f3551511596ba61e4559238470a5d1512e67a2b2572ac5eb3b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x20000080108000200000000000000000000, 0x20222a228a62222020200020000000000000) :=
  checkBlock 8 8 15 0x939530f0c95c95258887aa50f1f0af4c88abe53a6c88ac14e53d5621eb0f3943d5829d2b4d922a829eab18f83ebd41f582e52b59eef24c1f29d404c63e493a763e6c89d2247d0e527d02809c47cb8526bf1522a63e18256c3cf54e915424e51931f115275f27a8e13e50911597bd6b68fc3d621eac12b47c92f3547aba4454f9978f5749be1e3d4f94fac482b646e9158c9c21cae17ab3c5788cc548ac3cf54e82e4ae57c3c05f5743eb69f589b223270c54dd3650f11af56796d063e44662a06f529c4d5235ea9d0f946b657f3b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x80108000200000000000000000000, 0x2222a228a62222000000000000000000000) :=
  checkBlock 10 10 18 0x1c315025a7ce552a3d6212b1508d6e88ca7d4a8f0992361a9b6c854c2474b844f8da4355a8ec9c425272ea1a0c6ad2855e54a6d9e126678b15492f090ad2c48f13e6c9ad4a394a911ed92c5733b172172549b2a54793219ea52e55a22c2949327ce26b48c9c5c9152950d6c82e82b976124ba1aad67a6e3e1094697270d7448abc8f9191231f6091d8ac9c8a8b92448d395822bc4da34b912748a65bad95fc1458887cecaf76a6627c384ce93a2e64abd260c95795b0c6dd87bb5364444d95e99899abd3a2a4af49c54294af9988941ac66e1c48d1da2e5927293eb709514ab93053f270e22a4a51dab70f635a44b116ee59d8d5204b7939dc608a52c493548a911258a5e76112529829f16276926c993a3c2450f1112bb256e21e4890f64adcb97693a9b8f91709193c1494a4e8d3844cd1584849b765213e52c562e9d5fbd43599e182ed364529ea64ac46c8b976a7ccf9385c8f542c3c9290acf4d8192af8aa7410da3cbc22a7aa74969f7097257ac482b644655a2e4a5588cf9d84f992930fa609ba2455acf938a510618d92b104e98e3a214dd2951764a4d5e8f0af6c88aa042b49d3d932af67a6e6e24a829ba8d3d4414e26ea944ea12b918213ab94f841522529c4dd2e55b270f59aa3221ea52b4424a556ac6762b64e5b9dc295825c85cbb4b14b99e20aa50e2295825ca7c42572c90a5929ba27d72ad93a3c43c917a9b2495da3b42064ecf11a15c7b6794a715689d2b4ed5ca6e3e21b1524edd09182932376521c2a58aa4c27c4e6128d7a84dae484b74f58f919041a7c52b24aa14a9f38c9c52a6e2a9d057c9c9b4e84da65bad95fbe42c62a20d1d76831c7529395260f69b3963e47c2bd82ed2c4e1878ad0938e9065699eed049a45ea5282c4e14eabc17e9d2855e4dbd6720999272d2855e67a74b73b4a58e8b156c544e962474af76c3df21bb1f3644d841a74dd57c54274d98e962455ca106dd2944de2a6cc742963e6ca2ae528d343756e6c93a0fa5c92c2453aaf498ad172e55898c7295a475266c858bd5153764e0f55ba24d94d8dd1eab123a48a4d5f291ca15edd395264e8e558b842444dc75ba0a525b95626084786123d224b0a547c9c5292e9b56b3e12ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x2000080508000020000000000000000000, 0x22a228a62222200000000000000000000) :=
  checkBlock 10 10 17 0x7f1db21394569015a96e1b54a67ce45296a72a140798d9fc8f21deaa909e9caad2dc3590eb52fcf623eb7448ad2fc4cb24e55299ef120a678cf23d155783c512b5192a98f88aabc3267a8290eb5778f11da7f847abd925ac557e0cf3cabcb5484bf07ab3c7b5797e850cf57a1290aa44c4f647cbf448408f6af67bc6866303dad41ecea629ca8aadd1e7f83c8698292a750f6c557850974a49e49501760a7f3d83fc854ab51016294a2251e06b52c86a6b78f8dd0c93fa94cf105989125299ef116e57b94294af2dde22943caddcb5377857d2c152cf78a12791923c8cf579ca52a54678a5376124c48098aa514acf7884aa95312bddb21a19cc33e3a708e1958325fe579d4cf15ee177867c7439602ff23a70c7cef1fe679de23ab52b4ff385ca49de33d4248e9c23c42abfce19585a95275142ff33c57b85df213c8f11de67aa47898ab726ea1abc67878c7cef33d523c5275b94c3c9920ea9933d5e734a89cbbd21424426028d9db27057cc5da70a021edfe8da148e8e1778a576c557f231e24888723a7a9e282cdc1e4f71f3f895a1c4c657051e4a13251e08ebc63e6746ca123a19e56797f89899250b74a52627f9428ec5444992509ea7f88948e3af123e1ecdd386423252b1b7787890580cac438f20331e63e7b4560a7f24e7092184937405e21ed1582a3c425213c8671e34343bfc4550e82a3610e8292178d8e3a48433a1dfe0a96ec844850554c55c2ef5a88ebbc728ef13d33bfd093c8779ecdd9092a7507b454dd479df055b85abbd050ea3c96a0b58acac8abbe0a6d2561ea82c6e6e7791e1d5921e448c156a7b578132f1368c94293aa527e8da122964e42849636ff0e19c912ef8a91d0fa50e3a93cfd0978ad41fe24a5748c6cda0ae47a64404feb53dabd7e931ba48dfe143157787f9fd6a314435fe1e2a1315024cc555e48ca533d214b42d4e654c241c9222bdfef1a188b1e462a94142918f92b6791f12295bc51577aa48083c8fecf72952116ff3be2a23e7f9d421e3ec50f27f78ab421315374a53f877c54ff43ad4a62bc6ea3eef09d2d4a952bfc1ccaf2b64652b944056a4c55e5f848c7d53090b52a4a109350d1dde31470cc43264228673571428697f230a14767216a56a2caf98d2dff150b53699223e5096a4e509568a1579d64623aa9093359fe5fad512126af3bcbf043cc696ff8a917264931572f9264589950a1d4af133833bc5390f25a8e72724623a96bc512911e2918316ae93bc62aaf202324dd8a923246732629dd2de2ff22a52d2d4a53b2428abfc19289294d650d5c489ff1f78bbd6f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x2000080108080020000000000000000000, 0x22a228e62222200000000000000000000) :=
  checkBlock 10 9 17 0x358753ccf421ae57f8e57ad2c0f6753c8dd2942dc250f4a8c92948ebb6426108eab4e5202c53c81d4ce4ca24a51ed2af110f8f83aae4a513b3aad5de10144cfd310eaa5040cfdca87b768623e77c450d10d62a3af12626ebb46284056a753d8849d5124c83ac25274b4991013ab95bb3d3c8b19278790f7fbb4729e2296020f3311e2a576c7c374f2ef15e374a584835a95e215f3b24b3176d0e421db272433f08536656214f61d4c53b522364c54787b1e53f1f1daef829cc808ff9587526472bfdde4742b5b24747362a345a8693164231423ab940916610b97298af129878bbc405ca78cf4326026e91177c84e6750f137439bfd277287fa4ee56c98a993c88b2bc78b141ff091bae530a4e8a82dc75e219c789de8b448f16294d2b230f14f83d4dd4fa029588880a54b9769153c48ab9446ce5375da788b507b3763a93b94f19e9e449dca2be2a78a543be3a1cab9314b51e2779db213590d3b4f11da728c578cf43bdba629db213c861424369bae54552b4d3a857bd4c53945a9ca314e5789d43a8d28d8dd77915374ef35c84849ca7885ac251b0b63ab941eb4b4268623b4b46e3e677f8c510ab53c53e1bb230e536c6dde0ea6d2255e95948e5077a4e7fb94da6e98a791da788f112b6eb95fe0e54295c677795e954c9094c44fb744acef1214f8b512a9f2163e579ecdda6d8e0a9321296a72788f1415019390503a9328929539a5bc521a08f113978a132304abc59289488265098ad346ea124264f011578a92af512d9d862d5c799ba4e11ac52d41ce764750d3aa9672f14f85358a4abc4435e32312b7a92b82c5482864bd62b4711218a8690c738a825512f1456973708ac14f135a6e314b5398ad43482a02c52fc9d5e0a5a5c35010c94e6463d4569297a8ad6cce6971522a628c5454e6272f516a4a95a5293250c6714a5a9cc7aa4ceb1da5bc5fe2524cc55391472b6ba9ca2b091239cbc411d50bd62a4e4dd4549184852c75150509ad1f9cbd5e2890b5374e61bb093c6c6931155692b474ad6eb65df13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x2000080108004020000000000000000000, 0x22a228e622a2200000000000000000000) :=
  checkBlock 9 8 16 0x47b3ced3c505078a7cbe2128dc159f1f1ba67bbc0f69f2961212b3143ce57684a9b5313241fd2aa578878cf447e0272a1f4b0dd649324f8854ac6dfe13e579e496a1c46d721ecf21fe769ed0f3110f0799ec6dfedd33cc7430ed3c63a4050d7f8769e31d3fe3e7784f98c43636789d4629e29933e7a223273fca9424ef0a6f10f11e2ff2e67e72878a2b1d3fe1e93cf4879e221eed3fcf18f9df4b4391f1328da2ccf132af152262671ca78a2dda2952921c989ca93a65b26794d2b230fe649153c4829e327218ff19315142ddab8314b6a521a62b3c455caff3bc918e54c88698a9f2831f3fc22e3a629caa152992f1048d17157f9091fcd933ddf2511f7291f779ff112987f992f10ae96a758e89972c8c325ff150a12831f051284c929a7de24550d395fea502962aa177a0b2518a779ff1133852932e51bb093fc05ca1cb71d5283aa64c9282a52463e395fe57bc68713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x2000080108000020000000000000000000, 0x22a228e622a6200000000000000000000) :=
  checkBlock 10 10 17 0x3949d1234eb25052461ad4a25643e8624cf33d21dea9084694b3d21c90a4c43c8dde24f0943e0ab5036b85ca48d6a6792152843e863ccf442a1dea24c72a4f3d768af08d679da6e94a73093c254a6ea4e0ab9091093a3a6f157a915364b97681fd2715486963d501112528ed8aa4e4ebf0428ce64a962a6c82fdb224664afe2a4552a4853117f0d42bb4436264ac21e7344d0d2a1fe769759250b955e20b212469392a6e90a48e0212339a55dae55ca64070ce4eabf12a5fb24c527dea768b90b59ebbcaf0579e5ea192af76d0cc6464e5064abcc53c92a52bb48a9ca395c2ef9187f8957799c649fc769ea62a7c254797aa1a47c709ea9f82ad48292ab9125255da1e47b255ea0f53cbb5059b8e177abc375c2385de8684fd0491172e1828af16a912e457b249f7aafd261e4bf24252bb4578afa1a428298c3c86499e2a5c2797797f230309527b3c8a52143261227d6a7b1373fa5270a3a64c557e394a915f217688aad4af21216aa9395c2790a5324e5abc85de1521cb271ed4b1f454dd1b24553e8eafe0a93478139484eb253ca0a4a90525526ed24225505245ca09577b950d0dd49c150ab922a12add778790ef91a55da0939d63e9382aa4455ba14a54b75de868914760abf4cc6c3d4ed879ca9085a9e45c96a958f8298899cad4af0e517eff1caf55a95e6104fc6dea849da18a5aa7cc933cc6a911a11a0ff094b65270ad52a909ce863842fe3a57bb50901d54b1d548735c95e294dd395c2ef9185a8c927d531b16a4a9252509f8d8b52be424a8615fd349092a2d57f2909d7a96a7283cce4b5425159e8ed90862aa52a14a5a9fd7e750f5424e53ca422d4a94a83cad57ee14992b0f6e124ed93942e4b56e8dd396260d72d06b5c96a50b74e5152578dd5fc55c2ef0955791f2bc294a6bf93bb427c9e98c17e759c89f5aa4cf63b44aaa4b587887254a92fc5797e938a8c972bd46e97e3143cad4af3981cdea8c8b56ecfc9d1722e4c66e98b1b39686485151c217e7527c957a9bb1b3952615f2189bfd0a2842165a3d612b913984a2a11b49d4dde80ad4549725a83a83a9ed271b395ea374e53d5de07549bbcf543d099e9e4548cf48c91a120ba6e9fdc29377c844296a7685abbc8493af50b233a1e3c91548cb6ed54a1c0dd8dd0c8da4e0af3aa762a937aa46455210529269d3ac9c8b76afd1e08eb150d5495ed939425513285ca5c98a294c5455522266722caf1ba8ac6d7eff1b22e5ba4849572bbc09395a951f4545f895316468ac75524c44c52b37262ef11593afd5e5cbb53311 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x80508000020000000000000000000, 0x222a228a62222200000000000000000000) :=
  checkBlock 9 9 17 0x3c5230a94f9de890a97aa0a84b740875497edd7aa742d96e5f89c9d51d39472a13235a854bfd4a11b3954aff4253a152ff06d54bd47fb95090b57285091ab77a8e524612f144c7c14aad7299215256c74e51425694b55c4756a5695f1b4fd1c2655e4895a810912fd425482bcea50cac508fa489e31d5a841aa4bf23ab52dcda2bca92ddba9382a1a16aad047434868daa446d3e4f4e54cabc5b96a2fcb58d9ca89050aa4b723ab58d8a92d55e050b854abf72a4c2b47d8c8c9729c29d7fc541065fa44a3926a98a882aa49894b211325784caa49182833afdc3157f8851d2a9152a57a836ab52b1525b83e974b727d5b152563c91557bfc2352d5b94af578b142548aa844b494c24e59384a4ba6d2462aad09f2461251d09244852ba86a57110fe9f07f23a9f3a8ee938daa60a4449f28693074cbe73097ab3c8a9e21e2c52f81b61b2714a1fd2b2459ee520a868912658b1511548e3e232811e58af15687d434c50c9358c98689349d8b1528684a2a86b74908e54c90d5698acf578871433c509394ea1d5272321a8f90e829c31521290921a1894c261add051649128b9c2a55a8a52465289f2bd2f6e9230914af10b535a3e578c92d61a62c556f01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x80108080020000000000000000000, 0x222a228e62222200000000000000000000) :=
  checkBlock 10 9 18 0xa0bc61a7fa94475f243cc91930d475e2b51222d4489d3091f270c3cda2463a294474ea9d92d94d6de2f507ca527099c319f54206d7aa850d6e88b5284f9f41c27d7ab745090aa503c63e8795ef53e5923c4eab535864ad5d216a6ebfce925a3392546d093263e3251d74bd52b15027df28d8285793e77bc478d3442be5ea23af11f31b07d215f29f2461d51227c89474917cabd6a1f33912b7fad52116b096e83c4489d2f946c144886778848c6e9a424857cbd48491b7f8f1918f1236849297899d12244a4a7d093251d3c5f2b58f815e8327cf1288289d329384c97aa54097a36f5265dea1368993250add1e28291d7f91d46c8ea0a7099dde1e2752547d2153e0ea1ad934d0fa35a1a147a5be5d3294155eb58aa4c37612529475a92216add3e5261054b92f6ea547890aa51ba57a5e88ad4d623ab506b4b9f225cb552bd487891a523984b7686132dd122264c98a85cab4a512f56b25e35b091abd2f938a53761f4714a5aa2414f2fa5d5a1554a32415f0f4265275295055a9ac445294156a9386896897a5b454e52e504ff5292d91bc416a4b90cf52a2324ad459eaff97c547a92d475e290d8c4152e5054a7ca2b2721a969222b4b53d6730f8fc0447d2e4acb5294917a90d1054a55e8f88515ead27e82b57c88ead5fe1e450e5a9c94b013fcf913920a86d04e97c9feb509748889272f95abd61e43c8eba4226564bb842892f010ea46bd4a590887b84af46c465c24cc040fa61204918c8409849174933050ff43e5e475d20835095a6d2148e8349f4854f95ab5a68af28b394bc4be3f1b9bbe45a8935088e9c28312933926a14485513e8935896a44116e13e922b574bd62a1fe7aa4a4dc9ebd5020cf0f13ef546ca4458732b50f9d8eaa5115569422b69a23440ab51549652f903fd1a913c9f21f2af3fd0f97a4a25c6d455d30578b143a9327c8998e8808809d4a54dde31d0997c9e21ace274c541f28ac7e6e7f8ff3c446932f938c355a264ad0be57a1ef914a505f2ef023a754ecd70f1357c8998ea2b1b2291b13535a1ab94549938bfdba43c3a8939e5330106b9487d45532f90f2498ad444e92291b90bfd8a122f93a4234e686897a64e98a9257cb1428f0f8690d5c8ff2bc4948b0f50b742145e9ba960ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x80108004020000000000000000000, 0x222a228e622a2200000000000000000000) :=
  checkBlock 10 10 16 0x1a4829e275204dd10a4091b419425abe43a60a7c9ba3a50d418f9409053e68e1c5fe99099868853c5f28283ebe4f14250525b0d4b8829ac04f9f636f93c483370849d47d7890a72a1d42a503761f291bb157f825f093a903157ca7443cdd649f2374e552923294e53e4fa246f13942951d48de3413fc911355293216fa9d4452cd65f158f8f11fc43df29f04bde2754b9f227443916752662ac9045974871ac96a0a2e499789fcb60ea616484b213234ba961b0109d87a2a455117285a92e52c3c119369754a5a841aa49aba53f15828e51331525c534878c932a58084292e3a61e9383a4ff1fe36854fad41a4671fd0a4094a4cc549d7c881414868752064af92467f9d225d2f8290f2d4833fdf28d080d363216ca17ca95e2c502870d8ec8de26e8869ba71048ceb1d789ba72a1dfe0ff43cd48790621e877fb15f212528a74a4b0d788c5374454ef1d8083bd5e43c55f32311f919f277c444a9ca3e4e24548b1e4e543bfd320d6f9424ef3fc9b8b6750f9404fe4aa641ca8b7f9f20b67d315323c50108d33bfd720fa4292f8abe4459caff50a1d4ad924a3e8e54563e26a94c55427483c9cb27040c3dd25305d5482a50e52d4440abe2a25c5095f271d28a83a4b650a1d525d84cbc968e59387f2462a44552222a9294e5869151e4e512d2f8c68504b3f8bea94fc6e0a29422e9ac36d61354093252c3c94b958a5312d869cb1102dd462a8483c9d496a1287cd43ac9e1a54443c3d2762cbc62864cb486aa68226522435b225c40a45cb43808e946c2766a42840a758a24a4f8ea48862cd5d2858dce426aa16ea1a12f2f8793943636d9125939054b882a4a8d48c241fc6923e4964e53b5825e6a75174990862da0421d2e5790ac9978810b64f92e275427d8dc55f2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x80108000020000000000000000000, 0x222a228e622a6200000000000000000000) :=
  checkBlock 10 10 18 0x2a4e5528dd16a13f1f5495f15498a5435b21266d1c286ae44fa1a50abd9f050c55786ea0a8fa4c3a90d4fb14c95a867ae42bcdd3bd26b53652233cc509b90d9cabcc54994729a86b153e64ad62af90af27cef245268f87f2527ca4c28836ce4a9709f2a515e5497ec98a83e4ba9f089949c27ca4d8af504e5f2f5414e50da5c95e72b75261f29d105395266d8f89313e64aa4b51f26ea62414f54f992af8a9051728d17282a95b22d45a97e54a5672a4c7a91a29a5d235f272a7d8aff1ca7a9de29457b96020cf7ac852d11f33e1a6e8679b347829df1ba08679b30512149d9ef513a72c065609316a97a694b211ba728b549a3e374e56c89d3d53d1b32b3958b1b7fc4410aff3e58a0758288d9d5f2809fc2ca029310d80bc48683fe36753262a4be0285528374529ba62a1e678abfc968529d443b3e1e375b3010d93161e19c49cb62b0522a1931523a86c048eb654af111d4350521a82cb5b31108e993153148a9b2dd7f82eb146c98a49a94435b249b760b1b5483ec542862a6c90148e2267b944e5ca54850c149ca3a4f9ca214e54491b39526ff8a99e127a3a3692a23053e42a6363be2a72bfdb23948a9f41d6230d80b755e0dd435fe82b9491043682f13fd4a07896e4aff72878a9446dfee5245271f033a965f011f2cf5ca640da8ea4e2a24db20ea936790d4e8485c28914770c55ea23a752642662a4b84f9747567c158a0a14f9931503ea7d42cf07f24e2a27d9e4a48ab3dea95048a1e41bd59e10264c54409f264b3d269d0893d4679230513af9498454ba61204a92448504ac54a9829f27d4fb155e21c979ea8d1ea1397f95e1f53ef94c63608d7fc950578a4c3c4a490e4b90d3e4f531a751a21af16493e48c33a2492a0a28f0586be5271f0af3c53e0ef2be57053d50d07d2455e2bd1b0fe33a750d9cbe526126f53c5931504b878ea3848ac1427656ff04e99e72f949892a0b0f1e27aa143d51243df26746846a465f0439f4a92460a78c543d457c54428c21860a8a9eb1b3e834c6d1af94fb156ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x80108800000000000000000000000, 0x22a228a62222220000000000000000000) :=
  checkBlock 10 8 17 0xa527407b70a952264c541ed5e48b64849215c876ae43b62a4e93384a964e0b5a893a75247014382673976a2a7a9d41eb157694ac92670157a3c589213fe863b515365014c85a94aff14a629015aabcf6043a754a5c95eed4245295e648c984bd51f1116a475133fced1eb152024f87d31672f111d80a2276a120fb1d27d010fb3978dad4a23af107f2963a4f9230513978a12f55086c95eed3d45a852a45eb0923a76898ca45cc74eaf1a182e53978a2e82a9423af12654aff0b5358e21f49295c889bd8a3fabcf61094eae4a122e788f1b1a943e8f14249ca128bbd44f96b0513282c054a0753fa945a9da7aa743c8f54ea7d73271da78878ae6562849d8ea02871372e4954963a0faf13b4f53a82950536c9d1d3d4ed80abd1ec1010ef18e922c1508809b5622444890a60a648ab854a30412570a45ff090475293aabd8244864a654af1a1812280bfdc2a520a3bd018e9fe16a4d435c241477c74265dee1232ff3262a414a538612244a527a38a64b578abcf62c4a5076a74c13854a3ec9c3a8b1296028726e809920f14cb26a240452b264a2d4c14548abc4eaaf47b544651f70a3a1c2914755e8a8c1385091095285ca7c5298a92a45831f14b0d93852b54528954fb04910b52754a6e8b16a898d2d396092c5083e9928f2462a6a8c92e464a129696a4e8a9b25098aa3cd55284e54a750a5284ea82a445354a88a3a82a7d83270c9122d536864a141b48564a126a9fc95528912d46a82e4d6857096b5b16a489fcf6245390953c9d50560abdea1aa0f6d5266723d50a3d470a451d8a87a9c291099a1a2b1d1116ab267e0fa7b1fe6eaf779111c2f5057bbe2a284a5142c17ace43bd5e2be284b93abd4dd608af6a9331d2120c11ed295794af53a852b753211952c54b53d414a6d2364a779ead5375c29114a0f652bd43d4fae142852c2484ca47523af560a7dff1b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x880108000000000000000000000000, 0x22a228a62a22220000000000000000000) :=
  checkBlock 10 10 16 0x484fe4a9cc4552a870ed43ac484a469c9094dd530ed90d0d23b791551d430951b62ae1476ae3b5051cb1d3d4649ca16aa5394c939a728ac2666af202385ca394ed22a9894a9523a295c28f57a647a921708254a2475c2a90e19194ab147890892b8562e50ee5c962997f8ff03acfcd65892af5384113212c4b9255da990b1338629da7a99e6e2a50915248e6f3d1db218e8ed3d452ac5928f57c6c4e850ceeff5492148d5e1ea989c276abc21d620d6e54055e950f554872a3669589c246c70c855ec51ea90870c85bab9428b111d908b53a8a970962a51216c884a94955a890b8552730f53862a8485899c0cf21a1c74e5b7853656918a5375c321426c68710e7093148c92424e5485231cb159291514352a2a91c84eaaf4791521ce10c53b642474758aa36a52c442ae450dda08929686e54a9724847547abd33110777f8ed3854a47423c958eb8513285ba384a514a48bfe3610f1d08f414e64750ee13fc3a943138a81d4e6f52443691287295e221c6e91ee123a414da6e8872451247aa48ea264492146dbaa10a970a956a3252122470889b865715029a1dfe22a909a436a1ca570b95621ec3d9d48d94a3da2c52a548da423e92a1ec7935b1491a623254a29452b85ca295e220b332671d0b132b84b58aa3d5ed52421ea7fa26692e4af889da0ed33a0272abd623fc374e67fc848aa131301ccf6892849e4a8b9244eea90f21b43c8731a56a8935895262ed908358d58ad5e26af3a848a13210c984c4c6e9ea25a84b7626a91fe3fcf5424fa5cac42a475368f644cc5084d3562e528858cfce535592af948d504263276d3552732128ac4c4c6122e4c53d8d58aabe0a20ab906d8eabc629ba78c4c475b2455da2c40fa534a9b5ca1b31d12ae56ebfd32b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x80108000000800000000000000000, 0x22aa28a62a22220000000000000000000) :=
  checkBlock 10 9 19 0x295825bc84e108ea94d560c2436572ed0c15296e30572f122e788255834772bd47a9e2294b53a8f18e83c63b571525a8f11ab093654a6e8a9424f560d7e02871ca86890c94b93243c67a90c75da1e31d058c9662c93944a9634724b177a86b14b92a246ca943c63a84b0478923908a548cc12dcd58492370d5c96a42484729ab090e552a46e1ab892a3b59486674745e02af0fa5c8f52e478952a54a8295eac940562088a54ce60bd447572d920a3d582f107ac9446b052a5884fa3b2509f99aaec182c24e63c4f51833d0c9475ea788d980a547a99220602b108eb05154fa0305938f53843b54a5a9d44e8f53c56a266d536552294a90f53c56a3c552671ea7898a7560c7420ac1788a514ab96cc050e3d47aa0a3d53d9c9d4494954f5da3c5157a92582c747a9271da44bd562c91629e9e282895415b30157cdc20af1b1890a2b1d262b9384416c6f539858d8317105909e28a86ac15c3574383ccc4495eb150b19293a2c4b972a9421dda7aa4227a92a94b982b04354b92dd12354d94154a25478a2272a02873d4142f19e8952e69b0560d8e4e20aa53848abd48a9c238422e43bb4f54ec9d4ab111252ae413158a94b9769c204f4ce72a1e671549deb110e61b50e3856a58880b8472a1d4ad509d5490520a54a2a78876c8495414e62c65b284b543c745a9e27681416cc95012889906d2369ad9509ccb582c9d4a243053b420b3378c7476890c960b275c90520a7322a3c66672a1c769aa82c9deac1af84f5c2e51aa5758293c845884ab05caf508e9d4999e8609d5aaf114a98a2a152989ed156a86d3d44852a5c92599c75830557cac1ba80b85525891b354b112a82b054a0c1729e32b0615291b4e91b549e27b5c8ed1aae1404829c227ca530435ce5ea90b94609720ea8ba0ac17abc488ade20ac11625a9942a52a829eec70939876cc414ac17ab9447582f1162444ca609530943864aa410eb55093e549093d562152ed2d57289105446361ab512d5050e1153054fa02b132a56a50e55c9422951d052b9572ed3d4f1a0850a7af14850595b064f1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x80108000000000000000000000000, 0x22aa28a62a22220800000000000000000) :=
  checkBlock 9 9 16 0x6a99c5bc9c2d5aa60a1c7aa121731b3544f5428db064ea193c5c8ce395095b82bf058d82f5bb064e9f1aa072a149f1b5c81e5213aa7c3a94343a9582095609ba9f5bbfc728f5578b17f8a5284728ce242e17fac43154aaf6a8a1a8448a94908f1394751159aa66508719c8e68752bfc23e67398c54888d18a754154a1cd3316a533c5729f096ca51d13d47652f12524a472c75e299bfd47a18e508ec04eab508e11dfea3a54929fea3b14ceaf6081e41d63a95b0542ff16a7888b44a0a212b5455ba22c730e6b960a7c8a8b116a62a4e7a9ff2907ad2c5e239d5121e26aa4e7fca42394ba3a4e751474090b0560abd6f130a52c4dd14a6ead5aa88921494729e34316a548e5a1b54374a10a290ad65222cea4caddfe21272bd425552ff14a8d9e239562394910f69d5ca6409e3da349121c653a942132e51e4c9152890caa55887b1ca84a4f01091448f652bc439509a18ce6ea363dbfd6ad50fa5c8899b522142f5374913f848952752c4489ba25552589cb2918a729ba997fade3e77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x840528000000000000000000000000, 0x22a2a8a40200000000000000000000000) :=
  checkBlock 8 8 16 0x16eed047d424ca5d27050a3096d6512a155c2c2ae0e2529a9da91aae022ad0712d254a1132f15589ea256b0b8ea445a8ab76850a4e0a24c0da938287d80aae4e8584c96a930b72adda5abf41f49d10ea15588948d6b0b8ea6c24ebf498bf4be2a16e95088a333b4988955afdda126b511949841e3290cb50f39aac1849d1594849596a1e7325a50c55565ac761610eb516749afc4490f48cfa43aae02a514252882c54a9850c44264a151c55121b4891129522a82a848a8a18ca46a5498614643d89b91ce487a33154ec2c3e912264912254a28c3e9e50f2ab194ec05565bb845f90e20e9d12791c047ebb5561aced5b82649555a1e730754c84a947432755641ca55a907295210f13aa2b0550c741427f1429d55b8616af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x1800528000000000000000000000000, 0x22a2e8a40200000000000000000000000) :=
  checkBlock 8 8 16 0x16e58d56519ff1d0f9559fe1572716e559fb1d3fd131512e91a0e7c8f91234d9f3050a9284b591bfe3e26cff1321b5525a9fa488a97fc762a930bf3392312a5f9468916a5f95693958bf28d223e5070ea73091a64953aa5a105919d4fb3128d5e0eaab142b52b40ea44d8cce16e55a5433a1c49afe7e146285295fa265a910b52de664cd3f918ab3f8a326651afd120da44ad444aac5aafd269b105254e64164605d559cc39d0cfe51abe3a0eab717e2dcb52fd129b1fc1ee3a8a8feaf132485152424cc7552937f8b725a3caacaf046ca65696844a541cd26a38eaa5eb0b23a559fe414bf1fd5e26c990ab42e3a579fe7f568ab2331d0894dbfc91abd6b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x40800528000000000000000000000000, 0x22b2e8a40200000000000000000000000) :=
  checkBlock 8 8 14 0x44d1d154042ae6e465059dc7c5a8bf4496217e9d2c6332b03da2a439d428e2282cae3e0838cadcab275da17e9322a80aae4e47c5b8bf499472b46c5b9464e88fa549d558bf5a953238ea6c11283aad62f51624e97e20d0e2a4a110643a0e4647976a544e4a93a9461e48aaa5069d55820e954196a20d42b15babc4982a4a191a4d6e5789d24d6a20cbf242828935fa8448e724163ab58a84653aaf7685781bd7e9528517231311ac98afd054a83e95c95a1d3a2dd42830b541883cac7d829312251543a4d62ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x800528000000000000000000000000, 0x26b2e8a40200000000000000000000000) :=
  checkBlock 10 9 18 0x52aac0f6838c85f9425aa4e56057cc632ed91bfc4ba464ac255531d2b56305070a0d1daaa56247334e893c8c2750656ccd630712d48e3a7f84dcc454c760a16f190a54895a8eaac3fca528e568eafdda07d5895f0525648aac0fab195a3a24d22bf70c2c0ff4ed557e49c85bfe3225cb5133078285fa65050faab3b4265260fa994e96b1d14a126bf4e93911d97a73552c905264faff91c04242ed13abf7a87a9f2931522ddea91a327cca43d5565b84b95e52cb52a58bb60e3842444ba4ea526d235f91d5aa4c5aadc4840fb1d499c32348852d547095e52c643c91d384af27923234e891963274756aab8080ea44a763a12f7ccb48ec8d22ab13a9084da4d22bf1013c94223b23908f94056a610ab2789d2d5233e4a3579ea4849d709313e4449f3371f28e9c3230a30bf235593b26d26bf48ce4989ea708ed48a028514a57825a934452355c75c228deaa9858f9122ed2c501152569420af4ea42ed2a5071923e7c857c7dd21267913a49ac602b5116419265284ea7242922932be1620c6b0e158936214e152a4e02bf7fc6c82907405563b56e0af95c149c8899691914abf768af82c2e621473a95b050bf415260992c4fb234151955c064e54c21d462c5425a8ed5f82a622ab099275da48afe5a13f5fbb6470b16a15e8dd0d5604ea8cb15597e9991c042c4ad286169996a156992d43f92d49aa536106b748d5f058e8a9c7411657ac64626699284a98e84c5532d2847494257ac65705048a4cb72be4628672f9132548b1508934b44c94282c74518a32be462a52b96a45560a19654a5894225a6d1f6632b0fa9e92b96a444e54258c757f0b11e8292e25e29647675f93d1f444889265626d13291092449329d55c05c20b19c95a830af43a3620c2bd0e58d0e9646e32b512fa08808a1489018ca4e3685afd050a12d44c8b1285c2bf9ca0a414b509cc6d2657afe03237fc5423ae15885fa945488f11d3797e4ea2d62e113a264a527562af3d901131589f2830e18f93a8a9113e603431eaa3a8c47480b85124053a20c22b058e93ae158c8d563d4579c256c045287d2a4549431d708a11074a88ac75428357ac56e294f50e62956a224755b8e158a3cbf095448184ef3b0913592a909ce860898ea94224ee4e8f6e191aac1571107355c754a2adea11d37ac48da569f8e6ab70a8c5a86320a8e9c32312a733a94617e5298c2ae2270c8c4094a55a8d3a264a54cc888ab4163a1dc4c91e7b70c8c454c6a358abe170f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x850128000000000000000000000000, 0x22a2a8e40200000000000000000000000) :=
  checkBlock 9 8 17 0x246a120e48e0211141cf72311191a1dda4cd2b10776cec76a2a166032349a941011da449ed4abf2864613a8741616af10b48c1ce1691a4c85a46a308593d2624d46798289321c12683932ed8284d9ec8fa1c51a4e03234b87b01ae5ea526e0287098cad23a392376a0e7a92380a4d7eb913a2761287846d079ba5a87a4689052c16563d63691a4c83a128ca1e91a762a20a509cc2454a508c20fb09090c44f552cb44c92a47511495470f39895142a314a88a532d2422bd470f10e5192b238aa2444936224fa2864f1f48d12b8aa0f0521d4221c9b0899d9e4a322a4fe0e449cd2a244a32329493d2351990850d35191431120a99969cd4a93232878a324e1224d4343d2330943464930fa50c8e7250c2bd470f24d1908e508fb238aa76162247f10b3f946499f44882c9b47d245261849144a94aa8a387a5e4bc5195f43079248794c9f6469d8091107d4ccac2362323088a947d2449d91a370111512727a988ea54a0a8e361fc4a97e3e9cc358fe5fa0c82a4e762968297e275272791c1c07344a8e864e51a24273414176a29cc54fa48448646a34e86124273133155286123a909127320e91ce44c8fb154ac2ddaab1055284cc14ea1054ba64264918aa02ab0974560aa14984bcb51915e5295707099296561e4992e4a599c15dab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x810128000000000000000000000000, 0x22a2e8e40200000000000000000000000) :=
  checkBlock 9 8 16 0xaa9d251ac6322e52324d2e42c21c93859237fac4a950850e462247d51c2c439122c44e4fa9942497a247b010c6174e9256464386b5188749a448da5e4ae0e91a1e48c65809fe835589196f011121f46d58926a12122bd0708785a4c1ad129d4892d0a3246169d8791b1235493a35cbc4993a8706b224879791b7ca8e02ab07d8582aca385d1c46df285a4d22157070ab2194612236a1d270b959230ab968fb0b8784b4bb230da24e5a592666b80afd4b1516209354c2c20d0a2567954ac6421d283ac41266743e1611a57aa51d58c842171d25cf7090399067f4c9565b90b22c42e3a2de57094988323e50a12535d32b43c42506879f44ce12919722c26d2a50974c7563154a857c550917e25b0b15309142849171595a4c1165799d150e30995a1eb111f12e49ccc49963238ac054b05095c1e5211a8ec156211d85852a44216a352c065aab2165881ae5aa580afe3612d54889217414a836c044b512915289ca452d4eaac14b1b55911202a597858a73437f84d90e499d51d266499469185afe2a2250108d41ac4a322a58adc548bf4d9622fd5e558bf1626f0a9449622bd3aab51c2e1ef51629688cce423b234eae51a052cb60283add2e2024e6169127232a567fa2242d22296029d5588c81c49952a7292a45565fc2c09155a96325f89ace52b91bfc918952c451820d174758a1657059088dadc5896eff048d5e4ca544a8959f44595e9574932b141c1497132528b12563a4e8e90ff30a54991fe9d4182467ba5a42ff0619087d51c2ce948aac2bca32acb14a94a10eb9264830b94a9624cce4828a385cac2e49985c74da2649490b41656a528cb142afe2aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0xc00128002000000000000000000000, 0x22a2b8e40200000000000000000000000) :=
  checkBlock 10 8 18 0x3f60e2c4bf4164e1625fc561609b122af3d696792c47eba63615aff1fe9d2643b9013e82fce92c4ff151ed3aaf03ba764213b1d3957ea50a9c6d27809fe2832185a4686631fa3960a1368ebf63e2328d3e5fe3d426ca512772a360b3b119468fd8ebfe5615a4a8ad4044ca454b210fa1f52d4663ae58584dbf472c147ec7c20a4ad647d2fdcb0702232772c147298220b1f569d2fd4d88ac1d05529eb2b22a0fa954750572c2ea640415a957ea032722a7ea031f22aff11d4b5ca15a489caa5474244256dee552a623663b2d90a2b0ba19cc2bdfa80888bf5059d85fa97152620f7210f67ca62fd8ccedfe83841dfe3d51541caf6f07f9363ecc44e8e660ba5fa3d62b471274c536305ea4c5077f9fe561ea1b4892027fa755e4748d489ac3c8f541e76465fe7f8da0c3fc829ea753952a20e85a743c9622c4792757e82bfcfa1b4e50fd3cac44063a7fa1642e2a4ba750e22a72a366d0e620c46e62e536a545f842d7e43964e98aa75361b4f90da9d4888286d4863b150878e8e64bb650108096642475015fa749090e91046cac998289397e4aced1b8392d16f39c844865a8cc7616e552a4c4063e1231d12682a02a51b2f59582fa9f073f449e0e7c8f924f01528f97a86b47d5f538d82652224642245b20e69ccb51972857a44e511248cb4bf8ac74287154882875f9c8af8aa4636f585a8c5892e2c54622b0b232449b274bf53a46d07043c2d2a41d0b4f50151843c2e4274c752212a908918dc2c445cb0508d3692e60846b953afd0fd369213f4f99c92e254e98dc743e9118288a9f5fb274d85fc74d93051b1326cb9425443c761649e0283a444064223b0b395075fa748290524d0e4aa5c449ca42d071b2974563a41e4ea352858a0d1d29444962fd1624a89552b6482b041d32120afd04f49c6d36217213f4fa790935f8f63b9215290b049d7e4346a164197c749dd3623e85a4e5321658a4d0e9d06f20c93272e98d841a562a4c47d23ae990a45fe132489f45897e8917ea591b2b84e8f29931885b954677089256621d4225fae53e88ec563e39472a247d51a1c17e75115319f5320c644afd3a4aa6c2744e912b17f83ec14fda3a0d5f23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0xc00128000000000000000000000000, 0x22a2b8e40202000000000000000000000) :=
  checkBlock 9 8 15 0xad09524c877f84ac8c4393aff57ac4255365895a1ac4ec6b4ac1d5e0617ea42133538aa55feb70f952843946a55692f254d93f57248485a0e7fb644750e5cbf56214643b64fd1fe7e9f31f1237e9fe27456b654ab114a36452c844d90efd7fadc1cdb2b98ca342032352880a1c4390152c8d5a0a551a76870d9394296027cc6e5e072c053a454d952cbe32930875284054a872027e90152a8d27235c88da0283a6440666a50998e9074054a203333f4935cc656e9716e17c8d58858c8c9756826e568094ab70ff3d52615f23418f580ac423258a2caf52ab50a2524ca94a360848d626096e8342c4c94a5196214ac15ca4f2b1727f95e2e582ad8a82e53656adc41836c8d2710a438fb2b498919d2955795a28c8cab572b17e8ad039a2c939d8850612ca2c1ce66b749c21d2394b051a48c2664651b04932dd2ea511595a46858b728cf24ec4ed4a9328c10e5752893a95267ec8d2eb92bdcb05046cc46c9ca80a8c88a2a3d5158e885a563fe4642eab153a91d80898c641464707455ca9d5c81d5361d53ab93648590b216ff8a83a8874ec5442d233ab663a80abd3207d42c151112651c2c859ff1d12342ecf010e61f5361f32342d5e42c28e173149e562e451a645187521e221d5329d8ec544ed2621c98893c45219da4e5617293cbd1191848d27274ae02256918b0c740df3f39c441c65b199da4e0ee55284150680a142bcff445019194a9d0ff438ff4e89320a85ae65642cf92644c90e9d8e8af246ff41c544ad061070505333906879184543199d0128e8391a1d3a22c9d1152ca02b91059188741d0595bfd26fd0ff4e88b2e6560fa45a4caf139859fe7ea0e21e4e9d8e83f646873d44653a4a91d45532ff41b6562bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x800128080000000000000000000000, 0x22a6b8e40200000000000000000000000) :=
  checkBlock 10 8 17 0x23ab502acea95ad4e607b4d9729521e46fd1062ad4a10f7ad0d235ac5450d4a3c8729fb2b23b2343c0414aa10f54054ab53183a88722aa15aabc4a8955abd50613f8fbf42a5faaf2e4a591ac4589ca09b3495e5c9e40eafd4263e872c55a08791a5c21e12ab52b6426c54ae52a7a9093d49972825e46fd1fa9b1159bc248d8839a562f55aa4c1ce1e20f414bc529155ac76669182125ca5dcb1f0e59884da54b59b91d4ba0f3313720c5ca12a93da0e3d4e54244cae52e26c7b474b94be2b2b042c7d1d4d894a3425d32e55cc8d2641c1f4af2b090a127d454b995a4c5a93141ca590852a2c368b58e85343e8eaf2e62a2941b662a90af9bc5613331fa8a81ed53214554a07d56a151515afd5c8419f45ac3c5ac5450bf55f2358c144256a3c5237e9238a842439aa54aab20cf115678ab43c9528487d44ad6022420a580ad62a014e3e875aa54a17ec8c2bd2a16a8a9a4829f4ae35a0d6248c55c548f9430fa8f88350c8e2aad08d418ad2363278858ab47495258a3646fd11d78bd5b210191bc50945482889559e223b6322e468a88d6c88727643c8c1b51f95c1562fd0a9789568dbd42ac225fb238f8489093ec1c78a2602034bc63aab46cb141482c8e2ab549bfc20b1523ab552810e738e91d2ad0f8aa943c9093f50e7484192297a1ce98a843cbe02b54488d3d4424874163a10e8310e91414e98a90580ad52620b0923a41943150a12b646fd26e919fe20d2343882a0c7f8fd4563a8726651d3341abd4211b0f4754ab55882c542fd21e50dea11543962a109797cb458c3c4550e58c8e3aa507891b1f2850e5891f21f3346e123c421dfa788b18ac8dfead6cbe414c2950e25489365373708f578f629895415370f9982be1e2350f58c14d914a6c82bdca754a878a243c6b2d9438d9589152428aac60b1d01219ca256af18e8509b258ab62aff9182b556a5112b502b4f71d3abc41e24d56b642acb54654ae508aad50f06b2b63a8abc4ea22aab156f50a5558f22450eb544cf44743c61e23556b54488788707b43235571d10ead10f5290f2863a84b95b32111e156a50e54948f52c3c1cb1d4266e87ccceb05398ff3d478a127a84fde31d1e296a36f51f243962828536ab158ec256b37078ad4728754156b1d4d90123af17fc8c7a91d09b21de2474f141612751ea84c0443a456a10e6d16b0941cf572aad270b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x800128010000000000000000000000, 0x22a6b8e40280000000000000000000000) :=
  checkBlock 10 10 16 0x95c24518bf9991d20d339da1c8a845c050920e5e4841bcbf52c548aa1c45c9c53e2a45421e2a8384cbe562131d20e839da4c24e6283806d4acf5064989321e2b090a141abe56ab1fa3a62a2a44656a54c851552856a2c21d5a790fa56c544288f3c887a1433a54ad45bf57223b15242ab10ea510eb501a50643aacb94abf55f2320a5f8414df152e4af919334ec0fa80a94ad14a828a55ac762a0ad2d5424e51551c74af7ec8d0e20c4744a62abf40636f548c2471d5a9ea872e4849b2222b52fd058a85a97f1580a95260b591c544183ea855b092bc6ca122d62af555be4829b222a87c16624145a90f8293b31579055c8ad16a21c759595b150a324b3d52a1e56c16124142fd4b09364414a5849842d6133921215e7b28c4260a9352aa409d5f9395a9428714655abe6e15ea12fdb221c4cabe0b158e85497f1b16a80c245a93312a49c757f1527657a662a454aad1551c3deb0b04c93a5304cc7505404ae42c3f49d202a55f91f5a94d0e3dabc3c91b1ec9d218854546c96a485158290c1f482a94955a94cae10eb511a508a13e50efd8fa2c15e56a54b50f63a4fd43a74a6ab9187d0b5349bc274bea383e95295274d6142692747a96a4e9f4feab1074c53a1fa95264d226491a750e1164e90c214a94a93241d150eb234e95c4e9acfabf06d04ba3ad4ab509314551b48c18515a3a1c308daab4a8fd22abf284b548c455075f9158ca46ab4eabd060da952347e92b9d8339bc83438e91fa8a9f43ca1d56b508b0fd3e94a43a763a0fd454ae379f4874190910a5ac6e0216a52c6c41a02791152ca2e82bf10646cab4ed2a2ad6a1fa7c9b5154397212584c751552c648e82ad3a21d6b013662a3653b06d0de7d41aac41a5623eb58ea1dfb230fd4551d406462528f8fa8d47447e4683bf50995c1526ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x800128002000000000000000000000, 0x22a6b8e40290000000000000000000000) :=
  checkBlock 10 10 19 0x127136b52b45087d2a4bf4da0c72898c964603e9cd4b1d48e2a14a4d854a952a738488495a729153d455d3709a99ccfe51c2c8f8f13d6165183ec9e47011ca4ad0b23a405e210e2a12a91c550b729b5360731372f3685acace54be171516a978492942dea23a80cb436a5a1f4ea1368acac21e6e21e3f0b8ec240fa50c565680897c05159192125a8ac74518e70985b954a930475e2898f8a53d5b21215a90952c74f5859152367a9fa0a535a44998ad043f4eabf13242d1af1057c7421c95579831512a4451d2b5b2fda08d92957e10e6ca3f1d0870ea958ec2c2563a4cc55e273a18274a09e31d13b11266871507aa3a7f8d89da1c04035c4682952751d11d46e7e98a35fa455ead9418fd2368587523af56ccc409d42499aac9d7e5a82d67f1d265097885fa76163f427491364ea4ca82bf46637151ea80a2a11d5fc55018d90185c1c46cd97e8fd3a56a23a953d44a9d2b578a24475b250e2a25f018d846e42f525280880923558dc54085d0d3a5924e918ec257e17f1d07184a444961645637018c847e570982a95260d94565e6f2428aa1c4888d274ee20b4b22b1b4d98c23a898a88a92145512a52b48ea7505808e909e2fa6c7b6c90c789faa591522a7ed2d3652c82bf44abc50f1f08e9371b808b578c2c1fa4f5a821c541bde243ad46cbf67e414b542c8d3c84762b013a41d2758ebf53a0d9455214954a4756b013a46cbf6369391bfc8d8758a8146d950bf4f54690b4051d1eb0f0f580b0407325e3f1d49a170906d499238792d43d23087918bf28e36938e90f3fc5f9471b1fe60c8e0315048d0e1e7f88aa4c9125e5e0f596c044b62292c750e07791a371d23546d9528e94143a8e948a6c7e9220f1424ea878ea1e8912f2972343a0a74c541e28acbd2282a1f0b0305ff2343a0a87835cbe37015a87f839a1e130b021e167320e120a14248d43d0c837f9fc3fdfa42d23246a108894b093fce691c7d0e51b655af9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x800128000000000000000000000000, 0x22a6b8e40292000000000000000000000) :=
  checkBlock 8 11 13 0x16a8705f96a439331d91c5421e2a07523e2d666878ac76470110f16b09454ea11ab544c2c25e2a84825b014ba1623685ca612912028e9364764685c557e2172f25c4763f0908e9763642cea2468b4250e10f2342d7e42e0b155aa4c04452f91c750943ab52e87856a2a8750b648c91d08923a22d5ad99192715509150674252745552938289d2bd0501d65e82c06469b0ea808de11f226031591a1c8ca4623a80c8e2a216406471549d0e23b01454f5909094560a935a839c241ce8691a031508ac050591a6c286f51ea874e818c7b3b90f2380abc0f997bd52342e2a1437ac553a11daea444e91522b2948bd40992cd543a9ae2b018d84162a94c7424f298ea2a911278ea2b0184a4d7eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x200084011a000000000000000000000000, 0x22a2a8a60200000000000000000000000) :=
  checkBlock 8 11 14 0x1eadd16225e89112af24c9b1364496329529c21ba37613293851f110449dd564fc82b754e2964284ecfe44cb5e27712a93528dd928a1a241de26af1baa71136e895448854ea9622990934c8b15789ec85050829b5324da4cb191841526996eadc8292a57891255565b87888e8b3431f67eab448264ea4993aaf0ee4daae462551325f1925a4a92d89c44226520ab35cb47d89bc450d2f5583992a99498af3c44a9cd4e11e854ec854ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x200084410a000000000000000000000000, 0x22a2a8a70200000000000000000000000) :=
  checkBlock 8 8 15 0x1190ee3c526a520a78a2aa72ac7a9298a90a788a73c51a829134c884a964f214289323d59e1dd12f152a8c5191d4c957250a32151a1748f25287a8d2a10a8a9051d4c88927450e5a8aa65564a4909294ab3c1cc8b4a8954493a990ee26696224e6a30d651a5a8781ad126944e428552c4411e55a0a77a48f144e5a4b63e44d2d48439c2484c56220c3112153a1654323c39a127fc7cac8955291584c454e4a43490aa545482a128acbc8491b2508fb3a764a65a2944d91e6990a2a2751584c459ead08fa2c8f4c87307a3492a8b26d4a24651ae44b5153c4b63c48a9e31d3fe469949adc255165584d91ead09b889eaab3f888a3e205eaa30a30a33ea665a7a84c9a48d3d622ab4491f13282a1410533113d54ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x200084010a000000000000000000000000, 0x22a2aca70200000000000000000000000) :=
  checkBlock 10 9 17 0x2c622890ad2c48592823d6299386232313b3d69642b048a83ec55725890952885568529462e52a772149dcbd6e10a6b23d8214e5ba54ad6a86ac8c47daacf10a8fb04f30503a962b78ea520d5529625692642d24a58692254a5696f2d908a3112a52b49d2c458a1c27f2bacca42546d214895893a993862212d519326a925252308e6d556b3cb715a5bb042269dd2daa5b8691dc93276859792d30622a58c8588a744c4436b54928b73862323058adc84ca62216f3b4a5aaa511fa590ac1878a5132678a533e9647c8f42cbc47897cee3ec114e56b560a8d25a1b5262244747d8ab555e0da935b897c1444849a8c4494f2d9796e995c84269a11e5282a4c1726b23ceab70c61471d28713948772159ed511e4484b53b44e5269225aa5ba354a0b6828de4cc5437a9452a9d5a089358995c8a32b4fa28cb708f67a94d32d16e5294e851461467d29d324b47d2b4caaf067a8d4af560bc491896a421b48b1cd9f43454ee12a0ea3ba2c7f08e7344d0d5e034a265a7f046974816794a539153c6861fcfa779786d29c39a5458a421dd01979641626d578fe3982bc8e08e57679ccb14a94e12a5d2343d0da593bd0e22184731153494e113a19a4454d27d67cb4298b22c45997867d5c30cbcfa2342954e1e59e58a6495a19dc1fc73455328482059e8ad5d2f2c9231324a9b4468a74aa941dc794ab3e871156897c44f508946889244a6979ac3b51314eae0a0bc5153fcb4f5979f4469224c8911227f1bc791ad122355a4454f4360822479244d72d12b111f42c8af454fa16430676226566b1353b6764555e7d1fd5c295230fe1c295234eecfaa878a2a773ecbc8788930467895449a65a11245a941e47252a644765a953b852a2c5694a60a341e53a4694a891c2918895289688e731ac8b67a56222449927452a555f436a8b133c398b133d5a3b9ea579640e6cf22c8e5681da811a52a529cd120471c81323d23cb62a95116a52c4ef4301e8e70f3c51211a3ba24911aa25a8988896a1f437ac7448912af4a9ac13260a24cf9689927444b04d55786791339112c17a9f546ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x200180010a000000000000000000000000, 0x22a2e8a60200000000000000000000000) :=
  checkBlock 10 8 18 0x2430714624c45a852d8392d15285285832b4750f044a8437c4cea5191328d322452b4b42863b2129a5b98214d3795707306568ec4c19e449572d48a1e8ea8e2a1f54d4b448a02a314d284852bceab70af12d3495e8f0cf3388f3aa865680b046794e265420ce4595f4d15e7d3a850cad55488a6c860207d49a032d64c1e0aa50a12bcea2265d28d4a15f21424a1943130a17c8a184a3a57a1c9782ed0e26439fca3032a0546a78a87d1168f172852bc41d1e558a51f65e4a582a109da26775288f609fc23d5e3b90aa782ab419e44a3542156549724254b2b14b01978a52ac1c4859691b051599c896a9602a329b1525a156a52e4a1958a72ad93138392941454b2426cda839521473741d26284c92a5128d1053a8226532d80a1ea55b895a0287a9582f51423d54a2852225a914c853a14a10a55088f4b4853f94f2f568a51ea528a526443946a1a1c745293250c3c295294288750ab56e22a99242a513251a844c94e558226c72d5554a910a590a5253946ad8392322a7acad0f2b582dd04a546f55288e91a292796e8dd4d90ea10913b9234daa407d97a2ca92e90e50ab4234ad2648b3b9ea21c8d26446b0542ab09eb25220faf90f25f4c84c90e7d475425688f60abcea0d67726c649013d6969ba3c4daa40ba529932f4d8a514a99234eeab1324883ca64a53e83ea951eaf04d91d479746e9e4ee25289be4a557ab4fe11d4d90ea1202244c989a941d5361dca13d50ea9087ced2d192f59e852ca51597850c74609167529491091969eac989aac102f52c852a572d08d1f66244e3aa116e6086552bd4ce21cab48a8d1215e910ea6e889a2494b763a4748d48a849926209b155087348c9b368912531d44aa412d89b250194808e771f4caa34ca952623a46a9496942dd02b65a8d24e862ae624754225664cb4af136c127c4c6e846aa4a125287a94ce20e671427ca442354a7cb265a4f55e25e87a3d826b08f918ad838ad15b3f4b4da244a12b5f2405830506d22552508a14695a11240881224da4699c7c84699d42910eead9695e20432a2582a35389599cf540496905042cb4d6910674690aa350850cad0160a9c48817516590d64587d37a4542ab122808214cf2b2450190840652f521546a510e0d6a726d0a214895088d4f49d88950cb515488a19ac44a853b8eaa59ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x300080010a000000000000000000000000, 0x22b2e8a60200000000000000000000000) :=
  checkBlock 9 9 16 0x951baa11ba87992f520aaf20ab125e12647af8a1879210c99e87f948eb050e250a54e64ae2aa5058cae6e8e843bd61e0da095949b51af527592575152e4878958ea95bb1112b5085095239b3e4a13953912a97a88a92c914a819e72a11570f09bcbd1933a3a48957154e895cbc3988954a342a60248aad4a0eea508d5393ae114a7090f88984528b929495889cc9284ad432f70a0a8e89d4746788c55baa30da0a997a9a6d143154a8a1049a84dac9064a0a93224da8d7a8f51053d4a958a343b8af2447347936a152835a1e9528c254c9499610f34d494eaa10e64747530a95bab70a5488ea5089d14b2d0f94ec3c8888fc3df222d4aab7a91a1424fd2d4f54a2851b2b43e0a044a851f3a89d10e6788cac9143c284b795a1f056eb040c92ed0d115299e3060a079aa9432871147d2a8291c88a3a82975ba4b422295d5c8e4452da1aac2049e9762282b741d44591e22e0a8cac48e25e10ec182b3c9bac4baa18a82363a64860c7d1508d67a860a5d54828c77559922bca16091f2859f252aa2065a13a81232b11d543159c82de0a21c8f6ec7c64abc11560a4b054788d43a846e9565786492582cdd1e7f20a5580eeab52a2a6085b6ed0c0d2a55583ba94756ea0b1f4a81e495a1a22dd2bd1ea70912c8a38f8dd47b3ce6ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0xa00080010a000000000000000000000000, 0x122b2e8a60200000000000000000000000) :=
  checkBlock 10 10 16 0x7cbb51511f29229d933b90a2a7cb746e83ac54a97aa024553b28c22aad6ea1ddab70f90859dc85da8a8f92249aa5a156a38abb5eac1024556e18a93d16e56a4660c7c609c2850f95196e6088b0d6a35583aadd92af7688d1da509f246a1c2053a76b842a5124553aab1da98887449f28aadc1569d7c82a4fb2d11f50d124e946ab76b05eb390a912254a9456952c182855c7c8f8244a93a9e55ec176860839c85db1f285ba1ba4cc305bb4b53963059888295f233763a235233b51509942b75c210552cb442a729d454968b1294dd4e82755650a262a29cb1224ed29552a3105428a321d52b720a29442aa4438dd51a25dac17ac9403d70a762a568988ab7ca74989125286d22672a9095275571508922c810baa14eb05ea2544aa249292170c8c7abe4c1054a9452b06762a523304ad438a929c4aa432370a3413a89a187ca74c14555a2b414a296025f449ad46ab768569cc9d04ecc49951a149a8e14a8a53853a2d2a4bb45c92ae142c841331d448895c95a1b428d2170a154e19cb92b53b150f551898cd453c948fbd521a59313d50a262a38ab05bb1112a2a4911226f0968f2572bcd612150a44444a69537d0d565b86714224499284f2264e14a8d7430d652add1608a9ad3a44a841f29d50abc24512608a12548a86948a2686ab152454ea4eab45495e50add0e192214a19092aa5069309424eab424476b05213a93a0634392a9d50875414529ac9d64abd1e3043063e3763a7a82bcf53eaacd6ed088c546ea2ac12c9113d52d14aa9338792ad22890e1508854565a15698a3a6b8f860904a52bc2351e5594244cc491a2b1d386220a160a1ce10791eaadea9d518852545520a4c52a6f11f489ac4b4e64291a16cab15e734a89d214579421a4a691234d7430f53a8992364215e910de8d8299c7a8c9284e64a846b74af284c93588d484a1414c60eac914239993211ba398c9384d695a383850598a151114aa109560bd4de8f1121031525af9224c1508af9324b51570a05ba1ba31a52828a970cb4375c311054cc67e60a56f537a8d4ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x200080010a000000000000000000000000, 0x922b2e8a60200000000000000000000000) :=
  checkBlock 10 10 18 0x8394ac956c0415a7915a8eaa5295088eb3cab91847557070afa5a5227556a56491d0ad838a54eb260219ea70b2ab70b548e95a609aa438ea708958c69da963229429c9191a32d525a5793d4448da1b042bd224655aa355892adcd5034944ab6a9c32314e1373b5ba2592ed16e13d2b4bc284ead5918a72846a95a61049a848d6a9013252a1d55a7383883ab4569c2d5678a716e5594e8d0e1a4873968b72bcab8eb54ad0939d85d132649ce4a2345698464956468ad509ce0ea51462360e47ca156850ab5aacf4892f2dc7311a508839cca6c8cd5959074b45bbb5933108d1be5664b850a2952305d529c26795b2f14a404ad67c944ac8ea9c939184bcd64dd8c46a5b2b14296ab491c759ed525a5263a15f1d95a5e998ad4b53112653c74508a13795e55cad333994d2929129e4606b4692a930baaf70c1d521368d3b4565193990a54ab49d8ab4cd314eca088d9dd74e6428a147d3154cad0160c14354b76492b24488b2646274ab70882a44ad1aac91829694333050a8cc13552214ad52dd924fa588d25450adc3aae44a84be7705354ba91ab4839aa911420f270b26229d3083251ea72562554ead0a52acad929053860e0d23c9930514a55bb5aa9114e519423b55a11192a0aab1125395a4a9435d95b04e6149769d4609aa912b43a8ed24ce644512c9051d7e5664860a5f4991cc42b623130ea32572e142b7430425a76c1e924c62670a1444c89cfe0e6aa4e56568969270729254b563a4c51d06a86ace53b231622c646ad89be4225191023ece491475464c4af28c4e65a1d53a4b5532f0914e953136ab845349d9c8a6ce65e8e9293e56205bc76266796bd43e883cb40cf4d8ca520de91b5693133865612b2652b07152d58e8a49535b33c439621473f41d9f1356c154213aa12bc28546f504e4a99bbd50551923415ab1d0a514af53b582285aa75070cadaa4a83853aa32944152f0d6a341dc28eb554208750b549941c3b4384ba891f27d354d6a357a44948d54c8609167ca86261dd117fab55626429d824cae425f314c9da708509c2a72e450aae8e91182126a76a81cdaa97a22a728cde5b8a1a5ea1445562af194c4ab13294a862650d2946450a6448aac50e0e88946b9708b93b4e11574fe5f297acac16e51c1e528886aa2529508671aa88aac48d26b7245320ed5194f07445731d11e88a5a5092d2862644c957fab5bb15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x2000080018a000000000000000000000000, 0x222a2a8a60200000000000000000000000) :=
  checkBlock 8 8 14 0x72bfc51a761065ccbca34dbf44e89d5892d25a83a22e95690709dc74d64dbf50946c642567fb55d27a89cbd427451ab5f283c65238a9193d612a1142538a7518428fa46a8dca1625b0a5dad2f539260fb4b51b94d641c58a0c20c8515293a68ad4bca343a844695a2b4a741c242b50e5385f51b965608f9e5fb1d20c48cfa48c8d8f9061232dbf48d212837484394b2d3050950ab410a832355a528a7a3546e54dc14848e5425464d883a4c9b264fd5c85b23ea321290a6d5add037856a74e56ed0c3fba6227a83564e6f0ad414dd48883c64dd4ea0d42246fd274f513add0992748d7ec744bcfe07f93dac3f8a193cbd36ad07f4565e0d72f93b94b611f8a8e97eab43ba227ab94418f58a8757e8f908d264ee41bf55a44488bfcf572d0e960897297c444a13d52a489bd46ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x2000080010a010000000000000000000000, 0x222a2a8ae0200000000000000000000000) :=
  checkBlock 9 8 17 0x14622257c64fe087be505569ca64a1c7f8f856c547e90f3960a6d2254e21305475213d491a1ee50999884be0a91ba50f8fbf6765b111276831f31d7e94a0b71506d7e89524d1574b960a20b091d2e514b8f89d7ca0efd64882adcfd20e3d4fd23a875bcee1e6b1924190539441cb79188537b247285799a0d2610543927230a14cd0f0f518415433308550a9c0a153a34dea30a541e0a6486d41d064544ca0afd3964693259150a59b5fa849cac909f9b5fa579ca454de3f47ea66729b507057a556f1541c14839fa41dc30f35cac74888d1d1f7ea0e04c90ead295f3152764ca3e15a998abf542050ab5f27fc55094744185f07fa0d0a92be68e3e62afd8c9413d43f6d672c547e87e95a7aa85198abe4495ea72b861e20c749731d43ca506d21c47e468550ab495a1f0912398a1e5690f8f82da0c19c9343a862afd15a49e227e8a32552315b1574b960a093c955b09484829d2e50a18281d31fa18cea124e4614742a843390a8fa75f2fd64a2c0da7ccf40af7fce6467c9931f7e841e0a7cc543f93a878878ea952851627506fd1fa82b95320fb1508b4a95efd15ee574843cfc4a932fd424e509fbf4e54c9fc3f4e54c9427908aa1e3e1f22fa1c6f50a74a1915748fa0f9b58fc3e47e778f847dfa929550507c9f4ae0fd2f50e3f1550a2d5a1fb1d43c439ea8d050be62a87a7443d12e528e20a918ee8b1050da4ec8e2a878fab546ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x2000080010a000800000000000000000000, 0x222a2a8ae0210000000000000000000000) :=
  checkBlock 9 8 16 0x215110d541946930f53544086d42c54de0ff99c1d06a111f183237e870a22a17a887c54142fd354de64885265ca6d21ec1828fd454f51fac90997886aa2592e57f90f0fd97a1f310c172a1f2947e765b1194163a729921f27294b2920a78c54de354354749fac97f8e524448b260a6d0c93fdaa82a940ea85245423949182b0696145338fe1272b979b4f903c5ff3395c1c729194eb0506414e112937cac7e98220a6aca60f3b879ac414f941a1e2b4d528c52a4711948234a5789934b43cd63c419d2991a1e8d0f96ab244bc7ea0d234992f9d9298896438696879ae621ca5d48c51c3c91a1e8d0f956932488d54e952c98f8513048d106469158e8469066d305cb050d58e9ca1027f9dc82a155af11f2c974a6c888835087ea0aad1fac92528a9eae50fd889ea8f94c23efd3962270915222a512b2eb060b571fa395ff43a591d3247912f36a0e8d0d5394ee3a53689044a649d728c1569fcb6ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x2000080010a000000000000000000000000, 0x222a2a8ae0210800000000000000000000) :=
  checkBlock 10 9 18 0xc91397c88eadcc1355eb0f045bfc264e97fabcb964860abc3d622a36eb945695e15a57a0ca58285697207da69954a8b0e52d95a52a6de2215312b4212754a9aa3fc8b4cabdba0fd54b54355220ba8b2454ac101b63aa5394ee3a4e54d872b052f1cae93ea644165a1327726e3ead558f53548e87d878b72654a3fdaaa118228ce9305ca6aaac8e8f908b26d6f1d528519d31d728529d251a1414a67244faa14752d6abc4559467090f6a8ab0ff4cabcf53e87a90aa323a23a8b4cabc4c9826aaae8608b4cabc47532ab28cd58f93904d975395b9331d06d2156ee116e2ae0e7fb5542dd44c543251d6a9ea6e895c144a94228c41adcc2dd8491d20ef515e50b742a4a1969163e4dd57b54354de1170735646a578841844a4592265baaf26c4b4dd889aaa572896a0a8b09fb75ca112af6496c9f8a372c8e3e04aaa4a315e16e6d54a0e0a10752c142255252b55e228caf6e8b728c0ea43225aa7aaa5432b05ca8caf0a337a95e2172a3254af6e9428b0b92d81fa7522552d5374a5508d51fae928419d42b741a6e2a9311604db25caff3e69642484c64e51cac915a7fb75060f5839aae10af6e848a2daa7abe61e4441579ca56d56ebd4ff0dd41cc106b5786f10f3550b55f30f095a72a32b4c16ec24132c9375fe7aa1ee59487eab414222d5675139272f955ab4e57ec8c10a88a94af7282b4b97cd2c14b329565b439367f86545c8dfa84b241ca649950e4987c9ff4b35888ae4ad15a48a8d16183091aa56992fd55b74182659d8c1354d624653304d55582adf270a4743458ad30492a45361821028755be5470f8f92d3d41f26743abc4292652d5f191c23545789156be4e18c8206731d35410e8b08733a6d5a060d255a57a1d46f9386460fd4dc744655a30546f93861ea1051be421c8b0fa40a8df270c3d2d8f87c9fad52655e11d87a8dea10f43be509304e11ea47df270a8c20dfa43df2d550aac4c8ad394812665217307172a3708af2ac91bf49c95aff6ab762a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x200004080018a000000000000000000000000, 0x2222a2a8a60200000000000000000000000) :=
  checkBlock 7 8 13 0x839788353847e0aad10aa75182354f079d96c519051063ba35628b1ba469e247ca63c4b908d374833b88310a8d3750ead0f2234dd3b92d41a9e5e234dd22ab947872c1474a2a53c7cdd445469b074ace8349e0e1d254c141327741a021d2809cd2756c1e5a12aa328620a77979d44a96212aa38ec0411a4d9e4733bab63e27456a6439a3e409012b4a1a62e53ba54404e54aa2c4e89d98a0e22ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x2000040c0010a000000000000000000000000, 0x2222a2a8ae0200000000000000000000000) :=
  checkBlock 9 8 17 0x47d2d444514e58895e4763e870579ec5ca3e7b3b13b569625783a4a2a9276b14994e21c9d89b5488b579634729e1e831462c4a94989543cad5383eac4c125490aa50f14621562e515e8f8af88ab4f22a43a56254a4cad15aa741c141464ea2e3e2e52522d261119ca3274ab49d2a4a7121232e95689323d62519d847dd2ad2a4ea056d1d1e87cec4c5ca2c4a326c9da3c448790f306be152591d4da2a52f3a63b1f438749526d41c2e4a99dd6c5895b1f0b90e941aa49b28e5672a4c56a1e9fa0e96a9e0a8d1d23956213654c650e0dab12a60a2741dd1e4293aad0a3cfd0e4eaa44e88f41c7b58a4c4691e415264ea9e7611a4ea9c83a0aa9968a5a741d51a4ea9c4391e3e52653ac4404f210a8f458b14bd3aad11d87a3280aa63e15a20c8f499214e9ec8b57b2429e0e0ae9526ca71074152a20295539de5a405311f3431454755a649ec87a0256a8c3a4ad439161cc60a1e8612aa721c2994f0f3d90f40456e3aad5196c29874c5501a1836d2c8b3d88eab546778f83e54f4308b1e52a6093a46451d2d0572cc4259454755a80c7e220a33ea746aa555eab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x200004080010a000000000000000000000000, 0x2222a6a8ae0200000000000000000000000) :=
  checkBlock 10 9 17 0xa11f215e54a1d929fc643563a649cb1127e4c4ea15e952e4a1262a98e8b726451932b972899284a964c1433a3e5c82856e20ca154cac2856e47d529b9f821546b9285162a49557c542ad2a2b4e507d145a59527b43b26321ab2b132ad3944750e474f2c988855972579ec1ed7257a3c2b4f63a91d3548b55a5495a8626ca647830aacb92a44cab45c9398e89e9f68ac93da1c6a90e4c956a3878af0ada195e3fd1d8faac888a36ab747ca228f88fce519978d544642a18aa746483cc755654832642990d541d56955785589aa3a612a5931f0b98799223b1f55c44324833d88355abd3a2a4c93c5270106495a7b9d87b578950474c89555cb4a31aa1ee76af8788f03da0cc94c95a23c9560cec98992569f274cb4958f6af82864cec2c92a9913faa8ad64a5628c2b9ec8f87c14a1a62ab8886ea22953a44ad32a3046d2cb6234c94d81d52a6d30473559dc0a339b76563e536930c195a3c11d9fa34dd2c80b73f82c754b3a9113743c92aab2964283a96c4b4b68d54c155a20a792bc1f956829843c8baa96489e9d4992ac549aa262d54ca2255a542d9f264873254c926caf0528e1e7b8f86e895549d27c9d411d36cad422e49b6ea6447d5a87a3a2bd1147c54a228ca8657051f22049f93a958f88350aae2a1aa2759275254444d5418d5788494f2ad355929923a25479888958faae02a712b395064151a045a14a31941501649593a442cfd4b0793d9168f2dc42c3c878e522ca71ca931168f2a454926b782cf5079d87ca1495156a5c3c06951ab43e55a9d5589d214276ca93ab54724d17155088512b4994e24ca73d916831168aa8428423e7a93428419ed3ac90fa38906509074aaad5e395450f6254a145a1c418953951a25542990a14a94372aac26247a1c9942854a3456aad2a3246493b3da9c419929382cf42adcb0120a2650550943274a155c56224aca714e4451d569ec11f0f3950a368fa2155b05043a8c93958b61dc3b9b45f458a320a7543c3890f3f274133119c93974b942f90e3b90a8b3da342d817d1ea310e93958959fe8ac748543c3b877a18f93eab516a108f24d4b958b613b3b07d21ead4e96c21d1a15f2f91e874ed2cf61cb391265693a610f6889d23a4879ec6d2be767fa1516c912f46857a86534bd2a518e911556a8d0e0ef2f17c4555aa34583fd1a2752a7532428cf21dd1643d3aad3daae3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x200000180010a000000000000000000000000, 0x2226a2a8a60200000000000000000000000) :=
  checkBlock 8 8 14 0x4bdfe6a974f91aa7ca8ce91213a60e2bc2dc96a960e74a4ac90af6a94ae58283563a475cb0514372bfe2a93121529aa415155691223aa5968485054cb544391ead1ca8957897c749692d83a4b053944c8a35296ed549c0411580a0f2d0479ecf23e546af568839e4a36e90143c2bd2b878af2b4c180a8c83a2ae96a90f1d33f4b4928af284ab83880cb582a51014ad266092b3265a23d5e2351d50b540f6af478a91e4c907964cb5d2ad82a9c8aa3a12d4c9832f28c5583bcbd4ae50a549b5602157210a195a8c25896ba4a4c865680b560e0b995a14e515211ea341d4a930245d2d540552203074954b2d1565292d2951528a8a915a484d96b56568ea860acf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x200000084010a000000000000000000000000, 0x2226b2a8a60200000000000000000000000) :=
  checkBlock 8 8 14 0xd51323752d52c44172529369a354e9998b714b119fc7c24f19978e1889aa74c5406f52a8ca4ab65e4a4569365195f1f08f2354a9388bb42627b999318fa2a2973347c8522a215155b93293979293b4469da98a4c1ee7687a2b1f8893b44446c7c4a90a46a4dd2b125a15a559831997811e77a4a3ead6a92d12f96aacb112f96a3ead748b108f459ba4d956a504291ea320c879585f5587920cab4dab622cf19e7685ba35261622c49b5bce63e242c92ad5e182af132282994a52add8a85b9da67d342b4ab67926e9042a3e4aa2c835895613274ac4a549cbe0aff1aa28e8f2651f3862213a49abd0f418ad2948fb0424d5e568ada6b54a49268fcbc8aa1e96c460a1da4499e7d1da1c31567cb470925518ed4158228695414a36aabc286b1414ae1da4e9649ba385196470a4f4367c455701 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x200000080010a000000000000000000000000, 0x2226b2e8a60200000000000000000000000) :=
  checkBlock 10 10 17 0xd503ad25d2579aa29a67b54e98cbb456dd23a474ca495841c448eba556cf6a8ab4ac2ad2b88a32cf4cdbb0715e157076484c9564a94ac95683255ead305da1224993b490ed1f49d5582ac9e9d64abdab01107050a45168d3765620e7d14add64815e833a8a964a3a7b2629b2222ad2b83ca54e1ec2950a524f72f0ad45c1c2148d83ca5620559f60e60abd2d10764a9457a5aad0489f4ad57982d58090110aad30511768b90a94ad1a8e88ca44a910a54b055aa110a56858a2ca92ae0e2448523a4695aa96ad244a54d6a9019788b2df2b83cb42ac7929d5a254ad15b293b6571167c14579112bc444bac127413aa330467ab65a24a9d077a399e8b888d557d0c274cf968d5579f51f55825ea56091f568ad76aaca11561da4cce53d1564ccbd2add7f8e90939c29d51939272ad2956229e8ea2c9cb55d2a115a47d461429d2b56207d6ace51d23aad74aadf228456ac4809520a153a96325cb041432b90972126953b450ab470cae3222d2d47e032f067a8cb74bd422a433cfa56a868a465c226452542a98e91f80b546e833dba19d4aa1152e19589fac44fcc150b3ca75689ed3cd52b52780c444a855bb49327a76983450b176b865625a8b0a9a4b54f98e845c452d07d458a367a84526aa2ac2859f2b9f83e9844a92b3eac4914583aa8583452aa88c9c33e9247ca145a5b1d56ba60b1506a9ba9528c4aa42a72c6220faab4ccaf2c4a37692d2a51105694aab88c549ea4221cab12ae1888a59c27b22c51aad5e8fbb4306b2456222644cd0647a749591f55a54a715653a8d5ed58091f15e55bb44e9ba13560ab5da0ea4ed3aaf2dcab6acf49e89d569ba10a4e972c111f4ea7aad76a1c5c852b54dd4487b2968b1829b0d54563eab4e845485b59ed4ea314a15e42a229d76888d2c76aae2ab17c841d2599abc57a5a1173383a3e14a4a95ca28ae60a2b1f88bb457a3e4552188899aa60eb111e648579ed524c4af284852b296a62a96083dc7c47cf647abc142993e50a4acab488832ac28d332d13228652dd60d842bcc154c95aa0648c954a549b3d95ca323c4567e28cab968a5a3ca3609be220b73b1da9dcacab83a9e0b0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x2000000084010a000000000000000000000000, 0x202222a2a8a60200000000000000000000000) :=
  checkBlock 10 8 19 0x23afd0e6709622ba3991d270c176894bb56f4b46c142dcad849fa29ccf82b743560a8489b7eb2409553963057e9c2325ab0f05895aed8299e1fab13a6123b4454fe172c17699f0596826d5a588c12951b0516edd1055894ac91fb0f8f9a4182ed1da8d87884a5429d2a4255a589e42c4ad295da53a360a29c82c54a588987c7c4c8995687f52b3dba2c4a70ffa5a1f1f6488d2b41b6129d29c4a8dd84c545291553687010c19884a9624ecc5fa80bb426e4ea54f626cfe28d1225516cf55880c6476a028ac3c5892d4a89552c14c911587929648cf6ed0c32696968a76e9158784da9435632848f264a560b3104a876944d546c1453b74c9a59431c35326b3b87c7c5595a414ab58ba49a1ba64a944155a1570552913150a38286b55c04305464150f20ac14555a11e22ca34fd3146c154aed06f5294b22a7f9ba8c97d3b56836a6451a94354c24062a9528628dd2ad55b3c2b4f211ead2544792a838289528c1fc794cab5563f592b134c444440839d9ee324ee1eed7e84da94b71329499edd7f8ed28c56b3c28dd247ac4198993a8d587a9c52972132a523c37ae54e5d0ad255da5191f132fd2761e49987c444cb554e7305c9eccf5396219258bb56ee182a1482899295e20a551c24fd14e7e96f056e867a2b053c42c60a52912c92121627b454a5828a5788294f7053f59208fc15faa7132b76ed7c8e20a6ea8c1e4c9112734a8fd5c8d548a9c1ac8b828949ec8b889aaa510a939113a62a08788c2452c1592b13789111e990dd4cadc06735adce93688ad35213d882a227b22592b141a4c1325692715829fe3f410e6b889c30f3c4ff049c55014a94e444fd0514aba56212a56c04a73a583054185b92988c24fd3fc3f5261d50f53c15ba106931fa0f6ff3f64207b47c250e9d1fa13a7b224a590847a660aa7212878a57f8a582ac5921124ec54748894c946b1040a8d2a6089d09d35962892227f9aa95a19053ec0556af06e9e2a3849c28e86e9e31d7f8b1235154048aa1e12a6b33d4660aac29d4a4e485102a34e88915e98a549d8a82bd1253d2d0f8f8ab0a355a74a567b745394b8f89d90f1f2ad2958b2622f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x2000000180010a000000000000000000000000, 0x202222a2e8a60200000000000000000000000) :=
  checkBlock 8 8 15 0x14d514f590c1c74bfc4c86d5489fc94484e70752c144bce9849ea12697a63293f50f6a821582a5041aa5aa5c851d5c479723ec1d4a9382c5428cad849150f5486530743c7ea8daa1aa7ed249ebd46ea3a7e9ea797f8d541d0f49443e0e849aa609d49891d15f0f3d9833d126608ad5786d2354241c50b55eb29091142936a95a2641a49939c1cc152c560aa71520a3264f597c7483849c1cfa60824cf55c9bc97b251f05528a6a2b1d0a747c155a29411e7529d3252847a2a7b41ca756abc64bd5ab0110a4984b63ae9485073044193645ccc749832950809347c265f1d3fc9492d51835947630ba8b2032d8388aa032d28583055284bd2194c1dba29458e5f07292ff04da1425a4753a4d5225b1d1833323b2907d379271550c15aa214234cea3146d508d2c9aaab20a405464850520aa3839aaa520ab910592b05eacf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x2000004080010a000000000000000000000000, 0x202222b2e8a60200000000000000000000000) :=
  checkBlock 9 8 16 0x3fc93a1f0513130439b76771107b16e57b76be14256c6498c3c88b74474426233f3d884c4435bfdbac94e8a6c1482cc48287543d1a52d0f648569cd567b20a20a88a3d4235556c114b2ad0f888d52e43ac84c982b754f1f11d6495547e0a27a8f92b114144f61e12b3d829b6622321926b55a6243cc99e8c98fc445591164bfc9fa6210f9f957658fc14f683ac447e6229c8ca75ba050d2ca34383da0d569d10e3d556b11725589d4cb76228e82b63e57cd46f12a214ad54c445492123254a84de1314cabcc19a854932a188a9c889112bd06444af558b704aa1ec2e950ac49f9166e88c895549733f22cde5793f41a4e0b151923247a92164c1d158e94d1830f1ea8a982ab326230104e927559891514e1ff4729e967b4188547cbba2b1110758cee1e254c10fa4aac4ad0e94292a3a526a907d5c96214e4a9727b12707549820e307222c1569e443e92368b99885ca6ca32a58283a34454e9588e9223155698221474a4d528382856c6456ba48a982a923a0f68398c455647413a27552559f4b98c87fc651f474832ac9dc3e7e7b11d58a0a74c1d92ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x2000100080010a000000000000000000000000, 0x202226b2e8a60200000000000000000000000) :=
  checkBlock 9 10 16 0x13797a8425f116095e44546ab15611e9305d2c66e8c8895ba848888951942ab20e2530747b263aa51fe24eb133e221624f450ba52d55c462a13f64c44af20e8a93f41c55c552727e83b2519588a94b454c659ea18eab420c24e524a5154ea844de7a2349558b245594e2253d23454a763f0f88bd458847a9ce90a15b9d2b13681b52d9ec44e99898230412d9ba4e3ae9127118a858a8c58a3eb73a43a4c2494e9549ec0549b67ab1889d33130428450953255191f0ce3a906a13fd82142b10eaa974b3d1a24ca9094a9ccf2c51f252dc4a515369539685391e6d0ce2c4a936a34ab053a54da5791ec99ec44244a12ad4e469254a53d4b433a359ec152829517112bc8723e23ec19091f29592a71273081b543378aac48f88323e2220c93a2a8f26c8724e54a2a5d50b3d5b0510f5b9822ac528a37ac3e220a528643072dca34e42856e6d10514650adebf1f4984aca42555ac9242554a125489aea720f70f0b2ab2b63f1112a83946e14e9290c239c4494a0a70a8c0d2c94849d8895e4468613a7b8fab449e2282b054e2dcad12a518519bc834384a9824ecf52f55c44888a72de5ee125e88c162a1ec5394a19c6f0deab50a8c88a3e25e9b1112e902a350ab59edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x2000800080010a000000000000000000000000, 0x202326b2e8a60200000000000000000000000) :=
  checkBlock 9 9 16 0x11f57c046ea428a9622ac55a9c529524e94e588b13250e1473113ac155c7c112a12a4dd4e9621466d112305529d55c55ea15296c1c2acf54ea5a56b041ad0e0a34ea9428d3a9ebd5571580c4488827623211118ac05aa11588c85ba25a4c41e603074ecd444a0229c55921448ab549729d8ac45eae10798881ad524793b1115670a8c9dac60e8f89ca4b3f0a396c1c41d4e5c94a51956c10ab4e9626e90a112ab60cd4ac89f9396eb54c190cec549824fe422a44ec54c1146dd43841eb21729d6ece4a9c546ec85c2274c11630755c45eaed13357a3e22283a54d523ea535899a1423ede294b914a42b04a9358792a456b74c14563f112227a92d3e92d454c1046a0d6e51aa4d62b53314a6b47c1dda28452952988ad3b5274c62b1115a455db0758890cfcdd0a17ab0419c7b399154048a9bb534ecdf110dd454ba3782862b292a4c18887b37592d52028a95523dda5893b1156ea84ae45447c0427ee12c4d61a51eed37c1d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x2000000080010a000000000000000000000000, 0x202b26b2e8a60200000000000000000000000) :=
  checkBlock 10 9 18 0x58b3d1d2d2ab029ca52ac925ca76522759e1569d13a51956ed0ab2e53acfa18106d54eca5422aca12e63edd067b5467956ed8c88fbb592ff088b5413a54a866ef515588842a75eadd9489bbd4475aa4de227aa5aab09cca51d7a850a7622dd67c1c5799e60876c7caf3d556474a6bb42be0e24caf4eb559301045cbd3f528852a60e6e8472bedd8f94d20c375aa5094a0eb59295835f0f683bfc11ad53a911528d5445ba091509347560c7c214ad2a60e15e736e983295394d1c30710754ca45591a5295b1f588ad2a41e4a93e85695e7947c1c558ab54a944b54a6a83cc7d5ac18085890a05191cab3cc7d520e68f0ad55c7e7e989eca79225492546956a526228cad2ae3edd0735295a2b4f294855c7d52c17682855ad5444508889434b49d5a5d1113552a58b848395a6aa4a1baa30de3cab494b55429108d3b6ca2e86914b111daf50ff569da2e93e960ea3ca864ec125a7685ccc494a869e524b9284ba2c5c2850d2429260d53490a5f126753c83a9ac70a1493468695586a94655a3485136ad50aa59f0501265d9c8b12ae5254a751d5082dd5e55a0c204da2256e42a8420caf3d9469d1122867255b044e91242ae5ba38441a4ccf0cf7a9d28b4b40e645a84709d2afad81f5eb553a428c8322cdea1678e996aac33e228e84ea844ec447689d94972f59786a8950de57a75c329172448b948c744e8a31c25599e8ba191d50c4642dd838274f57092d47e3a2872d88aae02354e92b423ca33a67e2dd8211e6745856cfc47a2cd5a486b1fca796a142e48f528ad2a4a329d0a4ac440a5479d60e889aa968ce45a4c5495a0d2ad0e956932589529588867ab470ac44c8eaa71524cadd0a162548995bcfc5496f2d498e941c5886d49adc3f94ead152d557a0c88a32748e92dd52444e99695e608c14b45b982a912233cc141ba4d62c4934592911d94c1cc1464b70da42a654a10b2d088aa4e9969747d6a86d2153f0e93e8de36a2c122674b43ab050621cc151834cb4c14db3d5aa11229a95a5284aba4d53049914a6a9a63e21c2a65a950995692a8b888912c41bc9b3e9074183eb54a545b3d42264a3294d557aac2bcc19489925622264b93e867ca5424a442922ad2220ea8522caf94a8456ae45c8752854e76b064247c2859e5bb54568c14c9431143b760b15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x20000000080010a000020000000000000000000, 0x2202222a2a8a60200000000000000000000000) :=
  checkBlock 8 9 14 0x8abe41cb199d943051420a564a4cfe3e5053b9492850e4243552650c159f3720c4c95956880c845b982e59b8d52e442addc24dc2dd2676893ab49119e499dae52e8a770c151a52ce90d58e85d3859f0509cc74f92466f09508891c23b4a77294b053d4f907b3e4e14166f0964c7c1425d1f83f789ba202f13756e1434f1825d0809927296e5d82c7ca49ea2b49d50c5696524f51aa74aa4525d250ab48091549add06ff03c9ba64bb5f20f951a7542454f9305ea47460c14850a9708c182bd44e9c282a864b0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x20000000080010a000000200000000000000000, 0x2202222a2a8a60200020000000000000000000) :=
  checkBlock 9 9 16 0x56a84f123278c04306428a8404d69d8fc3063280cbc50b3e96304e90ee8708547b3e6e2b4af41c142c5158280eea133eae414dd57dae6e13ab115ead41c244de3a7aa021bab714d325ba2b4a30ad2dd9228cad2ddbb6b9bc74474b19b8f56493d6ebe6124542862ae12124bdcb3b16e7498272a4e8a92f424e59d91c306021da5d384a5648a18a833e9ac14bce972d2c848ed122cf19e80d358224e42dae4a0b18ec24ad11ae5325d33782c7c9d94220258a2b218287ac049da4de22030522a6eadccf9b8f11ba78adccf0ed5696f2f0dd84ced07072d6359156e9e21624162a37515484c90d6b75786122add3263e78dac8e0ad7696280856a94b733c46942c135643051e21324ea54d5414f56ec569615a85162a13d41ae0a2556eaf042ab4af2de2b4b41bfc929420e7254e55e232f941435abc4e6831fa58a1a542b6724764ab10a323cf9579eb4ba386520f2914ba2c541e4dd7ca0b1f0a34e94a0ad7ca0b1558a84355c22c60af523a8a8951f43cab4c98091539492c756224449d223d546c111e831052566e305eadd325daafb584ab74ed3d4529da5bb542bdda7aa0a58c1e770f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x20000000080010a000000000000000000000000, 0x2202222a2a8a60200020200000000000000000) :=
  checkBlock 9 9 17 0x23cb78e92264c246e8dd14ec18284bdbb0983a0c588438a51f2a79ea3cb7415aa3844655eed3d4465dab108f7684895d4f0583c3e7640457890a9ced48a021baaf72825f5590a442951e6ab245895e324dd304a55385bd1546e58fc1429c40583218284a50553b74f123e5095ed51ba2bd06b78abfc3b4dd20b25518f94147cbb56e122a73e4274af4188d51bb58229c3254e4ea8428df31f1da8284eb74f9146c18fbd44894a20add5382468a8cbe53a25410e9d2a4ce8376abdab0fa59ac474228ad494b79b89dcf5f270b76128084795a5489cbe4e19bc2592122808af29d93211d22de7698b944048e99256c25528a854c24e59d83b4b73c9bb211465bb96964710964a028a9ca08d3baa48f10eaf294a31d96b54d15a58e51da5194a5bb045195a8a952d5046ab495849ca64ba6b737829213c5154ec2bc7e479462bd6b5b848a4ca367cdc2bc42b74f14046a92f82b26423743395f058a82c673253c6768383905324e53d4b712fa49ea578793241dab70993a4d53aa9d3182b963e15e5696edd8ad2c53882c845bc550a355ea1ad5e2bc5784ea9cb76ec5696837f829e0f05202324d5375f2214d582c7c47907589464386aa9c2a63a8a8a76ea8dc21e2254a754c960af5106728a711f252709ad1253b754616ec958860aa5073560aaf105358609256a9cb058f8ed384649ba20daaf924b05578c11dad51c2304f182a8f257ad2c7c9da8e9ea162ed3d476963058384388ca7af957a7483a3e8c857be6969ebb47ca0aa76acee1e7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x80080010a000000000000000000000000, 0x22202222a2a8a60200000000000000000000000) :=
  checkBlock 7 9 14 0x4eb74f51378e9ea4451d29dba950f564ac482bc4539116a92d304888dea9829630f11924f2d09123e521525295f4f96c144e53a54ac4d62326b2c4549829692d49d1f0553824e4e42b240aab10a756962e964c741ac288f657a4c3da9d061575b152a7568539629d13a589d29364c644148cac4d64154f0f7ebb425ea1162ad8e9ea11f276e858a0c0e7194752741823ae939c652756aacdd7e841cbde2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x800080010a000000000000000000000000, 0x222022a2a2a8a60200000000000000000000000) :=
  checkBlock 9 9 16 0x70adc5488d475ea7286514a4c9edbb110c12a5ead50e58893d6a872c4448a2c27a6c6e8c12adf221d2145d0c8e98215edd2b51d39622296ad254e526a4650af9475fa1eaa90faaf0877caadaa7b1ba143117a8c9304acab48c982f9475fa0f6af284ad6aa3e3e9d2427c87e86b6ec44214d6f99e8f94147c8c982b542c9f225a90d0dba4b439b266311222354d64aca47ea224750556898b549fab51a3f4529d482b944aa0aad6e84aa43390e14687944984a96487c9e4569fa4ca543e5fa1cdaa54d7c8e13afd4449f982ad1219c8e6ab1328281e96c731aa854ab74af1f3d894a0c7a89d37b2482b0496a0a275f23e50513ac98fbf48c98241652294f915e4eb746eb063e085245ba60cf521a3b54354fd3984eb54fd1ab1f7a84c9cc13a6b9ea4347579ed1ea70ab7c91d4e56e828a921252be4262a994a3f050a59083c9569d2351d8fbd4aaa86988a7948a52263ee5888153113dc7c2ab1f8889cd1e3b312329e8324ad4e94eab8fbe5fab1252252909ec2965290adcd6293213051e394a90e6a515add3063e09d2a67e6ec7c374a50799f9bb1f3d8a547c84292a542888cfd52b711f5495652b549e88796a0a22488a741069b5b94e851129ea22a990b05ea127439633908ece52d4ec4423cab2b4f22741ed3aab1394eab50ed5106122ab43857a449b2acad3cb05f20ab3294f1f02a473aaa93194e63e969ec11f3d136875684d55a4297257a1d3a14e8558be4a188f50e4e4f4f9445058fb05faed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x80010a000000000000000000000000, 0x22202aa2a2a8a60200000000000000000000000) :=
  checkBlock 9 9 18 0xd57c851d168f588f923d2f678c91928f35472a3a2b50655b3dda1569d2c4106cf8cbb622fd1f218225e6a98274c65ca47cf54e3e4a55882b51e64c8452982e576c14375f2708aaab4aab0441a3ce98287c8649bb434154ead056c154ec194845a3c3a516559377cab56237413750a33212c55a6088cab4fd74d5c1baa72b50655cbc2963a2e5ba56a3d9f090b7325ca1ba76a445341da7729cb655cfcf65285b95aed29dbac9070a9cb12bc933d821c76935b8289aaa72bcb726e9615a6a9ecc125e14b4929c993d897bb49924d6e8d32449b76421d25d3864ee5829f20b94ed2c29e962ad633f0d5aabe456a7a157394eb7414588cfd1d304a11f2dd0a292b4b3daad5a0f66e87d5696e8d7282d9573f1aaf90f90f653b553add64c64558ed0ed444f65b9cd5a2e4c114e5b9cc588b12656e60a3416d6e5395add72911156a585396cab9f9ec59562f914edd64c15fa02da9d5a295cb050385059f9ec4155af92db2429dfa6089d1114aa9d5a5bb740733d916dd2386b0ad7c96d922627c9830508b2451e6095a5bb742b65e4796ec9b1d7c2947496f053763a13add728a2c44b70ad3daa59220b2f1168f1bab70b75295a730ad2daa6c63a42c55a74d0c33d168f93cdc414dd14b3f648c97e9d24158226e7e82554e4ec44f96ea0b591626483da9dbb4356aae131f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x22000800108002200000000000000000000, 0x22a2a8a62200000000000000000000000) :=
  checkBlock 9 9 17 0xa54c4dd2fc7113a133153c526578f17a9f44393a21c736e8f16aa844552d414285aaf12699ec50a588867a9491b54dd3864215ec527467c1c27f314e65a57b562a1eab7355e31d0f53e4d51c2dd2ae528a54595e931ea50b3c709196ea762a14add13a8123e9fb3e121168487d4ca4de2050b3e5a5f9e2f5375b29112a4889d45458b64f11823c5157cb150e0f12cd9c4252d6c9e31f116468e6454f143a8484916365093c50ec52f86a9f484a2ab111558b64eead0979ad12378ee33d05848678af88cb50506b708fa1f4de3bc841ad9e6286f1de424fa58cf1421dd5e484fa484116a12fc45c32309d304fa1f43564683a746b33cd950c66724fcd541c4ae2214b116ac8cdd0e1486466ea0a9692d04f3bc8d05376c60fa4491c488776aa0a4906b1ddc26aa867e9312d1131191b14d904a91237d0c3152a448c535852c44bf4b968111b397e5b4b8384a9232d9fb3ce620a67c1c959258ca0a6c9bb4709970845b543e94270a4cd98c9ba0fa50a4e0b571236aa0a2bc489132d3666a17c24caf33cfb19375050be24cd92c4eea14ccfc969b225a89358cf274fa2bcd91c22659e6ccb4dda188ca052327283cd54225ae12c58b4b8a8a120e122890d63ea95aa93315e2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x200080010800a200000000000000000000, 0x2022a2a8a62200000000000000000000000) :=
  checkBlock 9 8 16 0x4252170b149d1e2d528284858cde2a78bd44553a5281a51252adc84b858a48413b119c933153c5ab1d1424a8ed3d4989c2c54487b0e1449ad7e2544e4fa5098a0baf53849c9e31d35a24306363b5aa95a2cbe3b4c50d6254c3151ea4c58af107a9c2ed9c85b8aa74ee1f29d3541b5421dd4a17c2d9153596e774493a43b14b30f09d909b2143529aab778a122750970852e0e16f439bc6c58c243e4f24e9830f12a1c54af17ac0405d3ebb4a53546ccac224849ea9d3e9ecbe24d7e2544549370a742e8fa11315384814abb43b5472fd0247512a5049cc4f1474fad535a44448894a849a6444c1c49b54fa16e9306949a5448dda89115879e26b0892649d769415896e789de86036c8e721b49d8aac4b74154221eed28443d12b1628952944566eb141612364c52c5ea2869d1ac14a5111136cb686890449cc8b11277a188951cd695011d0289368874ea844e835a564b62b1144b15c2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x2000800108002200080000000000000000, 0x2022a2a8a62208000000000000000000000) :=
  checkBlock 8 9 16 0x3d50952c04588f1499ea3847cbd602729f4294d53e8f114a4ec7407396add23494889eb0f8eb14b210939a949d488769c2c572a24528d98a9ba7884b622c536612ad0f53e8f51f58a1431d12d62b8490a128a8285c284b1672474e13d5ab5b142388355c21ab0f7a9b414b118ac74f144cacb225a6c9eac51f458a127a9aa70a85ca27292c7c11537a75aaa1488629b3153c42767278c255a5f21225a50b15c20da78a248ab149d7a8dd2948ab54b714a6c9621e4b16aaa49ca426c95b848a93649d8ab163a2a445a944746d529aa4e86c952a52758a598089d2c4224fa3753aa11da58a127a89d285c2c5728d91cc6cc54f113958c255a77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x2000800108002200000000000000000000, 0x2022a2a8a62208000080000000000000000) :=
  checkBlock 10 8 17 0x19e2b5b23c454c442a4f16a9dc569123bb654b1d15a52848aa4f196a226cc241bc770a57293a4893ca996877315010a527b9622e10245b3259681f26f48cb4dd39448ce6360de91203090eee52795225b4378bd404ec44f16aa0b232261e0f6892fd22112d52b51f19e41e0a1e46ea249d6aa84275125f95ad904c9ec8922e2224456b3cc522478c7c4691711348c52741e8b272a24ee0f6ad116770f60b2b73ba25b2a58e8c118a5694272ce51b0a92c95a274ee13cad455b2a5115608564ba4dcde5bb3d4246db2918484e4d7252124a5ca8a84c63ad54961f370e5253012024fa58913962a22552062bb6720f68954c3ea71b1ca96854c9612294b13b62a0c176a6b3987cac1f28092d72a1f4b4e444aa6360929ae970f0f167c04769096796e918f8e543c46aa4255526f22c2258212a45b3c896abc657637a872a6422a996292272a4a394916acb448e2a355258781f62a96b55074e5caa1052cad123b48e9da2662a9d314449661e8081e52b391331572c44879ca236e52444e89962ce4315124893c3149d4489ca7444b953248c54494d52951248aa65a354c5054cb5ab0f13a1bd9e23692b7505236d535a44a3a46e55089ba5692c3c7692d80a72728a5cdd3987c6deb777097c449153161e608c1489211da3b61e6ccb43b6422b5e26c9e437526449b236542e52422a46d15af11113b4f14495ad99683bc544b62256b64aa06b4a8ef2d11267c44d90de3ba4dcaa58e8ad048a4cad92c146e87ca258a488a1295cab716e224ad365119b9012463ecf8492b16e4b5158ea243c44094a594492b0f0c125aa5448879e5094ac04449b23ca2a414cf84895c558291050b151a4981bd2a44d0d9ee57a89114aa39331540414a6b76890a2a54955121b47962c3c628a580923090774981e9b48d44848a4ccf0ee895282368635c4487bd52a1053b9b44c902297154b51d888fa6a90f4251a89508348f28d12d3e94249a642646988a548383d1b49505f1ea36228962b95c273 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x2000800508002002000000000000000000, 0x22a2a8a62200200000000000000000000) :=
  checkBlock 9 8 14 0x30952af09b54a3a3b5222759280a94649c2232595a8c94884da449d32552dd06ed0ca51d63a294a9648891ac7c97e6117e4b5f244ce4a948864a743693a46a4417e4a9b49f39079648ea0ba571fd22a94d86d2942548e5f9843d57e4ddf3390d6a957c6c3a905488458eb2b4e445a462610f2d16a8b2bc1850e4d95e136459ce26917084a60a6ed5c44cef2d112528a154c446e85bcdd054391b4d899579d48291b41d7e308dd9ea463b15035cb5923e4a55789f93f978915ba6c4a88a94b433eabe6227a9b55d23242398c90ef212fd4a0919fc7d2d438a557d0c454dd4392347d3657ade3a25e8923a14b29225222626d2950764cb5ea16c7310e8b1e42a4ee2d5126ec74af0872d8b7399213c916579d4266c61fcbf264b545a442267a4e4892963a1226d0ee44916a596b2626f104d9b67e0954f68673132c94644b6321347d90bc54a2c4a19053e8af91a2a6d0e657c1c43a244644b686f146d2a12da19cc39c8d1506926686f190a963a454246864d8d609dce63b3f454fa6d2722465a2444c9f5e2892228c8a1c8e422de8892b4fe0e739684ca532d15745c662a284124999f9cc50a2de2a589943113a1c8c9fa5a8907396a36a52428dc1c226a52865a294992863282c55c2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x2000800108002002000000000000000000, 0x22a2a8e62200200000000000000000000) :=
  checkBlock 9 11 18 0xe114a548ea0bfa1bfc45c4d23150c9899ba455fe7abc4489923d55e06ea757e911eb017fc6c226e59684e89d54a94e59082c9ca62b84395c24ad4a44c73488ed12ae557d0e2a1122a54a64c844d9fe2871d095a1bfceb152721429b294afab84552add04aa24e6e104732512af12139a2a1cc6d4aa9686e58892d1ca489baf107998a6c415e28a93912d52bc51572c4c245398a86ec54529221e4faf172bfe5e1caff1153c478b9626395fe7d13a768239749572abc384910b12fc91a1bfcaf8a9e28b0e18992b4760a57a423c9e2052c74fa5722644e86770e12bcffa1815cfa6ea547729e273f729ce0e1e4910af5fa74528f248936e504aa6c9d5792226dca62ce47093d5786cc745fa444596297b95ff150dd1fea53b864a94dd4daa636990ed6ca0a7a9114148916add8484da3446a0ab541c7a89cbc56a212b53658a891322248754b763a13c3fe2a4156a7d1ba3c4b53648b11378a0a6ec248e7308e9da73449324a8730da4493cd6af26c0da3c5baff8e8fa4d9dc475da6e96a82a124748eb75e21ea57a5457a22b52862a873a88dbb42a521768897aa54c51e23e5217f87cc6dea84ad60228450bd44cbb4839363e46944ad5221ac278c248a6c245da829bb211ea5a87a9f5f22a5bb0911d1b56af164919414829ccff23a7fa133923af115e285361499ca36909f46d7fc8c132af4aa0a849ea282954bc4ac8dff151211413ea55fe13b829f435a555f07095284d23e87d285361f51610ea1264e6212815ab75cab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x22000800108082000000000000000000000, 0x22a2a8a62200202000000000000000000) :=
  checkBlock 8 8 14 0x530dd3c5124a9dc569228711d5495a488569aa6ec46424ac912b43165b3923282aa61229491075325ea5295e770ea5692287112568f5364a69b78d8c1dd9e4398a0d53d5e28964856c544c91525296bd4dd4498af10ea2455ad929d2c3782b5b2333b8f52128a899789dc3d47aa462a245e28915ac50449d54a4883ba955ad929a2c2345ab76222bcf51ea91142ad8a91f3252b05a8eb2b245122d58b570ad3265a4ac75325ba82cfe12134692bc6e86ba1952245aaa10469331d3a8871e52264a245091a17d5ac57881eaa14892d3c5158ea942963a3c4eac52ae8eb74244871de86213258f8775085362ab5b273 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x22000800108002000000000000000000000, 0x22a2a8a62280202000000000000000000) :=
  checkBlock 10 9 17 0x3c4910f51ccfa22c9d1d58b2b0777ab241c2c5908dd3149d2bc3654a6e93a751165793a918a99214b050eadd096a34a53260a6ec1de222a6ea84c50d952d2d919bb4318a25a4b5baa1316ae3742be722bc739fc8c0a739b3d4a07327a2444b15c32da1c449c85b22e2a285e32f04e9dc96a2e4248d2d2be7213a77284af26a7f96c96a2e2a45453c15e211262cb4a154c5091262cac2be4696d0c3e9424494e1f59e4452d62d2c1dcaf3e94223a2fa84ea448254ae7fa854e62cfce70772a64969e23e8489ccf10a5a09fe770e678a1e3e2649d21d8a0b18aa851f3148abe43e63e3e4a526c735098b250e52967e6e9f311ab8394f13e9226f1225894a7f21c438e6455f26787f18c73528f11f267c447e7708f98d220e52e9dd4a424f12549139a9c488952454e4449527491378990ff3987352a54ee14a3fdb24e962770e652a9d16485090ee96c5447cea1ddb2f14394e863947cce41f67e2852d45c54509b222a9b374b6284d922a2860a62cfd16f197824519508a16ec543e85b3f8a50b67d3b87fcd4a52451633cc539b942947d3b98a1fcc550bc60ead19e14a40c260a3d511099235e284c14849e2504f17ace4aba5e4860f2b3a83d59e5760b0904e96b3967c55223646c94e9112229e3e508fa9b088be4a645505315072f888a949153a2c8292d8aa721e29b122635a943399fc274c5364a697a1d5a22b2337429aaf949eaf11365395e50c142c62863282cbd073f82225fa5c1ce64db3dcac10c9969c22772d37454a466ec749e9ba67a468ea0e7514aad326221399194a4895b2d0dda394a25b3f51e86978a583a8441e0aaf8a87d3d446942c529c509331d0fa7a88b2544a9163fd1cba10ea13d4de4bd07919d41ba558f8a796852cb5397a84aa2c9b4754241d5e9110e26c872465b8f8ab94e52c7cee14a3c9fcc550ab422d4e4743d5224ccb512c97889b4b42b48996c4451e2205b449829b2beae16e5e1cc2249596d2e0e6b1e2a59214a5074bc4494a4660e97cecee305153243c4fea541d5e7d12988839cfd110eeaf918a52442548d52922cf14a48a9c9c8a52462a88a265a1079d94a7714b2d1324aabde3431124754a1e2893047e11d448914fe2b2d14a60bc523a19052331512d52bc65e18448e97214b49a9c252c5422d4af1256a1877a587f2548929e7e7383a85cad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x2002000800108002000000000000000000000, 0x2022a2a8a62200202000000000000000000) :=
  checkBlock 10 9 19 0xed90a3675078a0b2d348b7305426ca444c83dc6cf16ab24255aa7c9e24b60b0f21e8d887c94889cc82cbc6c8c9245da54c6d3220a9143d8225ef11931b6a86ebc511079399aa891bacf3656e9b0ed8888da42ed4c98213705364c55b87696f4741d1b22282c3c12b3d534eaf16aabc72a364f4a198b21043549b2bf0597295eb11cac9888077968a9889b31b41cbea509c97e369b23624243d7eaf04f57b94c59c82fc7757937118a9e2630485daaf0ed9092a7b88a0a4b43954a57c860e734c882a851f36478a94679da509b2324446863c63e9541507529cc1863682a6c275da398d98a9e287568894551f12183a36a11223965a888e53c472c44286f139c7d2a5fa9422b49446368fa6c14a95398472fd162429b8d8a1c851b8387d2fc8da6cf6af6a88922caf1ec1ca9150912314d92fa1c408953a89cd044f3c8f6284893650e9b1b21223d97d4a47cd91ed3610587a731f1cb1107752a24c50f18f98a2a642d94394c728a52b4226b2774389118a6ea24628a16c974142e5354b54d9e43ba1e42136af1364ca848ab1452936cf829cd6f1d03b603214e4a945458a8619e793e87362b953218b01374c914a648c54cb956e4bc792c48711b8a9ca789f4073a5a65ca8a9e2c5569398f9212fc21d5a608958383958a44c856e735085f9ece514a485da20e7372a645a9da72b044863a1dd6a728789ca7362add5e375152028ab94809ca9ca2a40539454c71b1cc8f877a1a422429cb94f14565e50ced465014e5158dab4485da8a921405cac122a3c88d11ac51322727346b964215b1d1e28ab1456b74e543addb2ff2222bc3b61e22a87a02a5314b2242dd648a5143528474aa249d12ac572c44f61929d0faa91397fb942f9372d47c294a93b8a91e4e54dc443163626dca07996c6d211fe57936e5a581e4bec518a58b96723fc4eabe2a631ca39433cc972952951e4314c929d012a52a7b88888a5521839cd322bc9115227457c75224449b2be031b142578992263a2bd231509c9ecbe24296b14a71ece61cc7b57c3c1ccfaa1a5a22423a549b8895e26c7350b95aae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x20000002000800108002000000200000000000000, 0x202022a2a8a62200202000000000000000000) :=
  checkBlock 9 8 16 0x43d013b8b54251557adc5b8294f9848eab787a346aa44222f53fe3e9890f928e508d629ea2b63af1031612b73d4d52bd123d5f30f9e9e43d54a3543656e6aa9512364a556891314a1296245e24b4af2961ed51093654a294c5086a13aadcd62126ca94115529425987b54475096c82996ea562ab4ee870c984a2a25b3f52d2b7288aa127532443dc27a9fee529864c24790893a99262b954e3c4e58383ac5479057c54ea80b646ebc406791e22a596a1e2be3a23b391bb153c5fe2232570b95324b478c75091093962278a3e1e2776cbfd5a3d43d672912943c9c257aa40cf88cb54a4b53943e3a70b944b5315292943dea4b4969598f95f3f14f0f8ebc5aa95282879ba2d65a608d91ddda25a6eadc64a1ed5788f12dca684495c991ae5b6f1da6a95a3d86b5bc3dca0c96abc4ed988325aa3956ea51ec43b0476cc55e0a64a94f1112a3254a3260e99064a54d95290ead06c95ea52d51214b1108921d4ad92980eaaf2854a64a248d3583b4b25687d72a94eeb714e6493233ce52a52a2849914a95578950c23ba850e1caa148b563a2b4294b50592b54ac59693526aa53251d878d91594a51d95a25bab78488d0e523a54c512aa70f70708894ecf2247d7288976843e22e562a644a922234952459e62b55c321 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x2000800108002000000200000000000000, 0x2000202022a2a8a62200202000000000000000000) :=
  checkBlock 9 8 17 0x548f23fdcb110f18f92b47ccf84884b74cf7fab43fd05958ff3d488c24f18fb04192f15292d44488cac78c7e3a24425b119fc3c95b95c22948f92af17ab54788f13fc968fb09568829230960d5c1ba778482782bad55e894d878a127546887abcff39435512315e2728e5316133d3c88f98a892b4296d9529ca374d5314529bae5509ac1bb093654a568d9315ca774386c974c521c878a1729ac2e843d4a892649b315daaf0c9245db3111144854b551152854cf4375e3319d93d4e448b546aa7b119f83567ea5376571d0dd3951da682b4ae62a94c99291d03d96a9443ab42961e8d11d9fa3edd88c24628ed1b280b95254454a0c51f5cb41465822231d3951f11ac567bfe422443aa02568a12be3a19f1d7888e9d6124ed1d72d34326626784c952a587845b14a933e132515e4692226c8b2463a11af17ab560ab702ba6c9129834a448d6a90f42440857ad4a544a6c4494a3e90f3aa356e0d54dabc728f1609aa83bd46ab8424499298e509b2f95ed5212ad11a4cb14f618af139448c256f3d3c8222569ec3bb554a530f9569ea474f53654a1d4304d91d58aa50433a8a5304dd72a84d6294ad3badd0e18ae521272b248a9ca578285caa52bc285ca54b86229923ead1ea3d93123e96c743265a3cbd4af7887b72b54295152bde20c58892b4c9aae13d49ca2a6ac75cb074a9090910c596ab61272b04989577090f23af11498a9c27ad1cba3d4a13789fa62f139592d515e0a12bd4b1d3862a78c1e0b53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x2000800108002000000000000000000000, 0x202022a2a8a62200202000200000000000000) :=
  checkBlock 9 8 16 0xa514a7aa55aa1531d09e54b85327725a889ea424f578a2c14a84aa4ea0ea951011ea849d5522d516a511f3c54a4aa456e18a6ec249ca963e454922ed87bd58205f9665a27ef14b63e0f652c3cdd13b1588c744b49d87b842749e245522a4a5245e2f56a84453a489b3153c44f62a789630956a1c608ed12264bd6963d46c9077aa4672374406971b0957ace5ca1cac913a48843a5f112fcd930b76120395eb1d4a96a23a950eeb121d164f52341060bd4d93a922bf0e54a895439c23951d245ea22c4590e916cb762a0dd5b95a60c7c12245a556e60bd410197a94c55b91d56b65e2ff03d5aa6b8d8708f50a17aa46723d1320f74746cfe1eab12fd3a10750c14f548c5451d826aa0ef12f83da0e1c29d246366b087bd4d63856243d7f390912b4c18781ed1a4eb84918d8c1849849e8d53da0ef19d84f4d6589ec8a97ed51053f87b0ed324fad535a442c50746cbe3d852b641fdaaf1274ee995783c5ea57b0415f1b3947a0f69178b548d909394c247de23950f0ed9898267876abce130c6c6abc696792121750160833de28a975ab050f6bf4d84f3c484ab43c5eac107709d3bc754a11711709393c5ead51c2528a11326a9caa7488a515add12152864b75c31b1213e4bf528d570c3c384892fd4a1925d5698309308e121ebf484919c86abd4991926aa44356425fa95e33b04a51578d2e5e424a08c5324b5394f5a5c6cf13c8304eaf1424c95fbfc0c95fb55420589de227b22ad54e81393db24d6d51e43cb04a14887b20e3d94a7710f21f157689cc3d150eaf1385aabf4cabe8663 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x220000800188002000000000000000000000, 0x222a2a8a62200000000000000000000000) :=
  checkBlock 7 8 13 0x22aa13a4888c94456e56b746e8e91d22ef438acb63a232649ba32652a14748e86f649cb3b70c1c4ed2d4563a47427592894dbf46e8dd4d8a0b549d4643654647daadd488d5374488916ece43cad55a8e84dab4912d592f923e889922d43662aad1c2c515a44592fda08ad324fd8c864c1c26ca2ad136499921dd6a1dd524451f4badc379113f8ee274a64d92b244f93951d49a65baff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x20000800188002000000000000000000000, 0x20222a2a8a62200000000000000000000000) :=
  checkBlock 10 9 18 0x14711f2855a88983271d272853b95822943fa44a4a6c7e9f55b4b24c1b31939864bf5398fa56097628f960c2447cfa4dbf67e48c27254bf498b7424e1272c168e9184c6130548e3f631ea445fa47dba1f6461626ac44f50e56aa4e0b27b594c569823748a9d323728dd7c92d1822352d37522d57a8b1c7d1d4c4396228ebd4255aa6093915aa0b749fc8c47d5a729934b7f9cc7c927a0a5a1acc90ea3e53a6320e9625a499eae5056d44f93b9ea53399f5fb4303953a6aba6321fe0a1367f091609fa7aa0e4e12d299dc9da5c6aa4c8a8ad324dd849234742052374ab4c97ea6c8aa12e11234d82847d31a6d5a6487d424f572c9cb6048ba4c982b943160a41464cb55a15248c1583092829692d1fc498753e6721d552773e8ad1066495b4123ea7152e94dbf6c72f1354e69ea18ff193094543bc8c49cacb60a71fc7717e5a3f453ba4d591a875b398f54444184c93a7d5684e9dd2d649eafd20a7fc5496a220d23b9cc50b848abfd114c882a22690ee8d2c55a415234458226b2120a889cd5b455aae5a58ad1436ebd420d5aa10a8a0d920be831624455a6a9bdcb4b24c2f9234c9424ac7f498649c5ea08aa85aae57096c7a8a756906425921ab0524c53c44f5729ce4f07062ba4e10d9306824765af5908c1111366467907724c4452a3a9aa9b3cce4445234168e7f86e9d47f936ad8f9cc474c93c982a97e9114bd1f16a15a52cbe2247df2dd054d1d1a959f225c49aa65f058484893683049c260a918d9049bf4fa4d9e4911fa6e9867220a7e9bc775492120b094bd8c4162a09724cfa7526c468c54ca0c4c87d4d92ead0793e95a74b25fa3848fbe505849ce7e1118392d305eb2125635436672ff3e67e3d65a25c4d8e641a45831509b398739c8d906cba5367ad1d0625c46932731051d5d29b0ee7d5680693aba55a9b64bf696b7129444c508d62c161241c7d126a125a82b15ea0a6c167e1ea952c496a65fa7d096bd523908fa24e2a598e8426226906f4e81be0e9d4b5c225e74c14314dd18a9d93b861290a84d903651a6aca4e1968a1275ba53d2f8e88ec544f4bc82a232795bd5061aa9492d8ebd470a3a829f225b2914b1d374f97ac541bb271024e63b2d7ab641c32d4e8389ea8d8294a4144ebe5bb094882963e6ca220d948ba47d11a3ea85065f12a365223a47d22a4249d48a85066f0c629a5d5a1ba6b204a39cc3d65e83095244fa256f541cdd13d124141c307415424b5eb35444839fa889b323419112528ebd491b64e65f0e614d8ac167e142812943a511829fa7a9a482ac422aa182b56966f0fd4bc93364949c2529baf5a88f592a5dcaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x20000800508002000000000000000000000, 0x222a2a8ae2200000000000000000000000) :=
  checkBlock 10 8 19 0x275eaa5122c114b431fa11af13f5f226d8252cc424ee582843e626d276508be57c8c324fa7a952897e8a3028e465aabdfb313d4899ea0eb11ba3a44888941cc9272a291d96b7552f53e63641c14a6ed1dea7c8f993a0e8b07d649ba829f2af789ca057d1dba83bd4049cedbb397ca2223b2d375eb1b152464a120e52cedf30f3953a074d160e9d15e7aa36a9395621ea3d65a3e4f58da4423b2d7aa7443df2c1182e5093285167c9ca4d8569930743d4a23a46a85eaf153ca42c75d5a93b24b4113a4ed22dd9c82bd3a48b743752237494cb5931b7aa0a04b5131d416b6f51ea4e84ecd56a27582f98781ce7e244b73c9471d4a416e913265a6e982f53e40e6b79f8897a891325f2931239fa5e96982a7788a72c4988dd888dd3060a13a57b74f115f239c8a741413d129194ef18e9d48e9f24e96253c3c4d84ea6d1213a4f4383ca243c56a4ebe51b09d3e90e57b7526c97ec7c8f95e3950f25687ca446cafa0c7411d6ec6d26b705b20c8b49d4296cbe0e50495bc421d428309d50828d0687a851f3e843d394c9527507da3a0d5f23112548b12a526264892a5422a55e9188b2bc24d5ea97884ec7e1f1d7e81bb1d509ca6f057a449922ca1ab88b97d1c48a9c0a3369f532438a1728184faa13851628d2357ac4b70e6184b52463a4bcb1245ca22c244fa1f52d98cac5888b2bd32488af54c74e5368af6ea4e0a2d5410a34ec8c09191ce53aad1231acaf29eca48cb78fc3df31507d78a2206d43bc60a112f146dea15e609eaf1060860cc55341888c182a46fd02855f237e87d2bc50be4f578ce4304f515f07788f13d51148c83c15fb2b3a8a12bd110938abe4609f2f522a247157e8c17acac2862a11ac1182f5788873d42a6831113136983050b714ca32a55f237ed1d060e65485490689a38af8abf4152f58d9fa8fa2b2d04452a4e91649946af7ec8c48cbe2a62b058e878c1410ea17893af9568c13f494a8a9ebc452cb415d121f4be5396e14a530ba52d0c52a8c1e4a6b743c7c5186b5b8f13054a70a843c82f9d4a53989da4657253474593a438531465f1465b9ad06af09ca0e892963a60a0a7cbd61ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x20000810108002000000000000000000000, 0x222a2a8ee2200000000000000000000000) :=
  checkBlock 8 8 16 0x64b7487b1487c54589218f872bfc415ca4ea367f85943c3eb9543078a92110696a742861e88a5ae562a647a92d0ee97bd53a5884e98a58c268e25aa13d4a50f56ea3a7292f474f91f2f58aa742748ab95427aac421e96a24792547ca0d42416224549d25ae51cb2f7ab14d6374a53d42c4dac525a3d642374c52762b1d1ea3d48ea74a58aa444560a91b9526a310695a3a8384e63ef9878848a924e2a958287c89d8790564c7d155a8894550541c82c748a8a0c6d268325a2752d22b1d8fc3d8ae9096aa5ea6ea1225448a9450b762a0f525552dd0b5116dd84a371f25a82906106b548c552611283c249690790a2b1d242848a1142f524e2a830a13d6ba284f58e9093d4b596c3d8ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x20000800118002000000000000000000000, 0x222a2b8ee2200000000000000000000000) :=
  checkBlock 8 9 18 0xe91096eab423671838529ca6ec15323d42861254b756e93078922f53756e748b702bcf134a6ce21e49722d6eb5265fa0fafd1f24ec579398e9328927257a3af907729a5dfae912e025ca72343e3a97bf50912f7ea12f9438f9097c8c977ec7536ad4e825c7ca46b51c5fae904e9f49b7ea64788a95792e16afd3e4f5484973c5168dadd271f0a5394fd4c8732955a14a7293a990732452a4eba410952a2cb274ab652224829fa9909b2456ae908125d36458459dd4aad8fa9c12eb57e83e4978f857c7c975abf4e57483e5163e447d42fd4e9f43f5094e9233e64e4443f4a71f4ba1d5ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x20010800108002000000000000000000000, 0x222a2b8ef2200000000000000000000000) :=
  checkBlock 10 9 19 0x996e8dd2de1228cb778c7c11f92a65bad91e20fa9d315fa16b1531491bf5d207d4e9316cb75153153209d8a94eb53d4f10f1468fa57a127ab158218a50adc234dd5ba8c4e862a849d1c582454c54c9fc3c58a275b20994e8af6cb75158da4c4da9d0613a1d29d8aad48aa82f514611f9a91f92a65b2dd48ce41b24ece5469789f9429d7486ca2a1f58a9907d8f83cce58a41a8cb77e8abcbce90b79f96a0f2991465b96a872bd8afd829ba8ca360af92b75052951511a2bd4aa323e5a848c7d15498a53f5b2b778c743663a94839bd462bf46294a990dee908362a2a6cb04ae09d9498ae901bcaf40a74a58a8f55898aa30a4a062a2958a6cb04d6264e93054e46c1473d4750206544a34b59abf4e98f84a58b0718afd1fa62a6447c9cb166a9ea0a7e96ac19d89d31418b3b47cfa57a6422d8a18a4ec7ca623efd043a763e50c5686e915e8aa0a4d5157e88f9b31510efda1b0414f3b6295f07043a755e0a18b67d8aa74c52944e9fa12d436294a878fa8e460d6b514a7e8fd21cf55ac7c0998ed0d4ad9073294af2847d1ea832b94f27294d4cd60993e912538fb156f0f00aa7d8aac4ee0ee4750f436c9d20dea14444553a4ecfa08b3ec554288ac421c7320d42c508b0878896e24add4750f4554a59a187ea2b431e26e94391dbd421e48328697a1d8ad92b84eca47f94315094a2af150a22c51fe97887294f1628dd0e6f1a1b64fe244244a52ba2ca30791f58a4e9629716a919ba5883c982519cc9d2d52f3fc5a85b8a8a3788a37ec8d8a212609fa5b9fe519cc315fa87852bc452b1697236ca1cab8a50b13150f235188721eb127691942d90ff2dca3399093c54a43b16b216e731464e96a87288204b69d0a391891c550550ac414c7328c871fa27547232db14fa5f123374919f53a1468ec55091fa82a2a7d588ff1fe730399467fbf4f14550e4554b236c9dc25f234e9152447322a21d6e97c8db29b8f811691296d61e287dac78cbd1b0e6fdac88ea2a9b1cca31f04dbf51b8fa2ae908b52b144ec6ca2aff398b5455224548f9b2f152d0d4ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x20080800108002000000000000000000000, 0x223a2b8ef2200000000000000000000000) :=
  checkBlock 9 8 17 0x1b2b730682f53a47a9d31b252415293a4c1629b2f11d24bc29a8697b062a3a43768222e5e4bd1ac1788b1098d5e83430d9262c5a09155894ca08dd82845d050578cbdfa038a35d2b52460fb15a089941c4cadd1a0fb4114f2358bf43068278bd43d6528aa22264f56c89b2648a9f65e3c47ab651add9c8f51d3214143a56214788d044467f056287a862d6e63412822de466ecd46ec45b2fd0c1a09d23653f97894b160ef1959d413a6b1627d13ac57e878b15051622c48d6cbf5d228e46bf49d05f0e6897ea368ab1424e2a5048d6c93add4c83f4dd46b6482b1415edd1de36935ba0c3646ca2cdd27a6ebc46e9eb1b9793d1154c982dd348dd4144594ef13651a910273234a93b1f365fa088aa4bb21364fd0d990a7f2320e4bc158a0c5a0b64dd4145281deae56d576cc6dba41e0a91c5424cb129d2a6c98a12f2591aa1c7c62b66468c8932c48d3160afd07ec56ae15edd414a525f158f8a56cbc5320fd4158a0e68dd046e94af16c9ac78a0a08ba0c54a09b2f1abc7c628c56c84492e7909b3aabce62551622afd15b8ab7636935bc744f4c57e853bc44e8fd589f494ba4ee18afd888305fac53c448562788f1629431f4275fab18a9fd42484305158284ca74b1a96e9919bafd12f5388d2858af18f82b72374c8423e4bba4ea52bc41d341909e2c52722c516979828dc544b9828c9e23a4c1139589438ec7c50cd239a9e46fd0fe117471fc83a191522a7f508fd454b1c748d93b3d8fb75b2ad20a126d93c5058e9234156218af141449c8cba4a4d9454b79394565e83a4c8ac1424caf8a847285b2dd050cbd1d8a94ef14c8771fa8a9bad918a4e963471e2286d96e9fc52a22629b2a75690531529246d918a13248b75b32f0d63f8dd6ca3582e5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x20000800108002000000000000000000000, 0x22ba2b8ef2200000000000000000000000) :=
  checkBlock 9 10 17 0x848dd7e9d46e86e9eaa09d63e931ea2a67325e122b4306824e647472471f7eb142358a15aa51d5ba1828d2a491ab444932c57eb647492b256992b4e915ac1ab8af15aa18388e96c56c7c374a5608749f55aa197883a949596f090fa4454674b94425ba52850a8c992dd223a4fd8ec7c3f5072dc4c81f6aea38490745cbe56419292a454adc7e96e54d2f83a64e98e9071095094a4c89f9bd2f83a8c55e569792ee972c552629472b04568ad4b8f5608f54454a5311f568ad2652e444ad5285fa56a523e74ab4e560d5c455232963a72899295265fcbc788284e697a5aa58a9eb0753843d5e7295b150a974a4615e9923e5088357ba62a07d3962ae92b6ae8388d454a91fa84a2a7d5197c43d32232fd4255a5a849a8d0e1ca9922aa3579b4569267aa5d622dcc10933a56e60bc4264b7988da26582fd0af299464c96e2c4426222c55ea308d849e249a2ab7368a13d4af2fc1b5424caa58283107494e9305e20d66d29452adce910ec184822ca697b04e90972848d60bc4126b74b8bf60a0efd3a89328c8aadc284a3439097a95ec141cac51932292a974825a51ba52a09651aa4734c8a34395e5f0a32d926977ec741f63e969296084b96c5192e74a1dfa11a7d1d23e94b1f07943a85e247c2358252c44469a452a8612ad0a55698251c51e831f5196e2a657a465311f2e89f9b5153068e91a8c3c932b77e87d4b412e5f3e96e12e530a991a8cb743c7c60abdd213b3ecb4a12bcf583c3d8b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x200000800108002200000000000000000000, 0x2222a2a8a62200000000000000000000000) :=
  checkBlock 10 10 18 0xf935417d1217d3a2c5aa0fa3b91d87d4ddaf509d72901274ed9694222a3e65e9d2c5eae11233b61e364895b86e92a6a9632345abc7a8274faf5379b24582453a12af5769bcb70d57c9da528c5285c3232f837c9c37b54458dee15f90c3d58a6ca0223a955788a9b309314404d945512a51626289ca2b532f887b1501b1bd423b294552225af512d44a96024744b5ea52c065f2721e43d12272879b29d488d9106c509d316728ec56be22a80a256eaf7c824f0143ce5889b2a52868391d2a6021298a95293c1d116e89cc74272973c9f25492c2a6a65f87bd422495878f94890f3f487922f9afa020f962c3d1d2950110680a556eaf768a104ec4602a5115489fa80abc6e8c57e9f2222c52728ea227cbb61e2450f80bd5aa49c4258aa10c580cb4455ba80c442746296e3165f0196844c544a51d83bb5ba1f301041e735b8ea22ed87bd48787aa7487b14ed1f315af85292d62a2476a1e8ea026aa556eaf709ac1faf98481ba892f9114b8eed5222ed11221e5b97e96406724bbe5ea245011de4e0f587bb41fa3d44835bd50948be487a02405da202956a8917cadd5f1f11d122f57687ac05aa1cb0908f0754dc209e455c2bf0a97a9c248adc3ea5c960359f52e4dc62b84d52cc740f9969f5ea2469d3b44eb554a25c771aa4e92a2758b2370c045291a20283cb5ea13b153d5c20de7d7685f913016aa464e17e204fd1e52a384d522a1e58af92cc746a89d1aa18c6b8a9f5f29111d22a3e4b13564e315c2532fe470157a4c3e66e4bdba06f49856be4ed93c1c6a92d3663b011157ca53094883e912504889114b4d98ecdc769c64f0107d3163a09693365ba8cc254a274c50e53154228632474a16ec241ba91474e550c1c2568614a933e84ccb47962c05c2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x200000800108002002000000000000000000, 0x2222a2a8a62200200000000000000000000) :=
  checkBlock 10 8 16 0x38433ced809929509ca4f29202c57c915315c209d6ea4f29454c57fafc7a9926289c9f5dab10dd7f854a2b1123462ac4f93b506808a964bf4425c2192fd3851116af94d90722af9578792749112b8c9844d8d97696b390b53e9c248a5dfe15e4dc748a8c54560e88b8444854bb4c583bfc7292d7ea22475c213b37849fecf2e8f9192fd08d48895455c2ed1c257b14e2e91213a59e23ae92c5da13ac51ca39562ed0af5f9d3157084ab94c5162ed3245482a6424aa959e0a991a22af18b2d76c742a52a5f8c539562e18088a912ed07f9383cba63acf0750ea958e8a964abdfa15e62ac462ba47e870b164e18b1d3862abf7c867c744762a90a941fdb23f5012948354b143f64e2c62a4b89709e4a9d2cfb18b13a493a2a7d244a5a1b947c8a593a722951d0fab13e62a294c5a0afc4e45f9624ac062a15eb176c64404526026cc754a475fa15eb17691d0f20d31d6cc058a4f4909a4e92032f13d67a2a484e96cc7418a7725cd2b172c8c8a9225488b1b4a94a83e53a6cce4978d92463b155fb75fe9908d6288a8c24bc44cf3856a384af548b50579d5da5ac04c5152fd16a2bd524bbfcf209e1762a374f55492eff0dd0d6cf16ac98481e6b6359dc35a5dfe7d1ea910a16e9155aa6e5e11a79244404e15a9da6120e809ff390f53b51a6e8692456aa90a92d4d69790836c440ee6d11d41ad62a1ba91c750154bfc4743965276a3e7ace47ac55fe7d06980915375411079dc74961ca697fb8412c7520e2a39427bb5393c90122270913155aa6c2a51534a72455da1a5068083a9066d14135906890a9768ff3d47f9eb3d8ab763aaf4aadc2a4bf9884e4b29d6e870c55f212d74921529ea1528ac75c34f0294e14e92e61162a9948a576cec709ea1c31d324e5588e5454949bd7f271ba938835489d2a58a274911d2a97691d2dce98aabe0e222e1192f50917a86b47ca9a4662d3d157092c8f8e19c92f2fe2a9b23a7c8396aabf4f646678a5554c59785a93a76a96228f85557e9d7ac9c454da7c94a4553907d5892a5fc9e46af8085d25c890ba44c9c7d0894a8f23f891c04ed224278fecf3e4a19392f2fe2a20c76c74c954a6c3b501918b12025f8c92fd626d939f26e8b12662a1b4dd54abdfad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x200000800108002000020000000000000000, 0x2222a2a8a62200202000000000000000000) :=
  checkBlock 9 9 17 0x94a026c87aac49b2fe2af9027a4ef580b244d9ead51aa4aa021dca12a5273a43ec0474c553a1dca13d5624050949d1562b843887a9faed113016a901202d50d57a95eed608879843d51ad912aed4056e1b2649da911aa5b86aafe723b47cb064e16ef93b62a202c93b45bb5552f51ea12a5897ef5054bd677113d8a17482e8693d97daa3d44558aa15bb842c5aa1929d3d87eba48e20484ca46a8f7150b13a5aa60bb4be0fd629aa2a5da955babea61c33d3b441d0f7096aa920260c9c13ce25bbfc6a8e13d8c13548e13a50c449e05d709da6aa556e475feafa19ac608f5245aa5787ac04d90f993a0eed0d51e9533d3c8f5384af58860932f93848a8f537936d55f90906ac1e52b11357c9c288b14d91fa0a97a95eb115ee983bb67622a94837a22f580be44d8fd183017ab5474a02445016ab865e41c275fa2d4c5749c4455ca1523c9ca69284d962a32649ba991622c62a3b501838b17c9baad7f9fc6a9928a87ab649a97efd2d4315d22d55a611ba5a95b270f5588d7157f8f9324d522aa11823e4c91a4a16abd43a5fed9488e52d4d50993c9aa374d53d5153657f310ff9ea2a6a9150f660bb4d53b8ff6cba536a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x200000800108002000000000000000000000, 0x2222a2a8a62200202020000000000000000) :=
  checkBlock 10 8 18 0x222e1809facf0f5769c26a9625f84ac044ab84b167c9c6a9da202e13d9154589d1aa95244d6354ed1626a9113db863e1ab1d0c57087a95ddb0f1da43ced3245fa44d61da7095e3e7ba9abc47df253857a3f5b29d62294769fa2b4b59e9e43f4e529622578ad1227b6ca547e85d7296a47dc23e95eb11ca5a9fa47cfa6c9c257ba68208ea74def53647b1dc6b1b2a75f91f14e309ec5794e8b1018e9ca245ea6f05a9a4a5889ca404b17aa5d9213a489ec35888c7ca73d8af133414743d52e489ee7a9508b6c94ebf6ebfc3f5016a84dc05096787ebd5010c14e923392128098426c9d88c5484a5c474c124409160cb5eb017c9013f59e137011364baddc23f488a3e7ac05ab2f35864bd48f9da67a02e11da3d6033923e41ccf224e1768ed1c24dbe60225af933cd997c9c469424e95e1dcaf1f2a74d9842b4e13ba5cf2142c916a64bd44750f4cabc4b90f4c8285cb07405aae158850c1c8e8ed2d48ea5d157ca6c87992455324884ebe536af11d83a2220e9d2d61e64b8470c25d24446abd4af0d53852f3b202cf16eff09aa226b7a9274459e193310b5adcd5fe444f52bc4b8973594f3b33c225b27289d2b5925abfe7a791013b69e1dc6b57825e3f0f11d649c3093f676091809fb1d3859f210879927d7a83b61f3b33dc20ed3ba648b57ac40cf455426cc75224b447e770f037a85aa5a9da91325c21fa7b19222c9176c1cc15791f07f25d5a52c97728b53e9c257d047e8c215eed474e59c89d2b52ec97fba686631c25783b98e86088c05aa7ca9496a22e10e1808a9454f612a58a4f013e516af299151aa64bf5014d9271c22025b4d93a1164ba247c9c2772bcb42fcb145849dda0ee45c9daa6082c98ad570c040774ab54c95491622e4efd2babc2449b7c891069475d29b2bc4e5d2254dd57a2dfed91fe508e1080c75363e5c29d968f91da9b06924532396728abfdb21fe9922c364f29b578b10e13c9d32d22a3b936a10f21aa9958abcae630f94e874bf501769c2628c5349152c4315aa115489bd7e8b22a9b508e914af908a94cf64583d96f3105f8eba536ff6c90eb63742b5fa9498b3b28456b643e4ff0f98aa84569f276b64de324ff2847fb65169103564f01202ff2e8a1444d94a89d0d2910ff4e9dc7b5fa9447511354d9809fe3f6621da8abe42b5b23b92eff74a6d4e12a909d28b12aa5072c64e950b849684ac44d952879254d54d8d925a889b22a64214d2aa52226ca6e3a2c52d18b1170c04989d2fd07946a3a45470b9562464fd9d83c9d349508991a44d8ee8d0a9909d31d15ab16cbfd9f23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x810108002000000000000000000000, 0x22222a2a8a62200000000000000000000000) :=
  checkBlock 9 9 14 0x37623556a99e62c1c525116784adaa97a0e79629db0523e5b896a0d2b2a31d6a8a98889912b96a0c96a3e91475d213d48addfe0fa126d515e8fa7672911466296e74c75f218b2f13a2658aa30679f56a62adc116955b9aa13a997fc7c315463156e1326d2d491275aaaf0a5314da5a85b8f6a52d55225a8fa24992a53b1180c54454f65883dc44a328a0f68d96ba5da1214cb544b56ae9628c52dc4e96a2751562ba42fe2a6288aba63ed57c896bb4c525a57a8cb709d57b5447cf6275ab118084ec044a62257b141d29d8895eed23a769114ea9e0f0f149678a6b3e5e0f651bb4cf8884cac44554288b3daa1431522ab71edfe4650f24a3156f2d162495465b82c62a6d275aaaf0c515cf65ba5e275ab118091121e2750f57893a76230108295c2c64e934c856e72af4449351bb44aa5e5891124d46908a1444508e688926d593b3e0ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x80800108002000000000000000000000, 0x22222a2b8a62200000000000000000000000) :=
  checkBlock 10 9 17 0x1e47318a7498213ac58a8629e4e978a9c9090746a2a8e9622de9e0d2531d34323a46ade7ecf03f60a72b148620a8cbf54e0c92b632fd3959e20b6f20a0f70541dfaa71fa7894b83b3cef3b0b78a9623f4f11ba8a98ac13a54e0f2e50f241e0ac12dca5ba4748992b60e5ba0d9ea128620cc90e54e9edfa454c56088ec044a912c55b915043d0e2ac111539602b705fb96027696307072afcb13d9073247b7e83ac848091576afcc5608c526d6e43adabc22a62cbd063c43abf47698b27838255ca7eabc58c54404c5a4a2b2f105314ed3f4af2749099e809da58b964f074c90716a4158a8ebc441cea4bd0741bf48ea0ee57484b8a6a359f050cf46a021056795e593a56a33dba62bc44f4ea4748367bf420e7e5251627a953155f151214be2a19e8d82939292993144aa0a285d21d299a4b3e3ae55ba4c9e955979012843d9f258a755a40407d49ad50e5692a8b1ba80a0aaf5b81db39a5a1d2f609391332f26212a589f6724152f058d6d2b416de7b12a97a0ab70f65b83d96f4550e72e98e9d48e83ecbcb78c82de6125e3b4523b397494b09d43c55f2ad0acd14438e99296b398e85a8ee9d2a25793a7b2de32c97e89cba4ad304a718ca09fa15b393f63a7c94c7e95a609d343202254ad2954e4e4fd959ec4168a0ea64bf482ba6a20ea64bf41dd4ead314f20ea64bf4ad064a955a1a5d2a7459154e50160cbc14d0e0cf4052a5694d163b8af4983c9d28931493b78c9a596f2a48ea4c56e3acf31501b1adde31f056bf632314dd0a149b944bcb18f94e728394f2690a157ac49ca4ebf4cbf4a1853c9ca294a53bc65e10f592c5faad15a629457883aa748cab53914e67cfdfa4ad3f25f211433972ba433cc29c89f9d4142754d50edd295e215a72cbc459ca9c8cf9fba5fa29b0116f33dd280ab41cdd2c5132528cf50b9642b78e8dd314e51063163afd0419b4915399e254870a6b1459434bdcaad1ca2e8a139472b150eb72422731f4852f438ed374c55fb062ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x80010800a000000000000000000000, 0x2222aa2b8a62200000000000000000000000) :=
  checkBlock 10 9 17 0xa56cc0421cea4762a256026c820d12a32558afd090a8cc19385fc75010bf3d94623aa323ab10f6bfad926e583890c9d311161cb434c6420cb6b41d7f1d07d49ac454932c113d5493a588589f676628e5988c52fc41ac63a7b21e2830f449b23d8225ca3ecc44192680c9d62364728c59c9b2891ca1cb391cd153ea663aa37ebb45aa02888ed2c42657e58a4e0e13a87404bf090c9d1d4cbb41069d3dac5fac907d4a888a7412b2b78b142fe5256cbf72bb44ade2769ca1ca9531472afe4e938389528c54c543d9468aa741075fb25154e98217f1d4853110f51a2a49c935f9f5322552154bb43c8794e9391e52a10620e1e83a5552c50e53d83695d1f4a851d1c50cae15e8e83c9c8ec551614654d1d0620c299b4a324f0749ac5fa22c9b08b1dc9d51d1c3b8a19dd2a4882da55164d95c4a8fa22a7d41ca6554c55f9369305f3c8734c83e9e49d64862d74a1c9e9225499051c7d326498a5a9cca1a2262c9dfa17e998a87914a9347de31d80b543e88a9e2b741c47d325ab563a15d1f41ca304cbf4fa444fd4ed318f9edda1076aa54354e53da0e992847287b0fa8b03ea2cd2836aa8d62152a5202a314a5a9428b1fa15d1f41daa5b86951a54306521ed523543491d50962a31ee8e83629110dd4cbf403ec767e939b4dd2bb549d8d51fc1c23b013949129899294915fa8c489153163a106b531478a5441aa5aab749c144e488c762a13a4d9d476b25fa18b0f050a8e3b1509d31546808c54057ed51922dc5a9ab3187bf43b501315461dc7b5888b1ed7f07ad80d58094e0a58a2c3f57e9b2223b8fd5f8779f84554b113f4d5879ec3cadcae1370f272648fd3561f31087c44fd26cf63f44891524512530a67ea1d46294b53156f1d8f8833241d5fa9909182a2ad50c57ec1c80883a951222b3941cfd3ea8c4c9055aadd26f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x800108002400000000000000000000, 0x2222aa2b8a62208000000000000000000000) :=
  checkBlock 9 9 16 0x2b42554e23e92ca4a962b5414e952fdaa04ac3de28eb558a25311024e3290a22734a8499cd46e5064a54a172bc59e232e524c475caa313a12689465cabf76c1c49a2208b3960e93364569db116799220e8aa4c8ac45aa0d54e84ea650706948b54b549d242b5932d15216ea909545a659e265496ac5422cb73265a25b2f4944cb249fb563ef125a4bc22c912eadca32b59ed98ec048a8d94561e11578b14ed14387a2a4891550b655a43c4565f2760848c74c501ee3f114963ad95b83c58b0f087889b249c9c4e89907732a5b112b62a455e22032f49424e62995268f8ad8ac45b31d51896b549d30450e1e4463b155fbe412b78b14ed3d8a70ad78b149346887c1df233ced222e5072a352d6798af11923e58b0f98896cbc629da538c533d421532f43cf919ec996c1c53a2a2031534854bb4c54691597c464e47c54b3cc503e98b0196843c552d8fcbc6291f78c9480c1e3b05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x800108002000000000000000000000, 0x2222aa2b8a62208400000000000000000000) :=
  checkBlock 10 11 18 0x11f3646cb144fcc57ec0450c1d63e9689d6c94c749b2ad0568d454b16222c43a93a56ba5b2162ad8f9ec4e63e88883395120fa44b15526c86287956c7c93365d2a37ebb41ec1553aad044add6a25ca94ec7c2749374bb5fa0b590ab432849add6afd80b243153a27426b1f4eb24c520dfa27414d2d4e9431511f4b53a145879068aa74c53dbf5d20d97ec444b93b150e6274a70f20cad88a9e2538fcbc399e24b93a7b5683155b112847e84e55a9d31542455b35b21e274c58a89d3f40aa511953a62c54f1459156cc7c5893a1429d1e58a93518b51155aa4c26a8d28515569bad91fa22aa1235b2c55bbe4454a30957ea02728818aadd261cae911f7eab48f8fd569caa35892f2b48aadc2a62ae913f455d227f1f4edf2fd62c1425a50b54d93b61e25f1522acf354ed8083059ea10b5a5ecf50872a2a7d22ca34bd26d5828968aab55270503e93ad5499f3010c99686f4986ab9542cf3b60e13f1e63ed53641da8728d5a16aad28e727484e53aa32dcad15a10e932853ae98aa32f912d0419272d3994293b959f070d95696a1b2ad67867c848ac7daa76c048a9075387495a4860e0c2834556e0839098474c5546a147d9e16e4cc840e6b767c1d25064b3dcae92928f86ea84d222a729f48329d3247d92d549c163a91076b646a9dae513a12a6a9ecb7285063643d9aaed72c45fa324274b57ebe61e1e31f1fa12a7b3c895968dd60a9c7e84cbf5213dbb44a9821fa789832f395aa3f472bc56ecf828c14447e95a6098c4ca4c415aa1ab0125276cc6226c94c19e889b3197e8d502ba4daa7d8089312d2ca9ca115a60931888d550b3e0b2f939052643c8d94387c9e487a74c6ad07d7e8e58887ea027ca0b1f5690520a7ec7d116a84162a7887ccfdfb1f13ad97494c368957e9ba192fd27e96a2b0574847dfa1dd4ec908fbf53a0f31f22ae9539b2f92026ca2247ce97eb3d5a454a7242cf405111638fa5afd6acbc4b4829f27889d324697e8f915943bf5053a61f1f1da6483a61e9d7ca03111dad92191f3b47e8ed969cb11364e67b1fa78874bf526354f927e4165a72a4e2a25a7d25f1f8087c9d2ad374e56c847c974aa42465d2fd1268f91556942255930567ade3a9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x2000810108000200000000000000000000, 0x22a2a8a62202000000000000000000000) :=
  checkBlock 9 8 16 0x43a274914e62cb4f507ad452d548c59089584c9442a2a729eb070e55885d4b51543d52d50a97698a6a81f33943b147cb555e21cd5396222bc54a1c8ea4ab17a818a7b424e6930b142b946292a42a12af18a549732d1aaf5829e425a261334924cf55888e97c8ec844ae4a6a92584c14478254be7b1ea42a94d623d6217c6aa22874494f0f54a3437932454e54983951b1367849bd433e2a4991ad554819d3a8105d628729dc674ea1d5e1254158a4ec246293a7ac5484a0a1b62a1128a93d398eb9562a1050d6e2a848d522a93284f53386acb4cf284f5226424e643a4e3a3d48533ca70ee9308553a344391549a85221ea0dea521e5aed1db1b11d969ea53b561e242934742751588c3d72dd033a1ec54697221444c84429da53c5532028e6b9697d0a7a8ee0d68557c3d4a3b435626a714a8a8244eea584b14de14a29499768853546acb5114481bcee429ea912131d4058a5f0354a54494f2d4286ea9ced14a6a9ae221aca7455ea9b076a246b52856d4a9122c8562abcf64850922a097158e9090dd45c5523131aa6286d8e8c5426020d6a51151a4d6c548abd26bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x2004800108000200000000000000000000, 0x22a2b8a62202000000000000000000000) :=
  checkBlock 9 8 16 0x12948afcdd20b0f0915c97e8285fd7c2a5ba874154aed0d98e844a1dca2bc8787895c260ab111a8e9f219d1d162e59b88d11b1d7888d9e31d395ba535094746288d489158ecb412644a55026294a1134499d1d42462b951af123a72b7652474c518a316128a9cb371434563a0c14094ad972b742048aa948d9b8de244e5a5bc41ba6523512629630f4385765e928c548a1f0918a47e028ea1ef182adc8e8639c9823e4c19689cca57e475ba4b457ce452b045b87694a89284c5549622a422622dd2858287073549f280c161e1531d4042450143d8a6098c529124b50143d8a8706907333a5aa99892b43d8305054d44ce2fd16244dd0956e85fa4d4b1d968bf2855f2978b542dc8eac62a2461221c43ac4c17288118a3e62a8e88d205b2235cab79681f5235d8288ac7438942848d94b50952b95ba23426c8d48a0226dca1caa58a82848996cde3a39416d37378fadc82880ce5aa52939404e5212a5968e58ab05e2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x3000800108000200000000000000000000, 0x22e2b8a62202000000000000000000000) :=
  checkBlock 8 8 15 0x12f82afcdd1e282c3c234f162ab4339ca568438fa67394ad8a9152b6324444958a5698462a4b3918aa9878470af4750f52953252b60ab12324ae0a21cd96e88746462bc4dd09162c14de039cac3ba1d8aa1129629caf125211b29294878e91572b741cdba4a854a34e558857cad1d62c166e136dd0a157b1414d8a72962870529cd8b0587adc464e55698a394c52b60a23aa96e88aab4c511d529cb1902daa51a0e654a363e20543050c15292b2458a72bc41cd152a55addaf888a7278d8c9cd5d1b44c1caa18ca0a2dd116ecfcde072a84dd8d9822356e2352247d113654a5f14a5498230453569cc1431195a662232b47856b74a68714a2956e415820c28d374a156a6e6ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x2000800108000200000000000000000000, 0x122e2b8a62202000000000000000000000) :=
  checkBlock 10 10 19 0x132ed1e25087d1ed7ed5095769e22fc968faf16aabc25aa58293a1b2b76e905137152bc2a4bf96842cb55ef16a860a465fb54b70936ea2a5f860c7c9378848d6edd6ca94829e20faf16aabccf2b0445baa5415f21e24155ec53756e09d214a946c44dd13a2647b5f9e2af6ac3c4156e11b053746c9ba46a959e04ea657e87be42fd5f0517e11a67069679325b97f2d528c51267d57bc5aa2469b15e8ac140938aa6572dd76a441bab92bcc62a50e17e931155695e2757e631522b4a96ea1d4a2bca9234dd1392a61e1f5b226c8789d88a0eaf8aafd3215eed1da48db221e39622ed3650e8d0932be0f05095c8d1572a0a3144590243b955ea158846b94dd0a57894226c4da95bb29078a354a14a8d142b124cf17288d2858a0ee235428924c5092352b65ba87062b951a5088708932a95e23c49322a789ca4d94ad96ea642e8e648d523162a7888aac5ca25763293233951583a4b055b8f12dcbf47c05fb14be99378bf3c4dd3d96e7717e374e6931124156e6ea8449849aa4b76e8275da789272d4457ea51ca454e52c60a8c854a4c5495b156e823ca15491256cb5e2374c52747894a6ec7c54942225bb1187a1c788a71132d22b116e88950896a649d294969ed7e9b1231ee1e0e5589328296f2320b155089d48539123155f83d832a652921d4a9300f5327b3292aa778abdaa08d349b2a928446942ad0e6364a12fadc1e26996a2208d39bc42355a7891954b75b2a50dd5b9125898a414d956878ce4d52248aa72ad0e5ada66454f195a84be354d92951111550a0ab11524162a375b2ad47a1c3c5116a9ba5288d11add0d943a855a095789ba5288fb951a2248750cdc264f21b2e54151a6e8d550c8d6e9b67c74888dd9090512d978a79fb3cb172829cc515eb721daaf14543c4dd415aa4c90e10e8920a1ab0521de2c55b8f9414dd67a4446562374f129c78a1daa10ed967ab41825894b5713a58a1daa08d6090253a3258a8450c14dd67b969639521056b959e395aa22a3659ead35467b9632a10a1569cb05054b3e4233cd58ab741294158a914756e0ce2952256b15aaf1378b70354b250b7623211aa6292f1222c55af933cd95091d23acf414d56ec542b73944442a3a7709d43abd422c4936a82365a83a3e5f2ce8fa6c4690eb112546843a6d42c167b948a85292a82c745298a915b857a9c5296ec5033a45525b95e936abc646454099489bc4152948a4ca58a8629bc5295e9378b557f13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x20000800108000200000000000000000000, 0x222a2a8a62202000000000000000000000) :=
  checkBlock 10 9 18 0x5fb5446b14d920a6a87d3b9426cac482852b14d920a13aa170972b145d1c708e12da9c4b823e5b45907055886ea2484a0ab1315c22851f1bcc5099c5536836a8d926c222fd214af2a450b965623efd0ad50c55161fa6c86290aa18aa2df2b116222ab17cb8646871522a41f58a46bf6560859791591a2dca12345a371d1198eac5f24148b10545afc4458a4560a7cc8d1b7086b1167cafc7284560ab12d843922a920ab137852c74e524422cfa52922855fcbc22b0550a4a2bcf93847095e48c1517236aa4c5284b8419ad42f515b7ab75c243c48a1ea16a833b74469ea3c54a19d0f6ebe45ac78a4696918319ae1ed58f8449f3394ac1f219dfa48c7c2e5bb1545c8c3748d8e88ac1656974987cbf4e13d422b197e8fd3861ed50fd51e1e4243a68b0f45850c543d49649c242e526fd95c156224a4297252a3add11a529ea4a4ada1ca5106996ebe5b212f1d2527ca0a3d52d70c3c0f978ca4e1415060fa850ceaf3d61f4b123498d6285236a90f48dc2212455093f542969ea4b48c3f5092452e9382cac708e14b8264ce418d6f92b635b861f1b09921d1f3d4579ead53861e1fa61107158288d14af91221faaf87b55e28b62adc7a83eaa5fa0fa40a862a2c47ab0506081918b182bf4829b247c1a4b1829f2c57ea1d5a13a1423ec150ead1113550e7ab0421e0ab17291d4142c6a649b941e52a3f51a18aa137505489bc46896bd5058e8b1285ca97102468a10dd7a9f22c5c339419293e5054882460ac11c2b172d2cd625a2849372a5f2315add12f8c9116ec248e8949b29791184a84a56ebd42a45bba65a245194bc54a327492691cfc74cb443b054211a2358258a0c4b84d5d260a84f593d4c0dd3154256a0c2967e97978c5294ad5892c4951a11aa15496e93848b124c9690a1aa855897c22a872369e91982538e158a85cb05958e53f46c8fd3952e354e550c647e87d4ac83c756e47ca156b76362948d105609ac50a0a2048d5696e630a16a882b95826e83e4424e5a4a3b055091d6ea1c12da590a84c16928ea355a5b043ba4c172a4e23ae916e8d375fb2309193c3ca1d4217c1e4b66c8d287749052349911a5f102a720a7487d50a1d821aa7aa8450a1d6e831055284aa04a52358248c14293a3e6991c14f9234a55680d950bd4fa6e91a4ac741a52a8312a915ba5d36cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x800108000200000000000000000000, 0x2222a2a8a62202000000000000000000000) :=
  checkBlock 9 9 17 0x8d25c4c9362e6326ebb420333a78529ad36e1119589ba5f813b012657e4ba964e2a4809fa529cab9101528394fa995cc64455eadd76822a93a957f013f4509ba4a57ef56aa4c2c5da2c5aa292b13b5c226458ae54e53c6a90170cb4d9025e5aed386020ee6ca6caf7cccc405aa5c8b10995f98ad557a9cf61625fa94374d976ae47cb84245f27e8b13546a98ae11aa70afe03271f2202e11fa22e02d55fabd272329a8aa02424f5948e53f5191ca7ec3c2bdea6cb763e04050a9725ae4af4991d0b14ba9416249c543e91ad9139364938acb54287bd44755e418a5918a523a7eabc9987b148492647499295b2dd7c84cc7472a024484b49ae448a0214b0141e52f5088ae69f19047e524ca5d727a86326494a0d5f0f11d578b97c8529826320f297ab75da26c910a17ec7449885455fa2468380abc214c16e8637ea1e80bd5aa2450f41c214f54bc043b497284dd4488325ca1588af4b44b4969723a96a858b3307d294c5808f95084bc04b18c9334041e48325c962155ec5088d4e027abb61e1071d14a1298a90a952e487aa5eaed6e9ac12d0a12cfa1ac628fa4b5095e3e4258952255f1d6ea4dc2b724e3b54a24dc20b791b94ad7ea1215a9108d56bf425aed48891d454a15a1ed3652cb63a25a769364b4fab72c5c3014252e1c3151f23944551d72adca970c1c26d5a25e6291ab72c5ca3963309509191db1d1daa510a49b8424e3b093f40e597a846ca96123953614b093e42861283c75c2b70f98493652ab5bacf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x2000800108000022000000000000000000, 0x22a2a8a62202200000000000000000000) :=
  checkBlock 9 9 18 0x90c6c11f1d6ebb41cb634788cad4a137622374b51bb218db84549125091a6e880a0a591ba8d9d452b956ad51da07cd056a54b2636414dd13d4856a50a0a6eb84f917224b5f5a9f2236b96eb251e4146ea0ac9172ed4c81749d8aa848ebc4c90ce46d92dd192af1e2105899c32b1531d8a8f14491b455f219d1d6ead5aa1bb2f06d10a5ab752a0b59ecfd0f53202648aba36e513b39b25bb735b96c55ce196882b862a23c5a9ba829f2b78486aa84709f26aad4429ab010dd3cb26365348fa55151156ac141bb3d709920dd84cf56e8290503dabca52dcb58e9057abc5ab3fa98e1474f14240d533a3d6a8705aadcd51e28db2662951924956e2d47abc5ab0599cdc7c9fe1cb21708c9374649da1651f70a16221931b3c416b2164a0b1d0b5396363950e3948ea32b52bc5494a5ac464282b851e3c4929da52b24788a547b743b51364a0aaf0f139592b94c93123d1d1e4dd1123a93a6ea843752a829052963a89b247c91b3c87b64abc9788e9fe6390879a6898a2257c85c21b48abe60ab56a88dad482b543a99278b741ca6aa8444ad642374b53952a3c45096a354b53cc84953a88a9e2dd485321e4dd0d23aad50e264b540472a2ad54960b1d1672844cc7de2142f10b5414dd5090c6e9aa82859285e2739fc4c789f216af16a88dc75ba1428746c95485caff5bc8c1e5725794a46c4e5018db84384294f66ebd636c93b50a2428acc5110f16ea2a1e5db2f0c9474d9455bb1b4c83da724f1ba4054a850a74893a2d47b2841b6be4f9c87a9d4c92aa70c050b1b13116b139f89d9989fc4cff97836a94f60b5709bb1d8dc5427eb5298a1086b529c5acf65e578af3dbc5aabf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x22000800108000020000000000000000000, 0x22a2a8a62202202000000000000000000) :=
  checkBlock 8 9 13 0x1924c94c2d5c23c592304c909e5315a676a98c1aa6095ab529a1ccf222066a12d62a1e4891ade21baad245b2b71ca4c96a4846ea6478ab59252c8898253082ab61264a2b2f679114648eb747f8815795a174ff5a8ad6ec544691533cc1508875a992e50892b4fa075abcacabcbd423e63e0ea5398c56a1e96f16a96c384cf9c872c4431ab4c1a586ad9cd94451f298ff444e10e54b622c90e53a88ad1d6323e50cfcae2deff29696c7cc6d53385a867ab4d5265431512d6498229b2d14f3f6abc65e07350c5427f1d3563e11a735088ead4dd252d544bc423492a855a1e2a11f5bad95bc8c4c8af6a84454a993048aa5e4ed2d2bde2d598819d4a993042949fcbe2a10e7f99c18cfa968ff2f78b5542bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x2002000800108000020000000000000000000, 0x2022a2a8a62202202000000000000000000) :=
  checkBlock 9 8 17 0x1923c56ef92425ba4a5392f3c59f0521e1e2755b891679110bf969531b48592dd0bf579722428d2fd4a07957c6d92ed0c9888f94457e15e5399f0514e10a48b255eed908cf19f052544ace496cac4aa0ac978b542a5ba5f8a7234dd2fd3211b90a3c296424a9e2ad4145f912244f153a65922424aab44e97222add56a0a8f6791114a4c99c4a9155fc6c78899908999d60a22a675f98c3c55e6e89514e99415924457e7b22a28552cf6a827b64364a130b945abc48a9e20cf78c7c7d396b29515e272e5454f13a91167cf4524309e2404e6299e4953a88a9e243224d943814cbe752253213178d351106aa3669479433f67c841cd5e8f99e1d5aa92c156f1d0c1769ba78878ab4b70d5395925fa14fa0ea1da7b4551b5f96ad516ab713d8d8e53564209990b557ec9578a5a3af18f89cbe45fc55210795b9aa4ad1d448b767bc42bc67add2b90b95422bc50982a5236cf15a24243a85ca4d4e521dbab76cbfc3b61e5a9ca3955e143151423b55e11eed548bf8ac94e54c85ac84bf0a533d52295155c96b2d16a5f932a10ed64abe3652cbf46c50c55213942fdda285ba72a6415ebf7693998a3e729ec6e94a7284394a64a756a8f88852ad52d444af12516a9d33e722a4a12d63a80c6c508a12bd7e5ac545ab95aae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x2000800108000020000000000000000000, 0x202022a2a8a62202202000000000000000000) :=
  checkBlock 10 9 17 0x394f164870b556b4b052ad5930f11b9c8e52bc57c6d0a47d0f78853cb4709830f364678ff43e72262af70867ab4c1308c9354679ab4905abe592af2650b1b1826abc696791425c95a38478a2ad55aa1c16aa58785d2d5824545794e5abc5ab0513103abb53252d1d1d8a89bb55e2192294b570c4452b061ebf02424aa94cf11878b64443a8b64461e82a3cc647c468dd528a92b4c9a583fab4b68f678e52121d49933d4b3c84ecd6c10d99d8eadd33e42474e542460bc60a5b13282895a7679264769332188c3d6e4442a4b92d992cf02d96ae5a5884ca4b54ee1eb715a1eb2d728d51cb197888fc4525878c933c569bab716a4b51f5bb9447d6e19ea92bc47e96b76abc46e925648995bc3e7a791112b61e608e1294d5152c921e46c7c7d3d8c1234dd15ac967a546ea12202569cacf60850a0470b9440992f16ac16a67311a6e856bb456a34a12d54a708591ba46a3ca11baff11a50a959e19e5d394f115a8d0eadd11a438754050a57ad47295a39a85aa3745bb24578b93595a2bcad3c98c4b4e13fd0a6c8d57a83b55e990dd6494a7f99ead023e02b55299ec115a809fe70a2a192b52b5e20c1579c247d5cff72b54c60c967a3c648a9354c198872b251e7b19e485926c9cab7398ce96464708cf7a8b73e8b72647ab3d1f3d24a6c8cf2dcd57896a0a94796f5950a1c25a7aa345bb74b52367ab26629519e7698219e5a9c2a9928a13c4f523ae51525796a7f23a7a9c2cf6ac166e22a76adc7a850abdc20a54ccc454942dd6486ea0b0920b315bc942d4af15d925296e3847ab24b74ac6e1e1ff010f66eb2424b310ed3e8c929ced96b850a6c852a14a136480cbcc69905799d0f2950176b04529155783fa948d0674bde287508f116a7f8a570a142154a05794a95e243bd4a6284809c2854543254a5a942f131b557f33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x800188000020000000000000000000, 0x222a2a8a62202200000000000000000000) :=
  checkBlock 9 9 15 0xc90fd264c15c8dd0ff055696c8aa0a265fb23056cfdba648b9256c110e82a664b5058fab52e4188fa4e70a464184563e93c8d2f051fa7488fbf55ac9376d65301dd3a834094a354c1183093643a91d4b9ba2468527592fd54827592fd30413ac97ec8c215fa60a5d7205b0d2872188760a851f0976c992f9040a860a469156e85764882ba42528aa74b63fa850608d82ba5394bc243651a6488aa1c8d3252e21515364fa4b453c8e3e4b4f929f0504bc74996cc8c4292d4b93ac974bf55b2f022af956a863247ce9042ba5fa84ab4e56484cae47d284ad6e847d5af90a96e992ff0a7a3ead7c8c97f98e961527121439632c114225a8d74ab52f1b0568cd1a4144155a6350882ab4736e86ec6c20a7923e3ea16924cbf592143154144743a4e642ab51a1f5ba2641dc9dab5d2730fa8564bf6463f4f53542b9f4375ea4e49ca46126c84295c4890a7721e2aa122a7e830bf5150757ea2a7722aa11fad9569151e5aae94186c8e62b5d2069418c6ad10631a5add50d3c2b4a62467d15ae90d2214aea1418f539cfc444f95087fa85ba425ea1d3392ce74b25fb732126ea3a4b4c9425ea3fdfb3b1221eb2d4163a4155a212ad3d4fd64c7d2eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x800108000020000000000000000000, 0x222a2a8ae2202200000000000000000000) :=
  checkBlock 10 10 17 0x3e47e83c5fb235a91d07494dfb234eb24d50f16a9c21e2b5648e10ad2d85a95260a852d44b562a0b574b843762ad51233a5fac94e845646ad6ccbc3e499115829095aba5c21c27c97f1b053be4578b553c8e3efd1e20af8fa25fa6ea647c878c8cf95aba592089509e219dba6491f2568ec556b2f08ac14f13a4da1faf1449ba22b475783e54f3320a7ca5f155aa0c5785722b1f338339d445479369bb050fd3a91582ad65f2301fe5f155a87cca515579151153abf4f99884eca48dc5542bf6aa4c46e5672849afce54c86cb958223ea71ca4b9ba4bd1b50b655a0832fd2624e5672c6c2fd1f2862a72a645aba5c21fab91d278a3a2731d3a50eb5042a22dd4763617f113a5ca3e457a5f237ea7425cf92a4678f8a54c806757bc64646d2f1f5683bccc3c63a7eab47cabdd2a7648c1374e507e9e2bf3e472a96621ca78a3731093214af41ba666a707c982528f964a74444fd5aa269647449bc42d672fd91c7c8e9062468da4d6a152dd35825f3f46d26b52b44e91b49abcfa0b6dd04163a932dad424d6a5395e8309d4989924d1b57afe623944385b49ad63e0cc8314a439ca891ba5f89cb750e9d06748cba4e8672751b5a94a5f9ca9350c55aaff0f90ff78bd4fd6487fc747fb549c9394ed4b64864a34b574bf6463251d23a474f164922f52728e91d3c592b54b8f53f48e9faf93861e374f52d44b9071d1ea21e672456af90f55090612e6b0f542a85bae10b52864641b562a16b392c6e93241aa9113243c74235f27eb263ef14843a56a4fd43150f5376721bb1b428f5375e221ce916aa18aa0d263742333147d1a6ebf48a95a23a87465fa7a8f52b4a50991d55a52c75e204bae6623e87d4cc752b2b420deaa16ebfc10ea1234ad7e8ad236f522afd878455258f942ad7887d294ad08a11532949ea15a792150ea16ebe5b2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x800508000000000000000000000000, 0x22a2a8a62202220000000000000000000) :=
  checkBlock 10 9 17 0x3fc14e9dc15525897ee105d478a76483298a790ff38666855fabc3fcb5808509536323aaf8288d0539ccaf82cac4fe0a5fc75c3070bf43a762d4a98e93b6482fd0aff326022fdda16a5fcadc2a50b5246762464394aa98e843a5264c462607988a32b50958eaa5c2dd13264a3a2dcb12fca97a89195d1f7084dd6a4ddba14b5d5fc7416a852a54ac90f95a96e3843e5073754e52bd57e54a46762851905ac050a1f45aa4672bf042ad4a947522dd7f87ca9c908d658891ac54ec92be0f72d9b901324c2384f51227b3e6720e14a52264bd436a7b0142afd5f1b09ecb65609948afd5e0af7c9523e5222bca9152a1048d24fb0717e6d95c142847d2dcbf95b762614948b7428647397f8a12fc7cad4dd0a1afdf2910430da99c4cf95a8a10fa96a457f39090952b528498c14e623254ad4b12fd0e48505232bf579652466e97e8b1ba8ca752d89cadc221d2d1c32324248c96c4d210caa970ad443888932655786d1c2b52864621c294da4eabc4ca465abf054cb50e2465fd2529898992d4a957c145a9131ff494b552dd8ec541ba7a9cc87246911ba1f2dd7f8dd2263ab5048c4d1d2188ea4512bf5087c9d4991ccf508b3fd7e915391d2568e9cc0cb1d16c6f39bd4142dd224f59583b9b4891fe8ab763a8702ea84c5379139186f48cce224829332396a45521924c90ea9121318f943ad412280a1e7e0da42912c92764ca3a43a465abf528a925a254b53ec1c3e89aa2a4560a7d5a98a4cbe43c85b48e4214f238284c4d7391393ea657e7b2269088f1f56a1ad13648649846b0ba7b41d7ea557bc4475c223a90a2a43b860a528afced13649231e2ff5b89d29c1f60a414829f62644c90c1519709ff071227fa242373b29b133fcc6439c2a55a88ca54a50a79f8f120a90c660e11f1952ad42c5072944151f238e92389b255ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x800108080000000000000000000000, 0x22a2a8e62202220000000000000000000) :=
  checkBlock 8 9 15 0x969e280a247295e8da2611af1464ed7f91b7ac1c48a0264a0af905abfe5e20a284c91730590c1c21e4284b765614c1d4c957872a2ab52850e6b4ac1ba6b7fc6ea6284990f54256a06b3996b1d6ea1c838ed394b564abe86414f11217f878a55057ac1c849fef917221cf510eff508a6284c947b76e65b132a987a972f10a97ac6c5a9ea192952c505988a96ec2676212a90a984c14e61ba82c742c56a50bd4475ba58b64252a97a9ba2d42e686dd8ebc478915224b15a9ba50c250e4f4c51dac920212a89849f278843a267a42562b519278c155f37078c14b55784cc85051ca3c4e55a89aa84455ca996ea1c325ca62882b94c514d324872dad51eaf8e8f94144156a1d5bb1512a21caf5a85cc75ba62bc62614d8ebc47ca2a78b140da99789624683cc84952c48750b9427ef11331546e3a22a9972b75ff23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x800108000010000000000000000000, 0x22a2a8e62282220000000000000000000) :=
  checkBlock 8 9 12 0x36415ef14557e914041e2a96e94237448c55213c57eff14a12b1d244b96e95e12b42a943ab64579078ec557eed0f6988732bd1508aa9572e5839422544e91b54c55ba215390c542c844ad4a3b55e1d50a294af48c557ee10af2e5da276bf12aa96e81c2a982a949d0e1548afa252357bb64214a3e87d8395f057888fc4d050898da0e11d3ec1e260ea7692d7890b07828f14aae5cac9107709078a907728c51057090ee51f54218a4293b2123b153657eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x800108000000000000000000000000, 0x22a2a8e62282230000000000000000000) :=
  checkBlock 10 9 17 0x7696264bd4172a5908e558b843747cad4bf489ca2c42c4faa50a57292d7a8a56eae4bf64cec589f21e452a47212c592324454da18b5f96a42e15fabc8c9ca3e4e13d56a14a70a45ba404dd2c47a9bae15fbfc04cd1add54c259211539433ad53a76ac50e1cc8a848496dd3e54eb51ba5a92b8a8b50328db058eb7612a907b3e52145496b1708dd1923266220a5acac6eb25c3210e13e56b1526e2a4b5234dd7088e90e674056211ab52744ea0a70aa593095284741662a72a75622124862a72974849ca6d70ad42751d849da72b255e3d4235da6496ab91ca6e9422927aac56a64a9425a90c8ebee10b9057c96dd54942e1294b18e8f51da3750ab90b99c8a542ad44c43c8d2dd709093d4e152aa5933b11d0c242c05c205b9ba471d405623d476c846b16a7a891a15dab164abe368f1ca91879275ba2c4a514a62abd7e1c223612f5172dd39592464dd3e4e515e7abb4809cab10af5fa2648c3aafcaa83aa2ab92549d2d656dd909cae10e1968b57a852b764272b250a202871520eb1b5c9ea6e95eed23a21ca550a320852598c9dabc0f2674ea1d6ab116a6e884a2ab59e848c9657ce40b554c76cf151155a9ba3ac2457b952a14a09e92e3a72a556b2323add90b844c51d2e4e15a84f5c2a92d5ea6e8a50a542b76420254e6a936962f527452ad4dd84873294b12bdcac947c44489b213f37a472f26637a471316a29ae578c848a9153c55e08a9ecea91404858dafdfe24216af54162b2b10590847bd5058ac75010a52be0ae5588a914a54b64e51cab109147552dd1cb05057ce4ea8e8af6cafdda4b44fe0a6ea231d44c2fdea13937ac47aafe76042ce5eabf2d52157c6c1f42e54a5495f2d8282bc972d23496c4deaf110552889a76a55891d27278cec589c413cb15293a85025d7e3a8f5c9210d647c155ee5648af054c74f55aac4215ea8e9015aafc2356a48caf94944646b58e852d24539527323aaf82841572852d421442ad4e6a7274474e6a96ec84285132be0a2574d1f49113f3995e8f5a8b910539a26a96e838cfc539428b46c294c53d8752450aaf5fc5458a422be3208f5393a57c85924ac14b632be57210af1fcce0a07390a0ab52c404eb26de8f90a0aaf91b95c307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x8080010128000000000000000000000000, 0x22aaa8a40200000000000000000000000) :=
  checkBlock 8 10 16 0x9d12f4ea26dd21a8c87aa1aa9131449f2fda187ea87313e5060a9468e64c5faa71fa4e939236fd9da2c495fa98aae2622691a7652b11ea27c99232b14e82bc994eaac4c96edd0af2ac992e53a830fd374559729d41a5416e4a1524cc3431b754ebf24a7a89986886b549524a7abf4578af27d729d41ac6861bb2f2fc264b9978bf5384c93b5d58c36462641fa6f28516b10359b5569d14a6a82850a4aac4ab7e8ab4ea9e27151aa35441552f53e84286548afc4ca12d5868f512357b544553e6a95e4351527d6283286899134be1a44deaab4e88a95e7517ea709f3ca74898bf48a124ea9453844abd4a2256e06b20ca797d0d134faa5bb010a5559ba24afd578235532509d1f5571537411315988fd14edd92afc3f55e225561faab589ce864e48a8bf156b17ec9501092a2aa953b76470b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0xc0010128000000000000000000000000, 0x822aaa8a40200000000000000000000000) :=
  checkBlock 9 8 16 0x1258ac4c54829cb94288b4acc56229cb7216b150841e4a8d0ca8aa74549d2235425ba55572312a0be4da354e20f130af98c8d62bf036a84a929c49a2655a763e13a54c4e2add1313760a0f2a723e8a90e49e16a1112a90893e5153994b454f989ac57e14e4aac4a921642d02a10499e4af508795485390ea12a49558afc29d424eb76727507b2dc415ba93548b741446844b5526bf50889c8c2154254afe167681e4fa932fca1076c964623ea92e60a8d58876a6c5392549ac453a3ea9058a4e3e29caf24e16a111398913838a72c454a7457d074aa4e46ab0a9539131098fc8d0758858956e9126b976c14548ab2354e156957691350c0afa9c7ce70704a90cf645a972358afc48d2a5488d24d420ab539cc2ad3b231122ae7a82a4e3e2a616dd33885a3ea914e59ac4ed0b324e3e272b12cca985a8415ea9538549d28d254a1589db050b329d0b50889acd3add0499e54e47ca724d425491310d98a0e7358afceb2b2425f92a5c9f21525fa4c8daae8e4ed239c90745446bd483a541d4d586a365562b2302356698cf65683a2b050229eaab46836b548d2152646c7d41d2abf588b32544292ab11154e92a13a4aac4e991aac25693589362e4b1262e94ac145589b5c90524c9558afdda8315e1f4951433d62a9d4182762b07899153e45c9271f13149cac14c932c50b0b044e3f31a489cc4c0d71b49c7ced83886a2a839158dac5074b0b13c885a8483ac50a42c8aa1653a1553415f849c7c4192620e562a627311312fca94983ca5495ae5db070ea42973158288a90a894248fa16790af4488515e898aa1653a841128344d5653a742367a5fa0a4193d4152622b0789aa5ba9f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x1080010128000000000000000000000000, 0x826aaa8a40200000000000000000000000) :=
  checkBlock 8 9 16 0x9ec642026d8caac3e89f8ca0215e36d3646bf1015582eac4552849a8a1979394049f58aae329d1623a41950680ac5561571f13e27d6291a5f158c9192ac8084fa4d22bf52c344553a4a81b69a4061aa50fa101499e4a586ac57ed5256455aa14e58cf49f52c144a9399282964a97d8c9f9d82dd0ca1274b3958a90bf4bd4a4ac7527d2aa713b48c54cad2a9d949230d6750ea4e9521d52a0ce954bc49afd4a22293294a9828a929c5fa4c43a75ab2b0a99184f53a7b14af927254cbd5607b49a94af2a4a75fa442a68649a7e3e254912869f0d54894335a37398a8a913d52c64093a4afd2f5286b2fd5325554888950559cc9333922a59e9aa16691166a10a79797ea992cac2fe2a939529f8589f10ed51aab312f8aaac2a25d4e62aa910b49d1b3588924648d562ad669115643a7491aa65e139a6a1b235fa9602dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x80010128000000000000000000000000, 0x926aaa8a40200000000000000000000000) :=
  checkBlock 10 9 17 0x1622fe02d50b70e94c506b18cbb4202995794212a52bb56edd04991952c04f96e9da7a842d015fb542fd1a7c83fabcb31665597ea580b7429491a54e95592f234b36ebb672911562ac838c8808839cc65aa7a899041b54933ca5e89acc85a5e406264652f42d2aab6ea747a852d2cab27a3e859cad1ab10931f54b018282352685bd416f2f4f4bfa293951444cf54a2949d4a4a9ce5ea23f4127a9326e0b016eaa42e6aa2454a1d2a91530b6a848acdda3542556e91842cc56259bb410a835894e19566529aa9292329429522b376a36320b38fa166513a15e4cc65292a522a512220f134ebd44888924c7aacd3a1ec08738a4d22a511b5293ab38c90d46ce91d3394ae46ed5589127c9311b5294e27d62f50a51330d2454e24652c353d58b5448d2a26291ac448cce57a950aed5f8b311a33a4c254a52a5269f21a24d4a21a46aa5660a0c1e570d8fac427d624a89f16e5894b2b42bb60b21058956ed112dd4a9260a15b932dd42943127162439572fa1c6428689559664cb74484b14bc3d8a197956326ec8d3a25459a7415f0d52a847a93d20e57c34ed52820cba990924cc653aab132dd04f55f231cc930a7919270d5292a265babf4884c9726f04caccdedd08b0ed2550e73a188723654d05053762622d26bf043abcb36e8a914144a326d264af558499b414b1b22d26992bd7e9113a558bf45a2e1da4ec64dd2fe4e354458af2763282ac6761eadd4144e9420d73d2c50559c663683a382c4af4abb49d1621629d8ca840da3ea4d4a0834ac644a9326d2424aa45da2c409336ac6273f2864652389c2c7aa0cb491391a32914eaac2854a6a81231b49a94d536810a996aac4fa1625586720d5e95294a1953a08958ca466d09957a15dabf10a21c28682ab4e84eaac7aa4d5228459a744a97e993a8264a94a97f3b48c264a94a97f1b4185497e931d4ab0a74c9572f0d65f9ec5393ad548b767215550d1b4183fa66269d10a2c42aae53a43542083a1a269d55c64429530514a152a5142a0a0ad512254bd4fa0858cb561a215dabf09d215534188b2752685855a7497aa48710695044aa491a8916bfa18bf0379567d3f91208e559f53aa989b753e172589669d045c4e5e918996ac1407ca3341499b49922482aa43088dace7a86a454a2ce86cbd2727e97c6c549124cc4c4bcba4389958c8c50e6a1665f9fc653aab2262475146caf0d73d04c94eaf52e470d5289e94eaf06da6a1aa50dab16aafc1c455926b32be322bd1224c43acc1d64659abc5794e8514e578a75fa4443a75322745b89127cb735cbc9789b8dc144cafc4992f4f96e2731b2644ca75571354b760315 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x81400128000000000000000000000000, 0x22aab8a40200000000000000000000000) :=
  checkBlock 10 9 20 0x8e4da4c23e9309cced2798a0d36b703f5198fa16670a6419f64613b83a04876a835843c6686835babc14e7b1398cb7489081538248e29cc64d96ea2a474ea27a8a99c7948d0ce60d68707b8ccec2263a8ccad074189fa1c7d04adb2dd41cce449cc3e9e5264c47d2623e9e48f9063ea448e93e13e678fa16af91aac137513690127c4fa6cf20834a9cc7f0ba1cd2a5f9541063a9cd2b3f2621228d2563e27cf93e9e55611a55a448c95598a0c244958c84aa0e2a10636a563b430b6255570b5b8459744291b05057419013690a488234af2345a1d66216bf090c0616732168f8914762a1e48723abf6e90139d0c4749f4a91926ca61d43aa6c4160283a3e7d29cc72310e82acd5e990858d22fd36855391f42c92c0485936bf0758e92f21687414bf80abcb34c8991d485246af4f8750755393e1d526bf17e9902263a732cd0e9289f1672b82a3556c109926d0b043a46c61bb1f13648c64f210e8ca2a8fd2d162971506f4cb755e60d0cc60571d63e3e54e859e41ee86952322bc878589521e866f14ba18950af3c87b4ad0c8e216af29cded52861213cc7c6b42c8eb725685895a16dd3063e11942cf33d0ea870a73d86745446cfdba95a1aace64946ac1c3f8acaacd535915356631923247519988fb2b0912ac99254876e89b2bcf90994a9274be4a25f4b4fdaadd8c94b0915b9332f8ad0d064843f8909551548aacd50e65790e995984d906439e40f25743a2c4da16af20e22cc12be6212b0b10e82bf63e20afd42cfa9f20a1829b1f4f2155151063da5522ab12a48921136859e49557b5646ad042cf275254c14d88d2628fa5422a83a0d2aaf08cced0741a16ad2cd6e154c12bc57917051054695a87056a2c872be4649845a0e471f5069504588b579d4c641926bf4c87d20e6091f82a4c49c2c1d4f222b1f4391521c994a9274542567d9aa62fd82c8d3eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0xc0400128000000000000000000000000, 0x22bab8a40200000000000000000000000) :=
  checkBlock 9 8 18 0x22e1e4c143a424aab49290e4aae425572126b98b89d43ac41d29b2bd6e5988716e5793e955c9170514a90ab72cd5a0858ba7c429255c8d543a742dd5e16e9d985721aa692bcb98b8b743a55622c4b71669318c2e4b118d0656cec58966494955cc5c17cb94f9625b9668746c64495214ac3a4fb1b418988fa475d32b4987c983594c49aa4b1b24a988e960c7515a188d23ac12b49d5991d10e1d33f929668aa740308f2599ccaa8d2764a4d8b14c62aad074a6caf4186d26d2620d2b0f64187b56d0ce6958c8893e48f8235279aac60e792969cba4234f2234936090b2731f20c74a4d3a8715a4746d6088911a8fa334b4841ed1746d068eba53a9b08e93e85ce485c9d154a982131418fa9d1b2486329558abe46ab0af0f6ab09549ae41b2ab2e51a42842c64d912398ba52ab14181ccf683aacc10934dae446883234379067d49822e4683d2c1d323b1a0d1b4aac65641d3120e60a4c2828cac4b9838b960c6c5794e254749f56246982107a589393cc573234f84553f532ac9589527e0e83049d3eb998857cc633232cd5b050932349f538831f4449cc217314d8fa7907544a16af55849841a2492a3315a18831368d2730b4749f91aad3a0730e649cac368e71d468751b244c753aab01e5368d5593a9f60822a598e9069d26a8aa0a22d054692a41d2546460a2a8727292a33174ea7d7209524cab8e93f1f22a7ca331708b8e895355194166220a8ba0ca72ac6ca0a9383cac27d270b10e5388d558932ae5624c49a1cab8e89515643a7421d3a934186a9e48b1569d4fc8d62bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x40080400128000000000000000000000000, 0x26bab8a40200000000000000000000000) :=
  checkBlock 9 8 16 0x4eab44993e5796e9504ea656614330922955b893255721369921cb73555b2f0b32dc5bab6772103895ab94e90e4cac409f42ab66a294852b4b38c92f0aea56aa59c6caa8b12dcb32e4992b6370741c1447e8610b7a94b93d0d2a11295274d958a420ef0b07d4eac56650c93294a1926950b33d8b385c842b662b18c856c351f24a47e32954842a90d3ea3ab19190748c52c660aab05c9629d15658abd0624e1621b1723f1d13e8588920d3627d1d277393e63e24b0b13a529329b868a898257a941c49b94a729d7ad544e4b9a89162c4b95790a2e4b16c88ea94ab0ab32a7c3d63a4a53e9305ca52f54c64e834e813a7593aac2e4eaa50c69f60d04438ab2e4b14189d4fc668613b0d49447d195291f6cce4459b2295820ab574942ad55394ea7c4dc7646bf13a18d3213e892729d5596e2322ae3f4348d5a122ad232991294f96e6b041d2d5a48d5e59a1e5e07598ab46c93a57a7c93216918919dc91c9e96ab08e975392b44493285418559b48549add2a1565ba54990e24398259ab60a3049d2644e424e63a1c7532af0c24c98215541a734107da1a469f4eaad7edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x80400128000000000000000000000000, 0x4026bab8a40200000000000000000000000) :=
  checkBlock 10 9 17 0x6d41c56a9412ab136a0e83060bd52b8e841a5424d0e4aa9632ab0994190795c14156f5368af275122c441a7c20ab12e6a22e53a93838474755594e9321a112b921d3a42a7d82bf0992dc872fc85aac8297f533990d0995bcad0614a86a2e15a0ca874cabcc18ed2cab13ebf0992bcc12b4a7a590d10f1d5583ab057e732528ea3286a0e86dd0bf2c5d208d4ad9c2bd7f1d13f05838a5a0a5f964429ba4a8ab52d0c4e89cd452a234dd52cc4e98c8b92c455a442a8b13c8e92fd3a0b94eafe0e578996e838a348560a7c4693d2c556ad0a1a757e8c9d31d86c8c2cd225684e8f260c352795852c343654a9313a60ace16106853541cd625695613c6a984851aa74a632b419ec364913992b49821d3a9355a9413a4c9650a21695d7d222444e95a8513b2b4182aab4a514a9d55ace3215e7b22455962528b14184e9829b0b1294f64ec65272b1825289f1622754b1949c2d7e2cc23516419313c982ad12a20d5a0f75312a569e66229b1f4353110a935288b5985291a932cd832b82842b5424d229cacc10a4aa44d94e63209546cc63ae928a21d4a6a852c645f9564cc2c8294b274f89ec9c46c2cadc655a11a993a4d58ec340c149d2c82a16c274a7210b0da89313a4528d52951b0d15a60c15362972f5349fa5f0d14a828836aacce98c8ab17e43a9a4c8a698459ce556a5356172b15a0ca7d295565f8c110d465279787d4666a8582c064721045d4b395892a13a6cac4958389caccb1748b92c4b3042b566216292a4c9f2657217293265233906a97e62274589328559c844ea6a2c50a4ab64749622c4953a4a598c1d29348cec48a66724c491926a505698c9942ace421d35525491cd49d8635690aa56ca36324f4e92944889a92b4b4e42bd624ac9d3a11d44ba5276ca0c608630f2749fd3a23ac14d86d3052223f212554a93052c84e99cacc4a9d21b42aa6141c1cb32953a29429522b39086d295b3191264d4918ca024067a92931908309bc9b20c94a3292a74d94852a1269d365621224e97ca70fa93049a7536234f911b1d48ce5d32355824649a354a2c480a9446a65668516211b558c8a0ac4af29c24f2ba0a7e0e1572b27d4ad912792a0e809d24064614a7126c1e65f0110a5291a9f4988559b060a25297a944c9e44ca542ad12264f225ea506aabd327925672910931e65e2ac934aa743c92a0f26357a0a0c66b22c9b2bd4a498a5119a0a1695415564ad394748ea949ea5ead5bb644982be02632cc859669397956404ad82b05bb1b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x80100128000000000000000000000000, 0x22aeb8a40200000000000000000000000) :=
  checkBlock 10 9 19 0x1fa4e9ea21f11061879229c90578a356aab05f96a7b919662725aa3a105b3c9d7f2316a890d2b38d8276621cc91449f34316a2a5232304ed3af54681cc96852a5425aace1e073449670f24416a459228d87a3b2378b54048b051ab52543d4615ac6c60bc47898213946c6c4892a57d1b0f10543d1af15aa9c24459bd51a4c8262f5468eab58d859a36830ea48cb346c351d87a755611ab512a235055abc56f29049bc49d25414160c351a4163684849c15e2b507b09382a345abe4ea2753e2bc284ce54875225828d2469d8ebf55623af11319c922b51421562a646fd4a84260b2b2456a935b91b23af10bf424f74d0af7892b089a5a4d135a81d4915aa4d7f3116af917e5a88ea6c9f1225b96a84a4ca778c8dab1f0c12a4ea149474e691b066a2a44d5fa8db060a1ec89415ea0892a51af50a946912fd4a841a467b3044e4a98ebf42873110f4d9fac18ea52f54e819d520f14c953238291d415ea8d5bb6417e50966d54e859c1482bd55244d2324c49cac4e8d23e4fa20a559fd5e835a8d515e106af6a9662cdea9d131a188dcfd3141a26274469cd662243d8be44a0d2311a39ace7aa927a8988b2ac9ea2622e1aa70958c96eaf398a122caf27410d1aab1238293a3e61b290a95f9574741ad61e112b508e984a991c7e1243c87abc49c6c4649f2ad064650f2ae273f14324e321ce262870f7a8a1c3c2acbf134ecc48c94229d1a106a1234935abe4918bf4148b95649c8e560ab8ba12829cc82acc2cc8b2ae5653c8cea20a0ea829cc30ad41f4cea955a34214d23e4fa9316a46a848c846c650998943919669d4192b1162d54e55d0c55a7e1d4ab416627ca0c22c85538ab0a92ba0cfb230ab46854a34e6b38787c95e05f8d95f17415068521e5597e9d4fcf417e55a4c2ae0b13989f22d48513e27d267d2de2153e8e88d206728791c7dfa12a12a8387842a0cf6fd3d4255068e8274ea8344e1e26a8d255561d4932ac872757e12b879edeb314141f60a4a8a7106952ac22ebf428146ca855091a13e509273d5160a4a9f44a814cbe752547b4e90a877ec8db2b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x90004128000000000000000000000000, 0x22afb8a40200000000000000000000000) :=
  checkBlock 8 8 15 0x808a523eb797852a4c5296f01898bf0a5a8a4c890d54c94b0148ce44984da4c24e3e80adcf247c4e55694c062613953a4c2450130a72a55fad42de0225e14a7126e730142d2229c4dafc8cb54b75ac3c5b96a05a9fd5649d0c294b59c93e56ade3e17e9b5389e8935fa94b52b421ea59e9ce17090425560ea7d6ace455a7c4989329ceab52b63e10f50b54ab27c21d135590aad85bf442885284ab2fd6a055425566a89f5ba84b5166558b71faab508b710eab2fd6a932b63e50d4e15b1948c8cc4c4c54256bf48fc250f85bc409e789d49890e855694e5f91b27278afc1551a1fa8744ceaa125e47cf14250e4d626ad5581cc879a99441a1e44e3685048d0687bf45d2a91346c8327c4dc3d0aa104cc3c3cbf66a4a4898a143cc50aad3d56e2870f10a18d5f2f0e68723e498b72ae72428b787c4d4ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x80004128000000000000000000000000, 0x23afb8a40200000000000000000000000) :=
  checkBlock 10 11 19 0x898935fa7426e265fad440626599361134149533ca4912528ea0b0149aa445d662d616414b580c3c0fb1327c4492aaf0a5a0a333b8de42a4d52d915e60852983438ea161274e6529a85f8d7294692985a749cad45f91180a72c125e8e91a2949aa367212a8393b641398eb64165b22a85fc953b29468b311222667254ee9352846a4c474d6d982aa63613938a4a9d22428693d2e366089b304eb1d0af4a9394ec462a1434aa26d90d939893b653a54a349c92746e2a24e9f4ae17117eaac5a952152fd858a505d8dad60221f11041a25293a86d34c7434ad4a98a820b0f08daae731d35a3450c82c6cc621ce643d0b89a95b2b706b54887aa56612287aa45996e54bf616236852721e53987a7602d515e4a86cabc43b054207f5092b095684d97449a1d6a42c465b29523244ad4c106c8e32b4a89f9cd09569821092ea4a60a4ca75aca5021f4a105d4994e44ad42a9261254e9509b5494244b0448e4e50d133f84aa9d15212ad404d94d84fd5a44d832915ad9426167509b4a86c975252a929053a556b19364ce2534342c0bb434a96a56a4b2b84849c7c4397f0b60a063a42c2aca4349121d5356cc744fca190f1d6c8ea92ab442cd6127253d626a914e4488910b25713339cdb22566720d52950898f82cd0f3544e16c14684d9226095e75494a387d2467e6092357c5415f152e983131222267557afc0db1d3988e9b43a91250d4e739f88957a55322b442a5e1a50e2be26a112685a2a1255a952166ca020f4850fe9521eb5404214ea80ab652811424491f24d2a13944a62952b48f9294262a225098588ac4db2a13a81b4ea4aa841a4874989350ad4ad40c7442894a7ca915249c74ad8f8509a4ad14d9fc7448ceb0f858870ab1d26a474d6a9043d1475949458eab5b28d0863c84f4d279808569070144d0b3f88aa3e4a602691031d448690f242c044a90f1d498af0bb1311f9a9e42595a41a1db2995b835d0d2b2fc224ea4cc3ca1c645f8b511d3993e48aa491accbf49857a541d491a1afd4f1f11f43a1e15ebf4c84397e9327cad43e76918991322773f54a4c5f9528989c5412b1d27e84a452610e9b5a87556884a554e2b4875b8ad24ca75982449b53ad4995fc2c0fa93598899fcbf29d5e26ca7093d0d0b4893e6b14e4cc7cb356913136bf126875ac05aaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x80000128000000000000000000000000, 0x22afbca40200000000000000000000000) :=
  checkBlock 10 9 18 0x12122e8aa0c454979632785a4c294899e8a5304b18e917474c17e860a94b18ad0c90842d4a7eabcc18ac4c08b26ce68d11d4e8895288ea34b11e44c458c54d69539aae861ac4086b4c51aab3e422c854f87b4e87b454f93a81f4b9a1a7caf8b94355ac50616e52a344d8c145473a1a1a2949523a7ca34d64354eab89c3c27ca91294861a8eac60e608ab48513045cbe270f11a808a9898a92ac42a347d49c6d4b05131254c1040c75829d5582a53a46c6c879fa7b152429414ac548e87ea4d3e89c1c52c7346be562bf23e44c8ea6a3aa842a6470514d3f4d6f52628a827e3f238288788989cc5232461d5122472b87a2b3504fc7e47057ea5448d1a11b13142873a87ca3a757e92a1d407f3ac7443be6273f8aab5561053e5425cbf44667a2850e1571d89887c8d078291311d35aa5ea8d099a29014c5133a9f20878ea34f97e889c7444cbaf904fe86912bcba1948343a662aad5b94309b5fcacf517e12539d0d233a81ccf6954cc3c2b4b3a1c6495c1422d3f98845afd122b4bf265f21330f59c4c2469f212b54d83e50ea12549927d7e52c4da3b235b96615146cc50712a389224dc8c98a0e7c89191adc2849b33a12b511d91accbf498838932ce0b2b44c2bd09828912bd2b230898ea2624c957eafd4f1f097d34d651d1d438af28457a657e24cb320c419269f09941ab50f9d882c76461533108710e9f2ccfe5b8449331d4994f3f049afd4251d0f5a96e0de7f56a2c2a5474f86f2655a8e94eaf89c541ed6e50d1316a2dcb7232fd3609b9e92a734540c71f4d8f723097be6728e8872662b1357831a845f83aa1d135aa6c91adc9facd122b4a9087254e641e26af2dc1bd42b33f89ca3a8a9d419cb3469ac990af23f093a932950c689afd4e48c90884a44de1d51d0ce84a449b91aa490a26848a143ad421cb2b31095a942bf49c2c217131e4bf2267f29d5e0a89f4f29329d661093a8914988744a6c5fa0aa75a82174d4090e5ba4484823d0cf220cfe53a6c91a7c20cfe53a64b356c05aaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x8004010a020000000000000000000000, 0x22aaa8a60200000000000000000000000) :=
  checkBlock 10 9 19 0x4540f31d4cc2c0f2998da2b013a48093a27515909d22169925c3ca7450e6685a356311058cae224cdd260bd4588cf74a260e98dccc264ea22d3a0ee9958c2cab8e98db3d0a4ac5bac4e907785d3458a2674ca4909d2cf4987726484a5eb107745c4e3e02c48eb71dd160eeb140494ba6369325e22d6222e271f4b83b51a4dd6c1b5623a846ac55a89c2ce908d26d5a74b3d5657c8c14e4e9e532949da3b5622c497c86564be2642c217434ec0480cac4a6572115609955d0e162dc9933c234fd5599f4395855ab602b18886aa755e5751511b5897252a22850d685adcc17ac3c8092774a3e4bc58ba4a687722e5e932bc589261635b4688a92f2f3f5164dc7e463a453bf41266b26cf226d2e5594c4061e3b5fb2f11a48926578d5998af39860a6a8d26c76bf50a7b12349c58a5e3e4062249c41a145ca0245a3e9749ade564547491f405159a9fb2f898cf16e7ea4d152024a4b14550149a5c99a7a53e524cc29d3258cf5d233d152c52989a145885bcae522b6028ac444684d9324f2148d2d894d7cfd4bc7e3705182748cf91a86858949ab43899133a48287f0df0b29e2674d250a09b92a6433e4244d3282b542474389b04216524c99ee9498a1a2c7b093948c18099e4ccad0b578a57abc4202a52b56e929fa14980a3e1dc9c9e2938ea64f224c5391b42d2699056d6d0655a1e8f91f16f29222ab9590f11a48aae166b0972349d318ea275014c9e65e046a76524454a8523e4049d88ab425c913a885888ab24d1ac104ba171f085a1c44af4e87142c9b2aef123eabc8d2624d112bd9e99898a723f012dc244998094e2dd272f2568999efd11f15a52c065689c446792680a2a2572915a52c05158887e94e978fc6e0add10a1dd3244daa3546b1aa7f2de2a2941ac795b9aa17c7742a6c8f82e9dd0f4287357a644d94a559fc0da3ba2c9b4c8996aa261608d8fc6d0511f1fa92a149190a0a9b2acaf768fd0f546ba41132dc7c974451ad52162365b8f8971e6221ece957a654e074ca51aa711142a943883f9167a9d48d5b87f0b7458fd236371f42a5d62c9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x8004010a000800000000000000000000, 0x22aaa8a60220000000000000000000000) :=
  checkBlock 10 8 19 0x3a42c4ac92e8a94b014c4e94968625e5711058bf656255d285982f51d2125318d84ca2efd304264e64bc451b95b64286cf3588d9886790a4d8cf456174340415a795590b948609e59e25d3f33cc14c50b2b88895a74b15791127a89a1667bf48eb0460a1a891fab97a913025ed298a3442a7657111dac127e9886093a7b55867933351824cc7626fd26240532608c13087ecc50b1b6cc3c4bdb20ea9311a55906d974886c44e921b2fa792f0d61d2216a34b3da363e04ba65fa265b2e90936099e2947524ecf4694f12aa7936754bc7e3610ad947c42926d50852651a47c5299e609ace335111304c22345ca1a8342911304d54ba6c498ea3650133d0f889aa0b2d947c758dc9c49a6276a224c499132c103ad2cf68d162609724ca5e3e1ecc125c60a7f0f6cbf6563044cd1ae9222749aa444ce3a6369b2226c8ab4ae5e8dcd4304cf3086d262cf42846e3e6c91d2efd89c1411a6b569d20a5569da46cc4569aa6b3a50a20a89b04e94986b06ba1c4c35c2d5e0449d45ca963ac17abc448841a04a5a68a53a8ad304915587f222ab16c7ec6c93a2b0b4c852ab410b4347d5a245822acad30488bf6562142748588ab448b06172f358809b2811357e84d5b34347e02990d947e927887aa3e75365831d1014c88fa64a62b4812658223e9997c44f22341ee867aa6c7e8fe1acaba18469bc7f978f6474fd4469a4453a304fd7acac21e80a2b11a190949e3f0b0d99583aa4d110fe87b66867a8ad214f5366624ac3da174b085a4e965b25e3f1b4a880a3e5591f97b0493c444cd27889271b29b609117ecac8089352c9712e7ea6a5b8fc6e0add2161e2d5266269884b9fb1374811a794bcb1a19ec1ed1b589134693a97127296161743fa54798d852d278596c973ba6446c48d2d129882dd2c50d1a7ec6d2ee920a09142e274b3b8952628d2367f2269d2d81d52a74c6d2ed58f830a2b3325e1ccab4a92958913254794c9aa25dd34321a8fa5646dd2415ab270973763efd1ba12aa5375154c9ab0b8885887b3749746bf44b88ea6d2a1ec4492f1323a7ec6d1ae97a9110859b43fa95aa911152947b1fa6b217136aa741fe560ff2f8592b82a2674a655ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x8004010a000020000000000000000000, 0x22aaa8a60220800000000000000000000) :=
  checkBlock 9 9 17 0x2430f11f44e42c93744b993051262727f6c90a215929912a468972660a414216964bc4dba45442e268792a8927593110f589811f82a9329769214159e6912a8791347e0ad94686ca54f123a879e3131016cc152ec10ed212cf468977884aa24216269d64b54294ed6087f22acf4c84858274ccc19e994a98274d0c4ccf68586ea54c14160227499304e967cac14acf264fd828993049d6ec4e2204accc998958089567cae227b3a444d4ac17a83748d43c40a765611ba1a55fa7b11146e5604f255ba87c4e8686a6412efd4aba4132dd89a0a0f2828d66ecad0d0bee91d219cd7134683fc4d0152b05b2ab2363c4e9a18f189841656ed0679db0534a0c5259e8d429010ba49cfd34b3c8287710b0567a363e0275032b679327919e3f889b3d0141c143f8e910b809e59e4e90b4841e5029d878cf1fd1582aac8d06b8099e859432870119e2ae164ecad2a33d0182879099ca4d24caac8389b7622ad2423c82363f23045ca5eadd43d2a12a7912a82b74529224c9058f9d60209594b04468f21b5322647489594a350160c14f103cc15821a49921448d39809e52add498f111b948a4c7cf30512b4281e52e9122a4ba563ec9768868f256c8374a34908f30f22a071469324bcad1f4058247c3ea5d4b052563c899294609332b82b75b2b71b2304b78f852bd43ab661e0d6ad21448db246e3e7b1dac1059434f683080b054a978283cc2d013b421582930c152bd5e21e48d90d6ca2b0512926505091c9532609fa93ab894a14fd7aa1a035ca502c13f5056cc4dba23f3d3748fa743f91210b258fa644ebf49ea1a8a89576add92b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x8004010a000000000000000000000000, 0x22aaa8a60220820000000000000000000) :=
  checkBlock 10 9 18 0xb10b14a92e4cadc559312129a96f29589052acdd80882ac4ab67c4433c7e91ac95884e9d28d3f556f51fa10f4159e3fa5d62033a3b056ea64915b887933113a42967b19cd6264fefd55b640e982a5c3cb756e1d25b9451725c46e7e5b85bcfcfd3d8854ba470558a4c20a74b3d22559923a46e9d27f1b2fd041602616eadd2a102ad35458bf53aaf03054a56a3446ade9624c22c93a5adcaf958af27c5b15e42d3e3dd2d9216e5b126216ad4f95e36457a4d6f4b6e85287b58a2c265b222d6249adc14384ba42865b3dbf5629716e15a8b093a5add1a3f4162754b95e7b0b12b51a2c4af2e5fa0855892a49a356e8b91858a3458a4c2151ab729e978dc1452c1e5266cc8d1652e3620279246958584bc444c90a4152f1b016cfe9580852e37056cadd4a404cf56845adc7b0955bc8d5edd08b1ed5e22a952656e1fa20afd4bac4af22ab7918b7294444d55296e48abe16c93bc7c192892e92a2556213485568950fd46d2ab14b8d51baad4f8dd41485ab47e9d24492af50dd609d24ab65563c43794add12b3c4de2bca52b60a2949aabc325625694a1227142d5e3f064ca48d5299e962bc56b04d513afd87a2c468b17e860a95e2129608957eabca56ea4c2b66a469fa6481274b5cb04ad6e846b04d52b5e22be1e9f0f1748235ba3748d4fa2582266dd56aacd60d68d3751b0dd8da5c1b278b04d5468fe8b0fead1168583f6968b64848d0a8b45422d1b7ea5e0ab10711ae9603ecbcb699132c985916af11225c8aa644cb7413315609d23a4ada1bc4fe03593d824bb646c9ba7ab3cf14689789ccbc8e46c8c43622dd0faf111678a22ad8584cc8cdd12eb10a5b04b14692e37532d91236095a4a94b46d3246d2ecf7eaacee3a424d625c8f10c99491b4b3587f1624455a674590f376363c45883f99ed94c8cf56a355743093468ad3561e46c9733e0a1b2ab04ca74cf88ab5bb3521e8284eabc4c61e3a60ab11ba3f8d6ab6c848d0fa184ea64ad1324e99e96ab67bf50713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x8110010a000000000000000000000000, 0x22aae8a60200000000000000000000000) :=
  checkBlock 7 9 11 0x609ea8d232474ad3260a2b65211af589850c142a52650b5423aa96a883a2ec946bd666a7029cb38e8b30ce83a8657054685588319e568d305ea2bc11a8359a8448a3a28459d2656a96ab3c1419fa47138e92310689aa65613e992a41371d5b94e14f2341d4229cad89f9599d528d7e8a74ac8ec4c474ea2571744c8996f1d46aa5ead9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x8010011a000000000000000000000000, 0x22bae8a60200000000000000000000000) :=
  checkBlock 7 8 11 0x23e57bb429daa13953c7c8394eaf76a4412ed5538af05ba5e3e59a4426d5a59a15db2111b3d63e145414f23fc7caf5683b8b342a5c4b842bd566a394e25ca78fa85622148da9c9b27cb708fa152e55ac4af083428ee57ab5dafd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x8010010a000000000000000000000000, 0x22bae8a70200000000000000000000000) :=
  checkBlock 10 8 17 0x4d5256089557bb43a82359e957a89576895bb58215eed54c8423b3344c974e51a11b330a94194e4ac6ddad9162475b286a0e0eecf29ced11a4a952d98d84692a56b3c4b9824ab6626fd047d1a2359e7703aa6d9ea11430d56892aa424d66c129230446aa5272118258846d2b54b3d2946886aa4419368d29c9555b65da24453a72149679db458eaa44f51a5094d769492cc4ad1aa92b42451a23645acc914d88ea9c9326d52a167c842a4a7139a6a1a8d8f99f096a82ceb649a845095aa70b123526ed1364b829d1aa92cd2655b3c474ad3b93e304cf3b53623a7b53876a54b14252b0b129cb71d27d2e0ee9523ab123aa72b5422129520e3b6564acc12129511aed8e9d453a0e9f0be1e52a8983cd8d4ead55c7c2c50a548992c54255860c7485136132559275b33d062654f55060c76264e450c754f35468ab05724c995899e55a0c83a7d2ad97ec8c33c8fac453c355a09f8ea548510a5691b8fa9c56895c7d2a47c5092e41c5c9942ac49292a1571f56b3c4a84994e4ba149558a3ad97e826e469512a15a55a552595c8423aa92c4ad288ad678d95585692a511b2ab95bf44f95a12aab2cca75784e55a54cd424552152ab9a9fa958f842aa455a55b31b7685393d679daa913d2a54e1e4a9768ad15aa967c8446d4e67c25ab190af2b4a72cd9e769071338ea9cb11660d59e9635d95a3a2853d56b3c57a56257072b4cf8f883a7deaed5491f0f58e95aa70914691f56b3c5983d54e852353e2bd2217ca72bd5aed60841ce22dcaf4190726d2b2b20e2bcb741cab10d83d55220a15389b29e3e33cc189a363a1c44b8c155a0e8d26c41e7e41cce57aa420eb621a9b6084dc7ddab795ccc475ea27c27d4e8fa5667cf493883c9d425895627f130be50a9d07549831d4689f2bcab11ac12c44f89b20e8395aa5db1b6c8a9354951272a51aa111d46b644cc49942cf4695ab31525593e2ac97c8e3a2ac4dc8d5b1f23a6c82ce7a8fac42a52650b3c2c506304714db651a33daa266832cc22966cf56cae121da6cd6c6cc1c26e3e41d4e9f28a52cb198852e3f314fd9e6cc7426c9aa563e5994ead1b23654e599274d45064e9abb60e26b0726cad8fc6c4a829e9658cc48fb3c97b663a304cf56c4c509361841856e9f09b549d52a2bcb31354c60f1f58892a32a4a4c60a0e304ad4dc7dda12e589f4339628513244d5241d13508b74d8549ac7f0ce84a4d068d14da0a122a4af4193e956ccadfb05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x2000008040010a000000000000000000000000, 0x22abe8a60200000000000000000000000) :=
  checkBlock 9 9 16 0x10533c8ca427ea6c64885cbde257ccf87d0c26d0590cc45363282856952c9153057e832617211fa83c14c1788fd484b14bc2a5fb0587acca699e23254ade0a0b38c94490a33057e9050952881f632b92cca982bf4dd0839acb3548fd5c90760bc692930cf026d0a95a699e55ce6323244b956a90710f2a72e4a9a0a52c182846d9e2dca6b54cf4b95719046ab42eb4156c6636294b325d6e49c80aa583050b3568855b8a59ecb329a3c8ea976ab26424e410a6a92b4d4b9571929652e9254856d264248ca6cc6330509da691b59a4683b25fb1f04955260ade0a6a82ac9b4aa96a92964e83cce582dd145305520c1a793ea990c163627e6eadc9081ad52b33a85294e8d67b544b94e5599e414ab20acf37536c187bd4414dd498dd4d887a86594c51f5388289541552233055887b55a0c4aa0a1ec97549055ca6c255560be8d2550f82a9dfa20a4640fb4f27d0d9f92f055490558a0c879ba4b87914b055ca6d6e1ba9f294ab046a9446aae426e8cf2acf2214998915b9728d12146956a582a6c3c92e4bd276e893a1e852960aa7608f10a56ea54b1020e4e54c6cf5a0841c6cf194c160ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x8040010a000000000000000000000000, 0x2000022abe8a60200000000000000000000000) :=
  checkBlock 10 8 17 0x4550b314050d20a9310d60b64182d98e86e9932f8a8d90f2c12b61f430d9234dd324974583c90182b055624e5b952c112160a348288e94b4faddb2dd0b72a62ac9121414dd60aacd63043c8569e56e36521405830515a4e82e4a2b7274d58ab25371f18221592214a92dc5592ec18288325c2dd93212c5058a92124b057884bd053d50a9b2acaf87acc4565e58a0a3245bc1486a3e6eb6482bc4f6414f11e24060a97458a926a54c14f155c1c47c47d527eb0447d2a67b554e3245d10620ef1192fd539e46ca2a7ea5414efd41d2a3c5211b278aa4fda69d447d5a83ca4304aaa1e64bf54e2bd662ab511529abc4a2a6a64bf60f053d856bf42c5fa788839785695ef113efd82c1c19f5b908fd1fa99c1e0a15b0558acd160c93dc7caf23ead1fa8a91f48490b654e41566c111f15eb17e8773f52782c1d5633c33e32930b98292ad914b3d8b9458954bd3b1f14b4bd214e89d13afd8f8eead2424a8b31e51f2569a4859ed523a87901979014c64211a19d0a9f2b50143e0ac14dc8c4c592374c9a18a9234dd49882a7ccf0a52c4a982a4e0e0afa163280c84b1598609ba16d2a649634302ec6453b264227a85106a982acc24dba5596212a931f464ace0b07578a92ac4559210ab76e956950dd98a9c29f214cebe649566e825c935baa4c182acc6e894aa60b077a85c90a558a55bc645c92b4303c9644fa1efd8c9827aa9c6e841c6562246b1127aa8fa54a4448c833ea7e0b076c84c5072cccfafab49f0f2838d58093e9718256a422675f49e024f8539675514e4d9829f2a69aa42ad468aad3c5496e0ee599d583010a69f4bc148ca6a2024895aa73c8910cf8ca73153652a15ab9465291830182b74535aa838b34bdfa0ad3554e7f0d52cc8990a0a9baf8469127b27c3aa0a2625f224f9afa6e9620a5f01ed2ad5548955ba6c3d9216aa9c4950a7ea0a41562b34bb243d53a4053927d522c5053d89f325fa3f48aa447e9dd5a484244ad2a6b280c14dd60aae3f1b1ea6a88d3242a592b311b8cc7e4211a6e91f4d8854595ead0b94d91553a0ec94a856890ab63287a345994ec9588b729229d5ead28659c0491c1c4c42155a52c65e2dda682bde2d53f4839363c5bb2f16678a1e1aab364c840f560ae4ad47d365788cbc60e3f47c9baad304f5539e4c62553d4841b3233c94e3d5670f12329e86405233651583bc436478a1e6c9ae5e41c56a6c3c582a73c8d94ab74a491b7a8f13f41fd3a44abcf553897a2a6b101a495f215992f8385696e6a9672124a90bf63ec93a89c9eb1b23e579b2fd1362567e20efd3c49b3c83f52b074585994b213f63ead11b7aa3e2bcd990b05570b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x8000410a000000000000000000000000, 0x22afe8a60200000000000000000000000) :=
  checkBlock 10 9 18 0x24ea75696f09085a18a55bb6447c8f967272de1224f2519256c7dfb0b042b656e80813b3156a72fd8f80fe4d9d55a5bc24d921e0f6a7365fb230ad848a72cc4f99256c7dfb0b9e9e48891f489352af454443f93688ce4202b32d936794e856b3cb716eaf87813e364d55e9941c10a7f0678da6d0b4ca0ea504b994854c94b25d1b43d4ab76c8599d45994b35a7456923495930b10f5b841aad3a2acb721542d915e2cd3a43d722bc85052e6b112bc9e9d56b3dfb131424b82cc9b94c4cb9255262554e44c7b054657139483ac4df2851660b33ace6264ab553a1d51d4140a72ea249588853a24956aa0b016088885799f1329c85acdaa9d2dc2629b5391722653b5505808b385b061e50cb72224e5925594342cd72f13629d0a839821929b41d6e952726080b8ce5428542d015b9d4ab64a53138a89b1054da941e51a4da9c5c91a85889ce6368ac1c43e5e2731d43e2682824d0687c4c3690b058d92b22635a6d721dc9b1054dc3d4ab7025d425c9d63a23e5097242ccc9ac6e0ac16c81ed9245d72a721ed91924e86333d730b1825c842cea55b24933654243c87b642849d304ea325570b35cbc53622649113263614d889ab2b3263e1032b6c99e304c9182b3192b9859e429e923ca724d5b2950974086ccd515a08d90b992b3cd532672272cf32623137ebd42869b5ba5645459c2daa234b75c92b0d5a49430b5683d6026c8931de170707d808f54ae169b115a595687860d0d4e12950a0c7aaae0e4050f1ea4f850d9686a708d24557078592942c53abc8c853c3cab85d2494a0e43e16f51fad9959ae5e33c5096e9b2628c90b3d4a13066a0f53a932c18ea9c5b8126b38eb3daa2dd7210a7540457a9d5a0fd539268e99ea114eaf10ad94ccf42e51a2dcc141cea29e3a42daa2855723a85a0ed94ccbcf226450adcc1126948c12525cadcad8e850a24996ac544f9662cc42a2ab92952623a7ed944fe3a7eb551550895ca460c75eb0b08b528c1244990d5266325ba955e16e6aa95eb0103b99d56578b9838b97e8992bc9ca1e08b879ae3aa50f535a16a15bb6626f1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x8000010a000000000000000000000000, 0x22afeca60200000000000000000000000) :=
  checkBlock 9 9 17 0x8ecad131f20cf8ec4d4ac10a998a6a7c92b44c95a9c2573125ccf46cd4454cf89c749892e898ab33d4eb17e83587545d072b1064dc4d6e2acb725c0a152c4cc63c889942a56781ad3a812247955a6c255faa760c3c1c5520a120e5680aa66614a4b88d15e8322c9783a9b2b5b9210a52553733608932949b30429487a84ba14ea53053e8511a2356e42aa637051230a15387d285532b83842cef1329c80a262a48d82c1c8ea0a83835916265371d41626b752882aa4b929489905536568d087a3494a0243c978ea9626b77a85b899226b750952256899a5728520e7a855cf42e4a14d94f2f0a75484bcf51d5c828aab33d8543059589924698c7495a3b0589a35fa1672541c4286b264529328b57835a1418cbaa1448abc75271313644c7b2927a95f2b09b89c542627554a4e2a4ad3d937338293141482acc4c4a4b04af8ac4c424c14982a4ce8d474c150867284c907b59a0ea923ac17acccd6a70a71829b8983ca6484932a5498b329c44a42a57a81fcee539669923aa504852f35a2e264f4839672709f35c6656ad57c04828a1295ea8381747959a2c8ca029b9189e9530546453906af2429e83aaa50182d245394252bd656cf12b4d85f12b50b3d4e22ccf5989b1434d9194560e0a5306328ad350f22a75539ae5e0f933e327aa569b41c5baccf220298acc4be932b14e25eaf8087529e7e142569d456c0464bf515a4c1e424cd2f12b23849a6ca718298931579ae9624ca791d345387aa6cb708935a4d52568538fa9157848d3649cfcaf14d47526c1509d424d5e2bcf29989c2daaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x200080010108020000000000000000000000, 0x22aaa8a62200000000000000000000000) :=
  checkBlock 10 9 18 0x1111baf511f6a96a2d5ba7ace4558b52e4fd49c9c768b13b60a226936eaa4748e947c4249e24c9954a2a6f0ed3153218b253d446c7daa978284bc5449cde4152ed56e854ba4dd0f98a88aa4d6ad55f88aa3eb53b45a9da354ed74a0f230d550523978d513b4e9aa6f07d4ca5e262d57edd9c850ba4ed0af4c8fd4988fbf64e1ea88932679ec9b0769ee4a469aa89a4d53050d57a8d58496a7eb76567516a8288d274e22329d1629713a6f2a48a952233153e8374d69d2a55e936a88ca226ea7424e0a5f9baa94c857c652317e74a22b503a5272324b199dbb444c4ec662a58b54f505f933154993d264d54e9dadd9c85796293264355ba9d18a3b5ba61094b753a589db391ea2d58b2720a5a97e274ed6eaa656830c594a168a89d31505a69da3d42d423506ed47d528ac148a9ea4558abf3d923121455da52825d268fc847962c641f25062a9333e26dd0691dcaf24c8a975da0934bc858b0522a2724ec1d4f7398ab752612f054558abf4c824caf8cb148c92e55bb4f508d6284f51aa976c15d209762c646798a33dda57449aa657055ba44126bf628b118a5aafe2a769158285a8a516a9354c144f56a8ab74126c53d57e055d464a294b549aa51582c1cf62329d3b43cb148a83da4c7d549da62c14272a2a443eaa54a126a91d60a116931d49d8ab75322ac76c640eaa97694a62c1422d4a54b756e2942257e24d626294a6d2326ec2415e8aa0e320f5b4a727908135cbc499328ac4dba9d1134e889a749b2962226d5e27247e2b13233050795794abf49ad5ab01049c95074053212680a64a52856e0f2d53f56a25c1752701454fd16a50a2a3f562d55f8559424b926b12fc265565f8bf4f52701121859da809015fc1e46294792440934c97e712e63e83a0327111405331504cd26022c4d520258a647e972b78fa5e0ae5082c7d2e5295e11a9b0898fa5dfa0ed57a444451a1d56a48a6c2448d5fa0a454dd88a94375ea8888a9da6b20d223f536a93d854a94729bb0b0da44d2172a2448425caf052d8829d55eed0e52964289b3d327490102d9d5058f9057abb4769421433d4159ee508a9fd420fe3ea5c9954b756ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x2080010108020000000000000000000000, 0x20022aaa8a62200000000000000000000000) :=
  checkBlock 8 9 14 0x1191230d027526ab116bf4889164c54909215a853cbd92e516a13add2acbf2d65627443ad5ca0815a94346a9c5a91a5fa6d92fd05fb74c58484f54a6eb262a50dca232b50bf2ae5664c3448857a457e5582be4a9164c541627a8d341559215a844ccc469232164b960e26323116bf1ba5f89ea4d6a12149ad4b12fceb2b15615f235ab940812ead5164e448e123caa51a48d36c97e9ec2754a469da1e49d628bf3749d17e9115e22c54c85132fd4a15277445bac98a8494a14688b3b57e49dba750a99288f9dc9097eaf768398f2756eb25fa2427712590a4ca114249ac4243493b92520e935591343507272fd5095f2301bd1276abd160eaaf47d119094947e263cb25ca9914d8c8dd7e824e4add8481fa8189a628f829e3efd95c8c42656dd3a8dd80893083c4d2142526b5093d661a8aa85cad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x20080010108020000000000000000000000, 0x20222aaa8a62200000000000000000000000) :=
  checkBlock 8 8 14 0xc518a869eae9444abb544add291a3264c1c7a9aa64adc1199da74b59c9921929b2ac55a2cc513f22e4add13b8c9ba4e50155a7532152dd18a7a8996ec0467b256e08b4ea0c918a11329d6e850a2d07392ae8fc05ab151ea6793b046a2d331f20e462744ba2a4d99e9913a67a0dba48c16e73509eab19591f16a8aa9c4d956cf64bf48f81431f485fa9f9cc33cb17ea033911f97c54508b149a3e974c8133398fbf5210fda1a0ecf405156a88ac1c7e8a7292b1978b14560e992668ab560ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x80010108020000000000000000000000, 0x22222aaa8a62200000000000000000000000) :=
  checkBlock 10 8 17 0xa90e97a9530707b7aad43561a889dabf0b73a5dac9046b14ed74833cf6836a841b14a53556f19086ac5aa2658a1aa7b1326ac1d1a0ea1327962c1cb7489073556a24aed33c589db3f16e3a8d52dd62791aaaf54c1421abf0732a60a4e8a52d4cf275bb113d811b256296b190499b58a119499ed1b05749053248281b64a9cb3d4233d4add5b841a4ca50c546a1a27297a0d3b190a93696a46c1449880afd4a468835493add6ac245a8a1222b53d5926a9116e85a8ea46aa52782817d7e82a84f55882fe4e54a121525b2fceb050fe13997a0a5b132bf3ab742d41acb68d53b263e20a8b2744ca0a5593a9376bf43d6422dcfd2661a2429cc1d6a0b149c1c2ac84a823b6729383a227b20247d4a5083c94a9328562d55f8fd2647e83ca24a1a34f644532a723eed16e83a224e51190b3d92053b54b786884afcd58f857ccc52c0622731fa23e99425aa17f1f33d018382c5264c96c50932832ad6f2782b948c905838ed314d50c53bade762d47b12b4e4f6d50f26aadd0749895c1c2a506d55784593b1f05fc04ed29d4a1edba4eabc4be7e5f8dd458a525e5fb755f251924ee7e37516b7045ac51f0a52657e4eabe02d58a83c883589930d09395956c521a15d5fa4501629ec55446b3d3a4956a07192a358ae92020e27d4358a33dbab71622349d33c20e979d95f331158c8cf74ce5064ec9320e5bb3c3768a82a1b1f9584bac46289b52afe02d5848b1414418bf2c50549cac4b9268b02fd4aaf4ee664bc52afd058f84061299afd21415267b149809578683257280c563e0649765e28563159290d40480a1ab148424f3599a430583a64285054989b264a5285056798a21a9705b86a8562b72128a8bf4145fa0b15499214553a10d4cc1452afe0213b46c84a14159e1324985bced2e50c3422d2e9d58b55ca39486c5482a0eed1061167b64a0ea716e90a0e74883aad62cf0ab419ca0f65b88d2addb2b1da424b68303d92d62e59da4c869ca828d50b655917434bd4e3262aa10f286a0a3262a1054c9d5077684cd0472b559eaf058a34ed928b1539ba28b31425392a284a724bc46ac505539ba759590912f39132142b184c9482ae5ca50d3d1da539ec4397e8d02d95e7b22a8b25d4f2f64c7dfb23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x2080040108020000000000000000000000, 0x22aab8a62200000000000000000000000) :=
  checkBlock 10 8 20 0x41c56b3c67880a3e87485aaf107ea1d9edd2c44a43d8ff2f48450ac43a99e588991d929444fd1631546e874164895b54b70a6cadaa4cc9983c85e2324ad35407b95b5456c1de208b1f99e215113dcad1b1114c9430764c8441cd55288550ac6be47087678234a590c1cc107b90845a57218093f83a26d578839a2442a0e6aa9446d07358f558a260851fd6245d7daaa1116539252e43b95e5d908f289a659246c8da4f2f44c5094e4bd134cb24264879ea26cf6e9bc5a9ba26452a2c7b6485bc9d3346c4c8931f5aa64cbcf22728d25ea50992b4a6cf11f46926294cf08b4ca4dba154cf24d42b74394116f3d0d52956b0116e2dd42579172b46c556ae5794249ca13c48eb269307908fd264d52b49321c1aa5299f390ee578de67cfe86839cc649826a95a8b8985ba5e769dc524196ba874ca149320e6ab244c869679263549933d162dcfd1faad43a8563230909d44ce43158391107533d6ea124250869272a195c3421d6e60bd4be039a6479ac839a6692476227704c9db1548a4c3a96208d47562734ca848aa4e9cbd64a0e68b2949d242c1122398f258a654e252083975329393d24978ad27563112665bbd6022dc8992f24f411e6029924a1e60289ab412745c1c484b180c6e9225e8744d8221d6e9308b898f220e7346d6233c9321d6e11a9324a83a267560843ac49d56a86463d4286a744937110a148adc495133b942996485b9fc9308d2464e498ad8a83fa349d244d72f0e61cd6e304234a134a52b793a2a7e83fab6128707388a2a9187348d8256c4dba26444d4a4693250ab47aa0eb707ac750789b05e2ab073a1a3616299122b73a8c96e8c93b42c532551ba91192b9429091094691d4c99221d63495089925e35b255e51c84cbc57937438882456e4ccbd1b2868525e2b49d58c44af8084291d295435bcf45594a0eb2508da4a4b1164cbc7e84ec44fd4296eb17a8ed444d50ab266226a9ec9d9aab716e4c8a13d64a324ed7e9ab3d13d5095e09964943492be4a88c844580fce6995586a9fa853d42b4d223557113d845a64a15bac4438f6284f508b889ea57d74c21293d8a1438ac6f0a12bc993796e4394e8b42cbe570f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x20080040108020000000000000000000000, 0x222aab8a62200000000000000000000000) :=
  checkBlock 9 10 18 0x9909cd0e22137114c95aa532414256a0c889faaba18ab23636cf1925598a494e908d64bf59e4e51f3044ea024994a6aa6c588d54d8d598bf4c5ab8c122a7e92f1f22a62d5c47d1a8a85cac5fa8b1924e4508bf64c549d405aa10a64942771fab7a7e6e8772bcfd648f27367a6c3f4ee22a7ed5d2667a7eaba187eac4c5060a36721631f7ea2c314e949aae5e12195956cf83c8c80a7613b53b2435b54c60e7251fb3b0e946932578569d28d3ba6d9e2c40cf39c94fd4c9831d0ad98cec2c4e67e9828aa8460bd55625c6318a871aa6491a7ea2c9498b2b115a198a7ecec469fa2b70d4567645542305eaab978fd0ab3b99297054d368d2c4a767a14629fb3b0c94295660bd6370f1d21828d978e92668d83933088c048e6796b1b4d8b908d2b51695ac488aac2529342a2a29d155599e5896b1b1325c915559624ad1b67c1e6a156a7079989d2b1236cf7ec1429d1a11a7f608ab2360e455012942662a6494a214931fc91c05ab574d874a0ec924a324998a8833f91a1326495c4c5012da4c8a926bf4db541a48d4c8499eb1d0fa8d6095aaba1822526c12b58af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x200080040108020000000000000000000000, 0x2222aab8a62200000000000000000000000) :=
  checkBlock 10 9 19 0x1dcd29911a3e972930ad8088d2259e23474a658a9b136528a52c60a235926e9fc1bacf3b8bf3263e325ea182ab132dd26a5bc14e92fd26910e95584053226dd3490ab74a03113d61e1e5ba0629365d55ba40f2934db557e9d0934694a5893b6a894ba42125b8f88f9d28d889eb55648679dc4057e9796293918809dc2fe52679d280c4429d923256ef58792f192bf6e9845596e3d467992711927f23e7699e8d15a4c91f50adcfa09e9fd92b12fc6e9622757f35123909621626d275292ad7e8d08d22d5622dbab7528dd3246eadd7248c1ab5f64a47210a0a751a6a846aad9e64ba4648756a8c11ed56bf4dce409949cad01132b141d56979d22944edaa9318a80aad7e1d26aa9cbf0afa24fe418a545956b11d2cf649015051d14e80cbc4eafdba1dc5753d80a4c284349369374a0283b3e4633c424e96796233e232b15b0141c6e97214a469325d2d4b65fc7e0b2701365fadb3cb14cdd202364a9b74b3cb1508ed11a2e5fa62ac4359da223013b666b70909fa99a4a221fb494692b4f474c9542cf8786a99e58d24588ad94c440d59ea859e58ba43ac1ced2925c87d24c5d354b71f10620d115bc060a2027b0b211144d25364a51f3893d26e029313a126712354ab10f626cb129526d55f9394a52f08d26d2680afc2352680c14294991332f0fe49c1602b70a52660252447d4b2982b3dba0f64d96cbf13d2354a7eac44c962ed0489fd424154a08d959fb490fd74c943fd0c7d4db3d9285047e8343649ba1eac948c9396e64b765e1425b9aac95886496c10655ade930714947d325cc060a1426f091214525074a4a680a4d4a7131428294a0a7b23ec942982101429ec9d13a936aa6d7f15105498850e23f9a4828712650549ae5621d22860a5f96a930e23fac48d1da4c9014146b2fcb5499f49b6a8c5077a394e1f52699105264b11bb3b3b83c91a6988ab4959ea808ed43d23909118284695b293d5d2c1558768ea6b264d506ba7a3f2f06b8790791c841ae1e83a3e2fac4404b1a4a224454f8fc156e1327490b212c4bf0ed6a9d29b17e7496343112538ab58c9c2c63e76bf44889da1435c7dda1a4349d48d58add9297 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x2000080040108020000000000000000000000, 0x22222aab8a62200000000000000000000000) :=
  checkBlock 10 8 22 0x6aa746ac042349b3b9fa11b21414bf21d0a2fd5eed25e12f4c95a8d3f50e04c9cd42fd55ac413285a488b58adc1826ac35da629625ba0e2449d0ed4696e8b1ba64a6d070ed4585b22e863b54311586d6cf63156e83cecee2dc6490d6a9625bc55421da991dac90bf809dad55795c305564d843b04d53a4b706a921415da4e98a589ec4dadd0a5097caf0c5808b14be4a4952f568929ba80aad8205745ac44d956c55b9dc405aa285d2bfad8e93548acbc0ee2f8e68d2ad8ab7a784364eb103aa34c54295e9d9ec20b4997a2c23925404eeab83ccc495aa5b864c94b73f50e21c4c8b552844bf4b7649ec1328d769925ba2e5e13583a5e7ebb60a1ecc93043d92e5093a192ed0a19cc7e31a249d4db557e10b0711ab716e9721c41c5b4bcac5f8ad46842a35324e9ec4b92f212ad0e7074684255a571ec9ca123ba1cb97e8973256e8b58c7c2d899304e99a8a5468b17e85f9e2ed6296e20aed20a58ccc74852972b13a43fa1a0e1425892e8337490a0a7d1623cae56e5b0e9788c15f8a52c51a3b5fa3b58a5b907234fd2de0a7b9d88321c25d32ed1fad51fa62c1c2b9094157e5b8853c4af0fd5f8f258d74b70857e96f05b19ec2e5623a4f642450e3efd9784bae4695b88d3f44bcb1ae8fd3c60a7b1da8098b07097414a13e972b7b18fd3144b8793e972b79f96e56414bf085828692e52eb11624c8fa57b546a9d258a342e562494af13ab976bf4438912e429a1d3221cb958add1610d46a0a10ac15fbb48097e3c9d2a1a0a3a45fcccf6d529a7490e4148fa84dd08d62a0a8f9e66620a6ea14792dadd360d3214147ecbcb116225d8ae90e98e8dd3a61a3a501456868284bb165e4060ec1097628752352226c4065e8ea44ae92e694c942b755a4c3f642415d28f88b11f7ea4a748796aa6ca613242a6c356b680c843f4d545956b10d51ab258485697d4f86ba6ae22c1cd561327329516b108b4988b508a108b50c761e10f45956691925095a9b86ba686212789fae949418a5b49cac98962285d2294af82a2c749622c5053a4eeab8385295d4c83c90f41ce63ececa14187d4996c0831dcae790699d926e911ab1085398ee874c8dd52a2c6a95a2b427a353d4395b4ad019091d23450b54fd828c92128d15a469dc9311a1d522438f2a174a6c8091d2b483a364241cfd828264eb1d05f489164ece68d74aad6ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x80040108020000000000000000000000, 0x222222aab8a62200000000000000000000000) :=
  checkBlock 10 9 21 0xb133c62a9d2524a7ea0e5b9d250943495073f4e97ac750104f14e97499421fa7b2dc74a0e5ba0c3ca9deb0d0929cd8a49c264d2b13a59e2c4939268329e664bc2b49d3f932b180c448389310129cf660bd43a58a80c455611aad67820d01499e4e96aad4768ed3551214ab12f92522276a944453a76b547e8931a60e88ac4e224cd512688ac50620e9d30434827642809c60ea51113d8629db2560aac1a53b2ae0e7e91d0ab99c45d2b109d2c4f274b5682bf1d21da58d25aa25c8fb3ced5b92114d8fbf45794d8fb54508af2859ee9016d368d2859e47ca158ade1a1d3431628fb5458956bf888909627b3b44c642cf838468fa7ec84999db25092add9e7e9aa47ca158c240fd2dcb15c9433554e5b2fe3e16ecf0679b56e6a94ab1508a71d2cf5782dcf7393a5eb0d0a78f86ac348d3f56250d9f11aa899485113f4d50d242bb42add25b93324f3b4a4aba1888a34fd5f8a510a52a1daab11d22c60e4e474c9e863eb3e82c92227e88733daa29c4458a76a025384c95a539cd62ab0695889b22c8374b3e863d4768b17e88725d8b5b0b13b4c54a488aacc21166f21cc5428bf4b9ac5892e11a61214de55a9e5e2227a9119989b2359e3d4889ea579ac7ea9c26dd25891acf30d748895e162fd539cc4a4d65399e0d59ea9dfa3248891a44592cf4da14f63b441ac4929422c623330975697252929106a125d62215da136444f574a34b1629ac244f64387a942e93087aa1b251ea588ad889aa693b50a93b3d6f0f23e2c61211a52c4507222b799a1e2c423622609d3351326a94a76a6c589dafd2224cd1f50adce641c9b20294adcaf1015bc441aa83d05312e5293a61a2029b10160adc832fe23333f4355361da3fd7c509aa5b14267a0d6e192ed7ec8414e7b4682b59f114d8a77e8ed2c4cf5bc3d0a4850f4d49b090a125cac4938f84cc84c12e50f76bf494849ca490a125cc7d6215b214450f8082e61a9347ddab74b8d5324b12ac889fa265aa930e2888e9679723554e80dac435622e63e14274a0ca73259e2ba56a64b980c1c3f847d2e4cd06a110e9312ed558886a851147d9e2831180ade4f050ed609d2304e914912f1f9391d12f1f4db54a63546a956bf0cf7aa1e84ba68647424a6aa15da538e967c3c4149b0ed40536bf6ac7cf64d5271013b4e262afce910147e4e62c860ef111f40480a4f051394cd264eafe221a5091fd5a132c1274609327ea9c0d2ad3049988c0556234996484bae48ea6425e5e82c7c8295a47d112228fa4d321330552c056e2227b08587adc4255a264ad0fe4590ea55bcf43c99216f27056a6cd28588c159edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x200080100108020000000000000000000000, 0x22aaf8a62200000000000000000000000) :=
  checkBlock 9 8 16 0x1390ed54c144451a7c94e2a5da2358b0f18a2360a26676a741ec234f69d99892a35daa911ac587b547ea0a08d25e9ea93f4c587ac47e962c919e1da992b50a07f4b99ead126c516256b561215aab60810f9da233d6a9ea088a367ad527af564a9cc55a9a42668329e762344e49d4192f19152aa8a97ac1526414414feb51ea9d20a25deaa70f93a8c146875275eaed55845deab50974287f7abb59213d5495b0524664887a34c99dbb411d2346b159e9111a1431d11187bd4226778e9eb294e830c750f276ad15a971fa4e8991212e8f6758eaa58a17e752b48e854c14bf3a95ac56a9922ac97266c90e224739928f95584ce4a3fa15933b09d2364a8286110a46a4592f5768f94751115a24d530520a0be92d54a1ce64624a82a153b87a340be89c155a13a54ab5aaa110f2aa0a24d8a3b672126ed1414163a87b1552ab1fa0e292bb5053f50ac967a6c2a50541a1e0f70f2fc2d4a187854a4ca12320a931c64f69d41a9c0f6834e97e20d26c513a5484e4f69d87bb5aa414414c50f645b54f250c3d9e06d3f51248ad4106912650aed24a7e89b56b3d92af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x20080100108020000000000000000000000, 0x20022aaf8a62200000000000000000000000) :=
  checkBlock 8 8 14 0x4e9512de523d59e11a4ea4c60bd58aab3242b4d56798b23048add8a83c64538435420ef1d7aa75560ad35a1cab27562474f562854d6c8690a9298a13b1d7aa6c5698a245eaab6784d9eaab05a9a4f555a9cb11ea57b165e0c17ab142b5221dd52cf5bc3c25d0a7a84ba4d6e2a49b23af52b50f5589321e265933b03ad0e1e23b2343d1a215929b0469ce767a926ab67bf42356a22cd541cab5390510f3ca34fd2b43d61e56adc4693656b558af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x80100108020000000000000000000000, 0x22022aaf8a62200000000000000000000000) :=
  checkBlock 10 9 19 0x49ac4cf849eb0518a3d4d53159ef10a93f4af3165e234f628467bd56f0f04b922c533cfd8287aac4829fac502347bada1d0a485eaed16e5498acf8782b556c518a6ab3de34920a7e85f846936cf879e2853d96e324cf14c3559eb750890d05053c41396aa74b126ca93f4f70f7a890a0a325e27edac3d50958835c3dda3c4275ea769530f679ec4260a64ade925f24218a9118af12d467a0e851fa90a4e7606a9ee1ecf3255e1216a96a62c3c4f60b09889193f5052330918a4850a424c543e5e2d4c524cf643d6f3b18a4641527b6798b0f6a992afad9093549d3f41628587bb44250e20acf488ab2dc21d2e5493a489accf87b16927108ca4ccf35884a4d562fcaf24ccf1588cbb46a9325a956c510558c242c4ed43bf42ad8a588851aa43bd5db0f97867a44879325493a85444099aa4fd8796a5f4ebd413acf48a4c4e884c650f3c59e64abcf627490ca478a0a84b3ced838c52a4122ad3d59e3d4937698b211dafd2663559e20a972449362c256e830bf4a44cb553a3d423a86a1daa4ec242127350926117a0c3deafd588788b72c612354164f24255278aad3648a4c20b3d276128ec441b52624d3a40abd8a3d42c47bad82a562649ee660ab4ea428d2c4c11824badc2b62ae425546a0aa97ac3c2c4c924d0a8ebf5da46511354468836a846aa52782c24c908b1aa26c8d7a9db532ae863b51124420daaaf1394e9334dbd4f6122f55bc3c32450a35ea2358a11af5132af6abc59f2516a87867c34d584862ad4769aa5ac84c10ad6296267c24e6425071aab7939e220a0a93dc3dda26ca7aad8b330d546962558f6a71e2355392a4629aaf14d9091e49d2a556cf18a15afd588fd7687896f4f41e66286878fc2b5fa43cf1629aab70d578c1d9e0c13991684d0c7b41d4f3b3b8458992b6426089da65faed2741163da0daa64864a6c325361252aa64b12249d549ee1e839e33303dc3daaa70f1839072da564e846887a35fa992751643c4e52b8b95a87a350513243dda56a0ac94db3d0a2d441bc48e99e3c58b090ed958548f2c52d5561d4b545a1c1e325959090c5849e3258ea6c2658a11a4192f5b29dda5a855ccccf848c52d5e291498434fd55a7422daa55a9c84850caa5396e730aa8b7e9aa4eac42dc8541e0a4844ec350523a82c255a2b4f12429b6ab3d4323 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x200080400108020000000000000000000000, 0x22abf8a62200000000000000000000000) :=
  checkBlock 9 8 17 0x464dd23e7ab242354a25d1901ea7b9ca6e1e41abd922ad5a912822e63246592fd08091af52be1e4ad1f202157397aa770f64864a1464d44fd4e63210b4310a6a97464a3e11ab73550f7ace5baa904ca9c930b949abe32809ea23f193d52346847cf548ce46aaa48fc55ba354fd23e6ac548a9aaa964847d6e49a7697126354ad1ed5e8343c57a3e7a9312731912f1f9d841a02a92943ab04ad0976094a514f529552b794b7426cf623f153f4429aa2e62b199d91515e122a93da1454ade52c935cbc27618a92b04ad8fd055613924a634299e4ca4424aa9214699da3ead091355265451f4c8b724cd69723e4890149aaca3a721aa9357a0e324ec5b94a558adadca709d9c952d546bd61e01ecaaa90f69192a622335b80842d23259da1429d01af806b42a5d235f92a3226ca726442932976ac7c489014951f429254051f0c63794e9954abd9321147326427e825f553ec5521192a3aa43f6aa42922569934f8c88c860a5d15aaa4442ab4c98389599250556a90a980a3295a5c214c92d864aa515558b7232fd15a4090a4c9565bb252f4f0854684cb248d2d846aa5565d8f82a329549ec245ba41848c94dd2e49929d93191193250a62842a4c3ba64c954c0441849522a93f593072be05d4c96d931f57842c84496524991a4047525680a4c4db250a10664a4428a8594a432f21e8d5baa4485525cb05eb05192558ad324538992a4139a7d45267d22a4eae506106855682dd2e6964c645c90a34882a155a64c1e761650115a80c144e90154a2aab0694b956c98f88508990aa5052ac54b25eab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x2080400108020000000000000000000000, 0x20022abf8a62200000000000000000000000) :=
  checkBlock 9 8 16 0x495ab2b2dc2a4de45ab44ad0a49c8c15a9d3b846b0462a32b748d26ab25e4cc9d6a8931172360afc136ad2dd0a12285132af9284d95ea96ab2413aad58921499ea2b5ba3e437cec990754c95a6ac8445ac5920ee99304af3d42964a609aa1c4a52be0f3920f1d13613192a655ec95fc54117398f83e90e9348cad5584c53b1f123428871f5272b28691a3f1d5f8838b98f9dc2a9168502a9d532569524bcbf4863e2660eaf64bf4549434bd5a5b8b7809fa2a45f9fa90a2c56a764a2875f1d407754a356e52a1c8c9fa21e4a6e9920ea449ec7722c875fa650a2a4c113f6a88d324b745a1464bf44296e22d2ba18116a5356723762a772a429d168597c66762432503da6d5a6a9ac354a509798c1947e7b3aa664a51c275aa2435b4ccbe02bf579152c424a8d2aaa454b546e84eaad7ec17ac3c47dfa4651f22d6e55d0f6a82ad271d03bab6862866f43dab192731f1434adaa2468547d1a55cf50e1ab014c4a4cac2de727e8a5265aa8b23eaf908a52a48b04cb263e83852b5602af101475265491f4cb057ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x80400108020000000000000000000000, 0x20222abf8a62200000000000000000000000) :=
  checkBlock 10 9 18 0x1825fc3422e3e42b2417e43a164a21a856a88504da748b21a859d88543b544eea29997842a2ca95bc642c50a18aa926c8b4665e116852a55a33c4951a67cfc20d0a8b5b85ba643d64a97aa4315325b95292a3583051222dc29cad2acbc2ab555204b9ad6f2f12ed5608539ec22c9616d4f2f0c92948b3593a67ab428b2511a6ed453f33d529c88733c4188f2145adc5f91a0d72f4856ec112f116b70b79ccfc22cc15b9aadd3592f1aa469827b5382a50f0d4859f3b42845c953909b2950a155526b1394290548b3c4e50a4e98a11b2154b541baa96a8ab5bb05eb0f04cc85062dd2f8790f5f829cea998285fa42829548b6488308b5bc841cd06b11195894e9ec3c4648d9f9170509b2a916c99d8c90854584eb54a7316431905530643058f91d0874b887418991f49b90883494a72e563190a89c53a60916116b1314c14389d4dafc162853e8a95c9161d5830549bf4838fd8284855a83b2490b54aa2b4a5459820f6fd41c315830149843d194397f432428284c99e850cf42b54aa17f1943d1610b0f609ec92c1e763f44397e3db55070aba1a0e7ea2c55a0a5fb063ef1045a149da4880afd5e10b194ac4066656d1695cbd5a12f49c14234ab29d2256c34628af82c05820c528993014c42bd530d17e45a765344ece4f61164da665f196a8f92c49c99252afc2bd92325621826a9f4a51831d15ec95fa0b1f2aa22c354ad4dabd930d12f6487d13258b25aa1cc9d0dd8fa2d5b198a88b1729d2b4c11830112f5399e4f53519ead306020a2954a53dccca733e4a850a76a85fc36873b17e53843d6ca7978cf2fe86af878af0772bcaead03da7e5522c8cabdab21133568af544f68790143cad608ad29c80992558ab609173383c15e21571f8f71941c2873b22d325693a20d4e67a1412e711d6568e89d418c122c834389597ec14d8459828d27572930bf1928eac44c9924155b2529c82ae516172b10e2bf2b53a1255fbe5831f0549729b22d9226493438839090f0f18fa0ec982856e4a9920ca922c459926a9269b5fabdfb23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x80000108020000000000000000000000, 0x22aff8a62200000000000000000000000) :=
  checkBlock 10 9 18 0xc908d3d8e2a4a4c9084296b3d82a9c16a9329d5e1371d2b63e7ac048ba0256a4a27b430b2569ed079d85494a93578a72b5018f93d20f2111b057ab1462a3a41a021eb0f47e7a21f3d20e8d47642284a93150182b3c2660262943202b76784c96b010933c95ec520e29602cf29e4223f1d16b011fa4ae0e0cc8d3da9c459365b952cf0932351f95a0223e9b2bd5ac582c8c09331646314c95fa6eae43cc90af41a1e4951f9d9ac498998094e8b22a22602629924757e56a6e8608b56c544651701838879ac8b11262a6d6f13101475271eb2b37850a02cf87a3e324053d0d9f0f2b54264a2c22d42af1ea43e3208567a66027914314cde264a187a1e7a404cf24c8741c0eead43e3283a3e809e414b49808a14ee5683a2c8f8a12028b83abe42263071161264f4cc8e2623aa51012c94a2959289112c522649d138e91d1ed0780a4d7f0b15e2fd3a5396e2b467b54b7898d51aab58588f94f2f2fc43eba4f42764a91a1f2756856c956e5f85fcc45fc95ab0b8480ea999c9922228fd0c55add9f130a16a99e215275684be768890a9b285930b7e8879929196b0b217192725589c9ac3eb54b54bc7c14a859c8d55153a1756b0116a2463e21e8513256aacd54e89ca15452d51d8083e9aa569221fd6b3909dd161e8567c4c244ea272913f46a9fab5498910ee4e526a523441a1ed53f53abf8d84e9831144c325292e4c12a626b7085a14c18880f6a95399e80cac4e8a1275830b6a84db04a910a54c4c3ac2c226a18ab3d6f0f06b6a95625f118f8a18b95bb3e268a8a4952d52ac6ac3c286a22fd168a8a188b2616fd0a929a9490f97a2624d7f390ba5fad50a274b5292548a95fa2682b04fd558fd08bcf4d685a02856485d0a53250a234a554ce43f8b94983692e54a4c5494b0135cbc2a652306028aa1f13153055b864a94a1192fd14e1113cce50580942c110553a16a90a99c8f28b93b9790189820d01a49e4f90ea26d1b395fa75ab1b7a85596f1f0d5266565bc046095a43d6e09395a4e6f43dab0b080c8d6e2030b6ab3c0b5859fd5a4c8fd678459353cb3c55a1e8087f56c2d6e404ad11f8e82359ef54ee1f2b07ca851643d3f0509bcad9f8a187a2d0e4748c9eb0f4043fab4f30b6acf4256a56a880b54fd1016a9fb0b49afc559826a85688fc748d609eaab0de41b5440556b73f8ab20241b543f55647445c05ab43060c54f535455a1c46a16b926e3a1824ca1602b749c4de2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x20080101108002000000000000000000000, 0x22aaa8a62220000000000000000000000) :=
  checkBlock 9 8 17 0x56a3ac5394fd23e2331d4d4fd5683cc758a7288784e63ae525505abbf456adc2c51d7ec7c18a4e94ed6a72fc8c16d90bd51a106265cafd4366a88891cd45bbd487b9411af509b87b96863d491b95fa54a7499898c44349365ba369639952504469ca54cc61e1ca73274a991b163a8918a8292a0f54688d2663ac50b78ea1a43ab4f212653a347505f8f94ead4588723a3a91a9b4e90f4144994e4ea64ad72a5c7293a5690f050bf4ea8ca743aa32ad4144093a72b163a2374148c2b682fd01cc9799a1e8c9ac1e6424393a9b8eb150d12609b1de964bc761ee521e57486ca448cd6663f5191367e8ef418e89fa564dc758b0546b042c5fa4163a26a82d0441839d050557ac52a3d44d9527ea331d0fd3d4e557ac53a262731fa6909925dfa4eac441897878b748d19a289b2466b1d5689aa1a4aab4a09414a89c85bd2d3f8ec8e6afd1438e94319dfa131a1c761ee50ce474b787bd4a89fa1533343cfd3394b8d839907330e70f5bc151acf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x20080100108002000000000000000000000, 0x22aaa9a62220000000000000000000000) :=
  checkBlock 10 9 18 0x2d446b9412e83982f590d04868e505d449830d50889578235131d09cc7686f925ca9385eb0f16a8e8673d5354768211a56c1636107304c239c14c97291b20a4367677284609f270bd61e3d4509ea8d78a9c8284ba356a08d8690730682b548e423044abd419cc146ad5e21827f03e9a5e22d5829b0770e6338ee3ea6d828d728f13040ea77609e288ab446d219da2278819de28d435eab523643d1211156a352e60b954e25cb5384a0bd51d0a18e9eb1b12f9d94257c3c25d1a648234974dd2e86e54eca45495a1c28d274f55a8f51ea9715e7aad42d4ee7aaa61e0833f8e6254b557a24475ea977e93510e4152343ce68d11224d2efd72ac43247089d869ea56a5cc1a08b512f052b63628f310fb3911d2c45abe672c902fac4f99c88d2b4c94c93115a4aa4b394d424a56d5e72a5be63b230b1989314d51b4b88d27cad60c15fa2527aa0a8d2b4235ea60a465bc7430475182a7131b393e898e992fd78c7c49656568af13af54f8934945abd51a2341e51af5444af48e3a11b113d45a8f9609529289d13388aa41d526c18ed044b95224e4b190ad5a84fa3a8d2b583058d8484c12a63a82abc475214b9827cbd61e3d423a730449e682549d52620e6727d5e6b0af3d6828c897829f29b07554902126a91cc975893215f197cda420e6092f2b3e4b2c7526060cc53e56a3b058f91d7a92c7c88ec8c29747474c198c163e617e87eac4419131103f49f4b25d2723032a24f58ec3dca0897a8e53e80e629a694da4d82e54695b290f215b318f9ea3d4af24cad83824dfa752349f2b52e041d3e879a6768fa34ad60c15e2c51367081e56f1d5689509b469c29d305ea1ea8d09d7aa4657c758a0c14693a2bd118e95a8cb142351d548ad60c16363049d4ec2449db289d8692a92a0aa11524e8a93049d62abc8e85bc748d48925474234e1a39027cce414cee53a5d3a18b1d60bd61e5948289ad8e37470ad3f862cc5233984dab420e469d11b879935111b58d1cef3b10613a8d3e672147a0d25238ea4c272c9a5856cc60b1f112465058e8a914133a0a879cd6210664a1f252a53a1628ca0a54c7454c3d8aaf24a48446a76721834b0cea5d1e3a09527687254ee1e64bd5fa4747abf44851a4d841cee8d2c67641d260914193590a728d26d432311a6487aa343d64a98bf56228f43136a1314a19fa2c58aaf3d63b0f0a14682851b6b46d3608d985428d9a9237ec15cacf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x20080010108002000000000000000000000, 0x22aba8a62220000000000000000000000) :=
  checkBlock 9 9 16 0xdd202b504e53a62d05eb2113f648dd4052640412a4eb76cf39325eb150a12d6826e8dd2d62a454a09ca26e466ec2d264e4c91927c9419c89554c2c2833927d0f54891a3ea164c553a41c8aa0e5f539230f950a0c91879509521dd1f499b4f50f585c1d621f272906b51f25887754a3446ca93b94e41a74444f25050f54a559e0c27921e83a2443d053d51a4aac4376723d5064f88abd54987a7448e868f883d0d1f3c8d2b514353b24e2fd11f1f252a75ba8283f963055493b2861e29488b16421bb3913e8783e67291498419929d3bcec64a1ea10f95298a6e83199c48cdd3ba74254ee8b978a53149d376371f8a819e732343c8fc14a088f9dc9310b86a3e5d2c62a9d032a2d120da674986746c83679154eb7447caa19d260e65f5390f27c6d2a56220d0f67a55fa2430b162162a185883ceca16784960f0b0deb149c8c435159d9430f2025088d53926435630572a648f847ca2952259e1fa7f1facf7a8cf3154208321d529522ac506d3f4f248ad526264a52d43762aa13143f5121fccf314cef5228a10c98a90f7ea54236a919e44b262a7eb744987aa449711543dea6e9fa9567ad4c53483e9dcf5464dd0c98aa246e90d87a2b0122ac5978494798dad44054a628879f56b153f5f2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x20080040108002000000000000000000000, 0x22abb8a62220000000000000000000000) :=
  checkBlock 10 9 22 0x85ad4b1163233744a895679624458a316926906d41d621432385907142b1628f50c539a4d9e7908b3761641d6267b2421a8d2559e828a125421e7219f0f39ac6464144e66aa1275bad908d4d8f1484455ba909e293446160f1858fe77111649e2a723a888af6487524c7f6e9e29b055c9d408894dabcd91064d885963397ea4c10b6cdbce6a5b3e4603f9a4916ca0c57a0233c1b5030b8888d52d236ca6dba22a85cec476164dabde2471e23c63a5890f9d83c616770da9b57a2259a188908933e464be1e1fe0a22b2f1924a5e30b9d9dc979367e87f524fd8e877374f185a4c9a8fd09d1d6467892b0b3b864c2d36af3e93908eca5ba87c944e5baa184a696dd4e6171124248db288bf61a485111fa6c88d6793c53893224cf2c4475fad99188e9fad96ece48e8409074991323376160fd476172358923375b27308924c7f3691d6e94d4752a58c548a90785bc54252c7e926734549d25cd9067c75429492f6cc3d8a9910b589213f59e4558a1a4992344151ab114391929878cf2747eac68a859e26ececee262679e50d3142358a691013588798a1b052024e92942d9edd8884159e42d626290f416928a9a488a0a42d0f41562789e44694a235ba78ce43f98a20a7358a6542262fd0a59c9fb0b033c2e867eb3c528fd4851a43443a6afd58c3c9489a9ac85d0d3188b75b2ad29a404fd284f51fad99a826d1b316ae9321ad994894a6ad9828809f4ad0772fdb2dd15a868970d99a9ddba29a6e9dca725343789fc82bf4126f194a224c94ec59790f14950c54224ea52b3cdd21e9194a14298d2dbad903ba662a538d982a6a7f2ae538f1264abb7424e927aa962a43d056790528499295b29b246828791233aa85056cbf410e75508a7127295a932151a4a2a142bf6ca4ccf91821d43493d450b661ec58e80ea868d64d3747d349dc3b89191ca1c34d23ea6c25cee5f8e62fcfa036d2c73a1a364f4da244ccbf88867498d691a1e0d21024493d369378b14434a14748ea6e4648c972427ecec3ba861e82b3c398891dd2624ccf9180ef1da184c6b694c76374b25e1e26a94a631111226d26508d691c75ba26ca8c34a182b651a1fc2b4fe4dc0413273829427aa9c408fe16b11434f146829d6b112be521fd121430f4cb153e0af3490d50d114988d62a6c889eaa703cc754219c4996c08d2849e3cb649fa19cd372314b8886c9843391136686839ce661b2a5cd5257e8499b256ca62add04cc569a0439f4a54d94e9312f3eabe522249b09922672a14a450936af0899ca56f58ebc616c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x20080000108002000000000000000000000, 0x22abf8a62220000000000000000000000) :=
  checkBlock 10 9 19 0x67d046793538c3c6787ea25524749cc55050d6679430f5287ea43410d70f62adc09ca84eb4143e3a2fc4e50d9a9370f7c8509153f68287c748ea1ef94158a10f414ee67c754ac110f474ee1b41de3aa58284bbd44688d7aa2a1845d264359364ccbc1dc184ce6b2683aa2467204284ce8d7ace63aa521ec55b806da1c2cea11b3f10e07335984a14699c85a5e5ba868b52c744767e21d160873ba2e5f155680ce4cc7531269d44bc14f513247e0a951424b8a17cb14469451d63a1424ca3b15315f2ad7ebc44c95a17f3914a489015fa64ad4e87d2b56a26c136a54766a85c4452848a6c8325d1f2866aad08b3294222d5a2b51d52adc8ea025684d96e56a9450a3e5f96e2755b359cc6db2274b50af4e9325a9d44e96acf09920e6a3ab649f0ea4e99ec902a8ea738591147cb52759e1064c94298cd5b2ad7e91d1430509ca7652252f98082bd272923b0111f49ad4224fe45846a3a9a88e9b48d7cce5422949ca3552d95b82734b6cc75831b054b26ce03490329224d92a6971d0cf36b25015756e60c544ac836c8cf3642ddb3354681b4cf3a9068988844a8592fd7a92942c458af3d54b010956c828672677cbf44752a216809d4368ea1a450a6c832e8472852a93136509fad93389347cd90697ea54bf4583a8934aa6c6c91249afc44a023f5b27757a643f63e42d424bcfd021e871d3e4fd2acfc85880a1c7312a8326e867e99c7ea2db2ad0f91327cca5263d433a95b222c4c89944c54a5a7f0b2161066921c9b1acce224a92655e45a4c1747ace5420d65d0cf39529150eea54cb663a47450c2c7e836c74ea4c9414a62a7c8611331d22d4ad9569294bc4ca3f391176cccc2949957856c74996ccfe02b7092a2a99a0a02494534eab5456520752d6521de2a93115aba02af04488d3594b3bd46cea1a171f0d244952f58eb05e2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x2080010108002000000000000000000000, 0x2022aaa8a62220000000000000000000000) :=
  checkBlock 9 8 17 0x1ba951098f90f22a72d2c454e5a59ba1ca4f4ac6c6798a734d81cdba62c249792ae54554e2a57f431096e8aebd61e324dd43d4e4f521958f5434dd3157f3323e7aa4a5a90d2d64215e49a729113f97a720af94d553999a7c4896a4ab262a27c4e53e4bd931522295b946ea4222257a7c1dd2a2bd7ec98a886a2b41444539114aa4ac972ccc4a96257a3f233dc1c22af54968616a3195e254b139d0d3e919924982fdea1372546ca0cadca17e1cd2b4917e4a9cb072bd3e11f2bd3a6b112792fd93430bf2bd9287c8cf606ec7d2aa71dc26d6a4e464c553a18479425394552a24a792fcc624aa741c53a0f2b1bb1f39d0c41d625f94e2aa9e9f33921ac98f89b57c8c48e3e539438384ac1ca7728a726d2195a4ccefd236648c97e8c50c512539b9657211017290f3958a791153f439b959e768444e6e56283c99c1cc6795b9526954d864915729dc4e864ccd0d5298a495cb210fdaa901285ca242e5629e47e9ca4041ccee8895e50b959e7698a0ee672429294d8a9fa91b9526951154947ecacc5339334fa0221b3324c142fd4ce4a86c8dcab18391f395112749112213383b94c53c98c3ca4c3c84f9ba87a55fa43488b147e94295729cd4e10d314f32112648a23150c62bd0f91926fd2a57e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x2080040108002000000000000000000000, 0x2022aab8a62220000000000000000000000) :=
  checkBlock 9 10 16 0x67a84a55b83063a88bd415acf3bc0448e4a86a033d3c88146cad09ec8ccf9c9332930f39a2a9914d376b246c88c9532246d9568932bd6f0103cd75390d74b23a8dbf4f624cc933d6ef54a85ba4c132937e8a1569274cc498f2735bcf44ce86101aed0ce69c899a1f4331462c453250d237e91105f39b655a49c4995f335ba54254af9c91d4362244592789393f646305232dcf149c86569b099306561bb592c44abd4f6182a116239c466615b0107392cec294c28a84564aa5a029521a4959e8aac4e7110225624a9ba993994a60a8686374244da244730da95528916e9e2990f5a09ba3586726c913cb0526a71427a853ce63a0a5102359ce963d637391119fcad2a4fc0f64cd2ce71d46d6244429c954c9931597911434404dd494ee0dd31a954e435253c880a1b2732414f4164a731510129e82295bb1135cbc115aa9434929e822bd0d2847d649e3212227a95e3d511314296226288ab75429906ed0e2250adca6444326aa5de8662c55251432139a54111ac9cc693d6823b49d64ac66611da1ce41e4e6348809e41a55e955b8629ac4e54aa760852a5486895404fa1b4e6404954854a7712252962a74cd047684ca562a90bc4488913594a2951d4ab75261167d0fa792c4264ed3e94a9523a929626e89287524cc58ea64b74a8990c54c96e9502b4fd2ac850d474e6b12fa84af1498095e92a1a1164ed24af908275327d0bea10b73ea4cf21f54316e31532a10fa2655e629427303d1a4f11cd32934a886849c85fa569a43395a73589de4707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x2080000108002000000000000000000000, 0x2022aaf8a62220000000000000000000000) :=
  checkBlock 10 9 17 0x8e98ab7087456869598aad13526a95314bf4da3a1594c52b354763efd0438a199f357ebc63e09d46867cd52b4312fa1adc7c8f96294ac14d88ad0c24ef92053ac15fbd42b63e2de4e49dfa1114db6492c242b686fd49e5e18406b39ab6120249b2849ace6ad7ec7d0e4d413148c6d32d94244e99249bf57e24ec1060c7e5e838d94a86cb05272a57f1b04756e60d0d3623a64a560e1524e927073057f15115112931b288cacea29283d0d3e64bf5ea23eb72b4838ad27e84cad3621226d826307aca51583ccc609524894a5ba4cd72f0609fa3655b434d9010a59ce86ad28649b040ea4f9ae6afd8fa1c3655a049c7537432b56e095b65333108b3a8734fcd5fa4644adfa8c8389125ba049980cd43889f4053256ca60e950f547c938384fa65fa23e499d5153d582bf78b741f3391f2fd3041ba752b51ab7053268f6a78f90721c2fe2a78a9430672325fa3e49abf419d4a10f01475833978c7c0bf9cb061e8abd4056cd4f34b255365884db057ed90fd3c63e7a95e0eef91ea5791978c1c7a91b9aa629b29c3c5327ecf4f215e78c1c4961e8ab0408f934ea992755efd5f98c41d2a5885ba6ca78783ba548c95e6ca3f4b23e3156f3d7883bc744dc952b3649ca969ec7dfa73a183055e7a9b2242d995a6c0c98abd4af4a864c55630708ad0d5e83824b0fa1a0283abc86a5645686d960afe6614ead03ea634b4ac1c117070f2c1a588392b3105fcd63a2c4953ece5fb1f1fa0e74b838954853624a9924a4abf480a1e93b057eaf0a19e47ea5460c853647c2be6a8ab057ed9918f122a7d0a94aa94910fa0f99288e9ce0f4308fd0d2a62bc48f9218ec8ccefd09cc6cfa52821a673a98a7907e9e33d33a55360dafd23f1b538f124e294ee9522a7e95eb18387e8fda19d50104e8f27d2be4f075fa643c42bd12a91de3e254918383ca5536b70a79a88dc74f1629ea2029b4ad0e18b4124ea747e4224e3c515a186f294a72be0e75099295e3015fb0526ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x200080000108002002000000000000000000, 0x2222aaa8a62220000000000000000000000) :=
  checkBlock 9 9 18 0x23a5fb04b711a7e88292a6d2d4a95b826e2282cbc26d2b979525fc758209da751f9ca021394ea027126cd94c9fabf7cb742547cb04b13f4809f2589de3e474830653e906913d480906af11a2654a0d6b713a7ac755e9512252860d551b050de20d3257ac60e3e48d13260a0aa5538b7122c10955b9828d09592a566c9ea6ec743a9eaf94dbb4839424d86e891a2aa1c041e8cf3749f2ba083749f2b8ea6c52962a710112b153484ac54ed8e963074c87f0fadd24490a02404dd1325aa3b050b67aa54fa48c1c48c954acf5368792459e1dcb56ea6d6e03e9dd333b5013c8d66e90182c1c809ba2032b82a6c52893a465e20a9b8ea9c1126ca026d295366287746afd82e504abb4f54251a275f258905485099585fbe4690f54eac60241cdd17e95a0ce57e8dd0fd2a5ba6290172d043f4c55fbe43e93a1db0122a5492f073b8939ca44c1d063157eb14c8579ac254b583a0c5a9223952a9b1ba4486ecad014d8af3d472a560e39501a09a4f95bb841ae3e1228d1069d25536314f93057e182bf112830794489b67a56963945a93a76c6433d2a609630511d1054a94e7520dfa20c236568ea55da20e53a3433cd2fd1829b72d2cc214e13af93057ef517e13a33a3536e50a2709b2235825887c98226d9f411439dc8d3aed9c83bc7c244c538c1c23522a74b84696a9120e44906af272274cf958fd2765e11295274c18ea6d52e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x200080000108002000020000000000000000, 0x2222aaa8a62220002000000000000000000) :=
  checkBlock 9 9 17 0x1da569fc508e56c9db230c5454e1374ed928e51b2c51f603332023f87ab946c9eaed9e8af3d4e1364e50cedd101376227a9da27cf56c90d2a02f7698a09d8e91a4fa247b6cd6c448ed275f33313a5a8c57c9fdd343062cfcd2101314c2939a5ca4c4dd7087eb8462a66e537542384c53b445d2f87a9a13d92890649ad333d96e21eb5325d276cc42a4b55b9fadd7a862a2422522ed0d65064e9cb944c61ef51ca275ea23456bb446bd52a24e54d9ca182b75b22dc3656e3db74448263114e9acf616ab73f5bae10b5152c544ba55f2b07ace42660a589ea5bc54a4c05ca1eb330d64e8e582c5441495579eb0111a3d53a7eac5c22c5d21ca7f1224a85b9d295548589ece94eabc4e9433a552f576c1c13b013642a49d839fa6cbd5ba56c2c4f2489edca0d6dd394225ba4ac047a8ee57ac44cb15c20f554a34e507e9cb232251ad91233d5072f9127ca745784f9ad47a586cc8d52c574afc628bf3d5ba0f6b53646296a61748e913974bd474b64a1488f50779dbb44ad018897e7ab943c8995fb641dcf53d9121dd11364c2364f59cba536a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x2200080000108002000000000000000000000, 0x2222aaa8a62220002020000000000000000) :=
  checkBlock 7 8 11 0x579d26c98c8c9d2431b21dcc650ccc11a4b9dcc60d97498e86cf2023755e2194218c1855e5094e661caa12bc2bca68b2720f254a34c67767c1c578e96c82cb7454ba48609929b8426dca62ba666bf0d9768c54153b2864d93a488c530b647696b3929ea1a5dd2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x200080000108002000000000000000000000, 0x202222aaa8a62220002020000000000000000) :=
  checkBlock 10 10 18 0xc12fc4f44aa6d077a807d45a763e136996cbe57edd15a2b43da64890911b257a6cd65063e53d2cf2123393d4fd2bc568913d8af4fb652a10183abca758bb45697e3758220e6933ca77e8bf29d8a3d4a087a9db4b4963a792568093e0cf4127db23f5ea95088a55fa364c560afd36e50cf27d36274b522e3e5f8f51dccf01f53ab1374bf459f31f0d64e4974563e679ee0e19e79079226823b51f4fa54bf17e72ac5fa3147299e62a544660eb12fd32e106299e76a55363b97e0f93b6331f4442258aaf308589b2bf26c4e9223b4c538876c1c9b4a9ac9e9fb1f05abf4c5244c23047b4da9e961ea3e87d3d4d9769c47699ee10af15e7a9b253c742bd129f3e4d63b49d364af29cf69b9c84d94f1141c4dbd4929ea569fa9ac7d2ee91ba15aed16ee1141928d980b945692e5b95edd4d94e3847abb43d5da3d4e593c04a70b51db251ca7ac05363954f3d3c92515a77272648ed3d4c538c1c21ef52bdda8f8af628a12bd9e1b2fd1b2f51b27a932ed38a6c5a98a192ed3646928522304cf1118ca3a7c8d94ec671de1e33d926123e39622974da9dd2630e53760e4842d4c1324972a60ae90c534b841ac44afdc27cb763e043e869b2fcc58081ed7e82a729b31656e514e5f8e504aa75ca62c3d0520a629ca694dba46e818a6b80a5633d018fc14dd4d8c55fb86223848297edd08d769ba374709babf29cf70712f415bac11395f89b11d3e53653ce4978795220ea907b5489b5a8ed60a5e0ae97a83d9f2911da7a8f5538f55fa34b70e5a0874bb4f5878bf6ea6c538ed3d5365fc54254dd2fcf60f53dc14dd4daa5b20f98fa0e5fb741de0e4546ea83358fbb44e4977a9dae90b5304d97a8d92824f9f31f7685fc44486227a9b25fce49e97f15728b519e693d4af29211d539f2c943dea274ad3b5b28fce43493a768b5275ea9774a6c9083b89d57985d2728e58a847cfa2d5eae94bb14415368f97e6e81ed9e62a6cbf4c83b6564ba6ca092f1f2fdd23b4e54542455e47e2a0f5adc052f053760ee1298ed1d2c915a74c142b65e82b740e2ed56a028288095b2f203056e9dc829ba404a1375ca7c9da1da25e0a7724aa174872c04f515a5bb74396027a9e4709da1caf58e9f264a82e9a189e9922a50182bb48090182b8417e824950564ba63e9b1056e84d94aa1ce515415ca18a469a4488e52d4f5325373918a828b5416224163e11ab5274c97aa5dd2a70ed394c93d5d26e897304e1484e51c31519238462bb602a982c1cc733 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x80100108002000000000000000000000, 0x22222aaa8a62220000000000000000000000) :=
  checkBlock 10 10 17 0xe50b530895a0c99afce60869990972a6de2c510f424f67ea86838628fd9e9ed0739a9c29c41993077e83c60e830be2dce69b72b3c2ae73628ea4e97e39472ac472b14ed8381cdfa72a3a47486cee1f4312a3f4ed0e6e5275064141a56e3c51ae53b6930767862a0f1d09b4e89b60c3d0912a3155af11074185bdfa84d0ce73b539dc55d1d7684ec758a25c8d3856a20eb511acf25625c9d8eb16124748d3144ae0a629394ad1ab57890714e83a566710533d36839055f94e7527620e9d40a0a2549d67a0dfa2245bb3c1f473628770618e91a950f148a0d9f0728611b256083ba1b430e6b767a6c6290d31582bf72a4c031b953646afc86c1e664cd622c529499073f42127897cfd82a549d5387895214e83bc51b0509148483c2506ad0675b916474272245e267265068d122b78387d2b49127536e567a842b61a14ead8292f4e40b79853695a2cac5395b0d8e83e99c972762349d25cad9c97c569924c9098e9394ace262a6c416562363a9c8399272b324e2bf01d50f395163a275921922363a62a1ce15f89f132c9272a2c7537250a587d2de72534d5438e89a9da2c5c33909f308b1162732fcac9aa629c91639a124ec760e0934699e8493b1d4da548e9829c88ed150923b4b4e4c2474ad13ac94b84ca7c266c6ad474e6a77e8b723420aa79ead4ad13e8e9924ad1d4991d3259e2b428a959ac74c953bf44d8fd235094f90556b15e31f09556a3a24c8e9daa5a7278b3d060a186b940ce79395328d11f469527eb14849caad0f69d135133054687691a754e9c419e4eab63a1328d828308be8d728a923e5f62d242ae43ad9262748ea1ae56789333e568313520ae54693a4d499087d0535414a9ad9272b1331f7e82ad448ca75da954d91d20a8ebf43aa744c91d46898a325f4ebb47e91a09d8ed5cbee5072a34e64e89d54b14548a924282a3426cbe9d76818c73ad9268d7292110ea962d240f6a976819cbe44872d5c875b4cc9346855dfb5b4cce52253a13aa924d8a835f84dbf44b8fd8e9e20f73d87c149d1fa05546962611cc979aab47689920af17ea54309e2296789e4974d81e5331d1334312a7b39b154ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x80010108002000000000000000000000, 0x22222aba8a62220000000000000000000000) :=
  checkBlock 8 9 14 0x43d1f058afd5e14e4eb25018fc54e509b29c1b55e54afe2a1630d455cb252aa52a0a5a98a24ac51930d1264e99edd0dd434a73b98a3155e1630d0bf5393add8f9ee122bc274b13155f330c590a023b5013c862c85014aa0a2032715476c1449a5d629972c1c5f864ced4e14f432fd0d8a8b129c9312a106225cab183abdda12a58d0c348833952a19d1a1caa8a649cabd63076784094d350b153be449907589ba4e424e0e611cd4f2b13a16aa722a1754e6ea765ec98fbf42454a455ba41cfd107729ba7ed045abe52643c8496b0120257a56830694947b4da5e4ee0ee5628405ca39521629e46e9fa454e5374fd34a559eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x80000108002000000000000000000000, 0x22222abb8a62220000000000000000000000) :=
  checkBlock 10 10 18 0x4aa031f018e3b1f3b94e4aa9411d404bb2f21c80a6d4a62adc4ad19a28a75298a2033f8aab44aa0a6282b63a7941427e0a9509f2b4f22b52aa78fa32fd1b2126fd8f824b1f38c24274c98f827e1a996cbf57e47c1de3e8923e16a692449b40a4cd909b4990123a80b04fd2b63e8715205b49a6d5e1198fb655a20267d0c25252a3a539cc7d6e7e81c4ee468719590693046c7cb6a708d9cb3ca895f0183a55e2dd062aa6921f2bf1ecb18a8579678fa629523f05788233395398aa1bc412a58c55214e9dc162a79584abc63e4d8a71194a9629da1b655a2bc931254ac643988cd0d26163436ca9c56c933155e0fa4e98a49abc4193e8eb6632bf04f52aa714b8ea1e82a6db32b2ae0fb3952d3a12ab14f50557882a7a31926671054f4867b10e2728cc752a9d20a4aabd3623a3ece49c9c44c6724e5157cc944f6322c49f2971d9ca557e0ce4988ea553a5fa6d4f1f7e84698a873f446c147e849b661a8fa024047b62880a4d0e55d2b90857984d92524c9b28d11a6295e9f82a6c6292b4346c9e6421ee0aa714914aa70719c9fa80c7cee234abc752b4052621f2537501578a4a342534538a9253c7d0d23a9390d8ab75b2bf608256968297e931831f0b12fd0504ed5672958f8829d483499f44f8832552758a0a24a44d6c9520d275fabc4c68a1d66a4058a2bc2da7c4e5013899257d2d2a47c8fabc8d15e9f82bc60eed0d91b2cf568af15ec53b4adb6423a4dfa15e14cda6ea4c2be9a9c88d3250529a92c74c2cf1cd6e13ead06ec3501494cec121a678d92b6419bb0d4069a33c46a4e4ab71da6c893809254067a475093f46784333d5e2dc9949c945b95a6c927014ad0c3983c906d95b843cf6d92184a9fa990a1d2cf282a42c110e365ba485053650160add26286ad3042969ca4a9325cb6b767cad361faed12ac51da8315e3f449d62a5abdda5098b5b127234b712a829633b3b839906b15083b60a63254b72c44ab155f330b78098a909da8285bc043049923696ed24292a02c53c81cd8a9905b62add2a1e462a6562932824689c9dc7ea0e3a14a77524552b40d27720d26509e64212b49d6e7ec743ca360a485053247e98a24e6914262c843bb256f1d12662942286428d4a84ece6772847eabd62cf838578316575b6c926fd14a2846ea02d9112529016c90eb61224dabca108986a02d90a192a02c5998809ba751f480a1b273f41ce8643a6c76902c510739839d0c9e494ee8d49b057ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x2080010108000020000000000000000000, 0x22aaa8a62222000000000000000000000) :=
  checkBlock 9 9 16 0x4e45784fa4d6a950326434192c7c929ea2d5ba9184fc548aa62f51015ab7526bf1ca8a8e58f85a91c7aa1a8fd2d928c9ba12b330e54e91a2d5bb4387846e7a3151a6ead4a95f825686f54846ec54e508d2745ab76870f1ba116dd8a8f537636bf42c44578dd54892a32ed87824a7953b146491a14a852a57eed908b929d1110a43552c92848d8a55081b64aed5786ea1622bf8a8454852be4a88b248d285ca9924a27c935081e50a9f48c4568691c3dba0dd7a9f491a268564897a84484e687890a14e527646c95783cc3c50e1edd14348c33d331342b25724547ca348712b44cce9328695921649ba03aa1c95218e68dd0e1e2731f9195c50d1f6489523f2349abd6a2971f042c95113d61e28636263152731f08da09bb2511f4f9934b0a12bc9992c3cc74315152e3e22d1b57c8c4482651f4466290a7275075225329f246c9a5c4c14e5a9e4a1abcea8d93e935fbf4466423f4a9395421fb2b6e8f93f50104c643338a9fa295cb132128ac6424501a1a5645626dd0a14e8af53857d0d2b47d1346d27235a849a43474045aa42848a74f5fb391093f55e4056a4f14d9c90d9087922caf46dfa851199cc557ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x2080040108000020000000000000000000, 0x22aab8a62222000000000000000000000) :=
  checkBlock 9 9 15 0x2930f3d50d1255081d5025694a50addba19eb7648376667ac7501067ab4b580c8c7aa3a406463752392cf4f2126b743cb52468a88567b246787695b23789230855b95a88ca5ba5ac0406ea4e534b43d6e2e46eadccf64bd52b4321e16d269185b32467c3c679aa293230dd4c99f0f5b9e4355e26ea1e91a1e7a3c4b50b5788b7648a1ab4c16e91c3c6869396c365323259e294c939888b74c10f63eb3d3d99c3c1bab72e4b5499b257c8d2a21ea5304525e214a6791d93331e2931e210aa4cfdaa142ad366727ec8e432b12152849b049cb5443a969614b67d0c0e6cf5b96ad52b44a44e68650d271da5b05e250c5ca94cf648204d93c63a86a02193397ed2e471f087498c12948ea25aa264fd355921fa9f96c569fa60d2dba11d4043396a1274b2dca582a5115486e648457c7696d5788a11b2509e25ab042858207e8d2855acf22a678b57eb24304c92855e07e931d56a5694367b564713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x2080400108000020000000000000000000, 0x22aaf8a62222000000000000000000000) :=
  checkBlock 9 8 18 0xfd304870c1366863e98a9918230686b70ad9c86324d4a47d4324e3629c3ca4eb91828d89910a8746d2111639a55b2ad9184c82b4c6a58c9eb430a539a472b87a345c895578b911657c7dfa2a44aabdaa11657c6457c7d6e1330109f4063e95972876081325c92b4b43d6e2b5ab4311d1ab23a1c041236ad250a2e4a749891ab5b32b13998857a6425f19a5a72ad7c87318a3ea4d82080d5e5f3918a475ab4b91c7cf215b430ad6ccac0d591ab4f20a5a5d0ca5c8d163f51d1728760c7d1af10f235a1a12a4ce5f150934ce02f127a246a929cb74ac6c12f92d250a808b77a8b7277196cc3e861194f6861eb5192c3e56dd092ab61e6a8f13f5218f86ecace64c666454fd0a70f0f5374f9878f9789fa4ce5e6b1fa788f50f549552dd3e61e79152879e2132854ecf58aa56860f2992b4a1a14569396a89ccbd3d7ec7c3c83da5e79a18d53f63eaf91b248a82bcc719878af434d99981174942d449c99287abe46202af49849c844c55e13131abd0a54c564a13e64c7d4304343c92b255f2315e937e8d92bc43d013194e8507954b142664a80a3e9d91d2670f7aa949886362a3e37499c3dea6ca7c7887b8e8a53c6024fa4d824846093b01266670853d9153c4c64992324e4ea707b22e4610d494ea53a64c60f6992543dc750149abdaabf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x2080000108000020000000000000000000, 0x22aef8a62222000000000000000000000) :=
  checkBlock 9 10 18 0xf25b9425fc3c14348e268a98aa5569fa22aa5404c53d4a1935316471f0a152a2a62894a35ea11a4cab51d7ec4d6e4ac3da867309ebd65690ccc256862d5264562647c29c9d133991350e66266ad2d499c84324e62352695af91c03ca55eb1d13d474b5808af56c66864048ea027323b4307cadcf25793960a4e3e304ad1166095e0cd0e2bcc149d0c2855a5a9016094c2a52643849abca72d48e671314767264843ce5266288a9b4c923a893aade274b1018fa5623a7ca2a7516a5796f010c65ba2ac9a188fc74908f59fa4f2b1121f51f4752b60c052632501242988af3a9218085398d924fcc12be3b4b8996ca19438e82bcf21dd3d33d2b4380935526561e53d11d3a8fd2b2a5c753d4c85495e7967a563e55c8b142579154056f3f11d4ad822b4af15e93314f34d15a4994e29d821f29357a66272324e4063e1d464a3a6323f4ba192b99831abca115331a24c514e6287ac743395f1f31d2c284a745901475833389899a4f091e45351d80b047c9820b227d2cf6af49afdaaf103f4c2364b516afd42cbc988856ca123656e43cfd091498ead52dd6a791237e85ac661e87a18ad1725a898d2d5afd8987e93d2706184a4e4bd277ec44d95f8931fa99a1f2b0892d45b992958d85cb248eadcc18a94b7e9113f4c10d9304b529ade1f4305b0ea6d7ec4c1d5fa60824e36a76aafdea17ea5043d2c954bd4aad33c8999efd30423499498f53a8989b2679184669691b655a48e021b2509eb35232f91ea0753cd2db31d8783655a1437a983294c4d927ea18ed2c1271d2b6864549fc75432389adc35a464648ea6691c06860e63d6675f16d2395919142ad13da1c04919eb1d89880b049126480a94b55fb55e2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x80010108000020000000000000000000, 0x222aaa8a62222000000000000000000000) :=
  checkBlock 9 8 18 0x10d0224a599c348d5fb940e52ba4d01528f522b05202678a5d0d3149b755220a5f9934d2348aa1e7aa749c9334e99e0d2933262add5c88793ec511a6e9f21a46ebe4fe4f97e935ac6c868f524cce24c8912e4f512e52d4112bf2d5cb2313f0509ca9d2e44b263e0f56ea1e6710ab92fcb511b418a113a839ca4c215069f13ac98a8c937427441a161e09da4a1592b967bf4728c524c4851542a943ca9d7e2fc43433d92dd8aa14234dd3686ea0a64a1f1542bf482992e55c819d1b82a5464a948a9154999edd54a6490867bf4f50fa87851ceb1f7ec15520f57cc6cfd0973e4937aa744151a4e9faa707ca4c9f25e36282f587b156ae92420cf7e8a18ac14678832449f8ab755247c20e72809fc8f872a850e52a747e9caa723e80a668a901295ca0da4f96c36d2c454da1f4a16ea0e36935a88b10a21517151e453bf40835a9431549a022958b1b016672a54991252d4ee55fb54405ba23e37602933156a0cf42bd4b5878629f464c364229aa120c46cf95a8b9284b56e84b9aadd20d9f390853d52f0119e0d24322e764bdeb0f0832452a8681ad1267a15ba5ab262a19216b3949c541d5ba3d61e2147d64b3dfab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x80040108000020000000000000000000, 0x222aab8a62222000000000000000000000) :=
  checkBlock 9 9 17 0x6e84a60a57087cf4ea5092982a7d7e2848d12999b76224ca1450e526c9420d30120a78a9c919bad94bab425de210d829e2972fcb527e021cc1a6525cad494a872311146e525cc14405299c882a3b51ab81ad1b2947686f1498bf09336ad456a3af153821e3aa123410f1d5091b0f034a4d1f46943056cb044c9d2142bf2d4af7e8bf2662a444fd16ae94e88d15e9909f5aba54ec914250d1a23aa12868d87a0a132409e48d414c9539051024ca84349fa50d0d28532dd1fa7483a6a6734cb255e14aa11423cc3c4084b9fa69204a529a370528635834c450550b749ca4a6c98a7e90d3f52943cdda190543e368d56b3c1d49d9894a6088f93d0129c932668fa1d1223e8acc424e72a522a9da0253b041015a86750ccca71fb1f318a6d0d1b49a257e29c21e3e5388e8a7286a19998c835fa2592678a1c742bcb59cbf424d42648a1324ad9ca431516b0105695ea1a1b3e464cd0115acf099284bfa49931523e67bf60a13264c55010a75fa4614b152470115ea73188ec7d010c1449331549d0de2d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x80000108000020000000000000000000, 0x222aaf8a62222000000000000000000000) :=
  checkBlock 10 11 17 0xc6438c582882c75422870f6797ec13f423497439422b73b10e9da84973588d20c14ac12be72a167a0ab704a54287097116a143c755a11a0a126a1e3aa511d4691d4054af508d42b1411f48d0e7511aa58e88712f2f8aab423e994691d43c4ba3ead3150e475eafd5b857cc543085306927accc2fd232b4b73c95e0a98ea7246a25831f0a11f4b7182548af3063efd2b6e20af5fa643ba7a262a0a7a5b21e3ea98e8bf23e1d49957a9d931512609195cee7d579ea5b8498895b94e5695e8313f498a757c8e862de3f0127e3e55e3e9824551f7e8a11f2af0be57a0d235683396d4b4fd213d53d1427acce5613f539b47d15ead80b15aaf1028685649ab334ea022b456a443555e56a759e15a5c96ecf87887992b923688ab44191b87abdfa0ea992ca21f432731b9a94aad2fc2b66a10643d14a12b50a21d4ab76c8cf3546ac74c925c2ddb267c3c2953a8a9b2bf033e3a64ade2a2dc972fc2dcd549d2e3619ec927dfa33d333061e471aa6083252b151394757252b656e2dcc9354fd0b764c5467c3ece057c6e53394742de52678d58e8d58091c60a5c649fa60854d9e475bc3e866b14a7e9aa6091522b013646c9facf5b9f4324a533d0a6a982192948a5c75271511d43cd630526d909cc75b2475298ab3d6ea17a85086b5791d2d582b729487887284f58e8286e29f1322655f1d6ac545b9823e8498d6b70a5499ea27f3d57b56870115a23ab9294ad4c4569f223af5529ac4a49cc75eaa15bb65e2dd0c55a95a7a85ac8c5ab15fa314f58788ebc423b052d5fa2d49c9238ec7de29323a16a90abc82a3af58789315f0f126832d4977e87a95f0f2b5e2c5043e464b93343d83053d51a21a9a8877e9d55a13387a0c4760a9191d414c187a34414fd87bc41e4ea82894c75053d51a9762b656e1e2235fab70f146a1a121496caf17ead40ea91bf55a25d0d3f56a9d0f12750d0ea82bf55a47cfd4443c51b7a9fa8d12394a7d6aa76492316a828b54163e4658b1b0898f854cacad62bc5aa0c9354c59088d15b0520c9da7228a854e95ec97e8293314edfaad28449532af2a61f6b0235824eab4a915a5495f190af2155ac97e8ad0ad274eb1d11d4355a7abe447491bf55ac918a6c8649cd5e54a661f4315a0f24baa4ad828953141e6629292efd11a284bb0587882ab5931b1aa8c9926c81b34b8ca0b1d12e3c95ead0794687747caf56b25fa3d45098a791ea50b04af1fa7a9053d5b215ac920d5e2f0fd4a890abd8a3f52136490d45ea47060bf4f5468f53f52a1fa9fd14753655a7787add9ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x80000108800000000000000000000000, 0x22aaa8a62222020000000000000000000) :=
  checkBlock 9 10 16 0x10b073f53eb10488750757ac7582a111d60922a7122a507d245f22d4952660e52898a2a754051d6093b18a75272993dabdaaf11e20fab5275fa3f484875265e21e2b530522a76a8f91eab51ab09212f152b741329d0d6989e2c1529071e241e2b4307e04d3297253a6478b060e635786a98ab10d2a713aa504288b789a54e529d6562bc52883a54b12947b57b544e8890eab95783c4ea892954ec1093c1e2a2e5fa14ef149e3e1e28ad0c7ec1d5e375b2998e83c93a52cbcd503ca155e4c93a52b044d5825c94a13260cbc8fa4f0757bc60214a710a5a6b045c93a4294a22ab9609d53eed1fa13efd1b499b75163544e5aa9127c37523092c62d4af3a8714fbf6860b595922d50914593957c545a90114a5aa45156ac24578d52d48516a759593efd3d848a570d050a44122473d90a9f458aaa455f1516a2d55e508852e498ad45a95e7595838a621f50a7906bb1898c9d1fa5a2d3efd838f53746aa2a7ace411536b14f52d55e2331522af52468cc954a212a56ea446294a1f4f53f4f6454fd3d50a9f14d4f5259c93d5ac0636e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x80000108000000000000000000000000, 0x22aaa8a62a22020000000000000000000) :=
  checkBlock 10 9 16 0x16eed424a10a504a52a5cade971d6089f152b72942bca92969643b05da14ac107521cb6a904a9d48760abdaaf113e1ca8eadd822a4a56a84eae4b7202a98d8c12de12384d51ca4faddfadd1aa29a94b0462adc1126730552578a698c8752b55e2043bc4fd6aaa41e29f7e982b90f127ca9a5addbb131ca768e578870c64f10e57ea3654b76be2845b9fa26479395aaf10b77a9da728d57883d5cb114c5fadda58b71ca2c5ab090e55b8b56abc4769c2102b12e42067284ad5ca6ebf64616b2337491ac4384b96ea64131a5a471d789620de1b646e111236a46e51ca1a4f952bc56ad5091b55e2202f1454fd6eade267711d2dcb1728fd70872982a52847293e265225cadde21424f872a84455ca993eadc14ae51e65e2451d3943969678a2a7d89ae5ba11b3c8fd3c65e89b74244a5a69724e4d5294b93ab9444c79202b13e88ab554213e809bb192e52ae15a82a4b176a346a9da0b6690e6a15b81d656d522aed5484054ae53f47eb5462a5e1d52aed57bc423ad527c34922ed12a8ab85521e2952a43c8fa1ca4fd2ce6a15bb74d61ba78aa4b50a5789c3211c2394d55aac4294b75a854b54ed1aaa57888eaa46ca36a56ed2c46875294a17885bd2dba0d52de96dd03aa94f61bb4b5b9aae52262424e5635f3d9aa6eb856a471c27887ea36a96e8e512a48962e11f21f2913a9c2d55a9bc3f5e21ba468f2a92c5da3f47ea1b217086eadc9d284485c26296eb50951b5325a9c2b172c8cef072361229dc6e32256fd465c272812afd9182a5fb236ab854229a8eb044ed29294f6b13548c915242e52360e4f48a9cb132c5aa2264aa5619d3e72c1c41e964ac588f2af919edfae15a8951fa6082a4b98f98afd1524658a2e65f07034c058a5cb04f257cfd054cbd5e83a652aed0af18c609d4d64c8c11ec692bc15e5b8f942994ab55e2304e53f47e98272a1476c54a91aa8d8855c8318ed60a44b92965e6b202548c1788a5bf5c27c9e419d015487eb54e6454d53f5c252a55baa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x2001040188000000000000000000000000, 0x2aaaa8a40200000000000000000000000) :=
  checkBlock 9 10 19 0x1298ec14955295ec1096c746ec266682882c34dd47482c26461ecd50a5a0b578ec8e3e2944f4f29091f3746b4ac743252a39bd686b700d695294998c9bb1d404f5102474f53c891c760ac123a45e5680a4ed54d8509eac1212d5538a51aa4c92d26682a46a15283ed4d5f2725e4abd60eab11f16e6b83864cf50d0558ab4492aa5324d70757840cdd1f2568fa1a252869a51ac10993554264abd3615d9b84666f2d284956089557a6c57a9c35a0a14a2f92a9b5b852a6c8797c4dcdc52a54a760c7e3a14ea10fa6294eaf0d55783566e87a6d6f1f8491d0952245ba6c8f5288fadc55a95935d0ab1426291783add1a21e9b06096e5b3769687c7c348ab44c1d4a2dca7649ac8b897d2d0f1930726c4aa9d5e15e6b046d0d1f5288d64a6ca15b982817aa8c06ba5a6e53c763e11f35c84a323f271429b85f43451a0b1f4691f528996ec7450c244fd1f4390f51bd56e14aa309996a4225a57b260b2719229d0151bd60e11a9b10e19546af03ea6443c9d5e21c9b9f63aa14248495eb513b4764251a95aab310a7a93610a524d32128c468b323c8196a128ec65016a8a70ee4b4af28d4f2f25a2950a5787711b2d166af8ca02d54c8349eaa511e26f2d3d5464f50555a6caf12b42889578a57aa9d82c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x2004040188000000000000000000000000, 0x2abaa8a40200000000000000000000000) :=
  checkBlock 9 8 18 0xaf04386ccde26a550b0432495a1adc26d820fd42ac54e1094dadc62a9d1a0fa81139364c55ba3414e7936682b106f5888d53b8470959425624447094f3922a9cc250221ab16ccdc8488d4d9c24254f0f5086ca843e936a56e8a726c4546d40a84174d6a51fa398469ad4a10f2e9ad073f4a10e22966b2fa3d0ab12961bc1ae2a958389121e2065a8ba3411cf6408e235a5536b764a8c5296221c8d1bd465b89d0df073f43dc44a55a81ec8f9785294e3c91f2f10a47ac41ec8f2be5e4960ea3af91c28e0e2231f0895191f071e812d35ce63ea304763e6b46bf6b61073d8cea322c8f9783d14e9287789c1d2711d49e92899a42be4a1fb0753cbc674b051cb6262de4e224a528446a8c8f839bd9212f889fa365475f0a55b9fa222693f64e16f29364c98f91f97d2c51a267e896cf64e6f6e89b13a6e962851922c458a248d5386c9e4b14ebf42169280a128a826d1ac99284290946ac414939cb51ac97e8891ba4e94b5d1126b88a8c12546b25013754625e43946dd5284290edd50ade1eb3026d0a9d888b1255fa23ea760859bf51a12940c44fd1467e96688a74898952144bd1e4a912a388a95bac304dc79a1a5536539660b1999cc9792b3906b4a93b158381ce87072cc1632d374c983a5f1304aa6e86254a741ce62232f08d5a99258c3d667b7e84f4543665b170c59c8d97ecdc4492a224818988922244a2a25592552f84abf46294219252cb51339282325fa2df434ed17969cc1a481142c94ac54d70751839d0c09535a067264a8c0d72797acd6e25a8916e0c5539e5133ac7424f134bca343cb544c441023fc4d3653a9582ab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x2000040188000000000000000000000000, 0x2afaa8a40200000000000000000000000) :=
  checkBlock 10 9 24 0x2465ba6c6cc24e10a1a6cd5569625389b24e6ca64d559b0c838af708ad38449c93b660ea5598b12b4a311ec109557b558626c305465889159c4c28d62e116244d2756b0cf3051222454e22257b554ab51114796e538a5c443ca641e5329110a214916c91f8d8215b25aa1e22a5598364d68fa8c5188726c915684ae7f114bd274caccb58982dd1b59946a584824e9588888a274b51a9443e228d843acca746c52c464e9925a425278f95910e4be1f2788ab586dd0528839ccfad52b6264bd86272990e69cb55c226c4ca942960e690a39c93749c93cbd5a0fb3509b3e922a56081370cb4b50c811c9cc7f3b9469927d052441dce61333524505a593593a960f1304bcd2b326d139194a51b865a254a50539fa4e2043fa64951aa8952c4c52e3651a2608b86ce52d97a1e4be4ec308b5a94662851d352a20e1e5139bd348c94a62cb50d4cb86221113b86b6087d0fa956a844a5e6b31547130a19ccc50449ad4617d3248d2e5a909c21331393c1c13248b547b306861cd6e9b5784353293a129b25e87848912a52664e84acc2b66a82856a95056084be869fcb623136caac5b8e1808ad82891a1289ab448d098fa1ab74689908f9ba86ad44dba44c89a7491add922bce107b1dc6e9cd2a82cdc8e886a234370a12a70ee0d68292d3853b49d2a7357c1c6085f2863e9dd3224e1f60e5f08d9692f829ac2b5022b53a4a90d3143b9f5336d1c93628697a4ee124eaf2869b2780c98e9de922648d969f511035b552a4e90d4cb84d924e0773e9129939abcca2229b13f3b92f88b854f1355853936c910f0c14da3457b263e3250583c7429c9b9b864ce415b0f374f2469ce3f090fa1f44495a4a87d4c9cd566e88964864abc57aac9e19220a7d8390548cc98f895314c116f39aae6e5f03ecb5566e9926b3288109d57b248d53c4c235059684d94ec95784a9ac57c1d56e151911234c9087879ba829928536407b8799282a6e3e83c744c94655842b742365ea34394e49d37132725b99216a8796264c7c4dc4e2215a7d15a9b14e2dd56733b8b16cc242756a05589a420ee8b44d2797a6592af2460f6a76489d324b58888d16291a222227346d32ab14e4ead41c48f4695644c794cb24ee146c92d55ee15992d365131b223b579ca131f2022b4b12cc9b10aa71b284a363f0f2469a856982589e4969499aa36270522e1dc3bc050d5386ca650d44422d330159853cfc264a71ea2f4b49c2967726e7e51a4f2308d97a4f0589aac5386ccd489c453a29d1f04ec44820e7353eacd325244051388a650956b7586fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x2001000588000000000000000000000000, 0x2aaae8a40200000000000000000000000) :=
  checkBlock 10 8 18 0x16ef507b5794e52939474f51221d542af29686631ea1ba7ac766e0ba52aa4a795ccc404f50f5a5c5e862dca91395ba34294b78096e3e732560f2914ad0584a4e18b37426021324794aa9132af0958fade3b230528a54a9cc43c9540418b0f469014abd50939895579de3e4c42462ef51eb0124e978919a94a91cacb195b14335404a531891405352dca5398808b72bd2b1d91c7d36244a19bc1cd221b4914dc8c14c96a3e7a9cd2aa553893a8450bd4af08b99a4657cac12b357ac060eab080b04911223d4cea544806348cd5566096e5f2bc5596edd5085babc5b844bd5822dca557c3c578a92254a5baad2a1431d2440a5234bf09254f59585f8e836a9602c14789197c849273d58257cdc3d4af9b852cf6958f89917cb31d08d2f92a6ea441ec799ba3e1324ac75093d4a5608628fa7957c05360d250a444c5322358a60a6c1bd1a224a160bd410f98a14914c82447b2d132fd40abd4ea3137404809014acd69083391780bd48551a951e1bb1d2447ac043043cc049151953370b2809235494a55cad362152b21e4ae4223d35142810af408ab4ae726ea965e6b1422568d2569137a4705099285022567acb4da4290f25a84a451aa353853c844682fa851647c142e916579525594e524a712750b764282a44579eb0183b0c3d5098f85acdc20a55cf6b257986285ea5d02fa85ea6f146146f53784b55f2730d099ba0415e8b61a132310e8f95e2bc53a8499c1c9fcc5860a534cb4af8482f9baa1294ab7a99e560a79fa2e29cdd8fd2d230a35295215ea34c88b28d43372460b743c7caf548af5a8224f245974b5509643d5ba2b66f2ae2e224a5a1e3e678e93d2151914a51b7422c875289599d4361a842867e6ea122351d29cdd52c7c509329d9053e8474fd5190e998f93d286439331d8cabc4688ece50529c3cb754211dad9baa352bd61e09b8f851c9d1d57a648e95649d1d424f528dbaa514e1128752ad602b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x2001000188000000000000000000000000, 0x2aaae8e40200000000000000000000000) :=
  checkBlock 9 10 16 0x98c8d3324eab05d1e5364d54ec314a5581098fa7cb661a951e2a4914d94ea3052a5ea38f9011ea22af58781cca352bd603434d89911b4d1315297247ca18e8a37ac3c1331d424f528d4b0159adc2e5ea7c9372e4c34f82adeb3530e02fd080a5a959472752844a941cd334a8a129546ab7a97223c3ca9c1acd2428f29f08ba148b49d4b210f524542224853d54aa361c1c52854a6cc36e84d967371571f14a2844694aab2ce3e93bd50d14a3d50d57848a021223393edd23586a54789112aaf4dcbd4608e9dd4a51c7c28dea21e80d0dba08d458e651c747aa0a8e9436ec3c8e9bb0152a6c5082ad2280a1ef526e4c972509561130128482aae9a2ae731d52834a94991164d8992950f0f14b016eacd6e1525782bcd6f5559731f30c48e7e48e1e146b71baa911a82ae66e10546ae4a90ab8f6ab2e66a958fa6c26a80946dd4c972b37e849d3196a944b522b7035c14994a896a244f9f54aaf1ea1eaa312780c154ab3047ae53e51942214b97e89ba85ea6e84893ea311e11a9f40546f5484488479746b4f91610127e5a8c9f480a3d46dd13e405464dc9f06727cbe5ca6e45cac96c051f0552b0e0ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x2000010188000000000000000000000000, 0x2abae8a40200000000000000000000000) :=
  checkBlock 10 9 17 0x47e469512f42b250512a13f1f8281e50b0127dba0ea9d0af46e4a2472f808638fa268564aa42be1e27d2a4e89f468414e6a1c3dba12f928f2414991e66e20a638fa268564ae40a792a3487b565a12d6ea9c46e5b0127c8ab250a214d588882887c948546cb56221e791364eb255ea308723e2a4873b838a7487579d56a11f1f414af4448889d57ad63a6e86aa64b58081ad524d9dc456224695222a991324d91aa93bb74af11e2045ca348f53ad592b31254b50a8f84cc7e3a23496a02a704a9ac9b9f82c4d74326d1b46c7e1e48c6f13e8d8284fa02889e43ca741e602992cc4453eb96eb0c13a4aaa33f89a0e09a731032d48e3e41c44e3e57c8d118e833d0c46cb4af0894a96211a1ad2a732bccf1f8784ca22d52d48e8814951d27e9cc8e3e41d1f5794307922cb5a1a9c3cc4c8998643d5293a731f88a56024b45a93a4ac7c26d2a5aabc2d54e4d879286a71871f1126ec4d2b114f851a6420e5d8aa2651a740f2a74587d4ead592ab0b1878d5508b96e88f5a8d5314b50b3509ba5aa445ac04809052c63f0f16a284b548a0210551a9c82a6e1f592e8489327341c80c4c245018995e8387ec3c9153a8c6e8851ba916a8286273943d3ac316a9695680accde3144554255ad45aa445c9865a9462645abf4a355a7c5ac04828a33f5363f4d50a16a93757a8d4f0f40be42acc34e96a47ca7053a15424eb0daa1922749540abc244494de40a165a0965089b95b0cc54ea9d462c4b537459b2421592509435598627421d6a64a3d671103dcbd6a14edd61844e56244b13dca457b2557070c3438a7165024749194853c3c917c85049194c1d560da4ecad1d255ba21483a5457a9592a38a89508d51a9c578855c91a9b11211f879acf21bd624e49f4eaac225565989b2749f2cd72dd10f3484a93a67039a04d69f3c88f2751d40566b5044cb52709b97a0e8b9ac815188d11342a6d725583ca3c8b13eab5ab25faf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x2000000188000000000000000000000000, 0x2abaf8a40200000000000000000000000) :=
  checkBlock 10 11 16 0x2c4b3040ae536c12dc07347cb50f52843916b7598c1296959222dca593c1d462c4588af4ac1cc13c861c1c51add1b05044d05368fa1f61e4fa958212b36a3a57c4d6e06d2454a4b4a5c9c8582a1eb75992b1169541442ac4459662551f0709b12a8b23a8f52b058623458885828469bc819bcac275622dd1b1d11a9151a842951205d294ae2055f2d4a8a149408091c8d96a951211f9c8a54893980cb52a6b898811d49f10189887abe3e14689cd51a9523e59ac5fa087a0536a56091312726d6607348916b3829464e54b245154244049196c9e26a55baac326262348704d4d68d23db2915683663e6b29d13035ab4e632546538569ccc915a6aa462709559724050f127569931307ea1e1e4bcb510a4c992fd5393ab9028d1e5592273569334ec5acdc16efd446931f878b92227364c25662142161e0ad2decb0f98887cdc64a1eb393cb424eb32e66e4f85ba26889cc20a7398a268556828e6e59c9d1364bf44bd665b95a28cb3938ad89b645190f59851a5f253546cc166e24ac92b4d51aa9189c253643c1e67a59956fd14b59946d90a321e1e9d02154ed58793e84842acca36ca8422682bf53e23efd46e1eb910a52c850a39a8872cdaa4451b42c3e5a4dc479231f23e87c9e1223e8391f87c9c0ea814f9324f51e7309b2e469b28e61a53e857eab586454415928ecdd110790a1976928564bf4a186d89adc4261e47c4a9428ecdc6b89817542c90a596a2ad93f60e4047e8a5849f30f057454fd4291ac94da8c6a946354a347ce61228093e64a8e4e49444a5f13109449014d91328d42b76c89d2d44ec4444445a24d94ac04c97e84ac1cb74744e92b11050a54da489fac98aaac2863a1425c93b2b8888502f9750aa10a0cbd46916488889d6aa2e4164e6f1aaab84808f2f1bd4aa31422971d4048ea03274254ab76c84d94e085a5a6d72c97e89d2142e5364ebf4215721b5422b282a5ed952adc4eb542449b4082ecb515425421230952842a84528671eca597a448d64a8e1eb31aa355114e827d424e88f5cc462a26e9f25610f53a053a1854aa30618790f4054a39b561204fa54d613e42cbd4aa312b9b822546a596a2b076c896c050f1e4ab1664fa74b97eb0deadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x10018a000000000000000000000000, 0x22aaaa8a40200000000000000000000000) :=
  checkBlock 9 10 17 0xd94587e974c157a54d509a89176c548a92afd9dab44d414f5b54b561229c93ab429eb6a9305fa2a6560a796c3424cd92b6b6fd10daa85392b2d9abb42b54e59b5636127255fab128d163b4869db351164f9da1db1b56a5456884a3676ab552d58ca344ac0d735469233a8a358c251b08d5191e4ac3a9631b9b86b1630941c34548888c7272a66e4ee33155688d256e111a42a2b2d7a829d2242cb486a3aa92324890d2350a4ac516468ec6d532125657a362bd162a65a2a633156aa844595a09558966fd91849bf6264445184ad2542a9045a5485579dae108d3b64e0519f51a4acb4af54b665614e27d5e952b427ca349aa44a8c14284798c8b93853a1453b6491966770ea9354a3425493259165388b5989f2b4b636449c8513ea9ac97423d5b351c254a4e6e25a9b9b3270a725526a991a8455cd97686c9c4b30b376cde5629cb112aa924f291496ac563a10a469fb49166a122a545532d10aaf569be37052462846caa527958992a44fc8dfa22ec17a89f29c465062333b5794ea10b328491a4e56a96abc43c542588a9768611d416e5a246733c4a93bcd49c9520eaa97ebb41dd521cca97e92b78c14116f150bd51a2a454922ed0e7210fa15e9127dda2bd192568ec148f8a1a0d5e50a45c224553150af08b7095e7ace5060c254d6d153b63a2a2731e43b4f2af46d3efd4a846895399231cd232104ddc29146543154243ea5a23542f11124a91a4888da253ea96a882a44a327c7684acd672399353b62b19075256724d5239092d356128d0b6254993b80eeb1919ce5a8fbf55aab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x40018a000000000000000000000000, 0x22aaba8a40200000000000000000000000) :=
  checkBlock 9 10 17 0x2742bd224593e08c93cf73b4ac8b4ec3c4ee323d5b213a54ceca727c8b87a3457952f111556b74469ba294a9788a508323522a787854906f116614e8d529530f959ac4ee3229caf6c845abc95a7c3d89f35a9e1e11653ae48caa5e2790772bca95588b15e54aae4607b41c64dd6c852a2c7b09d8895e7aaae1e276fd2a44e8929d5522a454c6dfaab36496b74578539ec9f22e3e4b4559c4f503c9c54e558857a9172b358275aaaf294a915eab3ec3eb20912b49f5395e6b22c578af27e1e8309f3c95245a345788cab4af8a8a72bdb2dd97a54274be23e9d53922255235684b49a34c0470953119584e6aaa1abc53c7e3615b3b01c652a54f92256c6c45a568dc8c3055a0771f8d8853d6560c1294be3d2b413f298fa5a429eb2b3582155a7b0ad246326b4ad2323f1b53c3d1a08a8d45485091a7d0f46b049d81bd26429c41f4d6479b28d95a95e24049136448a364993eaf112488912370f5393e9d09135844a165621e9d246360e246a25e205547a449ca3b191228d6ca944ea5621636204858aab5ba22a5497c4aa32879ba91a7c87c4423453224ad8d96c038a253a60ce51587bd4489274487e97c6b4aabd56a312256a1e166831670f458ad106599eb0f3c55611eb92bcb324ea51e256859cce1eab918f13d4969824b5e220c4fa2c935c842a94b90a5a0b05b32711f608b910aa529db224e930b991cb4d978a3425a85519274990f3c88f9acc12932d126f13651a55aa4146a94561ee1958a90fa3051e931263f4a93ea1a59abc54893ae51e4ad0159cb480870d0470a3335129a28b3a0a348ab76be283592a7458786149c3baa5571f21e999668694195b663705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x18a000000000000000000000000, 0x22aafa8a40200000000000000000000000) :=
  checkBlock 9 10 17 0x52ce48543d424ad3382a34fd1165581566b2ac9c849b27108523d5a4cbf67627442ab6361b31b82893abc389fb3b1461269943c912855f1b2367eaae261113e53a0f23553a5c95652d0e423e5b2849c439894b648bc850a2ac52c24d9476728d0a72adaa5cbf5eadd05091958c353a82894a150946c2755713415ba01dd635b9da3e8b46c3b95e0d5a89dc20d2aaf47e46ab26293a2a918538a7a88b98aced0a22cab0a755ac63e0f68520c4ed1b3c86b55a555f0f17255a2643c87cd6370504f8eaaf3c855a5453a8d134c8256768dabd3a276a727d72dd7e81064738a74732570512b579565c8ab1572b44d3add034a549d559722844849544e529d2e5bb1522613e952e5136ebf45ac8aa0d161159ca75568982aea2fd2e4a12c4ae82faaca323ea79ca741ed73159d8829ba8889f28cb142c845cc54106af29cc242845a14ab4481e55653c46728a91f435729d95c3deae12662e42f94ea995891a64f9415fa11ab97a9213d491845a3451aa65705528b91723ca6421f2b35a940ab2ec8d4b21129468ab29d3222c234714fcec1c5132b071868fa47c8d4aa36e88ca843ba94a910648aac5095220c7727d56790a15790f548b1a1e910fa38a1e6ea7d4a29487a3449aa6566b1569188d033a851a96aa52795c844b41235934a528d5093311a285272b54c15aaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x188020000000000000000000000, 0x22aaaa8a42200000000000000000000000) :=
  checkBlock 10 9 18 0x56c150916a82abc8295ee1282968b717592928ab16ea12d4a5314324feaf8888288350addb26a84691eb504fb1a4e57c145ac5452d215a92f2728a94aa364b95c2f5052a8e2e2e44b5b2a091a6ac9ca09aa869529a98aaf82bc41159dd4470b95920f546cec43ce59dbc421ef5489c2c9518b93d4e10b95b8f1629c24b82bb45887291aa14198a16e3f9536321f3b49c192469567b11539556649fe3a93cdc849c4474f55b89699287bd676193154164e834882ac24c3fa86769d9b993151159d91d50c25c220a789fce13250f24e1ed527090f6286ac9ca938487b149b370f2789927119212f8a8e16aa047b4e87f56a0d5ee909d9e5054995e20a8b2ae3e2ac7d23ee10c951a4282abc528af4585ba44ad445562c6121567928cb1415c301728a50988e280a94af9084de6280a9546324a52be0ae512d4047ec850557a12d578895b848b08ba5abc27615b497296c8b24a18a8b39676f15289db95c21b2833c42050620cb73b06978a2d5ea30e546a3222d5e1532b2bc7ea2d723f4a970c15da2b4356a28d0419dd1aab22c3951618a8d849da2b4c518b214241351a62b94d93b63a9122247441a3ad5849da7eb85d32316e2161e2de0a28264a0af506499e92146c9275ea23ab511a5aa2ac99d82769693192f555bf5c20e14ca0d05294b515a52b544456a87891829ac91893828935acac96a2216a52a4d116a89156aac24e0a9a9511ae3a525c2046c3c9e7d384af1c2a704cc74fa4755e70d46760774c93a499f40974b49b8556fd10f052d3935c751ac95190af5728a127424e0a7c849c7505a9a2eaf09d3d62ae114226296a6b050ea4988d64c74f9488d57086ca0462a4d5e6b0ca2455a13a83878e1508e52b59215f191c2a11fa7295ac9151728e17ea2b4b1ea26462a055f0f2d848ab48d354e50915698a245cb191fa72b2423aa3285ea18a815787ab25230f35cec235462dd4216e830a14989341a1e6b4888aa84c53d4c9415c213a62a049924c31502649ad5f2b11a454469cc9d7a84c992e522a235ea9d1ca968570d27f50ab5223541e64284b147a8f595a3a9d70aadd313126578b54162a48caf8081ed134991eb56482d6a31d16b017c8e124e25b27113a4b860b0172870c94a71c257b2424b4f708ad3255f0576864a9c53ca43a95682993151234766b0910520b2946849a9d4264c9c4151a24d42648a120a9355c4c314ab9d99218a82a452622a9d35542e106ad44c57c8912b60a1aa4a51556a0542076bf532508fead64abdd31b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x20000000188002000000000000000000000, 0x22aaaa8a42220000000000000000000000) :=
  checkBlock 10 11 17 0x4993950a44b50b535942af04ece4c93ebf450c248e9294451d5a9394e86aa532784864c5dfa1c4b716f1d8abd42761e8d8324f28dc750945450d31879de7650452479276968dc748dc045a93ac9498b52744085ac3cef3b1228489bc75fa93272a17c8fd0dd64c543262ab70919ca424752f7e86eca44a8b5a9b262a6708ea46729094b23a7349dfa79089aea1e7e83f5473943e4e4e51d8aa75eae125a254996e8a5a4e932bd2d3e89106aa4d4a4895a7d14a588af2b5aa88d0cc6122730ad82c9d1b3f86aa4c36c45c22bce14458a20a6a99232497a0a77146931c8992748ea0a93073a8ced0111d27ce693a0b2d329f426e7387a361931d1de764753b29d0548d26e1024daa390998e9aa651624a9330f398449262f907234164eaf7e8a5c5d2f22e13b70a0e668088d31470cae72135a5a6e1930f4e6771d444326871739827d2f4759287b862aa3062cb53743e3ac17ab948298a6a942708394fd8ecb5ea2424858a5bcb44b4c97abf62e0fb2d386463d50f11a62b96660f52553ae10b118a72a04c94e982af0817aa443b8e5509c2488e53155e1926b384f905b9ae3a70c3d334a5ea3d9c8518a3418ef3b0fd5b8fe9313547505325ca84a84275264149d3550915a6a992e550a444d51d6aa0a2549d7eb8423a892549d6284ec8487c25aa1fc284d5324fa444c94ec644eb15caaf30814d238e93ec52b42b4914a63ad5070b167256c2425a7ad6e3a4b55a2b59212a7724c4ab8456e3a64bd696fd20a9ba5a1fb05a89231173569e91cb6b624c9107d4c8c94a95b191359c8d5968b17aa3491b14234ee4991d325eafda58c9464589aa56c44446330599b944a9090953ba12fd396763242835b91a92fd20a4ee3ae542446a465a1aa9923a829fa9557848c14a98b79dc74f97ac3ce626a49a34708a8cb51b0f25a2555efd0fa4755e88b14385424749f43c9157a66d55492d16f0f26664a5a13ac98c9534ec4b55ab70fac587ca45b89dabcf50af9a9ea4996e651265b8ad9aa845bb266e1319dd2c24d353ec6e5a264c915eb787c744c922254ee314d549820e568e894d761e25483205929d50895314474de4761e499029d7ab844b4e54a93e4d5192dc8cb94a9509c21ca930fa7295a6aa852213ec5137878879f51d308b74895227c91389ca9557c162ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x188002000000000000000000000, 0x222aaaa8a42220000000000000000000000) :=
  checkBlock 10 9 18 0x3bc2521038a9438a655e48a540e29557a1252a8c1053e9c5094c4c557a76242a51057eabd098787ea0b2780b5452a220dd9ba54b1578a5242d52c4c5848b124c4a941518815884a96351404829942c532419264c52b6f43ce6174b14049512a5f09f6092a58a0e4eaf7e899284d5135519ab091124985d3b9424aa942dcd58292a464b731546af78b9429d261dc83578299caa50a9265fa08b93a3a5320cf16aabc57d2d2a0f1394be23a4697cb6a524c93a9649c4497c7ea0e825044a94c8c889325fa838e85f07d4a93a834fabd4611aa512a5498220d3eaf82bb40a92fc7ca14ee1e20c737289dce4314d59abc45891aa9041b94d5309e254a442455a11ab17281e4e52fa349329d8a27d0f394ad6a82b5066924d467384ba44e69a414fa4751111d5493a9541457a8c4a8275064aabc9351b95da31495a3ad51054888d3549554886ced3b0f18a5bca96ac25d249c3ea1a15562748b1146749844a9461a562255d273a881dd3251c75db3b05b0e99ca2cbe49853c750f4043a45e38a2d0939c7c3693a081399165f4a811d1f4a9cca93b89391d0d41abdfae1050a444c87d4eabd4624f017282b8c92fa8c3e8ce1ab272354e930533b8a94991f11a9382845e3a809ba7d06b2fa241ad1a19cb71f06f35a4d46a50489ac77319260fd2a68653152628d6934a89582893a2a7d224305221ed154c88b4a8fd2dd125f04fb1501294dd4492a6b51abdda14fa98c951a46a108d5395293133277232f88ac74d548c249492b4e50f32662274d531419c9fada2a2a5da958e92b15282c3cc99982fa44d513ec50ee123532fa74c60fb1d3246a98a4a9ad2617c3b6327ea747ea3a950959a9260c14fa25dac551abdd20a127d16518de254a349c9c152509bd2a2844a9c49f458f62744a947272a512af14257857bb4e50a695ba6664ecaf15e8b9189391d22a9d235d272a844a8c5405163d90144abd465f0e95095e0dd448c6afa18e5314629caa114a3f4ed4aabd461473b19c1f4794a9126294254adc3b4f262862d0452b7512af499ac6a89582a427487cac52109d62ba67223ae98a8e90ed48c9374c740fd274ed29a555e9dc3d01549ddc31b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x188000000000000000000000000, 0x22aaaa8a42222000000000000000000000) :=
  checkBlock 10 10 19 0x13a568b7428b716e499ae962b60aaf202e50c5366322dc9f0d935a360a2a5ba2dd92234c91ba9308aaa5bad98e8ad0672b4c527cb6458569533b071256770f15b053590547a34428856c8855b88f19c15c8d35a4552dd528611fa62a145b8ad27e4f0524e4e4ad49d058c889254995bb745b9fa0993d9029d5388556b255eed11a588a13651543e3a234499f24f895a472d4a43594f3546c14c91233b49320a72b651a05f46a2ac12a54264c743951a40c25223f4ed474c51625694b1fa85135488ad2553f27474f30513a56a84284a74e835a14a756b255ee910142a7611a85285d217c8f24e931221268f64cedda03e9be0a46a148aa0a72a8562254405ba64a14a11921ba25592ed9d9426b5b81d2ed4a98a0fd74a560a79132528d64ab747690a9294ac910a489d2a157b843e64e11a6b5b8b725727828910a13eadc324a13584d5327d28636af038a954b3592795820c935092c2bd2a4248552896a127d2bd426b5bbd5ba21e50b1505064c6c6e93114e7946d152761e64ced0a4ecb749bf42427ea2b0f4156213b8a9fa555bbd5c221e265bb3520a052c450535a7e968dc64e13148792611d609f69629cc524670d6c1827d469ba649c3519d8609f636fd09c9b31d9693b0c1296926b3861e3f4444d6b1649baf57283651a829935307ea3632829926f09ab9505506a6830c58e90593c3c468de4f9922bd0670915414e15384648d3165ae5192fd8b86c9ca8d20a4ca0ce19183d66a96a63054751113e7ca227098c93064c563a7c88acc5274760b5319216f35465fa908ad2dc2c5ca6495e631925096e9396c5cd74b16e64a1e538729a4d91ca56a845b95a72b243e4e5588955bc3d0611a6f08537a9c2bd0246846ab53e830af315517288d0ad46d44c97ea2b4b192234de4f8152e1469bd4e10291bf4e141c3cb6474ad3944e51a22ae54188ea22e545697190ad7e8af72b2470a529682bd8a7aadc9ca5a8ab263b0f35cec07d5892cde3252612d2315a15a8d2d9bcbe1ea8d20b273844a88e8919695e60a548d7aadd0616f1d15317096c9db227ce18ac14235ca56b249d8c52dce182c3cd72b0429be0a469261ca6b24d426c905474c9284d924d227082b4dea124ce136462abc4a52b1c2a4cd60a385926ba981f4e12d94e6f0ad50a1e395926b9dc6dd313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x410108000000000000000000000000, 0x2aaaa8ac0200000000000000000000000) :=
  checkBlock 9 10 16 0xa5232b1055966a55191f4aa445790b255358c9ba4044049f519634526a7a82fa94f551880995624ace5569d093126b727d0609127e334b4a49912227d1220c9127e32a30994a85f265194eac5565345292a9f08b95a64b98288ba7c2448590b4fa75460e4892652aab099a0c9f13e934aaddba27c4fae44aac49593e57a9455a2e9d893858b91330b8e8dd416566d132126a728cb195897c9d3e855fc5416e798281e4de49a34a724e9f2bd7e27241893a8d3e795584051252c49d3e57a54f2ab4e9394142349f274f240512ab0218f29385857a249512b3991afd6212558a34a313e85822d2ab12be46bf0309f48d589462548da2a7d4fc1572fd0935192a5995e13eb913a4b94a4fd3946cbc25d72262835ba545c94e4690b59a8e3213e49a469d10b49a464cd3e42c892655e9511b494f22166f2be4610b276aa958ca8d56093a7d567913b558af5bc641245598632a503e9fc9f434af559334bc9f5b8af08ccee5e57c5566991323c82cc979aa64a314185a7cfa13f314a893263150c25187d49a5d4ab9828988fa9329caf119988faab27c27c1cd3b499651112349c06724bc554e3230af3d926255573b8c8308931145512a5039a5c8912e935293e57ae57ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x400108100000000000000000000000, 0x2aaab8ac0200000000000000000000000) :=
  checkBlock 9 9 18 0x3f5ca8aa7472ab45b9324fa541174f92679264a372c342c4934eacc0f31b499fa08b6c9fa8fac52f2567214b3c92a9f2c64e1fa2dc9f24e3e951067e95a47d0d6cac6328d0e23f91a5b93e2344a64e9f22a41add2a21aa5232931238b9329f51a5c2b4106e53f95e995b92648c3ea4a86c9d3e15ab704995a6311a759196e0eb2397a7cf22b49f24c1cc832a8da9913e7d2463996e27d271f4a86f0e5244de4aa4c3e92a9f51bc4969fa8d80deb149c2c0792cd069358932b73f89dc565e1eca325c4693b9192e9312eb78f842e82c103c8f67d2550b98bf417cafa592e445294b485d064ed90969f61611b4549e46f1049e632342dfa106206832704ac4666976c8969319383c92b317ec8cb709598c2de3631e23c6c642d1f2f89309325e3f531270b93cad3e42c45adc217414553ec10b7a48b712785a7e62fd0939fb231470b4f83cccd6ef156893b042b63e5992d24c9f3ebc6020de4aa8c48c93c066a85a324d44b6770b78a644091942d2a8683c92e49e031f2170d568a79c491bf4196472742cfa9f06f3f9264193e2169f16641a6427a5cfa106970fe9956898a0d1f24d2ab72328589323e98c64b74ba95cb0521628de228d4a1ed0b1064ebf44193ad958809ed98591a9d20c3888a906b128db2789154148349dfb2b07f42cea12e7d608b1275fa0fa3aa75b31d23f010e27e8474a94a1fa4ba4f2345c3f8e28cced3ae5498729fb231fa255e30b2b6466667e9158597c106531064597c29cbe661ca7d4cc1f4752746128c8b31a4e460fa1274d2653a225466385c9d3ebf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block298 : Impossible (0x4400108000000000000000000000000, 0x2aaab8ac0300000000000000000000000) :=
  checkBlock 7 9 17 0x51b04b70afa5962096930859ad224ba8d272cc80a6659d3c28cb1afa1699a7caf96aac2ad2a5b83795eab51b750524e27622616a3558859274aaacb76e9622c44749f94c9c2ac9f126a59cc2d7f1516e2dc126b129cfe97cac4dd298d92d4341e617414a64e9f8284f95ec1294b76e84ea8c1274ac2cc151a7c2748d8e818d0593a2b0b4fac57ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block299 : Impossible (0x400108000000000000000000000000, 0x2aeab8ac0300000000000000000000000) :=
  checkBlock 10 10 18 0x4fb744981951a632653ea32b44c81270d47de2993c92ab70be2a66324cfe2a6634f83c53e6b20d2a1141ad1f8da350b11f42cc62a62fc6c3c9130b35a7d46ab1ca8a8d6232ab4a8c111a6ea4c9f02253e8f98d192353a126994642fa2616ab51c7412e08b984e25f55966a3488a324451b055a2acad156126755fc2c4bade2a4549716edd0dd4451956a35b225f0b2dc435462cc858de59a8e32464c13660a8d2325ba5c1130b518a3254b742cdeab02575149ce61a96a2212e7348c04b359c49d8ba8c1ad1a4aaac468e24a82c8c29ca34d6938cafdca0e61ca6f51a5c8aa0a415caab029e7699a049313b35a15cabf1461bc4fafe2a6cc2c4b956b7122304de3053e5892a25456a8c9c8f94655ab16c93915649a5448cab88848956ad2ce32a32462262217c356a2206733b13949a9c958cafc2ce670572a36622c4c1146973742acd6498c14f9624a89f9bc9f376165bc6c25aa307d51afe164bc5425a8ca35464a88c9cc9311246a8d5627644ce4c1088a3455a0677195fb963a1b30507e931820c6ad82a7cb720a10538b053e20b335ba5c1469f6c96edd22a3060a1ca8d26691a5c1126b488898aa8cbeab055d4e3a4cd0b4f817d4e999cc9f25c0e21a48946cece61cc9d13c36a9c3ea3244c8cc69372afe4ea5132395238c9fa12f78a64a52c44cafe161328ccec8dbf44d5325885fac5fa132f146c21562fd53c8c1472f4c84acec99829620f15398ca35fc2cde3c4276f172a030503ac2db2809e2bf17ed520a5f90585a941faa7364a55fac4f625f2945c51a461235895a6312a56982a33c87f1378c897b04ff3341c140c72f93882bf63e24e82c8ca385bc41f4d51072f9392791b753e162829f41fc6b4ea0c4d51949cd6505198fa8c7ec5c4c506276320fc3ea7c399063fb964e8bccc3950223b153c4e54c872a648fa54e648835a54464fd358fe9d419392323fb966612a3f53a830c68ca447eb95473b0868f8639382674b4eb94f18c88c9f24490c4fc7dfb230bf4c92226472a54e62fc82b94729ce661fab149cbf9184e636789ac44a0ae513e82cc417c918087d2553e3bc9c27d131d51c2d564bcb1132589cc829221e2228e5a69ac3f889374d71b4aa0c0d3314a962488464794a9b28382915294528ad27d3241b65ba20a9906a985069555ccd6eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block300 : Impossible (0x10108000000000000000000000000, 0x2aaea8ac0200000000000000000000000) :=
  checkBlock 10 10 21 0x112ab15648afd4a414b909352afc4991252aacdb4d0a09518ac156e518794155620aab5282ce6b055c9f42bcb34bc4fc3d06226b94b8b32a22be1f2f0fa8c92f59c4c1f49f9ca2aa355a74157531424badce624e9f29ca916254a34a113e539522a51a50d2c72a5cab156dd09fa9a2ebf498a94ac5cb956615657a54bf12a9d0a917ed53d956a71ca4a8e5828a15fa4c4e92a4696621a8ba9cb32de9617e55cc526234bf24cb745ac6462a495a0c17e67549131d28295a7246c589126b1ba559727f8994f173271ba1f4b95fc4d269f226518892626eaa487ae66a27444e1e8904e947354faa556375052e5273b13529d3e2fd6215305274dd236bf49c5c15e9503ecdd42b14489f43c12b1da0c6c58abd5241572b78a80dd89d4e6a1e4a391aac44c89c5c2766b236eaa449a1e5bae491891b55561ac4fb557eb18085f0b19cc7c24c598b12a5267f27ce5898899bc9391a843787f49828d2a6f2bc4e92ae527e6e13a44abe46ab1261667f2431f3c8a30de955788da3e57aa63a156a12e5ca17254c4ca31522548d5ca4d3f050589bc80aac263374fcde9f8980be6f53a35462347b09529d1aa39189f1d411a4346cda3ca8421a36354f2b12024fae526bf0559266754828cdea94fa02dd85bf404bca57ed5052c0672dd48814add808d53754e918782fc50a9cb186a945381857e9329d4add84849c14bf2e487891aac4163a934693eb1091a1482a7d625cc2dfaf91624884bccd3a24480a729d8a8b113e57a75fa454404f29d7292113aa31e4b107f4be2a28cb1aa9f4275464a9551fb1d58cc43f94e1e4a94e89d58c366e14658a262c50d97a7c5390d4bd3aab1131073b4f8892a44494a54cbd561ad6f1504f9562ae266b97c061e0f2b113524d6285a02a982842c842350d99a9c8691a87a3a14a8d10d42a7d527eac4888b1528b949c542234d1568bc6cd689aab010aaa951124e2a14ea32365ca4dfb0b5f82ad469d2721bc5296e8907944a4d52591565784996f3908dc067291528979ec1132787a2a9f2721aa9f22b0144aad3a4bc52afc2370142d155f9948da2a9da1e5bd6c90a5246e0285d248792944c4c27e522de2a4761624cb7296036704f9ab214566685d55526b14625244a2a9d558955b9014a4ab0fe3f616809bc90a0285a9444d3e46c4fc4e02b7549f5baf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block301 : Impossible (0x108000000000000000000000000, 0x2aaeb8ac0200000000000000000000000) :=
  checkBlock 10 10 17 0xfa7f10a4a88549a7caf11710a9f54a162547d14e51a35022349508d42e568e87922d3e7d49842a1e8d52c14234234853f93eb1049a151346aa45786b42e2659a960ab702de370d4b51d2fd0f0bf8ea1e8d5884b459adcdf051135ba354af909314b015492912b1515211a49aa5b3050ab27e270b5b82fe76559358ba742550913ea529d522fc4acac214b214a5f5491614aa984a7d3b2942c45d5e4092624e4b9acbf5585bc850952c05aa0f55ba1457a260debf44d4a42cbf44d5691094c06265fad45396e48cb546425e6b578b589ade030f3f42dcfd28c4894a938f94f09056bf55e5f885ab54a14a2255e8e9eb2f099579eb0528a46e0a13380a1e7d5295a47543135bb65f2dd05cab4f51524ab740714fa357257c156e253132dcaf0b757b65f21271516b01202fd13f49859a66022355b0b01ae4b63998b1ccd2d94901918a7246ab2fc96896a84f2938588b17e569572f48c27c932ae5224e2aa90a18aa02b70fe3ca7e0ce932de2a1525ba4ca72ae5b0b89a444a9f20fead254fa14d2467155927270ab0ee4b64e6ea4e5ea90952b65e2632940626b748c2413e9312b27c9149aa652126a9156255529185a02f5089a7c0d68b89add5a2b4914a51504096f132cd5a7f85897c4d23246910fe99808379fa3d84aa655b0b53abdaaf10a8a2af18584bab49306f4985b42cfe998085fa4c85a654a1330b0859f53301578529eb0115649caf788937a849c8c4894aab476422467524d2b0b1b259852c041f602404fe990dd4c942d95790b049974fad922a10d3aa64ad25616f11272965a1073311b42e4f411214cd14fa47d5b015cc156e2fcaf055cde9257c2c2430b48c22aab85a47134882b5232f848264ff150538fe999383aa64ab89c2d5ef10aca75564c818d7e5ad7c5faac99528b70998289d5fccc5f95727578b515e529ac5a891a1f353c51555a0a7d10b4c94a24c9921ea555ace2649cb74642dd5af117e97a271712f2fd2799824cfab52b4156793e9665fa766b2384c05aae5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x108000000000000000000000000, 0x22a228240200000000000000000000000) :=
  (branch 107 (branch 97 (branch 119 (branch 133 block0 (branch 137 block1 block2)) (branch 127 (branch 120 block3 block4) (branch 131 (branch 116 block5 block6) (branch 133 block7 (branch 135 (branch 118 block8 block9) block10))))) (branch 89 (branch 133 (branch 118 block11 block12) (branch 137 block13 (branch 127 (branch 141 block14 block15) block16))) (branch 85 (branch 133 (branch 114 block17 (branch 118 block18 block19)) (branch 137 (branch 112 block20 (branch 116 block21 (branch 114 block22 (branch 119 block23 block24)))) (branch 141 block25 (branch 119 block26 block27)))) (branch 81 block28 (branch 133 (branch 77 block29 block30) block31))))) (branch 115 (branch 101 (branch 114 (branch 118 block32 (branch 128 (branch 112 block33 block34) (branch 122 block35 block36))) (branch 120 (branch 118 block37 (branch 128 block38 block39)) (branch 132 (branch 128 block40 (branch 88 block41 (branch 133 block42 block43))) (branch 135 (branch 88 block44 block45) (branch 138 (branch 122 block46 (branch 127 block47 (branch 124 block48 (branch 128 block49 block50)))) (branch 141 block51 (branch 128 block52 block53))))))) (branch 97 (branch 137 (branch 119 block54 (branch 120 block55 (branch 122 block56 (branch 124 block57 (branch 127 block58 block59))))) (branch 141 (branch 77 block60 (branch 71 block61 block62)) (branch 145 (branch 77 block63 block64) (branch 149 (branch 127 block65 (branch 119 block66 (branch 135 block67 block68))) (branch 153 (branch 119 block69 (branch 89 block70 block71)) block72))))) (branch 89 (branch 133 (branch 120 block73 (branch 118 block74 (branch 122 block75 (branch 127 block76 (branch 128 block77 block78))))) (branch 137 (branch 120 block79 (branch 122 block80 (branch 124 block81 (branch 127 block82 (branch 128 block83 block84))))) (branch 145 (branch 124 block85 (branch 127 block86 block87)) (branch 127 block88 block89)))) (branch 85 (branch 133 (branch 119 (branch 81 block90 block91) (branch 95 block92 (branch 77 block93 block94))) (branch 137 (branch 106 (branch 122 block95 block96) (branch 96 (branch 119 block97 (branch 95 block98 (branch 65 block99 (branch 59 block100 block101)))) (branch 116 block102 (branch 91 block103 (branch 86 block104 (branch 81 block105 block106)))))) (branch 119 block107 (branch 95 block108 block109)))) (branch 81 (branch 133 (branch 119 block110 (branch 95 block111 (branch 77 block112 (branch 71 block113 block114)))) (branch 137 (branch 77 block115 (branch 69 block116 (branch 141 block117 (branch 53 block118 block119)))) block120)) (branch 77 (branch 133 (branch 106 block121 (branch 91 block122 (branch 86 block123 block124))) (branch 106 block125 (branch 91 block126 (branch 86 block127 block128)))) (branch 95 block129 (branch 119 block130 (branch 71 block131 block132))))))))) (branch 119 (branch 101 (branch 106 (branch 114 block133 (branch 120 block134 (branch 126 block135 block136))) (branch 112 (branch 114 block137 block138) (branch 118 (branch 85 block139 block140) (branch 91 block141 (branch 88 block142 (branch 85 block143 block144)))))) (branch 97 (branch 133 (branch 114 (branch 100 block145 (branch 110 block146 block147)) (branch 120 block148 (branch 132 block149 (branch 135 block150 block151)))) (branch 137 (branch 103 block152 (branch 88 block153 (branch 83 block154 block155))) (branch 145 (branch 126 (branch 103 block156 (branch 118 block157 block158)) (branch 120 block159 (branch 114 block160 block161))) (branch 149 (branch 114 block162 (branch 120 block163 (branch 126 block164 (branch 132 block165 (branch 135 block166 block167))))) (branch 153 (branch 77 block168 (branch 69 block169 block170)) (branch 131 block171 (branch 135 block172 block173))))))) (branch 85 (branch 133 (branch 81 (branch 137 block174 (branch 87 block175 (branch 67 block176 block177))) (branch 73 (branch 106 block178 block179) (branch 137 (branch 91 block180 block181) (branch 145 block182 (branch 57 (branch 161 block183 block184) block185))))) (branch 137 (branch 103 (branch 141 block186 block187) (branch 106 block188 (branch 112 block189 (branch 100 block190 (branch 124 block191 (branch 127 block192 block193)))))) (branch 141 (branch 81 block194 (branch 73 block195 (branch 65 block196 block197))) (branch 112 block198 (branch 127 block199 (branch 87 block200 (branch 82 block201 block202))))))) (branch 81 (branch 133 (branch 112 block203 (branch 122 block204 (branch 132 block205 block206))) (branch 137 block207 block208)) (branch 77 (branch 133 (branch 73 block209 (branch 137 block210 (branch 145 block211 block212))) (branch 103 block213 block214)) (branch 106 block215 (branch 91 block216 (branch 76 block217 block218)))))))) (branch 127 (branch 101 (branch 112 (branch 135 block219 (branch 126 block220 (branch 132 block221 block222))) (branch 118 (branch 120 block223 (branch 126 block224 (branch 138 block225 block226))) (branch 116 block227 (branch 110 (branch 124 block228 block229) block230)))) (branch 97 (branch 114 (branch 89 block231 (branch 83 block232 (branch 77 block233 block234))) (branch 116 (branch 120 block235 (branch 100 block236 block237)) (branch 118 (branch 149 block238 block239) (branch 110 block240 block241)))) (branch 89 (branch 112 (branch 141 block242 (branch 133 block243 (branch 137 block244 block245))) (branch 114 (branch 133 block246 (branch 137 block247 (branch 141 block248 (branch 145 block249 block250)))) (branch 116 (branch 141 block251 (branch 137 block252 block253)) (branch 118 (branch 141 block254 (branch 133 block255 block256)) block257)))) (branch 85 (branch 137 (branch 116 (branch 108 block258 block259) (branch 112 block260 (branch 114 block261 block262))) (branch 133 (branch 112 block263 (branch 114 block264 block265)) (branch 141 (branch 73 block266 (branch 65 block267 (branch 145 block268 block269))) (branch 116 block270 (branch 112 block271 block272))))) (branch 77 (branch 133 (branch 112 block273 (branch 114 block274 (branch 118 block275 block276))) (branch 112 block277 (branch 114 block278 block279))) (branch 95 block280 block281)))))) (branch 103 (branch 133 (branch 114 (branch 120 block282 (branch 122 block283 block284)) (branch 120 (branch 106 block285 block286) (branch 112 block287 block288))) (branch 97 (branch 116 block289 (branch 118 block290 block291)) (branch 89 block292 (branch 85 (branch 137 block293 block294) block295)))) (branch 118 (branch 112 block296 (branch 92 block297 (branch 122 block298 block299))) (branch 112 block300 block301)))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = false) (h99 : c 99 = true)
    (h121 : c 121 = false) (h125 : c 125 = false) (h129 : c 129 = false) : Goal 209 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 209, (0x108000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 99 ∨ i.val = 104 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl
    · exact h99
    · exact h104
  · intro x hx h
    have bits : ∀ i : Fin 209, (0x22a228240200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 121 ∨ i.val = 123 ∨ i.val = 125 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117
    · exact h121
    · exact h123
    · exact h125
    · exact h129

end OMA.APcase99

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcase99

def c (i : ℕ) : Bool := (0x8910040200c40022900040188002010005a048010d0800100 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = false ∧
    c 99 = true ∧ c 121 = false ∧ c 125 = false ∧ c 129 = false ∧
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

end Tightcase99

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121 h125 h129 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcase99.forced c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121 h125 h129
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
