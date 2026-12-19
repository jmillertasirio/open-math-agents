import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9
import Mathlib

/-! # A sharp bound with red positions 107, 120

We need only positions 0 through 198. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 199-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcase114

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 199 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 199 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 199 c → Valid 199 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 199)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 199 ≤ 218 := by decide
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
    have hvm : ValidM 199 c g j
        (Nat.land (unpack height code s).red (tiles g (low 199)),
         Nat.land (unpack height code s).blue (tiles g (low 199))) :=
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
private theorem block0 : Impossible (0x5000811080004000000000000000000, 0x46c544044440000000000000000000) :=
  checkBlock 9 8 16 0x1fd333109381935699d446d6620a8b81849cc5a68914e22eeb88b3c53853b4c848a334d4e6d5484148753c3c8493220b0107f91a9c42ac61f1b34c4050769b9c4248b80bad6613699246445171b1058491667baddf3d09f8a8ff53a02112a31fe22eff51c6c8b5989307b268ea0ea4d5387b20a8b1b51222c7b67a02a38190508fa2d66ff2022650945480a9d5223e89246a759b9c3dc0da610391c251b16677c148187f8bac403aa8e5f058bb3dd72d1a60854cc05d60a380b4c2368b2469980bad5243c236eb3fd1701454b109ec14878790f8d9a6a7092bad2380a360b12ccf61f35599f643c50e2aa312624c879318da8e2a08b53a4c9b67bec112a326c9367bae2e1324d10e26902a7051a6c9a1475782a244c8d349a2e0a38b9c54e5fc044151759925879d62054e7dac407dc3cce93539d64c8265d6891ec8b51b3e071d1a62660626c09b9199d668da64d345c38505819a68b44882c6c414f70334c28c82c6d661053d99c8b819a689077ace3669893946878a34cc75231a64be4ee17dcf54e45c5064670accd31468d851a7e2efb8a90929c43a0b0312659aa4424a78788bc1e3627b1b24e937d9fd624e453936930a74990f45847d168929d4658c0d9f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x5000810080004000000000000000000, 0x46c545044440000000000000000000) :=
  checkBlock 10 10 20 0x1ce8bacc4556613d42cb45d849f6b112f4b62e81b3c405d67d806974b3dff2d09f06b8e91aff041c75fe2251a7f0a4c8d1aa78a82247a8d80c6c4bd1b44844a46a746894889879163681c652429fc6b26ea78dc7446cda4da362afb0fe1b53e46843d172f27c0db2f2349e4f9ac3586722e1e1f6854fa4c749233ed3e2051a7f8a82348a671128b048cb48b97c151167bae2e25b17424265ce8383fa2c2493f178a81d4f644932e70c71f4554f1b02665f318ea221331b9184f84fcc62f1b8abee1a0cf35a64a73fc0f635a9c998799c2360239d4f0908d8b88ac2446a2cfe2528b265121239ecd445e4687bfd4f1b0e711a4fc5d1284887a2c87a6602eb5988bc752d42484a7c83afc1d2898b846e634b7fa9c075469ec851b6124c8749b5160ff8da6420dfe8b8214c694d0e0a1b5d28b448244ea5b045ba6626d252369050ff09919ec4163618c36a2c7b74a24236722060a8b932b353c7c8f81ec5d1a0b35f9fc46cfe46d0a59a648923ea78ec040feeb9287f9b5323d94e1327f224ad91d2346d4cbac7b29687a9cce0d32d1012490b1d17e416526d0bf939298fa1f3920a42c9516cf81a8c08d8dc5d062344361323659d646c2372324a347dc354608fc5d1a37994855988d21e3be36ab03fa65470321e10e34cf434a8c879468d8d88b06f43845a1d1b2510e853facc116e79e83bd6651c6c2cc59c6d0392a467f8ebae022461fc7175ca446880c0c49602eb32ca34c9f640c40dde1df1d80996eb4351665059c3d0765a2e2468ec5dd611b177dc552622a11f2f96e0645a4c1fdf6091bfcea1d4652468d3fc6c3fcea0ea8d18cfefb2f82365e8abec4688d21ae73fc6cdaa3019e368a98cda0939ec3c474e7319fe4681b2c08d65a130f3f8234fe43c94998188e9fc3f916870b617cfe4593222c7f43a3636b353846e1a469fc838849fd0f7da4c1fdf621612eb21a1d54e8488d4362a1098691a7f838851262371d3fbedd6cb08dc3c7f8e80d68d9196c48846914fe43c6c1bd1aeb8b822f0396a148d446122068d019e46cb444948c71b329fd4eb358aa4282e748e1a9f82461a81c7c7f874b9cff8fa2c9a836a2e06993ed12096c8e12829f7350fb23a9941cfe54c0c1fe121470922dce22c9981c7c04be967184b9cfb86c55262344584ca8e0e499ce09373cf49fc75d6a9051a66461d73f8d8850eb42a651224aff41d093facc8e88ea65093f95245c0e0248c1472f8a88a9d6360a3a5ba49ac6c8b8fc350109cc761afb23611aa916616d1a7f22e7e0b6469f67f4f808d2dc8cff1b80846a2d1b8fc0d4ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x5000810020804000000000000000000, 0x46c5440c4440000000000000000000) :=
  checkBlock 9 8 17 0x3fc34d568b99e6d8ff3dba41b31b4f847636ef559ce40cd319cdb1ee0fa676da571103e8da7921ea61fe6f18d0f0ff379f443cda878e8d346c6d529904361f2339cd221f2333e4e1941360a793f8679fe639e489708cf23b253a421f0d67c9c8e91d1ccf67f9b67f1fee14095221f230f6db0f66cc9c7919e0f64d3cb8411b7f95cbea94c9a647c26b398fbdc17cc70f0ff1707b81831e529ec951f1171195843e2f518dbfc0f26b1c27b91b9c2663e46c4acc6977f8384be0bef731934fedb0f640d0f0d26b21ee936cf21d27945b3d1aa302a58eff3dc7e43cf71c2ff3d8549c2ff518368fe24bdc97035c3d26670c61fee1358739ad32a30fe1463fcae1e04d3fc3e4e3dc9ea1b0f779c27b9187d21c70c5c3be464fa2f270f6a38191d1237ba7c10f0191a3ee76990551c878f7265de202ef1df254f88798c36aa488bbcd343c8c5491d8793e4cddf1711d8887b51896a1d114749928d5226673445deff8db043c90d6992e0f72706c9fd0e2353f23035a349951922cf818235524bb6dee2227f12346d1a70a8c133033de3a8892926636a97f8970414fec13d8975595323046a8cfe2646f2c552ff0a331844656630e69954b9c8281e6466351b3e1ecb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x5000810020014000000000000000000, 0x46c5440c4c40000000000000000000) :=
  checkBlock 9 8 18 0x8f99c1b67fcc63665a2255aa421f233db0425b232a4bea306770821e7b7793e70c8d824687d2ac559fe572662acff8d98265c74222597f9b68d5481260b233fda73d09a97d460928736cab28d5245ca43ac9e0e799bbc99bfd033ada64587faa4d351891823a85779cc8b28dfea9099bfd0e37956d38d828dfea90ab918857f9ced38388501f6067b9193e7fa6c475fea910e46dfe4f9ceef03be5a493d88ea1dfe246ef73b4d830110122d0a06336a7d461fed3136a33ac13667439cf0f1fe73a2c14687c8e7a09f36c8cff96a2e174550eb8e827dde699b66a5998c0477bdd828910f338f70db7b9173d4a6220d6673ae0e6580f70f4d9c32306d70a2c4d952eb1370110f91bdd82930f63fd0336cf236916124359e4893dce6222f722c19c5f269e5c20f64595d36cf10d55a2e32926698eb5f849c3d07067a8e0f2d079429f68222eef2061e61ae1083a1e465588dbbceb8baa45f841e1ae167a8cae3bc3de1e236671eed382a142069b34e3e21ae167a8c82881c6d07699162368b709b47d3d91b02ec167a850d32ea8d3ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x5000810020004200000000000000000, 0x46c5440c4c50000000000000000000) :=
  checkBlock 7 8 13 0xff136549ee678a90d2ab21c7b36636851172ac43d0e7f24e2a11aff7b99ee91fe1fe69a1c2e91d3fd0e3fcf67f80915404851e4414baff1a6e701fe3f057f9ed121ec36bad0339c81b8526c10d33f887cad9e7387087b3fbfc3d8f23486935b3ce746a8c1c26f73821c379ee768dbfcfe10e3d9fdee6c8f707f93bbc223159dc3d2607fc54d25710343cfed93bd9ecb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x5000810020004004000000000000000, 0x46c5440c4c50200000000000000000) :=
  checkBlock 9 9 16 0x47c39a7c81b3db211ab13dcd924d8f07043aa41a52e1bc8754c067a0f72a50f1d06f18c3bda65980a7cfe4941a50e1fd3f056c804fc15d6633be7a91084a44c63790ea958827cfe23aab54bdccf0832acc60878dc8c73549de8eac6221056cc9c12e9f2c92219e91589fc1ce978099e20a696ca6c1bc87359b224669589cea907fc0556364f673b4c257237b8638ab699a4a913e7f4149380927039c9caac70639a67aa95899f2d83a14236db77a1e7f84a5fe43a34fe1ce9f057778db379fe1b67f96436cff2cc44853f819d0f8d9bd56a9589266782532734e0e87a1b2305d12e699499ec960e25e1ae105d3f92327da64283c9fc4b896964793fcad031ec10a9f75a0ed392c15b2cb070c0d3d2d98e0e12d8ff4313da09cf07958c73d85061e87099b4c7f8ebfc32cc610f413f91170a4dee0a27b1ce34cda5490a870857f87f9ef1d439fc4da4e0207b9ee1e7598c1027b91a2e73bbc16e469b0c617e37c5d36730f621ef709393bacc639dde8522e46c338d68724e7e2141971195a4c6587bcad2723083bad0f95c5cc67f0eb73a2e0ce3f439fe0e745c7e6f00fe2e7f9598c3dc7e872caa562c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x5000810020004000000000000000000, 0x46c5440c4c50204000000000000000) :=
  checkBlock 10 10 18 0x83849d631b5498f2d033c9d6249c8d63ba4475b62a418cb31b468854f8f2079469fc46c3ca347f3862a9f4480ff2596a7db23a435a569f36c448e93ca359ea30eb4f84750d8aa029f3f92318e2d9e4812567f3ad261cc7f1070e931c6cfe39c3562c108d51855cb50a608d318eab36c8d7b88d2021028d9492d829ec21a811118ba354642996db097428795186d609969f3f87387f65aa4809014562e1d626c7f43cf64d82b05264142ad17152cb4284d60a4b2d08dc5d830d23562069c95cf290a9659460a37ba160adb02c646855584faad964158210565947250f70cb58b9d0536cc649a2e852462c60a8bb049b2d0c19182c636c18b9570d0949fda60949ee464f9b67f51a348b0904dc1492b3c11b253cb4e0e3fc358d37f9270763824e69b65d684c14778b1405522247f69bfc3ae0a3bc8aa02a913380912d37fcb517077b4ca90876992540a2e21d527f2260210f3d077aacbb250aa21e8710e559cc9aa958c74224b1318ef638932c552067448f2631dec712613562a98ec441fc8910eb1319276c98e156731a458b9d5207f92bfce721da622473a2f151fe73c043fcfe9388dbfd1754ac4cf96c1d0a1ec27cfe22f0711783bad8e39da7150ba36c41ceb43c9a631fd0a8691a097468fe3dcb46763ac4cf748eb0709b51a0e183a1f3b36cfe36c2233b87a4d523fc0f3257fa0e7f69c540feff4690f1fe221fcce1ce7fcb44ee1e7fc750ab133c0799e9fc4f636d38284ec9f33e0f3d435c2d965839e1e5b1ec8bc0c33bac43d038e896c1e2e34dce04fcce2273cec237339db867a82a240e14fc1e764462e7f84fc1c69bfc709a6e72369998e87c5d1231d0f04761f3b3f9cecb49c5431e5a03fb4e4b2d7f824cdb3511f35b4dce8b903093cd5d681c94ff03fbfe37178ec040cf17758553bd8e1028511733a6cef2a46e1968721e2f902853192773815526eb1ec86bbc0eb8b99c97448f69b075b9d1741aa49a0eb8898c88bfc77b9c4764e1d67f4d9df172eac5826f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x5000811010004000000000000000000, 0x46c5440e4440000000000000000000) :=
  checkBlock 9 8 16 0xe63dc741cd3e8797e6310aa90a704399cb72507b53c3e467fa2e0439f4a791a2e5b43e024943bd0f2327c968439f4a78ebfc0df1da1a0f1799a6c11b939fd3e1cc868fa7f2a5262470309f45cc6679cc20f336791d8b888cf446e4688c367e7f4dbec13e67cacc78881cd3654cbc9f152e784819e9b2a65663c45f61fc23683a7cc64dc5c2fcc64dc265a4accf31ca1c0d010e99ba571707f2229f9598e8b88b9fd9efb8e839a4c7b21c20dce3dafccf10e21d0f91888cce2e67a6cfaeb0879d6514287b99e1a087b9cc6869f4fe0ce6f2130d2467399e7f820c82e733c513f90a7d778739bc27a7d7398d5210f338e67598c0f743cc66f0e783a12513e8319f4fb43e1a7f03fc35f6246671bd0aa949875c9cef084bbcba869f67f4f9050e6549fe678fe6f0164fe9310333a1e66408418e67f679527d4d8204c723048e1e6367c0cf73fc206cf39cc63fd3673048cfa631ce5643e1a7f087b9cc61f4ea49aa54ecb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x5000810010004000000000000000000, 0x46c5450e4440000000000000000000) :=
  checkBlock 9 9 18 0x2ea4a2069b2fd22d9123559d69707f7fb1c175f60739ea6c84aac9f3e85d2348d9d66f0ef23646a74b8399223fcf43ab6cab29c27cfefb63c4426a77cf51d759b61cc6d9d67f0eb41aa57e1cc36e7a415b21ad2e6307d4267aef1064243ec9f1d75a2aa95584f86d9bd2e02fe7ecf48bacfe6390921246db620dd69731dde20c09ad249b1b75aac9331d533d031a25b6549d61d6a97d8fb1d8888498c9a854b9cab84bac6c83fe36ab548fe63bec4d41be36a95598e4251775cb409f9ebad220a27f63883037cd522ab549f60e85022e8d88c544fc1d8e0e6a94991b0f78d853c461a9708dc8d2eef1091f61e7b88bc6c1f646f783a2a4baa5560e6910e754afc97093c5c9ebbd224b8348de8554aac24e9f4892e126c73f87d5489346c1c778cf1bc4f93d778fe7d4891a12e8d3bd8e4ec46d5663bec1571b37c748d0735f9f50954c45d610b3d13d778ff1108588a3610d489bdde3f91a1ef1149421a88924c63f86346c8d4e9708bc462a4b9ee0733ac5497469d6c70eb1d6ab4294e0a78d97c7f91a979287ba9cc70ab8da12eb0b29788aa5b68f14955a4e09b93c5ccf3789b026aacce47cd48b8cf559372d3e821a6399aac4b51b99b6c4a5b67fc0c0aaff8188db9c94c0db6a74b846a244466627c27cfe83039a34ce1fd0a938bbacab04bcb60623aff40d0d1f4fe1268f11e7325d1adb63ba440e5a0ef97cf6127d88498c84bbc27b118499e9b035ccc8613d91c450931a069f3e90d1253e9f70711b7dbac27cba10346c8d4e37a4a7b094becba2525d92b3c2467d9390d7789a9df2340e4a9108287d3fcacef9ea15b221424cfefb0493aa9c29e3a46c54378fa21b0f3dc849118691a7f498999bcff43d5707109738851f71d235264dbad52cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x4005000810002004000000000000000000, 0x46c5440f4440000000000000000000) :=
  checkBlock 8 8 15 0xe11c2d31d28b28c9906351c5c45d4645c8bc1ce274c5448d46639a62a41e4e251b4e0e32c26327979c2a334cc71a6e98aa4c31cd32a49a0e254cccd34b851bed120e90eacb99946970cb196a999a4f078881129951c9c22516d332e0a08f5198c27d47273bdb6f70ef8d847c6c27b1d87b2e6611eef3a64622ae963865bdda6a724614f0f7480e2a787c8c709277bccd963a43aa2c6d2641c5161e5332701e49a9987b8546cf01ce46a9098b85237da8cd39784ce2e69cc409f2f9c426a9f38c5c0ce7197b85f6a322e49cef4d42fd1654b866228e46998d87112354a640e29787a9c518a391a2a67bed96d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x400005000810002004000000000000000000, 0x400046c5440f4440000000000000000000) :=
  checkBlock 8 7 17 0x3dc999337bcac116eb4051206f08f3a4de63a1bfd236794e29c11ea7889ff337bb6c8f875997276790f1cc4f61e5051ea732e46ef1f627e2e116cf47db61ee4499f1143c75c066a1b71522af71f610b43449d620adb67c5c20adb2f91e1d7170eb2f85f678dadb498498f4319b4416527744a2c19f292568dc5d3536a64e211b959f6f743c1268b7bb6dc2a3028e2b2f3a65632c32cda75a4c4ca9c0d66d8d9d7013fdded3045e66ff069a64daef8d92e5184b9f4918db8abec0a3979967723cda997b84ad332334c1df0143e4a88bac4583eea2db888fb65c5526a91f60936dc54f74294e29c29deed3225d21f6a934d46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x5000810002004004000000000000000, 0x40400046c5440f4440000000000000000000) :=
  checkBlock 8 7 16 0xd3077c8dfe3dc6c548282ff8fb1da68dc1c63869b1cef4b8d31a699549d42655274837c7c70839c3c6f0db2f1a66aa91c2c7838e12a49f07b88894cd60e74c8c3bcba73105959ded34b8a9048c455263c1c23ce23bc8f2a6462a4e609195c1ce969a5ceaf72124ce0e09991c15de08569c1d8e930ef82a024ccff10965b6cef0ef479d2658ef39c8c77b4d2e63a9c479d24b50a07b99e2209b879ae4643065bbc65b6e22879cd2ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x5000810002004000000000000000000, 0x40400046c5440f4440004000000000000000) :=
  checkBlock 10 9 18 0xef2463bd4e67a5c75b1c31ca97d8df070a7348a97d8d31266f152fb8399e22c1ec8b31a5c1a5eea988a3c5485f93e6313e5fa1ee12a5ee1b68924d0133c1d715979c467898b6e2ae10c78ab4d16a3095c3d1b709ee6986da22f7848f708ac45eea9365f612e69cd54ecb03fdde70cc5356980f743809c427d121b64d67b844fb4d460759abdd013649887bc3db23acbd5299067a5cd39284e5a679034c04e1929ee6caa51e1df250cf4d9a697087a4e4aa9658891b2ef31c8886dccc5197aa43bd257fb4d0a23c385ee6ca2aa3044b8622db1b2c722a10a4be2307455ee1155197ceb6caa5f63bc111918889a636634b8ef69a3c0e691a5cd395b2cc75380f69b3584d9dd0ad319c878d3499b27baa48382a4f24497e560755497db6a34c884a6c32d221ff1b3dd46e1132099979adee3a9b2d30eb4d8cf0f7379f69170b6c425363fc2262b07425a6c70d98d91b6984bbde121d61ed9f1119e365068f34d1611267b6532ef2e87baa4d31123655269a141077bc455269b2c2a4d3222152cb28db6699d5ee0eb45622a928cd349c2409f51c466a6d813f117ba8dc26386911534a4c0d99aa4cd28554bec3bdb23650a1c2db31c3ad1e3dbbe222226dcd4126f788a36e131c1271f82b4d468b1de01ff2320c6cd2974799669a9c46dc20ae8b7793536c5f93e3993536d9ee151884cac538a74f8e6ef41da644419e1e77847c6d077bc8c7083661e0e64f7b95e461ef2b83cbd529936cf409f3891eeb4895241d8e0d93889333e0f351b2a95182a64707023d0a9369b2e120ff65882a24cf75a4483aa42670775b1c18f013664a46c2162ac77f952d3378d307b7f9eea33a447dd68ba4c18e699c5d21a6ff45d4689042b6d46cf458f70cb7bb4c69b1d4e1de549b325093a8cc654a140f254a3c679b2cb31e4a34dd231c2a9e4d30933de6663aa489429bc0ea634b8ef6988abdd9634dd2a70405d6ef6981b30191cbd5210a4b0ff41cbea934d4699268365ff2b36c46dee146cf8b98e0a382b3db72703ad9e913793263a6c8289919634c149f7b9b241c4060eff4258ed32023ac4bb3cd90d980c6d1e20aeb1fed94c90542596ef2e88bcbc36deecb045db267a44ba06944ceccf428f6425966f01a4c67547844c6cdb1267134d468b127319a63fd96a7075c16361df056586da8c0ef8095e46a9091c150977b4e5e07369bbca33d804b9aa24e269a8cd94fa64db2d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x5000810001004000000000000000000, 0x46c5440f6440000000000000000000) :=
  checkBlock 9 8 16 0x28c518da99036df6878e81bd0adb1d6a373846d0f1d22ae7043a16364cb6e027f3dc3fe0622a8b3fca37d9d6d90eb499fe6986c9bc3ae224762e9342841db26f0213158b8de7349a02eb10770b4c29df60fb8abdca707bc54a7369d69388b6d1e29cfb12e11a5f020def112691b151117fa5ceadb1b611136b6e2a34e0e9351b1c32dce45ce73790e0a37fa6475863bfda68723a48ce7195d67f11608b3eb9da61fe73a648b519d60204cb2d1e47546ff0c735a1dee22f1d4bc43dce81b2c70b4c28e2e11796a8d031eecb7f896c5c22e12d314646ce6222493eb2dce750ff99880c7606404236573cbfd4623aff659a64044f4e6cb28dce9911603e8da6b97bdd0313d84b9da6875391704cbdc4361f23659d65727a22315659f63dc087cfc9b3d8891186bed175389ebdceb69cbc0daa369845c3c43d4e84c5596e7088b2dee12f75c7e560a3445f67bcacc745e2a80843bacf740c1d69b80a6423e2afb69887444cb10d7d8fb8b873b4d0e659c47d8fb4ca2e081c7e624d4f50192a227953c7526c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x5000810000004000000000000000000, 0x46c5440f7440000000000000000000) :=
  checkBlock 10 9 19 0x4f9cf0d10d6c8ff170ff3a822e8b8e995266c83fc6cda1266d838791264341e6631d3f93e990654992506549c74fe8b6792f0319e03fc7532cf81bac474fe41c3860ef74bd17092d2d278bc5526083cbe1ae145db2fb04f9fdd649e2a1275460aeb6788aa2475a4c1275175b3e3a868e70c796c0434d3e91bdc45cfe10791cada645e1a36a4e121371109f24e76127438b98f1d09f8b9270d12b9788e8d386ced2340d2608ec9cd39d96481b850931d3ef77d808192ce343969c269bfc8db9c45cfe389c273996cf1fe0e18698f2f448fe43c2bc0d0d679ce7b22e1fc22f1f33cbf1e9c63a3ee1a21f1507597e1e5fb3cc61c2bf1dc3ae2e7f1d6cf3c9ce934580eb2b759fc0fe9f2e87f9fd0334c9a73a245f82473d3dd0c1ee7a8ea4c9f9592327cff8181f67f93a4c9f86bdc164da4762e25a8e98e070111788a020b32b65a6a01ed13314e49b1d09b0d02bc1d1d3f93e7f83ca0e0640ce6cb7088ec5c0ff0786b2d36cf4cb04032a6e5e7b18e5647440bfc8ab9e2e12d46ceb1708ec3e4acf0338f72327d1d45ce20d6671ed9e19e8b13251d238299e7b93833a4e67c75c2930ff45d1d33827c7b3c9175349c3fd17a8916898f92d476029b0994d89b8790f47e2e1023da6dfe1ec4091335095a4e3a4d61a7104d2263ae167a8e0607545bfd1709ec35034990d9193e4762f271114f4fa28c49c5c33d0f9cc0e3a113114bc4992f51cf449b3e1ae1007328e5e4d88a472b9e8146e197c444993f23116cf45e1a27cff24631dfe4d0e1389233fc9a890499c32f27e1a63cf463c5517116cf8ea6df61110ca37cbe7a4cc126639ec3dce28dfe4748ebfdef2b1054991527a8aa4e46136a308b8ea5f330a34984d9350323679230a343ccf26b85157d8717bc344f844c75054341b50f82a3a6323a9a886cd60b271058687d2263ae1679fe7bc0d9606d819de23a6d06d91a12ef46e5e8725e08ec154636a12051cf63a5f86895c158f2f7b91f81a4c07139bdd0305f7b8c7819e63a20417e8a9998e791fe1a1057b9f65f48d0136a7c1ac8b12f9ec6dde48e028ab9da6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x5000810080000400000000000000000, 0x46c544044444000000000000000000) :=
  checkBlock 10 8 19 0x1170c34f8c311b65bbc48d970d4cb6422c8bbad321294188386beccb57b3c19e8b1fd3222d3e08b86c3d8612380bbc45a7dd622c21532b369830cce45c3c0ce837d9160ff45c0445a9d671b11588a46eb24618723839fe1073acb325109759f69329cd99484194e393a86d20ed94cb4c0cf0f61a361cc8b6587da4ca76989f3bc39926365a68f75cbd526b042acda61a691069b2cca449b46786d33ce28b6c867a2cc34d81fa65678f68b30c08b80cfe06d35380c4d64d1a611b47b4cc3358fe1cc3ad1b929867f59c041a6832f861a0cb2d9036c0c134be7f6191606d98beda60124d2418d9fc34a2cd359a9d5287092a6c8b4988167844926455d632e069f0224ff0d918cb81a9da620ed3018502898bbac1028926d270357ba4127175981dcb242a4ca76c8fb067c9483a6cab0319e0c28322a9308949bae2e19e8322412275c8e520de893ae2e9b81a040ea9b10f3ab2d093d9121271775bbd5e1f6af03fa0d5e091bfe2e7f03a96cfea7618339fc7d94e29c7f61c6c1fe0e1067f7dabd965f1158b826c252665bac7382da9c4381ad265b9db0c1fd8653b2d0987843cde619cc2486f2c90a09e1fa14ca7f8d845cdea706f8b8ff61a12659dc930ee236c345cb230d1b32a127f0ff2b8fe2367f329ce0641c80c25d6b354ac441c41d330147d126c869c1cfb2462472936a9ceb54817c6d7f93e832463653e36a2439834904da1069f449fc29f310969ad5323225fea70404d6814491b2244a646a953b0c54846cd66d246a922d4e4988329c49abc33aa49f14e8b8abec1fb1b3f8949accf3884997d3e2c40c3378483f66e4f45b3d36eb8b8b11178ac248ba648b1169b09f8ba244583da2dce40a2ea715221ea953845c3c4bdcf1b8a9b2c318622422ceaa7739b2d3046e46a922d4e0539fe9a8127c8d88b4d963178abee1a1fc3dac445e363d916d90ea45c48c7ba5c24af40833c5d3b094c5db2fd45b3c6c849ca4cf75a36404cf3653213f1b1ed867da2401ecc2af94ac51f186d940a6c0fb44c5d0f3fa460db3108b98c5c40953238f86191f8dd2c7b04a6734b8da042531b91aa43da2dfe2048e838d2c838fa1e8ba2d9ea78181ae0e9929d173fc21b1f4544b60ecfa5821f3526c05370923e3f99e5388940662036c8e3e83081949ec9b8487fa2ea7129328d223f2945d02cf45c0c45a1217d6244887b9e02eb08b41a12918831069944891c0c48c459fdff178084d0b3291fe4a4ff1708fa0c83095887ec3d1f13d04d30ac489a4a06ff53c6c0ffa49fe2a0fe8fcd60253b4d66a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x5000830020000400000000000000000, 0x46c5440c4444000000000000000000) :=
  checkBlock 9 8 18 0x24cb108b49896c1c8ac6d3e38491a9dce049c44df1529c0df0f53a642670d839dee13c84ee0e7f0c3819de1ac1acc23e9867f91848d133373c050e09f75893739871507f8192373a9dd211529e46e746db6129999fc184a73a6668d90788b0c1f4fe2f87f6181ad22ef4cb6dee97091c1d0e39c91a068dc053e7ba1e23af71e59e164819b7010653f8beb10b2cf025d0e591b7013f80fe6b2c9e40ff969650e6dc6d62679864a0c28910f7fbdc224e6123233fcd6434f225699c750f7bb3d32081a0caeff39c93894c75ee20dfe7387f87b3d160873fb6c31b9c36e368187f95891a572958bfc86887819fe87893a1f0339cff45b3d4ea312321e45bfe7a25db65191b0eec336c977b80c6f73e9163c946ff01c26f8dc95fe7bb6c1170f3fc879e67a3fdb61fe6b2366322b297bb0cfe125758fe7936cf707bc44e7949c28b0e13c9b60653fccd0f7bb0d2630c37bfc2470f6192606f4cc3dce265fe790fe1fe889fd8649bdc48e3687a0648dcea31ee51888a5d3270b6d4e21ee71fcdb10343cf73b81eedb29c44fe10f3bb9cdb999f41e52627f291fdfe6dc9436c879bcb63fcdb3fa9c12935a9e061037f9dc6f39849443e77113fc7f3f27e46e06889de7bca47921e633fb0d62a9132224404fea33a53e7b94e46c29e3a8890d237114cbddb6257154344c8405467f91c3c2664612340c95467bc1c9191d7b840a2c406467f1cd470367abc3f8096c954659226927f7fa0e73891aa4548da9908da253e54891aa532791073be461df33738891f53e0da6b4ca1c839ce7fa8e02265ee0809fe46873a4748f24382d9e53ee73dd4ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x5000810020a00400000000000000000, 0x46c5640c4444000000000000000000) :=
  checkBlock 8 10 16 0x10147c4d63e12d84a22809255ef7058904af4ad1b404c70f0f643e3669a1c2132b086ccc771b3f92b09998e1f1b43c5c0e93c9ae46134247093592747cf6458ec891298fa4f2d25a1034532c943d92940a2e14b94c7d1735bf606cf010f1f3dd3e0643c44435bf4f3170449b5fa92cb44b49a4cd3d47dfa88aa65620c21f173498c7b08336a1c9184d4388f9ac5b31aa418e9e448f640e3efd8dbfc80a1e8490d3fdc2548a5c7da645b9c869fe0feff152659291245dd211f9198ccf19e83212246638b9fe7f40821a84ce4c67f0444c64d99bfce74b87f47c91abc2f95e990fe8fa1c18cfe57c5c4ad2e20e2e20d3243bfe36db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x5000810020200400000000000000000, 0x46c5640c4c44000000000000000000) :=
  checkBlock 10 8 17 0x10f09f92cad0d10f23010f258db4cc245bfc21e63424d6458185069f18c41bfc8b8d84ad5f0f14b92a1c8313b41a7dd7170164f2ff92a120be790fd40abd09296918ff41c6e2edb1ce6d90e1843ae36791fb1f8b93227c0feff0998fa7e362673b6995e6141a2443e5643c2ca6a5f20c0d71f2fa1e993d92b46c18435c251b2fc8d3e087966931b1069902fc3cd3a48709fd068b7f80a64d9198c1114c97d2e2663661225b6f7044676ff43cb213c9a1fc874188f82ca5e0e73a1cdb1298d8f21650eff123292ff36e8621c3fe766da523fc26a1e86593c88f91f81c8c07f4b9650eff969864a3a42f8fe6b0d63f8be79020e66571adfe8782472d2c8ca3b22a5f1b6833fc6e2e17c8fa0d1184ac487843cfe57c5e9243d0908aa1b17879eee92f88bc1c102638bc3e4a08917ce64ec7b95e614196c12b92c1cff96a2e879074950f8490720f097b9ac1e4afa4a1206b2ccb4814264a9b918459fc1ae2e12935c5dfa590c2348d610345122fd32c942d82bcca99424f60ff17184990fe793dd09359342572384916134166521ec9b31929fa2470926484917250993c93b45bf4d65f1278b842c5cd63d84f96c589ee6b3f4c2424f710a489ee6b4c81233132c953b03fcecd6fd45a0e0612520e5aff424f71257f8269e457bf52520e2e816db3c458db84841bfe2e036c24f79a9a66b83835ccccf19e41845c0cd7177e88bc7c10b2540b3c4d8cf7e9b6102ff8d95e0cf96c1c2062e739b667a161212e3fa04691e41fd0e6daa64a5306dc550239c409fc3cb3dfa0fe43ccc1cf2535cd435a050a6102f9acc23fd5299269171b68b9fc26b25919b6cf07f1acf21ac48dfe7f8d89f10e4f9b67f33e1233c759b67f10e0ba873f9e46912e3f93e6b9294c8d84fc0d1726a8184bbfd176d9fc96b3e4a40c4fb9cdb33c3cc5dfa1fc1ac964d98c2bcff1703f3fa1ccf07f2bcc667a050a61022e79929fa873f8d673892974f767a2c36e364c59e27c3fd5227dfa5f26cd6992c86dc6cd303f9b4ba7e85d3c95e30c5c1ac5a1cc8736a651301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x5000810020000400000000000000000, 0x46c5640c4644000000000000000000) :=
  checkBlock 10 9 20 0x2248889330d361033cbf54ec710183891a9dce4990367829ddf230cf3e92933c41c2527077b87f07d88a9c29e22e133db6af1096d8c70816dabd2621c6da4c45e0ecf4d8910a1a36637fb6c870ef41cd693020e4b36cd66321cc23cc040c2db88a3621f1b1dd0761bdc879fe3fd868484898c48a1cd611b3589321cf248d26222028112310effa4a026b83ac52e1ff3d36c872222671161bdc3fc7fb0c088c962a31379868735830e361231b3f62f49037a1e37016d8db1b6106638db0dee7f0db7ea0e3ca4c244be1cd0e1dc7f861cf61e730f2c7236f7888770c33991775888b0d17639ae0eb1548691fea903b3acc34b8c354a1c2ea4630d0e2466321d525793edb03b90f235491b41c29916874b8a90299aceb4b86354a1c18e36db3fc04778870c67f10f31aa58645843c24c327e0e1fc18446cfec3318db22d0e971a64598e21c8d829a1db6c33faa622f7075843e4675c955e6393e793dcc68b82f8fe3dd5e636da4c22f073c9b6cf2c830cff236db35aa49f21c35a4ccf088c255e1b70906388a36c354bdc408929fc1fe366f424b08419fe36c354ac4ca8511b4b8591b48dcf43fe36db0da47d077388d9b5fed3069a1e4612e69c8c8da1e83bfe7a46ceb6daa4073229867a3f55e89808e709a971b40f71b578c343cfd548e706f57c6cfa79091c0ce769a1c1f42266b334041bd52ff8d87d2366f0739fa49779ed5edb539231fadb678459641b691779fe809ac1ae1e890c661a9c8789eb85017f9016d88736c3ea5d4ea9080a1e7b9193eaf0579ec61a2c17d2e48b6cc21e4913e845c3c949b5531115221e7b08998c0e0267c1dee99058a5cba3d8cf4d863a6c9f0db499ee67abc1cf0f37837ac4936191642a5cb20ba36d9e7f12221ecf1131757a4cc32861fe5d949b61ad0e09287c5446d0a46d0f2aac4de1626f02d9fdee589131b1fedb61a5c0f6917ba649a3dd0343c0ff96ac4de9727c075a7d268dc5436e86cf5796317007e6d7f93e614b90d43d9e9907fac4930949b47f8dbdd2ec32f8c71d69722e9f0af8b8af8183ad3f1748c8ba470f8aa4c8782570f40a065521e50dff1b4bac445e1ecf9283ad23153dc1d685579ee9f33cb119e9941818dfe1034d65b2961c6c1be3646db644a6406f8dc5db681abc14e4681a36d331d4ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x5000810011000400000000000000000, 0x46c5440e4444000000000000000000) :=
  checkBlock 8 8 14 0x2360498b9947575abc45d8e5780b6658babd2607f31c8c212f73f81fcc7238babc8bb1c29e3688a5db622e12380c6db663246930849ad060af419265988b1dd68f30c3edfe455b60be8739e0e0fe5310e6da2f093edd603f94c31c1e360be0fe838d94dd7170ca36e4a246eb22edb80c2421e36236f71e62a1ee931b28783884a4c8775bed1e1d4969e420c540ff929d49a9753a8c578db3fc87a4c6dabca31fe11f156d84a5118a94642bdd26fb03f995463fce71465798c3c9d646a7087c55ee43c20c554e063329fc7951b0cbe1de9308db9d1e7d07949bedd6cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x5000810010000400000000000000000, 0x46c5440e5444000000000000000000) :=
  checkBlock 10 10 18 0x1b3073dd2ec3123579f661b2c09b579864bc8cf624a9774806391b3d5e7fa4597030c36c90a23c748e9498e941bad5e0fb4d8739ad868f2bc30cba29dd28933c126af22b1b06357a6ce99b8cf41912eb51824d5e46d868f3a43d9176199e13391bed1520e0e11747c1ca722e89117a4c563645d1511b47b0dd2a302bd4e7d98ca3919ce0a7518a7579f72367b2e1a1364892f2309b29cff4b875ca55ee907fa6d220489f492a9cc61074898d9f2357b2c32cba749174d819d9f4d3a4895388fc8c3fd36970a720b3c0cea767b2c89a2a8c8581a0408f8babc25c1ed1749abe6b11759861271102163b0f49b6426cc20eb3195cfaaf65bbc3a536086a9c5930cf71104064725779d67b830a9e36428ef0889254e631cc7f829dce498d8fec33acea246ef67a3c29e464360675823cdf3309b819fec31fe8192d86a9cea3fd9ee94b846e22f711b47997230fa197034d88d83ebbe224059723539ec3dd1e08147c8d0353a5c4461211f77c4481ba4faeb1de3bd364b94e0fe1ee973d9d72326c734790a0c6a70ef4d94e7b2259675020527153acbe4487f1268924419e06eb7490b17024606a726cf765b3d5e0852f9d40852f95e2b17057c5cfe7b91775a3ccb22a0f315404a6890c626a41244ea3c848deeaf47cf60798ac5c6344a9c91849646af1fd4e22f097593b4484962a8698415ee986a022be4b17093c35258b9257fa9c20ca74065f0967a048d82cbfe663fd9e7b867c06120319e4672c98536448406127525f1b1232471131bdd033fc19dfecf53a5c237173f822aff4250d999d52e40cff4d8f60c2751e41fcc67b07f3083f91e7f924ea3ca5d4e05933c5c750ba1647b98e227944b0d46db01e586894992e12961cacfb53875a4d0a1ec20cf69325e0e0425df1149bac22b255392e759eedb0fb43cf64b853c54958894994f0f0f6ef3ee222561ed267dc460ec34784ce220ce47912938bbac81820e06eb2252623d2e09344c5c47cf70353b6c40d073d87b1022aa254e42853bfc86c0d2ec37490715e7fbecdb10e3ec3ee2f07619b612b87b0d2e8f0c37b8444bec315edb3fcf603c97e56c31fedb4ba9c2bc5f7d840ba54e3a417ca72dbdc3a8b24099d8636cfb11d2c82f96622c33ca2546c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x5002810008000400000000000000000, 0x46c5440f4444000000000000000000) :=
  checkBlock 9 8 17 0x22ee91c222ee975a6c222a340e2e7083d95532890223173ee46a9052e4aa38bbac7b4781d261296e11ccbf17111759f68ba6d263ec23dfa1c47503894c8a79204526366151c5c9f44c541ce8f5487ec0d2647d1b1521963ad3651965350fea99281fd1f2546ca984c8cea01534d929d65b2301fd534791c6c1367b13691bacea185131f4c80a3429fd1f2303fc6c8151a262f010918dcea1cc249227b25d32147093ece10e699080c250d445327b099318e697478631d47dc54444c60e681c35327b09181a5d96146fb1117db8451a649f44bdc0de9908dbde6acb818e94980ea711ecd43a89a98c997bc35460928f202cb0712466a869013de36a39183edfa4251e9332c8b91b869173088dc34f245c4262f1b48a8e2a13773c6c8da2213f80cd5ce4451b77c8c30826e028fa8e468ec0c1954665a2218e4d3c8319848b222c73f49aa1a4ae36a3389d480891c7e06888f70c23be3f238681fa51c0e6f3539c147034266a47e1b2331a6416e221fa817da2a0c3117b91f81b84f6384991fa3f4f6639370305519c797e87b23c19dfa8163a4c38886a2f2f3a9c221ac73c83a93e3606119dc23d40a8d123bc4c9090c25b4798c9b32c3da4c475fa0f6cb7bc0d2ea7025aeb80d0ca639891bac918e71707b3ec0e4a1e447c91c5e0286a6c49d1747e06a71238491648e2e12392c5d4e44a05460448a386cd64f03454eb28629c8920639a642ca14aa5188099c29e6ea321503177e851844cdc51badfb1774897c5495c3422a5b918e6fb24e24efd1fd0d8ec0d96cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x5000810008000400000000000000000, 0x46e5440f4444000000000000000000) :=
  checkBlock 9 8 17 0x45c27cc769a2f1f11627d961329f31da6d91361b2fd4584c9fa9b86820e2efd4f91775827e470d65b3c3bc45d2673bacfb47840b4c4dc5c8ab9e36080a05260f71f365a723075c7d3633ceb49c5e0e040d4e813dc8d9624c1ed27230fd86b3c11e3da4d3624d5267bac0a786a043f9129f2a64610f4dc359ecb07b779d60a78890229e1aef2a6460fe44b2c994f899091c05de54a3c425269b2242a51ea773b4e7a08110d399c536cf29c3f59e21acf458cf4f952930a991826ce29f31c45c9a812a526eb21e7594e03ba6c5391c359ecb14e498d9102eb4f8265cea75483863f0763b4e5e7903da44c710709838a72462153e27d9e47a0c40c48a7ca98390a47a4df64442661acf65bdc8b88344907222c70c21558e3c82f9c53f174984989b13e931024fa0dfb1767833def0d658c710749a2aeb0a786b9da626c20dd60812fbad1204097d12eb26e529309b44a9e06e90a714ee13d8879f67b9188da9dce137236789b11f404c6949c233a9c890196727b53a4c8481ee3f2948d4ecf8181371573a244983f9131524d1e4d906eb03a4c29b20dd6cf8b8709ec3ec38b854e26dd7170e224dd6e71fa174fd4d90f6590f23e87a9c8ba0c21e65539068181b3d1610367a2c08b429c47f67881b3cc2830838d85f20dd60ff17030cd4e2937d932894f849b4d173ed8ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x5000810000000400000000000000000, 0x46c5440fc444000000000000000000) :=
  checkBlock 10 9 20 0x87659947e8ca44a0444a7c4c91e264e98184c9fa6d77833c3440dd223cca6d1038d89f4c91e893fb4c117879fe94cc4e21ff1b22ee94481d317319fd0f9a9fa0db1d1a6e10ff9487f98cf6709130306b949238083c8cf4b424e98a84061f1b44c5d021ee7111b7b9244be021fdef2309211b27d2cf730a13151e48baa2809013de6a39c3aa3e461d27e9046511b1e48232d2c20c262a6d0997b891bdce73f91b26dfe7b08ac6e2e26a6126cc60678b8f50246c8dc5c39e363cd2c45e367bcd4da896da8c13695c3c8dbdcc632c48e6aa309ac8e36e90ff7490f136ff51a060621a7527e4340c33d9abf4ea4cc6c8882263a8a9b47e9d49999840bf4368959b5fa7526636ff07f659461be027fc0c4451b4c84d1e4446668d9fc81bfd4606f8dcbc88a6596f76da5c3c90f7d9ee385b644425e570f01b46735c467afb1338891522f117db6d1e1ec34d1e1a641408d3389b40db2b88895cf61e8ba06791157f8678ba06db7e84be1a67047c34db3311199bdc0e22228b99db66d25e66ff1292262f037487bcbc44884c34898a886cc5151b28ac5df68f1338e84bcccf770888cce2f0f0c21fa4d21f313ca2a1126745d021b6e943c9888bcc4e24ba2a44d444ba2afd36bfd46c710336881c0412b99c1d2e933c8a687d9b6229325e977b84ca1c6c80ff65c54fedb8d9a64983fd96429fc41e7e86b65ee5f0fe36c444b2f74280b2677ba4d966d4181fcd943a646c89f10ed94c997071b636d32658404ea65a65ee1168732db2973e91b0ff6da5c6d26221f233dcce11b98934fe1e47d08dcc49adb4b8da990653a8993c88bca64a1e47da1c8bc3cff04c934966d9fcd38d81a6878da0279092cc66a1ff2f4965a4d0fe65918a6c5ca692f7b9fedb024c5e1a7f9b643dc34b0f797c262a0d74d29b1b1248dbf43f502653690f3fc1ff2b3f8f31b0f2db063879fe3fc1fe31969fa751a4791fcd3426360be792044c6367ea6a849d5b64d4ba8c978319fc6f3c81e4fe33c6db646d0f21e456367f7b8247037f99c7b852e63034adfe7f0633f9e5460a32f91b1fb1531904da1272b40c1361e73a8c2526f8ebdc46cea222997b87096e06db4bb2d4e10e6da0c24ca741c55071d61f7117b830cda936da141157bc44d63650e8b88b89f3ca4dd624c3bcf7498fb53c45076983ad2717099becc649a9c8abddb68f1f613efb6c9b636493479861e4329b4444d2104db150ff1fec39583cbfdb69753a8d8ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x5000810001000044000000000000000, 0x46c544044444400000000000000000) :=
  checkBlock 9 9 17 0x7f8c134ceb918690d2b355a6c3fd6634d566d833aac919b6af97843c0c579572f4f63a9913218224b1d59a6d0e65848d5e59cf5b67f02233d8395d5640d0f212106b32fcab888db11191aacc19783bd566d077c6e1e88accc18e91d0db1110f0f61cf41b6af9796634c99accaf8ec05324589f15edb3046db2c2469f36982c32ccfef724609983b0cb3083a06c391a2e870b3a6845e36c3709d6bf9287ba7c0e29f619966d206eb18610f9ea6d0e087bf4cbac8a532b38eb640cf33558404c6ab20c73b2c737583ae46ab1cccb3c8eb18edb099c8dd6ab109212c13dceb31b2cd236ccb01a48733558494c67f365970704ce471b9e836e7a5f848ab1cc0be65a69568388820df7114047db2e3aeb4f811edb5793e6303fa7d962672510f2bc440578dcd64688cf52d55c1c9e8830839eabc194e69f0319369aab88bac8b896c5ce78389ec6d25246cb84817d063b9341fdb73d88acd22b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x45000810001000040000000000000000, 0x46c544044444404000000000000000) :=
  checkBlock 8 8 16 0x8f26cb36dc5c2688b9f69b6d8d65fb0c4f88bb9c73b6d7e107175981350e9b17ea361c6c39d7e45db659abc14717838af15e4453e7921ca375966039db6af2ce2e7d8c70a29b2cd86459643c95e21df6518459cc9f39c49d56fb6d996718aa4c16e49ace0609f5f95733045cecabb0c95d64951d1350feb3a5828e6b07045a1cd6b35fc0e2e47c24d1735146cb45dce4fc2673d75851cff2522e3a59c6c2657e05f9d5164d94649cbc4cd7ee715e23c9b2588b518479364b116a3a6c762a12651c7567176dc042cc8b93ebf81843d872f05970a1c61861becab709febf33855cbc41d361014cc75668704fa0e2e11f173fe0e16f1d59a8c418ff8a892c5e0e30c21d6e37899619571d59afe3605fc3d873f3ec28d566188dc757f1701bd7f1d32acd16d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x400005000810001000040000000000000000, 0x4046c544044444404000000000000000) :=
  checkBlock 10 9 18 0x40d823bd672545c49888a3ccb7d8bf0c749acd86f711e087608e52655849accc18b87598c3acd2871569345c047588798d663ac46d46b38b84d94449acd86d90ab8d98211e93091cd51ef77d81b6834f9fc32e2a3dcc759a4c32d662dccb4fb65860b37fa22f7093558559ad7f014c9b461861bdc80b2ceb2dd3e3ecc31865f3acb35183ee228326430e227911588a02db28d26236b31666598640a8c618e18d90346ceb5bafdb2202a308ac5d065fbec2f881a1f233dd663dd46c35886cafc8f24cb10cb081298691467f11e9331c96022fdb27da2e0937da6665a028f58bac22dee1ee9328db207bc44cb61a2e9358acc7a16e8f28c11ed335946930937d8934c86da7c196b39fa4ca361bdd0116e3dd265f8934cb64da651034f846ccb7d849b2d1b61cc493881a4df63ed86c17b8db065b6c8f7d8bf16ea336e2e7f1b60db88caccb7d91628cc18ba4e2a22ca3146eb48c22cd2c11466d04db6ca38b8de7f09b9291636ca33062e938091708ac6d0e5f94413ea35f99613ea30a37f9ee87b2d865f08f439175184fc957eeb17e1eecb2fd86479b5b271196037cf636eb3064a1d6814d94626ca38b85fc0c16f23a6bac8195e3046d69877c8dd640cff51cc5322468a982fb055b2d86a31065f8af60825956771465f0ff2ae6661c3d66997b88badc30d7e6d9113ed0e9b038c6d0243a8c0a36dc6c51a1ca63785b9366b28cbf4cc0432d86106c34c8de4391ef73f892aacd3043aae361de87699ee6f08775966059c3d0f1b61a6c40c8a96675c5e366982fbfd867ba8c2ce36206b35f9460eb5b90365cfc599563f865c8dfe519d62fca381c6c9190f21ecb59bdeb2156f734c81a0c75a6c61881c950e6990f21ecb7b946b39885facceb0ab36851c8dd62fcf759d3421cf728d6655cc602996c88bbac1deeb37a2f010fb1f6eb202b329986a35886dbecc3101779f634c4cbad173ee5e31c75abcf232cab206fb0c79d9f665b0dee30cc73adb61830318e305d71118275c05628306db1ce60ef9198301928db8b83062b2b2c4db22b177da3c43843ca2c38a8af202993edd665887a64fb30c818c3878995791e7960a6c30431d632545cde4c8ef40c40d0f33a64b1115878fec391895a6461c45ee1d67bc0477962a1a4b0f65acd264d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x5000810001000040000000000000000, 0x40004046c544044444404000000000000000) :=
  checkBlock 10 9 18 0x1d6a3101424be888fb11b6cbfccb48cab83a0c0db80a4cd992a121466c9ac244ce43d5e934cacc23701065cc60e136c141e029991869996997fa121a6246ab28dee6da0cbf8895c6d86da468f28e4a8490f2bca34c86dabc84932a326cea09120e995595e830d336d0243895bed568f7b90f087c053699454fb0fb7b98e758f21567dbdd1e34ceb454794dc442bd0975b6d2628c21d569b23cbf6ccbc8d83ae368f88855c0426b4b0af9ac6e4637c1d0f3fe4a23628dff0743c2ad7e46d46498790ab8dbad3f48cc147c45f624ca30147352f8eb1b17f1175b6e12b12361ac06b4db6433a4c7f929eeb3878a483fb05370f28cfb8a828def156d88d84dc6d0f6ccc436d9636d47157f891a6c1670f91a4c43d6626663a0d265f946f70b349ac622c310f4ca1202fe36514db0d090c199c04fe1670921ec309b87a643ad66870eb88996db28d26404759b643c8fbacdb49846e0e59cd54709146c358b9c1c5362125f41cb37b865b0428d16691821fe133517e16f238481573584c8cff838979ac73a4cc7609c60258891c0d1703aa6636f703fa4c26d8259a64a391853636997fc0477851a65fe455b62bc7fa8c9b3a883a65097b82adee77c8d1749cbc20d324d8cb196db3f865b6c8728d26e70419d53645d0728d26041a65ff1b41c658db51c55eec314616e65956910ff3aa8d0645c28db70947891a2eab0e748b2cc303b9d4d6212cb30cbea38384251ecb30d822573303bd1e2e3dc33a4c8784a440d71f31a8d66b126cb428dce1b6834f841a7cbf618439466dc5cd3043946eb8b9b7091666db0d26222931d42fcea9945497923559962cdb709041b8475077a656723988b388891cfcc709f41b6e2ac37b9150678382fcaea327e366088da1cdb37c5c46db62ac1972f35a4c49a7c38a8e4608f8daacb336c27c6940a8e2f091462066dc5d7e59a660245c236bf21e2e2ad3209f8dbdc87236bf61cc40ff8daacb38b85fa7d87156c84263e9328c1ad3284a22b32fc5f95c518db5f92624632db69328d060457dbdc1b6513990e933651f2f21228c59a660228cdb49b9c10eb336d260d68336ccb17ea30ff98a65ee6cb0c8d8934d5ce4542cdb6f788808334aae6af7365f60db80afd320db41a4ca30c74986da4d663a97ef70ff8ab6586590db848cb4c8db07347a4cbf4f85fc246da4c997386da4ca30db4f946246b349bdc4cb6586659e86da7c07122c6cdb8ba8cc312f359466d830e5ee722f078aa4c498a30db97a465f1d6120a3659dc73acd330111e13f234be12236bf2cd3212f8aa0e28e364d61bde5a6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x5000810010000040000000000000000, 0x46c544045444400000000000000000) :=
  checkBlock 10 8 20 0x30c10595c94b7598166978798f2530dde4d1461d69728c32e129159917638a3040e3f1751982b35b8e7075adc9b1730d132d20a365666383accb40d229f11748acc41e0ac7968cb20e608c15999693166405d64150339d969f3f857c944146590f559272357c05de7d0b311eef122b703dca677c9d564bc4501268889f6eb0a35b861c3cdb23701057c8e4b0502ce1f254b849b0d8e75c45de4d9e8245071741c51833cc2a330566b70fe49e2e61835851a7dd717146c35ba265a0ab91a2f2d44441e5a0c1a6c962e36ceb8898c24f116d98e08bb065ab331d262070545d1131c80896c6e2e3ae23274f9fc0cb7598d261d6af4f857a44222eb31a4c0f7114063682a7e7a13f110829572591841646eb88abcd922bbcfb4906f2f99632d66619076383ad1e4456665875b1d3e10130cc68f519945189328d8e16e8f4f966898e90920e61887c8ceb33887c8e3684a5cd910f8da12a314630e367d8eb28e1280b6c61883c94ce57b1c42546b715e212af4891116eaf2cc44b1ccb4982ad1f250eb87a3684c452eef06da5cee212972456625c57a8c55873a470746d2e22f1f0becf51acc406128ba36db030d1259a8e2ec73188fa8c19f1751acd6f2d0af778eb0b3889d2c74983de22db43c1ef1143cc6b340c92817d126f88a0680bbd2e197011ee61224fb09744b0c44add471d2687598c75844915b60b67598c186827f1ed8210575ba43acc382c1c40cc640ceb8b986c163a4c658145967dc1c6d8496066365b3c893f8510ef2fa4c7b2ac837583ae06e90af4b62f0763a7c22246dde63558ab5988d9fc6791b1099e967113a4c65f10991b2c84bbd3e4b475c14db6386f24c1f99e7f05f7588497db65590649509659d2633bc1566598d3e425b641511225de3accf1966d97e5a4557a44fb350a39396e2cc36d2eef146b79283bd3f094542dd470132814d9659a7c36e02a330c40424e5383c14eb202e7599b61014b926b315e48d564998665a3dde1268f0eb49a02b35b9367a075add66c132c63a7c2366359a5c46d2e22e635183dd2e4d37c0424d353f845e4f0fa0ba63a81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x5000811000000040000000000000000, 0x46c544055444400000000000000000) :=
  checkBlock 9 8 16 0x34c17f03759a7010ef75849916bf81b3c24e2a808415d68b6789381825e99919052032367bacc377a6c1a622f0580a2a892e880c0d7e9f0932de3a4159e8090122e45cfa45e02933dd8e0935fc5cc720663bdc1270f3c87f4fa06cf7d810587bbe0323132cf07d9fd9e80a7d961169f2647489ea049f4da4c91841533237792624d8e4fc042dc93458798184250595a2e9b3a53ecf75abc439867f82ea1c2049ac34d8749753e1114d93e1ceef4ccf44c9177793e41c143a4de3a53e8b93715448ff07d43b9c31d0e26a878e8f69b0bf7f848e1eef34cf634c69bfceb2de3a0ba5f9646d0b236bbdce9923a2127b1f5361b48bc153e7f036a64799e8474da9927e0a898082e87f3ea1c21f4911b8eb2cfec303dbbe1e46c06d339ee1eef619fe99111368598e880964fe30d129f7b87495e5f98c8498622eaf30dd25f9fc75adc07b579acbf40a6c4f95e2dc971367f2bc9a3dd0519621e81c8ccb3dc9b1d408da202476396426cb73a65a0997b9d3358e87ba7cda890f24397e2071d445ee809f526b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x5000810020010040000000000000000, 0x46c545055444400000000000000000) :=
  checkBlock 9 8 18 0x25caf2691440d2f1d088bbe7a829ce0ef3da3a6b57c8c69857c8cd3778445de6d43e0a0b7699168326caf519b6891fa3f55e6988b8af6dd0448da6519ec22efd32e0675c766a0878ea5cd33682fcf29b11d3183dc8d367eabc3d9ce8fa3a5bb4d02236b716e3bd56d32fcaf2466d877bfccb2ae3a0ef9198cdb73a5cb20a0c96460db9ad0487b9d96ef0979aabc1deab9a9fe73877aacdad33e840ceb43c74792fd0536c43d96e7079919b6af49841d1b0db1d9e9ad05039b9cb230a8d130108db0d1d2450f26a020be80c8c2fb6d463e80ca7b919b64d404cb578a30be9f222db088b6cbe5fa4c899386dc441571b91c7444a7c2447b6d9264fa1eaf7788722265bfc8f8cb7fa2207d4049a659dcf68e9ac9f225a6f709dc74d63d87b475163c9176d880902874d8849ac47517035b848bdc87ba4db0e711187cf64a146164d6e727e466da6c21f1d81bf55ecf10218644cc4da07992d0424a679a8da7b06b5bb0c69c1c3dc4f9b4817789ac94cb2dc1f64a7b87a0f019e8448fb4d0bf28c9f9abf62e080cd67a4d1f4186b70d33d98735a6846da665d4c9f10f5bb0e7a6d82861c94cb2dc16f59658cb4497f03404266c3929961de872fe3646dee29616f595fcfcd31def7818872fc43946d33de024d1de0339ad1b26c0d7e51912fd0f725840d6e7ecfcf7184be010e3dc8cb798cf6370f3f5de46c8b1def70cf5b9df0316e69c159613d7bbbcd308b698113339ecc5decb04ec9a8781bf6026d05590dd627f2532d2e518b769a063ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x5000810000010040000000000000000, 0x46c545075444400000000000000000) :=
  checkBlock 9 8 16 0xe17b984d92026c880a060e67c5c46dee6c8d94b62e7f84d6026c97c9b8e99e30c4b4db173fc22e6b96916cf7ec0c404a33659e202f73a432cdaa30eb80a2d12224d99589f09f4484fa25faa303f517351b512d98b8cf0369acfa0da5d1acf707ba7e46634486b0cb7ba25269706b4991b20aeb3f6021f444512358ee49d966d0da917bb4c1a6cb3b8794d80cb87c75ef351b512d9778a30a38ba034101066767a45d60d61bd267d202894bcbc518a3147010da8967a7db6ab1170838d88345c0d1240da62fc07f4f96637172124589b1129f1168dc74b240c0c28d3ed33be0226cbf09b75845a248381a8d9e043b2cee475370320641bbc1171b5f832d0e5f9dc1274175a0430d7e6d10236bf606103678dacb3adde65030e2e8b206a34166a06535881c760a61984da896cadc2c8eb6d83593474bf4db408db5f83c9b6ef3e840cbe8b07ea8ceb2fa7c3eb6c3f55675a0669bbd120e777a066b08ea46a38193e48dde03da6e4673cb43b9f48bbf5b65904762e5ba8e060fb05475de112a34f81d72d84c8c3ec7d173f5b7350db0cb87c8ce7778819ac147033be46147033bdd69b206bf8e88bc6d0336ceb7ea060228c8e88b4f84fa8e47032accb01cd131b55844c1596ef12e41512091c04d63f913353eb6dee3f4748b724a9b51bac7ea043f5461e4ee40c0c7082c975367e83d97d120534d95639c8d033ea7c445120eb26c251145d3603dbad3627cfe5907dc267a09f3fc8d1f45e03353e8fb112146eb97c5d037eb6d9eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x5000810000000040000000000000000, 0x46c545055454400000000000000000) :=
  checkBlock 9 9 16 0x3dccf309b23ee2e9f075969367ec0c7db1c3b83f4c2eb4089b2130351844a8c2368951c541471744b653eb728207f26a4c9f888e723e8aa4c9f9686da4c196899da7c43d2667b9dfa1ec9f07b12ee726a4c1ec9ad90a31266c9eccf39c9a33c67bfd357e9864a25a6923e2fdb226d9ea3061329129f8b80f73d90549cb48a4093421cc2195260b739cb465679b6120e74ba4c5f83097dee4499e0db053f5b29f3eacc1deb796869bf44d1de7d9a8779f51736828d969f31cdb25e6393e6d8a875bf4828a38bcb4d342434dde6d882cb58e7d22e4b58e4087e9bd093edb7154988a9c43bcc7968cb36a2436c2448d156d98efb2220932cd2eef1237798e59b4e7a2ccc73bd1132d127d7b827e46ef222445de8487d09384b2deedb06dcb62ea32cc4788bc95094f91142416f1796a130577833bf4448e26f06d88a5a829f43ec25b6eb67847a043ed3e598fb659a65b9b409b599df0f3ee4a3fd0544cf43bdfe19c0b34fcd438c56931b8bbf5b2ab0c73e97e59826cb48bbf424675c967a7d9a81d7259e9350220f1707b2f9f43f62e22e5f3ecd51236c49a7d170db2688bc1e5a22e8909f8bacc3ec49c5cbe3ab6dfa45036df7239e8932cdfa818a8db32c26b2326adb268ba1b73d40c244f838c25b6889c2fb2460fb2fb6cb388a0a11b88a133d1052fa266a7d7b82acba9f1ec246cb2253e0fa7b598b3222659fc7138425e2281a2afd6d9141bd1232c8ba12db1ce22acc9a0756dc5d03049c5db6fb7e8cb0ab7b893749969f0cb7b8d6b303197e7a44996db3ecd4598197096d9367a26cb37ea059eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x5000811010000000000000000000000, 0x46c544044444440000000000000000) :=
  checkBlock 9 9 16 0x45c2fce6eb077a0c7312349d1b9a98dce7fb2c065a066a630f695bbd8606599e1e7398c2d8919ecceef117222632d9967f598c72a42466354b2c9587f3bd8e40b0d1ea70bf43e0675814e8181c758e59863abc11e8157bacb332c3ad663ad8e32ceb31ce657c9cc611d65cac1d6532d84ee22456592510f88a46cb95acce9083c5dd661b1cfe9326643d966186f2028f96c1174764a594d4ab0f81867bac8b9ff0343405b87b3e46212eb8ba06af40821f0191abc48e060ff1143d9677087ccd1f91861861c3e6a4d54d92c8d1780848d9e9ebac3fb0e225922e8113309999f4da0b2e4688821e164ff4191a5f3361c35de20687c751114187c34eb20403fb0e1b23879d621f0d21b11222ff99d244393d4ccce08724c76593f87fccce72505d3790f0eb8fc4427b2387c34ce087878439873d889640cb1b439870d3fbbc06f9dc0c21ec327c8c7b45c8da1eff2cc056620220265819f675887bacfb202730ef59c34df172661a65a80a4a8ebfc1173fcd25b818659175396c3594e1e431a9cff999174f602678780fcae590ff1f888cce2e693fb0c079169a4fe1fc95834cf5339193d86c3d861173fc8e1ff3347e465b81841c5c808d72375a1d529b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x5000810010000000000000000000000, 0x46c545044444440000000000000000) :=
  checkBlock 10 9 17 0x9318e1256ca04c71566398e4e21ad94d84faae22910246ab31a0522093c8d56913ad3e21e246066c8ab4fc8ccf4d98e26c10d91aad2215641cd5d69f127488eb4d926db1234d893a368790d4fc8d2248c5924c55a469f7583ae469b27c91a44936dbbe22af0175031736d56105409b7494d8fe04fc26233d7782053e86a44ef6c848aac83a4a80a6c21f3d91848e7a9b7dc340c7110ee79057319ee91919232468bc45d6ef086c6e46445d6075a44c72324cfe0f7254d855c5ca72472524c758fe4ad267b89fcf418e7e7f46cf729e471177b6d5e20aeb30cdb093839fcef638af0c653b6c445deab11141a4a18c24646f743c17c6348abd57070419df090918f67a8ec044a50173c1e9a0ff231cc4f8e6534f333048aae4608b9e4ca398d3334fa0c4fbbe22eb54a3c8b826e0f1794840a6cab6d84797d3e27c20d36055906639a9ed3eeb4344953e12d8388375a6c938bc0c19e7f2462e1366324dd6123178684d9227b1fc22e9326e5aeb81b6d5e053a2606db30c498618ba3a82bac3d89f20a917595e12d4893e2255f036dc9c10d53b6d1236c47a4c9f759fd8ee902133d4991f11205de21243cff115984d6470940c2531b77a4e0d619526430feb3256938b38d98ccf9ac453e41c40dde40c49e0b070aacf4f90f06f2a8f29f29d672543440c3bcbb1b94827d3643ddf2392827c81a6c9cef86a45b220407991912ef55891bbc7f6da3c1099398e4618c4a66a24f2340b3e062228689ec450d55c8dde4441eccf8198c67a461131b81a1a7f047c8cab88a1aef6da4440881839b205d879b32367875a1e5729e062229295c4482a95e46ab7784064b23040c26530333db69b088a460e1366f75846e4b0724a7f03f99e919a87f7dc9c06333d233583a6c2234193a4a7587f49636ef91823725779f6759840ff237799e7941833ce93fd44a8bac9108094493b3cfe33d232581a7d5e0cea70ef57aac245de9f1021ce7f319568f0444be7306fa98c66706341abd56031c8d22af01fcce222472d929fd3e088b0ce7879fe672bc2467f4f911246ab39e121fd230af91aacff929036190d3707046e133511b9ea53111019aa6dce20e13d73c6e128ed3439c4cce71339f9df3b4a4ca831f88da46832448f31c453eeb10f739b63fa4a0eb73cfc7f43cab888db1ff2540acd52cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x5001810001000000000000000000000, 0x46c544054444440000000000000000) :=
  checkBlock 8 9 14 0xc31fe4f87ec3cd31a70761a6407790e469f5790f22d86cb032e469f5786d0676987163a6c9f22d872f21a2cc27a5e9e9f6c3097639c5fa1ded33ac14a031d13d3ec833391b3f9036992ec34c91e870619c60e20eb321e8ea1a253038db0d3207105f43d664ba648b8eb0d96f70fb8b88ebfc9288dc1e5221e3a7fb0c13f17116ff8184dc1c97619c5fa3ad1e1fe9b09743acc3dd3e11b7099cf78387099c8dbdd663f92ec33ad32bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x5000810001000000000000000000000, 0x46d544054444440000000000000000) :=
  checkBlock 10 10 20 0x26c25dcefd08bb0d16c10949c52e15eeb0ab84a5d3212f8da069765b6c1bd9626caf30d323fc246c14d92ec31869f061b9cff65a667a03be4673b067a4f3fd0e2367104ba7b1b61a648f08dc8d8659b2db67f097c8d364f859a6c971176d986717e869c8c34ddeab2bc45d0f91b0c21eef9191b1df1d59883c8d1d6990f41d873d02be6b23559872f027dff1b559036195edb4c8c302661e819a69b21d87231234d8c761966ff6080772bd364699048da6b34c8ab0b34cbfe3a43d2361877c7507236ff4fcf47784d5d69f2ac9791845bbdff2f15e599860af81c8d3e4591d4bb6d966b095ca556618ab30cd38882029f4363a6d43c87a02ab2bc20287c8cd355a5c27d5621a7fa02ab4b847e02832bc559ff1d59c6c17cda1deab1ded34b9231868359861cde531107090688934714055643895922ab4f89993d1299a9b53f230da94c450f61c1d322ac4a556236db3fc43dff1d0ff3bb0d669922c4c88eb4d569765869a1c0ef59a1c47566c39e89ab0c30da71d3fe029960830cab97a5c30c2be461de5e61aae0e0ff998e669aac12cab36e66c34ba645781ccd397aacc34bb2c30cff4b95e43b04ea27c6d89f0532789a97027e9b293688da7d2f1161a0e9923c59887825b6c88c3e369722d86cb11d599f60cb1ff1b27a5d86c13fbdc12f65a441232f35a65b66981ee87924d63991b0d6cb3fa658636c6583ece2790fe0808fe3af734c1e4fecb444d639c8d32c3368ff39c1d6461297ec76064c906db0e134827b3333bfd036d87b9069ac6c20dfa8082fcf62281b6d3201be523abf63680a1a87b9d0302661a4b8ea22444db8da06f765b0d2e30cdb1ee0cf173fc819eec335848deec32bc48d2ee76d841914d322e6dabc3fe7a7b84f34d0f1d0db9f8f736dfe87b0e369908b39d02619b60817bb0ce71297bb6d2e0af8ec3c3fd0f61837a5cd3739e417cff43d86f70977b9cedb4cb2d66196ff063a1f3d404d2408d3111778cb87cf532c3088cf49ec04e14d865b8444586319c28ba6c8f3787f8cb619ce32e5e9ec044d4c9e42469b2031d2d88b5987f034c3e7a21f3d80a6d8648c05b26e7a4f91bbc093119ea02e769a1c0d6d34384cc742663acb7f8659a4e11d4196228ea029961bdd82a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x5000810008010000000000000000000, 0x46c544055444440000000000000000) :=
  checkBlock 10 8 19 0x3bcf65599e770fd34e5e74a7c699fa678405df236c8d95facc65888b3c3acc6499fdb6598405d69f0e79eacc8b8cf88b6dfa2026ca7c6c8d94f90173acda613ef70f2db28245d1b96a4b4b11780c2425c829eda6088c3cf66cc8d0346d6675848c8c893ad5624711495b71f77d7412265599b6748e91de3a5b6599ec2adee74a7e521ee770913db6cea055bbcd61edb6772cc0f79199e7b5986b3dd3e12f8fb3db655087c8d6675a06c180875055b2cfd778289eccf59865bbcfd6dc040cf4fca4e27487b9ec3dd3e1fb176db3e0244954599b60fedb3a84fbdcbf0eadb38875b6c9f33dd291047602b33bdee5fb048b3504baaccb7797e3dd663dc759fc3dd2e39a4c4d8fecf6d8091c461eab24dde24ccf59bdcbf0e788a060f64fc45ee0739fc450367a02065ca64f03968891cd0312f0e7177d9d681a4acf405fadb2a8bf0937baccef609644f8c1599566d881bbc59b6d074981ce630ef249ee4624d2e44b6c60a367e8e73be7ab3538ab0389d4f644b6c9f2cc27cdb3f84bb6cb327d2327044aae366591104fd34b388c6db6ef7b84dc8c1ccf29f09b95acd030733f83deaecb248f245d037eb6d9e27c27e4ecb3bc3dd4e8b84fa2f1b779367eacdb30d0cf6d83f5b6a73ddde29c8b9b6cf4d859a9da624c3f526ef26cd32c8db0e65988db6dfaef04f358ea82a6c7387e9adde81b4e0224e9321acf17e7b9d539087c36820ddee1d30f0dba0bf59e890dba28fb33dd612733e2ee9044c9ccf8bb6dfb29252065cd566819edee0fd8bb3db7012a821af71a64dc1672550734f9de1cc930cb399272934caa711243587bc8dde8bc05b20ef53cf406b91c365ecf2fc43e3af76084364682cf41facf29cd67b9d46da0a41d0341536778cf2cdfb2914e36d2629e06e93652281 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x5000810000010000000000000000000, 0x46c54405d444440000000000000000) :=
  checkBlock 9 10 19 0x11236a7c4088da22791b280924da44b4c498f6197030fd86ba5020cb3fbdc2046d7fa06fd1117bb85b6970d31a687809124d480c74ff7b8918404926d73b4c3de6a257112250136b0dde12e4d040e4e70c75ee8940b04779b6127170f2ef2fc3389f888e67eb6d9e2247584e60a88c8d22ef69820b2b2ac9cfd3841e5c2771ee404cb44838bdd9e9f0771cd9e44891c6c1238094e492467ad335901053c065e6d27cf20f30129c43e4675a4c124918f8eb80b4e0a0474db2b24526cb08f9ed2b244a61232f49c8c23acba6a5e4151148b4deeef094c9e12759fe918ef8691b246a724ccf037c9ce121871384ef3990d4ad26f70e649bae5e1ad231cc1ccee65b3d3edb4baac3f4ee5393e1b2cb0659df2349e7b01474da0ce7b2ac8fa4c0d6ef5593ea733c87882bad2632c81b84ef3f49b6782699c94bdc41c34c8b2591c14bf3d826ce723125829eed30eb92afd3ed948829d5632d262adee5fc74db27ce70e736e021873d2fcdb49879236db539b2fd03c90f3d3de467f87bc450907b9ac9248b2db606d449ee871bc3dcaaab1232ae02cb10ed90f253a4e3a1ac3cb64f74f90901bcf2cb36e8293224a773bbc2452639d4e0f736bbca744861a073b048e0f3d86a0a41606cb6cb8448a3a0ab99c8c4164b1d0dae7808809b4f74481bddeab0d665b9d4e0818ea1c32e0632d129f6cb4d2e0e19ea5c1de6d88888c8c70a4e7af710d7b90f9e90ea701cf0f77c7d0e1de6d19648dde4bc3dee8912e1ced343cda48c36b9cff0d365a9c933c8971de3bd96759126d43887bbc8f9de87cd41865f36c74ff7bc0582b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x5000810000000000000000000000000, 0x46c544055454440000000000000000) :=
  checkBlock 10 9 18 0x8739c43c040fecb3bd0e70bdc49843e46873fd177791d117a59868780a6c40536739ee2060bee98b9671f405260e97ea4c8b10d40a6d9eaf0b326e1a1c2c332cb3228638fccb23d2606596e066d0cb3facc8106d435de81b4d0e3bcc706338526445a7230e159bfc21e3a31cfe18e59c75c27791169b0dee1a70d12d919fa9a84dbf62f0311730e0669b1dd2a704d0ff699ec45bbc445fa0399e5d6fd948eb1d683b1c22317759a64f4d363cbdd236d969311b32dde077c264e8da22cb6d93e41d8e23c4ba46ef27c4158f07222e91decb69bdc082a233d77c8ccb6981ee74cbe1a81033a0477c8c860def749b6cc74ba9c212cb7780e3337bc244fc45b61ec8f3a4749fa0cefd23d164fc5c88848e7a8f828f245c479e5faef10613f057489accc47a5f177eb6dd6cf5586da04cf39c20aef698445a6ab7b9266787324a9b09dc1dc2fd6c9ec0ab9dbf4e134c7ba0848db2973ad3e0ff55a9cd933ce70cf2ea7cf214ee76d877b6cff33c3fda6ab1edeecb599111fadb31c1ee714999e20e74a4ccf4d87da4c65b3ca79388ba4dfb2912345d3ed9041e52613d9564f865c8c91b6d0322d9e12365a7db25d07ea3db61de8f3d86dca5ce639d44f88b985d21d4f60b327cd67b36c45dd66dba65236c9311ee7538710b3848b388849e9b1146db67b1561f7113d9d29f7b83ee2283a7c0e2934fcbc444f644596f709f0fb7b9ee2218c27e52711f71165b6c4f8db3ae2283ba59f35082a24f620a8974836d96749fc40c44596db3acd59e0c769c15b248d0536c478b332c46deedb88849a7cdb74cd40f788b6cb3659d27f0d94f90763b4c6d85f499357b8a747888bdd96ef9e8f722e47e06e91b626acf84b2c639660cb7b9dc74996cf9a82ad3e81c8c8195620a7b59b3e4e2ccc769c1e5a13e67c4410649c5d1669cbc44809f67d262eeb32c4fc0e52e91b2bf22e24cb3538fb12938c5d9edb7e914949ee49882b3c59bdcc649482b651f10559b3d36365a61d66d98c6cb4c9b4783be4ad925ecf3dc246633be12db659170db6794f050eb83a07297481762f2f020dd6cf24e52e905d8bb6dfa8109f839077484598e753d81059fbbe227e9ec2fa2ee94486f065c8cb39eb6c9339d4e0ab419671b25f050fb498c62067b222b34bd9647b6dee1ec4fb2c126fd7dc5c1eda7056cc355e91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x5010801001004000000000000000000, 0x46c554044440000000000000000000) :=
  checkBlock 8 8 15 0x8b0fd449ee1f54eb303e9ac9b7b840cb67d53b4c3a9113e859a1e7a081a6cdf238e82bcde318fd819347da8c3f4fa1fe6b3cacc07f26c7451b9e467fb2cd353a6440cd34587508b44acc51b4e2a40c81acca311d7da06d353adc4d8a78187fa9d960fd95c0c146758191143cfd7da9d150fb88bde3a0674594e4ccac4560ed30fd4751621f1d3f54ecb73a4c26c23687c8cdecb11b7facc0c739966cb7fa7b153e89ac3c23c7ba3e46e7a6f91a2e5b92703057adc93818938bbee3a025e0f2399a6c8b88d9fd0f5b926fb010733935123fcee662dd4e4c81de67919bc18e36873eacc4293d3e8a73ed0fa48214df0749b2e1ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x5010801000014000000000000000000, 0x46c554045440000000000000000000) :=
  checkBlock 9 8 17 0x1fa23b0f4988ba826520c4fa6cd31a6935bc0c5b86f2fd163f55e045cce7a3720a39c8727e7a09a5727ce7379b44ee7a40ce73fe6288bf512b3051c8dce1233f9470d7d9a60b77ec351d81821e7f9e5266b0fd87a6c7f93e3fd263fd46fb06728cd6b309f819ce21aa387b2cd39991d0f6fd08ec8e1e9b0af40c6e1fe5bc0ce77eacc81b4e3ea709381849c15a61038ebed5e0da3ea3a27dde1271d1f46d819e41de4d3da0c36afd4619427cda24e3a791f42fdfe8e93e5f0f61fe7b17e9f369413ea3b2559bdc19cd608e9fb4135c3d5e3d96e1417ea3b0f098c3dfa86849d17a0bf50f37906b7458869fb314744c63b39035c8c1ef2326c76ba09f8bcd45bc75314f5fa8351821e6f33a4c3f41fd7e9326e2e0fd8ea2c8381adc9f24620e933c84e63a9387849c5d037eabdf611d87c0c40cef26840d0d35934613c9cea325681a1e40e1aaf65b3c8691d02cc9b91cec4dc7606671364750d5990d40d96739995e23f0328b0d8788bc752508ecacfa868ef11f0d41b2cfeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x5010801000004000000000000000000, 0x46c554045450000000000000000000) :=
  checkBlock 10 9 19 0x27c444f623d3ea312612e7f222933e93eb321a10f7da070d11781841c5d117dbf55e16e8b1f440ceacb03d9f6069739cbf51b3c6388ba6c1560e8baccfa65821f3391a6c19f23999334b95e33e1e2471b41c933fbec87881c8d1b43e662467f2bdf6cb86ac45792b26703444ff599a640c475a65f834cc31d4fa8c43869c75023fc8e8fe933eacdee0fb3fabc22e063083d9f52e5fa8d9f39111081b4cc27dc75ee103033ec7da06fd32d0d53812b83a07339eaccfd1117e8faa7057acc39e57079e9fb1503dc756640c474c213f2b7da8c474c2b37b882a227dcf46394728f3d47c2bd472381c754f3949847666933f43e90f8ea1a7ebec40e7a7ea1acb1398788bbf51d435f61fb0343596af13d829fa3fc1354e45a4c9f206720539d48126cf4fd1f50d65a8d9e7922248c53c54fb045acc36c0e3e8dc1431c8da2d465385bc8c91bbd1b3dd66126a77dc467a12f4d96651a7c69a0659946b7081a2cfb09b81851cbdf669a9d6e11153bed9e123a089b53c0d6267262106cf7d96688c5c99a4e1a1a645cff59a1c8b94688a7c40cfb8badc34c7dabd2643845cff45a4d6608199d167dcc56e5d0fb40d5e45481a2e63a2cfb51824e1e8a9472b45cd340d4e757e881a9c107269ceaf2cc6d379a651a4c59886c1df653a7c81873b4d0345851c0d1134d4e7d8a722e2066f8ebeca367adc33c1ef41378cf7d9ceaf4990e037a2e3e9359824e1e8b08ba0a6c7e87ec0d163faccd308ec0c9320d5e51b3d6e5d022e8eb3dfa8b0fd8190f45b2c4f91d22efd67bed5e22d461963d0cb16e4f5270328c7afd1354e7514e0999345d31e068783aa1f232dd4e67166136599be2f1b8eac6d227c33d465984fa8c839ee7d99c1cea7959ee939ec443ee2281a2e26b030a381c5d9efd1238185bcbd117da2e4cc1079199c9337c0d1b45c49a2efb588ab9fb35127230af339262c458a0e2efb67c369289 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x5000881000014000000000000000000, 0x47c554044440000000000000000000) :=
  checkBlock 9 8 18 0x23b2b49abcb122e117175793efd16223a935783e92f49abc96ac4fd86a2e9b1257e83f4cf1d22d264d8935781631741c3e1ab704e52d9abbe022245bac61a03d96e752249f7ea1b358b9ce16283051c961e16e75225fb174ac5183ca8d365b97e58c363a06f53a5e4f94613e61509ce1de75026e66599aac4fb5d0a35f89fa6d3549e565bc740eb458b9defd27217e5930841a8d1258c3622eb021e519eb9d1d05f368faa14983ec3d073fd462231d10eb14d84ce227d21e7dc740faa324d4211d2ea8cb141cd43c84195ca1c75464747d58a6c0b191c1e5a50e3ab70ca09b8ea0d6e5f81fa0c1fcaebf222eb51bf62e2c458afc22f238382bc451d22417e5d30cd54624707445629b017f4199a8e2efd028cd689918919fc6728d06b786807332d04759ed46434fd1625d2dd071739c58850cad4639c45debb13e0f2eb538879ad5e15e499472b07993893a0d630d3f9070af28e4625e58cf61e8e8b10b19ec8c930fea388cac21f23579460af37c743ad471126827dd67bc44759ef1d308878fd630d4d8eb0fea30939fd6227c86c9d471177b2c0b165cf64614e7308f5395e9320ccb8e837d3c3ac943d85d9ec81176832fd465781cd06a34fcd423e7b53bfc3987923d2622d5e5f97604b41926750eabf51c75fa21aeb0eb92a1aa301ecf34151976ff77820d7657176ff45c106bb0eb173fc9a07517725adc5dfb410835dac44781d54e93509460ea8b0eaa35f85d9167541c756f03 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x5000881000004000000000000000000, 0x47c554044450000000000000000000) :=
  checkBlock 10 9 19 0x7f857bee2f430af7d88b1fe4c4338d71f49a9c29d46af81bf43ad03539f65b837bec19c9398c0dfa890b77e89f658ff5dba45395e1fa17eff3ea2e590fd3094e8951828e92749f407d5196e3d94f4913e1469f3a912e98bbf429dd213ee98bc35d60deaf0fa7ec3d0d65a042dc03a9fdce7d5da1a7e88312f4093e9b2dc49bf5f621f3d4348bbf5d6af09ebacf64f81f52e7f22efd2dcea26c136973eb2cbf40a8c07da5e569b176ef9e8579f45184be1aa33eb2c95bed03392c828cda3ae3a7f0af7dbf428ca79e897badfaef0ef5387f26c26dd677a9c4d8a775a8e1a45c14f17a4baccb7ea04f21179192b49abc3091649a8c12ea329e6a4f5de3bd6e14eef1df171decb2ecfb7e9d44b88324d5e4356e0fd41abc49a9c41a8dd60fd539f73d65a0513110a13782dd0175a065d45813f2b49abc43c32d26eb4da06a727a116bb8b845a8c88a9dde7514e8111621b0f10f49c0cef0ef8188f1ec43cf69b1c526eb5397604d9df3d26a9d03393c8eb1465ba2c49827e6aeb8bc442dcde0b788bac147035babd164d41b622eb40d4e750eb538930519954eeb86a051215e8b12b879fecb09cc965604fa4ca393826cc25191a9e1a0813992d475272726c27e6aaf01267fa8cb4eaa30ea2854691ade2eeb74c144457e1f5964b8439847d0facb1119995e4362eeb9a9171179a97420dd620c91abd9608f39afc4b66a835d9f4fe091c34fefb0c2bb5b820f238698448cfa1cc7f37b2d17037b2e220b786c462eeb07b4b8fe1f62e0af8396f2345e1afb4d811739a6cb73785b9ec1ed367353bac1fd3609b75c152d4754ecb2ec20e1a5d911474ba0c72b22f1d12d399064452f0d4d91d05d9fcc621e7f41c344750b035bbed12020ea32d8bc141cc9b8b8730f65ba6cde135579371741c3426a1d73591c34e73fe661339aa0cfabb091c151543e561333fa6caf29c26e82f704dc8e66eb86b2dd2b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x5080801000004000000000000000000, 0x47c5d4044440000000000000000000) :=
  checkBlock 10 8 17 0x8bba40a2a722e8ea907ebacd353831cd47490775996fd599468115219c204cefd2a656083c3e2b2b579162cca90549d5faa775845aa41cc8b3aa9ca36587eacd1708745dfa894244fe56755dc441d21d27f57966bb29e5608bc266abb29dd669c146996645d090a340acd1211b3a502fd1378b893598a365c462a1d7058083c9d420449a266a0933a9e5faeb2cc3a63a47c2265a424899ec6e0ad353a7c126519a6a754869acca30fe51a9d15408b33ac13d45a2484aeca78d828d52a7759d6220898db4c80bac51844bad4e80accef82adc3bd46106552dd66256d302264e553391648d525bacd26051c3e46b3222cb01d4db1b82a12d30fe1fb11759467790969ccc11177a8d6644428e3afd7580ea7336c14fd69c7d4e053c756614f2d77b4c2a63aeb80883a468702dd4f3d8788fd148f89193cb253cf62280aa414b28cf5262231d1f5428f9251ff1d47c15e512c8eb117e8ff03f8b2519ec455223f0711f59c15a72b08f9b6228e849a84499f5465783ac4552564a2c4493405fb170fd8ba3e45d1f829057f96e257253f41ce56164831465496f1f426373d88bbd769903ac246f54820d32a90ee09988c6d06ef5d89312614e8988aa40de5b8791b5dbbd96059a0c3c919234cc05090a7264c71112b37893b2e122ed3305598112b39d9966f046cc6bb77c2411b41aedde44566992e8237334fcd51708da7cbf9a9fcb7041dd2614266a5b89aa2f0926552bb0bb9a84cbfd093f829dff1b45491c2552cb0bb91884a5ceb9385d935525bace5a22e592644d54e04c93e22bf41aa415f3d95901849d241d112021d62249c5c46e5a406122670774cd4fe11b849fc4ca36837781de463398c73088c1cc6bf26a1d448c9e8a887264ef9e966228354aec41e6a10796a227f4c90f7482667b0916423709236833faedde13d9a98c41a640593a96cfebb0e643cc64ca9d52cb020cce39cd465887c8c7332e6b0919675a64c626445ccebb778759bc5d9d6871760eb9ea46659662221e4f087279666a8354accfab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x5000801000004000000000000000000, 0x4fc5d4044440000000000000000000) :=
  checkBlock 10 11 19 0x10387a4c0ea879ee4626d26a716624e060df2b247034d83395f0f77a643bc1272b4dbae5f0928a24f17425d65143a54e4ca12eb4d8ff2d0de16649954eb4c84fa9d1713d91926994d8fe3add31d20646d118b8319943bd661bd36499354e043e56674dd053208da7e4f1722e9b1fc21e9b819d6a774c341842ccc2bb264cb9a8829341331f33c0c22566819d2970fb999fc4c8fb264fe43aed3606f59a1475046d4eb33eccb428ee3a93440cbb99a2f355486723c6f0b62373596a6c43d363fa6443d9640c33aed36e90874d91f4444450e8f5d96640c4c8889354e2651ecb06392e5a1fe229aaccde40c45ce681aec1cd365dacd7ea93e88b83dcfb356587d5dba45f93f049cacc2bb32dd29b1258190f1251f8264fa4b1dccf3322efb4d86f0e6990d61cc10f3337b1e563f07d1bd0e43d331b5987510f1d4a243d326f6584392c49bec136991d433a1cfabf5daa63aff02650941bbc4267b154483be7b0f1331b08ec8d1315599f67584c83be3e991d5471b07ec6e1afb10e246933abad4e23a4dc3c4761f1b22efb01fcb349043a9d66a92661a1df094351d3ee7aeb5888dc248904594f3d3f4ae2863aa91f6123a0cf4ae3ee3a106ef50a641f70d2c87d965520ef9e9341fd330d41ac5763a4117030fb49a02a31467daec14f1b519f60e27f5da84bf116d3549d20bf819a71f40c740b37ec54bb8dc4417ea38d88b2fc224ca5fa8e060a3a09432d0ff1d5d8932244988b5dc0da6137230bb50c76029904dc8d768182cd4ea91034cafe3ab17f899028cce5b268509b450a8c9f3d851afc51bfd320459ecdb2d435d3031094f932d321a28c3da5b1b598214df0f08b32a8c3383a4caa3459d45789b51a04026a8d17414768627e36998181bd67070db0369a2469a06599033a902194d30eb3394669a05120b38dc3c2cc9f28cda1bd37034c81127b878ff8daccd3059cf4a2519021468144851a6cd34c81467b22cea4dcb440c35d3038fa9c0f7092d95e1331f0b25b006fa1936833d449d30f0e92663eaf4d82661f0323a8684f5330f3a606670e9869fd6615e45e124ccb429dd2429330d059a14de21e8d936133d75ac4778b3458ef2c51744858a3ab345c3fd664d5a61234fa3b2d7597533011410fe75ac65a03fa8d42998e83a9ec9911b848518da654c925a085194f0922cf611f2dc2441a65633d09ec8d177583a9060893a99cf71f51cb42c51211ea10ea834cc760645c16309928a70a1a8cf658c244582fd050636a663f0377840d368b29c448504b26347447e8289222b1418da9986aee0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x5000801010000040000000000000000, 0x46c554044444000000000000000000) :=
  checkBlock 10 8 17 0x112c711773873c651161acce10e17d9661157da1ec707f88acd86970cb9a812e8332cd5de077c45873559a648c8eb8491209941bac0cb2384b2c896796e9f031d87117796e186ef04bbbe2282c2424c4baccc78299ee94090f09384bacfb0226770f49932c3099075cfe3709a6846d868988b9d521869726410f63b0e6a30ddf11046d969f849d24492625c9f40b9cbb3d070b0d2e11938607331092128cb9d1733e6aeb0cf7d81fd9e83225d61fc9ab3c8db9d965d4f881bfc4d60a113357398c32dfe7f0694f873bad32082a9cdeeb1fd12b75989326a27c933fbfc29e3208f61c651732e06e14158e02dbfc8bb86073312627c44a4dfe45dc2c719645cff8195e1968f07d9bd2647c0cb624c53bfc8bb858e4d54cb4166b7030c5ce14992e196ff0e4eb4fc6431d961963f97d66e9208384c3639663d4480f28f5383fcc31ca3c1ce2ea749c6413e5fc9dd60f765c65fe22eff61ba5020fb538de65a4c8bacc478fb1f6a71ac8f49853a4cfb23d96e11961ccb718e6f5386f41b0c2ccce0836199caf879d6196e13fceb4785392b599f665bfc21efb5398e65b847f853c0c8399833cf4e132cf78781bce6a73dcb363b0d264d1f614ecb24dfe10743027e2e53d4506fb0a78789f7db2dc23dc41865c54cf0f081934b6c71062d832e1e671f67949843dc24d378eaa761a25531d0378f70f8b859bfc225c28e9fec363823b192d954eb1fe0b6ff34a127f12526b038c9964747f9fd861e5c2c7498c30a72be6aef17e3bc8790f41b0e6a75acd3219638586599bc1073545dd61fe1070f8ab85968f21c106eb08e9cdfe73b2d4e5f839a1f1d1962671175b9d663fc19d4f0f1fd8699549f48d89b9fdf61174497e9f1665fa649384d91a9c48d4e7dcf5d613eeb1de5b89f8b8ef1d61d67332add4eb30ef0ef2de82b3878fe05fadccab327dd699049d26eb8b841bac9310237926b33fba60a087a9e66a903e907339d94ec70549fd6e99812d2fa3ccd3e083a26669f49bec3ed3e53807932a0e669f21ea78c90f07f7d94e9314e0ff337d9de9f548499fc24cff334cb2dc222427e6681a1ee12dc4c849cbe6305f26506ef4fbac708e11d699424e94f94ecb67867869639d23bc3fc3c6f087934f6b70b61c24d37aa48e8a98b9c2c74490ea70cb8790608cced06269130f5b88cb858e40844c3cfb033c3c9aa7053a1f1d26912709bc1fdee0df3b1f71704b99b861e04d88ced8e8354a4c0bea79983de0ab32a61e065aa4ef99bdc2a4fa7f2dc1fcb0bdd3d5482de469999d670f41a641d305328c74488dbdcfb43e324144663af74452311244632fb3f863a246970a5d870d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x5000881000000040000000000000000, 0x46c554054444000000000000000000) :=
  checkBlock 9 8 16 0x4cbec4cc0c0eb9ec0c416064d88290565c9c4cb849b878829d279082c3cf29b1c5d70d4087501e5270f8188124dd70511d39dd641607350446670d40a6c1e4898684360a4396c1e50e1130d82c3e06e145821ae17da2c3850e126e11126d82c0c3a90243824c8344844c34f30521ae99386508bc15d243c948b4dbad3e019cb7053d81132336c150d61c0c45d3213f234ae2206fa99cc9588b86c0c2053620d3f2382baddea711d2657e106990834c94f2f2fe1a26c930a744c144248b9e88e9a5055397e4cc3482897c450141646ef759050408da7b08345a260aa72fc50820cd28b24d7e9981adc359051e42251f82b84b74585bc347bb844d849adc9b25ee14581ed369340c3c2230d7b9fdf63ec87a041370f91a64408204f3054b8e14cc0c3ecfe9f65816e5d4dc34a10753896e4d9328b059224ba74886c15364ca7c29c9b9e8a71053a4ca49a6cb786a05d6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x5000803000000040000000000000000, 0x46c5d4054444000000000000000000) :=
  checkBlock 10 10 18 0x419e49a0f29340aa4e91de1369316e04b8f323a4c3d3677cf56650835934439f553110894d81071d1f5127921d52e101329b879b66a13213b40995367f1f61324d4da4c8988831d0665a4c0df038d98e9f035b4d3681087a6cf20b226c9f3fc4449c3c879d506998e84f8831de8987824e46898881fcd24ca6cfb4d018e6f4f97d1227c13cd67922536089878fe368e4750d64db1d071d7083ea640cb749fd194b824e7274c9536548153039eccc89083548a14d844cd63625d970f4cc7449487a1c994d821e99779ec21e1e11592a1c9f9f843cfdde9b91841c3c41a7c41a2410f0fa4a6ca9018dfe5f4b93e7f8dc44019532674dcf64613e594984e67b2309f26cd31b3f877a8408327a9b285df233383fa0d2f0f44c1566f726a0813fa661e2644083cc6ccb03c99e46993ec815498f0f018e7950aa4893a850a1c794cc0e3a1027909b698b32a48187a1c1fe3610e6d27da60daef2a61e998882249959887accc781887a648977c34236b75992308991c3c4981be36e9424ea27d32d3069a64899fa1eb7819ce43c88837c461f2b48dde6d82812f26aa63a751dee10ef6993d87877aa506990779a67093665935024f446c6b3a93231c3a933039ec744761e8bb84a8846e1e69d367b11549e4444e154854b86062a46591f03398205370f39cfe05b54b9da68721a0a931ceaff8eba666089268879e502a9043accfa8ec44448f209688cbc8754b84e98a813281778265368dd355263c444c9030d34f60659834a2432a7a9977c8c3493d819671b828b331cef2a48da24136a93bca2448694383be46698289a9de65285333d889b4e10264daef132a988822a6925a6c8ab1d03709f49792f7d827d0f338d843e724cc6e0b0d13338887749321c434d326d818869fc86bec10351389129b4f8409fc99598709bc86b4c4d9963705f69889284ea889326d13e4fc7da369f419fc32e661d4932048726441a866a7d835a661b0f548753841030f70a6c4d90d99b4c4dc0c4dceafb63c75eea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x5000801000000040000000000000000, 0x46c5d6054444000000000000000000) :=
  checkBlock 9 9 16 0x1a7051525783ae4e36892c750569848e7b4d779ad670104387d21cd66d778475d61cd9679548408daef03ac9a6f3caa4087369ac37b2e468f9d6d359a9c1a705598599a71d8a85fcd4b345c4397e990b39dc160226615301415d659832e4701257053a5a71d09e9cdd65992327a45c45016991b3ac8493244b4e0a02b3099ec15a71b749b54e9f008143c5e6aeb196d3538222a727e7e8bc7438a1c1d54e475d24c90ed3053c75d2cb548cb3ac959961333d3a50526acb879017592b32ceb31c9c1d66d4c9031914e1bd328888b3ad0e409d2a959a4c21a8e8c7699e5261a632d267921e2a5f84c89f4dc7413f038ebec27e3a13f4d13e1f69f81c74da24b1d1f58ed37b899136c7081c75f6f732d1557821e81436669310d328ea22cfa874140eb238ebdc13f0d979260a981c75eefb09f7da0a438a973849aa4c708aaa65638a7deed303faa493379ce4f9234390f3fe2a82b2d4ee113e08359a649b35827d166d077994a120cbab313e81a1ad38284cc14e704d96e0a26c494daff5fc0c265062069f5fb4d2622f1d222fb3844756686b4e2a3ec166692a5d67d8a93a8d34c834d32b373cf48a88b2840b336d4e361de6991bacd388887c0dc2870e7599de46e0610369926459b5121a68dacc09f599371b36c0d32099919fe69acd032263f05538d32fc29dd669b9c43d6617eb33bdce99026c9f4ca2e5d9ac1602b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x5000881010000000000000000000000, 0x46c554044444040000000000000000) :=
  checkBlock 9 9 14 0x3843fb0c618267117da474930c9a21e3f30d969b0c61863199c73448a73ac870a78bc0c95891c35964ae3223c538e9659d70d40cca635188f041d4622eb3ec15f09465d661818ccaeb51d3444523759f643c4261ecb22e91bad5e1970f08961996749949184d75a0d470d4da04088a0d968f3f9d61d6830869bca6419fd76041bad0267538164b6c30495fe8f99891c34ff12393c44919dd967f03fc5e1a20e2221a6f31902eb0de1ff333ad2b3f8793191707fcccb2c3479113fd96bb4d832e2a8884b3a8f28f02f99d1241895bdd0e470754790e1fe873c80eacb25a3cbb419fc1a4ca3c8889e50e0b66947a6c45d1232d03438cb4781d711439371911e6903fc5e6a1d6461eecb0feeb436228932865c8c65c44455119599687086bdd0e9b3c98c30d360eb3193d0e478ce125a5c8c73891a6d0ec321a88b2cb61d68f26c49d2388a1acb41a0546ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x5000803010000000000000000000000, 0x46c5d4044444040000000000000000) :=
  checkBlock 10 9 18 0x2226511d819de790794c99608f9a994599bd36264599de9b7b99c4788ba3c8ba1aef4d9321de37a6d52bb0ff3bd660df0354870acd2613f232ef70a2e45dff030524899dc4519435de7f8599640b33b88bbcf2f706f3fd52088ceccf1740cff77aed365b1194484450e67089264cea72ec107111bd171130d338f2079a6b8411ebb3de7691c44b240a6dde0de671254d50d33a649310e1113496c41e228e96477c34ce9b5980c72b32cce6f10e08727aec6741a6437a1a1a8874c83593c06a578aa1c438de11570c346aa72d8f74044ae673d0ff999ef1d10632845e2a692d95c11591b84961346537c34ce1de3d45413cb6154de3ca1d769b54c3c4d92623c1eee187a2e7f887a0e2286a6409686c3d1570a2e03cd365623e764ccf419e46f7256bb8887fd2c8ba4a7b997233ba6dde0d25b18c3dcffa18419a4219e5969302c9a4932d8593c88b9e60211733ccc444a72377a6d6610e5b19c650de63063539761ff2d404d2096a741a64418f210f3bdc2bb379170961662248dff3f222831bc21e7bc44ff169e47f8e177906bb34810f9dc467e5917621e3f88891c6dfe690879debb709bcca9b549fc1525b08c9526f8e9fefb086a1ee145e560f31d7da3d4e14e4adfe791fe7f0f21e51e3fa1ee149b1c40846d030f3188198f3570901070c561a21b1b53c3d035484566653d2c45666cb7781a5c2c749863a070f17c1966729e1e630879273b63b8453843a9e1e2f8c77faa44ccc654865ccd233b83a9dcd62664d39d0263bbd123fc13d0e8105393c69878817faa41774d1199aa2ee1999fe1c24d91bbd363fc65c3443d0e23c27c5ce73183a62e4f1968f3fd368102da04c6c714d8b8f7888478fe4396423c8787a062a0f740d345d9663244418cd71939d1212380a064f4cbbc5382edfe2ccd4ea1de674091708b98d4f0f3bc7f2ecff4d91118ce72ec12e5e7f8b2731ce674caa4ca132ff3842648722831a6c4ae227fa4692914ee45c439ee5dc45192cbbc49859709de8e9fec722e43c0fee191a22694d87f3bc43e56779ee53c450e7f88b91977a1f234744ce5677c44ff4caa4f2a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x5080801010000000000000000000000, 0x46c5d6044444040000000000000000) :=
  checkBlock 9 8 15 0x29e3f118cbac20c3c841a226f1118b98cff3faed323fd091353ac7c14e4cc46bb3d0a7889114490e70c543184498cfe3b8329fe36bb0794794546e2246d3520612040994ef0999893889919330f808319a4792668722453692709662acb51bbc998439d54e41887cce2e0539d67b114641d51243c55de23647a9c0c6af4784ce229953a0c0fe4051e6521e6aa3758809fc3b9d48ba1c832024062e29b3715f0128c37a0e461472d7f80c67f5f83ac9a4f419ff3f07f9bcac95bbe22995d8ef0ef37837cae227f9fc1fc7e222734ca9c088995de671dcea3187f4c906a3084c6d1111b3fc3c7e7091595851ccc9977a3d96a90cb7588cbac2985fcd4c632dc2bb49835c3c444b20cb3343d5243c87aa4e143926bb1118c91923e4ce9b1154a5aeb4c85dc5c40a1c9922ae10770ce814494e4190f3fc33a0d0ea906b91863385961ad4e43bbd46b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x5000801010000000000000000000000, 0x4ec5d6044444040000000000000000) :=
  checkBlock 10 10 17 0x9ab1e065997693264a303cc8d463dc37b2d2619693639fc1f66551828cef25818570fc45646177119283b96c79809fc21cf22da8d669b2360febb2cd3224b032ec096bb298ee037964ae43c6d667f4d87b08f3b98e8711e4389b0b2878c87521d12652640b68932d0e7951bbc3f823699539cc1ee993fa6cc76588d8494b68713343a3c999ac8c4787f4c8ea735d865c445d82ecca571bcfe9b17699599110fe9b23c792648891e1125f5d9151ef113ca1d46a911f4d81e646a31075da4c237154cd25a4a029b59822acb499fd8e2365b29c7d846cb687518e68f32c8a8879b851a1d4e65a6c599766594699047a6e0646d965988d9fc8da026592c43a8d773554cb414f032ed26176932656651865a4ca30cb49b1cfe043cfe3325132cb0a38ba048ba1e1ef192fc799288cc9602b34d8bb0de9b28c519d44960611e4d5d94e0ef0f59881aec9b1cc2ee66b337899c0c4dacd7e51a649983cc6d463584adee792fd660d32519c5f90134a648f28d768754c744d84ce932324d461237dd257610f4d9265912d3ca65961e4434f20b25ba4a1e9b04790e44d24b6a3087a6c43a8e46cb8187f10d8baec21f0d919fe43c0872ccce470d455960df0d12599bfd769b29c21e1a03dcd6370d8b8419ec790c6879193311b8cc54464b2797fa8dde22e7f96c7b32c21b031febb99865a0e593fa4c2066f91926134ef237257f845d7e7fd240e6ffa4c9424a6791a2e7fbbe6641c46e5aff037965fe07bc6cb2ff8c8f32506f8682dc6dfeef3fa6c5d820e066f21cce1bc8339a641de638b883c8d0e14e89059439e5fea35987fa8c4950d3ca4c21d175184488f5196ca09fe7920ca749c0c448ff5184561e86cec8abfd26cb63881a6cb308387aecfb081b2c20e1e81aec39976b34c9471152d9eebb29d1e2ed0320e7ba062066777ccc7d9ee779767f0a71e8ef8ac3d362cc7d88ac3d1ebb26a9b8b9bc22e5b87822e5b9ac6c455078dc8d4611b379fc3be46a331d661066f22a35c8c95c0cf75da1c26c0b3378f2594d91e7f28e360a397b2c2eccb47937258a81bd361f69b5d96d0319611591c951b32d7624a9b599fcc722a2ed154391b454f2a396bfd52e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x5010801000000000000000000000000, 0x46c554054444040000000000000000) :=
  checkBlock 10 9 15 0xc37b8918c669246103237ba06c377a6ccb18631d961fd3310f91a66c3778c70c3a6bbe321ff19119699fec72ccef1194558e2228a96dde4b9a6c37b8919ff032cc970ff25e06933bc17d0f81845d199aa225b77b0d7605f1e51695b0ccb02c9024da4923658cb3c92f0304d69b038c891c0cbb8692788bbd9ea307f32c31a8d660f68b6798e4ac1edeeb30dec7618136c76188b49a8c1a5668786825d2626c7b61bdc32cce23da6a340a9c7f825e22e70dac33fdde3fc176973d89b61bbdee1343d861c0d2e5fa044467a20675419122330312788b2d2eef6781cd87331fc4467abb28c1a73d3384ce330343dee438fb4b83aa0c1d4892499c6351a054e10d3ca9c24b174357e18d46bb1fe28c6d49441b0e22f7061c1d1117e4ba4dee48c8f91f8ec0c47e7ee73bd7653cf4378659b50e12388bbd3d7b94614669146a7146cb4ba25669916643444acc73b4e2a10669a8c97112115919fcd29b7b88b2467fa8c51916b3115445ee73b4d4e0ae5f9d4698893a91b40e2f1d1118a8ea40e2e17e757f9a446d161ff3345546e75d825c7f3588d93381c757614ed322281a6cbb7b86d0a381a9c7f0d381aed0e1962fc8723eef4ad771141dcf3d1460879be466b0e74ba8d4e5f853bdca307d93e2e7fafd76754c82228b3492e790ef3793d88a1c222693ca8c3bd0226c77a1c7922ea388a243bd0f9784d96cd34388bb9c16d0f0f04da1f232dbbd4626628e1b230a388a468ebec05b28cd6ef91840cfe3b039e865c8ca3222ef08728e9697c3e2aa701961a88a64ce1366909a993c82667b110a737c0c9a88999a224462b0f439231de9b1334561e8710f918e743cef889e546bb08dcd6a22673512e519d60e4d412e4f9a9d48931c63a9c3786f53c0e3a0d27f1a677a6c87026a6cda538690d29b21c993f8d33bd473d077408de89888359fd0f27609e814db1c444d6ef8abdd86a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x5000803000000000000000000000000, 0x47c554054444040000000000000000) :=
  checkBlock 10 8 18 0x23e1aef25ccb67a8c999ee45e1a69a9c7f873a5cea14719448979e88d9129b06b449d5eea914e0f774b1d4212e6f3fc439460a34b9254e1068b285760de870cb9aa06977bd65520cb51a32f707bc649b37a9c51828cd69b08d9973328cea977b825ce20eaf78d89751934448e928d2ecb21d4ea940c7421dee10ef74d9261a6ef166f7019cde6998dee81539764d443d9e8b32c0b3237b9768abbc6983fb3d1648c4561e7b916650877bb4dde6912b67867c643dd9f0d3187bb3c14e6587c5d366984ae2b0f246f722a26d0ed377a054602f87721ddea32cd12450cf5187bb3d15256a71eebb778873dd666950809f3b4b9367f2364f5364b846d0f3d50a9c495ee26b499e942bb021f3b3fa5c9b3c83396c77a6c6f25c4daeca74383fa1c8b2ec134fe779769b51826e468d9fd0f28dee26c4da1c8b0863bd3643d2ea30f728d3645aecb211b4390c26cc6bb50c544bd0e3bd4621c1dd464b89b43a25ee1361954663089699468753a0553111193ca2215279518ff10351aa4813a90e1fc26dde12e6992ccb40a8d122a4598cb54c3c1e5524d8a169c0c3f4a987b9c3f5661a6fb46c5f43d5214687a6c9289b87caddf119e8a3051a84a79ec74ff043cd7119e83f5358b8fd7f9433344546ef03bceaa39990e1063cc7421e874190f3cc467aa95d80797e9b6064ba9c22f037e8fe4d82ed13174651113679222a177a8d9e0ef51c0ca0812f1ba6aa4ea028da64d5494f4d2ce32ff4343be320a397836a9c3ca8e46ef435351de1a6bb2caa67a14e9712351976ef232b344c442254e26c369a6a71338c936a38183ca6d195984f02ecab0f27a0c9711126a9c4ce22d310f418ff4b9d5531d7b828c5199ea19a828e6a8ec5dfa699b422e6d538449765951843a9c99a8e6aef117779feb30277253c91951c5e4628c146d38cbbdfe176a310f7b946ff9a834cc7331333c92eff39d038eaa60299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x5000801000000000000000000000000, 0x47c556054444040000000000000000) :=
  checkBlock 9 9 16 0xa1146eb2045084498e2221d02b30a7758cb043c6ceb699963ad46a727a4063a4f50e3fd7e51841cfc46c9e8bafc7928e22bb5493d08fb4ca99e946a717e51a2243d11036cfc9e37b4c21e56a99ea2ebb04bb2d0e51a248ca1e2ee2e1fe8c9533f8ec056613d8dc44445a6b305186d35ace46036a8ca991c3d9701044cf622296a310f518e67b5983f909369526f20427a6b9593910644cf63711405a6a711b888da0539b6233d21e8bc04f20ffa0ccd1b04bcf6371151aedde9909b458cb08bcd5d681a4c32ce69b40824d171d116750eb74a054e0d28b0e7758e71d67b0eb3d9a419596759d5df1103dc0d4e1d67b39dde65936091bbccb759949788a05460893686d819a4224f624cd212e7b08b1d46d51bad2377c454208351bacbf1190a375a6d0204db2ceeaf28cbb9e8126af7da05130d14628d767d8a7102a33d8405466d8e826b1910e3cc754e5d9b4af2a8475d621d02a703d92c8136a8dfb0303cbad4e136891d4445015d89a0f64f1ce7f3aa0c0feff1ece75da460f73fc450d65a5c2266a07986a034d919ce7f87b0f2cb39d23246eb889b41d5d61d67b419967387fc0d2e8151bbd32cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x5001800010000400000000000000000, 0x46c555044440000000000000000000) :=
  checkBlock 10 8 19 0xa97fa3c1ff177792a10f919237fa55327b04351791a64934a84ad327b07d479294caa5ff0704987b81c5cee1069954adc0fe7b4c8748af4aa9e1a53c93a9c21502b78190f132475191322554e8c9365bc8cf7034548a8513e8954cbbd0707f539325d846d3294a9cfb2f84a5f653cfe2a236993ee0ea97f8ab24cbb03f9772396bec4cc0c1fcfa236ff0a399c34be1270d119869662a11d454b341264f6ef132950ff948a7266538ab7d97e1a8e87d1fea78a87da4caf83aa5c2cb029caa7b81803ea4cab95c3e8253a067b6581e54625441a8cfb5dc1ce9053a4d073d92d1273f3be2acb7f8435270703ea4c4ad2f47682539ee1e1df1529dfe818254f6933fe0ecb70b1c11f075d9ee1054dc1cfb4b8339ee9923c974287d05ba6d76429343fb2e0621446cf6f705ba9c42b2c46dd2ff3da0f0308dba54e11b3f8673da9cab08f2f87b53a850a11e6b0a77f8fe7b51c5d023fd0304c93e365b9d21765bcfdfe8304199c9a1fd1932a9c236a74289fc75961970f22e4cccea309acf53255a2f1b7f9f60997fc6cfb7b97c29d4608ca0e7eff5b829e7ee107f94bfcfb659d31502f88b99dfea33e88db845b8b75dc5d070707da065e97548f706717d461ac17d460fa938292e24dc349479422141771747a84a941c1c23c5188349c1e2e8e896c1c977f91d7bba58ec313241d763dd861234d90b077d82161e7bccc5783fa6646fb658286530732e061433718707050c169ab702bd4655c15d628d86e901f647492854609151c5c51a9d6e2141e646a365c0c14eeb5b8246c3a4a8e0e03e99d46146a75790b23658ab0a72f8faeb30c10651c5dd6af3ddd30d4085788b929107172ea3c20e068ba1a995dc1c8682c9f486bec87a1a995d8a709aa0df64c8e70d57b2c053cb61a97106af75886abd96e94a90d053a8c917584cc0d76b710a0ff5da6cde4548ea1a5d3e90d4cb2ddecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x5001800010004000000000000000000, 0x46c555044440400000000000000000) :=
  checkBlock 9 8 16 0xfe0de7f1f50a4cacc11742c6d6703086a147f4cbac21ae959b1c4951e0933f9f5d2166758f60b332c8d364d1f532bb049c3d0a3f827d0a932bc18e833ea1a7f037cae4a1f53286a6e0e13e7f081ba4fe57a9c15e4d968fa9975806729e1f279ea1a852ec53893c94fa869fd66cb04ca6df681854c1d8e1df150ef3da6448d360833ea65530704ba6cc720ea996ba5760753ebbc9b2a424d524dc1c74863becba24715778914d9ed96ff01fcf70759893132117219fcf72bd270725df60435172ec0d270763923091a4cfb0f03bd1e5d3ebfc4843fa4c18e7f4993f2507f4993e48d5e999e87da469327e1b0704ed2707639037d94e4c9250ba91264fa428126852467efb2661a7b13209f4891b0379f637253f98f3d434998381fcbb2381acd96e107f385f6081c5cba7f5d83de1aab0e655abc9681f5373d8782ee473d81c9532057b853e122f70fa994dbec5f9253f83de570510d1f4c67f42932b3090a572945cff47890cb5324850d4daee0e26c1fd178390f2567f3de1ab32461372b1370d839237faec0a4a447f8bcb60a0674297657cd411f17419fc3da6e1aeb7490f082a42559a9de852ec99082c3cfb92932af083c950f3395e43c9aa067f206e17d87321e7f0feaf4c97424af73ae0a7d895c9c4864a4ca6e0f2d031a6e568190f1fcb3709de48c20f292e9fd05122e1091c95293f92970c0c9b3bd067d099778fb3f8995d84da9c96bed5e2160a0ab7d8ce538d2852645383ac8df6af70c3596cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x5001800010000040000000000000000, 0x46c555044444400000000000000000) :=
  checkBlock 10 10 19 0x2ad1e812cc4c9468c9341673531881acc8ca056ea102dd424cace1e4fc878bf81cd4a127e818b850acc4f875add43173be2acf1960932661ecb7791926aa163b840b74cc3ca3598196b73bccf258189f04b9de064fa0c3ad3e90a842664a61921839de0a133c9606b32e8549238182a587238dcd5070cb7796f157f833cc331cd451adc518a36597e8124e2659628d9e618a32656eb30599566ac782cf41d7034f8770e182a2a9f6588abbc385f6415d64550565a7d9e618c31053f9c3076391524e77883accef8ab3d190ef928cb30e2ae108bc9d263864b0502ccef91b3cc730e2a0a181a7c29ccb2aacc59b1c246cf4f861c6ccb52566639fe0b3d2288318eff037b2ca383837c1e2ae154a427d04cb2dde6185ba644956e494538baa18d87ba6596c359891b2c0f726ace4a07bacd325193f5707ba64a326c9596cf46c285661464b9dc26acca1928519dd96c3818c30b74cb2c26596ef1969f12ec77f85fbacc30eb59a06b70b3619c27796f1b1de6386509aa730c3dd263853e7d28861accff3bc2dc67bbcee30c67c0c8dc1566991fe9f14b2c28d9e63986166c38d8b30eb67c5ca7206c35ba864209f59c6ceb03dc9e06c7024ccaa7939d2cb0eb5fadc2ad7e10391a9d96ff092c3d421969323c5187bc0d2e5998e3223c51c6c59b2c45dfee93f91522a12532a4d670f1422856665c0d6ec340849c3c07f9fcf5321469953bfc1966553a4224c1333f9ea9cbe28c0e65f539464d50655a65fe24e06c30cb2adfe28d87150650cecb4961e7b8b70ce10f232de3626b4f7bc3ce94cacceb54c7431e2e3ac81b1d1b13ecb3f890a64132b327d4ecb5b849bec49b1cb703baacc709391bbd030c7498a331d3f079988ac3c3db1c9f53855c8c4fe46a91ec8da7df6cb7081673b5bc3d070998799c0f67f2ce6a264a35b853a8d531b053acd6e23c2dd26b32a5960a79e8999cd66998d8a71462a4b353c6c3d966cb818973a451c644ee9a749fc2accb4caa5ef1d0a33d92e2cc53ba43dd66cb3f883a64196678784d636654cacd6f052061f7074b94607b9a9942fa8c8f2ae361035b887a4d965183ea8c838dc8c20d3251c1d5224d8ee161820d47072dc4ce4e14f0343e3acb0eb5b841badd21669914e9f65cfc558eb4b8ab10359add073a5326719609f3eb2dde83829d9665709e428c51b0d96748c382bdd9f0d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x5001800010000000000000000000000, 0x46c555044444440000000000000000) :=
  checkBlock 9 9 17 0x27d6649a440a72aba606c7132246af4f94613e7904fc1e4ac749b2c48d76639661668703a506eb2ce8e20e469f04b64f0743e4a4ca4d967f09f7589959849532b35d874a040a325afc0c24f2324c91bacfe9f65a6c83851bed8e132a9041a655307232051c1e5a2472d4c97d52e95d863d0c1ee069b09f28e461d62a20651c8d32ef08da8ca74c93e0835d9469983a2aa965bfc868265529b8387ba65661069311751acd8e2470f3ec3fd523fc8710e832854624286aa4242833be06b34cc6d7601766f879dd36549472311b3f825c34f20f2c71fcde9f07907fc557651bbc5dacc22b0f41e767fb1d265d02929b77c8e1e7d8379fc1bd3e51acc1266fa4b1d2104dc8cdea983c94518a3779760a390bfd52244f64f840d3e5583848ddea32ec3bc6f1e6470359a6596e10e95d883aed364c89192397996fb41d461d2bb32ca31c3078190345cff4082ec3d661f71521e0419e60ee11fd1e22b1974a4ca10e14991e83a8d8e17c7f80de6770b2ce9839669b0ff5183fd773f45d0628c2ee2e832fc32d3641bfe0e0f727cfc48e3b0f20e4761e83096bf59a6552c309b4897627c3be07254353213eeb12b7b877c8c4a6324adde82a044084fc6646f781c9546136bb30c91936810359fd0615e837da7c175464f8bb142a3929320ba0d72370a8c992ed06b38382bd329b136810fe24aa340c0c3ec49e7f033f95e20682c8c4c8a3708ba82c34f29f087a072348824f0741a7cfe4c87f12941a1aa30794f91d4c9230370acc13f033fc4caec3fcb2a38e80f3234769aa30a391a661aef6588cbac48c4ce1ecb4d88ba0aa340c34103170a32bd070d75a7dd2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x5010800010000400000000000000000, 0x46d555044440000000000000000000) :=
  checkBlock 10 9 20 0x8cb6c778736da0699087c3532156957d82463286bedb681abc434f21ff2507bc14ef928f323598ff2322661a8a831ccd153c9257bbbdb681a8c17e1a05f8dcfd6621afb40db619e44974978929ae464996481848cce9b2acb2f71e43de068b84be32598a877ccc3fc6e1adb51849c1c59821e7ba0ca7338e63f97c970be77ace4640db69921e22a591e4be3ed0f3dc20c554e4b80fe77c8c6b4d44a8d52c30949ee8a96461b3e5604996632ff6d95212b339196d96479022e61a4bfc3ebdcb23cacc10f177faa5460a36d964048cae8b197facc51aa5320ff0308392bbc92841c0cfe8aa1adb10f8b8ef44aa424a8e98e1e123196d896a4566122b3868245068754a640e733a24972e9fe10d4492f034548bbbcff6d861d35520ef2e87d6d9fc0b25721e461ad52ff59a8e36bb005595965267b5d88ac3d860db53833975124bb0c14ec33d9b61b68f4b82332d95bfd672551809549bfe4a8b9ec07986ced27032ac14655cae5e1130d454ba25cde54845656949ec4ae770f10f338f241a3d26c383b1c679123c91b1e41871986c5419c923ca249592991a66504f2cf2c8454f28dbbcff1152ca2448e1a2830d3cb3db611d0d72367c0c48e06ff07f4387d7fc6c8183f9f61a6d9fe7959820b2b839f74107b7d87b4c891a64fb67c0c40d121253f9641ccaa9967a541fe4a1123da6556ef10d1131d46e0677b6d5e03cb3cdf0f3ec0fb57a46470303dc3d267f90f20ae73fd1211d51c0cff67bbc0414aa7f2cc95fe77848e06cf3bc4384665a8d9664aff518466068296439e5b0d4cacd7621e232b3255fe0ff599072983c9436d5e5981e4f70f12559912ff094954799dc1d266f0499544a5225d0938383fc1e523cc94b2165127d22a22606224957fa9d8e0fefb0af0afb0a9e3b033fd0f21e14f0f40cfec3146126ef87a3a7d87d9867f1862bdf673cf414f0f619562acf3338697c1cf0f126ff5387783f9954f0f46d8610f559f43be463bc2c9f5ff25095a1b2339e1e7f9b6a71de29c24e7e671e61e8db0cbf1505f6186b7f843e1b2331d56578de4fc3cbec6f146c349c1c25715919b60a76dc748eb0c40d87074549289049cccc377846cfe639be0e0933329c9914e2526f3fb0e0611563a3613b63977151223f9471b3ec9427b2d8da64a77facd52cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x5010800010004000000000000000000, 0x46d555044440400000000000000000) :=
  checkBlock 8 7 15 0x1151561221fc9121506fb1f681b6d6e43483a1aab40c9b4cabc1b6fb2ccd2156995787d9f459adc06f86c1d566da1415eab7d87fbdd666da6552bf0fb8d92927a8f06f55c1c1fcde1fdfeb343cfa8e824b2328843c9a6f10f40ea2a744c743b91b0ab2de6b077d8fa8a91553c350a1f48dc3411b379f4e6b34c90312181bec48cdea903f9760e44a6442816f0fa1a659e8a84150b0f0a197606fb29c42a65131d042a64a983842a659f0d57b2c0fb2545c8bc0c858381df3d1fe87c5483cccce36d5e6f1292c9f421f493e82ac1c83837bfd667d54c94455523d82bcdf0f44a1596c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x5010800010000040000000000000000, 0x46d555044444400000000000000000) :=
  checkBlock 9 8 16 0x1b686a0df6819569904764afb46db6bf046d06991158d9f619d06898687b8f781a2a5d2370d6db0c7b8f25596e0ab449322252f0d3dc5b88aaadee3cbbcee1153bcb70d40c48c90c563281bddb61063c9dc4f8f3071de40db620f1b4fa2477a424661b15658790c37ba1a891338b8997fa063fd034352e0893cc34f777b6c3bd960793ec35036da7d9ea30db3ee1a132ab0837da7c53851c35034c96e40c1ce5e51c3512db67809f37a651253c0d0d055a469986c1c90a1b151230969accb032253212144893c3533036d9033ed3ecf65abc092a44ce20d3e15f0d7dc1d566d83f828cfa53c3e66475ee5f01a4b63c9f5471508da0cbf868ab51927071f60ff035ba3645436cbe539e477aad46896184fd2d7d9867f053c3523031f60917dc6c4f837cad4e90c747d81a2446c2de367f2be1b07030cfb25878ab0a787a4c28d864fd265f86849cfc51bbc1bd4e4fc0d1227cab1bc43d561471b4f89f49c360f3313f618484df3306549b0e1a0deab1fe87a3cc310799a7c1fe69209b6a310f1be5630dde7f9b690a24fb1565aa42a62a3dc3de6a8925c8a9fedb1158c953255190d054c9454c569a25c4999e1ac3838868f2ab27c1338ea42db3fe0623aab87a0e891ec21b0f3fe3223b2144853c343fcbe0df33449467d54c5596c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x5010800010000000000000000000000, 0x46d555044444440000000000000000) :=
  checkBlock 10 10 18 0x7dc1c3dd562ac2adfef7599b69911b3f925879ee242558383dd7f0740d66c311b246ef2cc3f855a6c09b21c36769f99987070894f9666d88961c0c26e1a11e5f256898ac3e9a43c3f9222468f87c5406f27e36ab4883fe2b1b43d37072ce4a27a8309f2ac1c46d0339acd32cb041b6d560be448d5527782da4c94c5461b3c9088aa4dfedb12220e1e7d89127aff094c8dee7f97e2aa99281227b2a9644cd9edb08f87aa49086d9e41ee46914cdfeb307f44922083489ec896d8e71062464aff0f792a1b0f5481e4a992bfc0bf1bd3641bfc9e10f534653d3c8e7210ae013cd7217f95d7e3ca45671b4c824cf248c34455ce928ff678454ba92c3cff4988933d32ef082c95fe778414ff40e427921a914cacc4951e21e5f4c80574797e4659c940911fe471b9ea65fe0d443d0659a648926dcea965aec414db5d90f61822e93819567b06f079929068f4994254b0e0e21a224b381a2a1bc3c88a9bd229f22486a4e0e11548aac3ca4e1f4d07983a1a4561e0ff070488f33b99c3cff4997443d0709383ca4b23c9150b37f837a7cab83a448f54c9596c7087aa646252ef117919b6a98a8f73bd1703ca64912f90543bfd66156485fea936c39c92bfdde245b60db419a4e71fe77aad53150ef559427b0f25088f25279284ba4ca241ff233c9de0997f97c7f0be871ed06b38d87912382a1a3dcba4c82cc8c9392bbc16489a68c203fa6c898abdd033cb6c90887aad320f22430d43c8cdb8a892a1c998384561e8736d12a96188f10d9aa2420e2a7fb6c2447faa5298a88720d672509da7d17818499e58655c1d8e0c65f12382a1a4cb0c4ad7661c95030d69f03d9652207b97523234194228419c9f358f68383acc4cc2ae4e99bbe1a0ef41bfe4adb6781b7232ce93250c74391e6924411e5d48a2429d1e18eff30cdb8a96644aa416683ccc2e90f41e4acf1223aca4b231c1b71b4f98e61348db4c83fc8cb308f34932e707f59a2adb13b7f8ff26b1b83a7d528309f24c89a6831c9f9988d9de5d949640db8d97cba8902197e369948848c34ff0634891f1513e4cc1c8aa2552ab10e13277165de245b6948995484fa0d291fe34aa441a521a5525f8a84cc840beff9eaa47d9524cc360e05f3be468720e81a7cdb125909524cbfd6645436d4f0d091accdb5061a994a59e4a44f52d456425d449e596a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x5000808010000400000000000000000, 0x47d555044440000000000000000000) :=
  checkBlock 9 9 16 0x8bc1c2cd2655b2c02bd0f2691e55499974d3d81ee2e849966f43d67030206af1f506932ae8240d4e8490d12657906539ee2eeb053a4d2e25447666475ee9f9841078bcce5a6f22e25a9510526a14a70de45d4e4a9ecaa7bc0d6655812651c74fa89081c651d25681bdd2d92acca765bfc28c9323c126679da0cab8b825d1f4909323e76838884bcfc4164b2d24a88a2e11259a4ca728cd60d6b312e0d63bacc97429544b62e6755ccdfe2770d0a92ac83a8451952899dc441dd66ff7b88f07b53a25072cc86a2f050b38bbfe06c321a083a6d0e12054cdca7a6ccc30ccf0d02566655a09439aa1a15343a6c25121528f254a727e95a6667286af053b0d1e5184994ec34ccce1ed5f0d24e29c8f12a44a4e6611f2d95c262a08329e132746420d2653c5c2a9098ca3e1522bc8f29e3299d362e891199687f24a8f84a5e061121ed873f0752acaa977f8254c3331334792647d0657c5c23f1749a9c23c29e3e673592e57c345792b888399573311fada0c5784194e4a924ce4acf64ad1e938bc242bd2d8f9338ca121354a9069329c29e3e2255e7b096cde328f8bc0dd6db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x5000800010000400000000000000000, 0x47d55d044440000000000000000000) :=
  checkBlock 10 10 16 0x244a18b99c853dd468125419d5653895c148ac254626c18467a5a2aa320d5e14f0914e48c53a1612a3044a8c9b29c838babe1a0a796c344d86741abd2aeb1fe1225390a6b9190f085408b74b51521e8aa14d72384848e4a9b1edeeb324e127a4c561212795a8d4357814f2396a5c51abc09fc65069125c8f89728d02a79188c89b29c839aa5a9128e2f097584cd2ea37fb6c2ce2202470f49cfa6767c340811ea263667b6c2c87fa4532538db09a9486b53932ff43e361cc8da1c7f29c4adfe3fd02cf7bacd46075c35024ac1475a1e1472b86b3c1fcf6db578992cd250751fd4e27f0f14992c6cbe23ca30a33aa9d1229c4282de7e65398aa9959bfc19e221571b09395c3e6659887acca34c82ccb70f236a353b9c518992ae3659829cb39fc6dfe07f53a3cb703fd354e8981b6d52cb03bc6dce10af79983f88dcb426954857f9de06135999030908f0eb352648184c6d0d2be4442c9fd32ff1334d8464ab331fd1e26c3087b2a90b35204ff53c0db6206a7053cfcf7919154b41bcb24095461216365b12d248ff2a8734c8438493bcd48ec3416d568142ccc3fc10b057f97c1ff2d29a9e366d9fd6629c1671b2ae2212359aadfef740c0ee4b8bc3fccea78d8970cb8cbfcb345e065b05f3fd564487f96d6602fcfcb6e720e7faac8ba9cce112ff8182764399d128385f59c442cd56ff7b88dcb4959b65f0ff6da9c770736da652f3323611b19cbe44cce1227f33236892cc977f831a246b2cc224b6ff008251919133f2db6c19d4e3fd1259b2e061265f29c53a5ccb044a1cbe26a3e9d46f22463539971b7384b2662cdfe88a2acb7b9fd52067d262ee73dc45d9e539843190319ecb2acce19f0d7b8f418d2e33c45d9e8f40ca1848a77ba1410b17196e73f89b98c21a973ab9c428758a86714f1544c5d1e215fedb03dcbea70db5390339d96893f846c8bcccf72fc8d0708ccd52d91a0e897faa546c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x5000800010004000000000000000000, 0x47d555044440400000000000000000) :=
  checkBlock 9 11 19 0x1575b9a96f498ba532d0f74d801ce6a613398c9b86ccdd6018e6b2d91c348ebfdb69722e25a6326d065b839c5db6af111678eb10a43d6f0508ebde5620dd6cf36d5e21aeb24614e4cacc898e8faff099c0e5a3eb6c84853c561a43d663e912e754b2c47dce12f0d0439066796c1d9e2cc2ec0c2cdfe67c1c9a84b96667cb5fe8da1f1d019dd73b9a825e473567c34fe1265d23e4361e839fecf4d9051357f81fd9e5d599b71d9285ba6a55c8c2a6469ab9c47c030a4693479191275adc93819cf0513575848c6c1d56e9a9532373c361216e4d07f7fa0a87c7416e83269363f8a1136b38e81fc9b41cd61a61107028996471d7f9ce88842511a2b9e1aa94c812375a1ce7829b73f0ab3d9320912ec1dce7585597c676dc7c236e7839b6af02bdd71f888671861a10d33ccc9183b3c21ae79a824cc2ff246db4793223c91bfd0d0ce4ca1ae710d91b6cbe264418833393247b6c87758a11235098c731079a8ff6d95e83679fc435ce20d9e3fceb339329b1fe46c4cdfe872f883a1d1e659d620e75c442230736cbe75aad32a93eaec2ce2e14eeb2cccb49823eeb81cb51d6d8b30a793a2eeb23e2ee1a8bc0c838ee06195acc37b2e3a3ebfc29d121439fc25118a847c34a7424419264351e3dc5dd61439fc747d7f886a5c5d896c5e52eb81b6cfe47d17059b2cdf1d1f47f87f9bd178ea0611eeb3eb6d52c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x5000800010000040000000000000000, 0x47d555044444400000000000000000) :=
  checkBlock 10 11 17 0x75c146d85f75abc51909236af7591b73857c0db6cb11b0ab99c360e6d88db6e06267117b846d3383a3d46c30c34b9b60bf3315665b9c59957071235998665bdd460a347c342be3e28e1a4b8579471784b6c2fc832f9969f75b3c09f9fc5dd665855c5c51bdc8bc0d8615f0d096bae1b1708ba4dd64bc0db6c71667588aabc1de06976d825dd6db2cd9e1b6af6581ed67171667599693047e5b3581b6d8e3ac4ce12265d6db0976dabc2469f0b39ab9d46578af6db2c8189f21b2d7582be2f0d04bcb4af9ac0db6c709f4b94610575a7d9643c48e0a9f5984352e51bacaf6db3cc7271037f92d059ccdd681a5c3ae3e8aabdb643445546db474ff6591d11d92b2d030ff9f8a717ca1093998ab24e2e2854f1f75a2adb638999663de3a236f740e1a970db81859c5cab7f8ab7bb1d87190b33ae0a023b4349c5e2a75a06af08f81a36976d823e1a8108335acc127418fc81518af28c5193b8ba128375883041c5e5aa37fb6d9e0ee46d665d04451d9fbfd1b40cbadb0db819ee0bf88bdcdb26a4c8419de7ee78dc342465f6d9020db819ef0d4ba8d86067b6c9f3e9153acb333e1a408b31fe9199e435ce9f08a9d4998d99edb41a8c1d70d678896dabd961670311709f9fc9e8eeb04bace56ff0a724e1a0a78fc74267359695f0d75841a9c977f89321a972bc45dd68f81b6c479661071740d4e7f859cac47c0d2ec3639fc0ce837383dd32ff599d6117889f4020e771b3ec442fc267a8ebac42475a649a8eacdb6051c5e5a53a3ab3053cfdfe81829e3b1175a2adb638b313559a472d24a7d1124fd8e1325393f3f24a166a31fd331b9e88dacdef1d11b96895c54fa24709132a78682ae37093fe6ae712d9184f6463ecd6068e853c741464d8dacdfe8ab6d9605b39c5c45e5a86a3a7517e17c559ce7fa23070f7969118684949a86bde3ab3998833fa647f896a258e7b831c9aff455178e865bdd0339e1a9302267a757f87d0fb1541c23acb3f9fe893288955a8d86a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x5000800010000000000000000000000, 0x47d555044444440000000000000000) :=
  checkBlock 10 11 19 0x4d8ab23e9b1fdb64fafc41919558419748f4d863212cb4f87f26c23d4e550635594e670a714f179a837cd537096db3c1ee8f3191909b9ac24848ab318834dc35d63dc2455622e7f41bad3e26c122ab318fe2464e6708f318fe4d88193c342d9424182ae9b331069b48c2441847a0cab339370fe4da0cab869222231f14241831cd5231784bac0a120cfe31968ceff6d86793eeb39cf719e6d89f19e6da44cb2709aa1b1140cff24d3e13e89184cf6d849dcf0d1fedb40d067f0eb14184b3d02106ff40db69b65881c8d072367b823e6e5399cf78c865a3ccf4da042f82fc54893f9fedb61a8c08ba0d371b40d020632d8929fc3fa448f26e2b1740c1fd228191e4dbadb61463fa7cab0489ee6adb658f721e05d4898c879429b8b88ba8c23e97a6d19308fe834fbac246861fc9b518630c64d8a14dcab8ba8dd6db67abc51926246e730ccf3f873c6d234d8cf39d968c861a3c579ec8981851c8c2649328caf8fa12eb11f2bcf620c57a4ca37591303050c0cf617e9947861498ff1326723d4622a930cf5fa664a0c251a84990ce425226798d0719103489261332315f8fbad1b292ff2f867a64939288d84c97e46e73fc48e8e424998fbac4267e27f117fb3d067f6daec22f03023ce69328e07273d81ed2249c5c81a2e7f14e0cb8198d3e22e552452727758127075d9967f7f8819ec11ea38bc1c8b9ff191127f6188c9228908f3fc54489265185f21aa728d1224c49c9ca728e2b09057a4caa4886f0a33a942a732d130311709f3dc667eff13e4989315f1749cc62ec8f3f81fd2250886cd4c3178492d13e3a94f1f4251907f539338cca44891f1fd265791e50c5e06eb6db1c48855c6d1e15425b3541956519353221c83257118388f28d120998df3511b57c45225304266b1b83912a312d418fe2ac86a5a8da0e0e9973844c0c75c443fcbea319c75a3c3f91148d1975a65b611755c6c15733888834d93edb23c21a9173899888cfd32e75da070703a9567348855c6d1e4451f40d32eb5f851aec478a30df033fc51a9d1226a8bc25d6db63827cea55841aeca34cbfc20d322651e5393ee7051a7c7511f0f02ac8e9b2773c544d63a156738889ecd4147119ebfdb610fa6c240ab234ae9a9ac452d73a24eb6582ad46991ce0cb3fb9cf728d37150ff5198f0707f97d4609a5b18c7fa8d4e2360de55cd5ef1123a88bfd0365a2586a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x5011800001000000000000000000000, 0x46c555054440000000000000000000) :=
  checkBlock 10 8 21 0x7faecb331c1febf699f62071d5da3c1fe467f87fb4d0363a8c3587f99465a3a1fd1d3589690f8ec6d0e51c8c08343c7606b35d8d31255d94659c5c0839ec1e42ff5fa640d6ff838990bea37d88aa8d25265a60ff51b4cfd020cd651c950228e06455fecb63a7c4082cd371b4cc459f6814387d9bd7e13e41c1c47636b32ec48486a5d1d9f9035992c4192523af724a9734e7e08343c6d0f5dc8c814c89708749499978ff23031da64d838974f892c1d7e53a05464bc92933071330f08b879f64a51d486066b027c1e5e1030740d2ea365b0c4c8a7869468e853c748e88b1cc7fb4e5e6b65824cd6cb21ca33dc7fa0683b4d8e21a22dfa3ea7c8386945932b7087c949936aac4f91b11b5591b4fbf6621fa8b116871429f3fe0efb05bc960e8a84fbee1a8eb4d7e1ee2072325e91c960e031c6dee4b0f79188711b9aafc8d932f736c961e32c4fe5e3ec1e2b4d13105f43aa62ac92a6c83284f7369131b0a120cbf36adccb133359168d84c66b1b7b92e1e06f7b87bcc4bf1b29c51b2e071d05f9953212645cec51c0d175b891bec2d8de0559b61e7d9347d4da1c225f6a30b70814d93e6d9fa2abf8d92f0459ae5f0f40c7da8d960de7d04d9ae5e26d0e16d4637934226420ea5b5190e5f045cbe4248d46cb20c9d9f64f94627c8b28cbe46c879173b41afe0f0d13f8787745881a6c1f6668b3ec37855cd5361025f50c6d0e4550720e8b07597a84ab51837c1c4be624960f1b21e28f3526b3141e36fb5fbf586850449bd0e08fc0cceff0da44844c0d1e877e829e9a7ebfd964c8ff12d7fc6c46d177fbf54616429e5e83a648513f8a88b29e1e7d837c7437c8e06cb10629d0a20ca74ca1c8e881cc532f712e12b9797c97919021ef2f206975385397d420ce4d29c5f0cb24a049344a8d86578479ac1270308329ccec335bf441e0620e7fb4cfd2ecfa206fd538f741c9361a8c42899a7cfa40cff538839f4ff51b2d8e8d1fa4c81fe0e932ad66136fb34c1b50734a14838fd1ff071317fa6c7fa8df604598dff076991759a64132fd4344be1a7fbee6259aad7e126a310786a1429d1781bf4538496766f3fd2621f2555b2d8e95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x5001802001000400000000000000000, 0x47c555054440000000000000000000) :=
  checkBlock 9 9 16 0x31d4efd14e992dc2850a246a714e7d4c881a0e4d14ea12256e8720213f23126a11033fa9cbe44a8c22e5a0fe4f8ee458d65f04fcce5f358fd8da9e6ae923610741ba4a78b88ba9c8398a0210374c5c28cfe53820ca726d35ef1b46406787b2cb735846cfe4d156a15189984ca16364d465d32302654e6599e1e46dee5085ba9c83041a14994fc6d23749b487a5c3587bc65465b85574a266a0d38acbc29b1965bdc1f6c73e87e99423723a587dc1d8e7d1643ece63aa84992f853becab4ba8e52ff14e106539b56e4fc33a148b11699659fa050c6d4e85035c8c9a99112b743845a6485050a154e80898a9dfa0daa72256e8711b2f912a3819d214e29d3242cbc0ea4ccfe46b70852260697b2c26646246651f54e093919d4a7508fd4b86744a8c25665cfcce4cc8ccac41aaccb968266839897d1629c041934be999ac8c89045945062ad122654f318dba5fe31d0d14e991359190301454e5f26943314293513598a9c7d4c9131b13242841964da5181be66a74b912cb042a2e660834cc8c264d6659b4972266a0833a9566b638652328946c9786ba5ef1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x5001802001000000000000000000000, 0x47c555054440400000000000000000) :=
  checkBlock 9 8 17 0x20efd0a191a8c09b2d9074bd24cb5189717e908bf2429722d47073888b206bf25ccb22e17e8b8392ea37ebfc13ea32fe0e22c41ce28708d98e4f83a8dfa0a4c1c26cea9751851c1d974d0ce1c4a725d4665bf5fe810bb439d21fca35f8ca20e832fc971064bca501485fe991fa32c3a646872f81febf24bf4f71eecb1c481840dee9b7fa46a34b91210e67053a24d31369797a361b43f4de6399dfee90e227c59a2cd60eb1b74844a6c948ea9722cb37bb2c7e8535fee9448339a6ff0654dbdd2ea3408d30e991bdd170d3929fb0305dcfd0651832ccaa721cbf36832dee831eebf405674b03bcfcca2057e1eebf59a6d331d13e2fca18ba424f50d918bf2370d3a41fdd2fd598ab16ebf028d4f2f08b5f9471b3a61a19443acce97ecd432d5641820e464d013cbf8da6d560e6fd329b66aff4c8a30f74d84dbfdd26589a0775f90e4d8a944418699c53e0717fafd462fc5ba1c2067f9ee3d919c4fd165425f0ff3b84397f1b3a44b0f78d99631dd2ff4d92601dd6e5b4f936bf509b432c3dd3e26ba4a2359468913e0f732a4d4e5f8359c53627d42053a867a495ef0f0f774a9a09a9b0bea13a89f28ca155bfc13687486366594703918b7050c5d21acbfe2a05f50a1c3bafccb0cb209430f3a43a4a129e3624d96f759a0443881bdcca14e4f262a309f9ae4604d28bfdd2830b786afcbe01d4ceff43d36ab29c1370f869eebf1f41fa673a43fcee09f5998bdc4c5eebf4d90304c61f2397a4af746cd353994da0bf1b32c22cb75fc0d170494cb3d2acd643865434812dd7e026a4f9ec8c9b1b32def0f59a663a85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x5001800001000000000000000000000, 0x47c557054440000000000000000000) :=
  checkBlock 7 9 14 0x1b42553247a3494847e2b172651afd3a4474ea0da954c828e671d8aafccb22e21f357db1c46d460cb34e2b1d45811d41934d6cb10334e62bf4c94e05943a0c8911783a2c81845e0e6b419460d68f699d203bd765522ce94183b91f3f699ad96990264a31b41848cd64d43824cd72340d9651a9d1ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x5011800000000000000000000000000, 0x46c555055440000000000000000000) :=
  checkBlock 8 7 15 0x19ea31329f08151b1c1167b8390323a990ba7b0a73da054628d8e6982050efd26586b309bc1606778cf3bcc30ef5987fbbd9e638c761915467eaec24c9f12ec3838bb2cc41d16c325a8c849a2c51a064afb8b87fa0ed363afc7f8f71eec70fd9a828e3b3563863c3d0307b819f68bbf502a7619030a781b4c14f0f28e2e0ee871b4fd28e06c35b83fe36fb1257dbf51d07ebed161514099f1d24a22e6a5bbf587170ff4fb1d7e851fe31c1ee33a05467ea9d865788b91741c0c3fddea33f5768d10540d4608b92a64205467b929819ee0e2ac24e0ed340d8e1faa302ebf60eb3011725ae9b4a307b45849ca4a383bf62efb31c1ff1b4f90763b4d7e95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x5001800000000000000000000000000, 0x47c555055440000000000000000000) :=
  checkBlock 10 9 19 0x26a146718b88da55f67507ea6429c94bf4da8d4aaec69846a2cfb519d2c709b598857581fe7b22e8d91a557663c148184dc0c81b4d32538a323ab327c90bac2653659840acceb13659a663b038280dea75dc0cef008f4cd3448a0ca79a9b60b1746adc26e42051bed4ec72fc8b103388a311b74bf54eff40851851a6d8ebb27c3fd466389722ea340d7e59a063a1769b828fd17645c46dfe5fca45192f1d7e829cbf3692f1d69c0c0975fc75a69f2cd3224a5d146fd0ab9e91b45dfaff0979b4b3224ba040c94bb1b5b816ebf3690359cd5fa3e8116bf36bf43a84fadd124b845cc669afc4dadca736851a9c53c5d0f20dfb357fa643692e4d85f9475b1c56e0f7418d35bbfd03038c6dfe24a6d8192ebf4f8896388b83de4b1b5996f0f1fa21d6f031460f68dc5d7e4395c8d88f26cab369378a89b4b9d416e6d2cc167035ba1cd38d8f60fd59954d355a9d0204dafd167e96e1061373392cd42fe66fd2dc21d6ea759c3c3d8bf458fd2dc26dee459b48934c974fbfc3182fc871b5b826d0eb328cf704f9371b3691640afe4a34c1ff235b9a71b1ed4f034cc74156ffad844c6dee22427deeb3030a2e067bafcda0db1d07fafcda59a653638883a7c53c3ca313f27f251129f24ab32e925125adcfca71363d94e67027eb65f9ea4a494ea5384fc9537136bf0e6a74cc6cdb035bc150a12608f44c6d4ea31075da2c1a6b704397deea742a7c4381bcdb1b16c875381ed4eff51916026d6e4794e6d9bc157703036bf4be28d12112a35d855ba43fcbe40a8d4ec746b0c4057e5996e05599e46b73a4da13e77acc5195659adcc30f75997e618b708b8bafe9a6d4c851c0c7b89ec964eb32069eb0c24b033dadc819035b83a6570f3dd035983a66a6326d866d8292509fc5e06b730c818eb147035b903619d422e06206775b8ff618f705599e470f05bcfc79258f70359a663a20428caf938bb7783da2cab3ac45acc40cfe47894c0cf6bb36a642ed168b88bcb64e38845acceb2acbb24a749d4db054a840d7e59a2caf1d62067b5990361a8c74c74102b32ee560499032581afcc309b40acd462fcbb74c142ec26e0eb3918ef101a19df258b9172063fa4e598b34dc1e521869f3bc246ef51acc40d7e599033a5766d8ea64fa3dd030e98ba2c29d02a3099bfdde8183ec50df691a5b1794a541238f8fb9ea56530383aec14657a062e4144cbbdd65d828d02a7027f353dd0e0b1781add1acf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x5000800000004000000000000000000, 0x46d555054440000000000000000000) :=
  checkBlock 8 8 15 0x1fe41d327da4c8aa06a70d37d833a2d6622c0ef7f9b67f46873a2d26b308d887d0e3b1121449966fd43516b78a86dbed031fe81acc2be0628dfe9924c44448e2b0d2881f6879963b11206fd4483fc0ce759add4ecb02cd6e2ddb7153fafc51823d0e51c55b622edb2cc3fdb6853dc69883b4c8bb6d268f0ff4690702a9651b1522b3349b2cde10659a3408d51c55072ce4af73e8598b340d96ff07fbf49751b6c23ca33f5b628c468339d5b6fd44966059c4656ff65a4d4ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x5000800000000400000000000000000, 0x46d555054444000000000000000000) :=
  checkBlock 10 9 18 0x8953c8cab10353b6c88a0e0ff9fc1c0de979186f7fbbc24c1fc9391bbc1169399b9ca6790fea300593ec6dfe7f92b6e2a04bb9cf251c8c81bfcdb53acc3c907659074acd3518930db3fa0c49a140d24b1258bb6cbe17d4221f2b45cdb0d38897c1e622ef44a8c77a1e1167f0ff0f41c83a1e9310f49845b9cff2b21eef3c888a2491c3444512ef519b6cb8a80ff1b8ab6c6da8420eb31b666879113f86da0cea990b21b6ef4485f07f16646ef2862a429a6a37b879206db1036da5c91807933cae1e699b67b97e2a85036cce7f40e6621f317b818ceafb4b89759a6445db64992f43cf791852db7173de2a12f6dbdcd31e50a22adb40d2e02599c5b2f44a8c224f228df61e4a34ac25f3f3c92b51c561e6d84361f2313243d460cf336dc7606cb53b0c07f47946db8a8db1266da14b30936982262f156da3c3be2a41cf26db2cde0db419660ff699b6a33f43f5fe6db2d13151b620e8ab4cdb51966f73e836e2a930db0ab83bdd0685049a846b7b877a04db0d38a86d97dee77c4512a361881b0c257178ab6c1b7118aa1481895a4d036da3c22eff819a62225f25d8623c455fa30e2289206976da8c051ccdb71d8182ce5711455fecb53b1c454897f98607fc5e2a44a0c7d4381f5fe8907fd152530e2f156d9290ff438107512cc449bbf5b715092fb29c3ddb64984110f91a2af721c1662adb378929fb4b0de49511779fa41b6e2e27e8bc94837d9b477848df73d36cef1a6a7889173ec37a9dfa89478690444b2877f8af7784c4ab1b1171123609f1b22d0e0838dbfdb6fd26acc754c83f94c7fbec2c9231b61dedb29c562e48df68f06da0e2e48df67786761a8436d86779fe22a4d3bcff24818cfa7f07f61a3636d1b45dde41964a70ef6194ec7888ff14e3e9f66722a164fa7dc6dfa89045636db3bcfe738830837e8e67f21c24a633f863439f49ea64267113c9ee7e88363a9dfeb35184cc0c099369947d2cec21fc1fe36b3454de4558eff0892ccde21f2549835224997f84cc0c435f69314e0a73aa2622e70a78a889368445123e98d032ccfe29d8eff9e9e444889739662648da227da248dacd157fa8d96bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x5000800000000040000000000000000, 0x46d555054444400000000000000000) :=
  checkBlock 9 10 16 0x41d2624da66db1cbf16e6390328d176183c8d35190343d961431d1df0d3ab0cb79183f4cb8e8fd32d3ec709b36e221471d1470f65b0cb744a9c4753e0fb075580a744b6e3b1143d03125698fb076380832249b1b146156a346c9b25a69b43a8a7519310a33ac8cfb92912018d075198cd6371d06d5086f0ca9f44a470311d4d94204da4cab1571b168a34d2420833798e77aaca7a793f1334993f4d27f359bc751311021e9b269ac7d11b98a269b0761bdc8694e1a69f06b458d3539b6b724d960ff1b36d7e08ea4e7efd1257e946ff0ab518a353bdc29e3a1bc4b4fa89558a336d3ecb065cbe0e2ac4fa57257b94ed3638db0e73bd0e35846d0f115f87ec5db69b28c2acfa12188c744f9f4f225a7513e77c4477add46146ef6da2413b879ae426d8699e41fcef2ca1c8bb6d3651877b6c90b2cb741c1d4b6a344a4c4fdfa12b88b4ca309b51c5dce12386a8cc7778889e48728c2de1a9299723051cbd968892f7ecae1ea727609293c7fa6c8d3b889319089f091d34da13f4d8ec44a36d8a3006d92a6e7f11a6a5b2377bdd8715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x5000800000000000000000000000000, 0x46d555054444440000000000000000) :=
  checkBlock 10 9 17 0x39c21ae73fd32a71b60b37fa642acd34c89ac6c459f67551a7deebf0b34494e14ed302062b177eb6d1e0ff69cbc9f1fe878ab8383ab4cdb92bdc4492ea7518228ff4f9aca336c12f1d8186dc0d3ea765b1c41834a0d3648d1136c87a5cbf087d366e839de246ef88a254612b8d9e4a3222ef03c9b53645c3cdb06f838879e44fa8e226da25961671d49477897cce0e8182372325c9f113fcf443d2e26d3d839d41b675509565f8929fc3fa468905f4c82fa26222527592c1c724b81563cd765e4be47210fe0e6751fd2edb043aaca191bbe2a13392cd42065f1548d1d02f9ac9f9797f1169a8dee26c2532f7da6687a5c1fcf20fd9fa5f3d222db4b8f74f56699111909a62566d90c1cf2f349029b2862a4c831a043ec8a19d03111d51204be465f19db6f7017cd24cc465efb40d0f4ba8c27f114b8fe03f67b119fa5c897d828cea44c8c4492f158781fd332329a8913f6d94687a5e06cb53b0c22e6622d66106ff5591245d860bf211b636a0cd30db419a61a71b1ef1191c7434cd21fa5f1df1d8a912ab478b34551d24659923454d23de3a21f2373c44fd08a966459284d17cd27388897c135feb3455071b0878e87f97c8f3488723c7bc748db9cef8a843b9c5f474ef44aac0ff2336843e23210fe87c550e43c1fc5f22a1c7544b0d466588dc85250ff558ca031d4ce7aec853f0ff8dc0c4fe370d0a77ba369fc449b3d11b9089ac3dee32d4e3f9b6519d45363a9283c81a64da9c85fe6d9cf1b0f31107f7fb2c1bc47b4c9103fc86b6ff8d8454744acdee78881e49f11051c9636ff3487904dc84798dbfca313651b9d97239e9b43f5ce0df033f63a92820e46f70f241820c9b1b2bbfc378f24186f1e48388a0669032cdf0391c7448e1a1de59889fae79eacd32bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x41000881000004080000000000000000, 0x446c544044440000000000000000000) :=
  checkBlock 8 7 15 0xf649596b900ef335dbe4db308f345818516bf2ec2ed06891360f34d9846b45906771035f97675a4d32b707fa2d760ba731320cf1d3aa2d7e05d8186f79846ceb035fa2c9b11a2fd16bb3b8237035fa2c40d1603ba34bf9aa2c993e4ba88aedce0384ea7fa2e064d89b0cf0f3cd036d89b759bd26a907b448446067cbcc0e67ccd63e81badce22481070c7df32543596081b9c9339bac3e4475120cb1f7cc0ce6cb26cdea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x41000881000004000100000000000000, 0x446c544044440080000000000000000) :=
  checkBlock 9 9 18 0x45cc5120cebb0db05f229771746a2426305819e6bf4987cc7449636e13a43e4ba1d65dbe4e93a844c6c449751a177072fd266109e17e2fd127792c70be4e93a85f9fd2646a2c0ff1b075a0a53038387c9d4935f9f5ce12e75174930938fa3411a79252f98388d4d9f4194ea3c91a8b65a8c0ef73996f93d9260cb4b8cb4f0e13292e893a8e107ca5ca365a6c40e0a136972a84da5c7328dc28940a9c86824cde28c3adce3fe068b5f8fa4bc74eaa90a23ed3e3e4ea07d9f52673469c21c28908d9d6e73ee2e9f0de083b9d170328d125480de8b83c0ceb36df27507d518f94d92e328519946f44a0436ce61cd26136499e4de26c931cccb3e8319d5168d0f841d0f3794ecb36c3ed02469cc25db606744a048d3988123536f313629dd608d3ea6db61131d385f693ab88912ef90973e87311303949f28124c3e873498fb449b639c40d2e8b7ca3576af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x800000041000881000004000000000000000000, 0x446c544044440080100000000000000) :=
  checkBlock 9 7 16 0x82aec103175194e137178e83da9cbf7cbac475521365fc35f2f307d77886ccdf6132730990c3172261aa36d85ba6c9f29c26d4e5ca5c1031b86a8de60793ebbc77a1abb26607544a2d525391d4dbec1cd2e4c8415b97686826e2f0d51b6c2e55209b39a2df207d519727b3e61af326c440dea96d829df30d758264a77cc7c3ac8b8fc35e629df636c0de75549328b21a0c25f6da8c17d465486f53bac41aed1203e54f2739bcd0f36c3e5520de99538feeb16ebb4d8435773336d7e9302fcfa7554844ba62e11335133117789994ef901ccca3b45aa5e6032a8e4a5cc5c29ca324e3e11b358da2ea97583ecd45f8bf4c913170469f4998d82648d39c6d1607d5f9d42fcfa4c9fd4645d26a95db9c45cba0b946cd4e6113170898bb9d4645c226229923446aec11794a649f2e89f46a6c194892c88d2dc814d8de11ae14461a83045d6e594485dc5c9f4da4df60938e91d8daa50d09b5d84493d062dd262527c9051d1f547177582f8c6a30993584c9e4de4581d4ae8b24d4631c3c0ea46a2c6f3282fa2c6f1cd124dc5c089a093e3fb1837a2437a6c7349bedb6af0ff519f21f6af23618e2aa94694e3d83ad264b88d45aa4a32bc2a9c2a707910f7caa4a74984942ba9ce18fbe4ea1e4759f6af11b398c6384f98aaa51a419e824af93a904708a318c4368a709cd1aa90e10e18fbe4ea40a9c5527c4d552415d66d88d20df6af10f455523ed3eb932870825e3a47622733a91b126fb46aa44688b5193e5cbbc3988d9cd2e1cd464f8fb57b6d1224c9f03e55293999165d087be55e5d90f10f7cabcbb3e84ce1e759e6f927d4e810f91b6973091621ef936d5e4fa3536cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x41000881000004000000000400000000, 0x80000000446c544044440080100000000000000) :=
  checkBlock 10 9 20 0x196e1040d2ecb3ae4af900def98abcd161b67f22ca72e4c61f2791155ca34e6af1e61b67f0de31a2cbb115458b97ca527346aa40f69770832d1b293c83fcc639a3552a3028dd72908ba9ca37582064aa35db9c4354e1e481519524a5053e4e6cb04359673a8df202bd165dc06527ca355241a28a3079a8cb726a6446d1579abce70e708b3aaa51a36c1471f3a8879d5b6af4ccd46dc1429c28d1aa9738992048d132a98182068b54a348188b39a64810998da1edb579df29988af05ba640eab7a5aa6630308dcc56e21e750e643d1598aa44fca55e88b6c1fef90db8da1ea992b2dc204d576af27ce68d0af3783cd5e6f5b9328b065c553e7b5c99413335445d64b80ef818fb79994968b0ce935b9760b78188d2dc8f9bc99132fb79a2c4a5f60973ece6f306f79c6d0fabb6c21e638d929819e6cb046c5c8b8788b4b9f6bb579dc3587c81dcca9970adc4c899949314a5c2af4584c606e10b781abc15f17a0a4df607d74abc2a5c23e88108192b862ee70991332998857be425d04fa1330d4d52970c0d460f939aa4879f682abc018cfe7d4c66a8d24d523ca1a253411ce39cea30c95f2a365851a042e66665a4c1327caa432cea40932a32be8a5c99410265a8df245d527d93213594abc9488d88b28d9657d25019aa06a93e80e6a98aa03353e5728d5dc1c234e6266023282bd1a7328dd21327322c935c84bb6c0aea70278acde2babe060633a91138445dc2889f6af37c0d6e4ca2c1b681a2cea1ff031ceeb32d4e5c841d053ac0c46b2c236a9404cb81b6d5e730578b775c5d1a12745b6cfb32ceb0beaf2e4a737a4c4b80e1989d4ae7945870c5c990af3c9328b8d823b034ccc4e943440dcea723b1775879087abe369911757ba43ae363862f0d6d840a9d96a30f8990399be0611d39bed960de7349aa424d52b70db0f36dbec993982365efb26526af063152eb398476067949870aa41ecdf0365a9eae094a355297152b72061053dc0dd6a7145868576972908d14ee747ccb9ac6d0d41662a37786595f45073548659cd460fb839cd5e5ca34205467da5d76890eb3ecf63ed26044c74b925c0c21e7f7da4cdb5b97607f5b8475f70339b6c4ce920e78e9d4993e5d66d844adc263418e8973e9d6068b033a2cfa8e845c0d32bb548033a6497313a8fb0303ec362222275264b781813125aa66a889d439a7c9973c6c0999ac7e06262929d49f265ceeb0fa494f93a8398ff33498e7067929f51d4caed46bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x41000881000004000000000000800000, 0x80000000446c544044440080100000400000000) :=
  checkBlock 9 8 17 0x10486a4ab90ee43d9621f3340e1ae10a34f8af12570adcb91ed1637c1428d3e3e4de3d8a315e51a4cfa5d0938b8af6d90d2e5e618445db6e14d9111b65da4d7e3bc1f4e7518e6bb24c7c8af86a36f316e5193e57b6cba991e6103538faef8891f19647e064f9b7310cb98a2453ba60a09751c7c1971592d141d6a92be3e22f0336e4a7d7c841445c7d1b98c0c73857c7df211f82cc606cb20a15eb792b6dc275092c7dde21b1722f290ef3fce63bbe4414ba5bc6d7611b7fa8c24c97549bc1f2a9498a977824e3ea926dfe8b65857c5cf928643d1b51c14b76d8252a98acc4415f31f0af8d857c7df30d79a341ed1615e8b11175a9cea2e83a93422d6e7723eaf4c85ca2c39a640e69922d4624d115390347d5e753c851916f323ebb12657a06db08b3b91749838516a981d2d1a1469f0b72bdb62bd761e6af51a64399465788165a9c4d8b70673d881bcce6a727c24d4e6dabcea791f424b1f5193e26ca31f246d7622af36dabcfa077799771f07326de6af4ca348e43453870adc3856e49abca745c0c22d6e4d8935189924c8126a4da34f957b6c4d83e55e751ec0792095d465c849db65757a3516206753e54ecb8787988b4da06b710d136db4c8b73a8b91e69b32c1345d39a4df240c32ce6932dc269035b9968b46aa4498937593621f0365a9cde080c0d4e3e5467b14e1531f45d2613f1f46d46eb08b9cd5e0ef999cc7d51aec21e935493e1031b53b2dce172510519f47922ca2f91b6e12061d6f95193e7509b7994628dce2ecdb49a657f63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x41000881000004000000000000000000, 0x80000000446c544044440080100000400800000) :=
  checkBlock 9 9 16 0x24c9f74984b90895c97427cc22bca327d063c8f62e4fa115418a9378a33eccc4a5d62dd77172ebe4338e7579467d8a30e75495e6f3ecba53b840e6a3748893780e75d9967351984af0cb3c92532a9c17e632a4e67d7c881946a7107518a340d4e7307d997413e4de24d4eaf709d427d367389e857cc60b593c931057a7d0632dcee144873abc9f29c2be0a790a78f9f64ccfb29e6289948bb1363ea8c9f1c21069b41c75a07253ea2eaf136a77ca043c8a22683c934c21b73d15e9f4045d95e51b9c39e62e105dae67a41e52f92e8a09c244cf446dce3ecdb46dc331404ea2a473033a0d6e4fc0c2ed6e26d525fa4ca306d9cc9b19a1e5187328c9b4f875224f937abe6a9915e106b71c213ecb39cca126bb13ecb83931385124da8cc20ce196733ad265baa40eb27a0d123ec153177d854c6d970736ce6408731968924d72af378379cc31873c5cf983a8cb926c3983a9e675976633b8205f2cb252bb24e0e0f27c9cc495b679a4cbb4dabcfa0a387cf43b95f0d081ca4e19ea2410333a0cf35b93e39d460de9b12d4493e839cd5f310e657ae5328d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x41000801280004000000000000000000, 0x446c5c4044440000000000000000000) :=
  checkBlock 9 8 16 0xfe590652251aa91f21d2751fc3a97d4643877bfc22e8d92a1ef94d98439e4a224ea40a9cfb0f99e87f1d542448e780a1a990db39c9204d912618bd248fb9d1a16489030a6c8924a36220779b644a2ca79eca60a08bc7e2b331334594f3d1a61d72f8ba26444889844da2e665390d45445dde8d92d15f241050606652842da065208981ca443a2d1a142ef40c4d90e8d4c83a4c2548ef40d4e29d03290449865254a3447caf77a65ce1163a454a2e527520410f034495e508819ce5f116af21cca996d8458894c94f130995189928626db0e9929121d2449d54e27b130758fa3411b13a0a24e726d330382cc42067746874912811744466681be449a068d0ee3fa84c21128d7d8949954e23f1339c9334c106db8195e20673a0d1a82994499013f9060fe9343c1c2350e0cb0f088cddde6741a6c10d88a0cd39a8932bd031df2f8288a03f41c4419d07032bd1a23e8334c9340dce894c9542a5b61ff257c846a8422e1ee90409864af905d45aa4ee02dbfe63031018ba64e91d681be53636d1726440d3287101819b68ba35131d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x41000801200004000000000000000000, 0x446c5c40c4440000000000000000000) :=
  checkBlock 10 8 16 0x112af1075190757912810895cc143b8474e2f93a4ea0ff7c9fc3fe06bf51841be431a05666111f9493d5c838ca481abca33a9070b239abce928d027d11d548e98283d91757cad035f9a611f88ca4e92a4f945d428b032be54605594cd55e20345475520d380912731dd7223a7f04143acc4f66641e4a8e81cc55a299d4220441e1e4f63e47e2e3fe4a8759be447666893082b9fc4ad26af1014b8e625d0eb307fcce3618cea4ae222673506383a3f1b9488a8878dcd4ef0b321e3f119ea02a905992457944438ee4ce1f112867a40c839075995250cd602b93e8650ee710cb41d0eb32bc12eb32bc82f910e0cb1f94a0202ec7c823aca66208fca4bb318e83a9ccb318d013eaa5168d08ea2c7f3987322e87a1d661f5460aa65262d34088ecacef7f85cc750f21e1732583be43f97f174990512509392a373d82955110759ea027d0ff929251038da1f3d828143059ecae2280ae4b2043cc51aa91317fa22a114ed30338bcbf1fd429309ea04ff9484ccbb3d8883d9164d1cc53ca41cd1a5f9a68982acc5663a948a340850cacd349a231711b518f669894a8453b4e561673114e07333acda70532853cc434e630540511146b944bbc4764a9e85fd442fea32d415111ff2507f11139ace573d5cbe63e990774488110329234438fe89598590595fa4c8d07f1dcb60772acd51a1cd26895788e9d41069280a35522fc0bf2dd15f2749d41d51e8d0862c8475fe87be42863a43ceee92252610d43e674547423a678ba251aa317e21ef97391d0879fe565fbe52620c28e1e8eb9d114083187598cfe43ccc3f90e8946accc209310e49accba3a88aa055f1112612673cad021d438a055e50ca48e8779dd024a55e50ba48d1155f91b3a822f35a4c5424cf5012024146aa4fa0e2bf1dc8ea340758dc0d7e285260418acf43f9951aa902fa24593e57e0ca3a8e6a946abd160e7a0c950117e21c7f7390550c3d0d44c10693236e72e8819425790e524682be82432065091a1665f7395f0f8285faa45fa4c0eb518da5292a848da5e878329d47346abe6b31126234fe418368ce931055f87b87b9d6623c113053291a739cc225019a9fd5e55039a34a11ee368984a5119eb9c222732f8fea195821e06a9106e724c3fabc33a3ca15f9f532db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x41000801000814000000000000000000, 0x446c5c4244440000000000000000000) :=
  checkBlock 9 7 16 0x93bcc88850cd5e61a6ef73c6c0ea94a863a4341ece675a4c47cf61ff3149a061f6931bd5e7911f9eb4c444fa4d5059ea528e83fe531d4d50598a85e60f33d0c7798f33ca4cd313f032bd1f70813f1b9e898cf4fe27aaf49bcc0aa6f398284c27349a22eb13d3588124d1175acc3f85520b3d3996623d1f49902d373cac28cf61ccd328dce1d705508a31d70505f3d81672b8fc153550851a055ef31e659859c3ceb46e52051c0e1eb33ccd33ae0ae798859a84af0e7758876981ede673cf413eb78195e508b773ca567052a8c711f638739e66b27a7b818e757accfb09f8192b73a2ed3709943856607f99de67b268519edce1ce73578e704d17de67b0e6385f675a4c57a1e21d6eb3378eb20649bcc8f926e127c2373194b9da68920645c47dff03206d37081e636a324c49bac8083c99dff035b89bc7d0d098cdc9a69c0c37837be4e67591f69a4c0bc8e7dabde69b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x41000801000804000000000000000000, 0x446c5c4244450000000000000000000) :=
  checkBlock 10 12 16 0x79cbc47df22630f81894c751111d94c1457916f311f3d86f47de62bd1eeb0de4bd1f7991ed323e7fa1e45b2e5610f659d72940c146a909651ca66274c7511449d43accb0aa2bceb3999669cacf244a0422eeb34c63a2ef3093799d305069a4de62931775996f911b7599622431cbf2979cc41e43cc96521e4438e66111399c95f21266d44c74ea0b279226cb2531d01c65693698154cacb3f83fa6cc734c165362aa4c414aacb3cbcc1ee360fe3e5a6730f33d966699261a693399e6560aa7932912e740a7c0e78a9951d92a1a3cc3ca8c50b4c46e528881ecf2ef20cf4798e76983d93f050412393f293c8b2262a3549941e5261de7988840cf38f8a322dce49ca6620a32f9e63a893a83f9d6e724c3c879329d220ab30fed3449551d21c1d7110f9318f70324cf29b40adc1ce8fcacc216c2065b30cac1a6f33fe2a21af3206ff30b2df22cd520ff81865c55a6732a5121fc1ff31949e43fcf2894f88fb4c3d879c7d037c837acd526504d40e2e22d52895b8e727c446273d0936992e411961052643834e4b2b194e222c81b4c3fe4acb1a69f20a47d139ea4cb2f905b6999609f81c14e722622ccb8fbe49e881a2679cf5f32b4984587d8f65f9ec0d6e7922618e7396c2d966563c9035b8ca43aa4065cada63dd0ca939894d04e70afa091f73cf52624ca334c9ea2d6e4f84587b22e06b732c17c5b31c7a146659f7473ce3a18e793d851c7451b2cf373a4c9f98a24ea0cb4fcac3f95e0e69f69a6c970ca4d865c4c3d95e652069b988166939590f638cb81cc6527902ce7b133ccf644c43995961fc3f8e681a7c1c5a69395847e06ff21af311579cf4874dbe413e49b2e6210386cd412ee759c167a1ec3dacccb27c45dce4fb4c97a487b26ccb27c1cf2b8bb4c973ec88cf4339273194a2502e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x141000801000004000000000000000000, 0x446c5c4244c40000000000000000000) :=
  checkBlock 9 8 16 0x8dcc41bd7e1bd131d045cf25f4f827d7e7911b8bca45f843a2e52a98eadc3ec24d5f1794820679378d349ca63a23a6f3ed720a999c551f45c1e416d16a93b93644c7446d17a78a93588195e6f4488b9eca56e8d07589f5b9dcaf0a19b91a2850669a8c2255e4f94606f3b9ae672f0af75936bf8f834e3e819ec9b8b815eb398afc2bd3e167451f5460f64dcc57f350a31467713e9bae89b5fc0c5b81be626b81c6c1ecfa3ec9b2aa3717948398fe772bc5f93657aa443c0c7db1c2bcc749acc378873ba061128b2cd5e4f2063b8a30eaa19a844acca137828d7e4dd74fb499ec2064b21d6e51850c5c7da4cb91d57e4db4e3a99074a8caf8195223f314f84961f033cceb5b822d6e22dd6a909fc965254c0d178e849c5c2a8fad3024c831545de675aa447dd615e513cd17498d6b9224928931667b22e2e13b3cc943a4ab1737827cb3a5c5de6116ef2cc59c5d0341da62cc112b39fc7d0375ca427c6988b819e6b73b91744c751a24c2bcd66f22c11f359bd665bb4c2773f8fbcc126b38fbac16e772fc2cd7e44bae7e6982dcee452cc27afe071d4cb9c5b81ed6ea3284af8b849aa4a32bc15e899782a6666f22dce3dade1e4f85783ea8c9f749dc5195e892a406e79508fb578419bc8b10e8aadd52bf8e826cfb17093208caa92245989b8b8ea1135b9ddd2549131d4681ecaa3ec5d0d1425781ed428195f5d4f6623e8819ecaf39e2e0a12be5e15e6f7399439c7d519667b87ca532db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x40041000801000006000000000000000000, 0x10446c5c4244c40000000000000000000) :=
  checkBlock 9 8 18 0x92cacbf26669bfd1705f5195e5c88f8bf39a8cb908fd14b995c5ccb26cc211a26cff27172c734c45d36af3788ba8c44abcb97dbcc22e379744162e813382fe220bf3d9260a5d1172fa35160fa815788fbe420f2945aa4b321c0de7599882c3d672b658f9267176981be4f414cc32e6624eb328d171f046acc39abe7e698a99982fcab498bcade6e718e04796e273b39c495fe83a2ed309f9587fc95f263b2d05519360f21ff337c9727f59863c1c1f2b39387563895c5d5ef3073cac9f839e610d4ae62a9878ff0e6a927cb963b2cd337811f3d2fdf2590f2b3089c7546b93e83a9bc0cf1f26a344ad1f9eabcd314741da63c8a94683599c44afc5f43caf2d8435123c87cc73888ba24f92e60aa30a93f95e20e95aa4f9073cce623cd5e8937863a24f95f8c7172f339c4f5f2175525782d9e57263cac07b1f3c9730746acd16e103f8e65d3784dc3c39bec7fa1e8b6588d1e68b9fe6f63889086a56f399a1e8b9841fc828b12b548f244bec11e5b2c8793e65674874b9cee7d074a2cbf055197e0de7b0449526f20b172e844985026723a1d3438b86f7f83ec4c11b492aa0b179390d0e982882d05f25d09b30a0445e0a8d879fd6624e41486bcd365fd041e6f95f9360bf7cc4e4a7d11d3e50589844cb73d79a2c1521e62294d24e195851a261a4a4154899aa35d228695c760b1709f94840a24a946a3afb57b6c276a36983facc2771f99bcc45e7635b4c9b30870a0af90f9829c2b31fe3f87754889599ce1f313112a91feb3259135790ef30e1449f23c8709f2515cb4d1605fca51d79c5df6b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x800041000801000006000000000000000000, 0x4010446c5c4244c40000000000000000000) :=
  checkBlock 9 8 20 0x7509b8e973250b97585ca8dff171037f8e64685997f258e830acc3bbad726f12b5197e11175ae4de1d6b328cb92be2e173174150d0d32fd464d88b59844c34a18b9ec4ec34d7e579673f98845cde894acd32fd731d27a2fd424d4444b395a673d3ea3a4d428ea3508de5797f3d5cbe532f3105658f345dd60c22657ef31e682b2cd35081e66f468999bce68b5487faa465a6675be47582e60a7f69c5d46006b2e9850e445332b9999c20af303e51a54904be438992a4ce8386f5f97437a265621e6f3fd968b1122521967d2e6233d0f9474cf1795bad66e719631c7f3083e6069b1ce4acff45b2d5208bbe532f35793520e41dfe7f2567fa2c31e767f873a0f3d3fd972508945a060f7034cd3b7f82fcff33105468f645b1e571722e0f32f972829bc794580597ccad166f1e679579073fc1ee56bf20d8e9959b84415a61a7072d85fa8cf609f51bcc3facc8e89ab84f9475370334c59826e0a7f96e0640da7251e609b7f96e0616da71730882be4751058b9057cafc8d082a367a1fd7eb30112a93a9c2ff9884492c44accbf2be0b03206f305cc162ed3458bf116b30d645bcc9b40c17ef32ce6617e8b81bfc262450613bae51635b4d32b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x41000801000006000000000000000000, 0x84010446c5c4244c40000000000000000000) :=
  checkBlock 9 11 20 0x5fb9c3e9c20e14fbfdb733035acdce65859be400de5d7cd14c2675995220547336dc3c155d61d74579879abc4fa1eb32fdce2cca92bc2065e2bdceeb6d831d7eb328ca936dc31708d54a5626c224de4dabca3285b615427da6b72823db6c127a09755e5b8175124dd0552e18b846adc579e64f94654936db07b44b8622fb1417396e7d8819a6f90d340b9c1f669a257e40cd343b862f0705995ee781873bcd3240c3867f2b16e3ce7f377d857b6c99166265b67d057a042255e6f26db6fb87cf405faccaf9fa5e999588b34c51a66db31c22d9622dcf2b7f9f64ac9587da8d3e57d1c2bcbf4584dadc1672b2f95ef34ccfc20b41958b3505052dd320b7aea6666ff8180f28b9dd041375ba0bfc41c264ce83acc99b2cdee73ec40d169993b7db84136fb3c87dabdc25480df3b959cf414c8a0a64fb4180af37a24ba27b2b09ecacceb340ca34cd060adb87cc4a58579be0e3fe3a1d6f92a4992cc26e0a23a617c95217e8b4cc0cfb08e8eb4d984f29f5b8262bf8ec0c166493ea633511627b2b20eeb2655e2649ea0a5fbe5666f7387ccfc518ee5fbfceb3ec3ae56578b32bd0240ce74cc5c1d505579661371d13657a04753c83ed5e51cc4a11f5325487d06740acc9b284a965c3db61b665c3c1c656166cb34d8f0745c39da614995cf4bf83a3af920e0df0743d9622db61967522f1d0af37a35f6a970c9409b81c164a2070545a2e22eaf43c46857cc51295857c3e0f031035bb4c87b2dce15d31d46ff0813e89b08937c155e5088926c067a9976826f59c3c4487d112b331c44abc9b40c5db6e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x41000801000004100000000000000000, 0x10446c5c4244c42000000000000000000) :=
  checkBlock 10 9 16 0x2fd73110eb5c859954b9468ea40c5c45d4621c5cc5d6627a5cc44518b9759a7174f916e70e99a8235667f166a3888779ec2060657a6e2e1ceb30e715c8245e2247552579d516b7069a7d6e1ce8717e9f06b3f9a673add6617e9f05bafde665aa44f90339d6e5faccde11d81aa4af01533199934bab3458d30b7699e699afc5f8af7987b81840acda7292260f7135995f1108b7989f234b722d665781ed6e4facda70d0af599a6458f6b98bb8408b2b26f0398a3a19c6f09eca6628ec0d115992f27c11d46599368d045ace7a6f1464dafd5e11d07334c8b95c14ff3bd67317381bd16f315e1a6e7828f339e224ec9f18e57c5e1a27c41656e73ccff15ebf98acdc20674187399d66206674d9549a89f81b845f82fd1669cfd664a505779350bf8d936f347499b850581cc426e220af4fbcd03116b370c356e40cb326f1d5142fcee27d5e59cd440dd65f857966678e840d665799e0b3108b598835197e116731bd5f111661fea31467face0a16651cf622e714619d662cda60fea32ce360af39ccaa31ceb334cd6077698cb351df051ff1d45adc5b819d16b70caaf2fde645da619cc703799cf6369341eda6e71e64fabd66e15ca64518fb578a35f9728b839aa49490f54acc1671d74c5c28e661671d8b97e9f22dce0476223f266cb59a1c39d52579d40a9379f7310f337c759621b1723a6f57837cf6228d1ce8e9f64d821e673791d8bb9d6610594cc415693172621df3194a228ebece957a05b61ce57cc41e6b3738ee57a2d1722215edb34cde0db98ca51d7d88ec5cbf1118eaa447552af459d42ccfe51851b6cce0af4d9b6f3222b3166d33782ad24e92e62e15edb0a36dc4517475297da3406d9de62612bcfb9486dacc579bc146db3cd5efb3381fcafa49d2554762e815b8444db46cf439e52b3073ace62b71fe5bae465879adc41d0f659e6c7093bcd5e166ff43d96db9885b91aaf86834d3eb7073ade0e7facc3a9721b6b346836cba7f5baa6666f046b6d5e54a762cca31469f1ec4456657a3573170af20839d7ea30db2695ea922839cba4d59a2dc315 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x41000801000004000000000000000000, 0x10446c5c4244c42100000000000000000) :=
  checkBlock 9 9 16 0x13d01bce69720c8b99b2cd308388b9164154cd63606345cd4999163ebbd964f5e6a307fbe5960f37cc7ce7549721feb328d1743465822e7af35789e8a0cf4de40bccff59be411717082ff44566b902bd1731798ff45cf305d8babd115981bd8eb322ca30dee702ea2e62f365aa51ae1065738ee4d80fb31bbc8acb39d1a05f9f51795c447383a9c25b06316cfb2b079b84f920c826565a3552046d26672b07f9bc7d2e8439f52507c984ba6f468f6cb5987912b8b9f71d39cf9065916777990f44cf37c9170de811e5d20fab344c9d8f32ce2e7dcac6554a355edb1a61472b435e67083e63ecb07745df2749cc204ff7c877b2db60f970a364a1e67096ca18bacc25ae4c203ce4edb3cabcb97d815f1759be4e902bccb2a9e45d3a5661e5728d37a7c79854c6c86b6d463d874a8da605b69c7d661f31f0f399b6c3e51a12d3ed30e18b8e71ddf21e67739db650a8c11a7096c79be4b98f8e93e5426daccc21ce57b6c1c279c7ca12e6366dacc1953ed3378e70b62768d3e498b9c8243bcc828753ba2213754975cea30a93e4872e41f25c9060a7990e8d8facc1f31f51841aa47944de6af4581dcbf948a986bcc27cf254b6df6b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x41011800100004000000000000000000, 0x446c545044440000000000000000000) :=
  checkBlock 9 8 16 0x6f18e5f81171f7999e7399c459ed6642a1c44a561472b4366a7f90d3783d9e41139e99d2e429466192887cd52f1bcff25e4b91285226225fea30bf3c9127f9ed161ec54854cd61e89a1a890de0de8933c7b06f998e651c366abf7daac1e52e20f250fa0fb07444fb40cf2971f6af6583d88ba2417dfe771ccc31b2bc7d20e2be2a456223d88a9f5177f9e5469f05fa2cf3438cb33c3ecceaf0f25f82fa2c7b39c929f4b6a34983fe573117e95887cad0d42935659bc44e621e7354acdf2505193636898891ec455e68787b2260a5b08dbfd463fcf6429165649425e6f22c4cd386a2c6590a224bf33cde07b45afd0efb55863bccab3ec79a3caf20e105839f52e3ed5ecb20e44898c6cc24c5077d81970721914faa34f9a48d85f98e4ba8422e679164a1f4f625dceb3438599847d12545da619e6f5486f579a41f546599ec45e0624b177990d15f1769b9d2612b8da1b3510d979bc978978999e599e60cf5fc34b330c941ec1bd52892290e24a8521c0a397c6d52147478695f354457efb559740bad357825d96a927c2571579c5cde0cf25d969f09765aa4fa07f509b4cf25c2ad9e4baa43fd567b4584f95f170ab89926225e643e5681cc432c1966f3cabc32cb249aa68a2bd130d445f68d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x41010800100004000000000000000000, 0x446d545044440000000000000000000) :=
  checkBlock 10 10 17 0x9596667999348e91a11a6b206b79ea2c4c841d0a998195617f171333d79abc07b9eb2d178388b022d1b3d83a26cb116992564ae3a4687f3dc5d66c724a284f63fc4f60a9ac94579431783b4c6587f943348ba8532d564f8e707742842cd52eab6983e50a1e64f65aac8d27c16e45234f243e36a9031cbd5646b4cde0f954834a5c932fca955ccc0ceb36982ccae6710f3290a4554add1640c16e8b81abcc72062dd1610e676395eb30b35b91ad38b827e7b032ac1bd165f81a4e73d55966f307f92641a2d66c720617e236619ed466a0e75995e2ac8b5bd5420e45a99cf3d908b32bc1fc8b5b95e670695bafc9398b4d32891112bd462bc28e663ea7c7b21d96050bfd664795ed30c7057ace0e6f4f869be434e4a2cd16c77fb2d1a0f390a14cb0b721556d324227d96a311b658ce1f2ab0ceb72355210a65aac8d699bc27c8a47caf7988f95e455987cadc7b21da7170699150a1337f9dc87c44bf2bd4628c51afccb2bc19679378c65190aa9146698cb2bdf23d9440ff419573b51879c5d5e695ba2d123e41971d45aa4475a61e687c7516a323a2bda643c5d25086c5d3e09ea424d549468b1f5961ff4b484f96991318f0f047de6519968b5491f69ccc79c5e3a21f1d15f17829a44cd96167256395e6982ccfec71e4fa10d8faac262cb3cc9aa931c0ff37ced667b45a35271507dc0d336581864ae707d0ef0f39b2cff045c850afb5583b9a409a41e2a67999f408d7fcf49a41e2a215128b11d5bacc3e85b9944c56e4692e47cf41156e8945c0c1215f9150a4980de7342aad031218ea4d12fb23e242651de3a7f82364b1b25c0ab8dace0e7d40c23e650de695b8ff46a2e7a21f3326b1b0b3839f48e90743d6e13126a4d1a8b8a859c6c7916e25d5649bec7c86323e1bdf2515ba2d12cb5488b0429ad32929cc37acc1663590a654c887a642261e1fd06b745c0c2ce0e1061a606b745b2c2428532881b2c93a883986b5b9264cd6c1532145ce6499bc45854aace622e45419268544bed5ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x51000880100004000000000000000000, 0x447c545044440000000000000000000) :=
  checkBlock 9 8 16 0xcb17e7d0858f88fc5d125faac1ede61e61125d8198596088a1a672263e47ccc43666cb55a5c1f5d67999612e81b2e5a3cc1f606b32ac20f2d999073eb2cce042c84cb8fa624506598a340e68724cce4796e206b7215d624a0ef999bd6e451257fa35973d21a0774b99cb78f855a14b77581de4137914511fe87adc4cdde92a7a8d65c541bd6e42832cde6706737926b72aca28945aa409944accd611b074589906f20c772256e49d328b79813d37c5516f340c2348abcc1f63f039ec9596559210ee44885499324f444c452107d3390b1579c7c22e4a4cc0c5b8ab20d153b90d44c5dd6af1262acee086a4dd715418b33d91247892c0c7fb2c41c20e6533ccd1741a4c24cee7f93347aacc210749893598ff5599c2fdfe4490f3d91f030fe87887c54ff4687fa1c3fa4c830e635a35664b95ecb4582f9cc83073279fe89111083994ce9341acc358329ec184ba83339161ac838838f99d13032bc07797d571f40d125fbad32bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x51000800100004000000000000000000, 0x447c5c5044440000000000000000000) :=
  checkBlock 10 8 17 0x651f41fe513e92b2ac8b4ccf41569996a1417eab3e8eb3b87faaceb0eb739fcce0515b99455c34cb45984121999be5610aab458196e733ccc438ef55a2e7aa90fa428f35fa0e097aae275792a2e09eaacbf79a649f95abc01e73534a15562ea5c3cd6e4f8cb55a8c1972d4b8ce25b55549bc4d4a27980de974291469262a355a2e660d2a32bc1555622d6e4391427d465495e5b9742dcab57c162e0b789ccc45dd681cb44cde65b825afcda670473b8da2ac184ee933fca39deb74147a8b14640d6e0de9328c7322de6131799cc6b0d63991496c5d2155abd32890af5193324b133fd961f51a34c28e4eeb44c6995e0cb28aa4d345a356e12ecb28c0de9734cff3083ccc2973487fb4d461bd962443bcde04537b4cd2851fea38b91aab14632da6196d337863414ab2fc1564d32e6657944578a2559a5161338fbcc2be1aeb8badd1203ccd71f32d6e8b11655a8c4ad56d302bd16f3a3889a3e659fe95cecbf55845aac9784157952f346c942ac45a8c5fa56af798b708a3bd5650a8c8d0429a4671bd12af75857c3419ce61e68b3b857a14b73bd12ab69c5d271520a41546439660ef33acca32bc112a32ccce618b85799d1a146ff0553d90e3f9a69317e514c222e86a4d11a880feaf10e59b4d2183c950d43c81a57119e96424ce61ccc207b5997c7f2a882cc44865699c4428e66ff22e225fe77839a86560898bd2dd69333c7d3241c257079a90749c7cff10f9aa3c89a0e7fa8c1d71f2281de3e6723d267fc940ee69224961152a99ca32252624cff08a8f0ef499fea330c5c4ce0e2224f267078f97e20dfe444ff3d8579151e8b0730499ccd22acf46117849cf44d61b510d34f4c321838116ff8fa1a7b20d7e21e932227f90f49c7c88bac358932a822c3cff45ccc154f636afc154e6af44a6556bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x441000800100004000000000000000000, 0x1447c545044440000000000000000000) :=
  checkBlock 9 10 17 0x79cac63acc166b7469072ccc792840cbf312570715eb34ccf44960e1a439d6e0be6926557076998e610ab57a062cc83aacb76987fa8c8ea141dea33dadd161068b1fe17556771cc651de8392b40c2ad16ef9898440d6e2fd114863677834afc3be3ab73cd168505145926598de13ea30de8b5b907445214c42fe62f355abc41c39d6eb39e895b9cf340e628b86908ba98f6772bc57adcf305598546e790b4d328903fd462928510aa38b9a451847656d38b869c5d1a935580794fa8dd64bda7171260ff1f69823e6f65acc57a4d168d5bc543acc21672b8b815e699e9f51a1fc3ad06612242ce5641c88a1eb32ccf40ce931124449333ace5669c7d3234c49824e7a6730c1c1de7b39c548912e1cc553da34348e70a3b4c17e7a69cae0e1dc34cbb2b4b9a4eb30c94069c7cd3073081dcf66944821e232b095b4e3e4795f072241167b3b833b4c69839128d8ac5c0ff3dcac3dafe6205f979ce618383d8e739883a1e5549caceb0553dafc11f98954e6af44a6556bb12b8a9115984b9a64a41c889a620ea334c5c8891f8ba4a25c83a8cd29f1a620ebb34e2e8d73847de611b3d89a1e1a6f343e2a69034e56694bc94b30d311a8b3b834c7d2b8a88d0a396a72694491b23e7334c8959c5d56d9077bac83b2cd94f841db25d2356603ae6b1b4b834c0d5e5d956196bb599f446c0778daed566990a06610819671b1a4bad992892c6c2250a32c46ade06af3bc24c46e2a22b3557b2cb7469126cacd160739a451cd2d9928a1abe0eab0839767b27db28aacc2cdb20d941acc9f8fc0c8a833aae4a77bae2ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x10041000800100004000000000000000000, 0x41447c545044440000000000000000000) :=
  checkBlock 9 9 15 0x971468b22a9309f99844cd48fa3516d926401ecbf3545a651204699e671f8aaec28caf8b91707b9fa2c8d5586d26a9ec6c8b1d645d5645966af4c87db2ca30af23a8b2aafb34aae2a0eb57cf41be2e0aaaf4c9168927e1f6a32bd3e31d1b154982f9a48a895c549727e7b469668b3ec9589e8cb46c54de2cc4567a59cacfa22a897da7db2f309951854bcc15691759471723675a651228c7b2cc11a678f8759668d1d6ab9e9f427b2b5997e13d95acc1132133bad1b8fa65762cc04bbce7e5d4f87b469f4126459a90d9f832d1567176cb9c32d660da8b22eaf4fc15f1754a34b322645de62cc653fd4699448fb22e45bcc20d161e6832ad0aa3055bcd16778a37da4c22d96799de7d9121f6f31d67da4d5e8d8aadc4cd5646c176a94387b4f855aa4b30cb4fc36667d9e9f6196e7055bad2225f1f579771713e1e69f4b9762ac9354832a4d5efb4484363681c5c25c92549222ed7e7d17e09397a2427d0ebf86bedb243411293578af5da0655c5c5795255855abc9710ea93b8972a4bb5f9f4476422ac79a1a81add5e2dc0de938fb2cbb40c4867a8e855c6c49baddf15049bbe7ad954a2c4185564208b99c863b1515ed9328266a943b657e2bc57bcc1275557a1512fb34813f1f7995681cf4fb12f75921799661d6ab8688eaac32a4d033cdf6891355596606d90aac4182a9cd2155c7d120d28b5faed32cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x400041000800100004000000000000000000, 0x1041447c545044440000000000000000000) :=
  checkBlock 9 8 16 0x69997151ec8aa2423ed332e2a4844ce3ea34482fd17311468945576ab2561568b45caf44845aac16e8b36a8cc72bc2568b8f9f623ed32a4c722cd60cb95b4c1cd56449968b3ee62938a83da5c7924c454c2a32bc57857c552617ea922469c5e3eab05195e932f8af44ade02f319645da65492e1843da4c872dc5587d5195224d5ef3156207314992ed38088903fe566199a2eab5db9c20643659e63ec215132155847c5d1f080c5d338d9f7215d849c5c16f034582256e49a2a657dc855e016e659fcc516f32ac4c41bd26ef458facb01df3345ade9efb02de368b7d92179a065d9031161bde65d8b77d995270154b3c49865a1d160cb69c54b3262bb2255622616e8b34e6263c54658de891565b9166986f448b30b732abcd349c05e60e9269129325c2bd2622437a5c44abde645c579fcb30f69369c04404fa44aedce045b2d018aaa40fb5dc5d03579661e7310fb499e624cb35b819dde74a2cfb65c540d2b7459770154994039c6e2ebb32d561e6819155e0938fccc45bcc40d1687549dc0fe4b953353cdf637a259e8d081cacbf988af598206b79886d799cea331d1216e6b16e1b54623ea32bc1ed0abf4998f312cc2be36093abb1caf98a8a890b3818f3578ab1267b2cda6e78083dcac0f68b4c63e49a249889359849c5c4ce6259cac1666533b4e3ee75d81f64939a2c1e639c05161356685156771ce16e8b8192679832cd45bc0cf30b732a4df68908722c83819ce4988d578fb46c24cff96881a4d1f33acc24d039aabd1220c935faed9e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x41000800100004000000000000000000, 0x41041447c545044440000000000000000000) :=
  checkBlock 9 9 17 0x93065c55528b0fa1ec4983499cfb07225764b8d302f34ccebb24cb745aac55859add5269854adc6f4480518f9dcceab08b9e847cbe0223cb78aabcc702dd16512ce2a44aa52622e6f3ec1267f9a5167daadb2f315611f151ec1562b0722449acd760454184575a36818399dd5625e45081c1c8afb5d99c3ad2681add5e1f6ab22ceb08399d560af83912675d9d67316f031b280883aee2a74a4c40d6eb354883822e7b0308a95d16cb59912bb25c112d95d96649825ccf1f4960645496a3650c24ace2a8b49596a97f865a5c2366f328ee3e8770658ab2c0ee878aadd1644aa4808659dcfa0a937906b74591b7dabde6cf0809b2493391234d661074999c22526679cd5e19c6ca027354854832e36a92bd9f3d15e12f2aa5ca97588babda70122446d1779b64de067278f6cf0ab24942167253d95215259c1d96bb067c0e1e0e6971033daec2ed56d33b8b31d6af25c57aecd383c04fae704bd57076996617f1b262ab0f64f4ee9883ba148b11611b40ebb21989a48d5bb4cc7448bf046d171f5fa6289045913213490611b33b4ca33d91b075d875cbc8b88d5b97e09f53e633d0d23993e6d5181bd660cf1b98cf4bf1559cd3d1757a245b85b99cd30459a71f32bad460eb3297c34d467b49966045cbd5e0ba6d51c7c1ae7f170c734caf3eeab2144c05e611b253a40e68b7dc040ca737d9d68196689065459261bc1cc938f996020e6651bd12f307d9cd5e055bece6af40d1a24cf608d99c7c22cf7037faed9e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x41001800001004000000000000000000, 0x446c545144440000000000000000000) :=
  checkBlock 10 9 18 0x1110de930a0c3df270895bcc4ae1e89be55e05d44b85f6ab09923662445120ea3491127aff3391e8b0ff0af38cc4389a656997c90103a99d177c8b350a2c7c8891120eb1f3fccef945aac0d2f94594e3ea348b846c1d168d81ff2b98ca43fe62f98f8834da65cebb041d0a8b7d96611745bec1358dcc4f97fa8c1bd16b307f4586d08b95be5115d94626c8b033a1c8b2eaed66e74c88b02ed165f95a6488c5489034c45161b4b34cb9c132a37f8879c5662ec929c451a24494579bcce22d467589be44594110a22a43146892ccba34a2d2503497e6259a663625f1b083214ce99047e2a4d2e90a34a2e2608697e624306f22a25f6e155afc44cde06989cc53209891b2b8aca407d92ace2e99445e62cc49956f309353b2c0fa53bfd463cca765859cac9b4c8411070ff89a24b3a0b2c40d369911259a9d26439152cc24cda59a6556671961566588d53c551779abdc2c71118781c2757d91b353e4e608d93c55e64343f91608fa2ccb989047d37819c828b15e3cd1622d966f2e956f90e702ea2d0e6f28e0665956e10e610f1b839161c46d4d823649914e221b0370a2cca22d56995981c448b2d03131878fe104ce21e4165a4d16f910d388f922e731a51e1f271202389a51699086c441dce23491ef906988c6d16445f64caac112fb264ce2bc21cb28b1352e8ca99988164ce8b26439d0e4dd9610eff4c9f731404d21464f45428dde28e0eff3ea357610d33a651110d889328b1354362245c98a1a8b49437acc0e651914b345aadc2262222e78690d4062ea31413e9c2b34cc6c0fe9951810f2510e6728e3e87a2ef907fc6c863a87c974439bc1d662ff34a651145824a7547d16f94441f27fa1e3e9987fcd6360ea651748f9a516995dc0c10d34a1c75888889a42226534c0c444d2ab08899c8b1a606bb26d322640e6673a80de73268ea672150e8b07310a8b2261e214229ce36ab70bed7ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x41001800000004000000000000000000, 0x446c545145440000000000000000000) :=
  checkBlock 9 9 14 0x1073e9f69f1f2ab26a07d29de69f82892bcc57c1c2a883abcfa538d355a05f212e872ac41cf3928a33e825e6af353a05c2b30829f62a45d6611769ca41f6818a827c3ba34ab1594bcc4c82354e558a91f59c155632c053cf6568d8abcc8982b91a8b262262573ba64da11aa71dd258aaac21d0249acdc2c712b94895ca4f64688b82806739cacea6129c33a04878ff0af87cc41fe2f9cc5e3895656997c859a2c5983b9c516f908b99cc27520a81095a9e2a0e2757caac29e2a0fa22e7d83d241c4da3dcc6520499f4f72b117078291715ea722df28d11794824e0e8b34df2069acc7b409ff2927a43e62f98fa65cebb1254981ed171312b8bc541167b899ceb35580ef175d895c1e068b08bcad6645da69f7c931095c562f053ec28e362ad76126bb28d0382b9c40d3e45c24e4b1355be4ea13f29045accab0523e0bb49c94fa40c92ca60ae70ff5590f45d26126bb2bd6651830cc4558981268b2ee4ae7819a6f94c88d98f1708b7c8f6d33ec57063cbe261258a8e7599351615df6ab0f610736be4879ed1663a4c3ed460ba49c941463dc5e5207b8ba1c9392beda67507b7fa2e0af071267b05da5be62628c31c7ca4ce31355826b3138cac4995183c5df6027e4a63979b424e2e7b022d270792a2ef969844d2753069c7c939cc5d3559a65c2bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x41000800000004000000000000000000, 0x446d545144440000000000000000000) :=
  checkBlock 10 10 19 0x116a70928a795bce2adb036e631537aac174af06f2095e3e5fe1bdb67f8a81ae22f339c6f12947e06ff5385d5581ce6f1e6628b49acc9990d39cdb8d95e1e65b13d2e9bc8306f06f9ebe6264187397486a45e65102d91f37904bab34581cf358da1e7f1e6af0ff1f1663fe26419ce08a6f10f3797479abe622373d123338fa2cfb4480f33105d909667f2887cc3c4a5ff2134a2d26194214d28b0de3c933044e82799ec0d0f34be41e4deb31d408b48994c6244ea8953adc26c142b339e3667799b636d0a05b599116d9bc889ce8b5b87d99c4285787751c55167daac06779a0c88b6cab37851b9d1f23eb3048aae3f1336d167dadd12bf044c3c81acd1722e24b3b6596655c1c4c4d2791123ccab36cceaf03cc0cda24a5759a652607d79832d667d469fc931661b6872ac32e0e135a0d0c517fa2e93378599e6873e99c3cc79b2c2eaac9337abe2a11213d98c0cf2a32cc1bcf233857acde615e896db2c2bd666da6423a6728c22adb57a3512235669353b1c23a752361e26b1d23445c6c37c1cdb1119e89ac6d12839071dc895591afb3982a6459a9f33d04f4c7413794e45a360603b9bd96197350cb8dc85f655a2c436220852be0e215128b08942a22fb55826a7f32956fb658fb06588a2c7f6d98c878874593757832a9c1acfb32a2d969310f378677d81fe0f1b28efb29d9611790bed26126751a47f23a4763e94c3ca3a1efb07590c34a3834cc483c6d1fa5846e43077dcf432894d04ae318909d61a1a4631f6539d67a7921c57898ca60e0319150a51df7413e446e82cb44921041d5f35a3c6c51e42f99e80b3078da3e3b439bd1703045cee361171b06345a2453c3445c1e0606945a231b55a8d6e1fe8b11147ce7a185d05d45c5489429cc116ab4450a09b3e89b4c9d4059909d49e24307434ce8b73a8c39935558494bb2f47445a250a06597cfd1b10e1a51d459573388bec22f4946e4a05ba2e7b3323a8788b6d7e24b35122b726445bfc7fa344cabd110a0a3a65988b71ce4691b98c1e52868908ff8dcd4133359882527fcc4de8b8fbe426b2145b9c1bcff8da3e8d9e8458d6931fea306f258176626f24d16b744c0c11aaf92b6c1bd16011637073f9bc3c84f63707379228b5b9ce1f441d1b3e9cd5600ba6f8dc1cfa7f1073e9cc0ba7f1ccdeaf03995c7f11b7f881c6cca11b8fca515839bcba8b46b2d66cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x401000810000004004000000000000000, 0x4446c544044440000000000000000000) :=
  checkBlock 10 9 20 0x3cb2d2e3858e07b4b926eb80ae43d84d9df25429d210f91a26e946cf3079c7eba0db7fa6c74bbe5a7506b8d9b6425e691bdc0e30f244d626c1d53621b1b3dc443be8636e36cb39b3c134aa44c16e46ef3851e20239c8dd20d27104d48a6de610f4d964810de791b596a74b82d8da6f17c2452e36849a3c3cb2c999ea9c20e8525c92215223e5261f2f311fa7c1c83a4c32df2a726847c9248bcc47d230732ceaf70778f83cc92771a52e0f6ef4280f3909d72d249ec1dc08fa7d86426996a5cea48c36a5d4e1b48fc1c749d71d49c05a636cf307b74a0ed311641c698d37f8e977cb49275048da67b41de64cbdc1df2b34e5e3ccd31294c9b60e4041d32997bbdd69301a646977492606d34c8de6a763aac3d81e6532b839e61f27f18e69c34b9079a1cfe70848dc3076383fb2c9969cf4474d64f83fc1d8f297b80f7397bcac23acb1e6c795ca43f91f4ca220e13c8da4165cf54e67869a643fbcc215a607fb4cd64f99e858d8eb79a6c4d89f3f91f1a4495e67b6389ac7d2d10a7f69c1e020f35397e9933c429966f08b0c67f1be569307ba4c8705d37bccfe10e0e293959fd964c94e247073cd8e4895c12b929c4791b5e61a679116699b5960934dcf4d3429a49e824d323d4d841cb3236988f84dc3e0e26de66733c1c267678e120ed326e472548903024ae134c9e384af1f24e470724af36394e19ee12fcd3459ec0ff1796891d3e1a0fed349e4a137233d893c7c3f8e2a712b3f93d4b64e1d72d4dc95e6256839fc41e46d36590af9111818991d6858d81fe47273dc3852211f869c4fe7bc6c07f24487a9a8f2545ce24cbae0e0f63fcac1256990c5724e56eb1d64f475c9470cacff0765a7db2b309b0ef5583be7a5733d367b08399cc68f889d2020bbd567b0ef55a3c4dba4b6074cb68e9f11184cf419e7a8bc1c33cfebf42859bcc2ce4a7b081c95f259819f1b3ae0f39081c3483110ce46de613f2381c94f69b027d96499666992a140b326d23251228f7990d03ce5a591fc95961550a7f6c8e90d979a9cb30f92a851172b3929d20f736672413a4cecb063538de20ee95596607fb64ce37d6c41cce37c7c28a7c74820e6726c9483ba63eab2ccf69103ae56631ec1de7f659dd3e4944f89f759ff3d1d636c1d6610f231234f956599b48ebacd922e3acd959c1cd21b3070be7b3fc1f27b8382ac1cf937aac145d29f1dd2285698f307379c9453ba44993e2cd2285041926f3479661541be0eb33dc20dd659a450a7f042aaceb74bbc4943ddff2323ee955966048c965aab122e91258f8ee6c927073d849526559672b1dc9286cc5cff59837a45570742b4d8eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x4401000810000004000000000000000000, 0x4446c544044440004000000000000000) :=
  checkBlock 10 9 19 0x55b4c21eab4bb3c559663cd8e43d820b9799831f46da70123ab1069be626678791c46593b83b846959962d90c19680bed3839f2a33a90700fe4b3cade96a3448c120ed3588879b6a367831dd2d309359962c18084fb846989f599135fa8db211f40566c12442cdb258b1c0ab9789158d2e0e2ccb160858b04b78087f6cb4cdf170b97c86d8a393825c7b24e7e7cbcda677aacb97b8db1035b834c0d7ea32e59e045ddee9699e6ab1a607b7996c79a4d82b322e1d3035b972898b75983ca4c7b1d31d609f2a31e61a6b92fcf92cd46f70ab4b87b0632fa4ce126c6951b3d120a38dbdc2ae5ef344c0f369946895597e5b869adcf35988eacc5ba8d831f17e1de699b5564d8449e6e91ed1b28d6669079a4b310f6c15186d25e79a24cf559dc3ccb7699135988bcd479adc60b4d469380881b3c45c89b863612f44a8da6ab0709fc9336881b84d365946b36ca2c1d417ceb071ed721b474c741b64d3f8eab944844ae4798f344e6223a5c99d2d919dc799275c95622d6e938085fcc51d1319aacc3fae5ee1b41e49ab32e4a31def71fc1565c9dcea0f33dacca32ad2701638e116e4f5c28e9464d0678790f22cda12f339956e3f889c75468907f0f6db939273bc895993ef70f30b7799b731474ee49c79acc79add270160818f352a93622497c8ccb05f9ee4a44c4dc2ab04fa8e7226c1ee4ac72a8bf0573ca7c3db1c0f70336a2dc2b36ca640a389ce49959836b2d82264c177848c449332d6e2acb718293364cb69865a65113066a36c31d3232d8313708305a61c2a325d9e49c51b84d3049b4e6224dc2c19e9344893d699d4639a60f72cb2c934758248ac4699963dc49b8425d96d35583f9ec33cf2a32067ba1e49b2d66d9958494f36388f9ee67c9cd3519341c3113d88d9eccf5188dc8c51e06cf34d96d92060db1340d161231f40e360a5a8e4659c7d3d69adc475a61e67f34d8e23eb723d22b10d380a7a58870934b1888494aa959c258936060aa4d0f969ac596c132838b4c1231b69880b4d56e91ec9928c40447ccef34b9326984cc7d0f33c0fe3d939c27b51acc0e98fc0cb33d843e269345845c0c45a4da6b70d39893d09f699665b8f859b845588821e7b678b67b99e0638434cda3991d27cb12dcac1542cd0333ade3a33dc27b038c4cd35185b9a74597881c9e3a70a2d26c144821f1f749969703a511779ee46c73cc25e3e0ce9179996d30558d340de691364ce65ac43e5e648e06b70a379a3677827b1d384b24d12634dc28e92e8923ab18f888bcc28e1ecb24d9e34cf380b0536a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x400401000810000004000000000000000000, 0x404446c544044440004000000000000000) :=
  checkBlock 10 9 20 0x75b3c8daccb910f42ac45983dd96b33f88558c2409b44bfd6621433e0247dd28955a2c0ab38acc9b36dd236c7ba1eab3a41c5566d65a9c3a50344875cc45bba62a236bf2ac75a06b76782062a455725f96e7f22a368775b84d455725fa4e122247f1123f833e4b0349afc1d31522526b90854497e4981a4ee5fa4c1dc80824e2a8fcee2e5fa1a24e22368921ecf70aac758e91d2cf47d018b889126eb7c8930cf98a2606b745855cac27d97032568185fc0d6e13192c0d2b8fa4c75a3646e2f0101571b44cad019385fcadc2f74c81c65a5b24a67c0c36d02cb03498e4e3f9c2790693d8cb388fe6d087be6268d8494f68d99424b1f3ca6e06b753a8c8b828e2f1f46d560a392a369b5992145d6e196b312b97996ab7b87b02771b8ac5d093dd0a8fa061ee7fc5596b3117989d21332145e0281adcfe1970926406f97a64da7cbbc7c892c05de8bbac4c8f9428f208595c249951ae47ca2e26606b7498458f749a3ce90dacb0ab27d9674946b31178f92981add4e197250e91b4fe4042573b59a2ae92dc1f2cb2de7b094950a6f04fb2cb73fa9d62d31ee40d4e0f6077779a66d26d26ab2e4698b94994ea32c65e2e44cc7c26d563d97e0eb4d8ca674ac7b59a4c2cd265192981a9cb192855b4c9b101599fc3bd56518ef5993693101919a6a7029dde0b38ba1626d337ac5d2c708949874b6cd38a840ce2936781967f95bdc1d73d2c8e236a4e12224cf0cf44a5622f135f9a60bf3f8f6591159591220669c94891b7011ea1271089959d2699b4be9326d160f69b07f949a693024da665cf65681bdc44e2f014c844c4c74bac22a809dcfed323e28d9ef9043cee5fc940a33b9ee4b1f4999f035b84cbdc28cc77fa6d2b10942a3e23f2517f17809ee0ff45c55967f098a162a8f846e2a80c5ccb08ac5d0ab71ed1621f431c2f711742c0532890819ee6d3acc7575324ae2e2871f848c704dc3d032fc9a639ec2de060de4ca6cab294064a137250db8ac5dd29359840d0325034d0ae98b88fc0c9cc3c69a06c70b35b863c95a680c5c31d0309268eb089759a6e9404da6f5880a38d9c5665b936ff34c5b9130de3d96d2559a564d84fbdda71f044c3e460898fa2cc70b744a56a38984be7b2b69a4c34e564a53633c28c7a19e3d3d916e1116b723e9b448d319f2b01ee62792049a146ff94a6e4b03036a1da646dfe7b8f7226d30fe81495f221c4dbfc9f33c989032581b2d4ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x40000401000810000004000040000000000000, 0x40404446c544044440004000000000000000) :=
  checkBlock 9 8 16 0x2ac224b155b4e0e59a141628569adc18e9f8acc40eb44a7d6e6783fb1cb7304214d25b8eb48b4d62e919634d6e5f982196f70eb60a4d661a713588f91a69307f49accb719660ac4de1decb19679c541de7555966f798c2434cb615cf9498f60937c8f64b5f9221032b9f28920649afc67a456e3482fe6a4322e6c8772bb3c0cf34a3e3608f95bdc9fc7de61d6cf8896e750d3978698e25f79a2234d6e9306f79a222447c9c424cbed351869cbcf9154915ba25560cb7796f3d0c1778fe559315ba244999e3a5de699a46c8cb082d93f97e1a50907f79b1d267b59a2c13f31699b218e6c9ed6613f1f5b844adcab0bf1273dc1c77ba566c7364aa32c5b96660cf4bf16729131558779a73d59bde12991a61b271658609d515989de0e2f3306024443f879658f6518ef34d32b31f277adc13e3dacdde799f2c10f9798c7779963f9a60f369b1cf91a645bbd82419e86cb4c6cce4558698aa20aadb2712c42ccb19c858bcd824c865ac42c64ec13f863aadde24623ef35893ec1265a73d0ea265155980c6413a9ed833195881b4c1231b74869a7cb165916b3264a309345831b2c8b69adc16c8b32ce9a2879a068b32c5b9969f98b042b8d36596e4caad12a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x40000401000810000004000000400000000000, 0x40404446c544044440004040000000000000) :=
  checkBlock 8 8 17 0x1a50ab32e41727f90b4c69b1c21446dd69155966cf1e67586959b644bc1bd56e969a0606f31a4434e62a30519a6b714688acd3e7f8a81de8926d565ba44428915b8fea367824546d36cc5c10ab727ac1518a307595b4cef1f24fae4bf7bc24224ea19ef903fb3e4e7b26d7e03bb3dd6c11035f88933d3684922a35b87f90c3bcd26c96e3bcb72bb3c364e2698912b836482710d36ca44f6751e61d26969a4e1d6b73ce42226b71d2d33662e3ac2463e67ba4b777a255606f34a6c11110160bcc82489ecf92d81e6c120c55967f1035bb3c2fc4f5e67b3f95632da6d9069b2c7a4282a9227f3bcf61f2855b8214d297364d32dd568959a2c5b8b7609565c82de263d51831d56609dc2895415d464f9a6b980844aac9f15659b1c5f86595d72a37b8551a634d16b328db299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x40000401000810000004000000004000000000, 0x40404446c544044440004040400000000000) :=
  checkBlock 9 8 17 0x10306cb1cb2136d9404f2ab034cf69b12e6931e020f6696c99eb30c73d8d2b10c1319a65b83ac915bbe46959848b4cc716e2ddd269c544283498d46cf09192b655621421433d0aab23cc60eed35ba44c1588b70f959a14b1262c116634d62c7364df171d60f6b9304b712b8a92b6096e0f2b9304ee3057e9351898898bcd825ca22028a8d0a889edee929fc09b8a964fe24a7b136c163a4d660f34da5c3ce56d30b789bacc70b3489f20ff60b4d8e81c94599d62456e65ae563090eb5596e5982ce02eb1fd820aa3bc092bbd07919ed366759a4c7f2e58e0ee5fc7c59bdc2065f2b8839fcf60f73144859121b2a14898081fecb3f95deeb9519b299065b066234cef0cb69ac43ab064a28cc1048c95667f1f2b731c183312c922d30f631d56305a66dbbc3c863b4c7f09155a3ccb92863bbe2231c779e582419e879364222ef3db1c9112547932d30929fd8e0f67f34d961fd461e532b30494aa7b4b9a648ac40b23c9fca3799de27b099283ccfe779ee62c195848bcca307b959df11146990659e67f2dcef34e62c106951859c6cab488fee94491b34c0754bc9522b103cd1b3caad2e4f58e7b0d355b2ca32641331f81adc5187b3ccfe0af3144879cf45198f313cb0536a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x40000401000810000004000000000000000000, 0x40404446c544044440004040404000000000) :=
  checkBlock 9 8 17 0x34c2ad22cf18e1829b41d6631d73010f94898e0ce591c566d90d351848aacb30d398922a330512042a8e0f490d3122b30a348a253ee98a8ab24e236bf3f8915ba8cc16789f069aacbf38a4a0f2b317eab48a8db210acf0fe2ad8e1a67f10a7348ba5620ab44982d3182638c71727f69c542ad22cf0d359b642159e11ec710ad35c87f17242b1c55907699369174982b137c5c222c734ccb5996e4543badcb91d6c10e21e7155993e5cb1d260f942aacb90d379b1dee16ec131cd3079cada660a145b8856998eb958c241e68195dd60c67108a9c626930710bf98a4c9b16b04911ec3acd3978cf48adc0ee7f2b9f21131f40515498751f3154056eb9518710899c5d67707cb4de651a22f70e20eeb71ed461c43bba42fa8cb70de8569a2451b3c79811294914be712dc3ad6eb951844cbc2263ea32dda6935584f4f6439f27f095bcd8e930699ecb6305270133c1f2d33782dd56d328c913d9268959a2c0d345aacea09b498fec73c8b710a891fc3ce02c70790f2b32fe4ad92a860adcb3166f74a6121a72f05b95d468903fcfea32bbdc0b79095d4669c049f5ca644c8f91034da44935b8488917496ccb07ca2ca324512b707bb2cb77c8389fd3eb309174ac5a607cbcce291146698a332dee21c3ddf23d9fc3da8de6b32c5b206ccae4a97a648f2021156caac404d93cace4e2c5a6f326ce9638ef1361a68926c7b98a8c819159583dacdde27c42526751268b699034db1d82a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x4000000401000810000004000040000000000000, 0x4040404446c544044440004000000000000000) :=
  checkBlock 9 7 16 0x1d69319631d26ab0888c1659ec9f7b81fcf64f96ec149acc25cc78883bdd69f077bae2269adc9360ac47c8d34983ad8279996935996e0ef2dcf71132c658b32dcc777832d3e49cadd6c1589bc33c7f3d8e149834e3e4497e93404cf1f25f6096e1b675c440d2db31a8cd33ccb70ef2dcea6c83ba8c69adc7c8d28544d3c3be22147112152709558d91c2cb2dca3304658519b2cb709a433db21c2d93f867b847f2dd267b59a2c34d665b842926659b65598c79adc22493558659ad66d3069a4d5659b1c518d32dd2609f3fa8d96c1988b30d3559823cd665bcc4156ef2de266d9a6304b365c7c12b3f92cf624d564f97e304ef0db779ec9f34d66f784845acc27d12d30f6c7222498935593e5f84495c1ed829327d66f71236385fcadee899120931e9ec9f22566d970a640b131b65e65196e25ca3098acd967f3bcb79c87bb2cdb46cf30c784831cf6b332d624f9fc44d566d86347bbc3dade2205bc24aeb30b797b4c1ed66c73653216ea3058c3cef5b8fe79acc0de895893ed30fe4d5e65b9de4242de127b12387a36b127d67110cf79a1e8987cc4c67bcd6e4ac8fbccf969a4c4f867c3cf79a83de567cbcc9f3f82127579ac489be49f69b2d82a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x4000000401000810000004000000000000000000, 0x4040404446c544044440004040000000000000) :=
  checkBlock 9 8 17 0x6c9a431d56069a6cf67f31d66e12142fc07b3fb6d825fbdc3dc63c54eb5c97e17ef74558293518f300fec18fb6e220453fb6cf365bdc79836cce7f1028507f2c9bd829359897059bbc9b2de2291026ce64b9ee5e7996ec11e61feb377840b056e2dcb30b789bac492e49169a156309049acd820e126d6679639b22dcfe23ec112b608f2e10753f96eb90449267b608934443c91259b65c224c34e566d9dc7f5c8f5462cca30a359bdc9a86d9ecfe5b87b2cc891fda60f6b363ae4d942a641ecfe2cdc234cc703bcd29731d564246959c944d9c22127f1eee15996f11264f234c479465b99e59c940ef4ba3d56599465bc45221c27b07f26cc795bcc1113dc8d66ef60828d2270b64b707f69946cb0b38487fa8cd331dc228c34d1ed948c944d832d66e1518fe99091c3cd33398e1ed4606759c3cd31c2a3113709e64db1d260e6519c32b65b047a18f2f21e24da628dc211b3dde67f12f849c2a343cf613669cbd8e5983ccff1f0f33f9a63cb2df2c18aa9c25d9e49db21b2ab0e16caccdb8d831d56d96985b982a309f11f6d996c12fd46384d30e16d99cbf55bde123fc384f6cf1fc67be4c71c2384773d99e65b04225f2b708995dc21b2e1222ef2dd9e244ea1a634cee3d1a4d921512ab04da14cb4396e09132cf6f7454fe0fe7b679110ab3d96e9130460b2c34a15123e423f3f79a1e7b11b7bb8455b4db2b345865a2c1a72995a8c69a1436d465993ec10519a73b3bc042255610a891fd4663855b1c70a8cae1a634d46772153ef709f59844aac22d56b370b65325d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x401000810000004000000000000000000, 0x404040404446c544044440004000000000000000) :=
  checkBlock 7 8 12 0x69adc4bd123ac489ec695f8f3112d3049bce8669cad560d28916ebf07f384f669cad668b16e28ccb0b351c4512444364f67128c4fb4e56a70d21a6ab0f6a71bde683820e932aaccab4c8a716317063c8d666d9461327b29c9f69c7c29d261b679cd446d4e45b4e3f2960c046988ab4cc159848b4cc7305620cb67a2a80accc145827e3eb7405320d38d9a49f196b728a4fb04206b38d93565ac54ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x401000801000014400000000000000000, 0x4446c554044440000000000000000000) :=
  checkBlock 10 8 20 0x212db3cd1d1960fecb23aa379873212a36dabc77a063bd034d826c8333955096dadc32cda518735785bc265ab30f332cda1b70f40c1673b25b4d6e07f6d996730db39a6d5e0ef5ba06738e76d99c16f0345e3b2d51cc42cdc2081a6d6e5199e3b0d081a0cce08999db67357820d6edb2bcd33fae42bdb6439662be1a0d33f936b7089599b6e72843fabcaa0fed326c44cf328d6f0d051934d6b38e8db3ac106676d9a641c124ea3f90e7745adc44acc3cdd61cc3cc0f3898cc8e7319c632499489a247f6d966af5cc045c8b328caf07fc0d46677081ec7fc0c9a67405110f6a10da27d4663acc958989cc6f658809cc891bd3659abc2cc39abc92b9798424611e412c832f8831c2894d99c8484ac89a292e3e7f26832a025f5093165a8c1233fa8c6f2cc124c25186f3f98e860733295602af0a12bce63389f21cfeb96dbdc3a836acc32cdaef236e770891b2caf39c4d832cda9b43844d0e1de87659b5665792c32cb32a8da21e368fe63b2cd3309bc1fd0640d3659adec20e60924d3387357a6c23e9b81adc1033986b69a1cdab34486d081b4c10e4d954a2cb0958c4dab38e857966551b5c3619284d9dccb0cb478515996e0eb819b5131d06d5987f65b861a0e7599363ad5e8e95602b10735783fb2d03213113d909036a249b42497030d339848e3b1f369d61a707224fecb4050e20226e3a84c95fe23687d2d17045c1ccb439463fc7c3bd039e97228d13091422068984859c7d7311044bbcfe5196640c43d162c4dab343bfdce1fe8f9cc23e89269fc1ecdab32e415473958258aa731ed1ea11162e42835f23e89bbce7ab99c19d728f398f21127318c17cacfeaf6d82bd162bdb677c4c3fa8cd304b9890e092832a9942c62639da65190643c1c069c5c5e612068719c96018924aa67418d689041c5e464262204d3c99c8b1b4878186757a6d6ebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x401000801000004600000000000000000, 0x4446c554044450000000000000000000) :=
  checkBlock 9 8 16 0x32c8d96e65c4db625663c24226db2dcb6f9089c25b65bba5e6af028c24f957996508e70af79943091077096e6d9e6622dc50d5edb32dd2a305cbfcf208b8c5727c9d2651e56eb312b798eb83824a5f3dcac3ad5f0732d665183facc81abc0fef35995f071dd6e04914439da7074ac96a301d56e6dd052b9ea0eaf0d637881adce73ccf627a88b84f39586b1be0e4ad0707f9eadccb94ace3e074cadce0bb091e6b96dabc3e4f210f2f95ee79586b1bc7183acc093091e52b9e88b9e4e983a8e2a93107598f3057a4e0eb328cf2475d21d26511323ef346d723a43a6371311d89bcca33f926af26db60e2b305b24c5e0eb2da4c6b598ee11c7f24d5e135367909b8eba420e5b0eb2da4cf20aedb3cc3aa4d5eb95bc0426f2940c92495f20e641d272b40d5e34ccb07b328d70f1b5660c6651727722624cfe3c8ee44c89c3e36af6d81de1f0303b8ea3292626206771d49320e1e0af1324cfeaf5baec79847e7ef33b8495f20fe635caed4239c0f263a1b6ccb0939493d7c88fb6c935cbcc24c74b6ccb00ecdf2b36cf22571d749f2f3229fc1e4e9a183faed26418792e436ceeb713d6d8decb81c3c1fcc6499258184d98cf324cf216f2543487b2cf37c91713695c7493748f311b6dc046f037cad96750f3328deb75cbad5e0bb1f0617c9d2a10921e6f921ae995a0e93093388fe10d959c47f7c871475d218c5f3cabc20cae1c47957a6d46cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x1401000801000004400080000000000000, 0x4446c554044450200000000000000000) :=
  checkBlock 8 7 15 0x26df244bac22662f308973acc0e2db578879fcaf5986daccaf07f59936b744c7c16e89698b31b659abcd304d65ef339cb326d5e932d8579d4a163849abc73840cc45b57b6cd31f22dd423a5022dd112bd12b33fc54044cae7a9379824cff430c6f3225b611e063a196d5e63b6d72f72361ce5b96cc781843d272b2ddd61df2f166e72dda6057cbdd72b0b78fc0c2cdce5b8b775bbd122bc36a6c2dcfe1272b63849c0cf739df2d39285b936d324ceb0b7699d68f9368aa04879d62dcea8aa25d2b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x1401000801000004400001000000000000, 0x4446c554044450200080000000000000) :=
  checkBlock 9 9 20 0x6986d92546e70f951849d46516d96eaf08357a4c8f82265b57d0cef6d87f1069b5baec10626ceb49a7d6e2ec26c799365b1366db1d265d9cc16eeb16ebb9b9d44ad262267311f7b83e6af2b47d1b8a96db675831cad767f5782ecd32596c20d5e4dbcc699115d9d6e705dc4cd339879b1cbb34cfe932261066d3ac938184dbaddeb7589042dd460a37cb6dee3ad262568f12b2d9fc89adce75da8424c40cef24b9c2f8fe4ac88c7cce7593edb3854601fe565b79a7c2eddee70733f88139d461fc732d926db5785d86d8fc0c5d857c4c878fb6c5d9362bd0620546ef5ba24819263dc4ad123dd3693578eb206359d6a312f94aedce23e5da8c7b9764485dcb5153f92d38abc12673d154624cab87f44947151277990f5191ef72ed5e816d879a26db1d6253033ad369311347d039ea5abb11f6d93628caf5d8ef40ceb94851b6c57aec6b26d02895bcc4257295786dc7c7fadd3612b51a7c4ae860b72b49a06398249b4a151b6dee11b40d5e12703509a73d08f7c828eeb96cac65578a14b546db147279a61ad36b75d89588dc8cb74d98f030e61ff2b3bcfe4da1ebb1ce1fd76639367f9035b8959fcb726d26d358c940fea327c2bdb64dadc9886b26d6e51a051207f31d3ef318e0f3399272b224fedb0897381149a7f6d926a30a326d12b78a8830e74bb4c9316e283034d9271f45562e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x1401000801000004400000000000000000, 0x4446c554044450200081000000000000) :=
  checkBlock 9 9 18 0x24b0344c40d46112af2cdd6e7047c0e7a226819673d75891bad0f4dadc05b17c0d6e7380eaaf898a3818bc57acdb6166e1146579661c2af27ca33ab6e5627cee0e2af05b1b606b74d80f6a377c4d1b166e12e4017ce24981a2ea33d8369470346d36b744c7c15e2ddd2510ef22f1b34dce5b9254613d51c9db60d6b738413d41c7caf26b6d6627c1033d89b9c1de4d519178d936b7448e7027cea27c92f95195e63c4c11e9f5c871081899179596c7f578ff51b6d27150519fc34eae939589f02dcad2703166d316725708a1262509d4931260932d9d5463fabc1ec513f926578204ff438aacc478935798e19566b96dbdc40859c7d7292875a4c7f3b82ce1eeb34d1b9e8eb40c40e62af2e440d2eb34487787f8fcf424cc48a9153b8fe3aabc1cd1e3f85b3aa848f95e7783f9243fae62ab36d824a8c3f9034d9025099c6b1d42bca3778ef40e62895baec1debb3acb38885dc0c1cc6d3dc4ceb49875093249b56e16f130bb0dab78fc0c5d881aedce75833aeceb2cd6eef4481fe972dcf6d31265baec0af49c0e465ba6e4a073acceb2499424a96c0e3e9b16e5783d92566126b72bdd626cd309b8bcb63e8aa25d2b10d35b9354ade618e496d9154a43f9dd2636dee45440b6ce70e7a1926b31ce0fe51c54f76d9d6af0db8aadc147155bcb5124a434dc20e1ae9d5b6f72061f2756d96ebb01fd272b2dda657576b19281dd265dd147b89f1316dbdc0f792cadb6bb5794275039cad262569f07528abdb65bc5409293024a4db6735792e895c81fcee7507357836e824951a245196614628d5edb289420ee494080a3a1c7656db2dce74981cd465992513150289032b15e89498959129321da6206739cc9359ac5d245 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x401000801000004400080000000000000, 0x104446c554044450200000000000000000) :=
  checkBlock 9 9 16 0x21e9b0936d87f79c355e61204678938e165c1c0e2cf16cc23ccdb49a6d5e41c32e1e3f98e93599e4b113b589b62530387a2a103589b624d665b70881a6c1265b79879cad036588a935b6af057a4e3e196ef36e2ab398881a6c1fde621e9326db6af126b311f699038e8d370ac61a8900f2db65a263e126db3cd9e19ef340cd35b9662042de3ed324cb311218eff659a71d58ba424d966d818e9379c1d5e0db8a9fd6632c10f49b6cf326abc1fdb65ba5a49acc0f357cad960e649abdb66981fe3f3b43cb7599e512b90eb73826cc249bddb620f2959875ca56e0f76da061c56650a4c3ae063ad5ecf0933687b9b47f0aaaf65832caa7f1032d9b5a61b40da9b2dc82d323a0da9b2bc8f20b2cc240ac5f20ef290759dd6e6d8b74dc044187f43d5ecf09b8e8476563b9365540ac5d219e1ee9f2bd26699d6411ee7918e0eb7ca84fe1b6f73c9d475a1a6991b07524e6eaf0caa1286796dc05732506d1d28981816f0759936896986d9a67923657a1e6382bd1b599fd0f31db669ae44982048959b6cd339cfe63ba62a112b70b373b4c2ce3626c1fccab9224448b33fa1ee957b6e021d620d6ea1043d3626d26371d27f6d81d29b8d98c8324cb775abd9e0d336c0c4b5d70d2cc69847bae1a612040f739a29c26988fd160289166698930932bccf44bacd38eba56317 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x401000801000004400000000000000000, 0x104446c554044450200080000000000000) :=
  checkBlock 9 10 17 0x4c495826d272b6798e1b44d8da9358c741969b6d8a0a56db57847536b75da024ad1f0674d84daeddeb731e5279049cfd6226dd65082dd773d09357bdce7057b6c9f2de7b1f043aec93369eeb104fa4cdb2dcda9b8e823deedb0cb67a8c34e7e1a6cb9cac5c2f901a6b133e535d958808555ba4c4759643d5ecf10f8eac536e908e9e5d27c86998f455c841d46e93e41b6af33ae4ea07f59b4c3a5b65babc98816edba0c75d2a34481cf2b599b6790af599a68798eb9107518498fea3698d35b895a8c1ce56af1dc1471d95a4c896dba62a23e7f0fe2dd12b310f089ba479319fc8924d5e59b6e022e501272051cee730d44818cee3c877878e6af284eb5cb6c0eeaf3c90d7c849abd12b75d8256eb33a4c24d727caec1cdd69f080ae4e90fe736d840572db0dba29cd7613531cac19e56db40c95bad26af10d7c81d63b2b41dd24b41cd2657c341b7418eba512a3678081195774586a240b79692657d161af918ee95884991f23e0feb739ceb83aed5e6388fcc44e66270c1cc7518808759b66367a3eaf2ecb74d9e417667a6d1f8e80ceaf4451f5db6c0be9351841c1c8dbaca336d5ecf86a028904996e69d863a15ecf1d6bb17623a70cad2640ac61af90eb08fb6cfeaf26ca3988126af8ab6c3aca357b3c69ac4126db57946890b72d95e9b8eba4c317 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x4401000801000014000000000000000000, 0x4446c554044440400000000000000000) :=
  checkBlock 9 8 17 0xf67f51b6cb125e58adc6d893b6dee0453fb6c9f8f81fd3f015b8b7589dc5397658b2c0a731a250120607f5fa255e112491fdee8094e9b798498fe1363f88b4127d1280abc126f72ed0126843cce9321427ccaaf44acdb6137372cc26cce1032b99d06206675fa2426e7aa70ca8393640caf09340cce8311512bb0839793f015b95481859afdee8082fe6a49bdd014d84fa8caf077984f23d8cb598935793ef713d9a8933daedb62069b1e6146774fa5f0113d8993d81880c95072b81e5069397aed6f311ee12665acc32c93439fd62798f7057cfd038f851cdcb37ba02f30c20cb7bc3c7a1d681a1cb32060f526bf36ac53640475a069b11675a06b3059cf47726a0279166459465d8bb49851bcd36818ee83087a2e268183f93e020892699c851666d58afd6f1d02fd76630b349a2213f2b7bc9c2ce027bbbdb6798bf27a43966888b306d99cba8328c19d46499b645afe8289041974ee07f28cba8313d1220c8b28c8e9fc51a4d7f015bae40f933abdb68199620eaf1166d0791ec9a41b1d661270305f9064d3f8dadb0939591d27cdab344849c4c48d8f030b395881995971f53824cda63c0c126c71ce3e81acc40cde10737b1c7f49b2d62e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x4401000801000004000000000000000000, 0x4446c554044450400000000000000000) :=
  checkBlock 10 10 17 0x51bdcbf26c1f2bf579724d8af70a4c870e14083add27ca055e5cb3c7c8e15c946698da07f51972db7ba02106af1c2a31b59e9f049a6c34deef93a63a70ac47c874984709e55e0db70abcd35c840b6c2cda63cd038e83faccd35cadc2de062dda61a74559b851204da4de6112936dabdee081adc8a1372b46d02af67821e3d4dc7416ed32071d26824e0669c7d1b70a2432cd34749ae95882ce1edb172e10b96dbdc3ac75be4b957b3c1d29b59859ae56e67c0424d3634c49da66d7c89b74ac64a6f1a628cd35b8e96d84d946db34cc22cc3a4f6d326c13eaf59a26e136d122cc6f2248e863c7cf6db80851a24519ec0a330d052735222ef2020eeaf44adcf95d841a7c16e798790648c936d9351031b246b720dd6af1d2262652fd122243e4f241abd1f12357a7c8397e9330a8d9e03faeda65f8b643c8fb4c1b672eb37a24544ef5d99e759a6f90759bcd37c9123add31d0f9599a6e158c5c07f51841d7244d12819f2b370c7d265d80f3412fd725103cae67a5facc83abc34c9b2683cd5ee98e91340cd307f1b49a81acdc289206083449755ebb0b23a52f049afc7951ae4a257c056e11d8dbcc206ef1fc81b849a0e122870c45364d5b8bf49996a32ecb90c63f8f3378e111b70c0d6eaf67a2c0815bcf425d02cf1038eac44056e58994409261264ad03276780f6854450340cf56e799c84292640adccf0d365849c9d23759e6b105bc4cf3ab8d36595f1d0cb89b849e927679261672723a11d42cbdeed358832e7b1370cac588b142869ac4cf65867b2cd370995f27482dc9a8084bb3cb740824d0f1d58849d1d49a22cf1e6b70519e681cf56e09f759e73167a04f339067bce5a135021d6879eecb24caf5880e29332cda24d9e512dc07b4995165964dab18e891b2dc2f9036879a1602516796e23e590b66d11f43c7562e94d826cab1140ca3033995464d828cf66575b3c9327c81a3e4088b6783fc7e2e067a8d0f3c9a62d49b844d9661ec6f3980ef2de26853dbac9b2cc4da5c13e9375936d31689b3cc9396f03214af1d61b5365bba63a1666985ba6e06672bc2da4c8570ac512a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x400401000801000004000040000000000000, 0x404446c554044440400000000000000000) :=
  checkBlock 9 9 19 0x8db9cb109950be40934c9bd4e212f37b89367853849a644acdea72c5e691cf5f232c0934ccad4e58bcd8e143256dc9c799b612b79a9c3ae567c8eb79ac4db4987bac413e7f538eb3dd62f931cdb6590a9b24a33d466db842ee261268975828d4ef309b4c962eb7c88b08b3db3c50aedb6b701cd4ee769936089258e6a310a08f49c9442be40fd267569a9d3e1d3093fc931966f29c8190353a2e8909b92b8409f849272b12324e7e27f2324e07257c8424c32b1271729dd2d358892c0c02c9ee7a4dc2479819f31f0eabb29c3d9090d31ec821ecb3257c8d374ac56e5b051b9d4e509010bf0892f974e145a8c4da9d260e6a312b1269b928d380a9ce14f826cc2458e9679125d5b9c408b5d9263a59e5d081b4d265da656e049a6d061f2cb40c93165a62bc94e9081c25123ac69c5cc7749bc1372b81881a4c9b2ed7e1e681a132b6982ca6c658ff499760d536d31764d87769afe4a80a6562079a65ce589fcb716c48d3e32d321037cb2c24dd6496065b58a6c849f2424990459644192be67a4a4494a29f126b103ce133d7ca665624af910392ac536d353a1c40d2b9397e0f3499bc79a9d3e2529322e47c4dc3d010ceeb499bdb62241d2895ba2cba05bc0e7b09095c9526f7708e9136257094482ddd71708984cb4cb749bc06f9ece4b20eb5b9bd12a7588509cf2709f8fb4c1ee5398ef3176d307949b867a384438ded358cacb7103709035b8e6890e77096e0f795b84b7498495a67b214698b742a1c0f6e163a4d625dafc1ee699ed6222de65b8bf162ff125589bcb7818894290f0eb43cce6f2dc5d98ebf49a6d32b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x400401000801000004000000400000000000, 0x404446c554044440400040000000000000) :=
  checkBlock 9 7 18 0x6d839e06932dc1370f4996edb57898ca427cfe4d9c240d6f1f59a2426c4db6c36e4eb34996ee91c26982ce1e7f2ddb613edb385eeb90518a35ba07430eed33857236cd37484fdb6af40d120a1abc87acdb6739a6e93e62a172db34c22662b75d8b7049b6e56b91b6142eb36d6e5d9364adc331093578b775936e96786d96669946b92362cc9b3f98ee980c5c81824dc2af1eea12ec5dae5b601bde65b4d9a73d2e53e16e51996932ec40d3e01ec9baba4cb7035b9ce1035dadce116e50a1db73d0af27cfe05b3da4ca1b6cd35bae63e09b57841add12db34c31e4e18ef350db6738a1b6d6f15024e86af6daedd309166256af2fc659e6b309eafd5e508284e31f93b6cd30f98a844c7d66e1498203179398c448256932f9c47f384eb5fa8cbb1121c28949abc9b67869a0247c93819f2bf075a15121d7170f98a9d2db67a065da6c418716797607137b3d360eb6d8eb819bd12af05b3f87cafd2623675afc4050a49c5c28e3f0344acd6e8b0bf5b83f9a6f31035bc4e7a26cd32de622dc2bca3959668bcc463881add0e18f4159cf4146772fd6e958fe708698ff2b65ae443d6665a0640cb341851cacb320659a2c40cce9b5fa263e34c518fe28cb34d8b969bcc2cd0e34cb349b85ee22e959a67f10344adc9b5d826c89a1d140ff3f89a3634dcf170bf75b1e0299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x400401000801000004000000004000000000, 0x404446c554044440400040400000000000) :=
  checkBlock 10 8 18 0x24b0f19e285d24ca4aa30bb5f8bf518455d32b3e55e1294c656a14042ed5e2fcbb28ccb499fee74c87cafc658a1498733b912a325628e6210995c55d24497e1ee791bc7cafd26af6d8495f2bf050ba6565fa8c22e7949abd9e7f0eb5380ee5fa4d72a34cb4c4c55e39c5fbdd32044abcdecb36ca367b84799b64043acf21d66f6d976af0f2a33b881abc708e938546539e5121f2819b71f19f25133015fadc678cf1d6f95f875b3ce701bd4f3d4c89367962f30a70eb53bce7a5cbe46580df0995a65e6c711649546112810f93a64a45a4d5edb9383c88924d02af0de0f2af49b3c3e54e99049bce5643e4a80ac53612624e2e63a8c28dce87b2c11281063c5d0f37a4d5e1266151b6dc21015dc4c1e512eb12779899136a72c4cf75be445850a0e1e224bf26dd611457a2d46db5bcdc4786317e30a3c89084bdd1ee13a55e1141e6e7958815fabc1447553b4c9b05fc25ee5c8224cf1f4ac44bdd5e4d90f2722471f39c8f9ec0c23f039e9f211ef91e656d353b8526109819d693126f306324c6f308812ac9501011f4753a129381887a072365b845f8814d86110a5f9bd2602073d20be4de74a154ed358880c6c2c4ee5fb4c4249b928a31029b2fe3e0759eb854e146815d807b49a16af09049a14bb84c9563030ab88553cf4b9819e613d91bac40849a15630392be42067a15f1722e0251823d5e811d576db5b96c08974c54bb3f81c27f92bdce915ebb226124c4e905b5787f43e3e893787598c216122142167a1657e7f03d9e4de9b2880f6bf3f9370940b6c1ef3da282ac94fe14f3912392c24b963b85262fc3e54e4d97e07f9ea9c933c8a346d12e114e13d2da4d0a0a72ccf4893f946815b87096e939a65dd0c44840cce93112a75bc3c202891e6525dbac17e893d8d64ac9b2ecf240a8c8092b2fdc269936c74c82fc9b8799c4cb1c2667a83053a5cb274a043ccb78490f4c9d61bce12dd4e2660214e37c9dd2890935f925404e93784cbacc60def90bf37b1ce93ada623e1bd124ccf5015ba1562b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x400401000801000004000000000040000000, 0x404446c554044440400040404000000000) :=
  checkBlock 10 9 17 0x9f1ceaf16e0d3439856239c24d7edb2dcb157c242bd26206b14d85d85958a1da606743c0d6e990f784815ef38494f3d3a5620db45924e90618184dc957674a0481ac56e1021ee81c2432cc2a77ccf44993e3dd021270358a2432e3eb97089f093709365babc5b870abcb76d8385b6af2de4a6f081add3e126f312624dc2db2dd5e0af4d895b4c24c9b33adcf381cf563090f770870a25ce3dc1273d9589f899ced32edf20e737b84b1095b4e7a91823da73d225ce930589371f9eade06a7ab96c1c2cb7c9361258f91349526b739c226b79ebe5175984ca86b733c127a0a2d6eb9045c7cbb2c68253c4c0cf44a9dc24dcc44f526132b91332909b3c932a7132bb5b85cabd9f258189287bb85024d85fc944557ee126d2640c81b3d131173caed6eaf092c7d267b976b36dc3c08b95a9d9e24a8bacc1bd9e4c8e958867c950149996a793829d3f29404256af49b6c1d2af92b3c1e6930dee995a02b14d8032e8f259ebe53e3e4496532b45dcea709332e122132b74ac50169826e0609340cf54e102af1f27926c995d8f967c9433cee226db57ba417e9959c056eeb19e2ec5dadccf818939c32b0bb5b8e2709dc40a6db647c939c2f72eccf7c85ba06699d42dcd35c9d3151125fb3c26d6ebb8b8388f9709d4678af10f5c95edb0b944c0cea7cadc34e4a0db929c4d3288b922444abcbf1dcea11292b3cb970a4d1638470a252b0709d44064e70a4c9b3cb3c4d879819f2b75392517ee10895fadc6582571f3bae52653b4c3ddc20bf49adce18b83ddc25bcf42047b49afdf33720219d125dacd32a31014c8b3166bf3a5626d83dcf2af4d83dd32a329c13329032d0e49ca657099e86f74ac5a6212db12530932b92cc21ecb5cc5413f03848f21673d26d32a7048e4a619c8d3126b30c240abe124c453b4cb34c824d46db15e6f166995cbdc20665c4d3284ac5c2c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x400401000801000004000000000000000000, 0x404446c554044440400040404040000000) :=
  checkBlock 9 10 16 0xd373a4e3e3acdb2ec9367cac4ad72146db74c5501049a8d72bf0384f2a35c9d2890d32a85db6c42c0cd38f8495c24b8e149b6c1a6f73f8db49a7e560aab33842cd62974482edb6811036d9ce932c4b70b1428e3252e57e0709d6565fc95152241a715224bb95ba48b0907f6d99617e196b93f8e275509360e9389c245112224713852675afc3a4e21d63ccfe44a7c36cf328a4ccf3ca6d5e36c7c89889b74a048bc05b6709fc196813f9d687a2436cfe4d826e82794265209b6dc960222b1740dc2935991727adb1d62cc47dc27f3adb681a248bc041b67550936cf5b9bc4d88b91595a072734c4481c4febf2255e50b6c0c759ae62a57b85260e2750f25fa4c2491238870cac8949abca126d9e1262fc8981873a25b609e89579d41ed122e5318a9032bd1b67b856e8b1f20b6d322cb333cf21647096e790b242479709e6c7040ca4ab031620af58c4e2a0b1699450af99e83789e846cb72973b4d3e49d9e709e41a6126f77090a9f9e84158c24197090b23cc5428a167af995816e06b10eb34e2ee94a4f910a498932bd9e126b7409c2794d85bbac5b9fce121416f29384ea792060c6b358a5d12a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x40000401000801100004000000000000000000, 0x40404446c554044440400000000000000000) :=
  checkBlock 8 7 16 0x3ad9e80a4c4fbbcd312f45840cf2a33ad2606f3bbad9eb70a30b3849168b94620eaf7399e7f34d2628c5183bc2469a068b8fa4c77c0445dd681b3d6e4d0ef75873adcef1015bbad5e63869a4c45d26b706d95d6e8b51822cf67f0dee734c22c7f939decf12644873b6cde15c0f27b44a026da8d16b7269d42dd121969334cdb3f81a6937396e6dc7c15ebba285bcc45796f3775b3e2e2dc3e493946db3f83dc0cd35ba4c3a45f844cc2db579fcd349aee125d0cb0a32eb6cfe2ccd340d6e0ff77a8c34e8a3f90306b4fc4c15d164d39d46b7448519d6b3044baca3598eb77adcc726a0b33dc8dde0eb89b9c7f5bb6e024042fc43b9cba7f07b758fe0db32a8dceef34d7699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x40000401000801000004000000000000000000, 0x40404446c554144440400000000000000000) :=
  checkBlock 10 9 18 0x4f8e74999e0e749cfe69a4c2ecb2b71f23ad5e5085912b9b9e4f951b3d1607f3bc9b4f879a6c75bbd3767877a6d6e792468a90e4f875b3c9f20be40eb77b3c9313eb73c8eb049a7e4ef37c9d54e4c8cf16e518699666f1a66da4e2a2bd9f1716ea774d641df1167859a4cbb07cb4cc733ac41f2935b9765d4c86796e791de2256e739d4f92527cac4638c7799f273a6424c9f3c8f37c96e03da7c93209e494a24f93a895a25624c9b54e18e0ff45d0db6132d3538db89ca6020f3579a6588f3458bb89d0433dde1b562079adca31f4da9dd345040d6f1f4483bd6e8916606da074157c7d155bba51622449834cfe44c7ccf5b966e98b822aa779a7c28ca779853d5dde3fb3ca08f68393eb7051cae4e5b8a3206cf0a789addde8ba24758818938a8eb678c31722d465d838c7ccf53ba4ea0ef40d6e5993e739241e68b5b95e69a4c20eaf4984539c9f2e9fcc718e0f64d9a67f3acc726a9c5167e39dde31caf15e63c7cff0bf3fc4db70103d9fceb6d825707a2c7ceb73aed33310995181d31751c4c28dd2d3074a0d47035b879830b9d460184e665d5db7132564c4c27cbcc197379ea8cfe9f03be625d518579dcbf22422de6a1a46898f344c3cd5e519dcbf6d974feb78a86d24e5b97499051ba5b615e59946db0db51b9e4e3e44fe26738579671393b6cfe07f57b6d366983a62f1334c07750a8cf64597e4dc0d6f1f00e7289fd5edb2de2609f57cac1bd3e22e265b9747579849de73f45e6215e510fe1e69b2255e6998e5d74c552640c1de1cf037c9e66d9ea7ce91de1d6878193d252eb28cf34dadc1c4d34488f24a9e9d26d4f873c0c3ada6895b9d42dc21cc23ac963e40c4dadc51851bbe0669996e701bc9331c9c9b34e561272b89bce7a995393534c34cfe519d69922a05fabd2659887759cf433f883106a323caf1fddedb0a38fa261fd321427b44c872e851ba4246419fd5e610c2a13b877206834d877d14eb28d12b75d927057967479389fa6e22f31a62de071f095a0663c9d260bf75c0d6e69c4c206ff44ce7699365b90319649936598c249264db250b78ba4e929455765618ecb40c81a6c8b8a3b1e0673b4e3e8aba56309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x4000000401000801000004000040000000000000, 0x4040404446c554044440400000000000000000) :=
  checkBlock 10 8 18 0x2cc0e769926597cac4aa6f0589bd260db7b9841cf3f24e6f69ac5f2e112639c1fd263ab3d465d96603cdf2cf4d9447534c40d26b35b839d12b308d9e546cf70a2c4f96e09f9585fcdcfe3cda6a305f8eb4f943137c8eb13e7b2fcd381adcb316614351b9c0deb3284f6db3f93669845be427cf6309170334d6e26c0f69f899ceb370c7d261b61ed66931e61e669cac41b6d4659a7dee3cc75a7c214b60e14fc0ceb32c92b4ce69303d9a65bb4adc2fcd34f96e19651498e71969f09b819d6939b83ae228da7c65926e707b81926889ceb759821da6b727c69a4cc2492261d69f23eb724e062269f2ddde2dc698eb40d2610aeb4fcac43d964d91f69832e5697c45d6ef37a25630911f69809369ca4f249612e70822069b3ac4db4ccb10a9384be53e07cc3d372b0f6ef12607b4da4dd651cdc24df2876788f8738d33ad3f2981813f0348cb639c7b59ca5de79023dce4121c9f26e0659873c0d132cddf09024e2757252e740c822069b44c9284fb9e26eb84a3ef95b88923ed3039bacfe77844c25a61cc659fc8734de607b75964284e63d8d34990440cb3097ca7c13e41318ef7c912cf0499049f819de04fcdc83033c824dd70322c81cdc8744adcea3ac37a4c256e7a28e707b8199644dd65b34e12f910e096592d85932849a3e65a1f2b0eb599a6efa283fb2c27cb640d0ed31e6b306769a4c778c60ef25cd48fa4c81adda620687cacef37906128958a9c3bd6e6d85ba4c5194e737380937cadd767929cb1176226932dd626d93e7f13e19649ac4e727da6126b127ce75fa24aa2dc1cd468f8d35ba4c21edb3cd46f70e64acef69ac61234c34ceef724c0f983b4d264f936b17086daec127499372979a9c18ea7658cb40d365d8fe1bc9cafc8949ac440d366d91340c935dadc7987bbcc3cd267326d460a131893938f94da26f339d4e1e69b32d620d65f20679a6d6f09126136797b847d265ba6c49b2cbf58b866e0f97983e5966f24dcea7041da6932edf2b712605169b2ce72dc93798570d318a4ce75f881a4c81b2c17f1b2496ed38484fa6c4f926cb04fcae0673881c8d265fb4dc2b143849adcd314e10e5d6996ee70ce26c937b98e2256e1eef30bf6da4d0332cf6225014f8930bb5fa241131fa1a1e839e72973826996652fc16606659bc37a4c0fc34c62cb2596e0c526872066590339d6e49a25625516e738db39cb74984fc9c24cf6db7b816f034fbcc5b9a6e753881bcce717e69adc9358c2440cf6738cb116e734c9f44824cf72336c9f7b840ccf2318e9306f2fc6273863c0ce72ca1c26cde3397e39ccb699268958b856699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x4000000401000801000004000000400000000000, 0x4040404446c554044440400040000000000000) :=
  checkBlock 10 8 19 0x2ce1e932a80feb38fa4cb770be44f86d9fc6dc3d661df155b83facc59addc28903facd6e4f86dc9c1fdb70f34d261de9f385eeb911f5d8fe12e51bbc9b1fd5e2bc1025b579461cd42db0739386d9fcbf5190344d5ee749869bdc49e06659a675a4c032df313519fe2a2072734d26e707f26d267bb6d3e1ce5fa8c44db6147033bd120eb89be44d9d703498a323ea11fcd35d8bc4d9d60519ec75a1c7d0f5d96d6e0f91dee78a91f22af97b893b9cf91434adde7096d5e5d8a143b6c15ef951822687afe82af28ca1087508fe709464dbe5b6176bf1fc70abdce9303ccb6af6d857b9c28e062fdb669c7d121d71311f4d9d7034980a37cb6cd3a1c7c5794313057d05b71b5dadc6d865c4c93bcc1e665be6261b7135b8af5194451a262a9481473579cac5b8ab130db32e4e28c95a5e5b79c54136b7819966d9cf1f4989592b9392b4da22f30a349d2b94b6cd37ba7cc22841ce635083f9c2db39d5e9312601de56f32dcd43cdf29b57877c7cf35ca7c79875a7caf44adcdf091661463e55e84879abca193b9c0f36d96d5e599fcd31075f90357844c5566e1498384eaaf3bc9b159319f2939de4dcdc87678931b636c6d9f2cf2ee3e2ee069b0e781a6e2d84dd052f39e122834324d120fe932ed157cabc3ccfe1fcbf4981ec931f0de8524c2166270b9d12b35ba2c28e5e28d661fc59adce12b87f1b6a373857bcc59946db0227036dcdcb3a0adc28d662cd035b9c2570d3358db51916e73393e0af4d9452e5463fbcc2156628c4fa6c8b81adce721e3f93e73b6d7e2062072726db7414bc28d0fa0a5eb716e2bcaa51a1e50a12f90213436dc9d5e509663cc8b5b9a6e7089b1c81adc898675994681b6e823cc9a8f381d04ae1247f1035bc242a96eb9385f216f0f22ce11fc6da8cd373c7d261e65995c429429f226e780863acca30a35998ef3069a4e468f83f95428e4eb9425e665826ca2af0cb87acc18d7270a12a36dbe434e120ee6b07f57a6cd379841984439fc50c05b69f7b91b22257bbc7f087cae6a2bddef90af6d88dcde06147032ba5e07f1790e551038fa27097cadc51909084b6d471f0af59c3dde0a36dc6d0f5b8b369b9d7699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x4000000401000801000014000000000000000000, 0x4040404446c554044440400040400000000000) :=
  checkBlock 9 9 18 0x36c4dbdc3e56ebb172d3040d36930c616283448eab7338771d55e09358b4c39df2b7a29245784d99d623bc9b6d82c5370336d6f0f0e77785f3bcaf6da8c37834ceaa33d87b24d62c7051c4cf6498126d397a8c7f091a6d46509727b79837954e1588579727f384d3739130934285796ef33f95434d133fb8432d265dae5f205579cbc1bd0ab1638b72bca30aa5182e4553fa849b2be3e9307f5195ef705fc3c5cb9cfebb6d8f70af91b2cbb17713053b84f2a31ced377869b9c24e0e116b789be4899cedb1a64d8d326c4d916b77c85dadc9b6d9de490b16587b136933ddb70f02f9ece76d92f0eee777a8c498d3798cb589366db1ec62f053bccdb938f95b865c3c6dc7d360b18199c5b9de6daec3c902af2561ceaf2edb74503da6d2611224df2af6d9de1f2db3bd035bc3c285e62bdf27796e7f0779ed626db1caa24c28e0628ddee726c28c51a6cb19598ef3045bcdf20bf44a8e06b7848799b71f4045183da8d236dbbc518fe40d2636e02b75c857bdc29caf659fc14ecb3d826e067b499b6c704d99cf25fa8dc3371a63e56e2c469adc938387cc8c19cf6db7b85894ed32bcbb73839cf92aa0c2fd36699ec5b9e43da2c1e5f273abc92037956466704da4c77c44f62255e5d847c933d99caf42b6c2041ecce9336caa1027b213251731132ddee7049b9c224aab129cce39cf945ade1e0f74d881a9d6e709b74114e0f75fa6de62ec0652faeddf1f285b67b0b94494e5db9d461ec2465733a4c49bcc20c7b33ac58eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x4000000401000801000004000000000000000000, 0x4040404446c554044450400040400000000000) :=
  checkBlock 10 8 17 0x1e40de791e6f94d90377a9cb915e5185ca4a84abcfe5384250a3ca9da61fc3cabc9b03cbad36a72e59e10aaf28c4283796566519fc4283f9bd669b6da4c67836e0236c8fbe59f4f1b67787923d5e40566b945a4a0f610b1f8184d984857ca4c4d89330aee121133c904458eb3c8411370942c0ca284d9ec8584820675c8cf6413cbbc12673c4e8a51424d03918e7a29e424713aca148207a5921612f953adc1ce81a2d465c81fd16a30929fe121cf1545acc3da9c28d7e4194e37a2481847cf6b319ea345a4a0c72ac0d131033d946e7539e42ce3e39d4e07922e3eb31b6af0f61cf453ca9cb62bcb33f817f133dcacdb519452603fc7d1309103678b340c51b9d1228c81a4cf28b0444feb3898f96988f96e06a711334c3dc0d26518a340d9e1f313226ef0a33d89b3cc0d4e515bb845788b22af93f8579bc378959bc79a2d5e519fca708fd154ed373873c54495b6af1a639c3d9cf033e4b61e4af5198ea77081b6e19babc7083f9f327089518fee1579de8b1f2222eb778247033ca8dc2a76785dc240f2a34499e8b11651a9c1128b17e3e6781c2a32f9e4594254e509ec2bca728e125c9c2e7176124e745881bacbb538bb0cf81a268b1d6a751bbc4482e5128b3d8890a388a53092e5cedb5b9d47c8f97083e5c22d912af044b6cfeb33783fabcb30b37c91f73b840ef739852e3281ee568fbbcb624e455dee73e4226ef479461ee8f7096d5e073a8ce65907c9fe2a6f59b6c28caf0a35f9671f448eb1e6699d6f915e51c0d262065b13657ce441a2576b784851b9c1e4e13d9ce0eb2a9c32739e06385f20f6eb77b3c899761263dbac9b28e060de9b77adc0af5198e79708f90499470f3d8f37ca6ce167892bad0f09b758fef95bcdc3c81bdd63f964895bacd4e810c77081ce3e8904dc0caf34caaf93791f0bb699d6ef32cc7136709a675a4c4996624dc2226f9698cb09769a06bb77b9c33875a15f20bb41c4dde0ef3d9761edd66781adc1de562bc9b408eb1971111e57a05ce1764d9dc358ef5da0c57a056e081a0d5e87a6c1ccb61cd3634d76bf0c716dc2414998412ed377a1e3ac3adf3034988fb2d1b0b32db4ceb73875be4272852dc0d6e6f84831dc27b205110f60af79cac659cf0f037c0d0ab71496709075bbc75b4cb78487b70891bac93c3ce715eef0e77796e6999713a2824cb6d30e77796f0942be41edde07ba1c8c1bd0ae711f81a26932d824e46b332c39d6665c261e16f03040954ca37a121966f69cac1ecb669966ef75a254eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x401000801000004000000000000000000, 0x404040404446c554044440400000000000000000) :=
  checkBlock 8 9 16 0x4d65293849749c8b320e9316e73aee5247cb7075ca4c2a784a6429dce5b897adce70bb24d6624d6e126b70e795aecb350ca44d96e698b794869b9d4e1427b7bc25320b234c17d26bf17e49024d967f378ca43965325507ba6c4d8837bb2cb324c256203a9e4d34c89359bdc33d9659863b2c4ae36d3126f74ca12b170c94448a10bf3dca48945867a8c44a9cea0899d68953d15621294dacc1bd626da4c6da8434e52e74cc04236b3809129491f05999421e3e9b9285445f4496c6f539541be560b78bcd606225ce1a7458fc2562e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x401000800900004004000000000000000, 0x4446c555044440000000000000000000) :=
  checkBlock 7 8 13 0x132f910b15057bccc2a3206b133c588b14c8eb30aec0f655bad9e6c82ad1e4cabcc749831ce61cd566f20693588559b6af3ac39cab499b2a331c9c12183a65766c8bb455b6678265ceeb19e10f074caed627f045c541b29f308ea3fc6d466db8411795b660e8a824e56f74c95e0e6365227b0439ee0e8a9d6850935782ed27073acfe1eceb42a6562d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0xc01000800100004004000000000000000, 0x4446c555844440000000000000000000) :=
  checkBlock 10 10 18 0x11e4d55966b10e77587598526a3156488518b6f32ac27e2aeb49921242cb24c49bad6215659a459eaf12358a022acb62c4ab2bdd62bc1fe6751aaccf2c4c208b509ec10122974be57aac3bac522bb080b1c47b64f715e997982e93293558288baaf6781bd8e579cc31cdeb3065a8475a158e57a4c0de9124c1bd232157966ab58842ac4659e61268f2d99e22c23dee4856220d9eab2cd22af09f24248deeab3a832d564fd0526a313da0837cad9e24283042c450637c9562d931c9c32e3e176659d69315e51a65ce2ec22aaf36596b367824e2e0deaf31d972113248ceb32d0650aec37849c9cbb65acd627f16645c79956f71ce7f0f72481a4beab47a4c22de61349a9d51565b3c32cab4c81cd32ab3cc0fe631ce56cb2aac55e126f7083578578e655498155327359ac58e24c4baccaf15e7540419cf648d5e22c0e6491767acb40566cf05b319264562e438479333d0679ece63ad06499266aab067888599cc674c85919ecb1ec478eb398fe63a643faccaab15d85db3c8b886b2cbb67abc3ade61e5969f022f112c99d763f95eb16ca3457875abd267b86c97465acc0df2175890acd76990ff3b8fe3ac2028f2fb644caed5e937382ea46690519a47b8f95e4b5357380bea38f95f5d8b83ba3c6f7b9d43795e4ac518923990a3c9168222a80abc6f348a37c880a3c184ea45e028aa8cbe24b0175a4c406820e71dcbe5d03aa4642ff3d95e03a97656909ff4111a48e26499ff25478349ce670339268a90abd32bb55857976e93fc4983fcced95d8ab2cd227b01bd5e339c8578fe610fe1fd665587f5d95e5592b2c498c706348abc057c94c66f48aac8a2ad0e1bc18d23253e5668515e126c72bce64842ca4caf3f849b1c659fc288cb378ce398feaf2a8598f6c73ad0a9958b4c09f659fe2a2c49945410ab11e48b8fa2acb3dd8e10a930429a55649bdd4610b150934555659bdc90892c858e32c929fd6655ac5a61e4494f28aa7c3d8184fe7fd04e71ed464bb4c28c8a3fc3fa369f21c69ac6421494f96325868932c49f63b2c2851646d46069d1ebb254445d2c49ea8449a26690a31fd3e7965acdb2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x401000800100004004800000000000000, 0x84446c555844440000000000000000000) :=
  checkBlock 9 8 19 0x15642526610e96d9e61d66167962af0739843ad56671edd265946bb07b28d3e5d9629100c25d4baadee6c8c7498cb04555abc6f24d6213ed91ce1e53e1ad5627cab7b9b20ab90984289e526a3058c55e66d95609f51956f77cabcc72708ab6d2151875b9d321b6e90e97388a985b6a3073975464cc853e678c711ebb1cecb589fc6593e03c9cd9e7baacd91fd2e07b49ac4996388aa84b11628f32d7619edb07367974454fe0baeb07598ccedb0d92ebcd9e58ba45d81ee3d2d9fcbb6d92e58a3c1fdb6589d69922a5887f2c5f23cdd64b83c98c73075248ba4567b2d5e8d00eb809772d3dcba404f74c83dc04bb3ae72ab39cdb51855bdc55aeccf0db7b8a30694b9d6ab5d83daad9f3d1ee0a355bad766784fb3d2275047a7dd61cc1d54657c8c33e86eb558ab0a1a351eaf13e1a556a36dc540f6915dac622049a8db711146132af7c842abc51a5d56f72ec48d3ecf0cf3090a2ad5eb16583ad5667aec244f667ac4156bb67a4648ccf3a85d9eccf58c7c4257623f4315657c5cbb09f5195e11b4388c25b625cbb67857b2c48aed631512d918af6d828e46ab2ec4b62a758a391b6e870174bbc246cf558cf658215624bb2c8b6c865ac58e07949c4424d8e8a84baad0af70794992ed951b843e41ade7010ff7088bbadce9351823e5f91a8caf0de73bac28d0a1fe5d2352e6b024bccba3390a6592108abce426930bdc0ff248753097d463ca4c1752e092971ec478f6ef74aed563fc1bd5e8506f5792628b2c9910a489ed62d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x20000401000800100004004000000000800000, 0x84446c555844440000800000000000000) :=
  checkBlock 9 8 17 0x51aacf31e6b31ecf90a3889f25989391aaf34de73d1a628e22234d3799d2750db8d869bcc3e556a33845195e9904fa8cd32cdc215e51c95b67f9e825d4679a7c0851a4bad34baacc20a370c94990db11ed392869aac9f5189f23455b4de6f93abdc468977494634cef4c8d37b83a5a6ab308599ec155264c8b310e578fe9923d1a3addedb10f34e46146ef34d2eab9eaec598f34987490aaf2ec27d5f27318ab12e33abcbb1d51a2ec911d424d763aba5de70b3c579566984bda6ab36ce1518679272719e8d0697bb4de60d2d33bc79b3c51b850a28c2ed1a146bb77aac3f88d11ab32ad760fe9f51b6c15eeb2ecc62ab3c49b86222340a349a7caf84b6c10a6923526ab0af7592212f23778aa43d1acf74c5459833d239aaac091954c65147877aad329357837a3c1bcaa1bd3242a4c79acd8e0eb2a8ab3d98c1fd429923c2cd32338f68d1323dbbd7615e3e55659a143f87f7c8c7598af1fdd69969ac415ef359875966630af2abcca31fd3e0933c942636781ed666f05796d1e42a4d621d293162bb0f624d16f3468930b342ac5a6223032cc4453e8aa8dc2d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x20000401000800100004004000000000000000, 0x84446c555844440000800000000800000) :=
  checkBlock 9 9 19 0x2ecd905131a8cb117612673588ea990af4c9ee2bd9e28d764282bdd279b3ca306351a4c858a8993a8971469f34c9338422de6cf6c8579cc18d5e55a15624511649824df25d578ab24cd92c5d20b137aac974282bdf24baad465b1560fe932ecea22279aae2a6c8e11d655976991ed63210af3085595e8503fc7e4675a65622c427cf2cf6c8cf0679fcd35791651d3d098a8cf09351858b659e3dd0418e3fc8d62990855893f099e8d30f96995eb12eceb3642bcde55b3e4a2ec5d8feb13644b562eb09f6c95ecf1465785dcb563157483f944679841fc22d5ecfa7a13151c2116af67b645595e0c67f5dac46a22b270a28d126d3069c8d260deaf25d9e037bcd5e5db3c938a8993a8579c29f093939c2cf6c824cde851cd624503aaadee5d9b21a6bb156af5896c2ae2a31caf2ec3f97657b4d63211db2c0f94cabc69956a3498f367855a8c91a64cf5d893085779a4c22ec235ee9915624c55aed46613a82accef307b34d564fba48515612355c5ce149a8e2a1261e6932ed9eaf09328e4e70a7db20d357a1427aab3ad5e2ad76995897c1a670c8c99498385f2a30d2ab27cc227c1fdf299156613a849abc28d2e9185f69aad762ed9e01ee513f97649a355edb1269f33c1a6f938434a14977b99e1266944576ab8a875abc9f33db207596d96850fe3cc73658f61d6990f7289fc8549b1c2359616c8d4983dd270f0633096d56af092a4cab1ecb616d1abb58a3c498f3679464c89326576126f332c19e49b2df28508d5d99e3f9c3118a842b9c7f38425ca12e9c29f6c8c70494de352a9fc2858e3487f69a1562b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x401000800100004004000000000000000, 0x2000084446c555844440000800000000000000) :=
  checkBlock 9 9 17 0x5995644c89aaddebb0b370b642c5768a85daac9f2cdde91127679a62ac6cacc55966d358857b3c930ab57ac467875b3c9355848dd69158bbe22850eb93956365c2176ab698bb2bc970cf8dcd46cb862224c18e5da4ccf81ac4db0e191aacd3087a4db67587f1fe8d3864608d49ac4db33e0624c37aace1698ec34d761f28d385631392a3c0fedb7c893598b363857be4b331da61567b34c2bd1a779a6b35da6403fc0e4aeb2026ca7c2ed6699738991427f0b6ef6d8eb45457a145784bc4c49bae5e176eb36d2326622ef11b868977b9f2454f93ad26d3559031f2ab1d499236d924d1570a8c24dd624d4667836cd9a0abcc7049abceb31cd92ea7c63a64142c72bd26b10ba0f6b36c9d63e43ca7c57a2a93126db5198e4e33c24cabab82ccba932c4b6af12ed90d92c64ec74686cabc63a6421445a8ceb86aac3ad561329357ac5a6f3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x401000800100004400000000000000000, 0x4446c555044440004000000000000000) :=
  checkBlock 10 9 19 0x1b275aac6c89358b1c365ce21e8731d660cf3b924eb558eb1d61d6933caac20307a298e0eb49954e6b147aec33c1952683338d92c4cf398cf24cf243c36e2a930ce498e6b10e604933c1d566d90775aed1e0be17d1220d9eab0eb338f2935babc0b324ac58e0eab12aceb0e6b3454448ef58955760936dc442ad5e69bdc1ed423aa2a16d56bb03ba5d563ad8e31c7cc94ef0ab24caa775dac51e36c0933cabdb71507b3b834d2e3f9ec3d9568a9dc92b1748b31f240d667f1261d4792dabd6e12644aac5581ee4933bcd6244a5c5b822556b7023cb675b6cb788c55262241e4ea8f7b81d6939e9241d47724a3c16d0649add62af1ee15f15246f76d8455e6af12624dd68f58b1c36d660ee0eb49cacf239abc1e4eaab1f24b9d61d4759ce563e4973bac51ebb22c2427d960e727a2eb70b74487491f5b96c2e8929258f9646558a2acb3facda636c0be8f799d6365969f2cc23ccb2a83ad1e555080898fe5a5565accfeb16389f13e7f3dc3a5a659ac4cf115599e4d94b818e759067a93224d911f6d99e6c99c2d9661b2e733cf258942e90831fda6b707f3a88309f2c4b7131351238419d12db075318e6cf2dcf203ac82553f8633ab3c679f2b192b2d5e6f1e61d6750ff4bb643ad263ad9e12e730973ac75b3c92776cba556019492d949b3c8a89367accdb0bb8390f03ccef2b248b2d98899e2ec22679cac9ad91d5feab3d83f82732b33a4d255d8decf31cdb22a0bb879cc8306395a0e6f07495c6324b6d9e70abc8a837934878577f926bb67acd9605b3d9d4eb00f3072d9d3153facc839d60eb9bc4d033f8751fceb498748659dc92651e66f67abd6e8b07592556598b37b843adcfe09f3a9cc8b2cc17c45ccab33ace6b1638ab196155561278999db6246ab222db879cc7f1078f8630aeeb2482acdb39925122a8d336cff01089658f90c67f225b64055659bdc3f87f6581ce4944b4ce61dc11f8397caa27a5544877041e472b2f8ef1f3de1e7355ac55e0a24498e7599c6d8164ce511d5627f18e36cea5891273034cba87398fe059cf62273578670f95785d59cf475073578ce650329cd5e896d8831ec7522556047e464d439ec1fee72860e19512831061a64b318ea7f04583869b2ce72bcca7358924578fe1fc1ecb39ec05b65583ad5657966730f67f58811d568ba022acdb87abc7f449557699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x4401000800100014000000000000000000, 0x4446c555044440404000000000000000) :=
  checkBlock 8 9 17 0x83cb425b232f88b83aac4b5f2bf11b5592d2164e39cdb3f913157117788dd5c17cee3383591339d065fc6c5fa2c924b48b42d056e890eb3183fa4c3daae4e25e74aadde14474c8c5f9ceeb2cc3ad7e739245f8bf7591659912855bc042ae561dddef70b7808f312165ac60e7b8db0d6b724ce12cd121073a90aa301ad0ab751a2424dde9092324dc275ac43083bcb71e97cee428b744c04448f977a0ef755880962630a355a36459b7271b6e15fabc2fdc236e02202eb16665b84ef589eec702bc93839126155857baca35f8b13f8659fc7b057aae2297a25debb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x4401000800100004000000000000000000, 0x4446c555044450404000000000000000) :=
  checkBlock 10 8 17 0xa3146511d465946db20e28c366467c9d556d30ab2be0e106af678485270751b84658e73842fdb6af33d26438f30d97587bbe546658971fd9e0cb2d9fdb7274f90746c578679a5b24b8759b28531c9c28dee5d9b239dd61e649bdcbb83b4c6c846d0ad925d9ee155974226ef236e1558589c31b599e60b661244b11b6659fc33c9342b848096267add5e3bce1638850215663d244bab703ac1d5693079c7d1355859c7c59c6d6f01272044d14b6f942bdc7b883c7dd2488449350ab1698798ea65c1c25c25c912e8913ab4d564fbdc7089397443d56e1061659d4b757b3c3cd3e55875698d32bd6e15727122b70973ad56d33b875c9cb734ccf5fc044f90759865abd9e698679d63b8eb5fc9c599d61ef2b3ac7734b4d5627c43e4667aac0f30765acdc2d92c64a6f1b655885245a652c2ad2b83b4c16eaf34e8a895198e156eb31c63828b2b83a14b769c7d620a3779a6930559a9a6ab2c57641cb71debb1de156b757bad0f678939de8f34c69ba4488ab34d5eb78088db9c5191b3ad0aab2fc3a56655867acc9f2bca313951a4aab2fcc727088c6d46e10e957875a8c0f6693bba55670849ce42ae4641d268558b4db234c5fac4122af20eeb0ef27319de41da6ab17e838832fd624f82c5226c98cef55a3c34d62558ab67842aacaf2c477b3cee2c424d6255b4ccf83ba422626758896d9c21c2d94053e0d957a36450eb6cc9c8093944976ef075b648ad355a8cc2384b71565bb4c18e57a14b77596628a2dd22d38fac4156b7448e92dda66397f010eb318b33f9c25bb3c5895e0b18da156655823dce9f0cf22aac1123fc450a1e5d2b393895b1d1b708b31074e50ab12ac3ad561d6ab2bcb358ba5a6d937c5c0ef3ca8c57890a0711495b2e1498ef0379edc2d90f337927659c2af25d9e0f351c1cf92cc40dc228cdb2ce22891121ec8904d3d9d6930eb929d54657c041067581b3d6e34c28d261a677a4dee36ceb67a1422ed92a90a112850bf67912499564e1ec8f0db3ba8dde0854488fba5b26f0d92fa4da66905f96e5a11e6f6983dc04cf5ba6a1b2410a38f99f27089899d6ef083a8e3eb788851bbc75b4cb70a34d63f07749d469841d7e854488dabd9e4942ce4b136cb85568b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x400401000800100004000000000000000000, 0x404446c555044440404000000000000000) :=
  checkBlock 10 10 18 0x175e69f0deb10e78daac3e5ee0db45d159e808f79b8f332e420db65bdc059cacf97b9753e24d626dbccb6af0a1202e72e880892be5ee5d4f813ef744a465d5591f1f244bddb60f380a24f70f384a2f1524a3cd257ba2af949a8c49832df2612429921d768085982cccae95799651a4db62cc36d26af6781bd96af049a64e91eaed621ce5899f0306f42946b30cf2e8c749b2c28e2a2d96632c0e98fcb612a331d3e67b6e4e7f090cacc75d891b6c45db6bb0f71ef2344d5673cbd4636c212a36dc5457ac4cf0284eaab8499e5887b4caec163135985899f2b5d84248b8aa4c08b34c54b349abc2ce12bb33db66509755884a4d135da4602ae869351c55011098aaeccf6d9ddd21ee97146126bb67a2c11f7ca8dce0ba7cd0c2ea4d560c2bb2bd621572b12655c7d0f1f21127755bdc3e556af6dc2415eab39d12126a37b98e156af1fd621fc84b9d769965bbc40e464248b3d832985f20857cc243aa2c55887bbcf9898939160679a65124248d8791851644a12758a88a88ac6d16752367991b8b9de99808819943be466dc04b1077b2d631522a3cc3b8379dd0acb58be419645c0cf312545b6cca1fc909bc40db71711b79a068b3bb3c065cc6831f2e885081b2e3e5d7c8909bd6222c6b32c1ac50626799dc923e4ef51aac6f0d6b1236899e7014ca255eb708daad0a1568565823ecf45adc2661e779218daac24d1e24715103878fecf5bb6cb31162cd3222e2a1f2991bd1558836d0a8b4959ecb57859a641deb349891ac55ecb6388d88d9b649a24cb45a1448db6959f236c92a4d16156932fd32f751b843e417f257bb842edceaf49839c853d9eea31e61fd76f90735dacd320f70322e7c967150af8b93259c056e22c3be46a30f93a88bcad0a1166974c54242413a92628c45a4c5188fa2cea7b0ba973bc048486f034a8cba614b848516610c2851322164a79c8c2161228e4a937c8cb59bdc0f64a11584cac8b7481d656f94caed561d3151233e50a09330bbdd3094940ef65ce47a22e3d12eef7483bd667c934599fc26b1d0a6f01fe567794431c9a87486461de96a8a491fc1967f4247a870af95c85f210e3da147359a6562d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x40000401000800100004000000400000000000, 0x40404446c555044440404000000000000000) :=
  checkBlock 9 8 18 0x14665adc196a3939a63e4bf2256e930db4f8ef55bdc9a9a624451a2556bb073b3d5e28436d5e36d46931f239ccf4987f6da7c41cb6ab93883abc1a6425d87721c854b9d6ab698839f2a32bc3adb701065c1d0357b3d6e20eab36c24556d31f234d1283a8c28db61dea355aec74946226eb55b641d6af2447f74a0e36ceb2ae4e778f95bb3e2e0bf51be432d567c869b2cab5ba241464fbe5b632d56f70e908973a8ca149956bb84984214cb559ce32c598f6899ced35b841dd2af4982255675a5ca0848d055673b4cc7808af0cb77825cd28f32da6ab27dee49c57accd303ae6a9f31897256e932c489eda6ab6c873abc0feb33ae566dc9c3e55eb703bc8955bad22167272dd5f17679bc0e7909fd6e558838be5992436c92751b67f049adc226333b8d64faac92908fe8957877c8c34e43070e76d996f90b78983fb2dce09f8dadcab0319fd968d956e7248b739d0a1decb121699deab1cef90d68dadcc2895198e2dc3ad6e59b9c34e4206397c849f5b9ce09f5bc8cd37783fbad232cdb6a331e021deab065c9c923fb6c0fedb2ae4e0f950b6cab77a8c22546d331dee41c519d6ef039c1e42d30ef1fe82db3e4485461f27f06151926892cdde0af30c847f69b9d7699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x40000401000800100004000000000000000000, 0x40404446c555044440404000400000000000) :=
  checkBlock 10 9 20 0x8b11220e615788a9e41de4ae751a4c2bc47cfea3308de1b6af28dde9f080b4d6608941d2661088a4d17154054604f9dd073fc5439db70106f3ba0ecf09384916127091966f0f937a2e6e8957adc5d87cb9c77a7cd306f22e2203dcc6912ee4a611bc8b69a4eab47845c9c1b6ef5798e9f34c1f2d31b6ef57aad9634cef3a47c828a4cfe1f2ab69c9416c498ee44b4c6355a2d4633caf10120267b6c67c0d5e1d72140d465710792a12e70935781be22af28e2a9f5b9d420e215672b9396e2cc2de0ee903faccc720a15a6093759672b12b75ba41d60bf1583a268f9d28537b4c3ad5e15e49c1c74c7da6b78b8899fc49d5e63889cf489a151f69b2c215a610344c4d5eb70e75d95e4ae4e1666f48c5796655cada65bba612b10851d49236cfe39da60db3f96439e42399841b6f9219d5462ac1233baaccb248feb70b339d6e55b4c46c45c4d6e55819da6932ddcea34498e0a37780eea390be5a659aac77859bbd463f98edb7b8db04998e5e738e76dadd272cc16eeb979ceef123778e72cdb6af01fdd7213bdced331e020fe405d6930f95b8fecb2ac127013988365966c708759859906650de59bac1ee8759b1d0a0ab449cc18d0a37a4d5e0eb49cac8931cf90cb83849c05d644c8422596873fb4d6217e931d62fd0749912e736c112a30be449fdce484eb55bbc194e63a83aaac24c833390eb19080b32341c8928ac4fed35da6415416727589deab33ccb4b883966e92155e3bc405565b9b21b29758ba459a15a60fe9316ea30a374869ba556439a42152608f2166a635596e0872dd22e910e8569976b10eb428ab5b857ba48569869ac58e2c42c56634d56e923db26f8b8e91d2bb03cabca34982ed43113ab6c3a8753a62ab724e18f272268fb4d96065c7d0ad3226af5b84ad0ab30f6eb2ec214de57b4cb70b79192f1f74ac61211f748f6a30cb03c9eccb5d9fd66cf11380877a8e2241c83c5444db659c0441d5ecf74adc31c77a8d26075a8622ef678759b31111388a3c3ada677ba4a3559a474877c04895b85d946ef0924ad22e95595e754583da244992f5ba2c7f1074981d48949924449fd6e6dabc3d8ef91869c860e10a7b06930aac4c66e59add12a331c3ad661d690aad163f889b9c34e42ab11375a4659b6d5e0eb0c2d3558ff2123e07b1a4ee44aae46ef0b78d8ef91966db5198f010a3778f908951c85a65982cd46639a5b6f707b2cc7c8f659a1c59bac3d8839ed66c76988531c485564859609337a15d663206405d6b71120895596e49214ee21526d357ac421cc212151b9ca13f87b1fc28cfe3a8f6e71123daadde0f65508730c847f69aed324d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0x401000800100004000000000000000000, 0x4040404446c555044440404000000000000000) :=
  checkBlock 10 9 17 0xef2aa5c2be1e69859c6d0f166d932caf11b5990725c616cb4d62850d293a2628cd915713708a305d9d6913aaac33ca27f19e2eceb0d2a323d56ef05599e7b598b324d8e1158daad46e11662cc3adde36cea70c554667ade221d6891decf36c930679bd5eb742a2c47e222cc0e7519d62242a4db64444883addea388c556e0c793bcc498ef5d95ecb0b3489deb72062cc3d91ebb0bb3da5dde5bc443d8739e6b34b81bd6ecb16e93578971265996e5b0875b9fe3da4439cb789bada68558c243d9660d63dac4b3439131665bc7d163e4fe1b655927231262ab4c3e6268f9b6b7077bdc69956b13b8ea1dc7544893599241ac6f2cd0a44859b6dde0a1c7d16891acb10ab338d6935bc3c48e6e1eecb7c9ce7f578f334cb732c1e72b579de69c8c21557070ce1ce67194751e84539c6d9ce7f1a4c2598739850a891a60f7236d88959c0417ed30777786769aacff95a065981567730915b62fc55c1c30a24b370bdd460f6e10d379c0434cb3709b6f709303dc45de41da6b342ac58e0518db50956491fcc735093588cb445ce43ca355bbc1ecaa11f1fe5fa1cce57ac4ab2cc923fb4d76990bb0e17b87bb85a6a30e78385fb6c70bdcbb7c8bb75abd262026cbcca31fc15e937c9b61b2eb25d071b2cb2ac9d3e07598e4e2bda67090c1766c98c46e82d395a5d5620eaf34c3adb7015b859b4c2dd1344abc41e4e8dc04122f34f877a5cd355bdc41d3e5592e0aaf311346dc2cb59b64599561b3358dc440feaf31cd349836d5f1f5b83bd2f3b2dc1de69bde7680a447796f0f27687879c9cd359b65568503fa155e1a6559cf3536e021f2db3841a6614baadee3e4318fe7ca5cb31221b6f9318f373abd9e1e69f166ab33c0aaf33ad3e18d5667cd42cd56d331c638cf24d665595ee16cc94de15e5197e9f077d0686ab106558f9519a6b7051b2e62888a37ca4c28de628c27d468912627d46f96d83cd2f27559a6f70bf0f9659d624a616da8ca149828d131134d56bb8487f20e7c83297c37accf9428d336cfeaf1030ef55a072336cbe2bc55b4c7f838578f5f2a3166c70e7428b70bf558889ac754993e490cb778659566dd056f0f1a67f5788d9a6e70be36dce8982bd3f4539ca24912b8387f2de8a1e9845981ad26ab2fd5e849a68551a24779236d8b38d842acda663c04558b32acdb123318cb7792455c3c5f9fd5e1b608955cacdb1236dbe4c72703ba4d56ef0bf3b9de7cb4c15e6121b85461a659b84db63bdc156225463f9f2639a842546e70a344aacb377844889559667c9247f69aed325d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0x401001820010004000000000000000000, 0x4446c555144440000000000000000000) :=
  checkBlock 10 8 18 0x638e17c88899e1a969341268510d91b4cd2214c724dc26d089d165a349c2272e146843d6620ee134d0a19d2d579341043dd132ccb441e5ac72a8d2067accfe670ab2469386c3c247073fb4c11349c3e462269327e0ec7709b64a6f070d248da43079c83850669d5406f3f86f699067ab323d0a8882864e1cc67abd1a69cac81a6dd219e8502d91b2b88893081bfe367f09f59926d342cf479ba6822cc93142c70cf2aabc59881b3cf924c1669393c1d060c759c1ccf37893b3cf924f073a5427f0cf2ce36919260d30d42859c4c285664fc1d8ee10339850633c2c9b4de2466f07b9bcaaf9106cf5783699e835da6c5993e0febb2cc79a7caf9184dc0c48e067bbe457c1c83accde10af9085378ff0749b4e4a7d03f98ce61d68d308a107fa1a4a0cac71fd262ec93509b40b363994e6578fe1fcdb2d06d032cb6570717657be4839f2a19e9d68d2a82ae7a1bdd26d09b36c34d20d389869a4c23e7b5987fc4d26c79e9b441d8e57a3421e6d4995f0d7085798c9b090c1d063ac3de1b07319fc2cd8e18e41c9b24df33d3f8d313d69875a7d366f57954508f70de553f88769a141d67f1a66f2a86d3b81fe1a369ac5d95e15f25909661666d24c599bd8e55838c4698e134d0a5d95e693ea641d63ecf49ba8874bac7d69892b4d1b44d0f3392b0eb69a6d321a69b438819b50d06546b8489cb4f634c6f0d37c9423e61a74bad3e1d2eb44488bdc0991846d259032b7cb4de640d1b3a44fc55fe08159a0647c44ceb209bda64d1fc4981666f27c8230cf4fe3e42ccdf1303acb6413793e49cada67d38412669699c21a440cf6e133ccb0d4283eb4c8d1fc0fe674b4b67b085699d31500fb3d37c0d0f918f743d5679acd8e1f40d39e9f626f91360fad395bac34cfa07d20656d37c91a75bcc5089b86886a6cfa0c29b46b3d5ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x401001800010004000000000000000000, 0x4446c575144440000000000000000000) :=
  checkBlock 10 9 20 0x1941dc8d9aaac5388dc1cfeb3083106b33e8b353bcc0209c3078da066d59838566832ad2253903206485e6a74b9ec18dd6559c20a7799d6632352e3fa3c0d2b39281be071b539d620c74bac28441942631fe4eb33e9c212b70c6c1a47d9386f1f4feb3055c5ca793bae1a850d31672536834e4a6d4889b3ac33acc4dc44fa204127599a66f2a837a44db2506f488d324cc23483fe36d33acb39e9f433e2219eab07f3eacc83b4e4a10237c6c8db4cab8bc350a0f989aac3fbad1e1c30d083a4c9b9e841e7ad3709b43ad36698d326d267d034accce3f9a627a693e9d60ab3ae4e693861a8503ea4da624c1f526d326df22add6af4cafc088a1e2f07204ce2731712691c95a6069cae4a83891c9536126773d9f5d243420d9e41d267d006196c1e2f3910786c44fa8d4788d123839370d020f2333be51a749843d8399d28707ca2e67699ee5a3f8e913911d7e2fc25e91884967f926873295620e933fd433d368731ec91be5035051a5512b74883a1c08e9b34d0e3dafc3daacda690939584991417caaa11b60e06320e2249c1c6d5f81ccf7073ad1a3a4554d8d224c91c0c25acc166872587b1b5272509395ba5a67d4caec2fd322643d87b4ccb40af9596d267d79a06207250379b527070bef35987d036a665a06d418b6933ebcc123179da5610f1141c1f4b693429e6091c1caa6d0e991a9cf33dacc20e7d748f6074a850736954107077f9267d4caecfe14e7b23c30956991e60f655a9e2241c3da0e39aecab4c853bcc3baadd25505f1ede60f7075d9f51a07f9dcce49c8c45cde03fc967a6f9185510e3d9566d12624c24cdf233dc1d32b340dc2097959bc93092a4e460ff175986f246b32fcfa7b093428f617c8aa154e24442a9c16c7b9184f9ed267d92bcc5395644e2a12b37c0d660938bcae0e41c378ab097979be2624e0f0d42845e0e86acc839f4f6e901ecab91cbcda2bc93839663843d8499564387b59d85c26d4b41bd663d9072a8da7d9284ae5b2344c89acc3d9670774a65a6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x401010800010004000000000000000000, 0x4446d555144440000000000000000000) :=
  checkBlock 9 7 16 0x869a64b1b55b3cb301130d429331b558133235bbbd071f24249977a071d1231df257c9234ca344c9257cc3596af091378436926d24437a250a41c42907499fcaf4c9250f99294e912640b39e96444ce73fbe64a24c6b4c90a6d0f913240df2599fe271d20e539079288529d127cc356e08d2a88748483accdb2522683ce447e4b0908ea473d9c8a396f132270705bc4d07a5a426d92be489089be5073691a06f499b48d0aa369f67a99139266462dc46c9446a660eaf107296f992a1a8565b4c1661f49cb4d267b0da126d342a726983846a1b250d359ce41666d9c81a7233ed250a690495ff3d59a2b0965824c4f52707958499b52121cf6d30bf12b378ca93284da2843fe3e1bc1be567b499426d83acc3fcf60e66d0284fa732a90a1dcdb2301f4e65550926b392857cf5214345087b1bcd33dc37a4cdab383aac2147f3d88521e7f8559433d194aa84925699b5262bc8faac34e3e7d0929b67a90a4e0e08fc1cfaff08395cf64383d93937c1cfa02a9be0e7d21d266d59b2d32c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x401000808010004000000000000000000, 0x4447d555144440000000000000000000) :=
  checkBlock 9 8 17 0x1178ad84425e71d0da40c37bacfa1326d09f658eb499f50910979c764e7f12640c933e855c4c55abd098ebbc1f4d20eb8ba4aa096e3a3ac1fe46932acb34c9090fe932ac1fe131513e49bac55acd96d3132126eb57837966cb698698f32ad5e3d3e81b5667b1fc972bc0b67b79a3e128d1660fb2d426062532351d1723dd6213032cd1a11eeb32c4465a25b098abcc1e7098a9d693938bb2ac32e2a28f0975a4dde2acf307f599bc4386d46a4c8b9178aa3e1f52545ceb22f1547e3a86a14046ca4ab2537889c5612cb085758ef0979bc7fa3bad265586f59a65a62f0c2059a64ab25115499670977832e4a5909343a649169824ce6127373da644ddd6599bc1667b11793c4cde7f0910d248c5cde07b91c7d1584821e025542532d3968cb22eeb202f31e67f05d966999f8a3bae12ef12610a65cad017592e06d4f926612d84bc4ceb213151330143819cde3dcec899decb59b4e3a4749111d4c8deef2024062ed3868b332c8119659a643ae5a24d5e2652569849b4e3e8ac743cd1e25ab323f033ccf60938ad7496c4dd608f309cd231a71f26b1595c251a65046bccd33d81ee56ab3fcf34b83da3c4baac4b5267986d0f33e9551a2a29310da8b2dde07b8faac51dde8fa4da65dc9447d2647da625c8fb4d566597709918235e68f2ac51d2624c979972351e261264b64e69cade7098a9dc2572d7988bbac933cc49849a6517758935d9f4fe22eeb3cc2655623d263ccab24d5e7d4687b12d8f86b22eeb57a4c214de21b4125675c5d261034109347ce7171bc3ea1a8511f2bce63ba65564569834d23379fe3fa2f2d2356707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x401000800010004000000000000000000, 0x4447d55d144440000000000000000000) :=
  checkBlock 9 11 17 0x1072069929c308872ccda16c930b63dc0c2dacd1a550e740d130914e126eb8b9671d1e68b86f3d9d6910d645e2a4360e08d83c5d0d75abc434e621b0f3be4620e9121e8d26d5e26c4d9f4a779810e6daec449584dcacb78bcb42151297033a0e2e4d94eaf75966cf1158483bd5653c8c1f51d8494f150893794eb32d877a1c6702dc56124c90e3ea7c1cf1537acca73683793e9904be569f2ccef84c54a7758368b746c7d0921a23e94cade651c1f53e8494e4a5371f819290a29f24ddf2312b7791f3be1253c541091f69e9f24e5611d4f9272b77a2686bac5388d29e77c8c9f37844e06895baccfe256ef3cc799df0929c222f33187f4d84ad3e631bc448fa1e64b1bcb73fca5322dcf38494eeb046cac83878759f4a779b3d5ecb065d1c9a4743bcd2cf081a6d22b7368770439fcce47c1c3bd5641b3c25b233f8889edde1deab679a60ab779a67b0fe69c8c55b3cee10e3fcd21ff0347d96679b537253e86107f34e467fcacb722a9b07b8188a5ba2409381c7da648c48a24eb5b934758559265bd0c95badde59c74818933fcfe0f6ab3fc931271d778cb698910ff2347c32ddf153b86111d2888775b2d367d8490d03fcb71e99e068941cb3057bbe3a1de6186c3c112112d32a84d9130384cb434d971d1e869cac39e1b073e9fc34891994ab2aa121272b0b79fa12ef8e90726cfa15f1d09b419f61aeb07b21c5b93649c74ca1de444ff2b41cb35084a65e871fc43c0cef246b3699b532bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x401000800000004000000000000000000, 0x4446c555154440000000000000000000) :=
  checkBlock 9 9 17 0x37c1c49e0e24c7b799f4117073e839e2e639a91709e3395e519f64e5d0a353819ce2a33e8fe811161ee1be373d3d88bc1d1b0fa8151b840e137a059e1c2f94c870c94992e8ab0eacf3e49f96883851a059e4fcacf93e813eeb799560f331a9c15cba3ccde8b67cac0f32acacc2f946853892974faf314eab0713e84964e7d0fa8b2e857a9c53867519f47f40b3c24ef327cf91172d2a81bd5ef33ea6424cfe8f9f22641fcfa9f2364f63ecf818af046cdecf33892a7c811ecf9264fa49cf60ee159b2c32e0e22acb4f820c932ac9d6627c12383a56574c94610e07d3fc1d265765acc8d70829c999ebcc53932cb0369dc3bc9cba710389b4b34c84c9b4b365b841d279cae463b8993ccda8d55b1c7483fd332b1dce9558194ba8b45d9e09936a4c811251f4ea40b3cfe45c41e2ea3146ab32c127073e8409f5018bb3c0ff959f2e79ea651abb20e1770728c83a369f738102550e29192a3c1d67196a8d562040c6389748192a3c7b93d93927206361272b5dc1c8b8389751648881010cba7b1d48fa0686711f27f3ea8d9e0fee707cc0cb373813e8559c9d560e2ab9695446c49e4aeb2edce7d4c9150854cc4c51847c9a8b0c79ea6626ab1460f79cc95150458de7b9281166d1f6c3254ccf60e0939fa2c0fe7b45895a4d8e93c1ca38992503da2d3251cf49f8dacdc2bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x1000818010004000000000000000000, 0x44446c544044440000000000000000000) :=
  checkBlock 8 8 16 0x25cd9081ced66559b62fdf7110fa538972f8445673f1f4a73f81f4ee88aac41d56598b35399d520fa1f4ee4baac7f03acbd563f8ab5399c0beab3e9eda6f30819bd1759833c5db6798b306d4999c890a779966f74692314eb3122ab778f327cab166127078b9226f1233b848aae0e7d29da6e907b8888bb660e14e7b07d41aa5e64447d073a387996c938a9094ba35b68f0938388b9f52723db67d9e61b68f24c1bc7d599b6499fc087819bd666d1e69706dc5c6e4912608781accdb379f6894681f646b37781478e9bca781a4c12b209b526111819bd0e1f5e6b33ed5224c0ee937b9f64bcec21e127794f2323e49c5c1ad2e1fcfa8b9f653bcda6c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x1000818000004000000000000000000, 0x44446c544054440000000000000000000) :=
  checkBlock 10 9 18 0x45c5626e10fb3cdee1e6fb069bcdf6709ec445f69f06dc7cbe1ed3670a65120d33cc7c1eed345ca2798799c51b0938411adb3861e5fa2c9949b0449c7f7d849a3d113a5b6045ba4d24051f3d823a8f958f70922d26d351ae41b2837d860a6c3651ed3439461bc0d68f41946f70774797e51c05e622f071372508ac8dc28bb040e3157988bb4c1c62af3839010f79da2ed304d46bcd826f0d9819e60f37b93475366561018ec8d369949aa49784db6d13748929dde60ee25ea934d472336c918994dba412e771a55245da6f33a889bbc889e6a934c3bdf607d3b8d2a90ded3799b6757b88b0918bb4c9b08b1bda6f30f77d8de226699bc489de8b74822e6b2d3ed11799c469837bcd163cd117d9ec3ec8b938bf7082fa2da6a31e60ef2ac45ee22ca38fa65120d3979bc20e7969ba41bd128a822d126f7983c9bd0f47c7d839c420e15c4d99cf31f9182b9f43e9dc75404da17e6d0ef7b9cc9b44a6469883b4ca98f9270e6a93861e5fa8d2648c1c2bf117939c2899783dc45f60f72503dbbcea1c24f87cbc9f91a6470834d164ca265e13e717d9eea36caac17de622e9b8083dc8d170a94688d2067d22dee8890380bccfe3cc02da360f179690f809bc2ac7b8f9ee99226445560fe7096de68b448f706f44884c8d153dc1c41cca0ce791b49a22d12117117b92380a6440cf7af92345e1e13245a249b77ba448e0683a260da9922c9da467d9e84da6470a2d1208b89b8483c5e2a21f2344d17809eec108b709524684267a4915238c55013f83d9c27f5fbcd260d2930e192a0e9928c0f251c953211f91c1dc222c99889edb2b3060a2e26918b3559b612388b848d182d379860c752f0def322e11e69799b72d13f3a9823ce7b110f33ac0c2cd3251b66561321444ae272f4454693038c552636a22f30246d93da664a0ef919ec81cae221ef1124de6b31de1bc709ee224f880c8cf381b04ca36d2344423f1177c4c34926f3077c4646385e67b1260ef89cbcf311397b64e699081c8d1774a227987b2acf345acc1e6733793238470bccf60f65549b05120759187b07b6c9cd320932a83d9d43cc05df2336dd2ab080c0c0cf1f81a4e468b9034fb0536a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x1000811010004000000000000000000, 0x44446c54c044440000000000000000000) :=
  checkBlock 10 9 17 0x2fde6879fcb609f9596da61267312723566479fdb60495177c9ddde49b4c7b86792b7b9df337cb2c3b888c5c974d89b222659fc97778bf2cc45d66ef3680b701779048146b6cde11f6996626e2215269cac69a2479a6d261fc27e2618de6d32a434de69b658b54f4507f93831b6c65acc93879a6222cf1521dd26cb06d0ee979d8634fb4dee23f25019c732c8f66a2364a102675bccc548cf4bc3c0c65b96e6a6d8180b27f2a6ae9340ccb112174ff391b43685bd1e0627dee3dd339d83fa6c4daa59f117d867c0c819a6931021ee69a1ccf95b2c19ecb444d340cb29b081a6c7a21e9b2dc9a36a254f1d0a2aa4a22481e69724be4ba0ef6d8f6970cb319fca91a654bcc27da6819965f9527310e21cf3818439e6671cc29de6a9659943f8cb6d92e0db5fa4ccb39824cfed379a2e0fe6543a04520b7699363d841e5b232dc27d96f93187f136d30b726da71f8b832cfe45799744d841b6cb33f9521b73581831c8d2f0a2db21c4dbcd96650b73d8b74984fc0c5b8bf6d9a693318db8b9961971b4e416649cd4c6db1a6779f63bd96f91b620ed38fc5cde6d20881cd481926db474496662072d20735919038e98c3684d9954e8745c16e8d9694e81bce03090cb87a061ee4e0f6b37793311748cdb77c3d36206798fc3d90eef09b8b90eb3698db32cd3088c0d0f1f82dc8cf936c7cb2d1177a6cb236cb332cd31dd0232c2069b2ce66db48c3a66669c5c5387d997334db3c7ba06102b3469034d84dbcd176996ce620c930499971d7b9445989339853b2c5b28cd426a4159bbc5907c9bc771f89e9654e0cb43a2f3b07b9d94566d336832d668745ccf3ccbf23c3b85d4d9e61b436c7e8d9e65b5985fa8e3698d2611a931743e612b30b68f65cac3786f4391721d661b526d309b9689b3b92333c7cbccdb6585fa4c0db4988335999f653b2cda51041afc9b2d8479e6bf4981ee9341e6b2b0511de879a86da0c938f9e61759e9b65964fe3e41cd9ecb34c0decb3cc9e1cc818e66322e439e7099588fbcc99a1da69b1e645cf32d843cd6063cd96b303f98e7640da60f33fc4433e664d0798fcc618d0e5b4d867a3c4cde61cd9e9b65965527d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x1000811000804000000000000000000, 0x44446c54c054440000000000000000000) :=
  checkBlock 9 9 16 0x5bc8c1c31d89a463be3645c442dc1e516a9146e189867a2de669a4c7090e39826b84f210f3519ea936b2c7c92f7b8f625c70a8d9e1461a75779a1e930e189c441c24d31884cd467aa4da3cb2e7a14628de6879a6931099a833ce2f307b89a1ee19793e0e3097cb2e2b2b08bacd3e4385ba2e798f370acc40b4ca32684d27ab328e222dccf07b95bcc5188fcd5e701818505c2699520a3979e7098acac4c81fde64fcd6123cc8b44dc33d65994658f979a2e103379e56e06749c8d17a5887a4cb71f679a2e6f3be5e051c960669c8d170f979cbe3e092f33ed0f0cb87a8d9e1a71f0ce2a46769a4c918636784ba0479798cacb01cd26fb3ccf61ec933cc493e8779e71f24d0221e9319651b3d52444cb47cef2ddc24d9e8385e71f091a2f257d9e6930e13d9261fc8b13397b4de6cb8a869c7c146999191f79c0c87899819e622efb3cda69380a6c3be2e16eb30e1599e67b0a35ba6c3d93e4396e3e1e69b13655099adc2aa64cf33c7426cce27a7f28c9ae1888809014399f2308b3692351bcc4d85b99d32256a367c740f67933c9a444f316e79c7c7db3ccee18180cf519c4e63c9143cd164d9f6205a64f9644d96e8783ee5f498b851b4de7310b63d819e2efb1ee4e79833c3d3621efb1ed6e203173cda65521e264cf8187b22c9ca5e8bbee4e09ebeccf0f4d8b33eccf19f030da8b1167da8d6f1d1367d81371f8799c7319ea38e828d6e67a04f64f8fb13599c0ca3888a379b852689 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x1000811020004000000000000000000, 0x44446c54c054c40000000000000000000) :=
  checkBlock 9 8 16 0x1f48701e51b3d3ebcc9f054bcc9a65a64798f3099919b71f01f4f64fc8e9674c0d370107990edb6581e67af31b611a4965a1cfa02a482f398a350905d4586dc5c1e5e68b1bd1a1c226de68b9bc2362f0926c7c425b64fa462568b425e6cb8a83ec8c1b66f2688b9e64d5fc7e027f1460a36dc7d113f8e63cc11d6d9e6670f33fafc08d6dcccff179d9171034d8f6670f67f5bc7c0bf9dc751799c04de08e9361e6706d19e3aa311d81c04f74c83ce3eb708ec5cba384f65b45a241366791a3a09b33c8cf3818494a30f385173ccfe4ec475328499c4ccfa8486f1f61e799fc2de1e1ede68b9e8102551ed330f0de0def37083695d6e8b4487ca2e6f0de0f9879bc6dc5e4e05537c3cf321237c1d1a7f1c28b92b225e68b8a826c3d99c4d9fe4624b356dc3c8b09b3d9d30323e47e065f8fef3808bf07f6d9e73d4040fe8707f95bce6a54c244497e54a65ee93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x1000811000004000000000000000000, 0x44446c54c074c40000000000000000000) :=
  checkBlock 10 9 17 0x115132265e64fa3479b4c4f899798f369c0432c88bedb67984d0776d99cbf4c91713641d3e771f61a6fb4fb2e2a26413efb3cd3277809fc27cee4d44fb4e3e3dc3de068bc9c27e2ed3385f60e12d9751644c89c742068d798636da3a3cd7ef70ee27c81c751793c04e14ca24448994088b36879cf4632fc8aa0421edb2fe026d3f841e1279c54890896d901819e68b388993ec74c041f7234f9f3150773687cc55017da1213f158b9c4132f78ea462648ac3db68b836c0441c5b157d9fe4e07944a3b1f41c2686dc5ce201ccbf2b38c548b0920e20471849121e5e6fb0799c62a3ce028b4691f41c7ca464ae2e12b3fc55e7090678f846c55013fa2c8b9018e9f22031d47a5e4e52f3e53e0eef7404befb69883c24f345dc29302252735385b604dc3d968d089878226070f2f879cacfe5fa4d164745fa4c3cb2c26b31819968d11d8883fc3d969b06dc44127073fb2d032686dc4436c8d33c0d12e14cb3c28de61a6870995184591f4c90f2f4dbce02222fb32c235964c946136659f66f1468d8a89b09b4cafc8d80bccfe1c48d101978849de3a7c91afb03d3c9071dc9a1f67780a640fe799e8d38091a8b07cc552f7da061f247602fb203030661257dc063a799f2d33790323b014ca6c43d3683822dc2792124c9b67a09998a3a7741c0fb9d9326d8e9f33d7b83bc8c1ee7f37916f30234ff0743cde45b862acb49837bec1fe221fde62227f1cc26bcd3243a6d03079c4409b31384f245c0d32a32568084cdee6f265e60ee4da0e4d0e1476ae83cf4234ee8b13d9992f45c3c83c0c5052b8ebddf6930ee07b90cee937d83de56930ef99a6c8f378475ee931269b09b3fa8d3208b8d9cc41cf93bc8b39ccc3e8e61ad2e7d9168d28c14666878384cf3343df645a4c0ca7322d0f4d8514987322c175367f51a667a11a7ca4c3cd1a70a2c21e93838f7799f26f8ab2d9ea908ba8c9b84851bcd034c89dc4cf314189a667a023667034d9bca3117126f351a2c47606154fe1dc9326d1609325c4c08da0d16264dc754699448458469dcbf79aa4d3013e7c975f6413ba8c06722cba3ecbe7751936891e60f383a8c7b26e1208979a265fa8d160ff230bf26e4b1713383899a8d7ef37da4e2a48c798a34dc7c475f648da611f4da2ca3799dc213577d84c88b5195c2667a8d799fd0323a2643cd16a33b8266473108b51c76068904dc26068982a9dc8940c9b7d81dd331334c4ce764cbee3a3ecd38b851a2c9979a4e021f67f0224cf0f7da069308999a3623e7779836a26068b043e7a83ccdf68180f38accceefb40d16a910f7da6c1e71124d324581015fc76764b11d449268b81a8d9eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x1000a10080004000000000000000000, 0x44446c54d044440000000000000000000) :=
  checkBlock 9 8 17 0x55c1c0fe3ba2ea32ae0f0922c41cd6558122ab28b84e741c83879709ceb337837aacb345a2432df605f3e5e677212e75196645c2f9dc35b9c46e2eb3838fb0ab51806e5f1fd474b047e2f4b38cce121333fbcdf70722d262cc79a2c1e6e71ea8c3f87f379f63cd160f3171b48b519c40aae745a2ee944c5479881c6cab1cea31de12549253cdf61dc799ce891d40713c96d3e7f05f8a966a9378739ecb30b38b88fa8dcee91ce23ea344bcd17011263b879cf4659dc27a75318d6468db070f39e835b9c8fa4699b2d17838ee5d84a4a0da44b9cf945cde277151178a91783bcd1d12599a2a8bbe5f60cb7cc2432df2fb04f9a6363e5f63cc79a0cb365ccc1970720f09739e68bc7d22097bed0637045cce8321e4a6f54ac4036cbe631365926226cb0c651c6dce17c1f3136586b0feb31b63eb14048a847d466b22c8fbcdcf4f047bec8dc7c21e3a48b2c236f398a3ae724cf4ca2ac8b116e710324cf21a523391ce13e937d88fce4f34582a9a5567108fa448b55ba512a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x1000a10000004000000000000000000, 0x44446c54d0c4440000000000000000000) :=
  checkBlock 10 9 18 0x1c656f34bc44ceecb41c07974c95360f2e90b636bcca33bc0477828ceee98b828cd7170549f6472d08b2a4ee12e7d4d9471f79812f2d38c1c244839f44cd2ba0a5f0938b2c998451f44ae1297968959bc1228f95c25961169741c77079749be3ef37b9d41e54609ea32463e808f3079839e6710f3489ecde23ea33bcf713f27f1f95bcd168906f8b9160de79748f707c9bcf21bcb7071b44fd163c8eef3388770799f333289bc22b2537aa46d6587c8d26f0f97b9f42032537aa46d4784497c0ee8399c893c85f45c7c8f51a4c12f89c94de23e3e497a25171351892cbc2672f899def965b641173c944974d83ca4ce224479a5c488913492689748d91e73d4787907ca44970799ecbe2609197be5ef2b09e0913c9bd2e12e6f8fa6d96a70ab3e92e09197a6cab7c847ccea911f2f90e06d8f99d52ab24c7f0359fc8db9cba2ad22971360974d9124d8f86381926a77983b97439cde9b29c8d09b53a5c1079ac5cd23b87f7983d99c7720e6f1ce8ba7c16cfa37aac9706344a9e3e29dee9174833994491647d092510fb9d9e67b07d749b42e8e7378513ea6c1f64612384945ce3bcfb7ca7c1b5ce79863065288da499188ab9cfb25691bcdf2a723e3f94e41dce09b8f8ef25055bbd360c63d90c7f4f9f41cf1b28a9e461f47b83dd032b9cc249ca9cfb1073edb277c95f29108fbccfa47cde06f3391b2549848dde7707d7c9bd5622a7cb9d230e626e3ef353aa596b10f94483fc8c3e4ff176c9ee02c64b2339d231f1ce6f1fcf60fe41e2e5398c3664a4b94ee70e78ba7d4609134ac41fe2e1168929dcf151461aca773a460e7359e47f07f439468b4dc04f77487789e9fc77be5633b037ac4a78ea0e3bd077caac495b220e7b21c21cfa7f2a56221c4553d31a7c43c0d4f2304fc4e7a4963e23ea71bc9f21d62e765acc3f9078f845bdd0107745c7de6405ce0ff151ce45c04f607583c9418c7b3f8ee1d31f0f67c9ce7f1077da3cea49224849253a62a0fb47cc60e3d9127949807992c7cef01051bddd2929d4174f617546891e61dc1bde7070ce37b2c28879c560e8f224f217c0fcf217d171f23d4693559013dc51a25661f64907d43a2eb3041cfa7b8f8871bd9647c2acfacb45ce73a56691246245d279a5d62b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x1000810081004000000000000000000, 0x44446c74d044440000000000000000000) :=
  checkBlock 9 9 16 0x12306f22d06f307cbecee22dcea31e641c2fcdef38facc7d846bcce783916cb20e19420cca10f233b8a383934754c83facd160f37dc1c8b8aa4c156f35f881a36fb2ac09397cc5237d9170499965f234ca8cbe0475165d5f9fc9359c0440c134ce40cfe35c6d0e27a46e0e7f23d965587708d98cfecb40c937d94620604d5fa1d660ee49c3d566703eccb8e9dd267f03cc0c96559032067f0bf8197e36a34c8ef06999b2c4451b99a1efb0799dcae0a355c4428e22651e651a34d275051c5e36498ef2fc484bf32c6e062431b0df0379c0443a7a266f33b92665c5516cf24a06d33a1c475118d9fc167333f83facc3fb3d078d83fb3d0781b2cde1118d9fc206cf20cca8380d7071dcfe5d84b2c937dac4444e78d83be231b598266670f10f3391f136590303cc3cd6818349e4489fe36b33ec3ee228188196cfb3c85f2443c9ac7f8da8c3384899c3ac6d6219e75237112667acb0f34449340ccb6796639e2a11a499ea2ccaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x1000810801004000000000000000000, 0x44446c74d0c4440000000000000000000) :=
  checkBlock 8 8 13 0xe7679fd031f20e71b679f46787f0feb13dcfab31621f5eeab07baac44506599fc8db3cde1d426e0e11b92c7d667cac4cf3e99c2c5e63dc7bbec888917ca2ab122c7b916cf55a3c7987cb9c3c838676444d24f0d2677391181b3d160f734becf90be3edf2d90eacf55a8c3cc8ec04e798a0e598a30da59aac8991651cbc4d94613645c4566e76c8d90d98d8eb03073bccfe9b1ee45aac1032599cf24d91d0eae736446cbf033fa8c8d870c6d0e3e9564d8d945acd9e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x1000810001004000000000000000000, 0x44446c74d8c4440000000000000000000) :=
  checkBlock 10 8 17 0x1f26781d63e911fd4e9b24c0e6fb49a3c378174fe7d7981e67d3f9ee6307d8d832c6cf77d9e673679113e4208d220f117bbed0949839ca21cd9e6f10f739e643df22365d1e62e9fd9e7d4d888c4c3e5ce79a2a67cac73a461f2e73a9033dde62359e6510f7ca2a67a6d4ecb049c3c5b244cf3a8b10773ea5c3bbdc8b0349dcea122757b88b4987bc7d62670773a8489d5ee22d267179831bdc1f5627b92b6cc4c9322a58bcc9187d10f9192e6958925498fb06d70c6db24122a10958c4d2e7d91644c33df6f722e220f735a5c9322de6771117b8799762a1178d9e66725d630747824e5f130ee445ee17c8a9ee8f43d264bc97be5b2fb0e246db20932f9de2a0ea93365f20ae6967a2d460ea5d494930cf77a0e1b2e1126f91264cce6cf8790f0e6cf3cd2e04bc4ce30f4440bb0735962910778e83bb64e20cf279dc48c1e233306d3a8489d5f3097b9bc222678eaf743c8a9b2a33b87cc3c4992f7b9bc8d9eecf83bec3e60e0717cc1cea14187c942e92b88cf41dcce399d59e3e48388d98e1e670de4459e369f2730369f2673b81bd23113ce0ef7589f59641c83a8c8b2623a8399d60ef70a30a33acbc134d66d3b9370108b0ea389de5e126673dcdad908388e9bdee4d916439983e9d5010eed939870c3c43ce67b9172f1ee3991680c75260cb878e1839e48b51b3d32ab1ce0ff173e4e719e222693e50e739f5b21cecf0f788a4c20f030faa711b32a0ecf39cce445ee4d049c0c81c6ce74dc0426c3e9c311338485c31107d4dc8d178d92583840d3640d171173b65320e753a031707945b3c3c8a773813731269e48b137013659e9951899256a71f23e54e84932f70fe03fcee9e8399e06265ee2629951b3c23e7f8d88d10e1bd9e6939c38a4d1606f8f9ce6553c5408b34cee43010209fc0fecf40606673dcfab1798459a424cf2ab21e1c2794c879538469a516cf14e10f53c4cf2e703f843d56b13e976c211546b3c934590439e1e1cf0f378933f86f678499fc3f87353a121bd3331268ab12e0b179a34fe7d0cf998d938a126f12667884bce2a33db28b20cac1fc1a67a445b28b3dd260de931460e6991c61ea773853bdc29def152c5e6092a1f1b3f9bc264f2a70698891a4c8f93cce78a8ef0ef34c4443cdef96ca2d9e651560fe930ab7c9ceb13641c4f22373b43d253fb3cde02ea2333679b33d1e61bc8d869a090f4899d56104feb13e87319ed94cc1d96b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x1001810000004000000000000000000, 0x44446c74d045440000000000000000000) :=
  checkBlock 9 10 15 0x7bbec8b22e0f2f97dc9c8b867c5c9973873a66060f67ca4df67f20608981b9d327da6c1fe2e297170ce9973892c541ee5e9945e2613f254bc1e53e97a2f077db840fa53c45363e4237114da45f607d499fd1e126fb04931a9c2086d3ec4448e1ef907bbecf65383ea6e0e07b31a7c8791843a3c87a6c9f7ca4596b10384cf1b7d889a9d2e07370becef0224bae19f9ef13459170751b522fb07b9bd2253c9c22df6899c425cee1ddf68dbbc0bf48c96267d8bf0db1345b851e2226d222ef11e19ebf8d839b3c6d2265e3db853209190df66338414f13399ef2b07c9be1e9b09b386660348f7234d9c30f44d4e976584c835c5cf77d98c23e5fc4d3224af948c3e65627d123b9c5f72712f8a83ccbd3227c3bc8c4be467b11b5fa25f6e151aac082673dcfa5387f1564ee3611b67a76671f606ef2264ae068db851619e7f12e6f24a48c91be4cf445360fe911273fc9497709ee7d16223e47e4ae126cfa7b8383862626c3693381b86226705595c7b70a2f1b4c883b9c93892b84f2496369f19e738708ff231cecf3da9c8b1ee236731ee4e73891b3c91b9d36206cf2fc9b0cf4d8e61c53f1b0ba8b08ba7e0e398be4d87399c5f5f9e5c2995183f83f9961ea7043cc6655393327132ef1337b9250ca67a9c999388da068b265df110a77b84399e1268b32ccddef927622cde9189722e3e132486228b81825e673b23e8da2d2577813e9728e673b246909472583b8596b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x1000810080204000000000000000000, 0x44446d74d045440000000000000000000) :=
  checkBlock 9 9 17 0xd25c9dc2e533070ab2830791c24f91e68b0693589b2ac3f8db1b4c821f1d17c4ce71fc73acd033cc4450f89be516892120f21e51684904b93b81d4927b1b45fa2c45bcd237382ae5af346c1e4eefb3a487826d1f2eb9e36749e68b448224bf96bcc17ef3a595638c2412f98c3e263f97e8b011b3b249fde622c7987cc257e459e64afb49c542fe2681838a4c4557f2546df64240bb1d39c7a8910f73a361267f79c5426c1a636891fe761fde6b345843e8b1339ca0ae445cf311a792fcc43ecab204ce8d83b8fe5f26c9211a5f3cc8c73871448f2b34cc0441d5641e36088c8e0e4c5e64d1e69320e0f31d5f912097271275f9fe37034c8444ae2261e5597f1b02b9d5068788dc057e126791b5130345b3c4991b79a1e2366d7383ee7b1140c1e6cf35a0619e693d9f6790b34f49133e2247ccf818368f73d73c6c44d262370f738da15c4f34873c547548a2cca40c91081bed1f2f9e52d11d1a4da0d3117d83ed331d3f88e9e4f71b11b10f8987f739b49606713e1e6948a2d1222439ca240c39cf263449f31f1ce1e4e1819f70f0319241a4c6792368b79b3d36a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x1000810000204000000000000000000, 0x44446d74d0c5440000000000000000000) :=
  checkBlock 9 10 17 0x33cf6590f9126998791e67a0488887a24cf24d161ef074c9b422e3e08f45c44e97ba440f92099c5f3a99e17c144ee2fc3c45b3d260894f9a4cb48844a4ccb3682f922fb33c8b1166d479c445e02116f92568ac3d0706d7da3d2622c9cbed11265121e46da2ccb41d9e3dc116778aa020be36bed1e9310120b3c1f25f45888c4d320db357da24e32701265f38a25162368b32c8dc1d9ee11321331f79822e3e9b809c208bc7c9a27d97090f68b3f91f074c56768da7c3fa2c39c7391d8fa6c6d384ce99448e11d283a371513e3fa242b8fe0be7907995cd273c54799370146a2c39d122065f40489468f339d3620e4d9344ecce45a25c29967881244791027f0792fa34799cee11ee67867b2d119e8cb8acac1a5093d902204fe3883ccf6718a911102db45c32e1e81b3e4e0e3090e26d1a51a651278f8692443cb3df2708fe46d0339e1e45a254eb303d9d43b8ea93248e92224ca24da22f1b3a43e5b6f709f3982663e3d3a81d3238aa7d073ca4c3ed3e8f93289938659d3151d30122a7c8a23d9d40db44a663e8a9b43dd011f31524883a4cf7224cb7d88ab6c8a9f2931ed1648c3de62771ef070739b66d41e3e80a2533273f89370ae41ed32222fb2648b4988b6788b20e79a64da1117baace70fb266722228b3ecf2891257ca2241e06474f97da4c4ae06cf9391b24a88bec1ce75289128b079c066224c2fc0d9e9903dbcd1711d81b3cb94c9b47d88e9f2fb4991b0998ec0d9e49445d16849331b73c9cfe23a991160fe8b73c548b9ce79c0423a4d07b8db9c794cb3d363cc46d1645c6d0f72522ef33fb9c3ca4c1166902664e7f45a2ee78db3dc2bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x1000810000004000000000000000000, 0x44446d74d045640000000000000000000) :=
  checkBlock 8 9 17 0x1decf0389bc7d7b83d91e659ddde709360389bc7d48bdc2368f20e717bc9c9180fb118d9cc24623137bbbc9b3a870bcc3be261dcf2710e179a2d120637ba3c0f27d4d891c85dee91c221e9b398553bc3ccf4753eb2d9eab2fc065be60f099a9de45845845a431f0e26f79a6e021013ebcc3ce0271035a1cfa1b6799be2a4fb2cfe09b748e7389e45585b79a2d12b3026d5691888ab0e626d22db2cdd247891aac55a3cf384ac41df1340c48a24f36d873a06db02227533a36498f8fe67bcd3607f79873b84f39eb2c739b61b6f922de6895981139fc45c33d091968da892460cf39bbc19f1b778f72336dd233c19ca3330ce3dc8d960676d873658cb19e3f3379a6d56a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x1010881000004000000000000000000, 0x44446c554044440000000000000000000) :=
  checkBlock 9 9 16 0x13522eaf2fc4cd524c90f5395e1b50f45827a97a49647926424d161ed4e4c95289519630316216f3343e6e10f5797e6f444a70a799a062bce2b7458b11c40e6815396e8507b4b8ff1108d9fc97c3e2e06f4cc8d52af4d827b532de667f0919fd3d2deaeaf0839e55e5b9c4bf49bec1166526e660f995a04932661e06f8396421e8133be4995784c9fcfb40c3f8ceaf5c857974fb043d5e6391a66819bc26e4d57916194e681a641be0e87a4d521164cbbc204933c8a9819332b0817c8f25486d1853211a9777a6c3c90f21f33107257c88d54826cc22b9e4834cc1d4620c1fe1e9b03bd37333f93387be481820cfe9b29cfa57a640fb399954e3f8329dc319fc8d1cd5e0fe399bd36a958b2c3ed1743e6641843a6c3fc8d0320d3221f0332c16e6745c9b2fcde43c7f40df68916e26c8f398bf3fa644b842a5df620c7f1f69732e1ef958849a64f908dc8e2e7f1250f2990f31726e460de1f32b33d5d270f40d5e1034b9644ce1ef90613ca640f2af8b87924a1fcfa4587f4cb2e1e9b0838b9320999399e0611a795788d49a254617e8b20c2fce69f12624df622c33a4e1e3fabd72db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x1010801011004000000000000000000, 0x44446c5d4044440000000000000000000) :=
  checkBlock 8 8 16 0x20c9b2ccaf0af13343e6b034d84b94f0369843cee5b28ec70fb9b8772dabca707720dde3fa6d9641c1360e8dc0c0fe657781acba7f83b2d663ecb38b9bc10b0740da659a1c5f895abd323e94e10f2b598af08f96d36639f42359659a64ba0d33e96cc7032d667d2667629df27f0b6af91bcc06f6394f4781a1e23a9b2bdf607f599f657cac7da6e4a1070f3ed96276cb34c69a1c1bcce1365d1b4feb33ee0e0b6fb29de693011337429fd032bdf6113371f65b49817d06fb1bc44a9c36a1da6083698933fc7c338b643c0d66b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x11010801010004000000000000000000, 0x44446c5d4045440000000000000000000) :=
  checkBlock 9 8 19 0xb799b4c4d96641d133bd964cc93cf44bbbcaf2670f6d82bcee514fe5d2148b0909312ed3032cccfe69b2e0e87813659c7db612359ccd9667779bc1fe4e1a64bd244d89b2da4e66057974b6939ebec43d7e598d339837accbf3f9f40775bb6d0a5f9264d9f6266db099c8e1253b2cce13626cb73b96c227618ab2c931b4850bf2ddb63ed2642967270a765891b2ddf0f3f8659261bcda454fe10649ccd0a3f0b729cce369ada61f68d174854b9448a825e67159ea3a24c53abc92b6cb30599fe6653b2e8a36c32cef33065c4e56a723afb08facc9f34e668b9f707a891d12b5784ad152dabdb659891abd0f65d1436e8e9781fd5f2b79cf5358488545432e4a1e7178a816d3659cec1de9b87b2e67450b31fcce4986d7d8fb3d07d6d9266999623a9336df61261667f659a7333ee0e8bd4424e4a7989789395abc97016e56af4cde687b6cb3049c3cef99b2e8a23edb24efb44c51c7f95bce7a9ac248247c79839afcaf6d9661f7271b6afa38db4bd5c4da9c498599264126c770ee660df233cc933592ed3079ace3e0972bde65b44c7f9e86593cd33b824da6799ac2bc9e69b2cfb838799a73b24afb05796c7f43eaedb5f8a692610977987f43db624adb06d3fa1efb3cc27c6b39b4d26093ab96c3ed06f30fb3fb6d5e1bd07049984fe9f07f77a6c4989f8393628a9b7786f579a72507f43cca4da9ca4bed965910a4988fb6e1e11436a4c10737caca799b2c853f90f1fc852355e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x1010801010004000000000000000000, 0x45446c5d4045440000000000000000000) :=
  checkBlock 10 9 19 0x1a73f1e66d9a7030c6af08dd04de1e67b5386998448e063cd26fb1f4833d08749827c8a439bd9621c3fadcc725da70728a24e0e0fb36c0e369792345c1bd961f72545d265b0799fd0f4992346d9687998d340cf320679a9c09f999b66a5bc6c29e7e978fa6c4187d2dde6898b76991f1e717499f60fedb3ed5ebf1a6266db15ef38b8d33cd4e40c49bec1a7231e6932c8caa79e85bb4caf2cc2682be3f45215b669a066f0af1e87f0e73342bec09ab326cd38fa063cd2642a9e8246c57b6cb3087a07578f8d32fe3646c5b86731da70702ce0e9319e6b039988db6cd38b9bc1b53e5793649c25d0a5796f2f5f92691a2efb07b33863c5c933992f51cb24b90aa7a4a244b89b10665857c5c57afce62fc9aabd8e412e90f06d99d063b9bc4555e6586dc7e1e5d057cbdb679a2e8d30836d06c70db579267f08eb6e3f0f10621e7b20cce4f5153fadc0af87a2edb34cf3246cba2a7a9a99447d7e659660d32d849c4d8f25398771b61b7355257e932cc24e4acb3f9f41b70f2dcf64790643834d6e31d2665974929f4fe21e5d4b9440fb3721e661f6932bcdb3f83cdb6659758e0b349cd51d92883a4c49b2c15f1d6dc7e1e611485f9b453c0c36cfe639e6af0db3388783a4c49849a9de606f4f9e6850d6934551f6989708579abc25e5e6f6d97c12642d069223adb8fc3c40e3a36cd39786dc3cba7981bcf6419050a106af0fb37a14fe1364f0599be367db4cdab744c2436d5e4d465926819cc8599847db7458783d926f3041cee06b310649b6c2e8cb4189e8f4ca17489469cc1bd966da158e0cb229f42fde636c24d7ef39e9962fc8a5d3f845d0f49b6cf310f49b2c4d60631a2624a5965a1c0fa931ed8e39a062fd12b3368db032ace766d881a6ca724c9f39ccc214cb24ce64d6066d19632c23edb33c96468bc3c196593690a309fc41891c0c2fcda935989ac0c8fc95b61b4611646565a0ec7a8836e3e77a0e2069b29c9327ce7331b6af020db64999c24e46af8fc3c2c8cb0af24de620d97452e841883449750a309fc438831ede613b818f66759881a3cbf0859ba0caf0ee30a4db60879bd2657974591846565b1e820dba2c7c0832e95e3d21e4d338af3f83ceab371150b411b61299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x1010801000804000000000000000000, 0x44446c5d4054440000000000000000000) :=
  checkBlock 9 9 17 0xb69f1094fc0c4984fc0d1132cc2f345c44cf34984f9271325ef36595f150a31465ba4cd30794f90e49b2e261169332c3cc8c28cf645ade0640c931467b2bc5b9268b079458269fdf2cb79cf41967f2153e27c43b2c857c8f2548226b38f9a6f90d67d916a95b83995e1ed8eb30c23cd52cb4c99422e9f2c887a4d527c83fc44792150321e9313240cf25191640adc9a126f91e49f12f27c1fc7f092c81ab2df2429463ca0443d268190e126790cb3f9bc9a9930891c0cd33ce3e04466f33a9c0c97807f26d166e5988bec27c936987ca649f23ed33f95e81857a6546f39e8cb0cb3f897b2c936995e51bce2a9b09b4287b0fe26c7b3c8df1134c267113388b54c0c4d8f6855b90f31c43cf62b93e47de615e8b4742ca6cb3549e41e53ed349881acc42b4c28df61338890a7f28e2eb721c8a07b26947110cf032bc9340831cf6b31038798e9b081c3d3659926639bd3289 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x1010801000004000000000000000000, 0x44446c5d4054c40000000000000000000) :=
  checkBlock 10 10 17 0x11b071662830726d5279166db2fc3c9f4b90a981834e47073ce660a09fd72b33e816553332bd16136b72cc899966dbe612136832fc2fd8e5d0b35f9b5333d022de681a656e04dd5ccedb02da2c99a0bcd5e0b78ec0c4ee0e9bb2cf30cb9ec4d5207f3e8b78193357132f32061333d79cac3cd5e2660663a6c32d03a0a561f32b0459e573419ec1c23a6d849022bcf20f2af22d32bf599342aedb09fd04b6f35787ca35113cc2bdb681a6c7ca560aa7f40caf0835c8f2c7a084acfe57be40cb7ccccaab92667b072ae31e0e3e5e6bf5998425de61bc996d8214f6d336c930ef8185d459029b2066d8833f9133cc5f91516995b8c709b37916136672fcfef3049c3eae515e68d88d9bc9f03ce2f4530a3422d6e4986f46ae4f2db5785fb6c9e97e6d9bc17f2b34e0e899b7170e68195e2469b63a640fedb4091a41d2613e49c1cf3379070236474583abc26d26c734e2e2bc3db1d333b0839e64d31e2e1e6af19c389bcbf1ed268b0fe1a66728a8b0656d9173d9167f1b49a1066749add6644cf3045ace0e7995c116599bcae22c9334cbab721c20eb33ccd337a35528905bc5c4fb2d6651891946b716679a7ca0a355e2144f889a7d96a326c44d6e4083784fc4db65bcccb67988748c9f1239ebbcf365acc7792308d33bbdb609f236570947c8b27f1779abdf209b2ce3e5d0b332ea28d077458f91f25d59946b75488b9e4db0bf6d96615e2d45adc8709f13e5796679a0a35720db22eb722902a323446aa41b69f22cd32a56e850bf6d820cfe850f345a6d6e0db8ba350922c176823d909504b93fadc1e73b37a2e849165b59817566b7235531f12f25f092689182bcbd238482049a5b31cdef311f798b38491b1ccb32825cbcc5c9e62edb46845e46db20c0ca5da0bcd6e11b84bcc0b73ca8e361fcc728c4dadde7174fabd122fc11aaf5c9f23e491aa49b65c3c505f25c8638bf51d04fa1463d9b74184828e469dcacbf9288b05c9fcc75994654a35971322e2bd3e5f899ae44686f0f246acd733b658a914654c5da70704fae66611b3384809ad5e5691c24b6af34ca0a2ea37c83e552d30ba20e8fd043c9134546847d172ebe4feaf133a0b1cde0bf7c8bea32ccfa05b5b9fc2a4fe1fd8e8facc1e4e2a30f92e8a91e51aaf45bcd2715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x1011000801010004000000000000000000, 0x44447c554044440000000000000000000) :=
  checkBlock 9 9 18 0x26c4fb2c5b83baddb611f269ad361526b65c8c4292707f5b97f1f215b665c4c75891a6cf61dc8532d3e1f6770f6855bb4c42a2a0839fc855bd1e5a2bccb12d32e5e20f3391b4e8a17efb0bf3f95e83adc9b17e6d0d34690a3e84996ed332e0e0fb93d1d7e25d365124626c4dd26fb11adb9389f4bda661a489b0bf7d936932bc24d7e4b95e59b6c6da5eef04fb2c3ed0693978bb91b4c05b24a4c44e2aaf2eadc25d3636d5e25da677a34820fb6990f3ddb6969dc0ef699453e0f6699456e851d63ac08f3e9d65fd1eae97c4db6af0579a73d97a464fb2ebe63032bad13a391307b77bae3e3bd139783fb4c1fda65baee0f1712b9189ca26eb152bb2de3e22e89a56d32ecee44c18e6b2b0b73587bcbd232472d95b4c2a4e6598ca6992b9cbad0a17f2b0c2bb44c21f359596e4dbac2ee5e5fb4d2604dccdee4cc204c6f73bd1369cbc75907699372365a1c959232344b6db4911a7d12ea74d8af041abc93a3d1429d2e4555f2d5481ddf71517eeb09322abca75b865cad174cc29c2f94e9325e5e3dd7e4d0bf5b93e23afb4acee0feb727d0a4bc1ef5795afc9f49897a4d2327d966369bcc99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x11000801010004000000000000000000, 0x144447c554044440000000000000000000) :=
  checkBlock 10 10 19 0x79cb4ee19f1565879cb4659e71509aa1cda651e61e72b49a222ec4799e7320c24ea27f1d6ef65a3482097699dc4559e43b2c4442dcc64db6c2a50ab332a2a4544d9decf21d9612e87256f73ac48e76ef69904de0ef5d857c9c2ecfe973bc828d0f76996e2cdde057c1d96699de412051a6f9282227f2dacc17f2b2db4c0b72d9fd6657926eb08d8383b96c655b82dcfe7724da6444af77aec9385d4d902222eb19ebb0eb8895e9b778599265d848e0ebb3cceba38af779051a6124e87826dde40ccda61113d891c45de41759be2e1eef311a234fe308e6db09b2a4ba1d66146b2c136832fcb216e654288d57841aa47f235962d4c83cceb3d9a634d960b33ccfe852bccb34e560e60fe5496f57599e616e5169a1421c2c9edd659c4491821e56816993254b2cca2d021cb711040c452ef334c19502cb16a6d4f45097aa849c9cb7234cb34e8a0854b9047ddb6721b66f3ed398885dcd449a349b04da4dee75996d30db136937b9a7253cc1a6bb26d1b1705bb6c9b32e663dda66f06d446aa12616f4f23e6757a88759774725cd310fa896672fb117759a64da9cb60fe4d9b448c1ac929336b4c7bc95171256593688a340cf9588169ccdee0814dccdd66f05f8f4b21d6cb4690a234eb2ec9b10f49afcda990d395824cda6b4da9d0e136eb45c8109728a9c7591a4d97e9914e234d30cb469fceb9587f2342350f2b08742b4c69c5c82444934d985671d1b62a56679887accaf4c867bac933ccd35382a5d6a722e092964c7356d9e65488146abc102673781ccc25b3f8eb5483fc3cf746acc214fe1bd4e49b4e56031cacfe06d978fda64683be2a36ccf95cccfb47b2c939230fedb879ee758a979865839cadb67f03799d0a65a1c93998379fc8d2a4ef454d38bacc0c679a0c39b6e9e1f74f8a83ce9e1fd967598c3cdb673045ea25b3fa4e46a4e56af20810e5b99836cc65b8788749b2c26a7798cb6494814683bcf731b6ccf11a2dbed96af3b88726643b4c8d03fc9596499e6af23c196d337841c8e1e10a6b133919e6cb24cfeb383824e2af341c1e66769ccc36e4e1966f36c612a666699fc33d96599266dc3c174a214532369526b11f9ca5e36c2474526bacf7888db579a622b3306da66837b95e0ff2369c9596ef03d9cc5b2ca05361f7270f724cb675b4caf0cf9aa22a90996d8db9387d9e6af1cd361eeb33cd520fb39a4da63f0af758da15edb3ac49accf33f84b5e6831d62dacd5347093598732bcfb3ae4e0f357a2e7d9653622e9369a057e7d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x11000881000004000000000000000000, 0x44447c554054440000000000000000000) :=
  checkBlock 10 9 20 0x126a71f44462ea32fc4d911111a0abc9b2e4fadb049ccd521472b12b388a928e668d3e80fb2b40c3d4ecb04ba6cc62bd37418b72bdb65f8b708d549367f19c88a0eaf09b57b6cbf49bec1768d5493e1e7351369923446932b95794e099a6ca92194f2b09f5c8579f53253c7d961273326649a64127335483bd1b334582360e87d14b93bd3253b2c49865a8cb79993308d4ca8dee1973377b6c032e3e6f49aa49f9990f53bac28c9aabd1a0eb8fabd365396ef3178ef0a92de66fb3cc2a4b728a1447d4623b337584dadd1d29df679a4c11b413e9164c8a775849a345ba6df6af1324ad115495e53854bec2647f519529b29cfa153338e8af0da8b1f457a6572cb9b895aa4549f43cc46aa4ee65a2c4cd6e2ddb66585ca4d769929d0f3d1de0fa8124c994d92b06dc7c92409e68d041c3e5e7584bcade69b5797605d9372fa2ccc4bd765166687bec17f25a9a2e88926eb23ef35b897846cbd9745045bcc934cd05521ec9383ccde9354cac266db3cd6e2dc8d549dc126995bafd7210f5da0f3305dccd6e43cb79bbec228655386520d32eb266f3099c959679bdc3cc47de641a656e3cc3cd5e2232775add36db0eb3ecf35b89954afeca2bca915e54875abd726f08d57b6c2dc5cb6c2655253b2c25d16bb9992724eeb41cb74988b0eb57a6cb7798bc081a2a6d4e1f67349d5e7784ce1e8b26624e3afb23ef30af318fb29d2679bad6e55c4c91f49b2d113ad53379e9340cb31cac1d6998e8973ea6d4e2fc8ea7c99079cdd0f468bb83895bcd7e930992c9071d683c7d1a515de26425d1adb44425cfa814db2d461047d8fb4f9740ff0726caa09e9b05d4da5cfa8113737a647d8bb1f697a4c47cf2a395843e56bb126fb28e0e7992f41cfb1f66d9970f3cc79bac40a8d368d5783ae56931fc369272e93220cfe9f3bd72611461533345849cec106939accc9abbc4ee4af76592f0a392bdc28e4f2b077b2d464f973336d82ea4c8d256af29c36d334d97e49c95f6045aa65f413ec54bdc23e9753843a5d525bcccaf0fb578b7999fc5f8106814dd055e99a8de715 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x11000801000004000000000000000000, 0x44447c5d4054440000000000000000000) :=
  checkBlock 10 10 19 0x579473523aa92e457831a8cb3308b94682ce8aaf08130a8d3654bdc184c61955211f7b9d64d24c26a0536a70cb5c81e4deb328d021096594517051cb66a69bccba3ec22eb32e82ea8c20b2cf357984798f3579bd1a07f59944f31178e9275c98509059c9cc21368d7d82e6664fe1335212d379c552615f2b11d46cec2bc9331c249b97e991279e97e17f5795acc01de671d9d98546d312b05f69c74b951824d5f4137849abc6980e6a331cac2fb4d264d90a1032b26d5e61848519dcbf4cbcdee11393acccb065c8ca279bacd30cb07f658f6eba39ee16c6d69859996614c82c9fd032b11503fa1d02cb4b45a0eb409664ca14205a63fb2e126512f778eb34cf332cda196614c875b2d029b53a7c21566146fb1135fc9509578424929e4c6af196146af1decb31acd1a1966124efb3bd3e065ccdde87acd0e28c2134746abc9b7989907996c5e7f1e68d087265665784cccdd6469e72b0fe1e671519dc5787b3ccfebf0ce1bdd6798759e69957a6c2be4e26b418783ba8c2fe4eaf26df616615e51cbcc73579c55263bc732347f0fe93063778319dd36798ef4f847e6679cf52b0974db2d1a424cb2e53204da04ba1b5323e9dc11a61408fa1f532cb3f84ae3a5cccc1de1e7d424f326526a3031936f328cc2146633cc07a6330a34318e651a64fa26b251e69b26526af0cb2a97226c4da348131849ccd0e79826d0a24ccb2be56630619abce1226c4b95e8d1fc7b046cd656f31064ba1cfa0832a99c13f4535c44184ca8532caf24d32b37b88facc578af4689344d7e9922c2fc5995e8d3085fa4d0e17e9317eaf4ccd457831abca3468f617257cf532ef5db6c6d8851dcaf03b9468e8b21e260bf51d5d2d2bdf68b834cd66d9bc5166696bec2be8a8b0699050a5f844d164cd237d9748d3b83ecef2344d5f097984cc3c0ee999e851a2d7f1313345936f30bf28e261175fc95f6698bf17efb26c2367a8b79c552611348dd6798b33adde2d227090599bdd681264167154b50a4f6226521e28c8b99a2a848a34c8a3799020934468b3d1239ebbc8892681265d69b5390f03ba8df626d4e5b04dbecb65d22a48d5e539140d324df65b24648e0e89abca708129cb69b26847e672f3ee2b1702e9dd521365b53a1c23b114395e0f3071949b26a6576b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x1000881010004000000000000000000, 0x45447c554044440000000000000000000) :=
  checkBlock 9 11 15 0x9b1064da6442ba6462a4779bc43afc8388826ba406339a248b171234449a0e68d57a657611a4dbac1dc9b3094ee9074bae6ea913254c45960af3983b90b3922f112bcde891060e64dc8cdee90fe0feaf26e462bc9b202f73ace61365da34b71fd06996d8e90449252e25d525ba9c4446b4d923504af44552136eb2bd6e9979d147583acdeaf32e6a26eaf2ecbf3f83fa4b1108d9bd5e21f416590f354d875cd432cc63f9334d826d96874184dbac7f5fc46722ec5f9067f065c1d7657a345f83bcdecb21cfe5785d1642ca0c8d39a6d3220e7f07341a6c8d15e0fe9b659761d69b2bcbb6dcd5d2222445d69b03be229b9bb2c15ecb132bb9aa340ae8f21d761e643c4536bf549f424a5ba6cb223e85106af4451211716e57bacde897484dbec2366f25d365dc45520fecb14e891e6659d6136cb2dd7647a642ecee07d3bcd41be369b6596ee914e1dd764daa50f1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x10001000881000004000000000000000000, 0x45447c554054440000000000000000000) :=
  checkBlock 8 9 14 0x136af3e964b927226d525c9349f1840deaf28ca94982fd16a33d8474c2a32e477bed3e8914127c2bca39a89713797a8cbb2bd3625ea33ae727d2c817e4d9ee93453c897146539ec5b89720d5e1366553955128115221c5daa63a2bc3c87f2bd469b176a93e88706d799b6b73bd720cb32c9c9b0fa8e9dea30eb2ec26d77372aa8ab709b9bd1649ae4a28fa055b2d045fa7b1d9baa49a0fe4f841a6e3a59308579bcbf2dc1ed4e4d87326d5e0feb741833add7e5510e16e874189b09326d0a4594633adc9f5fc741ac3fa0c935b93e0db41916b75fae51299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x1000881000004000000000000000000, 0x1045447c554054440000000000000000000) :=
  checkBlock 10 10 20 0x5186f4d97e14ef38a8c21065f98c15d5e65a6cfa1e6619c9645189b3782bd46eb0bf22aee2e28c7b26c9353a24112f3378bb15e53a25152a879c54fae9018d3693578792254628d6e07965a8cbb2e5de1f42bcaa1b6b93a4ef17651aa4fb1f3ec4487d996795c96e04d3cb2d526f1450b75da4d123e8a374a6e460de4d8879bc43d6e9b57bec57a0e5196e28cb74d831a4c99946b797aece903ec7d462372324c44a8c51add5edb8b822492af0db8f84db6d1623f153ea8c1fcde3e845a4e2a44aa41fcde26c54cc4b945adde6024d46619995e04f915465ba4c24c7320d76519b6af8ba2441d2636c28ceb30892409f55e4f96ee91e6505967588bc5428c93413e821de65d9971540516a908ab2ceb202a09f43cca28b5480eb31c8cee1158b904de5522a27b4124a0e7d57ae66a0f624e7a7908b9d7338f8fb578b702fa4d0330a8c1c4de43c7dbdca30a326976db9cabe82890a0a249b518ee65826e0244cd5395055ee90f37d84f6827d079d165616edb2ecee79024cdedb2ee8220c932edf6895790eb91419e8fb44a6280845aec2dd163ec0d0ea98ea3451a3e12651abd36196a32e5de20c57a8cb95b85cadc093579470f92a0e0ff372355203fcb55f311369b91a55126b95b84d9fc4d8faa3779355111a1fd2f36ca34d9722e4a3779843bcb7988bb5c8a310eb71fcef3385da6d26899189f897a4e1e3f97efb17e1065fd44b749883c8ca92dc30a4d5ebb044a355e4953628dde09b9190651cc4b92462bd46895bb6e2e2a4b70b736d1a3cabcf70bf54844b6cbf5b9fc1029b1b6b72a44dabc9a498932be6211a4d934faa37987f2a50f08d549f41750a16edb3cccb2ecdab9026d1aaf29c592a849a9c49a8c0fe8d5dabe621069f5c9844e42dd2646aec5a16eeb1d69336d030f34d9b649abc1fc8b9cc9357a06bb2a893147030bf79cfc5b8b74991a0e6469955ebb9891705f9073f5bbcc3fb6c6daed728922e7981369f235d66dc8d2f12f1768d91aa4f398836d5e770eb3cc9e3d94e9b3e92315e235d6819251edb6771d647de66d976890f336ceb5bafd73019a824d6e77044975235781add689518579dd6e8d0fe1033b8ce8b3cceb0f2a35bafc1969328c32d46f70cb46926f39e85b89311b9eaa4a72dcde4d11b055378f2930de3cadc379ee61b2cc48d85bc6e63014d857a6c21516b70f35b9465d9268314628c7357a35122dc5b85b9fceb79a143cd465ba4d7f370809b5e617ea98185bafdd62dc116b726cee65a3416e7f7988b81afe7e152eb2dccb478b70b741a4ccb5da1e3a99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x1002801010004000000000000000000, 0x45447c5d4044440000000000000000000) :=
  checkBlock 9 9 18 0x1bd2e41a281d6af9ecd4176839aafc8a90f11b9ac557e7f10f338e63fa6cfa22202d9fe666f22257927179ad140bf408f6b71fcb63cd371d9c964126633990a17eb72cc5baecfe04d93666104c64cc1373b99a3f394462f4516e16f1f8b888ccd3b11743e66b340cc71d379f6890733b93612eef2dc1dc9b99974de7980b3b0c5e6b2b26c5b89b7585bc3e3e809272dcaf26e2e6f8e846a4c9a8319851aaf2ec4d428a34ef6588d4981df132d91a633cd5e0ef3f98d76770fe1fcaf9d846a4caf8b9e6061578e68d1bcc69b3eba411241a6c8d33835c3c469ccc702fc8b412e9fcee3cc26cba7f6581fe02b749c2bcce10f2bc9a674d8bf234fe42d0447d3615e8d26cbb20d125fc445a2cc1cd5e8d07f65826a4539a355e499dc11a046907459dd04ba310f459338da1745939a6c445361374105f498c6453fafcfa991f62fcb726e662253225b2710f3b99657a6c3689b4088544adc3ad1299918b709b99d154925ae946e2e1172fa3417e7f26e6696add2f7981ce5e79849cbc1125f49bcd5e10f3dc932f45d375f041aec9b2ce3e6595eef10a2367f7981dd1a7f2ecbe4d8449bc11740c8cee5b57ade8245caf40cf32fc22f2749a3e65ace3a25a65d5410b0187c8c26d3e5f91f0312b2d92b4697e19d369321e43d26968f76590a24af713377c6d2309399842c8e030f2d87d133879ee934b47bb2d660abc8e0299c3cf70a7c966612e6f2be4f033bebe630eb599765b97e4cc3fadc9b2ec4ccfe5dcb4ee1dc892fd2d3a50a09998c7f2f07f4d98ee94983a4c246a4d5f17024a4c5fc0cc657839abd035d88524caf12d40ca33980a666b09 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0x1002801000014000000000000000000, 0x45447c5d4054440000000000000000000) :=
  checkBlock 8 8 15 0x28c4bd5e9b08b5b9662355e26c41adcfe0ce20d6e3f91b452e5460c746abcb33bc4588b578bf20cfe87ade26890cb5195e1dc1bd26af27d36196a37787f28c20d46249669b79bdc8b831afd5e0fe890675c8339cd12af4682255f1777820c419549a650833387f57a06895baec2e45c98489498426066124c49abc9f0614295e44926b37b82256e4697f032cc3bce61267f5f85c9cc19ce6891947d46abd761fc21e9b5796e13737418f35fcbc20cd63f9125fa7c449768d15e262b73585198d1208d39abd766507724d4610987a15661666f234bf5c9ee0335022abcfe2cd362bc97adcb326c8d08d3992619caf5b95419d665197e1742dccebf3bc19d6e5995e8d89ae5120891fd4659d149e9f42bd1a4fae5ee024abd728d16e778fe2bc418fe1cd5e550339cd5eb946a240feaf9aafd7711 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x1002801000004000000000000000000, 0x45447c5d4054450000000000000000000) :=
  checkBlock 10 10 19 0x9ad267a5917e0875dcd67ab918413eef898b30af37a4cfb27dee17e935da24185093f9d238879abd3616f1709b5796e6f425120f7390b328e729b10995c9dee05f9e6731707957add760ee2bd7e7f07959a6c0faa303eabcc29b194b20c255474f2f70b3308777796ebb059c7cde7d817ebb57c5cfb2a86f13693bdcb72ee3a8988a049e8f33b8979e6af4d83f95e15f45799bc874240ce103339c9e6184f34551851cbc16739a29467957828c8a7963c5d121e6af0b32bcca5bc242bceeb9057bcd723c8ee930339bd090849354663c5e3e28c47ebef30b797a3646cf32e4f31744d5e117579732f0be0df3b579665c98ef349a262a1cc0c69b49abc1e50947cc218d12a311f51bbc1f5460939d9bd5e172af28c8913b579471f8a9661f5091bd36f37b87d424112ef2de3e49c5c22e7f2d9121131f77926b30639185cc953922659bbc89ade2eaf5d8266f396a922cd2624f031e6b308acad0331abdee0ee7f10f59a4caf80857c042cd5e498ef1721d7709059b2c772bc5794615e5198de6938a830abc498ee57c2602e90ee0fab30eb4f967013f8f321245656af1dc5106f456563cd5eb34988ba4c9ea02af5dae40be93519660fe5197317103519260e64999d5e615da266a4f43c9d2af2cc3ce7a3bae41fd467598e204b7578b326b1730a120f6810f3359e4de8908984857a24935c840e6b092e4f60afa589b1de673574c04126f3848f24244d5e69d98512126891e4cb59844cec4266af357837cf50122418c939d9e6af07f3eacd72f70898b879225268181ee2e439fc3da4d660f2b92125c9093b98c8911b449132ce565bc5d5ebb8e84d857a6d665185983ed24c29b1ddee0959fc823bc7d76791d60fe20547332bde6438598ef5195e63d162e04dbcd46612bc6f7b88fd1443a2e615da242bcfa458eb45e563b83cabc3f85bbcd173c9bd121bc49912af2cdee2367f27a44abc8b5dae6228d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x3000801010004000000000000000000, 0x45447e5d4044440000000000000000000) :=
  checkBlock 9 10 17 0x3f9090c27d17dd244a4c0e92f9fe2e4cacc4ecfe061249fc7d2252639abc1d6731fd3e20f115f9098a95e8f88fba435a640e9309766709133111ee505d31d2488e8419fdd3331454ce2247cf723e7ba0c1fd5e46dee99afe7223f41749f48923657849afd1b7ba667603fa24e942666971115f932538feeb22e8fabc11b1d7488a88d74d06128883d902975389f2fc6b4c9249c87f748338fe19c7f15c815fce40fe1ee8157c74b6e93e85797e671fd324bceebe9b0267619da668a4ce12166c72bc9312ea71035f95f090af164b63f82da6c1fd364555f239d9f68210432cfa9b25c26c4da650929cafa2c8c4c94e938e82fe6657d141fd2ea73ec106bf2be8e47cf710e3facc26cb6af08e964c611f2d9653647d66bf9d9f622a911749a4622e9348e12224205361268144a9c3f83f87f49cac29c9b1f74863c8d527d1335f9960bf33849a1cff3307f65bdc13e7713e9325ecb2fcc71524817f493ba04448895f93e3fa4cbf09a0853c7c27b2f27cbf0a73f93ecb40c93090fa0f743984ee5381f6833f08165926874dba401de765b2ea6cfa24d4ea98eb4c126eb2cc20cfe15f23445d6991321ada64da9e8a2fc164fe3681fd06bf54a64a78e83ed27150bfa4c5c112eb26e2f2d046cfcfe4f9365781acff332be8a2bc9b96c8c4ce064543ed7f336983b9365b5791b34c4c97c41abc899664ca34ff4109ba166609335a253253c7612b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0x3000801000004000000000000000000, 0x45447e5d4054440000000000000000000) :=
  checkBlock 9 11 16 0x4f4124c29b0899986f4dbdc226124fc1d3158ba125d29cfe08a96d5e5d4d824c9b9aa9da6811f624e125c9a6095a8d2657903092e66a1667f24e02146810af849f6930f23dd465c9671d0a38fc443ad665187b902b328e13350bed34482f9ac7bc441178890512203337b96c444821ef132fa4c14715404b649880cd612b332c22b174085f0929b499013de3a1d71f8888098c2262a40c266aaf3087912f1526b01109308449263f98f4114174c74f2af15e24d013c86d0eb499e512b937a341bc18e123a5094fc54475d61e4ca2cc9328d1228d36a74082d86b699d28b0832cc9b2bcde890771666f22c41e5b09a495210957a8cb30ee579bd120a32be130715e51a242be128b498930549fe7e8b4246f2266b152121fd311ad163785cbed090fe4f172d327ee98ec051ab70204929b579465c828e5f4147552133a0c74a093d26e3a5c9356e0b3268a344d5e9aa34127414d50226abf06523492af2a875acca38ea6c458775788b3697e0aa833f840d151d0499aeaf1351add120899e98c47e56a904f8ff119995e8f8af0759ec9a7924a6c0ce819d6650eb37a6c7f2691f27c19d36759bc9344add4e2fc236b329e7a51849a8cb34498d3f11f1fc9a47c5197ccb599724f95e8d126126891863e147378e81024d8fd162210932cf449a24839a823a575f8fe4d1dc4757eaf27e769b0a3a0aa5ee2e437a4d03136af42428cfa3ad0a81926849ac424c7310b999a8a17f559c85cafe7f1f27e1467b4998e166a31fcc757c5c2cd3618eb305f59a4c9fabc519095994e6b05788d5ccfecb319a80fe6f4d97f350439fd365f93c3ca9d520bf33bacaf0832fcce3ca8c21d527f27e0bf9bbad0a8195e4f0f2a75bc760299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x1000801000004000000000000000000, 0x45647e5d4044440000000000000000000) :=
  checkBlock 8 11 14 0x1334588b3b97f130fe147138b91601948d339ad461b45fc74af17eb945c4d1b4ca241174d9e465268eb1667f28d120a33281bdf7374d93419d462a88ea6cde894ca9c26ca7269120839162e792a4893ed1a0938ecf419cb29b0a31fe6e07f9b90e671b51a894caec0a789acc2d83fa0d32bb099ce4a98b89b0ca87538892fd32eba2875887819bc4da9c1d663379f68901b46759934620fe36a1cb2990bf2c8ee0eb599bca744aa63ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x1000800900004000000000000000000, 0x44446c555044440000000000000000000) :=
  checkBlock 9 10 16 0x2dd0a6314622d6e69a4c16eab40cf354b3c1fca32dca9988b7202a93dcd37981f6ab40d6ea9679d4112f754851a7c24cfa8bb64ab075a8cfabb73893aadb641d6e1ec90aac7f2dc0755bbed1611e5b9a5565d810eb7214d28b2ee0679aa59f1102146d98c0546176eb1b5b6202e793846ceb5189b96481a4c8736d76e73f82250af306942c1ceb5b99e99069c1cf311551ade12152cf2edf611351c7ccf0cf5d9a7071f6f32e82ad46bb1e6cf1ee67c9cd307ba8e4e5d8a33f8cf549a67507da8d266d879b3d52698679b56f15928b73cc9328ceb0a955bdc146a9559b6bb0f34b952cf88888836aad6f133ac7f06dc9d26494feaf0ab519e6f733c6d8da21cfebb4cbe488867bad2e1f2db20eeb3655e06d7ca65761d6cf1f69703bbe5b681abe4e2ec2ed1f1141c9704ca0dd60632cc4576e704cc45d609943c4447933355db3c445d607d75c44445d67ca3cb6db3f87d8244fb1f3dcba0f67311f83a2a8549bcda64442668522e8324de63fb4d6eb10854588357932132af25de63cdb669824a5d265e6af08583b4d26146b70a3899a679a4c0af22d56451ed121ed26858a8236612ebcc21442a4c419b66779b1c41842c55b636c6d8c79298463a65e67dabc8b8998978f975e63ed6e0f65bc6c8d88dc94b78fc1c5b88dc5cb7839e71542b4d62042c1d6257a4c22e2645444e7e8aa16361167b88aac4bd524543d893043c94de851762f0758b4c13b7da2e73cc64a0f6fb83841df7254f82228945c4c9aa5efb55a8db220f3308742a2210a44c855621425e738da22ab13e936c92efb36d9ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x1000800100014100000000000000000, 0x44446c555844440000000000000000000) :=
  checkBlock 8 8 18 0x8d9fc8dcb46dc0412788b9cdb8f90f019e8313889e66d8a09adce4909f799ce08539e6e3da0c056e70a0cf70429ddb63e4db938888879dc88be626919d71f3dc07a77216827bb6dde02e9dc419a50a36c7d6e70aac759b624c46e1edb3cc30acdc210189a2d6e00504aa338f9624933b6e26738fe73468e12dc5b8679ac20ecf709de33d6e851852680c843988d2de0211735adcef385270f11b6d9ce11342c7d6e70a8c6d849b3d6e2a91aeb55abc2bd6210e7f06757a35b60af6da3415ef36dac5c2c706d55847cce836d81b71b4448373d44fe15e2c5cf23282db019d62cf3e647070fe11b249d71f1fdb655839cda870927f2bd6263c4488833abc871fdb65582ce3703008efb36c9287954e6af67cd51a1467b111519fc1b673c44fe1b67357a341b6e7398db518979cd260db8d9cc6b57aaddebb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x1000800100004100000000000000000, 0x44446c555844450000000000000000000) :=
  checkBlock 10 9 18 0x152b73cc152a3234eb1d07f2456e79ac4798d35b9b6046aec59ac49f3dc1c39d4657a0e5990eb71264f9ce57962f384851c1c0d64549adc28caf34d26f37dbe4588d37c9c242430b6c13f3511f339ee84bbcd32a65ef9126e15184263ea30cf559176d8837dabc58884c7dce7db4c33e6a15ecf8e8578cf549bcfb708e11a61f67f41abc3adb6911b5631b034cfe6f709f20e73fb4c48abd622bd9f075b8549a6f70eeb10a3808499259efb799741dedb5196e0afa08c73d83cabceb31cd34d4def3075bcc49906cf57add1a0af6dadc25c912ebcd6339063accf65b88d0d641add5e5d8790f2ef384b7518639b4911ee5595ea90af7091a2cc935499c15691162c78b9ec0b333c6ceb54875b6cab57adcde152cf0ab6c98e7b0d94f9b655a8c57875a4c1ad261d50655abd9e51addf62a46c86f6786798c59bbce1559ec1d6796d875b6c8fbe4e155a8c5993f1c2b30ab3aa8e262bde60efada8db62cc15642e10559de42750573a9c234abd9eb745c44146db558ef679e63ec41a2c28cbaaf5b80af67c5e4e19e6f7795293054b3cdeab0e7778c679877acd9e0ef2cd9e6da2cfb55845a8c3ee42cf5b9a6221a622eef88a0e2a4d3798a967a4c34d2624de6759460eb4b98c16cb388bbc1bde683b4cd2ab07b8b9161e6af37849915561e68334cab0b3799a62a10647de6af67addf21f63ed5e5187db3c3ee42af15ea38381f645d0642af28de6930838d9a625f3b458799bc8334c45822c5cde49c54fb09320df66db3d5e34c1bdde8b46c5d3ed52b7069c1cf3379073cd1616ecf7d80f28b34c5a6f3ed52ab7082dd06af31c1dd562bd261071b083249ad6ed30ab318af6d8d32ac59875c7da63fb9e0e0e735b4d6e15ed379c241c2db578633855659857b9da624e75a5c2bdd631d667f18e8bbbe2209731aac4bb4c319a6b38383d84557b6c70b4cb35b9bc0174fe8388b3ce13ccd34b92606f3fc45073cc8db84499e6d35783851341abc418d637857a0c931fe6ed35bbed6285 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x801010800100004000000000000000000, 0x44446c555844440100000000000000000) :=
  checkBlock 9 9 16 0x658b332cdf25196598659eda6b710f659e6599112151613fa0a2ef340c0df2b79acd5e13ecb2647b0fe0ba8d20d964cacd8e4cd170b68524325698b31a6f345c05f549566f1f4d23da162a9301dcba613ec0df33339f685559661cecb039e36cb37adc3ecba3ecf6970da1b56e3f9260ab36984fb4ba15a643c87a647f1561971f87865976423f9841bd960ab8dc7e1e3f81566fa098455a64fb90a155e08f2ea0c799263789345c7b2cda63f1663da5d8eb10f65184c6072325f217d8d31a651c5c4b89357946fba2865acc4eca8a36a323cfa2cc3cb2c8f37a7c59857b2e461f6599ec2be46166c72bcde4bda6cba4a42b10b39d858b4cb328d0f1ceaf91a4e4a19623d46738f69307da5da612587c8d96b142831d267b1213ec0d2b0819ed3e0fa9f21546fb0af468459ed264cc1fca3929f43a8fe1fcf6fb4fb2e22d9088b2d3e45c37a2c8d881c4516cb5983abec429231b2877da4c4467aab10f4588aa2ca09ce931f6ab90b2c445161171149596b35481268587a2c4c96e48d2621506fb246163233ee1e126fb1f64cc8e42ab11ab302c6466fa09032cd32236236679198cb392848db28791491a5f217db2d5ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x801000800100004000000000000000000, 0x44447c555844440100000000000000000) :=
  checkBlock 10 11 16 0x6f0b354811e7d22cb6ab2a5a663a4c246bb0bb479236590e5b966a9929d2cf0ce27a55579524242a612e98a8a91250dab33daedce1441fd9645acc2ee1e0fba29d53d24832ce64959abc5d88b1bd66a967cd40af15eb78fa4de65d8235673502c9d42cc9a3acd51abb2dd9e9915205557cd446aa52628c46881cd4518ce579d4fa0fe9ea3532bb15245cbb46b65ce28c57bcccb5b8349333d0919e663a2a423f9d4092b32ae6a4caec37822d0e59d452134845b2c7d8fb559761e681add172109337a1ceaa9095acc59b2e4e057cad266954b659f1104cb2cfb3ad5e0933992ec7122b72122bc9131e829096e47c8fadcf70c72bc9290a4c7e085a097455a13234bb4de644465888c9517599fc8d007fa0c8cde6307f4864679a0d962426355abc07d338cb3f95e839a859cd492833c6d3236a6a6cc8d1abb67884d1c167258fa5c3ad5649abc1b4ce2461224497c2596bb0748934caec97439fc59849bacf32ad5e3f80ff4788a65768d09357adc21556424fe48c1fe4acb17576499091d242aaccb24c42accb702ad0a91a0c6c1be4a84a5e3e10b17495b2d373ac40d285599e621eb365887aacabbcd5e26aab32d4602668f2b59a7c25e1a50ad3308a988847a5ed32bca92cd26ab7b8519fca915ed32128d12346a642a4ea22e220aa8d4caad7624c87b2cf32ac2ac4c666cb9eacc2dc8a24a6320d964952b79827a8b37cac2347f2a682cb59abc13359cd506558578834c967354687db2d52bb67846aac21335318fe46b2cf30489665d41867a0cfe558fb043a3e1232df6491b44ac4ad23a29247b9b6a29946aec09365cad232de120f37b8fcaf2e8b32dcab2bd0a92b4c2455679927599762ccfe1ecab2cd1a1ce57bcc2467398e56798f63dd568569a5d62f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x20000001000800100004000800000000000000, 0xc4446c555844440100000000000000000) :=
  checkBlock 9 8 17 0x156d9126f90613a86ca7c2ad5e42b3c978884f99eeb0af67bcdf24c855b6c156675da362ed2ee758888aaceb01edd7116c926e71563e4222f989ac55e49b6e4e630db05d7ca8c4962acb4f82ec1855e23d76db3e96c975899e4c9fc32d2e123679b2971ce21313478f2bb559321fcbb09198cfe3ad76db3cc0793eb2cc60de6379b3d5e0e6bb0be67abc3d839be4cf57a64971326d365628d0757ba2a1467517711215f20cb5d9f5ce08ba3dd69303ac94c612192bad26cb065a35761ee635590e7d1961d60646887b2d262148779a2d9ea907ba3d562ac55bdceb65846c7c498937cbdc2bcfa12f1f0978fabe4649ac5e6196bb3645588fc8dd225de649596b173b4c28d3e1a6f326465a4279c552611f36aac2e8879bd0aaf03da3db669828a3c97c3d0365842a3caf265e6c7588cb13355a1410f65c8ea3251032ae7f116c855a148b08b5587d22d96a90636d91655abd9ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x4000000001000800100004000800000000000000, 0x20000c4446c555844440100000000000000000) :=
  checkBlock 8 9 14 0xa33ce3a19f1d3e479a36b745d3c2346dac66a13e58b2ca313597bcdf3091c2146e18d91d385e61e6b14742ee2644cf76587bcbde6f9849740b7589ee12658a35a6f317699b3e3b39030aadee0a999b2cf3678db1b6698699056e18cef34d966f3cc6386f578d3559f444d9634dce2adb679c256285054b3cb14b87cbdccf5792263897152850974695275a3c19ea97bb2cb7998b128cf31c25893c2ed629112e6c94628cb15d9ec146f77c97658a461fd9f410b127867c0d1b19ef39a9c3333e8af2a451adc051bbdf2757b83dc4db21ed76ab0a96596e819e61eea90659a5525bc847fa08f6cf45c4496836ddf2f3cdf23d877b6ce71ce79c8e0206355be5ee07f46b6ca30f380aac234fa1b72f3cccb58be479834a2d1a21e7355b3d5e06d65ac42bd1af3079ac5c215eb146b6d8e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x800000000001000800100004020800000000000000, 0x4020000c4446c555844440100000000000000000) :=
  checkBlock 6 6 12 0x18e6f06155870aacd358a1455834df2b11d6cf2ad5e4fbcc3f8e155a8c1b68e9d60209190d5ef336d6267adc39d4699 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x800000000001000800100004000820000000000000, 0x4020000c4446c555844440120000000000000000) :=
  checkBlock 7 9 16 0x5bb840759fb4d565b8a946932099819e65ba8c0799b6971d55b4ceb738c72bdb70101f27d549a6f3558af6dbdc222f955847aadb6bb046bad03888ab1114fa8c8db4dc2d90ab2ee360ef8893246c6ceb3989716edb08f4f95e5b932eb0a974aee461168f1ec99818eb79b3c48c734b8635782ad9eaf6d839e6a0ab8d98ddee923c8d5d9e63a436bcc73adda6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x800000000001000800100004000800000000000000, 0x4020000c4446c555844440120020000000000000) :=
  checkBlock 10 8 19 0x444db55932f71113e556bb1c24c875abcbb2290ecf054b3cab38622d9057b6c77aecb64b8e93ccb7698e118c74b4cf355ac4215563acdb0736c952ab0fed38b8156a391c04156e93a9768d1e6f90bb2add2799a65bac6123845485195685708e16dc6d39048e3b01454ea2bcc7588af67bcc1d6a9679465d8a32edb22ed6311028dcf013a8a9678679d467b66221ecd32ad1a15ed32ac7f23562e93e867bcceb1b20eaa967c4455946db067c7602b745833d5e8d03aceaa3808b767962ab4c8bc0ab67ac5d251854aacb70e16ca8e2e1d2ab1e68d3e4b71a6176e7748b72bde6b1848ab0a95593e5dc4436d5e34caf55bcc1ecea2a59e1565d9d45db66220eaab36c7b468ab34cbb36d1515e5db3d62e90709fd3ea33e8d90d988aac51b6c79add163dc55b3c7ba8cc74c91c2adc26d8b10b139aac48d567b88869aac2ad0aaf7981168d21d9ea902ee4735679b6429e6ab0af5592e5d9a6b17482a5e675364bb385461a6b133c758f367a2d6e034a2d5e8d036a8cea5899eab4c9345d89a33d1b2ed620af6dc95c20b163a3c33db675abc7b962ab7985d5181b6b17c88d67abc7ba8d3233c1eea36d9772f0819ee3a2ed620c6ab0ab6ca8cd370c6c2645ba8ca93a875abd9e34cc758bcc33c55aec9a3a83db3c8d385b236cab2ed63110ab7085d8c72edb673a342bdb6819a6e14781cd56af4c87bb6c2eb85460ab5798e519d454b3ce10c770ac5e6156f91f273aec578999d6ab268af3ab3c28dce1ed9ed90d9559e65dac62363178d30af6d88d798915bc9455a643e4db55932f714627cab70b6428d56bb0235e65bd15b67588da5ceb365565d8bb364f6cf1e611aaf6d887abc43d5e69a14d955976b122839d1ea91e61e6709d5469f051952f3444ea152e16c8f944576ab0f380adc3be4644576819a62bc47e46d37996eb12d82c50a3d9323ad6ecf0a3246b133d562228b819a6e190d6c7089914634ca35b95628d320b791932a33adce05bba63aa331db6758082a4d33abcc2adf2db7b851957111a6518d355b85b223428db6699f2ab5d88dbacdb02add311759b65dccc4442a622e92dc99759b7230bb54c0c7585bbad5ef367881b6c12e6773aec1f2db2d9fc19eaf6d8af559768d0af6d9233cd56e12dc7487cabde61f2f35bb4d623b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x1000800100004000800000000000000, 0x804020000c4446c555844440100000000000000000) :=
  checkBlock 9 9 17 0xbb07f3be46b1055c8d462ad62db1ee0b142bbd96f90d3658b12ad0ae11016d96270846a5c8d9e6cf9c855bdc67b8434cab30ac50a2ac7ca8ca90930f2bb559526793427cab518ab33d52752c6222ec126a331e3e36d760fe6158c8c8891a970ef2a4bb248fecf74897126ab2c42ad0a88b843a5d649911162e95d8589cc54aac9321d96cf11106d33d62e95d98e27cab51b6e667d0ab6c82c50a79aada6156850b1489d6b7162f319e75ba55e09cbadde3e56e69c7c70b654636cab0cf55a148f90a9ca8c28dc20a380aacaf2c5a6f319e15eab3ccdb58ba4c23640cf74a35b6af24cd31e60cf1b67879c04936995eab03bcd38fa2a9322a8cfb170d32dde62a59e33c67952e93a855a4c3ad52cf152d91b65b8a9679d6221113a99c19693748f679b3c3cd5edb0eb80879ba42babd9e88add1a0ab7b96e8519e2ec935581471f77aaccf3ac45f2156cf21c1ed5654c45c28b0ab176db2dcf32e8ab07f2dd4654c8dd21e6db2ac17602b70b70eb79aacdb28ba51a2ec2bdb6cb1eef32acb77c81fe46bb34ccb09aaec8d74956579960ef9aba4858ab6cb70af25d1a69bcc1eeaf0ef5dcbd960b757c8de6f958c246d8f30ef30be4eb558ef7b90626adb3cc55adc3cd563cd0973c8ceb808f30f9588fedb32c43d16cf3ac1e7012f9ee758eb67aad5e057b6d628d08358b858e99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x20000001000800100004000000000100000000, 0xc4446c555844440100800000000000000) :=
  checkBlock 9 8 16 0xcf22e7db64e10e133db2ab2ec2357606d70a2db2b3097059c5cda679bcfe46ac42ad9e19eab70836d66579fc558972adced3588d90cf5985b12624f3b5995e2ccda6f589fc1167db6556e188a145d9031d59e8a9ce08d4b952cf39e3a1a6f72ec57976699d46793f157c869c5424e4267b65c20499fe6a156af365c246975621d6b123a81976cf0eb57976db0d38a99ee18d80c69755b3caf1561f6ab27dc273b64558ab4b95e0ba5b3f86f46ac6228f0f71fcc63dcbb34d560ea3ca4cbb2227f6d8930af0f6ab91966d970a8c47da61a73313975a67170855494669a2c34df2f709f7c834a15c31549807592bae6aaf11a378214de46be62aa9678c702ad0e49984ce25c579f2ab0613390e2fa4d0ad323562f31e68e9a61f2589fc24e3a2c5f273b4c4986d588936c89367b864a34c4bbdc1ced3598f6b1059c3cf357952cf2726d9c27c8e102eaa526558d379962f94289ebae23331a62a4af7081d5f2ab7b8234c6af1c2a967843d564f99ee16c831cda7f2261272363a3657b847c9ced32356325378db0939782bcde7f6dac47589aa7c932c4fe24c1272f7ba46758af79ac5a654be61236422aa9899e659a4c235761bc3ccde8d5792e1253791a9354b3d16cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x20000001000800100004000000000000000000, 0xc4446c555844440100800000100000000) :=
  checkBlock 9 8 18 0x6c849a7d9f1111e4cbe41627d5d815e7d2a90a9311e42823dd6af2ecfab12d803a4e65d58a7d2245bacde122af0cf8d87b5db9d560f75195e9f0b358c4424d461265b57b6c1e5b2cf13e067a164ab316649ac5b219eb336d5ee79398c4c94624aeb6582ccdf1126437b2d620eb4fb644caec2bdd607d9aba576132bb65ac5ce1d73d1ee4ce227511e65946f90de990935d83add25d15ecb0f992a221d6af24cbb749667d2d832d3ec737ac5b67f0ab7b8ab6786f588cf116ab32db21b2ab36cb109392a22124d958a3ccb07b2683ea1c4d598249cc3d86b7c9fc3dd961b67f739b562995d8499ee1968f0fa9358b6d8e0f9589b25d9cc679e43ddf22cdd23dcb179c240cf9ea4c9233cce638cf19eab24dd215697479f48b32c32db6798730e6b35d879b6c2ee4a659e6f95888b67a655e8d0ea8a851c448507592bdc88aedf2087acd266f2edce051e66cb7baac7c8e710af9759e693156b308d5991e12e47cccb3559f421479996f9097819d7113485599cea0e93ccce9346a2d9ea90308eb257b8979ef095883ac7422eaf7cc54196f937bdc48d1f578f715f094b8af1568505f429f526b1798ab196bb3642ad2e7584bc7de62464bc7c92a2ed9748599bd96b173b4c1b6af15189b2e4a1cf110b35493269bcc156579a5e6057c3d1b233e5173ce4b1549830aacb312530887aacf34cabc16699928932bc8d126d3265e60c236c94992cd96c758887aacb312587a06cb08daad0a22d96af678cb09aaae3665a148b887b2e46678639a73b90c941ed1609f3c9567b32d669188195ee767c45b2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x4000000001000800100004000000000000000000, 0x20000c4446c555844440100800000000000000) :=
  checkBlock 10 9 17 0x19f1b3ce3a3cc51b6c798cf8e8cf7cadd174f05da3415edb5b996b19a83aa8c21cc20a36dbbc97b4ceacb058b4e5ef37cc2470851b8636474e17991d0ab9aac42ee26126752c48765851cbde6f9849740f65ba341f5627bb4c424f6db17699b3e3b3916e16f017385babc0f2b30ba3eaae361bd96a9678699569333c24d6e0d2f75588b67b2c25ed32c8ba348b7679eef37c825e363bd9e5bd0410eb72ad960eb55c6d2f2ddcf093cd62850a9678cb19ea97b8b16383ad9e8536c63bccb7067aa5ee7998f411b29199875aacb11cea3384f30f3599465d93c7585da8db69104bbbdd61c2b36c946207351b62cd9eef5d9ec2a59e5d8cf3cce1278db48ccc0a36dacdde54855a8df25899e40c679631b9ad04fa1137cd0428db679bdc1ed56bb38428d561671b40cf6d90695b84ce6e69549c2196a9378a94b83656699c6cdb16e3dbad56cf45c442dd560b7558f4857c8f63cc79b9cb3809ee0f958b6ccb2cc39ce645b3d0f1fc1860243d623cc3ebdc89a1eb17c8879cd2367aad5e2c4b33cc6d865accdb58a358e1238d923889fc48d960af89b6cab23691b9e222bc67b2e6a8d1115981667b33b6d464981ce36e7166cf0b3578fedb46824df2679cc7b55bbd7699032d5679be4559e6b1428c72a41fc55bdc87b3d96126d379be44b9663bdb60ff1b67ac4678b3589352343c922cb19eb7578b163c446988d12e25d1a55a3ce119e2c58e709b248b2cb7888196a92de3a690555596e1eea967be425d9e5b9a655ac50b333785ba828d0eb9a84bcd41571b9aa15ce8e8b7235e6b10d349849b2d624696e2ec2edce5b962cb162f32e8cb16ef32ac1a6ab659e6b142be6120cf9abcc5b92616681c6c21552cb3cd9e6dc742356e2ac55a4c25d96cf034a4d6ef342be4e115e639d61b6ef235ee11eab5d80f66789aac936c849bbce1081b85b2b32dc48682af67c451641 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x1000800100004000000000000000000, 0x4020000c4446c555844440100800000000000000) :=
  checkBlock 9 9 16 0x1b6b30fb55859bbd76cf1de40c83116b367845aac46d16b370b641b29f2cd22156fb3ad2e63976b10a967859b6c36d66ef34d620d358a5c7d87b6c9623650669aadc207daad2ecf1033d81ed9eef08b7d8cf41b8556d9083679b63ad660eb8baccfb40ddeb188a1433d763e5d61d6af2edb633c6dac48d8181d5f2ab385a61d66dccc7c8856d8b133d565dc8c2c59e19eb16dc0c1eef9559c2d31d85dbac75b9c4b976cf34c69b841fd622c57670b6d062bc1fca9216821fc8d58b3c6c8db2ad9e69a2ae18d8ab156bb27c0f69755b3c55867a0dc23fb6412f354895e1b65b33c973f83daeceb31c9746ac6228f0ef6da22222d9708eb0bb91b6c3ed2ee155a8c46857aada60f969952ab7b87591b3508b59aa59e708f90af41b1c3d88fa0d5e4398ed323562f30e78e95e11adb385113f879acceb24a3850a8b2461d6f3458fe3ed06af6787f111919ec378911f267bed1b41abcb30f97d88fa0de673b4d62b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x1001880010004000000000000000000, 0x44446c555144440000000000000000000) :=
  checkBlock 9 9 18 0x103888a9428af1526541c8d65840e227b08d57b2c8553873aac8d26c2ee22fb32ceb0bb5493626c4d93d5d9cd1a1767355c8c5397e152875dc0c48d360ab39a1552b34c8af0a921636ab01ecfe858da0eb32ec4b8419fcab42877a0d03478918bb439fc20d76ef0af37956a965bec83591f2137114b89b3bd762eccb24ef926e4a2cc42c4433ba4758eb549eecb0af65a0615277b2df3253787f0ef47aecaf0caeb8b92b40c75b2c409942bd969b5388399c6108730a6c1767346abc851079187ba0c7365830a6dd617723446067f0b32bd9611b232fd115d81957723739110ca4db2dd60b383997230b332c4606a94cd144442accb88c945fc5cc225d4e22f254853d08d99d66558832add71101ec8f41c45f6445d697778a724644596af4d8ab2cc157212cd3214e8565c8c378fb83839ce6ab3acb341d32264a765d641cd964d9662cd7e11b3b9cd232cd5625d4e37832ce68f2cc45526911b598599770746d327489b2bc3fa0c8d08357976fb29d9609939a4641aec2a60e4cace2e26c0e6a92eaece97387b0fe54b2c1a53221d969b11b40d5232cfeb314f778fe2bc13274d448a7f838cb1ed36831d610643c0cb33f8994d840cb34caeceb26d52bf8887f10a3facc419365fbacaf0733aea609939aa66643d663bc57a6d0615e5d2651acb7c9f4077579530f0fe26d5efb40cb34c81dcc61dce61cc0e70f33a65521cd5eab206b38d84ca6c21d52b32be0e0fa73061558655399c838599be368788da3df6234834c9fc818399bd3612333c3c91c0d4e0de7f598998777d9cd56a9033c8c8313b3789d99e47079294e0ee6b0ba4c9cc837dabd96e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x1001800010004000000000000000000, 0x44446c5d5144440000000000000000000) :=
  checkBlock 9 9 18 0x9377854a1df68f06554832d444990ea9839d69907f378fa11769c94bb0d343bee0e1d6af0bb8b9fc177172ae26a94782ed66176a949e2649dd7454cafc1ee2ad13699526f4297613ed33bc445361eeab26da66f2a52201bd66d343a14a93e84dd142ad3648da69103fbbc2eb4ca9a2857c1c222ab7b9b5226f09f57820e769b2a5ee2bc1bd3624e5ef73bc21d365992707699f64a07f83aec214a91fe46eb126f72bc2bd52779f532054cbda657923133ac879ee3dd325595e06f69aac9f48cac34cfe54887489942be5e5593324cd3102ab7b815257d16469975a6d4e0499bcc65590caf34d1515e15eeb7795269a447d0969fc77aeca9126d3208874899421d7687835aac99579a67711a549a7077db2c4890712388a0e673e836a347f041d1a3f9d6a221c7f1232f8835999c3f926af54d14ef01d55307419f532166673ac559d68f088c0c49abc498fabb4da4e1d71b3e44d9068bc1c2edf281844d5f2175881aeceb59c4552995fb9c5786f00f68f499fc972be7efb2ce4a6984cccc3db4c9b0d342c54b38d89907f43a4c1fcf6b30fb3d8871f693093929ee2ed383800f6858799e4a779185f8db1359a06991320929bcbf49cec4987f1bcf723598359bc4f646979eda7076380236466f33b1cd34990f55869a4cab2bc57c1df65d06f328f92570f55a0e31cd34f8930ab8d9a6770d349c1df60c2f91ed4e8509353869be52f3b854aac7ca4c9f87f69c8e564d419cda067379b556498339bca73dc8e1e18e7710f54841c6cfe57a6dde7d890bec1f646d30939d859c7caf91a0c24e7634e5e1a6772bc33d44b30874983f9856657d26466f83c9427d6643df21fc9ac3e460499dc873690ac71fe7e0fe9b2ac91c1cb38d83fc8cab57a6596e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x1010808010004000000000000000000, 0x44446d555144440000000000000000000) :=
  checkBlock 8 9 14 0x10f1092bd1287b6c25f138484795e067899de775592723021cda9389acd332502152eab9187d42407d36ced269184ecda39cad5699598450853491240e127b69c1c2254e11533c8d5241ca3830c555e49c24454ce49aa64a12557c2423d2584984496122acb3549227d2e849afd0729c53a242926d3eaa50a07f818932ad5e3d1b436ccc43855cfcaf918bf24d1210e6d59d1d32f313310a2665d214de214fa6929e92246af24c2471547a0e7543c1a7238a8799ae0f258487724aab24a20c59c1c369dd56479f43689e99dde48cab15f0f15191bbe2a1acab8383f91b3b0ef25c95666f042a4cf38a83cccb2559a9d52127071ecb3093398da3d843acc7b468369dc7b55cfc3cd56af42532cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x1010800010004000000000000000000, 0x44446d55d144440000000000000000000) :=
  checkBlock 10 9 17 0x46db68f0da1073307cb6cc27709b34c7cbaf308da0de66da142dc265371b25de67d84cc3c2e839cfb154291e4c81cd0a8783c6d560ab3ec6c1fd6e4cc7ce759aa410741c6c935587cc951b6d88b83fc26360d291559744948584b6c107074791512b92a2ef90db7c9fc912e90a6123afb10a1f29336cfe9979abc918ab17e2ad12858d809b919cd328386f20e504fa7d9cc91836cfce739a648f8daac81834a066d8d9031fd6eb3548908319be360d2a97daac44b6c19db655854cfc42839e3691aa61eab24adb39a069910a0f9319fdb64dadd5ecf19e1265bbe4b341c2ccdecf1f677a0e67c9cfe23c1de859193283adc1fcde59b3e0614e5996c0cb033ed9e730a23ed9e5396e4982e9f5667f19e2dc33c937d994fe33cb329c4cade065590e7e41c67c3d031259189b87899c8e06ef13640de6738123929b4b70f5599e06f2e9fc37c1cab599f419f2b26cf39290aa73382dcff151b5073e50f1075587996f333f848d366d41e1f250ef3ba5683a14998480b67f2eadcab07f288da27b090b73f923418a8478fefb67844c827f5985bc1c234ce3fc8cb30e62ccfe47b3e4a454cf0cf95aad070b683add0a6f19e0dae70e6cf4d818d1acf5987710f3799e7323c9186d9081746f8fc1d666799d567d02ccdeab0de39d565991ecf398b720c8f3fa663648c1252dcfe1254bcd0f0690c210a6134c94fba482ec8490bed5203f986b3410e6428fea93ed321072f0fef348e1307054d1c2463eef4543088316e8ef392a1e06d96e5e83a46f347d0f3be1248df6f906110619d0a69a4830c9487bedf20e63b4c891c844c8484de6391c3c2ae420df2143ce6fb1214c883c85f643d4f0354b3d5ecb097c562622f1f12e0deaf21e2e49a160e2a41f27f9d884c555e8f9740fe611b4ba42a4de62450720e69224f92bc44a9c39df2224225cf153e507849091bcda16c46e128b9f67f578226366f27b093ed220b66f1f6935497439e1237846cfb34ccc8fc24f94895e1f67702ce366d379f68321ca754c944f9063edf235820e91418d71b4481f7337c952838fc7385b21d520964544c6cde1f26b53a156e0e7037a44af35c1e4a09b0df0706f83c7d23250b78da14d34911541d6e0ff07579220599f6462469b2dcda7f1238d9238fa464a0e75ba471b42c249989294ef33ed5e4890a0912e90a651133ee7e77037a447f1572399c1cd6f90ab3b96e0e64d96ea7978838ab59a467d24c41adc1e72532a9e3e23ee70da9322aab2dcb3077559661668d839f72505b8da14de41c24b21839bc7ca9cfb57aa596d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x1000800010004000000000000000000, 0x44447d555144440000000000000000000) :=
  checkBlock 10 9 17 0x9375c5c3ae2eaf11775a44838d24883b9fe12e729c2ad524251569859a6492b4c917387f6d8f309f84a4a0ff097396ed3084b9cde1b45bbac20d6eb34caa4db0f38490975abcca2dc0faf339d53231ec2473f6996e11b84b4dce425b7153b840bcc7581f9f67e12530cfd22135489b491848d4f3f43c55ced30da0ef9f9b41353a9461315739d6a9040bcdd6af4db2c3f8ef25a9111b9d8a98a841cecab83820cfe77843c8d076997c2c9b4ce2226d659f42ae3e112d325f0f03bc566a918d89ac6e060d34088a4905f419362a4d32dc5bc1d353f9d420e7f20ed32a49ba287f26d968791c2420ea926e4659857a6c48e8aa92de1e194da0da9b0c243c1c893fa65ce17c4c88a8fcce8dc7c4b9d6af1ce06333c8cee4c8454483acb7330773ac2439e46759f4b32666a7f0b39d89a9d6120eb30c253209197c24ee0fe9944bbc246772661232addb6bb1ee14e4c8c24b2acaf848613e8369dceb41c4384795e65758da839669929d5208baace63f9064f9748ba4d2307f49a464262a20e937b9848a82f95eab27cba0ef3b49a467d29da625c9193265c9c1968e0af8b994773ce2a24f134482466a65225d6450cb4f87b4791f5d893c2424d1f173ce2a3cc8f084cd62e6514e84a25d65b1961ac3b9f4ce3692e8e823e2a5b24c3ae061e7034b9266504b9d4f3249dc29cbe89848731e644c5422526eb57a35b6c7079a6cee26cd28e8779dc77b6cf30d28ea6e4a26c3abac4de3a34b6cde36cab06d34a6d4e09b3f84dc8e1e75a6421ecb2aceb91887b2c2161eb33cc32936eb4c865a6d4f45042bac9b936cb0ab42996b38d899b2dee0ca7310e9b2dcab0ab42996b34c833a254f1d19632d361238799c99a46733ad567d5482a636ab05ba6e2eeb045ea2ab878fe24f0f6d9cc24a777b88975a0c26d4e1069b2a5d63f96ef35781dc9b91ccc7b8599753632c65a6c7777c741fd361fd52778919fc32e46eb96883a0c8887f7395e9b03fa0caf1eadc1fdce32aa68a0eb778da21d524d3dc26cb72a4cacb2be3a991964c9234cceb10f3ba0ea93bd560679998c1b50e9b419f576cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x1010800000004000000000000000000, 0x44446c555154440000000000000000000) :=
  checkBlock 10 9 17 0xf939c379171f10722e127da4c0d31f0b649922854f4ca3ed12a70d929df229de607721b64f34c8990eefb55892bcc1bdce2bde6a70f339d4e99132ab06f1158f9de1f246c54d93f9749945a4d662cc59884b9e7a1e659d060e6f1130eef327a7caccba8b069cf61221ef92cd162cc9ea0e1fd668b8aa4c1a6f90feb38984545b429664c8b4750b388cf4caa75bb2c05d3ea6de60e745a8cf35b86f083a2c46d1637c550a0ba8b51aac1667f37843c9189aad16698429566f10a8b8a9f6b74489b086d31a68f043a2df61f2e75181be0f1708b95b9d66991258d892a2228d13131132e8b3349cf1b45897cc4893e5f61a4429b47dbe441acd32ab6cafc1110cacb41cab369669949877b2c025cfcfacb2bcfef31e68708537aac45e0e23c3b859c951a57bcc48e1269859c8cf39290acb37a4e2a20e11b076996655812387a266d41cb399a4c34c3bc3e66ab659bc8881dcd29321cab368938383e9a48759a65b232c2254665966f30659e66f59a646984dc8e22598598214aa512ce471365832e4b15225e69353b1c25f0f0364ca994467a4be0efb3982354e9098c929214cc1c0ee8e8d2652acd6fb91842d04993ec7f20f218181d43a9dc8921643331324860e044bbdf72188c0c21f07458af10f4595f2115e045c84af32c7622797da4c839034594ea30898793308551a2c99093579161dc91abc8544bee42ab11624e1e0319bdf67f9ba06838476224ccf642cb5b84d9cc6c89b73842cad563481a64a7517436656ab4582161f3b444d907d3f916e74ca8c1b299216424383fa65361112de428b5582dc874288788a2c9b318445568539bed7e0ca36c1d1b13383a221171b4450721e420bf4395667369344d85fc6d0e57903026669328bb2b3797f07037954d31b45b642071b918339f44d9e48d4ca8c518a31fc3f9468b8d883a647f04467a4d224de8b29e06b70ba1fc3fa2d6e1164d365320412e9bc7d06f459469912602663f3346e7a6f45995de14e8b49dce08d2eccd251253788d9cd56519f48188a9b25d37a2273a2c0d23ccc67a0af7c9bdb29983b2d66cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x1000800000004000000000000000000, 0x44447c555154440000000000000000000) :=
  checkBlock 9 12 17 0xef222992341ee8f3482271f929bcb344532bf043e66b3348777d81d64aaf4cb2c11b55c448d4594e48c2349795f23a2c1c3e90746957114c847dd68d9771108b59a2675843be50303a9246990bac20c872b881a567d5dace22995fb9c07765bed7611afb039a34cabb2cc4987dcbc8da34ca28d7e59c5d327383a4be2cd16ab1765f85fa1c3a576ab45cbc7d0fa10ebf2cd16e71f622d765f8bb73873afcbb3e9d422d665d91b40d7e2ccbb388712a80ef2365abc19666bf9784291626cfa55acc3e88b599d64ad2181afdce991f60e2779188b07145a64358278b51613b8da562d4c84ca2d962073d73822eaa73c84e26f06f42aad662142154699a6475a1c2368742842c0c8b46d32b311e5583ac8546595f9a62228c99045c1cba4d457c44a30933581a4df3d2fd17074cacc1d52611a9347946494bf1117581cc9397994bf7d839966389749383d14017d272b97a4a6538cc532bb03ae4a63a9838bec47a64879f68d5d821e6f2ea4c4cc9dc3c09d9a5173337c1e7a2adee9959b2df2cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x41000810100000400000000000000000, 0x446c544044444000000000000000000) :=
  checkBlock 9 8 15 0x1130cb3c892b2c853ce2693107439fe3fd12053659e419644c7e7661c4d2674c5461832d0e6b24cc373824e4a61cf5e70102aa5d660ee44de60e745d0a7769acc8980845add9e991f21966b3a5264553d67865954154f274a4c7f0da266cb3adcf012361d29365a06cf0935983cbac1e52644c4d9674c552e0f2932648b1d6459871563a7c45459843522b334e2b1739dd20eb978f380955351f7154487cc948bc0413d7c98f2579c541c64a458fa4488ebec97c951734e022cc75870cf5668b3ed178a9e49284fbacb3494195d669c562e73ba52624af327cfb022de70d2165e0f39ea2d178a9e443e2e09f8aa2dd665ba59eaf0e14999e049cae1a8b40de640586093448554cc4c7f9cee959818e06933cc12f2f3d8959157cbcd17899d28b222088d24f993a2ef389880a2b1739dd2b35788bc04b30b789a24738449b4f989845c467a47602651f2868798b7739b67a206b74393d1018ba36b325dd3351e640c81b9ce120317599f325126256329a62e25ef37c96715698f30f349c4d0f1e711089cbe225799470a2e08989c5d6612e9369c7c69895cbde67d849b84af11622d5ef38991774c558ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x41100810000000400000000000000000, 0x446c544144444000000000000000000) :=
  checkBlock 10 8 17 0x40dce6d8650e732b3c938bcd44093643d1726db64f98f1503ac5c6d8890fe658bc066a22edb04db6d1767a064a0896db9c1371b679260c3479fd1f24e1a44c5e2a690cb4ac9b9291232c9b1cf298ac744f5a6206c73d845d46e744e2a094c9503031034db1c4d84dc0cff44cea4cb6d2ea7040c5d36206c322c80bac4990319e817589361a6d8222445d0336912a70654994e44844b9d178aa7da611f699866b26ceb2025399e49a2c47da689845b4dcf0d1a611534c5d129f0c1418754488953c0d46b708b19f1b073a9c659488567829c6ad330603179a8db0a34a61e69b9c518773f99e13369983017394e49c5e2a073a9da66392f152a90f065ca64aa72242764cbac0a7699835973c5e6a034e2e6b2ca6e4b011b6495358db3c0a373c5d1226d9e6190f1ce6db2d4e30ce711773996a30db659cea72689f067a2d96739a6a324ccb158e89712e1254fc5e5293073ca62e86a7a0cb94a7a53928cb39e2aa725a05f45c3d964944ca14495fecb8db3d22b31320eb8fc74db09f59983179a8db146c11ecb3929290e731a2c4adb628c91305060eb32a7c1d6539aa4567178a83bd364194717034dce6d9f43ea64aa36c6d94659c5d2960c042a91b13eeb10151b6e3b154488ea3f3545436e028a82cceb4dc051531895c765325020c9f24bacc107d2aa266a030506554dc0d2b15b8f89195a6eeb026dd739489832594834cdb448224fb03609673580844bac4751e299d6db032a7d6675a462b1749917044b4dce6dc6c4593616717435ce28db7031b68e881b9c26cc6db4b839d225359c9422e26f176d922a32ce36659a689c554e14f170a786a2c9f132214914062e1372587acc2772959b2c8e8a38da5e0a341a2c8909f4989f4a5064484fa0e2b1f0833b849964814dc962eeb0633e84dc951524b1d8784dc24e6f3b448a1cfe03350fa26e0226c943b8a19bd363994f158bb6d9eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x141000810080000400000000000000000, 0x456c544144444000000000000000000) :=
  checkBlock 8 8 15 0x33e3a650cf6090a9b067a2ccaa70a93284d62b070609533b61c3dce0af8dc35e73d11757877136932bd823bc3ed26a975883aa41ad524793e24d36c161cbc0654caa4ee448890eb45994a90ee85818c109f6989357a262e11f57c34b318259aa5e713152458c133ca633c42a7ca983861057c5cfe10b0367a2c1a4fe9f07d88b799a4e740d8283aa4ca19f0d40c0929961b1b679d68b4d88e9ec2a5e62366581b3d4e14e1f6538b8f46110345db2650fb8b8c20d2c1474ca9f4491d089c7c9b1511719f1d26a1566a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x141000810020000400000000000000000, 0x456c5441c4444000000000000000000) :=
  checkBlock 9 8 16 0x264a73cb9d1713645cf344b044f8c14983e9831d0775792ef344c4c32e3a8b91760b6c22ec11129929c9b4383049929d5e54c5db651cd48b8cb5794636d172a83b9374b38865a9c990b29b08738b04a9029e6eaf8db6ca38e83fbcd0726c4d51d698c154a1c116cb54894c3d3b739e73d0af32d524f89ac3e7a18257c3cee1cf0f4db6cfb25034cc14fccca773826d46699c4c18b835126304d32bd367111f798c128e2e89a286095e2bd4717051cccd6065a5e666b33ca79a853946d32bcc18bb9c27b3329dce283277982bd46891e6304af6dc362f45209173cc44c4c7992545d5e26c26e2e8960b6caa19e9f0af6d8e753851b6e2e8902be26db33e8244d86146d30af5192654b6e2e4d8ec543c867c5c99578a308babc9b1524b453888b8f38989709357a6db6592a815ea3236db21e4a590b245d524b881aa59e3f9dc165a66d833d33351268126a6e3a85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x141000810000000400000000000000000, 0x456c5441e4444000000000000000000) :=
  checkBlock 10 8 16 0x32a8c1272cb64fe0d30d2368bb6d471523643e0646d036da5c27e4e07f8d9b50614c39e7aa332c6d91d8d9954e24a7d32e0e1d436cf2a706d9fe4a07333b6c7741cea7d4baa4132cf328350cf39d0626a34a0e06658cf0fe679a50332e1a654582261b150eb73a0639d96448236cf929128ac5cd2654f87101073d22e7da2676659a61b1506938834c5d128a9d467861c5d0f73a1a21f356588dc9418675225038bcd41f68f3f9124960665c34d2656d879851a0e4a479a411ba6c5c73b6c6d81fe2e83519874934c540459fdce35a8cc341830dcea344c92b6cf3658f30fe358db4f89f1e6739b67f51a0c3f86f67a3cd26504f6d867995960f332a2c7388ba36db329fc1dce743892995b60878b88bb6c8787cd4d275619f552c10d3739e612524e2e86bec3051611e53a0433cfa1367153a2e1a14e8b1dd52f3978930939dc0c3ee2a2243d92e1ed127d88b4988b53cbd1f86bcc29b0d13ec17d917178988abcd17045d130d8a879a6c7b32d9ea7032a0d82678a7065b04ea429c430506539949b81834a9c02da6c7a711e59e753041fd826586a2c67875a06cf41889b0445e2afb265129f5180972254e7d9d65f130990f6a73a825d4e459a5e71b1f71d03ccab1704ca268e0c12aa24eb498869ec79a254f1397829d121de813e99e55040c5d121133b758fb14ea9679963b4501834f3e9f7030559b851d3c4bcfe06cf8e87d1463981f4cf45779d41dcce55073448549f44d946892788f1ccef08a8921e7f32b04206533e8893294328d03a393f06f4d912931cc2253253c0caacf8bcd4146891363b828e8f3b1364995513358b826d266f0a34494367927172361133d50de627a4496411669a0bce26a7978890939dc4cfb1f6cf2362871b44c5e3b15087cf49b8a8f3206a724d2e75879a77150a93ab0426e5e26e2ecf22a09b2aa04a967d04eb3290f1475187594d263fa3ccf1c44b98225efb27f1743d9e9b11b4b88dbcd9e8ba9cd20c13f9373b053e071b53839bed36cf8e8499cc3ce8e13703539269707f8dbac87881a2c735487b498fec10737da1e8b8436aefb43d262373f0538ba3b4f81814e831b4bde6cf3ec95b6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x44041000810000000400000000000000000, 0x10456c544144444000000000000000000) :=
  checkBlock 9 8 16 0x3648db9c34dce65cac14697409b6531469b0a73383cceecb03fa8e3633a9d86a92261271328d06256930f3519b7171462a4db499b2fb47824adb7ca4ca30db3ccf66588b1d546cf4d8fb44cf308bbcdb63c89351cac226a922de669879518e11e4556d94c3e5e60f997bcdb6659a651a6d4eaf0a70e78baccc218665b85520d94194e5f079a8d4e54acd2219eb3196349ce08d985668b1e665b059e49a8c5185ba452667982af1861668b3054631c125968b28caf49828d968b3ed9ea920836a8cc7364196e13699ea903cd9edb2a8cf54abcb26520e1b6459a49310799b2d9e4ac958c14d922db1e4a3041e371751a267db6445841cbde665828cf39da6d1b6d9f6cf22646c126531ecac3d99e79a6d463843d9024ba6d136da9d5e2571309157982db12b739e66d895bcce736ce132a9c79a3636c26e2f1b3cd46cf599c44093e4cdf631c36ca7350d411e4f94e67418b9178f83853e40a2e611e6fb1418b9b64549845da69f0304a6693662ea35b81b69799a4c4f84f9e582639b639d47175991313649bcc1e69749b6c6d8cf1b1264d870c6d2b3cd461e6930d270a8c0a67f519273b6dc5c0d31751a26024e6a5593d25b6fb579171c2e724c1e5a609b409a546b731c0f659bcc93898f307dbcce745c7a6908179b854625f133ec1a54659c5c5141bec68da274197a2ef3056e832f45de6e16dabd4e89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x4041000810000000400000000000000000, 0x4010456c544144444000000000000000000) :=
  checkBlock 9 8 20 0x5baa43ce4aaf19634c8b5b8459948b8639964b13599ac1f475a283eacca909b69cbc0e2b33b95f13929e4a30103172dd14ca1174f936c11358ba8d6e03d9dde72f132a344d5e1de22f3b89c44e109977cd5668915e264f33e9121f32b0c734e7e4495f2f087a2caf9587b2ce361ecf92c87d44cd4ca3e4226af7c98611357b6cc72a52e7d0709e407d3dd1db63cbe4a911b799a64da5d5e1cf3f46d865b964113499e6c725689a36db57a24ea34c122659ebe41f669519264da2434e2222711236db3cd2ec311145cca147173e451b6e6a92ace6628c4592f112f345cf93c892be546af069cfcca4d881a8d12b70f21339eb2c518a392c5c1e67d2467b353285bd1512b38fa9c4581ce79a2e6530a2c79a29c20d31b23e0a73aa2e36f35b8206a3329e6a732c0a346d973d32acd524b847994116f34d952b736c1b6893848a0db65d14caa3609251364589b92912f346c79865a9c893a9e44588b8f2754d63616653912e78189b09b4594e81c7c53c6de6a327a14f274484d9540f3329f6373d03d932538f4653e833c5d1b2aa266a12e7b096a9de69ac6d0f3eca3a37173a8a70eee11f43ecf3b2a6c19697264fa236655383e955367592b6d5ecf069a7c9b0a769a256e1125399efb07dc5d127cc4d5e30c28d1267828e2ed332df2b703ee2f1328d123ed9eaf328619f4cb28c3492230c51a24cfa2adc69869c5e261137c99e8b2267db1d46af3a819410e659fa9cda4bb0c43d86698ef40c8943adcaf02de074d25cf988a2e19f172368bb4d0312ec373a8e6ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x41000810000000400000000000000000, 0x410456c544144444000000000000000000) :=
  checkBlock 9 11 15 0x6dacc3bd6e6995e608ef11f69acc63abc264dac188857b64609f66a6502658ea3608a71d6226a74991379b1c7704f53b6d5e7513b8892f19711539f60fb4fa8c1b6a34fb04c7075926f9898f3102db7d89b1e6c71133ede6db53abcd2167331b60f65920566a770c54456566389b0f98ac4c31e52a3060a6cd2db5786392247e26709e4db598e706540c0c40b6c1863624db68f1f26da6c1d7174d814e2eeb46d035189308b34c55170f38aa5db6af11570835a2c87885328af4d857914a5c1c9b489c31b51acd9e1e440c45b9ccf22a8cdb073a1d1602da447b81c6cd339d466516636c14c8a792452ec30f363895bcd2f45e262cc7b3e44ae2b4733c122cf3cd671b205461038ea2acf385b6af539070f94bc4c7c83ce7acb4b98e385827936c608f60c16393f2f4f4f26dabc46c32db681a5c08b16c738db2e7a6dacd5222efb3cc46ca621e772684bbcc9f2a432e6b0f9e839c5c3993d8784f553618dcd4f93ab6d5ecf1b6079c6e7a97022de665be67b1333c0cb7cc4cf3206cf1bb6d5e065cae2644d8e819b6976182bcb29915e15e594c822cd6a92bd966559a9cfb25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x441000801200000400000000000000000, 0x446c554044444000000000000000000) :=
  checkBlock 7 8 12 0x38436cb740cc418c6d349c236c329b6629945c1a44adde0ca3959c9481adc495dec39481de59c965231044cab3d9b9de4c426dde59ca64a6d4c836cd28b23a40d135b8d227b136dc95f2a1065126cf459de0cf3bc94494c693265f24d42667af91de43c195df159ab0d423e44cc5cff0379267a4948fbe5328bb9d66b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x40041000801200000400000000000000000, 0x40446c554044444000000000000000000) :=
  checkBlock 8 8 16 0x8b30c869f2af1293e5ce61a844d60211773a4d1209ba2ce6e730c9350aa43bcf9999861f288adc22e36cf083cecfa8884f6230f3ecff5cb0d524b9666b0a17c82e63aa9618ff1161272b619fea970c4c266712247d73845add361066f041c7dc220dce8981de6b3b1bc80b9d11619f43fd178f8736780fa698bced1161ae5528703bc6c439c27d449f211b37acd1322c7c837a262e738409f4f90a68923e1e935796e030d070f349944ee821179a9a6027d07395e4d98a023583be2257cf4fa8ba251954b6c081739c4a1948c309b077b3ce3293864a8134886a02530ef4090d70919435016d9f4fb448690ff9d9ce8f9c459a8424e1a95c5df21b67082cdcf010e780a2446dcea18b99e53222658ef0ef999fc877390122ee7445b60299b66926cec3bc82cb39d9e7d3ec8090173a224d48bbfcef0ff399deb750b0d52a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x4000041000801200000400000000000000000, 0x4040446c554044444000000000000000000) :=
  checkBlock 9 8 15 0x3e41f2b7328fa992e41de348195028b3eca4b9679c2a908ca1a655b83ed9e5b9cc830e1418eec354cbc40c4ca85f28e87faa48ba071d6189911f7f902a924dc3131ce07fb9d66349947d4c83e50681add3643c819bc30e6a81b3cff0b38f8eee1040e03179a903679fe7c9c2b954a1c11eef10347a04e2509663bcb38c8338ca712524a503030389d66a10fa7b9c32b3cc394bbcd2194418e73fcb7509353ebbc32acd320ff659cf1911d59845679177090309759b9c93384c23a9c438883ca4995b966a17c84c881679fe61994439fe4b5033fc7f61827a0475194252cb9aa3eff679f447df24d4ff1353391b39add86a154a8c0ea679c63205350c74e1549031333a9c48e8a93aa85f210334c04206f9519667114651d524c9f40e2533a9037c861c3c80c5d524f4f94ca866a46c20d6e9924c9a8634ca3a464f959abc1a4af328813bcfaa913d4c8349955222f198e83be67197ca84de22f3514299030e02187013ec5e6aa9435191020349f4a675405531d0ea0af81c74e20ffa3a7b192671350a1af91137c95e4c88b9bd52e19d8f90e75ba6411f35808e111b9a9c26908321e6b033eaa4d6db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x41000801200000400000000000000000, 0x404040446c554044444000000000000000000) :=
  checkBlock 9 9 16 0xb96199e225c30d2024a5424b95eef13d5b932227195ca1af908773acc448264fae724d66264103193e9bd5e0df192649ebe542db045d1f016d9661432ce2e89b6d5e0db8cc5d0f73833d3254c368232c28e1e2a47f9cea38cbbc4d854cb461a84e75187dcbca380c5e520db98c3c166db57841cbd5244c35c24a416e8728c77b6e5a226b7508284c3330996d90e6f7388728c54946cf65c64519524d82ccdea916e9b3b851b3d970d7c99447dc2679ce152b739dde6d836d12991de1131d6da8c36d12a98c8194d2a90369531d8cb6d420445dea33686dc44e11fe679b73154a244486d111448fadb073b6ccaf947d465788badc7cb6c30d0e445b60a38b9b64d2bd327d32c0deb788a2553190ef5b865be43ed6e61aa5461bc88aa49908cc3c87bbd1399be5b6a1a29d440512112af5c845c995ba247cae40fa9b77a84aa0a12a5cf3d10254a242a5cf013281a512b702027d549326594972cf17244b9c1f2654d8cf3e4ff20e7fb0d532f3587d06537ae48908b5ba641121868b809956e9b2021cf0144861c0488a2572a94382260265054d146980c5c0cb3d44a0220ea1405527d07fa65172a512808778ef4ca2e6d50adc1530d8b9321963abbc0ca8965a02a9264facf2020daa1404d206550936ef4c90d10f80a8552c3518990619a430d06a98bc0423e027100e71757a640c334c5ccaa9809f421f3d4c9f20d3494c48da0c711f2773a93d40430d531732a841df3d436820aa3494733088a8ca1779f428e1a1a54317a488bc05524344181cd673d57a2250bbc1f4ab014ca25b735 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x41000881008000400000000000000000, 0x446c554244444000000000000000000) :=
  checkBlock 9 7 16 0x1171319abac102f94d919041c55f30d458b94c9f6f3024df72f8688ccf5f207dcf52665aa4ea22c1171f4bdf2549f4b91e67cb2cfb8a9e42072975865cc51224c759969f0f34f93d8189ebcceb7ca2d730511b112a99aa1a26c4fa0ca901f5125ccd48a4960a938b808954c6c839abad0d65ba432d3e1c246ceb4fa249b8b90324cf311549875c5dd232d12813e9320c73743c204f98c83aa7c7f3490d74a0c3f8ca3a849bcccb3c84092717749f42041956e70c349a9b45a8c1be3687825e0687a2c3ce2afb388993e443ceb9bc644762e979d6879e70104d8b837aa5198e89ec0df325039aa64a26ee91de3a7c92f504fb79c5422a718688b9d53243c31a06751cc4cc055228c1252654886cee031774cd4fa21a993847dc748c9198ea9254931709d446d1d21a7da087d1470d1c419553018b91b22f0d0fb014ccd41471774c151208ca027d2665e37bcc1173729863498e651c5c31832a2d470f07324e6e476020e6692664a4951d8abed36db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x41000881001000400000000000000000, 0x446c55424c444000000000000000000) :=
  checkBlock 9 8 16 0x40c81a5c9f384cb3d04c5cf1b9a84d8eba43ee2a0cb8ec9436e3b15748e906f35b2c4d4e61cd963489ac0606db0a6a332a3c1cdd20e71b24b036d81ae6b3d06b2ebccfb08dc05e60673586b39c9606db0e646c92c0cd63ec1f26592c0db60759ab9cdb749e6cb4b83ccba74c541019aba4ba7f13587a0e4d6062032f799ac750f203acd5152dc6dd29711b2d90f12992c0cd60532d924ea87618232f99e879ca6021b6e9083019a994208197079aca5fe3484d23b016d87093447d0320ecba4ca503250db92a02202f38f8c33bc7f738476025d3fcdb21e43db6839fe7f65c5410f071889a997612370747c40d1f18c64e97f83289e658c41964a696d9d5467d01474165ba4fa0eb51851bbd97293841f5466d8519f602029a8c979ea027d65cd4ca23a98cd41fe7d518519d24d4991b1471d65d043ed264c5b62373d65b84ea890c345c7d809121354bb0c0e6cb3cd0140d167d919619ac39e3627b1b619d6e9328ff10380c7425e06f93864a2621963e3b9268b0798df3b3b8793a526c30f99e9d2cb3ee2ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x41000881000000400000000000000000, 0x446c55424d444000000000000000000) :=
  checkBlock 10 8 18 0x2999516f947410345b2df2873a419408a3ccca3943a0b034581e71f2da2c9975907414e901c4a6838e447de66543a0a3add28b6589904bcecee1018ea1e060718ea1ce9658e58735080a65d67d99611b79cd51d415865d1f6758c33ec8b35a2a454f211661cf60a3add2931060776d9cc0e6459de1a833290d0ee404e6db20d1206579a068b3ad724342661a7336c1ccee1dee9224da2047749bac0e6418d5d221c1ddb6831196dbcc988f934cb47cc7cca8b4dadc8682d9a4811030cb80a7c8194832cdb3ce8b197c98420823ecb7c9063216f0134a2c40c6986a64186ef2029f94865c65f24090d34a3c08b8ac34d28c8694ca6cca20440c7c7590520a8177a1acb069929258786506d299a62edb032a062e868205ce7fc6ceb040b0e4e7fb2dde1de495fe6104d8e85334c5db68f08fc6dde869021deff20443d0edb348ff1fe1025787b6d0d65a6dd213e40cec1a606db1d621d3e3e5b6610534fa2c36d2670832badce0874f88cbe5d6e706594c0c81b6cc206b819dee725d868f0c3409161d68122e3e9b10d4f887c55b63a441c6b1541465129809d28c99c8c907194ce86a1c438be2983e4ea6932a7d1613580c0cef43586cb388989944165a73a6a26b018191d08134ba50d75882a1a9313580c0db717135818349ac1065d32bad3e1194d4eb036da651219681bfc8da1a196ff74cd49a919799361749375881c9596f901fe5270d24f97f81ff2565be62a3e432df249c34f2186ff32c49c35d28b0972683be3686d24f38a8ca093948c2389d72545440e4a8ac65f2197354481cf1b3ad1f171961cf1b3ac8db2e4aef74a040c33574845dc3493e48d87570a3a7ca1b3b079be4e19e88725d37153487cc64890819ea33150732f8634792e754984cc344c9f32546606040bfe4a6910392be480a2422a86c9dde24b1b43dfee965b6cfaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x141000801000000400000000000000000, 0x446c5d4244444000000000000000000) :=
  checkBlock 10 9 19 0x8e9bc4759625f17434de43527454540d64bcbcde0ca89518a108fa8ca132aa5290450cb47e2a6524cd6b926d16044a1ca32d9734b26e2f35028d5f17a282bcdf458e80ee6b4fae450accaf10e57942a39aa644d61a0fe830d24c886bec9944a7cb30aea951845e8b1d89adc4786d50869146096699aa847d5482a4a174947355b806543946699acecfe2a49b24ae928c8a869c1d4613f0374cd5260b713554a84ea12754bed3334d27170519f4d6037cee966b92850adc6d4d428d423eaa4eb038e851c0c51a7c142a39a96e37aa44d92f51849cde8b1170328d5259886a066528c49d1647606b94f9ac44d6e065348ee7d32c8ec4d5222a9ac9d667f79b0c45e8a30c30c1866d32bbc9f5196e1273d21d662dc41887508fa7554d140e9599146d3793d29674c0d174996f2594a2a125a5c7cf303ab2e3e4bde6a909f2ce964588b2cda611999a4d87170891b4a951837d2e4b038e8c305ca5d665b9ac32d3e2241130735a5ca15988b0eb99acc3e8459f4fec354a1c23e060fe651d4cb458654f96632c0d645da6753e9065083bd6e8332cca8b1b432a7cd21842971769996ef0ca4ee2e9f2cd1211f759867d284196533486594c22d86659fcfa44c5427d1632d423e8eb32cc33f87d4499552a3027ceaa30fa9322e2e28c2ce670707d5481de66a93f92717051a3e2f036183f88b10e3fc5ddea32dc08951c7e7681a7c28cd6b3698458a34f88b1f5531f65ba66ae7089cbd174368a12703032ddea33484b9f48954821cfaa3073a0ccb32aa586061a0cea3f93265032b2cd67d4c64b0f10e2a487a856e0ae6929e619de53206142c35493274995460a1298caa30e699040ca68b3eaa55e0459f586a91cea32cc54a1e599d2af2663cd5e43d4659a84fe136af09b57946e92a5261363cd5e0daa12bc13e92ef519a4a90af3ea6424d5226c1bd36af057c544347da8ba68e32a8cd21f5333b44c5e6a135388fa2bd358a9153cd64a2a240a32bceb1714333a289fc0c51c5e4a49492a8ca136c64187134f8da9a822e6aa114f1fc47cce6aa30899aabe2ee90599347d229121464c41a62f2550834abcc33ed3c7da25193aaa63adb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x41000801000002400000000000000000, 0x10446c5d4244444000000000000000000) :=
  checkBlock 10 9 19 0x2cc8ca7a8928451838b0c45abc9b285d3351171e4c73e546599030ff7398ea32cce13e84d8b77fb0c5793e2bc579c566e7749432516e1ce70aa4b73c94204fc94daa174810774b0d8e7c93e8f1e6152e113ef37d98e8924a23df21f6b75498e067268cb2faa41cd1ec761a84708e1458e1639f5467523a40c95a0eb328dce41c13e798ea0eb361840d46e70f981adc41d2b638ee4f966c322d4212b87c9420606b724ac3749130507d3a8e92e60a0e15ca7c2e5c2b308b5b8b973886cbde7350a14f8f922d46070cf59689285523e9d666434448e15c9e422623130225e70d978e774cd454879ade322ddd228cfa7525b058b87520ab92841b53609b7f88ebe4e982c0cb334d421170334d72b713e1429f6983fdf2a36582e4d682b2d66e708b3b827ca99eae59669b864b1f1b609799accfb1fe8783aaa4a399827eaf28de7417db6cc71f719448b322cc70ba1f6619d546a95091903ce3aa95b9c2790e130e3a7cc4d055c811d37cad6669b9c43e66103058bb6c1cd8e2cd024ad52c37482a5ce4136c5b897599c2167351d44adc21d5b6a93782055edb2a5f689054b2dce7981ccaa5d28df2146e741586459f6a113e20aa127c88aa58645ae67a26c07551a858652d2b73ca4b91b61a5465983aa8d4244d72f912959946226f92a572e1928b90a334a320692eabc7da8c7dadd125cbcc3a51e3cc694487f25d660d271117a0a255edb09f5cbe4598af28d120458f33b98a7caf5c952e18687387f798384b68f4083c9fd16196309fc448c3879f68f03f91f0d204c63a9a5b60db30cb70f47cff05b4490f6d8e661a3d8ea32320819ed051108bc748a40ba4f9464790c707cc347a812d8fe4b8893a9a5b6af0b9172e13e43cb9ca0bce7a1257ca1b1f12ec389843df21bc5b44a5c1bd12af1e4836daccfb15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x41000801000000400000000000000000, 0x10446c5d4244446000000000000000000) :=
  checkBlock 10 10 17 0x65b6c6da7cb745d6610f6db2d46f9146798db08365a8df3191f244d860eef96d8ff0cb37b6cf330cf230c0ff94c948a794643fd9634c833bc7fb2dce5990f0ff92b9d110ef93abc7fa1ecb6dbe5461417f90e51c9479b9c44dfe1bdc21461dde749868e78cb0c8b83ab2d3b3fdf204bb1e267fb2dc2146e78cb6d527d226116ef27c22c7d9aaa481133778a3047e3a4b3e8df3354b2c08b65bbc9f51b4dce09db2d5333045b2d4657bbc3492b54c5c419175992b268cb113acaa4fb1d08f5193e59c15b6036e269f65a2eb322611eef7381de7d22b6c8b27d96a302567d659071b738e732c44eb27d8eaa586e91fe435860929f626ff21c32adcfb0709a676226e13fd961df3d88b0d520de651e43fc195171335837c1c45bfdc2cb3ec1055bc4e764f6220ef438a2314340d465359d2a965b0d3eb90a943882accf332c5986122d9669a1df211d65aa44586598cd37c8458459a50735232f306345b2d52a37383a5a69f2a4a324a1edf23cd523e47ca8ca92e5053a62eb33ed6ea10a3028d033d65acdce1732f26aa31357f90d2a4b388adc17212e8759946087889f5533d152e99ab9c1feb3434b9a2b86660a38c972eb26c5c905598205d2d33ad46e7082d2d4610588acda634c4762669a8cf64153679adc27d72e18b88badc518699469f0a132ace8a6d434699fe1470d4f486a0c09f359567a86ae5e735051984da2e42cde67793f3507996f1359936519b67b054c834933146fb9ed243ed470d2e45c95e51c5c8990e44d9651aa4285de252cb59832e533154840ccc7784a5dea33a596a92bc4ae7a445de0a99ec4596b33e854a8cb304f9033551857c756654ba62ee704facc31d2eb928c8a1672b088b9e7a7d45d522bc2cd5e9f28e1ae119639ccb0e199a3a6f086bcc9a779967d4ba2e4d886bcc435e67d1df1727c0a677a6cae3fbed5e10d204d2889962519410d9a9a5d317034d268288bec2be1a0e130a3c972bd02114be50511779967d518106cb2cc9a32cc42cdce1cc59c3cef384f365ccc32e3a88bed1700ea4d5195e3bd0f1d4df114d4e19e9d27d54b6c27cfe4f477a054636cce41427d0659bcc3ccce2bd3e0e6e72bd52db34cde236ef0a98888ec9de6db7d82a547294442a566699f6b90af6dba41a5b70d8bade2a89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x441001800100000400000000000000000, 0x446c555044444000000000000000000) :=
  checkBlock 7 7 14 0x30c0bb7f87b49b0d426796e34d4e0e24508acace9298e20e3133a4a3a2a88cac9a7b33d5624c7f9135b8ff4b83fcce8325c244ce42cf4e167a9e068b0898b845a5ccf81805335c56568b0cf45a9de612f030f38a92e83a2d9640c29de681caccf12795c1d869f06f24e2a22c1f5969f2bc8aa0f170975d89769a9dc222a9ea4c7f08b0837faec9383a842165610a3ccad2e3da9d86c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x441000800100000400000000000000000, 0x446d555044444000000000000000000) :=
  checkBlock 10 10 19 0x16f3d7c9a659aac9f0ab45832d2e9f196c710a658e15791632d8eb302ade6553e9161171340d8e40c7d122f357be67b25070abd6681819d570769c5c39cf959815557353e532132ab1564d532b36982cd3e1f24555c5c16e736983e4e6775583dbccf959a655e8911608b4f9fecb34dc215e8b34d6e1961970f3fd66976184ba7c8f811e7d3baacb357c5d120fa9f07d122e9388b33caac4ae92156671eccb27c48ade7a0c74fb2c7b3e954092f93cd3e650e15782be6b074add605f459073eaace169c5c32c428879e596b34b942c349c547788b1113caccf95b93e156ef02147989bbd568b0b246c35c0ce74c8f225a6b1bc799871b22c12b739ac8a7942acd2e06f93acc03d9e61f2b3ad668db9ce1578971565bbe4459f2ef1ce46d135bacda607b4cbcc89889bfe0669b8422679a15664b81e6570f3db0d8e0ab26a5c22c579ec852dc9ab33e47c91640d8e578970b34baad0a5bcf40d35998f25b283cd5e7b1a679a5c24606f9079a5d32739221a6e74296eb39e994598794b95e7ca263e3acd3089bac4bb4c8955986ef0935ba7c1e56e4f844bfc42b0ce14b8891d6b7385a657acc0f6b37082161e286273f34d86c70ab3acce1571318ef33ad164ada657be62aa709ea3e4498df215e990af34d32a7778166229915e87c9425a9929e561329729da71f59845c0c2067b53b1c8f8113493dc7e2e1324bc7dce0cba4c6c65a2c45a9c9705925a8b9ea65feb30a7438f645ca773815ee759a64a12e85094f13047d669929e5669b9cde0b389c9444a2b1749be5c21a6ff057914873e9ec9903eabe2e1119ecd53207d3dabcee0e67b45bbc8f829d131f43c53c566a23d26f955822dde5518e9741c839075580ca8b50956699edde11ea163c5586bb045d268b40c9f538ee55875be43cc19c2c91f46cb6851e67b0345847d170377a9c112cb819d61e72522cc38da7d2e0839de36ab5d84d60eab08aba66eeb048c940489ec851c91417cf6932de3e92a2e7a44c0c8191246c1fd96799f48945cba22eeb49a7c092c3e6a9129e36065c3e6b251165da3665c7e060cb93cc41be3607748cd41bcf293459971f79acc1960f6cb2dd165d94f1f0bb32e3e8981925014e413d96f3d1dd1627d971f79be55ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x41001800100000440000000000000000, 0x40446c555044444000000000000000000) :=
  checkBlock 8 8 15 0xb7074a2e6ac318610ec322d8ee10679c62e10ea126acf1b41ddc2618e967c351610e116a11acf6045cd4ef1b67c5ddeab0f3419133a4876187990f3510eb70e921e6ac36981426d69b9cb71a6ab77836c5d0d043c0cf6b7087819f67984c6074f8eb3c33cca22665819030f72b86b85161133599434cda194d6748f2c363a9c19eab8b833d0e4d206a71d24650e679fd860b749996087cf5266b1072ca1ce96197c659f61ad5653835a1c832ac79891359d2a7619b424df61f693618c30937d8fb619e72f3588e9ad1b4389d8a78db0cab74b3cce10e22a3fdd24d0452c9ad076197c206c33b8186739799735328619e72f2c8d27083bc743bbcce13ec3ccee83b0d0e0cb7fb0cab74b3d16a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x41000800100000440000000000000000, 0x40446d555044444000000000000000000) :=
  checkBlock 10 8 19 0x23d96ab0975996e99074c966a07959c955634c25cd32eaccb74cb9c2a62616654be56e7d87fc6c7f8e18982d89dcd511879ac88bed0e7482ce3b133fe36a96184cabc97152cb3ae027f0af5b8eb2cd561de0f297599a6e72bcde0b354adcab0b35b9c2793a51611659986a92bc1f69755817c9a3299cb30f35b9c28b3ad526b156116ab77888a5d6605988acd52790838bba62a166ab2a40af79accef378a92ce2ee780a4c46dce3fd860b7889f2d34c877b4c39cff958ef69acd561a64bcd44ada675be41571b4bacc8b1a6c7798ef22c385f638586a9087cad86c710d455e63cd1611595be5de30d8ed39787582b99516a91f2d30c788a2ac307ccf5de06d7ca5d161fe6d59aac7c92e1a6f92a62ae1041a65e6166f31a64ce22f9558b30d28b5b80b79ecfcdb114743be2279acd15385864f07facd5611732acc8888bc65e6a95b91d44479accc71ed1561822de6195a6b7088c34daab7c84d18e7c95315709ae261ce6196eb30f34996e5931c232b730d66a916625c25e3313268186975998ef3166ab9e8619573d8ac443d92e24d8e54b84f21032fb842367f0b28b5bacc1119e97d152d899cb4444b71b3fb0c1a4454bee12dd16098cf606e72dc8b2ac1ac35c4606c304367ae795956f93683e51789adc4062e77b9d66d34381179a9b5a65595245c2ae2ed359b9c4367a8a9158eb0dd2a7074a4d4e5587cbbc04122cd60621a7ccf526384f28b3a4c303a586e73b849a9cfb779f2ab4b8265e624d163adf32f116475661268b75996e95782bdf675a4c759f6ab0fb49b0c4752624dd65588da9de611579a2d0f61840d968da2ca7032e3e8b7581266745c7e06f930e7a709ac4c5c2061c76624d4362a80a7a7903bbccd60d629c0cf35386f29c52e3a29cb73fe061ade68b5981dd1715017ca729cf636e7046cef1526c7497b8586870e7299160de45d6445bfd660e79399c7fa2c04143b9cab22e7a8ac6d8630c08b20cf586ff6582bd2737758459dc779feb30116b3acd0c9a8ab0c879fe186e722e6a4b5decb8eba552cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x40041000800100000400000000000000000, 0x40446c555044444040000000000000000) :=
  checkBlock 10 9 19 0xa928a2c1668b65b3c53aac99b0c2cd5608f2a916cb2dd3e53bcc53865a7de6054a2d96799a71f5b81530f9dcad871108b10f3ad96cf5487fb2cb74f854922699f556116eb2ec244cef334d4ef91964cd52152cb63831c8b65c7df2049c34f92aa5cd9061a3d3e4ad4ec779b8447822df271799865b87cccc3657648b0d1b34c3e52e638916cbcd4e27c126f37c93e77a5c14eff7c87cb4cc377aed560ab7faec638d95599e0eecf49bcc0f34595735232ff6c8679952670a22c31fe31c31c8a67799d62031729e368f1266791761a3655add532f080b4e2e599592027d5483fcf39faa469986ef12e579530197814eab0ab54add660a987b0ceb95865c7c2ce36b70a795b0ddf3d8883da9c25ef33882bde6d965a7c0a7579ee7ab3053c4586498ab478934f424de72b44596a9011267cecdeb334cab01f4d2cb9da4e0e03dabd4e6f11f9ea4de70d709e429c1dc8998bbd56032a4cd998cfcc718ea73ede60b732ceea903fd52673bb1c4c526ef1524f9972b61835a2caf0aa8f1d64b98e09bcec6a7f1c516cb038a2d760a145aeca77f833a5d26ab04f9968b28845bccab499122a4d353addf24cc8f854b0d8f2f266116a78f996f91565393e14ef32ec6cb0d1e09b9fd3e559f43fb0d974713e1fcbb196892cd5222433916f30bb29d1ec36386ca9c22d8e9f2a61a1167f29cd32edf26f0659fda649465a2ca754822d3e54d74224e2a7638284ab9eccc0cf3d8fa9c2a57669c95f2ff065a5d66196116b32a9658e04bb0d973f18630d1d4959632e566554845aac972a429c8b6392ef386854c94a70aa0e2b34b9528b0479558e195526b7ca4dc31302a5763f93e699d942194196b2fb6c85bacc4fb2cd31521a7174cdb20faa95d8bb53aadfe19c890776794e8b09ea2e3e65a5c29d16d331c1dc895498e08b65a7e7a29ccad979845aa4d30ee25cbb44aac32d2e6394e6c8a914e44bfd56112a934d6ef301df3345a5d3e5986ca2cb354b3c19ef3988549dc7d195b25081fd3e9765b0e3a1527d22c29e86ef022566ef8d9f669adc1ce7a29c53cadde7db0cf3888c716e5599c3fd9611f54bcd9e5594e2a41dcff89aaccb5da2c53888a9c225febb55b4df214f2f044d52bb2ae5ed932c1b2a74598e2ad763651e1f2799f59747079a5d66365420d92699d526f1e7110659fda62acb3549258b822de69f116a12a58e0975584b99c19517135dc7c4958ecb34df2ff70a1c1428b6998e6c832e62a9022d967f4fcac2572f33b1c1fcce284cb45845a4d8e285a6ef8e8772bc57acc46d52c30a727e3e09329a2d520ef0d27d5eeb093b2c267352a5971b77c759ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x4000041000800100000400000000000000000, 0x4040446c555044444040000000000000000) :=
  checkBlock 9 8 17 0x4cd0725e2cdd20459a6658f9b40cab35b986a98ea32a708ea5d8620e59a1dcebb0bb33e2e33c29cb3739fe67aed0e23e8ba9c8684fbad5ecf74879c4c2656640cb36995e63a9c103369958659aec45e5ecf8e91318e3fd66a715ecf70d448388db0cab53883b0d760eb25e0643a9de6079c0d4e4fa5caf0b3438d2bb73822d2ea72bc579d604c9ade665a5caf8da0e9f15eb30879ae06166cb40e3610f35c0c1666b65a071ba4a0e126116b3659d2618e4caa96786b01f4772a9753e22d57130799acca1572f8c8b727c126ab2393f2f89a9c10e9983a3224c89bfd56bb12e0a933a5c912ec08aa933a2e6a25cbb4392f176ff39d0312e13e974595ef38c88783b3df208b59bfc28566bb0b37c88b6395212ec727ca92cd4e022d9753265feb301666f8f955260a931eae6734c8b7fbe577130f967c1dc33d25e14ed311f5492e57cbd3d799d22cc5d853c0c4bacda6874bc818b3579220af29e7f032cd3147da6e97381b54f032cc59aec13e67c0d0ea9019e8b5495f3545de67dcbc59ba63b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x400000041100800100000400000000000000000, 0x404040446c555044444040000000000000000) :=
  checkBlock 8 7 13 0x32c81a9c45e060f71b55b6414283b4cb38b8ab0d380c5d0d4754e1562a6360fe53cfe2e4bbfdb2c31176982a63f33093578af2cda7170d63fb0e020ab8da5c59abc202ef46cda15f1759b4d4e45c53aac2be2e27a6d53b4c22ea78191d14e6d5492ec36cb9c3fd1639d5e07d739cd5225caf03bb662e8b2a87faa5663fc1fcce3fd16a925c73805f33915cf3d54855aa48b29c9f6cc6d86116d913e1f415653156c39ec6d52e709e80df4332a2c7f61c6d52ff658651dc11516a9049a2c9fa8abdd6cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x400000041000800100000400000000000000000, 0x404040456c555044444040000000000000000) :=
  checkBlock 10 10 17 0x1e609f8bbcd5e6998f1f2a475869c362e13e9709779897619d6a980a4c27cca1f6ef1e6226369f3e52e080a4df68d9e67311f8d9f6ab0fb46d2e4f832bed26c35488bc6c8bbac0ca7354bed5ecf15207b50bbc24cca50aa5ce7c89988b955deab03ed5e733291ea93e59e0a13d99eef31c32aa586bb09f7990d08955952bb2bcd3089a4bccb70a4aae36cf8b88da7c21a934062ecf445f631c25d9e9f12e0fb67a4ccaa961b64538e70ab4cb3c891cea74b888a9d8e19e9930ca75d82dd1661a7ca76c8538ab33e1e88be4c30ce16e8b8f853adccf8dbfd5229c27e62f33e425dcf271ce2ac4b976e73e6570f030dde7caed561d70d53c443cdd63cc4b98e9f0ceab3e8b74583cd034b9ed4e0bb34a25331f13e1129f176ab9982ecd2890b381b3d3223cb70b3878ce759165353c6caa3e453b9ccf14f1116e0ba9f19ea93e88187cc3d6ea927d1607fa2cb654c0c3cdce819ec79add4e0a779a0669a5c912ed331f0a7549b22645b93ea7365e60ef3da9dce40c32d52b308b4f966f339d9f1b328a708daad2e5d9867716e6197711053c6cd3558d34bb9c33d161868b25d3e30c4bbbc9f55b642dd12112b73ce36156d924c364e65333824ca6cf1d667add16a9067adc4b9165bbbcc7538a70994499e7d94e9736433cc37792b225f2bb55875a440eecf79a0249a5c365e6c74f95425de6738c387853b4ceb8885d9f70f46c79879a64a90d33ce7aa78dc7c33dde1e6cf2dd52d99888b9172ed0f67bece73ac47d3e0fb67aa49945bce0265979ac059996979ecce3663873a5c47de6a91a68980846d865b22c16e6d48b4d4e1e73d224339163ce3e107619673d22636a9678f9106a92cc97152c3264045c6e7a6754b3c61841aa4d37383ba2df2ab5d84f9565ba2c2a636c30daa7079b3d161c5564b838a2c974f85f13d8db3d52530619e68b559dc2a62e1a65db9cb788a25b20fb539fc32c11b29b2d1644b3c7f4fa5cc70e75392ebb0bb33d6619e4053d65932974f88b08d9edcebb539b43cc22e3ef94467a1771f0bb83c5e029118630cf603f8c35dc6cd336c0c4c4f60fb8da3b0367a2d4e4bb64ca87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x41000800100000400000000000000000, 0x40404040446c555044444040000000000000000) :=
  checkBlock 9 8 15 0x19e0a74bc7de70d079c9d034b881acd76f90993854e1e6eb3e632156f31ceeb31e3f11079c0d4e39c4cd26f329c13f3379bae3e365314344ee1a1e71f88a0f3d709e415eb78b8f30cf2eaedf218f0f1a65dc5c14ef32ecfba3863a9caf37c35c21b2c3112d33eceb88cbc07592f0d499131f364156a70eed99f82655f1f3651275adc0c736a9e7e18ea74bb0e2224df31305dc75de8b8c363879b3df21117da2e932623cd9e80b0c33d2670986bb54814e1d66f54b3c67aec79a4632f9075a9e321e6cb1ceeb8fc441df119e84b976116f330d531d80cbcd622c22d2609749a7e021f257a654e6cbcc2be3a0cb54a2422d52b31163cd5248a9c22e6b44b66221533d245f2b71422026c9ec31d4e17552972ce3a0f73d01fe7ea94bb6622c38982068b679129f05ba2d4e44b4c709f222d4ebb0971cebb33d66186206cf45a5d3e0bb3888b5bb4d4e6d101738bb2ddf288a4461840dc22dd9e8b5398e4bb650e65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x41001800001000400000000000000000, 0x446c555144444000000000000000000) :=
  checkBlock 10 8 17 0x3a408577a9d4606919d4ea38184648953a8de6024d9e8b34994890f93ccde53c4c7788b7fba596b711d4485392f7095e8939c86a2e4c428c34ce2270d45be43bd462066b132204faa3338204d67d4595ecf0a74482663f337c88908953a8dce1f7310cb39c342bdf665c059f35328ab11214244bfd6e70c4c08337add123ea1c7c8f9508fa23ab71f5121f59e3ec224a6a132c7d3383862e3ea25078da8cea1f3131ac8729cfb073378fa24cab898cf2dcab3581f70d4062e731ce4059e7d518591f48943d8c08353bfd6e21ca321b1729dce25f0d39d177081aca651a3c1471780a1a7d67c6c5083ecbdce142f9708ff658739f2655b82672f21cce7d67a2c1cf37958ab89abe2abb04a6068b2dcca0978ec650d89842a2b3f1168d89e93155cd59eff7490f41cff27e10f8ab861b1305d9d4b2870ff9a87fcd5221138aa62654663ae941822e678a851cd45190e1acce85869644c6368a89109897e36e7474a68cba4434da3ed2e067cc4e112c9133c3cb73584297c97519954e09f51d1c810a394b9cff0cb48814691999d451a9cce21a7545a5c8b9298ca1acf1963fc3ec35a9e1e3fd465f2ec4fd0e53873c5d46cf065c34e99fa5cce13ea3070a1cce45d0d5197ce90a3809d286b3e3640421b01979074391d386266721acb08180a1aa33a517153e87f96e75214bb08ea8c879a81cdfea3949c24280b2a394d160e0ab4394f3324c7fa8c1cd564388bbfd460fa8e8e4ea28d4f1b01c9963a215c23a5268b8a97c24cba22e8aa45d26d50b0c14ee1659265598603eb84d6cb24c8730cfe224142ff70853a5d3141d86650e94c8f925c28587071f63ea25467596850aac0fa53994754485da2a55c4ccb40e1a1f451a9d42e121e0d6737f9c216481ba4899d2a1368ff1fe5f0a14994e2850e74cfe2a0be7f8bb50a8c3a5069383b0cce1331323222aab89bcce13a55ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x41001800000000400000000000000000, 0x446c555145444000000000000000000) :=
  checkBlock 9 8 17 0xab0f9116f382a7c4c482a7de612b51bcccb415c2146f34144594e810993ecee4d9b44d53229c9aa65e629dc2890ee1ff3d4c88953a2ef955b1c28e92748873a6063a53e2267b08789aadf210ef91057490ea73bd96b710202fa2e564d3d8da20a6d4f807fd6c5f358a8da5f6388ca14931058d8e969a7c43a0a1d444e0a6d27d0748947035b869ba4474db0310e74a7c4fa44a31d20e28f519021178a93cdac753b0c45df283840a2477be66a1ce70a2507048a2e62f9328e10d373cc420ec38bc04f98a88122ac32dc1c438bfcb755be4116539873d8ab862616e4ad071f245aac81a26b72a844d6ef922d2206f95a26f970c5c245f2368f938512a710763a06c302dd12558b87b4598e040b9cab95a262de0f1709195a9df24d089819c21158bb9d02639f48788da9d1207d83b0ce163832d175d10395a26a77ccf60a29c29c6a670a75b8165358d9edce226657cbbc539864063a708fa0c33e9c27b0fa455c2898da04385127c889be5151137fb0cab33b1d46bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x41000800000000400000000000000000, 0x446d555144444000000000000000000) :=
  checkBlock 9 9 16 0x28cfb2545433cea0fb678f340d4e896d819f0d35cf41ae3e4b89ec4cff53815637bfe3641d466d9f59f250de3e5fe3e59e53819f1b32d05b61f2790ff6d87953cc5124fc8b2bd42113799fce729c499961b1559b2c36e821134bcfc89accdb6593d1134b9666db2d4e1079ed249ea046f6784b9f441b9cb3037a2c9f2ce2651b2c27ecb8996651a4c12e759ea2a197151969733a9c06f9eced033592f438409f546cf8683388b51c5404296e7f0343cbea750b0c32d1222e898f80ff65accc336cfa509fc1f51e142c3498cb1467d45d12671176dabe2a0b39ecb40b7137c8ff51966455e6cb1159599627b2d0f37c966428ce6b32c340cec32f9660ce5f454b3518f96da84256ff24d4659913057cc51333c55b60f2579d4262db33c55968953b1c1b70f98833cce1664d459ae1a142f90facf06d9368a2224c5fe67cb47c99e6751814eff33a8d96893a82c9d422d263fc1ff3133c4d42f911789846d467d04b51b9ec4d96657facc5188b22efb22eff0a30a67534b6cfacf928cb11f8bb3c3e63e2827d898db8d94e5786399cdb2bc57a9e628912533a364598613b959f26722e2607cbfc811a99d46a103bcbcc389861cec41b9e368ba1e0cf659ce599951657c362abb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x41000810100000000000000000000000, 0x446c544044444400000000000000000) :=
  checkBlock 10 9 18 0x5fbac1bceeaf0738e790a273b414f35988eacc3ae264b47d35be5569725a18d668182be26699ac1dcafaaaae2e3fcf32068b9177c966b7082d262e20b177c9d6ab45a8c5f80d6eb97c5d1628d8e598d320a88accc79e873acc559164b8e759b4cbf31c8b8c72ce229c83fd170331cae09735acd030b7819668b2ae3a73a8cda08b51bfce72dc7388b2cd473302be0679a2cb32ac0d68b75cbce7aac5e429915e0c244c5d4608922abc4ad2e3a5d644a65de1d71120aef0faf906b45d5e699963ad472b08babdd67c9944bafc25d562fc3acd63797f1757882c0c2fcaf81c5c0af1757bac82be546894590308b8ba24f9019cd6898b932eb01f31335c5d1283838c952ea36381f28b264923ecf41bd5e65044c8a7ca5e66578c72be2e8903dc164a8ba3a739e40be4d16432df3074ba1d669307c834df33b4388761a5d660cb7fb4caf07fb4d1b438f6b351879a5c7b2dc15f432fcfb458b31f3173ec7d834abdd607b9098d7e8b5ba8c2fe26758a37d869057c7c8f34a3a15e6915df6a38b889bac6b116a31461d6a38f9a7177c8908d37ca5d66ab4488babc3ad5e34caf8ba66a312e08b214497e2247c8be8bc7c6193d7cc3c45df661afd463e52b3845185b9aca375c5c45cf235bed5e8b0c38797e08f92bccc36987b3e47cc5d5ec71218989711392abc8b12e877c8f620e87b2d86b349c544eccb090a267eb3998276a308daac9944926af90a2df628c599214497e930b34c890a2546b781822526af049c855e59a6424df6ab77844859c7532d30d62cc894c8fb08194d3cc847dafd168941cb349abc26a892ba2a09aa434d44a2c1a73549b1cd259849a2c1b457bed1b4581ad16932de068905b9acee44ace3aa38b89704595d32349253ecf6a32ac2cd564c85fc7c8fc5e6a08f51a2c5594d51c5c51889abd8efb90a2423ea307b3cabcca15ea315e4bd47214488f2fc45d127597eaf6396693798089999fcc24c8bf3ca8caf08bb4d5eef048513333ccde069c7d6e43985460f34b9a6770eb90a2532224cb08bba60675abc8749acdcf011261f23e5127498cbf02247745c85d66591b77a5d56598929ec75a641ac75c5d22498eb0499add71592be40898dc85d649de61de065584564aeb25efb1943d8ca7922ee9499010732aa24203217d9d66b1d6e94ca2c117414d7034981acf673c848eba53265acd5ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x41010800100000000000000000000000, 0x446c554044444400000000000000000) :=
  checkBlock 10 10 19 0xc6791acbf07ccc4723e43fdf3134852e69aac44df245a0a90825e068b2ad5e06d5bc5da663a643cd5e07ca252eab11781abd1640d8e10f55ccd170f941c9a0ae790ae0ca6b1cc4d128b54a4c1f2a169952658a928d6e11b4b9a6a36182be1b172fc51823f33909bc11f90cccdecb28d16a92263fd217ca1a2228b435462fc1bc920a32b9347209a6f2fc8a8b54aad120ff69a8c972bc23a7989883a1da65f844ccc2256f0f21c45e3a61afd4645d5e8b07b30cb62fc1ed7f1730da61175fbcd5ec71139d9e62be2e0893cccd1731caf37887a8c2ae3e7f95ef306b2256e2f835cccdecb4586f08b37c1d1711d899470f1e586a949c547f8a17c8f38a879cbc9797da63d840cf9999153cbfc799f6af029d1e061fe8fc85e69723ed349822a6569be409793e2669698f2891ed6e07c8fa86c4d05348f28901a61a899791e8f88979b4d561131e68745946206654ad261264d61be422c1e4ae7cc4d210f2a349a24498a30ff4990e8b2bde612b87a4ca361c555203da5cf932913031a61ff13112a379c544162228de625e26146f369b0c9963a9c4981cc140d28982a4e06236fb0f2186e73bc3443d96f9558659dc9084cc5c1314ca24e641c84937d99629f2d11279049cb5129720c4984b9ecb78fc16068b57855853a1c2fcc608898d7e539150efb0ee23df6ab32c40e1a1be0ec34584c45d32d2d214993483883c85960f3170f232e0e8d97e8b61c540de5f98d1605d7cc8445b2cfb49837a2c1bd16fb55a2552cf0d311369b0c446269705d8d85fc955617e55c6c9aa22d36191b03dafe361fcbf69b0d6ea312b8288716e7951c0cee0bf3da1c0f29321df60872fc55a6a71124556e6190e142871ecff0792fc8322adc9383a8c26a876184bc14898793dadc2c87fcae0a678f29319e3ea1d4e226ff23d47032ac5b9134990e3ec24e562566797a231321c112679a51ebf558089899f65b96cab27cbc61a3c88913112695b869498f6bf51c351625c45cbe4ba8c2fe1a2fcff698bf45889a2c1a5fe891e67b53a4c4160e79a2622d0e414879ec975382f91e590b68b1174ade624e0ed351b0d8e45c5b9861f69343c0cab2fc619154c6262ad0e0cf7daac2ae1ec331d7e0cb29cfb89a4c4990ec32fc284daab9f99c6586d5590e0daab1074548687618cb2ac33d56659a4e7478430faa1112ab20eb70be1dd7e3fb0d471b0d24fc51a26f345e3a4ac1424f9f8df1345d862fc40ea6b724c1be76c33fe0e0a32fc8a870bf10e5fc54938785f9be0ec32f86f2fc37aac3785f9cd5645448c306b619f63e8c337a1cab0d211eab1bdf62230f45d86bf67a2d52d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x41000800100010000000000000000000, 0x447c554044444400000000000000000) :=
  checkBlock 10 9 19 0x7b3bc6cf908375a2cd30bf3d9466983792e4f45abc1ed5e18c2275725be46f4bacc3adf2779a605198cd69734d66e70af7990d15f210613ba8c09eff1a546bf458e7414d377822c4d21055799ac1ce22378d6af096a5c967fa8df21059a9dc73a3a828378d64f7ca5d66ab116222ef40cb320a20a7c996068d91355cb415e6589a062bd571703fcc2319146945a1abf51935073c44dab340da6b704bbcd5e5b8971d72d2bd462dc2bd6e0a344c4d567598dde0872bccaa3146ab0657c8484ca6b2fd12b7458175f2671134163a116f37c8ab02233d9999cd682caceb73a5c37abd6663a4c1464bc34ee0ae5ba8d161ed6621c32a8c57b1cb32fd260775fc7c6395e5196717063cfcb349e2e147331164fd8e59c5eab21448af0a349857cfd132109343a421ad7f0315e17e7b49b1c25cd625ca32bd12b38e836c5c28d5e4b83bd669714659abe06142ef2cda71d3adcf010415a6c395832a8cf60d6934b9d62027301a4cef955819df24f61a5c3d8fb3ac1ee06e70a1779f240d2ec39685092ef312ec339c2856eef8da8c26e6b73986439e622e8ea22c377889caceb2ac1df2b2ae224acab89cf5f2d336808f1b51bcc15e7b4ade60d335a5d56f91113fd05958142af3d8af95c46064ada6e711139e7e8790574b0c0d6977f834d566b21ca37c80ab9094d2e699ace921ca373843c964f61ccc5782bd4689bcd0506551ade3a0a3a895ef33bcb77c81ae569728cf320a51b4dcf1f15e28caf46e3a0a32bde71d73c056620cd32cc2ce2282b0cf90fb1ed5e10596cad86a33a58ea70a73297e30c369ace900ce4f908d65336845c6c86b0ceeab4b822e4f909d2eb05d39aac1bcab8b822e735596e891bc977d825efb4b8de9309746e4303358eb74a2c39e0605393cdef340ce79091d74acd5ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x51000800100000000000000000000000, 0x447c554044454400000000000000000) :=
  checkBlock 10 10 17 0x8b7fa5c0b389a5d166f07f98c89a2d2e6908b378d31706b1755222d2d1160b32be266b22d062bd571751adc02ea5d0f3345d66266cb3ad460c6a32a4328895195e8b5b8113131ad2eb328ca9021a67439c47d4b9468b06b1227d9ec94758895192b57c5c308fa10ea325d1620d526955a4c51821da6a3618a934c7f86f1a51669a5c1f4694b9526b01ae92ff3cda6a320a359a6116a3889ff1706b5594604f378d6a928d1628c2addeeb34e2e45c15eeb34e2ea334add12106a928c57b4c32d524b897598095c7e66714ba2c8baa50e12e3eb4c38abc2bce28b2a546ab10e0e65b20d528281f5166996c9751b0c458611128b5195208f44a8c9712e3bd468b2a556032c3cff458ff6992ea3619a5271512b2c9d620aaf598f310e8b106a31052dbac2ccde43b4d6e1bc5192e7b051c352e10e6d69cad8606f3699c43c87acd3f33844cf64490516970c38a81ae664cd168acbde60de87113158b89ecbc2249e09f3d77a2e3bd666f0eb9fa2e4fc8f45966b789b4d562a4106f34f515459214f5157588bc4cf33ac112658b9e68b518a31134be2e7991e8b69adc3ccce03894e26891e64f4581bd2e09e5b4790f13044cbc5ba3e268b12b828ef89a5f1569aac097519b6565495608999d2e6d10ea922679b1e7a226c72a4a32562ad2b89b4e2ac334a9c49829e7a4f558ba10d2246949a2c0d69345bacc3022516532790f6590561aad2e08955a44329120ee6f61877225568b0449bd6e194969bcc34997419424ac32ec0d2655853adc2e861974ca932ae7e127039688921e6f0a7499868a9a5166b0a78188783ba4487c1e065b619661e66929c43cd6c309dc1d866f45a1d5241c5b8538fab349845b2c1ad16934bc0c277159294e12e41a2ccb82bccab22a1e69729c22d4e932ae3e24a4863e9781925093224f6832ad058bbad5ecf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x41000800100000000000000000000000, 0x1447c554044454400000000000000000) :=
  checkBlock 10 11 18 0x874bacca304bb9d6654875c5c738a334caf8b9f512ab166548f30b3548da86c5cfb5583b863b4d2ea32a41139dcfd0f488959573f4bacd86d90971d612e897d986ef186b355849acd5e1ceab02cd127d3ed5640c9abed86911d64be2e364897d89ebbc32bed869354b3c24459aae2e15eb331d2628c9712e0934ba0ed351b1cab0284f7175b89324448cd48d925049914cf2b879a7175586b01fe76932ae7e9709ac6c4b90eb6a161acdb249475bbc20d5e0f6af30d22b367c1418d46538cb5491f29c21cda9ab6444a360e32b146896c844abe42f32862368b539a61a717739f6ef01469321bce2aa955879a9c1198ba9db22632122f1b34d035184654e6d04f5195e8979a2c113135588d96cab14ee73ed4657bbc0cb7397e620a736bcc7988b518be658aaa56e21c05b43c0d4e0fb498fb559e7214b88b88bc0df7213a55e8b103499b23ed5665bbc558f308accc99b2cca398404d73f79a06b72ac405f636447ade06bf4583ee0645997211218083cc541df2181c05f6799966549aa59e22eef069bfd121b5b210ee7539f6047a8d121b5b317089898439b5b2a704bc849e5188a9c451a25261b5b222449e428ba3c8712eff53bcd160d979c54eb54aac15e15d468b44857994558329ac8351a243ed2646c4dd12fb51bbc5186549aa62a115549571708f8b827a2515519528b6c875bcc3ac6d51956ef22a45d1275847bac2ae26896984660669c5c8abcc2262eab6ca2c1f6799962a4f51575aa54eb7069bbd461cc28c872faa5260a33dcf43cd8e97087a8c1bce669b1e560872ace72b3eddf155389705f9267b5192e8b07944e567d869c5424da69751b1c27b2b8aaa5b2c305fa2e1a10349bbc4bdf67988ea1e068b5381e67d9ad268b1b41e64224c22642fb77aad2e24c3ce7b0d40c1571729dd67984b86535a2425c939fc55f72157830e4209375c85de06b49c84cb1507d96d0ed911e21a8b81813d173329c99a4dd629c9dbbd1b61cf43ed56156819873d1335598681b6516bf54b3e221158ba4c53b3c14653b4e2a67b0c4564213775c5d2611b90a2eeb106126612252e6cc0d4e17c41d158bb65861a68929c24ca7a4c54cf07b2266ad9069c55120d344a5ceb45d4e67986ef22a0c325679872155a2c6987b25d076c8819ec5f095c3e7f1504bc3d3595a26d953b1e0a69 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x41000810001000000000000000000000, 0x446c544144444400000000000000000) :=
  checkBlock 10 10 17 0x83a44489d417d2605779afc2bcd69348c542ad3636c13d163f90e4da82bf2acea0df1b2bc2071b5fd063a146ab0f39f828c738b9146f8dafcaf48b3c9a97e09b61be4bf33ec208761acccf0a35f8bf5985fb3e6b490c35999ef33e52219c378a3599871b22e3ad91d62adb6438db11b48aac99091a49741c31ba0a071d5f88b27c4c865a2c999ac3c167531b60debf59997418dbfd073e67a30c19f1d5f90f0308ea65664793623ac333d7e67061c5e0e30c91067d05331d59c6c898a0c0d176791d59a2db27d1137585fabc36d06931ced98a845db69b08b45d3e37932bf67822e829ac551f02fe7e8b8aa3ee70d95f9411365fbce2b173885194c41c7a41a3c13c6b57a6c57890b3ceb7d93545afc0a3a0bee2e136af6d846d464dc5e0e7993b116e712624cde24d16f3758f31261b6571ad169b1f63acdb40cf33ee42a0881c5c50636f392afd9e6502be2e45a6c8624a2fca381a271783855826db715799cf410e78fa2b357588bcbca308b4db6c79845a6c27e06bfa0c959e71348cf19675879519f60872bcd667acd327724e7da262dd4633c33cd675acc832ad32bf1ce15efb25e6dc95d6103252060d6bf92a65662371715efb05fbacfb35a659e9b03ed5e937599e24a9359851acc19e5d45adc57a7c33d66993b824e2a4c83ca4d9eaf1250ba8b4388bc85326dacd360eb4c9f645a1c7dadc3ed6e0af73bad327f2362cc8745b644d606758a0c0ceb4c9158b9037db3d7e590db578af6786da4ca359a9e22c2ccf2cf28c7f3b87daac55bac759b62bcdb7d916cf126439b6b34d9033eceb28c2cd0e7f11789a06d9051cd5d66d9f621c9f81b3d7e7101b66b24cc71309b2fdb7170db5789b498d6fb8a80c73347946b713b8d8fb579fc990993c83cbec99579169375806b7da4d361f69b40db6af23c116a346dd66d9f611b7da7c2369f39892d04d28b26606bf679963a0af83aaceb20e8eacc4385d59a0e9b22c27cda36d5e599fc4d8873cce759b6445c8e883a660665accf3a58eb079a0aacf397833c6d0f02ae82534c8fb4fabcb30ab8b8af2ce1e9b6db3cfb01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x41000810000000000000000000000000, 0x446c544145444400000000000000000) :=
  checkBlock 10 10 18 0x25df20d3899473b36d3eb30eb34d3e26d4679adc25ccb3ad2d21865a7c89b6e3613e7c9b5a6ab0cb31836d9f1b34c34df244db73355806b7ca42db1de2715579bc1969f36e661f2932ac3e5d61dd2e69a7d6604fb2e3f4f579f4364156d933e3669a7e22127a093e4859eaf6dbec57825e26ab778cf14667afcaf4f833d469f24c5589333d3ebf5982fd37033ac0a330a7d5627d5e18566cf0ef55845d2673956bf28c8759b666a0d65198ccf051a4e2a26d9eaf04ba1d266794621c2ad0ed328db2b37c8578cb599ac9f017e9b4fbad56105599f33d57b3c207054f8d327df2d93ec944f83ae2eef27d562241de9f44c5d5e22e891254f905619ceb328c2cc75a4cdb26a898babe2a3ac4d91b0818bbadde3ac1f5d7174f8389971b3fca1c5db6ab22e22e9f1ee36b30b392875a7cb30d2db8babd9ee90b206dcf52eab25e4d426ea243e7a596dabd9e6c863cbc77869a7d5e5f835914e71054f9e6af20ad35998e0db9aabd9e6c9f51224426dd64b834e2e8ecd512ab20e75a2e5f91d1171263bda7513ea3b351d72144abc0be9f8d84d3bc4f8a38bbac225de28e2e7fa1edb5584fa249b0898b93eeb04dc3e5e5049aa262edb5784da442fc744962eaf21e8b90f57b6d66cf74859b6cc70ab136af2cc9f210b72ccce1ac31cae9b2cd5f351ce1b7354859e7592112f67a2c8127d6e28caf5f9942dcaf67827d5ecf408da09f8bcd513450e936e6a40cfb25c519087908bbec9e738d72110373ba487a2e45d9edb4d8e71e61edb6fb5f81df2144d164f12613f1739e429b0f39ab64d35b93504da048ee70e9485ce9a8cf1ac9f4d831cf69333d7e5911f45e6a45c9f90a8289599543acef4d8227334fa5ca331c908e6185d251a2d1240cef27c24e5eeb0eb3ed16cf028a8ce99a89d91703081a4cabaac5ceb13b818593583994546fb90a255e126af09b0a3819d665459decf030a8e6a0a3aa93c6190a256e147133ec2bcb244c28a8ceb2dcab44c8422d9e738225ce8b5786ca2ceb5bc0c329030a2a33ac9744a7c2ae2624e897d845aadd6c75f86f47c40ce735956d92bc57b3c1a71f2bd022be429b033cd6478188dc5e42368babf19e1accf4d8818ba6b24cc75f9640e64f957133685b99e63cd57e17f03a0844c9f39eab332bcc790a25671d0e9448936d9e622eef69875844c5da6e91e4db63847c8a1ce73699ac476264ee426da24cf1e636a3ad95981267979a2e22ee94bcf39291497826e0717749e640c39913171ec9f6dcd4759b61dcab36e2e13f1726e97c74f37d826e2e6dc0ceb3cc3586d9e64f1ad1275bee6a36cb30fb4da7a931fe4b21579f60299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x41001800001000200000000000000000, 0x446c554144444400000000000000000) :=
  checkBlock 9 9 17 0x21a0f373cd5028e90d02e9963ae94c88fc0c434de8713243a8df2cf10d5191d598b3202a3819e622228dc31b3cd123e41a4ca225c218ce127a897cc4d96b71137c902013f49995031359c7632038b9d03351671112b02db2e7e13159cf61f133290e51be489883a1f2f21d3641b861a1f2105c233c978679764a88b849e8679764af93496c89a0cfa11959c74206839764a32c79840cfd0f4390f599762651be444c37c1c9e4f8878de1dd0f1328df24c441d0313044e2a5d83a1ca32fb854246d171669909fcc6365982cd033f45e266782ae86cf7fc75d2c31010fa4fe03032ad9e3a408755ba636e730c1cd561337fba5868087122606cf3a823a7544c647383eb0d661f68197d9f0d88881a3acf2dc30d1139e1a651ce186b3061994b38d956cf8eba532112b70869653e4c8695bc6c28406f95cc63b1344aac9b08ba1c9f8391244d560bf0d0cb252ad9efb19e2c2692e9130a3c4e5e8bc550f06f95a670712f87a2e2229b8db3e1a44c43c1d351bc268de5f50b0dc2bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x41001800001000000000000000000000, 0x446c554144444600000000000000000) :=
  checkBlock 10 10 18 0x16ecb0f32dccb899d273b0c4c99e5bafc21d9e32d6e3a424e264d9d26519e196b329e261074fa847d26d0e32dd25b61826536e707d4c90d88a0ec32dd7f030e1658ab156cf1bd8630cab5f82adf20a75bbe62674b2c19efb70afc55849be48107caccca9909b2dcbcab3582cd42ab444cf29238cec45cd6fb4385b826c8336c366ae15fb0e1e024e7af935b3c29d96b704ae1e67ced279e8ff74b0c73afe0608ba85f24ca227faac9787fb2cab8997ee1097a4cd61f33d4bd0e3fdd2c3638439d2cf2061ad96b703eccb4896e2639dd212b4c99e14e4d96e5e559ac29d025b9fe1f30d4c865c7495be4e1499431304daace23e83e67b3350a1e1e126cf26424ce2598a70e153a4cb7132841f4b626cfb50a1c265cee981b0c2cdce6796e33ce1558558e94c9371d10386c440a17da1c9b87b8586bf10e14ecb26dc20a1899e65317e992ccfb55844d669326c8713250bec359d2831d22b8d6ab0839d85595ca7509f610f0f3ed365b61b1e7e6711126409b87ba5014cc759e09980aac87132069359954e44956a3086b8626cb5b8991172653ea301670d32a6546b703a5018ec5c7d0ff40cd69951821e3a8ba6566cf1114d889075868fa9f2dc9951b8414d258b8cf37889889f61bc494da44a85c21d2914caad7e09b21cda10d43a6d9e5388717e9b1969f33ca78196c4f8a143820f477099f0d1f42acda2f966a15f853a442cd431d0fa99749cc5989b0b67d2cd0e10d70c54b30d29b19e995f82cd2226e3a8109b5f90699749fc265fe7088bba50d02dd7ee189a2e7d97e2a0bf92b84e73fe0e45c29dce5585b26d7f0d1fe738eae967a8c26d7e74850a7c3eafc3eb3ca74383bafce9938ab0e223a70c54b350a1c156911671d408654cba43850e558ab04d55b84b3509113853ebf39859a441363ec34b637a1c7384db3cb348839d029b8e932e90b72cd221c536bf3f850cbc3ed421dd7e739560b73a9027727e4e136bf194ff1513e7f97f0704dbfdd2136e78693e8bb3d46431257485d0b32e90e5fc36223a826abf4195643c35c24342fd1186b84753a53606daaa4a14ee944d0298c7498883a1e261bcb713192cd57ee15082ce262227d2cd7e43c347f89b738b3558e73fd7ee94c99d871b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x41001800000000000000000000000000, 0x446c554145444400000000000000000) :=
  checkBlock 9 10 15 0xfe5592a0440cf269be421f059294e79aac29cde1e71d1258ec142bb84a71c4475fe1469944dc28912b82acc69a26103133ccd3929252262e117799a67912f379031353be556c713e6381252ea2e2e59c6c24a5d264db138290308bc6d5681c1440d6655a65ce0f6d30da9924a098cd4e71b45df645c12f358fbfda69f099558632268722e9f69b1dc2bf047a044c877409ec9f8b98e040c962e4141ddc282c4d8e5b36843c3c4f66638845cd60a08179a3d472b11e13f17415e72508ecac4e4e18e9de67137c836a64439259ab844b89712e6d26c26d2f053a83b90f354cc0c9288195c45656929d60a1a6459b5321172b0d38da2efb70a7d7e20617e9a9bc875b19610e0a0df33458f2f91f21338ec9531022e1f258ea2ebf3a66a9923a10f1720ef90cb44ea31d99874cd4227172abe49288799e2644dd31d21a0566454f925655b1c4b88da1ce95993e0c72cc964f36844da64b1667b2ac3cbfdf29922e059cf50e559a89cc4df20f351a272b10e518519c657251fee90c74b819c971321ce959c663a44c47a8c8770a054ec3045d671b0b392c0e0a06d4dc0c26cdab34c9c249420f2581be48e840ace0a7089ec7d077c840bcc9f10f44ccef9999bc105819ecf32ac9f08779a2611f81a4e6746e0ab340a9d964d41e733658f6f9059b2c7ca32ab28d02a709f3684f9b4818d9667c88ba26f91ceb355a65a61074396c29e3283a267b1158d88cbfda683a7c1ddc202ec164a5b3688cc74e1415133d88bb860f031254d99622f0382a2622f0544cce51913053c5e06898a370c951d23a87a27313c84751781a267b69be4218cb19667196797c8464b7174f443ce68710f8ec4d02040a1e1e4184399d7f1b0651364a9b4cacd86b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x41000800000000000000000000000000, 0x446d554144444400000000000000000) :=
  checkBlock 9 10 16 0x89be4226879e46f98a250d0755087d02d9962651a85f2c314e0a17ca9c4f849e66393fd134583ce067953a256e2245381e512a749a2f030fa2247fa7d4ecb6384fbcc2364d20ce610639c6d16ab5fc7c4f8ab44d162bd8e13eaf0e7126a73c89da2ca790a6ab76584fb1c26cb60be6dd0636c3037cad86a7928b714622d6e3cc5bc4d56890fa24de65388957b1c14e936388b0d6a75b956cb13e27d96485365f865c4c4d8835f90ee78d89fa6d2622644d973f3cce753b0e1a26ca316ecb17e6384d558cb5ba24c30b76580be8197caccb0879fc4d86a750c548a9155188bd248dc55b67d88dc1c83c54fb618ab0a3014e73a5934f237a2e060c68b7d87c9cc931038e8f214f037cc8596b71f6bf44828c8b112a78195614e697d996b701d4b6329347388dc3d46cb4d89b1954e24aab1bc4967665c54fac320e0eb0f4d81ce1e739340ea8b1f66a5ba5a889cea31361d60e73b0e3621e8b0be731414965e17d3e49536225573300fe9bb29347527e36c37dafe1acf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x1000801100080000000000000000000, 0x4446c544044444000000000000000000) :=
  checkBlock 9 10 16 0x3cd04de5510922df20db32df33d41e4a75035a64934252e1b6930936dc25172655e20c2dcdeb336cfe8925a8b986212f330c3aa2c3e67e970e195838a2c3ac24b6af0a1458751cd8607c9d5e70912ec322e7ac74986d9872d0b73bdb616f133bd8665154246ef4fdb63fc919b6ef61cd42cdde05794db70932e26f93fc5409dc34f9424de95bcd254983e64a7994c44a65661fc890f33c91e9309194df2049cfca647be4eb25093cf52b2992b7991f090833f8e6996d81fddf15224499313a898a4d12450893be830d61bdc0ca8b30db68b859c5c1fcaa32912db5b891c55de07361932db05bace26659e6475b7451120739ad6f396d9deeb22830cf393a2c799863ccc349a5c9199623e9979abc6592361891abdb67f05b9332339e4aeb9a879927619b6265d67722e61a240c32a9a4b735857a65124f11645c8b3f98649ba61b0115e1ce97658fe15f036d82bc7349bae2e207230732d81ad2e39cf5e64f48975a4c8323e4983e4925b3a8a124cfe3cc0ea5b79a4d5edb8488dbaccb0eb808eb19679a0e713aa4c40d9675880c7c8fa365b24eeb79b6d1612e8911335034a5d1232cfe5d1162ae5b818fe7ba4d86cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x1000801100000000000000000000000, 0x4446c5440444c4000000000000000000) :=
  checkBlock 10 11 18 0x24c08986c7e0e779bc49a2c40526848879a4651e481c2576e73cc1970f3fcfe4fcc743d26073a1a6f87a4c32e6a7f809030fecb24deec30731fcee1870d3ac3adde868fe8b23e738399de6a1127709a8586b6e021f28525c89a3e32ce730e1e21e7775c043dd01248db2ddd63dc86996f330c61c3d2e890405ce6592437a5d0fa291675aed669924606f59aedce79848cf337884bcdf2819dc3e5e681a2d9e093bcd0395b3d151c2bb0cf3a92580a2a16c4e61b171f30923e495ee7514584c565621af74551f2224061e33dd71709b094483acea531cc851fc16c2dbde568a9c47b83dc92751fca68f31b6c4064a22b1720e6f70a12798690538ba127b115209bc3dd15959c43ae2e4550137a25b6b308b9098a8de7b87bc251f2b6db1c6d808acf959ec73115879a50a1e71f36c0f34579a1e8187575b3ce259a2d2643411535434923fb6ccb09287acc44d6e798e7598eb03ce8a879963f3511f9aa622ce1e75a241542ac348ba69fdb70103e4eacb799013e439a24a1a1a7c9fdb6f7075b9d66459f21253a924eb0730399248b1f4f4ea0e7173ad0f80cd41fcce2464939a3c0ce8f279663788091447e2e80cd50d398fe896daed32af166093819dc1edb6af0236eb6da06af32a2d9e186ef0aa49b6c2bd667790945d256dbad7636c31880b6d666f424990ef6796e08737c045da2d096d994fe32c2db6cc324a16d866591ef70f71eec722cce6da4c77837a1e8b40d865981d7093d925424ee45abdb6bb075d764a101879d71745847b0ccb2ec4ad868b77884a4a7712575a2db6cf2288b09343cee10a8b425b6cf0849867722e060328d2539287f4c986256daecc706196d9e5d81cdcebb30dde084abcb62a82aa643796cfebb12698891abc7f8ba12cf6d98e7522e176ef6781dcce750879966545b3c23ddebb61c545d845b2c67976c37787f2ed6603cd16658fa4a287458babc2663e8baec1d4fe4967a30cca1540532aaee4acf3bc3db7019a9130599fd0f31c8b8fa4c0df3d24a9ec24996dbdc24a633a841cff252642aace7a4242bc7f848de7b932751133f9d61546524a47e8641848694c9173d6daec659b6819d603f98e56bb24aeb8b849bcc5b926eb03fcacc649a06bb0499fc859e840e4a8f91cf73ab6e1236d033cc3faec9320e79a0675a1ecb45b3df2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x11000801000100000000000000000000, 0x4446c544144444000000000000000000) :=
  checkBlock 8 10 15 0xe71b6bb11d2e8379d6af28c5d36cd223ea3328eb42b3c93049bcd9e272bb4dc9a1669f03fa8cd2cf2f82dccf819b65f8f9062dc22d665ba4d1f2ee27090a3799396d9660833391f3796ee710689b6d7699041d1ea373836947033ad6e03d9b606b731c9e93d848d283a8e3e2cc9c80fe699e8eaa3a1847a8c9f49b6dee126450ef95a0e7f049c7d96a33ac9e91d309033ba0eb712321313a3857cadee27aa1c0c9ecb63e1d7619db6d7609ec0db6b70cb3de3a83aec20e77cad763ddb67f10977839cd29381849c75076596e1371f212f713d8fc0db6a309b518b70df274ace781851bbe121de758bbad9f25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x1000801000100000040000000000000, 0x5446c544144444000000000000000000) :=
  checkBlock 9 10 18 0x1ef030934588977b9c0692261e7f88f63ca52612533bfc224ceef136c77bb0c08a8973844926630e9459327f26a224658b893619368f808849fc3be121a5326198c4c6128f7bb6c1177494c3bd868941cbe10947b6cef4d830d124dbbc17c8f8b916db1258191e20c753084dbbd864596cd2cf0155d234c05096d8445b7090db39946991de32d3227d86f73a41a5d20db7b9a53213ef761c051213d7b88b73c25174942f884c7cfe113097b9d6db06dc3c4fbddfe748e945837c1d8ec349acc0db518e64da6662425d224ae904dcf60689c241ff0930d660ab25224448495fe4fc8dd2c381ca52622426d4648c831fca36d9e6e967adc3f839bbc51ace4a04581c959e5b84da6b2515d92bbd01619012521bd66459df251019cc5c2e8948b703928405de45ce62ecf1018b837cc40ef574acff378a69a9019dc948b9cb6c0539acf49b1b6839ba267782366f9eb6cef8086113d478dedb3bc1bdb63bc048b9c81be7a3b9363b226ef22e52c3348809016da2267ce41ff0120db622729445dec3448a31127f166459bc479361464d8e73177adc04dcc5ff37818124d2a309b809fe8f2dddec30329848e1127f1ccaa236918de1bca68f1fcb334b6d32bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x1000801000100000000000000000000, 0x5446c544144444000040000000000000) :=
  checkBlock 9 10 18 0x67b2c75849a8d164fc0c2eca324dce4f8f761acc9c91f1553247c2cd7649c4e12db03ac873b9541dec35d91d6792649948db116599b6bb4c87799ceb24c6d8ef2ccdb5da66132508b186ef9492944c04246c31513783baed9e6184ad26558ec965244819e499de4a55075c064a1872b1562b4d05bbacc38b84ae2e61c5475c056630d8f1d7487594631ca36188b6787f21c146938198f1d24ca46d911146c32dcdb5da641763bd9f2b39e524ac3083ab6e56bb4cc240c391bbe524a5120c6659fc618eb59c753301077a8dce2cd6e055475b65babc6daccf380816f15519d71730d12202eb31c3f9036d88f63a8d2624adb1396d93f1d4259ee9ae91424cbb738bb33e524287ba8c41aec126b31c8d329618c7036d96af2cdee256db5d9a532186c727c185b6818935997e1233c126a38a93d5d8a30e651a4ccf2ec83c3c63c5652c345c19e5236c3be46c37b845e6e77b6c23db677b0d7699091a25297b828e072967a2a1b7234568609944bdc93ca433c9f95c55e6246cfa683ce4e1672b87a076d9ec266207f5d94628c2aaed860ef2a9dd9e2eca30aa1dd76c3057c0cee4593ecf2485b9553217659b9cd3290c728d0f619ce136930ea9eb6dee40cb311195b6d7607151c0c9f67c264a1766585db9d6612367b2cf305dc3dde59b0c9329045516cb7391f0cb17495b6126a308f1ddb645aed8669057d15b64a45d9dc34b6c9f2cd868917628c59bdc45aed860af659169f798449844495422e1e09e75224bb518fe696da660236c8fc0c0f384a7d9eaf109798f323e67901425e6af6d8b736d667f126c712611b298cadb67849a2cb308b4981962f5d4b602db116c33486d8ef8aa7b5984a8dd335 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x1100801010000000000000000000000, 0x4446c544144544000000000000000000) :=
  checkBlock 9 8 15 0x11ec792857a3cb3268ff44844b0c46d6644a052e0ef619dcb32241de599be4a34c06b33cf5de4999703619b44986581857c5ceb7799644a05365522612689759a6075a4e8f17126c30eb8b99632cde81598418ee9313d30a058e11f3bc4c9b1363ad6e112eb2ccd349c5c48d960dab322e9b759bc79b0e1b1d0b3268b34481866595b1c1ceff398feb351839e4a49cf4146e769861c9e0675bbc4988bd1e06699d6c71ce2067399546225260979f92777c0e7a8aace6a10f59cf49ea240be4388773984ca1ff030d6e759859914c312773a3eef44a8c2de064982de7f038f99e9b36839d2eb31de59a6c51857a4c35a8d1e39c39a8c87a4d664d0e759892b9d1f0e747abd4622e7796cb34d9940caaf519362bc9b13675ade061ff030d6e75988ba6c5ba8dde0f6a33ac9b39c0972ad052624d070306f81acc16f1f33e8219f274566a28c9b3ae7aef24a250309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x1100801000000000000000000000000, 0x4446c544154544000000000000000000) :=
  checkBlock 10 10 17 0x94c0c2db4c8b11d868da7f0c39a81ce46eb36cc380a2a8f0419dcfe45da6405d689123759e66189f44848ddeeb1d63ac75bcd16776788693eeb21e1c430ca4798fc0cc349a6c136b79284bb1d8645863a4c32d8613596c2441893bcd9677b0d3e7f8a81a4d69f1b60d26b1c53e77042b6cd69b16e8b13e43d263fc5c4592e12377b2cb73cc869b71b10d93a5cfec380acc1e70d4186dc0566081b2c9b79a7c4fb6c8f84dadd3f171363ccdb1b67f2de2b094480b67120e3f4122c819162069591540c3d66e70eb8b91f81880bacf340d3e45adc24f1d424924261e081878f2714d8c70bf0922e2a1370f10f449371722e02db4982029b8d9bc7f09b20e6a0fe8345a7c435122045b9538b9e6202f38da570d4d820516f322e930818ba0d3eeb08b799d60eb1fcbaf34fb2c23e8b7987301bdd7174248a9327d1242431c3d17040a4e1e8bbad36db67abc1074f90309b0763b0d1e44c1b66a9f44812d8ed2e268182de3b4b6d8d306996a7aef020645579ec9b4093eb702de82812693edb84a263e2040ef9a9a512d31a6b724c2bd664192b499364753144b6c2ccfe8b0db24d1e15eb34484782fb6cb73fabc4188bcc512e724e6a2cc226ef26317738e70616dabc9b5ba241b68926a4d0309032c8adb07363a4d1e1972b1ce1de633f926db08f3484549834bbd969f44b0e2a19432dde5b91f0ea6d24db68694c9b1261fc24d129f699664356e39c6924c1a5123f9266d087a24d30d11e4c4ca23d124d985b7170ca09a9d4a6351c465418b7599368b03fb6c8b27c9398832d16ef36c931fe9f34809334a24cb9aa7c262cb1a646ef0e22464762f4b46d124db6cda123359b66924e1ac3808225ce4d89aabdd71708d96c758caaf4d8799368116f1d86a2c75873c6ccb3ae6a0898f9a43ad06af08b75b2d020eb47cac2f92b6182fc5dd665a25269f02d85b4dc8c91bae5a26c13739299a43883f9a5027fa2c9886924e9f919fec3659ceef1064788f4d81a6568f20c9b194c214c1a4ca8f26c23a8926cc31f25623b1f44a4c43481268714dabe2e11b29d3c2684d21a6534a0c439254055e49d0f65a6d1622e9596c4f502205124dc7c45d1e9308fa6d2b38a4aaf84b6d9ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x4001000801000000100000000000000000, 0x4456c544144544000000000000000000) :=
  checkBlock 9 9 16 0x2049f4dadc3ce3e75926b31664e5b65b875a04776782fd1409f38a4db6f70936db3cf236cb738449a0d76af1a61664d4d85b9363a498ef2cdc2b1069c1d662ccd35b9b610f51823c8a9328d5f390b34d946b727e02404b344c8f926a30935787798d46e10e626f1124d464d8deb75d824d6e9b0693865a8fa8c46dd624c41e46835d8eb4f8ee1373946c8dc05b6af67859cb440abc24e262ee0f1f0932bdd644e033903ad27479dc741271fa2b85631713e27c9709381bdd66679761fc1b68b1140c7716617683404da935881a673030f72f888b4d03779b449834a06637b9013bd76db06dcec9334881a23357b89aa3d9e9f51b0c43c3bcdab32dca322f1d8f84b8ce4d08ae1195620deb30b7a28a370c445b98620e3a1466770c0c2265538447e261ed66ef6dabd760619d6495b9dc5b808f2f9ec899cc8a4fb6cb32aabc32832b6d5e0e64f599a60299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x101000801000000100000000000000000, 0x404456c544144544000000000000000000) :=
  checkBlock 8 8 14 0x2361771336cdb1d0b351837cd55e02eca73b51926db27c5989da8da65d8a36db9cd2126d358ce41d6b38e87727cb30452cdb60d639acc636593e550a35982ed4621dd75d1665dc7c2ed47176d9a66a069bbdce0e66939db6a32c43ad173b8920eb2aa1c496583aca31a95cdb34accda9901a6532351824d473b8b83dd36b127c13e6991917739150479b66287c8d96a3778264eeb7073c5e6a8d9354f81fe2ee710f918f78db2c9336a8db61270f0f77f9cc46dfe8a9fc43e52739ee3dd0f6da5d66c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x1000801000000100000000000000000, 0x414456c544144544000000000000000000) :=
  checkBlock 10 11 17 0x13e6dabc6dacc4ba2b1d3845981d527037399e12e4fc4c836d8176e788ac4db1137399e6da8caf088a8e5a9f77851a7cdb05bc4576739660a357cadb6147274a6060b195a531175bbe6a2cc19eef5896e9b1ee4991f5ba7c39da624c67cad1b36d3e09379cac384be5bc0c41b6c11edb7bbbcc2a33683cd6228d9f031e66dacc19edb40d5e5f12615f0315edb2f82cdc25896f030a32db6d071f14623f3f59858a4c0579ec929394b9c13eeb2ed2651ade0609f24d5e616dc4c5b90f166db10f739b62bd6e69a8e861a6b10e733cdb248af5ba8cce25eb736ccf75bbd0309146598e70445472f84bbd035893e10924abcb30ea348cea36d86327cb30b351877a8cb31671f1debb6d9a44f9b62dc57b6ddf099a91f1625dc4c79b2c899969f08fb2d465db6c39c73c24bb0db5db85461b651c256e2ec2f90ea326d62ef11b40cdb8f84f5d87bc246d9a41ccd2e12ddde0aa871dc37815d4639c7c6f43d0c9f4b596b336a64778ef518934f83dcfe9727c935983fac4878feb327c32d669497669162077589772b36c6db9c51c0ddf099a843b3c67ac4bb02ee1e935189358c4c09367cac95c4c70b2d469f226db083589ee126b165acc21d625981c3033396ccb4d8b74f9230a6cb1115d99e690eae10b7444ce40dee9699f0951bbcdac30995786188ab0d9640dcea32ddde176991ee0c66932d328b849dee67c0d1584a8c47d32454f784a2e3b840dee67c24e21472743c48dee5da651777996af6d828d872915f0905f2dd3d8488a82d9c47594a8d869319eeb45d3e0e78a9ee3dd86a0db430dee8a9941ce5ba8e1261851c7cbb4ca0c5d88bb9d03a1bbc12ef34c8f745586cb59875a7c45d361b66b26d331f09f84834d969945cf38f827de709126c332deeb309ecd52b4f9073fc9ec0d8640c949cf09103799ce659b6998f84fb6c425b6993848e8ef40cf294b0deea316e26e531954647c28dce34966ef10e21d66cb4c89b08787889c0ce7779b6a361aecda0bb6dabc40d6e7599e9b0eb94a7c4d8de176af14703678518939caed158ec5c3dc25d26db0f34fb9d660db49d5c27d2703079c54f66db9c45dce49c3d4627a9307b8a9d640d76e708bbad3e3ae06cf14324cb6518f367a3e24ef7a688abcc499578a977131764554639bbcc227cdedb579030d675a7c499ce8184548b1307338b6ceb57a8c454cf57a3e2cd1740d269b5bc250331 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x1000801000000000000000000000000, 0x4456c544144544100000000000000000) :=
  checkBlock 10 10 18 0x4ae0683cd4d325623b2b27f0759946e721231e0e10f4d96c8b136c759b0c8380a679819b4772049f3e536b71091e4f94d836df240a6d5e0b74d92e57a0e5b1096d96f0f31d6651c7c43c84a4c43d0a3e4c29b6d818e9369b85031de1c2c7048e8eaf95c251e1f2af4db6d4661827db67094c26d870312b26db670840d369f25cc761a4d66f71b607c9853eeb09aca53e09340c25b67ca6d5e08191bacdb02be6aeb849f26d995071d630d3526a14b948ea7ccd6570981a0e1026573a3c6d820612db579f29b51b3c495663f8798cb1a546cf2cc47dc2246b74d946bb1663843ba3f174d946b17c865a8d31036adcdb8182ccf637b6d5e6586d07347966af70aecb0ac532026db74145ea270be4041a4de66fa08930930d2af2ce727cc95b661bdc3c9f209b458c334ce4136cb47cc2f95184991d0db65a2d173cce411f79d453622f517591f4ad96f957b3ce30d00ea71a7bcc246eb57c9441d6ec30eb0da717396207192b9d1612e9361acc6596622d9e0daa36196e43c28d9e8784d9556325087c9646c324bbe520cb06d67bbd0d0e232b6c7389333d3e4d81773532a3c9b6dc5ca63bc36cea49cd50d083a7ce21d4cf1fd0d32a0c67a6d163bc36e1f354343885db6c3aa7cca8f123779b69b61a8c33e2e13932b2db6126f321e26e2e176659cb6e6a196cf24c26e6e236cf388cadb86abc3889b12643536716d8579c62e0d67145843cd67161accd20db3babc3b887c94c34bacc3b83babca30b3879469b6d8499e69b28d6e58c3432d5e22e935989f1361366b61916a324cda49c69c5c0f342add361b71757cc61a713c8b30a32dc6da3ccb2990f28d6636c6daccc30833fadcb13b82bdb616e6b59955370d21a3682156e2dd770d2c4aa04f9ad4636d7735349953301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x11000820100000000000000000000000, 0x4446c545044444000000000000000000) :=
  checkBlock 8 9 14 0x156af12e24cfe2c55ebb206cf0cfa39266dbdc09359b852e22aaf4f842a849f0f733c50aecaa42cb41d6af1eec718e855093e750599fd7642897c1cf7638599fc24e0e7bb1d42b1929bc1154f9fcf7069cbc3dd667f49ac58e1132d0fe49c5440d3ecf11ef724a554b847db64fa240e2ab6dbdc4ad2e4f92506daac92759ab3c1432531caab1579f423e930851c47237976cf4b92521e75a154244c6db3c8f9de03ecf58ee189c553e8b16627cb35780de755792e69bcc1033fd0487a3eef57b6dee3bc4b95f2321c3ad0f59b9d7610f739cc969257bb1c4bd7612363acd0a77841d2331aecfed3075a14f623ce63f8de092d1d0a3f9ee493b82147f9198c47e0e7b63abd6299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x11000800180000000000000000000000, 0x4446c565044444000000000000000000) :=
  checkBlock 7 8 13 0x8549884a859e2067f1bd4f3d07359ac410391c9566206899ceb3428991d6113758fe852454eb358a2ad3011322925567727d12458939fc711b6558aa898a837b4d6208a9c47779a2cab1e649bac3cd2255b6d9eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x11000800100000000000000000000000, 0x4446c5650c4444000000000000000000) :=
  checkBlock 10 10 18 0xdb5798e69bdc166263798ebb29c31d4e67a143ad5e1236dabcab7b99e2bc67bac7f156284fe48dd6db5d8bb29c2154e7b95edb27d8e75091cf58e15f135582be267b9142be262067ba5ccf2d8cf3f9547ba26c75dac447cf71eeaf918af39c7395e01adce6f48cc7130c742bbe7ab1055cc50af7699d634d130af7b873ac4af24895c7caf489d66310f70a2c438b1284cac75d8ab081abdb6699fc246563d95631db6a708355869154fe2858e48aec206c76d9d6698d32ac918e1638fedb7b87f246ab1bce731c1d645298cadb5d9d4898f769a061ce655d825da66f1dcfe59813f91c4e7a7bda5220f6147899ef3b6992c284cabb63ac64a9904cbdc939180c6b18f858a65ef235783eabd0f45c5798f230af87a244f95626646f70934291221e85244f6cf24e1bd320fe7b63ac5660a14d4f62bd272b049a3d625599f17049c359e8b021d665d2ae5609e9363e57ac646995d807d3f98d32af2cc18d5e599ec2ac37a4c3f926af07f4b92663956859292d39d333d044d625594e4a458ab166e74caec1668558823d272f55bdda7070934588b5389908b538ab58849a9d9e8504cc7d561eeab27d2667824da63dcac1dd26ab081bde8a9949562491563dc3eaad1207145aac37a1245a7d2622d9e0f755c24b35896c24c47a9e7a29c9f4ee2a21315256e749d0367bad2e25e8b0a791b6c2162b35053cacc6d307b2acfa022b6cab89c9d320fb2749884a4c990a2a668e8f9dd6209f3ab6c8b23b2724dee0819dc84a4e567b23a93a2c0c70993a068f93f4fb6d9e4913e3886d9f63e0e28b03ed5e83271416dc54d34980fa6349c9c4f845aac36cea63939c48f7b83ea4c91a4a7758822d2e4fcad2f095c264a1173d2263e8acd405d3e9094fcad263d81be4a84a4c9f598508e438a4d16031d5e132b4951f1169f285b7276796c25691b6d0a24d6236cb121495a5f138a81d64b2f0a0d161a0df4f8acad9eeb57822d57251561561f55f27499a6f70af4c8af34c9742a9c14f1f4284d6560af9acfe0693c251f92b3c459b610a4ccf54e2642667a86b6cab156d37b89f027e56939284736c9f8fabd9e75045abd9e3acf71b6af5389305793f579a85399eaf3de92714f6124f41dce2af8f82ac9fa095f270af9ea9e27151a62155e25d66057a14c659c24214c659c95264cac52210a1329122c2bdb68553cf44f814f3d3ac8db6599a6f724e1a74910aa12be4a14e939ee8f05b3d90669abe4603d9567b25424048cfcfa7b9290ad349ac58ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x4001000800108000000000000000000000, 0x5446c545044444000000000000000000) :=
  checkBlock 10 9 19 0x156770db2fbdc26adb2dd56126f31b6cb4fb3c33d2e2ecf748ac46d83f99f231a61fccf91bacf70eb244ea58bccee59c041ed626d9760cb79b3ce14b96643c989d667cac47de689162c70879edb647de6839c2b34981c5261e69344c7c1fd96113135bc053e1b6f72eccf032d3e752ecef01075488cb63ac64a6f11e6d8559dcc75888396e932ac838ab589766d96691162c78f8db11b6d95658976772cc17d6e8980859c1c3bc3c9f0935bbad9e1a6b71a619f3547d6eab1072ddd69f162c76c847aace10ab3bac4177075982dceeeb43d562ad3ecf1b60db87aad1e19e599ddd22acdb5bc040eb5ba442ddd62dd9e58976ab3bb64a63640f6b13bb4cbb05f80b6c225b68388919f0759a4c405665ba7cdf17020dd61a679934f6b10f6db2cd226788099ef31b6e94f87b0db799d3010f344bdc3bac448e0ecf55880a4c893dc0f71f449260f2775d9eeab176237017589ebcccb598a6bcd1144b6c1ed8e08a778892674ac447db63ac95b6de60f297658659d21e6b349875cfd3e499ab3e82122bb3dc32db61b6cb4fb3c2acdb3b93f0110748ac64a1b71f2c4d923e46d9e58831db2b12ada7070ab5d889809b28f2020c77587b8fa029158863b4db22aceb67ba62e7d1e610b3d4b8b7839663ccdb32dee07d559b67b5d8b705bcfcaae90ab3ba147488dc0d9610b351bde636ceb1419ebccb7038accbb43e570749887c6cdb3acb75593436d960e71b559e65b8839c52675678eb0cf3ebccdb22627d968d90f3cd1b74cf4b70cb79875adcf348867adc89a14f3559de021179abac45dd2ab32c83b8433d5675926b76ca2c445b61250f5995643c910915589a9dde62451f6d9ec91891214573bbac1ddd60632fc8ceb6d9fcb311348db6759563cd6689808cb1deab0929e65f98b6cb37b845aac44b840299d656779f4f62373d598505c2491fcb307b93cb3249d71144b6d761d6ab2eccb19612487aac093473da46cb42922770f348d9675b1d629909ab3d16236cf59831c8c7491b79b3cf72cdb604d3da2cc70991ecbe67b6c1a50a0be793dacc07942b3d1605f488e4215d6696d90f0e7379a491069429d2795994e7a0eb79b3c69875a4cd35883dac5e6c70eb7991b042cd4bef39eacc4f5d63cc166914c8d242cf4be9283dc4c8998c3ae22930919abcceadb9584451e0f2f3445d623c9e59b6d12a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x4001000800102000000000000000000000, 0x5446c54504c444000000000000000000) :=
  checkBlock 9 8 19 0xef05ba2cea44459a4cf2a729cf4498b71169307496e5a429cea729c05070659f5260f644cf54e1967996dee30c3adde8da1ee907761b2c8967829d1e593cc67865b3cf70cb77c04b20b3659d27d29e3e58c3c3a59e588b3222ef2254eeb3c891c04b121e43d627ba643dd9ec31d60eb43ca72344d4eef24a7588da9c35ac5013de1eb310738875cf4087cbe7a53404d24ace24f0d279538c324d9e8b428e70858087d405260e23c94d4e1e562b30e9809265894eef48a5c61911538cb3ce0208f44966797b823d12838cb599f459a9c3dd865994e850793d871498b353a2cb608b3a891c44e73c912a724a4588f499de214e72254f0175875a9cf70712fa4c8f842c7d627ba02b30a7428b114e459873d74bbd22d30cf3b83ac9e772440a7ab96e264891375bbe224bc708798b9a6384b11d69324ad33e911619dc1d72567a2244b6d1e1d711112db22d32bb05f47c08a593d81c66aeb43d9e8511ebb3b86788f5d9ee177133dd2e776194e23e75cd427f133ad2e23e1dda71317cf71122222f3575a1ee92261176993ccf75add16d9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x4001000800100000000000000000000000, 0x5446c54504e444000000000000000000) :=
  checkBlock 10 11 17 0x69b2c2ec65c064ae70cb3fa1e79832cfe853cdeec30122f32a90b010f38083ade7012aa252e63865b9c4ad8e44b8576166775ba64759122dc1152265b4c7f033a251e3daecee2dc24a7965aed6608f8b96645091749663d9f4478f6c363820cf647b1c079359bd8eb342891c0447aeccf0fe1267f428f2b3091a3d76498e96996631c1ad8e203233bb4c1ced374a0e8dacd0a6f1073ce8a3a47b4888f3a5b2244d93dccf11b7b8f6678b6494283ba15013dd6620ed910a214932ee0e81cb418d0ad363b0d2e2cc4890a3f9ee0ee359441ee4b3b92d46cd68559a5c8888fc44ce7b835a447359aec41d0a61935339962cdee12d3bd1c59bde722141d747429772d47c30cbb9e99c59bde22c74cac43ccb737859a64ee0cb8fa4c174e93e986cf26446ceb186f32e8619fc911dd3233cf330c0f26b24dd68d9dd97010499f43dcb6c33ade61d6491eec34ca252e20ee1049bce0ef76394f1261171b7491e08b49c5d6eeb0b781870cae0ecb074c8ccf3f9224b8cf45822cde7511e9333e0e126917bb0db29f08539e0259845bac73accc34b848ddf012cda61c25ba2db234cbb033b6d8e699165f08b5d9ec30d8e3d9169716e25d86799b6cf0619a65f8d9160de97215323d8459e56eb30d947869b9cd90d322e062268b6cade7248c1e48b5d9b27b0db5d9b24ba3c1b72375ade222cc39d2e59aed322068b0b775881adce759b4c2cc8b2a8f29703ccbf1b599de459b62cc2ce4e91adc246ef0b35b9fc9adb75a45d234ceb0d9818eb79a2c2cb6c0d2c339cf34b9a645acd0a539e879b3c33e3679accdb1117098679b1c69873ce5e60c77999c7b13e0f6c7709e49188859a5cd305f618c76dc4422e6a31da6f34282450f4baccdb1113ccdb259763db1d333d030cbec72ee461e410388b84f33cb1c8b3d836d0a0f363d7cd388cf5d6679d425d3221e4d236d32450a1ef25206f30eb968919ecb33cc8f3c81350aeb9ea3f1163ac44590312389b1ce727e22d99583facc59a5c1df116d966bb36512a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x1000808100000000000100000000000, 0x405446c545044444000000000000000000) :=
  checkBlock 9 9 17 0x7b9ea9c1e445bdcea1094994e8b32c918a824d166592e93cac659260f2cb3e91145c1db29f1ee27af711e65c553e5d80f66f5d8f731c8c12b88bfc8f3d9d69307b9191595bcc8a8819fc3fa14793d81ed173d79c9d4edb019cb7230fe126753c874c8cdb08279429ec1a68525874954793d976970f61edd2889e6b353821526b32ec3bcd395885445e611179cf5d2a727e2a29c0fe4b91966991fe69bcc08b4f9d6765dc1dee0e24bcac0e27949c1c8f0bb24d2783a84d3089b4e560d63dcade674a9db2c31073bd961968b4c823d270711699022e267f8a824cf3076cb2d3e30c36cc37b88bc1db25f2ec0329fe2a5db2c9945acd420f2429d425e5e429b699059a07233d91340cb35d8f74f448e3e7b455b61865f11747c543fdb62ed86819ecb395c454ee112625ed353814e9175a4dd234c1e4bb2aa4c749f45d83fcef3bc4403f9fa5cbb3b96707034d2f119f99526c3077b0c4fe56eb0977598659ba4f32a8753ca9cf6186bb10607b889fd8679a9c2a892944f23d8fe93079a9cf615441db27961a5d1e2ec2ccf23f81e5feb39280f73faccab253a4fa936583d9950720e0f6838d492177072a9fc69a5a0653d9865dc45032a8ee970598f63f88a063ba4532b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x1000800300000000000100000000000, 0x405446c54d044444000000000000000000) :=
  checkBlock 8 9 17 0x45aacb3166b121f15364538910533f9fea76d887a9d6624c35aac12d2d9d6553aa1ea72cddf3d0ff55887a9cab708970faab0b145492a115608b3c9fc8ac3dc275a9dde2440ea793f91575a9db61b70f244b159cac1de187034b95562245420531f4c37795556771862455645c24e1e8b0a129ac4e759c1c16d9e6189712f11035c8d9e3d927255880b6793da9ceb25c3c93d759134bac41ec0672f89a5cb6ab7783a94c4962687a2e1173b9072567aac88816cf27f3d9010ef9ec45d6a76da3c09e7b5091f1ce91156eb21e384fe4892b043cd6b12a9233d4b8ab75c45de07f509ec80badb611137ac48f9d687b9c1fe651ad0e1edb620c871ec1ff07699b70173a448b59a6458867a2c0fa93a0ac5de1bc06f89a0e879564a7f03fe5a6f2a8cf1fd16a110173a5c0aae74ba6566cb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x1000800100000000000100000000000, 0x405446c54d244444000000000000000000) :=
  checkBlock 10 9 18 0x36c37adcf3134e912604594dd23890aa76d81df135394d57150ee2dd2673853b9cab10a931ce498933badc4593273a5b35598a703ca9e46b77784ca7c2856e599fc930b72d8e92de2628636a76dc0424d561ed6e1069924c0b6a73fadd66b1045c0c32a9c38a7de61c449aacb129dd212679116651dd6ecf0f3678479263f8997b8f367b0d623cc8ab3c489d70122a8089ac55967f1d2079799c43ae6acb8a845b2ce980a4d3e33c08b3dcf458ba54e67a4c8892748d9eeb042c8d2275845a4c22e2648dd6a70f61dd32b18882da9c991238ac4c0f2a724e4689badd2ab0459e59e73816d9e7d55b2dde2642464a77aace10748e779996539291614c79a149e8ee914cc041138dc54454a6cb3a501619fc55845cae0e206794fc8b798459359620e85156f330c30c9acb7b8ab0ef3cb2c850ff215568b1d209155cfd273ade70907bc1ce9428879e48b3dd96c38a822d56e9116244850f28b9fbccc307388b619566acb80a4c456560f22ace72a94dd20fa911bceb4c81e46b3ce7a80b9c09e398d9ee3ad0f4588a94ce23c83fd0f929de5335aac24cd23c90f8a881c6deec342a9c8d83f8ef1b48812691929dceb061bfd038d926759fcaa08fc6e1e759bc3288f8d71b489dd32b159a5c26b1b61824dd2cf44d4e0c61de26619ec09cd0dd2ff2de36cf3ad561d6b70e99187b4b99e1272b50b0c7d067c6ccb618ff11d25e56f30e947cf667adce153a2e06091a4cb703126eb206759033ad6e3ac24d9e7d0cf81b0d967f032cf2f3196c3498fe971221e6349c288cac708759872b49c1ce246c3fe3624dd72b1ff0365846d87075ba2d3ed90b7539071d2933ac75a9c226773d9d6d95585ba9c24c7b91824cf6c3122994bac6060933c922c30429d44cb2e0208b4bba48f32d26244247152984792f2345dd2eb53aac48e7a122c31f5564b91f06b2ad2e3da44eb1fd321d6a724c4985f559d653a442450e97748ab65ac5de01329192aadee0eb244aa42a643c90a21522ab809ac9c848c9532245d21237794c35a64226eb4590e35a15561941d685358759acfe379223ccf44fe5a8fc056e70a9c1d6535b9961542d86581adcfe4c87f20e75a652e08bbbdd2531ce558f610e3dc45de46cab1edfe990830ca7f538eeb748ac566d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x400000001001800100000000000000000000000, 0x405446c545044444000000100000000000) :=
  checkBlock 7 10 15 0x47c19d2e1771b50850cf5d2c301865d93e56809ed566788d8935794ecf067c6dfeab748c334c49bad6e29c32d1b9591b5396ecf3ac9781a2c1d6912249779857aac74bae2e0e29153875aac88a360937599e18e2b2b38bcc29adc298679d6f331b2d163a4405127f0f367a2c32e0679a5d869f22a4ad165388acac29e06e932d6214f150a127e2af31035893e53895b4c8b4bba586c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x400000001000800100001000000000000000000, 0x405446d545044444000000100000000000) :=
  checkBlock 10 9 18 0x22c59875b6cc716c10a5335accb72a85993283214caa7074c24c31285ba9cb314e45abcaa15e6f166a730d0acf1660caaf4caec2ad1609eb6cc7231236d88b5bbad4e31c6da657608b53bac2dd160ee91bcd1b6dabd9e750419e6af45976142c33cd8e30cb710aa733c1172b6796e839c4bb598b30ab2cc92f3092b70a72a845a9cea50ba48498653853b6d8e0976194e5559a167a0934bacc2ddb667916af0db18de65ba9cbb32c5420ec39d82add60755598c8b69986e912375addde0a791abc53849c5d5ee92ec1e68b579ce3baddb61e62bd2d7494cb708bb9da65d0f322cf629dd25b9325559c0415ee92dccf84874a5d864c8770a78186b195d624c5b6984bb4cee61ba4b7778126c38a9ec0f7096994e085319bdd60f69724d86e90773d9d65da658e0f63506a850533d89729c12642cf482e9264d609729ba4852dcee5511b61824c929712ec37494e124c34c88bc6c29cfeeb5b99566b10fa2cd560f68b6d96e0973e99c134af3ea64b71bc36cce855384fbcc16f035393eeb3a424ab7214ee1ec5d59877093428f62ebcca0adce96d93eaf67884abc57b3c6db0cab07b0f6af6d956995d8d308b5b9566dabc8f8c727cbe0e96d94c55a146d88dc4516b775a9c5095e2aca74caec4593d558e94f85ba2c49a7c16e91d3de68d93edb57976cf3a844612e9038a7d5eb70e94587d59aac598b34bb0c3a53edb1b631c75b6cce3ae3636c6d93e50bcc77add1657a9c798a727dd650849a7c27e0e236459c47b799d2b3084bccb7919d2db57b3c2acb31ce0e6daee2a30cb305bbbcdb2ce7e13f2573bac4caec2aca77599c2ec1f526ab27e7650a2c4f9661332343cb375874a4c9933c929164c94eb379850e73170cf91adc4fe9e11649994679de3ef36dabc4fe3e45d2330dde2ed66d38091f18649a5ccf2ec30cee18d320fa9329cc32add25bbbc3988d9dd0a07fc0cca830c3889cc8523e774c83fd32d35bacc30c9339849c1c5386541d26e9265d6207095db1d6245 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x400000001000800100000040000000000000000, 0x405446d545044445000000100000000000) :=
  checkBlock 9 9 16 0x12567ac45389914e67bad5665bbc4590f3ac3a646c33cce753838916a710f3f90f53b0e2a29c1a516ab39e020927f0eb839d25512b3ae22156eb74c24456471b58acc2129767881a4ca709375832e1f3d819d2cf45845c0c48cf63a55624d6eeb018cf675ac532cb7783fc040e6799047149c540774c9d6021158790f459012497d261e645539ec1e68b8da5691845a9c938a83cd4e3fc8e02eb1161c61292822cca491c5d208a751253a9c55611749916eb5390f1fc494cb298c67522c2de2e79c0542cf6d875915405b6931d62573d7385f04c954deeb0de7f6da9c2e837bcdb6389161c43dc3d4e203071099ea030f1018ba127f50b3d66af0454b875a9d01458a712e0d2a724dd6ab123749961d6654c8619d24caac74a5ceeb17783acd7010eb3490173932202415ba9c1fe7f84a4a758299dd5624b230e72f9015b9054e12ba3c1c53a02eb4cac566d3045d5e932862a1ec23e91a067b2562be46eb9e8f33a62adb24620697699660cef33a5238ab0d4e1669310796857847cad078ba4dd60ce57c95156587b10792a5da66f12e20c93758555981d66f20ba5a6a720621c21cf67729da63990626e7b65883996550773180f6731f997474f4cad359a6443d261267b33a7e125499ec81a5c3dc1da6127073bc24e0ee98ab0d62c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x400000001000800100000000000040000000000, 0x405446d545044445040000100000000000) :=
  checkBlock 9 10 18 0x196771d216eeb59a9c991662dd563ac45dd6b73cd4e8b074b4c0f6cf479d2c3588cf1d60ee7b69ac4cb0eb889d2658e9264cb8f8cb67a2aab77835a4c24cc39eb3c92c0480a6440cfe24dce44b2d3e22475c04454fe58ba475879c7d122070f3ad4e0e70358a6422c43d32891fe3e24ef3045c3d263fb0e02cb59a5c2cdce2468f1d7110b38dba4996d8cb24e0f675b4e2e43c4cc8e7aef58859b6c2acdb2e9f48b2dc16db6a707b116b7499d40ab79996db27cfa5381ec739fb6cb34ca243a4b732ddeb18f83ade622d6e65924584a21d6f31b6b7a0c943f957282eb6dba465820d173d1b67d24820d6e65a2c9f262db929d423edb5b8a0bcc8fb2cfa53a24b16784fadc8bac42cd424fb3c2cd9e4adb6a70b13e8b71269f36e22758a83add21d68b5b9ceef13b5b8b733d969f1d213f1f126eb799960cb8fbcd2367acc538539edd6778e908aba6aef38f8a1d162e09922c8c4cacc9387b6e02af1b658877ac458aac933b82bd5653bbc53b6d120cf57accab838cf22210f9ec8e4ab1040e128958a2e45586ef092cf622445255384451249abccf55942db478eb097448ab758ff110a155a2c37acc15e7b057acc7b878ff1b4467a2833d27b1144a02db4c850a2c990a1142b139e4a4cacd96bb0fa3a42bc91ba51112ec33d92309791b0c9f47859cac7b4ccf54e07b92a9c40d2ec35d8cb0cb4f8e912357bcd4edb05393e8f958bb839e625ca174b0e2a1772b3ac18697a6c1ca7032bad265387f0ee972ccaf0b659a9cf6e914e21253cf50775837c8c88a4a935d849cac4bc0cef41c12d839ce5691c55868f04bcf64659892c0caf328d32bc7f8f71f83a6443d2610739a4caf3e82be0e599ecff4cb2d62c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x400000001000800100000000000000000000000, 0x405446d545044445040000140000000000) :=
  checkBlock 9 10 16 0x1869377966b103b9d55659a2c3fc59c05861968f9dc1f53238901619969f0c365818d32ab3ce3e0cb69d04c380acd1232c45845b2ce93ce2a80acc45884bce2a1d6e9116cb80a7d261d6e90849752630c3ae5a937487f236e722d969f6783fd3274b4cc3045612e90ee9969956ef1263f8c32226f0d325956774cacd629704fb0c12f090e938a2c849d6db30d3e50a4e2a0329eccb599d69930c3b8cb1ecca61a4c32d32499867f06f126c334cca41c47d2b1eccad330ceb4c91e9758b1c206f33a4b7ae845b6cab2dcea09f5b95717065cf5b64f9f436c9a3aa651213d4cb4c1ecca22e7b749960ab88b4ccb3bbbc41c3b9ec91b2ceb4c83d9948f49b1d62256db1b6ab32c495969f1b6196db558cb4fc7c12ef384a0e1670736e2e2cc9f36e3e8904f966f30b33f89373c94a620e74a2d41425251d6bb3d2c59e22e246eb5b887aac8b2c596ef0837582dc8d964991f48ccf79a7c24dce65879b2d2367932b31d6156eb929320e90499f4b6f3329133f4b63e03fa3e4b2324cb30ab2664626566cb8783f87f4cd7459ba439a1e3fade2edb80abc109449d73d6d877588b14b8598456dcf4b1508848fa61916ef1d55630c67aacd324caf126c70cf5781759eaf50ace0e33c43e56b1069aae568b986ef19e126cf5588911b848298fa7b92cf43ec055edb07558b1d1e08fa2d5f0305d50acc698a131e4ab139d9612eab0a155a2cc72cc4452e3f865a1c88a5d661d48f942659950763ac40e6653d91f44875abcb38081cd230af9fc6d11ae9ec1155e8906f57942b39eb6d32bb (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x100000000001000800100000000000000400000000, 0x40000405446c545044444000000100000000000) :=
  checkBlock 10 9 18 0x32d761e6d32ec9eb0d2eb10b16998647d7634dd215f156584b9769311f69976ab28432cb755abceeef0494483cb2d9e8a8cf0ef659e68922a9357a7c4246f4484251e65a25ee1c31b08991a36f36783cccb55a242567d8a837bcc8f44a4c1131f8987b45489479d2a704ae47092dde6cf2d87d0f237a9ca118653857cf43ab3e4a8f5db6c112af988112959a7097998683c8dee1767721288934a70b388ac42dd62538cb4b8cb5d836cbb88c5c0dba19e56f0929d5e898f815edb77cdc112db57adc91986cb0a78f814edb579a72395bcc1a65da2e2e4ad67078a8b33bc8fc0c3e8892c492f7222246b30ab65bbdee0b744c463ed30db0db88996ef1e63cce32b8a9150db79a0f237b84ade65b9c444d5658c2432dde5993f6dc463eaf0db8f8ef4782cc928b838e165aeeba1971f0c3428f7659c2b34ac59867a2d96ef06da24b18885ba4c2163ecf45844e231f4ae1247c77881c8c856dc454eaf11f89889c7dde81923478cf65a0ebb23e30e4688853b9c4bac458b2cab77891ce49196f1159b4e7b451165589314e0e2f74558646d0758a1439cc344892aad1539d26cb59816f1f55bbc539265b90367a2c7484591574a4d1b32d9eb30e916715498931268f166cb7b849526e923ee1014cce7355a06b767b6d5e08fcad66e730c1129357b6c73c1c58849526af2adb681a3c33d1658857a849739d66cb5dc3c618f34f9562c5de0ab38c1c45556f311b38a9c30cb6b15988b2ac7985bcfc79ace7a2de0e0db9ebcd077b88b0e2f32cc256f37b93e0e29f74b6e2a9312308b8dc541c4beb36da9c5992b22a36d0b3d11659884c8c22e071f6d9dde612359a06116f33a5b67705d59c1e861170323647de691b6d6ecf0ab77ac55e07d3b916a12cc1d4ee246771661de467d57b6c5795605d95b3d67075d857861a152eb1020e7126c7d568b12e3d891a4ca774bbc10aab9e8770ee853fcb758976b369a442dc214cf9eb0cbb5092e03fd9eab4568669ba40eeab29cf667adc2365db0d43071c25b83867b2b1e6a72dd9e4bc0d1612b83b0c91bcc4595ecb081c6d96e123641d1657add3ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x40000000000001000808100000000000000400000000, 0x10040000405446c545044444000000100000000000) :=
  checkBlock 8 8 13 0x8b0f6a707bc1db25391507d6ca5d269f079bde464545791f3ca9cf613e126af538a75dcadd6db10f53849c1c41d26e98a8b317649c1dee12653ba4f36cb0c126917582ed8697126eb47966176970e6eb1eeb34c8579332324c3cacd96b1048ba5265983ca4c996581ee461ee571111353962e961bbc7b849a5d86244eb0774b95e59a644cb2d62d308a9054e2c4bb25cf701e5773d4ad4e7bc451e1113abdc2ce56b120650aed32166990ef3fd6650aec27e56d9658c303cb2d3e57b660ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x40000000000001000800100000000000000400000000, 0x10040000405446c54d044444000000100000000000) :=
  checkBlock 10 10 18 0x5b8b7578c34994e21ec32ad76156c33842be2661addb27b03daad7669a022bc405a6930af55aed22176a16cc1c16f1b55976cf1b241c55b656e24a9367bac1b2b730c186913daed4217689048c265692833b0d1e30d3297588f72ec4bac4eb12b48de61d7255bb3d5e14e30d76384b76c879a1f3d3652f3f16eeb038c7c47db2ff4940e31f3ca4de615f255bb3d1703075a4e5640d9620e8b067c2526126f345bad221126c9c406b3ad264ccf5e64486c9e597034b874bac36516084cf59e1c62a1c5b32b49bcc445b21759ecb578cb19681abc977086cbac3adb257913035ba7c0b1659e556539d63ac2c5a6499d711067c0d3ecb4b822d6e87a4c23e1ce468924d6eab058c44b6d305d5590f4c916cb13224d6253956eb578973ac53843e56a7709865084bac4e1478879ec893ad331107d589320cf50b8516cb5d88fb9c3b9ce30c31ac6229908b8193d142cf404a72c5d6b70ab75849bad625399e06f5894eeb33e72e948bbc47cf783a0608a9c52658cfc4ac8b8fc0de60ab8fbdd9611f5b996791032d91f45a9c990a77395658a5da629c222e78fa64cf0de779ce2859ecb5d91f0f77081bdc32b67c1c19f073bdc2cb1ce2654e80865c0d2b67bcd5e24c1571f40512538559cd1b58a6449923265de256797389361b2c4ad4e0f6425d29332d9eaf029cf32b888af6786507388b9c7b3fd3224c49b3c993bce765aecb7878a70cb8aa0253a5c132a779abc65892a65cebb75855cf41074b9c55661c54505e674c04b722211179c54e2055a5caf9e9f4714c82fb4d6ea722a0bb2b3d8388e45d799d2cf10105d95b3e0e1a7014caec39824a0c23711329cc3fe3e774c816d06398eed35bac522b311b808751119199c8b16e2f93e379cf1b53833a9c9f07750adce96782456f174944f52247d327b13292bac1ce46f707d658f7226246778fa02b732d5613f3e9cc39bdceb405328910913d8792b8ac7cf78888fa444551f2d9ec3de561be3e92acceb7984e4f675c0495a3b1574a4c919232463ca567b0f6b379813f89c7d15889ece92d89ca465f4883aa3c671ec3a66e91c544e6461f46f8dc05d6a713d95838d063e92847d2649246eb1418fa2a91a188f9241c47949c3d1b45c50c92454e2eb245d20eaa1504ab43d9611f79a2c84a84398849ce46ab4956e43dc2cf5783ca242cc3bc8cfa910fa10f95a3f3d48a84494929e4b675a9c1e54e4994219c7b0f787833c45d70957a3c0ea0cf238fabc92489017581950e9112243ce6af59846ce6af44a6576db (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x1000800100000000000000400000000, 0x4010040000405446c545044444000000100000000000) :=
  checkBlock 9 10 16 0xc30e12ad5e50c1c61956e906c954ee1b2eb34d4e3ad5eb710733d5e7585baac30e3aa16ca14236c33ce463cce94996e33c45d6e33d869111ebb508b71124bac4eb11b8f8cb3ce461d7255bb3d5e0936c9762dd4e30d2f3f1b2eb08fa167a1ef2b49a4a0ca911b2a75bb3d170319e0d675844b3d97034b881adc156f332e8a89083cad26f7404224ba74b3d5e0c39ecac319864b830cef3d045b0e7a7d3c88b81b2ce90937583ad233d8195eb76ca7c8f8af29d7613d3daedc24f853aed8616267cf4559d6af02c4a791cf522246ab75b4dd22473d08b81a4675abcc35b875ac44f88940449ac4f2162af25caa7d0a16796e8b30d96ef061aac95a7a80a15e68881e4fa45c7cc3405961cecb10a2256e2c596ab111206855ba9da622c4987b67c1c425265390747c2127b44a7b2b67bcc3e881a859ecb57847dc31133c67b2d7641c4ad4e80b9c3cb0c83ac439cef8f9ee3dd86cb0e95383d8504f68574a4ccb67abc13d95c45ce0b195c9596bb2de1e095c45ce851ceb714e3cd1b4bac473aec0ab6996f2549e7f01758af10af70f2a724abb1413a55ecf0fa1f5565b9860f2b72154e125498ba7b2159e5dcf4498919dd0a0f2a75bac522b310724ca76c9ee08f53b4cb332c0f68f53942bb0539ee2225ca165b65c21d28885da5c49a227b3c85f69a9c838a779bdc0215a73d95a9e2227aa183849a84a774b658610e6197cbb09395c1ceb0b33ae7a06791a9de6186599272b83a14a38a7142bb3cceb9182d97723246eb49a3c21e6f928899bc215672549b2d62c7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x100000000001000800100000000000000001000000, 0x40000405446c545044444000000100400000000) :=
  checkBlock 10 10 18 0x126972ecd33d22b171624499e9e855a257669c245993d12ef749a2a0af559b65b44865a7c9eabd9e06d9670f8fc44c706755a3ccb5d9f424acf1e69f07132deeb34b883bdd8e15611f03589dcdb31d76c30a7778cb1e6c33bd3e0ab659f4c32c4f329d662244f9b659bcc8f033e12ab3b838a4d665313d2265658a2a7d0db599e6a757809381ac51e77156db29c2254e2c596b35d825cf7110cb588cb779dca7065bbd563f94eb36980b659cf586a72bc9f10732e5ab1639e4509170f361a5d3e25c95a9d1722a25c5b1c47b2ee0ec363b64778a1142b3176c7838658b33fa5caf067bbd2ebb045cae227996ea70b73f99e16ecf559762dcf3538f62a0972ee22ab14e29d5edb029e3eab6995e14e61c44738f761b2d2eb307930d9632d5e5ba7d1215e3caac44b4cbb0af55b2c24aa76992eb314e29cf606f4baecc347996c758830e0f1703ccad96479e640d6e9f02c5a715799c20fab138422cbb5093ec383b1db235081add3e16e9f29ca14587d06b5ba9c6c8b353a2da641c839ec6183eacd963d9fc619c207d58b2d66a10930d945b2cc383a7c22cf61ed1ea763822cc753c44b308b77aac7782065b929ed8e24ac75394255a3c18ee10f60933fcfea159ac64acb5d8285673d0588d5118a9666cc5c1a6c783917599bc658d973865bbd5607b92cf5150cb8f9e6896d8444c6ef126c7589f4838775b86caacf659a2c4598e0f6c722c63acde6093639448947a9d5e14e588a714ee110f5daac0bb2d9de12b1778b163c440b6b13b8935993e0c329d627b63bcc2ecc358869977097785d8f6c3081aeca73d8e161ac58e8f070acc9f929167b9862acc38a91f1eec344b2d2e5519e30d62246ab32dde24c1ae1ea71262370f53b0c46cde1fd0f35ac56632c25ccf8190387a2c3d8b155996ef12653845ca795d359edb1260a67f538a10cb8ac3c65cf59eb35788b0c30b337986973bac40eeb17780de972dcaab1599fda60b3509fc59a4c24e0e25da61ec50acd9608f2a89a0c6774b9433d3dd86b1030e1e4d95835ac434e56c322d2e1871159a9d8e85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x100000000001000800100000000000000000000000, 0x40000405446c545044444000000100401000000) :=
  checkBlock 9 10 17 0x2ec1d25b61a5c33d76a10cb67962af0b15594e0a73dc45760f6ab126e929ccb5792e1e40cb44b4cf2ab28423e58c44e955abc973bbbc4254233c4259eab29d1e1d3153dccf3cc224cf55c244997628474c559e196799dd127d01fdd23899e3d31a9d5edb0cf0559965d8f9e67d30d2e1c445d263cd09679b25332c24db618d964488aba5de6c9f55e9f1620fe196e16ca7ca12c4fa27c3197c36dd315176971627b5381ed4e589e41272b3992b4b976d961b1c00facb579fd3e5d87f18ef30db579a6e92dd4e3d15e23d760b745bbc2565b3fb6c9f539e62a176ab0af53b6c1e5967987d57a7d1229c65aec3e8f2af25c3c83c9ec8330d1e65b1d620cf50c5c2dd4e3f9e441d8611703659e62bdc208b61c5d6e9f0cb588a709f3fba47123d86708e134c709627d22c5db0e0ec76c8d422d4e5584ddb68f5d93e0ee65bbc2dcb614ef332cc61e65b2dceedb067b6de624d6e65a2c1b6f32d91533d960db3fc54895ba7d5e045ba445bcce16da9c41d167088b6591e9f2c58e32c4781fcf66353912db0895ba7c8b045a9cf647aec3a4cb22dded309f47836cce4acf72353b1cf222eaf30c13ecb34e0e0e2e12c4fa45427cf25dc1d86c740c8b6c9d461869ac4cb30d2e19eaf095aad9e83b642dd2625d4e16e87abc5b6781c54ecf6cc0d16053cf55658ba44990922d5665abcc309355861aac975894ed37781d31749c544994e7b22e494929c55621f174254253b3db6186a1018da63cb0c7b24d2e50ac41867b7487b22c30cbedb9e8384d32fb0c931ec8b95a9d8e85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x1000800100000000000000000000000, 0x10040000405446c545044444000000100400000000) :=
  checkBlock 9 10 17 0x449c4799250f32db0c9958824a9379a2233d9670cf53f03061a7d2609f389d693404a72c5e60aab129c58bdc20655448d653c3ceb4c873c7c8fa4c7f40c55986f7404e165acc75822d4f03162b322a0b189d167a7b8264ef23878a775aae223dccf1666f1ee9919e8b65bbc24c97588ab29c4bc0d16075a5d560fe995887f25cee29d171109755b2dde32c55a2c23ea73cadc2dcf223e795396c448b753962eb11f44503539fd66d3097589ee1d6f32dd9e4c8cf0b78abad01065b3ce19ec0d16033e7b2b49bcc1759ecb12667b8481add3e2ac3e94e4c887aaceeb127c7388b8a91514e4ccf5632b1320d3449ed571f08094d561d68b49962b7095bdd5602a9ed626327d325b916cb778a108fbcd1532a4c1e7019282dc4516a7045ade02405260f68b53bac5387b925324056e080adca665932ab3b889b2cb74fa2447e0292895d1491bae8627a929f4e11bc1e6a180a2a8b65855c048b4956ecf6d826b848922a1253ca4db673849b84126e195b3e0e7b037c948b49845a4c38a9e8a29dd6f3088c7db643d4e75a640e69907d3fbdd15405b670870c941fcfa70a848b67b2d66af10f588c3246186978887b33e4ab1479962070f41c27b0f2aa64cb458eb0774b887c24c35594e155161565b478534fe7598d3311044b9cfe27ae1458eecb77845a9c29c53c95d60f2ab44833caaa111184aacee8f0aa4f42bc9287c451275a65b60f2af21ea714210fa1cad9f070559e8736d85558892b9cdb759c29910f73942285c281821e6f3fa847958a0224c50b3d161cf0f4cb2d66bb1114b8b7508a719433ce150c1c3ad4e55adc23acf799965bc0d160c32ebcc8f116618889e606cb0cb83b8440ceb8badd3ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x1100808010000000000000000000000, 0x4446c545144444000000000000000000) :=
  checkBlock 10 9 19 0x32859a6495a26c332ca736c7409961b6453b2c28a8c7a7d0b3166c3358b355859bac3eaad3214e619acab51a441dc8faad0209a77a4d664b840d66619d65b1e69189375836c8ceb2d887c0c9359cf54e1d6ab04d65a3f41cde1273d22a83cd586b31250c39f8eb9acf51d20902a742850aac9706d5081b4af03284ca83acca74c80fe7b9294f2303da4ca7918e6f307f14e9391849914e6eb12e12e4b0fe7b9192b08b033cce6c3478ab0fa1133b8fa4790a932ae4611349d4567250fe15c2534796a1d6655a645086d9681ec939e9b47d1253d88f27a7b3f93542cb482a7659546183fd1f29e4aab053aadfec39182c96c29d96a11acda25a7d09330d42ef23e560daa1093368cb2051e132eb28c9fb0ddf1d18675a4408b135191e759f4ca0faab24c1df151fe7b49956c33b859093619d6912846c847e46d95194211440a8477559f60e6712625e9379824d46978187f9942cc939e849a3ca30ef51a0c1de6d4c926b332c0c247033690211e2065f3d49bcc773d91f09797bcd1355848e067b049c765f3d44c24cf625b178a8ef89824e3b2f9e995d61ec102613ea8cc304ba04f648d8624d468f18606f599d6730b37fcf49a48d1730d1f350c38189ec95e689c9c142eb499564554645586ef95c2414f0f03e9952703a68499027d29c4ae1a40cfde60ca9314ecb196050d24b72b2ae121ed4ef38a8ab03da4cfaf3838838a7799fc4c94ecb1223cd4e479067b106ab03ec4d173bd1e4249a88bcd61a779943ea2f074194e9375abc48d321bc8f9ec79a8c8730c328cb8a884cf5d61869183a4d063ac409ec1ee6a99020f1f3397ce6205071dcf6ab21c758379de9110d1dabcf69311f2f92605f2d9272332e2a184f622f1f2bc8124e0ea33e87592e4d1e675b2c40cd6659560d69709755c8d0349de63cc24d972375cf54e0cba3a6401959655969bc1971d32bbc914ca120ab0353c8c1ed3251c5c44dde75a2e83aad66d3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x1100800010000000000000000000000, 0x4446c54d144444000000000000000000) :=
  checkBlock 9 9 18 0xa335853c4dd6450a31078ba45062454f0d0af3d87b4494f0311340cfe1fd46b326e0e792984d93e90726d2210733a8c246864d8404ce7d2248f519b31b558a30b76c80f70951cd55f37758971e63eabc24f0f0879cd564189b7980cb2530c6ceb51abcfa818684194e4251d50badde24717029d0b17489431b1fe4f413d8dcd6924d204654283d8ca409244d9b54273c2566cf06753805094d4e4cd3caa7f81881a9cab06f5393275acc39c92bbd2601d4ab4f919b410f0391acd0d39d4e7f698d307fa64a78d9a6b30cf166d392bbc06787b3e1a0a140b3c8905f3083fc8cab24cc640b4dde7d5181f4a71e8b775a047984961e3ade67d40b3c2dc5bbad03031479590f5ba2a75bbd5ecb0fe4891332c48a5c67c6db212e7f2148391748e0291091358973fb65a61369125c7f03a96c934d86f3fc154b29ac6c19cb69b24c84a8c46d23378fed35399614e29d2e5507fa9d2e9128e5207b5ba9c126538ed3691285b26d8191109348a2673a06659646d1272260606d44cae2a1fea167c241054e39c48cd6a7264fe21b1112624d360f69b3b94e0ce6b1272da9c8724cdb23489091438bc540eb3544a26e72141fcfa53a4d46d377879a366d2440be851bcdaa724c094d0cb6ff1e67fa15038d9fd66c3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x1001800010000000000000000000000, 0x4456c545144444000000000000000000) :=
  checkBlock 9 9 15 0x63aac63a8c28d9e5da3c1b4a6102a367834cfe1fca32fcac51a6d96256a323c44646cb63a9c14e915b99625c70a3c9108daed36b732cee41c83a3c47a8d8ec31361ee811033d90ac753865d441965ba9c24e7ec32cce4852663a28c444b2b718e9916e4cb0c1dd869b13f09fc0cda7cb4d6e12651cad8ea7488c72ec136c39199f1b04dc8c9361c1c09921646c75383f9dd86cb70994176af488c34794e0619770791b1c3e59e8151840a9d961767b32c5da062210e7f1e41ed5e77122c32ec1139792d4683883d45760793190651c8c7b65b1d327d0339f54641c519f57629abb196e119630dc2898a33e9ec3e829d027d95b3c89875a9c48d326d658272a340a9d9e33c1bd0a5b9966d61cf6063dc272813ebcceb2724b4f7067408c2af1ee855392d055308faaf4cb2c272b72a865b845547532bb7c828d96798cb36cac3869a65c1c1b55629d860f989ce54648c3695ea730c369f22ad4e61c4de6099968ce3e9148111d53956499b457c542ae3ef9658a309957b2c932ec2ed4641926c383cf58ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x1000800010000000000000000000000, 0x4456d545144444000000000000000000) :=
  checkBlock 9 10 17 0x246c3196cf07fcfcb232d9ebb1070933f946d365be4265761cebb10e7fb2d46b305da3c24cfecb2a946146919c893126a323c2ab2df21f29302ccae5aa3049c8cee839077cb2cf241c2ccf27709ec1caacb4cb1c2ce0e0af91b3cc351828df23d1546d659070ee59b2c8dc24921a6770e7778da1b636bb0a33bd6657a0625e0fa7f91b4c552bdf2cb4ca243ddde59836accef7f9f20cef90cf9184c9b5feb33bd96092bdddf23618f909924a857cb2d5e227031f267bbc45cc32c84d89b9294c77b0cdaa3139678550ff29a56595985991f779bce77cb2c3fe260db0344df21966d5987fcfc1ef231bc9b36be477ace4a995d85d81ff2d2be46cb41cdf250a37bb0c8386d5182ecdf256582cd967f28c4b5966d9c9641b547090934786d5181270744cdf251f596f90da061aacdb13978969b42acdab33e5960af91aacb330ccb83836aac4ae2e6f02acab2b146b31deba838b30bb61a8c3baacda0cabb25a57b2cb30daab7cc8c5196628c51aeccb2acdaff92a658ea1089a6556147250af55a657673859a649695ef9658638774790351877a8cc7659070c38195ea344d24578852bd8e4b4af6598632c59aecaf0af32cca2cb1ea299083accf60fb075588fc95764b4d32bd96f91f22bd328187d29c83851d1e4af907d559760faab28cbb9283eaae0e996389691f69c9443d4ef91e40f27d4386d2cd762072d6395e996581b4b224d245da65864b9180ef31c9297479a619e9b6588da3d1242d2444d1e69844d8e69a9d96f91070f257b2d03638929cf1f46d032bc2c8597c8da19566cb5da64de3e428d1f7cc948500fac78fa5b257cb2d270d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x1000800000000000000000000000000, 0x4446c545154444000000000000000000) :=
  checkBlock 9 11 15 0xcf094bcc632ecac26d3e0f367c7d0744d1670879b3d4e0aa8b13e4d455458a353b3cab3842aa3a3e9c248d3e999ebe413f07708cb12b41e2a8b0cb91a0e997981b5332f0770993b9b656f30da1b54ecb08bcd646e955b1c28e060af559468140e2e0a742c0c3e55e3fa7d96b7047e06cf65803fc8dc2cb44cda20d0744ccb0cb81a26e17c8136cb91b8455be50763cf532112cb102b7264e7015f3991b2dc2738915b85798d32f9156c75382864d073cae86cf3dc1c384ce19e7d3850241d8ea3091819133b88122644d0255449130aa8183adc5b833ccea311ba6add121436796f3983867c1d17018baec9583a4a39acad016787fc1d7649806f479b44d29e36bb14646c3ba257653c4c1234fd6e8da44da45ba6061d3033dc3cce9538f76796e83a4433e568b4f91329c53a8c146a78abcc0ff9aaacbee9091a8c9a89c1d8ec3 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x1000800000000000000000000000000, 0x46c544044440000000000000000000) :=
  (branch 122 (branch 100 (branch 74 (branch 91 (branch 96 block0 block1) (branch 89 (branch 83 block2 (branch 76 block3 (branch 69 block4 (branch 62 block5 block6)))) (branch 88 (branch 96 block7 block8) (branch 85 (branch 134 block9 (branch 142 block10 (branch 62 block11 block12))) (branch 84 block13 block14))))) (branch 70 (branch 91 block15 (branch 89 (branch 101 block16 (branch 81 (branch 83 block17 block18) block19)) (branch 88 (branch 84 block20 block21) (branch 87 (branch 109 block22 block23) block24)))) (branch 66 (branch 84 (branch 62 block25 (branch 126 block26 (branch 142 block27 block28))) (branch 88 block29 (branch 96 block30 (branch 76 (branch 89 block31 block32) block33)))) (branch 88 (branch 96 block34 block35) (branch 84 (branch 108 block36 block37) (branch 76 (branch 87 block38 block39) block40)))))) (branch 96 (branch 74 (branch 112 (branch 84 block41 (branch 76 block42 block43)) (branch 103 (branch 76 block44 block45) (branch 115 block46 block47))) (branch 66 (branch 88 block48 (branch 103 block49 (branch 97 block50 block51))) (branch 88 (branch 103 block52 (branch 97 block53 (branch 115 block54 block55))) (branch 112 block56 (branch 97 block57 block58))))) (branch 88 (branch 108 (branch 70 block59 (branch 74 block60 (branch 66 block61 block62))) (branch 112 (branch 70 block63 (branch 74 block64 (branch 66 block65 block66))) (branch 70 (branch 99 block67 block68) (branch 74 block69 (branch 66 block70 block71))))) (branch 108 (branch 84 (branch 112 block72 (branch 97 (branch 70 block73 block74) block75)) (branch 112 block76 block77)) (branch 74 block78 (branch 70 block79 (branch 66 block80 block81))))))) (branch 74 (branch 126 (branch 96 (branch 103 (branch 67 block82 (branch 56 block83 (branch 155 block84 (branch 34 block85 (branch 23 block86 block87))))) (branch 93 (branch 91 block88 block89) (branch 83 (branch 76 block90 block91) (branch 128 block92 (branch 73 (branch 138 block93 (branch 143 block94 block95)) (branch 68 block96 block97)))))) (branch 92 (branch 112 (branch 108 block98 block99) (branch 124 (branch 103 block100 block101) (branch 130 block102 (branch 136 block103 (branch 142 block104 block105))))) (branch 108 (branch 84 block106 block107) block108))) (branch 130 (branch 100 (branch 62 block109 (branch 134 block110 (branch 142 block111 (branch 150 (branch 54 block112 (branch 46 block113 (branch 38 block114 block115))) (branch 158 (branch 54 block116 block117) block118))))) (branch 96 (branch 70 (branch 76 block119 (branch 69 block120 (branch 132 (branch 55 block121 (branch 48 block122 block123)) (branch 55 block124 block125)))) (branch 134 (branch 76 block126 block127) (branch 142 (branch 54 block128 (branch 46 block129 (branch 38 block130 (branch 30 block131 block132)))) (branch 150 (branch 92 block133 block134) (branch 158 (branch 54 block135 (branch 46 block136 (branch 76 block137 block138))) block139))))) (branch 92 (branch 62 (branch 95 block140 (branch 131 block141 (branch 59 block142 (branch 149 (branch 23 block143 block144) block145)))) (branch 70 block146 (branch 134 (branch 76 block147 block148) (branch 142 block149 (branch 150 (branch 46 block150 block151) block152))))) (branch 88 (branch 108 (branch 101 block153 block154) (branch 112 block155 (branch 99 block156 block157))) block158)))) (branch 100 (branch 99 (branch 88 block159 block160) (branch 96 (branch 88 block161 (branch 83 block162 (branch 89 block163 block164))) (branch 105 (branch 91 block165 block166) (branch 84 (branch 91 block167 (branch 95 block168 block169)) (branch 108 block170 (branch 81 (branch 91 block171 block172) block173)))))) (branch 96 (branch 112 (branch 103 block174 (branch 88 (branch 84 block175 (branch 124 block176 block177)) (branch 83 block178 block179))) (branch 124 (branch 88 (branch 132 block180 block181) (branch 103 block182 block183)) (branch 103 (branch 88 block184 (branch 136 block185 block186)) (branch 109 (branch 88 block187 (branch 76 block188 block189)) (branch 121 (branch 88 block190 block191) block192))))) (branch 92 (branch 95 block193 (branch 68 (branch 76 block194 block195) (branch 131 (branch 112 block196 block197) (branch 59 (branch 149 block198 (branch 158 block199 (branch 167 (branch 65 block200 (branch 53 block201 block202)) block203))) (branch 149 (branch 32 block204 block205) (branch 158 block206 block207)))))) (branch 88 (branch 108 (branch 103 block208 block209) (branch 112 (branch 99 block210 block211) block212)) (branch 112 block213 block214))))))) (branch 126 (branch 70 (branch 100 (branch 92 block215 (branch 116 block216 (branch 128 (branch 91 block217 (branch 89 block218 block219)) (branch 134 (branch 138 block220 block221) block222)))) (branch 96 (branch 93 (branch 130 block223 (branch 138 block224 (branch 146 block225 block226))) (branch 103 (branch 87 block227 (branch 84 block228 block229)) (branch 128 block230 (branch 73 block231 block232)))) (branch 92 (branch 130 (branch 108 block233 block234) (branch 66 (branch 108 block235 block236) (branch 138 block237 (branch 146 block238 (branch 154 (branch 116 block239 block240) block241))))) (branch 108 (branch 84 block242 block243) block244)))) (branch 92 (branch 100 block245 (branch 112 block246 (branch 76 block247 (branch 124 block248 block249)))) (branch 100 (branch 84 block250 block251) (branch 108 (branch 84 (branch 69 block252 block253) block254) block255)))) (branch 96 (branch 92 (branch 79 block256 block257) (branch 80 (branch 124 block258 (branch 54 block259 block260)) (branch 116 (branch 88 block261 block262) (branch 68 (branch 134 block263 (branch 128 block264 block265)) block266)))) (branch 92 (branch 124 (branch 101 block267 (branch 91 block268 block269)) (branch 134 (branch 87 block270 (branch 85 block271 block272)) (branch 44 (branch 99 block273 (branch 93 block274 block275)) (branch 154 (branch 108 block276 (branch 72 block277 (branch 66 block278 (branch 42 block279 block280)))) (branch 34 (branch 164 block281 (branch 174 (branch 99 block282 block283) block284)) (branch 164 (branch 24 block285 block286) block287)))))) (branch 88 (branch 116 (branch 99 block288 block289) (branch 108 block290 block291)) block292))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = false) (h98 : c 98 = false)
    (h90 : c 90 = false) (h86 : c 86 = false) (h82 : c 82 = false)
    (h110 : c 110 = false) (h78 : c 78 = false) (h114 : c 114 = false) : Goal 199 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x1000800000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 107 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl
    · exact h107
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x46c544044440000000000000000000 : Nat).testBit i.val = true →
        i.val = 78 ∨ i.val = 82 ∨ i.val = 86 ∨ i.val = 90 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 106 ∨ i.val = 110 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h78
    · exact h82
    · exact h86
    · exact h90
    · exact h98
    · exact h102
    · exact h104
    · exact h106
    · exact h110
    · exact h111
    · exact h113
    · exact h114
    · exact h118

end OMA.APcase114

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcase114

def c (i : ℕ) : Bool := (0x8006200440320008501080020101002400280c404108200 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = false ∧
    c 98 = false ∧ c 90 = false ∧ c 86 = false ∧ c 82 = false ∧
    c 110 = false ∧ c 78 = false ∧ c 114 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 198 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 198 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 198) (d : Fin 99),
      0 < d.val → a.val + 2*d.val < 198 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 198) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 198 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightcase114

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9.H4 := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h110 h78 h114 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcase114.forced c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h110 h78 h114
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
