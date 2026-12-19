import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 99, 104, 129

We need only positions 0 through 204. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 205-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APred129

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 205 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 205 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 205 c → Valid 205 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 205)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 205 ≤ 218 := by decide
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
    have hvm : ValidM 205 c g j
        (Nat.land (unpack height code s).red (tiles g (low 205)),
         Nat.land (unpack height code s).blue (tiles g (low 205))) :=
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
private theorem block0 : Impossible (0x200010128080000000000000000000000, 0x2a228240200000000000000000000000) :=
  checkBlock 9 7 16 0x11f7ca84b9044d532f4bbd447c41a560da8357ba4ff829ea95084ba52e48848be41073748ba4215f27e9d33947542d5089a427921e952adfa07354a5c54896ba4f948aac07948be65a5488ea1c794f5faa16a83f52ae921e25aa9255ea4b5aa9721e09b2ea1442a454a1229b1374dc4c9587ccb5228725a106912e8fae96aa840ee74a555e2bc7eba450b550612d3883be3e7b1bcbaa51f42850e285d28da127cb5522ab8aa2444c4bbd50a6a90f15e3e40ba7196bd4d548a1254aad4b0108f3a5aa23e7923a1dea9215aa262e90e957c55fa95264a58787d1fa851521de8795a1ea52641aaf5549fa1b43faa68e878af07d43bbc8f06d87a1257ba62a262fd1fa42495bf50f28c5442467549ec4cc8d9f5528481f5528ad447e9458aabd09749b506958287907fc7e620af8bcde2a894148f88aabe1e41be40e941c54da0419b62ae97e90a950da1de3ec550d42a944341f62aef4284ac87a5715b4a244568f397e9d2d550ac41d31522441a15325283a4b997c540579852ae98a813157c55d25ca5425cf28aa6404c4c33774c552a59ac68e830b27485ca5499418951fa1d5325c963313ccae0a1053c95c0f679338779e41bd128eabd0611574a2522951298a929043c7ce28948a9556ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0x200010528002000000000000000000000, 0x2a228240280000000000000000000000) :=
  checkBlock 9 8 17 0x1b52ef90dda2a45092028a88a9f5f27484d9b4e92640bb1d4d91a48c2d523e4dd0fd3e8489f4de88c548d509fc84a3a07aa8d527ccb50985847652a91238ec6c17552e9424f98a828e2aa580828d5250c55064242165d9687f8aa8442c4f683153a5de849eaa9094bd65a0df2d00ab3d8f9aca396a02f96ea95228921e06b50d1cfa3691f2230122215587c0426cce80c7e47393c90f1373fa0d1f4488ec7c47d1a579360f289ce4fe6720d521e42528935974404f22265ab3048a032fa3b7421e50e166b112dd2ce5a0e29194a02a57a893c4491c2d4747c4cc543891148cf24480fa7991ce5151ec0415f073f897c1c4e4fb23808054d1e871196a326b1f4518d62ea862a8311d143152e8469c54a2423c98c1e68e8328c23b1f2795e7b91a45de0ba1134750c54972cc5992b25eb32e89b8718c8449ac879f5431525eb325e8f29044c3d2b96c444b8b325c9625c51d06ef095cb62a88c3cbe28e455224bc7c8311548bbd372374a7415e8313250acc6d9792d0e944857a0d3a1dc4eba5320af36a64a121e20dd29d25c5443841a74fe8face8e0ef51a2427aaf418ee3da743d52a7e857bbcfd4ec1c3f912b32e8224da237153e91574a6415e8306da0a0b51a6a541e4897ea84de13a2755e831428fa5487899255521664b4eba49388d95f152a5325093a21ea92752a1524e95caf1522a4f22653a2855f4741bbe46b1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0x200010128002400000000000000000000, 0x2a228640280000000000000000000000) :=
  checkBlock 9 7 15 0x374425ba8590b08da0bfdea9d0164da872562a3fd1f0dd439253aed096c44a3212dd3d51210e6d76854a6c71216dd2163fe5254bd4275fea711f8a84da1ca34ebb4cf2b096c55120ce1132977c5425a811ec85a249210b469ad52f54ec3c4b4e20f64f5deaf41cba0af9785d38cb40a32c9747157c55ea15f2f0f643be52123e1bdea0a97fcf61290c2dba0b3119369196e95e6ba19ec2327b38bbc374e23fc469c652174374e27b21d12f54e896be42741ae5f093e4997fb750d096ca4f912f96ccd07274d686bd54e096a363e28e0e999c4184f641c47e66839ac7facce28911f96899a0e6b27425b3d8f9feb329c921ba6b12d38a1ca72cce453a65da91044c8d0e5182a5124ed3c8712209132975528489d4cd465e43c8d95e21e5b2f7c81ee5eb308fcb54541cd671265ba86838be41ba710591c65b290dd59896b74e2f93589485d374e32d44a4410f3ecbd2e09197cb512a904a5227196a2a0d67d54a75ea0a38d929969c4990dd1472d44a75db01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0x200010128002004000000000000000000, 0x2a228640280400000000000000000000) :=
  checkBlock 9 8 17 0x7915215cf61fe57a6c8651a743ca9c054c6cde7d21d622a4cf1d0dd3582a5ff1515efd4e87ec6c9d5889d15e790dd35a249976a0c4768a0a74bbd42a5eadd9082be57290af95ba4dd2a62a9104e9e48aba4ce4883f4f27321c94a2a91475da1da9d29c216fd3b50533cc44667251d071514e0e3474e485aa53add7f810f15a3a0dde087339223bcff41c5454b7420e7933a3a489baed1da7e88710f1d0a3cdcce838aa0eb15783d55ea90859e5fa2567b74843c550737454c755e09d959ed05152dd455fe6720e19c4ebbc0ce43749baafa380a3a766f15749baaf99a0c74874a244acba9d7aa3a2428ac7c448f3417689d13aff3b43fd1276abdba91b38cc5487e9a4264daa9589da1d2571238f9fea70f2ed1db1d07b2e90221c8120f1d5788a9bb417f8ccce504dd1d2a91077a865282890ff3daa62a0399cc55ba9d06b3288d7e8a0a75ea11d8aaa46d82ac40ef749862a4841ddde9d3d8da6ebb506504651154e94e1a45da0bd43c9d2ed15221727848a6a25ea76b75235107f9cc91338849b474bf5621b40ba6d4190eef3a42a4e933874c5506fd021e16677fb753aa11398c92307785a6c3b906af778b105d15f11aa9432f07b95c8dd2454368e954ac60a085a767258cc5070474ba6b4495274c55ea1524751291cc414e9b46891ac60a24f0709d54913238ec7c15f059884453b398e9057f87b2732b91c5411a893c837ac55e0de7f9b44ad531527226e3f2333c2dfb0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0x200010128002040000000000000000000, 0x2a228640280404000000000000000000) :=
  checkBlock 10 7 18 0x2471f0464c27b142b322ba411f969432374bf40f63397e461629946841cc4245de8fc8e5aed07b769fadd02461615f0b3c87d4c9d321425fe17c2263e8084051fac9e480a26468709cbfe17213a5fa0992fa227b088d665a9c8419ec8d91a1c12377a0e22e97689183facd231f05f47e464b897ccd66e940408733c8d1d8fbf421dfedd1fe21b418392e91821cd6832451220c598ff86a3f210f641ac53221c3fe428882fbbe46246ff59a0c9174bb68a650b17691308951bbc224bae912f74962519fe4b8782e9d20a13692c7d589fc124fa36a1cce47c91aa489097cb6228e8a32c48791bbe021ec870849ece2449425d0d64384be5a91974993dba4464f64389797444a1d5e1ed32ff4880afa1c3e5ee93bc21f1d549ba0a143ca436c644b4a194841d363254975de089578ff3743c1de1e112af50a5b2f74d1c43e722c5520fb1f03f3da448311fa3c3dd205d3d8b13e8f41d29b3d8fa9113d2b8438be7d1de8e8377c8c57a1604cd1e1b2f3bd1948d0621a30a334d2425e6820a12ed06333d488a107d4cc351987bfc308fa1de611f6520ef949acb324251a45121233dcdc28d2258cb5d2ed228b311f3ea1c47dda77c742bdda4de2209e95cf6ef919fe0ba91ba46ebfe5e11191bbc4383babc8774cbcffa3810f477795c2a5d2509bb2f9582232f96bbd078ea0c13da1c652faa9ba147294242e9c428e32997784b5dea3485da1f4778ef47e467b2861754296cbdd29110b41d11051cd71d4492241a8cb1778b1097898889ec8357cbc10daa97cf658c8dd22843bc4c58c65ff0f2a88ec7c91a2423a5d5790f89aa4106b10a9466a65da383b974244839ca1c41919438eeb191841c8441a1e22ef21e43c888fa9910d87aa509978489844cc4cef1df0b9cbfc418ff3be4210687589114491d07d41ac532ed25a063418973709754c3e8e47c20cb358cddda12f9ba0c97c3e2209648d3c3d97c28eef419228791ba4cb1510b1faff474ce1d3214351d4bcff418225470b2c61e25a21f3310e579ad121433bc3dd32f10e1f42bcbb531de520fab1548176aa96cbdd3471621634757a164a4892a69177bb44f522418449527787bfe2a273151da234b19bca44a458bb6831d1013c81152ac3c91449ad0d2e880c3d032f8381768e7f0418e68e20c20c9ea3a44bb2f3b41e61a8a846ce522ff0b13f915083259225d09189a4e8197cb56603d9fdda7f9c415eed3fc76c04d648a244065e85aa5baf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0x200010128002000000000000000000000, 0x2a228640280444000000000000000000) :=
  checkBlock 8 10 13 0x243050e948c5411315778794cac445497a5ca3968859ac8aa6c7492f80a5cfe12263091358f26f3fd121da8958bd45388f9e4f95887cc2ca732817cf20993f6565558d15da096c3ced589e45380ee6d879e43e61e41ba562fd16610f7e9b41ecef87c8c5987f95aa287bfd62a98287481c642590ff98c3cf93c819e1eff54ac5ea8d051bb453a462a29c3f6170512206b9c9fcda225fb155089786f1a522f50599f5421f5223fcba09b7e9ff2b13d7aa461603487d48d1cd6f5809fc8a83fd07157e825e7d379fe6b7aa2552dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x280010128000000000000000000000000, 0x2a228240282000000000000000000000) :=
  checkBlock 9 8 16 0x95b74106dd3fa6487a941158ca1d0610f44bf48512b869fa1eb0b87a329d46ae44adfa2570b8792b43e0a021b432d95e566743c916e90f12b43d1b054542c922dd4c81fa869ee572321a16dfaa114a0993d9e65705132112a11e5fa07b7ea0a5546c3d62a7058c553a28eb16a88912b7ec2c11525bf41b4ee1acf69d58a0e1e2c44361e99123295628a9da951622c4ed3aa1e790359d2ed07e9d34743e6291ac52a838293d1231923251d629d43c418850ea9152c342c4da21f1552c142731f9188fcac98a1a8ac3d0558bf48591909d58ce62a1fdf252b55422448493aa5246091359ec27b471ac86d2c6624646874e886a0b4b2124e922a553c7c4e86f28e8920c47cfea109144a129ca750e43c9ca14a91c49121c9d4cc549c9154353a12f86a45324e49152bb5baaf2422c68a0e93aa744e87558d15fa528a2a44489174194e3ba751b7683ac2daa294355628aa0c2454a8750841a741ec4c962834ec341329d09d50ac506d58c88d08d548a2bf63eb11faed012f4cac51a6f5488d14a0a99ebf51a4cac4ed959d406ad1d5299132a1589da83828a110546a9ced00fd9595616875093242442cfe42d3d3d9e5134e9d42649d8aa0c4c94a1327721a8a9ee5e3b4284eb2320d0e89a45bab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0x2200010128000000000000000000000000, 0xaa228240282000000000000000000000) :=
  checkBlock 9 9 17 0x7e857a3ca39693af511226562256b151858858a3f397ec8d5ed510952835a1c95a1ea51da99578a514699549153f4265da7e884a1ddf2b0d57a83ea8ddf1d0a37781f2a396a15ea7ec3d620a79ebf428d721aa875881f50e42ac49533898bf5093acac6a8f915e8f265630f3cc148e8674e85f829212429d8787a95d46091c7c4164f0f2fbf54e434fd3b4f5091c74f6529f23ac140953dc7dfa7c94a08ebf4f652cc4f97ac3c7785490b41478528a5479ccde14b2b1f27d2243d505958898ea3d0ea30879ecf514a7ac9caaa75889d1fa39c3c2154a549641db234e9d4448ea2430f0ed919d53a9b5c849d1e8fbf443946ed09176a943ab5423efd0fd5886d76cb6560a98fbf63b05465668d27220b1f1bd6616429d2a2254614e7582aa51a22426ed59ea0ab3439154e448daa8ac3c4e4899ba1c167396aa0b1f4356213d1630f7ea130504f5fa7557b5448c65f228c051c8d3b152250eb129443e2a08f58c8ca56a88715296b54a582abddea113629c4ec3d1a1bc4751e53a3413a619e849e5e245466b96a95ea4c83f5aa810fd2a49dafa468d1273ba6420b37399ec3b65610139a3e2e979bc1e5fa48896a1291529464ca1d66dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0x80200010128000000000000000000000000, 0x20aa228240282000000000000000000000) :=
  checkBlock 10 8 17 0x11d8fa743a83c97dfa7aa9c4553a991baa50ed2751a13a76a34a54d946b909194b0f2b8ce0d68d2954e41850a9441aa40faa92c8e950907270f921ea53383562a5d295427347ac441d3a1db0520a26cf2dd285320a142842bb4d53e4a147b754a28c3f4e63f49d1d23aa151ea103a5fa8550850c550748d3a76a0d62af0a58080f5415d26ed3c98c4e7a8d5381d5528d06ec75da404f254a6428dda8094ea5598475da809463b40633abb66edd53a64122dd4146ebd54e80897b75daa5578a90214c747338599a5068f10f4687ec3d01428f952a9c3b51a0ed8ea348519906a30fa1127c9ac20e8e4f603234782951a670fa8340546371424042cca582844ba5434726e431057e9daa74787e8285f252d1d1a8f14ea3879cc4168e2848ec154f13029d470f0a7508e951a02fd3b50a1cd121ac43dea4c66e9541c6a9477ea8506af589bc1235397e3e2471f41daa80887a9c42a94d57a90f0834b89726e1e9d08aa661ea7748831da3b53a8d07688d2030f47d3a4ba78e69709d5283cbb47a8ed43cf29d46a6d723b43d506a92741fb37879058f9cc43e0a21e554690f39a9d622741d2834e6468ea3429e3b050f22454a5483ca648d53823f4f3c97d3add5989ea74275aa7e891a7448874c553ad541c3c354f587a3b0514e405da3b60a08f9e4a97ea75aa202f50a780844a15da6f52b755e7b14782820dd29d508295f31f3d42731f7ea7422493bd53a7c93301041a744ca5413b2147926fa097a3d3a4ace4eaed6e89703c922f98fa844254b011223748d52bb566136fd107054641158f9b5da1fb013c876cb422b1f91c043ea0d3a975c82149d8a9aaa114248dfa52c140daaf14657bf49d749ea830fd8f84ec5423f1511af9a3bf5428cce447dfa7a9db1d4056287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0x200010128000000000000000000000000, 0x820aa228240282000000000000000000000) :=
  checkBlock 10 10 19 0x7aa343d602a50216a2a580906b93e4057c453b157480d69d4ba94a72bc53841cf29d5794ab17ac3c1528d15ea55382663b3d10f4796657a95620f32b76c144054a539361da9927409d4c93e3e1db1f4ce9e4b59901091404f2ed048c061e1226f769f2a557b744487aa747aa0c529da0a57ac553b015c89d13aaf2cc8889d13aaf2ce2ad54345884184ea0daae92955f2d5083aabcb91722e506578af3abb4579210a336c550607976c8452c26560db478eac60a14252c7c2262af50454de913589d418833d8910b31549d010914cc76a208552ce420cf29d3abb4090abdda9152942b36ea1c2bd320dd3aa6451a96020daa5048a5a809dc12299224eea56eabdda1faa910f2fa64a50850754890aed6e92a1f2912543e522632cd4aaf5380ce432d9668f1520866710a834785298d4e2024315283106b31de1f48d8ea02a31bd3c1db4920d0a0529f48d82aa4860793ba64a52848f5981e4e94294a3b51a1428510a7ea347920e8e2f0855092b59906575192c828868a71f2a350a1441e62957e9daaf589011059789d87ac4a52e48092f43d625cd3c4e90f589720790b97eac4969d2943a42761eb125aa51a6ec7c2553a0ef41a0243c6aa9ee925a7552971058f84163f0f74846c150d4c811d2ac7e1e8d08f21e6f8288ea1e749551b4f58a9c53d4e1da8d838162794c9524e92c3769f3329e5e0757e898bf41629d2a51f1d2469e8d03553afd3c9da11aa782b763eb30dd44823e754bb553a12aa503a9e5da21a7e9e4a54ea357253a6c4e847d3a716aa1a13387a742cd3a27562d541847b54a53b60a14e405da829e414ef937a9423e794eb55baaf3d80a57c94c52c05156ea248f90147dba088a0ca350c55de9d0a53a86947488880ce6824463a21a9d2565f470529650d3b92a570aa44c7dbaed0a54481ecaf8a9b448857ce5ba82a95dab3046bf51210afd04563efd80a5c834e84abf5150957e83ac7c4794b2f4ea344549d9685465ea5809069776ae44a84e45988547d45da7c84ad463aa3c6f7ed14954684a5194ec550d1d23e4b3a2857a149d8abf5421671508d518a33c87ea555e83084a0e6e3bcae2632106d77abd2da384c9e476accaf8fcac8a88d7e9f31d82ac50f23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0x204400128002000000000000000000000, 0x2a238240200000000000000000000000) :=
  checkBlock 10 8 18 0x1ad0689083cb451dde831d67279085d05057f97e067359cc9b22ae93a83d9e4dd0dd7f9de8941b642ddd20f685cc4e93c929364455b2671b2909e48a8da2166b44abe8201ec9239778e3394a4e915e216778e4713596e74a24a79684e5fe57a244e662d96ea4421c3fd0e599c8438877fce5f207b38a166b2ccb7127909641c420eef38cb4d65994f2908bcf4d651be428e9e0cad5778e227a6f8d8ef0872cadd5e894884f5fe779ad214142dcde2dc9b42dfe670b73784aa45fe77c6db2a501651283cad01968f90f695475b2b1262095c94f27f07f93abe0e1d2b34c48e88ac9531a1a570b14b277f811b5190d1c92c2c3a56285c5458c1c3f88d0b13bc568e10f31454b185bbc354fe4c616052964ee870f2953a886d1d1707b2c4e9a3a2f15273074187b3550b121a0ca4e948abe6e0793a6a3170d727043ac62a21e16948b183a4e7f14651c85c5d2798885c5e2a83abc14715a9a0e1434e636939ac7f8e88ace521a38989649185bbe5a3a47fce44b62f1d24a42cff49e726d046c765223426e4f1d09b9664e7fc2e7210b474b33998a9422f1d3a81d617373fe727489b10b9b9ff393a4e258c5415e839b880d044e6a71d9391d8bc1d7e03eb564e2541232790a0f413fce213326727af88d1312fc9e8f210a1c5527a0afcb33907f2350b4388724aff0feaf3584864e85924fa8907f07f234b3390ff47908bf85a2e7fb65ba9d09b2c8ef216a73a81c52e57c9d0b29c9b6e81253cc2e833d3a43a5022825d449f23a4ea7d08ea2a1f642809749e9d51206b9ea1ca36cb752237441a8c96c742571d9389b42dba74bfc1ee4221e167fbbc24f0b09b9c831a6db31d4082ba6cef0eb0b4392726c4dc5c4ce4f1d41afd3a039a4e8738a164d89b085c9ce24da1d7f391fe8b82fe6f394061629d36f90ef3b882a053648b654ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x280404128002000000000000000000000, 0x2e238240200000000000000000000000) :=
  checkBlock 7 9 14 0x6ca4411b1d9c88bce5f209146c75b2a503fc351f42e4a13944c95820959c4c34312ba3a6c0f948ab46cb063a03ad0e3f3986a36960a57ca4456b6409192be5e26c811af9364d6915299caf9ea1c09b36a6489155e214385a97318aa542353220c47e832b6cc14236de49c9b21a2632560892a1ca54ea36721b29b23e10f1f86a345464a6cc2e5642c448af4cbc4d91360ea6d4c8399d46746b063abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0x280400128002000000000000000000000, 0x2e23c240200000000000000000000000) :=
  checkBlock 10 9 18 0x3aa443ca423bd22ad2c409b6096e57c7d0ea512a1d498a55fa5288dcc440a95b33d24298898c74474ad7e8a8c75394ec96861314dd3c4a84e9fd0b5794b430b34e9824aba40f357858feef8d9dc449b2608a54c474b061a90886c85311de2729d2627cbf4448a2c192d0c7e844a1d832b8581f37533b64910b159a742964274852c8492ba50b3383e673255540e267244d6a543b063e3043c921599f260a44908c17487c9e4ea1e52a9b1212171f3bcd6a58da340fa9d90a7a364112953a95afd9893d0ad9eb649d057a44ada6c854a3f42c9223ac942bd2213a8723494a454b2160c9c245d23a42352213b45749fb2b90a2a2cc17ec6d9166c12741f2794882563b394a53a60a6c1d29d254fa15a792bcc108ece4c246a74b34382352b4ad9c2728d4e9834b3a536fd03ea74c12be960e93193c3a53a5f4d825522752c4af2742763a2755a2343bbe3e1126cd047ecc48f925af81f6bf391f2ad7ecf4244fa0a49869b2b52a1a8ac8456819d0efd9290d8aac616216a50793387b19d1a09592d469e748ad0869d4f208d4e9d5d263a5a6d2753c8c4546ca94c1a0898b04b3468b310d6ca643d8da95418469ec4866208346ac5d2fd013695339ee9a91b641367b528599d51ac1958949844ae4698847e93317e9e410652c156c141831d3aa4223b314a88d13190bf52782860c744c6432710553c8e4a2465d085a6cea7904dbf4af3c88724424b394d9e443abe469511a21df224729364f94890b048c967af94c4ce11afd10e0ea4ace5fa85c8c4f4eaf93cab44c8ad3f60a92b063ef1115b7814a30460a96bf25a1c2c143859368752824b23859853a21c9b4a93130448e6252c949284d52be51b1f0182a594c9e3e2969d098a763f23098c963ec14683054f1703ea35824cc7df249410f638fc9c29487182813bebe294c18fa628ad0e167513a839c8c1182107233051a48d63211234689b2c48d398a50fd98a7446b041d51a4dc8d0f1f05299d2a0ea739382767214a713390d1a58a9c10d43a754a224529bc0fd98a74f1304b637a1cea294304762bf3919a1c06d4acc4c12194a9b33c2e5627443583270d907d23b051a4a84e5274ebf43583653a6092cda092be5826b13a59338e68d4384cabc44b0410e593aa75371f019d1b1f9c8919d64e234495827e9b26d1123f5369d95878cc446b0515a1c2c608234d6812253a0754e98c674d849d82890ce9539a9e3abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0x20040012800a000000000000000000000, 0xae238240200000000000000000000000) :=
  checkBlock 10 8 17 0x2466e7d23f43121808489e4bf3aa6c3a5f2b70890f93ebf546b12021ed222442249132a5a874156ea502c62a6ed1d439ba0e37447c913d83563f4b919e411f3cb567280a2ebf122e94d9150e941a246a8fa47e461239cd4e0e797e81d321a3cdc4069a83cb420d7e245474e4fa146918fc8dde9d03f9dc9b0c23ec553a07d85a1d4a0f226f43859624f3a52a03054b293ba1c8926c1f60a991e27e8892662a95027a2abf4c8374ee8712545616bf4e86084e98d7e9ec2d4a133150891e4f127a2b0b4ace4ea22a7486f1ad126e93306d77d1e82074d1c92fd58a5445c3fbbcfd22874cccf608b9ed37339c8749fcfd07b8883a9ee468abbd17a3a74c1418748a55ba863f91f1fdde21c5ba553d28e82450c13a94a3745ba94e9309ec1d532f90614a8a5255461f31f45e7a095a3cb4f190c2d23310dd4e982788dd0c194d067a1fa952660a04c93e173d2741253a1e4897ea5447d2a528772469d10ea50ca99306161114eb75aabf9c8771fa3c8da4c5134102fa26621fe72948dd1399287f3f60e45a0a74112fd4a92304acc493394eac4c141835562a3077484ca991559185f9d40bfa09fcb24cb55ba9d07796e594387d4c912a580841c84a31fc21d6e21c485369d10647d0e892427f22d042254609ccde4a89438a52549cc967a2952590c2c374fe0a5779ad2a090c2cc7234db5523270915292d0d542dde8fc8c5052392c1ca54e83f63e0967720ddf231df07294dd4a80ff4183a744b52a3ea942454ac194852a449b1de07f83a2a6535562438750ca3aa17151ded52957e9d14183a6210e9d2454b292c84ea941d582dd075609ba52c042553610b92afd01a1c5c24e8726d3a6096213a652960211536a54c13a8acc2c43adc9b1fd231f07f4e89d7e96f0723e0b74a9b4358a352a46822442fa231528e1ad229508788a965aef448b1295f212af12442958278c841de6591852b04919686a92b1f78c2c1de77918969dd6251896bbc650c6859fca35fa75331d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0x400200400128002000000000000000000000, 0xae238240208000000000000000000000) :=
  checkBlock 9 9 16 0x609ba374929bb27468df4f1fc436461d442e4a9d6082750b92d0e2ebf2462b5e22c5b21b2b116e9528cce224224f97eac65a52478bf444a8c1ae4a0aa2f2fd126ca35820ad51c2c224c2518a36cbf5270d99198248d128d4ec7c1132d29228db3232a9150598acb40a3a3d9ca2a367217e5920d120ea92944bf6cc8d3aef101858242ad6ec9cfe0d6d948490946631ba146993664e83a3410edd939fc6fa784a4f956954d524e3f96e235660d6b31256c99c46b049d56a1c4b56e85821e4e5544a54274c62751a4b42250f233746cb0616a38f907044994d685c6c22a49355461ac1ae82894a52a4ca432d0495aa654b49225a9d44841a75326cc8dde9108097e9e22a7d4c5de154968ef91915948406472544890c8db29d0ce09d234f636c963ec14383da4436a641231f44bbd2a1d40f12ab64ea12d8f94e6325a455de93a2f0b36a6498877ce62a0ea1252798c6d40c8db21746cc95129d13226489468891066d19d3a0f98f9f62ac15fa6c5b826dba0c131c052508748b764e8397e9e2722c68d6cb74c106cd261619c33b652d2743eb051a48d2d4542353a30b05364b56e8711216f2d48932950c66e86eb6448e72225b263306162441ad82d92251aa38f8d906a9ad2224485a8db31b0993691209980a8d214ecb428c914493113aa32553213190945b3237783ba648714e3e88fa6c86a0e8d0926aca4b20652aa1c9b1dc1acc64dc0512216ef4ca740ee9d4090e164998584c9f44ea053646b057ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0x200400128002000000000000000000000, 0x4000ae238240208000000000000000000000) :=
  checkBlock 10 9 17 0x10509174c8ca7a167f088875496468d07592c2e723a4454eb398ba56bf0f95687b4a9d241474cb68e8b86c8f29d11a11a513ca5448d7e0f28d4e9d43c4a21e32351d1a1e3236c843c8df2ad7e87ecf44eafc9097f2505365b2b4c95b0507505f9b4f2672184947e67244753da56171f10b8aa0a5b90512f1b1e45f8550fe79235b299063a9a1648c9cc2d7e0954bc8cf69d3a81b34f2bc8c43846a64274be2b9ee560da1d3114e9827b26647471fd0612342e4a7922a28e8326646e91063da5522ef09cc962e41421d232d46c1d582489392732b27822e6b48d4d390d9a6d1cbf0b8f8de48c8fc2c9b3e4136aac2d3a609d44e63f2b5f88909d44a1c4cc141b646bf0956c87d6090b4e8d93049d115a3c2e567506cd8d2a9177a94518538d663a089cc843c86ecc62f2546887071809f4a6a0e6b6a86b21c42d0e4bc948dadc6e89710e753884bca41c512dd6a8273259ea427328c878593c2829d374d5448375aa8dab52d1253ab067a4a4809950b08d56896d4e1725216224996eb55461aaf130442d121f5aadd9097e3e08d42cbe28278a5c265aadd56cf4989ba0f23753b41929413c43eb75ab213f8a3a8ca386d8f8ff410439d65292a3428d2e91b55de0ad4cc1448505a384166653d4c82c5e4a80964255223a8912023eab499895a98752b83cab4916ad352e414951224b49d21cbf47082a64ea484954895b0b988ad15a15a7921e1682c95831f0751053ac2e626e9010d5a08716ec853a4143550e970876cb755a7f23e2b60a095968fd82a433115ac1a393d07d4a84b9f5ab2141646ef0d5858792160c68d6ca641318b90e729d3a812b86a34be27ccc7f4184eb74c180afd364143548790895b660a591f4a314e2265a1132d80a0e829ac1229d9c8a380856d4c3590e9194846a44ad92a0aa3843a44d95b835848a54e26084ac953741101af880a75122be6b4890f0b278d90715192b90a029d0879c9b298a52c10874a52280838b041ad129151cb425a715190e9088dc95b2087afc841129135a8d3add0c14c90b10ec13a95b052fc7c488505226b51a0a03a9cd0e48946c10a388cb415b2960c168e10e571aa416234791bbc1b50e3987110e08131937559cc2c166724cb04ea04e6167726cb202298cb27726d1243a74c180afd4b27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0x200400128080000000000000000000000, 0x2a238240202000000000000000000000) :=
  checkBlock 9 8 16 0x101529724f106951e42891d2e41ccaa8d215324a9fc41823566875c8b94ca243c8d95c94a7a95e2644c8876ca94de1fa95264f54b89b0af8a8f25ca543fdb29908a9848aa65de021dd31598a555e2c5ea12ed93f5155cd1d0603c9b29b46962b91728a87907f9d4f274bf52d4553695041cb479988b37f972990990992cc850a4c62a11158a34976ca965608fa94c329046984b19892e79131097a2ae4ff30c5408fa16754d92f313c8970af8fcc5115cbf55b050ff4482167f9b4cf311ec3a922978f81e63e5320c8fc1d5e1123d9e420d129b12221c494f275415368d10e043ce6624b9229b8fa0e955c883ae52f3fc26d0a41c3ac7459bfcba10689438834a87f11d98a6c4aae4ffa895421e3a8088548cb44885f3a8830ea919387cc7dfe79044c050a12a8912597c1ceaaf4c8b92424a847d2e873a89105b8fa1db22029912ab926ea25517242c2450f1d10598ae63e14b7cc7dfe6703e65e85c7c20b1f4bc9d36101839fc4684ad060e416631f5c892be5317f9e498a0e20c3d9e4fe4391f0ea1d5067b3e53620e7c9fd324aabd5af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0x200400528000000000000000000000000, 0x2a238240282000000000000000000000) :=
  checkBlock 9 8 15 0x7b4b9849d09d4d8489e44da750e11f9ca463a1393cc95fedd085a1d3610b8fce43fa663a0f2757fbc423f0b3f50e1174eb75ea3a420d0ef10529ae5e43b75feb303c9d64623b0b0b392bfcf907985847dfe794d9ec7c966875688fc8c1471d919670111f42cf27521647df2839fd3209d19a1c8b83bbfd324dd0e6311d4893a4a9661bc18d5a3e86f4392a997f8f67f047a74f210d7fa2e7928d329b6eabcb123e264225324ec76161ba957a883a0440423a9b8f9de80ce646077944b33903c9fe5e7fb750e9d1278ba160fa631bdfe42c23e8f85896bbe2a83a74f18e88b927859364f0f18e99602995790b04ea168d1254ea6caf8fbfc4d86e96c42c8733a6dff2b12d4c84dcb426e2e4c9392927acb4c70b1320ce894dbfc49d3212b93cb4772c8ce874ec7406b93abc19caf2c933214288fa6c8f07ace6aa485bb0b2aaa09ba9392b85a2e874ec054a1fa691fe89096c550e3c88710b0157a641de8323d5e0fa505fe8701f5de593a672af8aa0e9d04ec9e7244880a1485a751e0594ec744293b0157a9562bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0x200400128010000000000000000000000, 0x2a238640282000000000000000000000) :=
  checkBlock 8 7 15 0x11e9d1b3513e40a2994e9f3252563a870418eeff4e810f2b4764a9d4792ab91fe07b5ca7493a8ca731828db2ad8b856a14d905947a750ea501de7ecc5d2af3d52a59877abd4611aa526428d721b2f5859fe6712f5c9fe839583f54eff0f2b956c14578f91257e9df3143822b2d2350f3704ea94859babe1627495042d4a8ad063e3e6468729dfe1de870ef43a5422f2543ae43a6b6ff41813a5943c2c7301de5b4ecbc1b6630b43ae41cd4a13b41416629187353886cc4338f210f0d4ec8d06ff9587785cbbd2a52a1c2828777c2c3fd2323e505fe20e468745d2afd07f4cb6449c48e4e22a7f1dd5f0b3184c88d2ba0dfe50419d7323234a08144b6b94a85510725256461fb1f3bc778a9b442d7243488892b92c8cea543a763a07f4cabc476469d093a250a49c3bd0eb94ea9602bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0x200400128000400000000000000000000, 0x2a238640292000000000000000000000) :=
  checkBlock 10 10 17 0x2c88f36c74224c6674e81b5729d13a1c4f94953667608855992256a1c122878e843cac2171f4d88fbe51f1d245821b2670b3309bc8756a8c928454ea56a665e1c5ea0264eb314795ac1778850b93fd826711b94893a8d82ad46c14306524c875182ad82877877a349b4ec747a84a4e2ef26e02c12441d5821ad5b054380fa8760843b053693c743055b058b84a94751236ef1050954dcbcefa89ed2721c26d2fa888fcadde26e3a938ef26c3087c9f5371d0ae0eb33779372743b043652a23e9b3bc6084d9b53a09d469372f4963a59036a6d3b012b50eb991a5c3589b0de7fc6e7245c7ca8c8708ba36724ca9d2207c9ae2e8d047d226385a8c8725c3d825cf643cbcff98a6db2069909174893a8d10e2751a0876ccbcde25b1f8e81bc972f7a9ff0b59824512870878087d4e821d33010ee1ad0e913298d5edd0a8cc51a0de24b5b43823d03257acde160f9afc9492c8c0d743538319f28d1f30b43898c9446be5371f7f8890a77f87fca64e7108acc4274ef4143897bd4e21329d04ca7502a723e2629d2164e23e3d1414e983271551ebd46557a3cc70b02e683518a825cb25702da1c57288262532da1d730b3753a9b3a847d3613a3395e46871633785513a2a9d43aa6d0e14d90c163e21dde10a1b45c9d53a5b93c2c09c9730d4853a608cf0b2d8214b66f5392103e91b2321a7416cb233a1d36ff95885ce4ef077c2cfa25e4b4394e3aa642264a4c88397e5a1367525b17264435253b891a5b398f898c8dde287558b98e1618c31a64890234c67740912a70fa409121d64a9b7f86b28226d724696410b2da6d727508fae6728888fc2d3250d1f4ac1b53224ae48d0859addf112c8ef2230b33cb42664e1278596c6d2c89cc2c553a9dd0e9d10e07fd26ab5b24aa73183a86d2750f410f593a3f2d8581a4999895c164c63e5fe8123c164da3e845cbf2d4ea1d3611f5ca1c21e3f0b45c3e5fe43a166746b063a0779984ae3e4b4d84dccc8ea426b7791f088a6d3a60c741413b94e672791a1c29cd611d92d6d1e4750e081aa96427b2547caa8f07c9b5824ea1d371708693d360b2850d69d13d2ab051e1824ea3c9b10d23e466ecbd323762e1412ca142725932a829d0319964635b050e0b9a8a752d4863a4b4439255c91e9d03e4ca6b4391ec17ac2e02bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x200400128000000000000000000000000, 0x2a238640292400000000000000000000) :=
  checkBlock 10 9 17 0x1e3433c923314dab4b306d4aae4484f27481d51e79a1856831ab4319d66e794dabc4d88ac750648832cb5665f84bbc47c83da6cf27f2755a2fc1127b6e87cab49550cde112595f9fd5e0b2bf07f57bc422265455052bb04910ef32820e226508ebbcb241c557e9d5ca1c28c0a7979e55a4055e9b2e6a213a41572579edde9380f12b954c1afaccad0593688fc9436964834e922b91060c1469b57256a6c1365fa782fcaf4ec34e999827cbc2cabcaf2713a0ca9d5697e031a763abf57815f153695c4692e23abf8aa7572ef43c8c1828710edd2fc0832ba1d8248c41afd3ab94682e4bf510b94195b0507956898cdd5edd20226e754755e3057240475538c143afd3626c23d7eaf09b579465711a20b236e9011d57ea70af5f820d725f1baaf2b95a8793c5c18cea48843831bc54e25ef14163e7924426ed96e9e27f569460539e5827525e1d491ce63ef101f6d23d1e4f131afd5e2472f25b1f12a4b60a8d1361174d845c9e6357ce4eabf5c81053aa02f14dae40a7399e5e2af08f608bf0755fa9c488bead4d83060a9b28c1d4659cafd722b4416461d582f1092a9e626083ad5447b0602bf5798c608c1172bf376022e4af488374fe9b56a1e4e24aa3484950af919822cc5695e951d63ef10c143860c7d46dd01d4c66d10131a8d3608acb4da60a6c9389cc7c286ef8a9650e51a75721314b51531a74c1043a263ef157afe3b0b046db29b07953a455a6084e95c494ba9090f510c14e65e90c2d66098acceac12e4af07b3fab60a05f90ab4c11213ca9c1065743a0ab3256263279085395e9515e872ce3b250f94c491a9cf250d665c843acc85a9d8223b0b10b24af9569227957c7de224492a0a790633f81e325a1d350b3c93a2472726d82a70609765e82acc436462b4254e64707d8d92fa190e6f3f8789d4434f2914dabdba3c4c1047e730b22a598e9314e51541a740ea6d1e53637a9c0dd4e98cee1e4854d84ebbc2750e3b98c1d4fa9b8eabd7eff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x200100528000000000000000000000000, 0x2a638240200000000000000000000000) :=
  checkBlock 9 8 15 0x1223bca95592d5bcbc0833ea84915b89ba0a7d55826e9157adc20a9b264ea48aae274702d64af989891d1426e46917f825b2f5bd34ff0a39c851a6e5b238482465a4b6527caac2465ab715602de5e6f96a47395ac262a89041abc87bd62e2445362eb52bd0e51c26eab232cd56043e47273d4c71704bc9cf52be2e870b3899eaab94892bfc89848a265e233098b84856a54a6caf7fd342d4f625a2334595954975589cad4a97fc8e3e10f1deb54668eab04666f471672f55c4c2332395c262a9d09d8a9662a5ea7f82d4a10db059b9058cc542bd524ebd4ff4192d166ff4a416f158983f96f37849f42dcce106632de122cdfe871174e889ca42de5e2de12838aabe723bc7aa26050d1e8aaf4262a1532f59aac10539a3d522bd42b748c2856e4395e20a9927566ff958152735996eff047acd524ebd426441a755623d6e216268babe1eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x200100128000000000000000000000000, 0x2a638640200000000000000000000000) :=
  checkBlock 10 9 18 0x51c1d68e9b11a0feb54d9fa12d22afd4a8919e4c15aa6e1ea703f50e2569b94a32c14688b8a94ba35ea84b641fa8d5a81d506244fe8f95f2901f5227b4c82463e8d1fc59a46750439849ca869146ad6530d15198bd4fd4e845d1ba39d42469b4e826d3a3ca356b0f02625f82a1b473ac7c910914e92a0ea9d245ea23446bc56b295381a583550539e64643d83053d415246d34a6bd4f613144a35fa95099919824c5fa10fa0cc5ea9d6cbfc09150a9d1a1faff0af899eb151fa136890753ca361e096a6e468d48a9d6af90ab43854acdea23c55acc8b84aaac8b957318a8f6af4184ac2425612872bc106af4a8f52bcf62a566ab48e56055cb68ea9096c5d0ab304aaa62e5583f52aab45e2aaf44e1e0ab5a8ab7e9d50f0a1156fd5aabc16a8d87bd5f207ecc4dea716616705549b27e96aab0fd3d6627c89d59a0c09d438a91fd07255a8919d45f95612aab3e842a84954399c2ae4659a748cabdfb3911b4256a13a870af44aac468fd4ac14f598843a74a90379f5061f45aa1e3eab918a10545524339a349d59cac4c93a254263054abf4b507ec14de5f96a73538a70a746bd454a247ea743f4fb2316af95583d42ad1afd2a9cd6622efd3d42d4fd449323d4fd4ecc47ebe55f0f7fac457895c4c84a1c0966f41abc4bceab58284bc968faaf48ad5f211a1317ec3d257cad421e4ae12989b52d1221ea830d29157be56a4ac551207c9665582843cea43c7e9f60aff0892b851cfb2d096d1ea2b382bd5528d1fa44c7a9fea9093a0cff95a1e6d1fa21315109419b656870874186f036cc50937a0d0f8aabe0a95098bd65a21273478ff012d0e6d57836c240a66f36abe0a7fa0d2a48c436570908947c3c11536cae122124260a8bc54ff28ef957a0d42b5588b104c68275162f57f88bbd48781e5329b13d879f5ff231529782a35b2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x200800528000000000000000000000000, 0x2a738240200000000000000000000000) :=
  checkBlock 9 8 19 0x88a744ea0d053c40439653aa541e0210e4dc560a129a3c5507888a10fb1547c1434741ac646ab10e1074aa0c88ad441dfaa158adc52888c052e0a3c8ca588a7483ac488813b4548ca52f5289d13b2f444af838a39f427a9b3ebf6470155c9c2d5120b182c54aa0a5aaafd3a14a89146b10974d9015694a58823d6282a0d5e7b918a1cb423c5096a9b12d16a8f318f6afafc8c5f94387a47152421239096b555fa33010b50f6b191929123a895f498ac142655e4d8a1a844daa4b5448267054d89ec155e7528e46f18586f2724a60aa0c5413abf83841a751b91896a25e29108fc152d143118a8bf1223d92b0b0915f92a8923e23e5d2fe021125988a76469b087895d244daa49982a0347087a74b19c92d20d53118a9278384c9224ac2c4462a85919266029d02ba64f64a8eeb191abc54861448a1a261610ebf18c4896a890598c9323e9129d80a955613d78a54949530512956c047882ad371f4a8456232d16af143a245a88299d0e54883a5480ad44a62a52a855eb15bc745a812b194ea6e4609b91adcb578a0a4642642d57e5ba242267b238ea32f1858bf07b579072315aa558897d2c8e88ca471f9cbf497854c74ad58c162aff15623af125411ef18ec15521461472d5588ed1cff2dde2a94484a522ab5291d808ff01232d85ca57e4b811238a465b2940556a511d097cb6929bca557074e90b0a94a93aab13a2754abf41562f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x200800128080000000000000000000000, 0x2a738640200000000000000000000000) :=
  checkBlock 9 9 17 0x2c458857ac52a1431552857c548ec05095a95c5a848e3a87106142834a91eaf5885aa3c2256a7e8b558c760221cb123aad019d0e8d8ea95b3471234181c52a47c243dae41b52a2d51ea525884c54106958e9b44252a7b0674296a2d612a54381d54ab52847e9095aa3c7b07e9443e9b52a0fb15232849b5428357c144756a918af0234cf234abf5154263e4142d43f6463696e3e8701531f82a4667469ec1fb2395a0d621e31f0ab8e923212ab20d5b1508d0f2ad4d95250843a8562fd1e2f56cbfc142a508752ad61212378ab452ad44f5e2958e8a525ea10a588ad62a12227a914a952ab09ca5662f17a8a510f5c95ef125f15099ca4c20af4aaaca1235522a56a23f232a299cc5e31d11d78bd421d4a9e9494f62a47d338e85092b150de0766d55a955b0982896c849b848c55570912312157bc63a52a2227b110ab0ab48a1d4a88cb4f184ad455848ad448873528b23eaad0e4abd5120f222a7d2b4849b4b6872bc468424da950f2872be0a7b589232462a6428caad0f2c4a11092c5431509152890bfcb18a8184e7218eab4245562ad0e58bd5b30b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0x200800128000000000000000000000000, 0x2a738640280000000000000000000000) :=
  checkBlock 10 8 16 0xc122a03398e8693d563a2171d7aa7489060b664641423259216f54e9131d5fa6c10ef55aa0a46c0c7098e893c752b216f543a74895fabc23a978492d10e4be23095695e262f5424234b598a2b1d1159689b84ab41e48aabd2a46848d5287d451552830d1c2d4a95291a5528e28f51549e25aabe3a14a14b514a91aa9305ea0ad8fa5658e5ea50875290298a6c408399f42af3d95aa54a95849d61610e12b1d5abc50901432f82c255a12f84a369b5a8f50c17ad052344c548c9232462433944ad5e211b2f2fc5a857a951246a4424457d062a5498247412aaf8ecc4c1789d5eb0b22208ecc5ea2871d8a9ac21e120ea778a8a597a570b5f817f1d52c25118ca469d2460a9a0c454a1231b3044a89160a12ad8a841c64988959e52a4ad7e11243a5498a75063055b1109d5fc75fa286a50dac11e44749c89d8ea366260afc2352af17ab65feab08a8a3849b45fa947b4386d28c5199c2a2bf438f651d46a50a33cae45285294c4c52a8328a10650cc41f4a657a38b1d163f2b05a906514a94b1d43abe4615e9523225498a1e1201aceea9a388720e4695579b4212957a8954395e7b558f508d82a9416b0f7aaac055a3c747a87a9856a6352823a8d52a126f5197e4b019e56a58288ab64b522a5ac144a62a142a56c99c2d60224ad98ca763a142ad4e488911958a156c542b452c7e9a14aa192c640ad97c54de133a6c74752b54b0584814b0584a2a5acac82c75017aa1c23ca55a8256bf8ea9422b393aa3ab584822a75a3a1f3108155891a1c31afd4a2fc509094798cab5ac760a13b0f084a94c6b502d63a8743d4abf21e21e954489d8aaadeaaf858952624762a7d16a0eb5b7e836c1444bf65652852c24106952dad46707ec8ca6418d69d8ea1c262b504ec7646bf2b94b3f81f4eab50fd91afd0e10ea11fa10ea52763abf358f60829b4973148c22afd2887ea550ea11ec21e6291a7506af0b505acae228dd0441c65fa2374b475ea23a43a548d1094a91a7b8283ea0cad15e0da364ea12d5afd43c7d0b91836a54b52744ea0c246af7e891bf53b391234a9ea25284a560a4ec7420a874a932264fe4653aad8aaadfeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0x200004128000000000000000000000000, 0x2af38240200000000000000000000000) :=
  checkBlock 10 9 19 0x1226b31c9c9b16a54a3b0b364122bf388ad23617f1b7f92584ad424a8784848a1c87afd6a898587aaccaf059d0ce221e169108e9d53643e16b580875056c261646c5c8b884bfe164dcbc216895a922bf4154e0ff8ba9c2150e9b42ca308737843ab6127aacdb2f92623644ae4b0b44d3a2d449d830b0959c9394495315011baf9b4d7394689b042cd6bf939369160b663a09d93a44b516a54a3b0b03ad269a05d4898c9b0a5a24d6a98eb654a0ff090daa72164d91a0d28d25d524ab64c182895095c4dfa9299c85b041131f92a6427b092a8992d4fe182754695216393a44232692a91a0b7554da54154674aafc2cd2215a48c648d4a8254e7275fc7d4e22446bd4ad023582693a91922448943099ea1c98909084cf48ea72265600ad33cf4e6478f9d6ae1328d1840ad8fc24ea538369d6a33da1a5404ccf6866d2a6a2304264eb3d93afe16056a1cbfaa9d446bd5b31d78852a133d0992d4ff1d0999c6869105fc264a295ea092a967a9797f098f8528509ae4a5fc25197f81d53652cc45abfc14b1f9e887518715fc26aa3c41e2877ebfc1b50f092d44465e25e9126e8fa1e1223410935d0e3e4265e877f9fd5b0b091084c2d22a58f8a511d52a44a17f815a52c251b48bfe5e097ab53709828750ca3aa4423522a55fa9c1d53225f1311d96c650b5290b07a95f2f96a1ca1a33135ac041371d3fd1f5f91d03fafcda9b24a05f4d9d485c957e9128e361054dc74832447e91d82a3482844e4a87414ce4c9d54223a226ff33a366b28c8e9ff1104265e51c95230b0ff39a6d4a04c5fe889550943a267509b21d424c9232514621d360e71f11b48bfc1ad2223a9133a1ca346a955ad97caac2957e8487ec4d095a8a30ee51afc448559d443a264ab5011e6e9b3fab4136b52b64a9ebfe162327f04dc5caba1a3313809211219c835c868e4b29440854c868e87c5c5991207f4be8eab2ce5a7e855a449523447837927559466b48a249d5482cd0f2f14a495564957e91849f30b01f5569b49e5e85885acd020bf8b956424e2859ac2a28997a1285a754b017a85aa1c44c3f87f548a9a3c74ba91aacff0a12ac2fcda990ab4ac263a02a4ab93cf65a9104dcb64e46612ad1fe50c13287a8cf63f1d3f84882ad5291849eb2d1238f848a8c955496a132a32d57f1d44c2c4bd235780fa8797abcfe4490926412e6b47c1bd2e4c9fd0e4dcbc4c884aad224dc2d2356844a6c9702acff1d26e5e4761691c244888483a9fc7155a449b97a46af5ac05e2d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0x200000128000000000000000000000000, 0x2af3c240200000000000000000000000) :=
  checkBlock 10 9 19 0x1728d1522e51a4bc1447428f1d46c2d1e5388d7f895a3a4762e8f146f90429f51e0fa8f5481ec748543d1aa50379f552215460fa8f52ace0a1ff153e57eb116248442852bfd52b14692e01bcfab15992b4692ea926c8e81b4ea8d90d094784d99c1b4bb1d43d1a08d47a12434ba960ab704dd0f2ea965e10f4a90e4e9ecb35897e3f442e521e6628aa54c110b7e851e268160a74474e63689511d8b8a789a428d2dd0b33835c75314e8911029b42d82a504acadfa028ce51a25e8160a763a04a9ccf73158860c5460cc498840923393385f081236727729c9b4e889a05831d52c3c0fd8e9d443e721fb0f5489d1fa43e1653c74da8d2c66221c29eaa8160afdfe43c136871acda2de3a0cf1d44d1b46a95f212f8ea2e2a52e7ca342a51a4b8ff43d360a946bfd2f29c3065f0f358b759a960aab03e4cea10fd8ebd5fe21e9b12e91aa47c936a182812dfa94cc47a91f91c152a0673ac749510e3fe2644dfa23b2392be55a0cf05040be54254bf40857ca850e3c8877a84bae5131ea4d8fd1f2992a4aa1727ec7ccf1d136172794b9f30f82a344764202465f43a34cf1d7f842bf497833c7e3a1fc0f2ab439224bc7d0789c95f2ad5b92d3f45b8a39191328d671d043afdfe598790878ea84b32a56e6743c11d2aa6dfe26d5210e7fa12555a812b1d4dc8cf95588ea6c87425075b9d421d6a54927213233e5561f33d4245589584a272d15bb1a1243c756e911fe3fdea4251d025536fd7f9394f415f519ec163b1f918285faff7c8a1bfc8ebd41054dab457bfe3ef908fc74ff5091eb33f848a8f2723b090a92d53659bfc488bf7f92b0a3919f29184840afcb52dc5467b2308751ace3b1f08ed1cff2dd52f544c2c44cf221d66519072cd2357883a443894755a5c216795783cc8d361331d13643c252e75048aacb78396647421d6f094b9367f56810f2748a5c91843add129b12f2fe3a09748c951d1671356c2416f0748936af5ac05aaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0x20001058a000000000000000000000000, 0x2a228260200000000000000000000000) :=
  checkBlock 8 8 15 0x7d6ebf407ca64fa6751c3d1f094bd52a254f639c1c28d22080c4d07080a8e268392cf2fd4a9ac0fa8f9e6022021e60e086d068e4b89bf532509dc07f25a64952763a8083c86ea8d3a7d0348f243a893a9508ac1c1e49d3ea8cdea148bbc0499e5ea530dd7aa849124223a797e84a897c05ba3cbf53248891a1491509de3e1572f0374d7213c83cc75fa50a560eaf03bc8c3d8938988707b9c9e602dd235fa016cf27f33aac2ac7b2f8fa486564241f52637c4c3d88f9ed1e793ab753a0899125d33bd43743abe5269d50acc91a0a11aab89a1a83882a1f130759183dce61f1f4a8558ab89a0f1d23566048a1e5a23b2b0858aa3b2d51a841ed264680d6a38e9e52a2448d4754305051a54a12263a07b8ea548948aaddea9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0x20001018a000000000000000000000000, 0x2a228660200000000000000000000000) :=
  checkBlock 10 8 17 0x7b25a21c214baa72840fa9196aae2add08f7783dace1a03b9762aab2bc2463a8093b156912762ab36e92ae70a77c853a841bd569177807942c3e56a7256274474f29555bbdda29c36a843bd5653a743b4f953a14244f257a55ba13b4142c4e92a10a4ea854f1309d50880cad56ef7a8414955588aaadeb130af9586ea74ce8081ed3a67404468879ed3b2b76a9c8592339ece5584760a7903d902674e92add0f6aba8839e7284a7495044a348153b7444d1533a3af550bbe5ea32268c889a15ba82822a9d25ac4156dd0b14291555cbcef1373a020af42c7cb376c6c22ab344d3a09555c4c1332b8aa0ab36e81472b50a741b453a169648509091ae53a519426795850c54958eb75de202475016ea0a5583caa443d0a9d25656a70dd4eacc2560a4e814f2b3d91e51a74956ebbddb1121a08ea76569d9bc3d80ceaf97cad462572145423e793d8de9d538469e4254f61f3595189792a7b53a75570f7a92f12a47c254d61ed1b2f5391107954a3454cad470f08dc052206b2bd04f61f4224be9d03ca74960e26b48a5546ab7683e87b47ce50f10f5183d5468acec232914567695358a30914a8509bd466b958790f2b92744a9bc4bcf21eb334290d4ec3cf6a709d2168a23b2b1edea22410b3935a369576abc7aa2a4553207d33a8d3a08ca7522ef404ed4aaadbb071130b397bd55613ab309953844d3b1559d2c44d3246aadba05396d1b1f41c0f616d32790de9d9c853a6438a555e12713093b29e416e2623c5f3ca7566dd414ea132752370708f96a5c1f6261233ba54b34c83d68f130a791c1cceab07b49896a4e27058e854bb4951324bc93a5f0729c9783cce60f234aaac111979ecf241d5e5195612f9cc543b8958982ad2b1f57889c55666d14b42d4e2ab39599e532dd808a903c9ed2aab2bc474f6a71478e85399c2a4d64154e4aa8e6221454858a149535a8c979d8132673ea8c24ea34a9ac19d1a4ea9d571325e3741acfaa3127227513b6b245552a79d9232769544c548ed1013cbd52a6b0339e65ea755c1e1efd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0x20008018a000000000000000000000000, 0x2a238260200000000000000000000000) :=
  checkBlock 10 8 15 0xf2435629d058c34ed8d8d6a511d3cab4429820b933a9526182ad3d8b91299ca370d0f621a6b5295aeda8a3422305588274e26f03b2a94c8886f6c8ed414e22546cc95113f92c23b5192921609ad4a4045cc344461ab108d5cc155b2708aa74955890d060c76029507f8aac446cbb0552825a91304b14ac04235828ac155b1911b11721a9d234cead5584ae1e674392f0f295052c165eab21c1bc114beab56926374296730d21a50c15468d02bd0ec129ead2aed621a7cab505404405ba8295aab51c9c22e7f3385694a6760846c748ece450c9424a95528a508d6ece48bc955b3b0815694a14b4d143254686cc44912b52aab51c64d62941bb2f55a643cab42ad32295820a5829ba86aad5a8d03068e30532ab338dd8dc6415b2f2d852b0441582972b63611b19cfe23582a525556a93bc4c10542cad4a4648d0ceb14e82ad530111e3d92b2ad4b0d08f93b741ec938682e9cc715282ad224e9c44ea35bb254c811e9d92cac3c858cad3b192560852c4cf0d4553a2568552aa6221426b2568f2ac5889152882a4423d629d92855a76231908f8483ccb50a0fc76a1c84a0a769ecab48a341325b3b88d11a79046bb5151ca1c48c14f6a956acc4e942375320958287d76a02a960833854cee5e5b24a245da889ec19c276772f2d81953aed3d9f4a1568ed0254932f3daa4a12942a4f6994983dc444460ab1304082bc4ba6d2744664a429056092e562771923b0911d9d9cc25b2b90a12890474ba6795c4424676c135a94304829e42463a8a879255da16496982458292e563b49693a952227908acbc51e5eed416571d0a38ee6680c244a84ae5e9d768a3c76133b3dab51e15a8999c3b582076b0642910a576c0482c4e966b272929154954b239092024955a3b07d769ac0faed4158256d2e5e7b5189501de5ef15283ea75ba9904ac550997882d5412305979f4fe09113a9523a0b5520a7d3dab420a56cbcee122ad274989214893aed3db040b2ad3d808197a465a9535a8d56ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0x200c0018a000000000000000000000000, 0x2a2b8260200000000000000000000000) :=
  checkBlock 9 7 17 0x10725e23e4a909212fa8c13133d2e7219cb1a9c60a8d5a5b0a99285194e6b60890c9419d4a5c953110a54788506f3aa454ec195897c8c3ea8d1f0479e6428a846a8c8723d832b111aa8fa12144692791be8a11b1f7f9ed5b05051ab42a848954d695196a20ea8d11f9087148ab40eaa90f6a79582fa8c1ab213d9d4912560e2d5488fc7735a54f20f290a34a30929c63e8a85295e42916084acf2a30a51ea47e560f24b0792faa4d695519830111247c2e87935a55aa47c8fa2b394954603dcad3a9583a465a2b50723e1522a4549e52b2b37a8e461493cab4a315a950796095a9182aac41d2207b338b33909899cf72b2453a0fb2d041cd535cb522890355227b4a86f51a755612d429a419d461569135a254a08f43c44049339ee22a72957213a792e42d8f6091216728d2754e55964273213c85c9ed3a2744e88e9e54655ce5ab1f0274a26f3da3d5add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0x20040018a001000000000000000000000, 0x2aab8260200000000000000000000000) :=
  checkBlock 9 8 16 0x1120fd34a549656c3d464983061ead04955ac182a5a8724d1a202fd12a7b127528246be93cb52a6092508e9e49695234bea3558c10af56c15232ac2be0a9188d9d50155bf4ef1f02bd123bbc52607e9f51d0e20f69d87d64ea5546acb4af48aac934a846a5e2027995c3c3061e8092211a67245013ebc43054a405124a86722a9102dc3cbe8912d48a54d6ab51c1c4854628c0dea38ec350747cb647446a8c5b1ed2e09c9ee96fd035a365e0ad4a9ac25e7b28eaa8d9dc1c304ea0573dc850a23e35ab52a12f41ec6ad086cbe0e7b28d1a182519ed2f2b8791b0939bc6b20972ad11b0d43c8d81e692ad7ec7c436829491b7fa1e1213ccbc86c6c16482c1b689309360a226b93cae0a1e441d26fd12b8ea4a8287b4bb0443dfa20b0d51a3410f92c8507358469aca386a15e2a712612b49b55077882761e82bf44e90f83817e57058da141ede221a06b7fcae4a7b87b5421c20e4aea27b92c3caa8d82147f2fc6e0aad4680be7b6aa3410f92b551a44c850524556b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0x20040018a000000000000000000000000, 0x2aab8260201000000000000000000000) :=
  checkBlock 10 9 17 0xf10a57892b0916ca94b912f9c9f2ad6e8d555acc02f9a4d933a8c7620aa52b4d610f2f0928f61e0ab3c97d5aa304bc6d4a559dc15a6b958752b6368f8f833a946eab40c135cbd4a932ac304fa294d60ab3e895bc4d62463b47a9411e3b95956c1339220c1949a47956a8e0e12224c499650a47a949083fa4636ad0fe02ece4b2d59091e9d599230d578a8c246a333a94ad21a2472b25e95c6d1e05b1b2dd43cce9d5192b034d24ce850d61de3a9156a9c14a932c85293b2f479aa08725f254c6529156acc87809d27accf70f9d8dd04eaccf70f48e563652a2047912b789b2a52ac1c65655b0453a44252c1348f2ad51c1ea28d0c15686acb487b054657824583570919684693d822249557a8d560ad82863122a34bc6c11af1415463c4112f13891a6f0de12a7f25a5d4a56cad1e1ba8f01e4e2915580aa915293add4792695036656a56e9e20e24ad541e49db04e32b046c3d82f102bd12555282be029156b742452a6083ca54de12a4757aacd6246c1015522d952b748d47a8e0e28c51c1c568ad10d60bc50720e5193956b74de11b2512b0712f28eab0f9d9ac468f10c13c9b2122a57889cab50705556a8dba6f20e1bd3b51c3cd72b08d49a0e0809e4a39eb748687595c14de0de31a3c0f2632bb045196d2f1b047cf23faba361123f20b1b60a0eab53c9c3c505938f10b991c742e60aada7a1e07b4aa5e0248421ea746ae44e91aad173015989cd2c4a857947314855b050935395a519390519e55b054b4d652452e730f4b4f68da345190528c80c6c52e1e829ed4e97015b493594e7946856a9d3a0af3b9443a89ca8c8eab475359e44c4ead94aaae3e02ccf6a787a3453bc4056cecd6a78789d08fa3a7b3a86b569e556952362aaad8782b52a15a95359e55678a8e0efd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0x20080018a002000000000000000000000, 0x2a6b8260200000000000000000000000) :=
  checkBlock 9 8 15 0x78b54a511184b7512a3035a0ed5449bc7f0fa1aaa9469326e9ec2a4ee3c882aa417cd6791cd46079979dc3b9fd32234508f5212a54493aa300baa33caa49d44b543c4aa992cc743044688911246aa582849dc2e8993b9fe5e12a4e974415fa4158220ac195bfcf601f6a2fd9cc8c3b854a5499455aa3dc760e75109528c16a8c1095bc4fa1467d22582d54c891bf4349b4a92223f41cd4a34aa5464ccb42226b7e86b11d444d6fd6a9e52b01142112a3101609471552892a54a501a4eaa752b060a0de7122699092c64aa226124ea8dba1f4304fa275426f28c0972f3f8f69187d0fac14b49d08ec1dba82a84de4714623a79808a5146a1788496b2952849587d518f66f829adaa911aa1fe8d204918487f0d538a44a31aa4a65a95348254aafd2442ea7532253051119ec24510dd88a0a8ab54b21e43ca64b128c23483ac4a391858a743c962998ebf49683cb5523053e9090ba4087e945fe09d7f902472723753a23a5d5197e567b082c4cf23985b0f2952365e3d9de3e3743ea443c9dd42ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0x20080418a000000000000000000000000, 0x2a6b8260202000000000000000000000) :=
  checkBlock 9 8 14 0x858df0939c74494d5858486770b12b07354de910246133b35835d7c13ad51d9be56931aa0f191a671d85a9604b3e99c6b0d53e9be56a30652563d99d0e41c95c8c3c63a8f52ae41bd23858fd1396a9329d234b63d897c2c7b8f8446961e54b9796d42105a2a128e911379ec9083c9bc96a2b238e80cf2f8291c6f84c2d1e5152344c04737986aa10a6f2346aa1d432b22206faad3d1922282c24b223a5f8f9ec246320a582cbd3322252cb6130b51ab43581bcd6a1519322e4f604491aa336a84a52663a147230853dc444ce163dc741ad0a4684cc76a22941ed469992845532a3099428931198835a8c9350cacce2131d09d8aa64455098ec1c07998ce53282bf4ea27420b21379ac9181cc6b2ea3c37a46a392c2d222640de34cacf69516c1be760a392a5e678589299cf62041e60a19e128d2169127499aa964414f24e87b42e5b1f0de2472f1d8471bd1d3da3d5aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0x20080018a000000000000000000000000, 0x2a6bc260202000000000000000000000) :=
  checkBlock 10 9 17 0x42c1bd1e24b3d56c745691325a4ecee3a56c6a9624c9d44bd0728e82ad47646fd3d403ac2d1ea529ca392896aa5aa1ab271ec6ac2e3a2144567b0b1ed5a2a50915a27aa584a5a93a3c2151e23c855692b11028d0e4799d5ad515a2b546122754954e25493a9c36a9493ab51ec19581b52a5ca9c6aaa4b103a9230dea31cdaa955497258c7411ed551a446a823e3791cf6955381a52a614f43f50e589227d08ea1e463dc7d460eb21183230752e92c1be427b25a5261260c2d1ead3c847b0453835b0484ac4849651f25035b0552589d40b147c264a25b1f49d237ec7453829e5a84aa4c192a44295232f847e93132b7232d89e8a3528df098585d08f37c851f10992bfcf6ad46c140a9acd1d0795895aa53a0456569391aa63a0a5a8e32870f21e53a8f568296571504acde4347888cad46ad10b08d58c755a8ac66122162741b48ea754683a354e4754a677a92f026a1c8d2fa8c28c3564e6f489ac12352a4443a8c85928910878ea8daa6088499c25b236a81e4965d84a3c48eb6a356c2c1bc29495608dea7358429740752ec84f242ab488911529ad1e14b1108d33a5ad54987d21c354ad909e46a888aa62b2d037a22ada4c24254f2282ad2350ec151cae0aa1094a864a28491a4aa360816e4699098a9e4682819ceaa92e63a8d7e80d2a333905428fd5ca9cc17a87ac2c92a0a2327d10e468faa107d8cd3cf533cac44c0437835ced262530b21628c36a4c6f8e9ad121bc8292d474ba04891cd72b33a4c2e86b4690a235220f25d8ea8d42a96a90b4740eaa1258f585cbc175aa8e91d3543569689979ac4a6565358285c141238ea120968f9097494c165603565e7fa0a5d33cac849bcd693083bd64212b92a3e0aa70de04b3e99c1032332a3c6b0d61ad1e6f958306570547411d2e99cfa0ce489a480bd444c751ed585a8d4af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0x20000018a000000000000000000000000, 0x2aeb8260200000000000000000000000) :=
  checkBlock 9 9 18 0x13b1311a3f626a31fac1182156274b953a34b31561ed6611d3ca354e4bac5fb0f036a861624b0b0a546c75460a5a0c7d8305256166538f2992e486851ce60e8d7e828d4e8d0fd53ae5ea046a3e572f0dea304ae0e8d42ccef5095a3e4b0552880c2c35a348c9512470b97a4e2030b51a949592b5492b4789357956284236568f12b50aa450abc3baae430711a0ce0fa678cd6c8e82699c93a1f3d3ec04f224d0e10f0b0872fc64f541c2350e85083c64ee93abd424b51d2354a0a142cf44387fcf4be8d123a399c06b49caeb61ff0521e4b1d08923487929fa83c3d52b36abc489898c4d058d9aa10757883946af319bc2cca741cdead2e415a6b839673b08f8fa0e2ce2682c6c1053555a9135882c6d66ab938519944f51e4cab404732a668a91226166d587859c955a9d8c8939bc968a5cb55a6c90528e36023e4e8156cb5ab1f10a49daa929fe24e6fad884ab4ab0ad96b551b8face16157132720fb39899d447d4e49d1f44d670f059c4c2ce26167136aa4a439d67208551a9c47cf6b387a742150e21d3a4bae44384c616790818fa1c1ca8d054789ec9423e79989d53221423f3998973254eab5fa2424254ad505cc84aa273214e905848908275576597c1cce3544853ab32e4ea052a3c2ad42a36cc74ff12b1267597a0ad5a8a3450853c3c20a529ae572f5184254b1f21223d3a50acdab0b0594e834aac09397ce56655a75aa5cbf5ea033a4d4a0f6fd578919dd56156d52562448d55a96422ac0ab4697cfa47a9450be547071fa45c7cc1cfd35810b9591c85a6a64f93c87aa350b07b7e82dc8d1a216169951a9c0f69943a4221e80a65fa11d1cc6495c0446cf449a1c438439e61646a844051e4991aa56aacde2dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0x20040051a000000000000000000000000, 0x2a2282e0200000000000000000000000) :=
  checkBlock 9 8 17 0x21d5202b697259cbe496b76160ab9ca75fa2b491aa44a86b11a7b42d5209525d52a31ed572d07cc2c7b37522af3bc7c5495a5789d12f948778e86f0de87aacd64a52f0de97a1e6b04ea5c6b24ebf1f96aa52a0eeaf2b5d30704a91dfe4351f9b895cbc86bfc23b49afa531f91846ceb0d24a5065e90c7e2a0fe8ea54a30908fcea13a751ed2a439471f4352e4348d8dd236909e4879b9fc1274ed347e8a8152714ba54791d2f9456361dcf71f55874c8cdd2467cbc5151213482da1e2a91aa41ec8e087a29643c9f66e10f2f13992a42ff9582fc55231f30b49e3e9d56852cf64cd2eff04bc84f27e889069a688925d0a950c609793a250b1fa465a454146893192e10a9528cbf5f1461394ba152a578dc7d6e9b12a41c7b07ad34f608ecb6535583a55262971f1262967b8fc8d3647c16d3add26e19c338f69d2a6466ea6d5a12ae91271f08ecb4f248a2411d3da5553075b807da884dc9d3b216ed5c74836d141e552f58f8476ce9548412b213cba64624447e429d6e9ec0fb2b07b1de766b3a52b075589091f1ac8f9f5ba83a443750e1ba13d1f3d98642087a59ed5a9d57bbc214d20f594a15d243823e6b1f90e0dd90954ea854d890a6d5a4487f0553aa6c3d50a25b2525a7f4688399c6f22aaf499ac3587f0be4b63e8693b929ad1a42c840da42cbcd62ad2e1212a9d41dceaab25d3624a0774197a1e6b23e0d62f9561e7b46a1d52b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0x20000051a000000000000000000000000, 0x2a6282e0200000000000000000000000) :=
  checkBlock 9 9 19 0x8907ea850e82acc43837a575f1fe5224c26ace16a9089bfd36838accb50515727464fd08ca5b5101ed567d9cbf4d683a763e4140abac848a24eea396c7c2860ab385853cfb4580842a942ce128d142fd2130107ca950a14b25849fb0b7ab741467b9ba4e494fe41c41cb2b7033a24d6a5978428fab31ad5e4bc2be0ab312b5290559bd616044c74da3eaac3a849c1d133e966af0a6ca4fa157272670b13244a6e3aa507f4c83ea9523117a5acd36ad80bc43d81acce6d2343d9079d9372d09b33a5a2a542b712a44c6b3386f0f688b5ca196a944147aaf1122772d83a469d9481ed565094b2d1233d8968f28e82565a3cc16467b549426e896bd54a11d3da64a557a4c7f9230ab3da6ca1087979fedd7ea763e3c45591d7882466e7711d5495e9382c8c0d72f9688eaa442a7642475e212d4aaa4f17aa942421ad3a9b2654a2429d1224ecbd56dd8587d0fa951073eabcb723ead0fa4855efd0fe03eabcad909d5324991215f210af498ab4d9acd752bc412f3ec8d362421372b8e9ed2f095484f72326e97c1d561071ee42439f55e08935d44137273ec854a9d80bbc2a69b3bd223e412e634da56915b88fa442271f1bd22b709b4c8af489fe2a256911121f48d48a6c1ea8d429e22862a3facca306f949070e2b34cabd26e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0x20000091a000000000000000000000000, 0x2a2286e0200000000000000000000000) :=
  checkBlock 8 8 16 0x1fc9ea740449a8e4a83a944a63a1f27f3fc899472992ab4fd078c95321ec42d0a78a9436c460a47414b3392bc5110a54da222941e4f69907b3ca554f055688d7ebbc0d64da363dd44ef0ef36a441fd371500d67b8a9b47d3f9deb18287fa9dfa26c7883bcd29513699136f1829fa12a40a6e2aa70fe45c28d0b198aac55ae910574828e2aa9044d4f1d42e3e8d09b21e2a4b94d22651c554e10a9709dc84f63f847e731d43c550b5ca75fae104e5fe9b85a2a089a4acd6210aa922e45d52b18380f6a770c7c2168559aa44550154942877e80a78bd448596a1210a45d4f514d8790a73ca34a52971754853c75fb1f019e7289528a1589fa23482a2f253f54f0f5188d044c7e2e08933c5de24b5fa02fa8e2e794aa9c46ac5d2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0x20000411a000000000000000000000000, 0x2a228ee0200000000000000000000000) :=
  checkBlock 10 8 18 0x3e61ea38c9c313056c4c88a8df29b06b3d891c1d264dbbc15f1926d46212a37a9c248c8ca0a990849ecb2ad77a9c10ab92acd641caf25c434ea9953842cb44e92f3a89da2ce6460a29e67296d2e2e8284eab4518ad28d5682c9c41e5b19055a74fa2145c8b992a74a796bf5f211a2bdc285424a313970bf5ea12d8ecbc425fe414274feab20a849ed4ead03da34b902e50e9d3dd16722e495a4e0a226ab04e92f4cd667282a9d197fbf5df1f09b3f94e21a9b04e63eb336a4ca74c84163e935083aa8428cbe12f8fa1c9335889a1a614dae43594640a9d3a059bfd0a9b15e057a15132f838850b942a249529d46e1049d4502146a750bf5ea0fe12b370979d6aa2148750a7536ad070abd32b373c54598a714f0f0ab09d559fd363794f2f959214b63e07f56acc7ec1405298c4eaae5a84c951b8f936a37c9fe2e48aacc29e1e10b2d8f91f8d83ba2406f9dcde2a06f9bcee12a797a8c26e5a09b42accab29e5e21ea747d46fd7a89b12f96ae425450cbe5a9913a12b0927556445252124953a59097cb4ef1f53ab5df0b0499b62a0599265f153a8409113c88151a9c7d4e852a75f202ace1979ad46957a859c549d06b4da8c2cd3693ab452859b862b1173c042441d51a57c85055980773da45c2af09d778234d69d70a9c455c27784ea2a7b55a560e1250eeab8591b1f1150f3253da6c5c95612a9d097c555e6b435c246c1c978f51319da5449e4a125394a913213c8859360f32f1fcec2428d2a91b42cca6312598c141e52ae1488e1121709ec70a24912164e443ee325319c28d2053aa75185154e8d0351d6629b2628fa0a9502ce6e753fc540f234a37310fe1d4d62350eb34d86b51a144841d64e5c9567f1ec81538a308151c544850f456566b4042e4ea4090b24b213ccc5368392f02ac9b28d9e4f2177a755aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x20001011a000000000000000000000000, 0x2a22cee0200000000000000000000000) :=
  checkBlock 10 8 18 0x45410e858aa6cef73a7414f2f4c96e11336c55d30507b5489b5c95e23657c7c47d72938a82e537238583dacca12e40793dd14aa24297d5545434eaa701e5327559c2d1a13653d2d211724d83c8ea3f2bd4f2f0753e83aa5c7b53a6491a0e48d075c95e850bf0b025b1f3d92f235393625f4da2a0f0120e24c87102ab8985197c3d90f10f3dc7d0e519ad7224c7f11f90a148708fc04f6ab28c114f625d0ab94d89912b889fc51851a867280a054f154ebf48589687b4bc055244859ba4136a774a242cc25caa07130ce52d3ca9e3efd03be0ea73d84a4f63ca16a751aa51a146ab142b7051a24bf1b22a46e7246d46237395baa4794a84dadcaf0fe41dde5781faa92dcf69b2be3e930955497247c43d46a10e92fabc96ae51223e9b28caf49c545c89b519fb0b42bd4958578f857a1411ab35493a4b84ba74892354e7b21e48d268f88ea3f394548fa1447d0f29a5d5211f4555223e97d4d3a7b538035d4e53394e805b4e9f67329475528a9ed56958388ac3c4eae4ab08d3da9c4d952b312d4681e63aa71235395e9d11a4d825e5b05a48978ee752354ea913a48d2fa2a2a82ae4f61398aa46a4aa50b1f091a763b0108ea354e578a74bc1dfa01acf69d5c92b4361e9b0a97a823a6f97a1e794a9fa1fb0f1238683d9bc6b95cbd3aa70be0f6af5390d7a8449ad0a0f2a92744e53a8acc42aaa9a885053b3b9c855a762a12995aae1e6b4ac1d4625c21a9b9794eb312e7d0f61df3b44a14244fd3a87e9d4f5599468d20e23f213c83bcae7b0ef259469155a55d246c778853babca310d87811e365d1e63e77a6c3eae4244933d8973e83da1c4b9f566a908dc54e983801a52e572269a4c62b1f42c6c1d27522642794d897c548e8973ca367d1de8da2b1f54a556eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0x20008011a000000000000000000000000, 0x2a23cee0200000000000000000000000) :=
  checkBlock 9 7 16 0x12e0a18ca8cd6044603235c9ec42c553677a7477822626a31210eea926cb215e9359a66022a407f3baa52797887a6d461524cd1623018682ce5b25146126995992aa91fc4a85d2553242877033a261b0f51a6e2aa504365f373a5361157c9ac0873ac34f644c08733c4ca350be443c362a9b3bd3a0a597a6d130a5979f42572f4dc552508789887091a747f3d8439d4998a94b2f28d370d07b4c889c3d36b380821f1935843e326b51c4cef2dc0b78aa1542b358ab409d92a8c48e8e4bdfe8787b24b0f4bcd6ad08acbc4c62a0f72f869fd5b372dc455521ac454d6953a4274d687086aa4f68a9fd5a1225751c935bcad3621a870d610ea997a6cb11259080cead2f9fe850ff92a4536e911a3fd3656817e56971369111aa990842a4c1c50a95a5d6209b7fa45152b5d2b75985487b4e94b4bd3657c8c42ba49d9d20ae9b2c6621254dcc63a87adddeed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0x20010011a000000000000000000000000, 0x2a2bcee0200000000000000000000000) :=
  checkBlock 9 7 18 0x8d8a30929edde4d89183d9fc9a51d45278f8779a4ab48a9c1dcfeb1968226b729ea26d091538ab4d844cee6d5bcb62b05057a662a1de579f41ecee97096d2e3e83a8c44e2a226772ccefa2882a1cfaa1589250869565e2469792a9c434ea22f252151b8fac51afd10a01ecff513ca9cb74a83c5669310708951a0f1f14b35936f1a89077ea9c09b338898b8f6f153bfd1a03588d598977ca0b5196a1412f1f96a2a24a977fbf562f5132098c5cf98f97d36598f11de0bb514d95149c3da8e3e1ec1e4f69978c14515324091afd0612f861408415fa6d4c92b155387f14e20a4b54659942858c83ba556f1503bd0a872ad4241c3e63f135194efd58ab413192c843abf53625a273298da14fd21c24b21236ff42a6d6603be632120ef59d8ea7909792bf54e23eb720a20f513bc23727262ef36a930553883bbd5612644a6c49c26cf73b1d692a70554daae42792152a29c1de62b7038a4d660e32d46877939de85057a8e3e7781c5272541d66167254683e63e83a4cfa53bf562053c8d374509d9574998a46951031508ac1c6b518fe77819e2a5507c97e3e7796c11fa2d24be14990d15153ac8d368507722b0729d461de4e63e412428ad2536fd568770797f83da5e3e77a6c0f72b09746ce31f4d830a250777aac3bd1225cee0893792e49c6e4e262ff47cef1de6d1df074a84b9d51aa70770d6a74690d08d498d63ac953610a9729c3d957373f849642869541fd1b1b7facc1df372ae3e8382ce363dcdc6f42abd22ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0x20040011a080000000000000000000000, 0x2a3bcee0200000000000000000000000) :=
  checkBlock 9 9 16 0x1fcb74b42c3d882c2d22af0579d65e0dea94a8589f40fa97378a93da565611b8fa5c0952252f1b8fa8caf2f82664993e5e28d5e7b3bc1c0f99c9f61e12e499ec3c83c91cf64cd2eff43e561fa10ba4c847cbf4f25f038a5d0a0d2851ed2a0e2851e52625417d2a8511a4292a7912a0f2959ca4b2742d132d1f28a83aa5c0973a8fa911f98c4b4f20ba750d2894297ebe3d892a5c1129742a54af1b8fa6c2be76049d652b2d8f810b2149ac44b4a69e63e3e9229b448224f32112107b92a466eaf2543a9252551222424a7946cdc5b429229b988b103bd455296a549111d4a93758a4caf83bbc0fe9154833a45361d48682c9d64a24d368d2b421e8d5483da45365d90810f2aa35527b2724b51a05f2aa5a8d4ba6d0e17212e7d0ba754da4442c7b3b8754b843a1526a92b60a1fc1da1c368671252da6f2f41c0fb1b2d8f643c7d0a46a4c4482dced1a972b562b3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0x20040011a004000000000000000000000, 0x2a3bcee0280000000000000000000000) :=
  checkBlock 9 9 19 0x22a55549ae0e0af3b944a98fa141edde01bd526b31c1d4624a79147230f1276792523aaa6467b092aa6769488698d4658c1d4e0873acbc0d6779786b0d68f9ec26725a8cbd0e5546d668d085c7e629188aa1d0a23e20e79519ac7f08e9ee464ae2a2571525f07359214763ea754a541059b9fcef5483dc548f88754a2ab30514284552a3a9ec1de4659a1d53250f9388753e8144ea871ad0a40546fd2a87f02a566872a9d48d1454c69e10f359ec8759a142167f7888702f9450e7510f599f5530d09bd14aa043acd53453ac0424a5991bbcce217212a28fc9424285b281f5df2182810d0e7529ec610529c7cff0a7929de670fd8fa8cbf2313725f512ae623f63e8ea1e23e854145c9310a9a8a1e66789d41df3b8e9524bcff78a9e467b0ea4951d7e9e2f93c83f64282d3c0852a63e5f3a905156b33e4ff5f1313c921495fa095a09a55241092aadfa4aa2a54c76369b10e0a39ccc6162728123aa92e428e3af97e890c7d4f12185bfc428289d4fa26f210f351989ec1732f28c5cc7d0e08742842a052a7911b9280fcf243c7d1ba5843d1642752f887d1c3fe571d10fa7ccc55c7cf72312f9b84acde6221e1a2148709293e5e4361e511fc1d4fe43aa65608151a5f3910f21051a1d2f9ca42fd087a2aa63f1503f63f25404f21e48551be53603aae4cf310b997c54f92161ae5e45546810ea216243313a8de5f3c9022a20a27951a6c1551da9aa4f6955382c6427d0ce4bc476727eae50e10e7d252928ab8ec7d213dc8dde0ef4aaac1bc6b4aa9c156817ea8e0e9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0x20040011a000000000000000000000000, 0x2a3bcee0284000000000000000000000) :=
  checkBlock 10 8 17 0x958ac7c7d48c09192a342364a5d90824e423faa60a07d3fa3e469529311a9758acc49848a354e4b81bd6643d5e6b42846a9c9716685958988d6a72cc12398a754eef0913a82728d2147e6f08d5994f0f358469ad1f3caa4f648c95a361bc773d83787377cb49d3582da463f8f82d95c43d1f299ed2ea906f0a69e44e4a2a9379ecd68fa9c3bcfa3583e92535bbd220fa5f23e77236750de6b548998d74f47c4b496c750f35a56ef3daad2a3d425a7d4aaa43d676092a4e729577a2a0559da344b51af54541bc47ceeab25ece95549ec1ad524689cc95de23e774b854a4d5e0a992a35668558c1c2343c6469b3e69e5983ea6c87ace021372f7782364ab18388712e495053aaa4b101626321cf2b9928ea8d38823f4925aef4d91f11f4da1c6b07799d367d3aaa4b10878e8878f9de1de2c60e4bd673b13654a1e4a32887020f5992954f2a70a72aaccea8d08e9e48a3a88acac1df39484c31f5581d63e791ad4e10f35cecb121e21f1512f92a6e3e77a1d7226cef077ae50e6508fd5672753ea74f641cef087a472b4945268b1f4d83c90e9d3eaa41ed2e24683ce41c60e48dde932a4fab110e0874bc952d2a838d147d07141caa975880d69b24c6a10f4192d148f9f552b342bf445443cd69512f43e5a8a89588acae1e7b4eae5360b66f09b4a91522b0d4c4f59d8f58280da35aa494a343f49b23a74f63f22a3588aaa48d3d9be572f034cae2a07b91a761b0f5380f2a94a9bd2f2bc15f2731cc421ea731846a9dfa0de8d012ba49bcaa34cb4a22566f43d5695549ac0a931a9d1b0d8383bc2c3590b085c94aa389eb2d24652cc6af3bac49b1ea1eab11ec51646358f69b96a36a9136089858fd4e29e5243a349092154891a6339858929e48387a9ac454ae775587749aa48d02acef394ba0f2706b55855cc455c8e4a97c2e5a152570ae9b1ec93216a78da5448d360f29b41e4e1f26b1f2988814d98c49662ab8581e50eb9102a77ea763ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0x20000011a000000000000000000000000, 0x2a7bcee0200000000000000000000000) :=
  checkBlock 9 9 17 0x25b010d62566f112ab80c1c1263fcbd5207b4ec8c1ed3b079082acfb2f78a229914a555e288853c1c99a3e23ea752bfd0b84896a3224b1f4e96223ea752d341ed3a53c1c528918f72524a14f2d9194b2f8fc0448d4e52bc63aad10b91a6225aa723a96aa64a4b622036cde6221426e167908796a3aa991a4c98847e9a6d1f55242ac56e0a915236a54998fa9c3c4f206da8aa52d4a88558a17235692d12d9b90b91a4c4b52278a9c093429e24da88ea4b496bc54f250849d65e0db1f53962ad113968a756c454b0509314e9512b012c55212b0b04ac2d0a89096a55522631f8284252b3185a4c11a8e9ed52b15bbd488824d0a7b119a2cae4612b9799403ed2e732f4853aff41429d3a1d52500eb59aa9ed4e1374549cbcf202acbe5b32a561f45c6bf4524b1d3da750e256872ac9311a4e9ed621394ea1d0515eb78cc8e3e838588a2d353a56c74264fa03dc7c932e43da9e5f554ec8e02fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0x20040450a000000000000000000000000, 0x2a2282f0200000000000000000000000) :=
  checkBlock 9 7 16 0x11215944cb5de4da448f821e722452128cf26b242ab77abc11a8748848a25463d94f4da0e1211229524ce445522897781ad1e8392b27048a545923e7207f9c9ec3aa547d3cbbd5e0495eb212cce4f959a7419c47c90bbcd62ba44f212e8702da1d3610e7d23dde6708f85887779369144848ce41d5222163f075244f6ef1dc9b43877a4546895582ae3e8381ec6bb59e43a8f655ce5de915784d875469a53959b0412655d7cb24ec47936632034934831cb42ae3e77a4424e599c86710f838ef85a3c7f0ce9b44cbc434af524d2042a751a599cc84d61deaf08955c7c8f4a895a3e7792b7890a0d66548a24245562ae16f951a9446c4dc3fbbd1f21495110a38f81a4f6751ad1e11f010d72178811e2d92d153b493c8950579ae3e1571f77a441dd2212148c7c35a3e4e07b57a444891143a75de5908788823eef929369d11b21a2847c863a09d9d8e487489e6720275471f26e72913c5f2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0x20040050a000000000000000000000000, 0x2a22c2f0200000000000000000000000) :=
  checkBlock 10 9 18 0x60a8c7b0f70715220e952755e4392b08708792a4512c151bbc2254627441cd73b11f7c835a45830b578958f72313af956a3c4e8a342cce23d5a2444ace92a642ad0a974accea2429b41c6094a24ee956a3c4888f56952ef9d8b312a7494656a3d1f095c854a13b455195aef948a30a55b92d08996a949d1294e4fd3eb0546ef41c95835c2dde3bd5a5b9213041ee529d2240e2853490730419d8290c3652449ad4a8f04ed533d35892c851e2163584acbf3312999c94f6a943ace1e8d1469492a234234954dadc24e7723e3ea50fe0da7709b2b8d29521e3e74aa5221128f06944a6c09b9593e4249c8d51a943d83dc7c48ba52f8383fcf69103d9e63e8683c8fd1b1ec91749d536a913680846955d2b39185282d9d552950895182672b259854a8f04ae3ec127ace1e9702755a48d7c4a9ec2b522245124b52aa32361eca38e8c13f6021e55a778f80918f9ae4f2d23afd09d05461e5ba09ad1f8e9ea50522a908fcad52e983843c348d8a90f94e9529089d3e9e4406221eb395487c9e55a879b9fc8aa4642d2323a1e55a5f4947e404f6089369e4244754b8f61d49144a541f47b4e85f3cb05151414b4e93cbe6371f4d854a6c87a340755493a7f4d92e1533743d1b2109b2351206f959641bcaa750ea3dc7c1d4f70f5495a8708d87f46cdd52e9598122a5a88f2485821d31512a9d0de1fd222955a3f9bd5c4acae48c4892344b04af2c848b044693a8713a953e89cc851d29a8acac18339948a395d124ac3cd6202a521e1f4ea235222969ac112da3854c862a3f647450579d5522029b0ea8960bd44f6471d8f89104ae46553a922a91453c922ad749ec25a572392d09154a5b41358445532b2b5d3070a6c8e521bd3a3c85f448ad748919f616122439f495060a1cfa48d2a9d1dc3049180a263e404256429109548cb408d3cb04a53e9130f35a8ddeab27625ca512fb1c7536046aad0f0f15a4b51b2159885a341a64242d46a5085c8cf2ad04ba9493ab51e1532323ac12949797848cf2ad01d4d6671ecf2a97fa6c8786b3f48799d2d90885a1e56cdd0eb395821e172b136ab2dcb325616745033a3cb3b195e699084ba6d46a51662de524d89cc8cf2ad808879ac24d5256cae0ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0x20000050a000040000000000000000000, 0x2a6282f0200000000000000000000000) :=
  checkBlock 10 8 18 0x12913b3cacca5090b04975488710e790959490e6f96a841128d5283da350142d661fe9754c3c2855e558ab52887c6456a1f0b07f93a2f012731f5982661611e7b4da440f719a588c9ec466971f47a0eaf27222f3d808933eab284accf210b5695f371271f4381571b599fc8721efd4649b02ac9b3ed3e320b3a2c9e730189821d5a52a3c5590f8c9fa4dc4c08955c9c13e5b0b3f4d624ca547c7d4648489a43394ad0f02735f469ae5e2cc1ff39425668d025f5559bfe72fd3aa1f1f0559ae3e599510b395c6c59c4d3613995abc9c9413aaccab7e8295129b8b88fce5f30123e2028f5295640450cad3625b0912d7ccf487884cae4a093809d5179e9e5670b7ab741018f9ed1e26546266af83844c4416444c3e22a52a51a24c28cce49616c148c216a326cc610b51c3c21e6b9593643e8a43e3a672b50f150ea1f58246410ea395abc2570f438eaa98abf44a5264d896851cb6167fce58257bd5422842568991a0e08728d12a18a96483a2aad04a9ec9b91bf42525952896c2d82f503e9667228d3248c83a4729304489234d96491a66aa21f0710b3787b4dc8cf202c9bca53ea8c7b08f9ee468aa0ead8cc05560f6ad14af53fc55855ce5ea11ead0ab9cbf6460931ecd6af7fc7d110ab03e9fd566f24e72043ca2559f5474f9184e656872ae22226af7fc5424ac144a9256855921519f4495470f10ead8ca2a7ac2dbaef012a754d9af1f4b91a113439271541c3ca5d4212d6ba5d0743dea234296678a83ac1d264bc1d4879499d36a17780f7238fa16202351c5f28f049c7cd6445de0793a9266b0ea21e7521e91045acc04f27b47b743765e37445502a377a0e244790fd3c885cdcdd7c9d51ea15784b8976bc7c83a3e80c8c45d238f84d926759589912744e7a23c2665e672468b9d6727980b7445d1f6e896c7d19047cd7396ec043a89bc65ae12735b76033d3c91509380a12dd46626f91216b84999cd75086f25a0ea484ce4691f5997a2e7911f80be5baf559843e727d03ca5c7f8ec7c42d364be268399c438972cd0712397a0e673c9130f6b34cc0447cfd3e8ae1ac93acd0f41cde12287a027991be487a0237939225ba23e7b2526f0de6b8380de793e92c8d1f32d37566f523e4760e8a8389248901f647393ca524c8f60221612b1f3dc74476030737428cfa50851a8652146a1449331548bbd56e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0x30000050a000000000000000000000000, 0x2a6282f0200040000000000000000000) :=
  checkBlock 9 7 16 0x42c085cf512c15183f51f230fd3aa22c15795a112a5069465fa950653489544a4426e464484452f35a5499839e40f2754c82454a6b4aabc4a5220ee993a8870bea308fcbe6e0fb5991a227944b0556ef04dbf52e41d5e1077e9ad095583f55e7908ad1cfeab4cb8411f95a3679578919dc8f05792c813c90b49acca32ad3244c8d95610f1f23655c9cfe23dc22b537397c849c2c4daac24e167e86923f0922556024e572f7e939709e50957a5485a95eadd0752780ce6d3ca4d66518899d408ec2e46839d4f207f3a9e5ba8f1ba1ecdd498fe7d2cd5e12eb312f4daac0ab34cf51d2e82529196cab9e9a4fa2ac6924cdaa30fd3c849d1d91a8d120fab30793eabd2699608af0b6a306b51a2613293067449ac49912a33ed3444c3052f291c92f848918ef51a4d324bc84a8c9144c743b9198393625c28d3685cdd0747844e2e859fd662ac59c2c4ccbf1709183a272f35b754a264186124c8848e4475099196e21323858fc40abcf28f132484243173d936794787911352a6c87599fc2562ae0f2748897c1d0b4782d89796e1211edd2ccf2814d9ad5af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0x20000050a000002000000000000000000, 0x12a6282f0200040000000000000000000) :=
  checkBlock 9 7 16 0x152d796a0af51074890a57ba4959050d75289db5c9154cb51a0fa890d625a8d44aa4a55095eef1139c835d4a9b0fab33f81b512a97791907d388519ec6b77a94244d609a4acda874483d99c438d6d759aa4de2a4b307b6b9fc95cbd2e05b23cd6670ef89b5c359de44ca36b8d759aa42ce0a51883a266b9786bc14a347b051a41d1306728d1a0cf1d0ce51a35526f0ea52a3c95828d1aa9448969cd4aef50bc4256a929494a865a142b3829fa07546c8c4b512f50953c88d16e9b04d9e552579ee47057790503ba6cef48a841d54225dfe1232b12b4bb5c35e4a19479849d499918919d43da449782aa4af748919d4599531d244d7048c15528d1fa1058d8ed5238a5c3c83cbf44d89b749de915b9050979bbd4e916eef54a85c21fa993043c982a11c277c7447870c243cbf52a10570bf41e5faa123566609d4779c2916ec7c11374acd520d7082c6e3e6b9dc16cde3facd52e94b81365d4891eb7082a44ba3aaa47d1137e8e92360ea4d0d791a225d749bd52e10679585d1058e91d7e99c0e70508726d12e12ecb55252bbcc15084e5660f67d77a64c16ec542526f3fc8f50919035d5248cb5128aa8415f4996850c762b057782cdfaa90f912b7eacca34c823eef919b4b33d55305032848a8ddf2d4483cbf5667ca85c24ac3bd2242a94284a57a9f2b36e87ace4910855794a050c8cf2a94dcac3763a0678290f370879babc6f132ff95acc5492f0a194835cf63aa9449ba19c51a654a57bbde30b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0x20000050a000000000000000000000000, 0x12a6282f0200042000000000000000000) :=
  checkBlock 10 9 16 0x1226bba55252a5cef0675489c922a913248ab5d20fa99294245d2ad0914d95a47cf72d0f6af77aac156ef57855a44af2428f26d5add109748f56e9de246ef182dd8e860bd4f98783d5bb090c150adcb321e43c5ba1ef5779fe08d91c2455895d46470d74aa4ea028cab93a95baf9123509ba48d56ef04dade5a1df23558f223c5496e47c95133bd42e9488f53e43bce991a343fd5259874c8d36971f22533711d51bbdea74a85ae142286266bb8429e8e99e5a28c3386748a6c519411114396f2d2eaa5c2021caaa148b85560fb4f06128d220919ccbd1160932ab6ebbc1ae651116bcb552070c34ca96aa5560ef48933470a39599cd701bea34770a231b10da394d0ef5b9f50d2b9320d7709be3723077b855228c7c974ef488236e137aa5af2d50ba62a8914214305598b342423e12f96e847e469b08f3c82563f2313d8fbe542af091c14dd7e846c15521055791d3cbf43f50ea950acdc23740be4b1054cb055e11e7fc8cab4dcade22842932b909230503ecae42050a3e565f8289ea6dfe0af2ad3254cf63af10615683866f05095c760aaf50957151153c69254556dd07acacde20a4151ea15b8a114305252f15782850f2f55b05de0f92ce0a1eaa955b844755615aab52bbc11ead8c821d5b373fc52bd5660ada4c85def10910ef8ea3c9b529661499ecb4849091ff1959bc42ae3aef56b74fe156028cab96c7d22a56ebe4152876b826e6ea91662a50ed75095612b42a9423d464db05baf5050c8d2d5492b051a8522ab0e155b762a152790dd87b041b54615d421238ea848d5494a6708d54942d78884b51aa92943aaad0f3740a133cb672c17abbc8482966f2943d1d7a821e8726accab09b94cbc10ec147a8e5616e14b2b7aca45580f2752caa67b1d77bc5130b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0x20100090a000000000000000000000000, 0x2a2286f0200000000000000000000000) :=
  checkBlock 8 8 15 0x1fe6d59b060a54a343bd4628d8222ea37a8ff11a7fc94ef82a9410f3d9367921e89be5fa43c12b98c3dfefd48e0a2a40f2997ebfd231095097224eb9265fa49c7f87f9ed332374c151a14d3ca6448cc192891983253ac74494fdad8919fe794dbe443513b581ed1a85919097fc155a3fc3d5fe28c2a51aad3063a7c9ac60891c744864aff56a1a52a6e660ff4cd45090ff4cba44ad42f51054c896c1582a508f6090f0ef9cc4ca392884a341bea26d2443be46e93060aad94a9c45d5207d54a8c3b847a8d831d52c0426d324943a54eff089cad32928b35cc141e54e29d42f9074bfd1d4c87fcad525c85ca5e0a8d7e895a349b20e28e3aa97a847c7408f4d899a89b60a45d2b20a51d463b2541d4ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0x20001090a000000000000000000000000, 0x2b2286f0200000000000000000000000) :=
  checkBlock 8 8 14 0x36ac5dea18aa74084a567aa78880f27b4ca12a7024cf71f84ac446850847d2e7b36c55629574c148f807b8ed2e3e899953a2e50a10aa711f32837a9d0a9d5082561731454a325c2028f28c974eae401be96792fcc6168084a9bc4ad4689a862aa78785c932b305ca4e5a8b824e6f98be6168a8b3222990f21112acb67ab94685523e11f98cf4f64752e794aa9e0afd16628d520f28f21442ba5621013c91aa708aced2b58c1c023cde794ec2e628a84b94e6f254a354bf61e0978dac60a06f439472d1d2b309351849c55d20f925e5ae958cdc2756251a54ef0932d84e9e4254a32f92f0f7e91f74a9d42f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0x20000090a000000000000000000000000, 0x2b2386f0200000000000000000000000) :=
  checkBlock 10 9 18 0x126a323c46952b1136162a354a94274a54dbe41631b4698228df25482554e0f92ea748d588b18da3c52b061618214ac185a527c9bc2353a13946a8c24e9717a88b110e8db06167ec7c8391b8b8a54d9fa0734aa9c13af92966e47636b185a3e5aa12762a62a295f21371711753842a854b0b0a58ba8e4a3e4294a78e8a5275f29728410ea17c94b0b2a44e895859520ff4ba6d0b52c95820a99dc760e0b385a2ea70a9a5885acc4c4eaa94e80733acc61679047cc4ea9553846cc4872a5b31d7ec3c236a21f30b50825e5a8d588136a133b652d528b11630914e9b5185252e850799683ccb5622c429d0aa56ca348f9fe9b11f0b8d85087953c7c4a94ad9136042c94df3710a255271f43d4e09b50a148f52c2d8305051c75ea04ab054f117e84291588a4cc10212c1479d616ad11e12a6d2b622b12122455a5290a08596a940da7b96a56220f6957e836a944949eab61635a442892b84a548560a9c05b7ecc496ab42b62210f4acc5fa849ec2652a569eac15382544abf4ad3da461317f9cc264f72360a9cb18f84acc41bc9191e95172ad53b061679828c109cc2e4af544443e2210f98c763efd027a7b91a9d3247c1b56331848424db2d262b12572988805b4a9e67a5347fc7cf6a77e983054684150aa726c11558ab49d3d616958fd4989196c274a5609330b53849a644eb04fd1093f4eaad4d99c414274a537a4c215624b95882a953645452a46246ad0e6a760c15111155394a29582f585a3c53888bf4ad3d419d6253c145892e5627536a350bbc12353bfd5a08553d05fa7a811b4ca35fefd162f54b8ef12a11ea7a086cd05fe29df2fd0a90a74a442ac51b2d8b9f2f5508951fa0e28f4683dca5669309e92d23468509bc7f59b6447d8225c1ff453a932a17e9372cc1ee471f4a44f5fefd1363db641ff1b28cb621566a146848d232d2340ff3ca6cda263094689393813731919e4a1778305272d0e61edff317ec7c226ef3f4de3bd4315023e772726cda2129748d1a49d257eb652a1de850fd3be2a950d6911363e477c8e920d29123cda0f7374c89113677c8c77bfe3e7907fa3e6b2381bcb64dcb64609bcf4ef3ccb4fd3da355aa70973f8237517a91e41468938f80c2953784dcfa1ed5a6f77d45198a83bcf66d0ef4a88f50ab4f5097309663bcda0ee6d0ad98bfc3fcf7238fa36120da3e9bc4bc9d1921207b539423e955099189ecad2e8d6cac60ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0x20008110a000000000000000000000000, 0x2a228ef0200000000000000000000000) :=
  checkBlock 9 8 18 0x16252c6428d4a58a343b51a5b886ac4e99c9d42dca53fab6918d8ed07693a514bac447505ad91d8c8416367540458a0b1911dada2a889952f07b4ea5cfe4449dbb4a693d8da5e4851960c151aa5039a85823d8977695b45446c6c82b054ab795a3c4161e3fc12b4755a0b0f3d86ea0aab12aa54c886cbc1233da5f0d76aa5d25188086d0daa1929ac0ce518ea02a31015286b97821cdaed414852944367621eed6ea764a41622b94788897c256362ac4aa95327f1da10eed03aa1e7248b75055c880a8d4a8f9b8dd07b529ba3748e8699c132ab6e94b1b044a7436a854a37436a94ab1ba06ebfd134d529729d889ac4c8495da8f4457250823d26ed5b9e4406220aeab2953295049adca98281c50a4352e1fe3f9d556a976ba6569b07726c10f1d43d4274b048d9823061e95828974e8284ef51046bc65ea311b26d329dadc408975b91ac107ca16361532f519821dc4d8ff8d897609f421e7fce536a15bc543e94224d828d89788d609325b8e9223061f05528436369b03ec6d364ba94a124e544674d821a7f3b8754d99c9d55a644741dd572726e5ea322249d4610593cbcff46556c16ec4c588aacbd32058c64cf4f23e22105958f64d95409b479564e21e6754a640ceab35a0a10a5f43c3da755311050cae4226e261bd0f227098a87b0f610d1e5d26c10d1e879ce0ab7528828854ec44e9093428b14e8436575125e55244154be37a15d2a90a54d84164aa526ce92a86f43cce24482a147d60addda0ab97a6425f055093a244e2c123c24cf6274a543e222ac9d60c6424cf21e4930861e5272f4c90520aa50f255a749988a6dbab3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0x20010110a000000000000000000000000, 0x2a2a8ef0200000000000000000000000) :=
  checkBlock 8 6 15 0x1131e2f54351a58bfc214f546bb41671b82a220fa8d25cab76812f0547a356210aed6082a5db053c4092cbd26b323c9b8289b50a144d84dc8dda136ff7a85b855b05237fa6c8f82a34cf2b0b14795659844c9b46aadfe227317ea1a12ea909b3f63e59aadda1fe12ea976c8c7e8989eaff468b347cc176aacf19ca0a07ac4e8258bf50d0c18fa2a11ba2bd61a2268d11ba0d1425e827d7ec1412e9b2cd565b88d11a4bc140c27b19d3659aad52ed959d40e29b136a70ee1c5367b0a74ca5c2266b508338675b946714db041565d2a69a3ea560a29ca91528d2cc29dfe2ce6eab1562ae4a8a8a70ff4d966ab2349754853c9cb7086ca5368d60c15da91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0x820040110a000000000000000000000000, 0x2a3a8ef0200000000000000000000000) :=
  checkBlock 9 8 16 0x2172541c41d1a1cd1e2944aae4ea37453c1c52add23590b1839f44d8a529dba598b308facc9b82c956e23c152ab4d8ab53c942b8dd5396e47cae222349b255fa2a40d654a3676a70f58eac49583852b743c64a95adc2c49592bf414e8d5494a29d2a29d6307a89547e848b746ea353620e8d5895610585a3d1106ea16229b26eb7528ab2342ad36fd2dc2c54f071e2162a783957515499c8292355826f256ea3c47d1afd22224f116ea9d075c96e0e68f1057e85cc14f546a9d6279097d7dba137391669481ad1b293d91e55cac94957258882e5372b47c4baccf97e82354a5ca3c97047994a52147b9da9c25d7253a5411a6b18c7b47966b183a740ca8d4392e0879287aa1d3add06b95a1a8fa3536112850878a8449e48742a5c47cf243a356e090c7d1e0b99c9ad232431f4da0e8d03da3c4e63e9b27a5d4a1ec2350e3c82054b2521a274a535cad1f3da6d5612106b289ec8121d36dd03aa160a4d88543a5c4887b4eaad660215bb079d9acab25e0d67b5586b06b42c15ba2572f494f29b3f54ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0x20040110a000000000000000000000000, 0x802a3a8ef0200000000000000000000000) :=
  checkBlock 10 8 17 0x12f04ea1e6eab20e49572f12362230729d1a1261ea9d2357255a1c6b28cff4db742e5364a54e30449572790513dac52e2342aaa5e225c06f60a7616b31279da9dba08152912c155855a6c52a3c88891a35627916246824f41a796e6d528ab235531b0974d84ba6d4e12e8f26c8552972c1828949469b29c0d70728d52484918dea352bc429d0a0f2854e94a05cb04a3afa6c5282053ac159c2ca2dd0294feb349816685a797d360f29b1830b4790b0fd46a9c85a3c54a469b10a10b217ac9459ade5e246fd0c191a6cb77fc144689d1057ea6dfeab33cac6e8c15592e12f5cb751e0f31b2dcab4d821b218db74ab5984aae4166fd4e8b360a5c2563e0878591b1f60aac4357283bc45284da1c46e4e4da944dacd1e2960e2432760b767212f072cc0f6954d966ab035c1d5241d4af1090a950a5c84eaccb960b7452972136a97e84ba94a91e56e11a6e95686a6c5cace362168f2cd8305959d428e0e1829da9443ae536538496a210eb92a4b17e9ec21ca37e89d294a49f536c14b8f51fb2b2cc24e85c94a760c7c1371f6082750ec128e4a49cfd53c8d561fa9b29cb305b9d53653966b90a392a95e21ac1bcd64ba3c4ad078d835c1c9b33a8c4d84b94b5f4784d92d46b91464d94e0814d9b4755c91ac16ec7421cee51929538a924a791155188d49b052e0b94da3c3984a9e536182a553d54b30b33f91e23ca7939fe25cc1236530d24a1ac8dadd2726d821417fa4ec146e531f15211f1b5292e598b309b29cdb1b17292c2d822dc5ba5c10d5bb053653a36532b82895082c9d4e5984154e4dc9c8d0a392a0b0b8fb05562dc29cd70720e5b99c83a4a79788a0a9426e750f29d25d722a3055294e0f32f2545994a36c16368f092a9493a9e5f070a59286383847a94ce11eb93c87d1029b2948d42e3614af91c4528a59ca565588f85937254ea8c43840c950551813a63379ad1b53882a9d56146559ad1a0a32ae4b1f172b3859050f337474414ce3dcac2064a429258293c2057259a3c416a2ff4db05ba91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0x20100110a000000000000000000000000, 0x2a7a8ef0200000000000000000000000) :=
  checkBlock 9 9 17 0x2a44ad1da28474dab70b78eae4a97a887adcfd82a34475721664b4cb744065e8b87f10f928976ec4c08f2ccdb1d92c15320a14dc4c47967055ba942953214182a944663add929218382ce570521c41df21672b82a84b97e88ea94dd089c5c59c8d4a295bb251f30708f5b94e598b32270550972fda89542273141dfa16e8510aa92e414ea99885bc751283a35ea234fd0a7978899d5fa51a6428e3ab96e885cac101859f48d97850a356e83bd525095cbd324bd4644d6f1d09997a264660e1371d42d46dd52885a3c4c96e83c8426e1e3e60e1318ecbdfa6b06ec3d669ba1c24d0b4c859bd56e2cc919672b7ec16c64bc4354e43d6623b314351a3e859c142169a82a35425cbf441d1a3e85b9fa8d8ea0a08d51cbd2541d5247572f524a2347eacc1ff133aaad321471d5cb7408d8ecad1e10787a3cd637454936992de261361bcab89cbc2732985898cbe3af5040a363a85b754644c5592397c948988f4764b0f82a96a267085cae5e13187be448cd2b90ea0b389c152587a64216623e814f2395c15728d7e88510746ae5ea23aa724a23495bf49b33a0226d2210a9b1f2fd59a6492ae5ba79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0x20000110a000000000000000000000000, 0x2b7a8ef0200000000000000000000000) :=
  checkBlock 10 8 18 0x2147ea8c4963a87c147fa3e47e0a51aac8d91b4787924b058583aa3d0f4d867053c8e630f7eacc3f53680842a04929e43f63ea35387ea047ea22929e40fa759c92280a1f1359a742464a20b0f7e840a64fd5590526c43d36990ce19e1efd59a844c94182846e0a8f08f9da8cab0ab29d32237054781dd568dc7c35a368f5198c558991230523e367f93898d5421337aa91f51c9511859110758d86709e7fc6d33132370528d36a50b78d82de3e9b14a14a37cbc5f19e5629a5d09d95ac436adcc13aa3e1614a58a3c51a6cb77c898a7429e567b12f8991d09d80c2e3ea307fbf49b8e8475029b52b042a62642d8337558254a77ecc5071825b855b04b785897b05fea52621664bcbd6e09d92acc2354eff45dfa83ac48f8a54d823e4b4e91f468b329ea758cc5157e8a8c7d6e2631f058a3cd653cee0e26ca1047acdfa1134d9faab41d029d0818988f26d6e85a95831d050adc2763e0fa9b8eb0672f9878a50a547c9424d6647c59aa49b52c6c2ce4227aa5848aab705da0847adc9b52b044793d8d89b5b88593685608a70a75351a29cde55a944f636126a15bacc4850ac19780de858da9490b05fe6729a24c9b1368f8d850a949b06f97acc975b8a09b5827504b97d6e24d6254814eb18d88dcad6f4d4698225c97a3eb7037a3e4a25e8d5b99c53847ace2e1fdff1b08fadd1e49936c152c7485886c8541608b4c2c4f50a4badc5b88f8eb064b0f82882be40eab98ea0a8f11f4788fc754606752c760e0b92960e035aacaaa151c740ab2f51c16a28d14a29656899820a547ace1e1430f06091e5e932960a23651cddf21d406b5ca063ac17fa6c14b1f1055c84e9954b0f2028ec6d1e203370a58ea571f5189b1728728c09395a864a23c499b63b0560c2c8bbf5baf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0x20040410b000000000000000000000000, 0x2a229ef0200000000000000000000000) :=
  checkBlock 9 8 18 0x15f2143453855d663b5506b13b4792275204873c857a1c438d6ab448359d5732509712590a46b25cc142b40ad329164aa383886a3c0f35b37a1e91097a0a6f4dc771b10737aad4e6315a0875692325173055181466b9c9ff1f41d567108fa1e4a41435a254647c83a8c23b0735a368f56887558ad13ab95988f102ad0ea1666b0d64ea1e4ab9a888f03cc6c839ad1ead25c20a8f3ca8cab93a341233b4150a2149112b42c3c043c44c30f42d256614e35a155a091879ac1059899d0aa70539564a0a734903311ad0aad3c84348f929549788787cac23881518f2a71feab4484ccd72f28c0d741af9fe6306b49d5b3b13a3689d56a1c438873d8912055b151518e90f44821e1e6b28d3af51254989348a1e14f414455b055ca6c48c214d64ee230f10f4d887c152240a9c1ad0a4862aad3483ec3c2451f1f23e1ad3643946ad06b4d80e675b4c9487c15221029b08e8f56a9cf221c8d09143c7c2447aa8e3eab036c365e8f88510a9318c1ce3e4bc91479d4f211e8151a9d1215a87126a310556846a1c48a1ea30e6ad8fa3c2755a8788797c4ea1e569b043dea6d27536b3056a572f43e767a8358b649c95153a849a460aa75cc2c10533885c9521489acf211e0b6878a84bcf73943dea6722a9144848ce421cb21d515489468955821ccea312128e2a0f6790f68992a0e915790f4e487a6c216729d03a9ee3e08f2ac9423cea33bd4f243d468920a24b0b0d7213c83cc84a344890cec3c9d49b242ab9ca454e12553c440a325444aa11f11484d3491112c8a748ce55a043ce61ef509baf84bdea2da74ad438f51473395a8751c542225d4d94e14f4156c1572ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0x20040410a000000000000000000000000, 0x2a229ef1200000000000000000000000) :=
  checkBlock 10 9 18 0x1e51e7509b8d939070c9cd7074788151a4483828d232d7787525a3bd469144aac0d31b488839ac0ea4992cf31b478839bc1227983b842429155bbd46af0e12344c64b113c92a234114f64091a6704365f0770c3c0ab0797a42754289106b1ec7e7921444a923cc8420e753ca551e13667091448893dc1d5608ac1d12e104499e22ef028bbce10f2759c86b0a73dc1e1e85022b07879cf3b35844642ef0892227913e0ee13d80f6793f8499e5c3393e6368f57870847a3488b8643393e56624f3923e112e12fc1c28e499cbbc122ab3591e445154348f70819d127b2ac8aa4a9177abc3850a20ee1449021c28d0e17a870a361a47a2481338890953cb84818088d20522a751a747783bd26578714a9ae0e11a59222691de1073bd129ca444ee0e77a765e11f9ca1f25909ac9ca5505478478276768d2c9373904b6b32b889a4275de4ed1a24f2b21eef18e22234ef839aca4c150a0d68508f489c44e65a0d72b41e762bc43d3685a76021442d98c85936f1338319ac8f3bc3bd5eab48a248d87755848c6e1604ea450faf98c37aae0e4dbe546a50ef3c81318abbd0e095c3e5f157099d3a04b9c53a798384ec85c3c914ec94878539366d48826e4f1d788489b63688cf40d267102911e2488f21e6367521e8d4d8792448a9e275234e15394a3bc8790f929c2889e48790f88a1d3b2f11b48c151e3d418503153c41f53a3c88f11e81088c55024eb850525c3c07995a1d3a0c6895292b1074acdb1513607943a6e561272b83a75c2102f50fa14e8108f43a24db1512326224ce19ccbe2a10e49c54a588a75de670874b81accb25414ba049c2ccb2540a4546b911b80a0a27a988ec92c45019083be22670ef28abc57c540d69b4a84ee8a55ba95e42cef2629b21c5160287a3caf3489d88f3594e554c64a20a8ea3e22065a2c944c54597c85114e849e8b2112728828e0e6b29e8a98c95e279a48474c32711e21c8f4e821e8a9d7791a591218e84a9ad4643838a148f2544ed1b4790e1054e8d9386b5151d13b4aa4e3acc41aebf254d829e4b454451d779e48ea4aa0863242ab21c4951daf9e51a21457e4725445362749109d4394d53964438ea8f7799c2ad2252a8b019c88d84ea0253a8e4e07598a14a3245373923a0af83c9e4af17c8751029b1364141dd4e8d21c7615465115a0c14ce911458e843cd63fd7c9794623d0e3cd464af10ea1ac8a9d65e51842d1e11e754dc95110ef3284dc9420cbceb1543a7572ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x30000410a000000000000000000000000, 0x2a629ef0200000000000000000000000) :=
  checkBlock 9 8 16 0x15d0747cf6479e48d8444d66f0959bcd648d264b1d4f2af2ac21d138a8e20eb3d0934a87b22eb329ceb393ca7411ea797809b8bcf4f2a706789955093c7eab393caccea13b13226b329caf28e2a0864723c979238dabcab4aa64479462245388b9ec1d65eaf28cf2fd7082bc8d9bc93392253a09d51c2d1d52982f5014e79aa9d6720a79e9d61626c4244cc669aad1ea8490d95c2d0752814e369d5274c9fc568899d5329b095c9ceac18ebc41369d529329184ea441fd22a55682129589b849b0753c826e9b0952ab4479662ac4ac7b3aacdc20479b62a750915594a7f24d36999788f059c6451a6c93a332d5292a9d13a166990599267244a75c315888b312b11264275331960b9c5685391b3aa645581ae0f4589883aad46a54881c2af518f31b1561566551c1c11983d16260a9d160e9908957aad46a5059a3e3683bd53af9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0x220000410a000000000000000000000000, 0x12a629ef0200000000000000000000000) :=
  checkBlock 9 8 18 0x99127230479e52d98c3d4e55c7cb30f220b495093a1264eacc156919672f33926a74c853c8c53c3d732b2622742951e598a353cdc0a72266f555193d21ca392a44283259e90e07947c942464a42a8d4e444488913c90e11f372471f51c953aad9680295425cc14ea518a12963e8f92a4425a8f166ff47e4a20492a9d460369d66e53a3f2582ab6121237fab421e7fcc55ab302751eb304ca8e8ea7878ff07f9d4a791cc55b1f7ebe48a91f7e98208aa9ccf2f05cc7dc2fd10997824e133d5063ec195915053a54f214f4928d120f2449d572c18e8accb48acac1132d52a0b2502860b3192b0408f8f9e4b94554efd87bd456856cb5320aac5d1e5d43d4a0f546d041fd5a51a942955a4ca9e56085988878793ad56569910af97e90d0b329d0a994745cbd582f10276625cb84ff8aa0a0a1849bc87078c8d4a67055c254a8a91514309828425564cc550570a45464848fc25152564544f62a6784c155a11a8ea841be124e92105d474df090ea0d66f84c1522a5052a3e328aa6429e0a469154c93a24447612890f587a569d52a8c19c23cdb05296128a8ff11a26f0947936674b4fe25b1945428e3a14a6782c254e4eab64a48414b214e9471433784a8c9925e2434d5299c246595394a455320a137cac53895cb64655d1d471d0994e8a54544c843c84b29d5c870c8422a9925ae1a3a566753c3c18c872ae1223a8f9683ca648d115424ce590739d86f84a3d4e0ab84a053aad888f1125538ff8a91978a6433a2a13289213155089d4544b64a2468726662a328e28e674ca76a78784288147a9d5b1127a4bd5647972484284de8523e50a76910df0f212ad53c1582ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0x4020000410a000000000000000000000000, 0x212a629ef0200000000000000000000000) :=
  checkBlock 9 8 16 0x2e4112c128d029b0ee23c55a655e475134155a2cc13aab3f96649c4c4ae37058c823a6d3fa640914cbfd26b328c0d747444fead4db9cfd1720eb390af989fe7f24dce1bc17248d4e49a8cda990a78492d1233aa9d5a1ce14e9b9c91f969b5332f048d26564e65f078e8274ad53cbc4484ec248ea2502a31725093a0854dae4a1274ce2129d56a1c2849d2c8a7274a156aac0609ed2b2cae6aa2e5fe2e40b2875ca74930ab958a30cea787bf66221e87050a9c9351cb44ad0eaf8ea6622212b91faaf2220df5533ab4848fd57a4cc107505b98a64ce126a384812b48d0b4f33c3cad889231234bccead4ac95abdfa2b41ed19a79fe9904ca16222b5feb925f0960a9e0aef01466137a74921d48e84bea25d42a849d44847c1c49a8d7212aaf21ea70fa9d048ea35b49c7448d3a09d48cb5565085b2754e06d5ca131d244a386b48a744892d13267a8840d2d42a751cbc147314c8a75089ba5eb90dea74e850abc5384ecc57210a43abd426795897cb44ad5f238e92d0a34c84c9214399d729d033a149d98a9e1f112564ae22a08ab09155a56a797c1dde2744e835a45dea309599c8da24da3bd3a990913d83aa54a3147398d8a109d4790f4a89d50c45deaf035a74a188acdce0eaa703aa9c3d91eb330a74951560af9cacd260b685538479665399c754ea6444e5e838a329c9799e5626451a141ed468992b44d0e9d87ae5fae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0x20000410a000000000000000000000000, 0x4212a629ef0200000000000000000000000) :=
  checkBlock 10 8 18 0x52889cbc95c1dc27fbd448d2f7094aef08f51923929827086b070cbe2677a8cc12b61212e1c29328cad35c4c478ab8c9c2b388b9c204a12ad5a15b1924a42a6d0724a8891124a42ab67ab33c8386730744423325558754dab62638412652abcd64dc4c8f1c214a6b8795a47c1d46f91213a888cbe568b80a899e62793a94aad1179c89dc255a8e82454aad476324dc941e633111179c8414f619d374f87826cf32316c16d364e89b8291f4f56bf5f210a990ad07fc9cda9929a558599e5328d9292b0ff43cf32510f92c9ceb1d04c4f2755690f7e82b633232d72792be5e23f447851c750546882b04a34d9fa475177099c4144164a8f26ea27088bb85fa609d5ea08ea4cea7b2461267543cf60e63daad2d24e56951595593b0a5416468e9eeb61bc429cc1e64693028d3323a59265b067468a549856a34993a9ec4c848c158256aaeaa591264850a4e8879ecce0cf11173057e8630c711173051114e92ae1518429644a92305609ac3c63a4743c63a84cbd0f51882c242650a8299e2206743d0b1104c9732387c15fa132851ea12afd879230560cc44891d0e148a3b3b378296233b8783cc8c978e14164675242223213c92aad056c46770f3da3dde16609b939d426e4f25444f22b60a43c57907709ec9b51be48e9054751a1056099c754d84e9074be1ea370bd4528879ff3d4bcd645c1720ff3699d3351928425034d56835c9c9b60c744c8ff56be4f24bc4ca9b253d426e1ef951bc4878305230520b1923a82c3cd614a4bdc27fd2c7891908ea64f2f13048a828e1414c19093b231e241dc282c3cf641411a6791a1ea312582b0443d466b4dbbe66a70b39182e4f3234154e0f2951329d28422f394c9230938ba47394eacc0933dc8d179c9232469395a9cea11e2967b4ad4f2387889a0b1b12513a53a8d058d882a642be3aa30754e9fead55c9c28e3646c51a953b191058db84092cc526799c882a9d420e19e95992ce53a10b4b20aa787848e4b31043c8e4ab90ab9e93182a9d5afd7c8f911b414ea8f046d272182a2e8ea34fd1053a81d65f21838142a73acbdfae17a8255231902454a289642e4a5afa4ca75192d56c2452812b1995a64a5578c12b46081393c9ed2b989d5fa9953909132c13f452a7556ff084a94af3d884a8caf2865621248a8cad04255a7543e432508ca4e5656bf40915c9ac7bb581ee1e95cc6460f53acac917fb054f0512d8eb85df1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0x20041010a000000000000000000000000, 0x2a22def0200000000000000000000000) :=
  checkBlock 9 8 16 0x2460339052e729daa89595c451f25a085a3d722554f55958a2ce63efd14e4be8a14e51a75ea48c549625b94f2b7e811e859ca74958892f25e58cee3b07043ae53a03da9dfa0f70d74aa4b93a87907b5390a3f485438444cea751aa43a8fd43ae4778fd41e561fa558eac68a1627b28c1edfa3f5525c9d52a2432b4344a82751f4977c442e4a7aa9558fbf411f5ca7562079549ac21ab135cad464ec23aa321ab19d9bc958869ee472f53c1e1e8d08574853a4d524a8fd13342aa4b12e425622519115c9d3233c874ac4b91d23a5524d86d3ca5b230da25a8d9ed52b346895ba4257157794e12f59ba48546aa4794882e4a995c448fbf477c561f05166162fd8f915488f510e589ea9d80874c1c74a0e8e8e91013da9cb337d3c20f1d4042cc9b9bd1ca7a7a3c5985ca3d362ce668382a3078ea027b26e9b53cbc2cdfa0eea9092b114b7ea9cf64b418552405729d0eae94dc7e4616f1f0e94d96653aa60a12f28c839473b5396c2dd1e13a8f08f46ac49528d4e7b1294aa46255ea868a38955bce63e9b87a5c1dee99689b10f44a8dea09b95bf4091969ed1595ba60a20f1112395a1e77c142260e59bd51a1de871fa1de539672b828ca41c2cdd2a97aa35624840f2a72ce6e6712f0708399e2a29cf254bf47a87aa2b0f2bd12048c54923cce483a25dea34e87ec1c09d35c3cf222a549addea33a40d6a33c8795480d6a383a3e797ec043581acf27106f2bcd6a383851c850526e838ef57c55d28da452aab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0x20401010a000000000000000000000000, 0x2a62def0200000000000000000000000) :=
  checkBlock 9 8 16 0x5cbf5628d08fbf51e9d112172b1166fd4ec042168d53828df25d4e853c4c14674a25530d0a90899494e8542c9ca74cf159585895e8505792e57070955490a58adc29d52067a3c347d09354c6e2ae93a85bbbc51a74b101f3152ea74749154e91aa79c828d3b1511551ca4f98e99e5aa10a7468505fb2f050a066f074e822546a9083ac6428d1622632f41d1a166fd051a0653074e99d2d9588399c1ae5e83a8e3a22412ea337aa4448a3548f223a797ea543d9559b85065f392a5fa22422683073e5469d80aac5892d12d8fcc5529082e63f1b3a5662e424aa5218ec144a91d2ac40c541ad56f92e53a3e48e9137ca2a4ba042862a52e166f5389d2265384e94f392e50315978113478acbd6e45c2c416f478ec7d2a08f8fc2c8fa5c7b53cc4538a108750aad3a4a853a26671ec53abcb754829ccb515cc55fa4cc0df1553a672f0519aca70a33583d9bd2e9d8acec0d71597cac2851247d1a484809ec80a8d2a12a7b25c224aea323aef012a5da98f4f620359202284ce81519ac4e4206a67b1e8ce4bd1aa74eaae0f0f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0x20001010a000000000000000000000000, 0x2e62def0200000000000000000000000) :=
  checkBlock 10 9 18 0x6b1478ea862623c26e8fa5d1eb1055a666f138d86b0a908153cbccf110a740835a043eac41ad02a7338af48a8c58a5e2244ac3e220f6a71f53220495102285131111307095224d7010fa5091283a4546ab7782acfa47bbd2b44c1ec8f9eacd0f01f5430f14f55cbe262ac1b4d6a123c1ad572f77936a312228424d2a255628f95a271b10e226421529b2ce6e2670f4a84ca3ca925eb38087b14208735cac7b5799c4c91254c05df117381ed1e431fc2ae264da8c212758a915958a94da271b2425160259c461a9d01215894e9991bbe5e888548b384ac450877c254e917480a754c76469923e10950c750f58add110a98da22465135b8264a95bc752611b8acad62e701532b3fc5522e94ac14162795396e15e2172b097979d27553c8c21695a9e46b15083f9238594f2f2620b92ccc6462627550c7e0a23eaf05b4b8264ea795480f6839663e794557248c28cb715091c1482c7cbf0b50a9c22b13518f912eb947885be4971ec2a61a95a0e6f1754eb1878214eaa92e419e0a0749e533233a823b230798ec149a30964093549e646754b63ea7029d1f1faa86f24e0a2e40ea3f8fa9e4612b8296425699829427559c2c87a3a4c5071321325b1ed4e38c8cea14e14e798fc8c23d7289883d154f0f42889aa4e908f95847a657221e7b1bd4f231422e63a9382ac51a0df15242454544f257c7e0a9302bd4247e0a7736855abd52236975cac44988f1ed4e2a5620f67946d2e07947c7c42cf2a741d422422a61679091a3cf24c8a754abc162859b53215f15085d56631f54c760a7503ca9ea28d96222a22b2f49e0e6b29c1e54f2355c0404b3ca3d5e1531512341cf27580830c7d1512e2bcf30102468f8597c971ecf2755385c9841428f4c9725509950956af58c3d2a07b32c7c5388eae4a9a2c04166673290a7ca840f2b33a90b09b1ecb33c9d54e19d722573d0439635b3a9731fa285887b4ac7c26d520b18fd6d6641c4dc7d4e75029cf6753c81ecea790f6b94a8b329c8f8ac052e2344ad0b5399c2bcbe25d4e455f223e9e97c95549d5432322641d4614e11195accca09b9ca9e2b2f3388390753d5447e460fa654c94119553150713ca5602ab0ab2497222b0102e51f0b91854a862b2b13647808f4bc8d727b2ad2a04acc515a5a4695a3d631f085988284faa31f2858ac4c5788fc8e5622aa325d57072582ae0f0142c48e1685053cbe0e4d8a09f481898838b129e2739089a1cbaa950c54ce12f89a1c9886748d423d92e9b41c0f3012551eb1095c2c6b4789550abc25f2b8393608523cc2792468d2f8809e4f612a5b1ed2ea73ac3d3afd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0x200c8010a000000000000000000000000, 0x2a23def0200000000000000000000000) :=
  checkBlock 9 8 16 0x3da7409d95a032145512a504ed351595ac44ce1e8e81129d2a4cf498a90503ec054790a2b4b067a3a6e5e1158790527280a1e52d2e666b20a9392a8c147292672513d9ca5f1d9194a0feab28c1dd0e829649484ea1c4ea8cb19c9f44749613b2f3d9368f8aab412aa9498af569460a5579ec56aac4964652a6c11d43a74af56d54b21632b0592253a58c542e61e44844c0455c3d4642a94d60953c91d51cb42c656859884ecbd230895894922490a2b055291556cac44852c8d721233ca755a9b47c440ea9520247a2415b459bc469a4b44ac44b104da252b2198858a1444a445883d9bcfaa9528ad1fe951464ae3a7f9f449890c74f64da3c2254a5895f318aadc0fa8d5492222205919cd7115ca74234faa943813ca49726b39a944ed0521ab51e0f6910653d83ca44d68f57826315ad9ec2460a2448d123150a590a2a92cbc4164294a4b0fa5ab66b51820248c9cae0b248a1d57358fc222874e87d1123e9d4ad469227b0911130f35a8d56c1048e5a9107d3a833a1c0f69b24caf451229591aa41568d928a942b0642246a92c491ab6221f41f67295aa4c12545787b5593651a441d6669789b21e56ad02ad36755494956811f37569ecab57d142ad5e15e675883aaaca360cc62ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0x20048010a000000000000000000000000, 0x2aa3def0200000000000000000000000) :=
  checkBlock 10 8 18 0x15a8d10d56848ba55e076ad2947f9dadcf64142c6833915e414fead0b7978b98281febe57ce5630d03fa455e15f5b0fa7f56ba6360d2a52b497cc51512e0966756972751e22761a8d80c143c94754eae4a526e3050eada8a3443835a355a29a82a5d6210586c951b14992a3616339224ff4d0eb3111a236421727382b054b270aa608b98292a03c92cfa7f5691b15a851e562b795a3c21ea33885fad852c744ed1f2f0bf115c90f0f993a46ad051a94954e848cf70f54c46022741453a0ce8f5192a893e41ad4621e0d68d43bc4912744bd3a9347ae4ab1f210f513c847d6d3a22a7ca7410aa58799d0135ab64a01e4f723246ff3a922a922a07554c8cbe3592aad748b7047ae4f243ce420a8fad89899cfe78ab4445521153faa4b72e65e4c4a582911097aa4862acfead43c3407b43c355a5b84bd3ab90f2ad2951f019b83fdd295046c44d20db2d11597a748292188a34ab3592aa5082a1a59289474bd0f88891bfc90886bfe8a1e50a5f097829234287fc35213a9c425d229574aa4295524f50509182c6c88cc497c8d1eb911a0ea792751e0e9a799dfe2a41d5d22a5fe5f1234ea2a8fa38f1122535e27b27443d5715294d60789e69a7b295153fab41ff5b17c5e122ff2b8f20ae33bfd26b795a6c568256ff358fc0d73b92a572f6091e1d41d53a7b122ad0ea42838a1d0510eb992b045689292548c8582e9a884882e5272f4e9748282250b214ec441ae72349f2415221ad3aad05542ba53620a5d05fa7a1e850731272f2bccf0d4041ec21e5e9b3a93aad04e9ec37a4c0ab2f9d51a49a1c3fd2646c1656c122224c1bd2646cac9142825e1a8aa0b5114590a2a2834541515959547fa44ea09197d36752455ae95482b68d216764996c4cd524884791a4f529267b048ae4ba909d29b03a6535108f58cb41bc733ab052e23cff49887ccc5724cf61725d484e94dcad6eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x4020008010a000000000000000000000000, 0x2a63def0200000000000000000000000) :=
  checkBlock 10 9 17 0x26e372b474264ea48abc12e2604b57a3e56b72262a582578a92dc54b042a6361426d5b8a9609d63a9343c2dd5e2dcef87ac43284ba3d625581f582ab0b121ef9519ac4853246c80cad628f07b4c887a02f92652160ace320a1609327503aa4d323d81be3a5d60acd520406aaab2ccf71123ca34d8898508a189a8d032911d97c4447ac4051b0646993ea1207f55a663a1529b2248ea3e230177a7411b86a66260f737202974789d085588484f68f4ec9458c6c0f737478910fb134ae367f8c8156af8d83fcbc49b048528cef130af4993a21f2b88acd520849761a1fd2280807d4292d62448bc23b0141496404f67f95a3c1fc9651c4c378379ed124ed2b58acd6e23c444be928852d83ea6556670549761a1751e75050cf4ba0a2675182864a857c886a273947612890518684cc4c8d8434cf4f4c96dfe5084266f2f4144965e82a851e9301461a5d428d603fcde5e5147889c3c35a3d469d04851f4f4264a888274d68f13b0f5196e12a6d24c7f06b87a8cb72d89528d2e059369ac950675492a9955c053630497c74911260faab0ce934ca12093a7cae225b983051261265d4d88908997a1ea3222c13589d03daa63ab70559d532c13e919111448654cc7426e5f0947c05dea51137c8f922e1570936a9491445362dc040a94b7514d84aa6553413a8e92542dc824a9ec446122952a43a0a9b0809ee6e0a597d353643cac2952a2bcbe5b8ab3b886cbc7493721aa597aacff4dc4c8884d99c95c460a09b3acbcfa2133747857c15294444bd1182c25d2ef3f8a92262334d9ea640a155cddde10ea13a91125aef2cd1340c24918b344e8225b2f8e8a988c048983ecf421cfa15ea135967138c81d54240d3c1433d91a1ca303a99c8750c4d36f94e835a3cab092c3cff1fe2615f2668e3fc6c3f9234ecad1e047ba50a5559c642656607f9b9668547adc3f84ea3c879588713a7f55bbd62ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x20008010a000000000000000000000000, 0x4002a63def0200000000000000000000000) :=
  checkBlock 9 9 19 0x7884bacd8254878c94898972a566c18e87726c424c17faccef4890904863a8f95b052b0511e113257783fc4df2142166a140ca4136819287977c7423cb308f60c648e9fe48cff4dca64af956815b43ae51f2528c2156647a6421d2612f134c8ff08589acd23569d61a9d035bbc9ba6895a6d1309b3393aef0934d80ce7b32a4ddf231362bd52b34c8b304e996a28485c832d45129d244f1359094aa3c4e897a674d77a8e4a1532b0b39284ad069a75136995b9193e42e4632d166a98884ca32550775496f1360887929848136799e90c3bcf7334e8424f6793f83cd34c13e4d68f21229487a6cd611926d026b1e53ab30295827cc662614b2f4d84cd144da94fa09d92c8cf92940f27f03c9aca29b2de9a27646465832b02e9e4990fea5a684e90e46ef4788ca449b12f1e64a9d0a9a0897a6cb72a4c13c9d5671d56897c7492c441ed1e11f2744d669908728e6e264a995828ef1979d6462644ec9410ea9a09d566ad04b9219396f2b47888c9c156774caa4b789888cacab049cbd32a90f6b759821f2f36946f111128d1e9d424264b71c83fcbca311328d32a9276825b146972422566b3d92543e5eab4da961b0109959847acd3a14a85032cdd1f2d7c91b26250c4c4391a47accef8481fd2f2b03ea4d321bd1eb31ac146858991e11e8511e9d59ab40de8d1fc5b8978b73a9b6722a602569de264ec496b64953b2b03aa74caaf4789d8d67723d66a5868b7096a364a4b56e2ce532114a06f89a35664aaa42ac95c965a54849e5a54cac52bbe230f13211eb7235667c823d1aa53e447acd0a11ab33bc479de4784ab60ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x20010010a004000000000000000000000, 0x2a2bdef0200000000000000000000000) :=
  checkBlock 9 8 17 0x2ccef2221df05226f94884da4532ab10a054a64eb237e8fd789111417e9d4952523be223044da32917cc555646d1f45449e6226e8f245827c90d464ef9482dcbe2a6f0ab49e628ac442131f99a5e2bc2be8a47e134d9882469b314a582ff1520753cbfc1d4f2854d8851233d8d679478454d66f0ef6086f7caad224c40f6a9a88917891f84c8d1146dc4445321326d919f2608306125d09b7e8852455e369a4c21ff2746c1df517e983233a8a889b5591a84c8c1df09304eaff998464ef37b04f19487ecf42372354cdc97bbc4a87f48982ab8ad560aa710a0b3a0bfdfa1ff4500968f39ade6e899df1550830c540ab413a889be62a4abf5560f931c9c06547acc7b20a3423d6e8c82dcf75177836adc95bbd4255c5402dce7378a9bd1e25a953691b091420db233fd4e1b5de0f9509572d8f8978ef50957512471b8abf60ab12720512ac850d9d8fd439820a33b0ce14f317ea1a549d6aa0a790aa498bf52a0c28f24447922671fa2a3155394659c6c2a49153abc10a411a51e3bd22c111103aa6c87a2c8d5228c1373129c83237e82164614f1ba09a49109b91cc5827908dace6e93854483232cdfa23f37047cde468fa1a08f9bd4652413bc3fe624c63e9489186ccd828d828b3098a56421d50560a344a825723909e4c17fa6c12b2b7f898a54a78fbf4123070953092315486a2053d447e51c8c88c1cf20ea82a349b24441522a760bbd56ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0x20010010a000000000000000000000000, 0x2a2bdef0204000000000000000000000) :=
  checkBlock 9 8 17 0x13128aa142ac515129538857cbd498883a349b55bb42ad625484daacb7020a7b77aac974daa5da0ed60accaf049bb4f2a94284487aaad0576aa41671b829ea1667ac950554ac51a41448c77c560a163057aa144c582246fd14247c15628d0b142a4a1468d092a1526b116609342a6cf246aa60a0e29b1254da3556ed33cac262b1053ac47ca850a46c8cf17e91b04aa9e821fa5d58aac94bc409553962aba0bfcf97a886d540f295538599bd529711b7e8f21df450504e297a2c34f53f48f9df155481bd669723582ab7687c8ef1074699d63233c446860a9de2285f2f54345995230412538c6e8aa92cd2e3f479038c7cef4d8ee23741234fa7aaa441cb35483bc951ac155bb6723d43bcb37eac4166b17ec8cf11094a84da1c970fd4ac5412e8d848f260adc8aacd26095a2aa408fa367b23b187face36fd0a12cd1b0958c1412efd1e55620a8d059c951aab2dd824944bc1e5fe7b4d96660a5c26c46d3697a29fa8a945306830514186a2a22a9582846accef20f2326aad52ed959d4182b707b3baa459838a6c44c92c365eb328d8329097c6c7f9e859bfcef84a52a70ef3781a6124662b4d53a560a1feb304e4ef253a90ea904dadcd216685235825488d11a1d536a709346acc11597d548d3aaa646970afb184bd562a1272322aa74ac25e7fd45668d0869c636136b329ea21f51a975481c636a72bc2dcea971e407149a6d6651a358305023f4dac9ee0a8a81feb3828c4ea1057faccef46841d4e24641e5b153ebbc47e0a414ea8d60822b05549aca722a4b512518f6ef4aaadda91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0x20040010b002000000000000000000000, 0x2a3bdef0200000000000000000000000) :=
  checkBlock 9 10 17 0x3d41c51a4da9414a7d4d99c2364a2448d3a81de3d3ea6c8d529ec04c51d1fc951a6b8f81acf63bc9492a45de0d6755384ac3dc7c3dbbcd68d112f54d819c5535a34225de1128f9354e7512e4dbd67a790b315224aa98e9ea28325938ad7ec7c0b24e4fb0f4e92256bbc5991d1669107d35ab63f571f84e89b9672513af587a6cce0ce9b26e13a618a93d7a87a9f456a349159c3caf08eaa4ea7cc7c548fd23f253a93a079469d55a2b522ef3da1c041879226b0b22344687b44c3c912aa74244aaad166539592468207b2a96c59bfd0b879d64a1de7d02a536773ea3b418a90f0793abbc598ef1d4faa908fa6ea69d7a81cd4e91234968a7488ef0ef3baa51a6b52c84338988acc94ef35a6d1a23f33568a507319cd615a87a6cc28d1fe1de755390d4d95a3bc92919481d51ab326d53050af0912349ead046a17250cb011e90b48a243f602778f82b63e8d03ec3d52891127709d97d27a7856d7e3e1299599c6f0794692237ab40f53eaa4be898795e6b8388d0f50f6469acbe890f53e94b0112c113153ea443c9294eab5dea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0x20040010a002000000000000000000000, 0x2a3bdef1200000000000000000000000) :=
  checkBlock 10 9 16 0x1050a587a74950a53f95e2566b13a52ace1ea90898a858a76022a487a94b2ef25624f0f3583aaa52e3b911047e4b2d3587d0f24965a6b77a441ac9694eef3792e9d0a5928379ad22a9ac80f25f0aaaa53a3cbbcae753d887a3459a74ef12d4a912a913a21e8d25c955484aaa49d779ed630707d3880de6b1de4f0724241d238e9ecf204b9f4e295125a0c848388fa6c6b2342da9cea24b2b339e40eb1f3cbe53a49480a5410733c95054693a7901c64ab34ebe5620ff4dcad070b321e1feb33aa6cfa1d53a41c3be461d60e7d4a9c41de7d8281fe9d4dcad0733a024a82352b1d0ff3393a7d11f8d9dc5b2bcea7b54bf404561e5f96aa457c9c0a0a2697012fc2c09587cb5524061693c941e52a46bf42a64e4aa16778f84ec7c47d2afd11a21e2352e3d4492aa907d12b1f809dc29e95274de57e3e49d5e24e99d3c93abd1f9683795ea5788710e2912be05b33aa4be8d04b5524ed7cbe9395e8904697c964895e37a561e6b838791391e5072a4d6950456725f4489509d2be3e85c5423b1f91bf5073e852a345288fa4b1557a0e890f21fa7d15ea514195c1d2a4b35c3c0f59c9f5120a952a0e6b224359e52a04a9eb39249f43d4a51e92d11f2f9ed5e43a253b010890653ec553a1ac454d67b2252a1ec474f62bd4a6b02e9ad5e89928af83a45dea307ea541670b3387f8da444a90e14725328870fa3596681aa88aa9c29e4f072ce829d067788296424399d223bc1f4ea8ac841464a3885177ac53a599c882a6c05559a349b95a0ef10ce254a34164a8384dbc482d4491c6d0726a445192a254a3a087d21ca247c51bbc14f270feef24d544a90793947412da76520f1a2a6cef0ea2732b7f89cc2e3e090bf51b95bfd1f3dcc41ddde2748d5384963f5746d3607ecc52a16d1aa710e13b1f51bbc2763e20a59338ff8da6cbe3c44c69e14f2b7fa6cfd47c23a9d8fbbcf7230ee0fd28d04d613b2471f7e97c6f3bd4627563073c87881ede3253ca6c26cf24967a51a440a79399447e625b1318fa0efd9291f8aa75f2ad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0x20140010a000000000000000000000000, 0x2a3bdef0202000000000000000000000) :=
  checkBlock 10 9 18 0x13b14a0b93a9dd1e474fe25e47c764e48498c8dfe5540829c6bec135a8c7b2468f8781ed0aad07956953211824166647c3e6e9b26e4161e23b2743cd602348f82ab65e23e1f4f20a54cdcf615a60c14548468eb2356982790ff87a5e6b10f5694b550ad90a3b314da9c1368f4895a15b237fa3a04d9ad833329e1eb302bcbab721cf60ad43c9e1625eb912387a8c3d8294fe5b5c952ad15a13999ae65e294295461733382c961ec116e1d55a60860aa44c64ab98288902dcea6d46ae4a909196ceaad43cdd362b49782e64e54d3d5a4bd826b08560857d1460ae55b0512f33982a353852c844ee4215aa982c942964248499c153792c3d670d04f673278581e582ad0359e55211f23569d45354656831a8d2ea524a2dc91ab4ea52cdd3624e8798ca59364852387a4e7515523ceb3753856a1c0a956d2e8b0f59c04226428290512612f49a6ca529d1b235c848e1ea511e14f2387c9448d5220a8f5282169aa93ccbd460754b87d919e49183aa5d233ca9cb34b4878975990f0a79190f59c94262ff9192387c151ab97e8a91532f08792921529fa0d7255995429d224391e4d853cbc858a34154e47c8c919055ca951a67026e0b214766210f7e821e4a479d47fc15364342ca694d929494860aa7919e55a0899c9530d43c152a78ea1f550b99c88591a511334ba6d46a525e276a34be1a7f8b314f234a61f2505391e3c94727858496469b94847ab49710f3592621e6b4d9668d5c89b0ff33a4c750f63fd263fc91a6d0a56a9d530560cac43e52093479ec24a8f5295a4955e6b9d81ad5a8f252a70d65354e4bbf45c8469ad4e4baa656056be4df2748c6094a5c837abd224cc4a61e08f37b04af929ad5b3b02b5fa6b9d8173253c94b750b947cb44ee4a09393a76549c54ac128cad4707 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0x20040010a000008000000000000000000, 0x2b3bdef0202000000000000000000000) :=
  checkBlock 10 9 18 0xfd58cac2f9fc23d62a313ac109b8fa0e63060a8e3e13a954be0f29028e372f2d834bf4a225e0b754a564f1b9490e14aa31ea9524e5bca42cd1f9796e874d851ae451aa42e4a93c8f558a7424d462731f58a947a2c451a946091f54bd40778dc9d62136b9294fe1e582162952956e12afd2dcf5a69442a56223d3a6308fa954623ca32dd2b2925c049485ca6cf22735914b2708f3d8b74dcec5b88f136b78f84b1ee0f294a87d14e83cbc53a3c3b8894d91e2a47c8e26308f2596f2924a7c96e9b4ae4f1f5190e9106d14da7a5ea7127078d8589dc4763e8f11d5898243acc41c3fe52914747e12aa73a90f5105cc36372746858c04808754a9015994608f4e9650158ce44e962f909311eb1254a3af90eb97e883c6c47ca74a96c4a4878083b8fd22a30733a83ec054643b049791f23ea32c4ee7f8589641547e47d2a75539ed522344eacc8e8c180a943f4854e80909663a757e9ecc1548164a28d5c9e4214b211d7ec7c5f5484e965728707511f1f4eaa92e5fa42a5460894a5494a96024bc94c7d22a34dc8c90888ae44daa4f222aa52c429cf65baa636266a56081e52b213f40693c8ff539ecb77eaa4234a95994ec13a83d9b411f1f5ba6ca908f8d8694dacc13725a88f208f9c546a92e48fca63611a791233a91b292e5835509b9092726d8226c4dadc46b04f22948a94b1b1363fe66c19491b4948d3057211f4da8d532b48c140c151a5ea7086a8c51c1d4f3b2d82a52a5f06f589725ba3c2a4de3a91aa714628cb74a84697d7224f0704e9eb0720afdafa4e163075bc7d1e23f0508f39ac5664b9591f058a74c19989d7e8950d2b15ba3c8391e0a3869bd521bc4aa3d1f7ea9cf608786b04fd28c4796eb31ea17d0e4acdc608b94784464614b25609c546152479ec438f6b79b89d0873d946c122282c565617d67330428b9448a7d05234564b2d518794144951a0e33952a8c876083e4388f2c14b47f5f01eac1388eb5f1f91f255ba4e13a2a4ea7908e9ee468722b057ec7c7f863978953d811a3d96922551e4c151a9d370f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0x60040010a000000000000000000000000, 0x2b3bdef0202008000000000000000000) :=
  checkBlock 9 8 16 0x21e24223d832b5292a12186a9414f2b52b05220ef87a8cfd06111e853395eada49a44464e598276439ba3c52acd6e1220d69160a9cb724608f53c461e45448d1ec195a94214ce488a760ab5df2904ac3c91088c5636608932ccacf50ad254f624d826b00e26749cacad429230d5388aa4429caa9530452926590c153852a561e489ac1226b42d461ed155b9f5de0673da4d66a91fa0751650a9308e9b1fa955489b489622932106b428999a5364aaa55a16e952e52d036a564a910b715efd8fa6e2932104865e8f90e92fd3dab6622c4445fab90fa1662251aa415325a4847a16230f17291111222efa48a71213a91f53a6c955492224a8f9525c90429d52af7eab64648c8fa1e9592b7781b657592e616a714ea90674989b2a54e5b91e24a1ed4e5ba6e1e8507592a3e08534a6d520859ae674144572ad609e41e57252824e46ef29c05fad9ee36b3548b90fd5c836a9c7d54c8c222699087d54a94778695284c547291a4a54d89312349a6d7254b04ce3f446d66a92e44a572c13a83facca707729cb2a914aa314a0eeb911b4280f65d499664aa959adc0f215573251375ba5224a6717572934d94ac1489113f458a3c9b0969e4a9a48a4ac421a6f2d8f6a936a9c48e5648451aa64a484a988a944889595192adc5cbf4aa2e40fd959ecd653aa49196acc06786ca4b9478339ac04297e667b35acd522226151911088cccf294892ca54a1ed661df291223c93cb35c9ad36c187859c6c08d97e4669294ce19d33488a4c94525df233cc842144ae5e7f9e6920f65c9e64659bf4292ef4388fd254e4bc4dd253fc6d66a923e77852dd40ef39a947a1d46b429a65223e6b08d97cd2b328d5205b54c7c87a3c47e824ccce48a6c23eea755cb055a8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0x20040010a000000400000000000000000, 0x42b3bdef0202008000000000000000000) :=
  checkBlock 10 8 16 0xad20e60a4a3055b1d03c93aa33063e8382763b1f4adfa09b51c7418251c763f4b0ff3b9de5191eb192ce426c8f428478bf49528a986847a1449a172f304fd77c840c156a3e6e242592b5de8382a50b2107b8eac48d842d8d1b304a74784da3cc177ab4a33b052bbd0d2564209da2bbc26d4e3ea4423d1f3bcc28dab547290a756847a74216c13f67a9084963afd11f214dab4a9085cc5fa8da4a46c47d5a47c9454bf67a97a42a73c84e498a3aad3cbf40f2ad53aa52a750869ec5690b518f72b4792b09d338eab91257e895cbc17c768f42ab5360ad47b050b0c1a3a172f5992b0ea56a6c2cd225684ec94089599b64ac18ec2c2e4da274549d4ad8e83a856ce64a7913ab998bf63e13144c941827e9953a4aae43a8609d4fa5c83dbf4a32f83d9d4eea90f64948f33ac419c8fb1847c958258d62ad77a1c2165b33847d5258bf4ad3d88fcad462163d8908f72b3aab4b147895a8c28aa39489d9e4ea7b5383aa529d2520f72ba8921276852544851e978f67529cf2ad0889fa79a284ea3cad3f64a1e52ab94d90b04ea24d61132988bbc1de6b4287b23e85cae468f2dc1450a4887b91a9c095ca4cf2125614f2d889a50a0479664311033a248f91a8d3a9b52894a7497a9cb704ea3c3d8519627b8691ea71d89d0b2b12b42a562434214da8f1be5ea70a79693a29d221e55aa335cec1ac56a54968fd079358f69d214a2b1478434ea5888f3dcbd4e10a7914e44a75472b83844aa45491d568f611132a748f91f3d816e4a892e4d6a977a1c0a51f97ebe0ad529ac56cae0e23f2529412135946be43d3d2777a8c43827572349ad4a23a7b1213c8ce6b56835bbd2b10795a166951a3c0e3599c8633c810f4f11eef2a99d121e55a21d6e252979ac29e6b224ce875c86b11eb7428711399486d5c86990a5e6b12b9c91134a8d4a9b60809f333d8df3b1fa3f65a4ec549d5820c15693a7e84a64a7ad9d364f0fd41c9ea7979ac9591f1224e84297d526b3d94e0c28522260a751e0f5309756f212161375495a4e9ee7653ac439834a14c14d92248c9bcbc5464ab709295485a0835c9417cd68556b052d54a1d670f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0x20040010a000000000000000000000000, 0x42b3bdef0202008400000000000000000) :=
  checkBlock 8 8 13 0x21d36fd0aaccc8f29d3725047ae536858fd11f3b53cac12aa38e84dd7e4a52ca5c7496c05fb1f053c868a29c256a790a3c276aa42a1e2252d3d23e11f119ed1411f3b5686f3aa55fa051ab5025889b23ceb5f0a647536aa8ad15aa38f8859371d47a1e4aef2e20d6b12b424b4196a8cb725e25ead4792f539d65611f330f60ef1d9bd1ea715a15a952444bcf69d5787507b3691f2f15ab153829e5a7e8f491519ae770703d547394455e83810b27476731f41d5a2741c54641d1e53a14f558be41132d518a30d2839fea97a8495226521d5a13b3d90e2766b56831a256e9b29d0a1ec80877c2e4a8f125858fd3d8d6ad2a415e7baaa3e1eb1f77a4e858859ad220f577ce43dcbc6f47a9ceac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0x60000010a000000000000000000000000, 0x2a7bdef0200000000000000000000000) :=
  checkBlock 10 9 18 0x6b096cbd3225b2f569faab1561366752823d4a54c255a1214ccc4ad0995595e2630947a964a23f214541533b3786591a3f1d123153158ea12ad0b69184262a4b4788a975234dcbc15b2348552848244df092a54b255b846a84af2ac992e44a85086b46aa4af438a106f30a940e6995ba34af479572b090d651b0f08f5282369a8723ca584ab5824c41564d9754aad0af4c897a648f52c94ff0b0a9428a946827a8f3782e9b51aa58490b1521b5428d454379421b6221099ea468f2864aa533850a944869b2508d3c92309546c855284a2ab70af8abf4ea084a856e4949182e9dcf6b70f2fd54a340a916d1b1f3d83bade2a1532f054cc63efd91857a6457bf4424792d87ecc646b73aa541bcf63c5320df093c64aa58e9250f61ec54c9646b7085c9546a548a4c296a2212469b64a0daa5608446128d08f369560de8f1328560a944bd4a48c4265e8f928444e6850de8d5099c5092d12347a964a28411e6d37956a560a443c48f9ecf229aa548e4a1e4af046c7cf25792a7b7e86f03794c6b859523da542ae7a0f6ab1bcdaa53f582759588d03d8a97f9d4f296848c8d4a4aa6484851aa52a132f152c9403d9e52a758fbf63a42c11a99988a327a8d549e3230969bd2ac1055942574c91ea525a6082468d3799e522962b111113d8992e426e769511196a364652e3e0af50a162afd8793d0791254a9fa7ba8c8c212a94a923150f22ad22c108d84878cf44c923519184899d095287909b33a45822442951a7899c919e42951a48c2426cab48b06aa59182099239edfe1231d3fc7ec6646212ff11d96c8c2465aa5468294fe3f11d3d92f52cb4ff55c7c29b3d485153791a037c24ba608f34d11a246753cc84f609539a9452c251d85a3d5aa70494b73da46794694a05bcf5fa8507d5b8849b5428d14f4685091e313788f2be46a5338919ec48d1f251234784aa34f6b7090c8cf60fa8d25552fd3a836a844909554a2a990a551846a8d53250849b492aa52a424424a9a6a467b4687b1093da348f52adc2627b8c8b98abf63a08ea54daa90a59e93d46c442de7a12b3123c1ee6247a9c1334b3cc7e462842ad5e958abf61e12a6d0f6528a310a8f0da42a862a2344ad43157e99c42c14f119ebf6467904791e2a52c255ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0x20000010a000000000000000000000000, 0x42a7bdef0200000000000000000000000) :=
  checkBlock 10 10 18 0xa394821e726788cbc29d032d464147112c66e8c851e5e1464ccbe471d80aac4ee0e5355688821725379574d41e324b4254fa4bcd7070af5492220f214ea64212a94a861245121132d48d3aa380899151a68559f5330129c42529478ab8984265f0151c945192180942b77882c66f294451d222122895184ea05820a99688fcb53283cbc146a9266ab1130602ab8aa9458858d35078e8a522a13715408ea9d21610e47c2e2a21e32b150842d428f92908750c462b3710b8f8a111d8f91550a053a23b1f53cb5561331114a0ff2d0a59782965b2f91a2b1f41e3a88aae0227a7914a1fc242a50794cc8cea8f8081d6aa790da121579ed0b47c8ca553c75e2ad232153234c4ea07b87a333114255c8d2a0b746c64465560e6ab87cc44d93925a29d3b5b1721ed4e5193a9b4ad1a26d420a797a641d52a568954bd3a09d9c9d4ad589eca355c8e3e4944bd2b4a84e9d52509d3e84dcbd2b8fa564607540a7425e7b35a560eab80895c8c43d3a2755252458abc56a7532ab8a856aac0ea793d81263ece4eb238f89ca862a1313c9ec4d8ad55c56829926227279026e727546897a9d5695919238a9e31d0930f69991895c8d422542be2a29c13a8d8f879539ee467508f9dc9d1be46ad55ac5fe19c2b5332309dc3e624ec1650a9991a34ab30421e959884c51a85254f64ac2561e55cc45149546957239eac42653a4a84ec8cc155c041332fa789ccad1d87851a54476029d55c5622fd0a9948456bf2b26cce2574103ca5682fd07eac6822965e898296032d8fa8d56266a3267250ab8fbf455851aadfa5bc550787844a9c24aa33f51aa92e41bc55c05465ba95e20a596a34948a6a2b3795a3a08d43cc4a587a842763a2744ea850f3c5120ab50a250f4688d044a866e19de32b014aab44ca69b0197843a344a51a8e88d58a84a50274d68940962089549ac9d52aae4aa32720a3949b412aa536c240953ace65224b2b58abc08d439468933cb48e94a58c3d4212613687136a344a3451a95e2b712d84851a055678b06161152c4eafd0c1538c185bc5fef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0x200090188020000000000000000000000, 0x2a228262200000000000000000000000) :=
  checkBlock 9 8 16 0xf24e81f4ea46a75060b96ed3ca54796c47432c55927b11d404b64848aa443162686a75063daac9484c8f74b03ed9e3289cedba25b131933b42c3581cd23199db754a44c22b3b86a744046a0c940cec325324893a7b8a87b82b74089649ae7680a965ea3202314404f2b557817d06752d43f20417cea409e53a0f30106d3a880c2c2fcae5a84a941ec752591d16b15316421472fc861a8c8959d48ead4f29d47825b1386aa44ae2add314296261255e0f72144cbe0f30d45489b74ea0933aa2a62cacab41a75322741936785a950551c441469d2863a1320dea34e9ec204f631451e429d2c51e08f3cac4a109c95d02a3a75473b0f609d284cf4f1ed4399aad06093358212b1519333b25eab41d1c31642091cf6b65f08724c96dd54c761a1266b04ca8e7613b21424465094453a499426755a0c115979090ae9d51a0e7628ca50f2a13581e5429313a0ba9d1f65e4441453a49933474bcce8355ce416aa1358999d8119a39753a83264079349de869355c76262c40aa8344e1a990dd1bb212a92182aa44750e47838a27051bb1d3cad4155063762a0aa874844989321ccedd54d4444d4a44d3211aab10d6e849c35068ea64f20819c9656a07b23cbe455ba899641e5260f74f439124799d532d1021bc2c8713749685a942a6920a93c92dbaa1439210dea531482ad4a91055494a4cb752641abc478374f27b01e5434f2595e930a52fa3cce0794797c3c9531113254c54ea099918af88a2b2f1153095514d8cb744668e710752fa649e374f32100f35da7a8eab33c4c1478ca3c96b141a76562571914689a64b110b519274bd4b090476566b3c8a2c254a55ad602d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x200410188020000000000000000000000, 0x2a2a8262200000000000000000000000) :=
  checkBlock 8 7 14 0x9787e955465b20f1b0d25c823cbf2b1227ea3553051fa2229d0915ba94236470d314f50a796c7e42122a982a0eab13a2a42a6370521d1e0478834887754d3caf8a8329ed0e4ecbd3206d8aa6423636a9048c543ea953a11b959b49d0faa54c82351e7d21d532f51b7420a7b2dd5215f07488418f72f4c843a642ad22a93e84184acdb1543cbc43532236272837acbd22a36e82a5fa7b02aa1e8a3aa6411b4c9fb452aa8d1ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x204010188020000000000000000000000, 0x2a6a8262200000000000000000000000) :=
  checkBlock 9 8 17 0x9d24214e8d2bc90840a0c913ca743e46d1bcf293a588aa745c84ea0d4e809e51eb515e2031d11d48cbd6a8ab240a78590b40cb54252889a45920f941835a367222683ac9745384ec54a741a0495c14a51154091a1f2814e89152b7422a831068121d2229c07b1acbb29968f2914688752b265e122a583a8c1ff43047e5b393c99d3a46813b4bceb319c9027908d27506b9405ba12157a4cab172484485fe7941a7442c7b3c91a2e43ca0d3a8f5a804b63b4b3ca354e499ec8683d89d95513518ea4e089ceca72a90e8996a8d92fd1060f92e9f5221f2918284a50691044d04408ba449fd22a531556023f2f55cb4ba82a4592b7226273130872c49e832e81134b8999c89840cbca39da56834e8fd05f0933c8fb13338fd0cf214747b41a7413a67a489325f1d4ae261427912133a7409e9d09ea12e96f2f41cb5560a3589427c841ac642798289314220c51e5f2108f97a8e7fce4f220df29d295bad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x200010188020000000000000000000000, 0x2e6a8262200000000000000000000000) :=
  checkBlock 9 8 18 0x4156a106b56ea4c6ea74c91136e82ac93a0c4e2a9084e9bb0d454c588a642ad222460a86858a0c1ee56ab62adc4467241482a3642416124ac4ae4646e26b504f6367b95895a1d420df1b14254cad2705027a7988a85095a9320939c9e44cc55094eb74ea2667b1398c9ba91cec04f57a4c486326ea74f62856f2b41b5425eb53c9154c8274ef2f235721568912d559ba99097c55bab9868990f224e794eaac3cad60e0a73c9d4a0816f2fa0c4daaab02ae3e6d4c952226454e833c4c1ff1faa9e40ff3d897313ca269d3a8930f2990f29d0794e9d44983cd75324693b136ab7410e1ed5e53a4c8f3c849c4c15e7b2f91e794e8979ec4e896a75ab131262265cc553a57c1d06b59c854882a3c1cd1f0b91a341d51e14e7549ad441692ab13a09355b565aa085aa4c8d82c4c14f1fa5a360f29d1aa8aa4cb70589cd07235584ec545cc8ca084ec564289a4d6b078e81078dd04f20b13ed04da99097d14da0813cd95153a89c9e43c9f44be2a1ecab9c9b5aa10f2f48c8d9f552dd05b3c8795490e45c2583dc5e7a7921d1349ad6022644bd130d010e892a9cd32549948d8555387944c14e7990a270d4c8e27503da4d520798fa9ca3468368f275141899460b93392caf21e5f154cb740b71f3da261393ac7d524149dc1d0149ad592fd1aa44c44e2a9d01324e9f48d89ce501a0b54c555862c548ea74918c828d1a6ac245cbf49182880a4c4763efd1074e88fa0e29e5e9d3c90e82a3c7e88aa762683813a79a5a0b1905b4e882a84bb1341a02d55a83aa364bd3a9908da74aaa3044eca9905793a7b8fa26b59cbf44c87ec4d3a13a22e7b1ae3f39424ea1572f0d719418ab80b55baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x200010118020000000000000000000000, 0x2a2282e2200000000000000000000000) :=
  checkBlock 9 8 17 0x2162ac4b5370154bf4112fd2a63e80adc3c8894c84c9551b328a728b2312353bfc21a7b53a64713a89923609aa72a4933c8269e532389d6161bc5383fd4f2f07fa9c9b97c2c877e8a7749ec0de49e172f53a8dea8d2168a825eaf869d4a74153203ac05531108924d5e4b60212149c44894c825b134365e8951c55ce05d57a2491010197974c31544a8deaa511f053cb6028aa5c2bcea0873ccb6028aa6dfa454172af49852a1e02e712249c1c1e4ea3fc484ae8e9e52d11d3cc2d4e1d4792bc1d65e3cc05154d91f42c2be3e83c848581d5370b8fc1526fd3d92d08d94a4c12f96aad2225f2922ef53f51aa774ad44861642d4a091105489e65ea711588b9d320a5216a797bd5461053dc8d1708d498af20a991233fcf28d3d956a70da03dabe0a43a4d321266d50882a9c46cafa09b553150285567d3f829c793d9d4f5469051e4235523ca9d320ea7f47d270b097c4c793a82be8b152167d17553017eb745b898c143dba4b91361b4f6858571364b9072f20a90c2c960e936c55213bbf5320e24f1d297a0f5120eaf0e20f697ba5365798410d9babd32839d277488414873383d974874d92efd11f43417c6b1b3f60a991221ed0eb75481d4f597841c848f92f90add1b82a4408382a032f2b825e5782a64975ba0ea9043a64a9aa8265532111b5482de9299292a996c7e0afd3e90b0753d90e1065d21d220ef1554cbc1dd3246c2ebd50d488439dc8354a8dba1faa30a78ea42089439ee3e4be1a99122083c76a2911b5328d9941d2553d8e94c9d4053cb4bb2f51828e2f2d7482373997a2ea354bd51aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0x20009010c020000000000000000000000, 0x2a2282f2200000000000000000000000) :=
  checkBlock 9 7 16 0x3da0c51e564dc850103c95cf69125c0ce793d8a507b1949e8319d569d0529b5018a82bd1e815a93211321027aaf41cad0d404926b101529268f08ec348d90817e8e4099d4a994ec440cb51055a0d12529b62a1070d04b49ac420cb655a642ac9b868551f43aa6c7faad3224c4e5325b58c84f208f5292c9b0808be8f3fd363d9e522b70389034b25eab4e85ba6c2d5fe2d55e932640e293449214c92d07149957154e99e5611a2356b3d3a82665a79057a4d124cc5407146a3cff2be427c855d1e3211125cbc1c532498f28f0d619d02af9684b6272f23c4797c40abe2a9d4189594d2304dadd1e57a87190655784dd1d2b10623d6e4092c9b9de5a24d3b15057cdc97c4e5a8cc1522e901dc9a1567741a649791e82ac48d08f3a95113613737959d5394741fe573e84d3ba0d321fe4b0e63ea64ab25d63213c84051ea525c1d223e572d448811fe9323d4a579b4998a8791393dc644866e24c817486f4be260bf138e88f1133783ca4d5e4922b519599c449323c9211ae228a8102af3d9ac2668e2365655c86322226726496cbc6f22aff8980f25d5591b2f1bc236768f123908992ad2b8c9541edfe4797c25838cad26378791172f9ac3c902933dabdd28323a23a792665e89c053ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0x20001010c020000000000000000000000, 0x2a2a82f2200000000000000000000000) :=
  checkBlock 10 8 18 0x498a31e451547156aa7406590a653a49891274fe1325d0f60ca9949a751e0d67b0f644440b54f94ea4d5ee90e909eb54f2b1498e911540850eb7553db553a2363547b3cc85151158d9d22433d6aa7532ff025f2195c25aa23b0720e9d7c87f87b51a45da1269112d909e4484e2309024bcff6a897c865a27a61264be03d9c51b7fcf5229d425d20616aa0c4e848c867a0f6838b84d9b49d24526e90f64c82fc8420ca790ba5228681027b2653a836abfe328d0d57a848ba4d549841a249925e266363a536915b87fc3441e9e8f9079d96c7f9271b074a456e9b918839016aa742dd069ba9ee90998d96e11ae946d22ff8ca5c74835428dd32b20d1a6d0977c8976a828d068d74ac6129086aac420d32e94744ac4bac5aa07b6ac340fb19a692b86a0d322c41d47fac6b6d54bdeb2109b74847ba4d53aa3a23af912ed558c24f210d9084dd4495a1a797fa64f50f212b3ec8495c265e08390cbdda7aadc12346d364223f2f2432b5b824e932d7a82363e2342de8f0d4ae429976c6c46a5627a7f49897c5d2b44d6e1066d1464badc25dfe17cf651a361204ccbd6e49a0e2ae948c14106b123420d3246ba501021b2f58a6506106d57a8830ff41a644da35d3213c82dd36a525cb11ea6d2662a106b71078e906f9404448389e51ae98481e63af904048391c74f21271b7fa65110f21e5194560220dead5088b54f99b84b26e5e24c1bcaa7f02b9be760713b92d8993c972f09391bfd06e94eaac11b0541845e02f50f546cbd218381d4833dbe47c857a0d01203073ca4d1e38820cd6a72742f93d25a7125e0af2f918fe914e94e7b03da751b0a741c667a0e3474ae0aff11a13653cf4ea08b8e42ebe55e7908c974f269418691175793a7b48a4c1ec7f469260e63f8f68d25e7f85f3c89692ce29d41aadd2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0x200010508030000000000000000000000, 0x2a2282f6200000000000000000000000) :=
  checkBlock 9 8 17 0x25e3ed74ac09d38cec4ea85ae2430d0993e9434ecf41b6361af434ec55071910d4b9424bd06041c35332142656455096bc145584de5eab4b6264b87f8ff89d049c88710b439466f9b915898415fe7927506a12165052397a3eab9584163e4d41c4162b138e91b03ecbd324491f08713672493caae02fd23a25f01106897e8809e53a08f3c9942a4419e5264eaac4744ea0cf27ea865a11f2d1211069723ccaa982bd44360a508449466d0734c9053a87f3fcdaa9113979fe9d4181b49d41a5cab286722744c90d1b4434da3aa0d5305037a655220d3aab286560a66b12d8a93a24c7ba7c8c829431720a4b9427f04f5069d8c94282bfdaee91124352e0f30d47829f0d4643a4ba4347cec4eaad061572f3fc558a30ff258d73b2ad0719083368ea1d444e76834eba6721560974f41cbc20d3241420ea30d549194ebfc4c88699d521e53a132790ea9d388119a7d1d3a4b0548f34f25a4d068f95807989ce5154ea132f085c9d3a84a3e02e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0x200010508020040000000000000000000, 0x2a2282f6210000000000000000000000) :=
  checkBlock 10 9 18 0x54c544bd1396c7c2167996bd43c88f5483ccf6324be26e71133789ba6d261d35f22625aa0c4ce93fcbc9b8797c9ea0a09acff2f89c7d562ac51a4337137a5956e9055a64fa40c4dce44c49b9c7f0a39ba27153d49183cbe5262266d0d67d55c7dba42c4da4c147159185f26e1642deadd09b499230f2f53eaac1c6524a50b8c851cbeaf05f99a472d0af49b762223271126408f690cdc464d6dd25f138ab9e5617d130bef5113408795584a65b137aa841260fb2185d26560812f8df4f89b9e3a670899fe2e42c899fc6f3a5260fd9b9e40c32194ba407f97e364dcf5d283a5c09b2fa04f226f11455d2a191895c8c4bc3fd271309bd563e799cbf447dfa8abe48889394a8e02da34be2568d388f3219e817e727b8aba56a0f2266431d1c435a43152524247fa4c9926e2b132128882468f94c867a126b58aba5ce2131f11584932e73e4f50f624dea7f9f28483fd27138a9232469307b3ca26ff8fce424c3fe73113f4f24553284cadba750961466b08d5192dce01747595b9d07579ac4b4988c888cae42e71ce242e748dd26e9eaff04adce838d6933fc9e137376424651174b9d173d4beaf3d88ea22e72764b6272f11a889267f55824e334707b8b91322644e5b2f55bd48988f038abeab173d81c4c347041e76b530abca14982f9fc4b6261423893c963fcbd56e900c24b89aad3b1be5e0719d9268d1ed1e1d24f6828ccac446425181864293445d27b57b9e520909474d739ff190aed3dce3e5197fc4c0e2934792f89835b9c46e6e9357ba48993d7f94622ee93fd5e4dca3c4e53390a94e5426e92f126af0ab97cf5d215e8111e57a4c6e8a1749135d4bc445432973cac2d68625ea115da7c4dcf1d8aa0c499134bc4bd239e845cf66b1232f92f57a0672795a848d2f9e88b9ee727922e12f393ca162172f51a65ba13749cfe26e3e7944c0ff4189a4e222494dcbd565441fb13979e49cb75ea02be966f8b889a4e2b1908ba5e79a2a26b506f938f20f6798ba260f3178c96a07b3cc5d2323e939cb745290b0449f4de1c48952cbcd605f8da266f24d23464f2ab7c895820c964f55884a0455a25372f04da8d4a4c9268f11940a4e2065e117a2ce51d1032f1362228ea3293204d73d3c89b9ec4d8d68aa049951abdcf010f648d260fe939d87f0f60c33b49abdd244d217f81edd283946f93fc28e5250ca3969297483cc2dff194691b11925bfc7491935a4d2e074a26578cbfc749bc1d2772ea3416c673f889c65fe37a4d4208f9e4f73903dc7c37835abcf7393cc2c53c8c8579862b173dba43c883237138ca1274bfd6ad7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0x200010508020000000000000000000000, 0x2a2282f6210040000000000000000000) :=
  checkBlock 10 9 17 0x4d889be6127d0472ad3635d2e42443a5ceaa91aea511f9c8439d5523fd6aa107f9e6462dc22f2d4383ccad6efd11b5b9fea950913558ab0750df41739566d1cea510e20d561574708f96cadcea925611d41a6f513e4d72a87f3fc6f07fb9cea39cce96a1d52a18aa24234e60ff73a1caf3c8b521ae70d6415094392310d73bfcf68d548af0e73fd521bab5137376aafd3c8548f2434ce4d57a1c8d5082425f27aa121b3791890c35ce6e9e40f28f15e6f205ce26ed72932b375fb054c8285f33703f5371f5a88d1fe7e95e87509d42ad364b482bf5425ac741feb54d8b55288d046c7ea28750b5cfe1097fcacd71f208fcad1d26cb41e4df377e843bf4ff54a841fea93a838a3cff95b9cab44c2c84808d909768ee7548438753fba4e714a54a3caf5a820aa98eadc4b91d82c8c20b47898508a154d1dbaf506ba84f25a86b8fd509e4b5919565bbe448eb64f5056e92303b82d247144c12f397ea12dd3a8416b6899e5096bbfe3e1ce39cff8988fc752b82882cadd26d0d74ba8444dce2266d959aea52761baaf95a3a839ae3746ece4d77f889cacab0ff898af95c14977387f11b2ae6e831cf3915625ae74790557cac48d2ed774aa413b36aa5d21028f738226f93a66f4f0e99da0e7f1f31f0374eb3989bfe3644c89b9c1367b36ba4ff848a557ad62a084be63f3704db9dba7f88aa42e7869ea05abf66e91c7e727523e1c4dd7f8829b43d63e47912799692107926ad55e8486d1ba375fe3791e7907973905548829356aaf424ea20b3713612152a0a652655e37b9cf533cac12350c7dfa152af7384b60b1f0a995b9cf5a484b51ee76ec7412b3cbf53254823efd439fc23efd9b9e542d785a4c4394608f9e556931d422f3942cf20f30b2171f49b75fa4bc505193395ee712f35912126616ea1b0952847cf2093cf6167957a4c23e9321c49abd1d3ca6c9725e24646d174d9e47d1173cc65baf90af4d92e42443a6caf3a88f10e07b26cf51d3cabd0949b9d6b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0x200014108020000000000000000000000, 0x2a2286f6200000000000000000000000) :=
  checkBlock 9 9 20 0x5a8794ea0c16a4ea9e7a1315a9d6172b14a2944ad1ab94ebb501080a9415e753c94a935a97221b5d1060ff95ccd72809ac0b535cf4ea794eb9c1d54a4e83faa441a74122ed9ca02a53d854bb447d0b5a9012171f485ea79054bd68f05498a52744e89d14a5ac0526126b5202a50753ca7616e788a3c1138ab9e0210f2b10f1d095976a29c9d4057a1cca3bc5475294ae82a445786a5460a10e7d52aa5da2163fd5691083245fea95383fe2b3b2022462a7caac1d61a7c9e53a052cf5231909cc4d26173414ec5444d4a82be423f392b83acde0aed8d8415ce1312bcbd0576c541ce93528e73ca2a9d88a640409326f80922a54e94e11b52a74a720213aa54ae5f0b21dea1532b1024690137c2c11d46e768d26d525c901038a74dea529d327b03ec2cce0ce9b0a928c2cae57a1dda24413b3dcbcaf8a81ec9b3e65e1f26147c049152a75cea305cc465e93a42485ea274274faa9098bfcf62765eb98a88b89d22e99aa96a753d421e46978877a81f31749d2c4989ea9d3246845d1a4992c57c8c97bfd3a7b3ac7c0eb2f50833a4d321266d2d55e0d60fb2f41aac750a751913418ea994ec56720ff82c8c15f5d7fc4411a2bd3a7b21c93918126593d882a9c919d51b3d7f87f04caa5fe0af4c9d53a7b2ac8797c7c0af49cec49c8c416471f3d81153aab09d55aa4b91462bd4e9997c54242795484ca9c48e3e7fa4d7222a82d7c2653643cbc20b2398c7cce13d509e409398cf4f282a64eb0b958f50f67901c53aab166720ea933cad41acde9192f48d5645d26a909da284e4f31742c12f57927393cd55153aa6602fd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0x200010108060000000000000000000000, 0x2a22c6f6200000000000000000000000) :=
  checkBlock 9 9 16 0xdf3d5387523ea785835e5a9b438830969d041a76027955bf4041cce56a7828932162be2a829d44ce5e16735a4c8757c05ce40429e3e80cbc5588d0914ea965e4982960291090ccd1a2032f52a744862e93a5bd60e1ae3aa1c35a74a7054bfd2f959176b8b913d2ccb43fe56246ff3a8ff6b9e47f8ff6ba763e0ff5396414eff3c8134f3238f9d41fe795382e63a7f9e53ad785a340af5ca762e1371f42c15f0b95a020feaf3acf4f242d1f09d8aa173b0ff4d88f9e55e3e9d6424b48a949858af8f91f7fcae0a937e9ec8088d3ca3a47e0a202798390e294858a53f9ec41883085c7e97013c88382a4c538529fca73d8809e5270721dea888b92168a9d4474ea4f49695e8749c05ce05b12f958758f9ed4e0b94ec74959d6168d24e8387b23a29ceb1f41ca08f701918a946c5391d8d9e4874162e2e48f8af959640798e8ee3e7515e4f4758d8792bd0f0185a4dfa8f06d849225784ee5a91558a10ba3d83d9a4739755e91096a850603dc5cff2d48bd420cf639cea236f95095e1ec9697445ce7968419ece72eabd231549806b3da0e52739c44ce5e3f848cf73373a4422f333d9fef53f426e2a1ea8a9844ee2a135f21ecf2af285061365d1ec1ecc220c20c9af939cbaaf3fd229305f8a85f3c82765d25cb5150aa6f27a7f3fce22432f48cf90ff2903dca4baf5089a0e5e4bcff1548aad3a083359ae6f1fe1fe59418848f530891bfcf33d6b9ec1ec3dabc8f4188348a4c3f87e9c53a4984be42f54552d20a9692f919fe7148aad4ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0x200010108020400000000000000000000, 0x2a22c6f6240000000000000000000000) :=
  checkBlock 8 10 14 0x26443532479eb1b0a976c44888f5096c445f9bbb55284cacd704b622ed3d5525183b6467b03b4be7b4ea8d220f54e9eca36ba34498416369103fc6d228910eb15ba8448dda11af53b60e1017c93c24527054344453a2171b82bb532152f5153010549f24d2867a0baf580a440e30d03d974719ec552205d7aa44a980a243fd220faa92441dd52892027f9ed0e1227f82bb56eab054cf4ea23d130ab899dd3a26e89c0447847ac46b42cdf39518a90f617d2d32942af00d76d33c84ca96a749792f2bcde55c062244c4882ae2680aa4ba51a242a51eb15b88082468244e029d22533152c4908a90264e2674ec86564b496aa60311033d34ae4c82ad12a92460223d62b786895cbc54c460ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0x200010108020040000000000000000000, 0x2a22c6f6240400000000000000000000) :=
  checkBlock 10 9 19 0x1ff194183dc8c8c841c8cff22ccd56e939c2341bc2fa8d1a58a64e9918aa8133233dd561ae92c556ed08304ca9d068d9188d5083a4be670e99ea0d5680bf4888469ec1edfe57a4c4ed069baadd2738932ac5599c7fb5c5088faacce6bc2dfa083246468d10d13b83bf506435115592ee97691b1fe23c49a0c9650ba48884b942931ec2f89948a56ab74ccd1f0991566735cf2fd0b10b12da0c914c97209358a6449a0d2e0ff9188ec1d629907f2f8589c4389fc91bfd0648ba556eda2994468539bd0b7e85083fcf73d4a424e528f468932560bea93d9fe25d268d90a12e9047a3409347ca51b0d083c5d1b3974bb51d0e95087496d3210b9b94e7905f3d825c1ddae946bf40b137a5c937488d256b11364dca70e2b1469431f7e90d126e976d16460fab102a653550a93da349990a8b11050a0eaa1268f2451a25755049a3cc24ac95d54e28d90847d1447cad62e9739d44b62206573c44fd908fd89851e336504d9fd424bbe41d51e1955ee77483a646f941c5cbfc25f0d9183fe32938988374a5c0f70d4ae5e09dcf50648955d22bc4ee1a89a572f2031104797cea48ba47ee74c824c96e93fc919197f874c648384b7499526971397e82a9bdd2a101f96cfa08389ce5015183aa3c0751968e8f4be768374b9d620808ca5f889ec1f506258a0c4c97a6cce3fd120d658ce5f204d9fcba672c552fd0f61fa5541922106fd5384b65e7fa0c89898e708373cbc41922a74043fe828e87773c4cba032a4cee4b06720d0137a3e7f9f5629906f409134d8be39c899fc7b95883cec3e4aa7f0ca04a65b6baaced472acbd061f27f39c338f6226831ec9e103373fcbd22e955c5447820d4620d626f1521fdd2935092f1073b10b8f83f8ac9e4a996c4c9b9789b14e833dbf426e5e3fc46cac95a0f2108695449bfcbb134189b226830ba9196ba556f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0x200010108020000000000000000000000, 0x2a22c6f6240440000000000000000000) :=
  checkBlock 9 7 16 0x146b7058c4d0e0deb15180ff2f8990715226932c56ea102c542677e83fe269322444a02a95baac28e1625e5baa5630511b0b6e94c83a68e2572f42dfa9091b48a64498579ec2a32f74a369921d061ff2f1d2b74baa60a0ae9946c21cfd2de3e21deb2d1224b51f5489104c9d52e2c70d4ad06a997828d06910a6add064b92b14658a0c974caa6360a49b4a34c91b548a32c44853251aa5072b7ec1419c4752eb741d52095cecdeb1058cac918d82c63f2b7ec1532ab3ebb404ca8d070d53848e56591fed78f814f1d449647fb5c2a4b26bc2cca42c3a5320b6993c89eac40ff53ac4f60b62fa9d3279a2a37233a85cbf40e6b155814e598e837a8d06a908317cae9112b41a3afd91a640592ac748304ba1e46b97e8484aa4bce99695d226507eba44cd14aa7576850972fd0758d8a92e41ecea4f65b2b1320f2938f8fed77e9cf0b25a28f517f82133d3d9e6225182ad22265af2d0ff4189348aa5d20e951842cdea31d53235d725523a06f8ea64ea07fae5179e9edae797ea9c20c95a8c9709995ae46d7e886c844f63e1fe5f958ff23e909eceb1b25e53ba5223a4236554c886d55d2830831d4a74c8a8cb5d2911d2223379685f1fa90bfe372b54bb48ea5603d9d5532b20d1d4c88ec244ad52ff08354bb636146d703db5d26509466d039a3ca3418065479473b41a272d95aa5d21e43caa41b4f22433796ceca1023e773d54a0c8588f0f6479e6468d899262a93a5fe750a72e42e51e938fc75fab18283cac42c51e053a446d509748f7483f63b172162c4dea151cb4588b154854ac47c9532f518b10ea46dda589474ae5aa974c15ea8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x200080588020000000000000000000000, 0x2a238262200000000000000000000000) :=
  checkBlock 9 8 16 0x256f12d6b2a12b4993b41bdda4544cbb55a82836c15118c89584794351ad97e1a174959bced0db052d476ab5baa9132157198a840686795a838c653a14656497879133a799d432b54a4e4b1426b43c4c42d4644c4363a8f23552028e1a8f24eb628e272709ca054611346a16a34155a1073b0839da3d63193e84cd27858d63dab44547b25a22a924d0f09047cb50e0dd8cd0d2b878929b55a27443a43110bf0f0853c6a3012b64e08930d6443c649592106d4ca1c89a8a5a4ec2c1dd1e4490d51886d6cdd43aa413b2f2e8d6c58e8549dc8a91562843cacab5499c24f0d2a98a12f87c35532d0ab339464ac49aae228aa762624f1724e0878ca8d5223c1851aa356cec4995246aac1471d2b6ae0878ea73578c92780c2e12a50a7cbc274878ca8c25e3a8cea94642a4ce97a950e10e3c9c42758a21d531d49d272b258931290ad38a950e519272706f388ad286875094649c64c53581f5e299274242710672a95c934c80de83909c53b1922203cc75bb2b4990e11d868568e49d37926794caa43892b4eb14f642443676850e61467d8ea4e9921e16af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0x200080188024000000000000000000000, 0x2a238662200000000000000000000000) :=
  checkBlock 9 9 19 0x2d51a4ed5277040a74a133a0c0b66f9d871234d6a3115389524688ecf56a0f6a92ae5f09146366329785aa3ca10a392c8d118588287b5a9e51a1155191e1bb2f2228f9592c2340b5809bb45454aac9444727b023d6b4337a230b5480c995cbd528c822aa9649634f5192c339ae262a454a3c929259387154a8c08c95239a7a8d927b1ac4cd239292593a230b84a1c55896c960a1b293cbc95c14152673da8c25c8c2a843cad524e98aed8e880c9449e4a80cbc2d64b05848810829dc8728d1a0ee8d409ac176861c4ce2faae26910ee49423b0b8aa12651bc46612c94382034b85a1d053151e2341c602c923c45616d9428314376268d35a16770d62871920b0b508e2232849ad1a872ad220aa49c8c9c50e1541bd1a8f2dcec3892d123094351a1c4186128d378ce6b02aa14de49c364ca2c4de25d9d0e1540aa873294c6f19d1f0b51a943592b4e8f9287195091911935d0d2f1f22332b0de6b52932710415baa195aa50e8581f2814190f19048a964e20452a46326b048a9543358de43c2d4625f1d3e4ed2563164b0503ac34dda288a854c5592393b50e990a98e91923a4c91197c34f29d1114e83264a55064d0cab3b8c8c985a8cf6af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0x200080188020000000000000000000000, 0x2a238662204000000000000000000000) :=
  checkBlock 10 8 16 0xf6016d073b46a4f2f10646ac5729d2164b656365012568582dcae772112d95848d463b052e838a12246324b1518e8366a31d24699c26ae41425964164972b1ce4f0b2350e42485c343385cc353b2b0ab0158a9410647ae40d949c4d4aa949cb612186abc0aaed43a3476880bb4214f28ab755ea9314f61bb43101455ba913142d8066773389f1349a955621662a94af0399de1a2bddb43093528a5579732b024d4a9d2d848926a555c4c6e847c9cc55289dcb57257876abc49cc98698aa5192b99089391b0d3e4429226cb74c5899740474af5176a35193d8a0c050d1b248b748523616870835cac64a99085ac632226a91194895e43b25ba76886abc24487898c957b74ed4284c4cea90de4c448c255264846c241f552938e26f08d6ea3cb73b037abe420474c2dd4367709469ac12726d6e1a80c2d4a043b25530900cea5a8d3e6257d2c2950946a2a152c920c1ed5e52d0e1a4340917cb750d35a348708ab75926caa6273b9781933b86abd1323a23a388b75b9dc9c11d999edba528163094ec54528a58e835a44a564b76771902133b649cc8f528276dd64a44648c92465a4ee12a53589d193093da344890d4e884a1c4ee1242527ada86916e8426766b1bc55e1b431098e88488d64a1f196ed9c8082ca3b5b25a3d4b0b92a8c5c90d0ab6ea1b130a53584eb74ed2d4f6b90b90935296aaf055c36426ca7657270dd2ad3b193881732b8ec344253a50ad41424cc750e0f29d5cb742764ea58585c95e7502f974f603ca14eb0d5ca748987b11d80a3d7284ad420a678980de753395e226672bc82a1d26850be8085892d3a33a3e5621b3113ad98587755a95521129d2022a6564e854ac6168f2424852d034caceab535813d0680a146d20aa93d83dc353a52abd8b11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0x200080118020000000000000000000000, 0x2a2382e2200000000000000000000000) :=
  checkBlock 10 8 16 0x1257c896ba56a17f13474ff6aa6c8689b748959372f08742afc938e95a952af6a852887549bc0d6854da12bf0f621d5217e9910ad512242ad536af8aa4c122af8682654a6ac350911187b7642048a6e2add06ea1536d55f82964ad50af519321ff215a8a53fdab0d4486a82156a425ab4390abc08592a953221b272bd096aafd270b10a0bf869d55205fc7512f1929131138a91d92a254607b3aaa4858884dabc2bd3654c7410ea505d4dae65a855a82bd524da4c24d4b1128dba5b89728c252af51a571942c0875a90a3f9792f12f958be7b44d5e9b125023ad4d72f4d90e06b57a6e1293812d365bcbc4250e4192f4b90f2bd370d212dd899d55a12795c4c2157e9b0434eb27909e251abc4252e102af4d82be129b264eaad0854d8851e24be127126d0e0bf8ebc51217e7109e9949a94848449c54a4982127557a4e1625c0d67d3a8a19e526af17d36b56ac0454880a148710b4690f0d5181ff339dc250125e25af942a940a5a3cee130d09728c3e50aa5424ff8c96f15568930bf4994654a1c152a343892cbd2f0908aab50d09dd1e1a7321d2eff0a6c050a4988cc241862a2673b849c42130d8aaa50ea56aac45684ca45d206ea34ae919780cf0b4ca157e0a392bc422a56cbcaa061959b5aaa906ac84a32fde215a7d54a6c24b2f4681373197b752d51892c3d6e918e846cac85c944dadc2663a3c64ad50494eb0f48ba415e5623435642a98680ae9997899217216acac5b86aa353605d48c8448a1cbf4cc9426c99928495364ca1642e9a8955fe1364b56f2f10b32a8c51bc5720bf4cc844ec42b54aa5f8d5035cee4a85a1a8c6a8a307592c2c33a4d0a3a422b25404d674a141ed02f1569720409ae4aa30448f64ae948a6c0bf4dcbd320f6876aaa55eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0x20008010c028000000000000000000000, 0x2a2382f2200000000000000000000000) :=
  checkBlock 9 9 16 0x754744163a0f67536ad49d075263055496a204f94e80eb1d9797420d53052fd1e17f013b420e1a24b4544e032911580907172421130d4056a549d50b1109d0a9a685a944da4ec4505959272fc3b552449fe7b13a4b52588a0b2b4183da0c298419a4db05106ed48ba433880c764e0811d687293e6261d44889180c7428e7933c4e9623a6711d4165e830b58e84be2681444ff476520ea790b529a4467829ae56106ed4447507554923050755485ac05054883caa4b59e87588c7409e8e92d1195bfcf602d642758ec044b63a7fbb408f5a8e254d36570585b0435a0a1ac80c5d0537882c6420632859f244afc416560719592d0b32898c2d7f114782326582a3d5aa50e910b789e50525882c2c3a5520be79858f1276e930ab4f63a842aa407525ab51e7908f0f1859ecf2814d847657210798ec040612fced17418f2e9101288a2c45150aae98ba053a0195525d90895a17195fa3d4a44c3c9d4ff08ccad064284468b5538a750507b3788ec34ea7483da0c6712d3cc760aa929526d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x20008010c020400000000000000000000, 0x2a2382f2208000000000000000000000) :=
  checkBlock 8 7 15 0x3c56e11e4b6a98423d6ed90ab40882ab51e15b13415e22dc8f6c9b423d5a5b90535a446aaa44886c9e2732456e41436496910f647aa65e484769e2a96a83a95a8f2660ea8f2256e2adaa4c9cc11e9997aa42b4ee3da46a25510b9b824cdf4f20b0f1054c96f0d26921223052fcbe43c589b4919288f17e9112f355392e97ea90bf86848afe32267254be0b518e82fc8a95278aacfa9b1aa932462667101479aa21e5fa046aa4c4057e8f08ca6c8d408d534bc4da23c82adc82c2c6b105568f68d08c92c3b8e29992afd224151312b21eb12fd01478f711087a3c9358b55532d0890ceab8e81b31d97a765d1398693b7cafc8b88ec36425fc451e1013baac7b08ec9e02869f32508f87840c04b217c49c4ccf114c887c5cab093c8d3208f3bafd218cc05aa9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0x20008010c020000000000000000000000, 0x2a2382f2208400000000000000000000) :=
  checkBlock 10 8 16 0x256992340d6ad9783796d322562361e4b5ba5c20a796a84065e3a9f24f6096e9304c99cbe23b434bc4e92e4ca04418e6b7878670937cb0478b557eab17e2dc4650d469ac5fc2e5210f46adc931266b24a1328f60c2e0a08d97a4c2361eb704add32f469ac4bd2e3052611b0f5bc14998983cc352d3b41032f94a322b5da256970d6bf49b048f13a6092623c279dc3b5052fa34f69908f9590f469da2355a23cf60993ca3e16b78ea442ac9d2b8ab3383a4794c91b47022ead7c9e51a6b20a2b4f21ab052b81e51aad354d71d3d8ab20a46d4420aa95591a15a409ac80b548d4ea5b1d055b553a2acce4bc4e5e07797ba41d2852469196ab41d32d3b8ce9922a25e6b101a19dc5f089c568e675692517c2fc4c6774aac19c771053bd6d13218809de8e41452e0a7985ade1e16b1115a469257c849cbc15ab748c960a7904b2d4790be99043cb75b9dadc860f2929d526e910578869131929e417c86e94ad1a1dc20a79246b626f0d3a486a1f5b9d90c07392c150d404f30b5b8929e4356430116d272704c926a92d42a4ee9d2e90520a0b721d6e1a5f0992769624df282c946a9260f949d0e5e2569909995b5643013cc751e09d88a148f0699681e4eb25748f909d8096d1e2ba4cab020522572f8ce042c4662671e48f8581d275479e49149a640e93cc84ea4e4499569d8085599c55857498e72b0932053b01899011115583cc05029d8eb557e9b082afd2220af11daa909b4991a9174843cdb15039a6c9787bc411ae94da456e1b487bc48287326e56a96a8ed0a95892b5ba5cab074aac749ed5248a6425d5625c4da44b15b8831d43aa6daa0b741937210e93d882afd06a90f6914cd44aa09b90d1c2174d90c944341ee672590c14f907b548495f28d5a849556f978ab490a4a1315acbc7b829f2e907b4d8975890b12582a1a750f6834c84dc844d856a64933dc149e8998ca0ae95488d0f646c652512b3dc15e2d51d212685cac5365705048d351ae99080a2e9829ab0f1252ad054dab5e2b73c88aab42427b2fd321ec49a648174a4443d0a0d6f9568ad15649923257482b676e96aa6d3a07b95a6420b1d5591d44438a2705959d2931da4852e20b130ed46899928b789cacea1ec3c879558d6972a42ae2641455c4cea998e9cc15a2668aaae3b137c84cc84f1769f40bf3b4b84ba34d63d88cd7456c15d224271046cad2ee912b4983da6435ba51b2576a4582ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0x200080508028000000000000000000000, 0x2a2382f6200000000000000000000000) :=
  checkBlock 9 9 16 0x47c74ff121a3890d263a93c144a52182856a6e132508ea3d6a548889fea14391d0f6ff1bd330d01ee325a9194257e875288ba042fad5364448e9e50909e9e6162043d9e536ad30403dc84f31d85889a15274da64eb0120a406160d6bf1d4e20f27b07b3c97e0fa799e83d9d5fe93c2c19c0ea5319e7b013c81e51e535fa6d322fc2fd0e7152905084a3cf6379d40d675a191c8281ec75949650a0753dc2cf29b5a84dcf30b0753c9d29907b37ca43a867418379067b26e2a23b2b85c15529300de831d65293358ff1070904f41ba44256b013d835a8c06f3a9ad2671938419c423b0151841ca4ff748809e41066b87ba4e27b0455026b5191e023cba6174a0c9e88f419c4f73b101145a1a4ca53585fa951e13b6e89d94794d15d2613dcae3208349cac3889ec65093c90f2b48ba0c6f749ed5224a2b54645e026b1019088b9acf223d6a7b0575f86b1093c99cea934d8465fe41294494eb1d0f219d7e9095948633090f213d465a82650319099239e491c8411cf2b58e92916b2109327afe130185a744e64a182990609ce8678c050d8e84e6863dc95fe01d602bf2ca7423a6d126855f946994d843ab449849a0d0f0d099a745724cf64dba552ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0x280080508020000000000000000000000, 0x2a2382f6208000000000000000000000) :=
  checkBlock 8 8 15 0x3da94848bf4261a60a2616f390b584a6d1d4986ec641ed5a08156c94ea9b4ec5414c84a24b221a750568eb3986a221331d789e422a6b6ea767a494474ea1d53a4961a1ede32b9090d060c443062275a1cac1e2c14c94a0869d4a6a1264f224b434ec757f0b056c264e10986ab50f38821a849d4d72715aa18fc9390f54cbc1054192ea125ade764340759394c4b926b73cc8488a0a0b7259e61aa91d29d95856c2456c342b61a84a1c9385ac41b5325288e91a7508ecbe56835481ed531d12b5bc841d53252821721919bb2b04acaf414384ae7a8d74c3553512a83e83ed24e93890620e3b2b13211b392c895ba4894dc953a13a549c4789ba30c74448874c9264ec9582ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0x200080508020000000000000000000000, 0xaa2382f6208000000000000000000000) :=
  checkBlock 10 9 16 0x1ac1da9916aad47a1e0ce891da9923cab5fc2d1921a1498acad122164ad1f054984b8ad478df4f4bc5694b04cce4dadda8a430d76aa427556519010ab6ea7632055d0d32830de933881bd62a124d6e4688aa84a306b156bf499c48d10f58926a943c4c5883aac454c2c7b478ab5f82ae3228e2a9d2c416f29456772f13a1c4b7588933da0215b190b5909630185a3c0e29d2c506217198eafcfa1bc20676162ad859268f0714088d24d572f058a4d56bf43c24408f64842567554932877686eaa42064a3aa745a8dd088a24d63baac8d0889ad57434ec4c8983aad415add40a762a0816ea7451d56b580c265e13a93086ad521274ea111414f2750349e4a693276570b0753c81d493439e56a568754ec044062a21d6a10eb52a51217d3a2023a9e41b5baa91013ca744e80b321859d4f2b549c7448e0221c406430b4456a1d243ad512074a0a6d3aad5260f7210eae928d3b094784eca47d12624e2b1309d12f49c56272b4241d4f21d478c9ca336849bc5421d4848873ca4d6a0f3251da5f08f3aa4c499da44aad3b1d0a38e8750484b6753ca4e4e0adc5c966b08f3aa4c44512ab4e8894440533aa3cf20f32b35a4d6b015fa6c5b9360a996a33152c45fc2e12054c9e2208f54c851576cb44986ec9e228a81c51e35c851576a741528758a2a679591317e4264a86c2c8985fa1ca92ae16930a95585fc2c42d7f1984a742a692132730d24ca6cb72a4be272225369d929ba0dda8aa61aed8e844e2a6713d90a2a4e421d531d86a4aed27648511464e292854a1e26b10ab42e4e2432b7684e677193b5ba89a761e0849c4da2170947ac4f1568f10b190954b511e5062e1132f55885955329d026d0e51a3c204e644afde28a96a1643da64892928ca6d3b1d0f14485fc6455adcce26416b4593a32711029b4ec4ca19514d96e1363f0b185a5e8745d1e22f2725eab0ab27c2c4488bc8c8724eae4662a9b5fc2602a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0x200084108020000000000000000000000, 0x2a2386f6200000000000000000000000) :=
  checkBlock 10 8 16 0x416131d43d4a10547c255a4cc941e6425a824b437fcf6131121212548c14bf4c9422fd56c1105609111565f8674292548a64a14d8872bc0f6af2c9235112b82b055247484a3cff17e25a8f132bf8ea1207b5a9e5ff1102a51e5fc750e16b430ab10999c7686bf7fb06169307ca6d6a5f844e5a57a1442922a313942922ad528912fc15e8588a12a50529229b9ca3a60a64ea09138d0c1e55e4d92ea909b9689c815e6b38ce54a5aa16271122216b0b2a63ac149c043fc85c24137093aabc4947fc2c9b3aae62207c9ad36ad30556424928899ac24e572524284c2cea8bae443d4692be51a45437aa486a2aff08ca352755824dfebf28e16910488ca3a9c4f6af02bcf73351ae53213b478ab5f8d725049e769184a1e277398ca8c4e4b5a1a32272995590f46c4417e8f8489395a1e17e51c9d0988c2c44d529389c87b42d327126d461aca326c10b3938c4e230152a74518ab4893a435fe26451a75113057209cab4a348a4351051ced4a5ca741d5320754cc75057f8274eb110ff4e89743c95055cb051a15a6913a4544550ec18e82fe4a8ab049d7fa6421f2596824d0e9928d82b9858ad096a950a24b3b3fd3af9038a751e88ae44988eafcea42c1ed5e7fa4d0a1055c97457a8d22994d887c148e857c352b8ace45f8bf8ec04a889980a8c4cab47fa3a5cb0552ed08ea6d724242143ca751eb98884ec6443c2d8209d54a4e5b05199e1687014160a064b0543420a0f275479275f9b64a24c47c9ca360c761691016d26bf3a8875684294485afca30a14390b5f9471d44cce20a4451f0b11133a1c12f3ad0e3a0918e94d7e933ca6d322b4102918c9366713a21d36549ec3e5222228793952222ad4dcbc498498ce754d82a90b3a90b49e0a4ca449d60afd561222771d51c94156918e835a152528df2ad0878e84788f48c750f92c644381ec74246a24ec3c878a897420b1d3a9cd1e5592a230b07ba385b09d28ce4ab48e5e0d6852b47b21e1e19c19cc2a347a6c10f1d44cce4e84889b33cbc8f51aa54ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0x200580108020000000000000000000000, 0x2a23c6f6200000000000000000000000) :=
  checkBlock 7 6 13 0x91a797e75216a25f11b251b211b512dcbead08d4892154856a4428aa0cae1a1d54590aa4aa2ac770434e3293a83bc3c0f67535ce4a8c864a8d28243487c952155838c3c12271869d450e1e2730d485232546a6d3a2621233992c8448890a0b2b15650c7b48c951a0f6915bc3d82ff049a153212256a6552af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0x200480108020000000000000000000000, 0x2a33c6f6200000000000000000000000) :=
  checkBlock 10 9 19 0xa797e5f20a10f27cb56e978a1d3d2f2fe62a5046cbcbf3069208d3aa1c3051a11a75548d925b152fd360994e9b254c8454a1cbf52c44be304ad22256aa52f09397a45071d0650ae8da888d4e858a755a4bd6e08d08db29c50b214740935491a7190c1582ff24620b2d082a6d4ad909997a76222c488c156e0b788816f1d444bb2f21ceb55046aa4b788c1582b913a264c17f9110d988a3cff06b3dc3d722641ad2e56847a8c977c83daaca344932c109943946132a34e83dc3c51a64f960a441e255156910f69d4c88297e7525e3e489559328712f416a22ad327ca4582ff048cee5a244479471d3fd3aa510e25a99415e225b3324c23e1e41ac46b4e89309321eff97a0a6b1224bd2e8760ae51a15b3b2ac47a1cbf02fe47512be3a0912fe5e57c754657048c755a0f6a34e86c94419d1221afd050cead08917e9d3663a56811e9d28ae61ea35284394619d7e5795d335b15e0aba8bfcbf4c82fe3aa52e49d47a4d3623c5f84e65a6c9651f2b244ad0c12765648ae44895a2b54aaf0ad58a0a608ad1730557826536675f858ce428e72af2fcad8bcc48795e15e9950415e995fa67394e82fd57410ab2650e5197e8d60888832d0d1ea52b456b04274b947a8c1469d4dafdb31d07542895c8522126bf4855e11b2b126bf2c53a2c55a2644ca342ac244f68d95c84126873aafd82ff858a308952ae42728f52852a8e3a28cb13c57250d2f0971053a974b14ca525c955ff51023d2258ced4a25e915ccb412b90bfc21e754cae49e51b056f251622e54a1b27508d90a0a914c8912a55a03aa3532912a492c142964285ac56e0919089b6cd0c91aa40ab4db650ead0294ea8f90828d0f1d2955a146d914348921414ea6ca64b992d44aa15b3705fd0cea25692bc6a29b2dc52932112a526536294995b81e2992ad1428eb6a554c742a60a20ab723c993a8511052dbc54ab93385fa6423522a309946899528fa54811b3944c94ad4dc742464a54921468b156bfc8893213b47c956208358c944d87d224a2a551ae53a05fc94aaa52e490a0a51882cdcff3788ec957e990429d51d4ca6c4d89b42e221ed5aa957c34132bf28d3621c21ef152a8c52aa429546b75c816e57a1a6408f49a6d3a609e25bc9413b25a0823d369d0bf4caa4b716ec1aa9d492a2228c42d468f2ac1129d92a22bf4d895c8c96c455225f215ba963b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0x200080108060000000000000000000000, 0x2a63c6f6200000000000000000000000) :=
  checkBlock 9 9 17 0x2fe229b47c34444ad4dc24c12120889e4f69b4798289109358f242c2890d3c9d50f5c8bf0f23dc2c42e1a42e227cae51e06b3dc9404d94c94eef908893e4a253257cae5820c25524a1ac1fe4338a6c7b94a45d29d0715785910536c26162170d23426c091ac9555f0b4561a46a1c809018495ebf44885c35011178097426e02998849de16bf4e854909859d48b8ea3e50d47a741c42fd1e9d4d9530188a9480810eff859e43ca74ea4247f88795f7fca4f94da75d20eeff0814885f0f3114dc0406b4bc9cfa8584b9d5114da755a0e23a50948a750110e495ff0b60aac03ba3616a59390e57830c35153c41e63a49df30110b8ecc442d722130b8ec153615f0b0929ddfe579d43783aa6d5f01042e1a9b5783c87557a6ca980a14436162050e087294b986c2c13b0d9b884c764a415729b3a895c9c13ab92e886a14b93c97e9b2a6028f8888ac1443884c55367507f9ed3a44c7cabc1d64b154d952917490523a1ad227f97325035cf63b01029afd225c81d64a2035f8ed0d5e4703e973299791e2267d0d6b93a889a4e1ddff2942c1d4d6bf48a358293 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0x200080108024000000000000000000000, 0x2a63c6f6240000000000000000000000) :=
  checkBlock 9 9 15 0x579ac1e51e21d5e0a542ce4214f2a99ec34235828aa130513626e2a45c109559b48538a1c0be8738a442d95684a6d4a183251138789ca950a26553410a942536578b702fabd32a93063a793ac040de5b898749ed2242c2a4ea92899aa5d27b578971157c9026b1e40bf134c902748613da443a6223e51197897115474ee8123b118781f3138ea4a496168a9dc5f7fa6d569d02dd06a18484154616f3b979bc46672a196f0f01bce29d86a0aff0ea42cb78a8b782c24fa20a6f26625f2d35a151510d3cbfc28e324164e1b4d61fe9728556142ff416170943842c7132a1c1ad0b3292f043cce5e8d01bd1b3b30a3d470905519e3220b2d16f157ca154ab10b193855a5c9938a162ac89a6522213110f9ada16b74d94108589be50b1322269978d44162873685bbe523095289121c4450f0b08791a229b05d488790a3a1e5f3ac4536ab01332597a444c8a3cbcea9b3c8f924b0f89adc44d3247897c9c424b29b42d0e132770509dcab2aa1d220c27d24546a58e849682a54a44be571d043956a54d95226cab5bc4c88847ac6322c61611eb144d6f09216c18a825e91a3c74495371101de1f134da1225e91226080cbd1e794d9d63a88adc489364ac9b0e94885f23d37472189d85a64939095ba328584b9467143ac61ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0x200080108020400000000000000000000, 0x2a63c6f6244000000000000000000000) :=
  checkBlock 10 8 17 0x80a6c277056ca0212c58c8e320d936a1c274898aafd364685f84dc553a26db25892c415b258cec875b04263a5109d8e90595c6458a3496234f73316223a872fd014d8e29315e084946026d6c9224257e163098a82763a2fd5e8911ab98688ec2442a4c24e8736848d44bad92c50d82c2c5584868701454e2226101a8cf5266cc5433a153605d89844e829d86c5444e0ad917e07786d0626938a1974bf2472d8ec05524acab07b80c6449e021f3154e926710f94985f95c93808a16ca6c0ded98089126217ca0956572113a136850aa9d2bcea11e7524d22bf86893893cae1a7510f127a0c76a2d94b60b0b92a64173194e88f6c858c6489b64f9057d06261524dd3613018a84b5524dd04898a9054d1e5b3b87ac50109d9451e24f375f86f57c2e1a10587846a744db663b3b02baa5122770f58c343d87b54a4e1ac9196c35afd3701978275b3270676c9278089d878675fa6c8d11a17f014da761229d17f012c6b65710f8a81bcab1d6c84dd36020bf4dc5424ebf8bc04d9ad9ac123053586b10548a3a658c97e277153882047b84a751b331058782661a8295421d2280cdd5e2642661a82a444ea131d1098ec057e202b12748490f4056223a6f4e92c14d124ea6d1f0b92a8c1d68e023e4f214e9d6164e41d5329d8091982a2a2470921eb1040944ab8ea751a1018ec550b58c25713828479b4a38eb6449892c051542cb42870b92c241f26b559014797e535460895f91e512ac1d573018692b4062a9d4d9452324050e89889d053a51b6509057a5a95c7603150ea0b92ec842fe6eaf4b616145a09d6030d087cb65644db28ac1553110ff868496a28f82854c74122998ec848790f86a3b138081228f86c842a4de44d09113429bc87aae1b012021de261233b0912bc4c55c051d3e4ba43d471544921137130f19087726e265528c3784dc4cb98799c51c2451897cae3a26cab898a384c540ee3dc752223c9d92b2ae272f08f2463a1ec8533c94ba2568f43c11f1d43ea284c94e7056c811386a34973b10d7fa0b0b01be1b3b42e1e80a8c2030b849056c842e5a4b217011d50a1650154a3d62b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0x200080108020000000000000000000000, 0x2a63c6f6244400000000000000000000) :=
  checkBlock 9 8 16 0x11e6f1254d85cb061eb70ff5b93625eb996848c96124ac23d52b90e9495fe2ad7e916084757325122c185a4c2dc8f399720ff74cecab4185b8ea7908589aa45f8795ccb6561527d10a26552256735bbfc5b88896f2d25a9942ae61eb115e10160aadf20c13ec4c19546af4c9620bf48c96160ea42c7b4cabcab2c5522fc4788f5f943111134264ae910221e97c4dd2ab4d842a6c5cca42bc0ced93c97e9b8e85fa45d22fcff0d947c7419d1d9c952af085abcf607947d1cd991ae622750089a4543294d9d5d2ab0758e87fc4572488089984828574c3c0aee938a3a849d4035d95fe7121e4ac1b47535ce5ff2574a44035a4e42549d52588ae6528d0ff06c9c50b92a3c42c712ea8d72b103ac4c0eeff55c9c378ab1edfea99788d08d94bfc93048db31d24c24d7eff92c2c49c8da3a1606541c9d26ab4884460229b158c88e9e5527b12693892c762223a7b19d470b5782364a5048d3a96c1fe8d90a327b0851d4b6b14040b1479d51b0b5ca661a9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0x200100118020000000000000000000000, 0x2a2b8262200000000000000000000000) :=
  checkBlock 9 9 16 0x1128d8bbd41368d7884da650ad512d48889a353606136a148957ad44a46b9eca37a83fd12469ec25a91a1aac7f87faad2210d3d956893f824e5b1b93a320f12aa5ad71269146ca56aa709b0773fbe65a2bc1eb2f3fa85fa042a1d5ea122e2fa6d5a3e4214ad3f9129b4643f5ea97889cbd366bc6c8c838a25360fd3da254e3f486a44369fa8549abd6a1265bcb45aa6c45d4225ab549abc568ad5092e2849b44926d76ac54464b76a89715a1129328cdad56b9ea0e2d5234828349b4939365a2840fe8750947155691ad73fc2848728c930154df1750a365af54280daad89a1dfab107f9792f468991331705f43ab50a11afd0929d61e82a4401c6a2753dc961e8684ac1aa4a9b2651b511255b94549517a8a464248425e754c89dc5c9b46c95fa550851fd360f69b0651d47b9ca34ab48c6dfe10e21d261074984b9650e08734d44938bcb51a850ee12eff2ac46dfe559333dc95364e415d3655d456e03dc3e669b4284bd271b09b5b88329cda0d71743cb51a917a812643d44c2910ad1263d8934cc945f429aa9b28a26c9956bf55eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0x200100508020000000000000000000000, 0x2a2b8272200000000000000000000000) :=
  checkBlock 10 10 18 0x17ed70bf4da1446a84226754d805d23cee328326d5eb50ab8b9257f89345c7fcac1eb21a092591824deb214457e750889fd5640ab53617e81020f3b41c644b4aab53d62e7b17e2a6764ca4d5e0fe9b0a64b17e212bf7f95e936b82ae8f1716a5f947938f50a2a4e82224757acbcbf558f69b0f62a2a2cec8c87141afc1fd06b549abc10fa8d651a41846d068d8b81551b2311991ad50f3d851632509041f8838393620e3f91afc6f0a3c6506af49b5e529d16e43c87cbe5a41496aad36088a1d2e4dd0c1174393645d2f9cd34da4be1aa912d97a743d90e4dcea408ab4eab61222ea126c2d4f69d026d7e8c9665642451e531904ae6f3b8cad482aa5069357850c5c449191362871784ad53a7b0a128e5a2849b8ba1c84851e52918f94a57f45426321fc1fcea9d50850c4552936bc543f90510556a1a9720af584a2a24ef510d10586a5ea212d8bc3d057aaa5150a92b51e41415aff82cacab4bc24e60aa3d4ce8506d95821f2d899b5063d52e55aa41d61a20a5fa0c0d68395a5ca33684b9b55b0943845e2b0f049c54b6bf12345cdf270499be461be2e20dfe256871ec91c94ff1ff132a84b52685264154de04b9da4d175f9fe9d38c641059dcb50a236ff4b8ad5087b3fc2fe2e554e9fc379fe8d83fd3a6b87849c8c46e3291bfd2ea96bac44389b5f89b1212a8d28d04b820c3d9aeb68da881ae4a95a361a2dd5190aa4aa5793b0f09b90895a6d3abf7f812d8b892c5cab87a34be2acbf4da7421cda45d5612d438a8c840f68735cb49d46d6c9c813ba8cf51a42954af276422ac43887449624eced2f45e5a830469ed2f7f96e558969ae2f2587aa5eaed12b5b85f95b11838990570b1a88f25b84696f0584cad2e1ec0f67956aa4854c9cdfe46c87a8c1ecf2ab0754b91ea910f4b62e7fa743c47955825b0f3796f17519a421e79468f115684a34b15b890a5dfe737a87caacbf020b09469e2ff2c8ff89cac21279469fe55909828855f9d423e7a2dc829e225e32ff2acbe25e22a5d3faacff89ab53613aff084a75060f28f2755a0d69d7f9ec948851e5370aacbe52835f846d073b0bb0554a4d5ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0x2001001080a0000000000000000000000, 0x2a2b8672200000000000000000000000) :=
  checkBlock 9 7 17 0x1213f61eff13387824b0fa89560a15182cbcab7aaa48787b5584baac55a4487aa5eac10919681de26575fe9160843caafd043cab0554bd44ac54a3cff82c2427a553a84b61e418f73b4ad5203b9545982aa5ea10f2abfdfa8758860cbc2460a1229987854c144adfa03d9573392a0b5154c3caa092ced23052b61dc7b99c3d82ff056d072149497c144150651e1e48cb552f576a34978205232f829f24142572187bfdda082c4d0efd0a18a89782c256213684c45b2ad02c55a8f828f13b41e5e2416126089991c21e56a3666ab4b858bf532737f8f912e55a0c21f0578a128d0414ff95a5ce6b17a843d3215a990ad3b9464990f39a360a21eff76846c644b5321828325d2d24d1b0520a3d61eed9592c07f84c14ed569ed2209347d6c8b81828d4bd6c3c4f2ad7f97c3e64e4140da9382a465e25c1158284a34ed1112663211b0909348b060b2b7f9332b699a361f2520a1cc39be61e15aab2530f7fc4d36c5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0x200100108030000000000000000000000, 0x2a2b8672280000000000000000000000) :=
  checkBlock 8 7 15 0x49c34fe85024cfe8343d0aed04bab60a86bfc4788f4192b11aab628975687b0a711a7b37c3c25d8a21e7b46aadea232c509730a348ca0aa920a20a75468597691944c18a75558ab3dc3dfa569543d83aa5c3da358a1430556c25fe73035bf44bbb43f4a97acb41ac9790595a85fa750f55097e674281d4c2ff08f82aa4f524a1ff0f82905768ed04cc947b7f92576c3dfa5521e25e85083a3824a592ac3ddaa97acb408f2a9534707754a0e0b094687e84bd1a853f60b1310584bfd5a87024c50c5e5af542849c54f502862f153d47b379553a093869fc10ea13fab491829caaf59e8a39bc106632324ea21267b0539ee2e7f2fe128d828051d4e7b36a360b092a48c84caa487a468d464828483dc3dea56a75fed7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0x200100108020000000000000000000000, 0x2a2b8672290000000000000000000000) :=
  checkBlock 10 9 18 0x4bc1d5363141c41c65351929069d1360e25792b0522ff096438236369121dfe970af5488dbd4548469d582ff95833aa445dea7fb141ff2f62952970a97a9fe10d388389164aff60a3523050854d95e21c42abcf526d82282469d43fabd3abf11708f8ba4b232fd1a09da9d0b05578931231b0774e81ed3b554ae4a62a34256839785494e553d9f20fd2187b5398b510f69d46c3c5482a6432b10f0f2a95e4eafc057a9cf70f10a0a787cf51a4ba441072346cf7455483a95c2bcde7b029e1f512aa368d7ec15fe9905d548911367b1072f5682632f48b04456261bd82b5498119a3c4d1a913d54e6c83fa341ecbe9292b0692fab61243c24cf24083f52675204ff2f89a6c4d85d25687ad51a40952f5628496669d10f2fa4ac50ad8a92f12f40ab409d44cbd030f4d841526b52b424d3b1548c4c0ea910bf3a8818b889a061e9b4e8832451a2748d62bd5f207f9298b4f2fc08d5489d3fa469e4a57e22e5f9ce0e29292a740554d9225f3aaa4224871acaa1dc1d552449227b41d3a8d182c587bd5da46c4889160ad4f51f20389d6828d4461a12120c419ed1b417a81de1f330999c51a3aa4407738a34b5284ea5683d9d48983aafd239288350c935aa35230d091468bf03d9425d3aa6e82f594a742453214394a34a0bd4fd4e8891f291069a0c341a6228285d4349d94c6482bf56aa71fa50d1b5480ee553d536a9304913d826d22997c81d5364cbf491568a90fe915040c24f1de1e1c47b0f70f2b6829b4e82b4e63f95456a444143d87b3a8d655a8882a4636a91395f82aaa4f61253dc3c750ee714d849c8d229d07ed2421e7b46e527e9d6aa09194c35318289983a9ee1e550359366649a464ac146bb4275068788920a1e5e26091107997884cf637053d56a8d264d207956a5c0a73cbe5fa1d55299038c16121ec82ab5823ca34e6236b5424414d64251a3d851e0b1b89cac89a4a082c95826b97c3c14446835c5e361dcf74f2f88dc1626ad4db15feab (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0x200400108120000000000000000000000, 0x2a3b8262200000000000000000000000) :=
  checkBlock 9 9 17 0x26429d327b1324eb3c33d321627b24acf4ebf4a91321328710ea32c4d93eadc1fd520679587fcae36b713197962fd3ec140fd7fa64cf928295526d244244cac14384c9b40f641c95fe24d1e3ba7562152b733c2dd22f501554efd274f6609ac265fa0b22256e47aa4fd9680ee513aadd828713226442cfd2587e91f1ff0b9292d328b9ed3ab1878879cc42e5a1331b08fa4d3698cb56e9107f2962207f4999e41cad0f478fd0174f65995a1e48cb56ea90279d53207b2e8d69316e9683bbfc1d6bab74b65299488831263aadd52c182a340968710538a4dfa5492b0439861ea312f968938dc156e07387adc46c1fd0f2d2ca1e6d025a1d6ea90b787b0435882a1d32073259368dc156e9146843d3226526b14ea5c085a64264ce57d15fa3fa1cca21f0b828550977e81fd6e67d2e4a870cf5b91e4ae5a43d8224a9313260c3dfb0546811a8f87c140226971f339950eb741c8084dc8c16e3eb733a8d4af1099368af16ef521646d6f051ac8748820a9904bca60ab797a4457895c152e21c12f498fc1532fd3e825e4a550b7264ba91099489fa8724ab146b2446d4a046a4c9f3b4e8da2a454b3c8d04d9d5b28792305136126a554a162a50633d1a3662287478750cf0859365797c54da0ca712352287415321ea046c746a22cecf512546a167535cbc3ea1c25ca946c142450e4ae0a20a9120c489d49d46848a35369960813a9948cbc4d89164852a6c2749648c2d327b085cb4c13886ca953654a1d46dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0x204400118020000000000000000000000, 0x2a3b8262300000000000000000000000) :=
  checkBlock 8 7 14 0x13621c43a6c930934d9a4a30934d94667a065a11c7f10e9706f3982768987c2d1f5ba8c8d083348874b843c87929551b51c55628504688d6e8359fe0f2f4150a1ec1064b2ad2e8711741a4a4b653055b882c2c174c21ec20cba899691f8dadc4b616dd092c5c47d6f1ba2839c94831293d9ac057839ed06494d6cf06b67a9e5a8d51a440eaaf97824c6b3dc14b10935897f074282ba1d0b094954f6348399bd6243a1442835c5c7b42e4a0db0b14f170be879682fca6368d5181ed2b97a2e87d440f68d3fcb41f52e10692cbe530503da1c43a0d1a3eac421cee47c97a0cb146a8d6e1fe772348f92d4b825f1792a5cea4d89b4288bc941ee1e8bcb51a8704b95d0e1ed0a21e8bc9494c6c3d87b35cb51aa32c5aaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0x204400108020000000000000000000000, 0x2a3b8272300000000000000000000000) :=
  checkBlock 10 8 19 0xd515220daa87048cee3608741cbdaa09ec560a4c8092b26d0e4bc2255262c7d4604192cd28558adc7f848bfd0e1629d6a84e8915ba164f63b2501dd12b727642ff60a0e2742250e2031f5498ab72422572123e872c552d507b5489d2430129e3e83b065aab04ec5cd628d0e07d3d9fe8527562354a36289110e2459ea35b86d05882c616b7a8c944956222f2528eb70b73a81ecd6ff41b56a321549541392c9aca70b734b145ba0eb14281ed4b39488399ec39a8c2f90b2168b9edaa6b0419ee9222e859ee4ab129d532d0a30b128e2ea537892c5c45d46d52c4f614ad5048be676a367a751a08d43a8d0704be56873fd521f28d2c58ad520218b2d5190e0e68d04192cd28558834d6c37a8c4da1d82b74b8a912225b1f4384963f2d5498ab724211b2111a14385c965a872c552d5020537431224d9ec7a16e12283a1c744d95226d3a7b13ad590880a242dd22753550ec155c3c162d98792212b58c3c915488d2432b12146a9436506b11521bc41ac4f68592b49a3e3614a9101f552b11531b33e5f2b08d0a4cb50ab192c3d4610a18b1b49523290245566739824cce8da1562d92920ce839790d25e7fa0e364bc909497fcac20c4b6928d58c3e4aa95b89b1560ab3aa456e4db6449893428d2a960c148b84ea4d362c4a58588f09d4698a932ae0e4042762e82c2d462bc06d40c753a9b0d2c50fa1270b0969b1dd3aab6088784dc050f5290158a1425b0b25e26dfe40616592ae7220247d568b966522167fc7c42e5f0145c85c3df29d080c7d2626cd21565f15640a6d3ac16aafc1b28f9097e42c9b23419e8d2cc8411a599c92d495f2bf6a81f30f6aced4649447546d92441ad0520a8f8d83e602856a9fc20a914280eed521672592453a8d0e69c846e72614e89ccbdb29b52846ce51712b90c1443a3c9d92182a0208d439225fc951e20a9d93619d0f2f25a809b30b51a94ab24a03bcb50e519b63a10a23b2f4991a289566b09b2890f4291a879c8499568b8e66b0959bd0a46a1e42d55486909155b642444e922d9122ff45d2655a6c047e3b2f3fe725135a0a0a2874150a4e89d8a26b039cb63a9284d9467224d0a876a8338ff49a028720c9d1367d55aa582dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0x4280400108020000000000000000000000, 0x2e3b8262300000000000000000000000) :=
  checkBlock 8 7 13 0x90a44a9414242918793b82adc3688354b545484158b2512f62ab417e9962b56420cf90c3d2312b90afc4ad520a990c961e82adc1d53224249492c851b0f106dd54b56a2550419765e10b3ecbd7e58833e83212c55a9d0a96e87b1925fa6caaa470b9280ea9954b2505568a50dd42a42991321928726dba41aa5aaaf1219195647d2b29f2f5f82de832f28e47683212fc3d96e4ce0a5f8bf9792e1e2870f29c85b744c96e132c54951a11b2555c8443c93908c515192a3653054895ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0x800280400108020000000000000000000000, 0x402e3b8262300000000000000000000000) :=
  checkBlock 8 7 15 0x1430a7265924bd3d316467b0fd8e8a19fb1d7892f948fd33e432b1321224f043d0de2ad15a13d326494efd3d87ca1c0ad929350ef14156eab15a0ad42c84fd2a44c9fa5696e97091948929627154aae0a1399e9ac56c15ba1054c94e4d96c0f69990962ab08d2c5aa4c8b15b8f92c5569764c6c25d62217215589cd35ba046a6dfa6a9d42951d354eb25046ce4eadd5fa746e882b747e9254da161453f5527b82b26463240967721e1699035ce4495932f858994db557eaf03a93992d05563544688d54a17256e8123254ca1c4752554a16dd97915496424c4315560fdad9ba8d959d41271b469415b9214a58a912b60a11a21e16549560439c51b4937656750874bd3207554c94dd314ee31424c7e7546c757ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0x4000280400108020000000000000000000000, 0x80402e3b8262300000000000000000000000) :=
  checkBlock 10 8 21 0x8d1fa1d44091b0f414dd0bf8ebc4da4b91d2945fbc5055490b24243b24ab262dd25f0548a642659210b87a345b25d3650d56b716223af14c83ac755252b541f343112b74386acf44a6869794143d6e8723a50ca0cae1e5588d64ac4bf5482b5568d057438bf7ca65fa1563dc3c4acab8e83dc3d9e871325bc1429686bf7881e2c59594c35848bc58a09dc1532559cdfa7b020de255b3c10ec93c5064bd6e76524236b6a90a93987b3fb24ab43c265060f6876495682b3e56b79080d645d368529d1ac9082a96524ac21c1ecaba19dc8346c3cf108d87c15520ba0f6871750a82a44b111733e420cf3daa4974383baa5628d64adc58835a1c35867d041ae563db250e8d10e9b5494ad502a65e8d4391d588c50b1a4994859216794e165628d8781b51a8711a7520d7e25f550589ee6697c3e0a47487c1441afde226c0e733aca5e244bb210753dc1467820d1a573d936870854dafd9299a8954a08931062167f20d6e3d8b733d0ac9908a0d460a1fb410559fc55c2d9321090cacaa11b2148c1536588ad242ab37402fd451a35a45530552c6c4982a5bad54d94a2b419e4c9ee5642e5f0f908499d43ab54850429dc933aa957e58a748d86b15a1fb21415926e9ec325ab1b9d8831fa29c48aa5926ecec24ea2133231fd929b9788da0c648419ed5285a1c41854a0d9287c86b60df0f048a4d52529aadd0998a8992449b136489ad9287cbc0dd49b55527e820d530f3da1687a18c90750967721e164da647c84ec2d326494a62b557eaf08eaa5ba5240d68d11a9195a5f0f90846c2c0549d4f6ab264b74692f0f0934c846c750f54b74244266cf0f4688eaa42635191a65bb2f2560993dcac44cbe1f21438a791a550b706b55aa4992ac3c11b33a883152f2f1219da668d4ca44ad8282169997825e9b42d326d314a9097a6481a8a728d8e92c558932ad0e18a93579d57ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0x280400108020000000000000000000000, 0x480402e3b8262300000000000000000000000) :=
  checkBlock 9 8 18 0x6488ea375105f9d62a48a6c8ac2d332f0f91932f35a0aad139136bf8a848d329b82b046ea1e0879d4da62a64b17e8132f1324da0f137a1c8354c7454c85aa3f4a28a9132fd82c3c1e34314148d52d5a28a7265fb1d082a0d6e6281496295ce69929dfa064add528d25e1e2fd3da646296e976ac842a48594f2191854d0d6e17e99106282c93750ea914a09a8d4c846a5c996484f61e8d11d26b2553216a8194f1258f143c12ebf3c63a5721f0b29d1a9908d5f9620d53ea349990b25fb512a82a68b212c428a912a6527e941908ab58b2454b741ba10a752b59f454f5521061c4990cfb191d534594854d1c11d524a68aa3a344294a48b3e43058d8ad046cbcfd3546a976422956323035a167129e5e1527b10b4ccbcd590c3c20cfa28271194851569b7e90f1071d293216aafcdd4e8dd23a94afd214142dcab3f61e78824cd23dc860a4b094c3cf1439ba4a57e610499ee4646e0a5f9650974cb14d5a491d21f210eabf11b3ac14be0b721ed5416426915616e691f4ea415554895b2938899263056ea35832b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0x200400108028000000000000000000000, 0xae3b8262300000000000000000000000) :=
  checkBlock 10 9 18 0x21daa1ab256291f495fb17051b15061aa7e92e1ecf192112a5438355e2a53259e17ea51270719ead0dd43864a4b2f49b55520bf499ab17096202d578a0ecf62d2c10f1710e4962e67b7467b268619e9d051a0a6578a64408cf4bd32c97e88b89367bc424daadd12f49b242421927586a3f2fa5c140574c945ba02a8e59e9964a1d520912fc844888324a91679aaa3629ec7c867a45924360a132c97e88ba943565e93092a1526cf0f61aa6d1d49149b249b829d326f3261a10664a1467ab4996ec155262c6c45daa125569ac2664b1f07582cdd0f07e9d60a1128551c8d9208535aa499091358913e82465e6b4150ac91256a92f80992bf49a6c32448a4cf6192a721c4159293549050c1418a96ea443fa16ad2fc20b1b4990e2470521cf6c90cf8a890b75222941232154b755a0f69b242fd0205fa8551936ad0438f6992aaa41528742d0a3aa45932f21614655418305268342d2242cc51bad5264cf5686aaa45365f43090c565efd048a15270b64c5e4a152c937456849a0d7e2649caa5ba24c485326aaa59237412315a086a95a6b26c355534190b26872f09956860a450615b23495e22a5ba5f83d87b24d5285a644c83da1d52d564cdc97814a8790d0c8f19e4c843a64d5649067b54851b3d8b0f8688ab3c19e913d8910833d823b5526a935b24264265e22b592cf7ea8c0a38b9bcd6bf83cec275fa62842afc8305fb15124db044d84d9d4374ea853e57e9d9c869182dd3c5220bf49b740659cc8de25fbf45687ec7de20de9d13a8522a929d57f0b4c88386f56bc47c88b9ae86dd2fc5688fab5e228c479fd7f0b17e09151ce448ab4bf78b154a1221072f6eab50702b54a6b6ed0c78bf448851a0c41a45e2c567846d0a911055191f11597c14494eebf28d322655b0b0fa092a249e0f11ec155a7b4280eb2f82a64a348a6d933118a21d5209d44bf59e1fa28cada29f410e7f56a4a54a9428d321faa38f91720e02d57883da4443a944983aa4d329b1153565e19e6a9eca53583f1268f0a56a9826b099289ed0ea96e8fd10e0befd32a6454b74a3036a05464386d49823e87499b552d50613e89087d549553251ab59224aa904eb562e315266b25e8ba6c1fb25ad89d152809d4183419cc963e87c2d7f1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0x400200400108020400000000000000000000, 0xae3b8262308000000000000000000000) :=
  checkBlock 8 8 15 0x8705464a87548b14ea3c155524e854c9522a31f2ad07cab45693992a0f514b5220873d858a3c42d0eb7a89472544552242589ec7ca8d3b0f06cab6860b7a2c05aa3544c63e2dd9e24667c3ea2244cf250d567c050e0dea9099328b6b726c11b390a92fb563e80cb546f103e51a91569aa202ad202b71acd514f0f45e4236407c9564a8d488916cab44961e263250f13099d2d8fadc1b4b20b7258ce6d54b550eab136136d92455a889aa1b21567f15522ad0a94db54d6184a88ad3f936d90f90ab3fb655a4ca4433d1a1f5326aaa50e2368d136990874db6446d1a4c8cf06796c9a993eaa546dd0b21469b4c84da3c4da8c8b8a34d88985b55e2077439548b88d37a8c1dd0e3ea65520ff1720e0a32664a658b9bc2c9329315219c996aaad3abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0x400200400108020020000000000000000000, 0xae3b8262308400000000000000000000) :=
  checkBlock 9 7 15 0xc143a664a8d033c95012a5321aac10c192a029d49afd2d035a444cbf64a264264aaad35602c913212ea90bf2ba648d07d54b250e0a2a92441d5152e830502571d4875fa6526dd1212fe2a4e421e72a9156c10ab2f8fec905197e96f11521124cbf478aa4aa1aa754e982bf9289714699afc1d5ba2d9574380c5c11a873d8990a346a1d1742d921dd0b45c32617435b846b043f5525688d60a1c06760c2e86bf5592f11a0ad549559260a1c48e4aab1464be4ab786c3c2dd2e4686aa163261e11a991aac95bcb42dd1a4bb054612e8d28d7e48d0f11a54b242dd2e25ac5468d564a8cbe1925faa4fd1153553262832546d5315532d0bf6a9569d1565f8ab4e95a12343d1aa30ab7cafd8a0a39697daac1a488b9ac3f59246864c8d17789b2872fc153233daac1f275559e22b43567a9907b559925faa491b199c2357e51a740cf5f55a5e2b4264da8d438b70e60f6b787a345b9aaf1518991029d314204968d5fb064a0997eb24182614b81d4d53dd2d56870b74b992a3040a74a325afe031f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0x400200400108020000000000000000000000, 0xae3b8262308420000000000000000000) :=
  checkBlock 10 9 19 0x9787ac43762a325aa992b425cead902fe4b174ad1533eaaa0aa405b89b2546a64ad788996c856aac6791a405e26c88f8c4e6997e89783759e479ed2b1bb2f56d1433d1a0d68d5688d4c91e0cf5b91e8d2b5e215a8f6cc94265926ea82256cf375e2d55492b12b7ea8c3664ab1092bf52e47925588d2ad00655f95dfb2f9588321ecf048caf257e8cf78a34f604b5f9b4a33c6169913b87a2e1baad264bf1ba64c065e1466d1d43da66324f18b99e42c3599e216591f80dd9ead2dcee7b2ae1e8d928cf19ef124ac9375aaa9a8954325465586ca8d5a1e2106f123e2b59ec93dbf447d7e1b3156ec2d32146dd2b433d4637464a64fa132cf1ad5a5510d23ec93c4ab06b2583d8d65167b74da56b54755499c6a851867a8d3345026693458fa341e31f4cb55fa0894bbf45b80ce6519ed5a4a72fd3c63e33e026ea643545bd263e80ac4da1bb430f612e7d8a821edd25ca2559b5ab1f405532d17e055a3477498fa026e84985ba5ceaa9264ad1524b8897881ac971f15220d127755822506554ca364a044ade5a7d132dd2b62a0ab4b692fd12e0ea9755adc4487d155fa990495070f3c40d74b3b8c218546dd368eaa96ab045451a21ea91528d6e87ca35560893aaad82628ad24a8d13222aa91fd9edd0835b8f6c90c56095a6b97819f2f0f180add3212395a34f13742dd326556d141926ecbe56375824ec542728d91a1ec59085486790f07b54d44f1929551a990a0aac2e867b250fa8a352d54932b727a6792f1e26e90f3765f45067aa529a282dd073d106cf6cc94aa33c3582528d3da165592c3c1f28d87aac42e2a0a93bb3caadda8ab45b892aac9946b050e02572f438bf232b94e5504b50e8d2aaa413a658fc2c3db140aaa93689299497c6d2d46b240f64d1f5321926b46cca0ad2ad449d9280be7b87954035ab68a8d2ab74f10aa2372546b25522368d62b3c4b89299e24a656482ba665a5519f1b3051a47c20e770f62add4691 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block136 : Impossible (0x200400108020000000000000000000000, 0x4000ae3b8262308000000000000000000000) :=
  checkBlock 10 10 18 0x11b4cc8cb703251af192a2b3b055b147f3d92603aa34f6992dd1f0509192f511567fa78ad3051e871f2133258590b64afc192872ac3d90e7fa78a34784cb257e53c8f192bf6ec5c829920c182a34bf132c99b82660a2655a8d2fc22a934c88d1d522c992848be420a9134b042b82899d0e0eb052fd260bf6cd4423522c185a641d5322143aa6522c96ecbc60895cb4c14c83ace57e12596a6424b234ca44f16491b236ad0ad92b055612b43afc14682a34bf4c84eafd059b8ad1ee4b232565692b5f83a887569ed2b55c2dfa3043060a519ec60afc4151a5fa4c19c9e3057eab628fd097569923265a19d82870f1326960be914ba8d6f1f2421ab2155a2a7886ac85ba10f489e2ad20a15691909e28aade1a0e72115219f0f17e6ecbe4282cac5482fd332f15ad5909e30d036642ab3f858adc874797e17e6ec865e1e2ad0dd97a1cb12fe2f251625fc1c364979aa8d9082fd32658a8569ab216e890a52b715ad586851ca4bf157153c60f512a9390cf6ea0a5fa0e851ba087119b8bf83aa4272850aaa99584a50a8d2fe0f0f092a1caa216716ea0a4e448d47250cf51c1d1a33c4dcfe67add0755a465a0d682aac1ed36dd09bc164a8383dcbc8f33dba0fe67c850555a440a367c8d1a26e829fd5620b376eab636123212c40a79cc8d0b33e5606b1f9eccf83c3c8790b4c9256aaac2a61a092a34b33936444487b56726b9083d99f2f10b4c9f30f51b744982225b389ba939787183885c94858851369397cad073a90787afd3a2dc42e3e871aca78c58fa8ccf036add0e90932ab0ab9188884ec35333710f1f85afc3650a156d910a994db744442767294a151a11aa75597e444996e92f20ef1043ade3e83aacbf2220994ecbe164db74cf2b05ba650a24282c545056e4cb649d5591123c4ae422572121db30b06cc450a4c91e4ea6dba11e7f055a64ce4ea229b31413a996ecad7e7516e2173748c44a72c59687f6e85bbe44e5461f2f15bc94434aa8d8874166e1f27b24ccf91a151a26e4944b67211778d8d0b92a1d1b8f90567add0755a442642450ed95580fed990d0dba47c4cc85e224448b744389955a0a9b04ca4556b73143160a90bc4ce484266422433746aac92c141052f99d024cbc44961690b76a2122cf09990aac5187f67932dd8dab662a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block137 : Impossible (0x201000588020000000000000000000000, 0x2a7b8262200000000000000000000000) :=
  checkBlock 9 7 14 0xf64d25954298673f94620d0b5ba84b512b2e8959be4a5445090b378a187975ba5aaa4958b704668e6141a35461f56a1468f044c9e568754c240449ee1e87424b206f43965261ec43caa41a1c3d88d0dd3dc661e2327b419e53227a532dc3748343a0b510838c843c2c7f464a64656e7950bfc43c16f051ea0d1a106b70379365687a35460b74397496a3416ea3428ff5b23a4b5472511d3f91d8591add11d5588528d1a10e51cecab5ba0d42f51231ac48e8a67019ea2656ec743f880bf50ab54983f9343c946831436e82ec963219cfe24a6ecacff54a16875088503d9367a42c7b809071ec2a45526a14961ec3da147d339e44049a7e8fa1c4a96ea1c0be7d23b01858810fb190f6dd08f9ecfb017ea8d32af01ae3a6f43e562926f2870f8587ac7d0f21e185ba4ae031d2023763a50e1f0ba5887152dd2348e834b7602af4b42a5ba315ea217014ae3a6790854a1c7d18b0f16e62c043990e45c8ba258a5b8872046b8599d46a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block138 : Impossible (0x201000508020000000000000000000000, 0x2a7b82e2200000000000000000000000) :=
  checkBlock 10 9 18 0xb70f6a32fc21c549e40da9b9cb05098ec953704da1cb72ae3b1311d549fa4d87cd2d0e087879eca15b99c25a8d51826ccea38b8e20fd7cd2d0e0e24dafd137fb5c45d1d3e50e09b8e9ec7aadd4621f1d4b62609b4cbfc1c54aab5fb241375fc254a14abf08750a3e5497c19d0e4db763a4240a543cde76849fe90c645596e14add8e9378493d7fc7d5a3fc0e2ab3ba6c24ea54dbd5921465f884a8cbf8f8a37a9099b9341469b8f809b9ba8e5b1f8485194a4d7a99c2941e5371f5186f1fe8ec7d7ec944c2c0549ae56c12bcde3f892abc91c2450e77130609ee5625b3b3f889a949957896d0d7ed79b85bc4c4da765fb5d1d9386bcb4af15f1315d0d793cb676bf8389b136b71095bbe457c8c5f95e2ac60bfc82c8ce227aff6e882c24f5374cf2b09b5f860a860a3fc2be467faa42649ec16464f4bf7fa6c2853654ade4a156b73fe2606143aac2ad0e898559767aa96ec740fe71a5a561fe6e1ad2e1373d07b46c164641456e0a5f90e9b0993dcadfed707ca0b373d92e95892c750541cf955843aa56e15e990774d95e6bc1646c98f8f51fe1ecde5f88f0f6af0a996c266e2fc4f5fe57a12a923499388ff425ba4146ebd4cf2b0997f97e17f277a850c1450afe3e2d42d67a4cd7eff6ec7426eaf24ebf958f52948e88ebf60a9097e9b0bf94a0a93abe3ec985a4c4d89b56884a1d4a49e3a28c3263e9b136b50849c4f610ebf4d946a58b82570943a94518bf8b939146bf2ae3e9b858409ec84a5c21e164752164a6c26d0e5f89b57ad45b893a2eab1ed361571d44cbf08b9852755b250ea53f8bf0c943a265508736891a6dae8999c214fa17e5516e0ab43d4592849fca38ea9426c7b4391d84956b5087519562ac4c9470ba3843cf6a391820d465d5bb051206d448ba7120e8faad250bab714a1126ec7d565bc7449d5e0af9389b6ba64f32317e0bf95c743067294bd63e4244250e0df2b4c94c265028f2de4f0b49c0417e9b0b751926890b794a2ea51f8890ae414f6225569b17e1ff134495e10a690f2af54a4c1bcfa212ff4d9568d055ca52617e82c26166795913082aa526af2dc28e2616ea325cab7a8a357c5c12b82a4d5246bfd0608bbd4ff46851a3c8d529bc225ea2354ab703cbd4a54692eab87824e274d252139339b69aa5808ab07b3c8c21e54606f51d14fb093fc0e4c2a50929e60a28d4a2048588c9862e84a0a7957a3c3c8379ce0a2ddfe970485fe45ca2c8d093fd5e793d8a4c7d5652836a0428a514164e2172745e3e8992325dfe795ba6d5ac5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block139 : Impossible (0x201000108020000000000000000000000, 0x2a7b8662200000000000000000000000) :=
  checkBlock 9 8 17 0x3f40a1c7e3ac13f5569329c45d26538fd16b0b29d56f9132141234e3235283d88ecac7b4ca1d2121e0914c532a90d7092be3a23a997ca8e4a0f21fe7b579729910a1f55e1330f5c96af97eb3c07b2faa49b52823b2392ab4244157138e91392ab5072a84d98aa3056aae2f13414cea57c88ea9486c84a304ca142ae025c86d21e8f99deaa543d44262854c9e4a6885c3dfa07b48856e8363067368a9152ab28667518ec954a03dc95029162c141330f4d851848aae271f23e0a39cc7ccf255281e66325009194d7e3e8ba1e4b1d039c955713568147318fa269b62be56e050c15ea851f208792c7532dd050a1d6e048c151e0ab82c95015bc74aa10f43956b7494dd095c75525ba8c091a0c764b0533a959ed90fe4d8ad1b2a38e88fca60a0a792a65fe0f6a5089a34b58ebf50720e02fd37254ca94f506535936fd8fa4c5285abfdfa51a9c0a392a96460b58ec945a90afd8bc0592d7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block140 : Impossible (0x204000908020000000000000000000000, 0x2b7b8262200000000000000000000000) :=
  checkBlock 8 7 16 0x2751aa320aff046852c5d0d859fe6f22f0742887c5d46b10152838bac50108d529430b08d529367b050c542c55246a4e2f0742824e031708d53926215530b04d99e2e7fa1c2342372737c2cff42afdfa0b19da1d46c91253f91f043cae3a1ad92a9414af1fc9b064ca6863da0a046c1d3b292c57f3b4981ae829d05fa74a53fac40a933a94d64da1c3f61e7b8b849536bf1820934dc957e64c7c1e60a32552b17f81fe4a872c422e81224f603cce4f69d2a51a10e5f50c3c21442a849b2365a2858305049aa4f212642cb4a958b244b50e30421cbe7f2c5421d4a1c7d0f21eff0752ba2e7f4e8a182767a7f8b9fe571fe874d8608cb5f125a1c7cff49afe16d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block141 : Impossible (0x204000108020000000000000000000000, 0x2b7b8a62200000000000000000000000) :=
  checkBlock 10 9 18 0x5aa734d044cff393aa2e8291d23a968808ea935fa0b1b47885a7546f908a9a4a912f12f95c2c9b8490954c1582ab2028581d61680cbd053d87cc7d0142d2625e236857fc550121e13411a3ad2537254565e2a57e80c2dfa21424616a751b2423a5b1ecba43a161f28112b92b24425424e99209ca132fa8b2448a75f28d1f213a64be4a59687b8aa123e50902aa15094894a46b264b0b5181472546b25facf0b619285528a5212c94680f2a19ccbdfa20a50d1c55864c94ca484a195cbcff5484e642899d41f42fcfa7520e5eab1ec87bfd17057bf48d9c83f6727d55857a4c294feab7c82340f359aabf672757fa2f1f4e804d9d53a549e64b2b07354c74105a89fd527eb2429452b265af9082cbe56052a6cff2524d9309858499372f45c1faaf0f29b97a1606b3ecbd0b55a2e9d24209b43cbd1742d0a26d3aa58080f940cb5219e9e433c4c21f0b3da8c4e6127d0fd3dabc1fe428583fcff3925af942828d1a3fa165f2bd3aa113a4244299c9d3f83ba751aa567b54438938938cf514250ea55594605ca74f2fd2dc2763abf2ad6217e2fe5e24c8dc9e1625ebf4d848cbc244933ac2c9b50b742941272186a1636214a551ac446c46e3a8344d2f508a15881764b3d4340ee752c5424993667216284ba1631f4be1b1b0504daa13a93625d26c1428a6aac92a442448f368fe47c95c942ad222ad1f43cbcce28447d569123e365d10993a3e0db2723e6725709929cd4a04f3aa5c55a958ab7828629bc495053f846cf67f26d1e26d46dd43c24b1d82a1eb10932721431d879ac50502205224dafd3aab01ee2e55cf4284ba285831d8782eb04b10ab9289127b258ea94c524e0bb499791d8d9f60ab77c836adc03c9f5629d7e820d2242c41be50aa10673b89155a956f0f2162c4a3146a59288521a25f0b20cce12b41d34faa12e48fa560baab9792f12b08750cbcba674264aa55bc142a30b5293a1f2810a58e840a84a597c2d467eb759ed9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block142 : Impossible (0x200000108020000000000000000000000, 0x2f7b8262200000000000000000000000) :=
  checkBlock 10 9 18 0x990753fa9c45cde24f173f93701216050ab616873f9014994f2d17e0439fd5a558594f09032a652646e021c421cff3123692c9c21d5a5f9470985a442127585a022bc44ceb1b11b85a6d0a1019cc6d2d049c24ea8710f8588724e02bf47ad4808ea0719c89b5a83fe7b3942a266b8891e4c90120293123809fe40616995f90f21f0b13b3d843c632d85a65469d0a34291e10992ced0e49423731aa84265e51ab64a5585843cbc5092520a89c6cea24f11809228505b3da3c42d42488244d6a143ab4fe10142cbc8f019d0aad43926a14db646c9014e96a16a6ca950e2260ea9b4e96b397e90112f4db64fd08348a748d81d65e8da44a56c9fb05033b64934d9061069113980922a54eafd320ff7e96a730814d94a49439a94ff489098296a117849ccb549cff439fc01a64e7f96a9523011220e242503252d45aa44d69d02aa454a0a53fa6c9197826e2325034a6cfea5898284df251d5110494e6555092742d22a543b655aab1fa3f41adfaff424ea26c97aacff055c255a2b63225eab3fd0f899ac498992327b5787f8f7390f6ad4d9e487a8c7fa12212931fe7b5790f52c7d3a44424f2d52c3c24b274d94a09d968439d64b2f41612ad85815e934ca6c97a2e0a585cf4294feab93824cab3fce6269d0439572710e49a6c55889d0e2f19a2ad602d515e12552c25aa8c8a103dabd0ab97e823572fd0f6a3538ab052a4d0a489345f9110829d536ad9883ad0d3b92c249283dc95fe10a9b414a35cbf61624e8580b2428e365592f0a12768647c442463a16b1da1a2e157414164ead3f83fcb98da147fa64aaa0aad4691b0b9889470f10a88b2445d2f849fead8588710a28e364ee1eaf09d2661eb97e8d911d9e93ab9424af10b5c95e106b92bcd6192fd82c5c246760993dced0eff05356a361179e9ac84a8e72276af46c6cc163a1230521c46d0930a8d9327928990c91931ba2a44355324155a1468d2b592fd01c4f68dabdaa2346a8d54cabd469d0ad04e9e4f6af2e696b58c90b2ad1b24e264ad48c742d6329791b93abe02414ff0ad7fc2c2363a2d49d3f5734b039d451a325727f96c0c9a1c74af56813b3185ae5fa6ac3c2467a2460aab8f8fd2730f45c488ff13d41cbc21e5ea37e897a8c8795113ab997a4afd464b73b05ad0d2f8782d4aa872350612f5abf5260873f91b43508a124420b51488fa8d519ac3f5264e412339469fb1f53e961fc51c9d3b0a393abc4985a9d4c93e95eff37c6c469424c9b25a93a1d449c94408695aa0aad48aae26cf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block143 : Impossible (0x200810588002000000000000000000000, 0x2a228262220000000000000000000000) :=
  checkBlock 8 7 14 0x7b0c53da34a1054c465a8911b238793587937a4c4556a548790f2a9314314f2a14991f31462a84589f532256c50504d6a33caa52a05d51aa40f27d5a9421e432a848954a4c0fb1536a64b31d0da2356a26423a5717d6ea123a28d3258c845bad4f222499112a10a194932c51322543ca8d421432339d136297c0f323246a31ee3a7a8289bc4cac62a7d4ea0c14a2c532499b63607d4bc6d6b0107980a2a049ce4f31d4553a2165910b80a3a795a89d0e7231a4e72dc9307f4ebd5014487395416e93969013cad42269339e860dea33ea75061a40d63f8e86b3daa49e835ce63a82a427927a07b5bd0c6b8ea3f1b0798ea752a39d0b22648cb72a8f2890fa1f5120bb393ca74275060ff1b0ba9d8991d06f4ea0d47150dd8e9130830833ca74ba46ce428d13a1a3f2996bd4524a9a8c154291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block144 : Impossible (0x200810188002000000000000000000000, 0x2a228662220000000000000000000000) :=
  checkBlock 10 8 17 0x9d97ad5190f2f503ecbe124a84ecbe2add08da46728abb4628c91da794a82e8894a91c17dcec5242c94e80911e52a6fa0bd488854a448085f8eb252aed31422a915493a0898ea2b5107d2fa752add839ec2a41de370125a911192a8fa29c41d065d489629d8a852c848390623a90aa5929576846e9f152941271d246364e91152c4c32552956e820e7790c8c97c048303293e223d92d2f8fa9d62a643d88d109629ea890e6952848e1014ac54225422248d62c2446d2a50a44d60da5d0a14698b2d06d6e8a162c2438871488a125e9189a75060832465add099285069d10623a79769ba95085cb4ba23a9d76bd4a39da0994e8f28391b14296560952263a46bb69e23a48d4e4e37426522ed314f71b03cc052a18a59448314d36507b4e8794a84ec8d8b1d41c443d54a23691455da476328891111b76c75ba04ebb52a8331647072f85298a9904e4bf15274fa1f526154549e52b1d0c54c94a07976aa52b01212264934e82fce5ea8281ecba9cd44176a26b0f2274791a60e0dd35c76365f4a89d12d7a9f4dd50a447a9ba2465a31612062a865a8c924990988fa232f9ecb14ea0cde0769ad524c9f41baa93e89c9e5096296425471979320c27d9ca447a91b4a8739f54a14b2d62c052ea3048aa62a82896a45ea122c90aaa90c954a42790d220c324bb5148bd411271489213c82fc0491548a982811ba19ec831f6729123a07d8dca4799c83bd0e42a964bb52a2240e67d12aed54a1301076c1cbe91528570f2731920af2f4e65a1f61213d2c95cf283039c4d058e8899f4a91e4ee212471e5069329447626970775484d648193138e9dc833c891cf41f52280c5636955a84c9bc930935a9324a849ad41e65a89264b31d11b8a8a396c04143095184554682a849536884c144ad424ad32518f72d3c8790f2955aa0d8ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block145 : Impossible (0x200800188002400000000000000000000, 0x2a238262220000000000000000000000) :=
  checkBlock 9 8 16 0x123629c52e6304e92f133e9221aa9127448864c4d3a5d449bc3558a5095a314275ba44a6428522d50c527ab62624f2f09150d3e0a7f060a85220609d542911f4ba1f42a56e6a90d2a07aa54c1259b54612b230a34acc4326433b109568915ba0e3544aa442364ead51dcc4692219256cb52a25b1d06ca363e628faad518505131d212911b241d224cab56f1339846d8a5093c48a3a245aa1755a44488ab4569ab1d83c4d053f97c3b63612578ca4dd848890a93e9121125f80889112912acb41527d8e88d2e9221138eb646e9228097d131b0dd4488da5c17d2d449663a0f12fa249780885b751d48c254622416b1b3e876aa4b31d04abc4b53e91301032d452a07f50bc4ed2a81c5da8928636916a825f013ea5c91609ac25e9d4c825622695b8ed3c4769136cc6c76a74314d254854a4c95266362a82a65a891139d94209f134ea4cb2d50364b53993c754486d46847caaa94aade3a2460e6895b9331d3045b98309809090f12765a996487f0a13fb64c10364ba7f8da650511b468d9899093060a970809b489b663e95569dc5a8c9244da4693a768126759092a6f0899b6362253a7722218a9544e0e734c89102ca45026f06ca352e770dd1b295a19092560e735689595a4f06b349321bc8596a6b409291da6b4144f39a4582a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block146 : Impossible (0x200800188002801000000000000000000, 0x2a238262220400000000000000000000) :=
  checkBlock 6 7 10 0x7aca44abb408d92c85da6ea64164f21a411c8681364de11d21d0c3b687073991d41ab42b6524941a6a2ad3d60a1e52112390844d05ea8295ddac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block147 : Impossible (0x200800188002001020000000000000000, 0x2a238262220c00000000000000000000) :=
  checkBlock 10 8 20 0x374ed92a744ee3a1bd2a41542ad0dd5068641542143217a81fe4289cec1eb3b27cbe5a242ed22624e5e273216ebd53ad50ed226d527889b54b597a0ac104cbb4c91218ea0a6f17e9e3743552a35642ed3241f55b0905f1a5aaf59d820b0950c8ead7f9ec0375331d354ba9dd3e5e4a86ea664e0d5ac9925d8991d1238eb543764ec91432c943211aa8e9da79076bd5aa952189523ac911d90c8ced3981932b9491d91c847a850c75aa56a543d65264c4cbe0f5354ba1aaf589889b54ad4aca46a92664a4608a9565add898919a4c94ac74ed378f51ea44daa56ca4c91ba09d89a4daa569931d3b4ff07099174732588ebb4a10ed4e9ea81032bb53a991da0ed4ea125d9284e9b5428d9381428d1cd1c6e86ac568650a0a5d0ad3d65282a06262b4d53d4202d59093a23434b568f1d096a84ba24e8d608f5183136ac1492a0e25339495077a91d23a4ec94c10a0d4e3b0793bb413aed8384a9ab392424ec1d258ec8cbe0f7250f5769bb071418eb543b60e4c9053b4f50694a9aa6b2acb48e8ad82c244255a415aac107b94a4609996bb63a285aa9d37a8c24dea4ac89cbcd58281aaf125ef52a83d5432f84cec1432590bfc305ea84a0b132e889324ed0ff2e8c9224692ad44174da0a194bd4ad354d32d4a8475db5f20a3d5ab2f0d5609cc4748d11d969ab2f7aa0b135181656b1d41447542d5212252f50f6f18e85ad0ca112d50982d59086a96b1d3c8d5282ed050b5642143969a4898ebd52b3b07d7aa0b1311a898f56aa0a0f31d4156a732b86ac4c242d52c86d509743d89894278cee5a950969aa5d9083d4d2471eaa14a8406424052a82c7646430b209ab51073d6267d324ba16a593c9cc41e5a4864641626848305da82a3a89cadeaa32f90924aabc144242cad4ed8e9ea48c736a92b8282871d96bd509416265d0ed6488391ca1276f50f59295a55a883b6768390c89092c86762532183bd44a60f1396a541a52a6a83b60ef596a1260a8cdeb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block148 : Impossible (0x200800188002001000020000000000000, 0x2a238262220c00020000000000000000) :=
  checkBlock 8 8 14 0x4abb42559247412996cbe3ac97a87a8be95769ec1da713e8dd2354220424b1d2a8f30502fc1dea4e49cb74e78ebb52aa301d5123c9f5da5aa0ac10ed8d85a8aecf5db41374f118305388739e4545baa1306421e424de28928c3c546a103491c76aa486950f19e90197a0a4b497bc5052ed8c1da5d94849eb247348839cc7b548f20fe4928d4321105a892b96a360a1a4a725f37c2e3a2a41427f979470589882ca41433dd1e523b5132d015d8fbb683391c9e4379260f26f24d46a128e25a8976a1682b05ead5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block149 : Impossible (0x200800188002001000000000000000000, 0x2a238262220c00020020000000000000) :=
  checkBlock 10 8 18 0x5b9aa60bd5091ab05064bd4f621313379747688d609323c4ed0e25463a7ac05056a9e44ba8c30513989261f4319ec932e87b242c123e12f2744cc649b54f212e6351a243786a9e41ab21414a31fc943fcf6b711d3fdba0f26ec85db432c8354c64c9fc4e835602769e5053f8f65196e3f3eab4224c10ad90a26b7378829f46ea7425f056a91aad3f946a104cc65ba212b7354c17a8325eab7305420f63fab4c116e212592855a38c945492f96982d582876b04c9064adcc17ac4c0de9d305aa1bd6ea123a1ce468488ec256e7f8354b339265da1ff2b49c1fe4f2f82ab49e324d541418e267d1c4ad16e3b5826aa2415b218ea5e2dcad0d556c867615b217f9ec1db07389aa4251d1aa8e9db213fc95c155a449fc355423e8e23b40fa4393b5499378993fa4cba1aaa115a970993e95a1baa9849011ea6a9f48d2b5827307d768306867d224e67b0d518d091329330423a639391d89a74fa3546cbb5050ed4ec748ea0b09569bd460d53eadc712b46e9da2a4284fb276a9075b95a4306c95502a3040ab415d0776b54355526cb74c9a18839a40aeeda1b54224d2a3969cc1a4de15dda4e99235435642275219490764bb67625ad525aed324e60ba2a5db21274c906ac85da7893b3b9583a992571a43260edd4144ee56649544499206a9a65244c74139b3c75255bb2490cae76277071dad539cb4356763b5ba9d7a81a4ada091d6e9e3431cdfe7b4a91c41cfa1baa10b73554256883a3b133e9746a9e4c60324d52e9d54321050b54c1ab9235bc143e8f55b83d4f27d07d2ea85aa56a54861aaa103d60f41768956aa167d03eb54c69d185460fa11b3ea632b4a8dc2b63e8d98c8d89d04ec76b2829f4304993e89cbb52b31958356424c60a2431d76cae9ea33d8d515a6aa7505424105929ab55569ec10190ab6562b4d589c6c3d6260d5acc863a76c1cfe0ed8e8a96aa0f572dc3eb045b92782993090951db070c176932105849f51a6aa8e4e8589515a20ac17a9da7f9ec212ad82adc82822b05da416120daed7aa8e3f7311a2364a1132d305aa414305ea84ce484c956e0c916f3b96c750983c4ce65f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block150 : Impossible (0x200800188002000000000000000000000, 0x2a238262220401000000000000000000) :=
  checkBlock 10 9 18 0x4ee5b07236e7236049c6e732f6a8132938dce4a98ec544e6820356865bce68e7946d3b12a25f592628fadcca56992a0cb41929d12b518384ea8e8f198ebf42a69647c39aa4b53c91d05a91d064b8eeb704bb24b796ab65e05ba4cf2b56a8c90979a63a64cb4978954195a6488d24d6a797ec14146c52dd522b456adc7b4b81826b88ad44765ac54488918205fa3b15464ed6e8318a23f290f2c596ab51a02755ae78aac44e962182f162ca44e850b74c55184b65eb55b83f92d39cf32f11aa31078cac55b1d23a0f297284835682b51d4696b1f056a5c9325846a0c931de272f5bc14fb091156e86cb74c50956ea66220a9389324496a25431526998e9d41fea23ca0c25d6ac97e898c740f283aaa3e95324243098e88fd8d1b325fab524678b156e13246a56756087b2230930412f118e82d52b1b6e98212a8f91cc57e9449481ba956c96b1b3062212b11475fb435684a8d63f018a998992a551e5fa8888e9e55a60d0c2b63e3246491f3ca9cc1a19ec14b7ea26268283b4a2ad056bf626992f9130a198a7946ab4c93b8d94240ea5f2aa648941adce622a950324f6a94abb411f38a3743082c752e5493a7b3a8236a938a5c9964906fd11d0ed46a3a797ea123243c8c54c9151d53afd58a0aad0ad7e9dac105693964d2e2604c9e4be831d52a4741ec7754a2a9576a1215a8d4742b67b09046c4cf2fd82adcfaff0835b91d08336adc2de5ad56281068d10946c156e6d1fd420c950adc7108e88d7e9acf61da7b20c3dc7ca16a9e52a0ed9898a1ab2909db54ed41c760f2d016642ed6ab753a1aa790284ba6b6aa24848f65ba34262894a91d4e8d51ab1d415420c54493aed2364e11d829748eb5626835181e52a7b06f4a84aac51d325fefd1094491d0369be5a3ca0d2a5888ea84b121241a358aa3062c4d1a05d8ebc43a9931f0838aa852a11d64a552e20c0898ecb5069510946b15461068d25c1fa893163b2d4256ab704754207b28cd74f82c84f212b2d7e894c7c1072936883968f2951064a4629e5463fa85e2d511350842d12a325daac13486ac7483105848f28d0a728ddac132464882a0482a356e83982b512d7891576a3a0f6ff7e82263a3ca0c7691d3cc054601072d78ca4d24320e3b4e25191a796aa54e611a4a93b29027672958a9ec58841ac51d325fe97bf423a79275da13b1d09d95bb60e7e8f11e4fd083ca51d41a84c52c4475da58a74de07e9a4d6952352ea3192262c95aa2a1da9511a4abf4498649b52ab5968142a396ca4a3851a8425e26b597c1612b70225631da0894a2425cd2234f2950798ea5247546a17893ad512d449016ab04faf5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block151 : Impossible (0x200000188002800000000000000000000, 0x2aa28262220000000000000000000000) :=
  checkBlock 8 8 14 0x10f4abf4a51f22054a43c7fa3b137ebd421275569279788fa460a12afd265e252864bf5eadd2462543155a7b8f8f113219d2afd07ea567aad3068623e95087c8512c1315ea1e4950834c890a0c3cbfd0556a343c887c85321e438a542664a12b4143e87212370556846cd67515750e8287c8456c15832748895c3c4abfc446422055a0993aa4481608c1089a09e3210ad35a550538c9c0839c4d69156a3423a936095a4cb154aed13a16a952241e49533915435929d7f84850d7a9da790673b922419f29d4240677a9da79468b54a897cec19e424a97d3a7b8389520ec50ed83a4410d90bb4c9889f297a75320993ca340d623f0f3d932791e89910f2291a4f4d67933a54254f21068d254f6b50ba0ba8344d320778fa1a5d0cf13648ab9dc2264226626c92fa75fae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block152 : Impossible (0xa00400188002000000000000000000000, 0x2aa28262220800000000000000000000) :=
  checkBlock 10 9 17 0x41a7417c834e8e26088d62bd41f4ca23a9d7a98ae109d3b83ea449d2f8969fca9316021c29d30506af18a2b456c76562b833cacf62bc64b843d55f4324cee3149db8412b54b84913d97c086910913895a7937c9c29b27474f56aabcd624eb70f23f515a682dea2916481e4c9189ed3ae107099dfa141a691d6eaf418c923a3f5aa7d314244a9709ea7b04cb2491989cc8099224b333251d43c071afd069e99c7c7643cf5274f111f70b26867716e2255e709ea4b448b2479264fa83073049d055278a94236919cb84f53886d0c9252919c9fae13d4f62367125a33a946eabd1d3d5aa6bac82aaa43551a4884e5232d5b93af50671d8399c4324ce11564aa4912f9ecd64989cc743f4f22dd274141b84a08897a84eaa4c56a932af0e619c39a4c24552d52b4d60e2a93c4eea5a5a54475321828d0649455e89244e612b290dd44bd42dcfa44abc3d87b4a8e10f6953d4fb390a54487d0c5709ee37010e14e87b4ab2424f2952ab6e612a469e4266627c95a469f413a326629570821f1d4ea2ae12dcc57a89910d7096e893155e7b1d89108ac74fae107d2da341292292cfa6f2ae25ab77a9150914492a9d0dd12ac943d3b3b709ee560f6c912a15594a54e3270549152a2a51a0aea90a93395a8d2d85499d26a50714a91a1cc4b52b2723522628404fa8929582f508eaa52a0910a93ea870f9cc75292732b338f5101938fd8ea2295314f2245010fd2a462951124ed2754b74123434ab2636e112204528b14a51c291325121131d4aabcd6192b7056933452aa4615a554a8255932d26838d141bcda6519295acc9c2653a1e4506468ebf44e5923e9fa9d4aa2ae10f26088eb8470c34409f53a11a43dc29d13ac1ac87305f4ea342729d8e84ab262ae107d48982b7a5bd43d4455c2dd4887ea72789ba1fa4137682a69143c92298bd52a125449f2649b41f4a25f092495924c5f26f10f22ac940847448f2fd03754164c5444c748e3d8893261ae14eabd06a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block153 : Impossible (0xa00000188002000000000000000000000, 0x2ae28262220800000000000000000000) :=
  checkBlock 10 8 17 0x8396abc25a910b750bd50941841c24f2244236564b4f548974938a92d55e9308948a1e80a94d72f07ec9d5e10648cb44a6568d7ac8419d4a04cca4e27d48480bf55e11b2f2530145d0f7aa548f856c748fc2522192912855e0993ebf4a12d41f4e29115a5096a125649c4b5202d5489ae260914c93b4515a11aa1488913244ebf51957c9546080c9cd612a5197e468ba94495aa4ac6ac9cd62954709095a54a3918954ac4a848a0345424d7170ee9928d4a40441833a4c24f2134a1254a44d72f07590a321232180a55aa16a6b7cabde21232108346cac2454b0112a1aa6b90880b54c97ec5c063234d6a5146c94896b1d14228c227093886551b25224e96af97ab742d43ca649d899460f265355125044c6468aa3f0f2a7010f6378b789c752a08187a34809928902bea2a39782a5aa938ea54d648c4e62a3389da56471d0b133889b5532448810869748197a46674e9150a933a752b0f1419189196f4d095578f2992265f010af4c897a265d1e53a2756ac93b886c9d151923253a1029d4064e274b53544c915388339f53b0f16a13ac98ab762611590a5440921147156487787a755f2f1319d81b52a4e96a6ad052606d1f682950f2b55b8174a3a1a75931d0994e8a32c68a13b412827d4a83ec7458c35aa0b59c9f603234190f0915bad4274ca226932756afd08ea8e8a5ab74107193c8fd89b55f20c941a840e26b2859295192fd48420c32506a3508c902fa0d92a14a88ea2444ac4c97e9130c92aa8c648738f9429506eb265e90844b2546139649ba470d20cf3964a852a831ba1bac917d2a9088e85099d2ac924ca551894c85aa6b48d441c52a489261fa9511d4a9226f11d4a96a93a084bdfb5907eced2a6f244255fa3f66281878950953dad4fd649e4314dd448a54a83ca54a13b83756a911aaa108e50a550605acad01368b564d36522546e96a93091879464aadc28d222456ac98e84bd22b57cabc948f94a52212a1bd4689cee1e8e84994b413e41e5271d057cbcf9389aa25496113ac9e440be4cf0f3b8793e43e4e21ec3e4aaa32c4de0e2339e49549d042261a98a2a434226572592144d6446a065e8e91d7cc3c449f2dd41a75eae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block154 : Impossible (0x20200080188002000000000000000000000, 0x82aa28262220800000000000000000000) :=
  checkBlock 10 9 19 0x1f44464f0143c4685d3e8c518ad54a99c6289d0e16e8754ea85aa14291568918b8d515a0d5295324e99cad508af0ea99224ad628cc630911982868e756a83ecc55b278d9fc2e8d952842693472942e94a714891b0b534a4424f0946e72a54452e2241f2c533a3419d4a15f275a83990133a94528a693c2249e79978829d63633abd8a9323a2958a24e9320a49d6a9116aa597882d1d278da5d8222279202af060b151a2452a67016cfaad4681a497492bca505d1f692579c521489fc2465a70a1211e3611a893158216a47242951214ab155e28450b843c98252b14ce936a852c347c94add10f2b54a0e2ad48856be4a5a1a346a8dd35602202d541486ab69f270454e2a53e8499f5aa6e848c74366230143d2a0a538a341f51d468529c522671ba82a7223a8d52a229756c64212a18288aa85aa42437522895286aa448cc552ae1519ac1aa8d3381755a6a84cab4c1356027cd0c40a8e356864e637193e880cbc436126c8d94c942ad0c13655a8d056b64fe0fe90a74b5868264ce7f3060343101978d90ce0ce9332c3686154499130d21b436a8455264697498c1582a90552762224b431f44151aa10475826ad65264e92a484be2734d48543472030f33888ce637195280fb2f6e87d4ec544bc444baa933886c3d3aa50be2a49d50854a54892644867b110ce19c44c6e8e938e89914b091e4b58084492a4e92125d1c4b5124852a5d12186a2aa587b55c27704cc85aa049c75c2d5488127192398ad557824aa127ab4d50489474e955aae1038a74911fdaaaf1583553a48b843764e6a832a749112221ec50baa14e932d57093c5084e93c305424eb15aaaf0c522a914e83f838a758aaf062cb53a84b85aa09d3549e91608ae5e27411a656ea44c503eb153a488484aa9d88b848a98a828792e902455050a16c97446a0522ad04ea062a11a50c660a1f27d4158ac109513988a855e4e4fa132254ba7d1330d24c12948c553a3ca85c2133011214a83cc35115088c9553aaf13a4c915232474be9d2e851e529d88926e162b54ce2230d09192b748090123c9c28747272813e8dd06ea649f470674ea05220f94ec542eb7428e9d888a10aa9d2e8d2d557c640d5609ce123e48e9f2dd0ce284ba40c14d548a34488fa2a9092729d244996e884b760a0998acbd2a4249d048974f28493a571478782448e5d44542676ab854683 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block155 : Impossible (0x20200010188002000000000000000000000, 0x82aaa8262220800000000000000000000) :=
  checkBlock 10 9 17 0x994a8c651dab1b04abf68eb70d55090d1017cc9c4cbfe360cef507ad0512629432707d4887ad9e56ff5b9fc112997e8254993ebf412a5d8f83cbd68ed53381e56a6a8c54c9f414a4d27a256e7305b99d2a09da0c75013e947079a09416487a9f5227393a9e3142547ef522a1132d052a46bb397aa8ed50398de959888ea548084c9bd3a44d048ec54fafd87a8c2a4e624c49aa52a0975a9f44e5158792f80a54c93888ab14dd1124051d1ba9da0b2f49c54880d04f24492738c3d2a46bf41e67204698b5196ced1d11d4a91afd87a9e2241f5227e99c409927914a37512122473254262cb65ef551824d6a7d0892a6364049cc3d1d3ca541095a9f46d4891a16a9116b1f49be4284c511d4a91b213c88d1fc809e43cc8429494c75432d4884bd1d3ca55faf56a9ac0dd8a94aff8d812ac943e2a82bfc498935abd56e8888ad045ac048ac3c112a1254f214133c7496a430f4ebd5aa0319f65e7fd044c88d2549d97b7416e679c8b716f1f9694708aaa68f2f82c742d63e0927d07d4a92e4b12ab716b2d0a90669933b765f010954c83565a11ad5254f23da184ec344aa649c901ac82668343a3b565e0793ea3e955b825ed54c9f42a4ba7fa345b86b1f65e8fa629533c3c25e996e8935a849c553ac97e9dc6e887b15055189311587a4ec55b850adc84b750509d8ac3d4f6a84eca417e761f2911e4d622b3b40c3d4f0da1ba8291d0f33843cba9dac9010d2674089106ed062a9564cbc6489597a5a879290aac912996a8c9092133a55220a1954ba912556ab705661f2d254f21e43c92996912a14883ed04969bb2f25a90c3d3ad57a819315485ea4558a1e42ea54935aaddfe22a28c589ae833908d254ce192dd518dd86c846e8dd11b053384ac14dd5196f310c9829f3270359e49da385b9f6761ea13b51a1cee5a28f059388a8524d3478e962952348a83ca55464ca76630f0b18a84ea2b0f162468954ed1cce2556e10da3d044aade42ff0794c87ac353a0a344a5423a1a9d0d587a5a9913a5ab24aa1aa99234b50a398941338f235a54d20955b9e43283ca549d1152695ece671154c93a7f0998a899ac9022656e27592473ecbdfa83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block156 : Impossible (0x20200000188002000000000000000000000, 0x82aab8262220800000000000000000000) :=
  checkBlock 8 7 14 0x97a549d1064e51a8e84ec75faa30246728d50adc20d3a8e9fac109d8e88e9f29d6083054a775bc3c49d460eea55bc1406739ab6d62032747e361222259280d4c64c7d46048a3542a31c45184055e915ab541fe8d3985aa04ff48ab4d63647fab4d513d9c95a2be3e2b49899d1b7fbf4ee5444c9aa9d048a74e21953256cbc2b522579aa06cab523430fafd8b815a91a19fb257f99c235225787e9542bd93254164ea34187fa344e91d105a8cbd1a7e8c908364a02f993a8c1f2552bd220892aa44a3a750620aa3014a7f57ce4f948a126b93880a732f7eb55eadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block157 : Impossible (0x800200000188002000000000000000000000, 0x2082aa28262220800000000000000000000) :=
  checkBlock 10 9 17 0x11d14a4152aa33044a84a5054abd47aa95460af5ad1449d095a94b490a54b9230124e25b09474f5a3891122a3101519cd2623a9152a249382eabc48c9546a12327e839a455219c2465a33bd448abcba0697e93c0fa710cea99589eaf498949c4890ce8d52a55aaf101aa7d4895ea35096a0d946bfc0e7092d5029156804498d4b398ea5e7ca8c7c8174d249d8e3a091448fb1d52850a448ba3a54a555e2bc318a524512a384b55e223a82840c9d421b26712585c254a6484154b273f55ea327244849d12a35081c4927d112912354ad57ab746083ca8cc13984a8f6ad7f8928916a87c9f582731831b1b206a9e52a67245eaa3122122ad0d94a8956abd4e60e2375b260ab5ff434689724225d5a1232114a8d4ab542444955a8d24c7e8da0ac10717a88d60844c3c3e92d4a0aa578d560a243d46c9c4ae6aa55220d946b04405829156a8e4e0718dc9c112918d811a7d33ce63aa50a352812d46a54b892bfd12c10a39292d8e85528d4a05d9695e9102f4886757c752ad554873023a79364ce8d4a91d0ea19e3a95304faf12b4c903ab051243c225471d152d54aabdfaed01db0f82aa4ce16a714b926192714494310b9cc047f9ec1ee1e0be7b1cd52674a824e02b508ec3cf221e791ed529522450be4246025084691d7e9e42be5244a452af56ab848e88d5b8a560811d3999d1afd12af504699d6ea52020cea94a88084b52cbc73848970936296e4b1016294a1267919d2a7317dea1e43898a1eafd1c43cb165ea185bc747da0a555ed578856bfd2f2bc42e13050548a957cbd322024be3aa5054cbd2aaf6abc41f3392030b03495e9597bf5aaf56e87309960b140b6a93596f1d13a1b42fa751a4858a21e829c58220a735bbd45288ebf5051b2ad469322349296ef12b4dd4a91d1b2ad264fd3c846a544695aa58d921254ad4e823ac53cd252515b0560bfc3f53a3543dc853247419e3afd314286fd2a63ad50ea0ca3cd1d538e819e83397f9eab74aabdda0ffa18ed80c6c48c2662a2a52add054a560a91c74ce076cb51b050339ccaf9ca561e42c5acb5230dd4a8455ba9557cbe0216b3916b051322755f2f64bf46484c92721a4a02132713ca0a0be7f9540f7397f8be671e4504a1c74ce2427abb51d878ed48e02af4aadc265ba48d2a4bc4be46958e8398f69587858c8c3752a4ccbe023746ec050543df210f909e443d2afd025927414a9ba9d7ab55c277 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block158 : Impossible (0x200000188002000000000000000000000, 0x82082aa28262220800000000000000000000) :=
  checkBlock 9 9 17 0x3156a434dd4e9327b019d2a7b828849a58ab708d8e82a32f90a35aa20a51adcc16c817cf35927215e761ba87d653a454122dd324ba4757cbd2701931d5097522064d44ba9c8a157a452a6287f090954a1a5eaf2ea4457a556ab71214342469aaf339215b8ac9baa396f214365e03c975463dd64b721b2f05d3cc161ed570bd4488f51098e932dd31546608519267d06d2451a1f58af54744a5220e3478c851a43450de2e834d14f551a858aaf6abc45b92513ad53044692ab7012a6b87ce5466a9827d7a81ed826abd45055a7f18215aff0f5a19aa7b90a0a3d5468d18223ac12826cc940af41909c40ca7a93e8692a3547270d5908d58e93b8781f4967f07d8e95c4c6425f9383e9fc4c6428799dfeb7488f503cbd6a24ec3c2665a25b1d1ed3b110794c91222a5518a794aaddc2ed1821bb2f12fa3ab40f68d8293a76b063a6a841542c11224e82ea749309d499058e99c7b8c83c91d33a544363aa12747b62b555e0be09ec557a74206761212aa76229902449e5d9d8952442c4a29c48e9d578991329118a0e3112ba744885d4e862a749527abe5e2743ccf44893b214142754248890a74958881e53a4a8f4ba12526af3389522a8ea743153b113db55c2e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block159 : Impossible (0x200410118002000000000000000000000, 0x2a2282e2220000000000000000000000) :=
  checkBlock 9 8 15 0xfd0974dcef96885c6c7b2dc24637211498fa5612f1f90bf53220c4badc4d84bd244dd2f218fbf5530520a4b5d210eb754bd451837aa420cde0d6912255f1583b747e9210ce10f8f9dc77a0ca73dc8dd2519ba27210b8fce5fb4b21ae91237e841a642bdde4852341843c8c4863e993b9edd3453288f91f90bf49906b09dccd5e37a0c1ee7222682dd83a8c28d120bf3720ea7409070be6728d0605544a9c832b883a6eaf1065382f94f554de0e14f072bd3387cec29e1e8fc8cf6e98aa744a60e41ea20ff359545f8d87b0b72fa649183ba24975b9314c8553dba4a33c887d451b1ec5b9471d09774a4e51c8419d465b821e1e571edd20966728e37154881dd074f1cc2f8ef1be766b11d779061e5261154e63a5783a641ac454d6499bc0792fd44d70f83a8c21f27838778f89ca5d07778ef49add5229c3b97c3789195c22a57af9266f09c97cd70f83a8c3d87b4891217c91a449702d974ee51a26420f61ecee51c8451a4409ba191672818aba53a95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block160 : Impossible (0x200010118002000000000000000000000, 0x2a6282e2220000000000000000000000) :=
  checkBlock 10 8 20 0x99c3426e1b0b4540a590a761a425ba8aa9c3691f25f134e84494f2f1131152ea9e5e9d86852a9e0a45489a24a710d52a75ba99112b708e91d80add6a25aa523ab74460a0894ea9484a545492d8594e4ea65076ebbc57857a444a636958a8f212b0129d6a0794b9132f054d3c5aa9d3b35912953d83ba4c48a241b55210f3592f8dc5512858dd49a540a93b9b49135835abd12a5518a901de865d146918a88eaa5269512e07d8ea1d0506d4aa0b1b20aaf49ad56ef506d4489780a1629c8988fc548fc14ee6d20a1331f1512e847cff5182c54daa104b9b65e1426720a993f882a8482a64a349aa5ba0af3db74908439dca725f013d821cef1f4ac839183cc7c6b4860e29c21e6f2312f21a7b35b748f85788ec7d0f4d3d93301a2994083369dd5e7f94e4d90715e831dc81358539fc0bf0d32a0e4237497a0c938982fc4c32a0c9b4388ea6c830a1d460e6ea1a47dfe4742024f229753623e7709b3b8896e9ac835780d701376a2771ba9b20d0f2f00d75588cbe562be0e29a4dcef2f41caf3fe1a8fc84f60ee65089194ef13083abcee5390720c3ba9e4220c2a4be77899753206b0d6af21e86830873b9413585f1ac0be6b286a28987c4c3d90620444e3b0f0972f3592602aa2481979ad5f0751c553a45429d02970fe538919e47d4d81066b30835abe0f1512fa690b48e6e12e6153c7c4d9150eeaf1f65e1158fc750f014e9ec47c80c1c9745526b75abf44b52214e914a92d0839684bcb4fa930fd4d82ecb5224aa9d6a46c0bb1199923489ec9708326f2314f1fa2c340a7979ed6a07ba2a9e4683bf412d91d3cbe05f35a04204be17d127787835d0ca1819e66839bca55e41c29c9587c443384a975122870f2bc5f3b907532b88104da1d2a0c2815390722230d0c196873748d2d21a67222994190c106af379558891f44c22657a8a1c9babcee21e579ac4a4aa7718408726d2b5d90c468605b3bd443bc44919683fabd328925e5e4dc0af97c7e6e7726c10f3357835a66af8389dc1d2b4de5e8313621e2f954174ee41a1c9b448a348a5497a4614fa19bd2f1fe762465741c992f82e9843ba0536a73dc553ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block161 : Impossible (0x200100118002000000000000000000000, 0x2a2382e2220000000000000000000000) :=
  checkBlock 10 9 21 0x20a7d012b1148e5b3387a3e122678aa743e4f215135c7e0a11b34ad62aad0b725a7b4a81df5518d4c24dde7d01d5deb72b8f6954895a0792dc5c24a351ddde7b23ead4ebb45a8b50fd3b9de4bc7d261fb170f98cb553a126b50fd83a75621ab2d434fd1ab1512a09796add6a930837e84a9c56ab122a26f157c92e12f8790f8fbe5fa25b1177a750e4b487a750d1058c8935b9de7cad4418835b9ded5488973e43e6829d1f30f12d448d577856c16632913a16a435ab4d448fd11b4be0aa72752e4950527297bf5f31f096d4e0a276f987854d12d509753c165f154dc4c2670d1e2fd5a87e80f69b86cccf28dad43c88cad4ef8288da6dfaad5384bc7c7e8fd4b92ab55884883ba1c318ee9ba19ec26e5e23f19053a4b33a29229b3d91f26614f3390a6e470d03bcfa7b24a9c94f23125a4be63efd4e87b03a984f6ad2249909a1de7b3e92a9103b9d53212f394155afd04dc8c8a2629b065a58439f6466128606b909f5de247251d487a0536773d8495fb2358898d1406a48cf7394d91b47dfb257ca75daff0f220c9b3bd221233182811f3dbfccb4d1258fbf42243be8f213e6620eeef242fd32877994224ee23e7b4d89d9fe7b77cc44e4ce2fd1f7ebe64aed0ed3e5068b85fbe5119b9072232f2c44d8a1a6d071fd12589027b1077ea8eda25e678987ea044d984225361373da2426cc26727697afdf294844a6c2fe773747dda55a2815632f93b4309132e9023da6d221dc19623431113da6d1998c553a122ed04a5de61a2a741fd0e05f4197e5d01fe773741bb49348844caa6103dd4d36284ba518c2914ec5412606141974fe918a9627883eca48c9db2d0913fc553a0838ca749389c1c2445141566f1530a3f19089cce5e8fa6d3af96a92d4344bc969b10621a835b9de1fa713e43dadc869fb154da2494a2a10d8a912831157e889be4fa9b5ba4cb1022b179da0e0e51422479a1cc424b334da0e8fbe41dd3611121cad06ff3d830c548a88a9863277c1c186322462a8fbe5aa9d5aabc1258fa6d0729ea60b7898359c5271f1364dd0646c4dcce4b9caaeed3e8869f428b1f3ea4c0eb257c845cff5111f7ca0eb725946ed6a84d9f42dcfa9329c83bf515509624543b62a1232983d4c245daa3129789dc11208999c7dda7996a2a0be87d4d229b09128cd59683fd128323e25a6dda49add2a43c7fac5150ee7f24c1f4f60ef2f5392625b178aa6c9692512eff41e3e8abf42e81f32d4b95e9b41c77083cb62f15449070ff1503e96d371f0ca1cd36af49add6af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block162 : Impossible (0x20040011800a000000000000000000000, 0x2a3382e2220000000000000000000000) :=
  checkBlock 9 8 14 0x26c3bc24f0d3c87b82a6d6e91054c84ee1124c61683d0d7e4c446e0a912240f331488bf4485fc962b0b1fa0632097c4d3c9ed36990a97e849cf24c60a915b824cca7908ebbd077eafc1df237ea37054c9f420d461155f9b49128d32dd043d04da05591a2a754d848c670fd83afcda3ea4d620da4b11586a1c11fa2b75de1438ac34277436ebbd061252ec547b0ea07f9391cbadd4dc84a34889b03bc8cfa10d3ac8d36790daa309b3c836c54fe090cde46fd3c4dd3eafd32d50a94187720d622fc49563153e447e468a891d4e0f1d12392bfc20d622a454c848a901408fab13b9edfa20e7701eceb253b8fb210f2374ee0ef4344849c8c8fc55fa07d499960ebf4c83e4aafd06e9f2559283e6bf25859231f28ac747cc9dfa7711f2a91f0d68920dfb071258f926115a1c961640480a4a47d4335a24837eafd460fd839f26e9ac23b073f90e21cb13dbbc28cf623a673f854c54dd438b1838242dd439ed07779dc46c2aaa64a2a5172362a43ec6e3ab18386ec6c475630708710e6b308ee7b77a0c0f72323ef992a028e83b9ec0d69192c543bcd6dd90a6c061a2d0e2a7c828e8b153e63e10723809de0993fd143f8fb273bdba0d63e9fc4b5fa778fb1d23b2783afdaa9d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block163 : Impossible (0x200400118002000000000000000000000, 0x2a3382e2228000000000000000000000) :=
  checkBlock 10 9 18 0x1bad5308a90fd588953549cb75532d054c542a64725405fa93a74ef1f044c55aabf03bac53a0f723568908aaa96a96eef06a9ccae2bf2d8f84b63e954954620e28f2b5195c105a3cacae265267c9bc3e56e839fd061054c95c107aaa87294a83eb7642d577885846ceb2582a654e090994f29928a0fa4192d2724e894aadc153396e847d6e35a560e4181e49693893d042575121b76b295046cc3436ec85ded50dd8591f23e1744d54a54b78391b41d06a38ea4442d221ecf203bcbf53cb616794a83da424852a3e9e6360753ca442163f3c84b48a541332d4a89949522ef5b8484794e885c862e7f09d486728d8f15bc7d5a02564a552b8f29903f8fb214e8dd85ab46e86eab53a48444a4679092d7e3e485ba91a747ed51210244bad590b74f93fa1e04ed3512d53e57f4310b12e47d223eb54ad4ac6c1e4255228903a97d2a8290e978f9f2b793811f91c9515091a1e3e779ed3afd2dc0f90613dbc64a792aa2a22e879de5590ab42fc29e37233c87d24d5211f989e41ee4647c3bc8d154088fcc4f29d5683e8f244cc56e9507b0f63c64a2fa563e9083dd9dde24f575f844c7e2a21a7797477a543bd2aa92fdbad58ea6c4146a4844d9e4958d8ee12378a5429d2a90c6e3a242ef47c255524e9232585842e463d9d41ecfa970773a91585a3a992c421e862fca78f92524a9b20c9089b91bbc43848e4a53ce63e48d21779dcf60ef8eafd329d7e882a6c47e2a7c92efd0959cec6f12163bd1b9192b23eef42cf61ec8fbbd274b84ace4256731f07b90a0b2578826e3f2307d8f9de8da5dfa790ef3c96241841c9c24a778fbf450ceeef438f942c3da1c2173112392c76729501ed2e6149d0b28a2e10b8fd5c7b1f83e9ec973bc85369d5682452b250f60fe919888289548cc5372b095265371f2621ee3e8e92185bbd6eff1aa0499f6827103bc7e4e2fe16a308397c721ed3612726cbf4d8fb552a0bf85a8c8fade2a0fa5f1ac4b82265a6f7790e0ea5f4dadc7b136375de139779371f083bbc966b96b546a96e3bc21e6ba888db750777b544aadc974b21617c16f1f1acbe95838b741a8c496630548891122244738aa543eac45886b0ee7d47d2a489ec127073b97e2fc1dcbf1f043cf65f1ce0e17e3e6b24d2aa30873e83bc7c25b1fa6939839f40bf1b8f8fa7524d2ab710e5189128d0603da6cf34d41cea24448bbd1b05f8381ed0b96c6d1d12b4b94383ca5de879ac1ec2369736ca48eb76731f4ab5552f5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block164 : Impossible (0x200800118002000000000000000000000, 0x2a7382e2220000000000000000000000) :=
  checkBlock 10 8 17 0x7d84ab40f7234e96afd3d413b8cc75230f7053d69ad51214e92a24aa74c8589fca712a8384ad554e58c742564a52bc55a10eb706d4ca9cb125a2bc489e2a74ca9478852a9e1296ab60a2c44883e9b52ab77a84b81acdb2d1f5ea910f5528a58e843a0c7715e6b36aa4112a53e8529c45911335a0e919b65a0e217e733ea955ef104ba1d52b1083578775281ed4b2d83a75ab2907fa5c3c65f235a9ba2c45885565e871259cc8e3a0974d8be538a199432c94ee237fa74f644c98cbc4989792f96a9caf52c143a8af91bf444dfa82b753247421dfefd25edd109a181ed2a6d0ff3f8f69752909027cbe5a971e2a504e63b2f78a0b234da9c4e84ebfe4612334bfd2eb1568439253f4af78ad45a895988b5255fef504acc4977a87e9e28912f0507ecb53657c8d6a935b84382756a874b84bc7b439365744c7412f96a24f212b49ca552f507aa4d2f050b13d85f04dc14799796e57a4c9d2c63b23093a45ea3d41232f96c4c872bd2648d3add6ac7c1cd32126126a9245ea9503a9dd260eef544ad56e0935bc14112a14d88fce5e24ad4782c74ff91812596cbd1d82a64415e284ab4f5054ca4899687b8e8256871d7884a97e255532d23a96bc5ead5528358754ac24109289ad367fa74152bf8ca0a9903aa547f8493aad13a2262217f2d13648a4c898e8bf136a97ab55bb0b0f60f12754a58ca5aa5b85292356ad42aa25e9b5a9f646fd11b3ea3e0b13ec8d5e1e2ad097d149e9d52b564e8485150e7b04650e9d328791369d4a88fa552ead1624a87b1fd3a1dc1e55a1dd3a972253612ba7a749957b541ec54a765e5784ed0e3610e7d5684bcaf3ebc44be36b5236a1a5e13351486aa8ca75aa0af7885f9fd52484bf4ea645392130ab412ba8a435f4653a25e57cade2d5a6a941521dd3a99136b5155909e2d52c83568359077438928776a89d52d45372f2c63e12a9912f5aab4112b75abf42572f3c895a4d2a58b54fb2307d56895c8d5e2247f0893d9ac224fa13a6107f4eb54d72115a1ad52950febf52c1e3a16212d4aaa4fd838b5112955bc743e88ea54af78b55eb01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block165 : Impossible (0x200000118002000000000000000000000, 0x2af382e2220000000000000000000000) :=
  checkBlock 9 9 15 0x5b8be9b17e4a52f7ac1c14b2d93be42de3a26ca923a899f54a4b852c4cbf9386b06b368a952cb4af06ba69f60e14a9b06b57c1c14b2d93a26f98fa4c4754a06b3fafd2b7a82243ac24ee9513993be63f0b11222e07f35ab4b597a6d1f4b857a6c07944a6e3b1f918fd24b0907e9f532af3d60e0898ec7c17e7f26e9a47444ce309569ac3f8931fcee42425e0e7f42cd64d9f54b01026e4b0997820537250ea49d196ac4c4188310741c655ea34e8713542bcfe93821d7f2796a24a7043afd221436aa4cad3fa4f090691f4af50bf47e821d4727112fd9282264aa35288708398ca3afafc45dfb13077928af0911f492bf21cff096aa763e0811fe8992a6c7ec7c15b2584c141125f52a8c4241259dcb512a551844a7447e5a92c9c2464a123254ec25aabf85824ebf54d176ad152d80857c5480aa42fd22f90a91fe5e7b042caf3ac56821270b4e44be2f0154912fd04be3aa94a90b096c9df285a44fd4490b17e2fe16913f422b1d42ceea949a8c2272728d2207f5fa44194eea94984aa6cbf0fea93f417e912964b09858fd80b55eadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block166 : Impossible (0x20001010c042000000000000000000000, 0x2a2282f2220000000000000000000000) :=
  checkBlock 8 7 14 0x4ecbc4067227652f513a0a782cad060817aa342c52e4ac060e7b0fa1ed074693641c4ec540be9d8a882c8d1a0c27d13a8d4b9c61e09b979de879f497a741765e7111a5f3e4223335789d09d3789d57cad3329e5e2672b29dfe7b41ba441836a0d0240436a0c848f22e9d2ef3e811d849d241779f52e3e42465d7f9d283080be4e98f82265174cb61e2128343dfe7d4d83cb9c4551d3bc3c1e63b010ef3691922ae9308ff3ca0d2ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block167 : Impossible (0x20001010c002040000000000000000000, 0x2a2282f2260000000000000000000000) :=
  checkBlock 10 7 17 0x28e46f939c2531573b547a9f2017c9b90d5513150de03bd5513152e907469c5d20be8923e1f4be1e54e9720e1df4341e4222a7d749dd32216790a2ba5158388ac1dde970f9a1a5e252e94560e776a8950d5748839c51a41c1074697c85abddf1120e88a95126b111295124a88ea24a51126b0bf0b779dd460faa307d2b84dc953eb552e51c1c4bdd21f28d518a31466abe4468f240ba60e6b099be44be2a276576aba46b839dc9b25c3c0f67722b293e5d21aaa51d3153e4948a797c1dea3544be2a98ba65a8c9434dc4565f137392f3fc12a7b749aa50a6c4ca9d079586abd44d82fc4e2a7cb9e3a20e7922614a993b8d64d9f41dd321bdd2810e928cbe3a60e4d8ff7c94a8d8799c8a88795cf91e48e9239792a7b838a520e0ee7d979e4455f3134c8899c4992540ee998e873d34f99ca12796a8af0794cbe4848919e5262945f4cbbd4701029e76770d65f0d6af77933057cae53157382abfc5f07b224aaef0449fcbe7cc4c17e4620277d55198a9743e83fcfe5f3e636794c86d0df151e48912399be457857a24ee37846c44be17c15e89288de46c4437844c762b0f35bbd4604ccf6e790a234d0891ee428cc8c0afa1d1d124ac388af32a262289a32147474ac7b0f71903da2493119881eca32fbbe472d3e408990cdc3e4cf0f98bd419d02154e208173abcef3d8be26caf21e1132f1ed5e4dd0c888889855e4d99c7a07b579c40cf0f3bea299097c4dce25f479b85f2bddf4d3294d06f579ec2a8be24ca33ea642648a738f68126e1474da3a1e95a22899687c9bd231393d929739f2811219ba1e998cc55d222497a1e0749545f2b95e7b02269e5f51d1c9377c8c4ae5e908670ce7f43d2f24e264a4a1089cb4be89265de4a4444aa8912330c65d315028e2b019b93387be5aa83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block168 : Impossible (0x20001010c002000000000000000000000, 0x2a2282f2260040000000000000000000) :=
  checkBlock 9 8 16 0x419353226d1a0d5419d2f5448518ef749aa5bc3c7aa321da9980d352e3b4ef1377a8a3ce50b77a8c475421138e9065f4cadc264236330f9d851c3c25e1e89a660ae99891b10f53ba497810759b0b548790f4cba52f82885a8d2f80bbe4642ced41c8383dbbc9b29d1a0a37797428c8d77936e94482553653a0e7b33cac3be46263239c8328499dd2eef07b7399d331d0ef28ee92f877a8c969dae92dcd54b895ce52f29e461eb2f1331d47e0f0f1da749aa3bc51c745b9fee704d7f9ed32588288f6a30ef6a82fa8cf699132b191877cbc2465d8694d76adc534ba1de571eddae944a0e42790ca10d51abe1e12b7496eaf0ef8d888bbce957a8c65418b7051c6cfa970af87a254a58814512a305355ee78c83bd5e8344adc12f5ba0d5e232829cc973eba52a15e5d12a51adc77b544b65e11215e89509756e225ab290d573c641c52628d425881ad46a14192b3900af509756e839b809533cdd5e9b0a13f8284952eadcd557a0dce11257a4ca10694a8b1126b75082bcbab728d128377cac778a8c4c4494af5085c465a2732d57bbd4622496877d752a770899b92a9b146094a255e5d415424aa0d6e25a896ac3c7c8445cf39272f9529194ac04db15091cad6e1aa8d26c29e0f1d414837ca021120faa34f51141a0315052c54d645480a94a1518a522414244c568ea31e56f2d0a12562a52850a0e23057790714641d1a4d84ac54cf2b25a25a892562a46a0dd309 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block169 : Impossible (0x20008010c002020000000000000000000, 0x2a2382f2220000000000000000000000) :=
  checkBlock 9 8 17 0x3648a81fe5721455fe5d081579fe1b325406861d47fc9501959ac339172f841656d97fa5421b1d7f91d0a3cbe430505fce64aed989f23e43da542627cc4e3a868868691d637112057e7f0234cf2b7f87fc766223aff7c9e5b2095a2bfc20c41afe224348ec44f73111d3f8fa15c930be834a83fc457f1504324cce1d44157e3b99cfe08c934fe42c7324d2a674b496afe2244c0fb05248be671132e97e869d636a554a640e68d2f905549f22232f1fc45cbe7520cf63b44addb210faa9365324444162a51cf68343c4c5524e99d5e1db2146c448895f9f2831f213b113b6870f14f339253f8486926720e6225525448754bcadfe20b1501ad1a5f989157c99c96849c55526ca6626e91133389d358861ec3c99c7703e63b013b9ae5e14a7c9d343088d0e8e9717c3a68e13a838a9f27694a6787883119a6a1617d6a474f96c9e411db242d6b1b1020a18a9adf29d7f85287b3fcd72f0978e9da24aff3b5f2790eda4ba4081979e66252a2b370973c9d220c4c5153d92f1d29537978868d98dd349d7fcac16aff205f24bc97b64f13fd4a0f93c9b45f41c4cfead088cc4f912d88ba439cac74a2b1387833bc43b51d3c86795c2d1306cbe4898e88995a4dfe2f9153c41cc1fcddda7c9e4898ed3c9e2e92420ea891b662089419862a951e206d8ad1d060f14197512a11d21d512414414f275988829f4898a880c4df2b557adc0ed3caa55e17e750b778a1b13475124bc7f4b8338f6731524ecbc2760249e6e446267f13a78a02bf52846676a5224444da4451250a7415f2b2271d2eaa62ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block170 : Impossible (0x20008010c00a000000000000000000000, 0x2a2382f2220020000000000000000000) :=
  checkBlock 9 8 17 0x29419dd2950674e9fc44893254ce8789309524cfaa56a815cda33a4d826b0989e46d22a675b9aa22a671d203ccc4bee9a3add019984aa0b1521ad526645632c1508889f2e9074d162ad54e813b1538d148db541b52ab7079549d2c149890c445b911749e2890da3dcc42c43dced317486d0baa1071498ba88a75aa23aa108e974c2955bc54748339e5524092124e1756e33c14f150b06564441762a44a548a8677ca742e82e9a54249b540892fc54f124220a618accc934a86ac54f10339862b3307fbc4f27f50adc7884719d520d2223372e99c4166e8a97c8e833cde0a7cccc909ad42c189a0c4e824c49a247b2ccac05d88c5636204f683748243113a62a52a742027d52a4c956a846d06a1608f113b06a97e0a78d1d06a10da0e944cc444c54be950833689591c8344a4d6eef0ed3c888c54f94e8389b43887123b11418fa1fd4a9d2c4a1255aa1132c9068d8399d54a9328582bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block171 : Impossible (0x20008010c002000000000000000000000, 0x2a2382f2228020000000000000000000) :=
  checkBlock 10 8 18 0x95264ce73033ba4e70f1fc254be3e47ca7497174fe04bc15d26a983472061e6b0275ab15102c13381f34f60a349d0e91324ec54c1a39025f87833c548a8d5369272f3fa0c2b52e12eb54556e6a82052ec1182d578856bc416f312fc14d512d94932588b782c55d2ef04ea4df211b49be58212af16aafc0fed944899095889d2d93c66215a13244c7433ab4be7f07ca2a513390d15a6d3e411e36893f8a91f27928e132f999a62672fa0e263b86ca544f636890d988911828d98ecc41331d2b6371508d82b05de07c9e5b2991138eb057e21e1630d11333b6622990226619899c1ecced92d43a90f4ae0a7c9e51a2e80f6ef2fcf32176ba43f87f0a13fc4d063b895c2c95a4ddeb70d60f65f7789899c768d6ef0929426746926bf958448364ce8d224d7130671b2a14683bd0d26bf8eb04e60f136cc443c8eb04b7398569e44560b1b262e93f878a5c9d12ee904a51b1d2b5f274b04d611d8dc542762af93c4e941c4c770f909d7cc6ce94c824e56ed45582bf025cf32f8281132b8dc841d642c17684bc4c0f34d4c8830b73ccad1b76c85d2ef3ebfc0d946932670676ac3c60899a6450b063a87bfc4961e7fa5c5b91b568ce7f0676c83c65b394b83fa349d224936a81b25fa799c43d2f9ca5c24a6725dfe93609ae261f48905d7fa0a7b056c46262660a449fc3a8449d5015b88292aa91ccf62dd2e2749d9ed1311189c6cfe5f0ff889e249e0216e891014ea644e89d4c96e23582d9043d1ad988927809e25d908b70a9878a980cb51b4a8b70f156a1f2d28ec1829dc42dfe4e94913a896a86ca5c8d609adde1dc1fdf2670673f92701019dff1d4a87512b89a2a673faa4888275265995a3a2744c9fe02d509d408959cc998889a48ebe4e6674684e49e754041d6867307d7ca029d49b057ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block172 : Impossible (0x20040010c00a000000000000000000000, 0x2a2b82f2220000000000000000000000) :=
  checkBlock 8 9 13 0x789ec15d7e3a52542c3d582ef41cd617e77db4779eae93b848caa48cba3dd1c474f93591d2eafd06a3202052c04fa3b044a8e5a6b778c1092d0d82839471d20e51c057e304b71d2a90a9749aab141a4c0793abf4e93d80f65f8e964223171372f974f683608f10e60fe6e8f9e44f106e95b83a45a1d5ea106e93e9ec41841c144ddaa793dc8c4191d09b97caa7b1d2933c8434bb1d20d120f3011ec78974fac154a6c3be3a2dc6b0b798bbd0620d010ee3f4ea80906b70404fb233ca5ad51c83be62475aa79112295aa5bbc43691d23e3bd6f313c877a0d12fd2788eaddfe058cc5128343dd295 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block173 : Impossible (0x20040010c002000000000000000000000, 0x2a2b82f2228000000000000000000000) :=
  checkBlock 10 8 20 0x25d3182c942473146ba44764687887c952174aa423e8d56bc429d325890505191a64893e4972a9313e4933388f9ec3c6462b5f3250559595b21243311319197f1d3cbf429e5624de211f3be628d828930ce4863a8d5fb043da46074b0692752b63e254a18cf2b08ea648d95b0444a1e609f2e95f811ae9609ec41c6c90a3abf2422467b7ec15de7d06aa5c830ef41a8c146e99885461e8eced1783a34354e6b11d26a89b92d46ba663213c87520c5263a6aa5c7784760e779065f87a8d82041caec18797c7d0ea1df2d8386b60a4c0d52f8ee3e10f359cc28e3a5f8391d1822c60e8dcecff77a5d52f507a9ec09795c9d1d8fadc25dea8eb541d29297e6720e622031b20e469908bce6620cf310f54b92b98945d248daa1ec4b8f6b723ad54a88d1ea7b26e87add12263370a78d91b7fa1f2356823f05568ea0eb1f85a3a53c0ce4d1e8eb1f434ff3dcc4046a9cbf1ba7a1e5fc8d33213c87f9ec3d9d41ee46512041e4f6e90242ff3d985d207b91c7c8ec3c16caa8e9d43d90b1ee46075929d241475f2813cab45b90f0f25b24cea1feb73547b41a2402d97ec7318f9f21f3517f87b1d2f9224fe47c0ea958f97f0b07fab6af23029e46555692a269ec7f813673435f856a47310675fc763e23f3174be4f2997e81fe793da5487842cf33921e8907598a563eb70b73aa02d507fca4b27c83dc8ca684d90848e8b2546a173124645c40c7e633902de97313fe3ef93cab5e211f0b32b829ec0eb1f3dbd5270f51faff3da5c2f8ff8d88e97daa7484a8797fc74f723548469e5052b41e55a41c5c20e37274051d092925469e4e99c8810338ee3d4690279568217373ca0aad4064e02f96e3d96d2e3a202a97ac7c236422430d29e3a748790e92baa5ea1324f5214693c1e506f53388323a9912b3e91f8ea356f0f0598e848692929f27908153ba55a0fda59e41f51ae9879e2102ad05669f334ee4a8d82bfc1e63a0d70f1321594e83a1874bd4ff11d41a641f66e10ba4c7e3a24b2b42d0f7fa34cebf60a6c0d521c952d096c1c3560f273fc924685fc1d03290935fbe43aa25e22fc476224b4f14aa0a7b12d7793619c339f4754a84b4ee9523a7f5fa640899592b2d87a360f642c7b264fb2d808264fb1d33a8c24ce224d464c9120da4b4ab55523bc234cf0f12d3d8ff469010a93ec3cd7210124ea973d856c7cef43d1a0779d4f6975480599e9ed4f2b43d330507b1f2930933ea663e054c74329e2f94b9327d21e1adf28d83815a8d94933273d5dea30ce165024c4ef0ff3ba0532404751073a8751acb207d2c8f4f17c9cc80a8d264c41ad470f10787a3af946afd82a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block174 : Impossible (0x20010010c002000000000000000000000, 0x2a6b82f2220000000000000000000000) :=
  checkBlock 10 9 19 0x20e8d15a1dd1aef0ad8484bd8c99cae1e89a6caf02b9ccb5a38349e42baa5322d4794681472d4a61e56d4e2a15aef0794c9525711b5a8f28d4b860a4c9506b3a83bb05068d07f0ef1f182ef46ab412a5f16e97988455de5f41896a548f9067b07577a5e56051c7cbf3116a164773bd1a9720d5a7d8482d4eb4722e0ea2fc5d0f53ab4256c66093387cac43cbe0ce8d60afc498751f41ecce95959238780f2f1a497d5b1f011a7398ab63e8780f2ad468fcd94b82b4d2409e41cc96a055a418812de1e8d60c4c1fc3fab69e1d4525259e93d46cac25d4e41a2660ab65e4f43d8754acac2d834d1e2653ab63f094d87b304518812620cf532fa54a38a9830f0d226ca91092e96e95033947534a97e2a0d2b5608f68357851840c3cf25aa3420d6a14e792d66247d367b1360f6a91b28d3a85bcc4b187a5c1756ac17ac145b88fbf66e204b7097379ac835686b0976093a812de1e21e670f2ad08392ad48d92387853ab50f8fbf48f9050b782c7d2f5693b23eb787c4d3609ea353a60846cdd6b3909d53879305023056f0f7a89ba7409397ce57e0fa932766e830f22dc47d6e7d4d844cbf8ca053b0f57be448478ca60e465f28287ca762a4b42253b1513af94d85fc8c5f92356c1c15af18384ea0c7511f4bab646224ad2762a0ad8acdcbf5260a7d15a08395cbc95afc3a95b1f91896a2444a74a98aa6e1210749aa425288d161e9510610fa7cb62a0f2930df0f839197ca755e019e5a8d3c9534d090c3e5e94c1cf97ab541631f9e94d305e208d3388f9e4f74d1175389b8f87189a5c23662c182809d53d2d367b08d5abe42349d91846a7438c4499448997cafc5341ee0b233495eef232485de11ab5448234ce5f0f1416ca5a9ee634741858bf415f057787899c82a55254d91115e4e974b50b588ccd06067239054aa6c82bbc828276de4351d6a8398834a0cef0737796f1f919ec46811b219196a78cf5de898792461e4b53c5de38cf458bf4ea1b3113c52102bcf6b5a59e33109390c8d068923623e7b0f1949fa42439adc7b829f5de1cc254ea7b4da5c46854bf43884c4d68499ce60b789d35368d82b06560f15fcc4608a4a362695c941329d98c44039a35e2673f66244c29e272f2dd2e25c16d368d60c144b8af5a897415fab111a0ce6b5f94e24689cc5fa7abe61e27411ab590834a35b22626778ca427663112c4f9091c7c8fc65f2fd2621e41ecc48f9ede211fb1c8d4d0fa7b5a8949cd82262fd3c5090b54248a7b01a69b1346b05360fa3069a8d2c52e4cc155aff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block175 : Impossible (0x20080010c002000000000000000000000, 0x2a7b82f2220000000000000000000000) :=
  checkBlock 10 8 18 0x8d08346a8d13097848974aa2651821277909cc95226a3a3a94091bf64289278a551840686770751a63a834aabc212a3579ea11a7d147114744252a059279dce64748097d46a504254a469cd46f50f19092b51818602334a81e63a5749abd6f0b25a05b9e53251cc5fa0fd4aa8cb72b4da1321bd4656cbc4be3e498f2b74b9310751068d98856d4e2b110519a50620c2b6225bcb4bf46b042562a4b849a5c7b5b915569f6120f64b84bad56f2f028cd26d41902c17a8951e2ad2a44a892a5d6e88932552221218ea1e990998ea224461ea35496e569e32d046966560d68d25c92c754628c51a547325d6e03eda4fe399840da71968fa9756c241d4f6056936567b4b9110733489ecb612ad46b054a1621a5fa1dd834728eb70835b94693034bf511083349b488a954621e8e9dc8aa0d6e9557c1448c5a8a584c156e4c882c844ec95822944260b111e2484af3d8449ee62fd12978a0ac121225d2307d4b9054452a7b7e8a907b3cbf4d94451b4c8294d69717e731bc2952e4c87d469ed8207323c7c1ce0a935bcacea27411fb1cbc95d15fb2312a12554d4412f2f5484b92dfa794c812f497e96a84c7c8aa4d6f058e88292358a4c9d0fd4a93a539ec0fa9309d49afc7b7ea220a73c9ee0a992462226d49add06060b662b23060a951a4c860a34990c14b8fea51d84bc841e52f093ec140fa752521832982a952e183291095289ec24fb0546bc55aff044ca5e28ea0a1ec2a65a8913a04b9de475554c7424e8d94851aa51544c3c46ab4496529088d56bc48a893a653a7898301528791fa47441a3a731a65a25b1378a24828a90798fa36754069a9712d7892b43c8954823b2990965014ea948082a643518e82265b1d3c44853b0194c1c4482ca74fa5289d8589782b05ea0be17d6f470fd1ec5482a561fb47899eac112d8e81534588a5315051a025fa3c8d069d12b839068a851c54369e562107150d707548710a3809f54a9312b3985b88cee0958f5474724d064042533b39cae0e0faf11e2a952a555ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block176 : Impossible (0x20000010c002000000000000000000000, 0x2afb82f2220000000000000000000000) :=
  checkBlock 9 8 17 0x28c4c5fa1029b0a1a8c4d8213ac15fbfc20d1a2744e63a8d20d7e0934d907135b83ac7449a948112f289429d60be45288dd363a4181073d36d3439936f929aa10ee4da956e08bc7502970773aa4c0f31d2e8539cc36a9526a160c1426d4a04c51b3d5bca5fe2940d32b7fa26fd136136a589ade0a08d568897ec4c47cf60f31f11f87c4d6e16f130ff3a88fade4a9e9e55a9b0ad92a95f21f26723224df2449e40899eca51a7eb043e6265f856be4404ad51a0a772fe3e17f2b2b60e1d43a8919a6529512f89a3e83a340793ba5e5e89ab489a3f053ec2412b96c4cbfa6897cad0183841cb47ea5aa108ba0e5a7ea2582f51014a827347338f956a348989884a54978849855a608c187a3489019e8b293e61e1fc97a5ca156909306030735856c8cf92da4bc958089756c1cee0693ea547f2257ea50fe43c0eaf5a3c4d8291810683cacd6c117ea549851cac3f65e91c1c3ea952aaf090d3e0289884c9513ab81f4836092f590bf25cfaa51091e512528ce24b093d51360a4e5630444c3f97f574ae72750797ec04406465bab64e46425e6952c049795f4303fc04ad52c4cbf8b842deb3901ed2b2b12582ab50184c8c27889adca5568f6f98fa6daaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block177 : Impossible (0x200004508802000000000000000000000, 0x2a2282f6220000000000000000000000) :=
  checkBlock 9 8 17 0x3c4ea93078a25223394649c2cae90b739368d89c9d42247ef18fc0444bb424e361def10ef91875405263bdda6d4d88087f23a3ea4e2a769b40fe758083a93ddaf15792315e6f10b404de7f136455de788456871b8986f0593e9fd5e9348a6421a35c05ce7a8ed11f7699c28c7e24c4390b44984d70178816686711097ca342a8713f8711fde28910e3c4f91f2f5143a4838986ab0927b1d3f851c240e36396be4ef051c265af144c2c121424d72738838bd41f2671d9ad0d3fc0522a512676842cdf010849761638a4c10e9385a2ae73bd22123010ef57bb42bcea4551b3ea4d3224c3f52676a1c9b1da3b4e7498834d9cc216779f4b241a8c12784c2d1573a4512c11ea8487c9da7d24676c7c358c17a9372f1118493689b9c1f5ce7783e9641df153ea646757936305ea7503fabdce13293226ef8a83bcb2af76a0e7244c8cc2c85889cce22226938ab9c139889654aed4265644c1c46b52849c96160714cabd098ab9c47e722731f24b0b45e12f5043c9e5a24e120a6966128d9c884c7cf585be5221ea9107eaf26d1b043bb47f939397a9331fc84c2eaa5912b2c9397c84f522439bd110fe38a9452bb4fd07e51851ce5db5593845eaaa58484be731b4252145c84c1dea6b08ba17093e5ea2732776c7e029d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block178 : Impossible (0x200080508802000000000000000000000, 0x2a22c2f6220000000000000000000000) :=
  checkBlock 9 7 15 0x86a441e626136991e63af11628094648c24274b2ed1421de1641425935a25371d0a37793623a753fabd3a2271d15e1432b1126b4153609d95c75df2f044cae3a4750957a271b1223e889bbd12a349851abc33896cae3a9d2c5db1508d84a2622285c253a7682bcc315022327438fdda9d1da679587f0ef2cc2c494893bd3a225e2ed2222229d77a27158e850cd638c9446c3f95e43d0ebe9b88ebbde20fe1fd133986c2c1470b86c5522087388fc438711dd3aef04262a5d109438779369d448fe5e4bc4d8e2870fe9133857bbd466b12f3f9370d80a94033a850f112961612f38a94a6a3a91266022265d046a1e6621e16a50834890f01044c7515226ef2350f114e909404426870b10b84a3492a0212325063a7c05466b01ad228d26448a865285c1442522579138a88ed0e171b4988910e0774c9664e8ea949c8934cabddac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block179 : Impossible (0x200000508802000000000000000000000, 0x2a2ac2f6220000000000000000000000) :=
  checkBlock 10 8 19 0x5d04ac75360488db2b4dc764a7aa2622684a451d4664e0d60d72748a575583892c743f65693c1c11397d0d22f98fa4c939197c92a24c3aa24996091f24e24e7f7aa3e9143d4b0b0aea54918384386d4da4c57a658208b9ce1212669244898e9ad4b01008647420f1b2bcbb2d52bd522142a541c5354a83cb42454aaf78a4c4e6365192b43e0e23a910af8d852c6c4ee5a9096522083969763b077aa765243c9c96424e0b131422851225f290579f4da9982850a74284ea8908949a46997ec762a09391abc2663a12b1d1329d8387360a441fc4609d4892357c750604949a44f1304418fe23b232949e47451652474f307294c148a76aa590a593852c6dea2744ec9e22048d064f0728c838a5a0c6e3a13aa530403fa460e9daac7412694c9e0e60bd65e6b8083062248a94295e203cc8d3b118da1e0d6911e287abd471d0021cb28d286aa5d48ca65a07f48ca51d7882764a87125294de9160bd616ef1de25aef47d3a0892aa75824a81829d1fcad0107ec7eae1331f3be2a083a1a24224da3ca65831d4d86081ae229d778fc275270710e28c60c3507468a385835b0450cee9d77c3c908869f58222447e86871dc09d1fa8c774690e6b87891844ce6829d10ec180c9c0ef8a9b5324487d03d3ea64272512ca253a0ee3e9b5831d528808ce19e727c964107233193626c7d7c9e421ddea50ef101839e53ab104ece62a991de1de83a74b14183068683bbe1f3b060d0d0728c9987849c1c1ad26a380c9c6084b62a1065d83a3e80a74c12c4b213723077a760eb1254c13c832a950730421f4377c55331d578589e40679ba03392c887a028e9e48ea0329838338579ae4b1f49c389070f25292a3f017ca747c94342cef09b339ad0e0b31d49823a9ba0a5b3910f96a02f94eb05eaed12b499622c5da222a1048ca4edaaa1f0727287be53a28451a74911064c9264a51548c1c7693943d3af99d84e6462475583892a263e4641c65b2b2462a9d8488b8af093468fe91949da9d09d76c3c046cde3f3909ca35db0f4ebe5eae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block180 : Impossible (0x200810508002000000000000000000000, 0x2a2282f6a20000000000000000000000) :=
  checkBlock 10 8 18 0x88c2e5aa9074cb4be50c54143432dd525a8368e754ca51f8d842e5a8941cf257a4c4551250ac45487d4c94223e9741cdd07d4c89b54943154984bd2e83a4677107455264a86d4c9f4a1589150de992d4a115e20e794556a11b36a6cdd5486eaa5429312d12996c7d0b0939493d127298da231554932890839e5262bd3206d49cecfa10ea944942b12cc7411191cb55214674aa62a41c3a60f1147491c2d1f0749f52f154e857c54b50875786f8392e41e471d0f6264fa9d58c3c4b421cdab75487b074cdcff0748d3a146a9264a106d54843d0e5a0a994836d34a98ec4c9b8d95e9323a498438889b5529492519224d60499b67294924993e81ac6f24a8c09b8990f292482f9ad46895086106113323444be2250e1c55e4d0714d95f3d0a337926919f5d29d8a88ea2415caf3d91d4989d13aa3a3c8c36850abd3b07107498509fc9183fb9e26938d8a157893126870a9359d2af2853b1558a0c90890c1c50a95ea74846cf52d13b8ec1cf52953a0f297a240893ccf4f697a74b5c14448a1025e4354d44ba49a24af8ea4282b763e12a9ca749ec6ca3097a865af54141ae3609354d460a02567a57285535109554c863add8588311b3e9426f0dd8f8839695f47294073985baa997a7a10e3f06b5190ea12a94a13643aa454ba53d29421c7e748dd5094a5596885c7428e3aa129636890509365d1b5523e94a1d24309b9b90eb728e5a246e928d138d82dd6a8357a4c0766b3e8ba146a14487d4c847513430ba1ad46a1948224d65d20c710c6225462ea8443c862fad5d29d8aa4411d83d152a5289109922491528448fb4f58c6c4c962af8a84f67242e326b2c448abc4991d83936795a83ece44383ece493192244752e236519f6464ae0e7900fab530ce4992482467ba6ce5073c8f4127231eeaa1118c8f24d39c41e22af21cd61320af51456464d39c43a4cfa8307b9c89ccf4f24760e52a2a0bf395aa453b01 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block181 : Impossible (0x204800508002000000000000000000000, 0x2a2382f6a20000000000000000000000) :=
  checkBlock 9 8 18 0x96a543b53612ab7252ed3a906a910623f012c496c75fa42de20a385cb5290949b65b1d10b7889b8d8f27508ea1e8650a0d5289101948549298da4428cd70f76823f2f8091d58bf4f116247458c6c793aaa69a9701eca408749a840a12ed0e3a8994a92147a1ca444bb6d32d48808d2ec84b248ca402cc76529196a253a216a6cb50109348a02af788252592534d2263b2d3c415e4ebb6430f035bb52a9154a941072d4892b4a889a463612b535789783da0c4be4e918ecb52b4e89d5881e5fb2115e4eca458c76024942a5262a44894394cb4d63ea544753ab176c1c449faa689d2731f23ef18088709e9470f9c8286725d48a2422451ade73250913e93a16ea303ea6eb27923ef144c06160439b6729b0a1c2d1f9ca448310744843a749109151a7a899cc3c1468987843e828935827a579ca26164e63f25048c9e1e122794f4a193992a3f0f85c041467948854a9496a742e8574f2399ca468e14a4ea1c9ca442c8f27d25687896a749b2468e6b9dc85da82b040da93275133a88982ea4e732d48421d12a94893925a51aa40a396ce52224448a8448a4ca9295e2898e8a9828c11261254767a519ad123ea444892d122a92263af185851e420fa1211c9ac51c731f4a9252207d90a448760ce423e0c6832d4a88fce53a0a3c7e729120c42d0e245472560a2412d519b63a12a246372d03d9229528cdb1d9c94312339048a568611b391ccd73b12b1d90aa5dadd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block182 : Impossible (0x20080050800a000000000000000000000, 0x2e2382f6a20000000000000000000000) :=
  checkBlock 9 8 18 0x3dd1c82895a560e2454a29482b763e0e95b9f4828b736aa4a58aa4c7e88ca8e2a2d4a188841c8d15049c662a43e0ee994a742849d13a50c4446d06938aa0e28c4a9267d28646b113a0d2f12449d5289cc5622119a0c5488a95ce83c0491a52245361234d9e41e50648ba4f6122e9083919e54621e48ca54a1233ca8c41c7b3ca75622749486b51d3a0da935ba0c1d283244f69b54bb482841a560e2454a14295088cb50f74c1ca54e85b9d487922a50fac1858919234e9ec74c1d6248c919826ec841ee460993da75ba60ce406d549dd4a121589f4e94c8839ad2b0f1d21833d90854b752a1271b0fadd07b1e4d6c14da4428e4e636496e84e96274d1c152dd4e9acf65b82369d7492a5bd560e1212ea45828376cec20e9d14af14165221f235882369d6e9833914630432a64fa295074ac3c358c1376420a96ea0e6b4a8dd30536917693d14387bb5112424668288b9c0d67d8787d099aabb65288b05070519cd2a3b9372380c9c09d3d9f4932844e89d04e97cfaa3284b7a39268312a27321859262649c87d90bb43ca74f640480a54a112a935ba6e4642c5190e126a321cfa1ad2b010a943932274fa091549ad2aed0f127424d46439f49580d352352810f4ec44b1a1a7b3901fd6a7d24448a8449a969269096bb68624c42cda4eac4fa28d424da6450d324e84e9ed0623e42cd67b4d84e97542a98a82564701454ed07d49901a6a424ee322830191a1eb183851a54122a92ea221327d26d27150914a81ed36910419b68205d35a1d229554932ed6ec744186ed0e8e52878a94255bb1f051d6e51c14da0993ad0451c1451b9dba52c5526454147478aba4dd4453a27443e861ad47471069311194c1d6313 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block183 : Impossible (0x20200800508002000000000000000000000, 0x2e2382f6a28000000000000000000000) :=
  checkBlock 7 7 15 0x9150a95e31d1d31b04da0d821193ec1dd29d05bbc4fd4494a048cbe5a60bc5056ec7c489295b94a0a9d05ba5b88f1d4ad2628c991422b51d3f84e5ba7f37a44b726ca504bd6a7d244d64be56048d4e72dd8ea4e36048d1e7228f4173b75820519bcfa4d92249b7473ba4073a0d12a1a39272910f1d4ec547e894ba450a4c465fa9d8a897c560e06d37c550eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block184 : Impossible (0x200800508002000000000000000000000, 0x2002e2382f6a28000000000000000000000) :=
  checkBlock 10 9 18 0x839653b1115a0a93765660964ad8892110ead43de30b112183114387d908c10304ee5988a1c95039aa6872187825a6b94a252256bb425c83bc652274c1107a0cbc24d2ee711b2b87649c8e0206b043cb552dd39c8fb047e49d045052d4a91f5184b4e2c148c999eca4127399184ccf448ce73ca258283c0451892ce5ba4b82bcf49d60c85da12e60ca451e3e26ec137642ed2220c14ec447e9f6032f1299d9ce24701978930769c52e6e9ad1f4ac6d360937895b29125438a9908a341c2664210e592ba3e77060aa68613a6d51a0e6b878107ac9965a8910f35a3f29485224a55aed1128ca421ac97ad63610e44a4644656592453a0ee3ecf4264fa43bb5830152c9c25afd2160eb0b54a025abc5121466f0a93a84e9f4a99787d51a4cad04497e3e3eadd2e47c56953050617ea842c5464495a292fd509542244d549432d088a254612154d0d3d8792b07f35943113b5ce9d8a8890c2a125e3b506a92b4444f61431597cb4146ed5495a42d1550955ba1253ac2c2a8f21336185bc49d09e9e6a2126832b43c93a8d9f64278c0423f391469ea42a9a088d84ece5467d20d32ed2364e850643512752d7688fd2529093b0cb60b15093c85419192776c1c155e212b90c152d85851a24246892e8da504aaa926421d472d0a3a7a171b8a848682031a0cb5129516428c0d6a396a2a5d4483d8e644cb46d4aaa49976b75222024b47978a4c0f23c55a7b3a850bc50144adca88244da574993a112f10933ea3e790f244a760212a7d04ad04fa12a897694293092ce6bf0b8d84a9f41227d3ac2c2a4f23e92aed2747682ba2496bb4406b29d4a95182c7cf61fa931054892a2552644c2c4be3612f3ac7c7d24cf3015bc8c5aa02272fd0b528622e74b65e5045a9429d908349f51f2844c952550f65bcb60b1512f8da562d4fa5085aa2425a7b46cba9108da4e767d2b4a185896827a7f224bb1b1ed526b265dadd4d808794bc5272f2dc06d4abc51534913010f13fab42a5da3b55a449426ea4446478a26168a843adc244d7517695456826bc426c2ca6ca5268a897bc511448909dc951531141ddb2d09ec8e1624715112b5486026e848a5449a16a3035aa69f2176c6c08991c2cb2484a3769220fa992241dd3244b9c28cb31980a754b1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block185 : Impossible (0x20000050800a020000000000000000000, 0x2aa282f6a20000000000000000000000) :=
  checkBlock 9 7 15 0x60a441f56a1dd2b4744423b1f9184c9e423a7b2de5715739f27a8739e41ce6b3e5223cad446c12d226b1f5ba95809d421b4d3d87c9e40d6916ead5118085d11321aa92e942e705d41817d065d48ba43a553118a9fc8f8a909111b86aa4bae709154820cd2915aba62a23ee11f4e91017092247dd2b57c81a448aa4bae703e9b52a5ac05ba0fa5abc5829308087b8fc8d157e897c7c4be3e509e5f21e4488106e148d1d2b96a331525e07196a832f49a22f97481d5422842ba4c95c44d62444ee7a88cad1374c55ce1ac21317a39f22272f49bd4425cf150e11c3093e4d62464942523016ea748b83593d809e5213a41ace99d9258a9bae73d860cf4dd04aba65a6ec5d0d8d89140448552dd182122a96ec5c1fcf2358a96eb9e861152ca7448aa4990a93a93a26493276460fa9d7c8a901f47f1b0bab7318ce91609e4808a96e9ea959b9210b7499e44e5f2919159089174a740753dd34c13e4f274a641e4ea488e98aa4624d82a92563eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block186 : Impossible (0x800200000508002020000000000000000000, 0x2aa282f6a28000000000000000000000) :=
  checkBlock 9 9 15 0x21624a6d1f63a9307b369fb0104ca4cb64f4246a68903ccbeba5ba0a934a85056e952b32f8084b9d408d2e98d12858b749cbc49c1613230935b84895b2f15b058491712f49a44ad89be423739858296429d46e8212544a465a16f0126e9293790a458242c5ba1df216f4906d92bc454c54ab82647f4b92a025045053a7703fa59ed3d4ac8e3a0f21ee5a9125a1d43da1c2465a959caa44066e10f394069ac1043810e7b36d2e17394e842d4b390d69160be5eaed12d489058a82b683437c88b9132d4144965e1527f82a331508d4a8b52349cc94258ee954e927238483aa544aa44122ed4aaa408d2cc953a038a4d3b2d48be5eae9101259262442451249a54a501ecce7f368934aaa5ea25c48a24937489501ee0233ce4f212d529d22403ca54cf094e926e99189b99c5ac0482ba62a11aa11425293b3744c5a8b5468da0e21ad2691d8d3a910f224c9790f153d53a5ac05f2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block187 : Impossible (0x200000508002020000000000000000000, 0x80002aa282f6a28000000000000000000000) :=
  checkBlock 10 9 15 0x147748d6e73e4938122a1338f6e7095c45cee98aa74434ea14ae7358f112ba38d6e73da370115a40422495529476eb9e3a2549d10da3c6e4eed1223c8671e656246260f28710e21d2f0102e9acae9144822301a19ac2024ba3844c054af5054c54ce272498090110144952dd7a82254b01245237cb8425e1224aa5808711f5ba0ee870dd959ae2ae705aa262a445f29192ee94e8711230b4044e84e9c522f9109488224d6a92447ac2c3cc06562872989bc444df216a9121d12e94982d5c279048ad5d27c9ba3c448cc6918581e5c3373c47c891424797084badde3434360289202142c1112917a8f506b5289ec7582424f585cad0144de21f2912271574a4c0d7092268e2254a4982b6273308935c05f224679202892024054a91be444df22268e2e88952bd5c220c44e7256be420ce235a249774a749f2f22a275ba12f2f097c246735a95e21058a9c52545dd22031d086d1e3727768f912180bc43764207580d1e9eed07ac85ba789d213aed23884bc4909216ebb4e9a7c5c246164460224c92c2d01295ea10952c04937887ca751574cbc0778492674d1ceda6884c2c2750992c054a2444896b013b456893d4497c2602769ac2b6ce876eb9e8620287082a461610e9d80bd42228dc2d019386ec84376021293e9762b2f41612e7056a5ca5242dd1bb4346e4e127438dd90a744e69a4e50ea97abb45091b485ea143156e849be43f68f154181218ab74bae70794e8baf548846cfa869e44553a5aa1e02e19b874c24709d228e9ec55ce9d0dd93841c05cf431ea1e3013a62e3741434794c55ce6711b9ba2e45de274d3c739d23e491709fa3a4a514ae13f62a0f53eb74295c2f980888be4285eadd1473e95a86c041c25d739fb1541878be4425cea510d80a2add49cbe267f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block188 : Impossible (0xa00000508002000020000000000000000, 0x2aa282f6a20020000000000000000000) :=
  checkBlock 9 8 16 0xf13b47c9e276ccc3b4f53869e2748aa02e13d4ed04a9a6028a9da3bd74174ed4e954ae27425f2b74c54385223d53b01358f53b41ae5f13499bc4a4123334e9292de2ae989811a5797ccc13a48952e92c4f996a4a8ebb5ea1d315089ba62a8088aa84f599a74b11421fa95808671bd620ce175112f92f37934888f53f4ba53ccea14e9adc30f1260d6e11260ba9d70ba652046cb636e9435da1418ab8424496ac5eaed8e88a91584962e93c4ed5692f09384bc4ed03ed04914ebd42de264a6369787a87acbc9688a74d6e1809fc070ad4de6b808e976835bc4e11fa2a5d2b110f475523a5335bbb52a07d749fab1508475eae1162ed0aed565276ba41bc87c64a974a022826ea232f708a9769ac13b87c65d27a9da06b87bb4e95486b252f5090bd4ba25622e970ccc7487085d38ba652222749e5da3d4152b12cbb63a0d66f444ed809fd3a2dc3f895ba5c29d021ba56e0bae9709fab50ba11d6e7ea5460878a223b1d278aa423bf65e6b02c61a2716a4aadce92585496eed384e930c6d26af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block189 : Impossible (0x200000508002000020000000000000000, 0x82aa282f6a20020000000000000000000) :=
  checkBlock 10 10 18 0x11291ac4127114389306134a44fe1129102250e71a3a4e5f1522a80891234939780b79da45d258a5f153fb9cf912205533aa53a1f29d808242912cc6c2a5230d9d851a74175420dab12a61a14325436722329d80c5424612c1738b10ed73a743b4935882fa853a2229d24d6a1112184e97e36274f605f5aa44a15b947479d849ad43ea74a90b13e93b3984c5424d6a0ff3b4ebe5d2af09d7c9622542262e8daa4a191b43dd243be4242b74893a27552c176bd442552112b18da325049790d57c042265ee99189ca1e9d16a0a38d9f53b017c93b0589fcfa5092128c9786d57ac61ae743cf90658882fc6c244a19dadcfe1221bd3a8797824d6a91284284ba174be38a755e24c509fc2750f2f027642915a96254942af9c854cb42d4a9a3ac4888264ce4322444a8e8e9d87ba424d0e1f5ce869fb018ab84235da0f6a9095808446b2674eb85ce24c4f5daf508723693afb84de3a4f52127ad1c9311a9106b7e867509ea04ea2ae7809634f16251a1e8ee120240424e2ae9376120dd7e96f012c5ea12c35a1c13a8774a865bd1dc26f9781ae76ed202146a111174cb428ca1749ceb14045a9421324d7492f445ce9d8ab861e028dc27e9adba952d43a4e7a681ed6a7146446cc24ee7ae114513b74942e12a68e27ae188b9cfd8a811cdef5030c64a9a381b6724988b9dba9d0a19189d749ea738a914212f848fa7090d3ae9033d1d114eb9e2ab108a9b5c22a482ba4f50fd80b765e24a670e2339b4b70714e86754b7411d52c173a4d5f2b06d4890e1e32f7c82a5ceaf60917109a3926f51197cba40cf116087f1438489cc44938cabc916eb9c067a7a5ee76e9f287b8474824dd26f7c90f60ca53a4240db2f37b84e75892f10d84b9cf53c42d49d9cbe412f7ea8d124c90f21f1921eb72bdcec10f18c89cd3e860ce7f1114e92aaf738af305092b4274af9ca36fd236265fa5a87ace53a84b865edd80826480c6c9d978153479ca761e14197c044ec3df2e1067a380a182d1cfe5f3e55e07d509fc246122853a891c32d4165e14396b842265e6f15e1292fb852f4ed1cb787ba41fd2227a675783aabd260a3d5cfa7f11b05d8da849328e8eaf43e3221e5f04e93e5f330e94e9fc274be0e933a761e1426703ba7499b39432f3fd1c19e8e937089128448c3c3a5523a542af5bb9e2b13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block190 : Impossible (0x200000508002000000800000000000000, 0x2aa282f6a20020020000000000000000) :=
  checkBlock 10 8 18 0x5aa942365e518a556c242de4a126a96e856be4c1067305263f9131d5285bbe41e532519234ac055e112499b47d0256167d3a927231259ca0af92720a9499131d48d0b51844a34a942e5edd84bc49683ad25016082caa5ba12a6b1414e8439c583012b41fd3a5b982224aa0dd3da1c264cea306d96a55531d528a9052aa4fe9d01e66f477e87954a643e84ac6ca32fc9c3752a133154ea1616e549650f1d57bb41db0f8a88a9d4ad0b156c141ce722c55b2384ba435815eed9baa4fd3aa3a808496bb2f0a992c743c851a256e9392154bb5821269d10b1d49bc3d014e893a74b760bb5f2146891fc152ed4bd3a12e951429d304ea11285bc433aa63a4bc7ea1695294424e244a76023b0a976a5e49caf21cea2721267544bc41edda4487b78aa63a216950a544a74c1809adbaf51323a5623749183f51cbe1eb47578ed3a498f925edd1ec953582265b490af97c8d1520a24dbaf58e8275f3370b17ea561e0934ea2af904cb742752a58c8e728e91d8abf602e114a0c193a3af139e5e21ef905ac2582e70879266f7cba53a07d3868e1d34d3e56e3d54a590f987a3a1d329a3a746e86e9fcfa3994a152f13763a9311d7096e1ba5d2dcea3f487a8ee14e97e3e20b1d043ce53b0f13a11952a761ef925e828931499b9d4e19c88ca755a0be870e196a261ee93740a1a399cfe126b7033a7672e1978529f451d52892de1ee78a87513a146870a93aa24ad7490f0e14493b4724dcf155889cbf4119a2a3f274ebe40ad93a3ea509957a3ec1948448ad5b8fe4f0a56ea7b27057ce5ba47582fd97bc40892665f1504c8449ad3a8dd9e5edd7e88da941e519374d69d2d5f2e11c21c29d1d4fe10952983430feb700f27f9ca76ce2256ee19782762a4f5832f4a61ee780c4c012b514eca682f5455c22a44cabc0af3599d527ea543784acb5eab1768385d29d044b85d31508ed0deaed089ba53a3862a153274edda6b05895eed9287eb84e9093cb4f1a0a86ed48d2b1f8782de5212eb127612e93c4ed5685ac4c4853a60bd4fd089c24c12be523d42be534197bc41f53a2dd5e52bb42765e4a5ea26458c75237eb860307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block191 : Impossible (0xa00000508002000000020000000000000, 0x2aa282f6a20020020800000000000000) :=
  checkBlock 8 8 15 0xb589c051f090c7d2b48a3a2949d23a89093cbce29580bd443e3a2a62a1131d809092530f0b53ec05f223f2f1212765286cac095a8a76531d044bf63b0123e80c3c4063add7ab842be422268d2a65649c84a944b6420fa47979f2938f884a5444e1260d4c123131096eabc2bd227fa183cd1484b764e255fb2f06f3f52a4b897c244aabd4b1780bc490846bd4f194857a5413b2997a34456228faa412667a0b86561c31522a1bd5e3e5ea8887b1bc89c54f570a744b83ea74f54aac61e22a6f1133f8df094455ae90151acc941f8de78ca4e3274a9d2112f10cea95282031da8a74c111a54929748a958a242343a65b0f404e223b2d43d52957a84eac4e903ac749154a555eed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block192 : Impossible (0x200000508002000000020000000000000, 0x82aa282f6a20020020800000000000000) :=
  checkBlock 10 9 20 0x6740428b054abd40ad58889709ea578e68e21c4161270a5d26e91ea4e42754b2115b2593851a448592512738a16f52bd229596bb40713e9d51d49a02051bd4e63e83aaa50e93448244e32711a794044e64a80878aa63a273257aa25dac11124142b69309385d225b1d76c5413d4bcfae14e878c2c42c76304e29113b014982b64f49113250a148a1e80b84f552856a863f46c2b64a1827d2254a57a8c2029d44bd5daf90fe274958090185a0a28c13b39043d8d1256cb5225aa9444842d12a31132f4152256c243e84989d50cb50548897ce602e17c81a4fb010a585c9c112a12e833939969752257850a1caf4982034530c65392a4155228952c742a52a50e167c831c049315af9292a1c2d462a43f846a4448a968654a162952e49a1c1fe02af97c25e242424a948d04991e124e5f29d08bc050b84a7254926951527c86713c8749809339979f25192d3aa12120a352aa454b063a213531fa85a8e020ba6d25cea3852710e21e7a4e64f47054a8ce6930a8cce7a789278da121653aa548a25ea12a9082ba248593a5f4854640408d4e9828dd06bf3942c519398daa425aa34ebe47e1232d07148c6c1469144a754a1f27d57c9c2c85509185b05124b4216a396a44c10ce0913997e5a9554c740518e91790aa52a7c893b049125a608c18e893cb68f390a548be428e730144bd5dadd0a59c90922f392b63e15f2703fc9e729d07f97ad6022732f45c2be2e28b67272fd50e5f0123a9c89c9f33d28c2be5e8ea4c9d488a3808f993857ce5217ec7dea139509131509d978368894e96b2f80b7423e939684b63e934044b5129d52812b3980cbc4e63a09196a265f1f6ebd414a9d9790911f456826ece52247c488a6ce53a245ba5acbe0222a891fa2254a37a761ef97088ba5e0eb433f68edd3e40fe3e61251d0dbaa5057a442bd23279781c4eb433f449d22f91222863a7c8f97eb763e9304669b09049d34faaf52893c248c94546613174742129124d6a109979c52aaf6e897a4c4a64e7ea3a8960c05e22127507d49a4411213b4794b85058788943e5f1508ab8522049b8522879f56a56856d050f1224561ee122b194ebe5d21830f13c48884c052612f80b752aaf10f4ea346e94a05d48b742becea5809627f15e37494c253a4256228c1d5821d5bb430af52c3603272020a53ea748d14a673f860c04b14561e28450a1c0a53ec05ba9524d5f1908a90980a3a891f54619c9d94a45484c051d448454a59c925432f3f8be09d44a8c872022262aa587b85cf13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block193 : Impossible (0x200000508002000000000000000000000, 0x2aa282f6a20020020820000000000000) :=
  checkBlock 8 8 14 0x236fd0578af8dcde8e06157a456ee937451d22e71ce1472d46c3e4e7a7a1e91709fa5b8e11470f078adce67506ec9de27488ecb50970a463e890997e8955b88da44990b7789cead3f851bc4f90a378bf4e71fa84b84425c2b744c0446e8e03852256d3c575711f5095a674386ec7c749cead07ec8542671f21f31f11cfd708f97488cc55cf1b3f88fbe42b5f2e92669384ccfa50c5499be61ee151a7423e9d7083c9f5e203c9f602732520ada9a2e7d80a2a7f898f11e2911fa0fd2dd2e75789c3010404e29770a741e359488f13f4fa12dafa5c2763a505eb2b8fbb52a1230916e435c2849371c30f8aa2415e1fcaf94d55220f6af22a224951db85138791f10c9795a744a89112219c914acb50d7abb5d307 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block194 : Impossible (0x200401108002400000000000000000000, 0x2a2286f6220000000000000000000000) :=
  checkBlock 8 8 15 0xf71b0552b8554ea251d51851c9c4aa3428d1a3f87fb7636235833901fe953099cc1468fe7356846ab4b72644a86ea64a39c95b1b1469d10e1ff2120a814683aa1c8d5bb04ef1f081609321ce671ece620a991ecfe2dc4ad0c60c9c39e86091b04ada7a1e3b25087a189b964a1a0582f5878568c17ad0c1e3311826b9086b82854c6d2b2b7f8255332510eb703fd2a73308875b932670d62b52a82c6c9d08daf83dc3e0a9082463f92964184be672b50ec18fa6c4ae1e414954c88d24448a555a1029b0c61ea7b4dc152160a9c2455a09156adc12259568ad14635c7428e3b3192d44aa0549d6227b28d3a12390c744aa644aab4b7050513254895a3ba8e361eb0f244328ad46c840daf511f5ba6e1e25d5a48a1c48a8d82ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block195 : Impossible (0x204401108002000000000000000000000, 0x2a2286f6220400000000000000000000) :=
  checkBlock 8 9 14 0x1bc13a6b41afc13a6ece52a1ccee5fc7d1711b4193912585a3add48bbc09599e9b053da2a12eb14688926f310f651a5d154a93745c3dd0d3ae9045506e93bceab7041a4cef25d122169326c9728c414ae85829e3e20d0f3d1fe8fc14da3aa45ba11f44c840d71d40afc5fc2c23e7b9094685bbc1062870f2831d5f946559380f721a39dca342dde87077a0d4674a4419c93a1c7b2882fd06513892244877083a1afce940a6d3ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block196 : Impossible (0x200401108002000000000000000000000, 0x2e2286f6220400000000000000000000) :=
  checkBlock 10 8 16 0x46b0449d3a0b2dd46ab43051a1fa60d5451832c8dfa54c953a771314e8b17e8835196e0f28d274274ef1f56bbc2363e02263f252aa748d60afc05d8597d2a495825682b4ff1b1ce82c349e846a8e1a878c182cad060ad3c954183376ec14955384f6372325cc10951baad11f43946c1a0c95de216c103051a55455baad0dd93a0c2469d519320ab3d051d04aadd4555aef032ab4c13ca9e3a911479589926295235d25b8b71f209998caea2fd12125641c8ea2e92a8a9083588a97496e0dd35984b156a34235060eead53a6495898cae46154f68a9ba9533846a6447e0a1fb3174a540ee558f9de1067529c988fd91d15321de754b9214aab4f2126750ea991053b82425533cad1d5f9de8d0f61d27546ab58208d3ab04953a4788b14a81663a8d274956eab41d5056082a4ea95182dd4e9dc8e88aab447d3ac13a68648c98a4651d06e909d3bb046092e4eab4f615b0b47cc15bbbc13a678f8a909199cbe9d7487510f476aa82a3421a5f3beaa9d60afd0e0656e8f14aa2aad3a421b3148cdda292a2de0a8320a1bb3d2555a609d2a71821d323306364f63a3062aef48bfc3051b46815a85c94f34b484fe0339b53260ce57e4852515a749fc434889d34342d32bf73860a1d253a42de8e2b43a4952fa3454e4a1e52a7b91bf41fa7ba597e0ea9595afd4a84aa4421e9690ab64b0b8f879031911419e49191a74a889292a7b3c824dd27545436a56369904ea464ac10793aaddde0ea9512a2fe2292a743a82b9cf63a186ec143bcea958da646ea8621b5146e7a085c96a21153b5790ab40bfa9a76860f32156a362fc2171f48a1e8d82b040515697cf28298221ac13e61eb793856bbd1f122dd3e42fd824c8919e422911439ec0aa6d28841d0c675fb053a03fc2d327921d5b252425fc548a8144be3f81ee4b313e53224b0f1fd1f5696f4b3c8455527b2dc494b2166868f9dead43891aa40cedd48e568aa657e758e9210715f81ee475574a74dd1298d8e91df1b918916eab43bcf638898c6d0d7488697c8eafc2471b94a1ae94c823efd989f2869e494a6286ba55a4745064286ba4434f212198b9dd299090a46798d92ead0793d8e239d41748748f32339d5a9da29d42b6423057f151824ac37656e704bd05d27eaa4ea09174a372312b2a9bac146c143747b95836cc4ea41847e2a550753c846e57413d83aa3448ccf0b4ccc5fa22a6e9544c84ebf4f3312455a244485052ac8c26636266433174a55fe9b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block197 : Impossible (0x200081108002000000000000000000000, 0x2a6286f6220000000000000000000000) :=
  checkBlock 10 9 18 0xa995826626774b85b9332f7c887cac4bea210f3bca5d23fc7f95d94a3a9106b2e9fe8750c4c4cdfe23a84d54ff8ca263fc39cac23b332e9fe49c4d4213784c65d2bf6087fa6c4acf651a5c1fe998da2274c552b051224d84cc74913aa740feb707f5ba84c11826b05089d19e86549fd322344cdff215b80cf437ca3490add8277898aca2725084cbc9089d5196e59a18a335d3446e2331078cbe9a898a3988a907b1da8c3290946adcb22742748d27a8cd6890fe08d909cd6ea17781129da1c9497c04ef21e13b25a19de87142992dd360c18c87709133a856f1308491b95c44f65ba6ca6888cad318e88ea8c44d42b7848284ba7760bbe2a02dcb3673b9270eeb711d4396e10f1d4f51ac150c4c10988d3cf65ba6e0aa511388889a65221f244e127526485add360ee4392f3f96f130509fcd6212594392a9b109858feef528928ea17dfe1393f91b3d5280f197d36567506b3a90b5bc94f23e41664a75084c94b2a53fd0e9b01fe9b789d6ca26c1e536ff2ddf260843cd68d05d3b9361a4d6509fc122f9a887f08da89ac9b33848a35828752c4c21c9b25cea25e7712f849641fe5ea152bbe3a4ac1fd4a43c4c4392a14a873fa6c09b9799cfe7f9df1b1fe2dc3a94a9b9b8f98982c5426d09b2dca39ba26978ed0177c2485852a8c9177b062a08aba5223fcfe8305f489fe0ee7f1fe6b4ba2b130889fcff3a91325e3fc1fd066d899d45bc96620be7f8fe754b80fea13aca62a9b86ab43bcea20e120ef848ce7520dfe0754a92584a6d3a03aa546a19d0135a6c4b84be123b3abbd4a4bc24cea04da4e1b2548afc04aa0e57112fdfe20a8abfc24d2a8297f114d841622ff2224460a4457e9b8683ba9482a6d4267080a1abf48a741127f42c8e98905075368ff82a5412675368859d4febf4d850ca13f9d54a1df1320a9b10b409fe09b3f9074349afd231b4c8812342251a54a9487024b0944a94a12c887418a521643c7522ef046a0a5d13a9312a418d68148afd4627a83142244870a5939de5e274671327720c2750e23739528993bcbcfe4451d09588a0c29622035a1d4a678ec65ff1312a12a972765e284529ac1a622873f81fd4b3d27b2b084cc686870a58ca124249d88a542850e3e53a8dc4dfe9b1fe4450927443944b208d9ea5f1d0834a9251d50e0972cc254b11a1828e3b0950bbd5a44c4091d46afcef049cef2f89813aad84c45de082c74d68d2129d5fa1c8aa0a19cbe49c33c4d065041267585a3246c740d68193a168cc157e77a442330589815b55889d488c55de043a168d3393a75048bbceb1508d8ca27055fbfd82dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block198 : Impossible (0x210001108002000000000000000000000, 0x2a6a86f6220000000000000000000000) :=
  checkBlock 9 8 15 0x4748e8475fa4ca86270522626c14f1f97c163a44c136878f87726c284ee21d366789c756e51a9426c2a8b748aa24ca96262271d4c5fa1bc1b50e21d231f23e0754da1ca38e94f08726c91a19fb1f4be26670ea4744cadd36489e64aad08ec4c40afc8346829603412721de6f1f20c9c841a047148afd3a08d93e6e9b03f99e731320c508a321c4491b133b81258f964da8741536a55b90524416ea1488a10eeb721e80a6e7a6d13650889adc9b82c7443e3a24e85c94ca49c85ce682139929d51d0499d57f0b26d429d60bd49281d4d69b5283a87b24a9b4ece5fa0f535c7c23f13439ea3d6029d09ca1680c7c8d35827603273ba95461fa6528450a94494ff1b04dcbea223f39406360eea54e93caa82963f518ec141dd4aa304911d92931474ea6d4d88e95c1ff0b44d05978a38f99c46836a6cea2470b9291f82c6c0ff2792a029d48afd3209b81ccd6ff8fd550e3f6267512e1113fc4d1f439111c53648c940e6692367a2447f122469ce3e048a342367a7335c7d0e0e6915192713997946439dc4388e9e291284fe0ab1d469ac4b887073359a4fe9b89a955add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block199 : Impossible (0x200001108002000000000000000000000, 0x3a6a86f6220000000000000000000000) :=
  checkBlock 10 10 17 0x247258eab410e773dbd48a83aa6c09b91c7515a3ab4043cc4ab478ea2aa57788fc74fd10e28c875284e54a6d4dbd48da1228d524c44886d2350e1dd46f51112aa122225542421ceea9909230f1a19dd471d5282328792c240f28d21ce71d56bbe16b709723695a691f23e77528a508f9ad222266b102bf33a132f041a851a4a87752c6dba04751b1f3b936a525d6e10640a9c1c6aa8fafc8ea3f0b09340a6c20c1ad22419d64e4da8443e261dd6e858674da95821362471f5b9472f23a89bf491a548991d8f84dc740a797c76a2a1928549dd464bc46a4650c7d6ea578847ca726e9a7b0f284a5c0ee3f61e874ac83a0824cb786a6c998734d906919482463eb708148906102914ad7f1984b042461223f091ea84a5d23468977ea55d30526212b2b3d817ea19899c2fcce10f412fd1a9d8e8282953dcc5155893120aa925c0fe7746e260cf4944d1b4da956e12735a265f14e0a7939468281053a052250897c9ceadd11f9391f2269b8ec14898b73b94e0f610589965031d10e10e778ea0a6d4da95820ef13095a56464b88ec4ca752c144d85d52b7413d8cb748988999dba751279786ecbc51e320dd46d8e871333a963aad0242773fa96268f8918a589cbe0a47d1308f9dc50a6ccea57aadc7a8a3c4c1133999cad4a9e66215a6e9d414e7998a55321eaa744c29e46ad8e85091d8fa268d82bf5e22434112778a641325578a3684adc5292f097c84ea7978a12ad044e831d8d98220c5892b430874b922c14255b151315b91b4184c9e417f5588b051b3a80d6873dd144d89b5f9d53a22b1108635a3e7b1429905490e6b51cf6834a84e63e50c8c3fc5410f4188b055afd078c75153d83c512a55ba361b582f509d098c24ea0879ec254a10e834e9ee220a97ea5491474a5272488abc4c53afd0b8ec5488a753223484a442465e1fe364ec4ca189dd0c4ecf72f8493a870e61418fa162654e4e9ec8720e86955681b42b4b29d22497889327508997e993a95b153d582dd7780cebf41c8cc11234194ead053c3d19aa89899c792335151d2a053a561e8d895a693b314c93111f9189d4b9d408746cc4f69558bf420d520918fcf495a0c87a9c47e92539ee460915390d094b887ca45b62610d87c4d2b94ccd822831f464469fb234ac1411a953d83f47921a349d4b9410f19484e9fb413d96e8d039a349d3dac66260bd5d2ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block200 : Impossible (0x200404108002000000000000000000000, 0x2a2296f6220000000000000000000000) :=
  checkBlock 10 8 21 0x2940e14392a52ce492070bbd5e8344a745480ea972f8df418082464f2d4454a12211b48d4e2b39044a7673017a9c22444e922893842f85f8f83be72e141922a93d8275272b0897893b270496a647df246ce53a40552f55fc1c3862226f1b4889bc6d520930ee3e99c04996e371d4d95e758a9b423e4b8d86749906a94a8a91e25499d2d12d1e822e7f3ace53a54a941fcea33abc1d67221673cad0152c442bc7787524f017ca74a952a3b075fa64122577a8911228e9adde1c435a44bf528a3bbc77b84a50e1419c423e710953d9f47252a453a15ea524e216f58f97e57a7428eef8a9e206b7a97c1ceef359073dabc874ea0c4348695e274af405c3072f87300f538cb52a4955e4e95e4e27480c6e166b8f825a9cc755e6b0f5969eca3a169d05f2bcd6a577a451202a95f2d35c7c11b1d8fa0e48bc414abf2be0e08d35a45238f80e32d93a948fa16f580a75f20cee1057c9d0b52bc42bd2691041a464e70840afc771c249ce13b840c9d7f012454a9d4c86f106bf216ef11a1eae148c1c0bf468faa5216f58f817e6b7ac748ec8e0e670f577820dc2ef8a9273d4254a58e9ea5f8f885bd43bd22a592812327a0a94f51392654a091afce5eb1d83cb417c49c1cde082d04d6216a097e03278f87d216498959271d42d2735a448377c6d52a3033a3af12747f8a373a3a9108ec7d2223e77a46421de911de9d4396672415320a308dc7cd653a95233904d99dfe488081529226735c7d0e51bc5f2ad0832fc1f4874e848506f548c9c1f473a1d3a4540fb212bbd522ef9c82bd0606b419b63a48c947f89b8ec5439e4a03bc7caa87484bf8e80db5943c95157f843bbd5e7512213992c7cef3a8ef14777937431de1df5fa0a2f1f13d0e43e88326e869cd05225d08f8fe4e0918fd0547779ae420ef2a8ef48a023f12735891779374313a4d9ed0e0a095e5f93c1c05535a464e0ba9185c7c42d22ef51bd5122bc216a74895e1b537311153e8ef57a8c42e2a1070545536126e74755ebf4c89b046afdfe579541ad362fc8922932077259068746c7411f519364cc748e91d5fbfcfb15041954db0508344833a1c834d8449152656444a8c8ec85013e883041a2472871018ba16bf4ebd552c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block201 : Impossible (0x200014108002000000000000000000000, 0x2a6296f6220000000000000000000000) :=
  checkBlock 9 9 16 0x53a7495044a55368304aa76660a199e7b0985cac09599a750614a9d086cdcbf0120d36e7008732924894ec550685bbc4e5ea112f58f93909d9792aef8a852ce43d53af9808b509d8a82131f52a24295ea9d579acef1222449d5785d8e8579addf210a94e62a4be021ce3e0d68929dde953dc1c4e80fa6b9ca7454897a2441cd6a94e89d539ee2a1134bd3b3904d9852a891235496a5782042751311a194f2f419ee024056717c14f39249057ca8405707f359c4a18a83fcbdea499ca740ff7a9b68e3fe1606982c55424690b09b8582ed050b8aa852615c86cac4e5fe1fe6b26c83438614ac547f8933fd370b4e8f5026c7d43c548a9d24c07f2f2e88a9853a49a5602a933bf420e771fe1dc45249f4164da89106a78a880aa54a2441bc898d9b439cbe48a740ce7726c41cce8d9f4fe08337c6c67499748087d0f9809dcef4e922a5898779faa911b8e936123512a2fd46cfb1510b4d90620dfa88a4c7c9dea78291d1fe778809ddfa930673baa4a74aa6406d77975528893205f2287340a8439e66077a22472eabcd6954181deaf3583bcd6e7a39752348813d88c762a5291b48bbe160af35c5412a4c9b42125936aa63a284af488529ce16ef498e70d72f1ea7cc1c7acac205ea73899112f539c143092665e1ddce15f1135bbe2a8342c296721398ac4dce7c844c8739e8f2f10f0b77a453a0893e9f28682252a9d41a0e213070f54e8a911254d452a2729d4b5092a54b1335cbc5f0f54187a8915292a6b14b2383abe02a3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block202 : Impossible (0x200084108002000000000000000000000, 0x2a6396f6220000000000000000000000) :=
  checkBlock 9 8 16 0x88a0c1dc832c8fa07752c2511044a94d6af518b56089956c4c9c92f848990a39ca9622bf17e2548dbbc9cafd5e09577cbc0fa939c922bf7f8778a93bd824be3747051a0c30506ef3e82fe6e93275233989877a626d093549de5b044a6c16e7aef369531b1471099785b4ca4ddea310e4d9fe25e3b4b5dead3063a544af050a6e12a8ab45788ebbd46930a9aa8ff5689ba8d271b3060a2129d13784ab443850cde127fd7c4c8a12655e4ac569329b09995abe3a2749c87f24e5f1b7f9052fca309343a3a2753656cbc26e5e3057e49c6e12ef88c54274486127525613784c44a543a0aad26427b2584892a3b09569322b51195bfd36264c11320a5849cd471d07f5293a275323fd82750529ad46415829108726cda3fd09143053f843c453aad7787f21a9d454548529fc3fa4d231b44411d52a4676a30ce3fc1d686878e8234ce871fe43a4d22c15fc2c8a8274ef13244af0a912254974fe578a94aa6c26d0222a91152a52c89b1fc9386afc1395fa953b114c8244d6141a893cf9939520892454a6b57c4c264814889957840927359c484aa54abf5183fa6c14b434d893d0e26047a1a6c3e68713979ad5a232859531d08957c458301 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block203 : Impossible (0x200004108002000000000000000000000, 0x2a6b96f6220000000000000000000000) :=
  checkBlock 10 10 17 0x10b0399ae3ea9216028517a3a464ea710e4ac53c7d225fc2e1254b041422864b095193225ead2645493256bf42bdfa4749151a4cc18a884ab4992560a11dc255a4cc9425ea184b06162948c8456235584ab4fd264136ad849327a835d5c2fe132f48b054eef0898594924e894e4a914f0560857c7449ca98eb04fd0af5f92524a3d5528c97f1d609fa9304263aad1eac13f63e11956c74848997e98297cad361eac13f57f0b011b39339821372f84ab63a5289b216fd13204dce4ee6725f098eab52a1d43043aa6cda48a64a55fa9de20a5274ea41c244ebf40eafd8d92299091848154f639d0d2a82ab4578fd11ba08f6af275322642049182a9c9d6080399d6867b1dd2a82a9d5b1f0a99c95a488bf12691578a7608a0ce40c198a1e720874e9ec4ea6506287092655b2f8887ec7d23060aa68e5686095b4784cbe0a46c2265f94e6d04da9cda3f96e369912a416124150ead8ec542741fc95a767a2752a97c24ea0a1c762a1272b4eafc954c89923e2226b978990a14397f11959d446a45820a188c24990e625f093f9094ea1c07353d0e128c93a9556c2ddeff12252824ea1c4ce3073582464f13106af518830ff50a6c5a8a1a5f252d5366b28d5a14a7b0759294aad048cbe127ec1407536a6ca51194ea6e914cafc13b113588493aff04ea464a52cbc97c155a4cccd4e0fd509ac52932a705fbf50e08751a35ea077389fc83a354a9d1275f9252623ea747fad5fa0fd3e92520e9d52afd3275061050e4a5552a2546112a5044a8cee53829cfea5494af5fa65e25ac7424c05939ce61293a957e0499d41a54ea53fafd054c80e26b9cc9cbf0575f8732851a8ca4c3d54a97852c9caf83a75469107ecc4b57f85a9fe12205220e675294496872f1230553ab63e14a49c3fa965a78afc126a55fa8c2050e5181d4e65ac24244733fa94988a5789220cf3d849254ebfcd616b2f0929fe7aff1fe8705a9fd0f374d8204ea52c7c2444dad4a5a1cbc1178fa46130553ab6160da44cea9914620e6b11225f2d48e0ebf3883fafd3208ec7cd64bd4f2d56a940faa30fa9989844ea32f4444c891c1c8fafc6b51cb41131312789a330746ce20ee3ec4c8cafd3345528226a514abf9c9c4489120919c9127152a8dea9d22213a9156ad602f9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block204 : Impossible (0x200010108042000000000000000000000, 0x2a22d6f6220000000000000000000000) :=
  checkBlock 9 8 17 0x111163094644e82762a80ce65e2c42c4929d099d0d3b3794bd41f52e10b409acb14e9073481f6470120cf2fd1158091541894a032f041a74deb10a7274be2455e2c47f29c3f8b14e95f150d63fa5f01378a71013c83e9233b106af4ecbc3c8794e94e9540853cbc2453a579ad4af5838950954dc6caf054c8c6b95895bfd4e1f29d29e2a0a79cc550780a0dfa7b2369788fc3dfa82841a4c0c2b141a544bc25e9557ac5062fa7425e839d8ef4989b065a9a568339d3a1de694bc41a752d5381fc9d84d5c20cff1b2fa462a23e09daac8652f52560a698562834a8a9ced2f48843d5e2fa0c1275341a453b158387e89b5397c7eac425a91539629704ea6f2947deb0704d1f439d2f968e73e975224b92d5392a255624bc1f4ae8339c41815f0f2ab2d4190e5e245ce5d0fa04b9dabd06b14ec54e226c8f888a6c7d2c4454e2f54e95e1f41765a7aa349b2cc3c26f2d38844662328d626caf1ace36f8a887cdd2b10f88a4643c87abc7d38c548390f7fbd6662a4378ff4387722a6f3fd5e9d5884a53a4dc3cff53a0c1365d11b4dc8c7cbd421e8341ed62673743d2b47e47154ea44f6e905d48825e5d9ba0ee9418ee2263e5069125e02098a5d232c90912e918a89521e027d1de89a3e12b1f41d13809dc23b1f2c8ef4a8f20f98f9f4798083ebe5229b1070593a5224aabcff026eaf239a62aef2181e4fe7d36a0d26b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block205 : Impossible (0x200010108002400000000000000000000, 0x2a22d6f6260000000000000000000000) :=
  checkBlock 9 9 15 0x4b62a2a46d4d8895382ca34415fea7254cf2b094952ef8a82762a9b0b210e895793aef76c3c26c4b50e4abb5520da5908977aa62b0102452a89ca484cbe2a09533ce422a8957a443e848a24ba4046d1127cc3cd69d7a844c55da0b22572135923150894e92221e48a74274eeaf35833a749190bd4ed112225ea245da53a54f70713a1b48fa743ba771b8984f6264515241e1e53e0241d22ef08da4cb250b9cba0fa6d4a84d94e48cbc444809de261425d4d922e786886a7419cca957688d8e788cac46c1f5367f24e56a907fa8a460a990897a821ef53da244edea0af4f2bddb33838e703d4e72ba45120a996bd48ab9e032f0f94ea5a4b4254cf01038c05129d97c3c112af1129d202092894ec3dea24e8dd3c11a953393a44c3caf76c1cd64bc96835c550d4ec3c2832f7c90f13a13935c3e5b2f7aa1b01035a755e1f29d1124c952ed8782253a54bd44a61e91bb603073b82a62a89044a762a2a4897689d22a54bb4f583c3c17413a6b38bd4ed44a44978e749896cbc97b9cd613b2f057c6e5b0b7a84b6169d06b42e36a976c05dea3083a4501899013b81de02a91ce9120e23f2d77807b8fa1e5b4d54bd40ba7d0773f9dea98087fc4c50bbd224dc5512112225474104ad0e1e80843d46a9839dc3688907b88c3c5192b015488948bbc1130f8aa6ddab7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block206 : Impossible (0x200410108002004000000000000000000, 0x2a22d6f6260400000000000000000000) :=
  checkBlock 9 8 16 0x107519e4778454daef47d074cc8c0f29b5b8ef28e461d31f15ea310e3bade2a15ee92648fa5635bf428cfa3581dc6b379c435a8dd29d83c3c03d49707388f7393c84753a89091ce61e23b075188ec7d6e1233896f4147d1d259e5fa08795c720de5f12d6e3d9327954c0451911038c1d463d937394e96e1b44163f3110f9588d0f70b8fc8c0a795c8e728ec1dfa29c3b92b828589271f1f5fa6d1e5322635d0a33b843abd622bc548f91587848d0746cacc25793110f91ce4f2fd0f65047928cbe13723506563f43d87732c543b8a32f95f0787a75d205f3593920ae90f6778aa471f1fe2f8af4144e97d0f9183e984991eb0b8aa6c28cc213a5f43cee4741e5465f1ccaf35c1d5267090bf4f61e4fd5b94620aa311577ade8e112549ec54a648eadc24707378264aaa9275de570da5493a0a983add5e7fccc15e675493a932392b0af83aa4099cecab07878155533b7790e7f9ec4c6562748a8737a93b07878de578a91e4274af8ac3d0577a8cd6144339e411a3d9ad465b828cbf0f3fc7b7eaa42a85754a64fa2430f20a07b32a74b18a890cc43dc8dff2b1121535110e4ccf633a761e16315028ac62a6724251e2ab757a4737246499154a445667373d48a81527b28caf339da761e153154a51157c1c14322a6f532c62a247214442bca282a57155482c4ca5d12b2770f2b8d67b4ebbdd2830b2a4679113153888ac3c3c8a91e672ef0ba2a4799c89a57c1d461061f4f28295c0db412b94d82aa40ca5d57a3615f158fa256e09d329749181df4732a470f8aa524ae0a57107919edd291 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block207 : Impossible (0x200010108002004000000000000000000, 0x2a62d6f6260400000000000000000000) :=
  checkBlock 10 10 19 0x1072b44952e711206b32aa48941bbc43e261acf657c1c8482865284cbe268c848a8483123418389f5231900519bcbe8e8350a3309225dea303d9dc5f9b91f9191341c21cc29b958284df37136ef2c41966eaf09d8f6aa8917c50830a2337578812f99c15cbea303790355978be10e6b779ed060a1aac8d4708cd0eaa8108c914ce50c9dc64e72e9841ecde1de7b40a8d2248c1027b2eca47388399c8a0cf290afa19c4226569b2e8f41ec7224677444ba650a30a330a0c91be81ee727d245021462766f839849194c640912e9026728e52a187ba423ab7578835482de3ea90a141828ddeb78ec54da0993a5fe672454e2367711b419ce77aa4236120f68343d52e958c144163e455624e854c4d07049cc6160af284ee9d29e5f370a709953a6cb78fa0f2320a0f30b4d8859c4a0aa51509b97a82e94e82860ae95883d87b4c9cc204be4c873839e54f2b04d94f2b15f078aa16262a72c4aaaa4838b74dce429e5e12658a6458aa663058fc74ce03b99e631309da2826d4e44a36620a791ac60a03da74a791ce40a72f99e8e5bcc63b1f139958475127911258a64a307b5387b8f99e630b0993a4ce2641dd32415d25499d624482eda4839073bac55e08f9ad0e4d8fa3b99c91ba4894ec561e2ab6919435c6c41cd641d6e74952af0f62225120e7b54897d0d0f74a748e8a0cdd5e7fa4c246a93a4ce4c81ee0b2b2667a8389d04161e617490f1b552670699d9fe7b0fa998aac50609d93c1c1ed2e2a62a13689c54baa696f2f057d0e228f88ac7c454fa830f2a70a3c54ca23f393cd448fade5f371152de5e2a55e1529d126af8381ee0e8aa566f3e88597ca5c741335197c563f2306b8391f9192388883a8a89cbd118ac3e02fd1222449d2ea7225f212533945427653013880ba9135c048aa7493121ac8579de6d49c1d4623a69041c544567a8ec7d22895b90114e10789a3a6b8093a7911d8a89d22a8e9ae02897e88d12914694cae0e9d3f5d226c42cf250a74275d2a720e4d94e74cac1d2b7a381431597ba4a31ed3a152671ed6219c455deb749a0c0f71f3a56e050a8ce92ec553a3a54e9125e859151529d2c4fa2a429e72fd2763f019b874aa491828b14142169d2c42351d859eca37e8b147dd25bcc42865e4756e097a3b4335d0427662a94e5fa0589953a7ecedd31507ea24a70a1749529d8a8a0c548ac065e525398ec1e1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block208 : Impossible (0x204010108002040000000000000000000, 0x2a22d6f6260404000000000000000000) :=
  checkBlock 9 9 15 0x21a9ccdc474bea73c83fd370b47d526701ace365aa8476825d508a74483e8ca6754c541fb2b41840c3dde25689cbc44cd60f6831dd0276c3c2461649bbc49896c4c9ba065e21611b2f9265a9177ca415f2f3bcd625f29409da898a822a80c3d3797c4df2a312f9ba5607b76cdc9bc6d0608d7fccd1f87816cbb2f0a7978a7489622bc3b55e3dac40ce87142af0af4acba89a3cbd0737033a0d620ef431365392b4dd06489ec4186b409daa39d815f53a3cdca70484ba834492e7797c3e2a23f2d26e89a0c9693923f2d46a440cf1f15999a046f96896a052f8ac3df2e90af0af44ca6427687125e51a262a0a38aa425d4891f2269329c8abb672284a70ed518f646a445ac93949da83958484be2c5da379ec20c57a4c9244a8e3a1db390ed9c9e494a3a76a24f9808539ec90921749468d1219483dc552174a443b6524a5f229e5f390285628324e93af90d97cac1f6268ac066e101419c480a8c12f579ed1245415f218acbdd22032fac9740f66b29cee5182ecbe026f041a8e2a0af8a9ee5e23f317c844c563a81051c067286835ba44e6671549e7610da5cec3bcd6a38ebb61f07 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block209 : Impossible (0x40200010108002040000004000000000000, 0x2e22d6f6260404000000000000000000) :=
  checkBlock 8 7 15 0x2bc1bdde3bd5e6b0225de6b41a1c0af8e9ed2f77c1c21c43a84ce38897abd1221c25f0f4e4cf137c84194420d5e7b017cfe773397552fd089a4cee8888909683244ba09683036cbc9741c96579dd629922224c51e3f0f3b9223e44acbe911f21125d358379f4ef0f8989925a891f421ea69177811b3fcdc95c1ebf3b44c89bbc39cce839333dabc1ee6e89a0e2c457a5e6712b378af769ecc21bc999ecef771374bcde2247b43a2611144974712c44eede999ed5f4315e43889d1d1197837abc5f44cce779114bcef8393717caf1ac4c622ef3dc3d06e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block210 : Impossible (0x40200010108002040000000000000000000, 0x2e22d6f6260404000004000000000000) :=
  checkBlock 10 8 18 0x97a8c0f6817489b13244bbd5e2f8ef0249dd0212532a32c40c68196ba4fa20e7726c2c5325187c9bd0243c4c970f020e81578bf393b842dfa874d810f7c9f50243a8c50a8243c2ea855250440c3df2fd12f838a17cba6260f942d025f5399c97837a9d32043df27d35c4c3583d9325f3e83797542ef5182e926ef040cec9b97a9c21ef953847cf7237784f646519ce97bbebe2273b95cb439cf989889ca5de1747b2053719285d2910f951821ef951a0e492a4d6132b107b2fa8c87778e73e484bbd1215efd073a1e6b519fb130a9a0c1c24891a8cb1578be43bbcee20e913f54f012421035513d368faa93e42881f47e9b549f2224a9145067b7e8aaa248110206ba1abc9b0afa19477392397cb42be8621243abc9b979cea144a0c14e6f14ea14b65e73a4426d434483ba265a10273a244ad0f3e82bd03554ad132d06f40c650608926e863d08926dde418f99ecb448d063ec65227b13d418be538878539073791c64c20e7548ee391da910f958c6417e8ea13e8771428329c419bd0267748122ef749f417cba2372d4482fc3c33ac4fa830813383397522a710221a5d0bb13096a261ee92f891cdcef57836ac4fa774c876c1c35835a048733922205471026b87c4c7684c8af7385f74cdc3a4ce95c4e8e1cf2f0a1739da0ce4d184e7285d30f033a05d219c87bb60e95abe663b4f93f43e65e769ce4735a0c3a5123a43b8bf393e95e06d439dc6f17c284be10247579ad060fa5f0de2fa0c46cbf0b48bbd464512f898fd53828dce7ec4cef8e8a30ed243113d841e832151a24f907d2f94e990be44521a183ea665a50ba4438713b92c28e260a11ac4cee3581ecee815399e1e3b4518a3c652d74a0e0e744974d7130f642d463584be8e95ba51b3b51211274a8d42ef099838891fdd2a748835b9c1125d23909224a935bbc4bc44e1e6b77c1c5090f7cbf4282fd4be7a88819c8ee72ea64508a183a3289821aaf9bb9c2861242622ef3f68e445073e6663b4e71094669e445ceef3e4d6a30de3d857a46276af389ecba1de5f1299da4621dde1855e7b76887d0c6710fa18af33974338af4ecf6ed1e81ee220f6ed0f673c4513373bc1532f23654a22e79b873a8d2f77d1c4c62254c3c51887ced113d91173cae5a14e7b39c959290ce2eb9cbf471df233e63220428f1b2fa8c378912f877a1f43053d567689a372f39d125d50ba50655 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block211 : Impossible (0x200010108002040000000000000000000, 0x4002e22d6f6260404000000000000000000) :=
  checkBlock 8 8 14 0x444418671ed4e123232471f83ba4e7091a0e7a26443dd2678fbf41330d41826643113f477a8cb121e4ac88bbca73d88310689a082230f3d946ef47e5ae991843d3243c9144a8c4cc8a43c839189dca41234f2fa77233d854a2682e983bb421eff9092388a0e25e91c1d377483be460a74c9e65a2233983d2c28646a0d0f88ba5da47441ceeed0264f6778f87f87998a465f53874bb60e6703ba1c25e5f2329e3e47412e7991cbe0f0120e083c3cf34b20ee97694e837e9010e74194e9941c3b8779b89592b43e0f3341ba43a5321ff3141d231fea73391f08737cbc8ec1e02fd2b210d58c1ce210d1c962833d879041abcf2439ed12222a7049a0e372108f8671b60e4b3bac53224c225de4dc3dc44fd83c3c911322bc48e1e57c3511839122470f3bc83c444edde7f9dc1adde83abcf68374bb68a65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block212 : Impossible (0x200010108002000000000000000000000, 0x2a22d6f6260444000000000000000000) :=
  checkBlock 9 9 14 0x24d4615dd2046cd6ef5183dcdc4e4b72b8f6ef74cb55221f3709949a0c13265a8bbd6315043d072b0914dc7c245d2ef2b895bf6163a474a4c77906995882c506991224c92eb72468a8a4c3e3efd096cae3e20c43ea27b10f4cac6461ec0d72d3dc3d2e163478aba5530503a66efd041a45d2b78a8e916e05d8ac4dd2913f51224448a8c36848bbc838dadd26142e91013b871202fd839f279588455427f2c426f2f8a962e90973784b67612f2d82ba5da589ec097809acde454a8c1c42c244be7b35962ef76a8c4b88aa449721cfe28443c912aba51b28d12b754bd42654e11f87a9d620a94999c4c9530b328225fa12377a0f11549ec0ef58c3d12a30a341819d62fd41d4e990971d2911b53265768811523e5d251a4c3e5221067f07eba4ce790ff97a4532a714e29d221fa3ccae620f31146cfd0673c922a7918ef1dc3b851c44fd3a49341c8d52ed0d677854bbc21a7b5492eff4c84ca0c6b8d8970773bc833daa5d20f950c4c1db3712f13879dc21eff3da9c7ca0dfab18284a5f2e90a344bf447c43e0e71908a704bcb61ee90339de1e8e94e797eac42c5fa3b60e43c2c4e983bb4f611d83bb49351aa5ea8d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block213 : Impossible (0x200080108802000000000000000000000, 0x2a23d6f6220000000000000000000000) :=
  checkBlock 9 9 18 0x58815e933a9b52a7cc143e83fe1a7d2224465e8d889c6d26af8aa741d43f99cda0339d673313c833a6c7f5787c9e450cea24d3aaf88bb43a83e9d55244845502594347d4e87699d36454153372fcc486c4c25f058a93a7691388cac768f1508fb1d085a864a0a19b97c1533d95c75361319b90d5e143158982764b0d086c4e77158d9d501244fe1f27d0ee9d04f3b8778d9d5010fe9149a940f948c151a15f0b077ca5022128148841c443be528e8ef80a055f153e53a1258ea02950ef8aa027ca75da21715266ed20a1cc93109779ac85953398aa44778918584262aef49842e4a42ddf093e53a046be53b253bddb1d1de2a4ef8a9261da7112593bbcd642e1b0152a8c7c8409f28888dc46129dc553a04ec35127cbfc4d9520a38a9f29d41abddae90143131aea249e16913fd2623b093e41d552859de1d480bbe5e871f20ef94a06128e9fe914e9431e21469382c2d010779ae021dc3ba1c0ce55439026b054ce6127d4e835a8d1b1f451c2d271552822b112aa748d1120d6f92251b25404287253383999c33c2e56035a348943c963aff14628d3254abc0d6f913246c764a08a9c5379c83a964779f5528724e5623a8780a95dac1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block214 : Impossible (0x200880108002000000000000000000000, 0x2a23d6f6a20000000000000000000000) :=
  checkBlock 9 8 17 0x46cf52d02bd126ba1a8e49522a30a13a8754a946b703a9de86f10ee24ea32de4a4b42765e90a64a383ba4c6b97a8c3e92a12f78d0c7d44ade9b010a10a59ec2e1280809b3a93b3d84c2c2228726cf7010f13a8439fc1fe127d80a963a58ab44b848a9492a3a4aa2448b04ad044c856ef185884adc29622c147602b5097a0cd6050abe8e8322691518ff28f1325f116092f04eb04eb1144cb15a93125f1d2454a04ecb6228ecf44bd0e899467d2c444cfe44d3a1a48758a855a24b4124213a9925a2653a5aaa65f1d05b9f425aa3a7c74b197c26022745693a20cad84ac42727d4083ea84182449f4d63fa043aa4c0fa9da3ab62698ca41634557811b57cdd2f41a7497a6ead84c45d31505185bc252a6d9881765e9903ea461257ad444e5a0e93dcdc749432f84ab47482bcea48ad56e9784263aa551a4e2a234950fa9b03ba6caf36a4c5b8759892625a910ad9bc24b552c942dd42c1858a30af212ad28cda5ac542b50e9758c148a90511b98a8cad24a82880c950590a36c112949451a66631d488972571d0753c9222440f28374a256e12174a44498fe12673829e533314d89512a82aa4858264fae990a74928fa892560fa9924ae98d96e9716e49532588416429948cc4262958dc543e83a64a8911b8a9f4ea2428a9f5224550b56b05fe099549f43e888d1d0680a744052a3ea24414753e91216e91049a256e4cc852a58cc40914cce66224b4587827506e91071109108941a5662b79b8831744c546749ff3947637150794484c9d4243393a663153eb055e13a15e4b6029d07b57a45462456e8904e9dcb244487b04ad2460a09d329dd464aa64404ee26c23a7b88a1cb20614aadca3050d3b2d2350ec13eaa54aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block215 : Impossible (0x200080108002020000000000000000000, 0x2aa3d6f6a20000000000000000000000) :=
  checkBlock 9 9 15 0x10f0b557c049884ec961eed12d808750ff85a961a10d859d47cc056a21f1d4c5db430fe97886a7480ad55e84cdc859da12186d34ed09d76c563a1214953a5ac2dff2b085857a4e623e9d52a414f110d7892f0bb0d54c043f882875869fc93548499f52b155280794149a7557cdc9385f1fdff2b12a4c4f29091529553111152e84891d98c34f2217314694a0ea6d1e43ca4d2b2576a64244ea0899d491a6a756a8282be0a4ae2249ad4498b50fa8124e26426220f681127137ca762a0919dd3c5489dc953a4a89d12295a1abd2b098cee420a2a75f31b43e861227b09d92c3490cc656ff76ba4226a58795e4a88ed0d050f24abfc2456aaf858a50af8588d4a857cadd2b54488aa54425121de167ca2ab50fa2567d048be46d3e98c79080be4b23a9cd6aaf498a522b2b0e94892a1314ac8444a4ca595bfc36893091828f2759b841a242450192cdd2aaf76adc7892b435fe1092d68f0d1f43d85abe51529513978f929515879ae02244488e9339ac25de249d230f0494d7458d8474d6859e5e28abfdda1ac3390d3a4ea254e976bfd2f0777f87d76a5c4bcea4063a12f9bc2622768889db4f7fc5492892d0c5acbd0e748139a1bfe5276c940be7b4be9f152d4d6f94e8869d43fd0992be4e924a86c2c16a529ae7a4394d212a514a5abe65f011fe9e9d20797893b257c94aed08aca5118483dcf52f3c83dabf3d1f221a6d8a8a580cbd0e82cdc16a2d62252d3443c563a9384062a52c75319784963652bb4b51113da75ff2b0ff7c886cbc8d93aff8aa022028a9b45f41c4cfead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block216 : Impossible (0x200080108002000000000000000000000, 0x2aa3d6f6a20020000000000000000000) :=
  checkBlock 9 8 16 0x1053f91111156a0b3311a2352249cbc1629d7481b4962fc54f9569fe122c4444f61627c8819d833ac612e90b1a3a8e2a9d0a92222771554a749574854a4d820e954a448924e05f44ba662955bbb55e076a34a93397c80887add1b7683b4f6c11272f0be449fe3a9103dc353a0f68709d2b4c293a447d76858c14ad0955ba4e2b495489e2ed98bfc5b9111450ceb1445d3154eabe56830af5b91b0ce4887d5aadc1f636ad07d2e8895aabcfe0fa670434e6b54492ab78082858256ccc3fc7e971194c90d7483a62b1b579fd3a21a82a44122893891aa50f94ea0a4051552c3c13925503154e88906980a2a7152abc4a96a15f0d3e53a4143e61eb5588578b13e53b198aba421ef94e8469f54a0e29d4042230196a0b275ab040baa5286de19c7cbfe321c444612c12331516a1fe16a813fa1e4a103198abe53a25c60911212a586a2a710a5a1884a94f94565e7f8081fd3a7d04bc44fe879fe8758ab4d627409d88a95321e28aa649d569fc3e64e22a9d286e92d446adc1426da396ead3f854c751543846c74142993f82a5327f5bc541270da1851a256e5488699c0d26b4bab442512b73fc054b2f060ca4f98085aa0b3145562434102e98ac6419e2aa94e84eb0411ab5415825d08938a050e1f2b7046c75f29d054c545496f0da09f30152c3c23a8d828b711d5bb056a15a232ad052b04ada1cce3af90b53ec353a021a753fa94954cd4451e3719054a64fe20b1d49ade2a1d50f20a86ba44553aad58bfcee1f23e5626082bd6e6d4ac142bc74932a91d20f9a7b0410f309ae52e93387cabe363a458abcf951c662a9d11535a1a1d2991273abe4488f98ab053a0ff8a9446d5885b86936c544945bc55fef93fab50713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block217 : Impossible (0x20040010800a400000000000000000000, 0x2a2bd6f6220000000000000000000000) :=
  checkBlock 8 9 14 0x2442028912a919c848a24ab0b18c80b044aa0a255058d880a740cf254053a2623978c2d4614343aa582404225463fa64185124c91d54a54875b9dc0da309dd6e1dc6f091449013badc6b51c1c0b2a92820d6753db043aadd0e51887c14a34c83badca30b254b0427546993e8489240967754adc0ea6d3ba652a23a06b3aa1d215493b1112a1527743adc991250f696a747a0f66b48a8d12ef07f3388699c216333b912329d68606f448ee9d88824ccb1d83835c3c4c926630639c8929eb4387a030b06b87a02ef518770ef2b9f405936aa4d6073249d68650c80aa47d33a1c3ea4d82bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block218 : Impossible (0x20040010800a040000000000000000000, 0x2a2bd6f6220400000000000000000000) :=
  checkBlock 9 8 16 0x4aac4042ca258c957f399884757e58d4d23839e41dc835880fe359cc941fcf23eac57ef922a11d28c563e8082fc83a2d4c7783aa410f1ac9486c85361dc10d073108741854c84b1879adde44444662ef47c8f8a93ba23210ee41ac5fa1ac35a0c3b899bd5063fac60e7b1222c44b6869b2fc43caef58a82c4fe778589ae1e48cee0e24a2fe620fa9b2b81eb2d9ba0d6315131162a9a9c1c3d67222b397e92d24a794dbe4ce0be7d0fa9b25a1131577892d0cef4d82f9f49b33c3c4da441fe4f2181eb2d8aaa66e1ac9692d8a9eaa98388ad1c650be439adde833dba443dd22c4e91d2897792511b2f8f72108a9fcda3dac4e90673f8df071d2474659290f8a8eaef3b88a81fc87153aa1f43092c56866714349896d262a1f5627cc1d7e99262495f21232540495858339f4897e892c2c3d6be475fa671f291c04ee107331ac2026f3e98c45cd649bf60e0ef0f02fa24d6830be48e026323e12b1f33a030b1014992a4188344bf57e08930c550720e91c043e9d210fa3914b11ecd68311b8e89cc7e160cb394a44c5294493274cb62a8388391a45dea3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block219 : Impossible (0x20040010800a000000000000000000000, 0x2a2bd6f6220440000000000000000000) :=
  checkBlock 9 9 16 0x8083c9edde8382fe16472dd26891073591d10eb7419074884162a930a221b233ca0a43cd61e51d7e9ed36a90338ff213b88780659bc966339858ef0c1929df0b8ed0d7e098a4515858913dc142a83692c7b268f908fc5cc6549ecbe790ae47ccebf4da64404d60ef0d6811ec3d460d70f4053624e51d543bdd2112ef20d471516e243374d8d61f2934181ee868941c51835a24792e8ea40ce5def548882adc968ac9ee0ae922a0eb21414f6106779ec1ed0677c55d250477a02f560a6d520f5808ce41a8d62082c2cbf2b8bf1f17e25b15162654163e6741c10b1e9363e750b7878ea21eb13a60e3f41fb3182c2cf94d819e16750674dc3d7f371230b19bc1ccb010216a3498eb55328bf1469143c5897e50e431d8a8e90f6911d60aef4c9f49e91d4c5621fe8fcc4f245447e2aff41d52087c54aafd2a41df538aa0e91028aa49b8aa0e6774880ac490c748381b4eeb15f836a4d366701b4eeef06d3b926bfa183cc748a821bfcce8dc2d36839d53224a495ea7917f210272910176723948a24d65f8fc2c1ac892f94d839060e4262792ba6441a257efd045663474185f48879098d1d0648a2493a0840a46162441065120662839e41968221e6b41a02892663aef518753d41d33741a3e910ce3a8969fa454192d3c40ea489b617373a4338449d4bf1f4d8990a09b5fa752427e86d49a0c4190e9177cc4262e9228a3aa5417a8859b448bd448ba43d617374d88e8ec1d2917a9fe2663a9b8f83a9dc930499b4ea48a6c24d1224c7d549d28377c5424e761d41d298a2666831bc36a4e82122758ec1d6e95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block220 : Impossible (0x204400109002000000000000000000000, 0x2a2bd6f6228000000000000000000000) :=
  checkBlock 9 9 19 0x5ba1c9087b859dea7121938ef5ba5c4150e20f1d4baa4808e983890a7b417780d65f8fcf505272ef11b9ea0b273a54e91136808752b880bbc2ea6c7585874a041e53628e0e74c3d1d1d4aa146890518baef44844bbc224aa49974f34120424d463cbe4418835b87c9c536e9488890ef3da3a970879b90f77a029b23a75549f44d92d0b254a6c1d4f6ef3ba4e09115ce223e574dce40af27a0832c9d0e11f93849e1e8326c5b1de87410873bcb4ba8904d9c4a2a99088f883a448320e3b82a9ad070f939278584ae5a5f77a2410327878389de3ef95189112d3ea0cff1dc4ac918f80aa714192233d0c2065af90ee7b87a6c96aa5d2075539ac3e60e1d55277a0c10f2b9c467a1841d0d029b11d7c8b213983a0cea06785ce428be4e9409f419d5223aa93b8145524dc7426e86f942e4e875fa7408187a6c3587d4dc840da77388276bf250e292bfc1b53d338f70f4d96e8713a22b3710e57388969c41c50e6785849d0c43d0e674dafe722029b07b4d83dc2d4f1f0ff3b92d26e42e3e7fce536870809c4ee1f424cee712de0ea3139499390733ba1c9321e80c9ce240416496a053a0e34343ce6160ce8720536bf7c82c9d4474ee93092c7cb215c49672809ad7e04999cb339435360ee513a91525a7b2fc19d370b38a1c80a420bf4ece44e89d1acf759969f552a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block221 : Impossible (0x204400108002000000000000000000000, 0x2a2bd6f7228000000000000000000000) :=
  checkBlock 10 9 19 0x14906b9d94f392f857e5b39405f29d12213a48d063e09177d049684ba449da0c9c9da34d64b4a9ca48d24e02fce64f41969e4a93ea5454820e5a793e496aa4fab112a23446a54f21f55213b8ace50f0fe4dc21f537cc9c3e4eb3b9ca943e4fe3191a5f4eafc4e40eaa7a887f77a74be488489c43793b878738faa420c913594eef4a82548d549f5627b131938549e480849c75f298a7442c204faf94e95225aa903b9c5029d52c3d7e43c43c1e51a2a69a8a97cd69529629a9897d2a14aa91017ca74ef0b2fe3e2629123e456164750b4a91aa910ba6a627921625b1d1230b8aa75de43c2629d2f95208d359b41017c9ac77409269d52afc4892743cd6988456870f07335a629185bbc455522fc9893190a54f203cc2d2a5499c468a92254a2a6ef8ac3c3c854a96167cc065a23b3112210f013b97ef943d3b1f92812a1f353809ae4e4e40f6a9276a701115a9844a4e3a57e1691779072d4ae36019ce2779ac11a6738c7e734108d9cced170893eac443c33a94e244c542022569dd065a5f9387b778ef07797e5a8952a4443e768f97e0a5359065712241be409520e835324cae359bc1bd020de8120df2bf938831065f21e4e4f241902bf4684682fd7d0f8e9adde9d12229412a9337a3e77ce63a588499be760de832462e25b3911f1e6731d8787911d339068d5faa60ea3020e06b9dc1e1f2d4692d43d3739017e3e9ba98f6914a81470f4197f3b3fc41946911f21e47c87c9c60e8308ace60ebf2583a8794197cee1de867f26e45d7e7f87f9ee8650486846cba7f94a3f3902fe530d9ca560f72d87a2f5114e91838107af87b439234f87cb446e0e1de3e5f81ae1f2da887fc7d0e4b523397ca343fcf608987a3f5311f25b3b45e1e7b8a828325143a0bfe3f3911f139524e241d0e5b0f7ca6d3a22f2d1362a30523f2d3e91f4a9ec1469553443e66778f82563e7b4da5c0f68326cea46ca226c19ca2952740ce7d1065187a3e7b03fa0e8e0a33d9f41dca2952fe1eb196c541fd06083a8ccc0f6834a9ae1e2732b8691b25a289ec3eac62a09d8aa0e2f0754ba451867106894a81d6825702ad04723be0a414eb2910594ba4a082633d28dde4709b21cbe3dc7ce996a240e71f5182ca25dea54882363e245d32d23e951261d25742c8d1ee5a3fe361d487a8ce9839dc4b51221e3dcde2a1fd0f83a0c28c92c16a24ee36048a9452a35128708d048a1e3e5f44a8c17e3e124711478fce4fa10f1f449269596bbd52b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block222 : Impossible (0x280400108802000000000000000000000, 0x2e2bd6f6228000000000000000000000) :=
  checkBlock 8 9 13 0x10b19c19e16952343bd3a5486704e6aa77a1a74a98584e9d5f2a512b1f82764af909d92c568643c750ea9320c14e79a1a6d3226c13af94c6174323a29e4654cac2c49508daaa767209b4ece6462731d8a83ea6491a7443891c951b1d7cc7ccefd048df29b08346ac5fa1620679590d1f46c8d5245c2668746c8c26d1a892c41d419d37259cbe53ae909089d13993a963a05995a1e1f6b1f8539dc6b027502a5539de590fa2952624e933984496c77439d6864ac528a538a6c216a54ea0421e5f125549d44e6161f9854a092c2cc23f4ea1c296562170d268ee10e4acbf5523a47552a5a487ca94e20715286b8ec7c26d3a3594b2b20a1f2731e5364d04e9ad4a7792a34cec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block223 : Impossible (0x280c00108002000000000000000000000, 0x2e2bd6f6a28000000000000000000000) :=
  checkBlock 8 8 13 0x4aba43aadc52852adce9a8954568fa126b74752e989e45888ea5512475524c5d224445672489d4468ee0ee6d44c2c0774d9b4a94aa4d6e12e793a43c9dd5b1b04e64b1f153154381f4919cc7c234773ad26422b425cee7574b04182774ae3e53812ae914aa7b7a17510589f55a272ad20ca77e895c7ca774a740773ac7d0e22b399095a14e7574b04f6131a5a6c20d1d2b536a713a3a522090d3e3a9909d46ba536938dc8c1edd25b895c84234eafd07b91ba4aa48c2b642107597e85169b2b549ec4984da5d318fadcf22ae6d2dc4895a8d0ea11b2b14aad1d92b549ed8305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block224 : Impossible (0x280400108002000000000000000000000, 0x2eabd6f6a28000000000000000000000) :=
  checkBlock 10 8 17 0x11b210f14ad54474b7310ce8d91b35a621e4f114190a74eead1338790f90899c3cad82b044860a1529c99c2961e8e9ec87899c3e0b256095b0d0914692312191931133879232560a3492be4ce4152513992a0a8d24af98d848a74ad0a49e6427c9d49502761f2599887c94d6773dba410b60c753d4395a2373122ab70f2ad4a855282954f61e4c47ccf4c17884555a8330525868275f31b3041ec1dcaa48a364b0f74d0c10598c5d239282651a917498248c8284ca34f991c943061e26646e904c9dd82246993047c93277928950813ba7456b05d27b182256463060a27490a65d31b4d88aa54b10774a962ad30414a958a9830f21e43d2a8bbc42449d569830d0c109ca1f254e92a60a6e82e9a1a9c4884161b333d88dbf48ebc5059882a4fafd3a4235d211a7d7e9ec939184cbc4a91531b2743a4b7909fa20b1b93815a79869218dc14f13d85b9fb3d14af185d34524e97e9517890d82cc4498937495a8583f67a90895495d20794c952fd8590cf72321e2170f9087b090c3d332a90f48a35d210d3898446c854a2367b03cc96b226725749328d82b053611d78a1e2349cc2d0d91c941234c67a674a84c51a670f6234ce9d11b4aa2449cea46a6536fd1fa1e417c28a54f29b11a91296723f44a94b0b1228d2c5322742466724a15459219ecf249d3a9b2947e2626b0a533a868da4491bf491885cf44aa34ce2174d4c4f2f126ab48290593b054f2b095d35524e89d1223cc9442e428aa555a2aa8a9d51d22a891f23c9d2ad0914751325608c12b44a9313a94945d5afd828950fd9892e033a1e3b25295f2ad015aa5a5d250e82b05e22945ba549d304295f260bc52309d242c13a69229452c6c9d4a943262c11e246c9d4a9f4275328d8f960a9672751f23f53a02a54a7517e964e64a8760c74416527ca861f28d20a790fa9d1433f69674b069212e553043c9434ea1c2664282a964a45491c75312951b4aab4ee0f2f9046c8583051155491a3f4f156856be4a92654a20afd08d82a64b728a82ab4f2242710eae93f53a1f34107c9269099d0ea560d246087c89d60d6521060d5dd323242f19c84c6828748e3a3c47e84e63af9789e51b283210f15b9fb0556c942a69a15b4124a415fb3124a0cf258e8753dc8cb73c8454db412363609156d351527208d5a748f7234ea553609127672ad09b74b04122f956982f111b82890a74a1bc51b4155a28f0560c9c78823b4ba0ce412b313e672f1568a4c85830b07b9e8790f99ea644cb04ea48c48cf99e8ee9925d5a414988469747b4c9d2953049d0f63e4399ed434ca364e9d44c867829f2246793e5e2ad4dbf54f1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block225 : Impossible (0x400200400108002400000000000000000000, 0xae2bd6f6228000000000000000000000) :=
  checkBlock 9 7 17 0x3e42a63e2344e5f31f4361ec108d16e892653624f4f43c3ab054e2442dd1246c48cb50f4c965de10f2cab429e1ec13bcd7210f10914695280b04246f9091c947e2fa02a96095a778f84963eb72b419c07b4eaa64b0fa7854ce5430a9a08f725287018fb0536152590a99292d88adcad77a1c44824c455248841d527707d548a944bbc9b5b83bce72956856a6c47d363be160b725789b419c75368f13eaa53295005154a565b394941f32544a7425d522355ac11274e896be4aa264895b8456732d09925cb6c1549de3e095549266f0254af1f2dc3c2b4de5b8134955496e5b879dc08954887d7d1a5b358224912a8894683396d535f0b6b78f97e0e25a7304b6025f1dc874e9228910f4e9229910b88a4a264fa8faa5dea3098d44672d87f54a160772268b5503bcea63499953a1fc91896cc52377a1e9d8883faa424e6f318779f4893f9529d8381f52699224468fa40512a90ef3e84c9dc7d4091a0469ae1e3d44a75463e4991074e8359d5263e98c26502438fb0b12519d010d6751f50ea90ce2a4fa3982cd0d029b05f4e84961a551460e64b09a6741ca3289ac7d54a3582bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block226 : Impossible (0x200400108002400000000000000000000, 0x4000ae2bd6f6228000000000000000000000) :=
  checkBlock 10 8 18 0x182ad4dd3c29d5b372fc1fd365f8b715551afca7053c8cb28ac4490860afca38ad0e1f2b11b0549ecea7f4d9055397e13a2429b146bf29d833987c34234a92469e08d2a4aa6b1f61e02a61a5f48d3c99817cad2da3496922a935c3d461f27f2a415311a091b2b054cb4e229c4693aa310d46b04d70f5fc1c46c1dd0ec1274ea568224734893b43027a312baa41b536c13d8859dc895b95a872a296848c8443d36a960c1454885c453221d82bf2c80878ef4388aa4f648a243a922c13585fc3d1b085a827543d828dc84ad414faef0839642361a20aad8ba6cbe244ad4344155a2b485c154f1741cfe09b4cc942726b3987d4db04488915684da6478ce5827b01f267969ccd6a30af1b182182752b4ee0c19b984890da9541536b78f88ba0e9910b4c84ea360e8f99c1828d83cad7e10b4ea65072dc2227b53b04133518a85fa653a0f613493290829ee5699609d41ac46e1699539129177cc4504ea48854cb449857e5b017c8ea9d5f843cf127c841d5e21d552950958dc2cbf13a2761e80be5322fc0ee6b448fa1ac972d0ef3b92541cf9358389f4969d0711f5523690710b2fc7cef8d88107732a648917e713bd3b0101cd131f2f815d131b0ca9d127073bcd6915184b63ea308d97d52788a9112a3839dc43496c7de29b5b8990f920a9941d4e77d44378fe35c6c546524c9f2f156894c7d1b048c7d1b38cb50f039a9d222451a048ab63e958fc246870f35c84101091a0d5c7e6b2de3e21ea948c90839d1cef43778f916e592b536870499ceae15b5777a1a10f53c2d320b7879dd53051de1524d35896be6020469ae3e83ca4f95683bd029d1f30112ead3ba8c1b507a09170f17cc1cea038ce47789d51a347e6b26c2563f2c8ea8787825af91f9469380afd8327 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block227 : Impossible (0x200400108002020000000000000000000, 0xae2bd6f6228400000000000000000000) :=
  checkBlock 10 11 18 0x15a613c92351d1b0d2722d8244f6577495b170434f299929fa0869e69682c955a20a9909990ab40ea992b69ee98b9fc03ac2c8d4c983259c80f275a1a662ebf0ea1d52209592ce63612a78875254f73946d5a09ca451a56c958217e9d04cc2e4a95132264bf2b11a274f27c89d3d87f2540732f99e8e792fd1b4c9d420ac11f84cc168e0a74ca347c8539e5327492a7b91ab5fa20a910913a9e407948c951ac10a5a0a7921c9a8dab41e52e244572f84999c89969411379cc2e36955bc7c3c86d419221e4448f23ba0c911111dd060f23b98446a4409590d1ca718a0e46e94e84895c1fa7d8286d1d2912565a09a75254f27b1d2244749d64a8a8794ac6d3227411a3e954f6831d21d20fe0a574693a9160882a44791b40ea55398da3ca347490513274a448946b0449a724483d9e5060ea4195c7b48a556eef08ba46621d6221411333c933054693a91609fa48c2352e9188fc95823f56875036afe62992b43a81d54e794c91756be445e1e20d7ec1a18c12b418325859250c185a831f246ef469e4405de404859e477aa5324c49756a542642651ac12f8ad12946b063f058d9050829cd228d122952b4828f21cd820f2973e55a03a95e8e9725b314a97c4b63e1063ba35827cc3d6f270ef1df1123efd9187ec2c7c85b24612cb685c7c42cf65ba860ce5b42e7b0f3c8f10be792250e1ac33c2c875fb047c806b5fc7d0f3c952677e8a18f71f1020daa92891b0f1437c86b1b512bf60a7407b46b06923c5f211ac11829d1e50e00ce8d8fbe5e23e582559eab64a2fcf11e219d7f25086c3c9ca4a9ec7c1ee7aef3c82f877c45527b077ce4f2ad43892c7d7f230793d83cafd32117789ed5af93a856a831f09d77c840a98f99dfa0a74ec7d82bf8a8216f14b6722b419e1699224bf7ec7c3c8fd9688906d44cb56e0833c8db2d4cbbc225de23ea90758f8570fa83485de7b7e8496731f5692710f3bcda3c67a570f23f4fb21033bf4ad8f8ad7797f0b4cc8c224994b63e4b488aa496adcad0b796a369977c552b1d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block228 : Impossible (0x200400108002000000000000000000000, 0xae2bd6f6228420000000000000000000) :=
  checkBlock 9 10 17 0x6f12d7c952448fd08d78be5155687ea2a750933a88d56c950160854adca32b41527b7e82c9555a9d052eaa751d87b80846adc2a4fd1dc8e4ac13bc7c0f254a363e22a524f92a85d114289d5529d01f9de4a8d60afc2565a275462256e095968834e844a54b17e859569ec49562548fd93a8e46152b73f42dca354cb4ad1064b5524488fc8dfa43d5a2b5469d8abbc20a5f3e820a272719692d988e4be574a87ca751b5683ac044983aa26167cc9505608570573e92d8f8435b95a9723e73097096d060225a791f95c6f389ac7c84c9c44493a6501ace25780a5423f1b3048a4d2fa8e0e2770f2bf1b0893e4fe87adc5b8b79888d60cac15d6e0a9274ae3597d463fc1d062827900fcbf21989f2098a367a798da0e991239c891c2d327891b4ba0e7cab410f35c94ea11fa0a1f2590894c6c94ab60ac153853c1c8305f20e52a324b0514e47d46237395683e9b58249d041ccd653921415321d4a0c95056095c8d91b568266629197c6d5189383851a0a991e4ad60a35de2161f3254e892be5155692560c7c1ac933e820c6b24d47272353b0710d1238593b2541cf224f1f41c85883d151a48e4e4d569211258fc2d82a70a38aa0e22a7f56828e7295098c6d3951c5413a9351c1e5a051d9e7343147078792113d9ca36ad41c23e9d4495a41898a3f3941cfaa391bbe3a91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block229 : Impossible (0x200100108002000000000000000000000, 0x2a6bd6f6220000000000000000000000) :=
  checkBlock 10 11 18 0x2bc142ad8495f151093a83e857cbc69388f7474d91b05d34c241ecbaaf0ef978f620d6f2b4891111ba389997c4c7b22e778ef26cf606948a0e5f095687520c09b488ef41c24bab50b53ea5c4b65e09b464d6914ae3e07948a6c7e8de0d29157a0d6ac1498950f6ad056c56a20b5359c4ad4b856bbd8222a3bd6a5d0755aa348c9dead84a441232f9e6620973086948d1c24731338f70f4a89d85d349269125e8f9de750f70f5a891d44338409ae9a2dc7d1106925f4d16e7a8c848ea34d8f92d77c24879474ba2a0d29122e8160c4d5a9b0f108d3cc3c914a96a60bd54e0ef3e8ef57a54ad0418ea7d4a83b9d4834695a07720c418de95a3aa5ea2d55e7b1de21c53ab612046a54d6a97aa5d630509d13b1f7e848cf3055682229d87ccc1fa7b2de4649c7d6a12960c1414f40c649b8791f0a14662b0f7ea74244f247c97a3f3916f0f60ad45a83f502a78290f09cbf49b87a0497ade2aad8988fc9428d42284245031987c540fab74993a3f488a761e0835b91522b55782249322a441032d48b04b1020a4d228d1822bc4b483a45131f12243cfb155bad419d1a2341ed1b2d40823f253cd940a194c1cfe2832f4d9d489896cbe3e20c4a6da910e29b40896c1d1f4dc25a7197a6d268d9c8969f447e7223ea1cb5028d23e11f9ccb51540a6e1e9d7abe41f2fd0f130682f5129869fa7cad4ea1f2f54352202464b2b25648c4d83050f950bd4105609de261f2af0e6c14dad44c9e22652e414fd6083e4c14da347a96a1c43f5de2d52eb73051a3f4b57c9d6720c14ba349508d3887ec8d2a9b2fc2de0aef95899b04304faf5060c3536b548c7d263e4226c12a8504fa2fd234d4ca230d10f7cbd427313869ea44d4149532273253f45aab5f31f03da729b3a8890c12aa6c466ba914681ed6a751193da4426725a896b2300e2913397f2525b061a54444e8a23ebf07535d0672f97aca53a43c0972a8f33d34bf4911f23e522a112378922535ea415fa950489d652889322aa4e5f33d7e843df28d11a13b9cd05f29b3f5ea9d0a6a6e664c5fa7889711a7b3060a07b46a6d299c878cc48990da1ccd2987851e8691a2413a774d9ed0624625e0a71304f948ad409b234f6b5a698244446ad6321e26099d172128d98319084cf476ef8284c687413e4989822d5f31f7eab54e0ee8d3f4ad0fd56a1c3a887274f54b90f2562128d2b441ad50f0527495a1e107512bd0e0758fd653afd23e20e5629e1ef53dcc44388fc251b4693a14e97212ad86843d1aa92b420e56b5828779ec77a4c77a9c416562755b1f7ec8c0a19ca74b52b5fa7abe562ff (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block230 : Impossible (0x280000108002000000000000000000000, 0x2a7bd6f6220000000000000000000000) :=
  checkBlock 9 8 15 0x8a9f67b4d5696f191820f259182256531f568579d41dca1c2cea15f2303ba1e870b5aadc48cf2849090ea25f1f919e54ead8ebc407d56c265e4bc11b3148cda0ef5707797c8c5aa5e3e4be2ab74983aa94242a597897c7cf29909dc2476ad03da94ea4888a8ed5ac15384ae62a90af4aa642862a4bab5630503bd0e2a15f3123aa578827a9116a48abe8223b3178c7c27a9110eb5a092927b1d78c2d121b4788b53c63a82abd1b49813aa93a922a560bd40f7594e52a5a84a9a532274b54188291d5a23a89112992d44ac93919234147aa36830834aa66633d5884aac44badc0973ca9e0a11216d325bbc45883d9cd325a96e60c16623c4274c69930452e625163a2744ac743bac6727b0af9cade467520a0f6b111d9ca764660ab63e0b13ba64a18b18fa5e1529527448d122bd52b71521b55e1953a998e8b10b1389329d28291abe7275162126b7091aa63b1b2bd2a4745babd6a1ec54a32b1474994ea0c132718d858c8d194eab62afd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block231 : Impossible (0x200000108002000000000000000000000, 0xaa7bd6f6220000000000000000000000) :=
  checkBlock 9 9 18 0x5490921d6a52836abc4248eb549c547e8a93f4b5052d0686890475aa4e3b0116a050c550ead2d6122bc9d7a8284af52a2309036cbd0e2952b15016b2378d055a98a2a0fb010a97895e874243b9369552c74295222a436922a54391a0f6912a41ec4567a912bc8e434a8e6f51225041467354cb4a6a228fc250f0909de86f18e92312157bc5154448891d14a914065a78c256a21eb512d5092b46847e72754052b290b557a5a06d3795f432631f26d2a0e63bd0d471d14612d2fa8d525a821e7a5d17c9528d22a57aa245192a11aa93c41d4da1d55248cc5120a94a9d62a203113d421cda424af11a792823ea1d124ac756a935bc2c12197a654a12d97c743d8439f52d97c255a14a7b03ba6e632f2bc8e897a951584ab42445497e87978f6c10911d93610e488ec9b5288760821d423b046a86b243a6c862b47d054a35423e97c0fa5d13325aca6ce6b70579d54a04dc565f090969765e2af2f1ee128ea955a7f858950794d95e2431d0faaf52a643e87d5284093c8711a5911a9706b0878ac265e57a963a234a50a146c9522a31362131d5a83aa548d0a11f4760b546964439d4914dc7c4684dc24ea26d230b12221c9b095a6e9b0b8e82ba6d5f2310b4d9061f56a50c54da11584ad52eb7498304b2a50f21bd829116a0f1929fa554c826ca51dd551f568ad16a1bd5a9160d5c5a89503f9d442cc6912aa95320a54ca5222684a6e3f2d5684ca942271f569072d07548afd832f15a0ea79092cb61e9530410b8ec7e5aad4d9ea0eaf10454e32b84c4423e6d96ab41b53227b2b212ad1ad2ec1529ed4e0f55188ac255a2b5fa7d08311b113d84b9b43d92e7956820e128d1237e94f84ab54687043a54da3dabd6305 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block232 : Impossible (0x200800188004200000000000000000000, 0x2a228262222000000000000000000000) :=
  checkBlock 8 8 16 0x3060a4b08f40c6c29f254b82fc8c6e9bc1db23a8a5e36a50be48c41519969e451e0a6e8ba9188acb49aa91429d95854c05050d992c8c3765609d47b9ca1a1c4616125918e49d20a6ac2c1f636416168d1014147205d41cae8e21c41b9dda7b48848a1c122874b9ba4b037a45ba11e877391b0b08d25cfb1b52c7447e0a143114151f439ce10e5b1158284be0a8e8796aa1cb1508a56292e56102dd3f51108d39cce4ba9637131ba49492cbd1f828e70bf1fad852c6421ca546b742952e11550a1dbb114a423d0e5293d3e9521627d21d421eca3cbd821635f2af3d4a64a04d2c50e672a62305958286271524f1d04791a6752b75198d88723a52c6411e872d8469cc874094a2af4937c1425687888438e7250dea98288d2566f52b748db9e1709 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block233 : Impossible (0x200800189000200000000000000000000, 0x2a228262226000000000000000000000) :=
  checkBlock 8 7 12 0x9918a10e4b95c151b24224b0595862a5c92b9e36ed20a20af10fa35a34ce0736291f0520a1cd1eed48839e0a4b9ac2369739cd70103492e0a76853e4a4b4bcae4ea522239c911228d294d68d88cc442d88710ea525c16571322639e221ce7d52807ba3a7b2b338439ed068d828216a146ca452c4412b41a3652f1037a354a12ea512b358713da350b48c158b091220fa62a44a57691f10f0b5092b2022572d6ac2de22129108f528285e290b54c53c84894ac584cae0af5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block234 : Impossible (0x200800188080200000000000000000000, 0x2a228263226000000000000000000000) :=
  checkBlock 8 8 15 0x4a9ec829bc41e5a838ea4425cdea50d23b496a54b13da161f420f1d24b05afcb656f512385a3620b2b08d33a371d528f108d95c1612095b551d91a8495c15c205291b05848d50593e90705212709ea44a865b2b084a36331bbb97c105709f50910520a7d48912c53d9091ea23f1d829f40a58ec8de28985906730fd8c84699c790f32f354212b110b37a969a6a9fb1d8283d65a10952c14f52ccac4be57014b81b65a9708d91c2c7b4480ee571d084c14fa0b63b46bd44b60a1be1620b2b42dea14b96cadc2d55089c83db54ed70d2c0a1849228d829da1e41f496a16acad068704465aa125c3c8162f53e94b2f84a5b052592623e97cb63713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block235 : Impossible (0x200800188000200000000000000000000, 0x2a2282632a6000000000000000000000) :=
  checkBlock 10 7 21 0xf14265e8d34bd421442a85324e91a0e69396d0b9183ca548d82b848d86912f969051db219282165270cb50550a34d685a447e9ba6a8c584823c0b6992291e7d07b22a42958ab743691a4ab55c24144b5aa415ba8701751a878298b0911182897234dd2a8dd111829ba6f12582a229784a948a8285ab112230982915415bae120a25e5b4392602864a8d43c14c58486ec8c479bc469ba23cdf0944d4a22aa10285ab2d88a5f0501ee9f217690b84a0add7099e562943f4fa4a9ec4c86aa548f285c25283c4dda89f46aa850f2b02fb852a12d91a3e73478a11f50f0b01ac8f4a94279708e10ed6ea4673a94a88ed6ea64fb1b03cb55c225d4a41443b5482b14f6374e1078b550e709e40f14494287385aa83cb4052ccebe8792a0e88c265620a6e889528fa5f0195ba37a3d4a29d3273047c454a6e83da24a16aa1e162aa7d142d53f4c506ec24fa1ad12a58d964769070b635512873d94a11b5f07d1bd4a444d570d3c8f8174f3053c51e3e94204996ebe8f378495ba52966468744e5638444dc2a10a5af837a941f62a2352a6ab869e89b74e78d846b8491a943751a1ba99235c213448dba73a3c6f1f48d529cc6e9115283da24a16aa1e16678e8953141ae360e3274790ea510925f1d529faf114ae780837a5c21c96dd10e057e4a8f43c74e137c2c20a85379ac216dd378951ad2e738839aadd415c27b10b11ee7378449ec9906b4990b39d4a650a7858f66f6e8875099c529136a825956420bf1d0978ec84873d8f13b47691d83a8692c84496464ba1e560dd3c4a16ac742846b225aa97b86172d0a5808126898eb55c203e83ed469f1d0d72796a5ce776839e334138411b2170bb50b14323ca29aae19092185c75bb1b043cad0b92835a9ca11421432b42e4b050439b62a82b85ba4158a1bc6ea0a739c44688f4ba172552c2522a90970a585a1e3a938236424ec7446d2f157091d23a10ee144e2a9d12546a944ac4e9fb1d43848e96830f2a17094ad58c91310e7b0479bd4a0fa870a592a34469c23ea0e132b09723ca16a86a8a9a3a1c37a942964b099586aa1e171d82842c284cee19ca7408a9f48f33ce4837094ad5415ceb1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block236 : Impossible (0x200080188000200000000000000000000, 0x2aa28262222000000000000000000000) :=
  checkBlock 8 8 13 0x7d52c9c295220dea52c4e60de910dd8ea62ad43c2c6e9010d946a16ad125468e20164db252891a2739b054a215c26b0a5245ba1ba82a4501938a10ddada36958c815f0f19cfaa5096b861e40484b8512d55884655e9511a11d82a03194aa948c85098d2652848c251ad560892be5010a542c341c50252905a7c9c3e90229523190ba38860c1421a61306126c9954a1196ec74416927148a355a1bc4086ac241bea69146ab41aa5746b0420a8d33884b55c257ac415e6f5682129135ab47cb051a10e9d0a3c553ac12bcdd08d6e9aa234a19bc972be8e2bd92ad8c94721ed570ced0713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block237 : Impossible (0x200400188000200000000000000000000, 0x2aaa8262222000000000000000000000) :=
  checkBlock 10 8 19 0x8d1931d0b6297390dd44b565a0d58791b4b9564ea51058d849dbb1b52ab4f501c51b0f4164e06925aa449e1e8d01a51b2787ab54a0a54ba0b277ab041baad318c90893dc3dfaaf11a1b2dd43c6ca752204a9211214548f2f2ab867693d44095709ea47a8b2505192325c21c31193891139a193962cec48676e121d2787cb56e234b70c5918c5046c968282c3d1d93a4413b27112b707b4e98a112b76acec2dc9643cbe1e82bd58283024a8d95a1e3a11b2b0978f88995cb424a6abc656670714b91a06f8ed0dbb1b52880c6c9782fc6e0b2b70841656870556ea0a236d94698aa55681525b52882a96371f18a468a91521531d46a76a5918505232718af5828d50fa24b1d314ce0fb1d80a95e32b60a3c4ee560be1b25f56a94b6152e1182578e12a4f65f15a578fd385026b05b5494a1ec34a955a49415255a8a5a4353960a941f4b6e1359ea8d06f93842b841f5ea955b81ae4b2703ec9d02f56084e87ab84d681017e76e14e9ed5e83878245019686710f469327d2028f60a944a895294244de1126552b14d60359bd22c53dabde211b2712548848a025546e4e0e6670a0a24924ccb4918ea944884746b2fd2cce25487c344ac74f207d33ce4a5c750d0a2ce52b2fa4f018db842364e2148d85b46b654aad13b46d4a434449329520dc2af6e805f92954693dc743d90f02766f0de692ad44bb1d042956a31535a36e108f9ed2a00f7419da548f1d4189501b65e8348850c98cec8f2b4acb5ea4c4429062a4f28da55c2b72b43d8d607b8ab85ba43416725cee2ae13f53a24c23e5f429ba7b1ad1246c1069d9da3afd56abd930704688d62a0c8f24c23c933cc6c7618a930c58d92b496428d3585498a4bcc92751a49818d2e6e992798d8ec18a8d95a02235926b8e81ad220f9879e4429a42730f414d69146b15ea1ec83a6495c144b4265bb011e9228513b3d834b260e1ac32497c1e96959ecce1077e99c11cf635b24f29525a43c4196c7b4c92a06946c3d23428419a410a8d96a1e6b48b15c20957e82461e9570a0420248d2de26e992930813584eb25fa62c6c0890798ec7e1ec920d3a0f29d4155a13b8690712f86c3dba21a83955929d70885629ed5ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block238 : Impossible (0x200000188000200000000000000000000, 0x2aea8262222000000000000000000000) :=
  checkBlock 10 10 16 0x85cbc92c744ad06b710b4ab043551a42d4e2732507ece6269d438849ec93b546a90535612354416125d1be7a6ca340df092747e814880839d92d926f26456864d1522226d54953b190a787883a3e7b46d3a2148756bf55e06ac1657273f5eadd043923252563a29d3210992c744963a09696e971d42e3e8f41d4a12b2320ea5053a650af957812547c754a48aa4469e5b212691085c74cea508799d4a9528423a859cd121529552843d2a8129444bf5eac109352825b0b3f4f223b194991d2a0f585a5542af18a08d62c251d3d582830438874699e121ba82a1c398399accea58e825c44cacdd84a95221faf523b0b14a315ea14a4b9ccf53588ea5452c06171f046a1e1220480b15ea0d2c52a48d52cad828f6abc480885c05ba11b0521446a243763695126649ac2250a46825f0d4289d8ac3d0541ac425b0f3250632636b7898b10f610ab1254a927696227412a29527458a34898b64c5624e83da144ea551557a0e770f132236994a9062027946d52dd03da0d3a1656e54b260e25487848cbf0f4290f21f1341c3da17014a9e422487a170142cb425a971051e9e61e1ac919e47b418416270f46ac49d10b8780ae7935a170f5883750f3c9ad2a1153388ac35927b4eabd4e46462897c144ec3e2a4156f13046857c9d0afd8788da15bb0703760e855782762b0f4158aa77c83e67283c3c9341414b0196a3a0856acb437bf5150a142844bf51a52c1c1753a2b32d2429d6a8de13b3791c2772d6acad15899314844c53a6f83a0c284d60f2fd378989e51a21b2f62a9e1eb1086a248eb24aa214163599dc3e5a19225e5a8304edab0f4bd072b8988aa841431d4ab260eb71399383c99243d02470da4ea1e5e0c9a8cbcf63e43f50ab129421a834e9ec418f23dcac2552652b7450837543153f50a52b260e1bc434f69d3142e8206627b4e92a629e43cc1420f0f42887a748540a843db74c953abdeae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block239 : Impossible (0x200400118800200000000000000000000, 0x2a2282e2222000000000000000000000) :=
  checkBlock 8 8 16 0x98a141aa797c91f2d90a9d04ec7c10a6b47caa4e93c2053a12e475127c8fd233ca9e4a09d0d68598c94d574a342750217d0a0894ea063a07998c94d54744548e5b1ba8511542a646e8f911f91c744083e47ea73c83c97d0b319289d6aa34c70b0852b811e4a35c753a19c6e8a9338e2574c874cb48ea7445e4af910a4eb751ae7093a1ef90e6939d808f5f35ba417cd6a726e2e42c4c40bf4f35ba4c61cd2685cb50a29c45cbe29dbb0b1ba934a8a708d359bc235bb0b54bd41b62a09b78a6478a4d2a1ce85a24276dd41cf2934eae412598849995ab0b09898d0a9b4c88309396bf41ad4e1f26b7391241a6c9c91798931a19122261a80831cc46ac743ba64919f2938fc2d3aaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block240 : Impossible (0x200400118000200000000000000000000, 0x2a2282e2a22000000000000000000000) :=
  checkBlock 10 10 17 0x2dc35870c350e0f74737cbc11754bd413b1724dfab9a790f0897a90598c2d5e054c8cb74396ca19fa22ad51522c56ef52e50e1238ea1d3a139adc8c063a0ac424b15a2c3d0ab7579ec272998e87cadcb11254aae41ba995ca764e0f7051313d50a0f5429ed22632dc48e3a98a655f0b3bc7c4887b25a21c7b6ec3c1edeb1f0579781e5eadd879ad0a47c3861e24685cb63e1e4214791fcbcd67b39d2a3749721ee70fd4682aa348192a2b1d23e1e23c92f2f3d9ce0f28110d87b9c13e5e8788acbe527b8e9ac2026ec3cc604735cbc0d73b9790d87a3f1d3d828a0417d0a1cf276a9e50e9d56848a04113253c89d92587a3e3f0d705489ec1e2793d825ce2154f27b39cc2ad070a774303bb869e4f9788598e3e2730d10d95ca44052ae187847d121862a4c41f9ece73c8d50e9d5c94742c1129574843a3433a5412f7aa165a33c541c51af9a1c3c12e914a87b46882a5c8789c9c52f270714a818d2e3dd9d0548bd50a07b7e8873ca3425d221ecf2950d20c697938f603dca52a577aa15121e40be95272712ba147b21604748a14c63da26371f5b92308343486c8e5e7b04ee7298c54e928809a634295d324ec87a7663544993db9c4c61621e855b83a53285449ba0aa6b12526512217154e95a6ec3c56e4a2250a6a856e4a9d2368791b43cc68529ed535a16e720cf74304d40882a041eaf94098e1610f319330b23a20b45475fb233d80f72548a156f1f57a6c09eb93d409d8aae66635b8413a8310a0db154e9adc2af08d4895e1529570c8cf615a5cd3c56abc10a1c25f4aaa4ad13a2155aaf359be2e06b4aaa4732448fae43f512af49849d231f1c2262af4ecf67713323a0c4bd068d03ca5b5f9587ac7e361072b1c27b4491f49a556f070749ac22af94dab5025880f2ada797c3d5d30f4692b11223a9b91c7caf0e16e8af4c92a4685c9ba57a663f0f14392a0243c87d0d5e09d4c97c5691a9b07cab502af8f98e160a97a96c11aa97a87aa35c2022b850241a755e6b12b9d8e106e9e4be6b8789d57c2cde0b94bcac25a6b3e4f212b1f4ba6c435c26f0994e89d4d9c2af23e23f315690f47c1329d8fbf5721d30f4bdc256c86b84830813c90f47d3a9b57c8c958e1379234d91557878ab44ac74f5091a653aaf8f851eb69b2bc455c226e4a57a03431254ca0b1f87c2cf6048a3470a54de8faa4b92bd26a7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block241 : Impossible (0x200080118000200000000000000000000, 0x2a6282e2222000000000000000000000) :=
  checkBlock 9 10 17 0x1626f09daddaa0e93da365501be363dd6e2ae14cd3aaf014a6f9dc3eb62372f2bd062148d870a761eb910d08d569bd4a5c8ad14b192361eb11ba5686a94a6ea149108e2c4a542922031904919da531540a74938cabcd713010f138aab53a2743e5726b51c86cdd138088bab41bb0b5ca241bb454090110b15439233e4dd112428f6a55ca761e29e0f6896ea14d50268f30d9b8356534d374d610b9bc34e91acce354dd1d2216034f2b86aa03233e41424d404c611774c946ac0418cc242c4cd71540a755e9b1720852ba949904ccbc528a586c94f94dc041230d3c54a24ea510d4063a93a6daa1ac2961ab92444363a93a6dbb0b44806342abe32469ac244a58a91b1b0d527852b550d9387106b36b555f0b498154d6227158dc6494a34273098a91206b408df096ec2c8d84947485192ced1b8aa0423635c5502a122e838c9231099bc5616af10b6e90b07785b7532b906b429120aa770572aa261622f0b46a944051222e80a265742c3e44ed2f28c264a4be026b8a84548e6313b8a9adba434e90c6dd3e51a05c95d126b52a6d3abf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block242 : Impossible (0x200000118000200000000000000000000, 0x2a6a82e2222000000000000000000000) :=
  checkBlock 10 10 19 0x22a932c4112a58094e1126b46d622a50e224234aebf2bd27171079790f232af53853abd263f43f43f6969d3ba1c5c9fa23b195790e938f893a944668a93a76020814e90f53a6ca5137968a18a5879ed3a09b9bcbd4e22418e4b278fae411f93a744d97206b44a754b3b968b97e892a44b90a1cbe76931aa4ee4a9d84afe1620f152568f91f538af7c8a98288fabd0e23e8d15efd1138fa2a4e54a43aa5272f08d06f97ced05539262564dcbc9398d055c82b63593782a44de318496133b3f51aa7020a9135cee5e935fc2deadd0af4d852a6c4950b0107ca6d5aa78b90e0a591c94fd22e7c8715292ab901ee3eb97e90d52abc8e835a14958bafd261ec26e1257a948590b11a12e9524492be52396a6e3e29418d360d72d52c2d7e89047cdb2935a16256d711f359aea54a8246171f5b95e3f423e6b529f30b5fa4daaf1013b2d5c82765eb9112af95a6d0a37487a261ba9b85a460794eabc91aa4b988a16021233d8a15ba2497897a25724996f1b25e1727b10750add1228eb949abc498875c88924d5e48c1ed7249c6c35926af42b7421b2fa0a9a14f4307b4194f07035cbcf636c0453a641acd73d90e8912f37a1643a86a221c42e561ee0f2f9c826ca28510e13b868d72f35d073da264242c8790f85841ea290954850a8d0dba35a0e869145465680c765e7b21a6ba1c935ca762a10fa1a6d0714aaf1fb17087b75370b1fa10a308a543cbc43c5e2a0fd87a6e1621e5546c87c0498a556e13310f2badd178aa168503bcbe2a85a955e8920e45e2a80a1611d8bc1d5e931170f72f42c3cce4fd272955495ea77ab8410f4dc448abe40f9354ab3741abd3a0d557a0ca1a66d75887b09b8f89b43b5c7880794dd147f1f43daea721a29e3221a8d87ac4bf9186a9156bafc4d870c54de4383551a9b22a6f5f83555e6b9b4f94c55a9d1fa07cabd03154e80d29b8aa055a3d47eabcad37a9c3f63e11587a15ae0d6855787309d214d6af3790eb18b88abd411a9d215ae43c7c3841ad62fd44abc95a36354048ca52e83cb62e7ca35ea3f47cb54496327ea755e3f412996c5dea8d0858c87946b54234da454fd7ca75aebf498d50af3d82a8f1968f28d4dc7c3ba4c1126d6aac56ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block243 : Impossible (0x20000050c000200000000000000000000, 0x2a2282f2222000000000000000000000) :=
  checkBlock 10 9 17 0x7083861ab1478ae3a57e4b3be562bc20d5f330244aeaf78b5c8e88d20dae25caf99bbc4d82b52eef8e9291370509d4dba4f98480eec1acc140a2ad3ca12608c14265209560d644966f0982bc5af1f3dc8c1e6467c83e5eb0f5f823dae87bc5820c15fbb4e14c857a3cd7588f12fc608c1769c22bcc12b5e27d52893846a96261e2a55f9acde0de0def10e98cccd5e830854188d3582764709246ed04ba9612f18f878c8c74882cde6678a0d5e9b046506af708426467c87aa132d60c7c246834890aaf78b5cf71702b6129b8f837a44855787cc2420b2b84b04f54688ccec2267208d84c7d221955b2d25a4043eafd0f4acd6f552822562093b054a8f46c3c1828f95a3ef103cc75327a893bc426cfac152afdda1628f26dc201e4f705406468a94a91052a44c6af044982f1234f65881226f94bc48d52bd40f67957b85df0b20a47de21dc42de28925dea07ef152846c7677065829424b832a5e36ef4892305b919128f12926656ef3d5ae1ae790ef379ec1ae023bdae44a5c1ea70a5cf2a15887784b656ef919f2790fa07d349954a7cbc55e28447d2eed03995f0944cce296020f7471094a8f550c140b73b8c84aa0a5b91a3c82abdaef160889a2415f3784ba457bbca507d5293212e790fa9d77c746094a294c1769322744ea949977c0442d1221612e2d9da0a6d8495e2248d91b2570584c8dd2236a545446e0282c8c2955f0b77a44414529831d4dd0d14a1f48cbe4b68287cc650593bc676d75fa4c8d885bb40af50ca6163dbc4ee2762fb84f13d446e8e9984ce0a913dabc97825caf3b115225d2e18780db058aba55f2b07c9824b8795e8dc4d063c442a849711d3d52212b2b1093d52e91a45d242c84be4a508d849eac1044cf35b96a4476c05e31f0f14892a0d2951e291418832447cb8542af4d841bc491a84252977684b657210f70b8290b1227b5794b1d2221224b24e0a78a1f1311b448246532d08924e5a9730542042d13393390680ca52f78a1e25b2982bd420c6fa381b5071515e7b9987b11297122a149b85deb7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block244 : Impossible (0x200000508010200000000000000000000, 0x2a2282f6222000000000000000000000) :=
  checkBlock 9 8 15 0x2942864f1724c09dade8f374191b06b42d1f0f8083791337242225422dd3b1238095c6b87a0e5616f0f1058dc562635c1dcf216e85083a8bf542892026ba5ca57ab84418a99182465bd6cf2770a53790e8f0a97a95e8387bb43b91e2468f07d5ba2eaf1094781b56e70c555f05095c8dc21ae6d10e35e472d5495e4e80c27d57adca905bcee1a4eb862b0f4184381af2d70c8c874296e515085488370c3c1067b91b5cad4bba43d83862a875b8b72163d91d709af2307b9993391a0e1e35c54c2c3e906b705b9e4fa23d5224dae42c7b57c8c475c2036a0cfae144cd73381b5d2b757c560a0ad3dc8cb702b63e878e9ea1067b6b9e435e471b4b8415c26ba14fd13a10ae1858859bcaf4381f50642abce15bc541f62a3d4877ea241af158e9fa9750bbc378b714728eb78ac6d5e448591c2970ad929090fa9d80a9414aad9d81554aad21257c0617374788510ea912f3792d87b8415f1b41adc10249abe320b796c3c6f3b95a15eb721c6f419b48081adc32d87a2444887a25c24bc2b84eb84d70f46cee57a9626046e2ae93ec4c8708328905898515287d20e36af42c0fa6d8a88a93a6b42d058790613d91ce44bcd71580b85dee7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block245 : Impossible (0x200400508000200000000000000000000, 0x2a2282f6232000000000000000000000) :=
  checkBlock 10 8 18 0x56c96868f2fc48844afca92de1f2b02262e634e8975b90e4c844a64b76083751af139c05b439e5ba9d5688f1174eafcb7092a3cbf859dec108d4791f08742cbe77a3d825b82664b0b5f92c1baf92253a8d895c3c77b9c3bafc85bc583012b54a035a95ba8f26c8d23e0e9879564a78cb423e774b90d6e91b1b08d2a90b1d2e71cf1b358f9272dd39d3aad087c7ceeb7095a3f253bc77c8d2e0873ca3c773be1e18c49636ef7381ce8d359e485a241dc9b9ca65bac148c9c11e890778f84499d1e6d548831262565b4493a8f6095a13b1f13aef0f72924673835bbc8f6e86d23e77a54265de10e978fb765a0d6ef8daa43c9060faef4ba2ab704ea1d1e0dd8596e7925e3ec14884bc7cef0d20e72e99d12870da991ba23e6b3d90ead01ee3f0b0da1065d448fa8778851e5e871edbac1182106894e8455ce570779b5130b48532bf048a563e101449231f789ceb74d885a443c6526111b9186b0d6959688f04aa5e5b1f495e208785bbdce11e4aa4421c7390e51254ce896eaa40972265b1f789de73adc11ea92de3e1032d4d81392f96e3f5b0da40c9416e699489b4cc05e2405cec113212385a04932263e1126b778609a42761699216673bafd4b1d0a5739260c180b9c79859ba080a04d6f11019183c9ac573d8749453205692279358ae7ba1b9d361017c93211ec18ec2cb70876090f217238e842c9b9cc7456be44db04f2f13763e1330b1d2831ac48cf274a2a13b150e94e9ed5a52835c6c9b938122933ec8c13a7d4ca963ae704c9ee4604e9acf67921c49a65cedd77847a4c24d3a21443e7663529ac2763a93bbcfd09d13a2762ae740a6c13980a3f5b9383ca74434d2a5047c939c99515ad936998ec2d7eaf0939788ec7e2e26cef2a58225425e574d9269120d6e272f901de8d85a2517ad83bc8f46cb54aa9096ced0610b54a1ddeb70f68b8610efa0a02894391f3bd2e0875ba5f2b3bd06c18789b08f87847a1e5e1df1d85aa42a61e12b7790647936879791d23b0185b05ba1014e8305370143d4a630a587a3437487a02f94e92a1f30f4690110243d017ca747793940b054b0b05298e4e295de032abcc70b80a4d7ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block246 : Impossible (0x200000508000240000000000000000000, 0x2a6282f6232000000000000000000000) :=
  checkBlock 9 8 17 0x26e169105098e2ee9216ef077c4e2a42cef488ef4db9c1ce9b7784db74e7849ae7b09b9c83cc64137397ca85d242c9b13685b747b7382863a6bc5444626dd77a1c1edde22ee935df21ac35dc2266e98c8d7919ec3862e0f6e13be1e8741887bbc1be2e85be47790b7ca1d42126ef10b3ca6c266818c838602814d90b26c7b7791f2311b408f614736ba5c224d1e0a26b8980ad36ce50928906814d8e108f70c649911b3d90e8311940a85df150d612c6b478dea5738958ef0ef1f26cf7232768712f35870c052a4051e93113294d6419de06b89c641ee46ef26e2a12624e266b2469b80b9dbaaf08ba842564dc050e22447e5b0985b75ea0b72d23edd1bb0b48cd77788d085a448384885a1c85a963210985a1ca5809092764064f0b9ba3c4548cc061f1323644626ef73b044052609952c3e1640409323a052280c2dea0af40a02294de059529ba637ac2c48e4e1ea6b57a4dde6b9090815793937c5c1de9135e4609146b5df29374846c2408992c2dba46844ca5d29129e12344c9428a95362667d89835a04a5578af0ae9b418ef04da040f33335a3420d1b2992840a6e270908d26cdae948ce415f15305025281e61681294528a545e171984c74409320ef8a9ad5e0af35bbc8f5291512f8a913173740ce89214d62251ea54dc05cebf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block247 : Impossible (0x200000508000202000000000000000000, 0x2a6282f6232040000000000000000000) :=
  checkBlock 9 10 18 0x74c7c35a3c0dd4a9424b7090eef0de07944a1dde1c279294235d248de309478a5043a26125290570a3d1325e47c378a543c2dea22b230dd39c2dc2ef33cac0895292e6ebc63e46c216732948778c7cee11f6ebd448e3e2952a10f1f6ebc4e747887032c2dba8f0e118825b8416d12873c94a5906f39e2614b2b1ac7b3981b4b68f4399ddf1d04bb74e98f9150a19786d7483694b2d78c7cee0374ca52c762a7321c2860a7484b0ef0b1accf2d0f59384bb851211ae150c6dde911420b72b91877225d27a811aa5225e329478246f1969424b8f32b77b5c1e5de3d9ba0c60c2f1455de6b9954a0c2f139d1e23cd70e173a943c91d4c8709ae02dd4aabc048c9c8785bc63e2844b832c1542730a195a1c9507d2549643bd40e67b549428db848ac4caf77adc044c05fa4148ea3e16dd7a82be2607cc2ce70912e46a94af0256171d3995f058f9ac8f90b08d8499e561294acac152958290e6ec7e3a1fa319b47d256028f1424b9f2284975491a4742129582a344caa6460a92d89196d1b294789557b5de20f2af1258e885a24a580a3dcec10af4c857c2d8222649285de7484643052b0b93857c2e3ef110b4a94ae704c9b62a85bbc23ef13e83f4ef899f5321de6d52942598e8a521ae73d4849057a9f273b7410960ca5ce7a9d28d089ca636858f257bbd22216f5216f10af52bbc10b789df4d5298c29b098588ca16c17381ad5ea577ca4778ef3c9821df1b52830616f13bce757a660249c0faa13191ae93d5aebf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block248 : Impossible (0x200000508000200000000000000000000, 0x2a6282f6232042000000000000000000) :=
  checkBlock 9 8 17 0x42c9b7890b73ab41ba7d1369585b04047a6c9185b7444e2ae73e55a8100faaf2b4c6f13862e0f577afc5f8f54755e11f4d6086f13940afe12f13861623c11f1d57bbc84a6c136ad47a2642c9b103255fc5c47b85cea512b8784753648bc4f58f86e9ce9b1ce23b0f0d6dd85b84f577873873a3dc30b3d4d74683bdce7ec2c0f27b0e73be3a4acef7099c9185b7477847616ef6e823cceef73c542843bd06509ce8ecb473c262b1143870bd4043bbe56879230b7ab740f667245238b90e23a2531f0872fc24ef0caf59699e16f108f7788995e1a26e8f0878ebbe1648b9d4a264136a16bba4a5212204425369da95e223a19d329b067789dea531c2c46e3a2648ea95360ef2cc74374d69185833a64858854d9dea580b9d7e136dd1ba23edd80a1687021e130b6ea0426d3247423496bf6a22fb5e2e2566e9749b4387e88ebf49b439743f4f72380826cf6438bf11d84b75025913610e8f0f64d90f1f2fe1211e817a99e16f121e1e26e98c8fb5cf64ac25e3e21e5d49616f549cd743bbc147a0bbe268e823a872451f253be1617f0b3be02e7608245420cf0b78a6c0aee10c1439ed070f0f60914acb5368784250f0b042646235825288d50ce4ce0974acb52212f1d80a6de31f12b7e8e989a6612e74aa4245368da85c21e2a53060225a60bd478896a84f17a9832948c91843bc4f625ca14dc763e4a478a1c11a874a5e211d94bc542f585bbd6e89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block249 : Impossible (0x200010108008200000000000000000000, 0x2a2286f2222000000000000000000000) :=
  checkBlock 9 7 18 0x7e9d2b1878994a89162a9c1dc8f4380a71ea032f58bd44c96580898c2c41ecb0158bf441d322470712d1ea2562ed4286f112b74a8839f285224778e93e536b76283f56276c3c29ced7e84da9ced91a54848e9246b74888da4d62c5829e4538d63b422e6f174ed358770ee6f53a1445d0ac53d9230ef339ed0e077588bd33099c3dda9507c9de5d1be8e0b136cac4dcd244a6c19c5f9ba5e779ee66c55ba0c162830e958880944874788923c8da0ddf1526d3a0ef4062a5152b9c21e6d5b816e8996c3cd75881dd06b70dea70b79b94e3a4a3add06b17e90b4a9230ef47c2cf90de0baf93c83592c28a0cd742ac53a10a37c5c4b50a44c2c085a3c6e6e15dea067588d32b77add8aa123627426cae10186c8c5953a14f611b10a9b8a93a8973841cdf010f6ed52877cad0e052be6022027b53cdc8a853a45da1ec47c6e470708dc8e3a3d88da731573bbd26dd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block250 : Impossible (0x200010108080200000000000000000000, 0x2a2286f222a000000000000000000000) :=
  checkBlock 8 9 13 0x4643d93b8cb14ed8395c2544b4f6c53b5363d483ac4215f2c5509ce10b1b07b41a0e5737cbc16262a8405737caca679838571ec44e2a9512f28efd07b809e50ab11d220b2d8a83a4f6570774281ecae5b4a9e60eed025a6f3692e4b9d91505e6d0ae8995b150620c15d067399c5c92a52c042143d99e2a254f25292eed0ae3e542272f51da851122152e41a465a12eed1a4f93cb15370f23a25c48a8512738509f443bb4a55882956222b1362c1462a840f30f76a6e8e20a58bb4284e641b1420d0e7b03cc3c242953ca5dda9b998368f72b0e612e36970489f5ea23a7344d8aa139d26ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block251 : Impossible (0x200010108100200000000000000000000, 0x2a2286f22aa000000000000000000000) :=
  checkBlock 8 8 13 0xba8503dbf50a41deab1204254f60b142bf44abb64705082a54a77e84350a388fb0f4e81ea5d13b7ec8d0b0f5884c54711ef587a750543a0c46d4a09b9693c107979549f0f0a53594eef3d842ac48910a7943915236a549a5c2151253814f237e91425a153a25d4a21e43d4e44cb43da7412b97a6c7b87a96160f533c540834dbf68e041d1c8afd9183f6629b85a74418449b420e8ea933885bd4f244421e9ba3cbd0b4ebb50e47408ac8cb75195a3aef49b740879ed0b23043e5b2f80a961a2c60a43cef03bd3b2d87c2dbae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block252 : Impossible (0x200010108010200000000000000000000, 0x2a2286f23aa000000000000000000000) :=
  checkBlock 9 8 18 0x202e735c4c25d8a46a9c4acfa4284ce462570543a0ca74690729d2e42c3ba1d427393c2472b1431d8383d95c6b4188ea0273c4c89883a5e027714211aa982907769ea73a0c4052e1fb1d4690a20c74b14d2a7a788da5713247070f6274d610a62895c8cda4ba3a0c769052851a42850b149734a9e5e6f1ae0e28d5391d4061610737076d14970703f65f2b20c974724ea720e41c35b148553c5c14a5995a3a80c2cde28410b05454a12591252c8c2743f60a7195a3a80c2d0e07cc6cf27d2946288298b231daa541e5629e3a29c2160ae93d5ae8d13a46a852625b0111b41a029d080c55070d415ce8f0738ed0b47a2611d548a29eb31475fa8d142c5294b23a5ae14a41cd736c5442dea4751afd076ba60a73942414a114e262e9829ea8d7ea421d30539c43507769d23a5ea8d54d44ce41d23095cbdda73c8441dea2572f0f70776aa4225ea4c44c6570523af546891c3485cc483ce42266b20c975142bf4f22470106b8aa9442e02c52764054e0a57ac2e6e89cbc2258a01ed073b2854e6bc5c1ed061ed4e6bc8ce74294722ef508d8ba46ed54ba41edea137a39db05112f54686b2470114e20b2395bb4225eb0b42bf65a142fd10774880d15fa20e41c8dda850ee12c2661a1bcfa919ed0a0dae9226f9508a11421074736ba52f73c540d78bba5073d84de168f44c8bba5077cbd47c93973a0ea54ec3c18a82cadd2256474f7059784bbb48e86b9edd3052843b60a0d795835d4e553dc858a791d210f2b1ee2a52a742762a49d0149c6e4622a05099d1f2b4065e878591b0284fb298990b43a7487c15ceef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block253 : Impossible (0x200010108000200000000000000000000, 0x2a2286f23ba000000000000000000000) :=
  checkBlock 9 9 16 0x274910f997a1e7921e0f29b9190f7cc2c17e1e0592fc3c678b825b3ba7ba448a1e9741cf93583d61e5f859bc45e3a445de37a5e7b09d1e84e8f26f1f29b8b897be61608297e2eed1054d86937cbc8288d1066b9e49d91a16ef3da6441cf20968f51a97488f6073339ae7947882c2c1ae8d4287b2570742ce93cc8dde9311708dce489cb65edd7a807da3bbe2a7a8f57eb747aa347a812b43bbe5e80c2dba2230f25f0173a951202dc8e1e7b12b37a3c1adba111748b65791c1c10add8590b21689122a79acf6ef012a8590c3cf605b37c8c41c3e0e216dd4da64358859adde10b95c8c0c26f47a0f0f2451a1ec46e4707246ef4b85710f8684d95c259366b979ec12d87a6e8626dde406370b6ea94748435ba6d2153637495ba41ed0611ea54684191e4dcbdba671ba1bb0b8286ea3d1a7930823c92dd43c3751e1bb0b1edde1068d374be2228d1f4f52961f2d44a1dda1ec41bb476c1442e0242dda778769ec9b20cf2dd08287b76c3cf2080bf4de769e5ba9510f93820a594b9bc7a88491e6f4ba0e6b8b86e9bc4ae772f01e4df2b2f923375da1fadd225eb0f3be1620f174bd0f0429ea83378e9083769d26f87cec476462143d51248ddb2d10a5919e1e5f3da354e0dd8a9da4ac1c5086b1da80c1cee11a4a9a54f4f014e5b9ba3473b74a52c8375ea8d2941e4b62586b39a54ce10b9b9cedd8085388abf52aa16ba3c08d88cae0a6e8539cc20edda8852a34dd2865b2b048ba5da52c6e461cc23b138ac6dce3d476c451b85bbd26a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block254 : Impossible (0x200080108800200000000000000000000, 0x2a2386f2222000000000000000000000) :=
  checkBlock 9 9 14 0xc182a1ad909d2ba6c2326ec150d6ca443e5ba76ce40dd4da26161ba65113609f3056c84ee4644c9490a55db1d12a779ba3be261f27921695578e6236ef117a5c2d721df1510b5cb748d2c80af44d031594a747c86c9ad0b6086cc6d0b6ec1522060c9c3be2aaf4e9ba6b0b945dda6ec2e02930ed2d88ab7482841a34ce8db64a8886a0e2a74bb5361231b49a6613a6e8256869b33c745790d3764f011154e84ea032726c936ea461699089a262a768712042e683252884095d0b4c80fe77090938d81c60b1935c5486844cedba828425bb3b26493c16361330d9cc2d2225aef24a27677549e248c2c8d884c9c77abe16930892888d0b98bc2e321362663f2cd35de2661a7ca7408d4ebe6768b90b07d96a64f933bb63a112ef0d642a6c77a1626f1913685c264a512164d87cbb51d2328585ca75094dd54d624c4da16b946449be51f17086c9e164da6602a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block255 : Impossible (0x200080108000200000000000000000000, 0x2a2386f2a22000000000000000000000) :=
  checkBlock 10 10 19 0x162af058d3cde2dd5f474cc1621b2a92c443dda6f52ceeb615eb112593a4e361b20c19dbb4dea50973188d5289715aa58684eae415b25468e2a576ac4809015c88d39851d17adc051d57a4cd62c48791d1bb0f37a9436480ae5265882a612365823b61e808ce511261272576c5d4a732120dec1488424a6b1568495018ea948eb741baa54963a8499c1733958ab4b68704ea454a0a5869da930fcd6af8582c68e2945c94aa3ac55b3b15a49c41abd631b02e50e5b33a4d3302bce30952821d5e9d225220a54461b27809270364fa4b21c3664a552354ab12755b0b9ba3c1edda0f71d528ed07b8ea95721b2a55684cc068e0eea52666e27425c14ba0c961ab952c04529274761a1ae221ac13a6b1ed4ab9929d2ed09d6e8ad2dc2961ab98088eadcb90e95b972f912a2455a5cb74a0a161dcb9809ba868ad3da95db43878f11da3750ad90677682da1e161cc2da1d1209633a1c80cdc6ca021014290341259ac9bc2d72212d942c8486cae501259ad5aa5478748ce51080a15da202856ea2415c2169533906891eddab757a6c36427506b19d845e02a513a2b54ab13585888286f56b64b1469aca90d73315a1bd0610558c9cd60d9468de6b49c6c1dcd61476ca95729b9782956e608dd09b4ca960289035ccd4a133153758256a74286ad0f94e95a839d93113974c550515ab9046c36768aa94d6b187822a9d374e206ebe53b5b8c8891bc202892b88bc04de715284290649c5486a9505589ac22add4ca6d5f13105588b75c857adc2271556ac6361d2474a16ca348e8226631b76a0ab74d82b54a5c99c529cc13b1544abc879dc830d9469722354a294ee5786c91aa50e987a62ed5b83651a672bc11d4499d4a1d30f4c5dab717a6e8e0e6972348715e8313223492982a5438e6d91321725bc74af7687752a2460852ae4ad438e957a766624aed41411b3dc755e236af12c929830f08dc755f4d288486230f82a941be261066d57884c054a2960a4044eae42034d1fa0a0fb1531abddab1358375722271523add57ce4549294157213a5c93d5e399ec4549bb755e172ed1272bddb29265223744ca943b64e89ae4b722a047a1a4414a9135d7c296872776abe3b1b498990a56e9251269921dda78a0a911630f087769ba4d850d272d1371b52852a6c1258d9454ad92755a2462652aed3750509189d2a6872d888998da957209b4488952a65294156e2941ad4aed44476ccc5b94a4ca0b4713a1369921cb776c3d5f1d16226692825b11afd0d0f1d52814a9192a4e0a47414b118eae4c16e86e9428d08752ac49d56c2616ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block256 : Impossible (0x200000108080200000000000000000000, 0x2a2b86f2222000000000000000000000) :=
  checkBlock 10 9 17 0xc508d62820f1b3e98c8748906f945c0fa4698a9b8f8338294bf5f42e3e9b9591308d338c560c7e3a41c1425f054d90642c4e51a9b52885a6c11b1f85bd51362880a147cb14f2f1096c3c4aabd8a2c424cb13ebd42bd060794491a9b87b15f203d5530f4251a8323e4ac12e60cad234dc7d1ad924c958246d9468426468d1ee569b1de3e244b15781832b7a8454c125cee2657a0c7c82d9e43cbc41e4b6c146a6e1ec582ba44d8d90b14696458a85fa15f2b6288da5ca1050c24e6c54989186f78a1f1d0a57888db663a2573711af184b144ac8d244475132d11260a1d4209b46843d1a8952a1c11295408c523f1d245094682458a6f52ca5e2f5858af0a70b084bd4fa0daa1468af4acac5484ad1f7ec3d0a1ec20cf64ba46874684251a7d1dd4ab121e122529bc5286092ca69d212309498ec83469cc0de41d1d0f259271309358abe5611d4681268d849c52273122af3d8489b4c12949b9ec84846c95227a97c84860c251a529324ac8ea1325489cc24e56af85b160aef03ec7c24f1b8fa46be9783c84aa1495a243cb16022148d09534a243d48a1cd1a3db15231f4d90646c20251a98c69b047e724ca463a08d39c7deac505c9ecfa1232b3989143a4dde1732b0315f30b8f9dc3d93383982ef0c63d90e315f2092a463a93b15829b02a50e7b8e87ea64314998e99c3a532f912d42a949292507b26c7e3a9db05368d0a0c9e560438be775b06321c7e21c244e618d124a51d628fe5a0809f4b63f60c7d364749489b8ecccf523a4ae5a4d9831f77a5c264ae0af2882f44d6c2d8264eec52bb067615caf3d8434e99da522f0b13e80e94a95cab3b7ac5499b065606f2a92f3b12a4c8e97a9725710d5c95f33838c51371d3d5de838792f02c52e2fada2b0f07a99d1a0f2733050d11e1e9b12218b4b0c53c87ab141e4be8d1ed2e910c148860bd4af74893ba68e1e6170f4dc7c3c8795c87eae4c126c30536830e9a884cc2d2b6292691988a6aa4c112b949729120d0f7abbe0a12a8d21641abc11a1dd4a3fad9f260c3c19c339ec91a5857a4416d4b1d07c9e64f0f858529f31d11d4b91d7c9727911d4068248842e626740512262914058b2d04cd2e627cabc9881c6528d097ab8f66152a0a49d8ac14dc7c528af15e8316c4bc3e7610f41ae491126af3dc1de2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block257 : Impossible (0x200000108010200000000000000000000, 0x2a2b86f22a2000000000000000000000) :=
  checkBlock 9 9 16 0x4bcf623d4a1f23e51a46d4b4d4963b0509312643ced42878a5023cf29396a3452c6e0ad70c5286561ec4397257cadfa03e98a41d3c52a1e3a14b25569ec8a97247c934388707ecf5269724a7b3c925037a94b933a4c25d4a8784cae5e0439dd4a6b9ec3d88eab5726b9e4126719587b6294aaf9190f08d529ea6f03d94aad9289d8a847d4b0924b2382846c3d057aa1c213056293a10ac53d542af85bbc3b9ae2b62a11187a0cf608d33d1c143093651ad7498c51cc7a82a52ef53f54f0f1fa25c7b0da7d21e12ad24e093469ee126ca2ad78b846cac4194e47ab44263236495c24424a28f43d1a77b5e460ee8745c9693a14f2d2762ef50a722ea187835882b14fd41cf643c5d06af023526f52b65a43c91ab62a10f1910ea121e8d4eb5df2e923a80897c048f5290e5c88327220d3aef13a077a4d531d2b48547a942b5de12d8ec048dab54a23eef23d72979183e51ea5099c1ca79d95e0997eae441abe467b0a53784b8f6853141ed0aaf2e54f17047e4e850f942912c5578f97a8f503d53a7152a3cef29d1b0b07cab4f58581f4e2b94182945e8fcac3d5f24487a9c51b0b47813b1f1d9067b23f2b0224f28f8ec2dde8787877abc0ef52a4b2f7a97225e7b1fab941cac25ae94bdea8a820ddf2347d5e1df11096a3c6792a22a92e54b0f11b262fd5cab60aed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block258 : Impossible (0x200400108800600000000000000000000, 0x2a2b86f22b2000000000000000000000) :=
  checkBlock 8 7 14 0xaf1d4042750209d4dbe4c58f89c9acde09d9395e6b092d3c7af58783155e4e9ac0f53a60a6e031703765731339054ac224954091d404d63babe3e1eb018b8449ac42bd4404f535c5c3151f8ea65058781c5eb1f08fce65a49488bbccf1d0c508f8bc9d05929de2873945deb0f22e45e4e1528523deb0131895886c4525222ef45e3a4b0c54ca2f0137c2c57845cd28f608779b43149ac1274fa257270f947b141131735c2e0293 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block259 : Impossible (0x200400108000600000000000000000000, 0x2a2b86f2ab2000000000000000000000) :=
  checkBlock 10 9 17 0x930d649cbc494e6869b30b2564bdea1dc8f1ad8256bbc9287ac961e05b9197e0e10f0f10535a547d7780ce8d98433a4e3b230ce1bc43a265b0f4781cd271d08fb6692928d9494f933a6cef2441ad230513621d0b10e9b95a0e1073e8d65f12b42c9635a3c8f88fc2cd27ca6e4e10b34a6d0723e8397e3b0f60846e42690ef8db64c50c51d819e3e7b21d3677b041ad2223e7b21625281379a44763ef960c3c3046994c155a8d047c8e5648dde20b171721233354c8e4a15323838ef03e9263f392651107d6288b9ac95b14ab0f026dea7b5065e07d4cc76470107b628ee478d6911394d81acf6438fa4b10e49c0552b99692b1df23026dea7b979073be470104cbbe5e8ba721271f8283dc1e46912461ed521272d80ae43160aad8d91f1078b97c4bd364788d83d2424c7b348fab904da1c47d363d5de7b97c041c526049c9e52716291e9103ea1d364789b3bc3e537270629dd3243c76023bc3bcf6772528f4891f08f37877cccf68f98424f532365247df2c556c8c132c549e3e246c5778779ec8745d5b0508f258818b84acc28fa6c6b3bcf603e4fa3d9849656a6d0f0f60a5c918919281bc926111f9c86b469371d56849477549365b5c847e3b01203254ac93c1c26e7204dc8e3e8396cce06d2da64872a602b99688f0de6b10f03d97d01132639ca5f1f32c2c1ee3e123392260e126489acdec557825cf60b70b49825d52629ec933bc7c0d6ad9d90185846826339259850f0b8f8524d254c2c234b6870878ea761be4e9395a3c2026385817c7d3092cad4384164a8711d43e166915a24b1d8fbe51a0f61023e9850e4b0359c4f643ab52e9b11a2b93b8b8c5257014ed270760bc423c8ec94968390d092984de8f48826c8f439332f42c4688f438fa4cd442167d1ebd4ce1c424b0b3bc7c47e72399ac42cce1dc35c2c872da2441d1f35843bd5de939692b132ef10b24ebe42d321de479372f7a99c478d60ee7b4b91a9112f41d1f3191d4cc063621c1ee46ef57897bc44b8479f5b31b03dce65a0874d92d3a78c3c0ee47d3c9b11216d3647a1e5e1ec6cbbc4e4e210e891c4b6a99199d722166b2e4859232470b8d8859ac48e171b4890e5cb655add (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block260 : Impossible (0x200400108000200000000000000000000, 0x2a2b86f22b2400000000000000000000) :=
  checkBlock 9 9 16 0x15f4b0a95ca5c5c95f0712a2a5ba46a3c08791ae52e21c0f26ca04cab92bdbaef06e9e52a4e98242c4a8174cb25254f29d314c157860c7c18cf241d2b3ebf4254f20c6793ebbd72bf018b3144bc49d57822b2377952dd5c84aaa4c10779ce16dd1e22a4ef6e847dbaef2a646b9958fd23eaf043ae5de25552dd2363a6718215269152dd0c134afdea0c58ba54c107ea762e22f5b0c18bc74f585afcdd57877a5c951073c9174aafd730103dae4c111a9713a3884bb1582549dcaf8f835b0493891ca58254c7c25d8a046b76766b609bc1ad8aaf8391b182152dd0f231582f59d97204693d2e6b42e4f2f039b150b49c9f1f01a58279629baaf5387b12f23b7446d52205729724e475523755e22add415732377a441f4aa20d8246d0b25685849cac6ec2e5a1c41c52f0542c29e16dd8daa48088d08343b764a21c85a9c778292b46c3cc2d8ac1077a5d0f9083bd2ec507b418fa8d3c4dd5488d087a9e42c5455831d4882725f4698c20e0a7b043d3cbe21f0b6e9de0a73da5442d2add3163aa9087263051127d6e86d11d8f83d9231d879544748ec3caa8909143c93c7caf05468495224193c11f17cf29125e8398c141e6170f62b044761e316020cf1d23e11aa712e4e11aa707d77c543eb163a6385afd360ee9d0854961610b4ac74ce48a9c3c842d4e7987c144984161f0b12c29cde914284b26d2af123611d919edde4db7429d3623e9512a0952bc7ccf1d2863063e77c3c4763e86c0616bf5785f99c4898241de21957e93085bc4f649a54304961dec10af25922339b62a82820cbfa19c429c938abbc3c65a48848a9cef60c2ccadd014e477e954f61130b1153ea4c835f87b26249c87c2e4a651260913dd3dde24617156ea757299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block261 : Impossible (0x200000108000200000000000000000000, 0x2a6b86f22b2000000000000000000000) :=
  checkBlock 7 9 13 0x3147e9d11d62b057e930c10839acba935fc5c898415828f11d9dafc8e91b1f498117469c52602eca4e293828f6c12bd8af103152f1d60b6423f0b6c9071ad5e19c8383d90f2d44a74935c811b2f8fa4c265260892229996a74f18788980c2d7edd (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block262 : Impossible (0x200000118800020000000000000000000, 0x2a228262222200000000000000000000) :=
  checkBlock 9 8 16 0x54d4b0b11549a16dd093272f585a02ef27611349a62af8ab9c2632d6e84b6168ab75cf110a97a9ae02ba354e3bd42549d5fe09d5cbb480b7413ab9769df230ef4e86b092ae53a7cc7cef76bfd0e0ed3aaa41daa4c94f28d3884b85cc550b6ebd424e46ef043a75fe23e24b458a9127557bb50afd08ea4d4a1f42f89312f85a14a952c1424b1944616dd404fd7783c6161fc8580a9449898922474291b54888a9498aa616434a980b75ce0953ca9c738f1214ce49abc8782bceb458a88ea543f9f5baa9011a5f989ba795387fbc40ea5742e2a06e8d4ae637fa155e0f29521457c54dd54c94468428fb235491242cff04be8b1f92a143bd127d57972fd76a6424b1f7e8937a891c9448e4afd12543c553a04c64a797683cbf5fe49848be4977aa340a675235da8a8299d48111a235fa1034319c8d7698dfe9d538ed02f95dda49839cce9944a1406b97b9e2a4284e62ef949a755ee91f21272910591c2dde4540fa5349a4499897a5cf94392622e876b89083aa5e3f253bdfe9d748225d29d08ec46470b10d7fa3b15738434fee706ba4e5a2242373b96c2d0177888c2c6ec05ce8510a1cf1d07d2bc2cfe10e7f23e80a15121f4779fc93a1526f12020dd22622809ac7d778449ac1fe6b8d8cf0b08935c05ce9d528859d49310d85841c4480a053a49b9c1fe7533bb414392a048324d3a4284ec5dd22840ea4b3f926910ce18d0a419221ac1fcd71b2150249a75cf150859f52220497c7d0125e18d26e94ebe449876a2aff1152a8fa48b9c1ae027691548a4d3a24448a147d4cb755ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block263 : Impossible (0x200000118100020000000000000000000, 0x2a228262a22200000000000000000000) :=
  checkBlock 10 8 18 0x8742c040f191c7d5a23478ab49952c7442896bc54a42d6e2941e52ea75690988c142965a12d476b6895bbd410e9d2d46baa85aa1c4e4276735b7f96e9725a1394ea151d439322d487a9e0b238fbf482843a35050fe9578a2a099979ec43843d6c9cc8cf325024e46798b835c950e1f32f24697807fd24c34b35a262a873da75fa13121e97ce61a794141127998bc448c54438097c5cce3515513251e2753ca340ce899287b07524e4a7978a2a20b25047ccf15929d45d48a556e07b929177e95492846bc646750919ecea0868ecf6754ea1c03dc94f33125de2115859d40ea5124a799c8678a8339d44967679a59ed3a95102266464191f7c92e0ea793e50e12e615b8971393e6764cbf448cea06b3ccc4f99d932f1129308f21e50e1fe50692578fc773aa74f72f1298a898c2ca29fa7b78c155aed021d2ead4e848d5a9d8691d24652ab4b716f210ef8ebc49687f5696e05aa96227b2de430d858215f26b0f935ab4097be6869d3d83f877529f26b56c9407f2ead6225b84bcafa19ad5b1d0a5246b54bc998883ca5c91cbd1307578a955a5bc360207f4a90ef1025f25989d4f22453110f92bc52ab727421d2e9792a7c8496467925625cf93fcbc3f92325c7b3ca55e2ad76b9c8483aa755a2b5de7a8fd8a8779eb2d22efd03f9ec25a89929ae8622efd7a84b6226b77cbc0ea7b12d3dbbe22569fb21121779ea7ec161641407535cbc4546b3aa1d3a82ab5dadd04491f0ba3c91b0b3d91341526f539e5a4e83fd126b0f596a2b0b6e88d25451480a95ce0779d6430b6ea3a8aa7440498c75ce8aad42024a43cc05cf2d5a84bd2196c2c2750f156ea0a858890508921e2add2353225417512855b80d7213d90e06b229ed129d12d1559cbfd05ad82e8f29d02e9eeab2d416461558fc840f282d563f233d42872f9690590b761607b9192f2d80849964112ff97a2f1f0934e847579ac4ea1e2a85126126798093a1238fa74854b92106957a14718aad5fae1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block264 : Impossible (0x200000118080020000000000000000000, 0x2a228262b22200000000000000000000) :=
  checkBlock 10 8 17 0x4143d50598bbc0af5ac34d53ca2a3552ae708491d5a7e88aad5c22b41e55ed54542bc43d2f13568795ac35ce7a884ab45a95a9748ddf010a112b508a18fa02e13c411d3d9e41e4eae98fa35fa2542552eff12b0b4040419862a914289122a454612ea1626438854ab842546312d4aa44af8fba5ea48d1d10ef110ef50f30b23a23afd3ec041ed5e1253ac9d1d809014ab9c495fa3c89088d388fa97113999e65a1ed5e1177ea1aaf8aba56a404236964ba26476463fd137cc7c12b0b7fb9c25ab50472ea1a910fa52e267f9e63ee9025636f5948798e8474f2fd3a69a47646474f58587d80bbdaa890b52c91374818cf35b1fa46be47b1151ed6a2d45aa55057ab844a87cc4daa7e86ac8d2207d2d8893ccb56ae98f841ba439ce93d9f2d51f21e5c27a851e02797391523e39e26419f4fd74ad4995782172d4ac1485815e0a4d4065a929fab50579f5aa1e4e9468d50f533a152a7b11d8f8877a92a23a7923a916a83a65a57c8c9dc2c484873ec056a8977a4c74839c3c485252aa36ff0f192c74f20872ca143fc96a264a0f144c7cbe224496427521dde799887d1ec07b8fbc4aa96a1c7fba423f179290e22f1f4283fc7e7301c47f3b27a1d120b2553a9e52e1fe3fe3e791fae90ff47e4a9c9ea10f3d9e512877c8234f27504d3aa1408792cc51f42c543bdd21d55e1d5e207395c2c5724218cfa709750a894c87b1c41c25f4ba6209699ddf314982347e5f11d338be3dcb40ce8d1f8f63abc512790484d315288f60f62631b95bfc06925c8662ef41842c8e6720c3d8677f8bf313bc46cd242c85a645d338ae4a48ab84f53fcf71f4489bcc411526a24ce2b8b63dc7c1cf214487b8f8faef49a152a0693ca1442c543e87b82847e4a49642789541ee5e90a15053c882bf51574a5c10b8f95f213c91f788869a4236ff2bcf220a929e50b313d8e915e612162a2371f0739b93946e3e97c9cef074bbd1f3cbfd2e755684491c355127ca0c3e88aa15c21de578f4ea469ec49444a16620ef44cdc973e8850ef428ea8935421a8f91d5f152ec844687d1272ea25aa1e24c4132ff2be3e5f90c94267271e24d928631323fcaf929ab212fc34ea7911f8a8af0ba4743c793d92e12f3142820c41abe9a4b9ecfb0503b91e2a17c778ee833d8709a52e23e1dcf61ed2e15c2bc6e2a471f4ea0ce570758fc9d129504ac541e4ea4aa247b878f97f87d5784c5fe879543d8be3551246926799587a8ae970ba25cfa0f6974a84aa5d1249cb46aabe3e1c31f04acec4ca76e790cc425b1f2a894c85fe4b5c29777ba522ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block265 : Impossible (0x200000118040020000000000000000000, 0x2a228262ba2200000000000000000000) :=
  checkBlock 10 8 17 0x45450e4a868849ac35cad318a93710992c84287253fa56161fd0f2bc48e3b0d0a1d7e3a475c32f80b9c35e022bc296032d73835e024a435c0480c55cf2d415c22550508985849cb602ef1157f92d08acecba4a9fc414f652a4c8d7ab8411396c55c2e78da143d9154050e858af7884e512ff12349a149188ec8d0f017789709743c050b45423e7585a022f94105f3aabe2a46d2e850af97a462bdea2429d20b2315ef58591522a4ba9c5395eff42c2bc979cc8e3e11fa5c8c5052d24a1e1d62b2f809edc2fd0ff3d83aa1d1b13a0eb0143a5d0b7781f50e89c3407b84cdcfe12f96a127f4392a89c542bc3fa54f68ac2c12f0d21315979158983cc74948ea29e6b57cbcf61fc4bd3b1d05f3aa5e4bcff0d25e1f34389a126b43c05cead03e49f1f4488922e5f8092f23b1f23b0b12556a3b0184891c7c25f238fc2d015784bcff44a462bde282c7c52843a2527010d75291d809e282c2dde2bc25e89c96129d0849ae4a8988489743cbd2144e1b152223bc4253aa5456430b035a1cf650d1397825e97849123cc942130d52a2b373f87d25e43c75de1ec86c555f0173b54286ff24cc643c15a46c8eb63d5c2a1bfc7f3d8930879ed1a8996841a1e7b57844a1c931c22bc53b861e7b05744889cbc91bfdf24bc2630fa1bfcf72502234da19ec0f67da6a5dfe0f6a735e470d091928444c725449254b81e6232520c25e9321e8b137cb553a4c41cf1320cfaaf1fc57831a35fe2252608957bfc2364a86d0c2b5fed73da9c4b89d9ed129181128724cae5303fe8a553080eb45a1bfc7fc8d227b9281d65e531431f5fe29c3ebfdae7b8688907b6b9fcaf6aa76520d53ca34266793195eff07d3f4a61ab0d12386cccf20f97acbe5a8704ab5e46266792bdfe7b015a7e9d4c71b2bdfe0e196a363f2bc4b5c27ec8c25e3657bfcf6a711a0919190c48d224b98c3c848d23256aa35fe0be44896cbd2e87d4c0fa532b84a9de3f97c8d0e4c46b8fd708ef232bc2472548939091afc950d256863e82465fafc95aaff3da74a592f1fb174481eb439796df23bc414f6e191a4e3e3844295a8739c48d2aa722444a4c39d5a7e90d3f497a9c12a57979fcf63d41c25742bf52d49c6c1ce6b3086149848d2ae112229c8370984893d89339c3db5c8792e8f8bee14c4499ce898e72f9f235ce13da44ea9d09294f438794341870a744889d70cadce1fa890489c27b30a748549abe2ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block266 : Impossible (0x200000118008020002000000000000000, 0x2a228262be2200000000000000000000) :=
  checkBlock 10 8 16 0x7e9d44353a56b9cdd088a762a7ab841da6ea15524a55a3f4ad14f2b87810195c56229d076d0ecea7ab5ce6b0ed918216f1919d5156a8ef1da6ebf41f43ebb4ae4f4c824e46d53d4e13749b842976466ebb55229c1fb2353bbcdd23e4a552989fa204851f5e2ed56c1412976c953a568355de9d3c5fe04ec46871524a9489d98bfe1e5345689d98c245aa70cad3b1502253a48c968624b1b77a2aed73ba44291f4e87d56821ee1070cae2ae788a741e27da58276563f739baad35842bb4d51dead1237e856cc49bc7dda093429851177a743f92339d3a3b55a5d073b74374e73eb54fd4e95a6b90824c9e7d0ba42aa477835bc4a95388f87d30bc4a9215daad828f101564b43769fa85073c54c21e30f53ab5d251086ab5da22ae13b53a1c29d5383bd3a7090c70a4c0faad225da5381d5c273c353a5d9082b4c27d4342152293152a782830a4c709deed22aad29c19dfe978ef73829caa429aaff31839e2a4570a75d28307697cef3749091f7083d4b2ed42daaa922423eef7e8e12629289197eb71f05398e42385520e12699c970d768fd6ea64ea0d4d737470a4c708375ff4b76a16085b8646fd0ef34a461eb252cbb4ea078d34eafd37442d253d46aed49aa4894290b23afd0ed40ba414e8331873c2ce907cb9c833bdd2ed9d914216e7868ed10d91b85117e9d43a6624849bc7ce940448e364ddfaed097c04d699b75c2850dd889f224a41475da39ced0e735b752390848d35d2d54e9311aae93bc48ddf1f39c20af96e90574891bbc7fba63ea70ea23b053c4ff77886cc5cf0b22221ae78e90b908204d63fb9e5f01042cea929051d4e9452730d404264ab1d5483ac3453c7c21e6b73a3f2578834d34868a62465342906752665e131a8d141de69a2a144c86ad51065d9087ca1490b55d221a690f186c8cdd10b90885929d33182bb55a79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block267 : Impossible (0x200000118008020000000000000000000, 0x2a228262be2200002000000000000000) :=
  checkBlock 9 8 16 0xd53cbb64289b740ed91a14832f824a7976c8476c15bb1b0e21427390897b54738280ef919e68241476b55225f12235e0af931c2c15a429ab1512f76be63e6e820e46ed778509f4890e6122dd089b761e8935a1471121769ba1f26e97646d52b876be444cef998ad5389c9e5dadd31bfc70870a84d6113211234c642ef768509751312148bb5016e8808f93fdda8507933895c543cb74fe0968535cbc20e2a436031356886c84869e450a1a244d6123252850d9089d89c5444d3a424358f29d216020f29d0471ae5e0d624a639391e429176b75aae7038a25fe859ce2743d5dad50f92967f8f885b54e91c23e5d30f48caeff0ed7c8898fc4b8a8ed1f2ad354fe41b9e5e246ed1db050f953ba43e55a6aa461db233e60a97c2c7790513ae13d62a07491e3eed7c8e944bfc3848bba4749133a53aad0155d25f4eb562a85848c944c5dee94bddae78da04788e9246d5475da1ba75538e104be2a472ebb4d504be3eed356468ac1429dde7083a9e4485058dc8c50e43157698e1603bcfb052bbb414e47e425d415db15121709d20749ce4a851d5da8908ab854e0ef6a9e50576b75fe07f2f9d43a62ad522411d3fcbcba0fe7980b7449cfe48c86c564210d489256e9d4f212f8a95c98a2a8974bb5ce992461e43f4f2dd4c8dd07976844dcf151e5ba912a5aa106f508fc25f2d503b5aa796e912993e8e10496424f44bb444dce1f4779addadd1060d6ed6eb547c81a5068976ba49187d263157683993c338eaed448708fa4f6ea640ed239adbaa94286b123929e47f20c24aed3849e07e9f4f2ed7c8309f41c2e7239ac39cf9809da796ea1419d0622e8fbb420d23157cba4408ea2028f9e431ba5f203598cea911f23e60249448c85da796eb553a93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block268 : Impossible (0x200080118004020000000000000000000, 0x2a228262bea200000000000000000000) :=
  checkBlock 9 9 15 0x7586bfc2552597c244a8ef74c8c22725849d2213133a61a254e93d844e73093a4424833ac350e9701070d2ec25319781d553094a823b1b97aa6567488110d9b9fc959ac26f0997a3a8706b84a54e910a3fd0611b2f9ac6aa84e940854e9e8799c8e9072f43c4d3b1510d9891d6e87911b2f85f3da743a81e5323f6e94a2770910994933113d9fc23b2d4562278d2d2b0b0d61ec78cacfe50cef0f94e86b958444f72b3f9df1d04a9dcf651c57c7b868fa7f9ba9e77c265e43c4bd2e52a1f0d89c043f821e1ecff2578954d58e9de35495a470d3bd317f8ff50c3fd0a1dd3a6b0ff3bc967f4392545491a2a6e9df1d14378cc48e88a9e31d35891bc6634b4a87c8dd548f93753b430aa13279254ee4b879106750617fa7421a753c90cf74709795a866b2561e3437c88710eef4b8262752591c439adba078a666f313bc476560f3373a90e7792c3c4f235984f67f97895ca44b825d23a2985fe02fbfeb745869f29d455d2ed (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block269 : Impossible (0x200000118004020000000000000000000, 0x2a2a8262bea200000000000000000000) :=
  checkBlock 10 9 19 0xef1dedd2261f27507ccccead5435d29d4543be9625c23a4620b233e63e7799c3a847cef219d52e2a5ba47df32f3c8494958f99c28315928fd95a1a858958fcbc1aa7f1aa7720e5e814e84569f250433a9396ea632b22a10b397c84ac54f92388d4bc7e36ed1d24953122ae976a0225c3e63aed35c1e60a25e266bba63e20aed1aee9076c84e929cce4bd0e1e1251ab1d8fbb498b74ef08ec3dda0d58ec8cdd77c844c5da1da6ebf61e21242c95df05858dd3c4415e20753cc8c28a5dde4148dbf5d2a72261bb0b355de3e448666d5435d20f989b746aba5029d13a42c53c75318f89caa61a7790d01ab1f3a97cefab8ce790832f92e9d12e98c6e420f28dd4e0a1d41df233ab54097469e51b909f28508d4b9f2fd0976a8fd7c898be5029d74bb5fe630849e53a8284ecc42e85d9bcbc84c16168081fc96c263e7fc2c3c91f425fed77886bc8c6b9fcdd23b010fd30897c748ec263e12f096ba7424a418290b0f142667253c84b84ccbc1dd5230c16471d1fa24a4e9e64620a514bbfe3e0a297222067a5c95e24ec8daea77784a9fc24b4b9ca371f10a08d5387a1d533210219d49946bc4f21e4774e81dd3b6d278970ce9d12a993c4ff2f121779251e254a553243c1529553a661614f2b09993d2e41a1e513bc4553a309532903c4f29533a665f1d14387882aa61a20dde24a41662266166a91f77c848e85547d0d21642a926223b5520b31958475330b8fbc448c78c94efb6a3afd1254161e8690d90a3b753c847cf30b3bc41a143be764ca0afd06120add25e564764a8faa6363f50d474d52623e8dd1152a974ef1ae7614e6b456532f131476721549ca632547e2a950ef3e891cad0d3be7623eef94c853aff7683c60b1f09d8a81d6472147c3aa648376cbc8f91f77828f458f8fd4ed70798291b7e81a69a4cbbc8d83fbbe427ca0a8508590a0afd76807541d147d30c345350d0773a92342ca4c221502ed1113cb553aff749ec12e34a15d206ba7a5c4bc5c14f4b9fd2323b1f97bbcdd80823f010ea9797825e1247dfb53444f66ebbc3f4f612f89c55f21ae810faf91ec53e2e285fe6ba5daae94e84b0d20f72112a164ea468e32f78a5c6708fbc6c625f4f48c349fe4e7f8235e32f48c1ae1eff33a1449e5e11d3fcbdde1aa970ef1d2a9fe45c41bfccea910d97a3e47c3a5df2f50e4e11f92a0a6ada421ad5909e27ea346e8e9434aa4846ac34d3757f892bfc3e65e21aff25cf64b0dd3e4b60fa69096475df2f4bc9cfe791fe23f23092c76568fbfcf60818ab549d8791665ef91ecee24b2f24a0fa514b9bad593a75da87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block270 : Impossible (0x200000118000020000000000000000000, 0x2a228262bee200000000000000000000) :=
  checkBlock 10 10 16 0x1011317fa752d70c540809ec404f6a5454d6e135e5af5070a4d05a893a39c385ea739fc3fa4e2a06b70cbe02dd24a4162a38492b752349893059a59ac1fdfe3fe467395c1f52a833dbb42961a8a84063aa57784bdc20f72b8aa3a9d202097c050e598aa1aa573c4453870a3b2325b311f5de434435c24ddde43486c0446e1b15739fc739de8ea4d4a2371522aa708ec6d2585bbc1318aa5421470a3b0124cbcfee76e83ea1c950f2e10794aa0a11d8fa544a91f07d77a0dfe21475255c27b9783d97c3ebbcff8dc8c4bdc221c43b850a0ff70c7d254ac5405da1cbd051e50a20a470fe7d1018e87f9fcfb1b4ab75da990f246c11fa49ee0a8a9a5fe133230799ca2b1f405c23849086112d70c7cef82bb48e84b4f70576a5cfa1c3011498f9de3ebb480885a0275708709ec1ee5a87070c7cf28d9d49376c8c1ad41709db154288503dce5fe476032325c495fe1f50a14592bfe2a4b897c941f50a8a8a2c552392bfcf6ed07704ba1caf233d825cd67b21c1acae4343590e5720cf6758a87fc7d0102868e872bc8c1ec3d9ac289ae872bc550ae14e901126226e18a90b06b2f897cb61ee180a14454228871e50a7b24dc29d6ebf4436121fb230953d8958ea1a738a514ae73bc996ea2a7f858438254f72378c7cdd39c4a89552a2a216e76e9fc8e8692154a7e8a16ebbd2642c1e64635943110773d87991bf4848475de6ec8495858439d46ea862ae74e8ef097c350e73a5c4a83cc350edd122127234e8872764cc8c1de6b49e56dd4ac748f81e6ae871ed2e0938d9ac1271b358499e63a956ebd492a428692a244485226b8a80c67946c7f1f1ad2e2544ab75154c83ac351d24a1adde09777d363e4961b21077d352590a3a953d8164d3214344864a86c54a79de8fa5c8ea2a1e61add43bfddad5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block271 : Impossible (0x200000508080020000000000000000000, 0x2a228272222200000000000000000000) :=
  checkBlock 10 9 16 0x1231238ec144251d13d8ebbe46f13d411eaf3fd6a849094a8ef0ff9591d779e477a56460af95c162ae708ec7c7d91848de31f1f4e74b844cf2e715e48e3e0be409e51ef156870c6c97c2423e7a2130d385ce27ae1779e444e1315212975ac040f71f4a86d748af3fc25d2b1f7881d2974890a78a55ce03fe42798fa5c4a8954ba2ae73abb43c4ce39c78bb4e97fa027783cba44744251a504eb233cbc448c3c5da91404be978f885528122ed96a5c25a8d3391d0d297808ef41bc58207589a14789de6093789a4422691475e21f32d3f5c27912e870f5788919747d48ba448dfa1064ddde9111f9bc4c8770819d22e1738534cee174c543d4ce45c3bde2869fa753c87943c2d421014ba1c23afd247013c84b63a9743bbc3d90d4251e7788f48e02e71de21a79247093a893c352224423f233a923098aba56a89038a34798f83c91b1f3a9060789d476846d363e673c906ff0e94182363e673cbbcf6074ca4ce3bd066d0da03abfe468d39ce1339e512123749ce910789cf1d246e1077c75e2709d47d3c8ef0ef8f9e43bcce750ba434f28a9f522890f544c3ec7cff48906f9508789df05252e9075749a42168f3a9067920a2127fb9cf247dd247c47dfae10299e55e7fb9c4963ee9919ec3f5013c90e2128f73889cb4ef425d278a24829138d86d578849f41f5fe911dea170834a131312250975ce0ba910834485d48c241ce7b48abdd315074c4d5e05d8fb848d041abcfa46ba52280be56a0af9b85091a4ad763e08594cdd061034303ca54971f8e91316a4ad7602f160a4c4488fc74f24bc102f50db4d455231f1097f84ac263e0b71f23eff49d2f2307fa0c978487fa0c212ff95a343fd06ad3cc641498fc8e128a823f0946c8d150ff95a0c7f91f7aa5d230574909095bfe46913e44adfe4243a55e0db2b7fa460a831ea4de5e749fe1d2952244a86d4b5d2918fa5c4352d428f548a85c207990c5c8babc4192f2f117465064652556bfc18c9392901245ea24679079369da9124e1f279848849e632ad07990a13014783e61293c2c4058293048a54861ec9149a0c12243929eaa157cdc2466e1e5fe0aea107920e72c157c4c529097c846c24a53d58242c0f292a3613233a820b2796a5c2361211b099cc8d220829b64e9744c9b857cbce9849ff2320a49612899fef95684aa5c76b052380c7de2085484aa4660a968917490d2b69748c908809da913aa0b1d1194366e80b84f28f12578a361e48aab62647412a793d92e52c8656ff12221a6d09185ab4853c9210da18cbe3d9e42fa5410695429222430d4053d3ccae460e928a041a6569110aa18aabdcec5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block272 : Impossible (0x200000508040022000000000000000000, 0x2a2282722a2200000000000000000000) :=
  checkBlock 9 8 16 0x7524425e2fdff2548c2c4be27010bf488534a597d7c2464a809babf3583fd1f919ec97be60a09191cdd1f0fa3487d48be4dd5784166f0b11247e266ec7482a0c4be521b51223a8992c0582f10af9c9013d82bcf2756e9232467b8f8406374f09d80a3c46d053cabc455fa10585a463b48a031f7c8272fd8f9d452ceb132443c94245522dd1099581de271b2be2a837fb84979fe456265fa463e4426471f11f3fe3649cff95c9414b7cce4b644c4cea03db86471f0ff3d9127c8ff47e460731d5f25d1e4895fc948fc4d22286f9224425131528e7cbfd06e911d9693a274ae3b85f95ce98d8404f23a53a592a51e2fd5e25e91083898e17497f1b08f3aabc1f4ee1232cce4e93aa7420dc28e88523a691c274aa6361c2595793a6d8a8e923a832441fb4d2784063a59479e43593b5fc6d120f15fc75012754a0893aa4a2a51e0915497543150799e88908f2fe22793a846e93153c5230b6ebbc46d7e24a5903849b2b35a46af1fcf61d4284b23aafd122bc46dde57b841dcd227542253050a9285c2ef2cc7411d4496d7e06d42964a12a4fe4dc74ce513476120ee6d11d21a853a24a59579d42fcdd848f61f55e274949741de72759285744a462a0af8ab84ff079479fe0f3253757e37447a371577909414485c282bbcb31d0bf8d82fd5e59478bf12b8297f153684795e592a44ae3a709fe0d68692d5e793d888a3c4363647afd094481e6431d0f2e1425ba750bf8d8ef448f611b77c75093fcbf6ea461610f2f1098a912bf17eaf0da42512226521e50f250bf1e4b20f28f3d844e12579662a17e4788f2fe16796e88ea1279449d602e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block273 : Impossible (0x200000508040020000000000000000000, 0x2a2282722a2202000000000000000000) :=
  checkBlock 9 8 16 0x9babc15e8491f3f9ff0b2e91235bc48f880c5e222bc2f91e7911f3ca764604792e6e47e46829e5f2123909748f9fc35e322129135c833ca75fee1048a3caf454203436e9fc42e469d9088097482885abd0986815f3d95c750980d1c3a8e1424e244c44d6223431ff0d092c74ffa1b741d656929378483acadc28f13a21b37a39fe4de46af084c35173864608f7092cad23a4767a756ec04f2e7038c462e09ec8e2b0d44825dc26bc7c8d847c8dae23f234447e35d5f170917092511170cae2ae7070cae4288a4a11c9748e3eff4eba43fdce46d090e73d9e447afe4620af17c87b0f61093cba4bf7f9d4749ded70f60ff86a2284b9cef3a8796bc2d120c6fd08fc861235c489af233c8917cb8423e3f9183bc7c8fc5cf604b9d672631ecd703dc869a1af4192c7dfee912392848d232174a220bf84c94ef85b9d3a8d1093a8f64243e4ea793060211ef9202e71f23e51ea13053a11f01085b751511350be65ee112f4bba4efa39010bf3a83a9e602dd3041e5429d0f21f2e13bd3b472e877b5d1d23a891ce2b5d239ce944c24c1056be5ba4ac4255a958755fb75ce0ea8f77c2c07586b9cef4484351d73b74f21aeef609c301074a0d122b5f20509d4ad859e444e02896e841bbd829d888f9142dd06e8fcb7090dd3a9f2474d71c29739e127f05385873cbce9848e93bdae41a24419ce20cad7c8ad6e877b5d121f32f3744e64a8c9470ea97709ce455bb43508d760a75fe8705fb9d124542264a779098ab9cdd3c63a27413ae19090eef3c5ae0712262ef10939c612047c9cd71721d12e71120876bc2dde21c25e59afc251773c9422f396ebe602a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block274 : Impossible (0x200000508008022000000000000000000, 0x2a2282722e2200000000000000000000) :=
  checkBlock 9 8 17 0x1f2911fe20aa9265cf151221fc85549f24cbb4708f91d47c8ea6b9784c9d5cf011c2152f523eef9b88fcdc950549d4ce10b2d1c447aa4f6ef91823f3770a65f21230b315820c58ccdc1350a23b1f548a962c8c09133ce4d74cbe4406568f819d2a49859ae07ac7c972f25610b4ad463aff35e961ea67404d79b92b10b8fc750107b629258fb5e46c178823e4a531522651e670693a8ce1de75549221d2674e814cda750eaa9214e12758a0e14c8e1628dc549328f919edce0e17cce43e47291084a3c446966bac9d44f64609597bd497bc4e73a82768f3748df3010997c9fe07f94cf69d264ea1fea91d4998e84ccbc4cb9e0211d1e91d0d1f522ed6e9e419cf607b3cb9cda053629ae790da0a67d3cb752a1f2ff1293d9298abbc35e4622a6d1de7b9d8a29e5f2e106291974c962a1e4f6e700fb1b319e48edd4e8e91da254ce414869c2e919e2a6d0793a4da0f259339ec3b6363b61add548f1043636ed6e8314ba952148178cbc78b5d82831fa08f4ed04ff76892bb5012131b1328f7387508f739da77a7442831a0c754e87d23aed05318cea92b9ce94c9b62a1013c86d748489d4d778a6423e590ea7910b7ac05da09196a833935dd29d7c83bcd2ed02ba44857388a9d5da48d2f43602991018c9f21fef53b44bcd647c04833c87ccec7548a75ba0916bbd41cd2a0c59d9648335d0af107f9b4854cbb582bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block275 : Impossible (0x200000508008020000000000000000000, 0x2a2282722e2202000000000000000000) :=
  checkBlock 9 9 18 0x769236293b3708f91a841d29d3065e2851ebf20c35df24be461e276a02779ad7e1c2c503d58b3797bc4275de788ef8a847dc27535df2a112f4e91e60afcc70b03b582bf2b92b0e962c148f9137c8c560bc4258c1319d241afe5e0c58ca0d23082c54a291a843bcd6bf8dbfc20dc23843bcf2ed232c58d85f98d1e2573949441a2692ba436875508319066d5688cc4c44ca26b11984afc22f252fba53b1b0c5569428f8ab9c1fc1d51f2390823c8ec54dd549745682766d56c558b0525611e2fb155ae9738f10ad78bbc389de23aed6ea0aff081829da13a56a3dba2031904d62a04ed21a709f2608f13858b0585cdc78885bc4dd3b55a48820b371c8ea3fe16f16293b2308f4e9051014eb858a0ad1d4fea927406b4ecae3b01056cf51e53c8ec3496c5a38435223fb14ef7f8435527540492ab48b8599ba45da2449d15a3853a4dd8b0b9193d24688a740631fa429d3594323aa92441ae96ad3fbb5bae73c821aa93cbb40eed77786bc5dd205497e8ee9739ba9d1095693a20ae73a4f213a5d0eee94148620b373fe66c5419ec428435cf473fc3fcf61ce6d3bc4890d3d97cc72307f98e3ef93c92a0ff8ab9cf15f83d9176e823e470b739e41e3173180c68f93c8dcebf8091500d73869b059bc2cf27b086c7616142418a850904bf40b9c1ce7b3c87ca862a6ebfcfe1ec4f4f64e5f31f08bcdcf67f10b0d2489fcf208f859e6468ab9c3c66e26e7b0ce22f373db9cfe3fd2add07d7f8495ff451f4ea3bc4787d60a2b0b8e84f80afdda99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block276 : Impossible (0x200000508004020000000000000000000, 0x2a2282722ea200000000000000000000) :=
  checkBlock 10 9 18 0x3141f2c542de21fe121f2dd4ecbc6289d509151f2ed6ea0b1b078c24ce091c84f2f1245da09174c850910b7c92ef162a34858a13f98a374475e26e9d47c87f6ebb47cb14f2216792a437616769fc3e5d2c58da64296020dd409d4a50d79188152b15e20faa108fc8e12c574825cd623c1e6432780bc5373a413a8f998d6dd47dda4249d08489cc763f23374ea52852c258af108ec7ca578835a3dbaed03c96c8ab5ceaef85884b744763e6ebc41f31f7880ef8d97e467c9ba792a4eaed07cba5421f291425ba9d2360839ec65d28287c919469e4a52170978b15fe630f1054a5c79a8a36ef8e9ae3bc35dd20db1d77a5cdd4e807e439ba3c9e884cde0b1f23eed09d3cba58a40490820a813cb5ca562bc4242dd8ebb408d8fc8d156293a275aee98b92304f63f1d91bc4f93b4849ae8d26e3b484cdd1e475dedd858dd0ef6e92b0a1a3e998e8ef47cfe79425e30b03e4f2977489ebe5ba9d12b90895a0e328292b21625e4242d21269e50978b14257213c862c853904ac7e9674a751b4b9210a6cae4223f3d929e5e224a12f2535cf4956ebb5fe7b02da05e2034b752e2daa5da1baef1fef107978c0447823dba7c9e4a6aa5e2ed3a87f89bc2df2f11dadd0f985a8423eed78a1211f24bc54a8a9371da4266f2f3bdba5b07fc55de445d27881e4eaf176a5cfe4442054222aa125cff8cba4ed111508479e5da7ca12dd4ea1c898799784bd443c4f6794251e046a5cf2f107f9ecf24b8dd46a45da1bb05212790a978a2a84bfc48de210e5954895bc5157fbbc7880d66347cbd133688ec8c21e5f093cc045144cc74f213986c7443cbc21cb2ef091cae3a1e61aff54bb4ea0a51bb052e90f090a9509071325e46dfe74896c14e989bbc9e8a152884c95ba1116ec9c3748e1476e9760b099b8dd1ba79285df0b078d0e5e20440bc5158e90d898dd22ea521c86c4e1301093a45ba528a59b84b9ba910e94b9ba4de2aa977bb4fe12a7497c2e94211d9c96509358a174c5488a021ae3248835cbd1384b740ff76a231d01751f018ecf5093c87f0bb43084bfc7f3c9ad2a3fdd27b1da0f2ed3fd2e23a3bd5274a13113b62a4242862aff08f3cbb4816ea1d3a11a6703cc74d67b0818a94a4bcbc528f649e6e083a3c56267f1e24bce90be97264a5938a1132a92743a83dd3e464b9e63a8f1528a8a912748e3292bc4f20f6a9456360419ee32e94ebfd8ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block277 : Impossible (0x200000508001022000000000000000000, 0x2a2282722ee200000000000000000000) :=
  checkBlock 9 9 16 0x42413d339d5ea84a2423e7a216f542435a0aff33b04a511e1749e9de3bd0e754486b528871124950f1f04b43bfd831d06b3be5212aef47e4612ac54f5fed70e15291314b2b475fe0c589c760a254e9036c751e4ac82b85d315087479d28977b9c1b5d29b9de12b1f0c595ba41ee163abbe4660823bfc42e5a84a2411f77cf5ff2311e3d4cec104f4cf5b4488f12582c7c1d63e42d1eef91892bfc8f47d831d0ef919820c11fbfd8ad77887b034a127f3d8215fe67449d5ce790529a4fe3681b5db0d1ac8f3c915132ed1fe0ff35bb49bbbd0e3d60a45447c741eb2f3fcd686caea25b10d7f87a90b7f9ad0d3be563bc1adfe265deed8ec94ce1ce4edda5d48b741cf1336919415d212a99415ba09962b9c43b7412add7683cb9cb274891912e762c6c22ae73a58b057f878a241dcf32324a44c541c3154e9dae9074c5632d7375de831d21d489b9c73ba4fe4784bd0e5d0384ba4d339d5de077c54ce087779e31d0fd2c833bbdaee13c9740f33739c5e1345d7786b04d33bbd0e754484499c77a441dc4560ae1778911de4399dff0b033a0dea9d6e81ff052ebc582a1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block278 : Impossible (0x200000508001020000000000000000000, 0x2a2282722ee202000000000000000000) :=
  checkBlock 10 9 17 0x70c8dde75246c5246123769d48912176a16182476299dfe07591c2c47e16ed8ebc42162e1da5977895b1419d8af112378c15fe8309d09d74c243cb841d29162a3e3e2543ba75de3a43ab142563aed1222747abb5114a9fc315228f8b8750749d63e3a6329d09ec7cf247d177483ac7de2ed11d3c8ed275d27a83b4ea3f78b15fe970e13f84351267246161de6b1fe834e93d0d6ef06b77bd423a6b9e92aff76b74445da2758a8690d3f89d09d9597c44b751e41448dda7909d974fe4ea3dde3a44ea3c26edd85a2a889fe123bc96895ba53a3fc5423e460b28f05947bbcf30b70886974868435124e97c7f50cf24ac2c1bb1d07595a3a90c34f24a89ccac2469b2146dd2ed23a4761a7488901e4ce4bd368e85a548395b15fee7075749de42477a5aa109eb85dee7888970e1509ba6710d70c25fe1dea10434f27b7fb9cf123a1b4f23bc77b9e2a3bdba7f85809599d1ee73be17590e90fd779d2a1096cae3a84b9e2b1121604ad063ec18e9ae0ab2b3bc2863b157382565b35942676ebfd121e43a65e73a5cc13746ea2a304dd7a847e2e9774d1c3a48eb9d15449825d04bdc2a1779d22931d0a195897a85c2ef3a5ce44d83110833d897748446568912f284b3153a5ce0a19e99dbaff4e88fc7409790cae9a1258e96c9720d82f10154ef2ca26563a44bc347488925e1b2b7f93d0f69712d95c563ae7035944da3c9252570d05b95bd41aca223e7b1d33906dd76a1c1ce5f0ef3c60a73c8cf23fc70a3a7910d8eb741ce6d288e121ae710d42b75ff153f88323a951233a9e40d27921a85256421fee912a1ff21749d6464b62ae723a10d339b50e4752add768ed21a256ed435fe0ff41c347fba646414e98ab9d8a9912d449da0d68911e35bb63a1fec56b842e425f0714e9126284e97cc533cac47877a1c9585895a1a877685d0fe9562c741fc62c4e3621c3fe468599e5611243cac1fd8b138e96dce12aed08913b2b85887254436565b7699dba07b35bb421c923d9b4c507143b5d2ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block279 : Impossible (0x200000508000020000000000000000000, 0x2a2282722ef200000000000000000000) :=
  checkBlock 10 10 16 0x274c508749b04970930ea9d1e5f260c941f2637fa2e1fef908fc75fe89858155f25d6287f9cc3169a790489af1f0ff6bb14f2f90c57f844cfb1d314d73cb0526f118212293305239487ec4d2309d7e841626fd8e922ff8a89cc6c8a8c178bfcf585bbc1ff1f44823f393a831ccd1aff07cd04ea08f7c92f256ba1d3a1f29d3c47f892ca5f277a2a91082a44797c912d749ba411d889d6164984ec458a11d8892274ce40ab1d8598af14484ea4c86bfc3e8a4cad3b1d8ab9c789da12950bd61623ef10da42892a253aed7f844c54496b6ff07f8689962c4dce42d1505512194a729d9d9feed23608947cb51b42877a1c17e72ed4653ae7084cbd0e4442764286bb4f17f95b21a2758a57e16ff7399e5645449dce099a4cb47d769b444821cce890ff8cc25ce7a9290ef2ca25da9d07d3688f85a3e1332547dda11f3fc2c36a5aed33bc63a11ef9023df24f4e90aed04bcbcd612e6b4798af12427887f8489d272851fdea2128111e20489769de9d0f5a8a14c70b08935876a7436a6509928225ba9d7c84bcd647bc4f93b62e0b2f511d789ba77cae168710e4c9094e90a1e28f1e2992264a375f2932120b66b23e2e1030908f4ea250e4c93910949eae6b0da44d0b0d0819ca6ec52f844bc42251e62a74990259448747a1b0992b9e02034cb61680a144749d9fe599c89da1c2e9c652040c2d1b3907185a2f2d7ca7449d2607f47c04c58b84658a49d45fef16b862a841ac7fa15262773908796be53a23a7d62afc859010ce16602bf2353aef01acd31d4b88fc2c3e90a46bfc13a4e49949cec86bfcb32b0933991713b39265023ec741c64a7c92b4390b015fbb421c8eafe162029923e80afc1a63a42e026b7687fb5c8f087a99ac12a7133a341accea1071358d7428e6bf4985fcac42ca30108c9f57ed762bc582a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block280 : Impossible (0x200001108080020000000000000000000, 0x2a228672222200000000000000000000) :=
  checkBlock 10 10 18 0x2950f23a52852ab47fb15f2f101d4859cc55424b8338bc434e2ff22aef1421c62a0c70f86d1d5a139a3c3c42a3623a935092eff62b9c5c819e1ea16291d5281f32550839c553252b15ce23f15295db0514a30425e471d12e455fead3d5de0574294ac10c14294a8d7687fa168d7889700c549cdd42f597be43052e14b3b8783f4f587a3b5178bfe26091a6b14a512251e12314a560a5c468c1498672450f398c186a8423c93a1e7fc35820f6c14bbb47f88d5661e0f987cdccef18293c7c82fc2cf924d325c88ea6443d1d8fa2648d73054688691f8e9d41318f9d63aff047c8f4c9564af95690b2348795a98be58a42c1d52e42d1191c742b4ea24d0a1d446656852b5fefd7782fae41f63a28f2f44d0b28a113adbc50b8ea230d3a90a23c2275b42e3a75226446167ca664aad07fc8e1a17c83106ad44d2525f012663a244a3a5e0a40423a695691a391ecff7cb15ce4944955a9710d22486bfd0ac13e40eb1d97a1e9b898cbd0f04bab51e87cde1a0ea89092ab65e8ecc42664af98fbc40ea8f3fcef9890b0753d92f0d3bc879de97c955a4944bcea2b64b3125d72e70f14b887c2c86bfc2688fd052223f415ca358305769e420df21397cc7c14a6d468a57f842a35f35123e2948550906c18788d17260c360a2943d57252a341d54a56a5c4c8495325b56850c8d0d42954528476471f7f852a34930fd988a57aa16166711f878991055cc3d1a1133ac741731d3ac2c11d919564af9569e5e20a57aa34869e41e4c1869ea8f045676b98686092f3b7acdc1ecce475821ed2e10b92c74f31f0fa21ec12661b0511d97a1e25f318684ba630d9b82151a4bd8c7c9125c9e63ef1768246ad3c82e4b247bf4a546d1c93085509094755a3c4476730f7ac2c7a846bd6720a29e5fa8d1094ba963a212974552356bfc528a0a7a6d1e63a27697235eaed77a1c8a856a0c8d628919d42274146bf446bd41334922294a0e7a7ab15fe04bca6b67522684c54465117f84ca0e564464a89a2ac573847d099192e4ac9e91f48a127120c43eda1ce528c92b86c4d828d0c11e502204fa0f3234c842647493043cc7c4a5831346b160a11a99454112f53eb0443448bfd83050909d52598a2a10d3c9d51556b9ddae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block281 : Impossible (0x200480108080020000000000000000000, 0x2a229672222200000000000000000000) :=
  checkBlock 9 8 16 0x2bc92be431513212723c4979ff313d90f25a78ae51212256a3c8dbfdf22e44e64a5ca440eb0b5c88f629ec1d5e21fe939072562a261a09993be489809e48785296de290889296029507cc3c44926af3fcf22bc44c34315130f48ba41722b60a75245010914484155b259887509397cc572794784149556a0325036a4d2a90a0a1479d9761a80a0c989f23e50b568a2ab44868e24ab94887b4983d8be93ce43dab58b310489d58a89868893e6027957cdc1223c94c1733118a893c817e6279454e70b03ca258a8aa625ca4d1e24f2520ae9139ada2b0b878569e446e624b8929e4e99ca440f2934a82458a794489141449d2a2f9e6624b94b217fcac4844863b154c9724a4454e62ea64b982824e4a222b939cc42167297224f2106990f20f321454ce890912b85d908ff4c62a7d4a828e57959cc891224851544a54106959dabcad09395bfdd2ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block282 : Impossible (0x201400108080020000000000000000000, 0x2a2a9672222200000000000000000000) :=
  checkBlock 8 8 14 0xaf13356cbc21c5b1073324e5e93c742be423e44765f3149c5c938b93c92a11a872554a25f273fd830f049ed3251231d97827721ada248ea76c187c342e512528a53063a2b660c3c8393c042b5329c82be5e910af3d9f35b041b155e47a4e2e25f458782be5f454c44ed5e98c8443c87a34939d849abe17278685ca249729443e5209ca15827985c9e033713225a6d4a95a214ad7c830a1c955283fd0a87415822e47c9745295a872542b50a0877cc74a587b4acc6c66712a095989b63a48cb48e8369850e82b051a1f2a5101164c2c14b41a602488f64049196a552e0e68d24e7fb1487a540e75f468ff1fe5ca351d9288ec5cff7ea5c4a92245d122b52e1fb0b2b7172f849ae48e9226d478fd062d6617399688910b2fd2c7b0c53d83ace499489253f52f56cdd5f311313fd8a4cbe424cda0ba5942a0a43d0162b04f31f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block283 : Impossible (0x200400108080020000000000000000000, 0x2b2a9672222200000000000000000000) :=
  checkBlock 10 8 18 0xe111ae904b2447b8f84b20c4a4f69177a543d43ca148d60843c0477a0d2a8907b08d479e4959b88d117468f67920248a563ec50673d82990d40672755c89091785c9495628c515a62c04e97c825e4ae7b01939fe0ff85a1c7b9282c98c495fe7b44a141f50a245013483fe4a80d0cc6174495231d21a95bfd32c56084edd22f2bc21e1a62cdc3bc1a4c2ad2e84edeb434ad3325a7d4a82465a245c2579de952b5d31522a429ea628893166ef91321dc51e5ef506744abcef077ced5e794284aeab2f101349f2790692a8f548ba58ac14180d2873a4dafd0674a833c9447bf572790693bc47e728742a9418a799c9fa245ea3d5d2f90b93c9221b423f494a6b71d0f23d8eeff2e4aa77843c7c8f4342bbfd0a3bc23cf994a1d4a20c19c799087fc95d23f041cee1a74d1d8ac1468e108f92c5d3b10c8087346b148681e65f0170a763143061a87255eb470384f260ce60292ccc0ae21d073917843bfe672b03ace50e087608f3393e91e0853c98339999d2ef0f96091d3c86d1d64a1828d079a0a55d22243be3a7915ae931818289a0c94e111d92a549292a255c2e9a981ed828711218d223d9e48abf43887b4aba68f1f4bc3c748e12452a4289156807542c84be26e9192a5e7ec2c8690a12d8fd050da59de2e496a443f572ad9b9ee621310ff3da1693accac15e15e393dd6426a64e948b15820c560c3c9782f9ecf207b3ccc4c15cabc0c19dd6e1e46dff2b070cc52a4c83ea6451e6257ba62a4c582ef4189917274a44629e43fc7ea5aef9d9370f31f3be16734345c896ae4e94890a2b47524296ccc74b14f27b0245d31f0e6ef9684191dfa6d10aa525e778b90f649d2dfe132ef4184c841ba4c52e83cb161b2705eff2e61e13d23c7c8302699c5d239069312619c3b97cf226b1522c14684ce568f838b061a39ca410731428fd5692a1c2953a847dfe7b02fa464a8d629e44692a0f2ad254c2b911a1232d1e4c1258c13d81d4bec509196a54ad8f8e177ba52f05 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block284 : Impossible (0x20000010c080020000000000000000000, 0x2a629672222200000000000000000000) :=
  checkBlock 10 9 19 0x5f3cc6417c833380f71995d3443d8278a364a3c5eb2901a55e838aa122470946820c41a5475349b4ad0849a65a8d5ac448782babc5aa4e5e09341abc244122c1a6ad47949bfcf53d824e4a7919c25dfe97a470906749a660f2674a906c1468951224aad4f10954984897c955a92e7a9ec1fec14a8955a92f2f056d347896c772f896a464a12387cb52a25c2d52b4793860cadfe1e496a5525849ea8d8f897031c3c4548a8357cbc878ff4b8ff20d268d89c142b56a1828aa0e1e0d216a82bf662ad43e3e20c1faad57c64106af56c141e532948af829057ac3e26f923a86878a034d9089cc943aa0c23d2f0111b928f615b257fbe4993c82be332921e57c052a13188c3c2450f92bfc15ab588abdd20ad9d8b5132910f993a62ad82817d23053e425e4392ab442e0a7cc9d013ca3c90848bc52a232797ca22119a6cec78a5a3c55a3996a86cc60aaf9b87f8ff94a142d5218e9e42d63a0754bc74f243c8aabd2b01057cc49743cf208d254f34d08fa3a5ca590824632af1331d4c62a12b291264c48ea62af3fcf6795ac141022d51582abc8fa3833bfc9292aaf43cae0919099c2d6222d51582abc8f49ba6560828f98e914c64ec82ba543a388f0f11507956a361231d2bd36b6908b521a890894896b1d49bfc4a9150e72b2454215c3a5f32743eb624479223053a423a5d86a248e831a0c912060b151055a8174c74d8abe68e20a912d42460a8ec543a6223c47485d78a0cb594a24789015aa0af949abe26e704ac7cfa21b2346412a7b3c923848af04f3d9e5095ac16564bc0f28397c35054461e11d8fc2450887c644e50f36a862621e6d82c548e841c56263c8af23f1d43e0ab57c91b10a2248148cb414731cbcff89a8487915978d24155eb5033d0e2a020e527c9b65e2726d87c5542828610f936a843fd0680a143e5061072f42abd6a5d7a84ac147f87fcae0a20a1f35d8a9b40ee9136cb61e8321e3a836c552a0868495c7b48a5c3e443c866d4181ec69419b52a3a9220d31320c20df27912b288f64bc24fab57485a8893c843e5a8374880a3caf9b89ba3c87bfcafad90c0fe1e20c3a88aa0d010ea912f820e2a449747533cdd5e0959d4761e6028f10d979d21d27989c3c989150419e51248c35019b85348c8f95abc5f4708390890c652a1072d7481ee36ff05a976928092aaf43e5628f0f22aff8995c2363b3aa0204491cf2416372b7f83cc34950e91e4485064aa2505a68224bb4d2562a48c4a84aa0c792d4da0ce831e5134d21b21a3882ad486c85ff2b095428893c9224541e61a89244ce2d51f3757a4dcee1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block285 : Impossible (0x200000108080020000000000000000000, 0x2a629676222200000000000000000000) :=
  checkBlock 10 10 18 0xa508788ad41399ec8d5a52bc421d4229487a1c9578bd4475593c848cf31d091bc63a6d2953228e2d62b37476120bb3716c22a5b84ad42364278c8e5e4241ce43312d4424ba4256aa548e4b0521a8487fc350a1df095a82be1af14249284d86ad4f212384ab52a10928c944956a4244264b319ba2aaf43c243312953207d8eced314de122b4a5cc4b50738496aa592bbe0ae71fa16a794792a16b1d3d61611f7ea5411f3ca55fa86c3c48e3a023e7a593cc8d157ead5c2084946424350a5d25c23b2325c3d92f2f3c825e1e57c3626ad2522463862a5d8495e474e13cad43ea55cf01041ad50e2d52a1e6023f418dea849fa970878e84b95f1d7ec8c8e846e831d5ac55fe1e2a108d4392af510f398849ccf21d50e4aad61628447426c34ea0fa631098e9d602b54542356a957381ecf21e52eb90ba3ca844052e2528510a0672b93c0c65727a162b1321d42f50798f91d023a0e2a4763efd879ce9502ea850aa570843dc27cbf40ea954b8e13e542f50ea245f2b5033b854212efd4a839c41abd2d36c442bd06f95ac55d289057c7450c55fe80812b2978cdc41bfdea42cf52363c6461e2849b40eaaf46e46897fc74087509a62a47603115a92f03996a75a3cdc8308497439ae66e7b08d8887b096cc69a7ecacff0f6914763e12f90cac5aa441326da6c76172314224448c252d5ac560a414109829eb1f36847e470548898a3e3fc426471f489070560a344a5ea2528d0f2789d4455de57a0e0a95089882c4dfe916091e2443e4d28357891c1484891c260a753e4608c1829f224b053fcef91a463e2441ea5d48be4754462ab57484a84aabcef41c1420cda48a842bdea23b4b8f9011b44a65a6947646236ff4dc1fb052e9fe7492b1f404f63a51315f0123a105239747948c7df2226ff1420baa1418849d43a4d28336bbc41522464e9245de478f9226ff23cef8d91d1018f8e97795e124141a506951d23a4f691578ee2ab570809184a86627c823af194cc442dde147859455f154ac148583e653258e81e657373a4829158d91d84c94ea214474ea709e60212b3a9e49592a1f31d22a3e63a7789c6dfe0f27524b05113011012465a284950fa3850548a025784c55de0fa479ec48be41f522e9254174ea1de5d0eb252252315023cf6793aa524a81ee8f2b24b3782c2c0898e9d4e13c92b0157ad5ce93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block286 : Impossible (0x200110108000020000000000000000000, 0x2a2286722a2200000000000000000000) :=
  checkBlock 9 9 16 0xba631ec2447e3e49741523099978ce637f81d63e97ce4f68d0752451a10a83245fe9312a25f2d4151148ce78a81067b919d448d424bbf41313acce1ef5043e46754192e48c1ecda8325e5a10717091bf4af2f22ee750c553a03be4733879ec7f8671edde4bc3be4667075266ef188ee7b87a0c8789514407f239c9d4833da5dda0ce850ea3bd067b22aa103da0d3ae74987683a87542a9e1e7b0fd4a882c5410b21879edda8339d32a91ae03fd8a4f3da749518a4ac1506036a0d2b1512a06d44cf48acacf941b15ce3b436a553250abc1f61244c25dde751233be1e83246d710f8fbf48a9158b9fef507b1f23da0cd79985d7a9fa79041be4f22460629e90cba47c54eaa14e8831ae13cba7b39c1ee667905f388e72ea4448ceafd106878f93c92238bd43a89d038bf53a84cbdfe1ae87c445d0753c93aff3da9c10a5f8d84ae7b23242857f91e222854141d4be8f738414f275109275fe83091d3cbe41a44f6c5468ff0578abbc53862c6ca75150982844cfb1f7e87b109779f46d3f43bd429d8a9d410aa757857a152311b44deaf907ace686237290aec5959edfe2371577a0c418a99749d2b9ce48c1ea62cadfe833d853c8c7fa0ce77ca4526b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block287 : Impossible (0x240010108000020000000000000000000, 0x2a3286722a2200000000000000000000) :=
  checkBlock 9 8 16 0x20aed10aa110f8588380b7425c80bd4fa202dd42cb47f80971f964f6757687ac2dba429e423e859187b23a475eb0b98848e8e67418184ea3f4b891d5cff0ea11397c3caf15075214be44842d6e2b0b50885887c2c879165f4710f85898c3c5f23c8b2312b85bfdba9d23a1b47fc8cea2627f4183cbd4755084ac541ff0b33a85016ea4c40495918889ed4e0958f9d444646ed8283dc051512a21e7f9ed1576c1506041c6e2a17e027f25e82824c8e674aa9dba9908f9e50a2a447e46794a81e4ea690f29d0f6a96e8852549883d9d435cf6a7428934ac140eb0585912a10ea3fe2a80875047cf4ea4ac04f250b7532af10a15e858287b1474ea1c2bc49a562a76c15060ff7aa741e602851c52e08742a0b0b1122250e11482c6c4cabd0a20c7a83dc3c8f12e8542c8922a1d3b156e87fbd41fe953383dc144ad0f3da154e0f70f1fef54e9271f105919058e82464c5bb5542a748987c2c8f90f21e673c88f82bb51ab91ae2166b8081a4ea410836ec04f220285c445d083374aeff23ef908fc8e3a790359847925ae42030b35c6ebe4c242d1d3e4f24541ae1623b0b3c92d728f4e91f11e790479e4ea12b3dc3c7535cf985a7413a973887f97495216793da9d1a46c4ae37150a74563ef90793a95e80b74203499b80759e9e4b33720d5e0851e4af249642bcf2359d63e0af2b1ea95a0dfe7b1f20b23c9f2759b82363a595c9ba0b27b13b1501ecb279919d4dd80a3d26b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block288 : Impossible (0x10200010108000020000000000000000000, 0x6a3286722a2200000000000000000000) :=
  checkBlock 9 9 17 0x246793abb409577a5c42e1ae728873c34f29d03c9d5da6e825cdadd20c25ce728a54791396e85f3c8ee419d53ab921212b85b753a0ea0b94ecacd64b73ad4768c50a94a98b054188aa74c51153153aaf73806b579e4ea9d255ba18a5d1013cabc6e9053750662bfd6a9313a0dd53a5a4c5da7907925f0d919331cf213b5ba9d5c81e54f05087c2d72e75aa341da21e4d33a75720ed275730f13a1729d87c04d74b8750b93ab9d0135d6aa513a21a9d738e712f77c55424143387f9253a1153aa7616dd10d6e9e41ba9d87a5d7210f80cb56a0f6ed0c596ad4868dd0f27553a52216e70ef85b753ab94683a8dd5c96ae71135c952216753c8dd456364546ea2ab94ebfc829154157212b6e9ad6a6bbbc315054183da0d015a9da1df153b5010795a972756e86ec040f30d4553a5a8896ec846ea550573abd262030d2028aa1c809ae1ba7540636b51396ea0a8a84062a973748da02b577846c344b642dd21b0173ae54a85010aa143a755221ea54144e8850ea9d43885079909d616dd5c9231ae3aa9413b238089d09d22b0f219d61687202172a53aa4d6a3748287b4baa41bb1536852b741e43ba34ea43c87a349bb754b2f4e8a554ae5da042d0f96bbd012850f151152884ec2c934392ea50dd0ea794e90162abc02beaa5d21d3b2386a0a14b2d6eae43151a4988aa761e10b919ba9d172a524e02024ddf3d85b753111a7104267b159c8dd5ca94eab573a3c3d8671017391a42c19d0f156ea15723c887bb4262ed4041e5da44cb50a08997974950e72866e44a162add5780a7869d49591bb421a7520a9576a0c57896c550152b9d5299 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block289 : Impossible (0x200010108000020000000000000000000, 0x1006a3286722a2200000000000000000000) :=
  checkBlock 9 8 17 0x7b047643053d9e4911da3fc21b2191bb60a0951de2154f053dbb506202a5738834ec4accf0f3bc51e2a809fc2e8f219d2aa76eaa44390d23410eff8ab743e5ba469cf2d42ae40879ee6e53c15da26ee7256a7404ed03dc04fe067429ed4e79112a16eabc1f235cf235bd58a1ba86d1c7a9ba9d5c9234544353ae71398aa0a1adde3fb742d88ac14957f86ec85de20af91d4dd048c15f28a9ba5d254feb521a3e60a6e8f541515224dd33882be485b74feb910d629ea2032d5a9da22f016e8ed041b15ce3d56a7b22448b76420838ab74b54ed2a3b50b1f22456b1f82abd264141265989a0a0fb392dc549592f80b7424e561ed2e739bab9105374ea1fdae02ccb5f32f80ad54a4141e63a6ba740f31d259aec50428f27585905768f51ce670e73c9d53ab9101a3901359ae1bab91053a8d6b5858a92021ea9735ad48d35cf619c0ff3995ad41bab53ac2cc573a9445cb616a57d1cef7384b6028ead415f376e82c9ed6af5062c36167cb9c5c88e87b57b75ea628849d42e5ea7b40447616dd5acf4f23d423aa976b743751d8588962b9c3bc77cee3a2731d0dd48e3ae73aad6420dd90ae4b505ab15cf2b11573c760a934791528e14b2195a3eed03aa4d4a29616e71317f8918584ac7420e771549a0223a5b20c4de167f9fc95a3a9309ba562b3907d4a94b0176b74245da12b7387f50c547f885254753cbb5baaf07fb746ec2d1f4050ab9315331b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block290 : Impossible (0x200080108004030000000000000000000, 0x2a2386722a2200000000000000000000) :=
  checkBlock 9 8 15 0x7908f2a4ba17c8f3c90c24e5f3e49bcbd05079979fea92bc86ed12a0a54ad0de221a79415530b05519e62508a910d339e4ea1012f9547694a125529b61e1e5fe87052d0dff1307fc8e1a8aba44892310d899d4f21232fa2745455d3472181d511929e4a192b7f9de9585b6419d063a52212b7fd3537154f223b230f9919d2d9091cb6621e48f3da2a911379782f9e47d1ed1e03a6b679a2a2b4d7faa4861ff0d4043fe1b3d12596c1616c50ba365f21da255b28ad452d5283fceb25414c53c82bd2305254d90956c96c41552495b280898a552541616796e8a90be950ff628435531b7684168f0b1fec520a86a3aed1a882cec8eb65010be811e2255b262bfc92a3a17d521c5b2ed9e84752b2d04acb63b013b42627546e8677b6622793d842d4a670dd76aa41a5da52b640da3b45f86cc4aa0dd54bb60a790a56ca2aa1439067f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block291 : Impossible (0x200080108000030000000000000000000, 0x2a2386722a6200000000000000000000) :=
  checkBlock 10 8 18 0x3640f27c9d5b208dc46730d42b148692b4043a8cf2576a161da86ce501019df286a02573f882cbc478299fceb1b4b50149cf48691d10549c9dda85bc4da143150ff768ff8599c8583ac6d272b096c9e1b0142a948088ec3496c058a0953db1443364628ea7723e8e17ea50fa0fa676e92ad90dd80833c357e43c90a0e8eed076a54a20cf152957ec52b85fc54dd0ff8a8829d5014554a565bb530ff8a94b3b12a7687799c797f94a7b3f8314f28324418a673c905405ba52d44338d95288362924434ce0f67f3c9d52625489b1411528a4cba5f8ea1e42e8f32f1132bafd8b0d18a24c3e92b629762a8680fa7f3385b3ac541fe568cb141758a5fc354b051317f886c76161230b4985f89e9150642d222fe3b150932397f056cb74489211e52f868dd20a4e67a06e9fecf3d49bfd2795842a2a5d0a590a55deed8d88acc49b9de5f8366aa7512b158ebb423b23288ed1132b97c8e9da7b4a8858fe5f03f924cf155fb1424cc52c92a1fc1fd0e5f1b276c3cce43c82a1a750d99883995c1d4fe9362a542626c9349533a1cb631418a85924ce7f07f8d9d57ea588896c542564217f0d3bc9521eff91a2aed22a2471196a9a1ecfa095bfe432376b15d2a92161d43aa4e2a284bf0fa851fe2162226e8517e91a98f67f036a4511928bf0ef98cdc713aa4c3a85fc9e463f92625a8545623016e91b07d48c1442952951218e885c943a5252bbbe1e809448082a4be6309a2630d23cbe7b8582555248b740a614ca986cdcef23cea7b3f8349d46712577892c2e3aff10d3aa44e9499e48292a4949886ecc50a549d477c762a14385c9485c75fe74afddaaf046e5a256a5869ba850856ea44f18580aa8586a96020dd3e65e5d098d0e1a15f313e4fe29491498245f32f04195caa24e6e9511210d2d95cfe57afc254ce8792bc5dab9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block292 : Impossible (0x200080108000420000000000000000000, 0x2a2386722a2210000000000000000000) :=
  checkBlock 10 11 20 0x42cbe50945172e409386d36262e5b276cac20a5f9fe1a113226a99784ee9b395fc362a7c8b96c9da750da1da874e84ea1db20b3153b5010573aa550f152275b20da8780ae52e2562e602859ac4e8a92e6024de161b43fe164bc34ea875a880c3482a1a0eb0d76849c54ed1da80c34b687113808ef1bb0b24e36b50dd9089d234b543824b2d4396b0d8080eb1b089ce50e9d35b75b2b90ff859ba8a81d64eed0ff33c2e5609d939ac4e4934b53b0d80afd0b1109d86a12044a1d3b0d41410f438ec26161f23e53b2706b8e88943c26021db2d2564260a04ed7d6a55809745a93a429b24144ead4d9234f609d8eb64274ea2d62f014984ebb45ac0427a9d8ecec404a22762e9310909d3ac056a4b9ee860eb01414d91da2060b5b276566b25a8483652675044914339b6b66b4e8d90d6670ce8501b2393690c932c86b24cce9d2d8164d606d9c965da33a7489468849d50f06d0c21d4da9d35a13015aa1d726282266235a1c3b5e22e4ce7c836bb5154e9d49183c64e8912376ae4eb2b0b94ea1219c2726b5ca75da62c7440810cb610ceb5b093d4eb66b1fa16498358fce7015f81df0954c5486a3a475ba4f5de4758b2108acad520c595aa61a42d6b05045d3a36c7616958495db396c882cac2985b4990977a0b0b5a98a6b0a0c34f99ca3a09ba4ceb0d10992a1a494dd143869d50549c761624b1d1d58abf8d91d40505424165264750f17e160be4061f0b24cb68725c958474eb09778ef087448449ee127543e16152112f935cbc276b21f3438ea1e02b507cc04ba3b4d91daf90672285a9d50577b74d62746e84ece5b2809ac2d8a9769b25aa4c809da4491d848dd4ec2d0eb914242cea8a8ed0ed3ac9c2a5dab9958730358cf5f85a2a5107cae53a7509d3583e5729d3aa1e3a474b90b94e9d4273414ea2af980afe228f033b66263588ba552f023e2b092ea0b3709512f8a976df130d9a191e102f1218c59684be271584cecfe468969fc3647f98a55054b8284eaef0ef2f91e1428f14cd68525e0759e92d0eb01869ad1e77a5c8288aa132f414ba2e52a46c4247a8ca0b15113869a4769b2b94b80f98a9b32f3ac4d05509fc961b26b18a0ff171d43161b05358389fc6b4aa5cf62e43e50936896a14f15c96c2fa5c05933be50aed0a24ba120977ca15da10b392e509286167510a10285424ed5c82a8fc1f6a7013b41b602b94b833a149c90578a130b509fc768849b50b2d91a247094b8479b48d092944f13690a4699c11a7b8ec257207c99e727f11d339f48d033b75f278a2a8550b650ead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block293 : Impossible (0x200080108000022000000000000000000, 0x2a2386722a2610000000000000000000) :=
  checkBlock 10 8 18 0x1bb0503ccadfeed21a2fe0a7c844e2b051139498af93fad4415ba20aff339f21b2dd20af93fae42d62a2269d0f24e626c57ca1a6e905077a74c52e81ee6e77a74c53cce5daaf06ccad2a1c4476569509d3b4ea793f931778951521ba4c51d869d4f24a9fd015a87504eb75b26716a19d2a2d5f22d4756e9fc262757684e9d5baef5c8414f2a900f9308ac8a673589299cf241a744e9528289d41b144487506b3ac047f3cad55e18a69101349242750e3c9d41ba0d2412fcff1b21cea96ad42d505988b54482350621c494f25f9045fa0cead96e9f2b903fcb92e99e5606b86ad5053747903be16414e88acc56a628dd5cce43145cad61a6ecacea0dd4ac8f154343e53aed03491d122257e4ab1506115a297325042e72414e98a5a90d5c9d43ca26f980abd0b1109d7c86c8f93cb148ea74ea4c51d079869ba22b09475f21279ca3a6b76a755e4141f2afa2a62849d42fdf2274f957a12098ce4f257c345368691c24dd8584ec343d8eaf962c74212899492728b1d7c9df015a87cc141b23d4483d92395a3a79468f94ebb43e53a4761223b3123b09416160d68911d4ebe602b511776817f0b6c9d4b58eb757203cbb53a62abcb92522e5da4560b2b014cdad96293a48424a79769f26ea755e414f920a7cc9c95cc47ca0b095a80dd9cc365eed425053e5727515e4c47698a07586c2d6b253ca422e43c9095a95e756e82862b051055ac94768b598ae6563b4275dab92a413d369ae2ab57790518a3147ca75423e44a5f2829d56b2522add0f24e83f9d4795aae57f1d8d81d62a9d3145f8ed3141ecf25fc8c0759c9645fc24a3150a2405da62be4dd4eabc1092ec553a2031d62aa40ead9768909d40ef9c9d53a54bb485919f247413b0985887474796c9d5bab903da34dd85a2a2630d4ac376128e8849cddf1511d929315c83cc75ba23add3bd1584c2c4c66e4755ec53a85c8b992c8c5f877d75722be2a753749398af980ad6228f1154e88a98a750738a91526212b3dd35fe479b58b050913a81d4a244c85057fbb55210715119232f94462a9d13a22a7ca74a94183bd3a8348bb48981534d888a982946565f8769e5221da692624c6224c60a49454275022460a22f3976c944ebe506c55792511589c14ef13992a0a11198a1a4ec6c82c262a41498931929fe89c6d8a7503aa76526291a20b1507d57be62677a456ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block294 : Impossible (0x200080108000020000000000000000000, 0x2a2386722a2612000000000000000000) :=
  checkBlock 9 9 16 0x74a3cea42c8c6cc148884764a6347b1484844c744764b0d479f208f9cd642fce23da45d208ec8e4a08948e3b25849e28f4141314751f0d3bcbf3aa1f11858890f98da1412b05fbe4a282c963a7925888879829f31b3aa3c4e64a78a5a2630f889f2091989ec43cf28f82ba58ab5043632d9829f2434868484eb096ec2c988790f9a2cbc4b64b0f3bd3aed10e3bc216ef8dcc5da82838a744ea1c790f3056eb6406ebfceb0d85820e470d0aa358bf0ce4e9ace2408f2dd6ca162221a84c8c2761a17f092763a82c2c44885a265610e4341420b5b3890e6b7888bb74f907c9ae3a3392395afd2f4ebb47c817f0992886c8d315ac750585905475b212b4e9ac36539a29e50576c6c8686b0bf919ba9d7687500db43359ecea82b75b21093aad42d5de87a1cbf1218692d76c8c8e89ed0c4ea1c36486792fceadd85c451eb916a3bc77bc63a21c7908e9e672ff86a0a6e87c906414c43a67220a7135a442e84c60b493c92a0c7573fc1730d2467c91dadc95053c90c9cc2cea1252fa5f510f2970798ebe4d6f1768872121e32b12e7cc4cf2750878e825f235ca271d03fe271dada5cea13133bfc633c48342c3423279a2841a15f210e851e622dd0970dd95897bc61a889e68a216f121687098a0cc2e91ba7c92f1f2ff339ad0a25d2aed6c82147935a3c6707982cdc19d1b7fc4c364217252fbb4f22232d3b5d323067989053a445e9a6b2f817dda0b521c2e3a79478d90f217cd74d0ed3cc2dfe7b08f2089c97c92c8cff3b662475b20ed748ff789b3314281ff25416b6792156af91d23c5da1053cd35fe0c74917d13a3818d1e5f35a5d8aad (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block295 : Impossible (0x200400108800420000000000000000000, 0x2a2b86722a2200000000000000000000) :=
  checkBlock 9 10 16 0x19e5610f2787a032d25a08724e56351d6720719698d124941c64b2d54a740c2730f180a24aa0ea892a4789c43896c863e427602893584753b014563e1124096c8791554a1616085c04d63a9b442c4b8087ac2d2333aa4aa9ba0ceb9468674482d99cda3a90a9d43836cb4404c20988ecc2751fc715ca75262e4266893190105b44a1d5249cb492a0210f4065a858583e6024690f405ba6b17275438359c5010e246be416c42c86753748d9cae5269d88a3c0ce872a9264e4f920b5111d8fcb44e6161f2674394e4985ccaea24065af13681d656554044e5fe6742820a7d2b91e6306ec74ae33a1c438319d551314ceff54823ceaf10da3aaa423c875481d4f931c5de22a46d10b8691e75a8954548da08f85c9e032d063173232b842cc61610d43d44c57f99e4a101318cf2d07795c3fc565aa988a6447c3b3e65e0874ccdd1f12f3193747d0ef5858f91528508698ebe8d092944f12b9f22472542d1a877f82768f10d35ae48a87087368fa0b9439325ba890508f85ce4414da990714eae6769305109998c2c7f89d5ca350e67959171023ea3c4985c9ac4c9b47d43cbc3fc63265024790e09339a3c1ea574ba0572590d203196d72469b50e3e99e3a18a47c953329c2053282a7608f93c942732f9da2ef531c2c2a50a40853a161a0ce5b7a8549ac673142a50b0d15249454ce50d42902f531bfc2a4fa8586b152b91c51e1c4b92161c5434ddea86cbc2149ccdc522746d5ca3cb21c4b9173231397ac2c2664a3091a5cbfcce878783e4e7170f93591739a4c047c9c9e63859268501ea614ecbcd63687a9c45c885c35e2969b47247485bc52d95a1e02c1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block296 : Impossible (0x200400108000420000000000000000000, 0x2a2b8672aa2200000000000000000000) :=
  checkBlock 9 8 15 0x35aa52643cbcf9095cbc963fc3fe3f254a836a54870aa0ce8736cbd729920a1025c9fd0ead0ce173394983fe5f0f2b60a04f369047d1268f0ff549321ad7267216ad43b040968747833a1c954c80cea9438d68f5c829ce66321d5a1266b04499d0e8f21e19c7f9f50e25a7d4aa644141853a8747ae4828216727f43ab4b6dd043cd72f077c3cda4eb6443e0a1bb116c90f10b878a7d465e2466ece46eb6622874ea3d721ec36436ae50f231318282533997bc4d60c235a620d6b93e63a95bc47f8717c8715c9b3234399c3d87f99cd223e693bdb24ec3bcc70b06c99e42ff3592b0715cc942e4f7118285ccad1f22f254446c8612e53a8f4bc7f8ef6c9f21ac919c47b5c99d0f0f608d91ac950717f8f61b27b35871438629053d93ce6c10364c61a60a4f3094e0ff31a0a2dd2c0dd2acf68643460bfcf70f358ef21e12533c3cb26c9ad0e8556a3438860ab60a10b39358dd117349551b0d92c8d2c1182444444aec18783eca4b946d5b0507595a3e1730110f828eaa9869de1053fa1e47d3d1f8b9ac1c4d6628d956a54f618a20a879ecb2c110a21ed90c594c1582ad15a25e3dc3c434c6ad609ac957f84e93725a7f43c4ebbd527b0fa164aaad23e1258fc8cb21ad5a0f9809f42025718cb2569c42b69e8f9de6b9783bca65c8a93e9849691187835905309c4358c28599a3a590d6ad3db050e97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block297 : Impossible (0x200400108100030000000000000000000, 0x2a2b86722a2600000000000000000000) :=
  checkBlock 8 7 15 0xff2f3a974870fe1fe5707fcc4ce8736a54c10aa3fc7b5690e1ed2a831318280778c497232ba54da48c2ba544380698e92cae3acc52a6d7883a84f3dc152210642d230560a341fc2b4ce757898212f24a678a9b50e262c182b742770b2b8f9438216af9c9d4c610f2dbfc33a1c4e5fe98c2cf992821c24b234399cda41a55fa24c42caaaf0fe95033a24c67f90e42c7f86743cc52a6d78887081258aa6d2bd82bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block298 : Impossible (0x200400108008030000000000000000000, 0x2a2b86723a2600000000000000000000) :=
  checkBlock 8 8 16 0x25f23054c7616909ecff03e4da754887cd14ff0aaad10d919d4f6a714e1226d7f92601d4da6731cc6160a91318fbf47a2172111134aa61a7510d2f8ce1344344863ea934a623553854c34eaad3d983050fe17c7c87ca455aa7318262639b94c4d01e94c4d8fbf454898cde3e53c9447e1e1ff0f19d4e80a1419e6e121a2955055385313486954eaad3d8299ec1ee72851f50525526f1050e5f313bd01498ff3bc435fe4709182847c5cff34a5e3dc8e9a29c54843d014295aa7092cbd05989d4f27b0753d9f241425f0d3a9e52280a4e6edd07495e1e8e8929bb153a4a797836c551e4bc9783ac7d0f8e99c3bc98a14ae07d9ca3b151e2a73a98e16164a707ccbe16909d447e7a4947d4f6422592510a4aa4b3d0f12bc750f12e16677f8a70da4c4ff0b0f2f918206d319d49585c7442818d032f53c0526bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block299 : Impossible (0x200400108000030000000000000000000, 0x2a2b86723aa600000000000000000000) :=
  checkBlock 10 8 17 0x2620f33148c1420d2624a1ed0679077cacf649c166210d2eb7421b0f3d9e5fe850c14880d25598a44245829310d01ed1e62fd3a9ee0a126c10f97fc3c7b4183ac8cf91233a9ec0f68391a140ff91c6cc69146b1412f44cc4533388510b46878a47250c590a170f4ad0a670263259ca14cec17f86080aaf1b19d51221667469b419d1a3e45b12546c2c1f3391f8b633bfcea2348303acc51b0b10f90982ff629e4c640475060964da418ea8503c63af909ecbde2dd11d7e91d6e8da633a8dd06096e3ac5215067949afc42e1e4bd0627afd78853c2c41a1d7e14f0f0a787c2c5398a8318abf608a71068724a0fa85809230b6e84aa1c216753d9e42a27510e21e4a60954d991bc41d4953387d4383ebbd1f8a82031731b1582bf1de1f485c6cef4ab763a053ba64a62849692c5609e421f23908429213acac3ac3cf64348dcac910539ee1f2345507050f224b5191892a1582f110b3c9058a824b0f2ba141f61e8eb1582bf025e5b4291e4a1df1d3ea0a0a3cbd0a929b33986b75fea911d8f882c7d8a1436ecbc0f978944f2488911e5ba4f20a6e8fd8fa1e5f539050a982b74f11573a848cc58a262dd0f148cbf1f43cef539e61636462a4419dfa86819e5e3f5388fc2db223e63629e462829c86b147b21019e8f238f8134a2690ea2c71f92a166797bf4f30509546847c8c07efd91c7c82c5c538269d47ea54cf2f3cbc46c86c9d4953c922dd0779e429cf2879de4aa364612afd788a906c9fa255e31f23e6cc3e466e9e6171d3d823b0b33bc492886cc60a7907d0f30f24a24b0d919f2f12a86eaa52ad94380faa9829f287a0c36616dd1fa0f13f4cf0b3a8fd12153bc50f3764a242123989edfaa7828fd14d82a1f216292111d7cbc50f078c2c8eddba9e418b2153a1629cef48891c848d3a60a28739085b64f3316ec6dfead (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block300 : Impossible (0x200400108000020000000000000000000, 0x2a2b86722a2610000000000000000000) :=
  checkBlock 9 10 18 0x750f223f39429221fb2b8283fcf67978836a157ec5012336b14f241c15224bc88882cbcff358e6bf0da15c695fa0c9103660b2b404f2419056e86ca0d7f253e50ac10acbfe964864624aff3d490b15821d28dbfc7fc8d15305064741d493c7512101474f23f36646fd10120e4e8eb05e21de6b08bc9672ff4343d63a80a3c2742762a8f7a89290d959ad0514b7ac75fec16eaa425e123369164b313a5820f2fd0c53d9d21a582a9069609d29141880b144a9522033720a9ec7e46fd04c4ce859ca3ac1262112854a952098c5cf2c54158283789250d2090c94f29d2249101ecf34592922a99c8758084c4f29d88a143e47a9d47cc04f211d9299d0154a3c3c8f54481e5eb1b41552224fa4c497a0c34a450142b05ba3a48f0c580a5441a026e8053369d68279164374f20eb257cc051e454f974a7418a598ea0225f0142b057eaf0d9275de083919e60a3640d9339e53a75455056e8bf0896eb64f10896c9e46c85fa244ae4a20a5178c8c6cb74f28d0339d47a9113d5153ab765e09cc2e2a7540430be4dd2621d62a455ba7cc457e9d47811f1d3c419dfe7b2264a793644bc0798e92d1ebf92a7408978c5d059287906b8b906f1107053da55fa11418e466e86ed7d1733922790633cafc1e212f88d3e4a6795894c344c4f238c9523050244d72f6e880a1c835fa7582b9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block301 : Impossible (0x200000108000020000000000000000000, 0x2a6b86722a2200000000000000000000) :=
  checkBlock 8 10 15 0xd95499e9add17e3660ad7031c750513a8e9661e4747d5086321c23e719c95223a7d62afd05284b56bb0412a5b6c85fb5e4a37444db26ec3c85c255a21cbf24b0520a12b4b2fe3b1f0f64a60aa707d5f84c6af2382b1582f11ba14e7b569ae414788c182c94415823655b2f1bb1b9188eaa45aa143d83dc545abd5056bb041ed4e0f6c1375b2ad4b86ec44828509d48933a36993057eef22e1c53a1fe974143190e1b52624f0b06298e873b1264ea1e7224c414da38a1c8192afd820a78eb05050246c147b146283058a7b91c7e0a08f60a4d7f25788a08214c66d1f54282b040cea108550c955af16c8446170f21e8d25c1d616809010a2986031b4284b61f0b09bc6cc30110f0c30188a1d1eb509d0718883aa256b0147afc284fe29c202873f94f2d4289892d97c2de2073359a48987f085cc50a674250ea16cab5baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block302 : Impossible (0x200200000188000000000000000000000000, 0x2a228262222220000000000000000000) :=
  checkBlock 10 9 17 0x113227193f41018cad4d653abc29dfa274afa585ac4d054bae42a60a25484a0add20aaf6a8dd12b82aa626243391ba1baa96aa5c0919cb54df133b812f1f82aa412f133b91eb52bc2a4a08a0c4e2ab583c74375525788e9e4b9172a95ac04549131ae0e8fb25fa15eb509d5aa3c96c146e8b93143b88a9d54280b556a5bc4df2e13642e4375fe5c8b94baa407570a15ba1528564abc1ed52414dd5c854b75fe778f8235721526f52c1425eb98fb751e17257b7454b241aaaf6e85b952e164a560e0c182cac375057f897628c54ca0e0df270d618c6b6290a9760a441c52e2441ad0560a5d8a6ea946e854b74c93586e992753c893cacc982ae40a1a148edd3255206b8ba0edd0993ab24de91abd4eed0a9152b90b9a8b843052a14b515ccbc494869d67a4144aad43052a1827182a944960a3582d4a635cf4eab995c9d1e037672e12352eb521a3e58aaf048b155ed502458ab52952e1ab1911d7ca0ac557b0452848ad4414f9b5a8eaf62cbc2250a082b04d5a3b155e2823e522af4ac8f27075868254eb216a82961b431524e89d50b856a5c8a9152d52d50520a285531d60882b0429582a93565e7789b9c1225ca5c0b31d4bcf4f22e4478b55c85098aa09dd231d142c9908b916a0855c96e793da5e860dd4b9ac48cee4a8424bb2f739924ba941ba8f9081ad2e772869e8fb8407b9591d220c990d7dc2b716e1015b9ce4bc75220b78ec853d41dc21fc39e569da3c085a7b552e479ce6b52ad412ac94c83abb447ad447676dd5492111eb512b23132970b547b9d4ab92588ead476870ad5aa8c9fa9711d52b9c355523b57209d47b85013f56a790e72591d5a8478d6a952864b9d7295142475ce1fab9314f20957396a64a941015aa3e3a1528f769fab929880b5476a027ecb45ab9cd72f9389114a4742452f1f54b743563a23ad510ab96ea322dcfd08954b556a790a98c96a0d66f2d67a9502a5db1da78fd8c911424fd5ac85fe0a170aa4b92d419daa2863a648508a12e8d6dd488224b2dd3254a3f51112d709ba09154d05498385294341465fe88b556a6f0a50b97fa22b529d0a29425b740ef2d4eae4c529d322d56e9706eaa62a5ca124251193b9e26ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block303 : Impossible (0x200000188000000002000000000000000, 0x20002a228262222220000000000000000000) :=
  checkBlock 10 10 17 0x5d0836e89564c1c8883291d924892eef0fe708709ba778f876b24419093cb760e4b1de20dbaff18a1fe6093c386c66b8f83e57248b74244f2254418f59081e506f54ac1c961216aa0dfee14ead4b720a41c78b1505779ce23a7704bc7e3a20ac595bbc22476737f82346abbcef051da11a6723f096a9ad223746ec7505046bc5050ea25ceec12de3e12ad98391eed01752a4e92d1ee7073478ce08d7eced052392b14cb620a8d2752e12d95bb5ceef5c82e4ce13a973b86ea541ba6b4b9ddaa5bc7c1bb1f1ba598e85a9ae028f0e635835a55925ac1c0dd8eb54f212b73b54ed023cbb1d6ab74c99092b0d590b7476b249d4a8730ff8fa56d54460aef70aa4475fa7783a86499e0f4b25c7786f83cedc218a5a9bae118aef12e2d5063b63afd02160b2b76b05fe03f5db1f1faf53841ba6554a5cf21952a4703856a799d870ad6021c295649bc07ec7c9a792d8174629e4b31d12ac937d6c9d81d63af1a5852de2674a8b50ef6e87e91c649bd6a4b98a7905d6e96a9570d0ce6079768709d5ba5ad2c970fd469075ab241057a9db4b468e110add2d4ea4b87ea3483ad5934f08541823a0c3d5ba46992973ccec374325da3d56a0f570c1cfd6e9e6964b85ac74c9829cc1e5ba468a90f28d2d63a41447d1a445bb4b33860c7c415826ed2cea12b6eb849ca4a242799dbf49941bfd72a70d5a5876aa4355e2c50dd448c52d43d4e16e8f162c84d66f8384762282886c75aae718a4e89d6a89d4344856a4eb55fee101226b1589ee76284158a4e9bb671aae77099c048b54c127843a7b15ce788b527439d224eb55c26f13b6e9da1f2b50f55a9ac7a86b6ea3264c85c20e142ae49d3387ead49d37c1d06264085789926b41552ed3d438864bb60e4cb840a962c5de26483f4f2b5325c20f2e109db85faa9265ba6f070a15726287098a8537a0d4eaf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block304 : Impossible (0x20000200000188000000000020000000000000, 0x20002a228262222220002000000000000000) :=
  checkBlock 9 8 17 0xdd7fb8425a695386f25ab51c2c95494aef14a09570a0c25b0d4481a5130d89b155ee71095482346f779daa92d54a3c446bb4e75c854ae4a520a14a70c15525c88ecb4e113b8ec256aef14ae788a3c49de237444dde76a440e11ba25ba11eef84a95522227910970a3d6a0e17ab755f07050c14ce052c1e3a7fb75da0b61baa57f99c6f25c50e3a10e6f25d22284474b26f7094b2d77850c16cba678e88984a1c968c584a447f832c751221e12a578882a440968f54b84a508f509e42965ae73c423d522a60a43c256a08382854a55ba12add315ea5ab843883caa48e8a9339ba23aa93a8374e34328a8eaa6962a60e471bd2a6289087d48b14b541bc419e322027925e1c60a912958a09f2f0da671e206988cb4f1629c29541b9d5ed508702d9750ea9087849fe4be028e96aa501d48f1f3c862a55065aabde2272f10b933a344151ec502e6830593852c14f162a9c5288d28293ae4ff82847a1c82a94224ea52ae5e2a97682458ab50829d58a8c91a1273898b3947a9408e99daa834a89491982c4ce21e26a93c486632f1218e99c9088503ea5492d529475808a399c94cbe0b1362abdcec1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block305 : Impossible (0x20000200000188000000000000000000000000, 0x20002a228262222220002020000000000000) :=
  checkBlock 10 8 18 0x324b5938374e12c992f5579bc1931d768797f8e15781227962bb582a70899bd520c53ca9c9d14a39c8aa1d3ab94c87910e294916284890e5d509bc1e4fa275422749693a275434343ad5aa1224f0b54bc256eef0839be761f4348953f94c10560a94da5482a5aae13c882ae45a8535cc44fee7054c04d20b2a90c13a9090eac1829b49d529be4e2d4274b591875739e4073a7509779d56a06d6a8e74e965526f43a3c3fc3b532913858a37443bb427b9c46a9d720a143bbc23c43a7497779e2d53056a0779a5429125c0fee150843bbced4b94d6e01f522c5465e2d50b518a955b8dd0299e56a4abfd076ab840ba956283cb14e103cb85191c6869d6ab9d5e8305b9727f17281af8ed20ee139c385aa60ad424a957384450ac56082560aff6a82e8d5262852442c8ca4f1fdce7ab165e374e183abc15f4741c1eab53482d49582abdaaff70897b25dab7418b709d839aae10b954bb42e552152b96c843c7419d4b2320daaf12022540f31d4ab54356924aad5c209596c443853ab531420a8706762c74a25ab054a03ab86230d0958ca94b507f21d4a1fd2a3b49d3c96aa95cb9d1e41c8523c649ce0dd3390e954c87f91c1c2675098ae725daa24af110ea10a1709721e50f231da6294a0a193b84a56ab9d1ea9107969090a923ae12e62279478a123c43870a3d42796aad423d6a23d422d420a795099c8e23ac9047a54f23692243a85061095a9f432a8442484a1c629e6be0b582c265e834baddde4b0ed5b862bc6423c64e8986ebd49790eed1c2384974c982e707aa85c20f2c976adc6e8212ff5ba85c2b541890ad4b70c152b640cea997a0e14ab512582aa5aaf11525286caa5e218ac11c20ce8d5caa60aed1c240480b85521e442b648708d8296aa9265720a96c92c25b250e2c125c1480972355c28752b9d1e35449dce3560a11582b554244b840ea5344876a744e84b2e819ebee7285c2d547a1c3c8475c24b1f51e10e8f0e147a841068747a0f2d0e13e9069d6aad4978f24bcfa2841750550bd40c54cc8505afb849629a88c842d642e11f4152d570c15fe2127d11d64a645aaa40f28323daa23c835aa850eb708ac4c874c9095b821e5e9941cb7089cbd3a5b9f4a60ce871da39d3a4456aa92651eb97786299c6296ae111362876aa4b570c1d2f0ff62b044786d62882b1582a51ba1ba79415e220a3c9c41ff053aaa5da0dd2d5eb073fdc210a9777ae54e5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block306 : Impossible (0x200000188000000000020000000000000, 0x2020002a228262222220002000000000000000) :=
  checkBlock 10 10 18 0x8fc2449cde0cea9769cea50415db1f2d88773ae43c64e8b94f89878c848e8794ac9c548539e50b1311da18f9709daaf3791307c9b50aaf285070711a1c2b50ed4763e2152e05b96a3c8999d06b91cd4e0ed92cb46e83b64b1f5c99c2150e6f25d523241135abe4ea44d92850855387cb74ce10a9583a0d5efd07699c2850e10e70c151f1d8f8424792cc7444dde3c6129137848d0d2e224415de73a44830299bc8f509e42a5e273c256a25216b2990895939bc7e9f250c4a602c549dcf1347d5ed504bc7d077888ebc5051e282c7d0750dda0b58ea94469051f2af2858a23339a3a4e0d54760347a1c4dcec10e770952226a9089d0602a77ea0e17252bc4f5053c7dfae139d1e284078d0e3e47a1ce18eaa4a56a8e711a70a143fde2235c223446bf4235fae13b572a72840e71d4682850e7f8e71d245aa839051ba64bf5c2172fd02e51b1d788e16491d05b8eb75ab1f039b763b0776aa4ce107768ed1c20f17f99cc946892fd5ca9c08d07539a3d137eb854e23daab50475faf1398ed5c889a0e448cc414ea648d28520e8f0b53a9397fb55c2a93c84058ae7374e104a91dba092bb5527ab74c50953e63e98b850b0703383cc755238bc447632485c247552dd4a96a042c443c99d8ae73d6261f270b74ed062bd65e7cbc60ed55780a14395ea93f63e1fb1f475ea7fbc4474469fa1aa2248d92821e833d14f2f3ac7552f14163e83bb42949c88e9e4414f34757942c50b57ca234389b9d834b1923755e0dd84aa464841cbdbaaf8382d592ef3b40e15ca9d0654bf43bd4f0715201bdfae15a9d54e7925e0a1a0dfadd5382a5dac93c4325da7c9c2dd83abd0a0b95aa9c1c2b56ec2416aa92c8b50955487792d6ae1070ad552b93c837852c94ca53bbd0784c7470919232b953a0d1e226838977786ea3cf284c741e2779de5a4ba4444dc211e83245de2444788f54b84f2849e2b51fa18a910ed7e9c23c4e15a9228383abdaa0d58e90607157a0e0ef1365833b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block307 : Impossible (0x200000188000000000000000000000000, 0x2020002a228262222220002020000000000000) :=
  checkBlock 9 10 16 0xdd16e1e5c22469d5c84eb844c53ab989c1c08754c963a08754c74f51258eae5ba08296afd5c9bb1d16b017086ebd4f1384285ea1033917331709e60e8f04bd7252bb4f5a787ebd424afd5c94aed091a0afda7b863e1e247e028f1820eaed22ef509998b84f30739811b1f7eb86267fa9c4bdba22ab51191eb17354ff70add063e52f16a284ff1d02eae53a52ab6374709db1d1325bb252a1fab9899dc385926e8f13b4384d97aa856e374e103d52a8f44dc29d5a8ed3742d5c26e8814c5da192ed3765e791da78a555e838382d49682d64279a0c751e8396e3b20e2d42432d3982a4b5908ecf31d47c8c5a83c91c368b584a1d6e970ff42848cb5da628849f41c27996b14489111fef13cb554221c0e13cb566621c7721270ccd6ea15aa0dde0b5398fa4256e3b4dd5c8ec908e15a8996ea9c0a9a5964f2043a8489a7ab56a972143211aa424ea875b8ec50878c85522e45a9aaa9284508d554972872ca3dde0b91fae15aa3cc106e9e5327553c743d4ed2331d838f1142791da628870f13cb54c550bbd6e13afd11d89b84f12120d543a3d3a50bbd6a1832f23c4b47970897769bab953a0c0794eae4b7838b90a54cb84dd53889a9c41a146e821cca9d5ca642e4a19085aa0cb92850eb777b24b73b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block308 : Impossible (0x200000118800000000000000000000000, 0x2a2282e2222220000000000000000000) :=
  checkBlock 9 9 17 0xb139c5daef501fe3e618488cbe4ef57b7429cf20f2b15cbb40faaf5c846bb562fd050962f53e858b5c3f62e4a636af4e83e435abdea91046bd5fab138ba4918876ea2a1ba405cf1110b77a74272f56e9cf1b5287a9faef39c08796c5dea4eba43cbb5621fae93bce71fa41c89749297788bb75ce0f55893ae93bc6eb9c771b1ba7386ea36e78c8ed0e9589728dc5cdd7e883bb5051dae7779ac14aef8d844bb5fb0b57a1407f4eae5da74880a95ce15e1e2a5779d3290ef57bb44380ea7f3bdda9d5c94a5b9d8768f1172ed77c7414eed7e814a578392ddf230b9769d2172ed3a5fa0755ca75df2f0ea455015294257b9e56172fd0454da9d4155ee93740feaf8ab9e360369232d52814b1196b75059d88da955eef10d080c74a7275294207d8ed0d5ee735c0eb1512598b753a092a15129199421686215131529d5eed85a6444dce09ae909194bbe0e11d94bbcd73d52e1ea6bba443b9ca64c843c7d0b0878fa16245aef512741dae0e27d848849f46b9787d2126b85bc406b9686b4ec4496bc65206b4e966021429192e16ef0fe13b0177927216ef12785c6d32e75281d26d94c1cf93751508ab76367f246ef0f17ca2b0b0da3f47e9e4f18e90a3bd2210e6d3c43a4da6ea44e242cfa99076bbe763a5f223e6336876bbce73f5ba06e984571b0fd3bdba839acfa48c76be47494cdd0fa8541a740faf91fdba4ec6b12f35c2de21ac3f8e2997386b041ce66b1f677291cf011238dc2ddea557842cb4123a2ca53a0af35a7602829ea3d5faef09745676215ea083258d66d07f3be770757bb40e26da284b53a8acee0e0a29b62a1b53b3b6b9eae90c606336abe2a4494a2331521213b01778fea543b9d62d5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block309 : Impossible (0x200000118008800000000000000000000, 0x2a2282e2a22220000000000000000000) :=
  checkBlock 6 8 11 0xe10830e17e9e505549ec8582a5c2793da643d83860e1db3b369ed52488979947505cc7dfa1527b76c1532dd0d63d4ef3c4f60369ee0aef4ca9420a797e81bcd679224709edd2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block310 : Impossible (0x200000118008000020000000000000000, 0x2a2282e2a22a20000000000000000000) :=
  checkBlock 10 9 20 0x42bb4215fae90ef13a5aba4b11de3bd62716a9270e15a9db3107ec65d2ef42c1c3b41b61a10e43749c3159b81b5d2215db313be0eb7083c55ba0e14e96a537483a4925309d3f4dd889c33b10574cbc6eb9d0a09138ba41df299dc1c4450e82b75aa0b13ebd406d74c4512b53556e1bae7078b5552153157ecbc2772977874bf65f071620e95acc4ef36adc972b0613e874883ba5da7aac50a194455ce58a153a3b41fb138a849e730776ba5f20e222eb17e870ba477ac5da85045dfa8574ad51212f8aa0f133b476c15ba202dd082be56a4e8274fe7e9c26d225da3d60e778b138ba4838f91f218ca6454e2610e98ac44da1b476aa47d275bad50513783d5ba7096454bb4f2829621f2511ba49dda790ed839f2b13e8d51aab5070a44db153f422f377e9de3e4c288ac49d0454c2b138438522891466e13730cee0eed74a141f305030cddda77ac4c6b71d848bb476c144e8e13743553a54bb4f2252d52d562590d57382a66eb7769013b5bb0d11783807f9c9b5f3370f5429ab077692f0f520b193f4e136cdc464fd384db078aba4971b0fd7c9522e4548a936b5435d721dedd6a9d29d33882aa458952d50b1369ba7d1d4e21cf2b35c0ed5898e2e549c3070ef1db07384b53193c67073bbdda5a877ad4b17ea24385ce22ef51c2e78a83ea74e1809de3848dbbddadd429ac7e882ad5d278911152d53a5ce1ce769c30d2c41627d3896a22ab570ba66e1295aba46b2c458c8c1db3b7e8dd54cbc5881b652b51f5d2b783858b54fd6b836cdc3d4eb07075309d22141f68f0558a82ef026ad5d27e81b56ae98389d77883c364606b42a75cee127835d62851b42a473bbcd69d0f53b50a1aaef2c4e94eca44366e6bc141ae7942a0a1de9d7396ee13389108582bf4415ba1ad05769cea91050654e84d5a8369860ee98a84ecddda10a9d73b84de7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block311 : Impossible (0x200000118008000000000000000000000, 0x2a2282e2a22a20020000000000000000) :=
  checkBlock 9 9 16 0x1bc3b6627b2261aab1769ea74c6c3b4275ba78b5438ba6961aaa514346dcf191bafd898809da23aed7e9be0e6b11b7681baed8d98c2c672216829449e7b076ce4f68d94c3b60e479b858820a6d5895c4f3d94e463a4247218dbb51d3743d87b294923a9bad505a8ecda3daddceef0791adaa7e81627b9188ed57783e60a58b55077a81bcf6d545c3791f3dbe5d2d701d2e1158e3178d83896f2f48cf60ed70d2c70ba45abf4374e74288aba5fb130dd0ed58bf4de2429170c1cd60b53d6574d111958215da6ecec264b1428b15293ca394cf62d61737093ac45b885589eca72313216f013a56a1d410b23c966285769bae777870ba44286b83932a53f5ae8922a1e5c2788709ec4eac5da0f90dda3b850b1b044696856ec4cd62365310513a76c8ca6359ec888b1768fd5a9ea8907aac66e5ac1c9190576a66dd7793706b70a75aeb9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block312 : Impossible (0x200800118000000000000000000000000, 0x2a2282e2a2a220000000000000000000) :=
  checkBlock 9 10 18 0x46c6e88dbd5da375fa7120a1da9503b676474a9ce0e7e9ec768dd1eb13415c241d226b83b636691ba4edda3d4ed83a22e121cd74aa140f24b9d824b2d3754a70c14d785876a0ae121cd7418dd2454e19c8391b6ea0ae1036cb4eea5216d74aa6409d4b9ac25cd6ed9d88fc14f60d691294d7858dd11335a4441d2212243cbddaf535d0610e9d0918da16675091f107374e643bd433b5c35e461e29985848dae6d94a952ad51da7e883bf50513b3cbd5093e86ab9c7e89d4287910a97275ab3b09d4289d7487910a97275ab2b438414967b1ea8510b8e81ee86614e83ea76027ab554a12b82c441f4f2368858a57ac755207d949ec0f72325e52e94eb55aeb11ce1c31f2c6568d895a171f1ea70c0483883bd487589e4122f5858e1296031b4291f20a07d4ea5d0f1d07e9f513130898584ad0e9d809e2a56aad41c2dd4065a25b0b7a86e9e4202b59686b6e93a85888a52c44052996a146712a21562254e60ee9529c7a9dab19d9ee0e20b1f07b919ba243234296a9d13b4696aa710507b3ec8d07429eab17e8dd1116e882cb5e2a53f425dfa10add3f6261ba852950e9d4cae45c85cbd4d50faed4b82e60ab13d87a823aa4f7373b82d809570bb55269244f6470f258a5d063b4b509554bd48f9da4760a3c9d2e104abb5c24885cbb45cc15627b0b9385da3554216af510ab958c1c475321c2991db052d4e92c5061097a9f5425ca5c963b4d52d4225da8590b3b9e43e86aa849e4dd2e0ed95a5c7b2386ac2cef051dae93982d63ab10fa142d52c506970fa50876c75094196c25c96889720fa4b152e12e4f22c41f56a9784cad0e414212f594c1c82821a12f594a5c20b0958cac12ef594c6e26b7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block313 : Impossible (0x200000118000000008000000000000000, 0x2aa282e2a2a220000000000000000000) :=
  checkBlock 8 10 15 0x12aed5c858bb4fd95cbc17279769c2254f6b71110913cbb56f2706aac4b7769c22d4b1748e1ad94b07cb54fd1f2b79bc9e167705c9e5da1157acbc16ae98a821562f52dcb976c6e6e0b142c6c58a5c264f258d3c7682a4eaf52e4b72f83876aa4b90e19484cbb4b14b858ba4e18aadc0e15aba4e78a83eac49111ae108aadd624eae5db1b046deaed3856e086aa5ea12a4ec5572ed042bd552dd9785bae4e173cac4c874a156a22a2373b74bd4b95882c5727abb4e905aca5c22543eac4e976d8c4a85cac5da748d5162ed97ced6f07258ed0ed5b96a2c52f07058adce77685b90d58a9eed162e983c6ca39ce0e976962b783858874962b7769cf5f4bcae4e830753c842daa7910a28ea56aa55ea20c839296aa55e20f33b08520ea99da16d5098a54da01460a95368fb2d428a3b55174eba56222a8708bc7d32f13e572d7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block314 : Impossible (0x200000118000000000000000000000000, 0x2aa282e2a2a220008000000000000000) :=
  checkBlock 10 10 16 0x3b8774383bba56a5cc4c275d20792751ae95a952152f15287ea7693bb57307076a65521c43f4f28d12edd3c57252a9c538d51aa41c3ba5d2252ca50b14ab11ce1ba8342a0e76ae4a7468f511574ad4203374ad07769ea78ae5fa076cad272d93b3bc1d6e4f00959dc55c337418791c21adda1ce2e958389d214212d543880c1d0b4552af51073552af16b843a0add2143763a41cfd70bd444daae70d78b8fd24f177088373c0446dc21e4f5838839ad1b8b9ceeda7884c5c8bc04a742c41ca594bc421d06e701ae0e6a9a5ea2370d1ad22ed9783e842aa4429f47383843cbdaa1e43cc5c4ad52828a585b55aef52264243190e52c4daae703e5fb1b428fd3553a1ac1c6772f4391507d4488333a15ea1b407d3891b4796a143ea75aee95888507ec550b9d9ce1ce6b41c7942b84f122e10a7d8d93a3d493a44870f72f9487abf45387b4eb862ae912f94a1625f137487773b556a6f10505895e2f1314a5c8375fab92a6262a4b12e4a9b550f4b0a9769d21c2b52e50a6a85ca14962c4172e18da140fafd11ae15aba6262741c4e196ba454b550e9735874882cbc876ad2c76c2cee2849589750d07a5bd43552af108570ae40f24bd1daa46445d059691a8511a9d74ac5ae46c0fa9783adc2647c848a24f9769c2779bc2c042ae4a97e8674b06eae42e5dab17e9525b35a1c1fab11c2162f97e82e53afd29e2f4b35829e8e6b8d96f1310b3b84bb547ec5d0b7a84bb543f4d71720e1ddab2378889054ca4e2d54950b082a149d968f52762ee95888ba169d1177ea0ef15cb5c7e1272365af5035bf48d42ba444d1a0f6fd7086b097c4cd63b8f649d622266b53cb41c26b8990e9d74ad40d6677e8a74c87e889bf64af90f942a949929dba0f6454859dd3a4c89953bf50770ae49f1f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block315 : Impossible (0x200000508080000000000000000000000, 0x2a2282f2222220000000000000000000) :=
  checkBlock 9 9 17 0xe10fe579ec5089749c3f8f95f2b26e3fc41e3e225fee18d83a90e8985873bfc3fc1c8e84a512f18582466ee18dc7d5203ead4797e9fee13a4e7589dc11b7acde5e04374b843d65e97058a5e5f079d91b89884ba420a7b91b84245120e13cc8c9758b14ed06d70873c6d127cc4dfe070aa4dae91e30720e1ce087a3aa5d262c54963381848e9517482c4d832b062be4ff3681524b9bc5425890c74a9c4c8ec1739ea76c6c368c1053629e454ba5ce2c45aba47d838c50912e8a9749053842025970c6c6621cdcce7b57a0c608304e6f17a85b0f996ad5c2424e10183058fbc64a1c27b4ac74213157082d9b476b050e8354807d3dc2506e939c839120308f2839dcdd073db85620f141c1c5a859749ea20a4a430a54798eb05cf2b01d56ac178820b27959cdcf0b1ce0309b66e838280fb191c2799ba0d620613ea0c16652109859e4eae73c420d013c8eae15a9ed5e8f070a0e5a1231d384475222458a1e656255138dc1c48873c4c798d88785a241f522106796288718a79106ff3d65623e62c863697508a106da88bb0512e16a972265685a1c25b1595a37130830f191a54ea076a26564723a7739841a24974392b42d153b51b48bfc25b0725d4204acb677291130b78850a5e0af50898e85d255424b88ea2450a5c0cf0539c8e3e3a5050e944c8796cac73c6e2ae154891bfc8d841646797f9ea7d22a41c7b9583cced2b18a50c6d068087911525d53054663a1431b03bad4e78d9423b10a89348454dab539c83112793eb8419d065a8f2142794ba1d621d240562548384972b4184191e6d5ac54478919072b46d6a78c1c475522441ce4b54a3cf22c454ba48ab1420a411e4da0ca791f4a95898a8f419ed5eef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block316 : Impossible (0x200080508040000000000000000000000, 0x2a2282f22a2220000000000000000000) :=
  checkBlock 8 9 16 0x40513273795e7092f070c55ff1b3bc4c1baaf085b04dd5794a43c764a0af3598ce1070a94e63840b21d4f35f8eb055f0b80870abc849c30b0af408e10793dabceb019b812180c747d3aabca50ea102af28457874a762a759b8591e602e195a3c203338aa4e0af8993b1508999c063a44d1d07535abc7907943a2425cdd4ea848a874c555e9394a12c8aa847570a3e561fe8995e28313226ff2bcea0ff9cc4cb1222e970c563641436abca5052ccd1e25a89376868709090f1d889e2ff047cf48daa62a1654a0b31d24475285bae185bbc15f016086ed0cfe2951a10193c744ce860d69d97cac10b397fa271b77824a8f57942c1224a501e51eaf21d824494a6e8446868714aaf7788da248088795b04a593c74043d0cd66ea464a08192a3e0309077c751112325a18dd8dbfe16bf (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block317 : Impossible (0x200000508040000000000000000000000, 0x2a2a82f22a2220000000000000000000) :=
  checkBlock 10 9 18 0x8f849ff1f40480c647fbf425f0914abf48a030b046cbcd624e7720e0a1ff191fd7e217011ba23e63234d6915290544c8ecbc44a3c244f695c7c1dc8f43a0b0b5483d9fc838f652c64244d60f6754786b5fc7c6e92b978fd91c047c81d63e7b3e51e2448ea957f0b578bf17e7d17eff21c2fcc647c9dafe268584bafdfea1089a02638ea9412f35ca4c62027d7e83a83a93442c057e6b1013e9fa8f85abd82f102a497158e821d431d12f4bc152208ccee16dd5288ec2c8f41c376161bb0b43aa50108e9f50144a0eb13c88fa2afd2168ac445091d22a58bfdfa809f42863a8991d80952910a18892780a963612e1fa8ace5baff106808833ca328703fdbb398aa4410f018ca953a2173748c1654a6e93b42e6e0591e4e70b4ee468f082c565648c416571536844e37156ea0c12e560eb154063614ab13587fc5424686a585afd5eef1151521bcf64ba0c57857cecf61ee020f2756ea3e6e1bb2b058c8e728ec0446d2e4164685890c2dba758f880c8e0e203192030712280c7ca18296fd3ac7d0185a1c46c1ad231fa3c141018dd3c35c7e8f137c843b7448c4c376660b61627d04eac4fa6d8dc5413a2ec6e2add89a0dfe3748c8a3c648392f1d58cec1399e9253a48c48e2add227074186ea748ac1d421521654b47115549625293a2955f2347cac1bc4f6028a9f4a191850c7c375525087d27563157fc6c2c4fa479371194e9f48f284829b62a057c64b32b4054a464488ea4751f3d1222453a09ea3cf31d54c84a16ec2ddee12462be527f8a98281b62a2155e58a3dc23e41393b984fae10f62351309089386363bcba47a848483bc250e22a7770aa43be268488abbd0e04549737479231de47c54fa610f9454864ba85c29d3a8979df153e4455de871058c91a11ea943c243d89e9a49d1f562ff04168e13b2983cecff8c91577abc2373b3f87b0f9a380f9259868e9d3ecec874781b68f1504ec5676f9578af08f91ca51583891c54416826d25dde1ec4ae46b17fb8506237270fe70a843860e385f2af12377a0e2fc82a5a70be5078d846a5d133bc899df2f35884a5c733fcaf3dc7c95821a85c215277a843e66ee18d89cb842eaa61206570a0c7d3bd5f15123778833bdc211a93ca490a2ae18389bc4c47e5a91c9c44cee839421f506e17c8832767fb847f3da7522e9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block318 : Impossible (0x200000508010000000000000000000000, 0x2a2282f22e2220000000000000000000) :=
  checkBlock 10 10 20 0x2740a9329e4892768f1d0ff909074ea8410b314972d3c8849214258a792152f0503cd0462bfd2e0b29d52afc48e569d88d90735abc871fa7d35cda12309d8883cbf49d47cec5aaf264d73d91d202d73fc529fe8f93b6bc652e1ea791077aa7425dfe7a84bc650efd509151237f95efd057c8cf28a8da8c81e53b1122afd2cc742750e5798a1237fa2657cadfa7aa0c0daaf2963614b2f35847646af2958b015f848e767b0339a5fe7a8fa28e8307b41c8d1557cac14741abc1b50e97a689ecac54a42af9181b4ce873fc4ad06af8ac740cb1d3d87d0ce6d214af8ab5e0aef12f0ef7fc8cee21a6941a0227448cf2ff0a59d896cbd0e10757cec873c8d20af91a0e7908f43cb5321e47e843bf4f24ebbcb31d0971de878e89d07934a641e5de38a1dfe1079d9b55e830977a94a06552c2d5f015fbb427435b5e2a13a8f01ee7323b3c6c2369c9ee4683cedde35c8fbbcfd1371ded73c857bbd1f0af77c743c93b77a12d785890bbcfd0a977c741e5de84b5e467b2260da67779fa226ff256ef41c560a18aef11f236ef91c0407acee6f0d3f8c5080b16366d275de831079d84ea0c7712114a9d3dcedde0909ed0684c3477891cee329d7fb5d2e0175eb2d475124b9e43f4ba1fa7a92c873ca7542e113a1532d0a2c555ebf11e10e9d5099e5644c1f4c20af8284155f15709b48925c105579b62a4b92e361ea8f0415530d8cabcf7373fc48e76ef07fc667650844ced0e276bf57848e6f1504ecedde4f5ff1970ce420af5428da4ec2267fcee3250a74853e8224da712748286d4b912a94384ecf643a3c2763282bbd0710591bfdc228f190e19d93b5fa0b151df0757cad061234eca4e13fc1029d2a62a20eaf3fcef3683862aaf061479de57a74f73b048d066d8482be766112b3783e9be469d9b62b05083c8cff54883428890389de8f1f1fc958f7093687fa467b1197f9de834ea5c3e81f65270c5495a5d3aa128610d36ca60e2151208f95c6646247197fafdaee90a508ab85fe6b8982850e18a6d285c315225de1f417e871f62611f2d2bdc3150e19688754a243693a5488d95f1511ea970a945794a70814a4b9b92ae14792f246ff22aaf11211342b148f2862ae111e11e6f70942a57799e56057c4cda4bce413a7d899fe21ae115e70bbcbf01db855e434e189889b848491394862c64e970abcff9cc54da3fd124bc6c5088abbca9438871523bd0e971f5237f889877c4d0536c555e2529d2bc2163615e6f21cc26d1528970cad0638415e4942913227154ea123842955f132fe966b1152962622a295de872655e09d52ce457c55c32b0a54ea4213a8f84c2e02e7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block319 : Impossible (0x200000508808000000000000000000000, 0x2a2282f22f2220000000000000000000) :=
  checkBlock 9 9 15 0xfe7798aed3c46283fca43fb14e2910f23f83fa75d2d70315ae63062be4e27f838315db1d0fed747d6c276320ed609f32f629de830ff8fa0210ac12958a09197b142458b0774823ac194b151973841c1dde14ac509162cbc62bfc978c583ba482891418c12951ee700f19db152a7383bbc972b0dd2b89d8e83fb76022047f1ba1014ea64fe711d273a4e1ba993f8dd7798a7d48882b7418b2973b05060ef4c9b4dd2943e6022649dbbc275f283ba52271254182e73bd07948c52560a831d83be02991328101ba9d7ccbce7295221cf414a9fc1ce7f4e87f74a1a1de20a534893a6d3058a8325c6c46c9623a474360e11174ceced101769aef9073b14ef969293fe3206b9c47e5d8383887196a33273f48cb15f26d01d5cf433887fbd5fa10776cec456868dbfddedd4e8e71ae8087d8c9ea6311f789fe20327739c4789da7f8404eb2773b146e880c9dce25247602e762a458213b1d35c45522809ae71029a1cb21151e9752280bbc1e271478fac5529ac46cae4348e9fee711b7fbbe2a07d769229906bcb5ea9d7c847c7439cca9135c2c880bc65e40430a1c7139d1e6b46c4a4ba3c522404998dbbd4a07947c9d1f08ca14414d675958958e87ea3d2f80bc43d4d611f47a663a1ae02ed0959645618b258d8496731d09e0a59c9ae572747b9d830b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block320 : Impossible (0x200000508008000000000000000000000, 0x2a2282f2af2220000000000000000000) :=
  checkBlock 10 9 18 0x18a25ac1255ea255d2d70d71d5321acd723d8a23e8f10b9580eb2b4ca3cf6ef91870a65f242cc5609e410991a3c963a41eafd4b58aa93d880bbd1f35c0f6c51f4d60731e92c614791f6bd2c7788599ced479af3703095273258f7235284892b839ac0c1949ac7b0c13587d3db168ed737899077c74ca175520fd4147595aa58a7b04060ec510542c8e11d3ac7d5262a54d6246952470104a92e4682b15ae0e305085a667a8098a951d42763a8f52afd10142bb44c9f51ec13cbc44054a405821b43d8e2a925449d320da54cac86c05c2a503f9d436aa4c518a384c29d085b84999bc8cf642c1b64a3acac1d4f63583a92723c2c82b14a995c758279478749ec41616a91518a84ae2a85c1552c52540da8f8c885a1d132553218b21255c2a511e27b1d09e9d0b2a911e27a9d70a0ac53d9e5dee707b91909202f11e2ff39c73c643abf4d646c7b059908913ca74a57783b637231c27388391973c4e02768978cc43a0f4b8f9ac8f823b2129bb6360cc08ed65fe473c9d476b9cd6ef4a81de7391d6c0ca597790104e9e5c2548a997c7c97c1e96079adccdce6b105549320db01065789d49287f1c6029d304265daa93c9ed1edd0962572f0a7053687d0e174b9c3884f3ea1b053d814cf2c503be533b7890136c1c1eafd3a8e77083cbbddadd4a84a60e389b4949ec4565226e0bb5583ca435cfaf99d8f97fba4081749c67612aef062cee2ae93684a60e4f11e6b9d2ef18aff3d87b27611f4774b5d1b41df2e1025c643a447c66560e18cba5138d9b62a12d778e3210c59cba423dde7501e49f4d35827bbc94a2a62cae420e32b1df192571574b84f6e707b73846dfaf54640ea7973b86561cf1b0797e8e26b8993b3b488a3635b860e23c39e56227158d83598c878c9644ee322231b1edda7977b753a20a20aef0eae71ce82ba6571520a415d2769c210e4b0e174a0b1b738ef83a466d1e21daf139ce13c88f22ae1748f54349b83cb15de70c8c39ce9959df15829ec385ea738e177820a43d9e56e73fc414f68d90eef8a830c1c1ec879dbbddadd5488489dc1dda7eb74d70979ad8a253478ca0a3f43cb152a40844e5a8520eed07ecbe563db1552f10f62020f23d62a540cec54a90ea99587b237378486299c9481752b3d629532b1298c905629531b89b9d8283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block321 : Impossible (0x200000d08001000000000000000000000, 0x2a2282f22fa220000000000000000000) :=
  checkBlock 8 8 12 0x4ac6ba3c7412b2d60894cb52ea121a13b7acb52e1124bd1c21d2ef53fd42e12467f812b2b256971fc8e3e23c4ee5b11070a865620d1e8fc8e2ae9067096c2e2247dd3234687494d2e0e123cde23e4685cac1e42ea1cb68925d42ef087a5812b1d9ecae46133ad9ac46cadfe08fa5a346f25c8491d11a8f1bd832b09e9de9595c8c25e5a2832d06b2db051e1132d77cee5223cef27b2b09196cec1833d12e5baf88f77c8c1138c9b69a183197ebfd8af1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block322 : Impossible (0x200000508001001000000000000000000, 0x2a228af22fa220000000000000000000) :=
  checkBlock 8 8 15 0x93c8c9380ae6d1d43aa852e2f8f803099dba898f91c977f878a24dd0f184c1cde6b2121ff237888dbfc32a5cd64387f9ec4bc6dd213b7893b6ecbc1da6f91a5ee9838424de7f9ac142e939e2a8fc6e2677018b4f9b9ee0a3592f042b9e2b1b1ae264386ea0e4bc6cfe19d1b2369eb1509070c5637137fa0c39c0da779194242e2b058e8a0b9dda384368bb0523e50a1dba1da6b0ee35c2c41862c75ce2254208744c7c3fc8e6b0d6a16ed44ce1c27b07b829d21d30776cec43907509053a58b2b1c28ea0b0b106076c1e7682a463b958e9174f63d41bd425d142878590c358e10833db9d4795839c146b21e1667968f5226385ba385425d0468db294b88aa16e16e9ac3b646314ed908e18aba636ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block323 : Impossible (0x200000508001000000000000000000000, 0x2a228af22fa221000000000000000000) :=
  checkBlock 10 9 19 0x8f91844ba5420a58d9dc7a85b4387ea85c26b6ec7c708285c2ff359cf13123ada261ff0b43844ceee728446e2add70bbc978870789bb2f3fe266f47cd61e4e10d6a508f9e5ba73a1c3983cbc5ea52b14384732e90ea17788711af110e0da877883c69a7b82bd41ad1aa510520b159690b22a9d9432d77a12e1478046bc52a50861285baf508785b863e07e73086a1282c7dbae121dfe6b062d34e6285ba448dd0dd82bfdea544378e6a1225c23d43d52a8718b13298e1050a0ee1199ea7321c225ba5096cd6ef10e235e20f16094a870e7057a8870e752a0e9501962aa573a0a50bbdc28f33cac4b8e720a3fe471f3b8e70e94683ba352a50c8d1577839e2a246958f9dc3f4f68abbc0e13d52a50bbccf2b3484ade2ff25c4a86f3c923338a1254d21ec4b90ba6bc5077a88920e20e953ca35c2ef39860a8416c978fbc418542770fd216f139d121057fd449d8abbd0e751ea708ff3c4374df07044d0e5b6094a1c24399dba0a53390ef1070a248733b752a4b8374e625d0ef112a6eb8421c21ceac12249778bfd431f358285ba1cca521de34b0a57f9ec295fe438ff91c2c1ff1f789c23fdcf131ba1eadd76c1cee1ce7902254b2f0a591c7de325065528796081954a60bc4a18f92330439d4a1e41b50ee73d5832b41cce95010f47a5ce41acc616d0ef18fa0e42c8fa0e6b769cedd4783cb9ca112e0ee9591bc44850b3ba64628b30512e3c5ba1baeda7bd44158a0973ad0c1d52a7b3c885a242865626616dd1414a9ecce25c4a5123dbc5050797892e3c60b4d41c4a8979d92182b75ea7310b08f85a3edd286462852e1643ca3c94a16a17387911573a466ec85130d6195ea2cc141749693a3c3d60aa107b73a0a6ea54d22842548e751ce1b60a90cb41ee4608f90b7482994951d6167913da084adba6b8599ce6e10da0da8f738fd50867216f111e50823ca1afcad1585b9d122852e0b2890a1959e4258c26d09e96ca133a55ba871ba3753212b85a1c11e672cb74f1378c54ba95df1d1ba246e70d68dbb6560dd8e83dc8d8b2b24639dda8ac6dde20e4b91c20f3b44c8eef1e2c5374257216ebb5ea0ef3d92f293fc8d882cdd1e7f87b0e7899d31b77c5411e8d4aa264f41b61290c143bcff8da126b8a9a5c2082c54ed979cf2b1152d92b358c14a8709bb474ea3c1c29d8a84bbb656ff1ba4791325a8292f19e2670c541ae8650b749795bbd0e83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block324 : Impossible (0x200000508000000000000000000000000, 0x2a2282f22fb220000000000000000000) :=
  checkBlock 9 11 17 0x78899c4d82ff0c1789ce13a3c5827d21dfe3e4c17a89d12e25cfa39bfc87959d48d8f562841ce6c53c8754e89d10e18b2b3993ac17387912f25a5c3a86b3e90e464fd398754bb05e31d12d1fef98598a093cbe367f7488dc4c62a242268d17652c17381eb1b94a0a7d20e9d2261ea78ca51583885bc51544975de9104eca4c59d87fa749107cc9cf24952282b06161232d048ca65a2eb1429862a5d82ff7881198aa74797c9133b09d46cadd2d710a4a494a353a6283b53a42a65ce25a851298892976a75157783181765285cb54284bc49d03ea75da0db2d78a64779132528cbbd3a399663a0ef36cac455df1b2160e30b789cf091de3bd0a7c82cbbcdd308f52832744ce20ef8d9dc8f4ca76020fe990d63fd330b4042751a3fa16f50f58580ff939ccda6e9c47f044e772942e5ac584bc41b4d618a434dd40616771c532e702c9428705923aa143c2c862641aca194bd4dd4563601ae5a5d7aca480a653aef488429232d0859ff393e4486ca9cca67643a7411993a0f2996bc5ae3143198aa10f96289db15fe10eff24616bf2560d67741d2e3141dcd23e8b31d03bb150b1ec048d5fbb44bcc60ed43a3c7710a12f89ca51a5090e6b33821e166b043a3e8e359bc97a5c3b51d3592ebf8088ccec17e5d949fe919c4256528d232234969197f9f2bf254da2327d4bb15aef10970e648afcd60b28f11e4b88f2fddac54cb9d82a5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block325 : Impossible (0x200010108080000000000000000000000, 0x2a2286f2222220000000000000000000) :=
  checkBlock 10 11 19 0x2ca3c10f3747a0e7fa0c1d22851e51d5f1525c15f157e85a87d18a8296a6d3f8174fe9557c55d2b1418b589823ab1504868305ace4fa0f2c52c5421e42d672b141a5dde24462c640b157c55d2779eab5838109aba5d2377a0f1d09712f07af9170f3074dd1e7f88e9b476c1c18b0958a5dde832dcec578fd0af41a02b139d1e0af62cb5de0b141a14b50a9418a92c5df0907ec156223d6a10a8316b2d73abe2a0f2062ba65ab19b9ce4b24633bfc3152a11162b9e2a2c48ca0aff12ae702d52ae95883a53194b15cf15258ceaf0e249c22ae749d2aaf0739a5525b418ea8f16a47519418b50aec53fdce12d2dad42be22c59182d5528e9ce4ccb410e83589430909608520c96c57384192d6aaf8abbcda18b0923a2541fc834ac7442906b1578f2b58382c612c5020d0aaf62b9d132b12724e1f313a3cde3e1633920b137f841410afd25ac52f3702c542f55aa33070534f55ac567262824e4b3f9b656ff0958ca0218a08562c650d259fcda448c5127094b9d8b15259b44aa26560dab583abd061377a9db0748c1155ac760f3b0694747a9192d496b183913271015885ac1d3793c7c1d5015a81f33741c96b5256e73f822a8492cba769446d41abd1e25aa10f2ed03ccb5320d248d626d474915084a56222729959231548444d231d73b142471d5884bc749587d4bcf51f62857c1c9780841abcff0e77f897106a98ec4c25885579feb18aad5df1b1060e94a9ea1de3d52a3aa0c9776c14e70837f8404ba951e51eb55485484260b3b77846e0b2b7fa0c3bd061de8362a5c08dcc4ae837f8fe07c9e51b2e8958392c46cb24551f308e67d47ad5620244a68973bbc738809e4755aa3c224f21221b4f2c57f836ad60e24282963373bc244899eb14ce0fd3c902b52e4a947a0d5e7b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block326 : Impossible (0x200110108000000000000000000000000, 0x2a2286f22a2220000000000000000000) :=
  checkBlock 10 9 20 0x41a648d08d34a142352e911fa769de1faed4a88ba7411b1de8329cf6757688335d3b234b9150ef8a83ac36829d3d447dfa41dea8d508971061ac8aa0d2a4895c7783fdda8308f4188f39a565620d227b0973583aa5450bbe562852212d95923237694e8d828958874ec55cea90428479962a7b3e53a0919dc541233b9b9fe7b3e58a0838aaa4768838aa548a820cdb1548b160a20c23c8d91b779f295a0c918aa747c8f98a93d8b89ece4889f3478d84e89d96a0a499592b0da1f2714ea0d1e2527b09d96c45052b68da571577b15ceaf1da6288f738fd50889b9c46b14ed8d8739f4415fa8d11e3150548d1a11e9d082bbcdac518a497388d10e9d5099e56057984a92149d8a84eabdf3370e77f95e7787ca9d1e339ac0516466d226bf3b04e98b151f2e7414da44abc0b26d8a8549198a944f9479050f542be55e4b9ba271b246226e796823cfa2365d57cee321754225c91a55fa10a977691b11aef2bc1f62a76a158b3923213a50c643be2657c162a4484155e04293b478c9431547cdc4260a62bbd079d88284260aa92751f370ce4ebbe4641421305314f7237f81b53b1508aa54db0502bc966d8ab15cf2b418277194190725d0a1de48c578fe478af42cee32830b612e6d23c652590e3ea862a9d11e4ad51286120e23d9b49ba57092152b050974280ca2ec54f99ba853a54bd5aeb10ef578ef3e873aa446d1ab14a42c60a8abbd1e14e97029a84fa22f3d8481ec968f3bc10e5d73a853b150629e48f21cd645425cef1f23e3622aa195c1425cf92932b1fe9ece63e2631b3e62afd3a8af047ceca19bac457236ef03f67695579df070274973b9b8fd7f85d2155ef9077d0cd6115af81762a62be55f3744e3604dd3af5285f32915ec54543e55e1f2af3bd8a15f378aac672253413144ea351512d0fe57c54ba15f0524f2d42ac6566d1fe11577ce47f8d83a87ad1dff1b3bd0a97082cdcfa082c8ebf3b22b0708a9853b1712b9d806182cde573b589f51e4c4a0cac46c2335b30a762b071f21119bcb50a8388dcdc45673074ec5d5e16c8dbd4fd06f5891957884ac4aec51fa2155ea77f9ed0612377cac8f9df1b0106afa6976764e846cddeb0720e47caf35822a6f2e9f4086a12ea74af8dbe442422aef738ea46c6cfa9707ac1cd647cee20e9d0f54ebfc314d21853a4288293cbaaf419ed22b5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block327 : Impossible (0x240010108000000000000000000000000, 0x2a3286f22a2220000000000000000000) :=
  checkBlock 9 9 16 0xa7429e41d66219c753ca3695046a9cf2079328ea9d4ca5c247557687f9ed4e076a0cf68acdd1e2631589806b33a34ee3c873539d63f05095c6c41a569d8a91748e021fea707fa762a839db74235fe11b8b96c8990e6b9fc4e4d7a5bfe2a0956e9ad1b10e8935e3e0dd35c7ca1b5c1acdd8f8dd539af3d0ee53c16163740954399cd785a741ae6742d1b4752b151153691a2364ae166735d2b3d02168d36cf6566ec151ea1047a0d527c84accea94a82a53af50869fd06854b81f62a9d2340ce774ca5542141456374f3fc08f7ca363f1d10607fa0d0a7b1b5320f6832628d13133a555250cae0ab106720d0a276a94a844e368335c1eb2d3d891a7602429af1f3fd2e23c25cf2851da08f95c8d154a90aa9264988958e820d0a4a91b3145656b182848ea27b11f358399649ea0aff53cac2a48da147d11e7fa762a836eae4538549d42a5625ca0e561ec8aae5ae26f0b47c1be57231066bc552a7689512b4194e2733b20f2b1ee424dd2b82c541ac4c9ecea48e571f0f60f68f08f8dc5e7b016eabc0fa4055f374180b941cf5fe791020379ce7a5920cf2af5389d1fc58abc3c96301838b907957a9c57c743995f0109d3e94e3995e758f84ba0d010754acd609758d1c3fc05071b080ae5524182bcad070eb0120d4e791015c83d87b829d458c054e0b990c550141abd0a1730712d46d521bd4e4ec9bc2c8d49d720b13c9cc30a2ab98e9ba590f23e48f9e53a13d3c9ed4e3e47915e3cce5ba7500df2b9b9ee7a1525cd3c10e499c9f29d0591dabe2a83091c5c83abe822e42e54e4760e791233dcf414791ce4f2b124821d5f3909c9ee969e9ba793ac051eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block328 : Impossible (0xa00010108000000000000000000000000, 0x6a3286f22a2220000000000000000000) :=
  checkBlock 7 9 13 0x2c6568f1df191297c82453a3c9bc45636853bc58858a762a8f7aad41531323a8f8a84cc7446d1d57a55dadd09cd2d6a04e51f0147d5e899e5ba1628ea424744a602b14851e0f28d42ad45493390a3add7a80eb01476720af4ed53394ad2ddb17101589de2d44056ab102bcf73990932139909e562ef6281ed5ef96ea1a1bc29cdea92e4af11e15339445ba9504aa763a80ac5db23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block329 : Impossible (0x10200010108000000000000000000000000, 0x86a3286f22a2220000000000000000000) :=
  checkBlock 9 7 15 0x12b3dad50d08d5282d55e84cacd73d853ad58a8ac145c96a0af8a81ed06795acc4848835acad4e89b744165611b4194ea9095c14f620c2a6432b46a3c41abe463761620b0d4ae4e08f4e83da3c3da9d5edd8bbb404aa158aaf1ba10f0d41552508434ea8aa744853ac5096b151522add90a0a8557cad0620a831297fae4b58983693ac52d44b6022758a5aa940eab985b7415f013d8a3abca3c56361ba7524f0185cdc48e1a4054a8284b553315c98a0755c952a55a8329643161a830316470d4e96a529245a8b59884768f212d64608928a95052d62a7557cad1ee7080c6e2a7682be52c50af95c5415ec591bb47385ccae1676b76423762615f15828374d60972337506315ae8d0dd9e8dd76c744145ab14ed46a3a1273aabca92d4415153aa95cf2b0dd8e893a351d91816b3d57b144ac55cf1b02258aaf2a5ce5a85ca75ba07562abca7388b515ee71bc2d62a769ba87054b9e2a769ba95095b9cb53a9af2152c2d1e20a8ab9c475da46e2add1156e83ab74974eae4c523608f52c55ce0a573cae0aa94c92d11a3a895b7423642a54286e9db39475014eae409552b9e2a0429e49546c8dda3b423e5a84cae0aa909d629ba374f20658aa74a509d8a9da52b764222add314ed82abcf6ef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block330 : Impossible (0x200010108000000000000000000000000, 0x1086a3286f22a2220000000000000000000) :=
  checkBlock 10 11 17 0x58ad48d25a95c14dd0b9278b12e52e57be4829ba5496a4164e25ab557c2c234978287c92b4b415baff20a22ab54163e7386ec5505048c55baa931473ac5ff1312725680d3c35a455220af53b47aa7624f477c9f56225cdd06989ad44560a4aaa41a4a92e434b147d9b84152e0c59b9f5f34745e9eb13f8ed414dd07aad41acda6eaa62a6287395262873a76731541563137f889095739eb151157c8f928f0d73b14ed18a4b56b01112414dd7f88ab150d414dd73cad5e8307b418b580844aa4a51ea76abc6e848b743dabddb390ed7fcae420ea9d095b9e2aa918a097a0bfe2ab589895b9c153398a92176a0c22ac591c0562ef16206eaa4b99cc55fe0c558be412edd9c922ff8f81ee6eed0dd8aa0aff0ff89ae43b69e06942a5c2158af93f841656c5274ed7fac5060a94ab746ea947f82148edd5797213173aa6260fa9d58c543e89742b15de9904ae0a855294228485a956a20ab17688d11d8287d6283d5f2834050ab12848e85ca0d018b820e0b4720a1019b9f5631747df2b5a79291018b845dea91a9480b76bf37050a94dd7ac7c0e252d7e460958ec2cc573bbc0b152c143d422a7d5898b059bbe68e7687cbd5390f95ac062f4f258f51ea16a4b51522af558be507371061daa92d6425882a616dd0ddabd063aef9d8295de591da83404528a54a852aa60ab9080cb54a1066d4a9f247d2b82ad415305738893e63a10aa510b96a3af980842b15050c53d4fa4066ef941ac64e18af907aa0e6e95c141acda1654a4dc9bc5cf60f620e0a40563377c84066f0b1620f24b299072377ad4475da8083dbb445cf3019b8f58f83dc8c57ddb1d77b7441841b14a5869ba105868ac274c58ca0c106c537633399b8b5314dd0b50ea95ad86ec86be2264f1d778a50f6b5414121af9ee3a8294ac50da4653a5a83296a958ea0b1595b9d5e8f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block331 : Impossible (0x200080108800000000000000000000000, 0x2a2386f2222220000000000000000000) :=
  checkBlock 10 9 16 0xa5023df29d5c9621d501529fc23b3152962c50754064e294294ea80c9d722c4456329d14a714387cc9cdd22a71044d349d27b155e047a0d8a5aabca12128ace5d2082a963287062c7686ff11d466860bd1eaf14a2bc82a958a14b054061211a76a74d920a4eb145284ebe58b1903aa3d3b018ec9d823743a5222941da7392b063a8d20208f39b049d528e97f845e4a74ce4122c192c7414b334bd1e4bd830157b16966b0b921c1c54a5c852c4c8788a653a7481e56260bfc222996e982b9098bb5320fac560a9421d0a1728324487609ae862267fa741ad8aaf09d8989d778a56295e0ffa19c427562ef2da64284f24e8b51298aa62c557ba40b94e94a6b20d1a20a91091508911fe8e8f247579ac488a51adfe4748ecf511579bd8ac19784764a0895ac465a08cc94d72721d3a20a71069465013993ac560a942d5120b588cb43b6b69d5288d0ed38a94b560ae424f05274e212fa2a3b1511540496a53f81b49e830b58e839ad622749824b0c125874c1511223431780f3251d6031d4a505279ad8aaf47cac10a48a964e7f8dd1da07748a953aff2be862d4274ea80a942953a3c86ca74791c4ea16a89296028714a10595c9c50e1a76c74ea16a8929602af4784389d2bceb4340421cf25287fa953a57a649189d528b548c6ca750e8483586b52a2b5f08940cdd5e8f8884963a49522a10629d67218b258e843c9e02a50ed7f8b93763a035bfe4b390c55296a359bb1d3a82056a6ec25234322e23a80c94379393a93282cac20a855281d5da5a9ad3ab91f64e3b41053aa964f2b424254da3c8d94e9ba2d4a131c742d473014381ae4e1ae56750c618aed3cc746296a3140c57694a4f9c8c5296572735c055e8f60c2c4462a09d57c56524343eb14a5375322c4a122a62a960a0f9609d2b50dd86ae424f0b869ba3058aa50376b68f258315f3253bcdd35abc0faff50860a757241460b154a2946e905629de6b57cacea4352b0f95c882c2d4b2706e96442cea3492cfe1f2792758aaf0ef528b918af94e83ea848590b4e98aa52bcea99057c264a274a5468a1294af62b063a222dd18a0c57cce4fa41572b11055889d1ba0ea8f0766f4e9fc3a53aef8a823a9d7ca1a8f22a22af94462e13958a147ca765282ba44a90ac162abd060d70b115829baaf22a20b294554216af91f30557ba406b46ca5153156a1b3372169d2d44de0ac55084660b0b3154a20b0b4a44de0ac557b0437438885c34f90c592bfd133ba9424add8aa16af15a65231b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block332 : Impossible (0x200880108000000000000000000000000, 0x2a2386f2a22220000000000000000000) :=
  checkBlock 10 11 18 0xed58ce49116276abc10552c4523a782763a8f2422458ab70ed41ba476862d3d07235783b62aaf1fe45474b155e82adeb67b13a25a4ec9d4a1e282c742034352c9d5e047c75139ea1c9108741852c858aff090c15fe3eac43753a47ae412747a94953755f254c83155305374b520a22a8f768ff5888aa3d6a8710a23d521628f4e96a96a948289d2d52e0894a94aed2d505249ba11d3b5b254a94769e448e3a76a74eab916a0f6a962a528a896c9c9ec76024c5baaf8881b67ac5242ed20a485da8718a20aff76a44274ed438fab1024553056293a58ad42269d8a8915a892c44446aa78ca40b588cc4930562abdd225e4b12e0e73176ae419c20a973ca2b2f25c4c3d858ba50562898cbdda12182b14d907b9091292bb4f2ff22a0eb0122b055a91d11588822315419b652e905aa2b31368f70562abd6f2b090a95058484ec744054b09212b1438b516a22ab5254a5999019bc2531578670ed1d91d47abd3225b2b25ab92bc4a84e9d5724855e039aa6425114a4eae43aa468712d80abd1e19c47a1c52ae476abd331d14a2a4e62955e0dda39d40af2d6be759e83aa94a914aaf21e871d47c244c5b26e86ca131d4e6860b98eb6656ff889051155ac24b92563b5722a444a2ab5849cc62a0a03b5a9cd1e2c50520b099babc213213a82663ad96284cc74a6933334addaff5bc2c4756a25f1d4885ac742125d5491e755290923a11d3aa95b2dd2620b73aaa63aed4a572212a51d2c50e9162a55484e9d458a64915cbb64e4548a824532b762b645a888ae5b2dd050ac4fae9898ed1ba0c554ca5db2b01e5da6ea655222ab503ccf5328abb56f1d0ed285063a56a22b090834292e3c91558bb56e7d0dd899d23a56a0974cbb4b55ba440de89076a663a775496aa51322641d622d96e84ea642556f1d295da5aae5fe0952c51e4456b152942bea5a1c7412b949329d8a91104e6a71541ca58ae9074c552a3a55209d12d1f373fcb91458893148e427516215274ac62a1d3154c4da50cf644a0e720f27b2948a912e9488c5131a1c842ea4650d325ba563aed11d4ad2a898494f21331d4ad9c2a67250e3b2176b755f1b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block333 : Impossible (0x200080108000000800000000000000000, 0x2aa386f2a22220000000000000000000) :=
  checkBlock 10 12 17 0x2d4b123a8b82d67a9d60ae43b67a58c6c1e223a7560a94d6152b908d5c98245cba1d52aa53d858ce45a880a552160c74a384ca94b50c1529d63a80ae41d582263255a824aa535c75bb09859cc13a3b5625a91949d835b358a5c950d3743760213a4249d5ac9427a6d5296ac12a63b5f85a1c6e89ed349d628e250423ac527c9d8237486888b0602c5a58609ba9522eb10f231412b5fa0bb4b1418ec1dac131852c744288960bb465629ba6b8d82064b010755a9256288d93c6718a6b52892a94c52d416a5298a6bb6c05831d0f18e89ea431d8085cc761b47060c75da848c180c5e16494b52942d66229476b14b70b55b8c539c764a3883c9fdba751ba5b98a54a0c2d56e628c114a712744eb14d610d4e8ed62d34b505bad4c58eb043a96add3cc04f6af10e22ea50632583cb74a529a86af8d81da872c6b6af11152c26160a51ce12b52dc14a4b86ae42762a628c53c97241485ae56a455baaf1723154a294e64946287998d2d5e29474c9c14e42091cf64aed3cabe3644414b0d93cf617393a8a91da1da9d74abc49d6248c86a0b275c8212f94453b150e94e9822555204b589d254944549ec49d0ac19cbb4748e9769627c858ce6626089cd350593b155f1b418a90496b64b5c81f34b3768a849e55e7b15e365829194a092abd02b584c2e033724a020cdac182a54b5548c10c13990e284ea95021cce954065e10f018889d46d6a254859d42d4f70506c9d4314d7019088cc2cc5828a910b368fa994a9cc415528760c740d985a74b22029d5a98a2d42c64a9d4c6224145484ed7d62591d6363b41534faca1c0a301368e69524a47602235db210a9768a96288d0e2590b2a124a0a3256292a753996b0560c9d4a11182aa44695221e5f2307576a240feed9291b6c892ac4874e9231db1b54892d6c54a1c33a029903f99db22a5da85c14b613b25058a164b0546880a1d0512386a751b5aa94234788875496a46c754a10b5496e5ac740e6a9b38ea5b96a8d828b710e9d26420b2728839c15524151aa576b05722a48596e1b4e31506d989720e7290239469b0b8eb0407da69d4f624ab14a454c762a9d03fc76020b192c2d151d60a06d8c873939c4254ea339fc8687382a02a932a94274f6369824b488898c44b141ba51d1822c481928455627d5bc04a221447582428f3010a592bc4ea0f295060d3cd23ea0c06b36b050727115548398f5831d82b1440527928793aa0a4741731d9e9d4828446031d414eac1105ae882b047f93c96161023cc1430653012224748e9e4899288eb060275628474f27512d28a3a23b213ac04e908ec94eb055bad55f2b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block334 : Impossible (0x200080108000000000000000000000000, 0x2aa386f2a22220800000000000000000) :=
  checkBlock 9 11 18 0x3048b9177693a94ba55e0b112ab73f92c3fae52720a16274a743a53b094c62a0b13fa14256aab715222ab15ba0a20aa93d9130d09d30682829150b17ca624a9b4fe10b1530552e976858be41a56212d6e6d3a4244f2749ec4e69a3b62331082ba6aa9cc9d8aaf8d81331d54a443053a082b750a4b3fae40a1bb4c597cf5322544ab162210576ba50e11ae92652204bc149942bb491b143a4da7d09554a1d621ba1baa982a143fa65720f64bc143d9124bbb4448829e4fa20aa148b156eff05bc54da06b8eca5820ea7b08cba68b154e81c53a406331120241552c16e8455d293ac44752a1534d74c4460939484a9889e275058c356e609e25349d748e93c67a21b3188ca416e6d988b78a93113136c9c1b50291069368793aaa5830562abe56830c1528dd2d4a512d2212cc14b854c54dd1ba89182b5060a962a0a96ca65bb3914782a4a304b78aa441ba6929552365050a58aaa58225f055bc75fe2a43156213a872e552608629e56f2f0629a5625c862a64e9043aa662b12e65e12e795bbfc92882c9d8274858aa420ac19eb165e0c129b156eaf0215f2c53f8975b98220a8518ab748882ac5720996ea0a910e962a0ab111d0ba7d20a916292ab71056eae5fe0f96293a513748283ebe50562b044bd47628869bb47ad8ed5f1b418379fe7108957b1457857b7632112af62cac49d725898a41482ac4c57f88a94762be4dd57c6c2750620ad9275fe0509f4ea489bd6a11b4ec550d2d42528ad6cda12995c9512272837cb155ee914a12eb562862a96361398a9b21118e9d46cc158aa57f807594ae56b27115829056ec64444ce06da799c2cf29416d288cbe56294f92023e4f23391419d061d5f2529c6b6c557b04d713 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block335 : Impossible (0x200400108800000000000000000000000, 0x2a2b86f2222220000000000000000000) :=
  checkBlock 10 11 19 0x1de5b3acec234972b06541bf404f31a3445dba6b041e7341454a222e8d6ea0c838513f9f22467c92d1b1d9d87e8fd919443f9fa0fe5b93c1e5606343c54f9376168f01c64a631a885bf485824bf4456624b964fb1d4044adfa38a0cca0ef83a16650859fe5edd3e4ea9903b914c2388476167d1c4838a90b22a717a84106b939f2710ff2387107d23946826ec2c11e1ff5523cd64127a34eac11321de62a1612e757ea64e93c893cac42d321ae567560854cb6c1254e6049e166980b04957a81e51a71040c2cf2c15ca9c20a7113a999784e4654ea5b15415723bce93e4778e28704cc8482c8e5f2b25e0d947c944bc1e763583ec1c874141953a9908a92a9d28a3e56b93d5061b27f24a3298a790f907ca0cca6343891c9515255729d18a1de9d0f9629e4fa3bc11e6592a747ea547796404b96cc6654e92a834381de658aa4a9d5ca663a1f29d0654ea642760ef50839e420cca994eae602b11e23692525e2026d85bc53208392d331d10b80bc442e2225685c9e02859692709dd05f27512393c0442ce21bb3924e710236729793c1cb2850f93290b216b9063359c47f3a81c5f26b808dd24b1d11a2c64f2b10e2633948e4e9bc2e2212b3f92c0f9389724747535ce67691c9e0e8f1279d9257c80ea7f5ca4a77cee3a8092f0ea1ba4b979fc43bbe5610eef1fe22292ce662495ba779d43be4b1d40616994e842d414b67282885c5572711413c6761325c8f4f18582c8d23148c3d68242e2a14572788f17cce4e216cf10b2348a73992f2b629d425c4e8ea36a726b9d87528296a7616083a3e92690513993ab94681ac9a539a47d121289d42581ed54ea46a5d8b1d256043c9cb25cce6160d61452e789d4771cd8b0160a9462820e1e5de3b328fe990839fc7662a3e3a27427495938f9629ba8f305063a450d82ff21a9289d0d2c13e5061f283a743e54ac18eced0123a0eb1fa183a6aa9d2e62efd041d633b42bbc0f2b12251e22f011068942806d529d4839da9ce90f2ff60b14d6060ae51e6318a52842cbd822e51e6b123778fda18ea0c51f9e5820fd92c5c4c5faa094160c7d1f1d03598cc59c89977a2e3d65e04e9d47e4098c7f093c8eb71d3d4448282f93064f393198a6b47c0616af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block336 : Impossible (0x200404108000000000000000000000000, 0x2a2b86f2a22220000000000000000000) :=
  checkBlock 9 9 15 0x4ec2163e7323aff0738f9fe9107fc7d824783fc1c4e62211b070f59ca3c967fcbcf2085c5532ef1fcc14384ea3c3663a4ad32874154a047cff609d4f31d00d73123b04ea9108eb64753c9228d1054881e4f73b6cbbd4eb911e12b070f20f7218ba3e3620e2553210b410794aa0c90c751f3b04164a53919067b053a64f21124cce44cc752a2444ace4295132390c6ddeaf00ef4a91e426925828325358a782a45fe5288329c538ef41892bfdea27a894894b394055e097a74a75ca0c4486b469ea0af449ad4b1d1012028ea949620c41a3a4b5c844cbc2bf2377a2f1d0693cc044e68612b5f77a5e8357c6d1e08f4aa1c47cee12a7b47a940f71d4051e0ce794149553abc8e88ec7cee2749541892a14419e5052554eff4c8f50d6202a72e4833dabc7f0214f2697a89d9e572528990a7a5847a0cda6b57cbc4c847e972f1cdea9d84ee2a834051d57a560e11d3b92b4754eff041cd71d20e4a3fd0aaf0ce4184ac4ae7715979ad3ab9034c6cf210e5b0af1fe879c944d6828979144154e41cac34c050a0c2874ebd582a9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block337 : Impossible (0x201400108000000000000000000000000, 0x2a2bc6f2a22220000000000000000000) :=
  checkBlock 9 8 15 0x41a44414953aae4ff04063ec13a883106b741d2206b4aa4b1d23a18b23246872450660cadfe11f609ac97041b04fd95c141e60e07fc963e6b02e9ae5705609d427a96c8dfa5b8d983a5572a912a12e18b2395aa5fa4ad8223a0ce3d9e5faa9085414c53cb04e62652223c991fe0ff35aa50b3c839cae0ac124a11e7993a0a415fe8d5ca9c22e97d448623b2b338a90953f90119d528f29d32046ae4ce9583885c7d0723a93a770d0e21726724e2a6566f478ee8721a1327547885c9d4f0560a94488256468383847a24a5053cbcffa1842aa63ec1062d2e2e97c1cd603f886ae4c53cd2ca7072020f2c52a6468f1bc3780d71d3a9e55214b3962a9c5c8855b86b10735a155222ea721a48a03373fd8a833d83aa0ac105ba5f398f849e42fd4be022020c53ab05238fd7c2873140673373ca3c48a022627547491c05fa2140d685316728e9e50560a9e16af (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block338 : Impossible (0x200400108000000000000000000000000, 0x2b2bc6f2a22220000000000000000000) :=
  checkBlock 10 9 17 0x851d2a92743a5063f448ba5de1cd6223b1b10a9153982ff08f6080a31d47aa52a3fc92cac3e4494a2a947c7562a51254e846d528f2767fa9c23ca73d982753c88f83beab397e885bbc88bf51ea94a807b40ce5fa791de2368f3fe4a08f959c47b52a7562b909153829e3ab12460e2e4b11721728358c1d2b3f85286b54c84b90f20f66b549731b41dde0c11018dc9d8a1d2c554a44b1035b15221a4875488758bd44c94e0d749608ef0c1539ac87488771aca711f359631b80a9406b9d9ecc1468f907b29c1cef1074c983010993f92783a0d3a11f35b04990994e9530152ae65e09635c1c8fa9c0d6a98381ea1acdf1ba7c9d4e911521fd721fe0e53a0e2e1d27d1ea5c8f5163279588583a0c03c994c53ec7532ef5b8770749a474a44ea5287924e0658da64f2235d29124ea562a9c20d0e0a73d9cc41a1c0a7399d4c52468ae97f94aa912f4e841a74f660827532ef43ae477841a1c697f88b9ec8552847dfaff14a8a84e9ee3a80bbd72b191a5c1827b060a351eb9549234543158291c6c5b891b15527b57891abc1ed5ea977830552f51ea3487ab04eaaf060aa4eab9538b912354862cc41ed8a5bb055e8309998835aa52e52bbc23552182c5578266360629d52ea5609de3e08aaa56e52cbc8aba5de25c47e4ec1252234c57483d4e9319d41066d74b15831b42d4f554881ff2f4b8b97795d0b16e1217e9234abbc245212c8349d52e25e993a64683305fe5242367541a5c21642c17a83fa0c7e9118aa5497088a3cfd9183ca3c8360a3572a909199dde0fd3a646691f531418749a47318a977a83c9f44c5fa48db28d5cac4235822141327560b1449e7685a5e304cea91521c4b90c15cc94ce8d478479bc12347c95532d77a948591b10b2a50a48b05ea09162cb51b24e42d2f05997a5d8ac1528182a93c9d47793b47a4e0f33b7ea357213d979227903d8de69262b93cbf45498a7e927a6c6c0c5379a65e5064e29572c17fa9e5705 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block339 : Impossible (0x200000108080000000000000000000000, 0x2a6b86f2222220000000000000000000) :=
  checkBlock 9 10 16 0x9917244e0a8d10548b144b841be4975888d78821d1e20f2f23df3373fc3fd064789160c1542f5047a0cff7a87fc4d0716c0b15a9b55e0af08f2bd631525cde0a7fa0e7624448c1c8f1057a83688f7ca0ab51110f28f9bb155e7fa0cf6041a1d6b09021c4c50eb15a9b506af02d6131525cfa2d418a5158c54c1062c965e7b578872c48d16a7d0838483aa8582f50718a8b52c4f660abd1f051220d2b55787ea548d27a06d43cc55eb5588244ce8d6c83ca640da7d84ac45885a8dcf644abd8aff95ba42852a1014ba14955c831ac458a555e2bd8a07550b142027995a128746c41d0610e831099b9064b95891cdc2c6131523b018dabd6a1b40ea9536cdcb105091b299bbc4788399233748d4257b147a90e1d62a08784c4480ac66e11180c7646b585858a5c4e63e0eb1d6ca3426495ac5061071547d2a13958c7c3a4cad946c6423a8d6cbc42bcf685bd40f27d0e6a17e879748af78b1410b54a3515a08315fa752831b0a12dc2e3a0a0bf4f52c89743cac0db2b43a0d62b57f8315222a4af2c421d62b54191d919b462913107254888d2d413273508fac525a8496e3a9708f9e52d2d862a0e2a4244790e2c68221d6a8323a5888357843c25130b141abc7715047a1c732dc8cda0f52e4732590f5f4dc1cc7d62a3e790749f56a1d21f65e3b988b58ac252f2b2562466e0a6ad66f094762a24a2d50f1d2be470b106047cb51b29256ff5c83385b47a34e61099dae5621068510648d62c5579ee0aef (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block340 : Impossible (0x200000108000000000000000000000000, 0x2a6b86f22a2220000000000000000000) :=
  checkBlock 10 9 18 0x8d0bf988a982b744858a2164e41c6730ba1afdaec10a96e91f0f6d72be4a07789a3424ab93583a96c3bca52aa9152f504c6af2394c1444cda07b91a360a7ab1582f105fcadba262dd7a818b21959af0509d5cb74376163746ea5c6f2fcb5959ae858882a52a274de4b9ec445ba78c2c123196ec6d32ef10b11a45d0b38a757e22e12d94ced1e9d838175428708bc7d153888ad54a16284ece616bf415822bc16d1a43b042772760c142be4a2731323e2364b0560b15e23c47887350a3c990a79791e1139798c29e3ac582b05b20d98385782d8ed334b8fa272f01c522995f9726cc6c23d7e8d11e11b1d5c94e13a41cd68dc7d7f4308f5a846d7e9917f07488b50af5fc1c89c6e031913a46d6a29c236ff38a652280c2dbaf9052c2d1e08d41be57e052a351e86c6e0a13a13b093657e3654a3d974468874e83ca3426e3b2ea757ef90144f32d46c1423ad99d894cee5b076b90104ec54a55088ebd5015aa4648c9ba46af4ee368f091a34bf529015a86bc245ac8d8b1118a9902632b7e9ea834757e27618b212d54195a364e41f58a8aa64878ebf6464549ca4a508254f68da0e762151515e5ca553243bf5098cbfc858a9628b50b552a3454a664a15e7b2124545298b092d4da04267b2533a951b2b057895a56127b214da2567b46b5e2208cabcf691cec3388ca3cc59d891bfcaf3dc7411e8737820d0a629233ebfc5aa1c4751ab93c8314f68a8ed2557cadfb0577821dfaff2bc3e91b7a8479bcf53395e4141f56a62a0aef1056293a5aafc50850c148d315de677fcac4b8a10b547a373b16af516aef06b46e2b133e8779ad0e06296b4d9b9ec7e96b15578c505aa3c369ee127a899509f4212ef899ea870b53d47acc4f6314b58aabe561435a842c16269c9f4bf08b8512ea15fa10a93bf58a2160a21422f1b1eeb61ec6d62cdc3d43ec14fd8dc4d6a129969377e87e9f48962ad672af7c85785d62a9c6287ab155e2531b8990eb53bc1ee630504664aaf21d6a0f98ba7423313ada1c8cabdfb3914216b415790e0875abf443c14f59885a9a49d4b90d099a8bf509109274f67d25e8791cadfe8302364b2386811f3b25c6421d17419427d15e08b9fe96bf2340bb29258fa43cb53a42bd5f236445e5a8501eea26d3f853e2a98a466d77a5411f3d968971ec246719584b1ff231ccf66d0f691b66128d82b5dd2b1 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x200000108000000000000000000000000, 0x2a228240200000000000000000000000) :=
  (branch 101 (branch 112 (branch 91 block0 (branch 85 (branch 106 block1 (branch 82 block2 (branch 74 block3 (branch 78 block4 block5)))) (branch 127 block6 (branch 133 block7 (branch 139 block8 block9))))) (branch 118 (branch 85 (branch 122 block10 (branch 127 (branch 110 block11 block12) (branch 87 block13 (branch 142 block14 block15)))) (branch 91 block16 (branch 106 block17 (branch 88 block18 (branch 82 block19 block20))))) (branch 116 (branch 106 block21 block22) (branch 119 (branch 106 block23 (branch 91 block24 block25)) (branch 110 block26 block27))))) (branch 97 (branch 103 (branch 112 (branch 106 block28 block29) (branch 115 block30 (branch 118 (branch 119 block31 (branch 84 block32 block33)) (branch 119 (branch 85 block34 (branch 110 block35 block36)) block37)))) (branch 100 (branch 106 (branch 118 block38 block39) (branch 107 block40 (branch 110 block41 (branch 112 block42 (branch 115 block43 (branch 116 block44 (branch 118 (branch 91 block45 (branch 86 block46 block47)) block48))))))) (branch 106 (branch 118 (branch 110 block49 block50) (branch 78 block51 (branch 128 block52 (branch 73 block53 block54)))) (branch 107 (branch 120 block55 (branch 112 block56 block57)) (branch 108 (branch 115 block58 (branch 116 block59 (branch 118 (branch 135 block60 block61) (branch 120 block62 block63)))) (branch 110 (branch 118 (branch 96 block64 block65) (branch 128 block66 (branch 133 block67 (branch 138 block68 block69)))) (branch 112 (branch 118 block70 (branch 122 block71 block72)) (branch 115 (branch 118 (branch 119 block73 block74) (branch 138 block75 block76)) (branch 116 (branch 86 block77 block78) (branch 118 (branch 85 (branch 96 block79 block80) (branch 120 block81 (branch 75 block82 (branch 130 block83 (branch 70 block84 block85))))) (branch 130 block86 block87))))))))))) (branch 89 (branch 112 (branch 103 (branch 115 block88 (branch 118 block89 (branch 122 block90 block91))) (branch 100 block92 (branch 98 (branch 115 block93 block94) (branch 106 (branch 88 block95 (branch 78 block96 block97)) (branch 110 block98 (branch 90 block99 (branch 82 block100 (branch 78 block101 block102)))))))) (branch 115 (branch 103 (branch 106 block103 (branch 86 block104 block105)) (branch 100 block106 (branch 98 (branch 87 block107 (branch 82 block108 block109)) (branch 106 (branch 87 block110 (branch 127 block111 block112)) (branch 110 block113 (branch 118 (branch 116 block114 block115) (branch 90 block116 (branch 86 block117 (branch 82 block118 block119))))))))) (branch 116 (branch 100 block120 (branch 106 block121 (branch 91 block122 (branch 88 block123 block124)))) (branch 118 (branch 92 block125 (branch 122 (branch 100 block126 block127) (branch 127 (branch 134 block128 (branch 143 block129 (branch 146 block130 block131))) (branch 87 block132 (branch 142 (branch 82 block133 (branch 77 block134 block135)) block136))))) (branch 120 (branch 106 (branch 103 block137 block138) block139) (branch 122 (branch 107 block140 block141) block142)))))) (branch 85 (branch 103 (branch 119 (branch 112 (branch 106 block143 block144) (branch 82 block145 (branch 72 (branch 83 block146 (branch 65 block147 (branch 53 block148 block149))) block150))) (branch 83 block151 (branch 131 (branch 118 block152 block153) (branch 137 (branch 115 block154 (branch 112 block155 block156)) (branch 143 block157 block158))))) (branch 100 (branch 112 (branch 118 block159 block160) (branch 116 block161 (branch 118 (branch 87 block162 block163) (branch 119 block164 block165)))) (branch 98 (branch 112 (branch 90 block166 (branch 78 block167 block168)) (branch 115 (branch 77 block169 (branch 87 block170 block171)) (branch 118 (branch 87 block172 block173) (branch 116 block174 (branch 119 block175 block176))))) (branch 106 (branch 95 (branch 110 block177 (branch 115 block178 block179)) (branch 119 (branch 112 block180 (branch 122 block181 (branch 87 block182 (branch 137 block183 block184)))) (branch 77 (branch 87 block185 (branch 143 block186 block187)) (branch 65 (branch 131 block188 block189) (branch 59 block190 (branch 53 (branch 131 block191 block192) block193)))))) (branch 108 (branch 118 (branch 82 block194 (branch 122 block195 block196)) (branch 115 block197 (branch 124 block198 block199))) (branch 110 (branch 118 block200 (branch 112 block201 (branch 115 block202 block203))) (branch 112 (branch 90 block204 (branch 82 block205 (branch 74 (branch 118 block206 block207) (branch 78 (branch 122 block208 (branch 138 (branch 50 block209 block210) block211)) block212)))) (branch 115 (branch 95 block213 (branch 119 block214 (branch 77 block215 block216))) (branch 118 (branch 87 (branch 82 block217 (branch 78 block218 block219)) (branch 122 (branch 96 block220 block221) (branch 127 (branch 95 block222 (branch 119 block223 block224)) (branch 82 (branch 142 block225 block226) (branch 77 block227 block228))))) (branch 116 block229 (branch 127 block230 block231))))))))))) (branch 81 (branch 103 (branch 119 (branch 86 block232 (branch 96 block233 (branch 91 block234 block235))) (branch 115 block236 (branch 118 block237 block238))) (branch 100 (branch 118 (branch 95 block239 block240) (branch 115 block241 block242)) (branch 106 (branch 98 block243 (branch 88 block244 (branch 118 block245 (branch 78 block246 (branch 73 block247 block248))))) (branch 112 (branch 87 block249 (branch 91 block250 (branch 92 block251 (branch 88 block252 block253)))) (branch 115 (branch 95 block254 block255) (branch 91 block256 (branch 88 block257 (branch 118 (branch 82 (branch 95 block258 block259) block260) block261)))))))) (branch 77 (branch 100 (branch 95 block262 (branch 92 block263 (branch 91 block264 (branch 90 block265 (branch 87 (branch 61 block266 block267) (branch 86 (branch 115 block268 block269) block270)))))) (branch 106 (branch 91 block271 (branch 90 (branch 73 block272 block273) (branch 87 (branch 73 block274 block275) (branch 86 block276 (branch 84 (branch 73 block277 block278) block279))))) (branch 91 (branch 108 block280 (branch 118 (branch 115 block281 (branch 120 block282 block283)) (branch 98 block284 block285))) (branch 112 (branch 116 block286 (branch 126 block287 (branch 136 block288 block289))) (branch 115 (branch 76 (branch 86 block290 block291) (branch 82 block292 (branch 73 block293 block294))) (branch 118 (branch 82 (branch 95 block295 block296) (branch 76 (branch 92 block297 (branch 87 block298 block299)) block300)) block301)))))) (branch 103 (branch 141 block302 (branch 61 block303 (branch 149 (branch 53 block304 block305) (branch 53 block306 block307)))) (branch 100 (branch 95 block308 (branch 87 (branch 83 block309 (branch 65 block310 block311)) (branch 119 block312 (branch 63 block313 block314)))) (branch 106 (branch 91 block315 (branch 90 (branch 115 block316 block317) (branch 88 block318 (branch 87 (branch 95 block319 block320) (branch 84 (branch 107 block321 (branch 72 block322 block323)) block324))))) (branch 112 (branch 91 block325 (branch 116 block326 (branch 126 block327 (branch 131 block328 (branch 136 block329 block330))))) (branch 115 (branch 95 block331 (branch 119 block332 (branch 71 block333 block334))) (branch 118 (branch 95 block335 (branch 110 block336 (branch 120 block337 block338))) (branch 91 block339 block340)))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = false) (h99 : c 99 = true)
    (h121 : c 121 = false) (h125 : c 125 = false) (h129 : c 129 = true) : Goal 205 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 205, (0x200000108000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 99 ∨ i.val = 104 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h99
    · exact h104
    · exact h129
  · intro x hx h
    have bits : ∀ i : Fin 205, (0x2a228240200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 121 ∨ i.val = 123 ∨ i.val = 125 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117
    · exact h121
    · exact h123
    · exact h125

end OMA.APred129

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightred129

def c (i : ℕ) : Bool := (0x100408041002c002600081109000402800260118010584000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = false ∧
    c 99 = true ∧ c 121 = false ∧ c 125 = false ∧ c 129 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 204 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 204 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 204) (d : Fin 102),
      0 < d.val → a.val + 2*d.val < 204 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 204) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 204 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightred129

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H2_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121 h125 h129 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APred129.forced c h102 h113 h104 h117 h105 h93 h111 h123 h99 h121 h125 h129
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
