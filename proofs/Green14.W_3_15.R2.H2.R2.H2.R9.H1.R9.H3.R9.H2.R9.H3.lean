import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9
import Mathlib

/-! # A sharp bound with red positions 101, 104, 121, 123

We need only positions 0 through 199. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 200-position result, search, byte format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from @elisemory's parent proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The byte decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APgreen121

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 200 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 200 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 200 c → Valid 200 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 200)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 200 ≤ 218 := by decide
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
    have hvm : ValidM 200 c g j
        (Nat.land (unpack height code s).red (tiles g (low 200)),
         Nat.land (unpack height code s).blue (tiles g (low 200))) :=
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
private theorem block0 : Impossible (0xa001128100000000000000000000000, 0x8022a242200000000000000000000000) :=
  checkBlock 7 7 12 0x5a4f000000984800004a550000930085004886000000489100000096000035434600488d00003f0000002d384a8400008900000000893a4800003000009d4800005735998d7747530000005a00005a487f00004800000057003099000000002b3a5348477700000048005a7f88000000864a0000435a000000009146840000488d5383590000730000495700000000460000008937485377470000460000557f00005373880000430000008842005a5500004800009100003300488d00003f844753830000009357795c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block1 : Impossible (0xa040128100000000000000000000000, 0x8022b242200000000000000000000000) :=
  checkBlock 7 7 13 0x485a0060774f000045000088008a5a00004a006100004a0000004300480042004a744f5a8d00008a864d0000870000875b00004600004a00469800000098440046000098485b0000003200003a880000433635000000253a00434a6000004800006100434a00000043000000874331482b0000004a9a83748d00008700008a740000000087384a00485b865300000000380000008d830000933b42004a840000008800743b0000484a5a4d00000000008d847977000000004277844b0000464d570000000000289f000037318d000083003b9674535c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block2 : Impossible (0xa000128100000000000000000000000, 0x8026b242200000000000000000000000) :=
  checkBlock 8 8 15 0x7f93004d0000007f93595a00005c007f9900000048530000490000008c00489d4f5a00000030004853994700005a00000000003a47534a61830000008600004847000000490000838447000000844b8d5c4d00008400009900004900004600009e4784935c577900000000898247000099000000007f004b993700008d844f5900008d005900000032470000470000009e9332860000398d5348000000964700003d590000009900878600470000008d390000008c328600475300008900004753614f4a6000004900380088000000490079475b000000005589000089008a4d00003d004700000047304200008d00854859000055000042484a5a0000590088570000004f48000000003b0079485a4a5b0000004400000047444f000000008d88300044360000008d550000853600005c3b3a00004f4d480000470060000000003c4f003a60b000004f4d4a0000008d43004700000043470000985b440000554a00003b004400004f4d485a53870000430057000057005b7d00000000008731005943005b00003f5548000000488600000000594799430000865b000000003b983800008148554a5300000055000000007d8d983800000043008600008d00434753604a6100004d00004a55000000003d484a5b000081000044590000865b000000484a55535a8374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block3 : Impossible (0xa000528800400000000000000000000, 0x8022a242300000000000000000000000) :=
  checkBlock 8 8 11 0x778600004300004377870000870000880000730077874700007d000000008c934f004377869900008100003e86000000004f0000383193863785000000739e00004f00438a00000000333a8500000085007da28a39000077007d00007d00009577000073000095779987000074008700003c00009c9d0000385b7d8a4700004300000043950000918a5b000097000093008a5b7d0000004f9300003c8a0000313500003c00264b8500009300910000004d4f000091439977864a000073005b00008500454f000097000085007d8a0000008a3a00008100004d8a240000003a850081369b3900004a00007d00004f854100007d000000934a0000934f853100003e00003e4b00007d0087004a490000003700453200008c0045774f9d00005b0000977743860000008a9500000000384a438700000000003699864f000000003e998700008495437700003700004a31000000878400008a935b7d4754 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block4 : Impossible (0xa000528000400000000000000000000, 0x8022a242b00000000000000000000000) :=
  checkBlock 7 7 11 0x8773007d00003e00003e9900009100003e99364800000087007d4954000049007d00735100000085004a0000480000488586590000003a0059870000009848008a00854a5574000000860000485500000000469800003e00468884958700005400009748000000003088540086840000005400009548860000000054849500008800484347877d000088004700000000477d0000007d470055a0384a00007d000000477d88548a000000003793860000000039970000398700374855855b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block5 : Impossible (0xa001128000400000000000000000000, 0x8022a642300000000000000000000000) :=
  checkBlock 7 7 14 0x5400003b0000009186009648550000003a0096485c0000004a8d000048007d5c85000098004800000096375c000000435400380000849857000000548a00005489000000008984000043003a88000000003a88465c00004900003e00004936435457006100000038360000840054888a8d73000091000000005488950000548984834700004300008d5c004600004800470000004738005461000000860088485c00005900006186005c00000000864a61000093593a0000860000485c828583000000849900004a00888a00000054470000888a8d000091837351 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block6 : Impossible (0x2000a040128000400000000000000000000, 0x8022b642300000000000000000000000) :=
  checkBlock 7 7 12 0x455b00749b0000005b3847000054000000744400545100000000430031444700004600003644745a00005400004a000047545b00009b00004a00545184388d00004a000000474a5ba00000009547005b000043000000004f8d9b740000000031a47400004f009547465a00008d009554880000390000378d00003974000000370049380000870000370000453a00004538979e000000008d843a000089385147000000450000388d3a000000002d00875b38000037003c00003700450000518d384a475460 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block7 : Impossible (0xa040128000400000000000000000000, 0x2008022b642300000000000000000000000) :=
  checkBlock 8 8 15 0x8300749186000000006077000047005b45898400005400008900009100004354770095470000005b38000091000000950000834d3898548600000088465c870000006045000000984600004a61000030004400430000004354610000004446575100003100610000440000438800000000449887000000003e4388570089310000984a5a74000038000088320000003500323787000000322577000000384300000037883236004f0000009a000084008c3a9100324a000049004300000000413a4b3e54608d000087008800003100004300312d8d000098004300880000000088304600003e00008836438d5400008d00008700899d000000897400880000870000003e888900578d3100009500000000002e379648000095888d435a0000510045000000453a3e0000008d000077879d008900003500380048434a00008900000077870000008d364f9d00003000008d0000364a2d435460000000003538000000518d0035604a614700000000488d000000373a355100003a004300008300005a003800009600884600488d31470000008d88000047003600003b96000000009a3a0043000089318d8848745c99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block8 : Impossible (0xa080128040400000000000000000000, 0x8026b642300000000000000000000000) :=
  checkBlock 5 5 8 0x5500004600558700000093877d000046005500005581000000005a470060937d8a00000059480000834a85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block9 : Impossible (0xa080128000400000000000000000000, 0x8026b642340000000000000000000000) :=
  checkBlock 8 7 16 0x8c00597d0000005a7d4900005c00005a00005c46318500005a004f00004a005a4300005a550000004700007d00558a0000007d433e5a00008d00005a43468800004300007d8a600000007d005c4600004a00002800008600004788305a005c0060000000005a7d310000003e5a004a43490000003c5a004a55990000005c460000604a85b0000000005147004a5900000000009c858d3a0000380000990000858d484a550000003100598d000000598d470000474900004800003c475500000055998a00009800008800004a000039005900003100593344988d00004a004855855a00005a003800000047880000893b485c00003e0000008d55003b000000310047005500005585a28c3a00009d00003c0000484300007d003c8a474a603700005500510000480000008d008a866000003c0048008a554a0000004a6000004a554f4d87000061004d00000087480059550000937d00000000880000885c7d0000004a0031005900004800600000004a6035478d004d914300000000438d4a610000004700370000003f0047913e0000008d475948000000004348595a000000003b4b380000003c00003447260000005987000037473a484a55990000006000004800609caf0000483a0000009a375c0000480044000000004a00595a00004800af31370000480000374a559800006000579a8d8583 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block10 : Impossible (0xa000128000400000000000000000000, 0x802eb642300000000000000000000000) :=
  checkBlock 8 9 12 0x8d005c430000004d916100008400000054573800004f0000445a00430057980000000037000031002d599d4f0000003787005443480000005a005c000048000044988d43006183470000008900009600958700000061380000435484470000009d0000000047369d54000093000000873c4d4a4f0000004a00004a4d0000004d87839143860000000047370032430000320000438d00004d00009e32864f0000480000593200000000003f4d284f00008d00009d0045004d9e43860000000000384348960000450000432d3e474a00000030004a00003e00004d4a8600003e000000362d4a474300008200004100000000379d00432d47364f0000000043918361549960 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block11 : Impossible (0x100a000128000000000000000000000000, 0x8022a242300400000000000000000000) :=
  checkBlock 8 8 14 0x55004f000000008a0000480040449f5100555b00004a0000514400004500000000883e480087555b0000005a4f0000004f5a57005b7400004b00510000514400004f00004b00004f004b884200007d517f00836d5900007f0000510000007d404900000000887d000000449359516d5700000000974559000000577d00004555745b5c0000000084008a4041000024007f4a000000404f004a490000004486006000545b000079000045880000004087740000004574000000453879000000744000455b490000004b7954000038000038790000008a3b74000087009900000042370000000038009893373c79005b494a550000440000883e007d009b000000003e4979400000004b0000864979005b54570000480000484200004800998300000045480000454a74000000414b00008a00000033374000008a7f4a60000000414f0000005b4f4600004f4800005b000000374000008386600000007440464a3f0000005b00484100005b0000008a40740000004874454a44596b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block12 : Impossible (0xa000128000001000000000000000000, 0x108022a242300400000000000000000000) :=
  checkBlock 8 9 12 0x797d57460000790000445b000079730000a400004f0000009579573c885a0000007d5b0040000000007d87007351604a000000745a00007900007d005a7457000000845700000079000047880074305a734d00000040000000a07d6d5700007d000000937d745b5c00004d0000740079400000840000407d470000000040577d00000040000057937d795b0000004575000037004500407900000079510000877d00455b4a00000000000000518438557900000079005184000000004336387d5ba800005b005500000084008700005b7d9b000045008455388854000000009f7900007d470000000086005b00792a00009c0079997d4051000000874d00009c86003a00000000870000317d384700864a54606b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block13 : Impossible (0xa000128000000000000000000000000, 0x108022a242300401000000000000000000) :=
  checkBlock 8 8 13 0x750000385b0074000000516b000000007d476b5700000074870000005b406b00004b005100005b00516b7f5900007f5c4600007400006b0074590000380000007d9c00006ba0405b000073000000738400000086797d6b000061007d00007f0000007384007d516b5b0000007d8700005b007f6b59604a00000000975951000000004d004700005c46878874000000884700007400004788004a4d735a00000000515a0000000000435a5c517f00005a73a60000570000008973004d5a74000000007f5b0000006b007f51577d3800004f00005c005a430000435b00006b0000454d7900006b00006d000057795c000000516b5b38a00000005c005b007f0000000057007f515b6b7d006100007f5a00005c0045005a0000006b59005a9c0000006b570000575c79000000919c000075430000000093516b795ba04044 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block14 : Impossible (0xa040130100000000000000000000000, 0x8022a24a200000000000000000000000) :=
  checkBlock 8 8 16 0x3b8784000037000000880037870000008737903600000084000030493f4a4c000000000030363744000000942c5c000044000000873c00483b0000007987004400007700875c4a49000000980000877400007f45440000008a00778d00008a0077874d00000087000083943900004a7f000000004a879600004a0000364d000087008330004490009900008400007f008390945c3f00000091310000454d000049007f000049364400003f007f4a434c5a0000830000004d878d0000009400009587390000004388000039000098007436370000390000374d878d4c53000000740000003a530000008d53864800004a00004a840000485360320000008a008c4c0000604a7f4f000000008d530000003900468d00745a4400004f00008600870000008694910000002f3b0000863200003b000000863731398d53480000003f6b008d000000005a450000793f83000036008a870000005337000031878d39000090000090008a000045004600003f0000360046458a00005a44aa000046000087496b9100005a8d7f4c5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block15 : Impossible (0xa000130100000000000000000000000, 0x8026a24a200000000000000000000000) :=
  checkBlock 8 7 14 0x4d0000470000905c570000490000905c000000003d905c8377000000476800000000890000684d3a474c0000000086960000004a0048004496000098858d683b0000680000004d966000009186000000913a0000964c475300008700000087007f474c0000008d6800009000006895603300000087370000876800790000006800000060994d87a33b00008400000060868d4b774f00004800000000448c360000445a4c00004800004800577900000044009e96000095494c470000488600004700440000850000009f004347810000318748000044570000410083000000950094830000488539000000008c0091a381000000414a874700008100870000004943000000009e9000004aa035000000903543000044004a492800008746917f4c6b5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block16 : Impossible (0xa040130000400000000000000000000, 0x8022a24a300000000000000000000000) :=
  checkBlock 8 7 14 0x82370000370068440000006882008a47000082000000004791318a490000003c008a68550000008800434900004a55000000558900005583944800000055680000008600473154004c0000890086000000894c474f00004c00860000005500914c0000860000954754876b00000055008d000047008d5400008600004547758900003700868300000086320000005400480075008d008937474f0000846b9400004c00470000005568004c35000074004c0000003e00008947a300007500888d544f0000440000009491546b8a5b00004f0000875500000000954a8700008900008700450000494a474f000089553a000000873c00840000005587960000003c0043474f0000876b4c0000890000002d436b0000004843002b00003700490000007535003e2b000000a2880068484c00000048434f8d00006b0000008700354a3a00000068004a350000750000003c876b494c0000004230000000374a4c000000822d003a4500003a494f47000000493a003b0000474f00008900494c0000006f00008800498d950000008d9a680000474f485599000000476b0000005100006b87470000958d3a0000474f000000286b003a0000474f5400000068470000008747000099005100398d3700840000003a474f4c8a60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block17 : Impossible (0xa000130040400000000000000000000, 0x8026a24a300000000000000000000000) :=
  checkBlock 8 7 14 0x868948000000004f4886000000a300474c8a8700004800004f8500004f810000850000890000948581000000005447814f970000390000680000685a00005500394c8a000000554a00004a004654000000688a0036003e0055004f4cb000004800000068440000893e00484c0000480000390000548900358a000000754f4c47000048008a8600004a004c004855378774000000477500810085000000368a0090440000009f8600000097887d0000478100000000420000424a28860000003900334200000059429155870000008c8194000000379700004281000000360059558785480000004688000000004700399897007d0000460055918700008700003947810000003f00398194000000810000950000289b8739000000003995870000374a55854c0000004c8400004c008691008a0000009486008a000086008a877500000000474c900087000000a34700009b0000a347a68a0000399481000097000000319787008a7d0000390000440000009737469400000037003e394c85546b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block18 : Impossible (0xa000130001400000000000000000000, 0x8026a24a340000000000000000000000) :=
  checkBlock 8 8 13 0x35003a4800003c004800004a004800428500000000914a688a5a0000310000858d000059000000485900858d42600000000091870000918100008700003f00358399000081000020006883004694000081008d00870000830086008c000081000098879e00008d008194914248000087000000913c008300003c008a87680000590000684d0000330046004994485a00008100000059918700004d0000473a00008759000047000047874f9900000000908100879a0000877400008700883a00004900004d880000004d8d87000095006800000042915983994800003e00008c4800680000474f000000474f000000479a683a00000000483e9100003e36000000003548004f91810000008191879e0000003c6800003a3e8a4c606f000000004200970000428500000042913587486b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block19 : Impossible (0xa000130000400000000000000000000, 0x8026a24a341000000000000000000000) :=
  checkBlock 7 8 14 0x4700004200904400000047740000003e0000333a470000008600008d943200002d47426f00000085866b4800008600008600000000489e3a477400000054470000590000004291004947820000820000914386000000474c8a000000598d0000828600008d00004c004200004900313a9100004c004800420000003a493c9d478700004d008d0000310000004c8a91000031000031914347816f000099000043860000008a450000369100008a00000054319147810000430000432d00003f00008242008a86856b600000008d00000043978100874c00004654000048000048878600000091008a86755f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block20 : Impossible (0x100a000530000000000000000000000000, 0x8022a24a300400000000000000000000) :=
  checkBlock 8 9 13 0x400000403f0000400000403f4a0000003739000000822840449457000040000040490000440000548600003f00003a0000444c00004c8800005400003b00004c449900004a3f9484405700006000000000409a3e4800009900003148440000007f4400009100844000000000967f3e48000000008a4a370084603f594f0000003884000000384b004a00008a0000880038993e000000384b004a84540000003b00003b874000003c00003100003e003b5487884c0000002440000000974b00405400002f485900495500000079000084944000004f4800003e003b00000035284000008c00003500003546917f00000041004a8100000000822840009b84944c00000087000000945784007d4a00009400000039570000844f79540000000000003b8741427f00009439000000008746003639980000003f9400000000283f948100009587404c4400004800840000003648008455000000003b5587007d54000000943f0000003b487f000000004a9400003e004a9b00413f840000003f00003e0044399b00003e00395500000039553b874c495b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block21 : Impossible (0x100a000130000000000000000000000000, 0x8022a64a300400000000000000000000) :=
  checkBlock 8 8 17 0x885a00005a6800004b4f00004f0000004fa04c00004100485a00004800004c8a6800004c00008a9b0000003f4c0000004c3f00486800004a5a944481000044005c0000005a460000884c5500004a000000403b5500006800009b40440000550000556859000068604f0000005c4a0000404f007900005a00003e000000008a8c00959f3b00008a689b0000280088400000460000888a5c4c00006800005a00684800007900003e484c55000000003e394c000000008c394c00799b44000055000000983b4c0079495b8700005a0000008757400000870000888a5c0000008700404c0000000088404c540000680087494f000000810000874000008a000000888a875c4c00005a0000794c000000003b5c4c87495b5f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block22 : Impossible (0x2000a000130000001000000000000000000, 0x108022a24a300400000000000000000000) :=
  checkBlock 8 8 14 0x434700005a5c5f000000435a000000450000450000910097004a30435a5c770000006b00003a54604f00006b00006b008d3a00007f4c000079000079840000474c00007f004100007f383a00003900007f6b00004c474a540000000068740000430046479100000044688d0000008d4700770000774d950000005431004c87000000369500440000880000004a30940000009500770043300088474c0000860000004c95004d00004d774754795a7300000000004c876f000054000087000054797473280000008d6f000000007f00953c8d7368005c0000004b00004700007f3b00003c680079734c00000000474c7354605500007900005a00007d00007d3b4c0000910000005a3990798700005400004c00005c0091798775000055005a00004b00005a007500880000005a47910000009147005587794c00004f00007f00470000870047794c0084000047008d5a547300004400007f00840000797d546b5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block23 : Impossible (0x2000a000130000000080000000000000000, 0x108022a24a300401000000000000000000) :=
  checkBlock 8 8 13 0x4d7900004d005100005100005400000021001eaa3047749000000000003b00463f4777000000570000a1004690775c0000000000000030915c43770000000036374773790000770000470087007973905a4c0000003f77007400006f8d0000905400006800008d3e00000081006800009100683e4c6f7f0000000000516f6b7f594f00005a002e00007d00000047545a000089357400000079543800004f0000005c8700000000877947734c00006b005c0000790000008779734c350000734ba00000000000814f00877400004f754c0000007f7300005a4100005700546ba5000000874c004b000043004c47000000004f89730000816b94005c370000540000005a957300000000003b394c35005c87799000004c00004c8700005a00007400003f4f4c73685b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block24 : Impossible (0x2000a000130000000000000000000000000, 0x108022a24a300401080000000000000000) :=
  checkBlock 7 8 13 0x68005900007f0059604f00007d00000087970073685b4a000000004d004687007955000034000000874d3c00004a5b685a000000003e736000007f004b000087000000003b9d87004f7f73550000000047790000007988558700009100003e7f00002c00009100004d003d9947797757000000876f000000390055287300005f000000905777000077430000007400774d00000000774d9100004d884773795a000097000000003ba1478700000068004f97000068000068410079000000007591794700003b00685587740000004700950000a300918779004f735b4c000000000046950097007f876f00004a00003b007d4c000087007d745b5c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block25 : Impossible (0xa000130000000000000000000000000, 0x2108022a24a300400000000000000000000) :=
  checkBlock 7 8 12 0x7f00486f0000008d7f0000007f9b2b00950000004c3b00004d864800004400004047000000a7004791840000009f9100004800004a4000004d680084978679730000770000008d680000540000008675953a0000008454007f410000000055688d00005a006800758648000000004b005a4c9700006886000000004ca19000004700865a0000000068375a000000405a47918479735c00008400000068004b774f5f0000006b00004a4f840000004c005a6800848d00005a000073006b82750000840000005a75860000005a75008200004c0000a7738491790000005a86000000420000003b004fa148005a688d000054004c6b7f5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block26 : Impossible (0xa0001a1800000000000000000000000, 0x8022a25a200000000000000000000000) :=
  checkBlock 8 8 12 0x4c4077000087738a0049000000008300004d4387000000004f91438a7700004300470000778a00007779734e000095008900850000008a00000099954b000087004b83734e550000000095000041494c7300855b000086003a008500003a0085004a7400008a000089008a00008a00510083874e000000008399008a0000839195007547770000008491000000310049478d0000470095004c0000474e8a0000005100004c5535000031004e0000004e99009100753a47870000008d740000008d3a4700003500474c00008900870000878300004c474e41735300004700008d00003a474a0000530000004c4a004296000000470083000000424c004753964e0089000047004a004e00004e0047538a775d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block27 : Impossible (0xa0001a1000020000000000000000000, 0x8022a25aa00000000000000000000000) :=
  checkBlock 8 7 14 0x4f0051004c00008a8853000000003c9888000085000040005387515f00000000434f8a00004300538700005d790000003500009800004395570000790000004c96a35d878377000051004b000087004b830000794d00000000553c0000004c00558796830000420047000000470000a48387968d0000410000004c470000005595838788000000478d9400007700004100478d00000000879547888a570000000000954c41880000005587830000002e0000833a420051860000003f00002e4c410000008a8d000095753a475373000000470000000075478d41730000470081000000868500008600478d4183000077000000950053738d0000004c47004f885700004b007700002d00005300478d00004781835d6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block28 : Impossible (0xa0001a1000000000000000000000000, 0x8022a25aa00020000000000000000000) :=
  checkBlock 8 8 15 0x95738d00007300000077004b4f51000041006d5b000000004900895741748a000000795f007400005b6d85000000950000006d84008d83470000940000008d8a7374000051005b0000553500005b000038370000833a4787000047005b00744f53000000003b940096003a8d000000948100003a8d47000091000091475500004300003c555700000000000043913047836d00000047005783775d000000005b7f8d00008700007f0000740088007f735500002a0073006d0088000073745700006d00003b0041735b0000400000738d007400006d000000950074890041735b44000000470000473a5700000041735b498a000000000079409b5f000000518d0040000057837400007d005b6d85000000009588000055008d85870000910081000041004f8500009400000047005f8d4183740000476d00000094837700004700009483000000478a7400003f0000470039003f8a00004b3a00009400008d7442417353000000008d009436530000964700008d0000884700004a55570000530000940000004a945b470000577f6d0000008783775d4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block29 : Impossible (0xa080121400000000000000000000000, 0x8022a2da200000000000000000000000) :=
  checkBlock 7 9 11 0x810000816f8a00007900002e3b004f0083000041004f00008d7900834085000000413b000000888d00814f00009000418353000000518d003800000000003ca28d8a4000004b00518300008d00008d8100003a00003a004f9a0000888685000000004b00518d00903a000000378d418353540000000079474c00000000795b4c8500003b00850000854f495a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block30 : Impossible (0xa000121400000000000000000000000, 0x802aa2da200000000000000000000000) :=
  checkBlock 8 8 14 0x875b0000793b510057000000007900873f518500000051005b6f4900000087005b0085510000008a6f495a0000790000830081008d008a6f000079000000357975000079835100000000519f850000009b798700000000878d796f5b4e000000000000798335904e0000003b4000798a000000834e53000000004a00459c008d007700000026004a00475b005300004f0000918800794e878a0000003a4000005a0000004198538d0000945b00005b00005b3b0000000051984e8d790000003e530000005b3f400000003f00355b00310000003e534f4e87857500005700005a41000079004700414e00008700000077004a4000004d475a0000455b00005700005a4100004d87490000008d0051570000790000793e5b4e8a6f4c0000003800003b004b8d5100005179000000837900004b00004300004f410000008543880000980094000098004f00008a4387794c0000004385000043875b75000000008d834100008d796f4e00005100009a410000980000003e418d005100004c00435b87000000874a000000439000000000004e903a914d83775354 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block31 : Impossible (0xa040121100400000000000000000000, 0x8022a2da600000000000000000000000) :=
  checkBlock 7 6 11 0x388300003f5b0000005b860000438d00000000393c8d00009100003c8d2f00578374004e00000043570000415b000000380094390000880000418700004a0042578d000087559800008700003f00004e875b00004a0000004a90940000884e0055833500003900004100578d00008d005783744c00005b003600007700910000425500004300003a4a4e35000000830000009a838d4a7460 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block32 : Impossible (0xa040121000400010000000000000000, 0x8022a2da700000000000000000000000) :=
  checkBlock 7 6 11 0x3e0000884e0000470000478d840000000077958300004900758d00003f743b000083000000423e4e0000750000904e0000893f0000884b476d4c00004d000000874d8800004e6d0000830000008337000028578d740000880000008d6d83000000004d3e888700774c0000008d875b540000003a47003b0000005b47003b4c000000958300000083008d370000383a004c3e00004c474e00004c000000870000830000838d373a004c3e000000378d745460 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block33 : Impossible (0xa040121000400000000000000000000, 0x8022a2da700000010000000000000000) :=
  checkBlock 8 7 13 0x8400004c005489000000385400008c0000470057904c8d00000096000054000047a899380000004d006d00515400002e00004e00476d4c908300000000388d47000083003f000035474c00004d0000008a9f8d54740000000095009091830000848900004700830000478d0000550000478d00008d3b0000490000373e0074549c000047000089008d9a00004742959900000000003c8d5474000054008d3700005400350000008d4a47848a60000000834a0000494c00004d004c00510000755b54000000950000a6754a0000494c000000003e3500004c5b000000913a47950000003a960054754e00004e0036556000004e00000049384c000000009837004c0000980089518d54000035005100004c004355000000435400004300890000005543953e8d0000000043304a000000374e0000008d493600003500004900518d4a3a4760990000000095755b00880000005b3e000000954e0000954a470055608a87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block34 : Impossible (0xa400121000400000000000000000000, 0x8026a2da600000000000000000000000) :=
  checkBlock 8 7 13 0x3a864a004c000000898654000087005d00005d004a4e000041004a0098000000005d909a0000005d0041906d4e0000000089004e906d000000005d87983c474c000000004a903a0000004c0035919500003e004c0000904100004e000091863a4d000000414c00004c946d5483000000834a0000410091000000002900009637875d000087754f00005d00000051960000003c37750000000084950083965d3a4a0000005d4a0000350075914c4700008a0089000000439183860000470089000000003e900000009d37969e87000086008900004c00003500004a5199870000003a910000004791968a000000878600004a475d9c00000037900000909500000090954100003500003599004d87000086004a5d834e60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block35 : Impossible (0xa000121000400000000000000000000, 0x8066a2da600000000000000000000000) :=
  checkBlock 8 8 14 0x5b0000860000435b5400004f000086540000864a0000004354000054004f5b4e00000000474e004f9600a600005400429c3a600000005400004f000047904c5b000095000000957d54888a00004c00004a004f000091004f4c980000008254000000394f4c5b000091008d600000600000980000004c9800003e604a0000600000004c00609a8d549f9b85000054000094000000603c8d000000000090388d5400009000007d004a8d60370000009631007d47000000550000965138000000008d37905400000000003e8d4b540000474a609c3a00002e00009039004700000000473a8d60000088000000903a0000008d864d37000043575441000047003b000039005700003c00008d5700003847364c00004300007d3c0000608600000043603900000086600091005b0000003c00003a609a005b9f2f000000603c00000055005b38000000303a6096470000008d38000090008d00474c574a5d0000860000474e0000003c00003c5d9800004b0000880000003e9a90410000003c0038985d4e000000384b0000007d903a000000004e90944100008800008836004b000089008d0000008d9690415d474c000000004c900000000037904e00008d85383a00004d00003e00008800904e4c00008d005b3741546d83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block36 : Impossible (0xa000121000010000000000000000000, 0x8022a2da600400000000000000000000) :=
  checkBlock 8 10 15 0x3a004f0000a34100004f816f0000004f00816f5a000000004787430000002c004043790000000083000000880000354243870000830000838694406f5500000041007900003e00003e796077000000770000a30087007700006040410000403a43000060008800004183000088794b6f00000000869f730000008641000043797700004000008d00004183996f94544e00000000004e00004c409500004c0000008644435a7900004c0000794e000000867954607700000081000000004b9b404e55000081000055000047494c000000434a0000474c445a6f0000002c40000095003d4e0000870000008677790000377400007900864e00004c00744954000055008900004700554c000000007454004c334900009500006d6f00004a0089740000470000004947904c445a738a0000000088894c00000000864f60000000904c83770000430000003b00378d0000834400008d4c5a735d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block37 : Impossible (0xa000121000000000000000000000000, 0x8022a2da600410000000000000000000) :=
  checkBlock 8 7 14 0x3b00007900000079733a000000424f000042007900007900003a83510000866f4057000043003800000000949000873779000030000057386f000000008c3a4360544e00004700006d009600003b5a4000004c00005a4000877900005100004c00004c436d00000051004c400000406d950000009b004c0000004c9b409500000040956d5a6f00003a004c004e00007973000000008c3a4354608a000000395700004e0000007f00474c578300009600008600474f605d00000000816f5a00000000890079570000795b4c00004c000055004400000000499b884c3300004c795a00000088000040574c000000448d008100004c0044955a6f8a00005a000088000088000088895a00000090910088005b0000885a454c5d00005700005500513a000000475500000000435a4c5b000000430000865b38000055280000009000003c479a005b4c575d0000008d000000540057418900002c00540000499000400060950000900060798a0000000049578d00005a0000552f0000007900559000000038968d57835d7300005a000040005a00005a498d0000003b005b95816f4a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block38 : Impossible (0xa0001a0900000000000000000000000, 0x8022a25b200000000000000000000000) :=
  checkBlock 7 7 13 0x5c008d00003b007f00008d0000484e00008d00008d4800003a4e3b00004e4aa100000000879a8d004800003a4e00004c0000870000798d485f000000003b9a00488d4d2c000000998a0000a18700008d00009300004296879d0000004c8a7f474f0000860000004800428d0000534e000000474e8a00009d0000890053918687000053004e0000004791004e83550000470000965300550000384a5b7400000081470000850087480000874a000000479e4c6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block39 : Impossible (0xa0001a0840400000000000000000000, 0x8022a25b300000000000000000000000) :=
  checkBlock 5 7 9 0x6f86004a0000000000890087355c424c00008d000043008d00004c474a8a00004a0000420000004c4f390000970093000000938248866b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block40 : Impossible (0xa0001a0801400000000000000000000, 0x8022a25b340000000000000000000000) :=
  checkBlock 7 8 15 0x758636000074850000870049009a0000748534000000870000008d0049730000000000439c9183000082876f007500000049825c99000074859a3a0000000047878800007300000000493c3500003c008800000000820091830049999a476f3a4c000000006f594f0038004c00008d0000486f0000004500486f5900743a4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block41 : Impossible (0xa0001a0800400000000000000000000, 0x8022a25b341000000000000000000000) :=
  checkBlock 8 8 15 0x6f3a00840000478a0000480000843a0082008a8d00008a008d0000000075888d00820000003a00003a8a8d0000964e000000879500006f995c4100004e0000003a5c824835000048000088000000878a373a4700008800009e00000042354e876b4c00004e004700008d8500000000917542004e008500004e8a74000041008a00008d008400950000000091950075879e0000004e00008d4c918a47770000340048000089008d00008a4e7400000000879600884200008d0048000088753a0000340000753a4c477300008400007400478a000059008200004200003b4e00828600004700000047494a0000003b0041994e8a8d0000004da30000003a8d00004d0000009142828600009500009d8d47000000828600003a470000008242480000254e599900004d8a8700000000009587008d9a0000004200432d008200004e00002d4c8a9147776f000084000000474e8a0000009e910000004e4100960000003c00439991867500008400004700000095284e8a7700004800420000004c29390000003a93000000009e99288a000096008a9b4e00000082370000000000884100491f9d000075430000938242000000484300284e86856b00000000850000854e8675000000003c868500009600003a484e745f4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block42 : Impossible (0x100a0001a0800000000000000000000000, 0x8022a25b300400000000000000000000) :=
  checkBlock 6 8 11 0x550000514e00005100000086000000400000514193594e4f5f000000590000490000000040004193594e5f4f000049000000007951404a5b74000000413f000000752800009300008a3a2f00003a008a00002886414e00004c00860000004a4f0000874c9500000041008140007f000000404a4f495b6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block43 : Impossible (0xa0001a0800000000000000000000000, 0x108022a25b300400000000000000000000) :=
  checkBlock 8 7 13 0x518800007900006b0000410000910000004043006b879673514c000000004391870000000031004c893b000000884c41004773006b0000003b00a40000009387416f0000756b594f000040007500009c00004500954b000000894b00000040874300002800880000409635830000790000968700003f007f00004000009a2c4f00004087893b730000004b91000043870000004043000000404373950000004000004b8679000043874d000083004b596f5500006b00000073006b40000040006b4f5b000000438700004a5b5c000000004d007f550000550095007f0000957d5b6f00004a00003b00007f475500009500003e895b734c00004d0000008d415b0000470041730000006b730000007f4000004100000040416f4c0000007340515b4a005c490000000000373e414c00003100007743003000006b0000739600434000002c00734c00000040930000009d99007f000040004100003d3b876f00003a6b594f00000059400000003b000000873e7f897300000043870000004f00003787400000007f404b596f554e8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block44 : Impossible (0xa0001a0440000000000000000000000, 0x8022a25ba00000000000000000000000) :=
  checkBlock 7 7 11 0x7d874c000081007d6f006b0000940000404c000000944c6b850000007d8a000051000000794f5a0000404c8500005a000000488d4c0000005a8d8a6f0000007900003e00790000003b9a9385480000795100000000004a943f00007f0000419448854c6b490000390087008100005a0048008685000000488100004600480000418a8d6f53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block45 : Impossible (0xa0001a0400000000000000000000000, 0x8022a25ba40000000000000000000000) :=
  checkBlock 8 8 16 0x6b008300008d0000400000003b9b4e7585000000834e000051855c0000009600009638000087774e5d0000002f9a00008a006b000086008d007700854800000000973c000000799b8d000051938500775a490000009375000000003b93758900004100003b3000007700006b7540000000750077964c8a0000000041980000418d00004100898893000000419300003e0000403b9b748500004100008500009400008d00888593006b51000000000000a12e4100009347000051408a75000040000000480000482e00519300000048936b2f000000930000936b750051418574594e00000000758d4800000041754e000046004c00004c00464d00004d8a0000000000003aa89b003748005a8d0000003a8d0000485a86000000460000413c00003a0000313c4c870000003c48374e850000004100002d4c4e00008d003300004e4c87757453000048000000878d790000002e4e000000003c484e5300008600470000474e0000005300852e0000007900432e003a9148000047000000473c4e4c87745d4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block46 : Impossible (0xa0005a0040000000000000000000000, 0x8022a25be00000000000000000000000) :=
  checkBlock 8 8 15 0x7f00006f798600008600008600000079449b2b000000452b00000000799b002f3e000046000074863b49930000002f93558500008100004200558700000000394f940000828600005546000055008700810000810000944f96370000430000828642855300000085810000007443008287000000003893830087000000748753555d0000810000550051790000007d40000000954057004f000051007f00000087007d51000087007d5740440000550000300000007d2d00007d3f4000555700009400000057407d51498a00004800008400009b007f00408a3f00003f0000003b4100008a00a03f945700000036004057558500000087000045818a00004f008a00008a4300008a004f00004897948500000043008a870081470000000037854855530000850000008a9100814700570000000048918300007f00578500008a0000003b8a57004887555d4a00004700008100000000354295000046558753000000009b95870000007f819400003f0000005557930000009b004a57007f814900004200004100004f0036399400000037485553000039000039570000005781360000813f00000000009c95399b007f8744850000940000578500008300000057558593000000478300007f858100004100530000574700003955007f000000395585875d4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block47 : Impossible (0xa0005a0000000000000000000000000, 0x8022a25be40000000000000000000000) :=
  checkBlock 8 8 13 0x748a00008a00854f000000854955000000748a0000009500003d6f77008600854f0000003b8700000051008a8774006f000000954b003b00004a9400004a8583554e0000005500940000007435000000403b55874e0000000088004d91000000473599875300003f0000880000404e0000004996000000394e00499b00003a004e383e000000009397494a55854c00000000004694758500003d00009600004051750000758600008a00009800940042008a75854e0000004074000091006f530000008700008300003b008a87a40000000046873c53000083000085873d740000000099408a000099830000000093a44000009100992f00004853876f4e55590000003a0038000047538700004a0000003a91000091008a4e00003a0000960047534c000000003a470085000000a1258a914a877400008500003a00009193000088009400384c47000087000057850000008700003a573100000087469591007f4a835d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block48 : Impossible (0xa0011a0100000000000000000000000, 0x8022a65be00000000000000000000000) :=
  checkBlock 8 7 15 0x4f000000854e8800004b000089005c00003c00008a0000820000829442358d534c0000000000004200483b4f320000004c005a35000000489a00004c0057000000483b4f94828d0000004a3b5500000055004f48868900008d00810000373500000085008d0000850000558d37004f4886535b00008d00004e4b000000364c00005b00004e4c3553000000000091003b4a5b550000860000864200550000008643004a00008600008643485b532f00000000004b94488600004b0000860000598953840000000055a15b813f0000004a004e00009836000055488d00004800000053430096810084000000004c489600004e00004e4c398da30000000096480000434c530000810000340000794c964a0000004a96300000840000002c4c965c00005c00910000558486000096003900004a005ca200004100004c5c0000004c399a0042488d944783000000005c4c00004c4b8d000000464b00004b470000930089885900000041005985004b000000485500004ca3009400004800004600004259a30000004755944b8d837f00004b000000003b00539d5a4f00007f00004b0000355384990000570000004e3b00002c484f94000053005700004b7f00004f8a470000530000005c00287f940000538a4c0000004b000000488d534c83000000424f00005a8d7977 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block49 : Impossible (0xa0001a0100000000000000000000000, 0x8022b65be00000000000000000000000) :=
  checkBlock 8 9 15 0x83000037934e8700000000a85a840087000000534e00944c00005a008747007f00000049005a4700005a8d0000000000004ca4999a0000000047999a4e9387794f0000004a8900000032005a8900000053488600007900005a004c7d475b0000004e004a00000048000043479100004c8800004c0000485a00008d004c4e3753550000005300862e003a00000000538d0047a300004200003a009547914a000000893b00003153000047000043532b00003b00595700003000480000470059000047533c3a4e00004a00008d00474d00002e0000913c00880000550000988d2800002e0000004e2e4896534c00003d000042004800888d0000434700000000988d538500003d0047000000473c4a8a5a4f000091000043004700863700004700008600002e4353000053554800007d008a0000000095578a554a0000000044000000382a004a8a9647000053000000578a47554c5b8700004700003f00570000003a4c005a00003b4a47000000009a4a8d008500004500810087000088479153550000340000009400009400819600003b00435a5300008500009600943455480000003447000000005794810087554a0000470055000096944c5b8374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block50 : Impossible (0xb0011a0080000000000000000000000, 0x8022a65bf00000000000000000000000) :=
  checkBlock 4 5 6 0x9351840000770000460086000086516f4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block51 : Impossible (0xa0011a0080000800000000000000000, 0x8122a65bf00000000000000000000000) :=
  checkBlock 6 6 10 0x778d00008900006f86000049004c944e0000000000964c3f5b850000890077006f00000096830000004c9600003a00420073828d47000000960055830000556f0000420000852e5b86000000428d009300008d00960085830000836f5953 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block52 : Impossible (0xa0011a0080000000000000000000000, 0x8122a65bf00000800000000000000000) :=
  checkBlock 8 8 13 0x8a00000042004753000053005900007382578d00000000845953830000570000009b4c007d00284d0000008d94000057004c8a4e00008a000000004235918100830000004d8a4c00008446536f00005b000000538d00005b859400000051004c5b0000005140000000003f445b0000533a4c6f8a00000000004c0043a100000043937d8a6f005900000000006f004a8a3f4c5b00005b00008d6f00005b00008d6f3500000000464e00368d47000046006f00004600003f425b5953a341000077000088000000574c00004700930043517700000000414c0051445b00004c0000434d00005a7700005700510000518400000028005a4300005a774d446f8a0000490000008400833f5b850000830073000073004c0046470000008600886f000077514300006f00000043284c003a574e00006f000036470046000000515b00004c00464700594400004c00004c0000895b9442000000550046004c0000820046428d00007388000043000046590000824783000032000086280055004c0000880084466f3a0000008d7300005a6f0000490000006f445b860000750083470000006f4600003f004600009600340046425b59415395 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block53 : Impossible (0xa0001a0080000000000000000000000, 0x8022b65bf00000000000000000000000) :=
  checkBlock 8 8 14 0x8500008800007d00834b4e00008d00004c000000474c870000940000913a00008100003a474c00009e00003f00474c87000000469a48536f55000087004a0000410000957d4c00004b000051000000517d4c8700000000598d00009b00957d4b00007d510000350000a07d0000514a4c414400004200004c004241004800004c0000002e420041000046480000485559810000000046004c009135950000480046550000000095354c8a87535b00005a007700004700005b009700570047958200004100004d0000550000405a0051470000008d5177798400004200970000004700978479860000007946000000914c0000430057879600003a0000350047790000003aa04c000000a2794688000075007900004b4d000000798649000000470000968d83000041005100003557894c944e0000004100828d00000000444296005b8700003a00490051004c00008900005749005100000077484c9400008d000000578d950000910000004c9995878800008d00875b00000048000046005a958d00000000919600889500003a000095430000434c00005a5599876f35000041000000445b87000000485b000000955b429486000082005b00550000950000428d000087008d4c0000835500008d490000460088753a00009600004c00005749000083948d00004c0000439987410000005b2e0000557548475373 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block54 : Impossible (0xa0011a0020400000000000000000000, 0x8022a65bf80000000000000000000000) :=
  checkBlock 7 8 11 0x770041000077484900000086734f0000858800000000348600003400860059949600468300004400460000464151000086000000004600428d8800864f000000864900008d4f000000864944000000864f00008649004d489400004900000086494100008d00774f000049440000554a8a6f0000004100008d4f3400004f4a00008900414400008d00864800000086448a00004200008300000048989300004f00480000003435423294000000480000440048833700009300414f8d00003700009c4800004800970000344f4286855b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block55 : Impossible (0xa0001a0020400000000000000000000, 0x8022b65bf80000000000000000000000) :=
  checkBlock 8 7 15 0x440000424800940000444700006f008649000098000049000049009198770000004900949800867300007388000088003c0000824800003700008242008800000088303c4647000000988d0000470000474a8a00008d0000470000474a8a7374000086000000473c8a000095004d00004d8a8700003c0000480000003b9800864225004d00004800004200002e4859940000470000744a8a8d000000003b989d0000009630470082000047004a8a776f4f00000048730000004f4a000086000073944800000087850000878a3c74000000004f9446000049009500870000008d00888a4f3c00486f550000009648000000554881000000558700448a00004100000093330000488600004855378500000000838d9600008900009800478d4f00000055740000744f00448a7300008100000048818d0000330074000000868d448a6f5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block56 : Impossible (0xa0001a0020001000000000000000000, 0x8022a65bf80400000000000000000000) :=
  checkBlock 8 9 14 0x4600008d00863400006f005b4000006f574100002e0000824600007f4a0044000000004379004f6f000095004a000046000000865543790000004a794f7340470000000000484f0000440042958200740000470084000082867973000000484f0081000082866f4d00006d00004700004d6d5700006f004755000000775100005100005b7d4a00000077430000006f4a55474000006f00004a57000073000043770057404400005b00004377000000004a31000077430000885547000044000000574a744d739500006f00007d0000440000860000437d406f5b4100004d007700005b007496000000004d774700007f3f2e0000410000517734000074000000517700004174344a00000000004a6f00738d4d0084000000470000003e6d8d6f770000004d6f9d3c0000005b0000946f4100000032002e944700000000936d510000476f77404f8a00007400007d7f0000410000570079935b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block57 : Impossible (0xa0001a0020000000000000000000000, 0x8022a65bf80401000000000000000000) :=
  checkBlock 8 8 13 0x434077510000004da300000000419ba3877400000059004da30000594000000040597f000000a395776f000034000047000088007374000000009b884d00476f3c0000000095478800000073476f405500004f00004f34000000940047744a00004a004700004a6f405b00004f0000775100000077510000554d000000407f4f6f000000974f00400000404a5b6d000040004d000000003f7700006f410000430000437700739c4051000040000000417400000073330000007d6f4140515b44000000007941000059554f0000810000790055875b0000410000009441830000837f6d000000007d004a51570000400074000079003f00870046000057004a00416d515b4485 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block58 : Impossible (0xa0001a0040400000000000000000000, 0x8022a65bfa0000000000000000000000) :=
  checkBlock 8 7 15 0x890000558700460000960000008d967300008100000059828d6f0000008d0000004783813700000000004f93598900813300008d00830059966d0000006d0089a3000000004283007347000083006f598d3400006f00008900557446940000004f00370081005546000094000046820097000000000082934f8600009759966d8500008500008532005500006f000055873500000000424f2f000083004f6d4700000000344855744a000087000048000087398500003f0048550000000039429500000042398d000000898d480000470000398d4f730000000000009a008887423995000000a341004800000042a20048820000368a8d00000000350046008a873f0048556f00000000859800003542410048000000003700369448470000009448556d4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block59 : Impossible (0xa0001a0040000000000000000000000, 0x8022a65bfa0400000000000000000000) :=
  checkBlock 8 8 15 0x8600000057739541000000004f00005579840000824c7347000000007389008740000047000000006d89007d007433405700007400404f000000006d3300414000000000953f00007487000074510000000051967441405700005100004b00003d40744f440000410000a37d000000744f0095730000740000417d6f490000009700009796870000896d00009500004100950000973e00748973000000003981007f410000957d6f0000410000000087350074890000474f000095000089350074417300000074009541000000008721003733000087005100003f00512100003f37417d6f000000003fa0890000937d000051003f410000514f6d440000006f7d0000006f007f00007f7d3f41494c8a000000008759550000790051440000004f93490000007900000083000049469394510000410000000000414f93940000004f4479510000940000948a000094000000945100879ca0574000554a00008a000000008a004441873900400000810087554c0000004a94004c00000097948300004f000057510000004a003957003600000083943f000041000057004140514c00000082008d5100000059824f48446d85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block60 : Impossible (0xa0001a0010000000000000000000000, 0x8022a65bfe0000000000000000000000) :=
  checkBlock 8 9 14 0x46005100005574007f4f00000046740000002e0000009491428200000000473a9c0000008d8242876f0000000046740000008700009300008294833a6f9a550000550000003f428500005500000000934f428200836f6d5300000000538d85000053470000850000853b510000004700003c40000057004185000093000000419d750000930041853b00004100460044003c00003000003700412e3100004600004100753c00483a53877400009500003d3b000000399553000042003d7f00009400009d008a000096007f942600003d009900874100003b000091009d99008700003c48538d6f000000850000910048530000004800875383740000870000374f0000488300000088008395004f4b0000460000243a004f00003a48536f5500003a004f00004f51000000414b004700000047410000890000413a00554f887f00003a003f00550000518583000000944f000000003b4048000088000088008a7f4f26000093008300008300488d0000003a7f000051408a41000000003b4f9900480083536f6d4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block61 : Impossible (0xa0001a0000020000000000000000000, 0x8022a65bff0000000000000000000000) :=
  checkBlock 8 9 13 0x8941004c005100009500000095418587000000009600009b998d416f00003d000000518a007f8d00009100516f770000003b00008a96003c0000830000893b4c870000003e99000099950000008a00999500814d6f55000047000000003c95478800004d6f00007f00003a0000749400009500009577998d41000000003f00778a0000000091954700008d7787960000470053003c3a4c0000740000004c950000740051007f87350000008d00009a889500003d000040004a358700948300000000356f950000009574874d5500000000998d4200009474000000518d0000008d893d0000006f95008d860000003f940000944074410000000051008a3e8d774f730000006f4d009400008800000051776f4300004d5500004400008d0000516f0085964c00005300005300005300004a00957d8a6f000042000088008a6f0000008a7700006f4a493c3a0000008d4c00008d7f000000003e516f000073007f0000003b2c9400003e8a8d774f6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block62 : Impossible (0xa0001a0000000000000000000000000, 0x8022a65bff0020000000000000000000) :=
  checkBlock 8 8 15 0x6f84000051000095470000470095380000009495748a00004900000000498d7751006f00000000518a000051000043878540744f000000004d6f000000477395495500004f000000404900000030493a47000000384700550000008a770000008a7795400000008a774f5100008d000053000000470000957d2d9c000000493c3a004f8a6f6d0000004d00778d0000007d00776d00008900005100002c005587000095479700009500004700009c00a4554d88730000950000975500008800004f00518973740000002b3600006d3a002800004700004f6fa000000000003a7f0087733e000000008d96770000a0003f00007f870000405173000043000077004773003f00516d2a9c4400005100000047007d6d4a0000770000003c470000003c3600444d7395000000364d0000004d007773a000007d0047000000006f7d00776d0000950047734d3c3a498a000087004f0000003b0000447d400000008a7d7f6d85000000394d000000478a00000000478a3c00828d490000000098449400004200000085493c3a000088008100008d7700003100008d7700003c493a476d534c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block63 : Impossible (0xa000520900000000000000000000000, 0x8022a2db200000000000000000000000) :=
  checkBlock 6 7 11 0x454a00008c000099870000834500534c4e000000914a000036000000354a414700004c00007f007d4a4e00004c00850000000030434a000045008a0000004c4a918100004a008200004a4c7d4700004500008500824800000091870000910085434a86000047004a4e535b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block64 : Impossible (0xa040120900000000000000000000000, 0x8022a6db200000000000000000000000) :=
  checkBlock 7 7 11 0x454e0000004e00004e007f0084004c2c4f7700008700004100774c0000004c83555c00005500004300554f00008d00004f9648000000438d0055000000a38d000031915c4c00005c00008d430000004300885c36004a0000900095008d0000009a0000439583008d8755000000394c0000424a0000004a4200454e5b350000005b4e0000000034434e8d000055005b8700008d005b837453 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block65 : Impossible (0xa000120900000000000000000000000, 0x8026a6db200000000000000000000000) :=
  checkBlock 8 8 15 0x82005f4e0000005389000048000087004800008400534a3a0000870000a1374c4700003b00008700895f0000003d8900009337590000310089000095008947534e000000005348890000004d0000000048315359998d0000530048000000530093482e000000484d004a9a8600000089008c5300003a0048004c000029003c004c4a9a0000000087535900003a480000008c820087008d4c374700003b0000455f000093000047004b3759000000422800002e48000096470000008d39000039420000000087293a4759534e9d000000009a8c00008d0089474c00004e00008c4a5f000093000000008d994b0000864e37597f00004e008600008d00864d0000004b8d5f794f000053008100005300480000005348814e00004700004e00003a4700009600003a4800470000005937008c4e00858d538700000048004700004f00004f420000003b964e8d530000004b470000005c00008d429a00004e0000004247459153835500005500008600004700863653000000009648000000839643000000004387000091839634534e00007d00004300003847004e534a5b74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block66 : Impossible (0x100a000120840400000000000000000000, 0x8022a2db300000000000000000000000) :=
  checkBlock 7 6 10 0x480000004259005f00005900009f370000455f4800000036450000003782594f930000420000425c000088008c00009a004e4a00004c543e00000093000048552659870000480000485c00008700970000004e4800005c879f4300004e000059485574000086004e000081004e4c0000004f54004c0086000038004c4e1b00007500008c00388600008648000042000000004897862b4e004c266b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block67 : Impossible (0xa000120840400000000000000000000, 0x108022a2db300000000000000000000000) :=
  checkBlock 8 9 13 0x4f000091869300007d00004e0000497d00005c59a30000000043864a004e358700007d00004954003e7400004e00000000834a4e000045413e0074730000005900004e5500000043004e35958700004e0059000090450000480087558100004a00480000003f874e000093497d6f00008700007d88000075000090813900007d0000003e000000916f364a3586000075008700434e6b00000042950000474f0000000035005c95000000913655870000004e3e000000393e5581000000003e31877d6f0000870000004e870081950000003141004e7d6b4c0000540000914a0000434e00004e5500005581000093000093000054004a0000964ea3877d00000000009531004c354e00004e550000000047313e00003b0000008d543e4c410000890095008d4f73000000003133000000863300003f4f284a00008d004a00005500007d843e4c00003f00000043007d35874e6f000000454700003e00007d388600004500007d862800000037870000004547810000887d5400003f0000004581434e6b8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block68 : Impossible (0xa004120801400000000000000000000, 0x8022a2db340000000000000000000000) :=
  checkBlock 8 8 14 0x4b59008700008100874f4200005900000086324f4e00009a0091008700008700004d90814800000000839181000043005c0083000088000088877300810000004800008836005987000048839135000000880091834b3a0000005c000047843a0000009181000095870000880000003a0048ae003591833e000081003a0000900000908148000073000088003e005c918736000000428100474f4c000000958d00009100003f4e0095830000003f3a000000823f4e870000350047007300008749005c000087000087007395000047007300003591833e480000008d42000000000043864d00000029473a4200004200008c3e000049000049473a4c8700009500004900870000350043950000432d4200004c000087494d4836000047004b000042480000420000954e000047000074004291488300003f00003500424800002d4787590000002500004e000043428600004d00004d43888d0000005988000091008682874f99000000004900953e004f4c000038000032003f4f000059874e8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block69 : Impossible (0xa000120801400000000000000000000, 0x8022e2db340000000000000000000000) :=
  checkBlock 8 9 14 0x8d598500003a004e00008900333b00004e59000091004e0000420000374e3b00004e000042004e00004e86915900858d000000963a0000964e000000004e9900004e0000963a37910000008d0000990000963e9c3a9a00003a450000890000473a0000005c470000000099963a42915948000000480000425991000097000000435991998783740000880000003c0095880000474f890000004e004c003a000088a0958700008800004e00003b000045478889000047003b8d00003f00004c0000364247950000004795000088000000493a00003a3e000000473a5c9a31000097000074003e834548000048000000833f4e0000830000488d00004c3e0000004388004947360000000034004c00004c824e8300004e8d3b8700008d000042000000753400480000754c88474f9900003e00490000884e8a73 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block70 : Impossible (0xa000120c00440000000000000000000, 0x8022a2db341000000000000000000000) :=
  checkBlock 6 6 9 0x910000004e41850000009d930091008a778600003a00008c0000378685000043000043000081393a5400008a00480000410000008548373a0000008c00314100480034264e74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block71 : Impossible (0xa000520800440000000000000000000, 0x8022a2db741000000000000000000000) :=
  checkBlock 7 6 12 0x4e740000889500000000004e0042411f8600000088410082470000000049004d9986000000860049994791750000004e0000004c3600007400453a9b90000047006f8a81000000548a0000840000548a47000000009743000095458a4e00000000a2999d000093006f9186770000290000004a8a9700005400000045548400004300000034884100003c454200000054004c2900008a0000368497399b0000260000753c0000324a000043003c54000054000088004342ae0000008c2600488286000000378600004ab00000000082004c420000004c9697268c000093008a008c744e85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block72 : Impossible (0xa004120800440000000000000000000, 0x8022a6db741000000000000000000000) :=
  checkBlock 7 7 13 0x950000867700004e00004e0047004da300000000003c9a479d000047000000434795917787000074000000484547004e810000005900000042004e59000049470000005432004700598c82000041008200004e430091868d0000000043328d00004d0000914300004d8286000095000049009d00438d4700004e009500009100003b9d8d598700004300004e590000009e9100950000438d4700004e820000009143000000438d4d8677990000002d3a00003a4900000000398d004a474c0000770000004c8c8d000077000091004700598d9900000045773f00874e8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block73 : Impossible (0xa000120800440000000000000000000, 0x8022e6db741000000000000000000000) :=
  checkBlock 8 7 15 0x330047000041004e850000000000544100474ea3008d74000000439100000041548a00000087930000899700910000004e004237000000824d0000428d9100004200004d008d00008d004d973700004d00004200438d9132000000374d0000374e4a990000008d37000000454e00004d4a918a86000000002d3654000000890096008230420000004500004593324e000000324e8a0000910000004e41008a8d000089000048004e9145000087000000914599753a0000008d4100003900008d00392d007591000087007500008a8d374c47000000009132000099870000424a00009948860000004a86004e000000874e3a000000323f000000913242004a000089000087294e0000003042004e47992d00004300004348004e000043000000004a9a2d000043918730000091000000009391344e8a8d0000004e004787008900000086000037009a8d9d9975597700004500004800428d000089008d0000870089008d4e74000000365400008900008230420000324e00008800004500324e8a00000000000049874a308d00004e00484500008700009189000045004999753a0000007700873700002d008895008d0000008800372d754c4773 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block74 : Impossible (0xa000120800400000000000000000000, 0x8022a2db341040000000000000000000) :=
  checkBlock 8 9 15 0x478a000000476b43000036005c0000350075473a000000004399420000548200004a7500000074545c87000000952f0000005c00473a000000545c0047827500005400005c4800006f00479c000035003e005c00008c74870000004a0054005c87954300003900950000009900743a548a8d00000087370000009691350000005c429500009d00004700009000004387889541000084000035004e876b000000753500008c3e0000000075354200004b3e2b0000544e0000007500005149355c000000898d00008935000037754700004900003f370000003a5c008d84003b000047000051007500008c883e544100003b00000000313e364700003f5c0000003b8c005c420000750000003e314700009d00003b755c0000350000003b355c423a000000373e00009500475c000037003e3b4e48000088000087350075004e6b990000470000004e9d0000398d3700009684000000548d0000000043998d350000008800493a0054470000470000003f374e000088543e418a4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block75 : Impossible (0x100a000120800000000000000000000000, 0x8022a2db300400000000000000000000) :=
  checkBlock 8 7 14 0x410000000000829c89008700004500554e595b000000005100438d9b00005900008600594e4f0000004a510000009b350000355c4c000000792b000000513e4c4e5b5f000000009300004e00000040004b4e41455f4f0000007d5900000055485c00005c00a000008a7d4a0000007d4000007d5c00008c005c5f49000083000093790000008345554e5b74000041005f00004500007900000040260000009900848a0088329b00000036790040490000003a8c0000323700000079003a3200000040792645004c4e410000003a4e0000004e974a00004a0075000041004a3f00007500000074264100003f4a00004a994e370084594f00000096000041590000954a4f0000004a00004a7f264c0000004045000026008c000039403e0000008193410000003387003f007f4a00004a4f00004000007d007f4a544900004300004859000000004f93794a00009300007d5f00005f792b00007d0000820000824893830000003f00008c4526000000549b3e4c4e5b6b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block76 : Impossible (0x2000a000120800020000000000000000000, 0x108022a2db300400000000000000000000) :=
  checkBlock 8 8 13 0x7700000096430000416f5f00004c00004a00004700004700790000993b3e000000437f456b517300000000732c0040000079009500000040790047456b99004c00000041000081000099790047456b0000006b455f540000930000776b000000004a9d7f00004a00003d7799370000340000004a7f9d000041007700008c004a00004a7f9d9900003d3f0000009500009d3d93876f594f0000009600004387000043004b796f0000004f00000096004f408700007f4b6f595500000040000000a20096a37d740000003b5c00000040004a7d00004055590000009300003b4c7d5f6f0000740000004a596f004c4f000000006f7d5c0000009100004c0000a7497d008d6f5f7900008100004f5f000000903d4a0000a00000004a7f45006f004743000051005400005140003800000054915f0000904a796b5b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block77 : Impossible (0x2000a000120800000000000000000000000, 0x108022a2db300420000000000000000000) :=
  checkBlock 8 10 12 0x7f00008400003d006b9940000000517f00006b006f00004d006f00007f6b994059000000000000406f79956b00007400007f003d6b0000006b8400006b7d40510000007f6b00000000957d004f6f006b40595b000000004d876f0000007d0000876f4a5b5c000000007d5b000087000041000041007d4a5b5c6f00005f00007900009b964a007f005c774c0000008d47000084400000004500004700403a00796b730000006b6f00006b00007400007f6b310000006b867900006b00006b7940515b000000000000354379405f4c0000000000477d5b000041004773740000790084003a0000950084004573000000797d000000797d000041964a5b6b540000000000794a7d5b5c49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block78 : Impossible (0xa000120800000000000000000000000, 0x2108022a2db300400000000000000000000) :=
  checkBlock 8 10 13 0x510000000000359082000095007d6f4b5c00004a0000836b0000008800008831000047003b410000007735794c5c0000870000876b000000404100003100002c00000035002c2e87000035793b5c4c51730000007300473a000000770000410045790000320040004754866b000000750000759377000000770075866b0000006b008d0000823d77000093006b75370000870095000000879d000032004a0000822328003b3d00003b00000041884b8d6f594f0000000043790000830000008337870000004b9b7900000043000043793500004b3895406f0000950075000000004f867f00004f008700003f8300004f4b00008600000087839640a46f5955 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block79 : Impossible (0xa000120440400000000000000000000, 0x8022a2dba00000000000000000000000) :=
  checkBlock 8 8 14 0x4a00000045544f0000860000005c850000004c3b00518d9a00000085004c000086943b00004c00864f00005c009c4500000000323e008685009451934800005c00005443000043005c0000003b5c4c8a0000004f4e0000460000004f3b4c00004e43540000465c0000003e4c00003b4800000000353e4c4e000000004e46355c9a85870000003700754800000000948100008775480000000028814500008775543900000085488600004300003b0000380030310000938a00750000003054854c000043004600008c4c004548000000750085480000754c4f4e000000540046850000008a4600004e00004654430000000046908a0000853b4c870000810000880087750000810075940000360000009436460000753785485c7400000000009f009b9448810000004c00004c54410000984800005c8a8d00008700480000930000430000003b314c874e000000005ca3878a7d6f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block80 : Impossible (0xa000120440020000000000000000000, 0x8022a2dba00400000000000000000000) :=
  checkBlock 8 9 13 0x790000816b00006b00740000795c750000004874000000907f0000748100836b45000051004f00470000470000474f0079820000004f45000079837400007f008300008300003f004781450000009126756b4c00004900590000004c8c006b8100000098000049488d796f00006f000000404300005400000096a3314c0000936f7d0000007400437d00007d0054003b4c75000000004a94000074540000003747003e4c754f00007d000000967d00000000a1a096754c0000870000000046354000868d000000384c008d7d6f790000003e004a003800000075004a940043000000759179a0004640000045007d546b8a0000005900003e4f0088000000864800003e40004f792b000000513b0035000079003b000000454800008779389800005100008800009b7900483b004f3e4c0000a00048000083430000947900007900003e4f0000003e4f000000a29800002e0054004f9b878c00003b005c00004538464c74000075003000003b00007d2f0000344a4800007900970000004f9700793e0000407d2b00007d830000003b490000740040350000004000003f45359b00003b0000934500000000008c3b49000000978c45a026384c6b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block81 : Impossible (0xa000120440000000000000000000000, 0x8022a2dba00420000000000000000000) :=
  checkBlock 8 8 12 0x7500007d00758700006f7900003d000091596b4a40005c0000005c8700790000967d0000007d40007900000074007d00003b5c330000330074000096009147798775000000790000915c8700450000003179005c7d6f4c000000874800005c51000000004a0000799498000079000098873540000000883500485c4c0000005c510000410000484000000046480000008a91875c4c74000043000084400000000036910045404c6b8500000000454c81000000814800007f0000008c7f454c6b000000514800000000514079000000268d006b00008d793b0000810000488d00008d000074815a414c6f000000007900003d0000937d6b510000795a40005c000087000000967d79000000005a8d41000087007d0000000035405a8d796f4c8a00008700007900454f0000485c0000795a00009b000041004840000045000093000081942e5c4c00000082007900454800003b0000003b3f00003e4800003e0035364000003600003e003b00003b41487f4c6b8549 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block82 : Impossible (0xa000520400040000000000000000000, 0x8022a2dba40000000000000000000000) :=
  checkBlock 6 6 10 0x7400004500003e00004000004075414c54000048000048794900000000854574000000400000000097934175854c000075000075855900004c0045007900004c008a75514e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block83 : Impossible (0xa080120400040000000000000000000, 0x8022a6dba40000000000000000000000) :=
  checkBlock 8 7 15 0x365400009d00004b75000000450000510075414b404c00000000938100000079888a000079003d8500008100002b003e003d85485a4900000000004193854500000087007900853b000087000087790000002c00409b85414c00000085450047000040000040003e0000400000983041854c54000075000000419385594e00005400009100884c00003a005400864d00004d8a0000009a9b004d00004d008a8d000030008a0000008d9448000000483600008d3a00003a3354390000370000488d00454e810000000043009b97810000000000874c5400003c0037480000335a9d00004800000088264c000054005a41438d0000005a008854000000009b2b00002b00002b003e3a378d488600000000412e0000008d3c4c87000000003c43004c87880000003c48374e8500005400003a002e48000043004100003c00008d3b00002e008c414c4e00008d00004d004833000041004e4c877553000000484e0000004c00003c484e530000000094485a0047000000539000004c00003753484e81000000008d3a4800008d00000032433d004700009d00005300438d0085485a0000004d0088470000260000003c434e534c875d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block84 : Impossible (0xa000120400040000000000000000000, 0x802aa6dba40000000000000000000000) :=
  checkBlock 7 8 11 0x3e00004e5300008a000098008a53000053004e007f5d8d00004c00000045940048495100005a000000008a8d4c4e000000004d4c8d5d79000079000000414551000000418d00003e404c000000008854470000450000454851000000853e00008a0000008993853b00003b00008a470000008900008c004041853e544c4e0000004100003c004d3e8d000000373e000000373e8d4e5375 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block85 : Impossible (0xa000120400000000000000000000000, 0x8022a2dba40040000000000000000000) :=
  checkBlock 8 7 14 0x5a00004d0000576b00005a00476f9100005a8d00005a0000470000516b910000778d840000006b5700004000009b000000350047366f435a8100009b006b008d0000008d410000004391770000775c8200834e000000009740007d0000008740775700004000008800004d6f470000007d40435a00005a0000009757000000435a47000057005a5c870000570000000051940097408d00005700004b510000000035004a30435a5c77000000007d404b00008d00007d4300007d4b570000470000477d000000304700004d0047360000474a435a6f4900006f00570000008d6f00005700009c90873b000000967d0041007700002d0000877d00003e775700000090465c430000003b5c0000000038915c9e4b4e8a00004b0000a051000000409b3f0000003b9b00009b00008800823e00004b000082003e41985400004b5c4e00007500570000495a00000057005a498d0000a0000000413c54000038000038495740000046000000008d9838570000880000008838004698544e00000088009a8d000049007500000081a04000005a48945c74000088004b004e000094576b8500000057470000905c00310000003847004e0000008a915c43000000434e0000005a4700005a5c36830000008a4b00005c870000004e00004b004d5c9083775d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block86 : Impossible (0xa000520140000000000000000000000, 0x8022a2dbe00000000000000000000000) :=
  checkBlock 8 7 13 0x470055530000534e00000081008500865300003000008743000090000030437d00000000359c4300534a00007f003800008290454e4400003800004600820000434a7d00007f0000824745000000007f47455500008700860000007d00810087373200000047810087000081000032930000860055008287283600000081474500008700008500879c000087000047810085744a5348000039000000947f41005300007f000000008182000088462c000081005526000088384700004400004700008500000042268755880000008739004774533600004e00007f0000904e3800008c00008c38007d00007f554700003f00000000902e810083470000817f4145000000353000000030354600000083910000009e91870000009e007d83907f0000000000003587989e420038554a4c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block87 : Impossible (0xa000520040c00000000000000000000, 0x8022a2dbf00000000000000000000000) :=
  checkBlock 8 8 15 0x3700000000984c0000468884950000958a000000879a0000004831004f45810000860000908700008600000095988797000086000046478800000047888a7d00008400004c0000980000414894930000004c0043a2000000484900432f000000434e00004386000048000044273937970000000028000049384300003e4c390000000046984c4e87000036009b000000004836008198940000003e394c4f850000008a870000008c3900009300489485000039000095430000948600009100007d908a00009300000091398700000086484f859c0000004c0087850000877d8875000047009a00004c750000004675008a87730000000088004897850000000046943700003985750000008495000043750000918a000043004e85875900004c00000046593700008a00930047810000860000460000a900914387000093000043918a7500000000970000378739004e4300003e0000464e4c8574000000849500004e810000000093410043860000874e7d0000430045946f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block88 : Impossible (0xa000520040400000000000000000000, 0x8022a2dbf00800000000000000000000) :=
  checkBlock 8 7 14 0x754700558a0000454e00003f0000940090000000388a00008190a300003100450000494200004946983200004f00009a000000382e82450000750000000097288500008a0085759400007500009c8582594e44000055007d0000960000009897930000007496000088987586008100000086000036434200000042950000360000009c8631977d00008675000000000000472d4a429500000000264239595587000000009182750000008c458194000000939700000036004e43000036550000004e598287000000989400003e004e824f0000870000007400979394008100004e00554a00000075009300009c82944f3700004300000000000081a287364300823900007500000059004f44828600009700008800004a00599e87554285480000004e0000004a00003e31495500008400002800463600000035554a95870000900091810000460048004e7d00007500006f81940000008400810000440000289b873900000000488200009484970000000048422687550000984a00000000810000009794374800004241003e394f854c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block89 : Impossible (0x100a000520040020000000000000000000, 0x8022a2dbf00400000000000000000000) :=
  checkBlock 8 9 13 0x970057400000937d00004000004000004c482c0000a07426000000408a00000000459c00a000005700a27d4082380000400049004f0000450000000074484f79000000a04057000038000040354c269b000000403e00007d004f000000577d0000823e3b3d00000097a000004000003f4800428200003f0000009337754c4500004f000000754c940000007d004f79005700003f4c269b00003b0000824f000040004f0000007940573e0000003b3d7d2f0000003b7d00450000009383005779000082003b00000081000037758c454c3844000000003d7d0045a2007500003748000000437d540000004400743000004400750096483400000000540040a200003b48370000937d83000054000038007d0000740000003e0038004f9300003f4979000000743e55a040574a0000480000440000403700004800003f00007f489c00005574452b00008200482f00000037834a59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block90 : Impossible (0x100a000520040001000000000000000000, 0x8022a2dbf00420000000000000000000) :=
  checkBlock 8 7 14 0x574400003f0055000087000087a000000055870000944684000087000033003f797d574000007900002f00004482000000000026448682420000009600002f939b793e000000360039002f4000455548000000004a57810048000000000000849b579544003b0000003557007f4a870000003600004840260000450000870000810000358757404400000094003f0087a0000000008735570000943f404a2800007f0000874a00003e40410000360000005735003b2600000033000000334287a0000057944a554c0000004f0079450000797d0000008800874000003b00797d00009300814c41000000323800007d000000797d8600004c008455984a54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block91 : Impossible (0x100a000520040000000000000000000000, 0x8022a2dbf00421000000000000000000) :=
  checkBlock 8 7 13 0x8a7900000057849440000045000000008228390000819b00590000754a4f48000087003900009600009c00844000454a00004f0000009b8c7f0094414c000000740000002b2e82007945002f0000840000000084940000007d7900008494414057000000007494450084594a000000009b457500000000944a41000000004f8c414200003f457f00000046410000424539000057000097009b75000045000046009b3800003f0087413998000087000045000079360000419482000041003e0000004a353f0000300000752a450000003b003e0000844a3557a0404c0000009300480075320000324f00840000437d00000087007d98460000007938000000754500007d4698405444 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block92 : Impossible (0x2000a000520040000000000000000000000, 0x108022a2dbf00400000000000000000000) :=
  checkBlock 8 7 14 0x79570000496f0000007500007f7d31009400006f7900005500007d00000079916f1e000033004f46a400006f007d00006f74000079007d000000315500007900003155510000797d38a00000550000952d00744657000074000000957d00000095316f510000840000956f5900000035910084000000959c00797d573f400000006f007d0000430094903200007d00000045007d9c900000007d006f51357f00000084006f5900007900009300797d00003200007d796f5100008700000093797d5740440000870079006f000000813d004f0000810075000000007528a000904500004500816f9400000087007430000074006f003d4a4300000046004f2f00007500453800009000574a794400003800003844004a00004400003e004a007d9c00009300007f007355380000003d00006f940043000000513879442ea000000000003d6f9400007d0038794446404e0000007d7500460000000000797d323840000045007d90000000907f00000088460000795184000088007f000000877f430000a300000038a2930057797d4900005900400057004500000038477d4e54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block93 : Impossible (0xa000520040000000000000000000000, 0x2108022a2dbf00400000000000000000000) :=
  checkBlock 7 8 11 0x7986005400000074864a00000000000033575146400000007951548400000000479182000041000044368c00000057810000410000554700002800555779844c000000867f00003d81000000488600000054008445810000840054000000408400814579446f0000910000938200000000002f44743d81000074000079830000000074448c00007586a04500004500750046000000458100003026444c000000463d0000003f000000744548818c00009c00009579860000008691000000a48c81596f4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block94 : Impossible (0xa000520100000000000000000000000, 0x8022a2dbe40000000000000000000000) :=
  checkBlock 7 8 13 0x454e830000004a00454e740000390000008300008300889e00008394395700000083454e4c00007f0000870047530000478300000000373c2600380000997f00007300004600003700473687530000009187008800380045000090000000003c330038910000907f4700000000849591574a834c0000004c830000850087530000004783000085000000354787530000005790008500005300004749874c4a7455 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block95 : Impossible (0xa000520010000000000000000000000, 0x8022a2dbf40000000000000000000000) :=
  checkBlock 8 10 15 0x844400005100003f0000003d7f514400536f0000008a810000003f3d0053857400004200740000750000750000000029398100008675000086428574000000423900776f5348000000007f993e00000000903d8100003f000042758500004400480000488500000093004800428575537400007f009500000048003f910000417f00810000003f408a3d6f4e000042008300004a000000484a457400004500003c00003c4a4200000083008700420000850000004a9987a04000004000004083457400003c00008300000091000000933c37878a00008a0000004a3783000000009c0074000098008642a0003c37879940000000997f004f486f4e00004e00007500003a870000850000888774000000913500990000350099426f485355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block96 : Impossible (0xa000520001000000000000000000000, 0x8022a2dbf50000000000000000000000) :=
  checkBlock 8 8 13 0x38000000889b00003100008887384c0000960000003c008a00003c84400038790000404c4a000087008a000000004600993e006f8a380000003151007300002f009579008500008700009300005197003e798400002f6f4000000000009733847900003900003831007900000087000084950093970000009333794a854c000079004c006f000000848a4d00007900003884000079000000009e870000793698854c006f4a544900000000854f4c000038540000380000834c0000007400518700007300798a0000003879007485a00082400000870000833c0000000000003c83998740420000003a380000008a730051403e0000005140008a000091836f4a0000003c00400074830000400093000000860083389979000000000037380040830000380086008379993e000099000099008a796f4d4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block97 : Impossible (0xa000520000000000000000000000000, 0x8022a2dbf51000000000000000000000) :=
  checkBlock 8 9 14 0x4a0000000000957740440000900000009077404d820000000090404d000000009540440000444d77000000903000400028003c000077000023a300404d4a8400000000404482000038834e0000490000004440004e380000009798000049000037940000493c404a85000000404400002d004100374e0000004e4d530000008200740000003d00518a793e000000004d840000000000a08440388a790000000095998a00009987744a0000004d7400000000954e000095478a000000774d8479544900000079770000970000440000774d798400000074008335000090000000824044944e00008800870000008788950000880087000091944d534c73000084005400004000548a00000049400054000000003f399b004400000000793f394a4c85000000795100006f4a0000008a793e00006f00006f0079000074006f81440000740000440000403e790000007940000079516f8a3d000040004400004200004200008a009344000000444299370000423e004c7900003d00009379003e0000814c74854e4f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block98 : Impossible (0xa001120180000000000000000000000, 0x8022a6dbe00000000000000000000000) :=
  checkBlock 8 8 14 0x38004c00005a0000000000485a4a43597f000000480000904753008a00005749000093000000004e008a460048350000370000904647534c7700005a0000008c99380000008653480000530000530000905700004894774c730000004600003d4c890000004c4700004e597f00004c00004200865373880000000096435a0000434e0000004200843f005900000000489641470000960088000077004759465300003f00003f00009077a1000000a1900000880090460000410000a10095909600000089820000884653474c00005300005a004c00533f0000437f0000460000539600000042004c9600469e0000360000004c00002b423a48944755830000000000464c9000009000004c00849155830000000086004245000083474e0000004c00008a468d577779 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block99 : Impossible (0xa001120100000000000000000000000, 0x8022a6dbe80000000000000000000000) :=
  checkBlock 8 8 14 0x5a008300000086000046004f84987900005a4800000073007f000036474f0000990098000000988d79574c00004700004700004e0047468300004e005a00810000005a2f004f860000005a8d004e00005a003f8600009047830000008683000000009f5a2f8d735b00004f000000000032379d8677000089470088000055009600004a0000880000964a554700008d000093003f8600002d4700460000000043964755428300004f003700810000850000858d00000000449c002e824f860000320055003b003f0000430000a73f8600008200003496000000380000434a9642478300000055830000838d00008d86735b48000090000043730000350073370000008598007357000000483500004a000036004a949877000000007300574331000000488d380000008d570000444f0000004390830000008d8377984e0000000089000038913583000083735500008d00004800000098a3469100008d0090000035008d4b960000002741002d43000044000038558900008900008994008a0000908377474c5300000090005a7f0000005347770000860000465300004300535a8300000000424a43000000434f880000320000424f5a0000004f530000294777000077004700000043535a834859 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block100 : Impossible (0xa040120180000000000000000000000, 0x8022b6dbe00000000000000000000000) :=
  checkBlock 8 7 13 0x8400005a005348000000005a87950000003b4da1880000004a00005700774d005a2c830000004b00004b7700004a4d8400003700775a79000074005a000000848700005a740000008779000087744a4d000000005a86310000008d8400003b8700008d8679774900008c0000370000870049950000007f94779000004d0000008c87530000004b7f77480000004e0000009e8753950000009f37a18800007f0000003f7f77000043000000009e873f0057914d00003d004d004b00008843a1830000570000009100908700830000574a4d00000000482c4d004b000094009000495777790000003a4d005300003700003a880000905300004d00904a87000094000041003f005a00009694900000003f0053879100005a8883744c0000004a74000088000057007f4c0000003b885a83000000008d7483000042004c003b875355 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block101 : Impossible (0xa040120100400000000000000000000, 0x8022b6dbe80000000000000000000000) :=
  checkBlock 8 8 14 0x48004e0055000086004e00005500005583000000943b003500550000340055000000558798000036864f8d4842000000318d0000003b00003700465a8d980000000087005a8328860000008d870000900087000094910000948d9800000091830087000000824f8d86485b0000009000000077378c00004f96300000003991008d5b00000087000091830094390000410043000000002631570077370000312b00005b0084948d00003900003f5b5598000091005b0000004e3743000000438d00000037434e570000870057005b000087880055000000468d0000395b3836000000838d005b4a354c00008600008600004400003f4c8a5b0000004d37000000008c99885700550000480030000000555a0000984c00005548884f8d00000000008c9988009836004e00004e4f00009955005b0000008600552900000086004c445ba78700004e0000948d00000031879100003f0087008d5500008700455b8374 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block102 : Impossible (0xa040120100000000000000000000000, 0x8022b6dbe80400000000000000000000) :=
  checkBlock 7 7 12 0x5a0000005b5a870000004c49005b4100005a00005a5b00005b4c830000004e007f0084005a4f00005a8300005a000086490000004e0084424f004879000000000087a68d5700000057837f4c7700005a008300004e000049004f8400000077465a7900004f00004f450000490000394f000049004f425a480000000044003b004a875a00004a00004a0000882e000039004a485a4f7400008300008374000000008a87950000004a57830000004a9100004a0057839439000000260077370000004600002b4900830000497736000000003039494a5700004a00774f8d4c4d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block103 : Impossible (0x40a080120100000000000000000000000, 0x8026b6dbe00000000000000000000000) :=
  checkBlock 7 8 13 0x4e00000000a35c900000930000365c885a47000000944a004e000088004a470000885c57000057000000880000989148000089004a4c0000885a470000009647000057000091474c00004800885a5c000000878d00850000480000484e0000814a0000005a3f0000a7008947459153550000007900008900003479454e005a00009400000090a700004194964c000000483200550000554c00004c0000904e7d00003d00009400554c5a4a0000860000474500009100283600000028364c0000480000000000344843004c9647000091554a000000470055964e0000390034000000893b485a535b (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block104 : Impossible (0xa080120100000000000000000000000, 0x48026b6dbe00000000000000000000000) :=
  checkBlock 8 7 14 0x857d00004c4f00005a00005a860000004b7d4e0000005a8c0089007900005700004a00794e00004a0000005a8c81009e0000908a4c7d4700000048004ea7000086004e4f000000003b4f48000000003b37480000440000004437484f4e0047810000004a0045477d535b0000005c0049004a7d00004c0000003a0038480000423b00000000384300008a47914a5355000059000000893b00574400004200470000470000003137444e00004e003a0000852e00003a00444700008d4d0000430000008c00968d3a42485300003b0000478800008d00000042538530000053005500478a0000530059000043470000470053000088590000003400004d000034532e90308d0000008d590000985385485a000000899300004a96000000898d000089474d00008500009600854e000000000098374229550000003990000000004437909600858d0000003c910000449647534c4f00000000797d4e0000485a00000038930000880038490000894f4c00008a00550000004c4700555a00000030008a4c00007900434e7d4a0000550047004e00004e0098440000007d8c000055284c00008800007d8c000036005528b000003600470086000044004700002e98480000004400894700004400007d47364c0000003100344800440000000030444f4c4e37535b87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block105 : Impossible (0xa000120100000000000000000000000, 0x802eb6dbe00000000000000000000000) :=
  checkBlock 7 9 11 0x470000008339000087475700000048008347000083008d000000462e004947574d0000900000460000469e00000090824e0000008a3700008aa45a930000009a9300002e908300000083000000943782904b0000000046902c00000083004a90002e004947575c0000004b00534e000000003429534700000000533a370000532e00004b0000995a00003700003900479a534248000000009837004e0047530000009084944c00004c0000004c8c4700005a597f00004700840000474c004900000048009e00008d98000000a44c000000009a99874847934d794f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block106 : Impossible (0xb001120080000000000000000000000, 0x8022a6dbf00000000000000000000000) :=
  checkBlock 8 9 14 0x860000464700005a00475100007d0000470000005a9300008100950093904c330000300000300000360030904c43000000773b0000004c400000477743516f000000009046470000004740000000a0400095937d000040000090460086775700004c0000577d0000000035464c005100000000904c0051937d6f5b0000005a9f00a000009300860000540000549000004a000047008699000093905700009351840000950000845400009500004a4c5a00009300003a00000044405a4351000084004c0000008447430093578a774900004c00000047000047900082008699000000004749430000493700004945004c51770000003b8a00008800008600007d8899430000860000438a516f00004d00008a7d00008600004647004d0000880000938a7d6f00004c000000904600004c824700867757000047000000904c83000000577d0000000051937d6f8a5b4e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block107 : Impossible (0xa001120080000800000000000000000, 0x8122a6dbf00000000000000000000000) :=
  checkBlock 8 8 14 0x86008d730000008d00865177000059000086008d77007300008600004d005900008d95886f00004300005b3700005b6f000000822c000000378200003f475b4c944e0000005400420051590000370000007d4c3f00003b0086007d00594e5b85000086000000754c000043860095000000aa8c948d00000077003b0000774c8d0000008c0000550095828d008847000089000000774c00000055005489478d94730000004255000000002d00414300959600004c00005542824700000082937d0000770047004600003f000000433a475559830000007d3a004100007d00007d0000008d86889528000083008846000000003a868855000000004394810000000055368c470000887d4c00005a004c00005955000036007d0000008c81551d000000354c000081000093945533420000880000810000357d4c000081554d6f0000008100750000964c4700000093890000470000963f8359000000370000753600000036374c4700000000833f2e00003f4259940000008382007d000000753f0000970000753f4259855b53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block108 : Impossible (0x1000000a001120080000000000000000000000, 0x8122a6dbf00000800000000000000000) :=
  checkBlock 8 8 13 0x570000847700008800000084007d445b0000005a4c00005a0090517700004d0000005a43770000007738000000434d00000043000047774d4c90446f8a00003a000000007d4c8400830000510000843f445b850000730000570000965b7d000000008200468d00002800008d4688570000885b4c0000009651005b00005b3800a00000570000437d000000a47d8a886f4e000088006f00004c000044000044384647008600005559000000425b00000077006f84a000006f004790940000005b0046380000004600007d4c6f90000000465b0000466f888a000000860049420000004700448c00003b00006f8c86000000446f00280000006f57468400008300005500466f4d380000008d4900006f46000049540000005747007d4c00000083000000468a6f7d4d90000000435900008600858c00006f46883a00000054470000880059004746000000964e007d4c00008d0000428600007500830000909447730000007d007300007d00008959833f00004600420000430034004654475b0000005a8a000000364700598300003800004c0084357d6f4153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block109 : Impossible (0xa001120080000000000000000000000, 0x1000008122a6dbf00000800000000000000000) :=
  checkBlock 8 7 13 0x73000073000049004600007f00897347570000460000810000570049479053000043000059000059840000004e894c5700005900000000354c00478973538d0000007d590000890045007d000090595383000040000000774c57000000004c23000000004538904481000000993f7d4d00000000578a384e000047000000918a00004c00548c00009900008a46a838000000385400000057384600004d004700003500003547574c90536f0000003f0085510000008d53730000008a4c00005100003f00854c44000046004c000054004c38530000003889735b000000007d90004600009b007d51000043007d4d44000000007d8a460000514c000000004c810000004c9b7d8a38536f00004c00000000330043a100009b000043937d8a6f0000004783000040004e6f5900008d00000038000046004c00004c004684904700004659830000008d4e0000008d8100003683007d5400000081900000810000937d8a4600007d0042000000003f7d8a4e4c6f530000000039904c00000089006f4c3f0000000000897d00834c3f850000005900730000004659833f000046000089420000430000008c30340046544700009b00810000937d6f535ba341 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block110 : Impossible (0xa0041200c0000000000000000000000, 0x8022b6dbf00000000000000000000000) :=
  checkBlock 8 6 12 0x4800000081008d007448590000004c7d000000464a000000748100004a7d4c410000510000594a0000410000417d4c8700005700000079950000957d0000004041594b000087000000937d790000004100009579384051000045000096000000457900004541937d000000450000469541000000870079a07d904c4400007d005900005100000057a200000045a0937d794e8a00000000004659550000004c008600008891007335958700000046008774000046000042485981000000004c0046908d00004200004c00740000395941000059007400008d000000418d0046594248819400000088460000450036004c00007d00007d454641000059000000434e0000950033003b4c35878a53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block111 : Impossible (0xa0001200c0000000000000000000000, 0x8022f6dbf00000000000000000000000) :=
  checkBlock 8 8 15 0x890000598a000089000059854800008a00000053370095480000003b00004e00004c004e3500958a477993000000598800550000510000594e000000000095000091a13f893500474c000095000051a60000a700444c7d0000009500474c000038460000930095007d88538a00000049000082460025350000510000880000005542485359858700004c00003b87007d0000004a00008a4c4100007548008300004c007d00007d8a8785000000870000008a8741000079474c000000a379000041004a00798700002e00870000938a857d490000850000464c007d0000005400857d0000854c8700000000852c007d4600008300003b464c4800008a00008a47000000a28a7d000000907d870000450000888583794e0000470000854c00460000750000831f00007500000000370046939a85a348000000009e469000004600004e004688000000284c004e000088468ab00000004659005500005575000046007d00005400004c4e358a0000888537875374000000009047790000007f4100000000578279474c0000790000004700837900000037750000303b484c4e00004600860074004c000046004200004c365500000090008795410000950000004c908d000000365500000096478d00008d7548945373 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block112 : Impossible (0xa000120081000000000000000000000, 0x8022b6dbf40000000000000000000000) :=
  checkBlock 8 8 14 0x9b0000004074000047007f00007f4000436f8700000000875774850000005a004d7400003b0000480000005700474000004784794c00000000009533407900485a7349000000494c0000884200008800008100009400008a8847460000474c00004500000042813500000088428d3a6f00008d00008800008300889e730000420000883a000047000000880000a781910000009a00889573359e00009500918a6f00008d008600004600008842743b00005a000000473f004246598700005900008774000000830000479a00003a004994317300003f00001d0000472f00450000870000870000008d86998800008d74593a0000008700004799880000003a3500474c360000003500471d000087008100008194330000465942000000354c0000464200008700008699884d6f4853 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block113 : Impossible (0xa040120080400000000000000000000, 0x8022b6dbf41000000000000000000000) :=
  checkBlock 8 8 13 0x3b48000048003a00003a00483b8800000000005a439500848d000000889e00009e3b876f000090000000880038313a0000004e8d0054008800000000958d4e0075384147000089000000839000009e889100004e410000005a8d009448000088000000900054919e87740000950000005144000057410000007751488d000000007587513b00008d0000414700003a0000758751544900006f0075000000008c8d57003b38000000898d007500008d8400003b4d900000360089008c000075468800006f0000468800479500008c000051000096743b87000089004b0000003f374e000000894d00000089900088000083948d3b41000000833f000074003500008c0000893a000089a38d3700008c000088280000004788753600006f0088000088743b00003f000035000089000083748d37000000748d007536000049006f000089743b94484c (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block114 : Impossible (0xa040120080000000000000000000000, 0x8022b6dbf41400000000000000000000) :=
  checkBlock 8 8 13 0x7700007500488c00840051000000357700005795000000409700485a000077848d000000485a7400000000004d00007700000057005a4797954c9000005700000040475a8d820000005747000097003b4d00004d008d778479000077008300007457000088007900000041004788576f00007900008700008279770000410000003a8d000000958279470074570000008d0000009082797737490000004688000083003b0000003190004900008c889541000000003b009590820000950083887900007700003d3b00000000a038004800883b87000082795100009500003d000088003a95000083794700000000833a00799077574c0000007900428200004800004700008d410000744800008d000090470086794937006f0000790000007489003b30000046000051410000827900008200003a0079573090000000432c00002c3b484c944e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block115 : Impossible (0xa000120080000000000000000000000, 0x8026b6dbf41000000000000000000000) :=
  checkBlock 8 9 14 0x9700009700005a9337000037434d0000005743004b000057000000574a40937d6f00000000434d00003b004b51350000570000400000339e4d4777000000000093370000003037434d0000004d3500004d009146000000334d000040475a950000350057004b000000a25a00009900a1a0407d6f0000a100005746005a7790008544000000008a4a0000004a5a470000007d934d570000990051000093005790000057000057992800008400000057004b95908200000094280000003b3a900000009335005700004700574da000000045004da00000aa905a8a77490000003b00008a7d6f00000000350000002e009aa1009482907700003800000000997d28886f4b0000006f0083470000743b000000464777574e (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block116 : Impossible (0xa001120010400000000000000000000, 0x8022a6dbf80000000000000000000000) :=
  checkBlock 8 7 15 0x3f0034003a0000003f5b00008d6f4f00006f00000094470000003b750000003f94975b0000003f776f4f4e00000051465a00000082004377000000893f00003b000094000082894f93000000893f835b00000000009c3a945500008300009c4f770000770000004e774651000085000043003b000000940082004e3b4f9300000082005500863f00002e003447835b00002b004e0000930000009100869c774f00000093000000933a94835500007d5b6f9a0000850000002f858d00000032820000858d00000000008500892528003b324f9300003f00008200008d00439647830000008d0000004632834300002d0043000000472d944f77000000474f007d00004f00004f8600559300004f0055000000a782948d6f424800000094770000480000487747000000437700008800480000884e6f0000008830008a474600000097440000000083473e00006f0000834746410000410000006f8d000034479a485b54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block117 : Impossible (0xa001120010020000000000000000000, 0x8022a6dbf80400000000000000000000) :=
  checkBlock 8 7 13 0x7d5b0000515700008800007d8a004a6f00003b0000577d0000775100009c0082008a003e0000004b8600004b8a4a6f3a00004b000000778d00004600518a6f410000003b00007f88420000003a0000000085a04a949351000094000000854a003e935b00000000829d00003d57004a99000088008a00008a4a0000990000998600000093518a967f000051000000939c99000000829300948600002e8a776f4f00006f004600007d006f5b00007d000000a2008a0051406f4100007700420000003294003e51000094000042003e935b000000003d778200000099008a7f3f00008a00008277516f4f44000051004700004777000000894f0083005b3e00005b7d000098008d0093003b0000930000778300004d00007700829c8600004700003b7f000041828d946f4800000040004a6f000047006f4154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block118 : Impossible (0xa001120010000000000000000000000, 0x8022a6dbf80420000000000000000000) :=
  checkBlock 7 7 10 0x845b00007d000051007d4b005b6f000000775100004a0000774f6f5a00002e00004fa000005a9000004f004b00008400004f935b000000004131a06f0000007d9054000000009331330000007f00779c0093515a40440000004442000000005a40445100005400003e005a4f0000004a8d4200004a00004a000093417d517f00004400008d5100005a00424a0000004300540000007f934a7d4b83000000009c004f84940083000094008348000000840000008d82484f000000004a8494970000000048867d83445b85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block119 : Impossible (0xa000120050000000000000000000000, 0x8022b6dbf80000000000000000000000) :=
  checkBlock 8 7 13 0x26008900009c45554800004f00004f00008d48854400000085480000000042894400003100823e4f4e00004f000048000000863e4f850000004748000000424400003100823e4f4e0000003700000085984e4f0054000000944700003b0000320000320047429400008d00004285824f48539300005400004e400000550044a00000005400004a43440000404e7d000000483e004a8500008d000000958800000000463243005542000000330039000000263355428548000000370043008aaf545387000000400000004044877d000000750083007d4800000089000000324a944500000000874a437d448500000085000089750000750085939400870000000046834800004800000000323f4883554500008800407d4e00000037000000003037754f4e0000005546000000004f3b75940000850000860047930000008600553f000000919647839a48000047004e000041004e4654537400004000003f00a4000000813d008d404f00003b0000463900a4000086000000449c8d7f0000460074814800009500007d00333100004a0055004f4e00008700008400404a448a00008d000042000000878d4f4e000086000081550000008d0095819400008600008155000039005500004600008c008d3981944248000000447d004e00000046410048000041819454536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block120 : Impossible (0xa000120011000000000000000000000, 0x8022b6dbfc0000000000000000000000) :=
  checkBlock 8 8 14 0x88004a0000000098858853000053470000008a5a000000008d8598000000004e46989100000099008a5a880000003398003a000047884853000000954e000000009e910000998887000000473a004600008d000000473a00004694909c000046009c00003900003a350000872542910088485383740000004000003d00003d000000002c3ca4003d994087000042003d00003d484f000000008800914000000093404a870000000000918700942c400000007f910094483f830000400000880000009940004a839500000099000000004a99427f404f4b4e0000004a004b009891000000008a5a878800009300008387000000917481000000828700000093470000a4007491839900008d004600000082839c0000810000aa00468374940000000000390033289887000000980000988391810000003f0091830000002d47003f8799000081000095830000810000958391944248536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block121 : Impossible (0xa080120010000000000000000000000, 0x8022b6dbfc1000000000000000000000) :=
  checkBlock 6 8 11 0x85005a0000400000410075003b4e0000855a0000004200474e00003300477500004e00478a000000004288000030000098888d5a00005a48000075000000752e0044414e85538700000095003b81000040000040810000404400008800008d0088404e8a000047004e00000048390047810000480000888a8d536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block122 : Impossible (0xa000120010000000000000000000000, 0x802ab6dbfc1000000000000000000000) :=
  checkBlock 8 8 15 0x4e005a0053000098005a00004e0000003a3948538d850000008a5347000040005a00004e005a85510000990000000000879d0094374e0000003994485300004e000046000042300000002d9a00910000009a0091423000007594485347000075000084440000003e9c4e517700005100000077004aa35a0000003d7f000000404b9c4400003d008100004a870000003d82000000007799932e00008700008d4b4298000000878d000087003d37000051003b423000009500000000863728000041007782003b3d00003b000046000041884b8d00007700004400778600003b007700003b007f998d9400004b00003f000077512e00003a888a4000008c000000469d880000003b8d8200008c000000772e8d9400002c0000000034268200008700003b8d2c9c000000a42688000000822c009c949a484e0000420086000000000098998d2e00004100002530424e00004e000081940000008781950000003a003c4700003c2d0000002e82948d00004700009100819400008600819500009300398d4248536f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block123 : Impossible (0xa080120040400000000000000000000, 0x8022a6dbf90000000000000000000000) :=
  checkBlock 8 8 15 0x75007d00003785285a4400008654000094007d00007d900046000000393b4c000097008600000088008a7d4754410000005500004e7d4c00000036460000554a000000464c888a0000003e55000000304e7d00004e000089007d0000553300413500007500550046888a00009b003600004a55004e8500004a00004e4600003e00470000304e4c54b0000000000039003b3e550000000096314e7d4c0000004375000044007500000044438100004c4e7d5400004c00003b4e000000884e7d00004a0000414c00007d004154358a00004c00003e004454000000544c4e00004a5585378700000055960000860000860055000031373e280000003e910000877d4c0000000045384e4600002b0000360034470000006f819800000089345500000045897594000086000097810075000075000086000046004a4e930000440000445400004c4e005587378548000000489400008a89000000006f949a810000870000485400004e000000003b46003793489400000000a0810000910098009b873900004600003e0044374e4c850000470000004c4e3b00450000860047490000860000003f003b4e00004e0091008a394c87754f (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block124 : Impossible (0xa001120040400000000000000000000, 0x802aa6dbf90000000000000000000000) :=
  checkBlock 8 7 14 0x450046007d000000349586000000007d000042452800000000318451959700007d6f5a0000420046410000003f007500003e824e4f00009700000094420000009789955500000037510000894741000000474e4f4c0000007d00007d959700004600456f00000044004c000089007300830000339c8d370000004c009500004381946f0000004c0045890000009089009c00004c94830000897347410000008245000046003e000000463e3200000045000034368947414f5400000055810000004e0000375500004e7d890000009897869300000055003732000000958600000047914300009555960000550044000086009100005596982800000055964c00000043003800003f55984683000000009a938600816f0000008c0083a600008c008200008100008d83372e00005500003b4e4c0000009300009383006f82860000960034004c0000750034730000890000008d00758973000096000036540000449c833700008100002f004a9600008d750041005542479400000097004f8d0000820088860000004c3b0000340000824f444e0000000081989400004e4c000000979400004e0000940089860000867d9c00004e4f9300009f0000009400514e008693000000519f8d833700008d00009386004f000094004c970000007d00009786370000863f410000370000008d379751428548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block125 : Impossible (0xa004120040400000000000000000000, 0x802ab6dbf90000000000000000000000) :=
  checkBlock 8 9 16 0x4c008600004c00003e004855000000883e00004e000000004386000043004a55424800000000384386540000970000314e0000390000393e554c980000310055009100730000860091543595870000004c910000000000903e4c399b00004c4e000000439045000039000000394c0042485581000087008800009300004a004354000087009a4886000086000000544c00003f004300000000443f2800484c31874e7d0000860048000090005400004c0000004f4248000000004c415435828d00000043004248000043000036394c00005a0000003641004f5400000000958d4100000042394f4c0000008c008d2e0000003b8c008d4c0000003b8c00000097958d42489881940000003e4500004e7d00005a8d000000008d4436000000958700004100888d3500005500005500008d88843e000000314e7d4c8a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block126 : Impossible (0xa040120040400000000000000000000, 0x802af6dbf90000000000000000000000) :=
  checkBlock 7 8 12 0x980075008a00410000007542000000908d00454e4f0000008d3b000000003e394200000042398d0000470000008a4700420000283e39754f4c0000008675008a00000000879a950000003998000089470000378a8d41000000003600750046478d00008d00003e00008d0075474c9800009500004c750000898d900000320046000091008d8a884f5400000089000000455447900000470000004754890000000046549800475a8d00000000004c4f9c890000898d7548 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block127 : Impossible (0xa000120040400000000000000000000, 0x802ef6dbf90000000000000000000000) :=
  checkBlock 8 8 13 0x8600379c004c000043000049540000008649000000493e000000433400009a49869f3b0095000086009f00008600003e000082860089513b370000550086000054004594474800004e00008d940000009e009442860000009194470000003b94000000853b4e00474c00008a00008600463b54000000004734480000345445000000003e8d000000002885828648000032003000008286000082008600473654494f00008600004e00004e7d000086980000880000954a000000004e7da33b43005548000044004600a600009500004636435400000000004f394c00000000914c39373e00004e7d0000007d37000000954e00334c358a000093008c000000000055424c3b00003b000055424800004c0000394e008d4f9800005400004e008d8200550000000055468d0000000046988d3500003900003b550000004e284f000055004e483e4ca70000430000000000468d30004e984c000048000000435400009f0054003b4c0000009f98488d9a0000008c0000440000554a00004e000055333b984c00004448429b8587 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block128 : Impossible (0xa000120040000000000000000000000, 0x8022a6dbf90400000000000000000000) :=
  checkBlock 8 11 15 0x410000955a0000008900007530004845000000799b00009683000095894c4e0000004f90000079380000000049404f54000000004e46000000414673790000004400884e4f4c000000540044004e7900007500570000495400003100009e794e877d000031000073790000414900007900004100364c0000794654000079445a8a00005a00000041000079474c00000047905a81000040000048454e000046004e0000004741540000410054005500004f00430047004e00005a004c94309000000086005589006f007d00005500004c00004400a38c00007d9c8700007d79903800004e00003f4c006f00007d000095007d6f00000000516f41320000007d0000556f9c4690408a0000000000449340a00000485a000000004e794f00004e570000004e799f000040005a87000040004c0000485a41950000005a4100750000005a9b0000450000485a94004c004e938900008a0000510000005100009500009579570000510000955798a24400000000510057000057004c4495a287008a40000057000057794e7d000048004c00000051407d00003400865a0000009479007d4e83854a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block129 : Impossible (0xa000120020400000000000000000000, 0x8022a6dbfd0000000000000000000000) :=
  checkBlock 8 9 16 0x540000514400000044544700003e00940000003e3000942b480000000044000025304300888d00006f000095310000004d6f00510047438a000000870000878d7400004d6f484900005100008d007d6f000085006f4600000000426f490046410000007746000037007700007746410000004400008149416f54000089008600004377000049880000860046830000008d350046000086490000009400007d86494d6f486d00000042300000428800008d00423900009b00478a0000000088478a730000008d009b810000009b0000a48d888a6f0000004698000098000049003e00469d00437700009800940039730000000000a6988d738800002d00730000730039750000007573884700009800008c4200008973740000820000862800002d4900008d000049006d8194000000003f28320000006d003981944d6f48000030008a0000413e00880000480000460000004828338d0000478a000046004773740000000043988d000091860000304700008d000000436d004781946f544f000000496f00008a87000000008a6f910000009b8a884f00007300000034734f00008d6d0000754700004500004273000000874a004226740000006d4a0000344f00004f006d4d6f000000004f427485000000474a00004a6d00006d7300000081006d4f000000836d4d6f944855 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block130 : Impossible (0xa000120020010000000000000000000, 0x8022a6dbfd0400000000000000000000) :=
  checkBlock 8 8 12 0x54004f0000009f957579000000480000978679000000a43000488d8200004f00004f7984730000004f3000004f00444800004800004c4400004886790000006d4f00000044004c7943816f00008800007400006f000089730077000000772c4f3900006f007355000000006d2c004a3900002c00007300777947304c0000007d000000a13c5500000000793c554a00744c00007400770000004a74735400004a00004a000041884f00000047260000394a4c00007400000086004779004c7700009b00000086797700000087744a73543049000074004a0000004a950000008974904600000000867779000077004a00000086794900007d0073466f6d00003900007300770000876f000047007779300000730000006d00006d6f00007900739430390000790000773700007900773047904c448a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block131 : Impossible (0xa000120020000000000000000000000, 0x8022a6dbfd0410000000000000000000) :=
  checkBlock 7 8 11 0x6f00516d00004f000051004f7f00000079350000795700006d4f4000474c0000400000406f000000403900008d00006d40354c00008600790000734600007f0000350090404c514400004f000000794f47000040004f6f0000006d40000073004031000073795100000035400000000073334000007947574c4900006f0073000051000079490000734f00005700000057264900007354000051004c4490000000574c000000870000550000264c7395000073004f9b49888a00004f0000474c00000000419b4f8500004c000000374c5744000073007d0000007d470000009500008a79477300004100474f30494a74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block132 : Impossible (0xa000120000400000000000000000000, 0x8022a6dbff0000000000000000000000) :=
  checkBlock 7 9 12 0x8d007487000000418d000000008624003a8d6f0000008d4147540000004e8d0041000000744a4400000044870000000044004e748d6f000000848d00003e00003e8d414754460000004e000042953500008c00000047004b8c00468a0000490000004a49350000540049949000000000368c35000000002d3e468a888d0000490000394a00003e544d4c0000004754000000006f475446000098008500004600009100004a8d0000008477956f474c000000000095880000462b8d0000434e5400007700840000858800003f00000077000035816f000000468d0000816f849000008a0046009588470000005400007d37384e4c3a6d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block133 : Impossible (0xa000120000030000000000000000000, 0x8022a6dbff0400000000000000000000) :=
  checkBlock 7 7 12 0x400000496f000000003d0079830000793e7400008600005400008a40000000003c008640003a839995000099796f55000000510000946f4000006f550000510000007d00518a000077866f00006f543a00004a00004a3e00008a7d00003b00860000518a00000000864a997d6f000047003e000000003e40009098820086000000409500866f77796d (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block134 : Impossible (0xa000120000010000000000000000000, 0x8022a6dbff0420000000000000000000) :=
  checkBlock 8 7 14 0x7300006f6d00006f007700007700007784733a00000000938400003c477779000077000077009379000082360000009073000077794044000000844700000047776f00000079003a844c000000777900000077798400000047776f445400008400000042840000848679007400000000770073799800814c4a000000790000003e006f73490000860000003a6f000086796d443800006f007d7400007900550000003e000000333c477977000077006d00008900773a004f0000400000479179000091000097898473000000400000003a73970000000046009e47777900006d00770000797d6fa0000077000000776f00008974400000770000004795937900007d0000359300006f00007747336d000040004a0000979b0000970079a0006f73904400006f0000000033477700007d0000477793790000930000007747005533000000774700005593796d00000000550047383600002200554a0000004a3800003e00003c8d006f000038003547403a0000880000003e2d400000334a0000003c47777973494c00000000867700744f00000039004a4c007d0000796d0000840000794c7700000000223847003a00847349548a (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem block135 : Impossible (0xa000120000000000000000000000000, 0x8022a6dbff0410000000000000000000) :=
  checkBlock 8 8 13 0x7900007900007d49000000004044730000006f73330000004900004000882c9500004955870000880000009000884900009000003f88733800000088877d794c8a00008700000095888a0000008d006f4600008800794c000000964c54734e00007900008d00008d00008d00936d7984000000958d000047794c000000870079004f0000790000790000793e8d6d9900000000003591406d6f4e000000996d00008400006d0000848d40510000000000848d49380000404f0000004738000000a0383e0000004000860000954738846d79000000408d0000430000514e000000519c00008638446d6f00008d000000870079003e380000799039000096003e00002c00009000006f3044354000006d00000095840000003c6d3a00006d7949474c8a00004f00004073000083000083400000404f85000000857d00830000006f41004c730000004c004600004c85404f4400007300003e9500004c00006f0000950087730000009073798a47000000850047937d490000000085006f514f0000003c00009679830000513e006f554e744a (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0xa000120000000000000000000000000, 0x8022a242200000000000000000000000) :=
  (branch 99 (branch 92 (branch 108 block0 (branch 114 block1 block2)) (branch 82 (branch 106 (branch 95 block3 block4) (branch 108 block5 (branch 114 (branch 137 block6 block7) (branch 115 (branch 90 block8 block9) block10)))) (branch 132 block11 (branch 72 block12 block13)))) (branch 100 (branch 92 (branch 114 block14 block15) (branch 82 (branch 114 block16 (branch 90 block17 (branch 84 block18 block19))) (branch 132 (branch 106 block20 block21) (branch 137 (branch 72 block22 (branch 67 block23 block24)) block25)))) (branch 96 (branch 103 (branch 95 block26 (branch 77 block27 block28)) (branch 94 (branch 115 block29 block30) (branch 82 (branch 114 (branch 92 block31 (branch 64 block32 block33)) (branch 118 block34 block35)) (branch 76 block36 block37)))) (branch 103 (branch 95 (branch 92 block38 (branch 82 (branch 90 block39 (branch 84 block40 block41)) (branch 132 block42 block43))) (branch 94 (branch 90 block44 block45) (branch 106 (branch 90 block46 block47) (branch 92 (branch 108 block48 block49) (branch 91 (branch 108 (branch 120 block50 (branch 71 block51 block52)) block53) (branch 89 (branch 82 (branch 108 block54 block55) (branch 72 block56 block57)) (branch 90 (branch 82 block58 block59) (branch 88 block60 (branch 77 block61 block62))))))))) (branch 95 (branch 92 (branch 106 block63 (branch 114 block64 block65)) (branch 82 (branch 90 (branch 132 block66 block67) (branch 84 (branch 110 block68 block69) (branch 78 (branch 94 block70 (branch 106 block71 (branch 110 block72 block73))) block74))) (branch 132 block75 (branch 137 (branch 77 block76 block77) block78)))) (branch 94 (branch 90 (branch 82 block79 (branch 77 block80 block81)) (branch 78 (branch 106 block82 (branch 115 block83 block84)) block85)) (branch 106 (branch 90 (branch 92 block86 (branch 82 (branch 83 block87 block88) (branch 132 (branch 77 block89 (branch 72 block90 block91)) (branch 137 block92 block93)))) (branch 92 block94 (branch 88 block95 (branch 84 block96 block97)))) (branch 92 (branch 108 (branch 91 block98 block99) (branch 114 (branch 91 block100 (branch 82 block101 block102)) (branch 115 (branch 130 block103 block104) block105))) (branch 91 (branch 108 (branch 120 block106 (branch 71 block107 (branch 148 block108 block109))) (branch 90 (branch 110 block110 block111) (branch 84 block112 (branch 114 (branch 82 block113 block114) block115)))) (branch 88 (branch 108 (branch 82 block116 (branch 77 block117 block118)) (branch 90 block119 (branch 84 block120 (branch 115 block121 block122)))) (branch 90 (branch 82 (branch 115 block123 (branch 108 block124 (branch 110 block125 (branch 114 block126 block127)))) block128) (branch 89 (branch 82 block129 (branch 76 block130 block131)) (branch 82 block132 (branch 76 (branch 77 block133 block134) block135))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = false) (h93 : c 93 = false)
    (h111 : c 111 = false) (h123 : c 123 = true) (h97 : c 97 = false)
    (h109 : c 109 = false) (h101 : c 101 = true) (h127 : c 127 = false)
    (h121 : c 121 = true) : Goal 200 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 200, (0xa000120000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 101 ∨ i.val = 104 ∨ i.val = 121 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h101
    · exact h104
    · exact h121
    · exact h123
  · intro x hx h
    have bits : ∀ i : Fin 200, (0x8022a242200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 109 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h97
    · exact h102
    · exact h105
    · exact h109
    · exact h111
    · exact h113
    · exact h117
    · exact h127

end OMA.APgreen121

/-! The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightgreen121

def c (i : ℕ) : Bool := (0x50108020250002180a000520800840118202110004200800 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = false ∧ c 93 = false ∧ c 111 = false ∧ c 123 = true ∧
    c 97 = false ∧ c 109 = false ∧ c 101 = true ∧ c 127 = false ∧
    c 121 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 199 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 199 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 199) (d : Fin 100),
      0 < d.val → a.val + 2*d.val < 199 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 199) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 199 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightgreen121

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H2_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APgreen121.forced c h102 h113 h104 h117 h105 h93 h111 h123 h97 h109 h101 h127 h121
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
