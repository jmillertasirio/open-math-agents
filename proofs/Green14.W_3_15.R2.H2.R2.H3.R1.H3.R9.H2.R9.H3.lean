import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9

/-! # A sharp bound with red positions 85, 107, 108

We need only positions 0 through 194. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 195-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcell85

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 195 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 195 c j (z.red, z.blue) := by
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
private theorem block0 : Impossible (0x8001822022000000000000000000000, 0x10043128140000000000000000000000000) :=
  checkBlock 8 8 15 0x12d0e205aa1cea7108742c25db192a42d50e095274e24652221d4292cd51d76c4c8c87586852a9e022027721e361dc850e6878282a49e9905d27a1c264c9398ee10f3516ac927a5e172f00e30d48bb6321ec871da21b194150a3c8954393d4e5485ac64325053b50a2e50e4f12aa94bc7c0b14294a40a7452be6668989a8509625d0a97aa950640a74918587110213a812950a89c654e0b58cc350510221a9d39aa43d6660c9448fce70b4bc3c4485b3d842e4f330999a9da588e2734184b666835a95220c253191c4e611d7a8e273429270e6285da4094b19026b2539bd5623954a21a6593c2d069d1f244dda52a1691338850858588554a64eecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Impossible (0x8041822002000000000000000000000, 0x10043128140020000000000000000000000) :=
  checkBlock 9 8 15 0x11907b4c84ec65031329413b7dc364e25ca58cbb4f911a1354b9de1610d3bad49ac060a17214e63236030552919081232a53bc2c42d2e4654b0527cbc1db0d99852cc4224978cbb44a98af9898c516a5497297294315f2112b93d54a63062a5cb5294b677859330a54d9531b097928a95c9ea173253ec9e2549ca4a97224f93bc2e9e2a4102774b840bd52152c2c2956a4bc165e6f09b3d809e8354bd54a2a42a44650a54a24c6a5378f5081469129d3154e3148c840c4d8aa72249b4b84d89e97046502f531a961625c31a370142e0a137314044b92d4a92d80aa410a6d90844c4e3ac57cc3c1228d42d064a84f08540840c3cf6974d885244a30ed98a544488311940a5c8585bd5015290110b4e9324f119436164698409d33c34954050644c9c2063244d1a216771ed2a44a5d6a11a812442051a4c8814dc3411b318e9025283acc5f2890f9989229540552cf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Impossible (0x8001822003000000000000000000000, 0x10043168140020000000000000000000000) :=
  checkBlock 8 8 15 0x13513552b14468409c51209f2f4b88d6783266a4d44d8a26499c9426c30a249996c854b1d0c99781c4898dcc4b18781926d4190a4f087b24da449c43b84e93d2e13afb1dc8d4654a812c61623440846c64ee8909d8c88d99c7740a02a57f8a5037a14898dc3c264b1013d0b0f8ea9662ff90bd409eb14d9024c91a3240eeb14a9bc918583bb25370953bc4dfe0711d56a2327726d136290132a04204ee129329de5f0b4b843ce6710814c85cca52e1dd1ab50989357d9dd324686913196898cb4e67726d629567c342c59e3b8b106558a1471379137f89ea44776483ba254a2761428589843cdf1f42d139aa4a6d06f25c4ba262609f3308937c4e1e80c744c536328205366f25e1e255923bc358af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Impossible (0x8001822002000000000000000000000, 0x10043168140021000000000000000000000) :=
  checkBlock 9 9 17 0x19ef542c3ecf65290b4b83bc4d9eed026d6b0b8493b4bcb11371f25efb07785b3e0a1dc8983bc2d9244df7311f6899eca50b5388389bd3697050c9626cf768ec21cda67885bb4b93d442dda679856a5183ed8b053b4cf42ce63241f6771ed4a64c144153685bb52f2d11a4c8fb3d882ac59e105429b4679137fa343fcf642d9e995a9460a23a9c44283ed0b2f62a64b90b967a352e0b97693a629364f3fc628995a88799d3a09d27cfc6f769217f9ec1c519071278713da6d3a1ea8c9c48d5a9214650106787a322790f90cfc43ccb136289104f3bcbe162e45c96a6f0714e96a5c9371f76a5c4288c9ea590737da1e7f9c421e5b2788796d36974e9325c83d9fe6712741a74a32641d4ee06734ca4ed38a5d6acf4080ef0b64cc4468b91c60a1ea7164a5c415721dd320774cad562cf4ac3427b1f9a90b8693601bc67a0a14c71342484a6c90a4b0b06324b0b50842d22651dd2a4dac42561a038cc52a0e26f50a1626098a149737c4e16c97690528c9cc4c08598c4c50c9489bfddb0b11d4954243c3bc050b4ba6d4a23e8991f06f8fc3cff0329bd4244c4e7a929b443d3243c4f62687a05431d0814cc342559223b094341de4b0b44cde414414f6a52144491d80a1a8106f36a1a958f80dea752a048927a86a561e970978fa8d8af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Impossible (0x1822002200000000000000000000, 0x1004b128140000000000000000000000000) :=
  checkBlock 9 9 16 0x1c3330a58b8c570a3c2726b8b92f8db3c8d89703bc9dba8f47d2a2871919f2372843495b3d2b2782bb41522473f629accf72833d5295868750d6c923e23f35042d0e7f09649c5da0ef391420815892b3f324aa0eab1284ce226127103197d1243842cf48947b15baf9067a84b1388892144fc7d8a044a94953148590a2a234254a554854a258a77a59ac4aa567cb3d1b7a847a0440ae491042b3df2a116248ccf40848912b92753f19085509192128da3d023b8dd12d89a368f4a844ae4952753e7121a4fa35daff1c20ef2f86a2a27c80b944689144b84ed48e3613e455ff0d04352e9f6292ae12a5172362368f3fc5c93a9f86bb4224224eee108dbb4c68f17862a1470c3517454314ee2f8c670c6d3ee5a384497c631c2375024a845df2710a5374ca414ed729f27516a232ed3d54a7ca1a49dba8131a3c8602a9c4e14a8454c6a57280e30d769c29593a3c6e8425ba70c9d2a2557222444a2a20add939dc876293a9f2b823e0b21394ed3e412d54bd642042b14ef237cbfc3e62686a2a12189a2b350ff4a846c35154f909215f2c56e95210a9d08590bb44a93e7cb15c22344490ae1294f91125c84e9724f8c89d70848a948554904708955490a990f99084f215c2c572cfc3852a0eeed0979de1add2789503bb761aed45ce1478455da62a24112c52660add4fc9cd6fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Impossible (0x1822002008000000000000000000, 0x1004b128140000200000000000000000000) :=
  checkBlock 9 10 17 0x48c1672f5391f27093c8d35388225ca59a749570886966710958f8b967b860aed12a255525281e52b3d2128911e0a527a04959f884a263edd3958af904e89e89b84a55384f6796611d434c2c50955482052aa762b95f20f94a8f254ccc1e495328f92554e3949567c8c67a46079408811e58aa57c89d0812d99e3da6c67b852a052c8d9e9b29c53b15ca5493c41464a0a9b0e68d4a9ca1bc40a9429cda86b14717c9532b2cdeb0f0cf89847a94b98287723d321124694b0544e729284496c3151a4485c96cdd4f94a279dc8f97840ae4328654793c82ace1e12336b141de4233d094ab74628c506d4cc05cb0f7c833d3a2761a599742253e7c96687129388893ca121e51a4b4792759e9501152eb14a547b965e0a567cacf916a5494ae54a9670f7a8438a57c8408e2b55985cc941d4f930cac3c9dc96acc1f325455213cd3d2a6f0a57c82e47130cac324f27713d2a8f0b9438424b677086848f2b92752a9f0e503ac252a77478890b6212955c9dd3f2776c2c4a889b14a97ca464650d1138a853c4c9572a35da0ca4aa74b904492b214ebb417d128687b4a8775491943572e513e12a438482fd1d212561a898226797297c7b53b15c213512a134792e9ccef0b29c1c2950f30b9794e4f0dd3b885ad61a0f6e11d5ca8f0425ba099236825d72b16169f9387315262be41b58a1f29512a4f85b9429c954e85492a9d7a8448891126d5c8369bd2b0b0894092aa77281294665e90b94f940c2c44c9e039a04bf2f1bdca7c92aa762b861efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Impossible (0x8000001822002000000000000000000000, 0x1004b128140000208000000000000000000) :=
  checkBlock 9 8 17 0x214e262a053a4ac342144acdea9868299126f1124352a3c9cc6762be4086be562599bc7b4a94a469361c2952cd3a0b14d8434aa854a9bd5223c18b1727a7418a795392147833d628d23e1a8508121613338c7502b13151ef90b185acc059a2ea52367a9d35936010ab3919448141a7409a5f8ba3562a933867a343154e991172a8e1538de1b5929504cb3c892cd0210b2bb3d2ab50b54088a97d1a4482ccaa8542d2aa9045d064497d524cc0ba3c97d06538e31707970a163854e9567882885588aa40882842cd562390792fa059f0b027c74d61625f85aa4a759a74e6f50a75281225d529c26f5488291a70a9d3a14e29d8a850449ac9537aa5f208598d12a5234951233d9369d070a54dea97a842b14a52743d54a7caa42e54a315f2791171c2b93e4c54782054a8f5a852c0409ae17a98a854ec842029d2a4b970a3a245f31308d26c2ce4e9d2e6030533833d02a91128d044ad59e59c2c1224e93c8997b844688d4ec14254a731831a042fa349929e2efb13a0f25f468a933d3208d1029d2fcbe1608d98cbc4cc863a13244b14950852792a2559e44a75c2f51324a896a555248be4e6e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Impossible (0x1822002000000000000000000000, 0x1804b128140000208000000000000000000) :=
  checkBlock 8 9 15 0x19e48464a0b0d6e952fb090b751e09b21a16ff54a1a59bd414efb4083759258a442c67e44cb140ad51e03bbee273f67821e7f1359bb413b092e5da23c276032121a0a51dc9b30ad6026ec16160ee4194f3f23220a855291a1956a70a3df6e5046912132b567c05ca3945a8850815aa548d85b748902053a72c5dbaa77d8122b32e88940cbc5ab3d051bc0a94697c870894092d465c2e5132205525a9de5ef50e5598415424e92a2d5724661ab34863eed11a1932d0993b94e894542c4ee53b752a10d0b12b152255216a6342c5a8714482d4c7356e91b2b76bfc548325524f11ae509521b841bcc9828489526370a2426b173246fad81433d8bc9cc553b765e37445d4e950234bf315892aa97f8232714e86746c34162639a80eeb531cd5da4690d70a541dd2aa967bee3673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Impossible (0x20011824002000000000000000000000, 0x10043128142000000000000000000000000) :=
  checkBlock 9 8 20 0x254d27c9b47b0879fe6d9f94a9d1de1266f142ad448ad09356c850d7c8ef10a11b9a93c9ac3dca26b0943dde894e9cc17c12f449324282655a4e93cf6e5254866b10d40a9e4648d2617ca71ac93899251134687306d234a624a992e4f20778097d3a819792b0d043ab44ac367e85a260811dc8d21e1b3f053a346d409e41126d56a1b0997be404f97c8512469020e2ad2349d2050e9f9983693b2f11a0790433cccd132f8e6810429e49d999de5f0d08d2f83b8811e4772fc8c3cc4c7397b940329ec7921c8c9386bbc234d69f938abc4c49bbc50c9390c2c8589f88ccfc17c86791cd030d99886ccc7389cbe1e97025d0a7fc8e5e089829749d11b0d4a83bab44281de664f919270d21211a631de461e54b2f0950eead84bfdf210a7710a449ac2249e3e4893b81ad125c90e3ccfd2f2f0779c9122352e142870ba8d0ba899797dca03b9ae467fc04428be468234bb2f4b9f30d06b9791b7f8504d65d4b87fc34937cc25de10b1913521632c94240c3199fbfc3fe1a90be410e7117c449ae6a974fa8c48c734e87293e77a843c885c8dde729024f94a9d418e5119729749f10541864cbd0b4153e399b4267194166a49dde3980f65d9fc640772ec265e0f65d90c9c7372a75120793b8e72f093c2e1b050832ca8d1a05d44b94216b92e93a8112f448f24e88d1234694af904ec25129f9994c1029d234ee779cd2e0df3d0ce39a040ce2e92f7c914e621ef92943e6130b418f9519dc8589a97612071176434382a252aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Impossible (0x811824002000000000000000000000, 0x10063128142000000000000000000000000) :=
  checkBlock 8 7 15 0x12721254296020b9918772e527212561e970858e84861e792eb1c24cda1b5f243e1a0da07785a5ca33cc544381acda792052e579470152831e16e550825d0e8528d5b2503c8dca1a54931fe9d39841a84274e642cf941a247c87cc966a454892ea555e4547301bce68997a8425e85cdcda86a544be4e9d6381932f2189d2b63e499cc21e9d224ad3986f49c2d2e12e1e51f2f0504bb2f449acff22a9351c2410d3ca16f987a363d884a247b4e80f30d07797c04d685c8c42cee7312191a4e8587940a4d2e0ef2318c73294296161128520c9791832a2484a5ca52ec84878771f2730f990a0cbe23f4b1ccf625b0152886c8c7324c3e5260e74325a91cbe16774b9e484a1a956389f07aa34932f92f013e40937f97c9791c340ee89498d64bc254699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Impossible (0x80011824002000000000000000000000, 0x10063928142000000000000000000000000) :=
  checkBlock 8 8 16 0x44a752b091325386d4352a12386c2424e1a9912f44e1a56a9df2246428e67712aa72653b0f089254ee4063643442be5262342952a7c9dc20a893e64220a7aa26369f4ca8c0a18a94a672e8499747309f979199e9b44361e951f20ba872262aa110b91a761247c93101968951ec8323f4b91a264f07b4061a469840f2832f81ed06448ef2344c9e9d08d9868e49a8c08d96c36624488d7c9cc1e5f244a15322467b22617c7b8686f17e1e909e48690d4692a611313e5324a9cd1521a11386c3df23d84aa26678aa154ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Impossible (0x11824002000000000000000000000, 0x100e3928142000000000000000000000000) :=
  checkBlock 9 8 15 0xc74e91a12ec74dc8c469324e8814b88d0814ba76332f0c791810ea12658f2301e4ba409dce61253c94e469797c2c31d42142c73793f03da153b0925c25e9746817d2f40a5d3aa78cc4ca3049a5d3208d3ca5d4e1332314e4c839a469929d2e57cbc123a0a5d3224d4f217280f32f99a5c0794bcbe66a502054a46cbe660973ca3526a76382bd12e543424d121032f99b1c112e597899817e47277293f2f4ba6616f51098f92f9988f095102a79183ca05333d0999190249a24395124cab67e2942164a6b08931a4c0e54bc8cd699cbc84a3d462340f32f528810f28d5388714e8d24d433d0e524d32247093684cb951a8963821b23979e5374249f20a4ce1a4bd1a1e52141499c34de84abc4566e4de4a829258489386848d1330ccd1ac78584a9bc8f247210a791c4c4352a031a84de53ab6266702865eb71dc6e11f89a8424e1a953791324c1e6030d23532142810f2952b54e7304092679468a7265ca23a869842664629e26e527842c750d1024a94a8d24c29e2691926e59f94308a9e50997ccc234ad85837c04d7232162132382a4cee970a12248d21a95998869b612af07944e6606f89ccca704b8e74389a0a998e8790ca93868449ac48e0a89a9c9946b1e1ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Impossible (0x18005824002000000000000000000000, 0x10043138142000000000000000000000000) :=
  checkBlock 9 8 17 0xaf21a63a0cff10a25d327fa8c1368586853c3509063cbd32ff8ea42d308525c83278ca0a540a5c735389929d8e2644283ba149737b4c40a9c4b837a84994291e1bc214de3b91f4f47cca23414d0239a154f2f8e877097449324a81d5426d26495429bc4293d8fa3ac984804f4d9a5528109e25c69a3c1bd0a4be0225e4f1955299234ee1526f08580a05371d47e1b33037c7e6610a8d53840a14214de40aa53211a4cd4c10252c84ded323ea30449ccdeaf8288525c1cd12224954b91f1a6284c72f2550a6f0a32152ac984884c344744750b093ba8dff2b009b27a9b4f37ccc0e29529413681224a5aaaa48508539cbcdf2b908a90875092e4ca04d309769a9415242cacc73989713626aa4a50e5508ee85052aa49e839984c9dda66f054b4cee8f92c2c8f8735791e4849598f333786f0c942a8442885649129584840944262ff39b1c8f04093d2b3798ea928d3231c13354a255e479bc8f91e80a667214b2110e42902214a62be56a123e4b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Impossible (0x30005824002000000000000000000000, 0x1004b138142000000000000000000000000) :=
  checkBlock 8 8 14 0x49c4d0901c50252cbe268584a9126f07135a4e1333042c24ee132a9247094850127a09e6344953132f817c779fccc1cd42e5087428956492e1329721527099790d01de668591c253e075214d7237fa8c0ee9f4189792384a1a8b9dd2a39495468a509590c2490852aa6724241bc8b2138c4c28c5d12af091a8e1a858870af509131342dca1c4494e64ba64918714393244a8612099a0e9ea1084a5cca892144481bce62795427a15422a4854fa040de44d5e6128d124ba9642c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Impossible (0x10005824002000000000000000000000, 0x1006b138142000000000000000000000000) :=
  checkBlock 9 8 16 0x1264ba04a35491b3342416e9942869aa44065e97379ac21c6b6990951a3c9f842cfd2e5198e21261213311a672a065e578a5264a92051e10e22ed33788752902610529852e54946579052a25e8510aa324c24d0243b1caf10a2154612681102856395e5350cf425e5e25ed33780c29599a355f2b1a6102a518e409cb1d073579a6050b966b2f639be662a421e7e69b1c030a94de3dc840da53378f6a19c8e2af8b8c712ed314206f24e5ec725e3ae54c921031d23a19164271037b4ca23aa1418d464b83a9bc4ba4d8e9984a24102613791e484388c295266120a940c342265e2251f1314d34881868206526f2952e131428ee6f23d52950810e295294de928225026f0449be66929842065680a4a7754c8423e5e4a8979be26126892652f09698395120cad33948935cbc80872a064a1a6a92262e8fc84514e221c895082860a934cc258f0b0a18e8264c72f25646142876384ae3a710711869695126a10a20979cd8e1d53e898f87749a64508989ae46958638fa1546ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Impossible (0x10041824002000000000000000000000, 0x1004313c142000000000000000000000000) :=
  checkBlock 9 8 19 0x10a6508f214a206f4291f2108590a04ca9906132a262605144902850a742921408c7449217aa661e48c31d320ea8708792c9e47a146f10a4949a812266628d260879bd8e12f4393c8f69a154f1301cd4e1bd333789bdd431d04b9e42bd364252f21228ea25d020f2694a849642fb1158bb4cc71153c92b0f0f74d81be2f31425124988f05bc249e105a643dee8528824d8e57c4c853dd0f40cf5426d2267d93e7a84098efb4b9a608130a555e29c39a2a79254205ee7dabc3ee02a324840cbc3d4ee4c52e7944c475025b88153a3c18451bed0e9f42851a850110a3c98e44d47232dd328d0798a84be66c78588d22a792161e06f29d2328c4c448414292e089a4697289bc8d11ab73cc3e6221443e627aa5c25c93848c70a32a849c3deafb45ca2890893981ad12511e52e999082664f37889a1e6f7b90e5109339a8c79023499288ca3690f353987d93e51428f204f36a242b93389a1643dee13d0e851e49937b1d42ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Impossible (0x10801824002000000000000000000000, 0x1004317c142000000000000000000000000) :=
  checkBlock 9 8 17 0x2161237dc2c91c5d5e095a59ada66d02a5a7237f9438bc7414a7985a2ead15a48428cf2ad10b90984296470115aa1928872547713d43420e3e8d91abc43838a548d08792a94d60ee952148914642a3646a1a561232f8eea31e44a9bd26d38b80a5219ac15a718694a46a8e473f246c7051a34a9224952944a9133f31e468babdf7150fb4984ca5caf9189924c49932a92bda60d32ba6469c5cfb42c34caf14a49becda48e3a6b90815a46c8e2f1543412f2386a64061469a4f52968248c4ca346d9882be2e8d265033d024da71725cda3241334363a955b213c83267a0a164c85f66d057c5da64ba3412398c5e7b0d4ac3c34d2b42e4a1070d34c1bc8e8a947b4c979dc3c434de52c2d32f70859b8f7087a14a331ccb214c8990d37b90e852bca35084844b9e526451d41933134a54499123dcea64a84da45c1c532fb8681e52e63d0c9328c12e999090e7b93e4984399421b2f49bec79519c43784c9cd8e7b847ce6429267551a855b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Impossible (0x18001824002800000000000000000000, 0x1004397c142000000000000000000000000) :=
  checkBlock 8 7 14 0x11327a61434869cc0699ac3cda4c90d0a18ec3d0225f0f29803cc263f37a993c0db0921aff9b8255fe40cf61f2b398959b44f2540ad27cde3e879fe7389847a34434d29510f21f0d95847a341ce26a14063a8169a142266f3c8f63989b46892c4d4a4340df0f202d328c7447a349b1cc47446c4e6644da6a54084dc34339cc0ce739ec4c8d08d89a1223e1ad34aa5c1ec39a65021a6899851a21e43497c3ce73301b4dea12367a56c4c1bc1be6240c3e3a89b4d0ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Impossible (0x18001824002000000000000000000000, 0x1004397c142000800000000000000000000) :=
  checkBlock 9 10 17 0x4ec54c3d2115263850903398788580c7434e022728f6492b0d1a64f51d20a812bd425688f21aa0a0a8128411e69c2d01414da285018ea94c3252164c48122698aa61a4ec2b65689cd489a570d031cce25f3d54ce4cb1d8784ac50c063e85a266d052c3d134bab480809a4f42a850204d42a8441a3d531d0f21068f54838aa52b0d64887a266d047c051326d531d2560714ba048525e8f54c35a613d5092e52c1414f36986173344c11f2126d4a42852c850d4ab4e4aa09bc90882cae3a0c9989a41c52e428c30d4a80a397cdd0a6315e87820d5f250e6494ea85378d37f8710ca85649b5422140de851cceaa12421dce29728c4283cc843b9c52e50b255b090ff468494e6c75681350a6f027cc50d878426664b4b946087c75a68528242da697378399a68528dfe770699dc86a26978ea041ff0d3c88989b869543ba343787fa361ead3984be1f1d44d2510f98c350ac72889707792b4c99a2625e0a3bc3434cee8d80820469a270f1a689bfca2023d035790cdc227219bbfc89c3d0132c741371f4aea24ac95ccd130833889740a026587c355299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Impossible (0x10001824002000000000000000000000, 0x1004b97c142000000000000000000000000) :=
  checkBlock 9 8 16 0x2344fb1c42646d321a2b6120c956a1a7919291abcc73b8af2651b2f41484a1608194c2c908f309978994f856c2452c8410b09454e29f518485069f0eea508190a2e8aa240ef333c9468d57820a71206533710956c8490c5d8efb0c78b8478eea9698485f671056c85f6c734e2aff073979322b64653847aa5a60d329e664c8429528f8ba4731152578265529cb4e46294852363a810ee22e556392e31c978489723d5e21a712042655257c8d0b69cbc25efb29c4e55242994da48cd38e84252e892155b2135884cc448e630d2941bd2e63ab4246af23c938ba34918325124b9b4851a645d2691a36620a28512e9940cf49e842a3412e9946891a5d5a771234b9a66d31e624cc25d328121212e9949a2f3186853a344495b410a746c062b2f0499c429d2e49a94da12ea52655b213c812e71849b42431736a3aa515e2469753a344348d3ca660b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Impossible (0x801834002000000000000000000000, 0x10053138142000000000000000000000000) :=
  checkBlock 9 9 15 0x937daa495264972464bad41f6f73d845c9f1b1a6579272710f35aa6460b593c8d0b4ba0491a3a0834eabc737da4a06d2b53a4cc8c2b646975ac845a93a5484ba64a9388439069d2a41e52e39a642550e41820d3a6d254f2b59e887c8c274a96995f1707b91a6412ad32bc9791a16b53bcc413aaf3d8a126424cee9d04a9e5fe7b286254a16983c90ad37f87ba149d1ef2d859b662484871214c877428e32b0ad0774e875569e47ba54e61b5270b4bc244b90f49a4610e9d264976981cd02992a4e20d33dc8c91a5c42d2ea50e652d2e579ee10e9d25da649d3c096cbe46b54b926424f71e53271079579ee832984cc741a53a2429d2661a2be3b230997ba94ca0e691c3c10f3594e4650e169709d91885a469723c4092e3da7642af12745e963fd1722e5aa3b2390b4cf73bc044b90d425a608f5ac6c46da6ff0d38e885296470f42422636236ff425a72f358859cc2663687a12d3041a962e84abc216879de46973c82949ed325d0e2644ba370143c10ab510a992a6622654a4bc2deef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Impossible (0x1834002000000000000000000000, 0x10053938142000000000000000000000000) :=
  checkBlock 9 9 15 0x41c5c03bc064f0d4e85f549fe731050992565f0d3fcee095979dc855488aa244a9124250a7710d2aa12714fa8c1dd3e0a54e93f215481764250c8c90c1512af2160f2975682be028343d3a28c85a5c8f1ed3206da6a3c7103bad4af3d9ba4b86e93c6e9ccd30e69753a743746e9cd3a405130f2734ba650213b2d038cae5a971213791edd0a395bfc3b87b0d33dcc451b7467085cc65a737fc341cd2e449ba34d0228d4221f398684112b84a5c890d3539f6a50a37d94edd90c152a09aa424985cccff0e2216b54793a11d30a3c9508323e6240a65ba0d33b9c41dd3281047cc6665ac2d2f0d25e0a72f408388a137ccc4191e428ca996e8835284788f528ee992d5ff0154bdc4495e12e26c8f5a9e44b96a216973dca33ca64368930f29756873246498e69728d327105d3c92311e975aa061a21c44a1205d4cc15a69707d9765e82abc2262e428897da8d3e1fe6d21436a0409a7387a3623d5e08f27c3cff69cbc01c616b536cc51e4cc2649a81035a651e5ac2d2ef711e0e283215fe7da8d52f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Impossible (0x88001824002000000000000000000000, 0x10053138152000000000000000000000000) :=
  checkBlock 7 7 15 0x37442da634cf66ead411d51cadba9923206969ad4a744cf623a8523a215324ead4a76ea043765a28c212dd295472b34e0a414408b5829ec9910533b761a951016e822669a05bb1d5a88328c11ed32793af51138ea5e8591d44d1b80b7532a91ba23add50854b4d4a06ea25472b8480809d5493dc7e9689b4c830893765643506405a6899bc6e901418851127310b1b5190b699dd3204cb747b959cd4ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Impossible (0x80001824002000000000000000000000, 0x1005b138152000000000000000000000000) :=
  checkBlock 9 7 16 0x106405526708291a712661a027e1a7796a6552a3020d52992965a82882c8d1b8484fa8418485a09428d8ab1c14afb264b55493e2466b24c274678ba043ec9935aa61e046c54d69f08914afb359260d61dd265f4c96aa9518146752785293a6b28d52991322048ac2d0586ad5a624c485a6a501532d8da7c9d41854cb51510f4349854a2a1528a94b2d8d9ac33a4d4717013b2140cd5121c62a28d4afb036c541bcf2a549a9d8ef505f5a9320c69916af51e5120951e56a8d8a84fe87090bf1b48c152f591821612892131b48e3a75030c8cbe448215ea7d9ae360e6b50612f82c97d6b1b3ec3d4be479e62a8d1261ad3e8d909135849eb1b054a0cd649c8cbe25b1b24c0a26b3b93e8fc2512992964751b4c84862f4b3ec4191ea9808438ee79080d2cd71b035a248324cbe24d0efb8aa95462532d048d6aa3968a909d3da64b590c042472d0449acef1b4c891c748d5abd415a7952806b5c9dcf24380c2892c97c9f51a3424d0e1124397d4637952a58b8870773c92a518734391e8d5ac54428214ba56a25323ac25a623a54cb4295a71525a2361a8d8851cca310b918309dc8751a962afb03dca4e217c919ed1d908a50758ea8c28e3b1b02fc2c939192334cf610b7d9dd4b2180a6428d121cc51c74ea2167b10b18ce64ea25328ac258eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Impossible (0x1824002000000000000000000000, 0x100d3138152000000000000000000000000) :=
  checkBlock 9 9 17 0xaf91a74dd0af97a349908ab94e61cd0ef509d112990798a912b51330f39839a7441a948f57bbc434e64352e4f824cee951212aa129f5188d1231cc8b9acee06b52c851295095224d69f5784ac8c7322a84899518694253a4ba7c246774a9420d2712851aaf6382470f4ba645789d234d34849991824e1e9909397bed2e711f621e5793e4616a246af7dc9c24d4e5ac3cd34b819d3b0f11a2364652abe2e810f62252357805f4ecd42eb4e4e994252e1c4174e289049cba9d9191aaf121112a32064e977da7c1cdf6146fb10b49a752e087a4e17013ec0cea769a054ac77a857a749904693279399a69712f4688dc0532dd05793d0624a9d3984793da615f2b03d53a5cc86567925ed323d2e34c4963e9d23dba810af8d857a2423e67a090297374e624aa525cdd4244b9ba712854611e23cba46a5c8fb743a8f2a525a710a74b93a5a8a5374ce816980e69d4095406795a4ad328cba9722414e6d6995e518af28c185a69796a943ecaa0a769a5caf52a12dd9093b069a05729714edd86a5441840cbda6264953989947caf095234c24ca8c3c84ea643693aa7408469e436a052130b4d4a12b2b0956984c9bce64ea032f28c255a629546418469332b39c7c46d065291aaf6eb1def05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Impossible (0x811828002000000000000000000000, 0x10043128146000000000000000000000000) :=
  checkBlock 8 8 14 0x42bd44885709180b942447949bd4baa511b126b1244791bc85b950a0e585bd40933bc8cdf0d4a88d83b9748791c0430a54a12361267785887a169346cdef552c942852a0892e92f938b324d2ee54ec240e33509348e4e849941cc9354846ccaa9598f695868919e5090f30112d80a24950499b6028492aa172a648c872c64f51ea9585885cc485bd4908919ed0649947197f885a4cb303cc6d06499471923649c8d389464ac8e1a11b3cbd459842c8ca6a3659c65132112590a2a950214f2777a896c649688549842c654721455122428ac8d2aff52838923246499c4b38586d2729d2144551a4293b499c5ff1923642d238a849e46599953a04ea4e468304993b238c9c50b0d11b236ff42e62286499468d8a966f521608548dff43418456466d49824ccb0d3d50959a5562ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Impossible (0x80011828002000000000000000000000, 0x10043928146000000000000000000000000) :=
  checkBlock 8 8 14 0x42a9c29c0f6a79f8ce84c3cd3589230ca195062a4853ba6410a7b91a9d3b0d0f623e53c8d3203ba4d326d0db1509384a852a34c20c778092611a7b53a13234e8850ca1ed2a50a640b301254f646837cbc8d8983ca3526a752c1410f69a454a42821e792154a9353bd446dea868893d428e7691a17211124ac2420cf2358d328d3e3dd2c9e0e3194c48dbd67211a7123228e424fa247b42861041ce53b2345448506851264141266d9fc551a1266729c6f429c432871428277193393169a362a84c344851b3890a236858abd42470d21a8d06724e470536834cef2106d46c54f69558843a0a90ce446e16069d2e5a9093c13642858ca2a8920a0614c9e6428aa5411b2d8c86d8aa3685bd54aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Impossible (0x11828002000000000000000000000, 0x100c3928146000000000000000000000000) :=
  checkBlock 9 9 15 0x264264da25b3304b9e65aa752a120d7094cc35a9d3b2f0a706d234ae1bd4f2f72843a444c893509b48908953a354af900f28937cbcda4141e5132f089998449754e225332d52826a654cc8c29a894b83da25321ac7b53cbd3a14f0d20a8981be271d4291ae50225332f8091a4143ccb48d50a95f226c4988aa4d621943dac52a7284aa446d08a9532d4494c2a41e5133b2ba4c1cb150e597cb51236b4d4a6f0534b912225a609539ccc8aa4d6213a0f32d37cbc9507925676930969bc9d26e5e4be56085469e4812449d9db4d4aa77ac3ced079414da25a4b6666f112995290f49c093919dcca994e882825d3221d43059691aa513220a899b48d50b950d7c82ccee1267787a94b107758887aa52a728599e415f418aa24598774aa3212679929b425cf24882462a54cbd132d529bdea0e305254298909eda679043a24959981ecf27121c16cf29569a7c4149521893a24f51129569abc10a89909254852a1272328521d13214149389790a563e0924ca24f50890894cb4d2337a555ea502470d4c519a3a355e131469331f10a9f3896610eb31ec7713992a6247cf647d664d4aac5db0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Impossible (0x401828016000000000000000000000, 0x10043138146000000000000000000000000) :=
  checkBlock 8 7 14 0x2131f39a448727c1c5460ab094893246bfc0af1b42a4e10a6f21e16122ef10a6f7d84e923350a651a15fe24e5111a43c2c1bd222165343bfcbf2303fcaaef3ec1de42869a6855183bbbc518e6ff035a8dfe8597d1a10f23234a3217334892b1510911a4888d246330b0993c922fb3182333185c7c11b152fbfce623b2149c50d3e77c2d17077a7437a4486fb11521bfe4611a4a9230d0919dbdd1723e244be1332145676ff10a469324a8909548511b15123237f84aa744aa153f0b699ec1cdee073489bc8727e160a3849c41bd224f91b0b09990bbe4609137c8c9f039a66172104291a5551923157dbe485843c2c0c30b434ca854a8195323bd0a7b4e886c640c27384c2c0bf0d30bbd22b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Impossible (0x401828012000000000000000000000, 0x10043138146004000000000000000000000) :=
  checkBlock 9 9 16 0x13f45437acc8aa8c29c7baccda910d30d39dbde3e2649137824c8f1934dfe2471d07b9dca2a3069a1d669106f41a4ddf0d0f777836cfdfe04f7fced464f8439b47908736bbcb31bc8aa8c9f1233287fb4cf75193ef9869c44987ba44a73d8fb22f21455f208ca4616ef59bd42050a1eeff8e8832140befb41c8c21d0715488ef22a1b50a3cbfcfb3dce215e48c541dce64286d147150777f9f285989c424cd3368ff46e463ddf22bc5f21c49a9d226586849cbe17ce67121422f2d46dfe42dde08ba0cbe5d57c544b62e0e32d2be2af97aa348287b9b47f87da45068490b230f64190ab30d33688509336bbd061ded324c4291b77a42834264642cef59c34ca21498becf7424429e4514999f927848798284fc825142c34e21254196420cf67121477acdea9d0914183ecee4ae13051150af1a8419a6391c62b313ba3410ad324e1a496468a90b1de69a1d221c612653684f115425de830658587ac55fe379cc4265a82a160de43a14733284e6630b3dceed33d8105a99ce3ed310a0cb25398184e72b8f9eb0b27a09185c9434e3e8592691c34ca7abbd6695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Impossible (0x401828006001000000000000000000, 0x10043138146010000000000000000000000) :=
  checkBlock 7 7 12 0x395094a849e4a84a563f5901ee333d25424b334ac2cdefb27a0d3939ee1a8a9f222af91ee120e5929cc174e637a5616ef03cca6824687c91a878a9320650aa7b2f91f7ccf43e5158fa8c9584bfc08d99bee3211f699327b23ef986a120e669c9469bfc2ccf939bbe16f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Impossible (0x401828006000000100000000000000, 0x10043138146010001000000000000000000) :=
  checkBlock 8 8 14 0x1232cc4bca446e124688a9cdfe85a54154298ae874f87dc540c6898f8d69f0f58aa35fe246f92351b77a8c3990942d66449f246dba21c898cbdc4a8954f91b04f9ee1a950dd25d3ea37d88d9e50901ee4e65868d384a54a3778429bc2cce6429467cbbdef5103ee665311a732cd0e1f67b25c3fce642d2e8d22a455fe84a16dd4a86e8f29f08d8aa127cbfd462570946c37c350b23647da68cbfdef311094b92a12e42bd6327c8f910afb08f93f4526c2dba13ea31ba154f2890877d87985a5c4e88abed0b6ea54ba0f95192e8702ac648a4ea2414667439131503fce669a9d123e52ef504b9bdf6779fe26c9d8591542cdd7ca14a20a18e669954f6794d41ccd33ca553321 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Impossible (0x401828006000000000000000000000, 0x10043138146010001000100000000000000) :=
  checkBlock 9 7 14 0x7da5c9d2321df1d052b4e93157f9f2a31fe859e44e9414483da7c1cd2a3fdef0b09f4a91b7f9ee9b08fbdd0b3d91242cf752b4cf209b29839a35128708e8878a9f2897fa8c2648937a3e1128d27646616d37fbdca3310425dee53d52e2749b1f685a5c1df0b3fd3631a14a24a8ef07b4a90aff3e426d0a11f359452f0b528dd1ba7325c4d6327c954216d318cf2a510ba18ff42c853c831bec3990b0b6e9043ecff8c842a96161fe730379e50aa51197fa8cc60978f94b0b146ff6988ea8c91c2cf714628c7952c647fbd5de51448a50953d99442cef09f939defb07fcc646d33d80dea569c2d093ed2e794cc84224b34a92e22aa50793ac261622aa32548591542ddea57d85192a451130942d157f9251253ca7d1f08ccccd642c8d4a8224d69f51bed091095191a4a90946e16ff039c2c42d2a52b4cde8f88d2764ee16d37fbde620a591a4b0b424fb12e21614df65526c42d4a92b4c24b0b69a5cf2990654b86f6e87f85785a94f29506e8fb8aa8c992a884a5c9972842da6dd1e52a3bc1edde37c2cff0c618cef3ba8d4a891124b90b6e82167931a6c972881471977bec2ccde2467977c2c42e46ff52a164261 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Impossible (0x401828002400000000000000000000, 0x10043138146014000000000000000000000) :=
  checkBlock 9 7 16 0x23682610f242d669105195e6108d539366d9c8b32169126e4a4ba041ee421de8112624dde3bda721245fe07990851c551a77becf70a39c87ba14794d88dc8c8aa4c25b438e9218da8dde1463cc8451c55a6ff0f99c81dd5e429447990869c8469bfc90a361848559bbcaf7bc2e621de9d1840c2d33dabc4d83b945de37a141253a214f246e7a09f2d51a2a13922a8c790a3289268590bfc428853c9024389d1e435a16422bc3bd15214a34105f35a3546fb07292661276721bca3c6c24d2d7795f0b10b49946ff24bde32890215ef192c842bfd0b2161467742906621f72509b2ca14f99087fc647bc2d150939e4a21453a5187b9641de597b944f942cc451851bfda64d9de0ef378f25142c85121124b9bc518d344abc59bbc46d21698ef272895192b11a8ec6d2142bfd021a73942cf90f7279f285046bfd2669a9c42ddeb348bd40ee4551aaf246ef7d890b4c8d0eefb82820546414c28ab4c9b0484f33d699de7b03c99cc28d7f89107bce52192984970d34b843acc3db4c9f1f061908918abfc3c92530a2a4892eef07aa048924a7ab4cdeaf85a5447caf3090220aaf20a8d7d9f210e232897ba149525c216424a8612250e4bc7e16112a31199c9329113943a0a4a919235461a687102a34150b1b2168e91b10e8d5191942d1d69bddfedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Impossible (0x401828002000000000000000000000, 0x10043138146014400000000000000000000) :=
  checkBlock 9 9 20 0x7fc7632232ff0af7bc2dea84a244d8772169b4a90b7a869a550a0d4854483ab75321ee217257a9e436b74278853c884b94f535a24a33107b7788c97499374426323edea0be4f3d9441ee4e475de2327769cfd129484ba54424ca10a7b4a9ea44bbc4492a0ca7b928339ec449ea5142a6c448897a865136953d449e16892784ac2d2ed33cc84415ee7d8418f47a83ddfef50f5829ee550ff7aa0a9b4182eb4cb34a93c973d88292a9b0973d8ba7985851c3410af7259373141404b7b94731215fe0794d9473177bd51a1273db4c46dfea30f64488ccc4279adfe834f842936ef17c1ea799087d93d064b9ec3a905214f53cc2c7a851bfd064b90a9f29859bdc2348591bfd4e1ec28cea11aa33dc85c84ca0909e646411560b0d07b2784f91b0d425462340f73d93e4f949050982b75327104fa15050979fa26324240ce553d92f054a834c8d24a24a70beb37a824f218bbed0913f0b04ae0b0952d1b2784fc650aff6ea047a8ef11af786a2e234fb08d358e2f7046994814186ea34e2a310e959c9091eaff42cfb07b77a164350b7da544ecff41a1642d66f707fa0c718c9dea32786b0ef4193e434246ef42c864f3da5405f41a361a84a8e4e91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Impossible (0x10001828006000000000000000000000, 0x10043538146000000000000000000000000) :=
  checkBlock 9 7 16 0x2c450c4bdcb13398d63fc4f9fe89bed4689089a8c43caea17290f58a14589461fea321eb17d821e735390ae589a447f87fc4df68b93245dea8a89128c12f297d87da5c9187bd5150ff7d8f74cb766a71125379fe87825cee7913e52a1c9122a10b35286ff48ac5ea1f66f1137dbfc898529bc9f909257ba140753794a6b9687a9c612976e825c9937cbc4c84cc3df64ba27211ee3c82273513397c94826f27d0a1331550a399126f27d0ea1092c8d2e0f210b3335cbc89378be0def587a45cb0b085cb5ea43dca0a1ac4a37abfce507f98d4643a7df62440b13bbde6a7325d3203cb94d7130f26353a341ea7952a460e529a1ca526616375fe091214739a94b337ba6c8a877859150f21627792c2cf73788abfc5092221d2e7fa2b0b84897123928ea529e459bdc494f224a7b48ac5321214b839a1d424c922215630b051a465b0d43c1630b48e8651c55f6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Impossible (0x10001828002400000000000000000000, 0x10043538146004000000000000000000000) :=
  checkBlock 8 10 16 0x105057bbe2a82872a0a61265364d0a7488f2395332d24a1332377c742473d7d88126a54c4c43e664ccc50110aef8e8f714f133ec34c7b2d47457a35ca8904498e6a24d3644cff6989342e0a1a67ba142150f1577829cf72249e6f06f44c2c8708ec4d0ed32341e49987a6dcaa104b512d3998770496026f97a0b2d236167f8b3049accd651aa48d8b848a4c908f2d30409226b69937330f2ff5390f20b0b08928cd6a911740a35f6f504ca267245d1a0de89061244892a87757cbd171172bd123bc855221c244de45c6f90a24a169811313415ca8d02255e6b89aa5f60878fa448ea8dfe10a10a5494cde4992e123354052535cbc4889743cb5051121532513372a4a8597a3f21858081215331d54c041a6a726e770524a112af34cde24423a85184eea934d33130a926e4a137254c8499dc89a24de113137fc2deedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Impossible (0x10001828002000000000000000000000, 0x10043538146004400000000000000000000) :=
  checkBlock 9 8 17 0x10b7da2e2169b9288924d32495138e84dc3c6f1368113243d3643da71d428fb0912054e49c4c43e26f7101829ee89c2c08187a9d0b89b4c42dee1ee578793e9b368449b444d12992149b46b9424d021a69944824e17098289e9126324b0b13292b4c1ff1d2795e9b7b8ff11f44ce23dc0aa7340927098584fa0485a02898f742e4a876994c518369cc1ce12d34ca247f88ebfdee9b3a8829cc0ff51c75328907fbdd329b4688d1fe9b0449bc819086f3fdef0b0475fef74cc9e4fb4d0add23a1230f45cfb3587fbed4610f499acce495a6204914680ee659793f0b22e4052512244cb48d09332c861610b217d9ac2f88f97c359bc4f2a91f33812e812448937cbc7769808937cbe6a6d57842c7caf90c4c494ca428d34c8937f844d1a4fcfcff7da8c2844da6455057a6e1a1372f85c94da226931064063a8591f89a6426d024c91342d23253290b050c766685a266f3fc1066240922082772b8ff49a650af76eaa429e1a13e4d10f4899c869e40e2938792d7f95e43d171c48ba1ea92141c5ff157d81e61e8553a35eab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Impossible (0x80001828002000000000000000000000, 0x10053538146000000000000000000000000) :=
  checkBlock 9 9 17 0x9554a648990b52889946a98dc040a19ace51b0521691a0b0908942cea051a26922f29d1a10e51a355a28c20c8a6b0ef0b54c5469913528b1046a55624ea9c568771cd2a9904c9ce1e699ee1a34c538699852a50a02a58290b0853188ca45262271969a9421502069925131952aa428c476164d9ce570902560b4b8fa16216a12a4e64d90609584c2c7115ad308dc04d285a3aa937854c35090e64a61b0b34c2a6031b04292b515486991d54d0603133ba6406f52cad26a76ebdc4b51b4c8509634328d5a4742167328ceb093ec438d34a87da1d223ed46b123423b1b918952b5a60d71b42df6a58a81ee432321625b0b91bed0986bbc4550a18c4890b0b3bd4a5684652290974dd0ba950854492a25f0f48ab5a61215496211ab10de235baa98d9ac3c843b763743052a34b196a2a1070fa1a4c0b141cb4528892955282c6d153586749a8e2e08d08d4aab40e25f879298aac6867312290a0a484950ea46ca5520a94e90c6b58a0c46458c84162838cc541533b2965a8ac5c4282354a449bb3554858c54a5a7c6cd6a37d8b111912b33a6c428f2195228d52a4d4ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Impossible (0x1828002000000000000000000000, 0x100d3538146000000000000000000000000) :=
  checkBlock 9 9 15 0x12f3d9ccb30399a6ad989251a67b12215a6192ace5e0ee9557c340ee9511b91a64fb8688d8264de61599f70d1220ef23928b384c555aef03bbed1a3790e0854891a6302f8de9156850e1efb4a52a733d82bdf68d2449510a15efb469224accc4692a938a81526f8ea4d0d10f3990ead1d477a4e9503cc652d9292784a7566f5010a6393a2a55091c9c8d418811c5469d4f850a0c133354e9c4389428d5782bcee9929c1baaf3b90f53a2ed326c0dd4098d0b8b94e4ca845381dd328bcbc509330f3193610f08537acca19795f4185a944648d031a17233684298d0b235baa14f94a09585c8cdd10b3ba945286e9cd1a41a855efb72829a4c69827ce2837db74a720202fc9d025514ed387acc0f2d326e1e6e81e4de43e2f0b80869c3cfb10f698c66f01be76d387a9d02a507da16734a893bed1a0a74a93b2721e43d2a4253b0b59ac5ea43c92b4c464e229dea11a7321ed34aac42652640a0251853c64264f6d38f84ca8d5e0e24ae3e46a373501bd272b39c2c20d5e9b50b7421f0b0da4ae4a86b4d2a0997291b6ecd424dca3961f0b5083753253cac4287997c6443d3284c2c97827a64f63bb4d3ab308fa9d1a374a142d3211aa726418c859e65e429bc30a0250c3d260af8c9f6775181de4b0b050a14938ca9d6604ad04c3251360f26f4aa64126dd484c212a6f1ac4a99d02a769a95ef05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Impossible (0x8005820022000000000000000000000, 0x1004312814e000000000000000000000000) :=
  checkBlock 8 8 14 0x914b8eeed21c43849a760a13242d5a29d2a972459229c09972c2d5a9701ce16654baa5f221c06953a154a4bc14216912a4999a826616852a54af910e5389923285a147721d2e1013ba6552c927cbc8c88ca9d3a2652e09740a9c2052f2f6988ca144baa42650b0564829cc6911321029789a02a97c853a4482a26710915390e4752f1912209e6b538812452e3db4ddb1f039a648cbb53a04c9cc651c6669d41885a0440a4ca11258582964a325f30b4884a9cd5261192192f94892649c24e57054ec249a81ed2238c653a42bb440885a1a814a94ab53384754a7c984072a950a368e64f8582026b8e9f28524d529907b89a1a16283206321cc850b139a06161632554a74eecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Impossible (0x8005820003000000000000000000000, 0x1004312814e020000000000000000000000) :=
  checkBlock 9 8 16 0x308495f64ccd5ea869cc318ee21ab54c83b9b526408654889abd52a6f16a928991f64ca548d7a848a55252d61a8f13521628e36f54c81de3b1314a14669a2503352c48e92f9ac04f50206322063a589327751cac25e8f40823e264d8ee4f23aa34c851a3c8109b9da0d630d5abfc4c52a21a1c52647923350185230d9c8e2953791d08f89954308de9112f4986f06137c2d366d9284512503bce66b0d1a6ff8e8309bd2265037c351398a55320a58eccc20c91928399066f4ac3423c899a84c9bd2a4686f0c67752c4d5ef9086a54ee1bc395328d8e846c341326f4a92246c4df20553b84349e6f4d94648a044ca342266728cca8f08f9d87f9dc8f4c8399bc21a6198a65f2955881254bc648f8581952e8125432a3e1b330409dd324a8ce232b110aa54783ba048f1030b4752f130156328f38899428465628f25d02a35ab3c23d4a049428852454b192160ef39294958ee4867a8589be4296324a8388a111e6590c052b0cb0d8e82951e4921409594996770d049a5ceef58584799413e3a85294216564a94b0b0479c4ca19f2b4ac3410acf958ee4dd27137ccccde2749508f948194e3352561a90c2df62526514a27a651353ba94858ec044063a06348a3d2f25f2b85bd532c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Impossible (0x8045820002000000000000000000000, 0x1004312814e021000000000000000000000) :=
  checkBlock 7 8 13 0x41a9486a6420e4efb23a0731d48d31cd6260754ccd54a12204a9a4a190a141b64a9137c2d5af92d40dea599a4a4e850a1a8d4c82651b29095a14de122509be4a122f94cc2d5a1021961a8ec9c08f40ca62680c6430a4226490a249720d4a0834e932471259493261031a3c9533c9c9740c2d6acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Impossible (0x18005820002000000000000000000000, 0x1004316814e021000000000000000000000) :=
  checkBlock 8 8 17 0x113018fa3a04c98cda7b23c8d22627352564141ce66419bced36a6c132779c8ed46a940854981266d67a149199c2536468950cf4ba64a30954bbb44b87776a36262547694212a3b9be42142cf92a144984a9c4de4891a2641c4a6399bd9e9785ab40cf329cd364795a14e1bda68591b2b04c9d465254c29b86846ab48f898569c418cca569cc2570d44dda4ca34132777fb4d46135929d4990ed9aa349513305036a64910733ba548d9ac4d5eb10e2266832255e2b4954b895a549107338c4dda5383b467a866206f67a8414252a5f55254ed414de2559f2b0a537933679db1390a1419f2b9084255acf23e262132b97a5e16c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Impossible (0x8005820002000000000000000000000, 0x1005316814e021000000000000000000000) :=
  checkBlock 9 8 15 0x202fb4944191acf3b41ccaf38a1621649a5c414e2af3a815d327515485c85014eb241366992b51a14ea10b8993d321d4578419be16996788726c0830b2631d3a8834e9c442d0a28ca29976ad43fcea324cf25a990e649c7376a0a8d578831fe8f28ccf12d30946995a88d0ce2bd1aed24c0d2653891a9903b49e7141ad424e5e3b53669c941927fa0cd3279d53ab1047c9e16465da0c3253ec34cc21c51aed5186781272f3b9370b9294c1fe7726c8aed4e88f21642e261dc8ea3da65185191e53c750aff2421ee1205547c9c93a6408f3a94f518ea14a211f0b04f4ec9c38a5c4790e69a14ceed0349c527279274c90a51849d624b4789d0d27123ca34bb3d6a1cc1d4e29706132ac4464ca3aa44132773a88c8d4aa9d64a0446833d3a5a92f3534e268f846a8c5a89794c2dea16a1272f3fd930b11fa99feed84842546698ec9382823c92215430b0810afa99cc9712da9c6e6a50437ac5a61a7330b569d4e1232489ad49705ac2626102b52c4ee8f29616ed0ee15f271c54669893a16c933885b25270590885a0438a641c4368e2675a90b3fd22b124c94939338b14981db394895eb109951922c9069949dab5b0842a4c24d92a7069a4562ed0a334cceb5958379fe6795e8307f99d62d324d373b0fb488949c41c4cf270770734b9be664c5da4cc2d92579d61a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Impossible (0x2000582000a000000000000000000000, 0x1004b12814e000000000000000000000000) :=
  checkBlock 8 7 14 0x12aa5224d721112a111eb108b9dd62244894fbb4224a12453ec901469d35c9d3e0778d95c6b2252a20c435322860a58a543d845d3ab1415069f6788f099c9e5e419629f649130b182877226266d07758a54977c9c486889a95ca4f9151138ba5450a7dda0732c4772966713435177c898ac482a7cf9030a0c3ba2e73589429567a34918588714a91a77868771cc4952f9f8953780c35f349dc6f52cce261173ba3c13f239982033f919f33d3588bc540a72332a448f27562836485d089be65e8b9cc8a839a2e919f2b14049d3ba3491077528254df137ca259ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Impossible (0x20005820002000000000000000000000, 0x1004b12814e008000000000000000000000) :=
  checkBlock 9 8 15 0x27467ad4d28108f3fccf0cf40ad4c61928f091649fe679a4e295234e508f20c95484898f54a9a592a901353ba761a1de0ab10a989854840aa53b0b3b80892f9034585c4e2ec99780c927a760b2f03d65281a185890c6b1921aca1c5c7758bd5015494eff04ec84b1a188d86858902b5121415298b867163179a9c48d4a88bb2464c050d044dfe772462ab154b3e36730399c5da3b53e7281da09397cce6b3f424e31306f0e27797837a559e4fc2df21ea710739a83bc361613586ccd52cf5aa5c2a84556215b154fa37352028688d03897c7732c3423c833288f46c5562a97f823c8d93a77235630d0e212138ab62a86a7dda2466b097468e32f3fc1fe9522c242466a4fc26aa99fa5f332a813248aa65a652361a82ac5f22548aa7cb111e0eeb18684a90a774f9f263076ab62a12b394549f0912565e5893f278684fe47094d50d7c9c43282561b2f3b8ce27a122b18aa1b3f7f93e0499de7e4799449840cbc204ce3ba3e67137caa592a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Impossible (0x80005820002000000000000000000000, 0x1006b12814e000000000000000000000000) :=
  checkBlock 8 7 15 0x31adc4a66a16b29a19cc136b529ce613b352362e9506748cd62344a9bd6212a0d6831dd625bca53212a106958b91eb15aaa42d6520ce9b226b123411b3158c5d2aed2360ca1de36995493e1d42555b097c90911a95012aad84d0ce246be40ad9aa1ce231815b3543a1a7118c84a5a6b9182198e569f76a8c09d2465ab121211f5ac251522ab12352a2449d4fc5c0953dc256a4ec35da54823d32126990ef0b07b48c5d0d58cb5f2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Impossible (0x2000005820002000000000000000000000, 0x100eb12814e000000000000000000000000) :=
  checkBlock 9 9 20 0x33c2d59e026a053a5a91a772856f2f012d3bac4b79aaa4e50995b81625340a741525358a44beb39784ec152f09d94a54204b797b9409d94a64919784ca7562264b54aacd9ef5089a563eed2422648bc856e22ea50814ca760a2cc952a4054ac5066f152b58ba3ce50b35892a549ca045ceea958ccce500be9d4090a48a65092d6920c94897e2e72ace5e737a8429218ba0418e3e8b83d562910612aad51e9512a242a12550a02964b4190a163eb3090a85664a89ac344166a15aa127642b38f9cddb1b0c99a85ab3d2a15b29040994a55490a56c8419ead84c4c1843099cde226c984a55f210a44902649bc8f2940f92ccc26f9bc4c9f05298486898a5479664fa55da2cc13b3397a0a04fa053b05254a959bd444d1e11f131cd2a2553eed93a5c1525aa3d6e23c9282056a54a3dca9581ca6b42a648759cbc09f4ca7567057a8529844bd4a10e9f84a149704ba048597a420e26f4aaa423e1244d4a030a3e268688996cbc4bd12052d3c9e6147c8552b704fcb5660653ba4c9123422e4c9dcde9554ac5f224210a4b90d662b415b1399a14b58b848a544552ab512a255228aac421d6625d2aa5a79bc27642274a158895ad41d612ad1219d9bc29642974a856a5412a6f5aa04162611625f39a444151384a14399229759c7c5291310f0d5aa3c21d0a2153a4b84292e955680da389ec819390e9d58a7ddad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Impossible (0x5820002000000000000000000000, 0x120eb12814e000000000000000000000000) :=
  checkBlock 9 11 15 0x1122851a0615298cd34cabc3d840ad532468234ef170a325e5eb55288d82b3c1ed3233caf4e894c348b869c5cf6a0ad50228c1468f47c3babea691a2f2702255a5aa4721a0a2ed34a816e6767d0410b1756b4c97598d302bcef5193c3411b9a9c44ad4258c9d921630d57a540814e942cf8d92eb382bb40ee09546bb4cf334241db3542666c93882949506f32ace6667395523940979acfc1dc9556c85da0974aab6124c9c40c2b199a3424c813292a528048b24ce8f409948592932a95188f24435a6428532710e6112951ddda52891a651772a342648f5084c88098512775291ab708d23c893686f4a837a248f2354a23c1dc309bd12a526a9590837932950999bd12030cbe67390c2993ba95caa95784c88b9ed4aaf036a248f5790b0948425e4f47814d124782d9d52aaf2cd4a2dc10ab32265e6f23c0a5299bc714491a234953babd521226f132469dd6333099cbd661ec4bc9e4862e89578206672f0429bd324681c49f3347adc2de4a1dc894a86f52abd520eea312aaf0953795ea908babd2b21589ada6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Impossible (0x81182000a000000000000000000000, 0x1004312c14e000000000000000000000000) :=
  checkBlock 8 7 15 0x25c8f7dae4434ba1f6e5518a922a8d8f505f284c6185071585bb4fb58a342172128dca1c44b91b2c6466512386a320ca8ca26422468951942e57d9ea2c41e4e66528c093bee133d44a1ae506b8d87348e1e86a16f54c891c84919070d06539632890b128e1285a8449d1b86bd5da9d0977d82464a4cc8e020ef2318c769f6833c8ed12387bd42365391845616ed41a26423b5153d4f951a9452876c250b264e6518a513a86c2420d6221ab97294afb0a57aa1286a6425e1a09739d048385890c2d2746df6edac848deb0f0735c8b17aa2a1631b2632103ba96829197250c55db0b0a1728a176c26863950d042ce65d86bec39a655295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Impossible (0x811820002000000000000000000000, 0x1004312c14e008000000000000000000000) :=
  checkBlock 9 10 18 0x47c2c23ae5428912555a28448ac42a4de9592c8c234f21097295a7a9f7439790d12f7d89584a25153b8e56788d05092aed649723d5524e9b4212e5508ed5cc5410e4aab6124bdf627ab70ad9092b0b3d4fb0ad4292d8591aff76a246483fd0ac9769ca0beed0869c6127fadd3a1225d1da86a555acf0ed4a884a1c955682830b37a55521025f0e58cadc4abb53ab38d8f90b9729ea56c84449f208949cacde951ca568f539515137729ea6f4ac2e1e73095076c84b21c52a7b22411acf86a1e8594e461dc43df60ba9ac250ba1a54873982661e3799e7706d91a1d2639456848e430b72c3c234ad2561aed2320e649ab61a87886a1723143879cc9372bed7210f568f5859cc56a1e4a91f49d0f4c893c35db2313a5295a9364864ab50d3b41ea993c89d80864cbe132700d2794ea64ad23aed8689d80c8d0b59a5c264ed7a9420792fbb51a14224f237a97ccf4e84b63686b9486a2a1154492aff52bb572123230244be7191bb446c9f2c642ff3e451c938c81268543c8c24e469786bec7d846ddb414b5120e6fb4b81cc8544cac9749d261cc8567c255aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Impossible (0x2001182000a000000000000000000000, 0x1004392c14e000000000000000000000000) :=
  checkBlock 9 7 17 0x2a5eaf91720399964e770e6a958c3413d060cf39a048328c19e8325ccb09028c8393c8e5ab13b871242ed0813884ba4f3544c143b61a102832648905f299c66af54f84199411b234190244bd5529d0838781e5ea509132d8290b54a948d8772240eea5a49b419e469d90885c25f20a598a4a0831de9e44d260a8dc85da13b0f1354e813e839ba46cf82c845361687be5ea0f240a74a908391839aa52e0ce732a59e6506799c234ba4caa4e648d06519dc2053a23552f586a542470d4653a528265ea84a1a9d2948787726a9d8ca128923c44ae444844ccd4a3992312384a1e24f331ce32894e9ae5e27c4fa248f1320f72744a94132653b8730bb1942c0ba519ec25129d9089748c8304bc6527a1a028908f3087744a9413e4642e4ea12e60a052cccde13f919ad124790c24e89279093b9cc5c9424787ac95f249c5d4487752a0d2a1064141765f1944a742e64207791a74a58cce43b9cd46e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Impossible (0x20011820002000000000000000000000, 0x1004392c14e008000000000000000000000) :=
  checkBlock 9 9 17 0x6b052a0cd68f035a1e7f230a935bfc24aed42846ab61a48d52cf10605698d0a4349808d7ca149156c343d83da4424c639da155ae58981530d7ab24126774e86793c4898c931a4c942ab52b0f0c94e864a254e1ca5f3182761a72c4c3955a893b856b950d04cd1327ab5ca54a240a944a5642ff04e8ff76a4a959092f0569de8e97a140ee959aaa61acf8d82a424ccf9a90a772553a18c31a1433e6e3e4cf4ccce49a542159e7f9f27756c341530d4a92f09390be44e87b33e1a7ca555a13acf28609da1c859e952a4498a996be562f5085a14c63b8934e8895cb961e730f534885c8526898cf43ce603db3e26998e66b2243989fb3cd643a4c224468ca99359ddf207b86cfc37867032c949e6f42ccc1ec6b9f93a76c4c43c43d3acf3b9cd2a0f5449ac3b4e234a1d0d4f827a413d9132344c10d9fc8c8639cbc6f0127433bc2d2f9092a4be270f27dca10a0d23d99c8d56c344955a9f2a44fd2f91835cfe263992644c7324e1e4fb95729707fbd53a20d3e5484cdea8d7c90504fbb5129543420497a5c8572952a55c8ed04860a894fa74274214eeed90a5454a959206935a5c3b8f943876a248535c8c214d61cd0e0e5a0ccc25e1a729f24f3bcbc1cd2a3bbfc2161a11a6b4b8f51921ddda3b5ca7fc650944a7d5aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Impossible (0x80011820002000000000000000000000, 0x1006392c14e000000000000000000000000) :=
  checkBlock 8 7 16 0x8995bb4f541425709829ea10b2b0f542c8c4ec15da671eaa927c07b42c8d3a1272b4c80e6a72656e9d235020424da29d3b492e6570512b5686d4c88ac8c7353bd42c45699c93918429ec0b195a14cecf539330d4a8848a7569330d056a554e23532f521a2c5ea14f132c4950b133bd55a917c81b496be49d7aa65530f04ac8ccf4e891be4cf5681267786a748d07aa1b2f3b890a253ec94c842c8d15050c6c44889569eb21a0a548108ca267e0f54e95a5f06ba590a4850648532898da7ddaa30952b53e549f20855889f077429232356c35058492111b548ad909217cbd53228c133313c946c91133bac43d895162774e84aa755a0773dc8e1210ab18ac342850a10b314552a04e9464f90a5485648b107b38a74a356a7ddad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Impossible (0x2000011820002000000000000000000000, 0x100e392c14e000000000000000000000000) :=
  checkBlock 9 8 17 0x7912f84a74a50a599a4614a91a660aaf1665292d03ca84da52cccde09787a5b2f4364ab904c9dc4ab3c919270d568a112142b95158784941be664fc348d58a5448a94e56982126d50b941cd4254a2a2651a1bc97ccc9986a5425e770774ca265a46a955ef90f958869acd4a72834825e46e548cbc39ac55a2a427e1ab13e41a6c936a1a3250d67a540892eabd2a152d3598489124aabdf2a512a19ef91dc4ab4d1b428699dd2ead12a1153cb4c4ce5eaf5281a66b42869a44894bcbc34a555ae537896c9d0f15ac903e4e5359dc9f568204f29d2b566972564940ba9796ab48f225ca7cb4c4ce1a0daa57c8731bc52a3c8972abc4682a5921e64a6d234ad69a1a4281e64a6d2350d57a5424f2f27d3a04aa15a72b4359224e39cac26be55f050599747cc3cbe3799e11a7727cf919e9557ac532f50ad4a88fa748fc3456b9427642738d83b8951de1a0eead2e5666f087255663ca1a9f0a54a88f27e1a23c9f72c9d2e089998b18a9bc8aa3ca50774b86714a978f91f210894548ac15920da852456203bc95929512ead90a7c09f98c9d150ee974a88507b8f93e951dd620978f93e951dd5b0d06b4b84bc952143425e4a9f4aa26e510d8f83da553e2241cd123bab52e121294bf1f0f64ba7d3ab369814b230ee9998a0a454a0a0a3ba964a950454f25d26562162654e87ac9c9bc55230794ea5d2b0d10d4e84bae45cc352a13744c6495284b982b955eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Impossible (0x8000011820002000000000000000000000, 0x120e392c14e000000000000000000000000) :=
  checkBlock 9 8 16 0x7744ccd230449ad33050479332d5294214b194e853a949d2660ab701ad2e47cbe4a528a125c12e479125da6a1a8529425e97299a6499dcdeb9035a465e4855212ead07733c929b656126c9868b124619d0a699234107733d0ac956a5409ab12891208935cbd4a1266d4aaa44a84be66af5281ad0a4a9a41ad3348e5e9156b94de15e9d067cb4e64cd2e77034cdac94350a243271cd5e9514a0a5578654b9dc12e774e92d52c84d6069cbd92469b52a246af58aa433cca0eea5052ccd23979ac54a555e0cf39a4439a469709193c6d4bc849556b953219e9d091b3d5a122c90c67b07964a5c0c667918e649b3e1a07133c343392638ab44494a67a44790f667a748692756a5e46b4e569510a34d3a22410ad327cbc2351248a555ae553bd44151a13246cac434de3d50d4caa52a132f51224487ac8c894ca672d2354a34c093829b542e510550882ce42848957a665aa55b89321a9929c2bd3229dea8d0af4c84cbd51a1362a285329bc0ca8595c2454a644141c66a6507133bd50aa786a55621ea9524c4a9542840e30d588d2959999c256a124e261129544ca198a42e50b1077388ca9526e1a2540412ba866b1372c24194e23483899dea0a27372a9c0df2f35853a356219d2a282952c419d2a91a5aa7265ea4b41ce5e1ce53130ca9572a4491821333979dc91b94d614e670999a9261326b3bc344891225e6b4c9260d63dcfd4ee589867033c359ea742448d1337a12e54aa5d5af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Impossible (0x11820002000000000000000000000, 0x1a0e392c14e000000000000000000000000) :=
  checkBlock 8 8 15 0x91132538f60a78c9ce5e9d2a4a512f37ae407b2c6473f3b83dcfc64a5c588f6a14a87b236cf7282b59e23e734e9a71b043ab68215a4ad063e975991b084a552e8dacc2952a4ba1a8f1ca4340e31939a76363952e08993a5546cf82bb443453837cde66670a78f823f3f919949fa9ccf24e1b0913212335c249349435a9e7ee556824467a167e25f3324c285cacf84ab54602a4deb186a5437b94112a91b67a46a95a6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Impossible (0x80418a0002000000000000000000000, 0x1004313c14e000000000000000000000000) :=
  checkBlock 8 8 16 0x254ee46aa4142838e84aaa5f240c94a511d3a8f942c85a3b2536820e671904ce72a18c84898deb0b5290d0e6892447ca55526f08d07ca44c646a84a589a1aed095218a93b84e92b2939946040aa61a6540454a54234f6a189a642850a0f9499d4499dd520a142a74910184ca932863a284957caa64a2141ed23193bdda10b90a74174a5859dd32b311910a6f5284850b0b7c80e691214df0b9290f1f285a443b88d89926974c81ed23190778ca352505742897469318cc34f976ab420283468633bc224838ca169d0af85a542cdde99278ed24a2948931a3c0ad4cc84953790d4094b0b09941966ef098a25012493256a34c20814a9124c954af0ed2c87aa4a814d61682a028308d42e2620c42cc26333a3e4e12185c941026946a8cef4b8811318ea249511d989030d40552b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Impossible (0x418a0002000000000000000000000, 0x1004b13c14e000000000000000000000000) :=
  checkBlock 9 10 17 0x24f1b08ba26329395c7b0950959ea32b529502046cb52724abd430504ca848d5784267a810a32be2e8d5a82a49eb511a1333d57c5d4a0a146c5c4790228d120ba592251ab582c045781da9756cdd1a11a4aabd52f90895aa8213213ab35b96a40cbdea82846ad4b30b54ca0a738d84ca240eb2397bd52e0969bd2a8288d89a84484102b539cbcee113134845ac164f010b54091a4e8734480e7295a8de814abd55f0b03693d0a5789910b4ca2f2f44d52082934df41166a70ee2867a4686b57c5d4a294295529705b9533532a6429cba4ca356a21445d0b012341be62951094284a9bd52858a906323ab326c9e204f2855b84cc4c8357a842dcd2234932882cd6e4d93c7950829e2a79045ce631966b73c92b3104bd4e639ac4d221cc4cc4c934bab5f24d44ca349b0409351d2eadc29cc60de8529c992456e4b8912249516e9957a9414e89264a2053a3499a09f2513c92a0b728849c5d4a8525e4248cf914e2dc8d3992f2f0e642d4a9548ab406b4b8e72f2551a1022832f859cc972028d027d0ce6b74c890a74af26435a5c8952ad5eb0f0ed4741e5662256a4a48bbb55b09086a6566244814a82dd32b5276430b16a2d533018d82d4993b45ac9e470d4250b4b88dc2440854a3e360814bcae120f546d2c2251b2380ad546ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Impossible (0x8441820002000000000000000000000, 0x1004313c1ce000000000000000000000000) :=
  checkBlock 8 9 14 0x54c4ee6b13042cccce44d2f1904892f531ee320f3210978ca9495be61609539a5c892957209589cc47b06344a94975a9bc42d224b88dc9c8988ca94ce6314a8d28c970c68992e51d1c10727a6830ae54a4bc2d6a8f0738d841ad4235f6971ecb386856c85190933090aa51ec466564651d5c88cab526970a542846c9a913996a1726124a914bace16ef02948999bee32046cccdb3125e1a25c8d0b98c85091319b092792cc446be626242485de89a3289089d4cef399325aa5c26e4af904e5124f184978ca9616af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Impossible (0xc41820002000000000000000000000, 0x1004b13c1ce000000000000000000000000) :=
  checkBlock 8 7 13 0x699ed5e24d2f3b2628ac5c1455a5aa62252815c8a8ab64b232764ec4893a1726b51c8ca224669cc62f1b2964dc1326b45696d38b845e4e732620ae79569424ab4ca0a3a8b81dd5b1934d26a395859adc2156644b4c4fa8c9b815d12b569c5e3709050ace6e28443a452a2334f90889232b5294a11159292d90a469557c2c4a84aa43438b82e6628aa43178d811ab535c8c1726b24e472742d2e0b9a088d8aa1b2322a4289f8bc6d46112b508cad4ca46485ad4990aaa54486d1cd4321044c2d27398431130b41a5413e6b91a8d5efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Impossible (0x441820002000000000000000000000, 0x1004b93c1ce000000000000000000000000) :=
  checkBlock 9 8 16 0x972be7e6b11e1a68f2255e570e64b850c5da67b05ca95025082b8d7234555f0515e0994aabd1a1174488f07b2362e5750abda6f9005bace8291a141426782c64df4f8d88f4b93e12a132954356a1327911944828964f2971225292f1304cc8509294c212f2548a555a6f042a1d42224a55aa3c10e85509121324b9132156a7da6274426464554b19091c9d6b0d1f21431548c6d328b93b9361a69748e1a95090a95174484ba057212e95232b9869430524e4862a4b82052e8aae492a85178c82e93255284d34484e94b210d38ba4693a04ef1357c2c05aa3cc64fc47a944867f238c84aa3d1a678d8569733f0be47c2c23d6a8d4b85aa3cf9048a25729f046cc7415c8ad224912149d4f96b190815aa3546242890a54c512245727b2549f0a540922245720b51ed1e890f6a527c912ac641030d5a94a508a52468a994379dc894a8939cc4f8a7c8e4e83828929dd1789c2c2253a22a52c2e0a0e681518894aa355efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Impossible (0x10041820002000000000000000000000, 0x1004353c1ce000000000000000000000000) :=
  checkBlock 9 8 16 0x9b2de7a4d10a8d10b34d0a4881be273d2028d42d5e891222440de899e93236b4c40a355e9514608548b4c1232d2365eaf85891026ade7a8e91a3ca14970924cabe1ef516e3ec8509187bd4f70279bcfb89a254a030ce55ea54a8f71ee8928c7d932a519429487cc4c22952295968f744c40bd63a1ee4d2249546aa412a6f54a1253a164c84750b352a5ee04c9cc7b9ec4c9f1093389953c3da611a871e40e62194f4336814eb32084c9ccda46cae0a04c4826f599361cd02850918a9b4f30f5b94628cf71ef250f734ca9959124dc7406f266567596a5423a8111369a267212a8e984811bd32a5029a65ee878730998292a23c952665b2b24640a26161321125742e264f11e956981ce570b5b843e0b0b0399066f2066647532f74d9b44483690f44ce735254b74ca355ea112a079989a53616e8d24ca205b9ec6f26e424f09b3396e7950842cbe7b04ac2cb799a266f0f226c8d2de2a1bd0aa70f21bc46a165b9e62a11b132550a67042e5e633784d04d28a9d6e469267348848837926914dc3c2844b64a91379330b7b8b308486f4a9ef2b8788e9148444d4e43d321133ca9d228d0539cd23879ee9b4b8930851de7efb099c4d157da3546ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Impossible (0x41820002000000000000000000000, 0x1005353c1ce000000000000000000000000) :=
  checkBlock 9 8 18 0x2853a46c3c3bb4c21c4d4e8b54684eb4d33232cc232a92144e96b212ce1e1324e9ad5ea510a398599ce022750226439acc132732f8dead4889909959a74af0f652967010af91827b4d4a81358599cc23d6a4893ad343bd4978979d4509ea56a6566099509cc132b339a74ad294b587891a0499142a557bbc2152e2548cae54a09b4a8b350a1b2b4c8528a550cbd4e4650d2cc08c9765f0b59a5c224c6610953d91242c4ac350623546815a840818e7a814851248486a052b2f04494a637b8815192e8f097d244bcb442c36421070d40ae4a110d90902509ee12eb9294a1276321131903990644c8692950224bb214a84bc3502b9089464da2053aa1858890e6519eea14349546abdf60a7879ec2dd0206991b4d12204897d8d31451a5a6894cabc9190f5393eb322e2be46598892ce8aa111e1433d0284de4d9eade1e29dee46814e5987add3a4b94611e4493a46c5c49e160daa12251afb1129957a94484f210d409652e2656613a8113a36a648d4488d0351765a2053a592643dd3646a254ab525a21459adc42b4e1e7b88d820e7ab787a1a69a14a32be2e42c13eaf85cb50d7d84792e52974216a52ecb50d5aae60305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Impossible (0xc01a20002000000000000000000000, 0x1004317c14e000000000000000000000000) :=
  checkBlock 9 8 16 0x24d2a28c42c7457a95427a810eb352a2414b2112258c949ca4a8ac8cd610ac949a5449843ac4af8aa42a18bbe412aaf4e9620a2777b89149e3e25408d3bd156256c562e26c4e92a7b12a242ad2452ef72322bc8f15cf73d86495a4a9ed2f2745e76126c90aeb52b425662b10b32e8e212e935696210eb15a92b2149412627d464a9c479568ad10e852356315918c92c49dacd314540429dd63353684dc7e760de3b90e90d6c2d51a439226b919441e53a4a91a095988d43aa14715a93d0b39ed2d3758c5e370d0954492e568255926f4f962256868e825682909633105692a9f64a5d1d23af99580f2895a87aa64957bd2c5692a535122b52e2cc2449764a5459ab6520b544abe871f0a12541ef273b89947a26624c52e7ccac358518f2ad1320c6a323c95a0ad51221442a7c7359c6ea60f9649ad1f1624c8325f33d4a8855087909f3cc7d5b4d1154f9f32b0f22bcf64f856ca4792c527430b15693150826512b5254b135c6e2f0908d052cf512469ecf2455461e442682953783da748d2149528c0618ec8d46933b89d042a26128d84aca62a919e448cc6a34f88abd49528614b8d85f8f90a56c251920a248d8712050e47d471d0953b89543a3e8d5a844c5c7a848c3612790854889b5a8d64ea1c7a9f2868429ec35be51b84a5422f234e89d13a734a88ca2456c756b2164815b231ee729d1e49510d4392ab5117a1a3f0910e10aa1212959882850b1d1ad1991c6c28d1a4a84391a6d5a89512af9284434ca5092a8742c5562ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Impossible (0xc0182000a000000000000000000000, 0x1004317c34e000000000000000000000000) :=
  checkBlock 9 8 17 0x3dc9e1a19249e127b9b6360c26d0c2a5236b10464c28f529f23dbde160b147ad41e4da951ec0f53aa3c774a81e4953bc546d1ed630ba198c081509321ed3a45d6b093e42256b3d3c84ca249703bc2cf29d28642044c6e32fb04ca24f95097226d1a26ca12253b0b7b816a469de62509b41d612455f68925cf90898d88aae4c2195422632d044cc686fb908974b5ef0b4a9cc3581452e6b26d1225c6b408295124dc8450ac4f60898ba94b1090a24b935bec1dd1a48c34a60b1508f54ac5427c99048cc4d71b93c34103214da370b31c8c12358c5c860755092a891942d5131b058c5646f907b3e67691c363e7d8256422c62b231177a92a102b544c2446cca7a91b04e93c58c569613a2eac49f8dc8e2f0d09d2c491294ca2944f94b2144844a74a52c52afb35844c6c52a44612842dd6a0e69d112957d94a2333148ca58dc841ea48d1e2a12a11a959ccc417ca14685093d2b158dac616064c6e32fb3e50913a495422728d9665a2329d11a1e53a4a96b31448f6495f252c2dee8300be8344c7d17039ad5128ac6e12869f2096bd62ea528446e4e2c62a7cc36460893b8e75b02562a452c49f9188924eb13e62e6b3ddf6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Impossible (0xc01820002200000000000000000000, 0x1004317c34e008000000000000000000000) :=
  checkBlock 9 8 16 0xf28da34848ea46e3289093c8ce249ce6931238aa129721c84893c251b1e6827b84267e933ddf224285032c864671049bfcf728a263a7723225cf24290908931a42790892f9dcc22328948cf925c8cc7c08d8dc350931b3ce29f0e21ea714e94210d3887fc755a770712853a27dfe0ba651c413d0e48ab48d8697e46494a11f68d0874f82fa1c2fa4ceead8a81e62e1c4f52841de7e4fcf2ad2362b237cac444891c540f3238aa36ff3dc17c8f3190309a091b11309434813de3a093c8d152fa44292ff8aa4e1231584a253e018493094492f41008249a0a261286a2a9f4a81c4b18a884c55267727c58a44950a0c24be0ea4ad04ee22b414fa2412709959f6975680f31591a36fb043a063615b498a856c563aff52ae445e124252e1023c82167b2123e838da2aff22a4b99e1d45111fa1a36632551224e3992e8933d0309a088d867c8612730f53583aa24e28f11b84895bfe8e21b1b3591b7b9dc21e1a49c91bfd174494a4352e818e87fa243ece671038cd512869ea8f12e950554494a3dd2e81468468ee5f02f9de460853b944234c65f38c3411a632fbd562b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Impossible (0xc01820002000000000000000000000, 0x1004317c34e008200000000000000000000) :=
  checkBlock 9 8 18 0x117a1c240f30d9e84a67a90d0e2efb33c1e53a275221e51a0b57a85a95d2b533fc5c9925a87790c2cda106ff0b94896a50a1c20d2250818ce2b536a562a0b27916a9526f170919e92a90bec10ac904ad0d0aad06f21d2ab5a084a90eb51ad1aff17206198ad4914a82b6867790c2d1210d46ad4910465314f48b53849fe40a1a790b54c91d4ec848b898c5c4553d98a42575048d7d85a9ddfe956789510acf12215d2a43c5c0ae99274d645d2a43c242545aa1eb30b59c6c3980b136946620754e9cd9e52d4e369f92623c7c89d6496a8319e930073a5d4e625136815a514e9ccb367c6c2c64e11b8c8ee510e69398953234274e71b678f6fb8680f6c9988c97c9cc24526cf8488914a8511942c6c4656a48a3c0ee852449512ab9988489425908537b24b944895b25f27302850a929b6627c84e87ace48f3ec7742cc59213727cb56a83022522631628f2950a08cb250a6f07cb24b937cace69314a07529c6d225a88dae4e6b385bdc12b538482b5f7370758c8b92b4950795692a6f95c2d1f7ba4e12193852c862afb079678d649d2128c350b9187912186c8c5cbec1ad9f2703bb3e562e5f615a3cb24b907756a9616f749823b3f86c8c5c88115a4d3985aae50f0b4256697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Impossible (0x401820022000000000000000000000, 0x1004397c14e000000000000000000000000) :=
  checkBlock 9 11 17 0x2141cd6f1f1bc429224dce6cf021543412c66a204505022ba1a7367c142a7098ca5cf910d378569428525c58c341424a99e8717045e1281084cf50ab14aa4a86c163ed3090a94875092a106955a82b52a2c53a0ad30c35233910590a1a244c60dea152a163e4dc92a332112ab502b50a4ed064a494b94660a16319868505193796e852746190c7ce64f84090e4a9724861221cb9389bc1726b4a90e9f4b80c2ad0c998ac49a898b1415134c889414ad528f50486733130a2413b90cc5127aa64186627a8243313d49b4f9da556a20439ab4994b9bc4a890985120aa952950a112b52444c50a48c25213d884ac4242ad37a642fa74848ad0ca5f58a4492830c252150891568815a898c94de953982053a7310989a452f1f01126131a5522568324de3da547c8a192a1a07729c5e36b10c94889158a0a634280dca67725d3a9f69c2c25e3210a971de1a0979a8fe260a139a543252a50a44b507348a9c0f953a244bab6a60914bb261a21a5099c97829c41cc204e642a74b52942161a910429cc9ea70ea97a9c64425422c5220a14293d4e3d8476666b204504ce910812448a734bb4e3e2269110aa1102b512b848b52761a4dc1dd0a48b26267102b4e713488890e2425064893c3a899a4489899cd3b1967a16f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Impossible (0x401820002080000000000000000000, 0x1004397c14e020000000000000000000000) :=
  checkBlock 9 9 16 0x21b054841023cae52a21ca73304da24814a962102869d41728996a56461428d142952c4c62247a891a057264822f27a6a2a7550c144088ba25155ca4250a54455f21dc9b368592553ab141abc7a9214485b4a8955083ca249913a22e8922a7b484f24ba555a2244b9153cab4a10894ec141326d2264e8a9174283d9e53a07acc4db27224f94892e95648408f9429c41ed0ea1020a14de438f61b418cf685454f91f2af3ba542553a1550aad58b4c28289569224ac8b832612ad7cc7c8f844ae65a22ab982cd4e22e4ad0c28a8714e8388eb1f5697c0409c6968a93cea4281dcc3434855a898c846ce31546812a7790a7403ac25431f46e2e2664279090a2f1b31a8c3b8f907b43a850a27427a7b50a0a854a885085509ec7717d5ab111f90a361c62a4841bc9e952655a0e2631dc23f1744ab54648882a250d0f6954e8509b4891eaf946d0ac969bfc308e24157206b4ea24710d6122630c6359c512950e21c52e4840c99aa1ce31512390c643b84c637152b864cd4d71744ab43fe3249c2acd51218d2a4b88ca247956ae438899a15f2b15183d912b90225466b8ba0a9d12ab1022546555c8b103599e4f4192ef524282a253b1924e07958bd4894e8379b4379dc58bd45ca252b0b0cf1429528d063ba355efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Impossible (0x8401820002004000000000000000000, 0x1004397c14e020080000000000000000000) :=
  checkBlock 9 8 18 0x46a8c7f82e4ce636794a112552e4a58f9630508db3c7b9a9a6282b92c64b13034eaf31a9c244b94a5c92607b7acc469a5ca5479ff0b126425a6579094b832410a6364cc66b133d59e5284bc24a5a0895c4c4d9268920aa505098c719a92782936cf2b820d6b053fcfb34c9687fcb5a67da4f133d8226d311369b24ee42537311f63ed059393649da67b58825e132b3ed2507907796abe4aa51324e5925096a57892a651b03693d6a6495e4b9de5a19250a144e69e8f0733b912af7dcc61721024ef585b24b5236623244dd6a64cc56244c09b90c149110258922d39dc7c4167695a26ff3d84ae3e7311aa307b8fa1646856c2c7b6491ed34b8810c92b8ea711722b4572267b64c9c5a9728d67823d9331065146c92e48d22b3d270d069cc6667f9338f8959cc26d22b10ad9cb2458992938682850a4bcdc21d2e15fa893758a4250cc50ac94941cd5e8d0ff42931038d86626f10a8f09ea147398bfd92d38987712256c950d4dc494ca1cd5a3bc4c32662122b192d3c4883bcac98c850aff061488c94292e8f13392a264babe16f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Impossible (0x80401820002004000000000000000000, 0x1004b97c14e020080000000000000000000) :=
  checkBlock 8 8 13 0xcf1135891a6d0b1234da52a0c58a169a829e872b42d128a99e19e8d8b9cc22482489422441cc7522ac9284ce479c5f208d9cd9e5299d1aa306f16b2d24d12528a50899cad446d6a24d2d44923899de161922656a3c93c733d81b662772461ec369de62b5588991dc19e7a3bab414aad3390e8d3248f8324d67798a7e0ef21424f60db318aac62e0f30b1156485ac85155891a6d27a1c53a2c56a0cf1f3990a2343bac62a7b86850c5445e5a912424c4e638a2a22a6b51a164883d62b2342b25f2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Impossible (0x20401820002004000000000000000000, 0x100cb97c14e020080000000000000000000) :=
  checkBlock 7 7 15 0x8b85aa3cda4694a1dd170ee10a8bcd55a711728d678409222634321a0b548687318b95ce22051acf39c6c3e5223982e4e6cf46824243a7cce169701d55a717c82e4a58a95c48be51e46a8c448c20ee6d5891320c971cc06d98913214566611586bd4899b825c8990cce4e4f03c96b3390a4610258cd64e77227178588f20c25c2e9cd0335106154ee0aa777cac51aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Impossible (0x401820002004000000000000000000, 0x100eb97c14e020080000000000000000000) :=
  checkBlock 9 8 17 0x7328c578855888f9cd123d98c45ce651847c9d2e71050e2e7b8f91e57845cf71f0eeaf58b4c8d884b4e2e051a84b18acad17478425a69388d52c5c974555e22f2d0a395c6c45e7a448b995c9d9f0501ce6aad388910978f9c4cf08f4282133542a2b4338b248d518a10b13ba34895788bccca722f25192929bc06b43ccd0a8aa3c1be2e448ee112a535abda6f924a0f59b9ce2e294b9030ab4c92e6567344d2e24b3309730c8408595ac5f252c5c276b53c8790eb0929448cc31556822eb5309631523648d6a64c844e592f9988456569098477122c91f246d0a8aac64a2732b1156496a77295eb4f69841482b12b4262b590c6c09d92d4ce69709390484a42ad3d890875958ca6d2b41ccea89294489215296a44984de4ac296421cc6f95ab52ed38f838831a4592509b4a514a5c85b1727789a5c2784b8f7274889910b1b1844864e7b0c3155a94ad34782265b1f0a19185aa247969cc42054a4d92e8ac94083528cb53a7879204994d913270d3918a502e9b5a6b54b662105589b437a964a7712226f3103aa453a09131a6d626736861204912e52f0d2421bd124ba2a48cee7a8d350846bd420e5a0c73946a6c235a67758be411a89988f98687acc4898da2a1253d54b1b121449f27324a113210ef254dc58bd636832121b562133214487cac5eb330999de63139688101bcc7258da95158283cbe46d0815aa245a94a294ca295126f048636b59881256b31449f2236b525af9455627769c5d5f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Impossible (0x10401820002000000000000000000000, 0x1004397c14e020084000000000000000000) :=
  checkBlock 8 8 14 0x63479fe6d8990e85113319120a344c4da642d360f731a651aaf03298d4286895c344c626a18588f0777f8651fef5435f67151837840a4c7b9ddff0d0817fa85a611ea32bc5192315047cad0a5783bc75a6f708ec54653893234c44e62f742a8442d15579fef546ac434c4251538a8cf731902089578e31321c8486511589cd4f731840c4d2569a8d421137bcc43fd4669bd5250ff7aac411384a3cc60c7134751f2630b7b88708ebdd153390eff1255190e8f69a850ac9053a862642c2151ea13690b089adc8d3ba240699ecc2631b53211ed342e4aa157a941264490b3f2362603ad0513350ea39a4c8d0911268d3899dfe03ca367e1e61642dee9704f3885104566a84c8d26717fa8ceead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Impossible (0x401820002000010000000000000000, 0x1005397c14e020084000000000000000000) :=
  checkBlock 9 9 17 0x91bd41730546bed0b08dad51204e9ee0b272368d679cc47ccf8482333f44bfe3a33c46d128f46962a31438c85cad6124680cb213dc9ccf19e8d7d811f0544caa8923249e261eb1b82a94b185abc4e60a849090b54492152c2c5a858a74a338912ff8c8a7052c855e58c2c47c9358bfd42d3069c8cf620c20d1acf25c9b2c825d330b127859094ba3a67a759215f270591c49e9d06f428425fe85389b444c4e922677b832a348569891a355e7b5884c947230b19c8af34c46b3d3a428469a6af1543dd1acf2151e11c8d4b964058bee7e8f28e7223c9733c18cd347ced0a0f66342c974c9947d823d0b1d7b8f7698f70be17d3a3991ad33d80ff9093d3a9390e42b4c3fe3a46a8e4611a5f146874b89712e7b9ec3d4e68d679c56a0ff5195f2333c338b116339578e6273054ba3424f173d99e073389ad1a4394611c7d9ee859c48d4bad5730d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Impossible (0x401820002000000000000000000000, 0x1005397c14e020084010000000000000000) :=
  checkBlock 9 9 16 0x45c9333d92592653a0b742c4c534ce42bdc1464dd34f210a414cbd56a15c7f8850e6f567a343dd2e518973cb240d68d5aa6411951a4c7bad4ea3c83ca6d0a61568145264bab419e7fab56a8d5ccc47b8934b90a24c4b946fb3de7e2e41f6f789842ca2469b47b699464bad51e20a2b52689a16d30b58e834e1646ad4c998821e26b53dbddfe046cfe371303d47599a5c24d3a4bbed5a64846a14975abdd9e7106d057c9485209e442a64829a6714e847834d1e51859c4165929d023cae712dca285030abcf628d2e6790b06332abc4ba8c761cc38a5ca328a656a126f707b9192e2fcfc69946ff0f74b8f74d96ecf56c8424da60e20ad439c4bea33dcd39f844dee51ad485478931931322a09d2fab5267ba8c8a82167ef74562685849c848545646d37f832a6442c7b41a748f07b1238599c792645c9b64e2e4e622e247177a964b98aa355eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Impossible (0x4001830006000000000000000000000, 0x1004357c14e000000000000000000000000) :=
  checkBlock 9 8 17 0x2cd122646f29d2a10b053c5e4ecf34ce642d172166f4490e955a84d5f6891176793e953e546059bdc4f92ad393c2d2e22469a5c851667c84c9cc4fa6c9710b59a1ad3979e47da1c3c93210f8599e9959bdca3310d328e46678934b893b3c0d387ad4a39190b4b853a5cb567c352a19ea325d3e04dad5a72310acf1260f70b8496a9777825e1a84c8df204bb3cdf0b07344947170d385a7c878f70cf85a5cd3848cf09585a5d6aef09711731a547987946f9a8851a1c971469300de774b9e61e3fd46f908bad61e33d4621b0f6992e0733d90e8bad426e169794834d12679141ce3612ba19ce1e0ef0f3fda6b50777fa8cc62470f455090775a8df0b0974d87b698992d6170d10f10f679cd6a51c5c25cdef93ca5412b0b69806b8dc5cf944bed469f989c40cef9879de33c3bd671b0632d82b98cd215c69117424c6711bce70f06f85bdd2a4f87fbe47da7d46b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Impossible (0x4001830042000000000000000000000, 0x1004357c14e004000000000000000000000) :=
  checkBlock 9 8 18 0x33d630548c21e7726ce2ff1439884ba72699ef3107b39ac65b0b0369dd2a1b50a0da8521612ef78ea3ce23fd0217d1558aa4063539cc47abd125180e25d39a648f28d9e33c879b4a301b666738791e4cd9f27073988929cd1b96c2d2a04191558c6cce8f0879c4da950b17da8d53171274b834e5e992549737840a559e34c18d3225e6d69a2429d023ca54970778583bc2d056992f2b10210b318f254a64449029539c5e1e1a70512f0b10b98cac2663a256778592f0f0839393120616cf7bacc41823c9ba69dcf21fed34e4a942d2a03dd664a95e4e4d9e53210b69a3c9b08328c9e3989b26a6411ecf25e623d81acf6d342cda950a34181b52a23a6d7b9473147aa4e2166a92dc3dce29720c3dcf64ba3c2cda695067a3c9538857c2ca94c9ac12e67a3ce203dc3e4e3d4aa9d02043cce549652a348f34d13647828d9e8f4088aa3d521eecf1ed2a7158c3403dd06a54790e6d0699b51e7910623cf29910b4787b9a49a1ee8742d6648d2e25cf767a543de3a4aa460958db4dfe25c87a567215532890a54387b9a64d10e9b2cd0a21410a571ae3ad31e51e2172d21f1d449466212a6d1eecf25c7f825c6d26a265a67a120af47bdc878ed4426c33cc6953992342d2e57841c2dee474256470d42412a438dbfda73138867a5447a5c1cd66578874a99e479ac25c8f8ea250243c26da60da6b8792f3d2372d01e4ba732bca59ec5c69bfd0b01672f39a16369391b7bc76020836795e8f25562ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Impossible (0x4001830002400000000000000000000, 0x1004357c14e044000000000000000000000) :=
  checkBlock 8 8 15 0x12787a163fc8bbe5461de892655e12b0b1ee0933c9ee772561e69bbd2e0fb7b9a424cda952641eeff3384a8fb7b95e4936a0d5243c3c90a214da9945c85842cba7bc3d0ab304d348da4c8479f66f265ee42aa4a33110f4da160cf0f3dd6626423cdaaf24685824cee79879ee97778672bc57a0c87a141dd2e57cbc12d77c7532f71fea354c04598319e52a53859b4d1207b87cd4853e42ccf987b4c2661e8bbbc7c88f428d2a9059a64a9254eb2d2681ee1f3d0d337837c2e2e09734e5a6f77a541ee1e85accba0bb173eca73bc87be42bdf65382a4d397a17314c8a74390b7b9341f2839c9941a685ccc860f931952677d8d353a54da91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Impossible (0x4001830002004000000000000000000, 0x1004357c14e044400000000000000000000) :=
  checkBlock 9 7 16 0xcf51c5c132d33c9530f04cc6e0a0a74ba6c6310ad387877a162e8108da14ce04299c86679ee637d839c9c87a6d250ced353a441bca7117489f24299e1e0853794f0f8dac44894607738a5c7c86338a461208f77a5ca9079998e6698ea912c425c4b999262a497699c4de10f38a5c3c92f27cf938a454e1e4a32a43a92553a440deb35494eb126cb487a0a7f87124e67a449985834e470f1230b598166b18dc9c21e43d1e4f90cb333e4e11259c9c87b3e16910897da8e2e45c11267cb4de9126509059c2cde97779743e54e8482ec24a74b90b1f2fb45d5210e85013cf331698e69907b4ba9ce225b0b217173bc27c7234a1469896b3e1642e12216670e70f8b9bc8b84798e1e05d879bce67bbec0738bc9cd269819e7187cd5f24fa9d226d152858a97da2e84884a5cba28d321f26f1fea3132a9042e53333789b53a5c3e61253867cd4d3518d31f3090cf87a9d2e1a6f910f7cbec971b49954cc4e2166a719ea30f98484dc3d4e972650213d87be41de738d8549be1e51c5c8b9f27b8da1a70f3bcbb090de519271ef0b1c4ce0da7154bec3e4973891727e4e07333c3d3613d7cc3da6a748823c9f29c27e2eb3939de5d06f38aa5630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Impossible (0x4001830002000000000000000000000, 0x1004357c14e044404000000000000000000) :=
  checkBlock 8 8 13 0xd322c043ba049b03dc3dde45d664f88b9adf29123623e1e245deb10ee13f178a83dd332f2c56608bac4cf0f7caa423d9e1fea334d3e091c3d0948cf43dd9e4b9129977845d0b29a441224d22a16995997408f7d9ad264f86991b7b93e2168939c0432a0532047c3cd37c884a5e5e6b1f687216f7489b434c69a3ca3359ee1fea327c498cf7ba364f9bd6217426a04778449ccb328e369988dbbcb37bc05331d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Impossible (0x40018a0042000000000000000000000, 0x1004357c15e000000000000000000000000) :=
  checkBlock 9 7 17 0x13a67093a0d3a4283ca643ca748d39c3c0712e9cd3210638ac4894689493343cee2f9127316224f058591a834eabca30973486b1e4f74687fa3457add3220a9d26419d5e39a35621ee7109cbed5e4b94610b4bccc8328c9d235ef290859385bc8e1e10727214977b94705057a369a19c94a748d38885a3c8d42ac5030d02761f052c6427f85884ec16428ac3ca38b8af0839183199c971cd03052862866340857a0e46b108186bde4e10d246af3de6299049e2f294e80c6399c6535186a04318637b87757899c3c43cba27502af8b8414cef7071a8abe1ab185867146af1cc0c6af8286728c738b9271cc7186a0407b9398c8333871040c2d5e87c5ce6b146a5420e0a1020a731a052b0529482a324149909d82a0616738782060a7b0832053b1909910aa59884299d030b7bacc1e4276469793808f46d04f3174ac07947c5686ff089046c064e832fc8d4608585a0cb328deeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Impossible (0x40018a0006000000000000000000000, 0x1004357c15e040000000000000000000000) :=
  checkBlock 8 7 16 0x4c821291589332d0914cadd670b0999cd2326d0a4c819d266b1217f9e43ece6b105b9ce5e0e73558a45f20f2710c6910244de634293ab12948d04ce2e8542c9158932135588f4790a77f89b37a45f2734a80c6b137a5493090c74992a84cc856e9d126247095894a5b9329159c3c1cd264ccfb4288507d99e1a7313a934a89b9cdde294474b12987b1dd329d24566f724248e1e85895ccc38a4dee2666f24c13587c84e2fb42df20793886f8590c734a84cc10d332397c2d3e2132721a84c842470d4ca12792544ad26f777a5c0b193c5c25c937c96309779fea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Impossible (0x40018a0002000000000000000000000, 0x1004357c15e044000000000000000000000) :=
  checkBlock 9 8 16 0x10524648445ca70540c3cef117468ea1d52a0ea25d1afb4f90211b350449cc778ba040e2977da7d32af0812de5e0f3178281e532829cc2e92a246a745d0942e0a4c95490820a060a4cade1e77840881426324d41e4ce818594c26a28cc49120616993bdeeb304293b233382dc8d41914995794624f170913793240c2cfb2352a778474ce12a674898c33922b70989de16f759a9414f17409de08f77c5d4622f150831ce2e810879c4e68abe55e02e9be5a29c14e8b98e5a5d33c3c1be16f704699d0619411a63a1cd481399274cc49e5281858631cc2447387a6c2465a129959762a86894a2e8339c2cde046c2e52734c84891b1521a1bc94c36164351a8b9cdf6af4a8b32540a72e99d667c817616b34c8e20ba551c50b020cc638cd4de04d9e9554e674a853a0422efb264e6339dd1b0f086a1247a7ddea30a323ce22648d3b8495070b7790d4a82ea649559bdd0a07742acc9b04162e92a1a81859de0eeef24e24a7742acdee5794c435173b90212d869ddee4f8979dc27d06409c4299cd5efb12d10a732be1a1e43babd3e43c0bb279a896975ee91c2cef59a653ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Impossible (0x84001820002000000000000000000000, 0x1004357c1de000000000000000000000000) :=
  checkBlock 9 9 19 0x16e58c8c414da52a54455620a55ba34951be4611741ac56a7daa426423552fb09977a2e4aad68606b4692a2a563178a8ef11a4cab4a923a22e90a560ab5449cc06b5bc5c21562a791856c5c4152a54ad445d6212a435aa0c588951631729ca54293a549f69309b4a8ad2c4242b75292a126469c5628527449aa62e45411ab12950226d2a8553842a1a81143218b18594e952a56b233391508594f2ba6a2a95112a90569629915aa7959f6f904ca5423552b1988989e42362e8eac5f22542b4ce5bbe4860ee25a7758be45884b5f2b13b96e990449dd2ab585d0c12a852755a548a910a54be51558a4ce70f0b53d85a9ec9309356a24a54a80ef1b90ad552f70274e2773be960f93891a951dc9f7d9ee435170993ed3b210fb35c6c3be96265532302f9e5de54846aa49f7dc540d6ef8aa5a235320d7157dbe56214a1dc19c429de56a554bdd6aa31213c92a48877236ef2729f046838cc4da2028d7c94a6b54add3207b3bc8d314544790252912a909d1234ac14d21c49d46823c953d90d0b40c344c8810ee43a75158e854a5a6f054a24de9b10e8f52bbd6ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Impossible (0x14001820002000000000000000000000, 0x100c357c1de000000000000000000000000) :=
  checkBlock 9 9 16 0x713c92b2f3bab40993bcb48d4a83bcb44ca356212397cb5052354aaf04b4deaf4a92d25e912048d52b4c3b83cc243783cd04ef0b9781acde712353e27ca911e8d09303cccce30945e5ead5184362b0b12d454e68d0778590d12f86891cbe172d2352a8baa48a8832467785a2ea557bec35845e2a84a1424e568bab5462c4425622a532950918a82462a96c8e2e85a955e10192aa5a6ef16616e732447d99c19532d30d34ca34af3584cc84910fb06338a726f06d38a665a46abd2a0674898cef04ac5ccea90891028525479378244d6851e54ed3166204ce035a660a46a05a61ac40a655248adc9725a1de66152498b842cee837d854a5c6d254794cabd4a0de8f29c990549bd1e4cc747da120ce8f388134659eccd5277c34579524c845ccea93bd05428af099d34de7d932a9968711093286738a14911229b3bc166653395ea986a542154e040a462e852a4ce1c4850e242bec3ba64e613339bed230771cd529957a35623ed2106f3c94e51049bee424692a1bcf2710e61239a9bd2a1664a99d2653ac44686f1cc468e72f3c83c9a414e6f33bed2a099469cc2148a6707931a9c48cc6779f66f58a440f2ef2883c9bc933884a9bc937d8529e49546a5d5b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Impossible (0x404001820002000000000000000000000, 0x100d357c1de000000000000000000000000) :=
  checkBlock 9 10 16 0x990539ee2e4ca061f230d3859173ec20c7b7da7c9504f9274c9adf7214041a67b858519c4b734cd68191abc117434be99978814f8818d8102774fa65a61a721405ee49417e5ea74249903c99c9588bd3ce6770ee9925d030b01ee6a6b07340c2d3212f919ad4ed3048512d34c842cee4d0e6990cea740ade1eb3016cf72387827a655e518d311a814a82661f210a77b9a62644cadd0b34c135a68187a140d353bde5e19c0673b94e5340932b71322054ed387a7566a505bc8d3234c578d387a172308793646973882126397a2410a8f33c6c52a8c0e26b11e52a269a91abc52842a94898582dc869d2be470f057a0c2fb4d1e53932216af242275a70f918af23d2f0d40836a649d063368f61132f0ee7b699372325c242d387885a6d5e43cf703bc3e46d33d899235122427328d2e7110d7b92b45e1e69821ad32ac3e4615e8d0c71748512087cace6519c453a352e814a8095379cd031b04750d8d9bd02d325a80bdc31831a0523538a526413a7739852a74ce8125e160993ca540da6f4ca242166f4cc041bca71e52a4493a14e9d2248552a05a70f59ad42d61e2168d5784ec3c27abd02133274f88d10d879ee9527c3dc1ce1e6f4a839c3cf70e641a5502b511a21ab54093eaf0ce274b540893ad419cc685a152a234b526445d6a810fb38a7d5f233d87bcbc8e81be1a950de993189985c3c9f0204e7273de16106651178793e8584819616734ca7566b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Impossible (0x4001820002000000000000000000000, 0x104d357c1de000000000000000000000000) :=
  checkBlock 8 9 14 0xb540c5cef040a653a2646f69acc132ef2cc2a4be09e9959c9d0f399235784c8529324f59a1b27699ac1dead274e62d52f275a68712624e8d579274f9de07320e2e3924c990959dd1a265269d5484285a99d524ac3c0fb41a74be26a831068d25552af9192f08d549338693e77c6c7d88ba35521bddf0f01e56a41bbc7daa51a3ed2aaf8a85f1174a92377c3c1bce616a8f4be1a77bdc0e6fb869de13e93c8c734e90f046a06a30d5aabcf623a5683dab5225492a4ec3c4be320994e97e4e0674893b3503b98c792ea64811be1e7325611d87a144b5320ba9987a74933b90e77bdd66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Impossible (0x801820042000000000000000000000, 0x1004757c14e000000000000000000000000) :=
  checkBlock 9 8 15 0x3ca362a1e51223a894561e732021127320ceeaf0837b891c341b50621a7146826cda831dd2b1557ac410f318084a8f28d8a8455177da574715a474994488d0d246a250d1122360286aa5064350f1f51848d0f010b191c3421d1a529631523a10e47c762b4710211558a54de51936294909471d4790c1e51a4088522a892769537c7da6ff0f21029d12a255fe7d81c4d73586815cf34180a344a90d3ca663620cb323a16685869530b7b846881234958684967e5307797c842950a2951a6b80c8c7342d2e03998e367111b237098e94a892749908ec051286a0c45602162658688dc050943421ab13a842c0512435193898c2960286aa63a4041c63b1b4adfe8f08d2067e0898e91b23809ee84a5d46cf11d25a718c821731369672d4a885a5ccf10b4a92eb30955991d4b99e71568cf2942bd4a4d10612f2f3b9020ef2185a742a636282af52833ce71b7f89289957a372185cb41ac878d8a1c9d234b86b5792109990a3c8506d4293a872cda60af419671b7bc760207947b4c15e830714790ed38e842dee8d831a3d5f5311d479174ab4e626d0b1438814195a43d2a4c937230818d885a0deecf08139869c8c858879c62e549941c4de3dd0ead4aacc21ca61031d42d6639a5e1ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Impossible (0x801820006000000000000000000000, 0x1004757c14e040000000000000000000000) :=
  checkBlock 9 8 16 0xf725ca3030acccf398b324dee3252f0b0937b8aa8599953264c84a139875093a4c9f3ab3d4669851cac2172122b252e16eff282cf050b3d467b9d446d0e08738a4deec9049cfd9285818d3e43926c95999eb142c7433c93908a510a244b1285268fc25468582450a39a4ca34b496c2dee4240de9384bdc7b8c92872184a5c21ca1126508eb2d84a2ea38ebe44881227937ac61e4b846a1410f1fa582863a589851b8488727df6a312a2c50a8e8a18f69f1bc28d1a254de4fc7c51a4e2e0858e9d412a6f1dd0a49ac612d37f82550b1b06d7da1697296236752c612a3678919e4294913cc5c37bec348fb1e6428481a642fb38867a5e592cc52a5522970589233f9189f8b8122979bcae1248df6a37cc5428c3fd4669a34f932412ec969c2433d1a22b3f43df264bec498930f949bdc794b92a99084c7424dee996787b92b0f0ea43df684a5c425f6a37cd44e204ba4c793292a990de0e69348cd34e9254bb26422cc69bfc25df6849461093ed0e971cd0f0877da8d26f9488c908759bdc48e2e24d92d31233ee2a24491926fb3ddf267a8d630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Impossible (0x801820002000000000000000000000, 0x1004757c14e044000000000000000000000) :=
  checkBlock 9 9 16 0x736781ccd3879bc971253a91a1ddf64cabdf208d69bfc246ff8b9dd720b35484caa5f267bdc2161210e9322e911261226537aa5f2d308dc8e4a8b9f62344964646a2e7726df2af5887cc241bce3170f984859c3c35b4e2e1179c8e2f948cb33287c9bd36910489ce361667cc5da67b91b216f77d8b307767966734caa40d34d9be4a976482ce2f1b1327d88ba0d5e59ac42125f51bfc8e923589020bea3059cdce71b8b88184838c6c20d66f725ca34c9f6cf04849b229de4a1d47bb3c9a867bdc152f77dac4eb19057c8cd38b841abc2bcea6d33df648c932169734ccf929dc0794b90e588b16794e4a9b2c857a0cd308da0e2e0a935a0df64cc8c46c4cbde42cf32846d9f1707bb3c7b39becd325d2ac94ec3448c936492757a3633d462cc2a6360858da0c932cd32c97b8d312e6995e51a65257c8225524292f7c92ad316e142b303ba552d91a1650abdf32523a11a7923aa310e8528421d1250be5a65b81469528696f957c5c48d2e12b3d57bee2aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Impossible (0x400001820002000000000000000000000, 0x10047d7c14e000000000000000000000000) :=
  checkBlock 9 9 17 0x9929c4d87dabce269a7426d0620c3bb4ce2b5032abd3a5a8132af39a7447ad4d340a5c408328e258a74b97d88da3c85a0c97256a3095a3cc6775ab3c093c6d6acf294ce24f2d5788fa5c2e52eaf0a73d99ce612eb52640cf57ad499a0a1327285461734121225a1bd03415ca5c6d0795ca94b1698b9146a50decf2c5263ec1dc7358c9424eb192b4c0af95c2cd396810a932ed3572891925c8494bab969946970a39290b07992b4d72a50a35a828cc71b4ac9392892cd5f6cf908c90835a9a68109b8fac41a6b99294e5aa5c18d625c93542df61dc3ba0c95a8d6acf86a54398a7087b4d4f0d58885cb48d0ee29e1a25686a4b2d57ac45382429753cada685b252a34c42c95a85013191aaf52be410e8525e1224e851924b65e87b4d4e10e08727c64d342a9d4a09332ac469c0467a8407133b3e4e09ecf4be3213c3bc3c14285588929cd02cf85c2424c92c2d01978879c4894052e9925e46c80cbe32938389032f69a9d3a09d389721130b9693d010ce4bd2e29c878d84aa9da71f027a9c979a9250814bae6170f0b643438a253a428830f6674ab3d6ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Impossible (0x4010001820002000000000000000000000, 0x10447d7c14e000000000000000000000000) :=
  checkBlock 7 9 13 0x389bcb3038cd55e99092c2c33b4e5619d360e6991063b9bd5e498849dc25f09389258592512b84a4da6654288d061489bc4c49137c9424b2d98a6552b112e4ae1644d2b69858a633911e3b9c55212e1e495a5da67184838a443289395b4d4ec90774292208558ccd138481952696a5d3225c44e6e855381cd2e994682129711a91878912567337ccc429fe67a4d3633c194e2972442c59f250934ba6616ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Impossible (0x40000018a0002000000000000000000000, 0x10457d7c14e000000000000000000000000) :=
  checkBlock 9 9 16 0x588a92c61f2909b4b8b15483acb41cceac9859bc948073949a4caa94b56325064cf4649627794bec1293bac65a08d949dc0ef0b98b24b308f21820994e646966b154a648e883589022cc7fc641627799a6c2ce3a256b3879c6121c41c42c4e27325e6a8c9dc9512a4d4254e6b13baa438931588b140840a0c9564c2df64248507dc2cee4191ab10328a957c3cfb9a83b95265589c5329d03249939a4c8507342ac53a4680cb338ec641a5f68d26c14cd24d85d39c2d2e2c419297859bc215632511a234b13261649bec994a89316216285848934ca7566ad0714182c4e2818592d4c8649a52a0d24b53247c2c40a34c209d33a168310b33a3ca313596885a0d92951023252a4b532b3938469dc21eb13887746bfc254de478409dcad7d9730b428348691728f85a04469294094c0811ed5e7194a3a46c4c23502a34b80e2332c51e4a99c2e52e4a93f2172b47842d2e81234a7330b17f89ac2e4a8ea37132cc12e813880af372588c905927106558a048d47a8d52b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Impossible (0x4000001820002000000000000000000000, 0x10457d7c1ce000000000000000000000000) :=
  checkBlock 8 8 13 0x499dc34d5a4bd2a6f13220d6a4b52aaf0d32bd3a10b1934d6a4a9193ecd321496a56627b056a1e4ab301dd6293958950eead4c82152ab153827ac49bc2c2427758a3a2344692ab12653598c4c4090111f1311a4ecc63a2431311d38a1c23a773892b3158b4d6a14f1334c08d53a56261dda6ad0853390b236261628e8ee6d14b3b92a4f0814791a610b14a91d4da15a6b53dbfc7f8af7d93253820cd3329dcf6132774b80ee97999bcfb1a654bfcb34a887a4c7b2641be169704e92f3185a5485acd5a464a9059aa642992021626d25d025981de628f04f47a5cb3549c44b87143ab421c8ea3c15b3b98a545684f4a91e7b6981863a8f20c9954bfc08f69cbe620eeb34bc2d6ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Impossible (0x1820002000000000000000000000, 0x14447d7c14e000000000000000000000000) :=
  checkBlock 8 9 14 0x49572cf032c84de2267720c24cee654cb242659225e99132cf5494e4eacc5495e4699208d9cccc999884cacc4cabca750a4a054abe5b2f80be4194f6024e4a85338e70f038a5c8724d0ac9033a1491858142851ee6a9d10a938e992cf59849a9d091261270f53a6c8d04265f3538852c3c714da5ca30cf49839cb6660428ef3337b3e1689c95f2ad013b353dc95624b897043a5d5b1d106408568e3274c90acf599fe25e8da8d13236b3023d2e5293c67a8e5e021d4e4ba24e254cbd66c912f479124d51a28f1b8ebfe02b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Impossible (0x10201804082200000000000000000000, 0x10043128160000000000000000000000000) :=
  checkBlock 7 7 15 0x3bd265d879126c9414bb97c5d09126428710779948a93224858ba12a1112a508b27845c4d1222c1dcbe899783bc8dde22d7e990bb8b8459c4919dc91bbcbf4cc3449842c5dca4c8579c5168d10e3bc858b8ef84821b274994c14cbf170e20388cb279f97cef4990a993b9169d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Impossible (0x10201804882000000000000000000000, 0x10043128160000200000000000000000000) :=
  checkBlock 5 6 11 0x56a64870f038c55ea2664a50c21d1a4c91256cbe270b1cc4950e3b8378ef0b9390f399169d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Impossible (0x10201804082000080000000000000000, 0x10043128160800200000000000000000000) :=
  checkBlock 8 8 12 0x24b3f4d83d5031d2b5424324c2788f11e9344e2e21a9b12639bbd091be4622e9348c1cd5a26d7b210e71387a9c1270f5388512939a6671469021e42270f9c9dea7528234e6429e44bc49bbe6e0a69323513879c55a8b1421e477568de11653c3c87bbc6f398f5116ad26c21eef539163b9cc9342a741b54e49626999261cc930ad529272301be724f4495b139784bd1b1348c6f23c938b8bd12717089898e30922639a9e1ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Impossible (0x10201804082000001000000000000000, 0x10043128160800200080000000000000000) :=
  checkBlock 8 8 15 0x2148593d86a033310a5d89d80890aec857781c62ebb27414f3d8791e8586a4c1370b379de10d4c94f294752114e9322e1e730539174d48d1d87a164744e89b8ec160220b091099e8c60a739ab48945c3c22d128f8991d02754f3d39c8490c2c07342cc5299ea3b1300e713454f68553c8ddf4304d136991c50987838a4e2e8587302867b09264e6ad09d3895a32410662bd42808285a08c250cf4117419ec5612898989911e264ee265368ea341bcee9d8084262691a1411293429771d22e10a8d112bd21245ab68291c55df2f11e176ad2f49d85823d930b39e6642c4eabc8f49931415138684dc2c2650a458992f84ea84df2f0c95683ba74992844c916ad85bbce624c42d0249a742bd26bb03ba642b65e9b29c9e0e23bcbcde226a7284859dcad77a164725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Impossible (0x10201804082000000000000000000000, 0x10043128160800200081000000000000000) :=
  checkBlock 9 8 15 0x22ccb390815da8443c409cabb32a64a501168926e6e80cbd32212a164a143251210b99a3c40a2542102895d80a7a6cc4f5424a229d02a1429b4538264e68923d764cc528650ca714cc3cc945ab403d8c64330a6d0a44af48ea1a0e78ea651622c48516a52043686d4295ea19e909176458f71d039a147149af50d4483697b09073449320e6894991ebb0ef29ce68b568570de4c99ca711e5090d2f51211ea72855b090849cd1a4242f612731bd121b51ebb05d9ed1e1928f12f858812f5767b44abc2948d5388ea9c39e3a8f2f4ef052a048553cf4ca09ccdcc999c7437af51224273214469c4a756a2c9f130325eb2fa1873498234a52265e47d0c9385a2e1033d11d388c2898983b9c4102a73d8ee0be811ea7749c9c1953228671459cd3a20486a6419d095094e8d04c95509899ea8910229cda1b62649a3d7622e892748d0a15d909037ce577172168b44c4c22d0238a4d5f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Impossible (0x400201804082000000000000000000000, 0x10053128160000000000000000000000000) :=
  checkBlock 9 9 16 0x23d126109938852b752d3093aa31cc474185324054a5ccbc9d29e860ee7349c3c02ec04dd47a9499080a3d0f529123993a772e6862e5270b029d1cbb3d885a3ca723411a7b23e72af27414d1e438de1ba7b21c6f97a4abb898771babb2bd15498426172f026a0573390174c2752644c9c48d27a8d1524d171704992351a6642146992d60217f010998082267f1d234e2a305fc0626734588d264a70774e9324da363cc9c5fa16539cc5391abb08b44932468aa16b3d14e4596a8d8e844a2d720af5ad1c5aa9e3692c4c2f88f11e99495765391657a4d030d1018582067265224205132f89857379261c424d13a09cea70814057284a3489823a5330d0d4e3ba940dea589a261e204859c57e44c3ca4c43d4e84a3408197c4c938b88d84a257601bc8ba098626890de42d029b0b98985345a128d0e2226711e51222502935781dce32544c80881899272704094e4a0e30f226bf459cd3abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Impossible (0x2000201804082000000000000000000000, 0x10453128160000000000000000000000000) :=
  checkBlock 9 8 19 0x8f04798683139aa2b2f0794b5328e81ed5a4ec94dd64c844d81dcad97a3632047c750a872654249642e51761172f2fe2608792c3caf0f22253a176772e48b499372f02bd172f44c4c274ee18516bf988448894295a4dcc41dcad499372590af42951d2e9ba0de734e97253c4eafcaf29e48d7e5796a770dd99a2639a2e1a37421ce73ba740b54793c4d6127722e5e8d0299e48b4788b10a849e4ee0bb4d276429972884a7487a2c2357652a1c9b0af4d8874b4214c29b3264a2ee1209f0f2bd172144c39d360699cc4d1611345a153abf5ec043887743847a64275324596a812b4103239791e275428772a1a2157ef512515a2ee53090614596a1ba45a34e715a1872a34992029d29646282bb48d26294990a56ea2c0778eb9532731332304cb943ba7421299224329930f4794a295ba8b072aed324e9ce860e699918132e5a687792d050f48d265d9081dd3b092020aead459840815290d0945c542d51a4c892a125d0aa8ead51ebb13a22ab53b90a0a142c94f7230bd4e91a4c84b6820ee8d94d0e120ef2917b154042362b2397837a84c91425685f3ba664273045ae477a68850ae3baec7397a4cf20b69309d299cc1ba7146840a3d6a112b59181c5161dc895aa34e64f0b58aa121029d125849355a9dce6224274a6399267712540b96430f438504dd45840a356a5e92d86941085a0af49984a244589aa342853a4590ac92f61286ab626ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Impossible (0x201804082000000000000000000000, 0x12453128160000000000000000000000000) :=
  checkBlock 7 7 14 0x9d2142be73131764295e93043aee2610ab9113368ee4590a89499338dc241deb522d0e5f821526998718986ea3c718dc5c1e68648636498938ba26ef0494c29b4284c4ee414eaf6120cb1b0b57a9211218e93a8591bbc4d82463193c31afcc29b4291610b0913603b9a64a7308b328ee855fc753abd80b24465ca394bd908275cb335f8469325eb944c53222c9b5e94b2187886a2c25e8b5faf626e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Impossible (0x801804282000000000000000000000, 0x10043328160000000000000000000000000) :=
  checkBlock 9 9 17 0x1153c88ea24448b5a1c55c30921245915424469178ac3cf21326b22c84a1e15aa5449e4c60f59e84c67a79a1c3c15a5e91b433c8d608d6e9ac7997c24e6f93fc7f94143cdd39e4247422e2a11744cf61ef91c22f50f7c94245c5e98caf1cc3bcbd13093ca4c11d4490add0f64bc97c75127cb848d84a2e0e546896c75174493dfea3109485424c9014584251299044ad51a53932ff02d65e6b86a2a87b9ce6434224a5a0bfd170e57fb9c86870c345e9c309448ff7a852bfe426b070ad51e4c94a80870a84ee212a1449e5060e51ea89969ac0d68d11a8920cbb0908931a6431ad40eeb54284de2a5d4351210d4498d32e151c6c08da0a05166e8b537612038a2e2a8d9ba1ba771c6128d264e62122148b8ad04848a6dd4982d502225328f0eea5132730dd849091128a9ba8108b41a94ee2049972976424541154265e693ba349911a103154054a8b1ca22ebd2362a8482ac551d448894556a8f0de1162f55a4494c4bd6a459dd1a21af94c9cc4587ca651e22a7ca3ca5329123e47ca94ee284990f94c912730eeaf05d45a4aa590a0c23c778aa12226424ca4cf30b044a5edd84810abd44c2410a892861290b74a505aa250252840a2c22c8139ad51b158582b65a112815ac55fe2d415a7197a4b0d4745095a11f1b25b2f44896a24a12d62b097084250a4ca349088b9aa4a8aab410a892b62abd044a95165781ad7a851c492a842165e908e28984a72dd0f210939c7ea6264a79cc3df313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Impossible (0x80180408a000000000000000000000, 0x10043328160200000000000000000000000) :=
  checkBlock 7 7 13 0x1f28324c928a3809ea24c274d649ce5f2089359de1f1701e4e6814e91ab510d408449cd3a52864ad4274d717384455c28bc25013c92345d09246e139e42115449ad471b02d53a890b53ba348b39886994a11dd06039502b54e9cc1e542528184baa144a0c116815ca4e430b14108346ad5122344091b8e8206173964ad5174961a20c17b1544c2e121c449a24811bb172424865650c95f313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Impossible (0x801804082200000000000000000000, 0x10043328160208000000000000000000000) :=
  checkBlock 7 9 13 0x991153bbe41dc11b3d4349e6ba688d1124363e774c96aff0894c81c50e5308535899499de02265f20485124f0f990a14d6997fcfc4ca4a25a8921b158490d455fe0999fc8c8b24a07b9ea244c91a4490a6b09942a4e12dd7cc4c23420341374ee99022642774cad63e030a962a892143949e8d0891012ca34dda0c244051a1ba85318893ba64d61014590c10d2893a89848855a83ba24854c9adc31b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Impossible (0x801804082000000000000000000000, 0x10043328160208200000000000000000000) :=
  checkBlock 9 8 16 0x7fa840ee7985863448285cb09435ba99008ee540a85fea7192325ba2146e9dc89010d404824f919ad926ea0532040bd646373743d902c910d6eb9d4e9d071112c93843fd0d919ea809ba814e8069a0c54ee449446d08aa06820ee7921e16ff0778aa3ae7468830853c8d7230e735a2423b0d73a16dd4cad40f214e59438c6a191817a797ccf5261eaf906d408728f50e49821df2a742c8d3a1212b50137a8448616242772026b7c86344a649302b4af23709325ea3a22679425f2a721609986a027a9c251040b261a7a8daa7918485ce99449131022062643a9d0b425f29d2264c52d132f54064606d91a75c209d9ac4dce22a790894c9cb2185ad4e70f08ad350614b153e68602062a7ca94a7434386d454b911e0f920a3cee1d572891f2102650c2798aa941ce774e9cc264a52ea0c11273454ee5ca4e42029e5f2d86b842051a15b09649baf9056b9e1a23b0d44895a4c5691d4f513437c94b0f898405932120221c449e50108d438893bd0e16739cc6e843592554494a1c315216a5224f283098903357381ee7a56c351512f84a24a570c4e368b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Impossible (0x10001804282000000000000000000000, 0x10043b28160000000000000000000000000) :=
  checkBlock 9 8 16 0xe28b56c850524c2b6132321c0ad84cd65e90853c8686828869c526099279c483126872032f99849a1c832627ac842263a86c142f65686a032f91b8445d1a3955a2032f87853a1f3324ca39590928c3ca644c90ea709995a02e591bfc95905929250718ea7aa122421e5519c798e833cbe1a994081bd32ad23a07321e6b5356a1b0f4151622c22d2653cac22ce2ad042c251e03694e868f45a24494f215a8b44a957a27f3322c479090af5e9848b4688b52891a94854086d50cf4378a12355e97cac09f3f8b88584838a3d161c4204e242ccc42c265e2431711e45c6157af403d93e97218ba2e72896ec4c848469c51611aa18283083ca3d7a8520499284143253cab40ad50c95013c880a350f237288b1128f0898f884a252b97c4c4491a23ca112545a96422361305030a157a5283ba148984a1dbb0b14e4582fc76021e446831a163a08597c7643011071f7f90122a1dc8fa9e7a80a5e79878a70a7a1c150d13d999260e293458264e67922d4f0f046a9e6649bfe56e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Impossible (0x10001804082000000000000000000000, 0x10043b28160200000000000000000000000) :=
  checkBlock 9 9 19 0x1091158b8631dc8d84a4c3760221a9d10ae51124e91a42b7612072c04d64f1ca202691cd3a5286e9450a774ccbc1c6125384390e722026f10d80a641e44daf5c2a73989321c538415026f29cd643ce426e021e4394f3014ca120f285256135ea81539cd3a09b80ccd0924c22e9d224d73957c3c418408bd539130f0514492b53a74e60224e28515a6714f0127cbd1f2661267129e5609e715691207133ab48929c8f97c3cbf45831a3c83256890a1081529851e4993b25081236664985ea949344a2d5e0c6ad0a1415029d1e4bf25e8f841a8486a645ea9e1e082c35124f13995c3d3a73097a253a215252257a0e699568935fa0a73882a750d042a64829b41338e9950527a748aaf6868923e49afc1c5411950da9ab61e8b0854c9122129986882a24bf45a8dc213214c994ea132f47cbf11e4863e498295131f13c1214490b438ba3e668b0154c3334251212f84ccd0a07144c7c109239863e49afd16a311620d1a4e84191a6d5088b028e673938a36562127108b389421cd262668f9272123ea18bce512af6ec4c1ba811dd321124f37824add406428293c1de0b1f0379344cc4dba7a89493c793bcbd3a099424e72f04ca12809ce5e40642e503ba4705102bf21ca6498e607939cbd2172a761e20c14add90a268f4bc4694a4048110238a360a20d1524d7e1013bcbc80c85cb0f4587324c24e2e23516286130514206f35a053a46b955f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Impossible (0x4001804082000000000000000000000, 0x10053b28160000000000000000000000000) :=
  checkBlock 8 8 13 0xa514b0545c1cab570921023d1699319c486916834481768382a2d4b1b044ad662909767085fc6caf4844555e42c5d02102b5265cb2313a12139a75020734ccb54620a678d97627441a6431ad40e69935a8c50817cd6734c8735a83d9cd4f1b0b5266460a350c5cb508331a6636bb72bfc2d49d87893578202a52249e5dc3c4557e83082aee1e5fa4d160af91839c6d0e5f8bb419dc16abb43a0a57849a1d05459c45a89312382ad55e45845a3e368186899133010e649a461ccaf2d4d6812844596a10250a0323879015da1dcb0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Impossible (0x1804082000000000000000000000, 0x10057b28160000000000000000000000000) :=
  checkBlock 9 8 17 0x9929e469d398264d709215472f112bb12f849135382133534a163625f0909fa1e5ea75daf4384bf9188b08d1de5ebb242af02f48d2641dd331b27cbc2f6430f398990933bcbd760d67757c8c043a05768f9082748d2644cc6c9e7305ea3d0221d0946942bb97b76162024250a2d485a0c1328528c04e72305ca026129d0a29c1c29b0bf6ec044d932634296b332020f7212fd0a83338a10809adba9929c216026e880b753253a742748d988e180ad4e71b0809ac934681de5e5c974a110635a161220d6a2026b0809ccdd3ba4c831262351d6ea15322e41ad1a5083d9ba6b20d0b090e6b50404d641d04a16ea6636a321a80836a0ca61028e88746ccd4e0db3321a8d28d6a0ad2fc350120d3212d80c548ac2c499472b084a35324290e17c2fa654211a49c24b50f29956c8e5e284508834698436ad446a9c1cd4f2b1321c32d2f4cb018daedfee504c9c4ee224a50dd30c2cbb4185fc2d260dd8da2c1ba9985a4c116dd409c3138688f2741cd3aa71ba1031949414e55409120ce8152c6d061ba7129457a1e5fa06268b5e8bd43c22e3a116852757a4c8610bb41a2d4a21e77045a0d4abd4360a2157f0b03754b21458a708d5fa5e234a557a1e8b5ec4e0214ebd39429cf60a798a15ba2627320e428a80e6852da9d7b1b0830b5399068d24c9972823a8a9ae668d5eaedfee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Impossible (0x2000201800882000000000000000000000, 0x10043128164000000000000000000000000) :=
  checkBlock 9 10 15 0xed5493c2e4ed9087693d7a8b04f4881053893e4a915e83b51a8f03d5029d23cb67754876ab4dd2744693af908291556a464a212915c9096eaf45e85e9c475769ba0ee8d1d49d7aaa51637476ab49d08aae5160ef274ec34195ba0ee8f21c86a6e8b76aa427854a74ee4041855a9127417325388e70c9aac94dd47602a945af66653099568132857a8654e9bd5224a11b809ba6703d9c64a9122536439857a12556be404f3d9c4ad0713da6e4a84af4204de438ee9d09d3790ea929c8c24b277c814d1ea92f5da2a44353a54c9d2f3b81d4c2bd0b98a892bb5527708d5c85c85c9d64aed548811253a9dc4e55289152234ee4d454b74e2535e93c1c43b4ca2129144af4f9278214ca214e2bd2b6733709d2b5f24548a901549dc870dd7b2f45c4c1bb1b1daa1429120b23706738942852253a03d482334ca74853b9220c26710906780912615e95a912a50e18426476a843084e602613b484b9c86bd33a1423692a064e0a176a14ce9d4d88a892be439e5a82c04e20ba711d512bd0857691b6e8195da6e99d5a9902f4e235338673b8d29d21a0a2772327111938a1a449d5da2040e23490c9e3ba14616e8374a6774eaa516b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Impossible (0x201880882000000000000000000000, 0x12043128164000000000000000000000000) :=
  checkBlock 7 7 11 0x50e1e43d0a9d2e42b4ed5c84491a731058da2c10a8d84a0a814ec34518735681c4ee730e713099518de39c9d3af90a108186a75f2a9022ce70986840c248487745c3dea08d91c055203ba76128d12384c1418e4ef910f7ca12ed50884be442bb55ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Impossible (0x201800882000000000000000000000, 0x120431281e4000000000000000000000000) :=
  checkBlock 9 9 19 0x43a855ab3030c8dbabd02369927e8b8e84cd164cc750aa9275ba0449a5092198484a74a902ca6d0a409120e68b2041bcca852253b1d5ec044048d84387ace3af511613a7722ce6132772048b51813b35a3c344353a56acc18522135449cd3a2b42e87799a2516bd8980a92462ae59998486a6409945aa5ba042cd4e7091359993397a2d7b1380b9c2e415b35a387309d39a148722d662157b13a180e2ad09d2baa64286854c84a159c3deaed042b749d5187ad0e1e132204993b839c4d174708d459dab98690922c39a4480a8411691284ea2125d146dd4350ab97280ca8142922990e5226ed42a8410cde3b81be4e8122487867459ce2ba1291398424b23ba04990ee37a843b81d4818d91c67458de1dd332f04dd2737a841bc8ba3a0499a0c7422c7389b9d0a9d5980f61c4c6619290f76a6c38a2c39807b9f90e46898e66138966015c8661389ed7222612378b30870f0730e6b94068f132368945a444882ce42859292586824b1d599bc22471598712250a8b80a757b050bd1224cc141bd2244c540e2ad2f5160ad0e28748a2ce617b013d47aab41ddea82a64ed59c3c5481666f97a2c9d5e88aa2c9d56c4eb60734e95b090774e95a9907309159a761223d33130ad38a261cd3a275da2b49d4cc3caef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Impossible (0x1800882200000000000000000000, 0x10043328164000000000000000000000000) :=
  checkBlock 8 8 14 0x32a642a50613a7720485035a365aa94cbd4e110d5c898a026926286a366606b40ae48e85f508429cdba80a7612e512108d54c5dea262b906ea05720d6dd4053b091ba19f0106746b7552106205bb335ca2dcb1b08d6e88b728dd0dd4cc341bab928612e582b9c0cf4c88fa251665548732124c9dc27a2d3a041612771268b7ca747c882a664f19d16425724c846d1735046cd66701116f954b75ce7081c5129d2e4065509dd3a46be42e6662148d679ba22a737caa445845a75f254c95db13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Impossible (0x200000001800882000200000000000000000, 0x10043328164000200000000000000000000) :=
  checkBlock 8 7 14 0x84cd5124662abd0e167966274a911e8eae45ec04ad0bd9999e1dc3ba742749e3384693b333baa5ba3755a730b910e2a102a910dba837fb9412b8fb74e647c4692244a0c122898a88d6ec4d7a4c82a5ba56c548fa66730234c2676e815230b944d62b1f6eccd7a83046cd5ba13d7a90c4dfee70f66486ea7438aa4ad47dfe374326164684322f0b6eaa506040c753b051ba1024d5495a489294251704f489941d662774ec2d66f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Impossible (0x1800882000200000000000000000, 0x210043328164000200000000000000000000) :=
  checkBlock 9 8 17 0x152126f938a4a84bb482b9c13397a241de67155e839c7c1ce1e931262031587af41253293aa99080ee895e98526dd7c80dd9ccd57a90c54265ba23f3514739c543bcbd7b017381ee3f170bd309528abe5050ad8a86ea750a0e2dd4688ea2446b749884ecc63b172f5ff331fe2f521213193e5120e68abe509568456823daf5730f02a5ba56c85f287c95db13023626ad8a9ba48408534b769a9281d52289106671dd66bd80838af49d2e486813a55279c49310a8317a3aae662890895497a144891c48d5683baa4234e2ad438bd0929d4795691b310775e8bd549844c62e1d49321d7a469c573150614c90a0869dcea53126854e97a0ee85274891c5520a94194411e615693a4687154913430a91c53a56c94aa09e7122a23d7aad0e28d0715eaa572dd08e2331309d8c9c4548751c53add278770e20eb250badd5497a2243b9c41d4e2dd4e93caa438378993a8ca194890a9309c4aa4f10a185ba56a1a13add2b50d2a99c879b84e4de3744e2eb3768265f29d09d7caa4ad033be51a8324c10a9d3381a602489029d132ad26acc1d5525e93a112bd274a98c8479c5ea0bd484a61c5271507149be48904d3390eb35682a4e31509e895cbb61f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Impossible (0x1800882000000000000000000000, 0x10043328164000200200000000000000000) :=
  checkBlock 9 8 18 0x8aa457a48c8372932ff09954877418a92749ac241ad0241826ca19390c2024f3b9ac435526ea0d0a9959bd404d922855ec249941841ccc997fb9c08ac257a6e9272f21259c142120f3255eb848d489ba24a771bc4162e59b3c934ebe40f944a757a5489319e142f949a764aed89823552080c2522bd70877080934613d5525685ec04f54883751b012b53a50c5c5e84e91a856e89d50846a449d56c25caff1157f86eaf420add4e972509de12e78d9cc265f203bcbe0213591a16127cbfd7a0835ea44a1142cf4140eebd1ee2e4265e678498b9489524eaf4cf929cc0244872339af62e19e73828424f6bd284a970c6c3b85697250a16124e9521530d10a4248ba457a4e953012b4e61174257331020d0b093b82347b9199e738bc0636ff084ab646f972840a7491067c9d3a6495a4050b0915a2353a04049ac94d906b34289d1a41451a8354a642a5ca4e848926ad284a908d67a762e20a7ca748d324ad849cc1528d398b3166c92761220c09ac94293a54acd331b08bab44ca75f24289b09956a44a1081849329d5981b4ee09d3ba15669945d530b7a80cf4da8471428e7053e4a9086a15667c83bbfd5213abd046b3e6a285f2a9044b3d3ab31672539c4c23d524993a0a154c5411af554be4264a14293ab333c2ddb0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Impossible (0x801800682000000000000000000000, 0x10043128164800000000000000000000000) :=
  checkBlock 9 8 14 0x45c46cf6a7039e12533d83d8e7093fd0d56a44103152450185a3c1d6778b82464b2d3941dd1256c261693073c650621273016a814046b093988352c6d12479ac469221318aa24ee1095696a92c2d1e1bc4262a184715a88494d5a8d08d56a44e61da8bc34ff22a0ca534792522a7114a8948c2d060479067b8dc348a9438b9152d6127f842c5cb50a77389b9ce2f09106ff8d9d68922a08796ca67b1bc73488c2ad9e8489131507744c248f052a24ee122ad47c2c3fd4a15a7b489024298c0a2530a6912155a0d64f22a9109ea7449cc1551e93979e425b1744a326e9da465fe375f212249ab45383e4f26f14a7b299268917808d97b762e1ba892b5f341052a2a7953b847c886c5c709f30944875909709097690d495f27b24c759f27356a448a3744687b2be5a6ebac15b2d92b840ee8f8dbb45a931869da0794691f2d0234f28939906b53b62aff13987be4e212576cc41da8f5496a5694add08f7680f27346a248f5ac5452d194b6623e55a0e69323dbb090795a842cbe122d61a127092d5ba0f325097d04c30956bae1713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Impossible (0x80180048a000000000000000000000, 0x10043128164a00000000000000000000000) :=
  checkBlock 7 7 14 0x2242d62a0814dc967f014341cd121129b1129d8481ed361cd132380c6c05ac35132329838ad48aa128691514d728d3991e16a8f2448a8b54788948c2d0605ac6d1309089456370d9e9e41ba6b54849c35194894a468548b5409230d21a7119238b751e1395ac542284e4e681034a74e63c9c56a76c34f908abb49d39a2e859d61cf418dc25120dd8bc351543c1d70b1db1b3a90b8ac257313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Impossible (0xa01800482000000000000000000000, 0x10043128164a08000000000000000000000) :=
  checkBlock 8 8 15 0x17309044c053a11256c5509489270b16a2d496824d232d9cc5e1a2743b8911232d2d45ab75122455b0b848ad08998c244551224a7356a44a9275f3130a78d83b912855c8a7568224deb30f6910449cd3aa72343ba4e1a05c93d22532124251256c4c2d51a4e9dcb310d4495a11759c35094e8891258aa12212ad7294d22730891de5e938599214e852441261954f314291a48c343882962b3d42a1a890e2073859ed22ad7c9e41671b9e853a15ba24d5a1151d5129111aa7059c6d1213a815395b0f8684db744984fd3685112b58ec0592056b956691274395368098449a260898aa4567170ad3ca266ec240a68d27836a34e60a5969ca4f4dad6160898b90c56889a249b4249e87c2c10a9b9f842c3e2e224ad84a4c13b012b47142a9df287 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Impossible (0x801800482000000000000000000000, 0x10043328164a08000000000000000000000) :=
  checkBlock 9 9 15 0x42a9c389669105105ab2602854d886aa4b54051a1b442acc203172296a894e82d6469d0b34da144253a2129d73a242157217285848c2224715aa365e6b22a1932320cb386a12042cae513ba24ad468389ec21b1742acc1c31d0b328c350a1c56a894e8114b244c2422506ed1bd22790dd184b54687944966032a346e8ee898b9670b10b2cd22ed1bc44a9c9e8714e04e9aca744b9d6a76842a9d1f13a48acc27566e137448847d2245449ba4eb9e120f28909aa2662ed375ff13085a44a61bd6647848acc053cc50b1786c8e7a15b0b13a21649a455a3b9721f29307b80a754f234390d10d5aa3486885c65661318dc35129d22a76a365980af0b72ab47192a440a798c5c2754f434964622eb31da8902054f1742853a256a48c36373d08ba4a434893a0ef1749832a14205019ea754e044c5ce13b4869127491886a25018b9daa78d871079448e54555a24a714184f1125cd0d1759a449d85a1c126ad9296a236892754e244a71ce112e753ace1210929d0a2129156cf53114f397cc4ce70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Impossible (0x500201800482000000000000000000000, 0x10043928164800000000000000000000000) :=
  checkBlock 8 10 16 0x11b899a66ea249b13ab310f489024288502cce65d298de4090a912957211d2698439a74a50476364391926850279ec813083993a412c80f6f930914e20c64f42a45372504e9dce221457a34a511a775c885c8443d0b2f085276831b0af44d4add44a2c1dce60de610de8552818d0a61013e473f2be3a710af278c6894dad4214042c7646b53897687038ace368b0895a93a5f9f824d0a13d020e74293a4138838a2cb344d640e727966594091b44a944493b1167b429ce46ae61ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Impossible (0x400201800482000000000000000000000, 0x10143928164800000000000000000000000) :=
  checkBlock 9 9 18 0x27421e8b2cc93a7a9d1d2442053a1051d42827e4f91d1d0b03098cb3879cc1264130a15229b02fc2434d0a5a937458795da965e0eebb578731b446aecd30a7278de8b274192613d91649abd0205d3089e3982e9855e5dd841cc7b1be128548a241a6614283da9d0238842e430f15e0f2852be16814982bcba5f2140c27b22843d26379161dd24e2410f209f3f09f39388309ec09f0f218ae730f2932e94d220379dd1685031b4c3da9c93428a70199ec630ae6f52cbc1272f42c3d1657a244991a1168d579c42350a09ca254a43d4e4f1bd161168d57a043990b24ce210942cf40f6379846a0ded342d05129189ae42cc112815294f3f2782cc89529234d8b353844a9491818d0323849669b9793c18489a2481529bd0a22607346cbe12895d8b9126918de2ec1ee2e458dea524c2362e7189a255edd09d29cf61165759922698a716a2d53645859a2c8926d4e71046c4d4e4d9a6810854488b59936911174896a8989d2464a5f9f83c9168924e9d234538e724a9d3897223b3944c840f323538b507359a9cd32edce46838c5c1cf399e936a74963a8104a482715c8b34d9129187829a442049191a6c2357244824ce2b922523392ed5f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Impossible (0x10201800482000000000000000000000, 0x10443928164800000000000000000000000) :=
  checkBlock 9 9 17 0x14f1d9f9cb0121e84ab40ca855390f56a2c514e229c1670f8ea2d09428a52142961e8b0735d916a780a2429d0a3995221e852a52602f9ec735d916ad48890bb52f08b8ea95120e69107110b0f45a9c388bb076955095d9ed2210a7132516ad14a2ecf653838a9d174580caa78ea2d09242ed04295d160d28b53ce61e26664a2c042986668b4268208599a94513260256c565e117371220df3380cbc0df3980a955e8927c4c48c73429220e2328ee852349186851052cbe828510b10f53a168731435122943894e8d09e14a4f17d7604326b94e69114e08544cbca78991311a72865539cc5282b9cd4e8587a2d5a7905994f0d8ba26021a9e87011230d125919a6224ad2fc5c5d838a2c792154e6985393c49aecbf139f89b14a4889d4dc0422ebb8e834d0989cf62a115308df1352a24167258ba260e7255d90a1139993d152991345ab65e136712440e28b59832a14691c54f011760713cc4c53c062a2033952a2429d0a29dca1caa708b2ee8713908a708d98a14ed454e209372cc472c2442c9329a2ced48ab61e87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Impossible (0x100201800482000000000000000000000, 0x10453928164800000000000000000000000) :=
  checkBlock 8 7 16 0x2d4212dd429120494dd9f98486852750e9b084a14894d842a26262240591c49f3f91827a256a4ea6d0f1d0915c88b0bb8491735448bb212dd044acc9b3084ead5254248b3bcd448b950e0a92ecee59cbc4dabc0b342c3caf4d973250dd4493a5dc249686505295e6a898795e8b908890294cab94581dcb5308918481024298683334252d4593d133526a2a423b47a18a99793d120a530a2cd30294b527a266b2f3babe270b16622c84a261e29c1cc53acd0b34e1e8b10a424a7448968cb0f459764213a42c2414b2d27ad43b82d67347039ace6b3344a2c5a84f539170f00ca610719acbc9e8b44abe26e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Impossible (0x201800482000000000000000000000, 0x10553928164800000000000000000000000) :=
  checkBlock 9 8 18 0x1cd5a0b348ab50e296430f0779093789848913135c936af01cd029d2ec8526d4e16aa0cd4236855388b5783ba348597b9c090a9e1f1b4296aed09e04d49f13489d48b839d0b45c4d1748c54a72e890cd5150de09fcd4a24f97a1f1302ce26e79a86f76a9d0b31048abe2a1cf1310f73c849142c351208559a4c8d1dc13f9093d0a57a6c102bb2be2a44d6a0de97c851342a25ba112af044946629101cea76ea250a45c8424c4291aa79e885a34ee01bc9e912e8e67515f15039e7b35376828544c4c2cd264888d2f8930ea53a3439872c953d2fa44a61a6933b8244ba7511730a1512795c83ca2444a4c9b1ca0af0f4485da2485499372117211675092b2536859088503bcbd76932344684f448ee8b89844b9c45d4e22d1589a34f2610e79282fc540ae4f3d87695ce6e53c82fcfc792ec17cf30b10b9bbb50e05d9ec6d2acd41ed1a3993544a151589a455b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Impossible (0x2000401800482000000000000000000000, 0x10043b28164800000000000000000000000) :=
  checkBlock 9 10 16 0x2b4b90858c827a2caf98a240b5389ccd398a7422632262777f88357a4c3891722d5a24a8ac3d7215e7b2f88a94a72c6415e8b8aa250691069cc4912ec5dc648cc6dfe8f829683254640f2ad2e64a15a8b2ce329187a1c0f319428794e94a047a149d989dc39d1e8788f548f22cd3b2509d3d8ff8a9670d38838ad48516aa50b528b9c20c7130a4e6511e22c32abd06144ef190b54e88f4585aa3da622c792152654c35120be8f0a51e48f928e2850c211e791864a38a2c438439c52617d1ebb56821d4b1f14a0a544aa5a65d82aaa48522ce28f6ec840ba4f29822662f94d5fe09f190e2dd3e5760f221241133279378a975133107398a2ab957822d5a3bb4c29896cc4dd5d81450b312949169a3c5497248a32af92c4c1ba7744810f52a2d12b908b8fb74c20b34dc7c126891ba49a15a68f43cb9388599c424e1a8910f4588f43e2a0959348939c3d6657ae52305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Impossible (0x80401800482000000000000000000000, 0x12043b28164800000000000000000000000) :=
  checkBlock 7 8 14 0x23cc94294b3107125992ad08f98b766687a2c03ca46670d44e1ebb1138684c4f24393152c5d1514b21025a14a598c4d12d30b91064d99d130489c4da2631320ca7448896e9cc2667129d12569ba243194c4dd4193d22aad26add052c85131f0e2214734495aa789a2e36122832b5761159dc34a5244868318214a33d27a3e6216a5f21a9d116a505d8faa642185228907908a944f28f9887948ab5a6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Impossible (0x481800482000000000000000000000, 0x120c3b28164800000000000000000000000) :=
  checkBlock 7 9 17 0x122d3008342a9cf2514495a6e972309220ea5a81461e7320d0a8990c6c4488957829d0b0f599ba08948abc57c54dd8dc4c21a435a67987887842a3da6892b44590d698dd57c9626f910d2e61e1254e9c43b8e689256122b38690d44c3da65d848925699171f048ace4a5cc3c48abe2614b190af6ea1a890a514add44916612e42767e8a88f6e972710af41a2a15eb94351252a463705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Impossible (0x401800482000000000000000000000, 0x120c3ba8164800000000000000000000000) :=
  checkBlock 9 10 18 0x2b439ae636699ec10a914182327390a15175397221da689042a2642b30244e62461a7921d76085295133d69be41c4913d845e86890b941a940cf1f0e2a73dace365d8b309159c3490a828969c148f85729c4fe2a42a3d1f014e7b42c666b0f4582151545a3cb36993502449e5d3a96b31030cc4912ec555e1153ad040c25d98abc1d55e915c88f15e514b590a25ba26a8b43cbb1223751534d1e87d0445869c7c9ac3d222451e7b5685dcfc5684ead44fc39cf4ad4296a8a915134137412275057c668f1522a10f8c8f34310f399451623da68544821e732823ca2e8689568856e95c4891f0b39f8de4788514eb387a2c87b4c9a96a146628aabd1207544a2caf5c88b0ae21512910915da2a8f569ba7b8d8b924e2571b52a241669d69829d16891129d3d9c449ce208493e7a7b50410b359ea5b1b4488f11eaf11715084914ba8910f39acd729182842c3c43e4214e710634294a8f98a2c2f87747a1ed308f91e8b2ec734294a11ed309f93e428b44b740a79ea161e07153cdc42c7c44a3c730a590a2b0f4582435339c3c8f5dab4324f222e1bb0d47cfd16015a711862f216ea2d763755e21a8f69c95f313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Impossible (0x10081800482000000000000000000000, 0x10043f28164800000000000000000000000) :=
  checkBlock 8 7 17 0x22c29e1a56c3c4588aa021073f7fa34d6878910518a94a890449dca6125279c516ad3c90f0773ca2d250829cd121e516a795aec48820b2f42a24dd8487921b090710f209d34acc9e894050aa7878404511e480acd1238c5525166ad1ba2943993cee4192f53bfc0ca7121672294854bd128f0ad07156a03159994e8f813a732b96615c59854e7a734495a4f53a165f0f45845ccc4886e95d1684a3c4ae660a31514a8a84f9c95d168957c4c4048795d1684821e9d89a2c4061e915983862a82c241e62a4ae1e82810aff9981e54b3d97c550589a2d12d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Impossible (0x10001800482000000000000000000000, 0x10043fa8164800000000000000000000000) :=
  checkBlock 9 9 15 0x43a1412305a1b4c10f0f919a6ff116116695989d90922091419860b0b042662ff5da1e14f0f12185a2c48e6224b2185aecf21170f073458bf0b2168748ab469891a14a5022d23153888312b53cbcd342c34f220c5390d8a94a8912653ab414aad4065a8a9ca1dc42a9d0986c8c2031529512d34381370197ccc434f2a7126115449c486ab42252f8690d20d0f0f9984498427ea543a9e46bb0bb45843c050d10b0944b4dfe09197c544342761aa74250a4062b0f49410b2f44885113150a4cccef0d87a4a8b097a262a0f26f0892b523090f204f979cc8344a9e460caad1131514942a2b0d87aec10a8b80887116719282461b2f599550ff45a12037ccc0de7952a2d0924cf65f1544b4e26e104062e84a248b698a914a429128b084cdd2b9788559882a2c8547b4c295121162361242a260a069a265f1708930c248f22d0ebb859051121c51e8491a0dea508737a3d52d308f8b88f25e1c51e1851a52cccaa12130a941dcde8f6988511256a348f84aec2426d06b34a3d520e3054688498408b9dc6f27845c7b0135ce4c2a51c512af11f928578851c51f170714791d40480a9512ff4949e11ea911e89018c9e895486347a143b88f3295a2143b8691951e3785dc5d5e4f44a964211e85234ad84a2e26dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Impossible (0x400081800482000000000000000000000, 0x10053f28164800000000000000000000000) :=
  checkBlock 8 7 15 0x9121536479131b0a504f529222f95e7b44aec4249144a02236bb0ff42a6c3ba348b6e9cc1840c6915d95e8908f4291a40976dd84863538a5374112475dabd1f43cff4582357677044c555e87a2e168308b08139916a787a4e2444589109b489c4b992c3e16b312d405124882254f0f599ba2944365a8fa24dd0a738852cbe02059a067a80a9d1f44c3d162562026145a24710c23894add57c4c4062a02fa464a7b5c88f08f4894a899fe21b2d97a2c09d40c4c7108fa1c06b22054a84ad51210f39842a4ab984a449d10f42c9e8fa2d66d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Impossible (0x81800482000000000000000000000, 0x10453f28164800000000000000000000000) :=
  checkBlock 9 8 19 0x2fa2410a45975132104f4a68b44c3c47c16b3544a748f90b4c2142a4ea42a2d125c82728b215128f26e6215e8f20c8b133458855aa24b9528d30b992a130f59845c7c8f6ec2c112455232f8493a0b584a2497c549d12f8484f53ace1e08f4540ea39a24719aacc9f2f23e4542b91e0b39aa9c9e899d87113599a1a892cc869358a966a797c3d161154898c26a7344ad42786121e99a2b2f449068b5788516a0b598cd4ee89212b3099c3d1f458af0af8a90b98a24e15ace5a713122122b9136dd8496a01de931599a128929c4251a53b74e60835cc242e4b6a72d42d6430b0b51dd1246d4f1387883106106a78c95a6ec6c20e12237318a823ca78d9e55a05294cee89809bb3301c4144b5199dc532788d569bb398a87109ea526a077adcd65e893760209ace5131526b0103895b1511e8929672a78785a91f1bb3503897662a72d51214e7156c55198dc4d16454101485124f29ca68b2660bf1504f469173329d127308984a4218c31c6d4e45a0d7602e4f2774689147c244e842e264f11380a74ee0369dd52428773ccc444d011219997c9e892951eb508cc54a58592f0e5489b4454c23ca955a4dd0d1c42784f4ccb53884d49f3b4ce032111e3b8e27901a4a527c566647e5f1344a2da6ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Impossible (0x1800482000000000000000000000, 0x10053fa8164800000000000000000000000) :=
  checkBlock 9 9 16 0x112919ec5447ad5090215369ac050d999195a83990f2353c3c266893982a4ca1730d42a249690f8ca941b4e214f2d4657226a25a6493e033344c56268b0319ce664042ec4c7145814b1945a12915681c602b54788b1023c8652b50ea503ca9516318e68953aec22a8f848424daad0718aa1a30ae42e86138852c550d8984654a4f23d72894596ad3080a9cb532823d0a8921e5da9c36ad413342c4d1621497a2c4288b44aed4f01053a263280c266a112a710a8b10a1732f45b4e1a137331165a853a6d0a489c442820d22bb216125385391e5d45a24538511b48945ae62a6926623665909a62e491906699ec91906a54382d4b91964697a1dc20b98b845ae4b369d0c2cce605d41a95230a75cacd0b1b828bb054a2caf52ccc931221de464588b52ae42950a14d2242516b312f08534a3dba2cc8f11945a95732105da0d4a17461122b337516102a55ac161648c2950a3c91721047c5cd20933084698516d346e2a09123da62354e7984cc448854a1c93244479272b878056cb4f243ccc8398c6d16061529e424cc2852441c27914a87999268b69ae48b92117c42952b926e4613345a3c41a349b082a05164890ab98a84dad5172e4a709196b33978b585c3c97890ae6168b06941aed4b0108d08f234d62132343917310e61ce5e458a582c063616a8f0ad4991e6b4042056a14a6123aa90ee8b5ca1d0569b75fee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Impossible (0x4018100a2000000000000000000000, 0x10043128164c00000000000000000000000) :=
  checkBlock 7 9 13 0x21a893d4ae41184710734346d18626dd0714383ac250b2128590942ce7134cab40f671848ef8590f092cd63695916cf8290e91093859ea0ef89c2cf53aaa43e61e7788985822522cf0912849b0b828cf3bd0f0e25095a2860b1b226261ba3be270b0893d88d9ed4290c14ba038a6d5b0f264d335826a8434e1e1dea1899ec1230f758770d332a84dd142ad89be50e85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Impossible (0x401810082000000000000000000000, 0x10043128164c20000000000000000000000) :=
  checkBlock 9 8 16 0x43c44c4e93244c8616af28c22e5f0519367228ce2b544870a749356b4c1054ec64ca3ac15f19899bb0b08527846e3a9941839c6d4eff4481e662428856ec4c10b138791eeb2263c8759851f0b0ea2248f8991353bfd5a0eb56c24486124c47aa626ec6cd37fc7415b0f3ca2620d5e224ad3742bd07052451347c2e2e485330ad3d882a9d128a8449c5fed3029ce26e8791c55b098dc4c4e51e7f844a649157c2e1a8b051bd489a2445c1ccef1342e4a44d0e1ccd3061849dd46a14291306ece6421468b488a342a249b0226879299489073898494cb1343946853ba853a1e41e439c4cef0f045e4b2111f132790eeb2260ca8750a7413d0f75890c5424d0e85115868e72589a2d5af90794da260f23fd4e895a81ff1398a428937442b3d3a29c0a12cc264285245133184c922a710a3fe26a1087868b5375fe85a24da10b3d9f34307910ef52430b44d124842b49d9ac4df2738782b4f27324c10af93fe4284810e857cab52587c4c214f20dd4cab413d3a4347fab4f243a9ce61e4488a77fa1689375060e70d214215122163e53bfe271b45845a6491284359cc4263e831120833ba24f990c2c46d120eaa14184ca368906d4193a4ca84e71357bbc454f93890b7a844d46856e8f5069c4ce21f2877aa14474e23adeab5479153d40929ce171348926439d443a7439a3a0e677898770779dce70b2e8698eef9439ea1a6f91ba7c99eff51a1542a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Impossible (0x4001810082000000000000000000000, 0x10043528164c00000000000000000000000) :=
  checkBlock 8 8 15 0x51841a8d231706b5986b6994699050a067a28450c3c9907397bac8b77820d2317039c3c8a9922d665d10587859c2c4bd42eb3384165f3d8d83e4b3829dea184835a132f09128567054c9166d0874791651883236a310e4184497487599bd423bcb3089202b38d90f699ac7588dc0567050a175a8d331d16620425f0b39ace3605d599372f7590b166eb458ef57842e2e7790f1b0399672f2e90eeb1deaf5094603fcef39a64d645c6caf3ac50a8d52dd16634c598599d67794c7139a6469a3d162cc75a2d0ead14e202898290e5187328dd642d233ac42d1e25f1b539b4a3039a028a946898d851a25d71d40843a24a30d34394621ca3459c42bd1246d0b33d1e0d34490e47c3d4e34d46818690d0d343a3d0b3ad5222c8f04d912738d839a244dc8d5e6b123758e645a1ddeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Impossible (0x801810082000000000000000000000, 0x10047528164c00000000000000000000000) :=
  checkBlock 9 8 15 0x8d843c3e4725067c5cca4d8872021326d32843cd61e739191643c398278e73d32a2e26a7048cd6722655e26489c3c22cca9a9331b39a2421c89909c223a8587167c250a0ee8710d44e6a1ee4a7327a898285c285c264a858782853b250735091d0c27921d0b0975826a61758429edc309042c4d0b75be44fc4861e85bae8646d0b598a70659ec85f22cdc31d0a789885c6ce623b1342e4207ba5c4dc30d45ab40dea12661214e44d9f0d3fc4954e56943094e841c35521f27fc4c2b61206559b3cad8584ea9c84acd0e3fe271b45844d161751ea92742270b45d5a1430b4e8a3927170a18988f2ec2d0b097582a64a71117210eb090894ebe55edd0ad1029d26c214b2408539e48744e1a8902054e9d26e46053c5e3623b4d91c350b44c3ce60e229c9d86cc4ad236053cfe728dc4e1a890202869e54e738db3d1610d3691d89a168f26c39839c76361071b0738dc8c25b0b45e731386a255e11347843a6d5a71040c9409e85979031d3c826e471d43c05d6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Impossible (0x1810082000000000000000000000, 0x10047d28164c00000000000000000000000) :=
  checkBlock 8 10 16 0x2d453ab48aaa429e0a0734c94f2334e5e264275a68b56c344250a4e8850081429de664f97840a259e9d09c93cae498930409849332aa47fa76668b11e22e8923d421173ba0a894eabc1093b912a1428850e607399a0612a14ea8e2610aa9089c944da148927a7408f90aa49e8b85be42141231397c5d12508205370121221c9323a57a064aa17c84150319023a4f34e5f131c50289033e7f1321e3aa95a81a68f92c2c908c2464e289c5c0713ca6c8724d0a10b92c3d16b3043a8612142774e822b1349c3c428853ca3d16f95688f089a74754554211ead45c5c56818542871370b45d0ab307126490c2c2271d45a144ea855211b9f81373327a84999792185a156701047844ceea142a049d8b842ce24f20285044e7f092783bcbcdea159c15baeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Impossible (0x401800182000000000000000000000, 0x10043128174c00000000000000000000000) :=
  checkBlock 9 10 18 0x33c9e9182c3c122793981c516875988915f315188b08b3a91aef0a748b943aa0c3bcb3398b345a1c0ad48a1e6a21e21e7b56a45cb3d1ca08a944d689245dea38488a88ca1d526702b50f33218c68b0185159abbc45522e52321234144aa4ea1153cb9489047656475df4144aa54aa37f823433d1a918ba2c073959ed221c28b52b9449433c9e7b48ace0b1b0dd8e86e95a7b0a727a361211d96c544541de2a933a94aa30770ee893754624d1f5795b0943dde1cc1ed2252a2d6620c771063b8e28b038922893aa8d522cc245670f49e4a043e6a8b3895b090a15794a10944a1a752954608d359d53529c6ec350f33ce6043a9d1f7fa2ca32bd0d8abbc1c41cd42389ed2252acc8e8870d68311a294893a8e28b11d3a9ce6ea8dfea98dc4c4582530fa5a45ca28f1510f48acd178982255e8b236e5518468e60af51a267b8ba2c237193ab9449424e1ee715d22b382bac23292a44578838d8af8ac351611b4883ba2d1a737788481b64aeb8c88aa2d5a9172877a3445cde1c5de9122a233157284d5981128d269cc59b94a554c3c1c6322cd521198a9ba714686e9cc245de72c555a1d438a343950d8aab4f21cb330c2394eab352a2d0e21aeb0ff99a2c39909455de3ac2449e8954875aa50d9288bcc4eb4551aaf8988c88f84f879cd667509172abc13c06587accaf22a1a72a44ea0af75a451a52a2e0b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Impossible (0x801800182000000000000000000000, 0x10043528174c00000000000000000000000) :=
  checkBlock 8 9 16 0x46a15171b117858eb03aa1c79242eb24c2c4681b67e870dae1224708c6857fc4c23a89859c2b3458358475126b0ee8b8da26ff51c54234e103cc561670c3d0a1228d75824c14e713da3490a962b1301450f1587810e7b3992689c551a7588744d4b0b11b86b8516ad051c5c43e168b4289322c61109434ba91087116853094607342c2cff50c74ea0849ad4628dcf1b3ac1b55e4590a22eeb8688b21b218ec2d0223c46cd6a329c23a3695a53859468b5291b0b310e368b29dc2e5045e3b1b67894abc0a7a1c750a57c6c0b38ea1636cf84843a3446aa44841432cc854ab327a2c166e552844a944863672c5d528489494a08572a95660892bd06264f45bae1624c8d847e37418aa1b1323a112752941de3f1b45a8dfedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Impossible (0x201800182000000000000000000000, 0x10043d28174c00000000000000000000000) :=
  checkBlock 8 9 17 0x12211f1942839cf3292371936a1a81089a2d02dd2b444dba44e1a8d096a9424e1e14e8552b9dcb0111a06f3da1407b27ce6268d1a60859ccaa413791edd06f428894694f0d4084e6268124a46c3791e85908538d34793c6f40885b4c28e368590b2152b7448842e271757a351607702dc6e9208139c6e162424f19e5e6f5092685045c464870b509bd0a40442b7516a524566045c34dd4080c65da0c0519489d41170129c08db4c9347986821948f4bcb34888f047d0e4e2ce36a7809767a11b909028b0818ca9e1a0d3479266101ce826f59a841bd42816ea1434c216b3509bc59a9d0a0a78da142163687c041a68f30902dd45a95cb05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Impossible (0x1800182000000000000000000000, 0x10043f28174c00000000000000000000000) :=
  checkBlock 9 8 18 0x6984090a8b1b55253c5421516ad08b3d859a45a691814e819e9ec2467ab342805d3dc6e7a85528509ec0ef1b42a5aa570810a5d434f622d670508720a8b1e65a42a96161071703c98d0aa124648d0e419018295a53a4421d225288f24d0a10b47a44938494e14a284a541a14a90ad8a822e6b4390ca124d0a295532333c3c80880a94dd9983862a29d0e6ecf5210a7828f2631ba838da2c8a885294d23d8869dc958dd3ba161208552cc50522a474dd42c240386824d528756e9dc8399a2e36a3043a944289ea1d4b1d48662386020eea311d10d29a8e663581428514e7b3152a1c99a442a4ee3295a938b850c744292f085519271d86a02812b50584836cc454902dd14a1d4853ca0a8f070ccd0b429dc3cab516d37fb94384a572808f8ecc6360858e94b3169b94dd11b21ad30a36ea05cb0929dfe1a6a7011f1942c6dba0dd399a71b53b940a553c3d0a14e9169ace0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Impossible (0x801800286000000000000000000000, 0x10043128174d00000000000000000000000) :=
  checkBlock 9 7 16 0x1427714a6d85c54244e18dc341c491859c226e6ecaceb318990b5389428d19e8aa44e649c243d81d612610e5859f26d4786ec24f91ba132e552c2d1610a7b07b376127ca2cc609e22af944a9c85067bd4b544a64e61fe07767912611ce132b1ba0e70922cee72c2d27211157682361f15494892948abadf21b4729f276872c84da8f06947852d051a7712216a412451e3b8ed3951552a2e161232b0ed48c3486be41227b769157cd0cc63fc11a85769099290f8abe445ccf768997fa1b1b0ee2430f7cbac3b5224482d6828d3b81ecf929a35164cc2ce679089488790ed52a3452a140ba38cfcae2f89e913d8f90e153a24679257c90946dda9139842c240ea79769c27c96a42c845a8eb0f2f9374a70b478750ed2f9cd260b57fc54216914ca3b0d033e5b2586b841e61ef9368a5084c54652d4e28d0da8f0a0a5a5585830a4c8f236125d2142951223a7c92c34c2d1e1c438ad4ed469e4ee115849ec1c6428db74a50979ec0e32f96c367e52b842246e0f7214781c32d44c34ed09138c541e636a527bfc14a79065488e28d8a857109174c3256ec2c0f325908449e62a0792b9ce1e2944f6ebe51713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Impossible (0x1800286000000000000000000000, 0x10043928174d00000000000000000000000) :=
  checkBlock 9 9 16 0x8d08d38bd4e73840eb39c3ccf069974e6933891eed01c4f28d69899029d1333122d3979cf0d7080539f9c61e43c8f08f9fc6e267b06f23e26dd14a8a915296421bb1347c2c226a72884351a5138846c352208d38b4c30c4cf60cf1321c7952bfdda29423689a9b8449bfc2461e7f8ff49a1dea8b01ec9f2f308479e53226e7914eeb10e24a8cc851f0b7682659eeb7a88521c1a650cc62a4d19e264368f2a5458792163b62ad34785a9a50f37046cf2d3479261e5325f1322349903ca2c8790a9666a77fb944c829e1e8b9fe43cdaf5454a5448264e30f458990f54c877469cc1dd1a47884b84dd44ccc1c51a05f36a25332335890c2d154940e68522a90d0e570f24214f1795a461325f13247c9616e52863951507145a9d251126399b9c22e8f7290a0e691264244a68f92925264a786bacf22348b116a70e29303b94ee139c3c212f514a6f29e1e72c8c378f5729da0ed1f9ccee11a7307a9dce29345c2c24cee1eb0f8b849c3dda091c3c866d53bad0e24d1729c126551e53253c3c44867c5d264948550b7422e6d4488ac24ed4692642823612769cc854392529419e8d39a4aed1bcf2770ff76855194524a30d015d0b2139bb515878711131f1bc8f6ea2e26f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Impossible (0x18002c2800000000000000000000, 0x10043128174d04000000000000000000000) :=
  checkBlock 7 9 13 0x11220a89739ff0d0415a70f7a88710d89a34234e214d3da2b0f3fe1a7976882a023b42249ed386c3c99bfdce8b20a41439c5dd62048d94a46c04f57fb94386127f88b0194718a9ba5d459cc528a53c91a08f8c9e5da838d9d607986bb41e4da2951286bfe26ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Impossible (0x18002c2000000000000000000000, 0x10043128174d04800000000000000000000) :=
  checkBlock 9 9 17 0x2a45283ca94996784cce44c8652663646c05fee503c9c51672867a64a908d368f622d9e718690b6ebb44680ff2ea654b2145822d3246bfdca2944854a8711b52a8d52f51013c8a910a242857a8f2a54c91a08d54c3445602e11312fbfd4619e990809015295d16792361611a28c8d7fc650908d3699f0d23a2a44854b0b45b7626ef20a3fc909014cc15161fea554810927c16266ecbc8e851a060b0d046b3e02a97586d3744044060ad346840c6d470d101434dd458294ef0151aa5ce39c3b89939c2c52820612435cf1b399ac83039a02389dd1a7903bc262e0389ce2a8d2651d25b0d29452b76160798aa3423b0d27a2c5f21a837fc4c4c8f5434d64183ae1a389d4a50713a88d80aa63a0a31504c98c81358ef0d7389cbd42a8f3131331b11a0f52c97c818da0dfea377a2421ef541476a0aeb0ef449ea76879414ab0b017cf280c35fe10b90c34dd76810120b94f30b75ccca62a48283b9e46d86952eb0299b47b375161bb0b54bb43b6121daff040b761b1d909c2468465c32d3742061a8ca1f1d0ee8d38889374464e26e9dc6f11d86a2a8c91d6e9da5385bbe262a41e4da679ba1bb0b54bb44c846a1d52f508d8687a9ee36202cf374f585b942f8469333d2028ab84d60ca6d454f20cf8c9e6162050b2170d1c44963286b3c8ea16dd89bbd062a48287fc851623ae12350b54bd41441b642899c61a0e30d242f503ba1e16dd54bb4205ba0a2790f6810f6f50f7017fb95a68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Impossible (0x1800282500000000000000000000, 0x10043128174d44000000000000000000000) :=
  checkBlock 8 8 16 0x2343b88929c4c3751243c214ee69bb419d0a0de8540b74578929b4f60ed46902533b93e261b47598c8b9dc0da9940922428202eb3198433a9cf63bc8c4686e9bcaf85c4c1eb0f9183bc7caf85a0e0a0de3850614d326d0a742932264db1d3b4f2f923a3adf27f8850857c9ee4206f429dc808ed26616794188522a6e83ba148d769ec6f2363c881448793ba0e26ef0da1b476a147b0ee266023fcda0eeef385da833c88b94c3fe468526445c76abe167fa0e0ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Impossible (0x1800282400000000000000000000, 0x10043128174d44100000000000000000000) :=
  checkBlock 9 9 16 0x27317769fe8b2a47687985bbc3fc7fcb5f213245be4a973823aff9e9471b778428679fe6746c5c828f28b265cb0104ccb5f2202a90a9394c6997f88bc14708ed43aa47685190e28ddaa92662e41516ff0654c8993584b552ff51bbe364b41be2ea91dce501bcba43df267a2d230585bd419f01057ce5f31345872a1c82a2cef28d020ed43c2c206162422426f428ca4124a45a0626f9042ce62673c0552dd07fbb4e745883778e73ac46cba4151a75b9412220d323d1d68d7ca2e23b1b77996023fc3950699234871061a6873adf277a45ea08b73c1445be4ef6ea9c518538994e6e90510637423aff2bca73380a0a69b9c476362165d4880774194f0f8d9a65d37642f54580757393d17150ba33dd66e82ea2dcf01046c5dfe85bd5520879c90a34dea14f3922c9912387bd60a2a445837a2d3305969348086f4c80de8140626eb3d445d528726c74438f58b94e8d01be5f3389a3a828309170b0f7139080a6af308aa20c7721c1855e6f54809eaf47c6f8bc8517139c8771ec34e266f0d3899aca342b75f225b2b286282cf12d90a0c4de2ea38d9d70144c0ef0b29879538792165d4583cbfc1dcf30b418f923a1dc20c8eff2ea2c1a45d45a9e26102ff3ad31405471510a2648b1ff1b90875a371751bd4227198588ba1622d0b217cb75de89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Impossible (0x1800283000000000000000000000, 0x10043128174d44400000000000000000000) :=
  checkBlock 9 9 15 0x1fe992244ca8c870914194229896be5460a37ca0d3245a3439c8d8682a9d62a7c82350e11aef51c55ea069c2cf928a330d0d343bd47aa351e24a3fd0a479740912ec56164643be2b0b469f2069c95f27599e4142c4c215f21ce9320c67a34857fa8d42ed08d4383b62aef045e46654c9daff5189334c69a1c6b3b486a024c8ed43a351e0f93fd1a42c5c1f32b7fbb542e512d11687486163ace7808e72260da8f2e921454e546e3b0b0e57588b73c05020e5454bb0b051b9ce530c04f522d1a28c46ce31303bd0a41c85424380ba772ac4c34c933ba1d1f0b3d5da3bc224ca08f38885909b48d43c2c11e4f99833a041a4ee8f21c83928408d48928412f27d0c112cf22ce667354684087130ccc6f0de6711ed30de22e717791e8b0204712aa3a6199917351de2051651845a051f253280a26537a2c1bd16891dc37883339a6a111e6b21ca342c4df2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Impossible (0x41800282000000000000000000000, 0x10043128174d45400000000000000000000) :=
  checkBlock 8 10 14 0x47424a993a8205fe0ea5f8594c496164cb4cda8f0734291e042c265e8bbe4132469ce4633d26ff0857693249b9e560a1cfe36e7039a163a23cda1cd1a7694eeb8c853a348580c14828495df090a6ff414679d6998e88ca0c9323dda14eff0ff41bb44662e76c1441891c953d40be4829fee1023ccb2517df2778937fa0a99368538de811061dee13b853b4c3ae4a550a7269cd031d1fe18c7739bb50a790e73fc1daeb679ce33e0a1da5f7fa4c1d7258e8cf7fa0a7aa64ea1dc1de77928ef33dbb090c69907f9ccc6ed428419d41eaff0dd4090709264aa671ec1261276832c04ef4c909409cd1aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Impossible (0x1800282000000000000000000000, 0x10043168174d45400000000000000000000) :=
  checkBlock 9 9 16 0x57c6423489c165e92b741b60a19c3fce6d30ee7919ea37681ce26ed06d7a87aa0d138486d5383da9e72428734cc151a2430511206741833a4d02699064a0f71782c4ce701ce832708b0985909077419bc3b81ecce849dd06cf34e262260513bb9e131f33d4685047d02558489ca125528c273278bc1485899ce8d6ebe48e88dc7441a34995191907739a146d07f8ff989840baaf30c2cf54191e0778597526131859ea67c6c19ef53dc241dce67942c8432825b313d99f1b3aa4a0912b9ec8f0797c9cd0a464328488e67b8cbfcf943cda2af150cf3ac250f3e425641848cf3ca14ef1307ac24be3b83bc26368988d9cc1ee1244df2774291aa3768730774283ba34e649c2447839bd4ba1418dbb481428216121267776976167cc84968810309d617290eeed8492503b8e6592061285235f3131f2112e711349bb41441dca313205f27383bc6d1376a141ec832c8e68d84a8dbaef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Impossible (0x201880082200000000000000000000, 0x10043128174f00000000000000000000000) :=
  checkBlock 7 8 12 0x34838c5d027322c23b1782a942360a03d93c639a9c61a082cbc9f1745846932202750ea638e9cddeb504688b80c756a76aa420a9d4084249e912644ea04797280c7232fb942a4ea40a3493a752613a11346abe2e8104ec25eaef3b42161224a4ebe4ef465058bb94f6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Impossible (0x201880082000000000000000000000, 0x10043128174f00200000000000000000000) :=
  checkBlock 9 8 18 0x5ac642961e14281498e6f523a0e31d5aaa44b523a18e608531d4c938488510a2a4ee45a9431ad602ef10b7a8a9808264e69156b94132e521224af90f53a94e4cc75ca1126376a14a950842c8c53bd48ec054a3e43da84395da10939c3df29b2955a1daa1076aa4a61cc10a5986913093d54e252f550a741dd2644ab4918a77a842c8d2580a94bb2102b51b84a742249e1124f409dab586804f8ea256a4cc055216b2d22a25f0b5ac2415b234e891cd56b0d7788508533a8525073368771cca72786704fa1bb51548ab49d7cc4c1da77389ca435023e4e50459ecf9389ea8153814e738ba041c4e67710a8b448226168f29c224af89c5c42d1653b954a11353811a4f97c4cf544a04272898988d0a727c4d030d053a348180b956a08d5793b1324c44c84abc85469254ebe4245da4264649b954305053b94ef3983b9c4ef105938205367342a9e1a0733bbe4ef4484d90544c64538459131d778a772c054a42c3be028694c48e0214b0172a2e0e25344e1aa70829cd1608d80c750d77a256a22608582c4d3af929418c7752bbc464da7683d4e9324284ec14a520a52a149991b95422422442b8f64694eed265cb09099728e51ca9984a1a2d490c342165f098e94aef0e50b236a9d2244c1ce2686bb41ccb2a742be55a79 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Impossible (0x801880082000000000000000000000, 0x10043328174f00000000000000000000000) :=
  checkBlock 9 9 18 0x32b753276846bb5121176eb948c9baff0758c876c4dba72c2453815285225664f908385670929c993b4f2376270d4e823eff1ad098988ea3447642234a784a3286bb4f2895a870a4499076c350942933211223b4232917691a4c97c7729dfe97a1b131667293229c8e842cf642ed1217691ae57f8215db2113246b941331d59c5e122431d2661a79568909215ac043c88c97408ebfcf2ed2046eb5539cc2782249f0d4e83ac04895281c5db0d4040e244c249e384ed0ed8c9c4dd08527a261a9d013e32596e91d80a964210b01224f2b345c6c10146ad4999f821a8d1fe819fad62621a990837a84bc9e6b868469ae02b51da375f284854bb44761a76ad45ac267f130375ff1d7682128139c34993b432a2d3a10a23aa9769326b528548a9428f30d08d8ec044c8dd3b6120c71d808474c63abb48d265fe7322d6b1b44841bfc10a63768849ec7ca12896ec4c728224ea17dca4f7688cb9431a32ed08520b761280c6d42a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Impossible (0x80001880082000000000000000000000, 0x10043b28174f00000000000000000000000) :=
  checkBlock 8 9 16 0x5a88d11989a427376aa4076a44f6a131a460917691aad16b0139b9403491a672762e819191913a07739c555a13a77126a1548234ee738dc4dda142a9435c20799891aa13d426692ad08d50c047a8132a59ea14b53d4ce830e65690182d0c406430b14e0851cccea756839a9c7710a9b236031b72c3c40642105232710e6a776a25013740735aa9e02e58da2c1eb175287ac5c1ca8d91ad502458435c27aa04375da8b05f6e81ce5a5f05a91d89c867a8cc6ddaa9448215ba4ebe41133a99ddaa93d4274dd408dd4c8998e83d507172651a1153a90b093b4998db9542a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Impossible (0x2000001880082000000000000000000000, 0x100c3b28174f00000000000000000000000) :=
  checkBlock 8 10 13 0x132b3284132b59a92d116dd2bd4b2108d4888d578b30838bc3c41abc2150659a2d4a21e57a0d6b0511a0b39599c41abd421670f5684d832acd5213226b134151224b214d93d3b276ebe42062e7284ca746b59816a77359cd23024516993e49a092a7662216028b1ad4ab38785a9cd5e45c1ba4140acc8bad4398b541840a7441a95161029d20df2045a049a9d0de1d427a446f20516a559c3c2d4e6116a5040a962eb541abe0af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Impossible (0x1880082000000000000000000000, 0x120c3b28174f00000000000000000000000) :=
  checkBlock 9 9 17 0x1e53a1355a042c5e7a6711ab509952acc9b2841668b5289b2cc14b3d27a850a5a8e61ad531b80b9408556be64243484824a6d27a4492853904ce853da84a58281367356942e508cacd0d909c42d486b94e627566a708945802ecf4b67b42a84a559a1b058dbb429d42528990539764aa13385b415220f6a714f2f4944149a09932a14815399d3a20a4d037c149a850912ea0aa54584853282ad49d0a514aaf1a67a4e91a14b3d82839a9c99097a648da6ad61a8110a2d446922ad2e845c9942a9420d32b535b9409933cbd1d50820ca75099d4a0ad498e72f48889052a64a7979749294e2863b054eace46f503b9ce1e1127328e0a123250a742853a161b0f56819566a90155524c89940a24099329450ab327a740712aaa499448a90f68527542a30734688ba245126405399cbcee4260a51a35422127704ca0a451549e8928d3aaf6e82b4e657c6c4364a2b409a905427b829ba1330d8f84cc361e858d89124a15a91132890f68523215b4b87a6e4f051e32912166b058da74e6b32a4126ad9983753a8910a0e28d24c8aa449d87ab4e62141cd0aa951821546a113a2a54620d5edd92be5db13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Impossible (0x10001800082400000000000000000000, 0x100431281f4f00000000000000000000000) :=
  checkBlock 8 10 17 0x123050a93594382c3cff1da235020db0548c2c40882a04918584ca040cb2f459da8706b4289948c161eb3047c164e20a911a42163a1ad1a4ea049e93a21c8110e9104099cd68591cbe1ea7040aa4d60ff2790e612062682809e994090ea9216161ec1332f35a148722c06b37a048704cbd4d68597c2d6653b740de4688d40c4c89b8473805726bae5e8b265170de468e12053aa789c167a07989c84911332430b9c83ca2e273176853a0491c1445bfc3b50e059c9d3a6f22e5f0b0ed07b4584ea04df05268b310e9d22c85538d70f7a89386b485524c90b0b0114926b54a0a01bd532f99cd48ba65021ec2be2f3990c4dba8909110a57c2e261da85224f224b0b0811b55e18d0b134781db2559a44495da6e80b38b9149a6707b599ba6129e7a7aa150ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Impossible (0x10001800082040000000000000000000, 0x100431281f4f00400000000000000000000) :=
  checkBlock 9 10 16 0x89b841c32f89a2d17121a28798584f07742bfe261e48d86bb44ce2e2024d8582be42550779c87fce51676901204654ccd480a1626dd02be4edd8b9c20e7012442025787b84814588992344e02e14cc1448dd603ba648b82936160e604c9dc9a4f458df05040cbd32769ac8787bd40ee8785a2603b91a43d14aa4293c328da3c8a31e48717c43b74ee1027928c406668729b962e21498c2d0f03897e2622ea321d137f91d3d61f4308bc4e7e57c95daa112786893cfdda1258b9bdd67383790e4f1054490e730202e1298e1449cc878290a039cbc9a6b414877aa04328409e41950a87508857ab94408f538871071829ca7a93c87398409cc20a8e9c49639c4c3d4d28742a2e1ea70dd0554cc147907142912eb1bb1337813289398f645c4c22532395170b0289ccf20f2533d5025f2422048504ca0486f510ae5358f2225d64141450a40b74eb899be5e226ed394f51da72840cbdea6b073538de0a19ce7b01729e448877474890d6f5408809224d194714cc161eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Impossible (0x10001800082000000000000000000000, 0x100431281f4f00440000000000000000000) :=
  checkBlock 8 9 16 0x166a71468d1b45188ec3c8f49415ca73fe864793c1c4ee929e442e4a8991359a1c3fceea342bb423d320479272798d3424c8b25085a3e4a53a64f211798875c264a1cd0f53c747fbb443c99c5c8a43d4e1174949a53914818e885c95da8722e7fa8d0a04d29d0e852651ae5044cbcae1332f102a321d1a08f85a1c2132f2780c6617f9dc8f99844cbe171342b74217254394625f0f4c899468a0a2471047c94ae44847c950e7a87751a8444839a154286a35da43c204e132c7447c04216ed43a841da8550a028d72840acc8d1252649e8f08f92892a3c8932c849292590a1c768858ba5e4c872c5ced43876c7546ff07747912224a1035a24a11de664ccd51a22c51838bfc6f45a240224d655999840d3397fa2c9927a3cca4bc979bc14512ff034a2c9e8f0599132f2791f2742c4dbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Impossible (0x4018000a2000000000000000000000, 0x100531281f4f00000000000000000000000) :=
  checkBlock 7 8 11 0x21c43e2685045cf673c7e2635ab414252a1c4e93254c861ef513209d2963256c3d1645c2b5172189826c3c1ac90c3cc272a950f0b089112e145842a24f53952239c39e1e37a2c7b1253751699121869ea46dc28901c47f0f17ce63da453b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Impossible (0x401800082000000000000000000000, 0x100531281f4f20000000000000000000000) :=
  checkBlock 9 9 16 0xdd9c90a4105538a425d10ae123428816cf21ed0e51234e239c3fd465142c8d44c39cbf2137447d1a3da1611b3175842a3ca3289c512b508d8984ec851344898a348f3cab439c73a8dfe8585d2660a3fe2644d0b3fdba47c1ea73758122e786c15130f53821ef53751f2111385a0a20a85b74a790a254a089a14e30d294868f507ac561e6d02350f0d87a26eb38a9c9907b42e620a37fa1689cc61a1bb39264212e7075859ce41077a58e74c9549e11429e1e4f399c642895a88fbfd0f42c3ad4e92c340a58ebfe861c61b132262330f758f66e8879cd6a053a242247127baea70f7a839c4c792728f08f1e64a38c3e16264448f67144dff2156a2c8680ca914ec354e14a85047bad3321244878478bf3702ea3e368ba9dd607722e4b21246162124e97c9bc5517484244bf0d7f9e55a43c428a78791917e36eb04655e8f24e4221417c9f251dd0f0b22a21c3c90e5f8d8479e43ca1c14b1d26a16661465f49bfd42e50917588e92186ad4e210e71184439253694b21021cef412890b38bfdba46c296424391b0f12135bfd0b7a852c6448c3446447ad61a0875282ac351f4f47dbb2144c44d6a11b2ad05ba1041218d904d685a963244c9cc8491042caab51d64248b9ce12361aff038c84878791a7fa16f544821ceb2107173842a3c918984d10a8f44d0f0b1260c2778a9ea0eb2111348c6446bd51222e8508544c542350ef56ebfd42a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Impossible (0x4001800082000000000000000000000, 0x100535281f4f00000000000000000000000) :=
  checkBlock 9 9 15 0x40a2d12112771122254e815ac34a508929d020d639a9d014c901202991164c94e8126835a1445a443dc944489d4090a48a9d4ab313a14e23aa740ad61a24f2f04c90e5f0f06f9788b4bca787a7566eb2362a4e591844891a054e9d02d6568f35aa41b56a22cb5528489ec8b2155a08548902a553942e59780e28b2a5129d035aa454c551e4ead4265ca1c453a2516ad040b954e54a964214f0d82b840854c8429bd4a45ace6a9588f0459cd5a22c9959a44817282d49916a8d47aa45a837532a52d5022755ae50409bd3a37440881429bd3272accd60ee8f06f4783ad028f5aaa41ba815a90a4890950b948b02c9d5164254206d549bc48848cbc9a6ea2d4ab343881022444bad028f38ad4910369cd224090f1dd160e67713587c04914c82653a6f10e9122d4ab382c2c23e20b399094a85a7451aa5121c24689390974e556856a24a50a5374d6a907356885a3ca152a0215a6b28dbae54c88294a89112a910207147c2d0e51846a260b0d0816ea021ba9956b956aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Impossible (0x201800082000000000000000000000, 0x100575281f4f00000000000000000000000) :=
  checkBlock 8 9 13 0x46e1f1d234089ca4f2a786ad48e9135989972ab4485ca09990b961e51a2614727099a3d53135ac045980da794cc951972846a256a0734cc841223cc9532e510f4cacd5a142e52cc2a5ba474994ec8486c4e030b073898379cd1686842cfc8686f6ea37170738790d37b9442a2d4e2170f046522532f880c2ca7879cc29ce68b10a449011c4893c9bd6645c3c922b323c22dca0dee522d4e08537a0566dd089a8caf21697a2e2e1168113b1959a254a49429c4ec6502890ee0ea91c6d1210a8f1128d29ce21cf0f2720b27509e8947c2c1ce469c4a639d12a740c345392742c4392785c6c23c8d93a36a780b956b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Impossible (0x1800082000000000000000000000, 0x100577281f4f00000000000000000000000) :=
  checkBlock 9 10 15 0x7311399a161a9d4483d8429c5132f5696a8b01cd3a89459325aaa41ed3a20a8f285c28b8b508791e8d43932a14142460ab38588b07b4095227e7b80ad4992942647721d5245840c7454902875ab7421c791de66499c242449a8dba4c82750f3310a4e8c2425468d3846ea6602a106b8484be6e4be12791163ca94e108b52c8662122e11e61aad7fb94235424853949443d66e54e85f15f1510d8aa9c77024f0d40ce66a895a88909944ad49d0e111a70926ad4588d262ad22444a056b0d11511b0d2956a1c21d54a8b052cc5018a88186ad51250aa410146cc56a528529e480c24995085f12f9bc541c28b2d6530d56b95fe0e123e1cc4f53c3c2170129c9f2145a24e5049616713849e0ee8b11f70a240ae7344835a14879ccef014c887a142063e1225d20513879cc1c49e8b53acc224a78c8a722c1c24f458d689599caa507b389ca102a786802fa74e236a06b30d44ad60ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Impossible (0x200004001810006000000000000000000000, 0x10043128160080000000000000000000000) :=
  checkBlock 9 10 18 0x12733c352b10d49d120ed86a2f271fed34aa8c21d3e03acae7318cf244c9c1d6599ccf22170d2cd12d34aad407359a1a7b3fe1610b86a2e5f62a2c7fa1642c93b4cf20d34a9bc6b21649da6319e4939a6a34490e45b1c8591942e1a1ee890dab5031c5442e1a735a90d699e416a874949a5fa153e34c7bc2c4397f251165f37404cb4cde2f9e4f72fe172759842c7694ed3449e43a9123ca2c134f213e9b4397e856394412aa339a4e2645a8734385742a7c53893c5cef5a8ff5190a9591884c5c91a16ef758951de85a2ca30ff51936c76e84f9deed09aa9e2e16b27859f68914628e2e45d0b77bac42dde254a363b76a20e6a728c0be87b14f30d1fe4bd0f8687f98c14f27979cc3fcbe5fa8d0b8ba5421ca60bf28c94e60c69510a4350e14e6d17c7b4a9cd6a022ca54e7318d1612b0d6988a9e4435da18b0d5aa1c8b21422c62c5dfe21442cd5f686a25469f08b8a90b06d22d3e4dccca612b0b3fda631835bec27e8669bfd46c7989c44d438bdc1f6739aafc4d50e5facc1bd0eef428f73ec7b9ff2b0bf85acc3885f9b4319c58a85c5c2ce5e7bbbd161fe710f736a244650b8aa2c2964a34dde3dca36e8439471717f0b3a8a544a158ea125e1467b11f317f9251337b8715192aff42d3e2241ec8939a2e1a04f9cdeeed2547fad425a2dde027d2ab53d9130b59b8407b17ce22331563a1d46146c72cc76a1202a9bc7253073289c692073598f653091beca27123e6a9f04d3d9090e3173bdd642c1be1639c94319ac6959a550ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Impossible (0x200004011800006000000000000000000000, 0x10043128170080000000000000000000000) :=
  checkBlock 8 7 13 0x1ee4272a541326f23dca4fc2c19d2a0f695265caff07b9cca37d8a3868869fefb72858a148f1293da8e6203da461e0f725255f6e54364603dc8d230b59afc13a4d728850e2894f844a7d322844ce1e5f0717da167b02ec3cfb278a142a2427a951601c642ff98a7c4f83bc8d1a1ed32e51feef5ab141628d38848a1c2b753879ff214590d0d347c2c235f65a916051c851245cccbeff7283bac4a50b57fa8ddebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Impossible (0x200004401800006000000000000000000000, 0x10043138170080000000000000000000000) :=
  checkBlock 8 7 14 0x9575c3477810a7775c354622aef0672291a47d0f27dd70d4a52a7103d9c47fa1e899c827c7b38a54879fe8939c84234e24343fe2e870ff989bb21458519a68f058a34f64854b0f21669bfd2a0b279254a309b9c52a5894715079908914a946a51298487b58a4251b75debb10d3dcb2538d342d2a0c6699e4434f22cdee514483fe32699447f9767ba9428dde3fda613b199c81ee32779450a8990893a7c69bfc23ea32b90b22efb3fc7fb4e627b0699eca20a31f3ec34e162162e9f045a15f669bfe6289086ccd0e3bcff51c544d87f90af79992a31894a55a647cef05f46bfd46dd388869e4b31762125d2eca56ea542166b2891a3750a2166b1ed66f72760dd9a9edfe8ba8d2213f0b09f7d87da448d3187fbed467b08ccce1a4ac542329d4290e4aacd62c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Impossible (0x200004001800006000000000000000000000, 0x10043538170080000000000000000000000) :=
  checkBlock 9 10 17 0x254092bde6a4342a7d170874881ef359299ceb2550ab305f94d0a9389f09f42cce2a0bf48c9d1511786a1566c72321dc8f298954c8de0994a9ecc798899b1c95394ef8a81bd1ee53bdba1330d91aec47642485de1162640f671234e651bed3f351ba4c84aac4e6518589cca32166a1469f0439c4ea8b46c5c1bb339a898c5d62e55f82d6629087b4c942730752863a8505a94e5198844c8532e50995391f699465abbd8a17e236673542c14691484b10399ec9938a366a69a546989a9351a07b528996998cc5909420993da3562e5132052c84de99698b551962ef5d81c4a545d16162717d94c3763a47448b74fb52822e8b388bf5092329294b18a8539bb31284485361bb2f31a948d2c50a17f0b3147d98a635dccc4483148d27d2cd60c54490e4692b2d5d84f9c4a10a14694a85458c5089389bb3308938aedf6a3042a465e90b4d8eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Impossible (0x200008401800006000000000000000000000, 0x10047128160080000000000000000000000) :=
  checkBlock 9 9 19 0x23aef89a3c9d0c23850a77086a14860cedd51a5428e1a9f01c4ea5093c1c65291a58ce0752453a573990a16a89214ee0e6771231926e1e08587cd4ef464b586acc046a95c3294aa328e9311230b4648791e3ed3eeb33e1a2548d27c45c6467c345196a869631d7788c9de85a4444b8475ac5cab908f679ba12144a748f0a14391e852880fb42cc5c2759bb1342ca723285c340de6194a42ef458779c27b33ca30850e69910a4cb3dc219f318699ceb4a838838a8d127796b5921acf12185bad3e21c3da7c950951c50b33a2c224c242ad566c90599bb513884facd235881c536517082169b32acc893ae1a13e71246e129632374fb27c23dba7594c464f323119529ba75c4c8ca16708eb4f936731130eea58793eb39081e4aa464dd85c8414f133da161f6eb4f96671027cf673a688c8cb1352966e1458ef1df2344c3bd6675c3406f4d8e30f3dca4043ace1e6723e16378eb3741cd0eb358ccc42d4a465ba7591f43c9b3bce610b193bc4d632dd3ae263bd665748af45389192a3243dde10b43c3c06148944f645bbd663944da947da8c7787793c8787992b310e1bc8948842dfe6f1dd1642c8cbfd0f9182453638c3c1629d244f6ef59838bfc43bbd465123e09121ce24dacd23878376573542d197f99e722630b464859fedd09114eff4642c49192a32ef28c8c232ff21aef28a8c8585101eccb25269195299c770244b132c949a8787acd0ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Impossible (0x200008001800006000000000000000000000, 0x10047528160080000000000000000000000) :=
  checkBlock 9 8 15 0xb30c9598cf17a85998ef162b331c11eb942af64a5ac2c31d4e5abfc4c5921de8d678c95989f16691afc28c29626b34896a4fb3e4a14a61224494f644a7d8a11352bed2324652c944950f3792524b233bc77a95f659a445c81ed1e7fc4d4a44d668b5e8bd02649b4991bbc3251617f255997a16ab348ddf0b05ac85166797a09aa657e8b2d567138eb8410ac726abd2664a48c5eb150b44dfe21e9910a9b0992d616ef679250e70f087cd626fb09967a743ece6a3087b3e4a4c443d9f2532a1459ad5c21ba8b091bbce691089ad51acf0a5998cf19f252d42fd66494b52759e52ca6269188b246b931492b3cb5858ef1dea5246bf2d428d1242ae4c57db8632e5131929320de858788d5f82ccef9ba156a2c42d642ef49c4585fa2c43e2677c8512c56485ea2445baccf13e0bd3bbac589bca685075a7d7a37826d3ab1678ef1de8b27d92730671dd7e092a1563352659e0915f9df2522d7a2545fa2c9f64ace170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Impossible (0x200020401800006010000000000000000000, 0x1004f128160080000000000000000000000) :=
  checkBlock 6 8 13 0x4340e2613387b234e139a549f03d99c3d9cd2a1cc4ab84ef1211ce6a23c4abfdc2779ed1613a7b0793da2ceb4fb24b101ece29d909224a90d09186ac49593b1c638ef1bce75282aa3446a3d9ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Impossible (0x200200020401800006000000000000000000000, 0x1004f128160080010000000000000000000) :=
  checkBlock 8 7 14 0x23452a2a3ae1a951221cea38c962225c2e508ad0d462c5d69f089869fe10f2acd46e9d69b3852a08a9c686a30739abad3ec90e78a90f3fce67590f13e733fce7064c4c6e9c66a4fe33154581be467f9147fb9c14a63448a57093e8b21e7f93e7321a18c31a6d3eeb42af4435192551211aff1bd4a6e86f10e9f12a468e24893e58bfe2a1bd0f3fc9f2c4234f2358915893e630714f84a9cb157fa8d0ac70a39f870c85fe2330d2f4509bc44e328f3fe2a26b156e8e10c7488c66f39c8d1ca90bfd4abb11a0e28d5d839c84b54f870839b849f42b241ce77234ce4347739ad48683898cee47aed2acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Impossible (0x200020401800006000000000080000000000, 0x20001004f128160080010000000000000000000) :=
  checkBlock 8 7 17 0x79053a24e721046cc5213183891b3105d388a777c84e670a542850a4e90e22f2726c2d5de5190a4dc848688bcc513399d6519c43888f7584d9cd3ab107348cf60779ce4a852759ee14a8ef0e28506b4aa8c3890e3c89ac552aeb4f839a9c9f01cd4f2151cab190898988f4ab85173bd16c90953186314f0f1369f758154f670826d4f2175c3c89bbc389623ca7ce60953199c24a9b3ae1e779cd220914793f4739c0e721539220e65294447a46271909542825512851ce8ee145af40a74494b0f0e29f3bcc612a6f27c1226f1edde4fa9e4612a9f51b1c235ca6385ea1c7707943a9c89a2c489bc2554689a3c73bbe2a0bd8c9c30f0774a8f2ef528254e222a9546cfc2f4aa8f048ac62e11e48c962690bbdba2344888f9081e4a67789bbc52863388f23bd1e2441e49e8a922710e28d22a4862e48a6eef39a559ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Impossible (0x200020401800006000000000000000000000, 0x20001004f128160080010000000080000000000) :=
  checkBlock 9 8 18 0x1bc87458550852a8f211f1348af48aae4c708f75ac4c61427b0f69f2c443962b90794f9babd39847a1f533fc224de439ccc7063ac5fe122c777c8c875b0de3fd1647838a1c952c4e14f89f0b14f9cc4a86ea449f3888970a2d7a0e34313a4891ab12558f47038a2e4258864a562a08a9c516bd2e62607fbbcaa7b0e29f2c4224a21ec75a7ce258af42c61eb939a9c0a73d9e5de08575c853e0e2275c2c90559092170ad52acf08b90877588b10cf468552952a770a590838a9d2a8b3182c522439bc951dc8d91848b3c5e8679dc8f1bddf411c2295ca8d89aec44c953981e4e68744d166e8ef122e52548f27cdd5181ed164fcd4276627099e9564810e1e7b0879ece670a2d7a1c49107b51a544fc9d8e1ba8b045915de70d04255bae75d863a44cf0bb6789f5e89f33e6a71031cc6a72ee861acbb51c9c2c5923757667bbc779ca8b8850718b9cce15e98e3bce152838936bd2e5d61766367c3c758dd5d99214f0f23c2ed4ae10dd5dbbd7a67c4e4a031a9d173f1922154a0c953cd5130f06f44b3c5e83cbbd4a2edc20a54d9c30f23c3252acf928ef6ed045184e92ae129d164d81ba954e9cdde09b37c3d175e943246ef1de85639ec12ac97f97a0ef6497b17449d62d59e9f90813ebd42cd422e7322cf61cca32d4bd4498eef0efa99461213dbbe46430428a363851c9d727b17aeba881bd8e649eceb2e562225c3471461629f385721cd7a639ac48aec5d8c92d4bb4a839ad4c94fb3e1a41 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Impossible (0x200020011800006000000000000000000000, 0x1004f528160080000000000000000000000) :=
  checkBlock 9 8 15 0x97810e6d5da3c7b10b0f9a90f52d4d2308b89839a244aa8c855f844a74856296a43c25aa5226668b10aa32d5721326d0b942932a513196a2576ff04ce4b3f1732f9a8bb7f85c98b212fc3d99e73112a34f819e736492d5dc95de12339c953529498a2c2c4a25fa26136713385fc4cb945851e7f350cea513f5fc8e4a85043a4691368853151209143c4cef52aed7a09097e679a9b4a318a5d8912157f2317610f539a8f6097aeea735988bb52c4c0a33bcfd76ef06936822d1e51cd51291843aeca30ce8552ae5cb191ce28c15d0ac93d97621494bbd9e9188b1de85077a473542842b2445b9d233dc94bb5e821d0a8b48c0d6a313542a2e7e7b226146ff2edde10ebb077a7d0a1de775dd0c2f626bf9aa258a1232306742916c52d43984ac8d0a45afc338469cd224584be273f27cff3bd8a146e71471322c48e4a955f9ecbb06f5d98a23250cf6262449aa7ac50c53b8debb7792a8972c2444c99afcb94287788747845c4d7f53122b139d7639844cce5fa1421572a31ccf6122bf3bc172bf42a2c968716283db9d7e2e992a309139ea6bb44827d62254735fa141dd1ebb6785dc4c44cde13ec9518771226f3bcbf5da247b17a13f4cccf33cd50a44c4298abd5dc3c17f334485c97e390579a9ec8942821e26bf17e3b91e895da2e5e1335e99e2557e8527467a5e2f437bbc37b3cc6730779dd8a24b3f5f992a3242a889133e4a5caee470d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Impossible (0x200020001800006000000000000000000000, 0x1004f538160080000000000000000000000) :=
  checkBlock 9 8 19 0xeb86862b941de8f58aec3158e35c8e2a5302ec912bd05de7597e48c53bbcbb8683751a21ddf15729cc0bd42cd68651852c4c4396248b1c58af4bb0bd489425d8254e2c7589b450853977354697ac58a8a310e0a3246673521c9546b1cb52c408b9ac4e6258af4519296396a1228d3bd7b096e8428858994ea508b53aecb52e414ebb4490abd0a763a6c51842c8ca76396a07389a64a32c576ef13e1129f5e8f6c522651848c4c89afcb129c52aec22677639622557e18ea5374bd2fe6b334689112a43b1cb14d853a94b12ec5e8bb589b5de2858b151122858a5a9765f9ba29c1a642bb31d320794f91aa7244b93bd7a31c51bbc9b58c25caff090c8e1a212bd0bd456129f3bc4c447c9d3f177584a963171628bbfc4853604aa6e7b437fc25bac922a2fc42ac49986845647358b808fa1aed63176e842532b54a43750d4e92a42b24428c93994e4f8ee1cc39a470d8bbac45cc60b18b84aa94ae6344cee0ff8987fc4d6253478244ba8d12a993fce6bb77b3c8984359e634a84cb14bf7289ac544718d0d053438871751e14d7e529fe915e85882d51acf89886ac53f3545c0bf42a3c875898a4c94ae508727831c2499a7d2f04251a539aafd0abd7584f9cb3302fce2eb4693252b14294234c30904acd4c70d4293d17f190e2c5053bfe6a62c4e2abd4583c98c3bd1219edd3bd1a454dd021562a1255de86b3cc6770425ba95318bd979157f9de5fa2c875d8dd1de4fac4a508d4a843a35ca7f9debb09f2264ab950d46afd46e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Impossible (0x200080401800006010000000000000000000, 0x1006f128160080000000000000000000000) :=
  checkBlock 7 7 13 0x469cc3da5423dde1ba5d3b8234e6891ed2a4fb4c385160e13bce68b1169f5a8484f25acf4cf07b39a7d0b4ab24b11623be422944d9ec23e4f3da749169845c84959cb1c69843cf652c85160b19ac8d8e3841eda6ef29c69c4dca0f6469c416267989df09033b4c713bcf685c852abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Impossible (0x200080401800006000000000000000000000, 0x1006f128160080010000000000000000000) :=
  checkBlock 9 8 19 0x69873a1e2a679bb350b94f81c6868734c245a691ac58f19071439096496a1213c90ec910ebd399620ee2456343639761216496a5e9e4244f64d8eeb169bbc385193d88f94eb933c46642c9079458de10a489441e4be27a2cf6bb77816acf70ca5217297b13064b841e473a19925dbbd3f4a82e5c32b1223cbbdca0dd45cd469851a44619ab1c699461de915c99e3bce164851cace61ded35da543c86b488255a6795d99e052a2cbba0bbce15cb94f608f77a8c3bda6bb7397a0e13da8c34c731ed2ac90a7988f6c72f53e34c8fb1ccf18e45b248fa7d0b0225929570822dde69aed4a12ad3384458674ab2434ccec73d864c5d3f3d072b4cf60a764a5469b1c69a7d0b91cc64217a63cd43757a63d0c16a9f31cbe09f5a98e5d97d2a6eb4c708432626ea9e8619f35385472b2861a6c933cbd9098f1f039b24a3a19766384ab25a60e75ab4ca0ae4c74485aa8d9e18e64a54bd6ebbe124113e7385052acf294dd958e10bb46b94bd89822e952f5a73f394a09ba58c7c738d372c4e2a1179ecc431cb9448bb679632b063cad179eb76122ec4d9c2cf224d317a215624fc8e433324242d925c8234be16b2129d933110e2633551ae53e2341a685918f264852c2c28e6a8d2743cb4cbe1634353821546616ecc58e8980e6a35aa242ee262ed463cae42342357667a8c8a6498428d76a109d639465dac4518a367842b264669c85df1d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Impossible (0x200080041800006000000000000000000000, 0x1006f528160080000000000000000000000) :=
  checkBlock 9 9 14 0x14f3504aaee2ed322e458d35c94ebd05dc5da6b1027d132d9984da556ae10bd349622541cd2a4588b96ccc968b95aa8dc22f49962cac2c5c22eda66283dcd44a895264bb3db856b130284f6736288942ca76399e224208d2d344d76146b90a3a0aec678cf5197645ad5c209991b1cd32ec51b3d6242c079449bda651916bb29ccf52bbc314f20dd1ccc3435f94622ebf9a853b1462a8d0e021d625088b6ecd51a2858a69cce26055a48d341244185162870b29d8e6999e147415da94bd1a621e2e53ac5df1510e29d766796a0793097d8a0e68b061a0a841cf499aa4494b74955f828d9e6397ca7095245725db4c9b58839cb136c3c23da6b93757a18eb118c3748d4588d2c4e14298e19f415dccc448b15e843dc2895f8bd6e98a730e15f8e6225763852a5c9baa395858b1c33d7633d6a6e97a731621125f23d175da8c5d8c7142bb4c97a58b4ddf09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Impossible (0x200080001800006000000000000000000000, 0x1006f568160080000000000000000000000) :=
  checkBlock 8 9 23 0x31c11f52ae54689a2cb10bd39a9cb50529e4a311328d4ac7a485d8d33794e7914a11328c792c9d48913e8da4a2d725a863a1c63c4c2d57667a8e3a0f2b56288e9d46398a8d08b3cc2c953085dc5c2ec8b5c98e17651c5d8a8d1761e49521d4ebd2d4e20c6a717c21d135c98e51a2c51837a1d8e67a94bd4881bd4a3ad0469a2651aeccf31542048c8ca737b1c91a8cd358c54469ba0876ea15925a8255174163890ad4234234f243a247ba0b144bc956e99ec92f4e62c411a5f5ab3cc73141625f23e828baed46214bb1354858a8909538851a34bb5097a4a563150266831f9ea5edd69c245e89508d51afcb1314227415a94eef012a634fb4c31a9c2241c63e919aa2e66bd8a9190a75d972ef37442885cc6661dc44ae458bbda6bd84b9c0bb45c84ef090a1d16779b56a6285dbbc17d462eca377a465eb1612e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Impossible (0x201000a01800006000000000000000000000, 0x100ef128160080000000000000000000000) :=
  checkBlock 6 6 11 0x851224dcf253858a1616bd1152156a2142151e4fa8d1358b3c8b89ac2d1616a8722c3cc5c1853f0b33ce623c24a9f309e49521c3150ea12c50ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Impossible (0x201000801800006000000000000000000000, 0x100ef328160080000000000000000000000) :=
  checkBlock 9 8 20 0x3dd05a6e733c69858d0487cf5765c81dc91a0a55ba27ad344dce598122e5484f2599cd1367a16ed0e19e84aa7a7b699378583ca159ec903caf512678ed03cb9d1259b4ccf0cf5aa8e4e1da85d0423d9e5eb9e2a224cf062d05c22d59e45c4c225ced31da1d59e73a8d7634c90962b319222c4351f44992c52ccb52f401ed465f2eb146f44aee5ee1087aeca3039a5652b33dbb422abb324e60614598ec959c2c22448af4b1698112793b922d328d76e706d6482363a893856a48827cea8f1ec0e69f38ad5462248d11a4898c8f0e54691e775db3c4b5910e5898e21f35166c97085d90ab128c0572eaee1f3f03cb4d7a5196a63a2410a734facc0e73d4aa26dd768894544882ee2a5d58cd42c50f5c9664d463972892c463ace6e6ebb410a9f3998e11f216e962c98584884391e8fa8dda58ae409544a166a048bb6828969af44d63a728e5494142a39fcd4488914a946ed3d9babb73d0c28dce76804a9e67b4376c3c3cb9c3bb4ca35d825576d35e8e70a37691ab902ea8e3a22d4ebb31406f489e4e669af5120bd3daec5d8915e96a7339c1427b73a8c162bd3b4f23b54e22458a8576d38a821d0ac911e242ed31aec14390aecbd76827b214aa2c85649cc12a775d94ed36e813eb142922bd038ad4e64342ba5487459a6c9598ed137504f2b5132b3324978e75882ea349139aec4684697c5da3d6a10a8f0f29f58a8d9f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Impossible (0x204000801800006000000000000000000000, 0x110ef128160080000000000000000000000) :=
  checkBlock 9 8 18 0xe6b56798a348e74c84292b2503ca24b34288d25577175e82cc2ce1e45da69522ea3acce5da22c792d433d2aed0875a89585cb42cd1669c5d921139ab9c09a9cd6a9567a647382cd2a852ee2e17673176e753af40c75197a8528869946c70a345ae44c92abb3d895598176e78ba551367bb6a271042c8c1472342976b58e80bb72b4cb33d99f3b42c2cc2b94f232470b63869ced7616b232ed1967945da16661079768639ed4e34d6b2308b59c2c0b544984cf5988969ce45a829da6792d6461668b85844a2691a759e7364c845d84595491b94950e748cf64490515042d0e7b598729e64651b1c255139d9ce232578aaedda22ae748c0f2bb399a659c5c0a33548cf659859a1e728cbb57a9104de46c785895678859e4cf648bb4c89131d4e34c2ee260919fceda6519ec1953ab3768b313791a444eb24bd39c48d0acf059b1e1667a6434dce6798ea70bb8988d0be9126da65185db9e2a2141ee4e244a329d0a1468590b1cc92e42bc664619226472a458e7b21d66ed2880f28f2ea46cf2ccb932464b4c455a65191e67aee2e0b334e2ebd03acde2e53b3dd6b1166123489ec45946c52cc51b3c96aec59b264a1668b0cf898e6bb4c8b31353dc3c2cd1639b24898735e9662759251842946736789ac4c46b3ca35d945dae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Impossible (0x200000801800006000000000000000000000, 0x150ef128160080000000000000000000000) :=
  checkBlock 8 9 16 0xeb31c3acdd30a2c449321baed29516bb052c85ca49521769e470887a2d725e852bb58e870ed3b8428778acd49b9baed47843c558e75ac4464245ba67aecc758823d928b31c4c916bb0bb769e42d5c22f62a649214541de422462a6eaedda951154883959e8a91576aecc73b8eb4793eb1a198c10ebd2e5da3788aad50f75848c54122875e89bc55632526443d0e4543953a1ca6f21d232558a428c809d2f9ec7758c7686ed63c8c19eb522e320dd5d9928b9085aa34910b546b944faf4c908a8915e99341928c990a6eed3c88ea349123ac510f2987976af50e17616a8d8a9c2cf2f4c92461734117a918a86eaee42ed4a9cc4389509172a1ce621479014aa12e9bcc28b3ad922442462a790e172a559e00c24cc95ca5f3d81564ae537ac44581ed15a195c309bd2a0e54890a7b5884890a7b43bb58eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Impossible (0x202000401800006000000000000000000000, 0x100ef928160080000000000000000000000) :=
  checkBlock 9 8 16 0x1313bc3422d725db9492af42828c94e1e69b1c2630d39445af4e6435a663a7c459ca13ee55e90d1232ce6a245cb0f0e29f63823d6a770713da7cbd09f2981c53e879ecdd399768b5ca1c112b34c91e03ca7c857588559c9445b7423dba34c3cbad234f88b21566616489f0891c53e8b23c2961e1e53e4788f6ea157a09d22cae4c9dc34cf2612146483895e321665d4e421672a592c3c4968605521512618fa2e9f63863a6452a2c8707769a3d77211722646eaf4b93b966435210dd30af4c933819cc2b36385ca4672890af4c9758504ce9159c950987893b241856693b1c648919848bae429642bb3264a84c3cbe030acccf311671f43c87ae40d38b906629090d70b242ce7291b1cde1d416a41648e716a8b5c98cbb10d5a830882b5244c65d85d984eed34787b1668a925434f6c90f2bd1315c839a473148592eb098bac891ecf21313990b5308bcc4f24cc9d920791dc7398bac7b5a8c906342ad566d30f20f28b9eda6c74fa541ce2e0e7257280e26f4a84749a38a4e734fa148f64818e3e1451e2547122ed33ad3e850dd30818e4659c9519878b34383962a6747a457a1dc0ee953dc3c5f01de2ae50f6bd374a68f5d84c5a67b0913d90eb3042a3b2392a320e53da449d59c3c05f4ca74f64384142a7d8eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Impossible (0x200000401800006000000000000000000000, 0x120ef928160080000000000000000000000) :=
  checkBlock 9 10 19 0xb32f40d6c9339725e8bd44842b256735176939922f5ba8f1bc49ce1648e15ec7c435920b54552a5e9cb2722b1934cf6242b56e858b84d35985ec8416add90a6a72a2a8fa1d1c1ec709428d119909c2b572848b8416a709ee7e6759b3c8b88505eb4d2a5c98f1f03caf4e663ca4539722c61b35029caebd428a705ed0e6b13465773f257170679fc8cf621472a2eb923223dc269a468baf4c74484aa144a8389cd6a0b138a26a11629542b2489869a15171930d4aaf4c759838aecb90e139b9413685264b590821a85264cf3589acd9f0f08972842a7ce211e8904fc5e1a7169839626671224a88bc9d126ea8d725884a848a54b9519ecdd099255ca5f1a70f05f72b3d7634c69a251337423edd4a84ab4d3e610434f644c4d1e43a44b15eb9c2557a02f66b13729ed22255131139ab24b32f51612a324b92f50d9aa468bc3d1f04c57a796984aa2f31648254c33d2c5729f09b4f9cacf3990d11764972a30e567a3f13072a45726997ab18a886a1e710dd90823c92b14a82548a5899d66232714fb243252a4f886c3d360b12467b0f27da6bd0a35ab3d0aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Impossible (0x200000001800006000000000000000000000, 0x100efd28160080000000000000000000000) :=
  checkBlock 8 8 14 0x22e59c54e5071428215cab15c851916234b14fcd41173546b957ee710a5a82c4c6852827326d3e39c020a44e629d0b319aa16b12d5cacf022cc21234294d624f27d1a43c9f6982e4959acc41e6469f47c4584fc8cf2bf8584aa7c92a4429c9f2fe6a8b02451b35458952c5a715053994d229c4f94e7925429afcc210b87cd52227d628573af45e92501e66725476429ac2d174589f2168b1ec9510b45af46e82f9ba8b2561667a3b211bb17398712c416335314d398c5cbd8a8186168b0a19289fcc4e29f24a1624a97e6712131a7e16b31234daf414f8a9c4dd98c5d0ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Impossible (0x4000004001810006000000000000000000000, 0x210043128160080000000000000000000000) :=
  checkBlock 9 8 17 0x1a709051916a104b66250a8e4f1708fcc4ef388919c4ef50c25f2eb142073378ee8525d6226b1701dd624a99d09428a12c536b338423e794292eef91849cbc0d2631e4e29511748ce250bbc8b85fa1542b3758639431d3841df23388a570a55a70f0399eca533e1e8486ea8c8b1163accf84cd53e37407139a159e52c3ca32324bca34f898c9d2aeb8b81e69aa324c28cbf50827d467958c549981e65e717592f4583c9c42549323e9b2751c25f20e6870e695058c55da52c3ca322e8a8a3458f284a7c43cf622df2bf63bec4c867a12ef4b9666381c4ea77458384eeb327cc7358093a5c8b69accb2069cbce6596388b25c23c97a5945f3310c74b93e458971a69f31c8b2c81364e9727c8b7c9c4f20fb45a4ef945c1e5a639b1c638f68a99e1dd2e1d70922a670e698ad40ef5ab3c8684a5cd322cc6264639dcb53ec22df263cc4f271085698e64588b5987777b852a0a159884a7dd60a69f63a146388aca4e23c8ea12a7942a2d7e1664a9bccf0513b8a6114e29f03d99e63398730ce9524d6677c3c7c83da2a554f96622a16566734ab1c292f93c92a08f31be43ca7c3cb1e6606f2c89b7c9e56649875047cce12951f279214ee10a9f1093a92a42be4ef67a5d630b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Impossible (0x4000004001880006000000000000000000000, 0x210043128170080000000000000000000000) :=
  checkBlock 8 8 17 0x8ba5a09970936911c28572c3cef04f9ccf60de45c2e8de63729234a9cd2225422e734ac3c4f891a7dee879447ba850a1227306ea449d7292a77974091708e6f9999bc4a94b7789106b31a15cb234bc2c8b8214e69f7b896cac4287b215ee9f21684be52efb10a091cace54ac3c3bd0a18c48dca779a52b0b708729cc379ec384da8f4cad4058c5df6730a170b961e050c2d0a9f395ee518285da4ca7c0e2ed8a89185be4e575afc2452a0cf41095429bd6212a9d17e2fd420e6950cea1589368501761663398f61cd32529da91879de07b42a6c466470912a142b142891a652252c2deeb310945dd63ec244c66f0c6bf8585abec16a717dc5c76a5b0f12248c4ccb5625a833ac49a9cca58b9f30b4a92b096a54aa51c5c4b4b54ac2c2c496be656246170977845df2eb039a54a10d218d424792a8558c2dcabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Impossible (0x4000004001800806000000000000000000000, 0x2100431281f0080000000000000000000000) :=
  checkBlock 8 8 13 0x2464cacc9181ed0a675992af72ec0f73598a2a4a848c9c1426f2448e8559b1c31e2e1469306f24e9b094564e09192384c7cfba19c5277584392748916eb0c622c93a447959b1c9310949e6a0ef1f9190908b96c5c48c9c8f49aee16f90a13884d517210a131accc7879ee04fc84f32709575c3c21f354297618e51095639e49d93c5c3d9d64ec4fbae43197d9151eeb3116c7071458b14e84eacc9f10ea11c50b350f263966951173ee2a1e49393be616ed0244f6f72ee46042923353d87ba44a191b961e22c24c49cda3bcb48b5dbe616e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Impossible (0x4000004001800006000000000000000000000, 0x2100431281f0880000000000000000000000) :=
  checkBlock 9 8 15 0x3d87b0ef234ab952100ce694a9edca22cf7093b94f69559c2c07b4ccb65604b974c6499dcdd77808f2c9e69a7b077478855092d4ac5422a85266823bcf297375ca0a58bc3c5888f0a5488eb90c3cf295058d4e9a8a83ca55a608a9ce1e7908a9e61eb185bbdda0a577c3ce504c90ae558c2dc223f0945c141909be4efb38428d4258851b76128a8294f247e5b17425d6ef0ed3983bc7e460e29724c8f25ae12450e09347a3f3105f9391e7da452a1331f23c9109939831a5c99919e43c8fb0e6774293249a8449ce248a5a72b75630b7caec4553e03ece2733ca5cba49c1ca634893a4a9ec4268699a5e6a10f3a88c94d0b350ef0f639a44a65d119428794b872a142aa5497399bd66133939434cca34253efb1224cd09439422133758899a1c9bac421d4225d62b33785988b50a1c7952c2df209f85cc485a9425e1634cb24cdf27b887bee4251117879ee26b0f374f922a49e2e9f7d87307cbee66870d33dbdc3da5616710f93c825ca52ce1e8ad052a7d8fb5190f42dee9109787825e329f1173dc3df68a9661e43da140f2f942a743ecf24e966971199aa449585ac5dac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Impossible (0x4000008001880006000000000000000000000, 0x210047128160080000000000000000000000) :=
  checkBlock 9 8 17 0x10f0ba3753e37c2c428ee23c772e8e6244214db2b10a531ccde2143850a9f255f733038a7d0a4a9cb2312a398299dc671cc33a550a4781ca592d9ec7348895394f92441ccee3e52a7110f729f2e10777d825a7e772551e48836b74104de69244f6ef4bc4c0751ed2eef89a8c2170d4a93eb921a246a10ee4fc35627287127dda07747c4c1edda9528485a7dc2216b107727ca63b4e68526439a4d3a01ec739a8de6d89a16f907c9be26e5488067329c5db130eb84a7d46bf091bbc23e6691a7e3a1dc1f73585a3b1348d32095899ec0ee9989a3c0a7134b94642d3e4aa15c2b5043dda993d83e5421d4e267498385327b5a844d0b709327c9da3f21226a375f2718990913335394f98599c0bf70a5335849da46413f02d9c4af4b30c666ae13e40358e34b8ccd4aeed89873859ed224746744c26b1d84a1e1630991809386c74ce7ccd6267107b3b850c24ed91a6cef05fcd4ea1dc289cc7b032c24e723589f252c2d0ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Impossible (0x4000008011804006000000000000000000000, 0x2100471281e0080000000000000000000000) :=
  checkBlock 7 9 12 0x146a17cc2404bcce7e8529413f3da15cb238c8a304ccfe5e9748e12fb09f4293109f42be47ca9666043b94ef50a1438a5c99296470b14207151a1c3da467ca1425df26d7783da643687b4b9464fc37be542857283e51e855e90b0bf9f8bd8e85fc7676859ec3ece22d53297142a506d50be51713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Impossible (0x4000008011800006000000000000000000000, 0x2100471281e4080000000000000000000000) :=
  checkBlock 9 8 18 0xf69513185a7c12384a64f61dd16b30858d308f24c2d4b214590b25d3e226b510b9186723e2651a5c8c889a166506991c652e8572ae45286d5c8699ecf92cc95388b910b06f08f378f6ed12ac4b932a54694b89b226712e42c5da8e9a62464bc3c24d2eef27c49a3ca5858162414b916530697d9a68f1647189945091092c5f6698ed3d8b9227392723dbb42c52a49c26460935c849a9e133f09fc8c9384becd32470b03d904c20b67b23c531dd6239573134b83952e09377ce4de4e54e2c61285c8df2651a689889c75261a4f614799858d1e273f42c42e9ad34b89352829e7efb14eef033bed1327844c965158972970b177a4ca591c650a0dee508f72c2c1bd6247891ac61e3d847ce616ed13f979f2919670910f699294d52789a4685877a5c730499b67e4cd2e4bd3f28aef91a141266d4b8339ac9342a95f625e6d1ec4fcce3ecf697c8d0b0f612eef85acdcb1948af442e6601bd32619d8e67b42c4c8e55086f49be6260a18e8f6498c3130671ecc30b5981f313459c43da55461ec49c738caf40e67b91b942467b3087b859ca1233d9266149c7384acc91813cf647d2c731166f24c142e5278b339947238989385be522226b10e61cd26338eebd049c65099a822ca7350729a51e931cb3189a1609aa7f1948af4e5919b4425460ce3bcfc116a1769473b4762685858994284122537dcfe3287b9434872c6522bd919ed0abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Impossible (0x4000008401800006000000000000000000000, 0x2100471381e0080000000000000000000000) :=
  checkBlock 9 8 18 0x25c4ba5427df625e170d232122eb25e16e506e84fb4e8a8b0ef858dd2cd3e7ca14e20f643ca5429ba9b0a53ab4c4792a4b897529e421745458dd27c4faccf9429c6420779a74511377b94b93ca5c3bd264b877698fb34c69c4cf948d0f11f0b0f67c904ca246ef12ed31c4f28ca15623ac374a63751f1343c69833ca61e0d66f23e261d713093c3676d32ccae7b226f92460d342944798683e4dd378f2ef8986f0477da1632b109c99e5672842d34b38c849a1dde294dd10a4bc4c1e656d3479f30b48af49983bd22512964628c51b4c4cda6b33e61a0b159b4c4882450ad326cf6214699ed620f6b18ec8e1e22c375f6730dd30b4c12323398a56999c2c63a0717d9372b0396a24d9aa732334cf64854a1ec4c93a529dc5893212ab12452130933484b17299d670f1ba1631d9181cb39a39ec1cd228759bbc2c5f23743cc8c91b4cf69f85b1c5184fccdd67c816295429ecf98991d0734a839a4d3a099279549d07ba39cd16144eb2850a1ecf993c4ce206ea3e8e611663d93e7109359ac40e6429c6271d17a72ae6320f223d7a852469f09510a7b91b1c13799bacdd30a2c3d92647811f33759ba4983899c771ed66613ed1612a7b14423ca24a8f26e81dd1e511ee42610ce710953d87b27c9359ac50a5513130ae616bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Impossible (0x4000008001800006000000000000000000000, 0x2100475381e0080000000000000000000000) :=
  checkBlock 9 7 16 0x9790a54378954b93f0d37408f2f4b9bae510a2267b4a9234f9ba0913d99d66bf034e5e6f122bf27c488329bc9f39c24e53684c8fb4a9bc394aa9f0254de7384c8c2449930b4cf610f3997e671327721c1549121e5e77b9566c70459cce25888524449a2d720fb99a26971222457e4fbac9688b5facc3ece20b3309f685588610ef2fcc27da15233512d7597e938689a9272108fa49de9aa449a89526c3ca7e461e489a3d0f48c3ca7cef4b92619443d2e4f926772529a9266159ac61209342c8424e5e0dd29a1dde2cd0a12f9194d2e9172af4488eb12358923094da261231342404294e46972462684ac5de2c4910b11c4ef9791e93296161367308b08724673238f88722c3b89151c8ddf13050932532cc739782c65f231cdde039c8d0aa1244990b14c844d16730196b25397a15420dd99a15226f0f2214995081550a5358a7dcb0b6384a92648c8c498374ce4b4598e4881166529ce54713059a44a3899d727011e6fa5c4d2324caa24c599269193c2d7e11e8508f89a1652851b1ce52fe46791234ce1618f23266265126f21051c250b758486268b5f825d0e428f3091094f946474f331919c406f264e2779181cdca6f0e612f3793e8572c8cbf8581bdca51a149911e2651691afca589a858af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Impossible (0x4000020401800806000000000000000000000, 0x21004f128160080000000000000000000000) :=
  checkBlock 8 8 17 0x242790734a93eeb04fa14953c9327b099638ee5104292a459899222e7b3ae426104a9ed0a1dd7613e850f69563ac443cf63252a06145a54a1398610c2952648b5d850a625118e0a33b9444fb24c218e7b589550a0509627331e2a75a14484c21852a192909850a1acf250a8c5884ca4c797c873a55d6bb9398c10ac9908c704795d0ae508b8a93e3d99f213089f58843b94bd2c57250c643d87b31e4e5d99e0678e6654ac843ad16bd24e9fbe62613e63c5c31c7b27c79988c758a541ed1663af431caaf917a1ecb14a93e499f3278a82edd735035b1cf7170551ce6acf87831d6218f1527c4fbaccf90954bd8c9c45e81432b48667153e51693895286f948c2651621e93a64853190e919ed8e2550d31c49cf233be5770b039a841852acf87842c4c2153f20c3d0b45889a4e7b51976e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Impossible (0x4000020401808006000000000000000000000, 0x21004f128160880000000000000000000000) :=
  checkBlock 8 7 14 0x4aa9424562631ce669181e4873348c4892a731f82952b0b0a5a9a4717339bc56642505222456212a58c2e6610f0b13245858d4d0b4898c4d92a1c5621c49b4889094d3245e2a733d80f2631c4e60e69507b31ac523534b8871e4952454b0f0459c62a49e1610b9094671265ba49d1942d2e0e2a742c918939e4dd8b86ec5d2785904071399554e0f2b125616993da7c3962a1ba3b94b2111587a1e160a745c844b887a5c7b48ac4c6216f93744ad4c12a7c9ecdd858710e54aa462b43398858f6e591848e1a10eb11ee2b4711595aed46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Impossible (0x4000020401800206000000000000000000000, 0x21004f128168880000000000000000000000) :=
  checkBlock 8 8 16 0x1d617a876e80ca9575c3521122439164bc4e6a710914b9d7190b138932e10f9294c60a53caf424c86e51f843a944990ebd3943c90ef9339bc42e860aa7745dd612a8b0f2b11270b4b810ae19092a8b08770af54b0f0e558851c5dd66e9f24cc22df26ec4c2c5f26e95616265c28f216216914a86f5894625450a2c484f241085a1479589544a62a917c8912171324ca34b848c54245f25511345c39c2e428b6e84a9541dd2a8b1e54aef08570822e85909c5f224447927217781cd230f43448822e4b498e6674d455329c40e6918abbd2acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Impossible (0x4000020401800006000000000000000000000, 0x21004f128168a80000000000000000000000) :=
  checkBlock 9 7 15 0x9a822b132a90b488f23a9461a08a9d5468b04bc2e1a794f8eb0633d827cf6555192e3cc9c8788f0e70f4581e51f334bc2c14b0f95a1ae14a851d044bac4385164b9629512e2265199cf64388b3781ee26589561e216550eb2a9751e9172ae41424a98cde22e554f81cc33b859e3d962958784da3ccf0aa9f22e4fa55d6242ef27c26d9eeb43d3a23270a1c3ba543e4c68f0e2233237588692b473d9ba9f5186e88b9de720af134650a4662b3f1ba7c824315859f3573782098d1e4fccc42e425081ccaa0859f98c7344dc3533dc3c10b0f45c9f9a84f1469f8cbad16c90794a870a55de4d814e417c9e53e5040b23ca54e67b1c2a58787104993652d4e430f0713ca7dd60957c9ba77a266f216505622169509b9ea2a859cd133d89552c3c4391787936eb488e104fb74e28c83dc4dc285233151228691937885478e67093f33086a14e21ed3eeb0254e65722a713d83d9c5d6528859cd3f10aa570c3d1622a0ea3c946273f0539ed0b2c6a70f0d6214b17088599e1e1226326c1228521ac51e4fccd2ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Impossible (0x4000020011800206000000000000000000000, 0x21004f528160080000000000000000000000) :=
  checkBlock 8 9 17 0x133131224785fa4451e268f9a8458e55f97a738ef58cd526126e591c6417f234991e4884c963354a421685499333109972c8ccb0d04f02d4ba71216132f08787c2c09f139f833ccc9fc4e5e859cf0d45843546851dc16263428c53bc2497a268b778848849bcd62450e0df0d11906fa89049332c2562855e8379ac28dde6921c1ac8728e5e1a51eb9091904869b49332ac436a65ca97035a1d7a77a9425d0a43423c872111e4291349c25decf25e5052f938429c447a8447926773386f0499c67f2145823c935899445a641bd0a4591ea172808724c6f4b9c4ce24d9f334b61a48c37ccd21242a5010b3972a5a6f588935fc9c14a8b90bbe1611644c154ee45a4d239f9c49924422c9122cb4589132fd164385e9a434a1c6b07738ac50a12637a2d321626322d2265037afd163b88b38837afccf4883bac4a342a8612f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Impossible (0x4000020011800006200000000000000000000, 0x21004f528160280000000000000000000000) :=
  checkBlock 7 8 13 0x12e25d3e4594b1910a4a85d9791e4fc3410a8b12705797c249e950d69f3d94ac908b3bc27e873d9f210e4f27d2f0d24621ca17c92d2d52f093887294484a323e4e5919932f1f224e1286bbc232973e50d9a9929f42b140ee8524dca02e4d73f42942e527c848868b1922ba54f60f69124e4b4a1849c5f2bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Impossible (0x4000020011800006000000000000000000000, 0x21004f528160280200000000000000000000) :=
  checkBlock 9 8 17 0xbf0cf5f992950499a447ae4da0f6a15fb9418d1e3d92a4994abd07b72842cfc42a94935e99e9109fc252ab5086b950a25f09435130de4fc2cf60ca6f24c3bd424fb142fd1337a45f212f42b94729354c57a5c96a06984a15927b02c4cb354ab3e1e7301ec17f193698490a16a652cbcc64983251e5fc84324f65393c11e5736864c245729cf66114a7c8bf4999217b2f0a79a9ec62be6128589827cc63383bcfcba21d26bf1bc2264f38850a1c6d62be417a8597a96660915e97257042cce6b2f42c42913378610ae47974852266f5e8859757e23c9790c254c64fe263995c21ce2a742d927b02e50a879097aa587a2c3bc858484fdf27790c3e48f244ef3290b095884cca51b6428b116116614a8da9690b0d08f89836c650d9f86f8792644c43cbb0b0d30d4ab957225b0d14a85c3c426468786b0655894e35b9430a2e261bcef49886a272743c3091342c252a529040b1298d68748837984186120de614590e654a897c342899c8b4248589790c67868930c66909320ac61265084c8ca52e65e8986958c650b3309342cca126e514a49c2df208212641588b265848489134793e6b09b053a19268519612b18c9b57a22690c64b513f848499b50a25a1756b093e5160ef89a2c7b3992d2d49fa7cef1264cd3e45c344f86728be50e712940d6413d83ba2cba42496a2cb5077a2e267338a658a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Impossible (0x4000020081800006000000000000000000000, 0x21004f538160080000000000000000000000) :=
  checkBlock 8 8 15 0x25ebd2fc4648ab149e4f8454babd2657e5accc4353250c425f24fccd135884381b50ae527cc638ac57208c9167e6344c4f822ac50b244426169f31ccd7a09344e4f4111386a2a7162a5c4bd8a5c97e13a48cd422d7e97b15f2254036cc4ba6384cbc4aa7c4a9153898abf5ebac1630d4653e529ca4541432784a261d47745526f95fa8c7784aaf4b10ef58b945fbae1a8c86706795e6a77cbd0b84819ef929ac4a51f2952320589e49131976129721e8612eb10dd25e132f212cf2fc455094b8b5978995f884be59e639990906d3bac4950ef8681f2773899d2acf21c24e6d869ca8a83b90e6d25e8b7cafd26394953e4869ca7ccbc0ee93245f2bf16a49cee52bbd46bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Impossible (0x4000030801800006000000000000000000000, 0x21004f5b8160080000000000000000000000) :=
  checkBlock 8 7 13 0x4244992210b209e421d2685a441e64e49e12b14b84b9e424d0e911c5d6bd25e10b0945845ce5210712b8a14e92f45c4c9091350c25d6c90aa22b233c885cbc1a526a338899324388f2971cc3992689bac49a8e422268b10eeb01d4aa7749a8d0b50b144ee26163230793787939917135380c939d0e4284c4c296863da1c246129ca2ab185946c70f244cde2128523c39a648b4984c9d48b1e54a0de9a84bcfd271307749a8c4548bc4c9625a6922c85c2527213890b039c4e826f28c4248b28e2693146a54888b037a2c7723e72264e7130933b91ea31e54212335050c250a0aa634a9dc848f28f1091e6266f1152a9221bc7784a4d62bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Impossible (0x4000030001800006000000000000000000000, 0x21004fdb8160080000000000000000000000) :=
  checkBlock 9 8 17 0x5fc24978284e72f84b25234548484852a24295979224f1214ab3ce20511c6733f0a3214e3096481767133e733f11338c250d5fcd447879294935e91345c24e2e3c93ea3275922ed7f2709184867833e5e7184a159286a6c918c948e1286a2e10ea10933267e0f2c990819267278ee7350c2517978872268b2ed7ec50a197863039a850a499bc8f939230a13c90e4bd626f1628f8588587307332a449d2641ce167b5890e6f018d4285909461e53210b4b9ec8722e24e7b85a15629f63834a149124c13e6f3cc25130b1919230b10b2450a58a6d7a212a331cbb050a4c8f5d93a48c9d7e09393c5c3cc5412ebd3cc8445821673978874fd650a848f24ca858ae51262ec2ecde649ce4e0519de733f0c997849aed9e2733f9a9c425ea3428729bc8f5d97a63c9e264d825e5ebb13ec912225e6f23d7628d8e04f9c5468564c9c0c939c9d7a10e9f63a6e1213a2957a9749c45b2443891a1d3e89b1c21e4649c97a1c97ac4de2c59e47aee16dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Impossible (0x4000020001800006000000000000000000000, 0x21005f5b8160080000000000000000000000) :=
  checkBlock 8 7 17 0x244f66e9be4e08f8993e49c9d2ee5079369264541e4bb094b8126ef4292a4387947c5424d239791577a5dca395babb2fc0972ec268689a4621323048cca734a93a489ec3781de86634ba2b0f048a5e868991591bbc22a4b94d0a438848e64562e9394c953da7dcac7045cd61a43d8a1230d24e5d843cf6733ae2a7977a3208b4f926589c5ba24691043c55223757675bbc18e9f24d0ac5728b1126122934b94abb22a44e1252b1c90962779211849184b7413eb110958c8d2e4591e18424ce64fc8423d764f98e213352132324d2eb142884cd522e585af448e1a17b0918b177582aa7c98916c7042c9e2f21021cd2674290b45af427d8e5184851733226c785c25bac921212b0d0bb86c5dd610994ac412a995abac425321231552823d132ac544891f0958aeddecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Impossible (0x4000010201800006100000000000000000000, 0x21006f128160080000000000000000000000) :=
  checkBlock 8 6 13 0x1463b5224c847c5d13938e51da246634c922479e61622693295debb09377a163bd3a3a9130cf89bbc29491c263e89859c7dde8742884c7d1333c0be774991f2751b24488919931f8484392245c7cbb8985da3c919383b532bb2448b85afc13d0e075438f2a32741d4775193a36a4c18c778f863478279de4628c8727592852989308722c8cbf02a9c54644c2ca8c8742b26120e53d98d320f2a524c732140e68aa1caa0712798c14ca38fa268742b2516c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Impossible (0x4000010201800006001000000000000000000, 0x21006f128160080100000000000000000000) :=
  checkBlock 6 6 14 0x8980f69528e470d44e6a21a4525a9544c23dda79938939b49533e1608b915463cd05debb04a8f2ed9380c72372cbd1f8593625a0a58fc8cf253425debd109389132cc8b8585dc2e46bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Impossible (0x4000010201800006000000100000000000000, 0x21006f128160080101000000000000000000) :=
  checkBlock 8 7 15 0x27f1308fa54ef0b28c28e4ee71e409784914a7264791eb14b309526c539e48bac891a14d2bd04fd764e917358998a1332384876aec8b85afc27ea362a4e1da1db35518f25712f33e6a77a4c8b8988b1da45a5425ca6792fe1609f33e669bc2c4be1689bbc48d460799794d2e17f0b45b1612c903b52e39d26530429a52aa70f217c679ed2a49a65760539952a671e49f10e24ea74aaec24e168b5e849c24426471328c44d2e14d464e94423f339197a7962845ce52309991c242657645c2d7e4241ce129511f899469704f33d2a23f0951a1421d360ee8524d4612333c4c49893428519dd8a59c252e531238984b9e616ed0858b83c9de1689a2d933122e45d8a8499e0ef5da4e5a116316131f44c19f3f47e2622e173503caec9da5bb57f21 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Impossible (0x4000010201800006000000000000000000000, 0x21006f128160080101000100000000000000) :=
  checkBlock 8 8 15 0x47a8c3b4f30d44c14cd2246954c99f0b10b91893c2cf2bd1320f28f2664e07976aee16bf04c8f4d204d4b9464794ca722c993cb1424c975190b45845d0931a8c85a2d2a12b2704d628ea9707362a2cf2c90a0a4ca5858294f31742d09778294f30b26d7a504298e67962819e638992c3c87985bb57e24ea325c398849cd4622685a2d2e7508f21c926921625ca67691345d0b459e59321014eef4b916795e82764e85c4d155f848cf28524ea30bd93c4c5f9270b053a14d3156281db0b3caf40f28f9392785afc49e2611f429164793e79116bf85b24093899468527499a46859e49397ac929811e8534c4d4e1e532c5988769e44cb14cf24e2659e22e168aafc3147922e3e0c677cd4c589823d164ebbc9bb152d8b81cd164b9d48502f9de73299167985b264251 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Impossible (0x4002010001800006000000000000000000000, 0x21006f328160080000000000000000000000) :=
  checkBlock 9 9 17 0x24425419cc689a4485589bc9783cc7dda4faf41ad0a3cb142543ca7c3ca75dac9091529da21d8a59847bb5928b1de162e13b92f7292f3bd261dd4a458b111f23e4e91395da0df1f23c38962ef0f21de95388951d4851e509589dc1d562131289e44e8f242ac5db27648529dc484f2e503bc8ce2e16283d922dd4240737298ea625ae123e66899bc426262c471215bac967a5c4291614a8b4250e14a674b88b21209136cb56243b74de162dd3851e11648b740caed458f2339c3215f84acb5de18cbf1625fa4ca50910de79a0bb45e83da4562478915fb764e12f06537516bf49824d7eed4a9c448d4a11649b857ea10de0dd9a94d1e4392e4a8919e4dd76825cca0e65f2a9c433a541946f2a9b526b13b8bf0da0c6dd1cd135883bc4d7e6f2559e079264de21dc2412461da993ca84950e1498f24c84acce2128521c93979be466eac5cabb07b8b8a50852c48f2111391c263e1ec26642bb4e57e12273142870de64a27094e5de13ab1018c7f1f3993e792fc8484ea141be5e9127cd62457edd938162c990c7c49d3abf03990aa1438995fb744c8710dea1424a54384bb2562ef3b84c9cc59a1c244c6399234c833a8566b11410f243a86462427924622a39c8d0e3ca8444c79918e6911664b4e606d20d650991ac4df2f020d04f21e54221c4c9094b9e406daccdca68558a7dcac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Impossible (0x4000010001800006000000000000000000000, 0x21206f328160080000000000000000000000) :=
  checkBlock 9 8 18 0x50b1449d621c5c250c25352594a24f431435fa4e2ebb1461ccf228452a8e5a162e78aa3a38451b76120934883ca456229438a8ca162c54c90a78ab1e46ef17e6e8952842fcee9d64812677245ce76afc0f2215624abb4a13bb254624412a735892250a82bf07742922dd5d8325ba856382452edd08b9cafcb321a21aed9fb240e71f6e84265e734890ac70dd6799210acf32546638970f2e70f21e5ceb12461a23e24d7e6789525c67a145f9e59272bb428d0a3b46f48932dd39c9cc623e7348c18ea322d425889d05d9ce3e8b22e9308b8bbb6421432f0a350c8e12dd0bf51b9c8f93f09ea12c4916e897738176639ce3edd90a133509339833d0a1cd2aa30e6976489d0a14293248ce450cce0c951a1491266123b53a736e84e57ea373c9ce20f6dd13a2126351ac42ccf2048a1cb38fc5458c252ebd04a94257429264e51627f0909d67a77215042764e84ac52ec9045a1dba298459cc1164b39b74a504bac61ac98f87912145b254e91b1c3c87b1da7922d220f68b214a31cc795086f1cc104e28b0de49c25babb778639153cbbc49d2e28c919e5ca64cc40e6c977c841ccea3c8499cd9291818e515f9b485265ca05f8fce5cea162842872a14774bac410ab109348b952e1c516bd00e25f50b9d1608b739c52e246851c546c512611f27cd5160d291093459224a9c546bf17a1dd424586f4c92225e9fc2539918870da1b52638a84154f6992440db3524d3212709509228b5faedc313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Impossible (0x4002000801800006000000000000000000000, 0x21007f128160080000000000000000000000) :=
  checkBlock 9 8 17 0x61061349220f26152c548cc24ed1438482462a539183da447976b942ccde398dd1ec1e5672d1670930839b75233bb242962a84a424b5090bae521dc2c508f70844cf65d255922741ee26e542562cf04bb85da09542879459bc975994a059c6522e54240a58a9da9723e8212376b9522790a53c812273a09e5da708b384a5410e919191e498610933bc240f69176a1249b952eb15e822d4b150a570c858b0f28200bac54b9e4c272d047112d1e61a4bc8772a12915e889a2c26b131e45a8f64ba54e225c264ba3c9134ba6a619082426145975430964bac25dc214a97264295c24ca2e42488a5091a0974b53c81762a2159e395ba8f1ca0ee79244ba972656233c4252e0f709679bab100f2ed45b94be2c43959e3d9d652a54ee26484b841edca244f26eac4489095892b351c2a54bd0cc601ed42ed90a2c3859e91048c55da790775e9321edda9539884bac2862a295c26ec8422e2a75a54428429cee54262a1c5bab14985e919589422c5cb15282eb0184bb21459095e9ca39562dd086cb5152a825cba774d61214b37b84952c5cacf89aec4883d94a7925c9576843b74b31ce120de850506470f769e5151320aeb34a8f20795994b2164a2c44dba1213cb2567093089504c9ee1e8ad0d232123caf4a11da265ba52b2412e6348e9a8aac4ee0b34a98404cd361e7ba184a98567212462562a910ed3c9134890e4daf4099a69ec454ba97a1a260ed3bd0c12315ac9ee461232f9e4429bc0ed30a449d2f9ec244a614cf68759ac5cac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Impossible (0x4000000801800006000000000000000000000, 0x21207f128160080000000000000000000000) :=
  checkBlock 9 10 16 0x4b4708e558896af4c93da5f3f12d6296aa3049a444ab841e52eb15e8792c529385930f0309ca7ba5915518e5149879468a9456206158c3d92c702652f2d2148b7084b5c28ecfd155d98e17717122e105d97c7b38821cb38fa5cbb5882edda95489e57a1214e4c28b13b2331c31d2a0f7213851649acc22ce20952da756296862a2dc2384b12f5261a445b85212c54e976484eb244be46485921c32f93a5c27562a30f6bb67c4c2ecf62cd224f926474176953889517522bd0538f81e64e975dac4937383c9c43c8794292ab10ae215624a8f291090cecf64ed235891d09742ac54ec716222f13244f623b274baedda1661165ac7d2a3b52e499c40ee9d4a9263cac592d30699ece21a67b21d2209538a429967bac508a14bdd69592b5882eac48ea4c162978ea8c64c4ceb6797a10d4bac42531f4baf4b5042d0d153d962286b147412ab12ec7d2e07944d2e4aac4915e96a2641e52223e9726d62bd59b4dce09124cc623d46cf11612609351d7d765e9a44657ab14b864d0cf64b65e049a1d7a9722d664bc4783890b3564a520919fa4f354bd629707b5890aa30938ca5abb67c4dc309 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Impossible (0x4000000401800806000000000000000000000, 0x21007f928160080000000000000000000000) :=
  checkBlock 8 10 14 0x1ed2310ebd10eb31669d09f30864a54ce50863047a7c9598c344faf4f210a7721d3aeb07986a4219c498de5f095739dc43662b98a838a7c4289f38af5ba1dc17e8e4394ce70c21dc4a984a17390e675981852a24e425c97b150713b8289dc26984aa43acce18784c94cbd27c90a3c435214c92b390e26e83dd1c9bcccc212abd5cc541e4aa1ec9f10d4793e553090e14d1d4cc43accee8575a2c485324a8184f69f19d0a374770374c74398a2a610c204d2a98532b34584ace43ca15274eb1c1e51e0f30d131909ec50c5490b751622b4101ed62852a8433383da2b314599406730cc521869e52a48c45890984f6993758ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Impossible (0x4000000401800106000000000000000000000, 0x21007f928160880000000000000000000000) :=
  checkBlock 7 9 10 0x91a544565643b9422ae537a1e7308b9ccf20f29547bac0f6654a93e27c951d62c53ebd3c84fac4328f230a5453d0f1591e9172a5c478398ee5514a794a847ac42c51e95385cabb11e12e730ea9f06f39c4cf221e5106f89a1e7110d5da44794383ca3d1f07314ae11ecca3cc3d2a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Impossible (0x4000000401808006000000000000000000000, 0x21007f928160980000000000000000000000) :=
  checkBlock 8 9 14 0x2948aac4870dd999a7210a54a922990854a90e4e8952c5220913ca5cdd4c8850aa952649d598fc254e6698b12553207145a552121d666702552e2f9e4e617a2f9cd0d2629504897cf60792984c4ca733d8fd2eb16984da5ca1a9452acc4b966c90714b93add0794a859a54a54593a0f23f0f20fca2989cca54bb4e431f0394f72325ca61224d9ec97398790233353dd2d22e543859a47431233c8919ed76710a548cca4b8f621c7b59a452a26c939c42aa6434d2b1509b39a5c214c2194e24c8610c2991c4aab3095308f2a5908428998e99c48c544a90e067729cd22b325c1cd2e4c84c9cdca1c4994a8820e6e52a872c8c4aacc9948a3a7b58c3c2643d9e4859889712a254f327389ca25c991213d9e43ca54c221c85132085298f2d33264e8a94113279729ed629f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Impossible (0x4000000401800006000000000000000000000, 0x21007f928168980000000000000000000000) :=
  checkBlock 9 8 19 0x1d5a64ea5c7923c3a8c2264754793a1bb2119c4bc7ceb0828f8983ac974cc848f12e8ac34f28b21a1325d1153988f7592e699e6421ec1e4e69723d629f1164286704ba2e431f89850839a7da64ba1562b3033a15664542c4f68527423e6290bac98931588e61c5c29793875a2c851ec971234e8698cf314bac442b84ee9507912a14a7512a3c8795299d2ed30f22c417cc6794b825485318ee7b374a503b8fca2079244e6b11acce3da5da7270989e4ee8b893cc4a0a2c5064ed3898308f3410794b92ad390bae3e24439522529e4e112352819e4e30d05222467b085184c697295c29504aa5dc21e54b210f606333a552e18c3c9a6729cc8521c12769b94952f92e7b049ce526964a2282e5254f6438e53c90a8c99d22b18787b22e0e2797583acf24107939ac5a68507b3ca620c295709d6970e20c25f3c90e8b4f83962a91294214f2488854561e8b12210a91588911e43c8eeb19992789a5c4b90a17cf210a21a7b898f32739522d347af425c0ef5790a2c455424c8991e52e3db94de14a790509c277a687952c844b94a17c7795923454eba187734cf6950a538487458a524e912c4f207b9397da6bd8785eccc8c9bb1321a1329344d2a7283da547737562550b144cf64bb840f25f2e83caf47739626122971ed154ab4d1ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Impossible (0x4000000001800006000000000000000000000, 0x21007fd28160080000000000000000000000) :=
  checkBlock 7 9 13 0xcf05ac35ce69284395765990b5f89f0b57297f0b26d9e990931a64244cbf3081e5cb2f2ecbf4d5220539966a8583a994c3310e52e8bf859361ee6a9173a3abd09585867c8ce23083b9cc9710f2e869a5c8f3c8631ed7e61030d1c184f2733d87969a7c959085ac3c25ce64f81dd3e855f92b0b598859e44fc8444cea10a973c9857ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Impossible (0x80000000801a00006000000000000000000000, 0x4210043128160080000000000000000000000) :=
  checkBlock 8 9 16 0x2c4bb24c9106f27c918f9292ed27090974897a29d624985392ebb08f25cbabd0993897a1ed232d0bb45c5c5089911ebd2d5125981e4bf274bd0c2c52e162489757a5996b1384b9c112b5167173dc2d4f2112b591c8453ac61a0934283cc858a972cc464909629724250a3deeeb0b3214c54594e49c5e12c903c97e2a8c8479d51d1218aa94254de08e975291ac7025c3788f5cc86530d3aa3a0a136c554abb030c7e422871f7ab2516242f54c80e69f23e2b4146411e6164933215a86283952f292c61a6e8b18ad6c038b161b294b9128aaec12a5f3d85eb162a4f9bb1f22a3263222ae73763e0bd2663e8cd35772d0dd50862a241c58a8ea5cdd8f847e826103da8d8aa12f425d72b18ad0e12ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Impossible (0x80000000a01800006000000000000000000000, 0x4210043128360080000000000000000000000) :=
  checkBlock 8 7 17 0x8aa2649c244c89547818dcb094b84ba1526bb09305f89a44792ec21d225d859cde6a14989a5c912e84bc4c39a44b149c2e128eaf42142c53e09a3c9c42ea84eef5859f625c509cc16a8722dee3cacc9308b59a262ce3e23d2717042b741e68625e26c53082f4f239d0c96a6b1324cef0b84b24133212d45ac56161321c56b0b7a9f609751926bb2828ea344756a9905dc5cba396261154792e6303ca3e329f51ac41e4e689b2612cf051c266a7d88ba131d5d9660b352c5d1304ac2d160f2712c612f56484552652c5c22a9149c257a133351f664893026b41449d4993249649c25159bc8444c89a64fb4266a1094bb263a1268b8a81e6128acdcfb909c44c89ccde2e19249cde1209390c5c1171f25993097a84987721d4a8b8aa858af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Impossible (0x80000000801800206000000000000000000000, 0x4210043328360080000000000000000000000) :=
  checkBlock 9 10 18 0x45c72bfc709f21f226e8933dc27fd8cc60489762ebd1baf91f2ff3988ea248b9c212e6345cbacf3e44767e7cbfd461babd095a0be4cf1197fa5c396320a34bb3dbb3f49c24679c2122245ba3d815d1a591dd9f1718a051d261b3503da5e6a37b165a8cb86120b58c845b84b586cb48c96aa0c55fe13d27b0922c8ac50538de5b2bc544d64edd7cc4c293095886eac417a9722cb53769b0933c3757a5898b152e8790778bc54f95285f0c58b96a773745885ac55092e870a2d4a9731824612bd1221dd1a25532cf09972bfc709f26f39886cb43b862be5165ac5433e2a4565a8c85e905bb098985297c0ef09454babd3e45e8eeb11f28a9ca12af94591e14ae54cd5c37612282e51171542448af4dd2e8e523309265629749c2c728386272d869f20b186bfc264b11ddca7c9170b0e186a8e4218af933ce10529dc93a9947190c53b8424e258ca5214983aa3cc51dd470d1ca07186cb4388ef0970824e1b357cc4e7e4341329784a1a51b9c31417626972c6128ca1a2127723d46e1126122dd06f48a4d6251896c5d4a21a3cc4c12709434eea362be64efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Impossible (0x80000000801808006000000000000000000000, 0x4210043328360280000000000000000000000) :=
  checkBlock 8 7 13 0x7b1cceb214c824562a725a06f48ac52d53c35f27b839848c363e72a644851537921454e608d2e9631524825e5a797ca9dff23021e2a72a2c96a6472a2aa77fa120a54c95d1f064a8489a0c248694162a2a45a12a77cc4c485ca8aa5a14a8acb4454469ccb396be41f2733bb248a84688d4bbd462c55f264d05162c47b83cc8e423265b0d0f76e8f76292d52be5321bb430dd7f992192f9376861ea772f48d3165a7306f89962a1c54193430299e65a6ec7d19b186ea2b414652d1bac9898e559a5e130b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Impossible (0x80000008801800006000000000000000000000, 0x4210043328368280000000000000000000000) :=
  checkBlock 6 7 13 0x123049c3509678cf1732328c25b2751c25c2fb10d4c80975cb9642fb3e4f50e190a32b59180912ba659e7322c972f5664241ddea7c83d653093edbac921a1bb2984af5270b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Impossible (0x80000000801800006200000000000000000000, 0x421004b328368280000000000000000000000) :=
  checkBlock 7 8 12 0x11593c2424e758e81c5c30989ad44562622b138f8454ea8b0b186bed260e558c24b51ba212975894afb7390d0a39170d20bedc2b9048e3e8d5a92111b097d8286831321a0869c52f0949c48612869dd26fb7c848e8f1301a5cb3f1ca8d4b4ff868850772ea2438a5cf984bedc2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Impossible (0x80000000801800006000000000000000000000, 0x421004b328368280200000000000000000000) :=
  checkBlock 9 9 17 0x29c19e794e862be4cf3254e0858ec840a728c84f2c95ac346799229dc232432566e137429d6a599262d592cf8494109929e46c533c4258ac9375f31316a227354341761229e26e16290d3e5091f2915e828612c5434dd1c2434f9629096ea7592fb08ec562607b5394b1370810e9384bec4b626e139d8a598b30e142c4d928b00a529d8a6f2d62aff14f0d91858c8458c541225d1e4b17faf4454ba45411b15849e4877f9214554ac502c612f93bb242d61a0b590b14cf2f4c92883cb14cf2f48cb265a16acf2f47088aad4438713cc258aff0618487b90b2686730e63e58a0f2f503c9dca6c52c4cf4c86490c4394d6b2308b2c47964ace1618a09531a9dfe1215ab3c0696796c9e18b157ca9e1b2302f4f709708295728b4252639422bfd091f2529fec50c61ec46be4b6bd21a0f6e184b254e0a75896b0d1926ea5a49c259f13086a9c9345870c3519395095e8539270d044d165d709fe10ef949c258a46509123219265cc359efb9f8c51260eab5679f203cac59e6493c5e98af953c3484899425f20e608d96926128cb848a8274df2362858cf592f953827a9cb516a750dd454923a8c949c246ea2af967c4c709134346d24d7a29c0e6e1539270d113539270962bee4e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Impossible (0x80000004001810016000000000000000000000, 0x4210043928160080000000000000000000000) :=
  checkBlock 7 6 13 0xa107dbe4e24248ca13357b8509cdd69f1ee073859353e50acc22efb3ae628aa120399a9361645ce29503b8774dcce1610a4ac2c10f249d52a9b03cc2ceb4fa1a4a9c61253a5c0e2f97d8690f77d8eb4292e711e53ea304cdf25303d9672739a54a10d21f27784a5e16c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Impossible (0x80000004011810006000000000000000000000, 0x4210043928160090000000000000000000000) :=
  checkBlock 6 7 12 0x34c21677399a70f014e8b7bbee327fa7c02e9dd330b34ca743d2e22428dfed3262449cc69a5d170d0399ec8922e16b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Impossible (0x80000004001810006000000000000000000000, 0x4210043938160090000000000000000000000) :=
  checkBlock 9 9 16 0x87845d469527df60af177583ca541bd2ac722c4c92a0f29924c1e56a6399e952a9cc5984a9ee125a9169785810f3cbe5d68b29c1ccf74ca7d8a1d7090b39398f0f05ac35eeff0890b5264f244acd0d31e4e45c2da610b4b97c3ac3cbed0af9042954c5398374aa73758629cdee9f0895383bd0c8a97cfb85a2c39b1c26e1e8b87b1320794dd256a4d17e1645dbab304d64f0b43d320f795a7c2facd6a63887a2c9f53b4ca33112d425d60e68725448cf667a8e1a42d8e3ec42d2e3ed9f0d10b4b9bac7949f20733165aeb4a42130b4bb1cf91462644ca5e1e24f297d82e9cd238587b1469769c34f20b54a9171701e5471d8ba12f91097c88cc3ca3146eb8bbecd30973c84fa14971f263a6e6633c4bbdc8b256639f27907b4b99e424f2953984bca52669c2ea242434e1e7fa2e95216465ee8a9d684885cada69f21e21491a5e12f9216c712e4552707328e56f71eed34f8a7639346383ba548b3988b4988bc9c8b7d85ac34859fe8b69ca4212977c98e3dc970774bc3453be49f9183acb31721e1f7273ae2e9514e12b0f5a90b45c345390b3ad16f931ce61d67d9dc21d0a8b21a7d9d6b5518a30955a94e145170d216c7699e66271075afc33e12389baf74f8f75980e30962bac38bed460d34299c8b9f2730e63ad7e7b9a66d0a58587314622a897cb150b7586d6997c1b62e71458398bf42871295170b07145b4d8ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Impossible (0x80000004001880006000000000000000000000, 0x4210043928170080000000000000000000000) :=
  checkBlock 8 8 14 0x3bbdc49d3a25418dca91398e513e994b9742752a214434ee2153e737b82561a8c886a549f2eccd2efb28c21f099a88bbec992352a42c85c243d898a44a32ec5dca0f22f8e30912e9922efb4fbac10a3cc261e7d90d0732161ea72652a0713ca5c75885bdceb7d94e854f819cc70b08d398f2eb08d244e61541dce68d3ca65cb2300e6e591c249910d2e926fb87946042cd6127da7c46b94244a39abe5d6bf21a1ca5d0fb4a82f8e65d48d3e71468256467321e13f23939c43dceb4f9294a9ca8d07727e470b4c80ef2390c3c85a7c26616e570ad4488b50f2999184c92a730678ba465a98d190793d8b11325d3994b0b26e1e2c442c9a43d229921442d32255c242ad5eeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Impossible (0x80000004001804006000000000000000000000, 0x42100439281f0080000000000000000000000) :=
  checkBlock 9 8 18 0x4c890a5cbe5101e52e999184863b235a90f7d9c43ec90935484e24853a979989913323285ee2630d48425e6a9969a7c1238792e8ad04a7284a210b87a5d2305ac8e1f2128532e50268e33329cdec713e0f329026cde6ba4c9d2e639d609d44a5cc72161e8b8428f26f29e2a0be53c3c03ca5cd7232fe4e0e68503c9de8284a5c8bb1c8b87c2ca09233c89313a9928bae6210eeb04f75a1efb21e0ea4991741145d65f2820eb2fa5c8b44a644cca791851c5d2343c87bfcea117759f737246a7529e64206349c3c06790c3df69731ca310f90a2c29c75a1d0a1264399c9d4b98e510973198e051a4d2e8a90a638482f92c5fa4d168d1233794e7d89d22d3222c264a798c8cfb262ff469e4e20e743042a2c7331926fb1f6a314ac7091a3e4b24d15848877d9320bf319464b24d16eb052c55165189307549a8c6d1cc7948c9d7597c0ea8522cc618f29438c722d7e454214c70909384becff518f27150be41470d7f8970774ebe4f70974c84ba356ae587844b94a514390a66f926651a4649c969ca9722c8546c35197d84f9331fe9f4b93345c34264ce4e822e53334397ef91ee1165f449434b9f208d268c6730c69791b9616e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Impossible (0x80000004001800006000000000000000000000, 0x42100439281f4080000000000000000000000) :=
  checkBlock 8 9 15 0x8d26448532e5091c852a1327b48dca4ac234d2e5858a30f63992385b95fee111d11212b0f72a9425ce28e8971ed1a0ce852549752a2dfe28494843e66914c5a6a504bccd1a0f331244a152a2c08d3886f0dea523523499988514a912256608d4b8ee25d4a8b09a6f424f20e333142b31cc0e70f48a6e6e942e52350ef910f9a9354f859c9c11b372552e3d976127f84d0e243df24aa2b3304d4290e508a0b952ab337ac616c71262656610eb375885213151bc12a6f938eeb363822a8d459630b2641ee1e51bedfe1330f048c249922e1e11648accff63c2c868499ce1e122255267301acf67184a1aa393bec0734568659c7e122cc59a748b28c739a8234e68ac249991badf22648b0712550a0733d9f30f4590d51bedc2bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Impossible (0x80000010011804006000000000000000000000, 0x4210047928160080000000000000000000000) :=
  checkBlock 8 8 15 0x29e670d06f29d0a14f0d4bc3ca3042a9ca2f702161245cac5fc361e087cd65709053c8e6648cbd84c35febb2661ccf772c2c90899bfc6f2961e43c9988b25ca33186525ca15d9c4bf10a2148b2ec9738932a709ac3e6ee54f61243c214bb25cd6518ca033ccd0eff9491a710f64292343a9e1afb0e60715399c3d88d3891242c252e19c48e1a10aa19ac254643424f3d9a84cd2f3586bec434ca50c24da29c86a5c448898694a8eaed7a06d9ec2412e63214e23d8da21b3325cd426b337d83eccf358797e6f036c3e6aa545887a2c37ca408b37912fb9ec24424fb4284bbec8b448bb10f459948f22532085879cc39a2ca30e6519173308922c8abb50cd5cb13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Impossible (0x80000010001804006000000000000000000000, 0x4210047938160080000000000000000000000) :=
  checkBlock 9 9 18 0x43c1770b45cd2e507dbad1214e448f427d0e8531ca30fb87a269d34cd42a86f29cd3150e587a168b824e1e8b864c5d46eb42cbe3dc1471d8b93584bad0b9b81268545c3c42844a4e1212664a2516032a652e42c24126654c9928b9a849c5c49a2cc98ebac1470934891c2487a2cf2e5898f70f73da64c9226919e54e18e1cf131bd0a44c6f5dc5c5d84bcd5d64ea64f705db9e1e9390f7ba9ca3310511377fa131d91843d32326125f09387c742962a1171564c7cfb1f60ea9932612127178e8a58acddd63ec2aa62ff1233dcde246977faf47d9092fa2422caa84a65cb211318781e6567713790bfd0f8e891cc464c361614e9711d99a1a8aa2c86bec29e2a7d9333ee6a455fe4acfb43526bb73849a643b88d45c2cfb09334887a2e631305198e6217e5198c4caec43a6e4cbee4208a126a321649a34c64c8469927345cc6270921225d9291849a2c215471798849993170e79c846a5c85499334c5928b89c7411a8b425218fc55d671027cc7278e63cc76124c89922d338580719c93c2949f0f456268b099294f27daedce1771324c1cf1f89a1e8b06d2288d4981267321516651b5930921242576398f24250a45c518a49c6124cc7cee15445d4689b2444d924c9cc23e89a1d928545c7444e12214226878eb2493099a264f8fa9517157587bc2d1545c8597709051926eb8ba467f828e464584cc446887c25219bbec4cc4cc82fbac88d1cf172ee624c824e5d915133d2341b51232885468e64ccd6128ac4dcaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Impossible (0x80000010001800406000000000000000000000, 0x4210047928164080000000000000000000000) :=
  checkBlock 9 8 18 0x5d822ce2e187bec1268d385160bb38a347953c7442ce208d38aec97708f30d06ebecc94d91a10b6ea1afb5d98e07146c750b4351675022d92eb3866229c7588b70c4cffaa90b22610919e930f539f619c8b424fb37844e1e84d25fee139e1a21721093859f709024d1a9184cf498a431d0bb85a27556ea141d69b848c985849badf642c9384299d4e8493349c2134991a270f37832a1443ce244a2c43c14f3d919297dcccce977fb84e786823e12f710b2461289a5c486168484ce1647bed0949aedba95058c2442d928b75c5444dba3ec98c75150fb85b76422266f3ec374fb96a2b0b4887da45c2a506ea7ca54288f4987da94931f6899bd223ac6e92324e122254f1309353891b7493848892c49189becc63744b976fb0be12e5dbed62293294b4dd48bfc4256221349212dd48a4c375f625a972151548a96161267fa2f311317d9317f89708b2f9cd269114984a660bb7dccca77f89704897cdd229cc25e2653a1526b14689ebec98829e6698bfca57dc3c849377dc2c234e608558a5c732ed4e45822c9746bfca59493d84c4dc2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Impossible (0x80000010001800206000000000000000000000, 0x4210047928164480000000000000000000000) :=
  checkBlock 9 8 16 0x3ac4c5ca11e489bd096ec4d0d0a56e85fc5c9527b1372bec143097f88b2832b3edce424fb759ba3ac7285392a5fb9612fb43d154364e6301329590a13412131326a45c4d4aa77588971feb123d2afb728b10b13ee6b270879ab947da472d4244a96217e4acd64e45ca1becc796895396125507b1264ba2452a452a1271712648bed62636ec2c226934ca1244e2a7d851926eb4ac22e3f153ec21f2b9ac35ce0cf1309385c5c25617090b185a268481272185d552d4a84a923510d248ccc0dab1499124890f0b9abedba710a58ba1289850c4e2a4a8eb117259fe7107151916a101173531947338fc54fb048cae6b0d7381a6665289a9c52a1633385bec2454b1709198ca142c25ba1bb0b22f3145422cee398671ed464251508b3b88b39c4d7ea1091cad32988730736ec2c1de6a98c4df644c48e264acc612b172a342470f899ce2447129c25ce277099c4ce22fd328b033ccce21ff233ee5a0fb51a241e88b3eca291266524d6117135fa64aa10e971f6144898e26d7fa441c4ce5fa64cb3507fc264627efb43c19e6a19e6346c2439a2ce24d422ca30f045cce6afb8987353a161a52923112fb39c7dc2c426460cb354a40de4f449162365355065285173d0a594c2d3105194f359f91a84a66877dc4dcae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Impossible (0x80000010001800006000000000000000000000, 0x4210047928164680000000000000000000000) :=
  checkBlock 9 10 15 0x1c21cd4f1321afb1d621425e1a652362610ae5538226e186a5df60319d49947a5ca3043612e7899f68525cd4264f7073a74ce852466a0849c50a4899c42bdd26b3053c8ce222e160931131345d16849c49b10b45a13153edd625485a12f71098984c64e589be169704a899cd4e3137da8dbac903953b09678917d81f6e1235ca918781cd22e5454997590f2860e248c7e6a8590b64bac03bd0df6ff7280719ad0e2b1f038943158fc4c45486c9759cd163948986ec4ceb12375b94e6063509228d8ac2444a3a1d48d325d68b113728eb39a4efb51afc848146a18eb75fe08d5388d07342a9dff1d425ee08987a84992440aea14582c4a7329cd2213348944294aea1448990993b92e3783ca254f0f2fe4e6308b4284cac4ee538d62851229c29e1eb1284b68d050a1437a467a3941ca999aa24132739aa44c6037a2667353882962e45038ccd27424e64ba651add8980e709454de42646e501ca899acce2698898a266f3262e1233784872a243d8e6f711393afd32dd43616c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Impossible (0x80000008001800006000000000000000000000, 0x4210057928160080000000000000000000000) :=
  checkBlock 9 8 17 0x3edc212eb50e14b9165285288b49ae41725542b757a5a98afb85b942d45ca46bd85825d9219eb331cc25accc31d4eff6e8c513e052ae61e8b5eb4cb30712e57a117215a85ab3cc5246b972c2c27d8a5c81450a39cd44489191252cd6663258aa714ab95e8730894294a4b946b92d4c572bedc3190cf326420d338a7c45acdc208f4ad9e70834ceb9ac65925ca7c45893044a7458a14e32b6780975acfce31964acc4d6460a18ccd592c78e82868ac7038c856a1d45aa6566cf08e9c50a5156663818e7194c2d2ac96e81933f7db851d25a2863a0e625d46fb70891cb49a923539a67b27e9764a7c69a7e2863ac7628951d61a7194792b353142451edd08ca14932464634d19234c5449194d496c2c255622e516d34b9baff1610fb85b751990b2410a918c84d4854bb4d23122b39b8970fb4ba14895382ce56674ab857b090e209738b143152ea70e2b50b332822d2e796296a0f26d53c84b169838a7c3aad49111a2358e097309c4956497a5c88f48a2cb10c74685ca5d7a1126125c53d2e30c853164822ce219d2ac95acec5890a0c748a42bd242c944867025512610deb127af43ca7c12ac92e6428b4bccdfe127190b98c936fb678242bd7d8b10ea23d3ec92e59f3316222c9764847bed7a9316218e8d0612e5122e52ebd12130b25162629f22d6ad304cb3cb5324ea45ace170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Impossible (0x80004020001800006000000000000000000000, 0x421005f928160080000000000000000000000) :=
  checkBlock 8 7 15 0x9dae42c57614e9762bfc3a84baf4bf45884c64c55d85c97e58cfc2c6324698a93aed268984aa3446aecb52e4b151b9c29d8a5f9722141cdcab9029e666742af44a6262154ec54b84490ae527c12b3f44a46bf1137293ec5127275123db254644c48862cb512112c52152ebd1b43152e369321fe731ac29ce66f1dd12e55d8c508590ccd13062a5dca2548510abf10a4bb15fe13a8964a8e76176970bd3152e3157619f374d4e65d32484825eb7297f89564ccc9f867cdce62121dd2ebd5dc4e1e021e6abf5d972629933f274429fe6493f2154639935324236621bd7a5f99313879ec3165a18b2d1724aafcc93092d2fc8992a5fc3ce61bd0a0299765b3344cbf23d7689029c4c1ccce9530825a418992a6129d72029a1e5b331cc2ea9c9994e37a1f136282e4a73303148245234a7135da5d16e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Impossible (0x80000020001800006000000000000000000000, 0x421405f928160080000000000000000000000) :=
  checkBlock 9 8 15 0x3145285c97686e1093628e71703764e9722d7a09337c9c2f5122147952a2c1ce1e49a5d7212eff12e25d62b9162dd04bac50a44b84c55dc2c0e2b596825e6ab9116c54f82354f3f0bf4281ad4e5ccccc54b852a273343d7611238c3c2250a5d8b94b848a1d4b3345cd4226559a899a5c53aed4a62cb57a12798afcc5294b9029512a72e4a248616738449cc9712743e2e85ae522bd0a54586b4b87313342a8c8b5f96a1473f48d8a11e23d133f08745a5d2317a438dea55d87325c5291243aecb53154e2ec8b0da1852e097309aca352a141cd468786b4b84792ca55d8bf0c6bb1cc97378bf28ca542a2572e172c64029d0f3f9ab15c2085c8592dd4a80a7459ec51a241173538a5d8ae1075946c990b753e28a2e45cc6425ceb2ec4e6a7fb9c4583267f130bb9f899a154f199a88994e8511a9709ac4d2e399168962b8439dd624c2eb9cff4b824e430b5db757a25c89a461168948c87a5d7225c90aedbabd0655e8993751a0975eae4dd8590f09790a9d8aff17a112bf468374ee5faee4e0eb29e6a8d2e632e7045a9ce6878879cc8b4b81dce62254645c4d7e5a82867a8cc4c37a9cbf1329e91345a5d235d83d88c9433d44c4ca7132225358791345a5d2362b85cb09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Impossible (0x80000080001800006000000000000000000000, 0x421007f928160080000000000000000000000) :=
  checkBlock 9 8 18 0xc5898b5038a5c5f5da2cb169c3409aa2e2b0f89a120338e3318aa2c4585da2d2258c25a6bd022da7199098a1132d2165d9a66d08b9685da358aa7091a48bb02c50a9769a47199a92a12d91a5c2325f4490abb62c257a13a950a4c8e668526212abf31409548d266653af646730448855cc3d2d2fcc989a2c12a1dd7e62c8e664cd16a3008b89d261e674b6665390f2671342d924cc0ee53cce7e07733cfe1204a98e933308d31a9e1f2312d99c4d7a05f3bccc224ee2361e6312399c2c9fc4d8a9711a214951339a90a894581c68a8b0978481b6428945a559258844a14255121bd0a970732152e2149544a2c2149544865046c8c672fa54854bc257ad312d999a6898a712d44ccc38b4d132a8d305d9984b975a6439c4a744cca43c19ce28711abf4280e65f4894f2312218c8b42a5c1ad0a0de971232fc258a895eaee1ae105ab844c8959198a48d8e173232644bb145cad61f0b959a614aa10a33b98eb10dd859a61431307998af516539b40f2a789b162a16a5eb4ca31356282ecc25f5e96203597e6ec509563972b1045d0e2a8781e4c25f91af5a7311c29a82352ec54d41ce46c737616050d266b231239b94ec542d772b84829d8b311236396a2d5290bea2a12bb62a644c923639721e485123639730969ac428e6606d37a2485458899cc1325f35818d4f0f89a169728d8a0a4c3e67235f85f98459144b10539ec9730a342426399a12266514b51689053cb512478f61844ce5a8923cbe4b516995db861ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Impossible (0x80000000001800006000000000000000000000, 0x42100ff928160080000000000000000000000) :=
  checkBlock 9 10 18 0x1729f172e52cc89828c9e8d5d9722644cafcb15981225dcc66a8d024da621d771744e62b172b9c47e3a11f191199ac55625c84663a715a8246bf2f8930bb30cd63205d30cc6268d0244bf3531821e859a91a6389ac5cacf22644c0c2954583997d225d6998a0beb10bec534d26069a366b3147d130dd4852a62a2a12313728504c7430cad3030cc52e5885ccb523139a9741ca9139839a449b254ce03c94d12b9044974791f984e54b97e0732e4ba9726cee25c794fc8c8b845832974184e6b13183b97d773510a4aa2add988b31dc22cc25897611a734897e269385a3a0d38bcd513048cce260c291045cd6269769975cebd0464c30b628286331d0369c663150be0f2d323ea3308710baa18aa261132b9847142b162e22a6e9c44dc84b14a9190d38bc54b5045cc48ec662e7108bac62a9508f90b753e47c0dd4296a878c82fa2c9f69c5c0c3138a9bb0b59885a5c791ba3bc8425cf218a978989b6e9857ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Impossible (0x1000000004001800806000000000000000000000, 0x84210043128160080000000000000000000000) :=
  checkBlock 8 7 15 0x70a2c3966a70bfc166912ec2cd0a4ebb61e04ebb4999aa7c4e8635188d11a991bce15dbe4e57fc8c08b59b263a4340e2c9a996646c3c0f68b1772387a65f20f69921e121a9c3c46aeca37c9c5daeb04fbde6610ac93e58e1eeb30950ff3d98df2bb2753223446a6431ce2850e29d76838bac14592235230d03d9c5da8a91ac702365b0f28276c541b61e76aec1351a43d7663a1807150cd6870f45526f903da449a43cbe0a18797cee4aacd170b1221dac704698e86f98787098e160f74cc3c1d667cccf70cf70c863285a7c9184690e48916bb8584d5163b88b5d89aa2cc639d0c07729d0d769387be445845b2443ce651bb4f68a8455ff0b08d2444849a5da2e870f28df2c7388909c42358e679c222c50d7671384917cc3c1c42872d38aec9d384917c8c963c2c085be4ed939066248c352afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Impossible (0x1000000004001810006000000000000000000000, 0x84210043128160880000000000000000000000) :=
  checkBlock 8 7 16 0xef14e5a9df0f11616ab33bc8b87bac18f15434ce18b1545bec3e61e7f87b0e69925622cf652a26163fc33e665ac2cfb4547d83ee6b0f454ce10b96c3c85bac675a829ccf0f033ad59f0b3ad2e2172b1123da170d69814efb879de7fbe47b0df0b4598ce24acef10b6988f1ed170f70a54508f9035a548922ce204cd3e7176cc58ed3284e17f845a7c1c5f3150ff38c35f6a3045c3c44c35a64358a1669722c2258e23d16958585534c08526d2616b31fe2961622c8569b1c34d4f0d288a71518c88585a7c10a44c65da85b1c0e6cf8587db3e1b293881c51622e1611e851a649c3ca34acac25c8b85bbc45acdc21197d90b232fb34d169f059c2d16ef2163ed1243852c2cff45b1d42f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Impossible (0x1000000004001800206000000000000000000000, 0x84210043128170880000000000000000000000) :=
  checkBlock 8 9 15 0x76c343b61aef045b86327c99e86bec26a6294af9a9852d4dc2045ad4e2ed6999f0f18e232fb459ca465c27782663a8b08b8ab95a6ff10b72a1a19d8e24224dfe48a2c4cce2c77683ee428b42dc210b385fe87c8c388ff0e2ed22d1a6e94e731f622dfe0e28b4b61e6ea4df2870ff5a869bfd4a0db2d7c9da07ca2ced87d04dd908fb0a74ba2a989128d0e60ef39ad532cf08a4c88a99d1a6ebe407369c551a3fc0f6d390c3d0b242ef0cf42c7b234c619e759148d3985f1eda70d5abb4e24546789721c348e2a722df32d37522952460cf4699dfe779ba0957fa1a5548877bb43bce2ff3856a3e41cb1546a32ff385f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Impossible (0x1000000004001800006000000000000000000000, 0x84210043128170a80000000000000000000000) :=
  checkBlock 9 9 16 0x779c4474e2a310f4cc849084cc850d4490a0ff3d877478d68928877a244561e27c7b7fa2c0cf2108d8fc35fe75a8c0f72187a1610fa99149f42c8d8691594a54e2ed091c852a0e53dace1613a4c92b217fb84858264ed4ec849187876c3d0b21691215ee08991a5c265670f0734c90d1f619e1eed3ac9938872a5c24721349330f70a547f8ed1deff389c2a35ab3c215a6252910e599886ccd464abeca74683de1f3312a51a3285bec25522428504f642a2516d352859ccc1dce24891a8b0718a94314322cce4ec3e42046c54e2ff51bedf21197d8296834369c841a6a7235ee07b8cbec14e1e7b9fe3db4e4251045a3444bdc9a11594a1c6e87fc65164ec8487921449baf722a11715485fe8ca8df6089375ef1945425cf721023666a37fa1e8598c46915485fe7bca5a67107dc550f42d2a0f98abecef5182ce1e7fc643eca33dc3487887a16330b7ba45dac71422944994afb48e1e0a590a2442d0f22eaa10a8b469c41c51a52a850e21afb5184b521778116717dc85f30f045ca66643dde25dca12396b9448d32ef7bc2dc2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Impossible (0x1000000010041800206000000000000000000000, 0x84210047128160080000000000000000000000) :=
  checkBlock 7 10 12 0x235fe9194e4a962fb0bf23d2a2849523dba17edd0ed988fb6eac4a14698b170a54c9da48d620264ce477fc85f70b1fe1ec859c2ff4c891c5d7e0b146c5c8b6e819d0f530ee439bb231174391785a3c43862a249521c8d918c52362ebf16214258cce161428b13590a473f70bfdf713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Impossible (0x1000000010001800206000200000000000000000, 0x84210047168160080000000000000000000000) :=
  checkBlock 8 8 16 0x399de991de890ed87a2a7f9ba7122e126e18e877a14a56ea1a1bc4751a48b84dd0771bce1265de45d8b210e17f9ba8b8de7127c4c1f6ed0f6ff3987694485c343fccefb375261ba4b21e931bcff8981c526376262b11a376267b48a1c1f6ed8591500eeefa19f70f4353132bb52d1de3ed1789b74e214a654b452b7522950a19c5da385fe7392601de1e7195a62ed858ff02aa648d768e1629c43fce2957d806f32a646d234a162b8626bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Impossible (0x1000000010001800206000000008000000000000, 0x84210047168160080000200000000000000000) :=
  checkBlock 8 7 13 0xdd22a1050a510dd31c8444d0ae12542551a10b328a3310c575c8462b84f699034bec22bb52a1ba9319e769136ea546b428499466e8df170a398bb44a863bb4e17f8de5fbed0e12a6921cdd14e37626439471f0ed9892a70bfc45546262fb4ab3c6291d76932bf469c44787db15150e246b76260c58b98e8d23d4618a8d11362a657ea10ff91849bacdd8b836c35321ff3111591898c8d0d85afc7fa2ee7375dab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Impossible (0x1000000010001800206000000000000000000000, 0x84210047168160080000200008000000000000) :=
  checkBlock 9 8 18 0xa78f9daeb0bf93bec7585897f2776c2c0e30d3294a2fd8a4a891a1c9553a8233c5fb15f60ca71254328e24aa44a5086a452a4384898c9558a15db0f0ef8a9ba1c271628439c5da1ec89539212c4c74c891b1445d8a86bec4d4e2ed5190d0c7389943b4f6a51da7d86b21d4f1548862bacdd26a3be2a528e1224a12958a195bafb0a58ea641ecd643a9cda14a1c58b0f07149c341224c9de633d8870974290e510f665374e2ed1d63fd0f91a9c1c438642c5a982991e931fea386812a8538bb428d2e47bbe2afb21cfc3ed8a09137c9c4ac5dba17f3105f1bcef5897f0b7682fcca46cc410efb28ca2468eb5fa461a0a3499dc17ee79a94a7f87777bec6f07f9df0d488bf3fc37bbd62ed8a84cb1406536c3d320bd42a4ca58bc74145260954c9467da4c6f38818ca246cd43ed0e5197e9348c3409137cd64edd12a02fd46514990a772f43757a95264e249c2fd2b174740393ba3446a565677a3b0f5884acc42c6630b0e29ec3c439464ac3522eda882963a23c8762bacdd08f6e8710a246a461a28c1ce933b91eef8abec4a84d515214a2775188a9c443cee47a1495588a321c951ad22ed048d7e7b23cda999f954294256a6376467b23c2462a4aa8e2e10d9aac4434dabf294954c88d38436a1c988438e4ff295229553877cf425562988ef25439e4e58cd48d48c3452b75f72d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Impossible (0x1000000010001808006000000000000000000000, 0x84210047128160280000000000000000000000) :=
  checkBlock 9 9 17 0xa74d8439ee9b528a78b89e88aa35624d97e6707196b7458852cc536f78fbfc10a9b3163a14e9b2340e68d8e922ed3163f0f10a5543b6aa65058c754e3ddda85087a1b161e07b53cfe2aef0890e6369228b9a9170da285fe8922c45afdca0ef0f09922c27516489966add454e214b1d09929e1b35039923354c81c4ff8f97ef745b7422dfe4c94e5fb951a0a7349320e69990904133211a66a710bf458672fd32a12461428b5fb958a21e7b8dd7f9928b02752e39a248b244468f7459966a246731bd8a9910a2453a2752e398713fd16a777c4c0e30d9b90d4c889c366621c2850e2091548a2c3dd8a9977a2e25c9d2348fa1a910b14b9314c91a0389cd1a6722c98bdd224e994489df1521a1c6621ef3148a142247ba448598a95da72c2c49e265181ed22b128c48cb442c9143a2e2a26489a1e1a62a869c420a858a0909c4828690f09d93c35233522e908217218b9c4c998917489628521a4cc77a8cb148c544391711a874894e51a95da18b211ff0b2fcb1121348c58b95985cdc3588d58a9c14285012e51aaa2485909630b26250a35fe142631172ba357f1372806b42b964f2121c267350e528e6635a35fe2472177c4dbafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Impossible (0x1000000010001804006000000000000000000000, 0x84210047128168280000000000000000000000) :=
  checkBlock 9 9 17 0xa536c4ce505f87b17e6f89a2d324299406d45bad12c9012f0f26a72c4c8355282a52f422f133be3a26a4536b25120e68b09329429493899f66f459ca654cc84226850fb22c866a44c9906f29d0a519a428cd3150a375c347a44c89a2ca32643dd3a519a412624e1e51cc5d60f75f8bd73a2c9d116a389c7451c542f50a1d64b458bd0935e9ce8b25d0e06f9bc4dee22cfb51c34ca21c91bdc3dce643a5c0678b98dd67ba8c28e2a1d71f42839e3b1311f1cf1d42a1ca32fe6a1dea349a2d1a0bd75a1cf71135390e9701131f8ba2a6375a8c22aa32fdd67b887c7422eeb8ecc4fb89a2d9271094bee427b97e1328d8e853cc436a74a3077a8df653821ccefb10aa74b93a14f0f1ee4a5f665458f705fa2d268d8e9c408d3898d2e05fcf6a67390f39e3a729948d45a662626616e1043b24e575899c4d0b1137bb24de0aac9385f6324324e7130733ba1cbf07742912f74e9170a58a92187a1c454e2bf09bcce2e1921954b1f073c7ca71719252c3d0e1f68fb257e7bbac2962a72872c85ee4557f0b1ee3de427d8eb192858ba521cf3314a24c388dae73edc30f21e4694a64bde6a0bf499c41273d20893388e644954224de398e29d07792d1a2247164a163a10ea53262a2647bafdcb134580c943994f613c5f21ce31305fc8e26fb07b474be24dca778851cb231de934681125f31c7c8f64c5d46a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Impossible (0x1000000010001800806000000000000000000000, 0x8421004712816c280000000000000000000000) :=
  checkBlock 8 7 16 0xdd39c9cf73ac1ecda992260712c4ee558781c5da89245ee3dc039954ca7758bb52a72a748b9264d48eb8515898326430b2341667795895a434324df6469c48eb861e4340274914c995bb35254e2265c31321a89c2dee23e89c843ee86598e647626065769ce64c7c89bee2a711353b63e8d2270b75a2c728eb22e713848d4582465f0eb93b24aa46a2404598dd71f8aa2e7176824caa48c542b8893848d72c4d0d1273d9153892270a55f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Impossible (0x1000000010001800406000000000000000000000, 0x8421004712816ca80000000000000000000000) :=
  checkBlock 8 9 15 0x21f2711e53c4c85936f722639d13254ed8789b29c738e77694e8744c19d4e262c976a55d602361f1386a9ced7b9c414f138eb8470a6214e67759ee0ab154749211b1d3b4e121e1d7138b9da1cae153cc4a23dc899cf1721a339ee70846c8d138ea9c86a62ed38ac4126ef87852cb42c62a5294dd608bcb61e6ec8c86bdcde262a543515254dd76a448987bc8d364b5de44d33708395127b94425662b129442d0d2ca2a3dc86bbc953750a91768891134291a359ee511138eb841c27b2352a05133a3472b850ab153a5c1daeb076c3d1375a1c8991f44dd69521a1d68742a2a4aa34e2076cc50e2352a71224a52267ba461621624d0a4a9c5c28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Impossible (0x1000000010001800006000000000000000000000, 0x8421004712816ce80000000000000000000000) :=
  checkBlock 9 8 18 0x714a9ca7b08d8a836a65ca23c3ae1a6ebec3ed2d374f646a9d2a9714e3780e66f4ac4dba910869cb3303194d0f99c4cde0ceeb3948d5389fc549d7da14a31121626f4a816295899bd0a4889907133bb61e0e53b8f6991da91215eeb3113448b114258bbe1e42ca73b41da7749ac5ee1daf71da494a8254e209aa54e3136eccc0f7449b62618d4a8a877c4d2aa70a204a954751538bb52e089cd4ee890e69507b3492a22a510dd7d890cd5da554498c1fedd7d886a2afb3ac3292a8a98dda715182265f3d8a33b844dee4ac84da07db766b2128a2409f98dbb134566a85a847d83ecc608ba4ca776a2a63248db594a8eb455467b842cef7bc3447e6a8eb7515899c5163ec0f791a26ef8ecf408b7dbbe26dd02468993e3aef9e87bbbdba8909b6ea3b3108b98a2e018e3e9587d8485cc5da11d89a2f316ea2a710ef8b9351c5162168b3ee2a08745c5c3ddde93c4dbaa11158b9f604ae6a9587809f85bdca39a8e692551c4454efa4c753176ac50ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Impossible (0x1000000008401800006000000000000000000000, 0x84210057128160080000000000000000000000) :=
  checkBlock 9 8 17 0xe53bc678cf99cd427d925f98e5397323058b1c4693f19384920b15ec640dd42a966210b238cb1da6ff17a3ec4b966ef0a73be461df23959f67b2366a31cbd5287117265324e119e570b334cbf388bd2cd227b0b970a352a1c277a14d30fb9a83db4cb348d8e5e9941c3237783bcf658a55a6c9908c7026ac7a4a1646ef2963a484b11661ecb363a4434cf6e1069ac56663c74cf3fe330f13a1237fcc4ca1a6955284788f989957e5e8ef26a4d12a8f6488f034cde6763a940919eca2c70852691ec9a4bbe3a23491bbc48ae49a9ca429de3717a2c463a466a07b5fa7cef091bbcf644b1d0a31cb9729343be6a72844af4eb3250a8f0c22f57248a96330b0324e248a566a11a4eac431dfe77a4418e9144858afc9f59a623702e52f374c6668f8588ca2ca31ca9709f254e60a74593e550aa9544b2442ce6071999465144b1c28c90a24aa22d72bf077b253a42b3df6233312c4911c49aa1693af4cf2164684594c469ccb34283dc9d46bf758329c4950e258a149a9194292a9108fa449b9da1614f35255129883bac50b59b1c0ee51448599c4ca9a851a4cb14ab25a70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Impossible (0x1000000008001800006000000000000000000000, 0x84210057528160080000000000000000000000) :=
  checkBlock 9 8 16 0xcf0cf9b93518a5fc8d3b7db8448c5892e52ae44cb15f70b04298b49778856986491f21091b1485a4bbe160ef0f6bf34d66992f429dde14f495ea1411a1be5a64a5d237788b039a34c2975eb16271d0bd8586382f696d345bfccf6e89f2cc0b985a15ca8793e6f02961ebd698294c2c52f5330bf599de62c74ff898bd17a59c742e54ae585a2c48dde4f9ca11d91891926854b94b135ea9c27d4e2340ef5591a148b021e6b3f89b1485ae5cafb70c644858a7789712e9d2c5a60d2992e42352afb0714c89558a74a3046c4c9e1de9d4cc759e5e8cf04fb4dd66799263cec4b8956499e6f0f65983b92b135f92d6789731d9299037a5d7213e7b63825662c764842afc25d2a9aac4c967bec224b33ae662e4915f92644c0ca6190acc898629b51f3164a2e1619f0f18e1933133e770b0915e9921dd2ed306198869885a1513212457a0399de670b04fa268a2252ad364a2c33e1e226c727c44d9212b315fa2e169929dff0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Impossible (0x1000004020401800006000000000000000000000, 0x8421005f128160080000000000000000000000) :=
  checkBlock 8 7 14 0x22c0e28b64897679230f1195c97eeb04ba14778790f45aec90863c2d6208b5d98f213897e05fc2d1f3124447ac444867aecc911642afe624898d2a17e6b1cab11c573330eb31cce3acb17283ace248a553d2fc2e53e1d6955fac6a22568ba54ef0bf33ccc9d879330ef63992952ec25616779772108d99976bf459cc12a8b64872ac4955c88b5f825d62ef09777b9443dd60e28d67a540b94bbfcce5fa2d7693116262c77f917116c92c4b54f85fc9c5a9929f0e28d2452a45dde1167117e89122951cae727c38ac572a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Impossible (0x1000000020401800006000000000000000000000, 0x8421405f128160080000000000000000000000) :=
  checkBlock 9 8 18 0x123270934397e0bb6792e52cac38b1c22c7b709de46ae53d4ac3c2c5921bb3f2ec2c5925d873538c72edbb273186501cd4e653d912c71d6bb33c67ad40e66b2ed8e5896a67b74e21babb77863a6ce1064bae6a52a7a67d0c458eb2957667844a2c9564a4e1e48c44b24a524e1337f86332b1c45aecb538852aec52b1c44b2422592b54acc6172103dc857e5d826a5551b2432516116eb42afd3e067116bb42cc58e0c748c5ce517614a8963831cca9d2d5932104ba458eb1538879cc48d6251b1cb52eccf7781ed468b0e12c66a9f146e55cc641473f5c810a5558923354857602259321519553e338972469121422642a30854d94a2951a0713766a874899d8e0c6850715f992a31cc33cd639aec244b15d92e18e5c98431cf69151cfc2165d308a5488e20bb38cc51a6499d2a05d9c6c26e89151cd45c919234b94c4e2bf06eb24bf2894a2941ed4ec92d4bf448c70a1a1d765fc2c9f38c8414ac7234c264817ebb858bb46cc4e25c87314a3bdbac72e522954589508d98852a1423662952fcc2c712ab92ec085779314a9257614731638975cac5cb15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Impossible (0x1000000020001800006000000000000000000000, 0x8421005f528160080000000000000000000000) :=
  checkBlock 9 8 17 0xa302edfe6d89946ef0294c32145b145d92e1a58e0c752c4c18e5dac626ef26c08f4ca54b93bcb15d889a24951ec91ac42469524713aaa958f0b7f822cf64bd541ed4645afcb50ef4cb14264da4b94abb0979381950ab93bd770b708a50a38983da8c8b5f846c8c97294295232350b89a85761168f14a25c5d9acc2439465f851cecd2855cb8632e53744f8870a321cce21ca345cd58e21dde4a81ba5134b1cbf17ea14c5ca284285ca77aec518a34f889a85cabf7385dbbcbf0b530a559e028a2ca3085c853128942bb12e22531288369ac8d216953091350b1dcaff33d4a22e242976eb3d0b0255732d4b9469f021d2f3f7f86d11eeb6784b91e850234a649284aa771bd76ef226c70429ddde1dd1e215421a58e4b8a32161cd1abb2fc4a8697788746b1dfe1ba1467777aedcee55889f18b170b14a875a2c22cc6c79a8854db75931502e6267167822e26519c42fd1691738911465d85da4516e73965211aef08d89844c2c7b72b1cbf1de2549abbd6a5fb3c5da265fb9d3231c4b9155d84aa7c4bbbd8ee504ec4d8e5d8a312f0b26c63a525dbbdcaff3ac8992d7593acf089ced7210ae5758853954625c3bd0ae51dd76e758831dfe85c850f2c5930d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Impossible (0x1000000080401a00006000000000000000000000, 0x8421007f128160080000000000000000000000) :=
  checkBlock 8 8 16 0x86b948caf447666c7031cee6508b6397b1507b4ead4e212f0b2949f051324c2359ed3239472b1c0ee3da2caac92941c4f6b544c844882ecca7b11e112b52f4c73b867132772963e72c2e428789082361731638dd5e984c90c92a89f1ec5da3662718a88ad6416a41ac9765e993210658aa2e11a715d97a217212356a0ee7164cc43da461a9505f4a87742839e66774488aa544c6670d3bc47d163d91321388774552111735890904f68904a9acbe0f695232854f82562b31469c486a458e04ee3f212fa248512e44a2a7108222a9f38a5592a310a0e2971214e9ec854a9150734690ae510a46833cc5173bcf6955d8339dc25e2a8ca157a23a8d2444650a2f92a48c8c1cd1a42c548a9154751a4ed0a48a5c8790f39872a8c47c82952f895489ed8eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Impossible (0x1000000080401800006000000000000000000000, 0x8421007f128360080000000000000000000000) :=
  checkBlock 8 8 15 0x709ec70c848d33a54326420f73f7793e728465224aac57a9719e2341c51b154a8232c92fc5c226321c53a46afd3e263172c5caa30973d817e638fcd44894f1921e4890e9b2320c31522ab18f94e8d338949c51d3bd194e91572b1c17e674a864ccc4893329572870c9908bd3262a87a5447521988434ca6491b318a849c661e3dafd16132b521442ac40ce9b99a549187758a1e112324c321459cabd049a1d16b94b890a33234c486c54a510d9988d438269cd2a0c998c540c65f98831cc62b335fa2c0e27799a469d12390a1ae563c2c395153d99e1199099c396424862b0b49863c650d51885c348aa1a21b2b85858c2ce15e88aafd8e6710b90a2a86b94435213285cc2c10e5f946170d8a9c22144a90e713852e2166f52a2e662432b0ce06749a149524562bd0589467b8c89514b194c4cec726285b9646bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Impossible (0x1000000080001800006000000000000000000000, 0x8421007f528160080000000000000000000000) :=
  checkBlock 8 8 16 0x123130b13264214b4bb242d52e67cb6260254f68fc85925da2c47d92b569c3412a8d5c962234b15197a25aa763831d165aa1c952c6164745063a31d62a711ab52f6264845a838ad5464aa34bd10a214bb8bac5a715011ab569bbcbf089a5c9108d858e217f1f9aa2e6607145c4d4ebd8a84cc2c2d5725ec4c4c56a5e962d386b9c51842cdb13226a37789f1358997f2d12e9194aa75eb847784aac4bd246ef69801ed3258a55764cd2363d56832b858146695f8a36794ae1028a24d2d342c778b10529bd767b69c5ca70185a67b9aa1634c21cd23da541cd76699169970ad6263bc44d76a14c40d3909433389a94899136989f42e42bd044da6851cc5d8bb699be661df230859b8a32edde6eb4e2e31d4eb18a8216bb5aa647784b59e998588d1293d8bb2e62b1769ac61ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Impossible (0x1000000000801800006000000000000000000000, 0x842100ff128160080000000000000000000000) :=
  checkBlock 8 8 15 0x11301928ba1c3e4289c745892d11e96aed0f8b96a21d17150eb31d0e024d72b15dc5c8b8a844cde91b8412acf4caeceb31c26682b190b94264a19668b6396a16a715d93a12224516b91212449ac725d0e2568b3942ecc932c852a13b23042a759272849c3d729707b4b92206f598dd3ac724210ae52462abb58bb416b1d6492d6791518a13b0f5391d5aa5c67a8c8b738254f6bb2441ed3a2262ec9048a34bd89859c5d62e7028cb138c562e1ca7b2d41c4913d91a95093a5d0a12242c3c4b92a42c7d1712a4892e8baecf6b19dbb5a604acb523131133d962bb0b58c84c9c4b18bb3dd608b64acc7b44c8f096cd59e5ebac2f62617b2d2d490bb52a1cee558aec25dda2c43092172bb56689b1e170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Impossible (0x1000000000001800006000000000000000000000, 0x842100ff928160080000000000000000000000) :=
  checkBlock 9 9 16 0x1dce52f4972fa240ee5f649a65d9ca06f59a2d6a990e61cc8cb1cbd458612d412ec73288b5ab4cc61169325d767111e448225a642acc9f64844a5d7a059c3cce852741ecbe89639ac049aed16713b9ca27421e6739a34e56381ed158b8715e90f5d94a8b3957287067489a62d52b45cc998811e615aa97310112415ab4cbb319c423c6f69847aecca918687081dcc2a56388a9330f11f31435766523e19c459bc9f23e628688f5dad42cd6a4581eda64d44b26429521a25486b952e4540ce5d3ba544aa748f090cc49219c125a69f25d66455314aa159221a650e24653e4b92a25d1e850ce22a429461a12eb98ca457a2cc435226310e4899c4a817ce67b0f69112e85255a64ec7c8aa3a246330f0192734a97cf643a7d8e1ca18e714b932489bc3ae321eda70f03bb9442af4a61bc7749a3d76b103dbacaa17a8f31c23cca64a54ce2140f70d2a82c62a91cac9bc34ce9508733b1d7612a42b1d3a117468bb38c5426642eb10d478909941450a27ce3151ce2f66eeb29ccc0a2eb3385f2e4e20bec7232233150e2eba1c3cb93d98c0ee891198785f21ebb324e315a1a4c264ee379214549a1333373acd16bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Impossible (0x10001800206002000000000000000000, 0x1084210043128160080000000000000000000000) :=
  checkBlock 8 9 14 0x23c42a12ef08b42c7439867458715ebb445d9e09744c85dedd0ed89870bed1707738bb438a2e1e0dd85bed1e87085a1f2d7a9da6e88799e630be47bbe421db1306d2b831a24ee264bf0f08b1b4ee6ebbc1a4ee0fb769eb17454cecf38a541c5da0e13b92b1347873c5d9e22f094541ddda8bc4c8bbeddea30769de261dc3983b83b9cd2af57d93223a731dd09768fe1e0ce77478429c42f8da0dafb43caa7777ac4425ea10939bb65622c45a5484b74456971704c9b43b9c28b7a9db0f859ce0629de1e849cc6d12245d16530e784a2ea30369a5ea3d42ba8ce21cd62957d84fdf66d1094a87372c5c385f60e2ed39546399dc8b870c3d1729a2e26bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Impossible (0x10001800206400000000000000000000, 0x1084210043128160080002000000000000000000) :=
  checkBlock 8 8 15 0x3ac25c8b3d9130f02648b242c57ac3ce72f85b21e25d8b2153812c7b18a2c970ee2fa248a9ea85a440be8b3eca79098dde7910f539f68704c97e163bc0f28990c3c396430b31831a2c079375da5f319ec8748a544a8f20c53c97c773ed2e18a70cfd0e37470bbc384bf0f4584552270c7c8a9c2ef0a1469c30f3d90f3144b916ef14e2165f458a13ba241167b629cae129c4c1de79899137d83d98a7793e2ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Impossible (0x10401800206000000000000000000000, 0x1084210043128160080402000000000000000000) :=
  checkBlock 9 8 19 0x84a55333111e4c823d0a399952ab103752a6397cf691093bee2a738a30eebf8b8485327b2148b0a724eb1484e6950794a94efb01e4be7b4c922122794abd61e6301dc06584a1ceea391c4ce7123898918abec045612875192323899ce5f9f8952421cd2a51c5c28c6e9cc794ac4d9e3d48988abee2e8b21c455d67d8fb8b9231dc8b9ce26955f821563090bf45c5450c84254ee439161dc8b2982c542770ee8b39c4c2c4a18a88522e4248bec2427922d324888522c9150bd61e710f5848712c4957d9ce22afb09173b3c49d157dafc8f8b850a8c9124ecf07b51872c5ce6bf23e2612a10b233b91eb1212870c73d94e43a441e5624894217f2b03b9e5624397ef53883c871286465899e771ee264240e27b84ac52a7387a3414e9e1dc8a89590c5d7e2f8bf455210be162733b91e9517e0e68b8aa42fb0b126b2345e1231e2af587c2c234913c87945d163b87d9dd624780e2212dd4890a7b4a87b5891cc60a145c7527899130fb4a9dc8f5188b085849214588bc248b27c4ca9a2e49d2189a162433d7d9e43d4f21e42361ef50ef0914e679ece243c5ec251548a540ea5f8483892295899f68ba8ce6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Impossible (0x10001800206000000000000000000000, 0x1084210043528160080402000000000000000000) :=
  checkBlock 9 10 15 0x1171f33c2fce775847ccdf70912a255464392117f277d9df17022e6684cf58a1171d0a184a3a8d07384a3aef6e870c252172a2b13008f58beddf2b8a81eabf96a2cb142616265090c543becdd2826ec7c9f839b16126ebbe2618a872c53b33c1b4758989907b7082fb85428b09936a457e53017cf6993ed62085a84be8b5f92a630a78999e117134392a12a9905f7ac256273878162ef7d9d7150c63ed6222d7e8f90f0b048becc61c28b18d7e4392b0f0c59f9de08745c3c7db950970c4c720cf8abec08b6e9c51207723df6e57094612a991ba99a2e3e4fc6ea546eac4a377c4c9735062c4e4218a8ec3ceb394dd11f7585897e6326a9587bd44fdba12946afdcb13848dd1ca2550e21c7751c4c94c25151ca374e5316121c2970eea38991407351c4c7144828e2f5b18a72c4d1a48885a12f54552abf7d80e2f55f9b424ebf21a54c70b18f80b193bd4f25f87862bac85858a128e9e61ef55f98c1e5623887298e5f89a5c4a87085898c93a55ea62c3d0b44cbe639cd32062bee12e123e47e2a47e26eb08770c3d4f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Impossible (0x30001808006000000000000000000000, 0x1084210043128160280000000000000000000000) :=
  checkBlock 9 9 15 0x1ce2e296424dc42b256229c4291239c4c398f63bac445890c4c33a9cf2a57283889158c543c93709e6344838a64a739c85db0f072a454e43d152848b845bd62a71212dd43845ca494839a34a727662e54562601ce62dd4d51531627335190b08d3bc4ca71159a896c2d17455ea7158bfc0d315428f60a772c250b3c84292e2748b3a8f60ed90a1499a5ce25318a324ed2687fccd0b0aeed3891742dba73438395327b05331872c2d1529ce6850a61337a9cc1ff0b3992e5338a1d622c4459c49b85791a4f093fd1751a7c27b2308791916dd29c27443b166a25c39a1dbb0b90a5a09752842ce642cd442a95db214b61e0970ca3a9327390cd4ff84913091218ae8591650a1c48c86a3091a1d464692e48ac62aef24e1426d3188d3152745ce642c85848ca62a8bbfc93a2ac90879ce4293846a8c46a428b8abb4e20ff39a2448cae8d22e26bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Impossible (0x10001808006000000000000000000000, 0x1084210063128160280000000000000000000000) :=
  checkBlock 8 11 15 0xadc2429d223889114939a347158c7c08d5fb953529e129684896315039b74ea8a98b098fbfc0e65707b8e9e4b18791f0264f2a5276421224e90a7b5881e642a52748d43c3cff7680ed909ee1e7910f2452eb153bbc2958a12e39c3c3c8733fd2e45b15328a8c5848454c6891fe8b48c9aa467f9cd4e48c22e7612e4598c8d528570ae9991c3c11a8b0c523662a787bfc15e128bafdca0ff5091a73039d56470921272848c7d2e991120e2894b8bf0388bcc6ff3bce68b6ec4c1172112f096e9ca0324e72d43d16f50ff7ab9490bb4f214c08d3fce6ef9aa470903bd43153b8374ce8d1dce64fa2c215365284543c9dca21164d389cd1aed4382352210f9abd4e64541d592f51eae54bc24991213d87711f9aa34e539891cd498c850a11af58abb562242ed064cb5eb153757f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Impossible (0x10001804006200000000000000000000, 0x1084210043128168280000000000000000000000) :=
  checkBlock 7 8 12 0x7793bbce5048696e549e7a8ec4c7289bcd4112e19ebbd1524624d7ee58992309723b2332453318ef1f75c24728e54488570850c5419285454a544c4dd68b24612e937f8709653e27e4fc8cff03fd0e8d325eb1545ce248c24dcaff0ae49afe2610e9312709123219271545ddefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Impossible (0x10001804006000000000000000000000, 0x1084210043128168280200000000000000000000) :=
  checkBlock 9 9 17 0x11377c8c3261607191992790e277a1c266e19a82866a6772c4e12192790c990a1c24cc9908484e6e58999df62467903cbbe4687077b85232d8ef39c4d4f0f08947843c8ce211f48c96753254221e43e42511c4879dea17d884c4c5e9e5211c54eeb089c8e121dc324919dca68710a9301e5ca53429266722614e511a4993c97e498e1192fb29d0e7387864c24a72646487dbbca21927750a1c0e309264eebf75a74262f564850c3c87a4ca54397e2528ba1e87064ccd3e7780ca93284e252a1c7910b39b261f2104d5ea7187afdf632490a770f04c82b904bf50cd61ee50859f8328da730a1438e631a1410e7142a4ca587b86262430f113130bf47e260ca991318989d4c97e469c66a1135f90ea1649cc3c821d1b353894207350a1d92850a56485fa34e23ec4ecfb42d7e8994ac9235431575a2c43df691824d1699116324da892147081d5326329cce14eeb21e4791263064bae42ef84844c8443e6221e779927390bac3ece244b85173503a99d32053c866a52bace1459931d12185b94247090e23d87145a663e11a459c54e4f898f50eb9987785875cf4e553cc41fe8d1fe9929916053c8d1b1d899c422e3e3940f6bd75a9e46077c7dd6859f63148c318f6a75291d0da3aa2c89a9d93213c86d17cef11a710711d643e16ef2c8ef3857a5310b9086d44849c8444e6687b8443e42f50f590c54e2fb0ef8991317a0ca298c54a0e6eb64c84f270819616fb10f98a343bdf693226c938a2d0e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Impossible (0x10001800806000000000000000000000, 0x108421004312816c280000000000000000000000) :=
  checkBlock 9 8 16 0x8ba4c4249922f0b09338bec384e695216b37a891a27092264abedcb0f21e898739188f48df60e27b4cbac3b4aa24df60ee1cd26f51263982d9dc2556273769c61e8582cd27449dc8712a244e27375a7418c38c5493449c20909562aed7d91f03ca84c6234fb38bb51708ec4eb6ff072a26267d92b8b824e5afb7f844bb617150c98b8396275b7f926738783ece246c3d1300e2ed8999e3e7da1e7342c89a1e0a2389233504b2699c1c6421da71509233b8f8f585c55d68b04ac7dda1da95050a347776a4d15848e501c4c6956e8890e69372c243fe3e499c28b22a1d5150958f927273183998c19e7b22a84794688e9d43aa2422e7384a4c84a2a3a8491cd26771210ab1544a2c11f4d65309a5a4e09195cca46d862a9538bb626038a249f8fc5408b319213c9c63e2541cd1549d123c98ca1017cf68922a34398750558f9dd124551613b3548d2a7189bb4898a104498c8b9b9c63f0975824e12f507545912499231513f15c93768e715c9372c4c3d64e8b8918aa55f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Impossible (0x10001800406000000000000000000000, 0x108421004312816ca80000000000000000000000) :=
  checkBlock 9 9 15 0x12aef27c1da79778779e53ea722a728e584859c5444e433d7681de893c9cb1353853c8c3c944951da71093255da53ac414eb172b84ce19249bbce50b18a82c6273d84bb424ced7d838bbcf213c1c4f2ef89a9ce70f2164d872c2c9b90889913539da4f08d539e4a244c0873ca9e47153248aa62ed3891542407943a9d1a4f9f72313d4abb562eb048d2aef2f81ce12950424be7358b94073849e4be3387dc550e530f2224718abb61e13185c2443a9417e6243d1f8abb5d6910919932d4a84f11ab172844dba226dd2352210b77c556270a1444cb1858ff49b94a622644dfe8accc1bb2958887c851352a470b0e14391539485589de937d8294d2852121fe7372c4c1caff469de79042a6cef384829508aa54f611a5f3c8338f71d0eb3392d0ab153a5c43e620399e48999cc6263b412b0f31a241db133c92ac9909131cb15488226ff729e4934688b89589cc5212431522644c8ba167fa549f99b7447521254e648464c750a1db218abace208538a1c950ca485ca48c4dc28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Impossible (0x10001800006000000000000000000000, 0x108421004312816ce80000000000000000000000) :=
  checkBlock 9 9 20 0x22a91274e713769270f11342899c55f61cc245ba9712e22691254e70f0244e70f728ce43c39c4dd6a742c3d50a123157584ec4c39c3d154bbee6a44c22afb3ba2e73073368e1898ef5391343c255eb157da5ca37fac48b84abb59e255de424389090eefb43898bed2a07150891cd52a47c24438953bbed62f50714d8fb0ef2d9dc1ce26b3438339eb354a833acc5987704d3398ce6a101133bcd4b6554264619c7739a548f58bb61e0f24a9c40e2a13391e4fac443c8f318ee4f90912758a83157abec0ee9b2889f2cc3b93e714384fd138fa6284cd5154a83990b5999c43a5431a3c84a169f58bb5d621e75bbc21c73039bbd420e685589dc84a561e1628521c27d0a39a55d6ed3753a48444caa87254254ce224a7388539e53e09542e42509ea632268a9f618dea7102567b2145dda7a87aa5616ef87813d90a54c622a9538c3c85bbc9f759cc1de38a7ca211349c3cff27c43df61431d75bbd0e04b89a1c674aa15163d44291342dbb21096b752a3c90e7108fc55d60634ac2d233acef7aac4374958984a9de1621e4262685c85de23f133bcff42c1cd2a7738a2c07952c75dea74b822a7776c4cfb03b95df69f0b18f9157d82250b3f4549f842bb63e4fd9eeb89848d1576a13130678b88aa2e574fbee4e632969690924e8a91d4563e0e61dd13337f8254cf334559eed89899cc4938ed8aa2e9f7d833d0a9382ac7e2aed3ec10a4b98c8b8f93f09759c546c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Impossible (0x84001800006000000000000000000000, 0x1084210053128160080000000000000000000000) :=
  checkBlock 8 9 14 0x17f0b1c20993cbbd336482d5df4b62839532cf58a5c0b567bbce58a862ccdf6a31262640e12199e62b5025c8b98c2cee67b243ed7e0715a9626767c5d2a1c295132b1262c511a1c2957dafdcb0f0529dce52981d4a6774386491a734a90f11b155f8dd0bf8cc3c2fc71245171576813358a5e530b45c192bf2c42fe17193884b85fb243dac4e7314ac3c0a36e92a6798a5a5888b8b8bf254b172c55f6c705abbe2a0e172ad408b46bb62ac74a8192718a8267294ac55dac7314b539546d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Impossible (0x2004001800006000000000000000000000, 0x10842100d3128160080000000000000000000000) :=
  checkBlock 9 10 17 0x3bc99b1c5984cbbcb35ab3c38819f3187d256607b4b9c5de1167763b243d90f7793e59823b0f3c94487a128a976712458e8704c4f2732cc4c491848879de718aaedda2640e68d7d8779cd3252922bb0e60bb314c90f70ad59e117678be6393e7325c1327939816a79879cc5aa5c673192618f0f7d845d6a4bcc529679c44ae66e164a540b34c87da14ee730914c99e1e18c3ae6a9f0eee53bd2e12ab30e6599dc8f1094f9deeb26a77a5d920eefb0beed23c234cf33a64878676791f1721e0ef157693221e7b11543cee973ae12ef0234a65d1ba933851e07994c25177788ac5d2367b957608d4b9670916612a46bb4f603a97e12632cd2e08d2f8e3093ec07b9ac252e8a9665d12e4ab24255668a91aed39c3c4541d4c6972e9922cd1576bbc095849ccf61ca738a81ecbafb4ba7d8eb10637580c6ed8a864c561e8b1623d99e26a7b37516bb8b83b52a85050b250a8b04727c77429228abad66262bb214a3c542eacc27e62212dd2127b0952366698c54e25988aa349d21c42a7d62ed03aa2e2a1ba9f454b342b258ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Impossible (0x4001800006000000000000000000000, 0x10842120d3128160080000000000000000000000) :=
  checkBlock 9 9 15 0x8a9c52a17d46dd089908dd243275d83751594a541ecdd44c849163b4cb30a394791afe4259bac09569bb5dec90469cc39a54bf136b30b34c91a07139a652ab5918162853b8791cabf2cc11a9598a2ab139c8c264f2bb8b82d50e4c4a12c566eb058c75de4c4a12c5672331c4251591c5d922c4bb2fc9509dc85768b07148cba13aef43921072c8e62d33252ab57081c5d7530f652c5c8b82c577178a83dac44c84c98d76699e4504e6079919c5760793dc8d1569ad64295023c8e9de42b56991522a52b4d76ef1120eeb12559212a635f88c99d9eb30914d82362f151213ca95760f22764f1dc5744c849169b1ddb0f0a58788d0759c6430f4a92122e9f0f61ee2e22aeb4f9c41e62a43e2e955f88924317243152c493848516718aafc485124854a24271244b18ac3d8e0f69f0255ca7b5f9770f70870c3d09045946ed8aa129f0a35f8254bf45a4e1f1724e8783dc6515038a2e2abf12b0f76b1d9212e3b62b33024d7658cce520ea589c6420b1319dc8f8b89ac84176792d642ed26a0b12ecc43393b35399271787a559efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Impossible (0x40020401800006000000000000000000000, 0x1084210057128160080000000000000000000000) :=
  checkBlock 9 8 15 0x17b2110e47aecbf1212fccec71165197e2fdca14a9163a3431ca3318e675a7c27ce65d98e5191eb10eb2edca1ca953758e7781629f5c9233531e3231c4f91a71284919483a90b63b744a89f7597a2f4c9458435184fc9f9ab75196395431e32a5908b908653b1ceb28c45d7e77890bbcbf63a1f0b10f5c8955d898afdca146ff2165dafd8e8d06e94e634598e399d69f0bb4398e5191e13eeb31d0f398eeb1af8ac12abf1e4bd72a42374956389526a72bfc394bd458935da428f12a262bd485165d98ebf858b92fcbb0a1478735fb9422c38afce53984a9c546c7468634fc1e4e60ee47954795daf40954291a735f9213bb94254e63bb1d6203968eeb374cf4296a63216172635f90e3ca2c3968e22dba679cc4a9721728b6e962a34fccc3ac734f890bac38992a30e6bb4a821e7139a1447aed7a17e8521c234b142aec3753e192712452aa39f82157e610cf2fe62712e49103893e424a823dba954897e5daf421c958784692a715fb1cce0b2b90a7759469f0cf2e4bf39838afcb9518469c4912957675a541230f3ac8baec9ebd3c85398c31e8214b1942e430f0bd2a82f4f6634496a8f0c93acc7909469f21e4a450c85765a890a548763bbd1624289242759e49113142ac411ea7288775891611f3150aec1de85909464852ac70631632189afc28d224a96216291254a33d858a63373cae5ca57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Impossible (0x20401800006000000000000000000000, 0x1084250057128160080000000000000000000000) :=
  checkBlock 9 10 17 0x1e42867a5f83a97e7b2958e1cdbb271ca17f2329477b764f130bf3192624d460a34fb24bf938374459ed4e9f2fd8e678b1162dd294cf3bd7605dcd52abd11622dc21c2855e96a5da3c1cd76cf22e1173f147273181ed128b254e21773549dc2bf116375765a99eef898759928b31ccf2941c57e4d5925296a679ec18e553dac40ae8502c4e67b42af44a8ae5389944b1ccf2d4aa26c1de7944b1ccf1debb52cf61e1930f0dd214214f6bf43e2e13a7b2944a90e39b75dec70ef529ba47aee172109aafe4210a116a35fa24eb33d3e10f9a95c2fe6248a258e31c9f0f6b10ea2250abf5e83ae1e0858f6852a9c3355f94a5dc844789ac844688d508a32151331051a24ee3d8e6e15f96ae521e0859acfd16528a55daf62619c489cc87aec2162644d7693843a24eb33ce62b05dc4dca18f2304fb1c52aeccf98c5e4217a8f1129f938bb072c84b1708e152af4cf12252b1e1e57538075a2d7f339aa7c23cf62fca30a35f9cd123cb94b1099a251643ce693af57319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Impossible (0x1020001800006000000000000000000000, 0x1084210057528160080000000000000000000000) :=
  checkBlock 8 9 14 0xc712e25d2363887a5c9f5cb9443e4258822d228f6e894c4dde5faf48a81cd0ec73ac38a8dba13e2528b12a9f63b7616c913f162c78a89506d918914ab1cb52f53d02366715639dea36e822546c712a992fc17e913caf4399465f8469cc7b25d8eb172bfc14624d76dd778912842e52e75ac49972858c6472c9c99c4c24e9777aeceb5eb9c7787fa2c2252e44c53c651687cd57a22448e3246c4cb11129187f9ec8948d2abf0a32c50a0e63bc4c85bbca744aecb572827d173f13545923519ec2fc9f1484b517213885310b90a4e7777a241c47b279de4fa160f73517685bbd0f89873087c84ef42d16714383fd3e4951a5d8ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Impossible (0x40020001800006000000000000000000000, 0x1084211057528160080000000000000000000000) :=
  checkBlock 8 9 17 0xef87a5c12677728e5129369dc8f77a1ebb2fc05d3b922ef1cc4aa7dcac71221625324d763bc4998b210e65cafc29ce6126ef5dac5ca29c49a2c3948b4fb1c2c4a649aedba0a53ca27210c74fa1eb111622d7649822cbb334fb74bf0b109189962bb31e82ef85af41d458a8c8b3167e18b2d2169f98b2963846a1c77a8c77821ceaef5192236ac409521d1b3f98822e7f314baf41c516438a30c209530c2e829494e6709f5190e4aa2d1a21c4a90e45cc57ac76e8112dd99a8c950912692abf0d2c50a3a0885a551363a9414e8d8997e09746a17132fd22bd10b3d90f5e97e10a4a9dc9763ac5caff13f5893f4f88d0e647ac57613f217585c98c24ca4ff02c642633cbac730f25889aac44aa42a5858771e652bb77b3c33e421fea33ac21c953384298d3ec721621ca34f91e8b33dbac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Impossible (0x20001800006000000000000000000000, 0x1084251057528160080000000000000000000000) :=
  checkBlock 8 9 15 0x5292629c9362a14bb12e1de9727d8e031ae52eef5d863a7cbb1730f5ec2c25cbb9a8225764bcfc52ca51e2949709753b14b503bcfe6abb77824e46bb49d7e0955c858a4ca54291205299cae850a55c9ed173b87814a49a5d7262c3c4985d2c5debb85b8414f0f2fd8a0975c98ab54f8a50974f97f330aec4d162c6670f27e4592e10a6953b14898c526a73458529b452ae4a73152e2c487a171311252a9d772d5e808551afe268d0225768f08b49afe2e7387911321176e75380e6bf48c5d0b48572bd24625c4bb14b58788b09ebb2d51e0e6852448b03ba8c8b1ce6a891ec93a43235f839af4bb538449744d61e0bb36a248547c4c4f91ea30f6034a15465d9173548d12bf5cb85cb19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Impossible (0x80001a00006000000000000000000000, 0x1084210077128160080000000000000000000000) :=
  checkBlock 9 9 17 0x11f4a88ccd562bd12a5196228cb108d3d8509e4ee4f9863e4981d66f4123412a51d063ec7458899d42881ce3e5f62a356a162970629854624d6250c540f69f8a91228d266ec5c2467a3747b2452a5086e94212add949d422413e614bb14be4596a8d5187b0bd9bc55631f84bbc26b095eb844552a28c94a5412a7708942a2a8b99cc62e030c768315778455164a82862a894fc5d922133111e9108b214953ca7c21e734884993f1542ac57a14b1d17b094650f07106ea2cce612441bb3d8fa6273848117314693e718aa543763a1238f986124281dd126494447d1a2628d1ed2a718aa8c2129108fc8e128d2f90f3d83da1439a362ab163bb42d6260c228d8a7698eef0a56397a11e17d8a6122c22e26bd3b66f310a363a843b873469da4d9264b89b9857263ac62a28c314b509f9eaf4be9b97218eed4a876c5d1551825cf24897c4a47925cbec72548b8eeb958cc41631594bbe12e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Impossible (0x80001800006000000000000000000000, 0x1084210077128360080000000000000000000000) :=
  checkBlock 9 10 14 0x33a4d2aed0bd2c42fce698a4e12e50b153919708126b15e98b0972a5c1920bf2b5fc2445e129f7680b19fae5da5ac55de4541c2775f98b090ed8ab3dcaa31620468c65f2557f09728091a0c7cce72843bbd1958c54254e24888f94e5f5888a9bb1f135398c65f5fc250f76b1c04bcb54ee18c847494afcc945833d7e8d7297b332330f7680912c54e712d52e2821edda58ae4c510eb551846962a75058eef13587812999afcbd39a35162f477ac4c531d4e1428d2c4a376b962b130263498aaf52b76811ebd8ac4c952d5ca17eed05cc55620bf76c65c273af462b961e099cd53e058cd4a631c257a62b9c295160c546c543151a872c41c3295e82f62a79629ce12ef087ac49584b952e04b9d4878992b410dd4a89158c24253134592b37612e50a59892b879ca07991ac44a895b753145afc47d0e1454d4e5256465f589ce1214a1cd2a0be635fa2cb1046a2d7e58c64e50952c66aef8abb58f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Impossible (0x1000601800006000000000000000000000, 0x10842100f7128160080000000000000000000000) :=
  checkBlock 8 10 15 0x3acd4899cc39a1485838932611ce6a1bac942afc4d6468790b3c90b6e80f6bb4c9354f562653757e69821f133d962859cd92950c99085ca9e320b1a0c54a7c6425592a3c861651d0b8fa7c5d84aa357e5c88d23c51ae4b5046aee46bf8c858a3d0f02851b239faecb50449ecb19a8bb22c91a8431ac51abf34e26e50714a8950734a90e8b039a7d6243a15921cc43a2c508771cca14f8b143a157eb30c93742c53e0f28b5fc566206ea153f312fe468782c4ca95246d342e2626c1e5a685c842550ab12463ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Impossible (0x3000401800006000000000000000000000, 0x10842100f7328160080000000000000000000000) :=
  checkBlock 8 8 15 0x10abd2e421e2a2e5126ea7c485ba59a2e1665ed25350e250c5e2a0c68910eb306338b750abf17e5c84aa2c38521a6af4b50bd4283ba1516bf4482f6425fcae4632411933a157ab121c0c68533afd670f05f588dd166374c6bf255162541c5324ac8c7292a893c848a1c1ecc60729ed325f23e98a54ef3cc8404546c7c9f256460992349f3097c95394f60ca395225f1c48723e9559ac4e63bc18cc2bf12ab12462ac70b94797e484bd31c63893255de4891f1548d0f2f808d7297a53a3a2e8f091b1e8e8bafc8abbc2c6329084ac84bf91c3cf6048c5d2a5ea3c18e9595bbc1c62e11a714a88d63afdbabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Impossible (0x21000401800006000000000000000000000, 0x10842120f7328160080000000000000000000000) :=
  checkBlock 9 8 17 0x93a8cbd34c12a7758aec192955889511745b951a7311ab505eca5de9a851afd1a2fc488f2bd3bd631539c58824d7e8d8b83baec12abb58afdca119488f2b15ec8c43e7ea382ed6b3f0bb8cafcd38b931069c3d769ac8c4788f5d828ce258d2d7e739a7174a849d771577847a448b10f22d0a51afcb534c508be34cb54788c88b8ba46553857e77aedca079539c28b032a156264834e46413ca54779238790f4592369870cfcef23d76915e9ec235de4587b22e779c4993b94e47816a718ba2c9514193a6aef5c91722ea343c233173da2c0ba509ecc6708a146b957e39d231158f9de48e1e73072a4632465c28b1173d87b458793b8771ce7b1d51ed35ea2423da65f99211a05f30a357e64d1421d7e47aec5dad4d38b87134cb5324235161c48d5d96a649a7174a92949c45b24b534c484e63d8b547aedde34c2828969a2c4aaec2b81df419ea55153d90a915eb7419ea67383262f3f43c8bafd160775ad242d4cf1713573c3c39bbda6b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Impossible (0x1000401800006000000000000000000000, 0x10842320f7328160080000000000000000000000) :=
  checkBlock 8 14 15 0xb11c63207939c84394f21ed2abd0792547ba0a2ec744b4c18ea72e4215262c54e1ed769503cd252b21ae85cafc17238aeca73dac66a0b92feba1e57a951624ab1e3f2304db1d2a1ec21a3e671dda61272b8b867095a0c7e46b31ba12a989c472aec989221227b122894a962bd04fa550a5aacda6e722a28493046b1ce618e713d94e9508ea4c912fa8dba177170c745871324b14a90b1f1462c499285ca1c4b14ac9c49d221273da5447d27a0a8c90a8279639215aa2493894a54e222d421e42faecc758c5422c47d8e7b16a9f4a88fa4562b31762256a2ec29e4e5da3e8b9cc8b23c8fa4217e4e7b4a87111f17cf6c751b75a6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Impossible (0x1000001800006000000000000000000000, 0x10842100f7528160080000000000000000000000) :=
  checkBlock 9 11 17 0x3748eb843946eaed7a071629ca9719207b6297aa707b6295364cfd2e4fd4687862cb4146c596a24b102fa8cb1afa1e975dcd5c24a4b126a0916ec7ca714f354baf5cf131473c9760bb4a9dc9f589224984b8c508b5992f213c8284da8524d631d64824d62972242643bac43dc5dcabb2cc599131ed2e0b33d8f25f23d2224e8fa5d62bd2d5ced311512258af4b32d4c59a8314ee7310add2cd922c449af4c5324588935e96a62862cb592970b15eace1e116e526b0f1353d97a890f611ab19a846ac5269709ad2d6315129898bd24d2add5d9350771ee8211a7b0793a90f72a5cbab10b18e82ea2c4ba55bac963c2c7284dd2e63778b327d7e3bc77b95722fc2ee5a729418a97426f159890f162ef5d93789cd42f931878775f847cc6974fc8d7a27a0a1429b562ef0859e8bd4858a5ac3c1bb314f83152f215ea3f23045a7d7e4a84b93eb3588898ba5fb144e8ea42b7495909132fc950309e52e42a264ac857a08f25d631d3742853a458226c5a0984075314c6613dc852f2d77c2d922fc4d63a58acc05fc4e633546962e50244a798cd448afe2642e3e8eaf5ceeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Impossible (0x40000401800006000000000000000000000, 0x10842110f7128160080000000000000000000000) :=
  checkBlock 8 10 15 0x792444aae4b53242f4b93c8b943a7c1c4a65983ca34234a6772f8299667743829af52b5c8b39b80dc5f3191f31285218b8cebf1168c91912142a94b1232915e8254b3339540c990956568b5f92b3bc17a913c8914a9627308ebbd0e2452a24d7e8b5cc3c43d164653e22d66226e52c5721169f43d7a0ee1dd3e43c844faf4b3043a85660c24fd257a0dd98d1e428b5fbac16295339de23214d7e779c443cba5fa851610ebf05f99d629504acd4eeef4684dd7f311629512b3c92aef5c82f94147ac521285cabb08d123198781c51a870c99086ec85de9507b09a5518cc21c51abf458294c248a542149177ac5cac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Impossible (0x401800006000000000000000000000, 0x10842510f7128160080000000000000000000000) :=
  checkBlock 9 11 14 0x2e53e6e96616645dba855fa2c6e8dd4c57ec709f262bf2ee6aeb02c6974963842ac4b92edde5fc3c05c985162d57713478873ac2e5d6b14f80bb3ab746ec5d164ecd42268b59935759ba855f8173353dac45cafc13abf59bae1f190e54f89f64843acc37535a39857e17c77c8c4a91933916b30793892a29452c6516bd12a116b348c22d1270c7d0a8cafe1e0e69f1ba9a92a8b050ac53e5992a851663748f933352550f4584593e550634f9660ce4727d1661135308e22cd0e7742afc5293e27ce68782963e6726c9f43d0abd7580ef529dca6791319183d87b77a951248d2a27c8ccc432accdd055778ef4aa95166123e7788cc7c45a7cdd3be6a246794c52a0794cbbd19729cc3be464f8bf6e91210eef5284493e792fcc62241ed2b0f3bc9f374e619295274a53bd6685639230f245afc6723c5f91e0634c9ec8f3c9de05f5fcc44a8ba17d7e47b75166117e254a53c91e778299ec87a9516770a57791e8cb957721 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Impossible (0x1800006000000000000000000000, 0x10842110f7528160080000000000000000000000) :=
  checkBlock 6 11 12 0x12eb5648b55c8935dc84b1052aecb54c85ac8ca5048d6a52a55730f12d2d4babb7084bb3c0f299a0aecc758b941cd7a11eb11e50f5d9215a91715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Impossible (0x200008001802002200000000000000000000, 0x10043128160084000000000000000000000) :=
  checkBlock 8 9 15 0x76aa4404ff3bb94c702558a7791992284285da7731e3e0c54a8c57298e777f88525a9510562c341e52ae55f9ec5485ca14953b99212a629dc20b0d25486aa4ee4658eed8f838a2cc50b962b94c70c6a97f872a1a95204314c28b1cc8288ea0a85255ca3fd054358a775f848c043897e3b98b0511a1daa93a8a93150a07162984404eaa9439011057fb14992e4ee53031cd60a254b97689d1922e4a97698d22fb4fa243386395289214950c782c7cee0858c98a44d52777fa9433889b9446a84953197e0bf5499d1624443552890bf39a553ecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Impossible (0x200000081802002200000000000000000000, 0x1004b128160084000000000000000000000) :=
  checkBlock 8 8 17 0x1cab90e29512a1731986c7c51e1a8f0729168f3756a50b3c2c5ba7688ba842256a6e94a8f02159e4f4eafd1614a1438b9941cce23b56a4894a893859e5722a5d876a84ae12176c7d124c9ba529dc45ce60af17509724cafd2a13b1934c295124797e1cd729106ecd51eb10b93b84aae5128a889254bf67b85cb050bf4e96a52869bb4bf4a82962629444e429fa24b9769dcbf548475126ecccbb12147858c54dd3b8225728f04a912755484295289319dc102dd9aa2e671372bfc375725492a0a9769baa13b86ea1c6ea84952242d4f61630d395ba529de5e28429515549ddfe0dd4561a8110d6ea545288a9125acd4c62c51a70b951e0ee1c2573da54398ee095709ed72e52757efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Impossible (0x200020001802002200000000000000000000, 0x1004b1a8160084000000000000000000000) :=
  checkBlock 9 8 16 0x13ef50589de1a224b917e44a35ca63c140e254d667eed05fa34772f8ed13a9144877172e52fcf6e10ed18e9f1c28f29862c5462b74a5072c8d0a10ae53b51218aff5282658aff6e94cee04cb14ee3157e4f3d83b512ff01dca2e527afc8727ce62644cc0454ae4264f644b1463823d1a2158ae57fb743983b8e648b942153e72b1512e109f86839b9444a7ca95c94247bb45f47054a84892565e11218af52255263a1cbe0e131a540dd97cd4c6e545d1e38412ae162b94a95f83b5426e8769ca70cfcbe872fc4a845e6a63729ba70a3e8e4309503da658a0ed509ed2a77044b1c951c2628aa1db0d254c2779c8314c28928430a562a5f9f858bb4e103bc05ba1931521add295da70a55170dd119829daa5319c25ab951e1c299086d1dc28ba5412344b858ae55f8e111e0e671314e14a97c1da6342838bd464b84636293a894f95c0a68d1728725477086b84dd2940e25776a54ee044b958ae1374ed4397e7e0c54a9012c5cb050c53945f9184358a7721d12e19784ca242851a6731dfe1623b4e140c341bab146972225c2e51ba3fc3bb74e246a551ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Impossible (0x200000001802002200000000000000000000, 0x1006b1a8160084000000000000000000000) :=
  checkBlock 9 9 19 0x1768d1772f34c4ee6e0c586c5454a2454b3c9d97b84435724a90d255ba08928d1c284952bc5450aecbe1a7218f83768f0d0c94662a08572c6512233216ecfd1e112e567838512e522c9510d4ac9d1f82bb414aa9252294dd9ab1d17012a5f9887752aa65a06746b1dbb2b9987b4c4a50a196a54dd1054494a4c44c43da869a52cb5054a846a8450e96829c4969dc278eec76ecac58854a550152c863e0509532b4a97c254f6c723d76464a11ea8c9c41eda64b5053741ce5aa109693d3a5086ead4ee4791f1bb331315a9dc8f08293cbecfa19c4282a12d52d2fa3656950e2325120e2b508d9686344cad2a112711154a85f225193acd5729f052c64f52f91d0bf1314b191c490bd4ee3d41ccbe8d112855084ad1273112142757a94a774a844977191198a89f0ea409dd13350778c82f8ee8b2554b2b5caa415341998318ef333889a97dba0854e9c4d31dca94ab1dda1baa51139090248a242462a2450a20576b919e14b013740ce816eac51e07367cc40e6632f93f012ed1208980ad52a8d04697dea20452808b67d2cbe4f9463b31102f511701448264e60ea09f3396a94ef012452a14b31226ed03ba266244d031d11207599a54893bc0572a90589dc90a3c1ba954cc068e13e8f0ed2c662809dc4851e1da950a976a242f840ae5ba243354498cb13bc4e66d30dd8e811e850b92ea263a7508f226668d9893205d449731d254899134aa6642176690dd1ecee9980b15caff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Impossible (0x200000201810002200000000000000000000, 0x10043128162084000000000000000000000) :=
  checkBlock 8 8 15 0x33c6513a76becf50ed4483db749d13aed8c82fe030914214a8e954c24ec158a3b49d0a1828f51eb0512f15c9e57becba4eb162e8b1092090906e9cd7f05629a64bc20b272197c3ecae8f33e2e9523a23c831c62e10671225da0f64050a894e821632713d56a0838bbec45deb0507dc15019e91703ddf64d9aa45017a9090739aa45217698c414ba07d95c857acd5da7110a102f582a02d34aa7c19e1c51eed7b811e4fc5e2a6ecf420cb19f93e47bb5f6454b53d44cb742644ca1447a940d28b5fb1418a47a2ccab59fc7602a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Impossible (0x200008001810002200000000000000000000, 0x10043328162084000000000000000000000) :=
  checkBlock 8 8 14 0xed3a9cc5f857c14ed2fd1223cbf6e83dbb59f270ea5286ea950d8c9c208f295120f689285bb2162880b3cc50a53b4dd3198a8f1ba62afd0a8b0769ce5a3860245833cc6731278f832cd59e62c34ce0b5959db27202854787b033c9c86954f64190a9918a70a2d7e95112122897aa023841ee4e0857dc15c2894e8890894cbd50d0cf96bb52a4041e47147907271014a906855a820d3a0e6711ad32435012d52a7b0617f89d82838c761a8962a7c17e9120a953894a29632254a570852c1417e7b8282fe0a8b6e8ff76c642660a0894fbfdda52b850ac71da254832567d88345a3d4a2944291d0cb0d2951eb508550a1a0e124626574abb59e23c91294071214968f0e262afe3a7fa2c4059e31c62c34ce0c58ec04f55fa64fb09512a95b3d1f89a1a7fbb5baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Impossible (0x200000001810002200000000000000000000, 0x1004b328162084000000000000000000000) :=
  checkBlock 9 9 17 0x8cb768e8fa0c31a8517091436e85f21b1f3d90d82a54a9038a24c508f27e9a4b55252a5463b765605accc9a1acbe16a8340480c754aa90714281c53f2d0854c96b1d54b162e3d4a11177aa04dd1173990a9504fa0e4210a90a0d8f1922608998c85174ab4c489157a867a154233d2a2571d122956eaa5da10aed03dbb4b5316528487b2fccf8288999e429513a6284f652ed424f54a8850c242b149590a7c295ea8a8953d5daa91092660a7a842a0c1ad3e3da55dac770bfc0d69f7f84c4af27142c58b842c652763825444c5d3e7f8529a410aa597a449f204b154934c59e84aafc2a4714a8c617e629525f4fc8c2d5529398b17868c5044c16427aa540ae7b0e6891e81ec737fcadea5480a97fcad2af5528f504c5ea731eaa92fa556a2129562cf40e642d0d12809420892fa5435842c65129f62a740893597e5e25e5f23c224ae9f2fe4e2655226a8908980a553a17e950f613e7b224bf4ac9d8b0d70838c348aa2c428ff38b1ca927c27e1a152b18bbd44f858c349f0b538aa62a8f22e17d524ea840beff45891cfc41abc27632ff63a2e23270a753e890832f91217c2fa3cae0d65f08570bfcf626a731177a9ac359ec0e3159a84195e4e7090a894fa55da047c9d0262c342470d3149e247410c535a572f2f871479fe95093d1e7e0f671579fec72462273f4adfe13d7fc04f59788f58aa5bafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Impossible (0x200000001880802200000000000000000000, 0x10043128172084000000000000000000000) :=
  checkBlock 7 7 12 0x1ee2e10ae123516950957087b0f640c24080935fe5f3d90a8b46b9410aa145a1211a3949f849cc4749e8b7387322dd626438a2c737ba74395d60750eb1d1c30145b95fe0254ea6727d16e510d4690d4c8235026745b75eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Impossible (0x200000001880202200000000000000000000, 0x10043128172884000000000000000000000) :=
  checkBlock 7 7 12 0x8d82ad4046c6612a1728a14a952ed1ca11ae50358ed50994ae952260ae70855487b09995a3442aa52a8c8b53b5c22a42356a23d52890214c7353a91aa1255caff1320389d56b1d294994485a83dc4d2b265daff4352a08186b943c8ff5891a10d5890502b528476a548ba3a475da1c2818088cbb4b57faa51eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Impossible (0x200000001880002200000000000000000000, 0x10043128172a84000000000000000000000) :=
  checkBlock 9 8 18 0x652e902ef384a6e5086c9cea1eea921aef30b744e9ba20437502264f68d2141d485105374c68129a3dcaa10319cdca22c3586b52c05522028d046bfca28098c2471d294d6154395fe1c41c686ff435da3a9ccc6ef0475df41809da1ca8d2428cbb5fea922cbe07182a02759da81578e108d4291211b0908d428e30d3acd40eadd4063aff202375013aa9495880a95125891a23a4696410b0193a242161a84ac4ea21ab13b4709da21a855892c4497ce263112e50e58c9de0ef6e9130910a27242905de22eef1c5da82c35ce1de710e208520b9dde7ba0b0d1ee77b756206131a25011c51a811de19502708ea528811da0eb1d21ae7259c4e103b4f26e90c18cea529ba898e876c741c5da40c34a573bbd0a8b10a3c91a1ceef40875072469e446a060202ac15ef2b1de75c64e29f11740838c75da2247110238ac48d042ac63a469030d7b8ed0b138902dd465fe4747f8858ea944750ae180aa51e12397a644ca7c8f05499c8d1edda2a61af7091b85ca152551cc3c93d2251a3d97c17d1a8f76bfc21496bbc8d4c84c82e9cdca54cf5c301040b95c20719a95c49caee12be56069739d6155da8095c3891739916af44c152ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Impossible (0x200000011804002200000000000000000000, 0x100431281f2084000000000000000000000) :=
  checkBlock 9 8 18 0x12d12f45afca6a7a0713bc343b84295d7e27a544a89d234952f8955fb94ba17e5704ec9cee9f1054aa1a0bb0a2713bc3421c775db94950bb84a0a1765f22e1abf9797512057cae0a955288522435925429ec8283d91a8097e5f86a54224ee3d8a10853d9424a912779790112f44906bb2f81cd768d2548691a3da157ee591bec0eebf7281c53b0544c1f6e55f98e5d1017298e1014cb1ce55f95f233d84fa0c05d45c75195fc4c23cbf30a4e4ac151223c11f2b82a542bc8d30b1d4af70857d84ec860a80a2a026a833d935332d09538a345aa422d4732143dce242a64f620a992327aa15129d4f89527c808234f64497d324f046a247ba6a467307990a0284a14264832e50108f5a93284cf4ba1424d968439ec84a251abb455ca0d68d22a4651a4ec244050a0452fa0c95a027b5da658eff21280a5a11d84d05124054a5a9014348488d4aa1b150a0c24f54551a8921a4e9122744565685224a24548996cd4235f61769a9cb3d03baedf70d3d5120d672d062a01866f5b448224bf372d4a18ac244280eebb9ec242ecbf0d44beca27b8b52825ac54fb02161afb3b9ea7b8097426495809ee7da965e0befb0225f69297c02e96512fb494be7b2bd158682356a5f2541a52a429de026b0b57a927099979eca53bbde4608946909404f50f2770e69f4c81ecef214249f7d9ac1ed3218e4b4f69913222b412ea24be47aedfeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Impossible (0x200000011800002200000000000000000000, 0x100431281f6084000000000000000000000) :=
  checkBlock 9 8 17 0x1013fcf52941da5f8984544c5012693a773d6665f1edfe9511e0eeed077bb4eee55083ed4280b94f5225521eae5022b093ecce5172a84890225f651729eaa9468ef3fc0baff3c883042bbe02a98aa3d6a3fc80bbc395323bc17cee438777391ae57da254abb0ff0d6f55887687b7aac51a10a99042c65da829c41213dbfddaf54e8235ea86bb40d2e54c8464f535bfdda0ed35bbe4e2644cc34f5041c64f57fbb50a9d1ee15e8b2660226280c54e520299133264beed7fa95120f544c741fe67729ea8d0ff45a75421de7f97c2251621a79415da9d105458990c21dd330503fe2b41133053b8f65d9e8614680d68d99932ff3dddaa5091c34ff30820d1aff435daa94ab1c449058e877a2c47bee1a0897d9741ec890f682a2e9ae52027787b08580952897dc347d83ccc5157f88297c3ca0a8922882c5482a253e10c6b3dbb52a11222447a149572bec112772051692cf445854c542a5f63db95132d045b94a91f67fa0a95a081126b2edfee51197fbbcf6ed528bb12b3d94b054641dc7b4a8f211e790f681054bfcbe952ecf44848b17420cbae53c94b2d10220485809ef1d02edca8723c8b3c91d1ec3be2a7da7d020611e5fe7d97c7b4abb56ab90f61447da243d502a110d4587b08b44c35f6b9728f50489ecce089134f57d93ce6e51017d8837a912a94683dd732b08580b95152a4f50f62a5f61ec3dbed25829327a839e2a15cf6a108b54b94f52ecf43d4e52f845b95528d039a25231edf673846becf554c352abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Impossible (0x200000081800802200000000000000000000, 0x100431381f2084000000000000000000000) :=
  checkBlock 7 6 13 0x1c44fa348c84f9169d46a151501128b40ccdba131048c4e6715102dd54a2dcaff01d6814e95335868899721428554a0450a264aa35cafb2260d69123e81264aa1ac7346845c64e212238912732648b12138a15d611ae510a8b265ba22e8b08d3da5410a910fb398f6893ad1a40b95421f612240a0d2a395ba551c57305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Impossible (0x200000081800002200000000000000000000, 0x100431381f2884000000000000000000000) :=
  checkBlock 9 8 16 0xaf77c341d48d2061aeb2940ef053fd320ef0575a544e88f9dc8f7693f8a9150264af779ca4998bb61244e0a2049a838a3d0234c14478ae2055eed86a240a59f93cff4682a51aed3741ba55469060dd82a365e20dfee5508469524f47c234f6ff10552a2e654a83946eaa4a59f93cff08d529fe0dd27bed5289439de284285ca4665e16b0d8fc14548a17692a2c44aaa5ba12a86a049a8e55096254b765e52bec375da2256a5881d5ba02ea548e7b375daa101c63a8144ad61210d6ea542d4a540882890a17282a88154cfcb16e9124fc455127552a0df6ef3baec408890d344a056a58889112b52628c9d5da10a0eeb5448bb6ec7423ab53951211e2d5762ed0b1d6ea04b1047a15ca5a9baeb22e868279d43aa2494b7445cd6af778eb232af47c52e2e4a63eef398375de24423ca2899a9d447c833da54254f623a772bd12b5938254f677cfd76ed848698bb77842bbdba4ac245d8a508f22662a93bc43aedcab50309d4b523a8caa66a4c5ca09fa59ac1bb29a1c7c35c74bb77bb5fe14a448eb232a52c65ae501cce2b544c344785ac34af7795206543bbca972b743bdba528e515eef254ca8693144835a7ce50e6892a4eb14177a9632ed7d844c5c7d8759dc20576894a847a04895a8fb6e85a9ecdd5788693eb5374e335014a6b40c949e478b5868a0a242bd12952d4eb4fc9c1220893ae6a554f9d5da528204eadd102fb10eed72c6412186ad50245d0d10d44abd2a10b09102b572b4e0ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Impossible (0x200000401800102200000000000000000000, 0x100431b81f2084000000000000000000000) :=
  checkBlock 9 7 18 0x1168907143a041128122e1a13c8f72822a1a910777591281048903357f9ca1f6e59692375c653e204489030d1194762a5db9408abee6b2b0f626afb2f88f75c644364e8948a7cc6205053ec475030d20a030bfcfb8ca0a919aa1a09f19106eb40a7ce20458c88f21d0272d04224e210e91868489424f2edca7b06b3d886c9d129f0a1204ba22b2324e5da2add38c742248a8b848a7df67b891869151192aa2502af778225f6113157f84497c224beff1dcf741d047b9ff1d1ee22b1f4ac10c5f9fc65fe75838923330ff8ca24eb7da7d527513e0be7b27df6848eb0bf170ee1848144a7d0622e86a255e1d67d914ff0e67b08ad04c21752282a7c4343d93efb42483273190d11f84a248f88f97c9e4251f3990d425767b086c8d3e4b51744abdde22a0ef157fd0552950fb8b847becf77281133f2fbec20e328981dc8f7bca6563edca4e63aff5487f97c21df6054d3682817fc6421dff1d77a940ff43aa423c8b779e43fe6a475527b927086c7672ef98a24a205dc75feef25677a5423dde10e771d5fea903c91277112af7793e0eb2255e419152b313085db948495eef11e1ad3ea9035bbd5e3b803bb76332b7faa4e512784a2aefa0844abcf61ec6b3ad3f4d08abbe1a4648ebbc2328f338eea97f8579edf73909f3d8e50ea9f2a5d623a8f23aef425ba5d408779dc1baf7478545baa94c5fe176ff4250d21a849fedd77c74459027b03aa1c8b548a91528322dd63d8eb40a7ce2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Impossible (0x200000401808002200000000000000000000, 0x100431b81f2184000000000000000000000) :=
  checkBlock 9 9 17 0x5d91a4405f48a35f677c341ecf246bd44682aa7c4c88cca4f52a8f54893cf6429c4578245fe7b778e22bc1c672ff1fe1298cbfcd6ef278469c50add0465fe91a74ca21a4104f3da7487389151de2f8174853dca2914266a4082f95efb3be1a65048c54bb214ca38bd51ab11153882b9550a4682b9c421c7fbd6328d6eaa408d38933313746e9218f8713593dfe3bc17ce24c51a7a9defb0ef7a919102f56987297d1aff9c88cbed099381f64720c64d30a2ef1c50a0af939de8c9bafb0486665f69a32085a0a3a41265deff528215baf702150719a08429c46b0f53a90a834fbec0d6ef529064684fa148d8c83aa7c8d7a83b895c748e9dc8752d0411d2897cd68d6ebfd528913e3fcf6113311baf5698848374f5a5c7dfe7b778488e305212ef938779e4811c4dd42835abc2bd02449ea8d07b1ae627ab4c132890bebb1adfeef528f73ec8d0224bb2103bca4c2dda0bfd5295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Impossible (0x200000401800002200000000000000000000, 0x100431b81fa184000000000000000000000) :=
  checkBlock 8 8 13 0x3ad053bcff1de7fbd41adde23aff3d552dd08f7780af3175c34ff090bfe821455e4cbbcee0ff8fbbc7b0a546a3c8708b9addeaf408318ee778f546bfd0d15d52890af82884a7c3d53e990c2af758a945c11b17449ba8ac24f577840a3c848728ce667711e8d016cee612fa7c7b7fa54162509dc8108d50a5440846a85ca2852b05152245424a83ba543b90ea96e83755272a0c284a922886c9d432ba54befb9f82325184c542c61add2a420d022852a548a96e8ee142570ee40952b18bbed1e08346b9406752a0dea4547a97d42a901ea712fa64f62851a52852cf552957f8910f554a0c14a654184ac20e62f596a84f654a548b8e60e6dd01748f09509ed2a212a10a986a12dd29496c5cfb419dc4a8fb0f58ebfe2a20cf56ea3ddebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Impossible (0x200080041804002200000000000000000000, 0x100435b81f2084000000000000000000000) :=
  checkBlock 8 9 12 0x2142a65a274895a90b3105ac869a6e87b262892141bb2b42c245d95244ad63a750ef8e8ba11e754286b2ec44ad410b4199977099888517e1d50a2fcbe692d6021767b039aee127aa3a490732790e8550a342ec7d93d5dc24be05dbbc831d10a32a742751d9a85aa769a8912d5d93a13e837a89d215df239084f8ef4d12d275064697c3d51a4853a7b07510b09a0b7602404779233dcf648d131d0ce246732fa341ee8d3987742b754299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Impossible (0x200080041800002200000000000000000000, 0x100435b81f6084000000000000000000000) :=
  checkBlock 9 8 17 0x175125f0a2969ba2148937542c72d44ad4a204509d4912962a08b47a04a142828a2576b90b17a9ee2128acc5124a843837503151ba85998bc42bdd4210944cc440922dd4040732f9ec47c55f6808532245f1094a91522535279ce667ba857e5a821e62892565f8993d8bf23d12a15da3411552a024a962fb017d4b3d404821748ab76122028514b2d0b18ab75f6b9358a12940837da95122952a29452a547d96a894c97c0cb1584912204b1234897d8b123a895aa3d76ef0a513152cb5167d8856e825a41458815ad0602214075a0a94a2295025081950a81225ba8b0439d43ba24a20cb4140ad63a06b7aa0c09f999cc6b142f54690280bec205120959685c9463a750be8d8a8448914051a651ddba8b5f8ef3d43d487529622965a2853114af54051afb0a541a64236622628722572107317a8a580ad576a912152850a163a23a6b77a022142250a5d11577b761229484821d1a44c548599a849507b449420c7333ba658e08f1de2747082a24a53746ec068e17247a044e9127799ce41023aa1d7214b317a912588dd80aa56ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Impossible (0x200080801800002200000000000000000000, 0x100435f81f2084000000000000000000000) :=
  checkBlock 8 10 15 0x1a512992c4ef1f0d6040d3445a149b410d71d8a91d5a92a1131f040c7d4ab52c423c49214eb15103090d71d6eae43ee2a1120892fa355315425ba7ab1c13d0619ec5430a56828d0e6077a0b76127aa640c341404be438809ea4fcc5326ead63e14a225520a53bd2ca991bd45483ba248f528061a0a24bf4b46c5402ed05125f4683ba952f80a42fb1153763a22426271448c25f3751b090894a95213a7b112f52942889552c04dd3b87a9cd092a53e9935b142341c51a4ca244c9ed8a52848c548e844a95f64748ec04894cb14f504aa65121a42a4d299474b141ad4be08d4ab142344762a812991d2fad51ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Impossible (0x200080001800002200000000000000000000, 0x10043df81f2084000000000000000000000) :=
  checkBlock 9 9 14 0x891053b90154b1482822a049954850c548562935315153d819c8999833a84832255219484a248762c548ac151ac7052c851602ecb63aa514add548264e246a244d552dd5f80d2732fd330516a2d60a9f08ea6602a96280f6854cb14254c54c89552c14464c20a58c9dd0a12a3ba6552dd63bdc9194a2941427b33a3446852a0d0e12a6914a8d7d81a506a54c83391f2b0434191f175aaa5761ec5dc5c4d517035bec994fc8cdd2fa744f89922e1329135a34be11681245baa95f90122a3d9c442a24106853da4644a6416b158b8285068e93144914ea23b17528404d28ea0d32a9628a111d6291a52aa43d83154a8ad2c0e2c54191aa9968a5829ac23ac51128d2c42a52aa5968a582aec8b8469ba9d2950a8b115376520a92fca51a2548d52846c55623744d6628d10aa54548aac442b144549a5285897c89469296eaa4d609552962629a4285128d5dbed8ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Impossible (0x200000001800002200000000000000000000, 0x100c35b81f2084000000000000000000000) :=
  checkBlock 9 10 16 0x52a35761eda6b50856384fa2e71628284bac544824e6b48a7c9522ea102364e266425f4fb14bb918c52ed4a10aa108548962b931c2ed4a5a821646b98681a48144afd3b192321225f07510a2c9ee92a15f9625a880942895da35ca11e9795f3549c2c64649e5e478a109533cbc58a3d1abb0274af019f95ec71162bc48471284ee674052a48d8ec56ebec16a898693e11ee527d0d8c8285332f1ba52abc294dd8f93e856388c81ccae9d2e41ed3f237d827e4e42a753289042b1e4a469161028b5cb757e12a4f84ca7ce6710693d4e2264fb63a432305d389722fd16246af0e290afd2a18449ce20ba7b48cc2fb4fa244c850954b92fd1617e8b4a8bf63b741dd1e6e92d02b9dcc3214a8809dc254c2af63a958af7081869ca15e811dd121327aa7c8f0eeaf4a808548b965e0ea912c4714fcd410d40a3c5aa7def190ce12a613b91ed30be4793e8c88ca7dee8310d10d40ad4959a8956990d7babd72233212344c8813b886a0d3e0bb191c40e2917da7ce6038a1a534590655027e4a813b9cd0a9d045bdd0a394214e21c5028b6e92ab95f85fa643ee42808dd4c9741330d809121748ba64b9234e2174dd235420be99294234aefb050b745c8896ea94ab212420d30146972155330d308af8aa2c25a4ec94dd0a597bec389217d943170d239c34ee08d869c40be7b7da1b21448990c213a6980c35095fa558aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Impossible (0x4000000201810002200000000000000000000, 0x210043128160084000000000000000000000) :=
  checkBlock 8 9 15 0x285da02b975172f49df70502763ab580833e7f238289d84820e4f0590a7c13e13f272e926f503ca549d2bbb4c57d8c518a11e9f5a90a13e771546924ef54a9c423a715a93a0777693b354aa042051e3883b4c65707693e5793bd4d34aa444293a1ea994a8ed1229d8c810cba4f13a9562a860b170f522add13f13edda0bb5f616a20c41ad4c52fe3b3f4849f842b14f58eb4c8b80aa4285ea1a68f52847a84109288c28550a02c518aa58e8a911f91a841eaa938889a1c8f33d4285041bd54209315ea73f47c3291533b3e2610aa10cf50bd423dea3baa449b4e2e95768a10a182afc3b52a5793ed301a4a67722e020e68550b153af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Impossible (0x4000000201880002200000000000000000000, 0x210043128170084000000000000000000000) :=
  checkBlock 7 7 13 0x202e53e4ed1de1030540477a0d2aa51ea829f2102f94281daf596be5134152aa109f86880a049d8c87b0f58ba2c404828ba1a7aa7ce21169910d26a7dde0ea52a14a9018c719ac35ce8147827ce786cd407b9a9961a7aa647ac152ab50f54152a07bc4dda957c8ed72810538be64e6710538a54e50e22644c9c5069f22d3a264f911e45b94504c628450a55f286bb552bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Impossible (0x4000000201800002200000000000000000000, 0x2100431281f0084000000000000000000000) :=
  checkBlock 9 8 17 0x10d080974ee7aa5423ca14092f17c434be7ac9d2abb0d34a8478710551c66a814fad44267a121419de4e245a6952e816ad3809de1a10248c341065540a7dbab904366a630918693edd5c84aa04a103b9353f191162453e714eafc0af389753a126694c85f95410e2ea12e4b529417c8b9dc9e2270d5f85d1bb21509721bb2152985161322764e7d9011c453caf808e3238682b926710552e4baa18b9dc3dd320d26186afd2ac507dbd52a0eeef528e51dea58ea1a2a449c3a8eea91ea541cd024a909102106f793c14e29d5f849a5448cf21560a99071284b2164691320d33f828f2710f2a13ba7448d0a49819cf242a853b3d03d9c41ee47014c83dd32755084c4ea99246184691e602958681c4d2952648b4eafd8af90255f2a90a98987cc4d177da0aa19f8f907142aa51e48c2466a09f3aa06331743411ea9898dd86bdc54823caf72952758c93efb5c81ea4ac9d02551054f9237c9c444d054aa323ddca47c89c9df2a1027c8f2a8e2813a90508186c9d2ab902fa7c8ca2ce220c89a2d7250891bdc1c53efb4350a0757ca852aa95f9a6ed0e589838c150147d2a3e40819a93d6a95076c65f693a3ea15d821b3540c4c86c04a53b44fe32464ed72a1a4a93efb10a1193abb44066b0d40830abd0906727c9c0eaaf30922d34a9174fc157249c5d889a55f282bb476b949a840bedca6e893c349f82905040c9d2b0d395dab91f2244a18289586882a0ca18c87da2c80a0a7da7c939271cddaf938a757ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Impossible (0x4000020001800802200000000000000000000, 0x210043328160084000000000000000000000) :=
  checkBlock 8 8 17 0x1192a4f910d4c839d26e50e6f91157c9c5423e43e4e28b54bb418ec93d8b910d5cb84a17281c62aa90f739439c54a2186633da85da8522a3d9f20939889340bb5920f5509ecc93e42059250bb41760a21439c54f97684554230902ed41572174284863c902ed64c9cc60455278bbd4e7509744287ac8cbe0c32fcc4f51ece60f98bc9c0f73f638f950c5592ed388c912764c34126a13b93339c8c3de0a2e4e52e8f724e7bc15da869ecf97085cbb4c3077709da619765f04590dda86be552950e50954fc5d0d769861cb0118ea10854f9024a9c6461dc1cd0295126a10d2489021e5ea18f2724f13769c5f29d02aa7cc705d38a54a122e0a202697c9920f67910d21ac948cf6993e4212729ecba126f93247b86a55c2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Impossible (0x4000020001804002200000000000000000000, 0x210043328160884000000000000000000000) :=
  checkBlock 8 7 15 0x2425da6421a774a88b09530a955e13a711843ba644ca5d3e0af63a949d0554258ea16ec14126794c81cd4309084a850172c8c348508f2349dc877795e932953a44c54c8449e1a27612276427110a1560a0939795f2384a85baf91094fa1a4349f8284293b211c4216264fc45abe12a17cb241cb2324c77a965a0e27b2641ee569509507984a667ae509984bbcba2ec9721425cba771ec7c93e1ac2bcf2f94a97242cae1ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Impossible (0x4000020001800102200000000000000000000, 0x210043328164884000000000000000000000) :=
  checkBlock 7 8 12 0xa50a9729c28294a5d030c9f9faa4eaed024305939d53e72952dd0e56ea4e549942942bd160e2912053edd828950974a94a54a3c3764e8a8634a9529f76840974ed07b4ac35c32b0e15a9ca22a814d45d8af2862ae50186a19f97e46a908154a95db19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Impossible (0x4000020001802002200000000000000000000, 0x210043328164984000000000000000000000) :=
  checkBlock 8 8 14 0x7b0812a8e206b5aa127b25dc27702ee26417687b1ddc25f0c9359ee2a54a5d8409c2b52a52e0f66b2ecbf2f0e13c90d1ea9d7c92e9f13a091549d49d255da1273b9c4636e85483c9dd2a4ebb4dd2f83d4be952a4dd97a843962a12aa52d44abb48693edd93873c24205ba72cfc3967f190815a89507c90d22c92c4a17684f9d47ca0458942529ddbb27318b525af51137c92eed1273b9024f9097ab74e225472840b956a973e5c28f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Impossible (0x4000020001800002200000000000000000000, 0x210043328166984000000000000000000000) :=
  checkBlock 9 8 16 0x50b9c24542ed0a941b74b50e21dd529502a506dd7c8a91529502a68b233a8489525d4aa84b1769c25f1f210a49e12f9213056e884b9d2a70cbc20dba528b5708174eaa12269504acae2af92c5da39cf92c4215da109739d4ed6ea84295da0a52a8f2ed435f2953b85ab9d2eef0153412ea844889742952b17684bad5c2204ed03c95c48a05da1cb13435bab138486838bb432b9469428694aaa5f28f1355087a8816ea753e07150b74f5254a5578226656eaa41dd02102f5389de9d0713bd3a13b2309d38abcef6ea84a57c838a7c48bbc45dea246ef0ea9f42aa40557aa7ce248dde246ef0553d9c4f58ca741ed221ea9f389de117579df27529529576b1c8ba2a45cc70262b52b97ca58bc9d192e8a50a980ad4f5105084a660b2b3d52a5497449cf70d7093a18e991f21f29154a847ca3caf03851654a1d421c53e1528715248be51e85091996329d11748855384ee2a420c861dd27270e3152f81c4af150859ca1af93851e0917c9177a95c6b22a0be579390d709e49d4fa55da2728f13e27d1e50827d1e63768f50e6a127c1dd094798df3270b1579f27a93e1f2f50f93aac51e2132309147a141f3233ab1d427102fa0c9ca3df209147be61a13e858aaa5bac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Impossible (0x4000008001802002200000000000000000000, 0x210063328160084000000000000000000000) :=
  checkBlock 8 8 13 0x295f31d076b4e3e4f99e3b49d2547cb157f0d0c752850b1c3152a978f81ea712ea5d3e09d7cc9d7f050c78e862c7df25f91d13ecf31c4ebe61218b1d18af933c40afe1b3309f6293a5292a17ec57c8e1728e5638cf17ef931e120c58e9dc9d04ebe4e219e9d48a7c2952ac782c8c12e950774baa50d7680a9a0bb4ee95142c57c85499c3292d3d870ad4a94ba55196783bb94215da869ca7b03abb4e55488b4e8951528b62be40e29d3388531b3d7f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Impossible (0x4000008001800002200000000000000000000, 0x210063328162084000000000000000000000) :=
  checkBlock 9 8 17 0x3941ed3ac518e7282157ec53d63ae104fad63acf05aa0d9e6381431d95828a153a5fb15f3091c20e67b5f972132bf6281c53abf2d4b112a2441cd9e715f9633503dafc25d2b2b3889d80b153e0e69d15e4fa020dd3da64955fb15f22847681ed23394e89d6e9c417e854e94319294508a55797ee10c23749d8484c9edc25289d2549912a4cafe72c563c1409d6ea866a0a941b75de1bb210c79183dc8d5e47a841ba8b5791f2b62807338b74e59aa74133312444c922576e92aa908b4e80f53250952750e29d9a8284f69925646c55f886c9c3751ea92c41c5f207140be48b6e88509531891a54813995e7b02463d3a98e6af9508dd5c8508554abe48512b388ee39b7552bf76854a5c52b14f914a14a4c92b3d62bbc0ed50c750a07391bb47292ac53d9f2bf70891b948c840cad424642a502106ef309951edd0e5338a521a153198eac4e14790d4aad410ae14a870a15ca0716ebe43e4e2953953a0f96ea64952143b4e20d26342a3d52bf67c4c1c52a13e957082449f829c27b1137ca858e58823dba8b25412aa547b857248c23d162658e4f85c94a974a98491a56132dd25d3e7109584a1a5086ecac21e272377895c8c2031d919dc86a553e478309ac30a3c4ad1f0552be58ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Impossible (0x4000000801800002200000000000000000000, 0x21006b328160084000000000000000000000) :=
  checkBlock 8 7 12 0x8f96c5c07549a85ba0c58a975c20b5204ba8f3759f0902653f015a83dc540773dcb5330d0f2f96282c62a8307b6292ae1127010a196862c5526f963c8c255c27396a2742766ab508f6eaed9e62816a8f58b9c5a92a4b58ae184823caadd091c7c31a85ba52b1c22a554a88f0753ba84b1295babb12b48471285ba91b15f31314a13a93639627688b9219ea4648cee0e29d376566b0ee10add2765691a4d8ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Impossible (0x4000000001800002200000000000000000000, 0x21006bb28160084000000000000000000000) :=
  checkBlock 9 9 18 0x1170b1a88bf09d3d94b174082fe2f5122ea525c216563257e57b3d2b2704ca0ac58689fb1cbb2fc70869a14931d43aafd42c50751dd42242509458a9d728275932734c2a5920a91dd06c934d0a4e8204cf90a757e710e212315548c92fce669899cfd1f0571a68f9fa3ec92eccf4280ea7764b4cbf4ea840cf410eaa1548e22a44727472c8c389225087547b4d865783b8cf3534ca912e91091358ae49a465f02a4ce6b2748e86c7c388d386a3c246560e2653393acf649210284e2479fcd4408635082ab3c93275932703b954c2324e250aa57e9576840a94c90af639625d89d679c40d64f6484393d760ae7710ebb2c419ccac78faa408161c9d4a15e7539455588e510d40881429cabb045ce50d3290ac954a3cd31239f8c769a4e49cd395869c8cee19e5507563b4c548c669cf52b064c264e23da677428cf162710ead302b9564e699dd3aa1127091099204913099e4e20516245caa93289120413d16408559a881939c53abf12118ea123d0a15f2108b24ccea1958325524c9c4755fb15baf914a102dd7c89512d2752b014242564f0d0714e845b3c773b5423b445a757ef91275f89552824ebf3da548a99eb5274a58082949d40c9df317618133053b4f652a5414b054aae41dd2a0b51ca4aae49e579ee02769f3176982042c50609d619952acf938b12e4274eedd058a0d02cf86c14728814e90d0dd3b4eea10e24249d50b3c1da57428ea394dd5892a34d4a8f61824e634abb419e9540922508c3050c85da951dc8b38a74e15fbe626e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Impossible (0x80000008001802002200000000000000000000, 0x4210043128160084000000000000000000000) :=
  checkBlock 8 8 14 0xf71d18e203216484aa5cc752c146984ca45018299e1a71d4089f12ad32a4549160d6894fb15930d1198e872b860286847e3aa91ea86b144fc5e9f7f84ac04ff101709feb5202202ff548388ec485fe8e9dd3ec50b96982a43265ac53a8edff0d4b86383bc7c0778faa65b217fc054a21a892559f330ff8084b8e31d04494a315fe7733e6b015488299f013fc4060a1724c58b1d7f9ddca0a93b8e2242f5629731d08ccd58a7ac240f562a5c899a9cb010c57a8ff80c153e202e5070c060a952858f2310572a1a4a81eb054a912973183165b051012560ae52a50d3b8244ba235c2971c282891b950d48a253efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Impossible (0x80000000081802002200000000000000000000, 0x421004b128160084000000000000000000000) :=
  checkBlock 8 11 14 0x1ca69c4c226b92548969cd423d1211f174a834e269172a943766a8294a172448459dd4b3554a1a49c22ab58ea0447a9411abf7284748d47ad4bf8a80baa93b91e4f52cce2e03ba5c2549ea59a97ea908aa043b91ea514a4eb766a455c2e512d5482d4e24ecd61b2789c045491522a1dc6722d4aa902254a46aa62ae5809ba08b80c54224d640480c54102b531b7666e5436262e49981ae26a5225ca86a3c224b972952414e54348f4aa5da6ff08bad4294ee1dd77054a95217e4ba549d3744a8bb54bfc8c9522327584a041c2b94a9522e435a3cbf4097727868e1213131125cc647f9ba1ad2a51c6b5c8775fcfc529fe25d2a21c70a5cdd5caedcafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Impossible (0x80000020001802002200000000000000000000, 0x421004b1a8160084000000000000000000000) :=
  checkBlock 8 8 15 0x6b1ba3160a70c8490aa411b238483ba545cc652144dc218c5c9ba2fd0a255326b82b944f464a7d8a0d6958295225417cf6891dc112776292b470896292a4ed0a549ae1a01c53e8562b241ac35a7e4305064c2464c858a46c35ba1628d07b448855cb843161a224b904ba258a4ac2409727974ee2fc35c347044c35c210ac52a62e23217e1ae1a390c86a0a1ba8f0953d9bab92643852a3851ac527919234c53843bafd0a205526b72cfc09d4ac16425481ed2a6290c4485f9ee766b868254ef0d27c112c54a9234fc15bb2718a11a4850962a55ba54844c142061b1912a45d1e8d2a4c5058a3c95469724355210d4cc850162bfc435125a823cf2b543572214992345c8be8962b85cabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Impossible (0x80000000001802002200000000000000000000, 0x421006b1a8160084000000000000000000000) :=
  checkBlock 9 8 16 0x44a34c58ab849b844b865a6e844b8666bb12ac711998827e6b2d09f4684ea7e324544683ba652b2d54844aa49f4558a6b91823cd6952428b2a421a6b27b1c1432d63d0c0714a9125f358714fc8da62740c652a349996aa4dd10191c742a64618b018ac8413a816e95208950b763a909218ab1c152814ba428a9630d99840c05133d422b0196901829ba891ba23add44ad4456661ac2fd12205bb3389ae4202892f93e204b14797e08f40962f52fc2951e4fa266627c82afc9510258c744a91313081588dd5f88144cd4d60634ba2444e02952c5768d176042c4e7244d028913944842cf502b92c63a2e42628989c742c5ea05d2265aa51124aa3603338a89fc74992c61aa904ac34dd02ea24b990c75013a91506b34cc41e62a86a27012251a12a4dc44a56561eb1d436472110d91c05134cb140a731212117318ad0c4792f13a385f05f45a544fa24376521bb1d455ea89a3e6622689234b108d6299c374ea429121e4852258a103330c71352a3c2052ac735b4dcaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Impossible (0x80000000001a00042200000000000000000000, 0x4210043128162084000000000000000000000) :=
  checkBlock 8 9 13 0x95115478235128f1caeb84b9cf50215ee5d84a1a89b2411e9522c9f7b83954ab92541028f2be268fa25ce05ca0626e545cf575c147a8234bef54f86ea1dde04854a64bd63e8b0ef0ef3aaa48494a82b949e87448374ce3d8bc4cdea70838667153c8f65f4a82963e8b0f63dce54599c1134493ca9728205bb1d0a6a57782261ae53866622dee875c83bdba44cdd190e596a2a2631d77d0c6283ac75cb1306ec35ca10315294dd7accc0854098c8b8693e54bdd1eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Impossible (0x80000000001a04002200000000000000000000, 0x42100431281620c4000000000000000000000) :=
  checkBlock 9 7 15 0x994a93e4588ccac23d4a448954cc84c21168f0f591a7ce2f7049c5d16eb23a48c48d0a4ba7cc70a18e827e2a49cc50d2251ae51421ec1c4be6b029ca4bf1f46850c744550e04a9e4be978f9268da1bbe12105639ca5499c242f57798e123909adca970f5388234e247dba53448279c4893da7d32ff0a589810aa189b9421b4b44bbc225dea512777a4e2e10aef05124e630d2543a8299c447a1493508712141c62642c8c930859bbfd12dd0f21ea75508c210e21cc28f11ea1428779acf70697b86b89c8c359ee1bb2344bfc33844924be57a4ce28d8483a8718692ca5086bdc2fa4cf53883be2e15e27393dd4252a345091324ce29d4581eeef3ad1b0906ea24d63ac4c09f6e9d7097b9de1de9789c8c77a4c7b9de0896e98626a5031a7dba4cc989316e9de3d4e29731c9f8e93389bfd32f9095c244caa4224c24ca7c52886be4a54784493af91ed3e8b7b905050c24bb173e49d20a849f2951f27aaa5d6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Impossible (0x80000000001a00002200000000000000000000, 0x42100431281660c4000000000000000000000) :=
  checkBlock 8 9 15 0x2743753a7aa04930579ac8b89a2ea5035a9626e11f21c53a8493201adf3139993d4aff0102dd4cc15ee778709166106582a6509275fe9502649e0eb3520666e508d99b74425baef3d5f27b88988a9d4816e9ea6708b729ea6ea1dfea112a31e0a116958691508ca75122652b05425d613a13e994ac1412ef91528b4ac35ee21a435128b0894f98e31d4a09f4cc1491c252af70f945a12eb7ab24089226eb25dcb09739150e14a90b0d1020429d63aef6e8216666322a12e93a1bbdcb09089708475df155284f6671514f528eb1d121999130d72a2dfe21c44d5e9512aeb05893cae122409267557b943ad2a0759d50225d225d091205d6dd2c5cb09047656a57b91375852a04e172a2e0ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Impossible (0x80000020001800202200000000000000000000, 0x4210043128362084000000000000000000000) :=
  checkBlock 9 8 18 0x1d65a975ac2407547ad489212c52f8949d4b14bc344fe6a0a162a6280a36129089904492f214cb14a9090a3ddeb186b9414b010caa125448c9e44d7e22701285ca77b151a03ba127149b161a047aa5024f04089550962719a94a770772044497cef9a8810ee1133f479df3538c9c5098a438eee50913281028f3899446a15524a89362c352128a2548d39502394953bd262674543421aef389429362c25baf9075848266027c8549dd7e77c5c10e892851a5cc65ca040a85de5a9cb290e540be5ba213350994492a9705cca50246962dd0774abe61ae708cae56a0871dd13131728cad485232295125f85f9cd428d087549730d7284ae120e28d215fe17cef0d0969ac6321a774491a0bf0910b0d2352eef03ba14879181750a6b1dc8d4b92b1329988d43612909742361205d2f9ac8718c7386bfd12e562b845a9620b986ad48d37502019e02635094a8d11a21d4a24e751028d50b74126dd849d611249b74eec57c82f97e991217385f2fdd64f4992242fafe4e63099329123ad7e8d142485124857e242a5425bac54a901204b1112a11215c942dd21b190dd5894a40919226dd0eb339cd428d21a2851a102b95a88712d3c912b92047752b85cb05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Impossible (0x80000000001800202200000000000000000000, 0x4210063128362084000000000000000000000) :=
  checkBlock 9 8 17 0x16a4c852ad5092659e8d31421ac58483b9e48111e8d5ab844081c57e8d214896294a41410b238486294280c8d328d728890a52a4ee1c440c367e55050a348f2542a526779a8a94094a670532251a93850b1c514e242c8c31ce29362c25baf9050b1e0a4544b97f0d12386a02434434e28d8483d92e7109738a2532c76288f5a842ae4a114924701255428d08da0a6e0797090b0d0a1226924aa028d91b141edc22352a3841ecce8d44d420894aa02731133d99c18cf64a8386463e6264f4497c11a4f17e468985f385129762a642060211380a1a8d03a97e3a80aa5121128d4a8890894391ea9226e15c8479e48d2641ed329504ccbf0d4c91a8962ad5caff0a90816ea2af98f80c2b954c7414af9052a54cea930b748a83ba9443a3446afe2ee50778b88f9dd5225c23a7719d4aa93857212e6ecd52ab580b9c72a2a22a62a3a5d08f50823dfe892556a18e22ac7709f24f25d8a8d23a4758a126a167b7612063a358a72a1b091ba086a04e147ad4dd84b3c8684ca240e289969ca971c212a5f8a9ca8f5abfc1330962825526c56ebe626ef04d5ca8d4662e23aef11211e33a3542e56798a6e8dd0775aaa4e510972840a5c96a548f5ab3e0223421c4251e8d2d63b1908d3162680a546e8205bab9294b58c8b509933a84950dd40942892fd1ae5828952942654a5092306344a651762c742567a3bd0562887448e508fafd2a17e95899dec52c61212e4b04a99d8abf4ca35f2eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Impossible (0x80000000201810002200000000000000000000, 0x4210043128362284000000000000000000000) :=
  checkBlock 8 7 15 0x225bb051318bbe47c87ccb51d8bbd423dea5a8123055296b1717e9d4591d2029d374b54fc64458049c9c8af58ba1245cb52a47423b1982a1233c2ec65eb175a8996e9c41eb4b8b85f080c9e0afb4253a1153886150c5c38a64b507ca862e90a143ee0a1ea4763f093ec3ee4250a2b058b9743b97e9d4583cc2426602224bf7dc1425a77848279de0b1708550be52ac508bbd4c59e8295eb1726410a23ce23bc5df21de027bb14065428e28f809eab58e823af780a65baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Impossible (0x80000000201800002200000000000000000000, 0x4210043128372284000000000000000000000) :=
  checkBlock 9 10 18 0x45a166a6316a529ef1902b8e2899aa4f2d1174f893243274a92344c930912b9ef1972974243277d8489029322690bedcadd1ba294163352ec24589528cbedca040a4e2e4864e9522e16b2d37626214dd8cb960ae71020aefb49d2a1cc40922fb2648b1274aae53e11b134642057250a2c4b57246839a353afb7283ed3a6ec842048d2861208c974c6b92742ba34a97db95ce152e50ae8d027df67139a4e9d7cafc14b2d7da3a4e8142877a90c22689284ba23a575291a61454938b88912d4cc044987b449235fbec49852bec8aa4d13174a87a83aa2ce52bd122bd268288952c5c77891a1543091420c6974488b5f8ef4994a990459862e117133ee6a3ed099187dc054a1393392c5041c48ebf2962a8b2643091d388712154222a7a98e47098f88fa4709405ee071579de591de2240e65f89913299c4a131c249511372838a5c508e25f3192afb017dea718aa2d268d085849268b89310a877793d225174a9174241c6128b85f0712f9cd329303ca6602a53b87745a75f2c50f910a2051b097a87a84655f050e2f58ba0423deaef2464088f77b954208d72c248b0e645a74a95f88ec242360a8e9c4728a58291a14b198ec041c4792e94a22e7797502f520a15f0540840c240713ac74965290301778652955210977a042949a1ccf546c05ca89046c56027b82be268924ef582a556acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Impossible (0x80000020001810002200000000000000000000, 0x4210043328362284000000000000000000000) :=
  checkBlock 8 7 15 0x4641c52a2bc4ca7c954258a07b4f8ef271014ec64c54488093b2152c1413f3de429e9752a4f9211493b92744a55012853a0bf052120ee4497f0590a5423269232894ea7d8a26a5127e1ce1217e43938571acbf3d8999cc27cf23b93b2744a540ee9922cf61dc2b8d63997e7b4a839ccd3f05f9ed2a2545f3bc9d12c586b840c59ec8e0a02be629f2b9762e8481e4be7c8f7408674889f38c9c1c5f2a90bf93b841132798895224e258952b50424bf233e4e244b161af50513b857c150d4487b13a670ce77212828ee9f4a8426569515e11f278493504f224ca9512a113352550593a127789be44a891122892029593c34e22949ec24126714493280c3449cf64851295880a9449c8550933092430d3ba542029527490a261a07738a549920238a16129f6281024f23e66f908148893c052a0992567e7762c34f748552dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Impossible (0x80000020011804002200000000000000000000, 0x4210043328372284000000000000000000000) :=
  checkBlock 8 7 17 0x2763284a26485137c92f3505fc251a42838a4f0d7782255f2b0853593dca2152b0c695a24bf4a872cb420af93bcee49d2a9d1cc8c2850a43443b94770733ba54be4641dc9593c3489a321ae1a21abf4660206b2fa548522ca13de6b3f046c35de17287215ca5086b212a13dd2b233d81132e67e4f72c6413b214ac14395432fd27ae90a26693d0d3b090793b9167282fc9ca29983da545f22c855fc351208d4a8f70d21a9d8792f82f9dc791ec6b9f9eee5016a5f93cf6122246b86bbd2e5d097a3844d0e464ee1dd2f470ee25a9d4491a17486a5484a349930886be47b428779ca890f986a1442512951128d4b9ae7e4b41dd3b2313d7cc4c12abf24291a24be11a9527d2e02f94d1a7127c7727489255f30d99bfc0772252b054b49d909050f29d7c9dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Impossible (0x80000020001804002200000000000000000000, 0x4210043338372284000000000000000000000) :=
  checkBlock 8 9 14 0x79224a509304ec86469f939167128402bcee6152c8424e43094a88924e2e5092e9c5014fb7408952a2d5e224869dc434ee95abd2a0e2809ec274b9809753ef706ec25ca869de21ae5294ef9089492990c3443424e1a974c91b09080a661a08d4bca61282b7414280c251a868486127710186a266e8869dcbe972a532e59f8a69c484823613291614cc061add080c250d46813f012564689a14a921a84b7532e599bfc2a494bfc0ee6577a4c49c04e212e791fe12e714994309025e132338a2e93bd41a6028488527242c4d1750b951a089cd4e250c244a82848a3494a933b93f2710e41422d27291e4e250bd44285fc062690850a147384b953a04a9847790a9410b399f93a7286309d939ec872167a0ff9995e24e822bd4a50cd513130639992780c3449e0aa2a6686821b3342c8d297f80c6894b9c49910e8549c25baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Impossible (0x80000020001800002200000000000000000000, 0x4210043328376284000000000000000000000) :=
  checkBlock 8 8 13 0x39ce152c050913e08990b85274a8295c28b24e9596c144093925644c85c23be128b82a6028ca94b108952b849f844a95c30596b94162ef2a4ba12305044cee7e99b850a12e810f64bb840af73c9e0a41435a15c2894a838a2499bfc49dce7ba03055ac34266812c61a0e540c243be4e44c35ce22438886a44b193a7c8182b742043c845a15123db857211b35035a051af94e82ba540ee459a53a05731ae52a8924e2253af907ca85214ab860a11ae1082a7c954e95221a9570c8c8b9ec5492721aa94688d0714a9324693e40c9d3af97a82049a6310ae1080c14f59c87b429f28d089828448e7392151a9d26a21444c660a4344fc319168986a15c2b90e644df2384f97aaa5cabf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Impossible (0x80020000801800002200000000000000000000, 0x4210063328362284000000000000000000000) :=
  checkBlock 7 7 13 0x8f3741321d503274c66a39d620b1868e2205126ec9e12b50b50204eadd3965258c25ce23aa53940a96ec75ca8aad5feb91ca11f46c54e55a896c34456830970850a2c9908742c244bc8c4e871063428e64aa4e12dd7cb1425a894c872a749505097682c5848395154494277126126e586a65fe18a9942409749b14a184b75f2c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Impossible (0x80020000001800002200000000000000000000, 0x4210063b28362284000000000000000000000) :=
  checkBlock 9 9 15 0xbf18a992d46287725ab92fc1173da099296b1e2a0c596cfc3252b1586ccc10d5ccfcc78b844abd6a20b1711a4641cd5e8d2a5124aad59e4b41748d8aafcc531c2253363a644e842a750d62c242358a2559e99ad5c24cc3842365a2152d70cce2abf22a2254ac708d6e880ccd424a92309763b84dd4058a99040b755270854b74e1998e14058ab57fb9421a27542812555e22a950479c61a1028f548449c52b27809331c222ea95280eb2d9aaa493c356a03aaa54a70ccdcb0124e3952e3954a6ec15720cf93c349ab7404ea066a46a24dd99b943861a0e1112a999c55caff09310a8ac25ca8b99f055fb9c6e837496630af828e54e9ba8150810aa13894a7707732aa4514e3096482161a9d11a246e14eb94055549395290a61998184eea54cb744e824d3323415ca24f092348503b98caf224ea46a65baa16381270922dce35116849c4990732a84caa61a95049c162e1cc77849169d049469394eb9449e1254b757e214216825fa2c358899997e990f248c91c35054f4bf4688918f271cc854ec2442499358709428d09350a02999188ac253945d7ee50ea3890a6494a28512193312565f830afd8e2fd2a4e912712849e844a3cc66492a8584835a2493063ccc31ce6ff468f6670e29d06b258255127321527092722147550a12e54cb758af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Impossible (0x80000000801800002200000000000000000000, 0x4230063328362284000000000000000000000) :=
  checkBlock 7 10 12 0x43486be46ea1a0a18e9dd26ff0f58e931404638ee9386863c9c13a8d4b49f0d3ddc22030d1018e90d4063f2d0c78ec85fec533c13280cb58a07a93e3a4b51d5cc04ff7083a8652fc9c4c91a5281aceb1d2352f01035a661a8aa559eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Impossible (0x80000000001800002200000000000000000000, 0x4230063b28362284000000000000000000000) :=
  checkBlock 9 9 17 0x7711aa19ab1c2030d9fb1418af9528b908d2f90ac586b8447e86262492844367e4c4c2399c40c71f2891f4f90e856291d11550827d3a732157e58a3412f0d2e64210b4126b0108742a851a11b31374a17cb15ca09d80b1c4352ac925a12e7711a95112f986812e712161af90854e84ba151ae50f986a029535b15c30921a1dc2125f359ea952a5c26e880a944e9c444a34a914246b949521ae1638a903ba74859a848a3446be496b7552f51337aa0ae15f880c742a68b0d29623b1f3085124ce627d0b09090c34a99683e4794861a7113a275f254c0666f504b9dca4be61a084a361af921a80a54d6e10a1049b74ee4bc26569ea6614990cce1a1a43bb842766b093d602e562a6410162c35ca0e580b15ea4363eb51556e854852aa5f228592dd2e41ddba9682167e774663ac580823542dd1523e4a93884fa15bac53241baf931952708dd38463aa59267827d93353e42a5ea13f7f9f2851ecef1d62c044ac9f4a870b2412b469cdbaa163863c7c63c058b054c8262a95cb940a55cb75531903743ba5d3ec5298e570812e6531a259e03ba163a4ea7c9564c045c893838a352ec54f84d4c5a49242e493014ac156a202c5098a027b37642c920a08931cd4dd039a34dd95a4280c747ac158a4044e81bb2b8e93a774292b4ab159267a7c6e814285959c43fd2e25c184e2894fa3438821512514fa749504fa350a052542ff3b93e858ea0add62be4256c546919315ba2544151add0319c51a4b4f96e92ac539b1e12f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Impossible (0x8001802002200000000000000000000, 0x84210043128160084000000000000000000000) :=
  checkBlock 9 8 15 0x25e3a0914a98ac97c8254c6971124ab26770d1520c94abe61a1168762c4c52886a541930d4a9caf923aa53b886a547112a3e54a589dd2e0f55099c509722e54a4052a779184b47ca5d2b0d0971dd5246b9626ff0e134c869dc09564b4e1a254714eb15f2081648ee9504291a533883261a2ea54eec54b81929d315f30d17305076b4e1a12b0d11a54bfcd7330a9769ea3d60a11b0539603230917681c6469182bed129f0729da6b5493a458e54b872aa53e10af55087b1f30d3b4f54141cd529727d2acf035a24cf18a7b8689f82052ac97cc363e3b42753eff21acf998a90894650a770e5449f29f152275ca4a8f962c042029d728809ec31602774a83e53a46a453f059184fc142558a6487b76c34548a96293a7a85cbb5ca1ec5cb949f82c8df622c49ca97c99e951163b8895c8674eb94475f21cb1d1cae121af93db1626bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Impossible (0x20001802002200000000000000000000, 0x8421004b128160084000000000000000000000) :=
  checkBlock 9 8 17 0x95a468c9fe4344c4151e7f88d1217fbb5521531544cc57c89ba268f1525cafc9922a20a8d9187caa626ff315ca6b070c8e0a89895bb6322349d1139ab761a1bb131ba324a5829da5710c2749570a1a435191c5da18a8923c856e9ae42224a104f952614483baa48d4a8a927c7b20572ed3142352a3b850c158add8a85ca044497f130449a50e3d8ee0b98cc8c2e5c31317d1c70823d4a40c6443aa4e1a398a43044a9632628b909d89a55c25712d89842a94b527632264b14684a90ab970840a2485234bf2555210a99232e1629adcb3f0dd5098a0dd3b5726290d2e1bac50857690d415ba953b842844bb5030d0b1192856e889b74ed52be40e30d7690d03895caa776ea551e07782a54235c2c504a97289768224af056e9543140af056ea24d69d4f8255c3051f2c50952e61a82bb57f270a9275da72872a348caa54a1229d2153e046b96274723227ce22751a3b5526b7f89f0ed4487ac143d60aed3da7435a344348d76aa52a0829c4bedd3fd42c702e4ce811728702eb752a509dc3e5ba2a5da31824705628e2dd4483160a894397e7e1333508921495729ea5d05f25d2aed0e54b8ce8d7f8a12d43e5da8105ca15c22c48146b947c8f93b4e246a551ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Impossible (0x80041802002200000000000000000000, 0x8421006b128160084000000000000000000000) :=
  checkBlock 8 7 14 0x44c04dd1bab506ecce2695ae410a65589ba5a8409ad7e21a80a04994a816a5931cbf1d2944352a81018ce7332f92e4fc05128d0ed8686546805d2fc74a2a50e68d12e8111a1754a7cc05120774054a892144b83bad5125d8d6815c8f903bc8d322254a7cc052aa908109fa1c5c243354496313a389523c4a915479128107cc4ced449de6617c2f8f980c5c2952a5c8205728f42895162dd3b81dd525291e63c54234a52fc5d13330951018ba24be2245ca54ef23040b1d2a14a814783757285172953b88d242a52743e52a7714a8f44c4cd6d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Impossible (0x80001802002200000000000000000000, 0x8421006b168160084000000000000000000000) :=
  checkBlock 9 8 16 0xee2027752ccc226262163a13a992c66a7101dd431d99a4608f35a14215427722626d313128632135a89c61a13b19908152899693af94ac4688d4a9f223a3d549ac46b3c4688d549f2bb9183763aa109d9a81429da1be5218ea1a7102858f1d9aa5619cbf86a34112714294a2247c88b64a561a17e6b2251aa99984e8958694a14a9ab1e871f0276427ca54d72310d408850b5294c6814785f4e85f448ee08d4e94a5f0dd52a3c1f2818a88d86a54d73369bd490a1a4552a052c558e89a181129d358f55498f190bf44a1a7a80aaa52d632891929554c86560c75293e6487154d246485f639f2dd02048d35a7d3a0e28554afc2948154ae41ea718286b699529591846cc413af9484e2f50a57c98edd2e412b216989f0b93ba2c6e85a9dc814ab4e3e0651ada6957ac542fcc61129d2d51a0975acac22d2ac9548204ceb50ee952c4152892f889255f26b69c3666ed05a9de3e1de862942862a2e5daa91da23a716e93af9998112a58a83bc7e1a8b0774491552aa42fd3a26a716ebe626e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Impossible (0x1802002200000000000000000000, 0x842100eb128160084000000000000000000000) :=
  checkBlock 8 8 17 0x22b0508d52c5c315c282afc1ad02224f615246c5d76cf09910ae13258a5284ab143858a4ab9472b3d1f2fd3a868909dc0a13ba54892a9171f19e44a465f9922742852a2253a5fc7e6a710b1294ca14a8f2fc246579fa3e5f9dcaa294ce0f6954ec9c294ae06152a24d610aa547b4c2426b4490a3250e1ec9721e3e0893890ac947849cf6c95fb15baf905cc649e5f99e0b1729168f2fe2693890ad4dd02d503359dc345285aa0493c161a01168144cd63eb554846a3c2349d9aafd0572c4c225ca3953a08d44a3c23512cf5a8cf23d4b17809da0716e9da850ca116cf448a1102715fa74080aa63e77449a6a57cb9cf5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Impossible (0x1a00042200000000000000000000, 0x84210043128162084000000000000000000000) :=
  checkBlock 8 9 14 0x448225031f23eef39dda64c3422449d1e8d2e66a02e4f73f72c4dc30111226440abcf60d68914a3955f137380815cc05cb2343407757d1dcb130898ca271775c14072c7572530f69f11d329213bce28f1dc475720b93db9515162dd3b852912e74751f13a39013740ee957089576a020714a90244c55eb2109f4ac5c11b298a91223c27d2b1512add225db0d11229447a25021c24d1ce892c4eee59987b0f54c9924d52121ae71edda770774093222b0d3bc997a844a340c25f3ba7c7b76a5440889739ba52ae63eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Impossible (0x1a00002200000000000000000000, 0x842100431281620c4000000000000000000000) :=
  checkBlock 9 9 17 0x1f2eb3fc22a715484fa4512ed027e1a76bdd129d1160f68b44a948287b87fbd4f72ea241de0a9d4587f8f54fc153222ef924623c9f86bdc8b83bc5e3e7c8817a86722a9f4cc52e2ef986bfdda951ba22d3a0d2e54c889b94f5528dd117469baa503bbfc1ddba9989891cc4a58ba75f23fc52bd59213b7bc351703892285548429c43290b193bcf547c244a21c62f0d4e87b0f58a819c7cf65f0f6dd52bfdda13ef73bc294e13088ab24a54590139532ff03d93f0d7b87ac54208a5408e24887110592195327b081102893d54a8d05f3da7dfeed4a8f71eac911713aaf8989977be413a8922af97a8438ce8109d999267772842be413b338987146a2c338f93ba65baff50b1c4554a20282b9c4487b43bfc4360a72a5410e5310e897f9cea58b9ba20408989934dd72a9408f759fe4d52840a14a5729216ec1410a4abfcf726b8516b90116349c4774ca7dee08d2f87757c5c997588b13e8688e91a9f29516f73acef1017ba2608d4bc4dde9902361a9375846926eb5793e04551a892f95e6b022cca712f90e3b9329377c5df2089a2e0a087328ee57c5df2eb09d07145be61a0e28b82bdd92c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Impossible (0x41800202200000000000000000000, 0x84210043128362084000000000000000000000) :=
  checkBlock 9 8 16 0x33d428d11d5491aff3e4c53bc4663a2fcef3fd7221aef589013e552202cf3fd4a628891f21f31380aa4b108ebae0a809f2a117ec54694c215424a854a54f5224c52e8651dec52c4890195fe73638651ea831eccea146a6405cc662f0575854a544aae5fe77bb411d89bbe1a2328d0a589c5c1024ccfe26e139e0205cc0646eb101469c31308d75a3c8092a20512cf8289913246c04f50cf40a3c25c8f40ae489869548f63d51a950a95288ecc439c051a897fad421562828a52544350ab1086aa4b94291552942e72682d45cac5de204a0c050d2c552ff226e10a92962a112ef2fe2e86b9cba10647cfcbf073509028925ca50509464652b8444942225175f9dee70a580858c551e7a8a54a97e20335294c74482ac541eac73991e8950bfc5f82fe473f1499192aff8a85093544bfcbf898a125501314bf8bbe51a050c8e7e8d08d0775096313404a591be4e73bdba3bc46952954643aca540ae5dafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Impossible (0x1800202200000008000000000000, 0x84210043168362084000000000000000000000) :=
  checkBlock 8 8 14 0x4ec46a651702abe51a5288d5490d23a46aa56a10546a643d62ab57081c61ab920c1628f3888aa0572a9054ae502a50e20c78cc8d065fa3420572434f5102a546883235529576bfc08d6ec04b53b552374a17cb9c17208f5cc356a1174799e83058a0e32a12fd1b0540880b3c1330d93a2644d6a0ee8f33e2f054a8952945098a10e8f3281a58abf195327aa3452bb5f2eb050a34b508d829da950838291a3e48d76c5c0dd54a0d1a5ab9c709da095295bb237c97e7e07c91b2b76c542548d828f91528d76c5d1e1f215cf976a547581cd432339df28d5f8710ed41aa45c839c9aa93850643a94205ceb504aa5d6a5084a9daa97c812af99fa2e8352a35fefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Impossible (0x1800202200000000040000000000, 0x84210043168362084000000008000000000000) :=
  checkBlock 8 8 15 0x2fc1428d4799eeb829fe0ff5a9c45aae5da08f829fe6791ab586a0423411e815a9f60ee8f33e2eeb829fe3fd0d7a82362afb08f7f88d7dc5c4682e60b27759f70d76a54374bf0952c4be1bab12351e39c4aa357eed385f616ae70d246bd44651e5f88d7a8a55c88d4abb5fea9023d6aeb86846c6486c4dfe4546eb9ce11ba2e62a8bbb5f6ef04ac350a2658a5280fb39afc8f50c142fdd60a18abfcbf7d9def52951a44c1235189a1afb6e88d06e8e28f4294a1ba712452aa92c5daf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Impossible (0x1800202200000000000000000000, 0x84210043168362084000000008040000000000) :=
  checkBlock 9 8 16 0x2358a33c508a16292a8f82bac638ef4a89552846be4e162a64dd0a508f75a34e18283bd1af91f2e162831ca589be42352a638a53bc15bafb043a0d1a2e54a0bf8bbecff4152aed10d7d82a5dafb4a86ebed8a528ef0ef1db17478ed5fbed0a0a96e9947ca944360a3ed0576a5447882c5d2a11eed33d5277ad5d6115708478835a94b190a995a54b976bfce70e18285ab9ce12e8739f2ef868204caf911e54ad4a516ab921a0e2573e4ca5fa55da3bc958e786bb4f9052be58b056ebec3744782e56a715492aed7d86eb9e0210a3d87b62a560a21ac5054a161aed295f2eb9f90c254a53148a255f6234957684ba2438a0d3218aef11a4abb4b61429531499398a5038906ff469bac73bc398ed778e295488ed0dd7d82fbd5320f98a9c5da9509935a267da94c55483ad1a11aff474e7448eeef0ff4160212eff38a54406261fe5f7d873c0444d0eff08f589cefb9f873c04f53fcb626487234cf224e6a95a80eec54abacef14af9017e7350c144ad237fbd51a1ff05528f96e88698f0562bec2a5ea638f54152a1c27b5282fd2b0562a6415283469726e87da0b174abb4621f273bec3fd8e0ff7da248754a943bdc2c503edda8f2243fc22bb45d38a1d52b51f22646ebe505448f93b476bbceb315060e277bfc3e57eeb3da54872d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Impossible (0x201800002200000000000000000000, 0x84210043128362284000000000000000000000) :=
  checkBlock 9 9 16 0x22c16b239f840963498b886ad4e335040ad61a17c8f4a84b5f65aa553f2716a2054a06347a14a52e9bb1914a10d8cb948ba4eb582845c86810852051e57b949f7db9c2d42452b270815a8e552c660a16a162e582c8c828575ac351504a9ec44a7ca9a39624994b177dbb40af7da35ca232fb02b98df695375724c825c348f9053d5327da35f2046d1df6e50654cb75ce0e28508d8fc541cdee07745a14958fc3413e814aae5dabf1172e86ec9d322031308d2324f9f83491a6111a7128ea124d5e2251f174583742fc367e478fb91838c362e7705293e7e22e772346957a240bafb10134a661abf4a8089498d252cdc7b17050a26460f7235f8a18ba0a99082a4e2e0a934a4df61f610a3bcfd265f8f5330d05f458ce5792748e0219caf45ce215f170719aa2ca58f84d4a58fa3a6103892d7e77a65ee28422dde0c6533d48b5791e7149a35f2c50f94589907386bb5520a11ca40c149929a35625283b5022064e4648c9131777c341c6327a8713d51e1da7102ac34e241a05121ca1031749e1a89102f54ac142951a235123892a49c4350252a25ce14ae5052a25cb1349e0b015ab3c24218b3d8bc548a85f93e553dc8b8c827caf195a89ac5d2a6ebb5f67a80f79fc8df69506ecfe6a0896ec864e9f13d4a8910ed44ad4a58c9420e2479743ba558b178280711168989823d53134988b05598a24a52148988b43a863ec58bc748b822deb154abb5f2c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Impossible (0x20001808002200000000000000000000, 0x84210043328362284000000000000000000000) :=
  checkBlock 9 8 15 0x6e92a58a8415e713d4f66ea74a5091328814a9620af2fb94f73d5421caa15fa341c417e952664669294f61424a9c42548d30a95ba25ca57ab140d68d86822a8d54854a554a21a95959ac9482354a5099e2b337a92906b33c54f5089cce1a99295056e83da94589424cbbc39858c343d542409631599840a74b135a35caff0c586872891bbd8a65072c8d8a52a24bf1fe14aaf266ff8aa4ef54687fc34509ea45d8ae50ff86bbd3a0c54f95f231130d3fc448548852754244ccdfe91c4dbaf90e221411522c64a2914686ea155222e8d04890b3f58c640ee413d9f27104f9c49186b7490a32f54e84fa141225186832a44f58ca740c6ff3d9211eb15464be6ea9512234234be10b193d48d3e4e29d5f8869227b22c2bd028d3bc24682a94abb448dee244245129d768ff076afdee851fea53189109f869150be48d7e7f9ec7ba7dda9521a3fd223e50a1fe7b1ee9f4ab74e20f534a54a50918a8ff7ca1a4fb7552c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Impossible (0x20001810002200000000000000000000, 0x8421004332836a284000000000000000000000) :=
  checkBlock 8 9 14 0x152f538446450a42c50bf4ab860a13f057aa2a5d05fc9df27f9277b8ff5a813e713dbdd8b0d062a7c3157e892960a27c24677464f6529430570a7415315388a9152f97a88b3e512117190818693e1164093e42a0e32893853a0e27ac544593e5483d9c61a24e7b7aa0c12728c34f6895a9171060e3274497c19ce270bfca08a97ca3c2091545ce254afc2767b0f74fa44f986cd408b909ee0a7c84c4e22fd525522e2a854abb42be4618dfe9382bdf21f327314b14fc8c3de4e2bc9f62844a7cf991c860a27c4882bcace29505f4a93ec50ff5092223d623153ea98a8589f265254225f24e847be52a4fc9c24e8f3fdf24faa44f9337cb161add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Impossible (0x20001800002200000000000000000000, 0x8421004332837a284000000000000000000000) :=
  checkBlock 9 9 19 0x27c95095b8489829dee51ca39c73880aa5057fb94e1528e72030514ae15acb427dde4a5ce39424ee740ad60a58c343949f82962dd1164351945422e2a43662891124b91773a2a1ad3e15e8b39c9f1170d82a056a394a910e4b873c151e81528829358a9950d24e03590c8a612062a1029f86a252aed1ca1195cb960a4c9c207144b9dda12724ee13d60af90675781c27f916592697c653d8654d4e609e73429eae50284bf157f912709f2205da0d65f7aaa51a39472be4e107a9742eb84993da2a7c83db942ab84f546c1472824d0335768ed70a42b9282469f2a94a8254e2ed1ea27c46b960a3d49576c8c102235cb35265ce204809a49104ac9dee550d6245ce711ce3987372a360a1ce4fa325523420632829c5da890e624cee1dd0212aed3d4e20b232c3424e4f05086a064ef5469caf94eafc04cc864f234f9165087722c1a52a45a46bf1ea464486573b2e88d1729ba24388714e834cd5324a9ee469f7b890a1b3f0529ee42234a54a8eeaf09522a8d388aa485729f6e84c8ef499c5011014c8d221af509f7aa64e250a748a9de898455de710af2ba66a1406460af7aa2e710f538a85268d2949393e202a507752abc9f91814a6b9f849a34a557c8e26089d449d38a032786b75f248448d7e9522c9f14a2753e4680925f4690b2325dcb1902142e4a1919edcb199f9f20a1729ecf95fc4dc2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Impossible (0x20000001800042200000000000000000000, 0x84210063328362284000000000000000000000) :=
  checkBlock 7 8 13 0x434204e547ae457919384708a54491e4aa359e29429502395128f2bc2067a11ae508d40abca544b3dce62c042752a08186aa44481dd4a8954b9412a4d9eb857220a950e1418274d2e12352a3741013d944be4ba3440aa512e567bfc08b1168144bfe3a7085f08ca34e62252e1c51eff6798aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Impossible (0x20000001800002200000000000000000000, 0x842100633283622c4000000000000000000000) :=
  checkBlock 9 9 19 0x1016eb9c046a0dfedd63823cca676498a18e6498add57be43e61a10d64be4e162886c7486bfc14b3564846bfcaf2958e2258af96ebdc86813ab140b3cb982823646c533dde28412398a35fec70a97f9deb9046abe46c519e14ae7808639732308f5ca9458b3e0a4742c4a14059e8d31cef7f846afcc706b91b15f25372c5c7f882bfcef72877be48d6e91f3bc1c441a34ca3485d1ca693b90eff0877f8dd77a153a0dd7ca254a22a8d03da149a24d1ae51f208d2fbfc893e5ca22441a345d6eaa439438b75fe0a2dd738dd0dd72a35f29d5f88123a0818eaa5caa523305040a948526b8572044bfce2071329849354be50509d868528717ccd4ff052c751e5f9fea96ebdd920dd8681428523afdc2f73bc9f852b7415cc2af141374c930afdee17e8d434a0a744ce3e0873899452a3c44abc1c51abf7bb767617ee58bbe50562a2c0ff1fe952761af7648ff09586bdcef11d235ee0f73282466a779953a832843bdee4ea14a57c99282b74508a16e83e4caa14687ca85c20b149bfddee5639350c9679f2951f2e70574693b051fe11aa9152cf122c97b8106a91de6af70573b90645a55f282b757e04ab84dd5fbdcef0dd52a460f723106a524c126a172a24be153230919c47ba2676dd8f849b742a93a7bc8dde49ca0bdc8f9ee12a2bbdcf723116935fbe58a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Impossible (0x1800002200000000000000000000, 0x84230063328362284000000000000000000000) :=
  checkBlock 9 9 16 0x27a8d8bb1412ae145d8a6389905f72a359f0102958f3504cb749d9ab15f267880b1d27234959eac506ea858eaf062ceca19583d9a53e3142466a62b758e09180a34246029d0914eb75f2bf1ea17263a4d5e1ea956791913ef503852a7b27e567ab244aae57eed82bdc04291a52c7d8ef96e9c209ac057e2358e3bca95cb962e3747a9c2c902952a50bde0a11a95142ef07b709df0172844842a84a58ebe4e5203056eb1c4a8e113b017b84faa448c151d08e99552f96e811a5f9aa7c235baa906ec7e3af97aafd32038a75ee0f746aa5ba17c8c9c4dd08d3d8eea53bc17d4a42aa51227c40a3424e0ae13bc46aa52ac703dd8e4fc650a232c70eea96e838b1c9f3e51233c8aaa43dcf6e14ab244f83d6529f474e24c46e8bec739438a051a13e9d38419f4338a55921c4f5374449ba9f1c28d0f57ca5552bf0ee0ee47502a93854a0bf8f9de6320ae12a52ab97680954fc5e3eed38413f174ae3e0898eaa5ca779c2b923a3951a4c8c60e6e54b83499c5f08133845d325f39a352a1c2950f546b94ef41b3d6aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Impossible (0x200004001802202010000000000000000000, 0x10043128160084200000000000000000000) :=
  checkBlock 7 7 13 0x20aa10a9589424151683058aa66a22429552831ec386422960a4aa168b879f624295044b16424a962e5045c8506a97f97c0469ed42959a98aa707f9ec3887f9c4d342e626d4a9121fe7b085ad4e27092162cc5168f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Impossible (0x200004001802003010000000000000000000, 0x10043128160284200000000000000000000) :=
  checkBlock 8 8 15 0x3fd628304e995622352a7318a4d408334ad48d26bfcc94a88bca57e8b026a6d0a0d326b84714a9b417d8a15d060da9b026bfca2771fe36a7dee08d879170e585bfcbe835884dbfc11b292f9ccd34a811a4b369dc3849a10b869450614426a5f26a34ee675fc8c47d061072d7f80cb318e89a935fe72a0c1944199c8b268da777b824280cb49e774aa9447d061067705f4ea2d7e4a822c9696a772692b2f041c363a70819475419164f1de16bf7b845a54b104097d16bf058c757e10ab1858729940cb1d2680cb3520a953a837b99e1eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Impossible (0x200004001802002010000000000000000000, 0x10043128160285200000000000000000000) :=
  checkBlock 9 7 17 0x20a670835993e9d11f419660b333afc9f7b814b353693ab308f98c348d09580b96161bae5485fe8b0ee11f0b7282852b351ca325ba1dc4bcee4c66ab3202e552c2c1c4ba86b848d2162fcf6080a428f87c5d4ac50b32e820cbb0b5291a10f70a173120aa5629bb394583856672a0c599063fc20652dd2cd7e8b09f22ce21ed66538e1204711217f9c31f1cadd41ce53a4f18a3d818cba5f1fedd01c25742e1e7fa54be4fb248d0436165f98912c5458879fe832240bee545e466ea043750644a2c0c590a0ca72f8314a2a70c52fa0e469f0b1729021e44fbddc2b34e887accc523e0c6951bab134cc57f9dc45e1e072ac51a9545dfe08d4ac3dc20ff3bb948b6297c18aff2f8ff9189559a7d6a73116216a50319eca587b95064d84dbdc20d4206358a0ca18583c934a14dc3d6618a4d9164f16244a5414b3185b7470845c361669c7c1428d3162e0c590a0dca2246d3752aff3b88bb144d98ae534c69a54b353818a7b8683bc2d664f18a1623bc2ca159902670dd2cc9e434b333a2d7e1dc485427334c3249a0ba75254a7509b4828833fcc9458284ba6369a244192a13a73243057bacd3e85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Impossible (0x200008001802002010000000000000000000, 0x10047128160084200000000000000000000) :=
  checkBlock 8 9 14 0x9f089a2642c5064aa6421163db8433d131d04ab2553215a854bfc26d4a91c758b010913988b4498a3145fa2423ec53ba94315129f0c95f81ccee8b96a5642039cb692950e145a844e8e14a83dad458a549d9aa432504fa74b5a4c056642c09b9ea154aa10d2528a13c9169508309f9ea55c252c058f0504f9c64e16335468cf022cbb3132acd520a98799c9f33d6a116bf4dc9f43d8a1dc8b0ee44a7c2748b21566bf13596b3c2ce5a1932d2253e63858879c49118e4ab244588b5f94e4fa2418ce2254bf58838934ba1169564ace0b0d03fd0654c8e021fe70c4d0510b90c342d5364689f70c051209b908b558cb422dc3010246e13bc059ea94a8830953fe5e919ec7f88b4fa258ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block377 : Impossible (0x200000001802002010000000000000000000, 0x1004f128160084200000000000000000000) :=
  checkBlock 9 10 17 0xcf8680eec54a84a98a638693f2f43c2c61acf398a95d810a5d97a0b0d0679de1a3147f99eb529d2a731059f8950a19a84e9ec4da154f05425fec76ebec1132d97870cbca582869a2454a94b348c31489a6b8470845a55524db3e1e37408b47a55ba679125d0834f8b52a4c73b84fb4d1231d37230e16292a4e895448b56784ad05ba8101dcda4f097a2cee4dcb52a25e6722c956ea961626c1b5369508d5392a162674db74a90909ed2a425bac50d390896c852a11b290b182b4dba08f5da258b1301169d4498a5d2427902fb1c45aee162ed8a08b3a9dd5295a68dd3144e83bc8d8a79054916a52e82a59e3da127726d1a05f39916b531dba95a082451b430415ab4e0b017f870c342d64e29d1a4db74275024bdc22d5fe44dbac512a3fc2f9fe4fa54839189090182ad49d44829e4e62cbc12b096291aff6e9cc6e89f9390521ab14680ce8553bfd36c706297d1217c12a8962952ff418469c26d47aedf6e50954588b508852740ee47b14c25da2d1221ac56e815cbb508419dd2b90896a2c794ab149b34c9e9bae5528315bae518aa921286a0482a942054ea381dd5270c359e730c52f82fcc65e2259ebb7d8042d0e3e732ec0f2a562c84bf82a5469852b4c9b4a81628d33d0dba0894a8a72edf689c858ae52a5fee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block378 : Impossible (0x200000001814002010000000000000000000, 0x10043128162084200000000000000000000) :=
  checkBlock 8 8 16 0x1ccbeb521423a83759ea0a73d9baf7384338e6b58690a27420323374d6859cc8ea3cd306b3747b4ea9dde81037602674283bcbe5d1372d0677bc356a950634281ed026b4e8448f6ef6984e84053aef3d5021ee5342c8c3dd3a429ece69f1ea0e239bdc39bd5121df013d442afdd63842162ef50839c8e7051ea1c305448f552cf47782fdc2f711740bd4854483be428352880994f510947bbcbf75c74ba20c9c8e6ef4049884fa0dde7a81de6132a0444dde475ea719c8ef39a247b86805d32bbcbe1de7375a0c3d8e67d841bde0a3ec9f70a253a22e5f04193e0aeb2fc19cbf86bdc8b90b84bbdba8b0227312fa2dde07385cc5ee47414a8b2fbbc7bb742764a26c484cabf3be3aeb808215a64d0e20eb26cc4a58ea1af704197e6275afdeaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block379 : Impossible (0x200000011804002010000000000000000000, 0x10043128172084200000000000000000000) :=
  checkBlock 9 9 16 0x86c3c3d535a1bbce70ef7a98eff0e51dcef3c831b94254f2ef5a89d1fe77a0d8e031e5aff2fcca7aa0d77232267d8654293a27ce64d9133be7608b7da0b0d4b441889a2cf71cce29d1c89d13af72fcbb04050abf7b81ddef0124b0b77b1e461ea91863c8e02898f707bc058f2339c185165dc149b1d17e2fd7633880aec853ca0b0d0673584199cc70c791a2618e5f4193c4f9ce0a1cd6a9d4087283cb1ce55d96b2d0734a880cb4bb72a340ca836387720d0a27ce69d7f9ec13e5fc75ee1de7720d131fe1c4ee409cd3a04f418eeef3dc226f78ea1a8563840d0c779ef13047c4dee4b61a82844d1e5fc14ba612267b8204bf213bd3a869cc2fcca17f1d50a151621a8107f93dca409cc04b8690265278fb3bcba8b08177842626ef45a3c13d0645b1c3ee1a20d8ebf5da242e9210ee610ca20a41ce4ee3c9751607a975063d5de8b0f6c7205760448ef0590a2c82b1d3aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block380 : Impossible (0x200000081804002010000000000000000000, 0x10043138172084200000000000000000000) :=
  checkBlock 7 7 13 0x13aeb2ec5df721077cf68289834e7f1d1a639a740e69da6a2642ff25e1cc5da2489b743762681779d70d0832e8899ec2a8155d73986817d0689909740fb5dc84dd41a95160d390a7423e8345a253e1c490bfc9b2842fd1617690985fe893ac20d160f6d35da94dd4a8551161a72b2196a4dc74107172d51221e8b75c3427da6529d634c20d16890898ba949e39a742171745b750305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block381 : Impossible (0x200000001804002010000000000000000000, 0x100431b8172084200000000000000000000) :=
  checkBlock 9 10 17 0x399dc29e4f8ba2c95020e4e5f4eb1c02049efb4ea7d0f39886a3427ce65dc8cf609f7da74bb02a93cbb45a851220209d8b93cfb9090f5da2d4af5029ce6813d9ba083269ed3e0ce4f9ed6a0f51ce6a255122428f529ba630ba23d4a275ba834584fa0c27d3b232fc0d2bf45b7431a958ef70714064e0c2b527407b9f97d3b0d408938c221e479c48186a02b54a811d436a68f319072145c8ba43350838bb7411a6ea0e2e1432d0ab0d23441b76726110f3b8be1f65f4e90f869cd16eb20a212854a98e54816a9f31d071f16a184f61238eaa54a10b1d06342831c8cee41b747b07754c858f017b82d51a89243290be31c8512ab54687d9cd3b3527f1d02d52a73a0a3a63b741e4a99181dd3a730f2bb2a69a0793db1d4a10a7303ba1453b1e461767b69c863b017782244ea9e464856a07b4e96a1e50a776983ca9d76ef09197d3a0a19085ac85ef233ecd342a7c2750613c7784d409062ecbf1d1023dd069d91810b4ecc4a280a0c8152aa5ea404398469ccd60f7299ccc741a7c285de31cb5808f5142ef4050a549dc404f54e901548836389ebecf55d97c2ee42176ef091cf5de95a272105dc8cd344c9e7b9233ca863a1017b8f24a8c3410f742a851a24641b1c35b4c227212430120a14734e9ec10af750896a1e91c745d0b53b98e2f81ec9e5f39a764289050bde82042cf65e10a614ad06122a48486928b094a8b52a5ef4180b75caff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block382 : Impossible (0x200000401810002090000000000000000000, 0x10043128166084200000000000000000000) :=
  checkBlock 7 7 12 0x41441a249aa160e6ef2e84dbac419ce0a20deea111786a4242a74414e610d829c42a4d6810b3828ff77952e17aad41de9b29e4e242eb39889246699e4836387a8e1699ef2706d709021c2ff42c15c830998a1a3ac1b67a9397dea735a84d10b92b8434ceb25a850a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block383 : Impossible (0x200000401810002010002000000000000000, 0x10043128166084280000000000000000000) :=
  checkBlock 8 9 14 0x35ad493c25213843761a2745a9c41f7219a88570c4cdd449428b08f24286936af3a90a0ca7ab743d55ea129cda1129d214af4081866a428855091f1345bbc1b50d3a9ea204309b4339d5161127309a1cd426e99d0a0ce33085339ad6ab301e646652ce1a27a851d41953a42bdd124340b386904ca8290af76eb1c06533b856a1f7213bc194ae44acd1626c0de5517d6631a2c671b49e10b3cb1c86ad64e3bc384ce85882cacfb7f90b7787fb84ef4359e8b044a04e18787dc845f7f99eb539818dea329127326c3fdf601f99caa6509a9b928ef7ab850a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block384 : Impossible (0x200000401810002010000000000000000000, 0x10043128166084280002000000000000000) :=
  checkBlock 9 8 16 0x166e10e14596709105435baf718e86bec2456690bac2ccc782a1a7b8c7089389429587890c34f777c8c2ccd62a4b38990d7b889bec54c352a21a952ccef91b3c4490a0f73aa44856e839a84709313861a891ba1ea630893ac4d5e69a3cda0e144943133751614e8920add6381df0d44ad43bcca26cea9122d661bb0d10a435eef55488b2d4398734d90a54c843c8675a8e63d55271039bbd0aa107ba2d66879de4791243c42a26fb1530d67b852b531521ff130ef89a1af73288b1de1c2ef86a25254e8e1262dd01cddef7909c289098bbdee26c7bbbe423bcbaa142877bdc215ef311de2a6430d03bdfe6d98bd56b1d1ea31d360b330d2c31c9a20e1a309de891de26d0aa1908dd09abd5d66ec5c0a13d64aeb8ba1a435ba8b31c42892c85098f87a9232587ace0a02a73544c75de15e6f63967311391533191e579173177966f5022d6a5144845a0dba59c35ee07ac3d66670e64582a9cd0221542549bc54a3c2d4de4c51231d36350a986854a3e2e63c9d2b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block385 : Impossible (0x200004005810002010000000000000000000, 0x10043528166084200000000000000000000) :=
  checkBlock 7 8 13 0xff0959389aa2c953882550a4797e81106478245064f5f92a8b85c5c0e7054d82f8f70eb275f8f70ca3aafe6284a4425e4a9be921252692b495fa1616b3095399ee25e733dd221fe85a551657bbc97877cbdfe5f9ee47492a4495050e6abf328399b5025292b290ef2cdee0e3274a88b9946d2157f318590b23a2fdff173de02a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block386 : Impossible (0x200004001810002010000000000000000000, 0x1004352c166084200000000000000000000) :=
  checkBlock 9 9 18 0x8107ba7dc220305508d65f9b4408891de9b8086727c02a693234d99e1eb3488891224153eb32e877912b31ac80a84bf36cf42a5064d8a95f91209f85c5c9b1521b51259936ef80880a0a5fa7ca97086d404ef08094cda5d202bf50c742b8892cdc2166a1204e142825b4c732a46981ad0a6992dde54c047782b8f7353bd1669a844acb38282470f2b9fe4f92d27256fb98b84da24e7907fbbd1780a142cdc24484facd0a5d035bbcb342873548194c68550817ce68b2a5c26d9e859bbd0b042cbea11c4e66d0daa91e65a42c42d0639aa47911e0db31548f2710419166554b848186a5408585c5d1610b45a0cd30f32710b318da69a15de2543bc77c76161de8593dc28b0ea0e197d24ba194a736a442029b269060db010baa137a156602ce0285244ce4795e4d11e216ef41bdc3a8da9554a9404fd0d2aff98836aa454a6c3682a486ff98a55c223b0b04d859ee7b06d82844cb616101429341ec9a95202226168e9be1ed321f2b5981966280c9c478714052a8eaa50b8b87fcc50910142841a465f2948f202b32e81946b28cc43dcde42c04db3d0f7918ff12b0b98854bfe022bc8b70cb41cc853c8852a4af35844a14a97bc75de0e654c8c12b0b3bce62cd528107910b3cbbce642cf793841bdc7322c2ba169554cc61ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block387 : Impossible (0x200000005810002010000000000000000000, 0x10047528166084200000000000000000000) :=
  checkBlock 8 8 14 0x8595a549e8956393611f2f0838b87320d2a428831fe8b2bcc752cf5530104ac8e4e255530d122458ff6389518f0918e91388951fec72bd37050ce0bf63a44e2256b393a1612a2558e52aa60223a710af2460b272a493952122834cc7398c2e1af702064b0b49e0a45c17f1d42c04f70e60dea14050a4bc4bcca5f26c1b4e24dafd23055985fc2c4d8855fc7552eb007397cb4eb49489354942ea544a822c8295548a2650a94aa6e6204090b3d399ac0a18b95d167598e9544e12ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block388 : Impossible (0x200000001810002010000000000000000000, 0x1004752c166084200000000000000000000) :=
  checkBlock 9 9 15 0x42cbb450855f93622e5aeb13e10abf7b87304492cda857da4a8082ccda8b08b9c8791b5eec79eb841cd5249c33d160cf9ca2c2cccf3297ea998c2dee16717384226167099e730f60a73dc8d0b3c916c71161166590885a2c7331c9b98867a2c7370aa5df0d1ee75880bdc0af7d9353ee144854a0c8288b4ce1633d52f708fa165f1ec2458e39a9cca1317ba0c7344c31d2d89b8512ef86a7411e655484dacc4daa5d60da3cc9c136c73dc9a0a79be6f2144a144d87b9950647916a977837b1c8b24263a027b12afb063a84959a8c718e957084ab8602f704749d92c2d1610a8b26c4750a699bd66eb82a944b52a0a57f8479963aa9808832cc89c9c22d66474b367aa61a4742942a54b179e8399a7230cf399a6ff116a59689b14a1a66f4790a2a5366509b578e6898ec04476ae12a5f42ccf328950f24a912679cc2b8eaa94587ba3d1348c9b57c35de22e59c1426e0a952244d8951131d5993a3dc1bc85449371d2552577c05d623aef08ecfd522a438cb4f72741065f33ccb1d77c042ce0a247010b32ec167a36a55c2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block389 : Impossible (0x200000001800802010000000000000000000, 0x10043128176084200000000000000000000) :=
  checkBlock 9 8 18 0x24721235c2fb3dce721626e96cd5ee20dce70ac475822cca852a49383bc4d5226eb385bdd9e3edce9d0e79f9d622e5344d420f7233ac1ed164282aa15d6b3059bddc20dae11550a1d71357976b14a8639c44050d41a241c64e24f2585a02b3106e72020b332c2d01868894050aeb4ec14142858b8384ef0d27d0620c21506952a49f22e153179990b2a4bb1ed06ff08d2985497d06e19880dea999c34428a90de8541a7c27c4353e45a75070575885857906b13bc347090b3856204699d627b5d95e95085038a74db053fe6a12a41a141628326d0a48c15d69f10a05f41c953a468850be754c61a0a28508799c9f9aa2e23576837f823a851dc9a651068d70aa64621a65032cd421a5f32aa49141a741dcba11d27a0dd60ee9d1065d01bc9e466f33a141069120416240c2d0611785a0d23274e850bdc02a9bc6b1dc9b4958a0250c2c9b42c1443552e159bd424ef73ae0a7f9ce3d4759cf0d086bacf71028582acc82b1e161ee1ef059a9fe42a2c20e0ac74682bd1af7226950e220c1d6160da7582a6d22b358813a839292a23a850d223480a163b0d679fef702764b352787bcd5d60653b90637cd4ce07145cd41228b2c5179aa0dfef539d52dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block390 : Impossible (0x200000401808002010000000000000000000, 0x10043128176884200000000000000000000) :=
  checkBlock 8 9 19 0x3dc20a7724e55244f63dc919a7055395242d0559a743d88e91a5f1c27b41870c14f75988503bca3239b817c9e8d246ef4ea0c858395069d063418de85779c2b358841a3493858c9c1279193c9f208ca3b9227b4188bac4339dd6654a74e30d01a6af8590aa598a1a25a14eff98a950d7ba2443d059084d9e4414db3949cbb3d92d043cc2b3458f61e5363bc96160e32d234e1548771528311a07125b4cee6d0835d90a699ec10b3bcca853d8a941acd62950245068d42d3a13534d23398b87fa0aa54a87f891469df3542c255de4da9426c42e4a914292a0ef0b52aa5eedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block391 : Impossible (0x200000001808002010000000000000000000, 0x10043528176884200000000000000000000) :=
  checkBlock 9 8 15 0xef59bdc2ce1a28421a7b32acddee50850a791bbc11354d047b4a8a97ba3add8090925b21216779a620e12950ce2261236842e4669bbd130d389cf63aa114104f89a863add0d3369ba8482ec2cd34e8485134d25491bbc254da6ea6d4b0172bfc27e6314e50a3453a6cce80829dfe9b42841cfc9fc5caf939013744e92a26a4d99dba830a14f836a74a592826d0b2f6e92180c8c8790f8587b4d880a744366a4d92b0f9c82561f0b019c9aa13754a9b42acdee2c50b1a7012160ee6d4d9a622f2734d62951a60fba0c5d0205f53c5d2205398e4ea514ed326e02dd11348c15e6a4da16a5424b3404da22f1d08d7fa2c0df1793a16856ea85cb05089c9c44a1420d232cd52958689194aa11061ed3a177232754b011012550613b019184f542635282949f1f4e566f782859ac43dc041fe849950d4e8246699ea7602890774587bc144f4ef013691a86a542ee12166677b9fe44e0a09f9c83ba54ae428529bd763dd126d80a85cae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block392 : Impossible (0x200000041800202010000000000000000000, 0x1004312817e884200000000000000000000) :=
  checkBlock 8 8 17 0x77c34385f60ff70ad6032324610b52bbdc2070a2d4a58975fef503bcdb0d2a47783fe26e180b3cf532a3ca701948d39b3e0249c22c8f909b469869bfe021da65409ec2430d778ef7f88d80b3d6a020dde69cb5fe7d869cf60a0ba3ccb6020d33cc85da41085cb602f55281fea99f97c34dfe7a9de7b23c77b3d629506f3081bcc32d41437b842166f3090b012e8829b407367bbe1a11e6b254db2108f1bca582c056a891f633c9199e950ce3ca95fe34c3bcf6a53860219f25039bbd1327bfd053d4102399ecf2829628511334c89a0dfea58e844c2c6986994d4a859620d39ec84539e4699deb18ebfc224a57d852bee4e858478a62c4befb70c14528329124793c479e5c30108f85877c74919a6790473da55fef5368919b4329ec1b51e8933d1a2172529423b35319a685c8433e2677c25daa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block393 : Impossible (0x200000401800202010000000000000000000, 0x1004316817e884200000000000000000000) :=
  checkBlock 9 8 17 0x3d8339ed024595211395ad4b103d99e810f28b2c56a654794f0d058cc4a5418d31a6a7368ff0ff77a943bc20dde70c86628f4580ea5f3588558842c854a8354bd4528859bcaf29cc6389a62630b12520e427aa94e1235164843fcf63699e3fd4b2b0e610b3133ca514ad39083d98d6207b9abfc9a88d1e4b17f9b4384f6818999434e4221562f577a8467842e6269c5c53bbd0d3d81feb5779525f10250b3c295de548ef106a5152cf7388358844cced307952bbcf6419e87fb9c5882c626ff98a0a6d0b10ff778e3132083bd424112d7fa1331399ec11eff89b3c116fb2b9fe73a965610b3fe432d077bfd6222dceb5031ac5072310d1567e22c2ba3c0e28f10ae77d91a1165f1ce16a115eb1989b419e1a98847b4c47c9cef5091a05546bfd0f3bc8f589ec3bdf67f81df1347bed42cf03db4caf829fe0a73dbfdde1de57c952185a94ca153230ef41ac50b023df6b53892102bcaf177d8af11aef85cc5426d08f38869bfd273bc8d5088f0aa42cce651c485589ec42cf27781e5a67b2a64242c33a0c3be4e7b50a95ea95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block394 : Impossible (0x200000001800202010000000000000000000, 0x1004356817e884200000000000000000000) :=
  checkBlock 8 8 14 0x2d42a56a86bec019e652e9cd630d4a94a08350a9486870a95428b1161fea1204d33d91208135b4d4a9582b9c678e733d6233d4a3fc428f2a510d7384689a95e1a7367a541ae3a435ce0d6cf37a24405c2202e136912425014359e8f5abbc21f23548f611e919ed2a0fb90a94404a18bc2c8d06d69885c5e022941ecc6859b43da354207346a467b58a560a0fb52c8414e6d46839a35625286369a169511a0be9512a988792168b52cb50616a8f295a6ef010b3d8e9ad4a5a8b1468b547842cb198a0c19506a52166d2352aa97f8ff03da265aa50a136906234f64488b2423ca0c6d2854aef4344854a5886d47aa5c2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block395 : Impossible (0x200000001880002010000000000000000000, 0x1004312817ea84200000000000000000000) :=
  checkBlock 9 8 16 0xce8f548e11eeaf3bc48d1304f469233851339cee737d9dea94a93b0d0ef4295211aa9244ef6e886bdcef1eea94a84f9c31d3bc8d50b9422ce212b3edef0d07bc34cadd548b10f30110b33916dd29901102908e21013b994dd162715499e26101435def706b49e1aaf0475caef7f817ce28111376b9444cee32bbcd67322d1211e3ed16758e14287dc34ed548548a98b9be46431de0c2fb339ee1da7757c4c0ef0b7788d0dd9a9cea9039208813b91232bbe1a4c4708328f71798953213744c652ff11a1dd520cb1777c35da2341bb0ba2b941132ecf5cae1809cd2ab515216a7370887a842d4e7230ee112b545a96160879ee6b1326dda394ed21495085123329e51386819653096e9129d10a21a80a052a47476c2626194953cad40a550913217282253a6e93e120ed90a74950b54a8caa91c32d3761a0dee50854486d72a942567a44ad6028b7783be7a929232952a0ef9ea24a0962dd8eb942163a254891131d3984c5ba9d2d4f60a18ec94a98793eed0b5879ba13a9f1530f116dd2e822d3a3c9748109b9ab76160dd77a743763aa976c3426d4a548728e554d05ba5a877a94b58e8ef089529425ab951d70c05eeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block396 : Impossible (0x200000001800002010000000000000000000, 0x100431281fea84200000000000000000000) :=
  checkBlock 8 9 14 0x6b39c809bae506f2a8134db277aa029f2027a94a6eaa47a81e4daf5769627381e4cb01375ca09af5072985ff01075c94e23adeb052c53e123295eb0f2c5529b08ea06022042149a90c05ea728394f6f57088509f40bbc89b75dab31fe425da808908262e78b9cc8584a2685bb4d64041d66f23e02e53d4768319cc85878f508520c04deb382a2477875912e709ebbdbaff849c20f6e5059cf5cae18082a6432903ba2662ef26290a0285835b94f613ee559b85ea40421f3d23602e50ee35870934f63fd12e7010a4d80c3d6690bd41864a7a896b960258bae0a11270953210aa1671370c144851213e73599630927239844c848ba4273215fe10a1dd12410d6710d611a3b924e61173b9250ab184cc442e12dd043ce67b90844a35de85bd5da95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block397 : Impossible (0x4000008001802002010000000000000000000, 0x210043128160084200000000000000000000) :=
  checkBlock 9 8 16 0x319b66a9f0e136aa40caa9918a911d5886d50cd616b31164285f954ba31c709dc3850abf368855882142fd166d9aa842ce16a97a885a141ddf22167797aa61a9514e21ab33e497202cf02474142c3e3a33c87c752986ac4ca4b410d589c27767aa52ae51a618ed308b08358922b30b122ccebf8588588358acc338cf45afd530d328cf166968b33a94c369524589a91d2eccc3dac5666507b638834f91613f0b59c142cd0645afce212e9f0214a258b95063943948332ac44ba05670b1235f86516240c2d0159aa4d37aa741dc9e0714fa741550249dca672161c28533a2d9e1ec3db94384daa90da9f4d854c2d054840dae191c050d08519e81868cf7099412c84a1acf3288b0752593cee4f92e4d9c5661c27b05893c96204f61eb0b4359e7707086b3693cf242a7d2ab507908599d6642d1608599d368522d8ea12460a2667dcd4f900819ac8c9e6d63a6c10640cd63aa98081b4cea14049d04ecc6164ce02a91f7217aa94869f69187dc9e0a12ee113af989829d2e5298c528e610b0d3952e77082bed233d94e0ef055285aa048b1caa7081869213950d80881389dd2e4f97838a5c246f927a0442a54a922c1a63f9988ebe646778f882a947295245a5e1e3941c5522850a4593d10a9d9188eaa49d40be40e6813ba5d3e21a1c313459ec143132784094541548f222c91867408f2834ebe57ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block398 : Impossible (0x4000020001802002010000000000000000000, 0x21004b128160084200000000000000000000) :=
  checkBlock 7 7 14 0x539ec1de1a29dcadd0817c85398c6b6ea7c29c48506a97aa1a0ca7b7284ea9c12d36a55eb311eacf39c3c162dd5a90b162e1729f25281ba9d86a04a927c4350b1ce5e2f9054f9dd0f628c5062b74713867ef901e4c665588796291ee553a5c216955884253f056eb1c93886a0486be58a678435f2c57081b5c28f29c859f254a541e52e7cb15ca11ef90836794e071509b51e952a5eabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block399 : Impossible (0x4000000001802002010000000000000000000, 0x21006b128160084200000000000000000000) :=
  checkBlock 9 9 17 0x255526293723063a6e464b99ee109d3c84585a974811e4ee4ea5c9b6283856acf1b4b34ac2c8684ec352e22dba25c1cc972449e5fc9c23e715ab856602ea3c7762a2c5d890a2d8a4da84915280eec5a685d916a582c8449cc55dc5d0f045cee6d2eb4e02e710d4589e97e40a2c9762870b15ca52872cfc3958f271022758e14335459c438850cf5165fb1414b3948e7ed36e8dd29ee52fc6284598edd394c589a424a97e8111e2860a35a96160dd38a744e827aee2e8697e23c1d51e972fe26c5044e664f2269749c2063abb629362428f69a95cef91ca38450a95664bc8f394f217c72a3c388529754270b3cc94a8dd07797a5a6eacd7e394b1054cb4ee0bb2f72813e5e3c9de66b34b89f0774fa544acf92792e72a3da6142f923ccf2a4e505f4191eb111e26a1b54a8b1cc3952d2ea3d9e955d82cd93170b391902e505899d52698b1162a9206467082a577234a869a2c8125410a673592aa95290b14b21242b305f3c90a9505899e2e649c2a95a9342d59e08350b3c9704191f0b484c669a951616a42d165297c08b97c5e1670b3d2a0b547a5c9510b4ab3dca0e64ba140ca5099d0a14a5f09a5099d163952f0b599741c26533826cceb322d420a76985f23d160e33542cd35da852a7281ad529b2041370526acc48dc222cbe47a556a0f645c0481102809526503d9ad7695047a2e6a255a64da854a6d0bf45819e8b3962e8301628333a14731cace1642c17d6323242a5032a0c8b26acc858b345afd5269a761ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block400 : Impossible (0x4000000001814002010000000000000000000, 0x210043128162084200000000000000000000) :=
  checkBlock 7 9 15 0xdd121529056ea2d0f22610128c8e1e6e842e02a51ecdd458989c244e1e10f869027980c8d09054984a62a50f3591e0849e543979cd2309d90c3cee95c2d2e09591a3b0169bbc4e853d1613b211e4ef0b7792a17e9d09f9171d085174ee9d5f92a90aa425d4a2561e0f69d85a3aef809ba12f09d2bc3d0b2ea2c2d49da7885974295ba614586ea2c8ead49d3bc5e0aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block401 : Impossible (0x4000000011804002010000000000000000000, 0x210043128172084200000000000000000000) :=
  checkBlock 8 8 16 0x425de14a7963806352a2c9a63c164272cb431ce591808187bbc25e7729e1ee53cc0439e43051ce1f72f84a0b3d4b803ba4dcf213dd1663c154a5d3e45f880a12ef41472842afe46f73d891b94c710f3de4689bbd2e08580bdc77aec4e67a7b8795fc4df31d07b4587b0ef3d985764b81752e3dc2c49b9c22cf61c42670b429dd2efb048e9e533d83b9042167723e024994e5d4bbbc215f698a2639c5fbec89a17319385fbee12f93c8fb053a047773a5d2322609340955764bbe60b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block402 : Impossible (0x4000000081804002010000000000000000000, 0x210043138172084200000000000000000000) :=
  checkBlock 9 8 18 0x90824e428ea5cdd72c2c1270b4b91375896a5cbf484dd040a5dde5fa4d1386bec14a792e875a4e1a2941ac8f3c88f5292a3dc2c23d16728934352aeb02eb96421caeb4aa3ad31de869ca3ae5e05d7294b4d9094e9e09545a947b11e728267471c94a49d36429714a4bbec1425d275164761a24c24e1e4785d9092b0b435caeb0909ca792e9260baeb4ab4cee34c4351d3cbaca54d90d4cc935fc044e8909d70d275161541ee1aeb4a890a2c10f3990443458953b97eeb27c45b74ba2741c4772f97e8b136954984e839a264186a42970869cd3add14f1de2e1ba4d98c23c82934751386bad021d69d113408d3079508ee5d0ee9d90a2c20cba3b83db4c835d8f29552c148ba1a3749d0a74b9172b2fe262fc29e030d0733ba75d602fe724d50c743cc35760d32198c2ed2b3c88f75c3472b742f8ee5fa75260814b905458f31d1134bb743c835cac7740a754af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block403 : Impossible (0x4000010001804002010000000000000000000, 0x2100431b8172084200000000000000000000) :=
  checkBlock 9 8 14 0xa922c3cbde260c7919e50520a3c854c8d7eeb3be022ec408f70debf45954203377ba148483cb96267589ba1484a03230eea57b8bb5f8f41e43cafc8b75891cac102854dc05057b935431d05da55053dc7a1ee7940884c8c75afc3ddd61ef135f826dd7374987797eeb919e6620bf7da4626c75afd23989e44746975c16030d0f709e855390631cf220d7e09f7b9ec14aa7639e485048def053483ac97311a4246eba79237ba94f27708375afe021a6f74843dca2424f207b4f916f78294c27ef724c349360a06a9325c5f3c9dc246837bafce21ac38a02f70e255033955063586775afd1d07b8d54a790759354a8ec15029d07da4d2e45d0b09fbee0a48dee5fc2424c7a694e8f722e85a744144ac779986723d52f785a2ea540809d39a05ef0b1031311310569a266f9384ec2d137b9a41ec7708f89bdd2e45844cf7938d69d18502a5a08938a9699370b24613e9b29e3b9366f1162467726cc2a585a1af744ca58459c53abf9884094c9b044cdef711334deea530a2c4261614991c2426e470b7ba1542dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block404 : Impossible (0x4000000001804002010000000000000000000, 0x2100531b8172084200000000000000000000) :=
  checkBlock 8 9 14 0x84a7d2f2707344e4ec70734e89f4b86393e736e94a07b4fa0df604053a4f1ccf6135209ed014ba7c134824d89552901254e66e8a514b011c53ac79180ef0b4b97405d30a2d4a951210e29d3d9ba9f030a9471458299c44e9dc48cf24fa6cf6c769bdc7b855294ba5f8811c41c61252a5cbf4e80732ec3d0ba797e8b2ed2a274184ba8b1a64e9530d36e985174f096a551d5a93a10b878ded324d16778b85502a9867e8b08f20813cce4b9c48f458919266f23d2b4f0f224d1e9183dc047134a3a7701e4de7780a6c23c34a0cc2898814e83d906670c2815dafe1aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block405 : Impossible (0x4000000201810002010000000000000000000, 0x210043128166084200000000000000000000) :=
  checkBlock 8 8 14 0x4b51d0075a5c4e168177b749d1522172d4756b0106150869a2c854a93a061509bb0b34c474e26ea0469869a16412865a958b82565ab52151d2744eb753e10aa103aa04e2b503ca6e5a9504249ea1429161d44da0522dd59c141030f90a2e4f8152bf59a2e7112139a149d16610ab313aa95fa2edd2422425fce5162850a54a561609538c5c4ac84116714a9540b33293add9aa460aed04abb50a10b4abb4dd5492f0b53c9ba10a48b757f0b414951ba1baa909a852457e4acd56609509124cf2b387c9d0506eace5e2160a11eed2d52b0b2a62e11e59c2c47c242d61640a3a7924e1099791e8b13e852ea55def5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block406 : Impossible (0x4000000801810002010000000000000000000, 0x210043328166084200000000000000000000) :=
  checkBlock 8 6 16 0x1cc2cd2f0b0c785c252734c0b385cbc59c250f2752e16a9b57810b237ac3d09699ac42d3a5a84e84ea94cf8596669ad60207b579d5432110b4189d3d966063a0e1a9d085a9523329a659ad60216691c34e2039abe172d02948a408f7234767a76a170f425ea7915e24e834e845cbd0b5a83da2cd3093cbe1a8ead4e221e2630b579a6ed508fb018f0b3acc65b0d050b1e17096ec4c0b589cc4be3d99e3d43b616b348c7b87843612e10679edf6ed07a95cbe528f70f4590b0733c9ec5482ba6e4685acc1ee1a04d9ee627324c1cd36b385bb4a56389f07b87bd4a53b5a695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block407 : Impossible (0x4000000001810002010000000000000000000, 0x210043b28166084200000000000000000000) :=
  checkBlock 9 8 15 0x8b0e667ad52a5497442c42d16cf54c3426d5e1529d15e8f18e4595e778984598e818485789f868c740a44a50854fc260add08b8b82ea541012699d36b338470aa6461e43854aa910126901828a18eacda60f25d22e54ad41665d5a8a533cb3459529506f25d663860a50819e67599530f5f90552887c5cb32a56b1d09145820a813aacd2edd8585aabc21ecf4595e42c25663278b97422d3e54b75f6f512a12a7b938458970852aace262cda6032a14794ab86467b0f6142b32a50a03db84a142c8cd34abd61e2bc6e9c28b043dc28567a54919bac7089a55c231c39c35139381ad0b350e1898e6cf879ec3d9ba4cd1604d954e642a54dd6395e9f7d84eabc4ab1c24f0d3a90a22c2fcf2c72152a7b0850bea98793e868549d55e17e710793d87770a558f2321a970917a89123f13152bf38a425090f06998ce6a142833a145fa1e8b11642b4c388732a5c2c74aacc5488f262bf1165490ac71cc9799863c1427666bf93b7616ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block408 : Impossible (0x4000000001800802050000000000000000000, 0x210043128176084200000000000000000000) :=
  checkBlock 9 8 16 0x31cb31f213e41c15d6f5075849a44b17b8f710645ce42627741c9c67841b3d16639668533a5f0d3283bbdc41bac57c5c579d6f910a20c5d48833bdd6240a023e467a2c8508b49a4419deeb132acdea042902772461a670204ee6786820d224097d66eb1dac7086a15da116409dc93089a04ee4599dee0939d522408eef906598bb58e476ec2c106917c87c87985b1dda0557ba0c8291744df605f76acccf3e6168b0b305559a04ce2055e1db0b07732be58e3d9c83eddac72bc3e6263e5f68b1f60dd4f89159c8dee09f91bd59e041a130591bdd137c8829ba5304f9f2f731e468313e7ca2ddb350ca6e83759e9f1daf90cf45acdee1dd8e1177a90f769f28b31e8633c1de46f9076ccd163b5eeb30eec733c2c9e0933b84f2bd02f92169f0106f9415ba677b819cca3e5230575acc89893769f6c7939c45983dd07231eeb37a9ba7d84288b3288108185a2d66f767813e262abdc434ca38bac42ca20d2dd3886ebdcde8b0f56ea1a80a05f22041dc2a99c7a2170f3dd06145167110b459ea2a30b3e50258b75daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block409 : Impossible (0x4000000001800802010000000000000000000, 0x210043128176084240000000000000000000) :=
  checkBlock 9 10 17 0x11d0297357bc7616b32ec2ee6a408cf11717102b32ea42204daa11c2a910b0b33e4aa81166216f945cb4e203d984c618536f90da1c41ed238b98df2bb5081ed8e2cc54966f72edeab10226f711e428b0613da7e1609ac2cf6f7090c3cce33ca2c2d057bacd36a142bb48083bca5ee0f72099422dd7017c810a673b87c99e6545bedc2176e71c2f903699616195f2f7588378af409d655102e107ba2d66759742ed160775793c9304b4595e61216122cc3babd27116c7215c26d07b9ec1d5f2af2ec9a3dc3babc2cc937bb1cbb36ac60a10196be42cd5219c3e5532d5d9ee48d5eb11d622c45b3e2e0a185a0a855997448df224c1f65742c9eaf214116cf1ee2e11e45955f2bb509b5ea1f32703d9b60a7c87b87aec850f9309ea12713045c4c8f98bed0f21ef55d9c41d66108f3a8793daee5a0861ef13328ce7b428379840fb90cc5163daecbe1b4f90da0da8f939766357c2c0f73d90d0a57b842ccaa0e191a261f7232a9ec3dacdee24c599ec2ccaa85638f91b55e22619d06f91b4850f51f3132a8ce0852a84198ccf27859ed76b103e6423e562f596aa5da950835993e06d91c141ed664fc2d360630ee6d89be55e09a99d0618c77478da20423a85994cf1310a40acd9ef71ea06b85904f542bb49388114b919030b0e206730cc4690ae30c8cb1418209851640819d8e8323c8b48c4dee122c70811de26f736be552dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block410 : Impossible (0x4000000401808002010000000000000000000, 0x210043128176884200000000000000000000) :=
  checkBlock 8 8 14 0x246ef42c7c8f621f234e891a154e42cef09177a7447e161cb2377a1566b126c107212465a0f6f743c1de7b41becd342c85962058aa5265521e4b298b11a64b2449732882a1ef742ceeb34e9c426df614b230245529f1edf70d4744c4ca0914294aa94dc2deedd0aa7087d9ec851dc3885983db8646f787849bbce186819e62772cc4ace634d0a3bd767b859941a667246195a6599ecaa03da153933c8c498308ee6791bdc0cf0f919670b70c15620709edef0f2460f770c8c3ddc2d33d9f7050de1f630995160da933b9362041dcdb392a4bb338b334cbb3dc2d4a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block411 : Impossible (0x4000000001808002010000000000000000000, 0x210043528176884200000000000000000000) :=
  checkBlock 9 8 17 0x1952af71de21b230657bacd2a03ba4e3a6d50b9420e4e0714ec253e5790f106fb0599ed4a0da9502a9ec82849229d38c8c48d3e3392618c7b10214280cbc7b91acc933ed4a9b030a554a09f39a85ba06152a544bcaf5289f6ea8646136950dd39c241ec52a6c9e294ef0f59c2c253093686ea9c7b1dd3a18442cc29552b4def0507b91a16019d629326d0191867699b40da7350ace0a2142cc9a7b1164090aa134c0f26724e460f32342d66061458f26769a554a123428851b52aef1661138582c4cf232cdef1d04ac8e1e26e167bc04daa172b841dc24602d391a163dc42dee588f2828b33b9c4858fb44d23779961a296f709eb85ef050e14590a42c0cf3d1de46f736814b80cd4ef919a6f78ea854a34c2271d42cd31e93616713428af0e189a163b9367923a1dd26b122685bdcdaa17291f0818fa7413b1f4194a48acc34e660e537a1616498429067a22c19e16851d439616579de4f34ceea11221a6852445094f175289ec4c0daa197c2c9b34e13050244c6a58289ec7caf0a19dbbe2612323247090a177c4da61dea50e64fa842a54a102851d43bd16a5509dc428a940833a154a081399263bcbc7b7783da053e9b85bddbaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block412 : Impossible (0x4000000001800202014000000000000000000, 0x21004312817e884200000000000000000000) :=
  checkBlock 9 10 15 0x40442e0284b94f91d6106ef6789348df30d014f27758671eda7177c8711e419cf69894aa185bb43e452b4c779a6b573836c041062ef9425ca1de28626a5052a9e2e89bec154f634d4b0576cf4578142938bcb5f21620c2d3528f70539415f278ba1af97387399ee5778216a1398a167d6421a8f38869c3e0a968f2550216751e4832d9087940842cea611b542a576cac21f2b2f95e52890a94f969a16024d1e57c5e172d7592d085bbceb67c056a0da75b9c80b3c08f49c5e5af972842c7b75cd47d9de1f691cc475c05f2a939c19efb3e5ce10531425deb18686723c0f639c8662f90185a7317cc4d0f05f2bc8fac9170be579b48598c2d052264b5f21de61418e6428da19c8f3dac4778ef7c8f60812aa42f989a1e2432b1ced3828791432fa2c8315e671ee16a576994242835a890a95f282917077a965af916acf808339ec0677caa65a8358872c8c294eb50a4305045ad4e2778419548506758ad40e6b15acb616cf2e890b3c10b52cb4797c96a49c49e2f0b34e0b0102fc3caf31891ce452c5e1648c936781ed4b2d08ba4d1647955f2a13683e642a90679c4ef8b86795e1e02e9b65b1725a15f2d939f6f985a842a4be23cce57ac5daf5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block413 : Impossible (0x4000000001800202010000000000000000000, 0x21004312817e884204000000000000000000) :=
  checkBlock 9 7 14 0x7cc14385de54ad4116ef3ad6a7101eccf58c35ca18ce13bca9528405ca1171d42c8177b3c33df62170177b856a6508299d4a5a8cf10f82a95163843edf3211f2b15490b19e21f0533d4a77a2c3bd9e75b94ba087b851677a9452aa5daf5054995ca1d677b3c44dd64250d19e8334dde7112f70a16759a682c046983ac9e6572872a42e133d162c552f55aa3c709de1a6ed1de0f2ef8bbe5057aa9c17516414da10f90c2c73836cc616485eaef0699e4699f618cf30b908699b626f94140f26f7c8ef36814cf26f29ce140843cf67c9bccf45a15da08373a4705216ed09382836a43057a843caf90c2dda70a2c45dda08b69bb62612d70cac4ae169087b22cca7a9b60a0f53b61723041616f536b84f2f92562163cc84458da42e57137687c9db2134deaef52849be42c61239d137c9ea3e43bd4e379e4b142c7418df212b278a793df275c86163e448e570b1d68189875c2cf942bb40f58b94cf647875bb470bec8e90b70be6260d391be4ed0f985a02e13c82bda713126fb0af3d9270b589b5caa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block414 : Impossible (0x4000000001880042010000000000000000000, 0x21004312817ea84200000000000000000000) :=
  checkBlock 8 7 14 0x205ee550f79a962ef052c2e4248def0108b7782124f3bc35d613e45c250121693c35ee711164d491bbc10d899dc8252c2deedd0589c50b8b923102eb778b172bd44061643413154bde1afb081868e57a8a61030d3d4aa52c2e6606e985ee8122d060e224f0d052b74ee38aa5ee670738a665868a56ea5e268f1ce2127377839870995170b3bdea24e49e12879c423a7786aa4e1071878e184c8c3d88524e831ece133c4c40840c250d388817a8711072334840bd54b0b7bacc10f33b85ee216e10fb8bcf52d80870c047580ee5d72c8dc238c3c404da2c4e12bc58ca48f2e819d0a3b9364640c2dea24701045cccb35487dcd616f711623dd67bbbe1a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block415 : Impossible (0x4000000001880002010000000000000000000, 0x21004312817eac4200000000000000000000) :=
  checkBlock 9 9 16 0xf913a1cadd0ce9d7cc4cf509b54814b2f33c2c9b7a9ce76c3c436167682942854b0f7a9df0b2e90f2020daa57aa1b0b4aa2c548690d2a96ea5a0dd38a74f584834aa4ed26e1e21428536404ed54c3c6ec26461c2770651dd3a7b043cdd9aa74e27082161a6510a952561227332849c7469294eedd5499e2609554b94246851c49120552dd3d4282673290d388f548819522f51c4ba3d4dd40a741163bcbc45883489024282ea154222e567099deaa585bdc25af73b81532d43dee779956619cf71f609499666fb0e7132cdee77aa47d9137babd2a12eef0f7419429f21e1ef1d859deb30a12e87357a54216f74f9de43c19c19c9a949966a7cc2cef59a75ea166a908396c2c48d2eef0af7c8f94350b7ba543687b57a8443c214ca96c2cba07ba52b332c2d3af572813a48ace26f9019e267747a5c4dabc5484ae97357c826d3e195660911ce6a834e92ef52a49bbe61608593c899cd069d25c19ceea986bddbab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block416 : Impossible (0x4000000001800002010000000000000000000, 0x2100431281fea84200000000000000000000) :=
  checkBlock 7 9 14 0x77339b408f36a7c0ee7b36a42b33882c4cf2b4844b5627b0ceb34052a22e71021c5ce280a55d648426acdeb0510b4053e3ac80acce5098984ee395d62028559a54ba52b9c12ab32e94a0f69f22c2124c6426d091cbe0ab333952957b80ee9b549b442e46e509f08fc8cf69b7ba16b3808a492ab34844852a1234a91e6d54836c8dcb0f4040f6957294a394394ca8b0e549cda9559c2deae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block417 : Impossible (0x4001802002010000000000000000000, 0x4210043128160084200000000000000000000) :=
  checkBlock 9 10 18 0x40b9413a81a4a1ab3040d25015285497d66282811c4a167c5c395218ea1686bfc324ee0c52f9dc8b7295202fc8dca64cb50959832652b30b358c366610b96c34226160bf216294ee52a448d8a1c44eb1642858c523b212c61a54ccdfe973ec102a70a54793659ad49e17e9b035b3dca6293659a9d0a548c52cc46891b958a6786d19e4ae467fa3472b852a59ad413ac591966a905497ca15998a6709d86833dc2857292a59a9ce6047a24b3a6ccc4784e97c8f1172a4be8d98844b94a94ad4a1927297c6759c2c2cc3c89523542389664f216732f8294beb311aa11c4cecf458329925d11a2425f4490d47a2c18c3fca596a3e16678314c73b4ad4ee52a4858b15494eb34bc3c26d527281c26d4a9164f478294f32b1c2e553896a7c3744acd53e54a344784eca484b750270b961620496a7c91c8411e4aca6168e847c7642e57fb4c1f67b628634d880c74e109b4284d9ee032342d662550d2cc294b399a2c599cc216b343462962672168b26a1410145a958a4a842c9e4593566a93b84349e8122c8d03fe424d5483ee42989361a773945a91d405ca1ff0d3b86345a2491885858632a602b34b86532442a5414b3b31b94275c2b3538b50a128a14a907144a5c19e811e49e6b0ea770976294e4a83164285509cc0c6c5388c544a2d3ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block418 : Impossible (0x8001802002010000000000000000000, 0x4210047128160084200000000000000000000) :=
  checkBlock 8 9 15 0x1169d70c150909f848213238fd260a95039c8ca52cc4fbee0aa14c469916385094b82168b3892b0913e255f7059095242dcac50c58285a825d4e51629531d4084a9ec3d93e19d16c52a59225287ad4c90714d92a18a5144838b14a74bbfc0e2b387b3e660c5339745ab3cc97d85999c16653279dc4889758897225f68298c968772259282c841c5026483baa4cf4aca6170d0a95299208b6296ac92061a09762b243149b90a960a7090d04bad66a2e8c725ca952cb42cce24850d62b243261a5a91d077628c70d4852e0d71f0ef213954a87bfc11d9aacd6a72b866607b2a58e9b046a7ce14e94a4a81ed4a9b03b9b52ae163c1426d52079279ad3e136770f66725d66b50529dd5225d3ec50e12a52a3851262b964621f353950d12e12e897292a225234fc15f701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block419 : Impossible (0x1802002010000000000000000000, 0x421004f128160084200000000000000000000) :=
  checkBlock 9 8 16 0x224ee5393e0894ec34c587882b1427d121023b94f3f43d8a58c34a94b8a95d880c5c1630b5a89f4ec350910593882b140bb2d2061653c9cb186a5dbafb0b185884a1a814851243458c2ca52a4d34a858a350b10d8591ac721213b0589b4dba029d2e28a349d3765741016a9d37627518ea0448cb58ea1e29d3a0955d92eb586c858a09f91a542c52a62b748904a9ee1a2551262c3c8584b562e15384fb843fc830d44913434408a5479630b6e844c3c29e421ec77205c214ee144e4e87c342e844dc265538ef0962a5c40840a3c974494e29c8f4a889040c34ca17d129762aedf611367a3c31e2e7f88f8591add0ee1dc46c3d053856a03bc2d4b3345847c2c8d2a57663a54458ff4b8a563825dbb3505d974c2a53184ba751a18f233ec22d2f1370a2413e3b9ce4621a5d10d20a1277014cef0b908635da1eff03bc2d2393a1e89b852e0204ee7323e17276eb1602e5070b161a25c89375ca44d660d35d91695136a114247e421768b1e52a3bb14dd52893c4c22e2e16acf1cb3d13a8987859b951d3144bb766621e99a5c45ce599a2e265d0bb8b8897298a86854b959e1dc89a5dba810ee1dd2a20b1f13a07799a2e3a6ec5d8a4da96020ee3593c6289090270b14a9868c506347b94772a64e970be081529ad4e3846285d44b952ebb7d80fb5db14d34ac848eaa443cbb25d521217dcfc0673acae42bb053a5e570f62c3444e02868b16e88b5489569897095909217dc3513097224dd40829e7f2b909a71d62b95fee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block420 : Impossible (0x1814002010000000000000000000, 0x4210043128162084200000000000000000000) :=
  checkBlock 8 9 15 0x11308986843e4607387c8cee8993f0d4b8434f2879cc4164287a1a8b7db842151610b3545d3e1a71d548549cc87a2c1e6627090f409524f84b64649c9d3385a5e1af50dd868a514ae17d8274f6793990104052e6e94ceea9097358405026b1dc92509010a195c24e69f918a72544ac9f8fc14a9038a5c85958e621f1d54bd5a6f713a2865d82a3a09d52c152d4760225b014252a23a4ea2cdd1164e9a70521249bd62e07791848d7e774ecd42748b5fc7410b017bbd552eb04ec364605a97e470d898e145901080c8cf2737b81ddee0779394c738ec041ccbe29e4e9fc341ea79079868891e65b232986b0ba4e9e4e61ea869cdee49c2c14f2786a13134b84a839d0cef2d04ec2e5b014741234b64f1d80a16f57580e31d4b91d75c25a6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block421 : Impossible (0x20000011804002010000000000000000000, 0x4210043128172084200000000000000000000) :=
  checkBlock 8 8 14 0x2941ca9d4490d778a713a8917e1e73053cf4ce809090529e6673d2244f61a4e912817c8434d70921b277784254e630733581e5f73f53cf41acc640a25ca9704bc35f67c844c3427b0d275f67389d43512f92fe6610d7d88528410b4327a750d7ca247cafe1e8b12d3d91e3e6564750d21a46c251205fc3df272c744ccce4f5ca26b278293d3cc3502042c351252bec4d46f96bbc2697e37899c742fe1f0d4094a46be516bb27a434e65f84e9bc13b2d8686f84bbc1bcbf8e91a4ebe51213a81224275f28b528779cc4693a08a6310d425de829f2530ca812367aa712d28296bbcf920a252ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block422 : Impossible (0x2000000011804002010000000000000000000, 0x4230043128172084200000000000000000000) :=
  checkBlock 9 10 16 0x202e53e4275024a8853bbec0b58e9e602ef0f572829cf29d475f22265a3940d63c9dd3af980c3c848ef9688e9ec4d83c9cd3af9254e580bdc3887f9e4278f32d2f83c97d0f8082f9e4828f30143d0221f0b24e87a9c4d4ca14f0514a3c9dd3a46a3b017c90d10186cfc5389d0f2a786c9c9684b4c73514f1d3d602f777813a65236028510b8691a809e47b0731e4be2170d7793542496c36027702e9dc632f90b435de8972a5c1e6025f8f642df623b0f10d3cc043dafc0f30186a3a817c90112d8688699602ff11209e89204de0632fa252efb72aec1de160bf8ea1b3110d3c97f011054e8bf86c2df220489112bb1029703e54e794b91229d014294c1c52e4280de9d434f22ea5e027710d308414b840a9cbf5d90925a86c2c114813ca9ca67b09b53889065539ed761e4e5428a6a5b0121a71224294f22e91aa74b98c20a9546a1a968969bd4e1cb2d21e7cc3602737f884d641e65a8e87b4e87b4750b017b844c34f9474475ee2754a3984764e969e4f73d8e525a8e9ca794bc05dec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block423 : Impossible (0x11804002010000000000000000000, 0x6230043128172084200000000000000000000) :=
  checkBlock 9 9 16 0x1de7cc7c4b5fe484f952c3c7fa0225aef405ca7cb1c468ba11663a5cf93c88699d2a25d2d434f977843dca40a5d0d3e6021e42132b7fc3c25dfe25aef405ca7cb1e867303965b0f8092d86ccc938405f28525e1e25a8685d4352e25a4bc15ef21116205f252852cb52e294f908d96a5e870f3184094a3bbe421512f70f913b092950d90a2c07929a75f208b96c264225b2120220253409e42365a6386a5e663dc4593a8910d235ca10d3b9e64e0ef2d0bb0d0773ca76429704ea0486b9e4e4044ba748d87be4e6fb0e71f2ef052cb5de7cc2c72896c3d16fb11210f8ebe44b9f214ef93cc35021f21fe97206026f6390d21687c0443642fb2fd173329845c3cef10d4090f5291205d44c852efb21e778e53e6160a596c85f74314a14a434294f246a9c894bb1ce57f82061a7294b217d821a798fbfd0b43cfb7ccccc60813fcf2829ec379020f2fb4141e48b32c061a19d1af90812f88537a24e6bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block424 : Impossible (0x81804002010000000000000000000, 0x4210043138172084200000000000000000000) :=
  checkBlock 8 8 17 0x2eceb077aed133763aff025d26bb7f893022e535320a5c0432fa5d2727024e42409052ebb7dc34869ca5f852a2c86a5df605d3ca9452bed7623a8b02eafe3aa9226e575c049e81de7393c4dba227278688fccc80bac050d549e8b13a8599850a25d66ec4c2862677a1ed38e8448a725e1f1310f14f80c7666bb2260c7313be3ad37f810a73319e4bf098c3e261c5f70d05f358ee5fa7489b752606b5d8611ada63ae263c825d02791953a4dc7489b754af90699d71d219366e8dd09d49bacee09d3d90d275f27595489889be5d644d2169c74899a66e86ec4d3aa540875902551a47d90f759cc1130f95b4d130ee1d6fb44cbe2ed7e930be23da689a9516071968eb2e921869546e9d6435fe49a02690772e84acced3225763ca952b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block425 : Impossible (0x10005804002010000000000000000000, 0x42100431b8172084200000000000000000000) :=
  checkBlock 8 10 15 0x13a817dca44293d102894e840a75df130e61121ccee4fc2484c753d26f010e60e70580a742163a0733bcd616a991bdc49e168989984fcddeeff1cb138e81ccde6304498ca29f2561223482a7c85a26026c5cde4f52a053a085a2e89906628512b858389bc8f89899c4e3a8154b4c13128bfc8f89ba163b01425ee77849c2415335424a2f7212bf858424a20c6732163af7698931cc42a8410b2993cde42c4754240b9442c9f0939a2419d3abf89b1c4cdfe129404e30d7d838c2434cdf278583bc2493becd382873095a05318ea16d3405ee0e29d34ce50d67309e4053a84c344c4a935cf424e132b08ebfe8649882d449340a262697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block426 : Impossible (0x10001804002050000000000000000000, 0x42100431bc172084200000000000000000000) :=
  checkBlock 8 9 16 0x730c7538475de973b9e4426461bda69087aa148d538f54488d085399a6a703597d2e1bda6894f83dd0a3d9940ef7b9bcd2891e4bf63952510f248d131cc46a7ca93580f2c777c8c0f73dc8d8e653d54e0bf2594a931cc1cc933287b9ec938291a692143dc49bac73258ff2f80def72594c31cca931cd2e1d71d3d4f7529e4ef010eb4588b898415a613d8e3c9ec971cca913e27cc74692e461217abec1eec73acf64bc8c2258e45c4c1057b9ed3e54812cca4f458f2d33786725c12cf2732fc3b844e6b2334c9e4bb1c1f6513d8971cd1a9f2a5fe3ac4b9e4bf0972fe0a8b31ca9499c40e550513130d3538e2f7043dead33dc9614e4f94c38bd489399ac75afca23ac2997f012024063af50f53dc6a1152ea53c8698bf75c744483ba5c9a2aa94448a714e5f1ac9a388712abd60a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block427 : Impossible (0x10001804002010400000000000000000, 0x42100431bc172084240000000000000000000) :=
  checkBlock 8 10 14 0x7aa4e5dbec22d7e7b91f3dcc61127739bac12e897582266ea1405cb130ef938851cc29e5661879428287306b39912610e6a189b4c255d65f83ad2e5dcd50d3887ba14bb5087aa5d0d8087707ba6ca1318d6852ec3b8779dc35a7ca21ea77809d6731093d66a1e43c9ae6229c6b3083d4ee79396029725c8c1dce607328c8dee3941cdea24741405ca6b0999aca77a82149af53b839c2501729e40633994646f74b850b941ce46f72fd8e2123094280844bee26e55d827eb72304b9acc64fbd4ef08972c4da6ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block428 : Impossible (0x10001804002010000000000000000000, 0x42100431bc172084240400000000000000000) :=
  checkBlock 9 8 18 0x2a822626411ad0a22463902bb0bf40aa4448399132344c9e4ddee852883de1e5fbac4c50ad30bf759cb130538ee731ad0b2302249eeb39877b1ca9395099185fbace589921098c4d1671699bc4850a1123dc8c44c4cd32fd8e3b8771a68f54bfc042a9def237fa1e114718983feaaf50d37fbbe422fc1ee85a8c8e0281328f744c07b72984552797ebb1ca1131ccc2652fcde069c5d132797e5540a2c7289fc8c1cdcb1334c9e1dc9b9de26e032334dee855080a739cdc9389a8521093a5c80b1e4623c848a1639e5a689bbc1c4a72887fa3c3fd2e549c4214de52a9cef69a02f70429dd1254bac7a10587882bd6865f9ee99bac2fdd6202ef9f8771337fa1e75a5cbb31cf2053a5e5698bfc0636393e854dc04eb1317f84da1602a97bc8c2a48b75c4c31c11ea9a5bfe620de2a5fe95c84f777a26758429023c921205170f0429de6b25bfdead326c740fb778f412e45994398451952e797a9ee81b0825cf284c8c0933cb1c9791bbcf79882632393bbe030d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block429 : Impossible (0x80001804002010000000000000000000, 0x42100531b8172084200000000000000000000) :=
  checkBlock 9 8 18 0xa922609f84ca6670d13125b0d374e61ba85274971bac74b4950a163c14a90dd1ba23a39c852e770f60a190c74dd428e69b4f84da0412add399dd52374484de3d99409e85318f69b0a9408f60f71d4d50a7763c064609790a7c1e52a47dbac712d19d8e90c15a6f7252216a547407734a3a7991b1c49aee0212d91c2c85b1cfb1f6bb1f616b4b9188ec8d8e0977da4d770d909a604bb1e5b0b08ecacfb49aec9ea5a8e82252b1f6eb4e12ef01c4a2499de460d7232955201e4a70b77a1a7703b9e61a809df2110185a3a3ee4212d8ec850b548a927c94a045a8798ec861b3303592677918499ad530f4b84052e4d52150c8c9882149b1d27646a9435ee12e7528444c8443e6225e42a9242ef69bd44e9525d814cde85032a358e4f9cd421ee73086c04ef42b1cee16a54bd44367abb2f880c8c7b8734a8ca53b1c86901898359bc4367a5f91aec06b91c75de4f6264ab4cf613a86c84f505dc2e421765f84a273504f898a17b89313b136380b539c86465f3bc30c4d771d44848e5a039cacc28d14e9d84d040894ed463a43e1a810be21a5f09d87bed265d8859e449a149d1ec24cbe18f0b18f1d3d5de7723a176b527efb2f863c74f577a2646212ef69c843ee420b590c2c4ea1b2344c8213f4ecd61204693b4187c8deb014b810ac791c0418f23a0c241ee89d45021ee8550c75bae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block430 : Impossible (0x1804002010000000000000000000, 0x42100d31b8172084200000000000000000000) :=
  checkBlock 8 10 12 0x4f90d4bc9c2469f0949c52f0d123868486469f4bbee4e0498774bd26430d14a8b878a50e29f69bd414a970894bcb50d9084b9ba67084a5c8990bece60399c52e4ea7c50b1c1eab52753e4e51d63c06463d4339c406145a96569512e449ba23f2196a7c254ce399160673da05231164da963ec769bdc3ecc21f64bbd4c625da62942a94afb08f1bdeb1d2e87bbd4fb01961e777a8499bdf6974e82fe5afb4a89cbecf52ec4e9169334c4593a4ac4e2eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block431 : Impossible (0x4001810002010000000000000000000, 0x4210043128166084200000000000000000000) :=
  checkBlock 9 9 16 0x202b3152f725c82b4c244a12281dc9ab313ea140974758404d61a64b9ad224d5983dddee1448e134c7bbbd426d1c222e50cc4e1879fe779270ef50bdc3de6a3dddeeb80c7443dc20e12793566778499670b34c3861a1c30d598896993c1deeb1d685b3cb334cba2167110b94a84e134cda7345887c0443dc2859de699665d0a1779a608b34e1f2b3bdc26d4281272386c3c26acceb25a1cc87bdcd3708e2479b5529502565b174590b10125e5aeb09749bdcd37783b994385a69b093368ea95548a909b2a49eeb053b4d017ba2f051279c8285a7279882fa4447c9e8b09536aa65b0b1014d82449b4912a6f122a769848934951ef0154c3d66a5042d1eeb7795210185c5e6612af72bc254ce4bc344dbbe460818691677a241550207194c5cef2e84488645a1271116e136a54e620b0f4250b212ef6981123cc3c9a8e854c8d0b8687baa49b34d0b21684bbca331216549a61a66b77a041df2d85b8425a9b87854c75d61370f22e1612e7bc8c2263aeb77a2f0159ad44a6167d850c5cef22e778ef26d66912a5d614b0b14e24f0b59a442ce3a08f93cc447a5b29859fea97b882bac17d3e1232d3ddde1dc2464e75215670b4b8a108f80aa55edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block432 : Impossible (0x1810002010000000000000000000, 0x4210047128166084200000000000000000000) :=
  checkBlock 9 9 16 0x152eb0f60f2931ed8e4b842a25d6ef01ec73779c2655390b0103173998f27899eeef25a4b5de7d8359951325e02e144829e46c722d1307307367a2d52fb0ee15313458398f3214c43cc2c3864e54c4d8eef1f624c2a4e6751261e5668b85bdd2b0d21a809014b81b54b0128443c86956392d4362627a956982253b2709f4eabdf64043865a80a2431d422ce02a50ce0da7b638890da96c8ce60da7121b0b498202e163c8c22e1b0b59845870cf4cf1f69a55ee4042028550acc285f62160295275d70500ab1f7b9f69e869bdc95cf4b370c152a1670909b85bac25e461129785bbc44d1e09b779c566e1041295d60ee4bacdc24ec14112f70329ce4e2cdeeef9180e61ccda7793ce2b30f29b2a5d71d80890c2c0e31d548971542a59e90a2e16b300ae95224bf2309525a894259f13399ee116b3085acc9e4b6267ba252eef86ad421a894ea1226727048c9e0a9f11ea957889c249d2261667584a5c2465a4e90b44e12c777824647054750d10191c9c3ee12ef11d809f6a909712b4ab1cef948a4a6b37049a86532b82895244262972093a49d227586c2dee085a2c5c4750a4abbc5f92a21685598a505f90e6b0b0855fc755301039a7c95389362444d5227126d0159c15d6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block433 : Impossible (0x1800802010000000000000000000, 0x4210043128176084200000000000000000000) :=
  checkBlock 8 8 15 0x43c85be4fb21e43cc77f9660eeaf0cf90a2df6a902ce428b548935db9c2a5169d1c23e42edf2226f963b84eb50849aec8b12d89a0246bac2270f45891be55e63b8410d8e75875a3c7724d5e0f6eb5dac52a24e04338c9dd7014353b0508d4e81633391c343184e9de164dacd0a0c6fb4cc3b89b31c8c27616b35481dd0acf0f92cd5242c3c386421fe8d10d0b33d3387926fb4581ddf3230e186824d2a637c8919dd1709d49be5f624c255630d08d3189d49be6172708d3182561ae17d8234c7233e616a95784b64f3513a1368549e422441de1e85a148b59c1410a751ec8613a7126e42cf00ee539188159a764e06f32a741170125a3552f975bd42a493be62642493c4c1226f93c2c2348132aa58e7a80b34ec9e6b0b475134244e849e169d59c15d6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block434 : Impossible (0x41808002010000000000000000000, 0x4210043128176884200000000000000000000) :=
  checkBlock 8 9 14 0x1df13022d3ae177acc4bc040ef13044df2a53bc2cef59b741df01348699bc909a5f243434bbcf93dc20814cde459a4cb017086ea04e14846e89d374968856ebfd17859de4b5c30152a242830b27ae13760205d80c2c44d162267736b84dd34e0a1093bc8c23485c34ef919a67b1de435c24360ab358a547c8126f939c2c176633ca94e18083ca4c2ce5644a1424dfea501cda6f98987752cf63a2470902ee466770c1434e3a049c24e122cf5f313084b863aef04ac2d4a849de42c4f4ca3dcef2343d131ee8970c04da424425de0e72b0e6777f9b4398ff3bbe4226737fa251a08939c2c216271d25509216294850732983aa34ee4dc859dc42616734493e26f911340a4e057899dd1a14589a02959cca585c15baa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block435 : Impossible (0x1808002010000000000000000000, 0x4210043168176884200000000000000000000) :=
  checkBlock 9 10 16 0xee8531cd6b6485df2344c3c813d36657b896bdd13448d313d4066a3fda677bdd1350be40f659ac616162ff7782a4e70f246ef7087cacc29c2c66af91d646162b385bbc12e85378f60bb2310a1fe42cd4ee4b51713449132461ec8b32bbd66e14ec342cd134e89d0a74ec4d0b8088121487a166d2268d5084ba74878814e8a589c041768d36a840e6a721b0191884c7da6957f8d3084a4cdb2b070ace5608fb84ceb369a9418d1a08552cf48d3381274936c8c0e6e19eace56a11361669385c3429c2cd3936813d664d42a6d4a4e829e7242a9459a75c3017bc141c410aa18ea6c21536a98082ea5494c361669852a6c4e438a4c38c066a04293cce80a8537231099196606139a8424d430995a1b0b0934e92212aa58fb4e0a13b0d7780853792667548914ea12650a513d524e9dc42842502753983aa34853b926a115e698379a53a42cd35289d09da28d33509d80a964e84a2484842c9d420a51bd3a69acc9b12208d3b9cd424dc261705046a263e14b3500c64fa8a9536059a149e32a6d531d80a120915298c4054a9b2360a16705136a504690b459b818d42850b34288549a94498a924ca54dcd66323436161ec226470b4150969bddf2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block436 : Impossible (0x1800202010000000000000000000, 0x421004312817e884200000000000000000000) :=
  checkBlock 9 8 14 0x2f9cc116652f91e930f984ac40be735488785f7daa526e7075be5422c41625f34d26f91ec89142eb4ac144b5de31814e7969b9c739a6ef508a93be023842160209e9ec9a6140842e02e145a243ae2e0f642b8457a0443dc28b096b8616909b5f2a110f2431f69844a4dd69582a94216fb32822e26e123aef80825d0d40b9c8e8528d72d8086b0ff7dc4e1aef44880889bfc4b626cf86bbd0505f848894acd3828fb86b9d2ab502c626b52a419ea90dae142d6b0147840c742265d7090305042cde61214bb0104760a6d408fb20b0b2342426340bbe1a4346d23602b544819df721095c2e430544d090e61b48d42656b1058b4e0a84cf40da633bc42cce2fa056a08d7f9ec6d33d630d242112a54361608949a95de4680be412e91a7354c052a0a5256430b44c29617011263bdfe89821626f91a6ff9ec743bc3eca6a585889bbc47b4e3a12d7dc2d17045b4cfb9ec4df2085ce4a6a51fe3ee4e08996bee16551fe4f42267b137db860a044cb6161377dcf41bc9e8989b84a5809b411eff2983e4e7013283fcda5322680994479fe89828899cc8f5881b60a1ce02654247b4aa3542e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block437 : Impossible (0x1880002010000000000000000000, 0x421004312817ea84200000000000000000000) :=
  checkBlock 9 8 16 0x673dc4787dbdcf939aa40eea97d8737babc48dde1ef0d3e52a3dcf93bd42e52741533312a46abc54bbc1cceaf78682a52f137cb7453847936752153e03d9949a854a8a70af509dc274857b92e9f29853a7c7721a2172912d7da168d57a54e6f5095728e711340b74e57c83c8dd0652fc34f989a75de1e41ba919181c3233c97d3b0b7a81f2a94ac34449262a602e514e13aa7134ce1b484a74550a4cc53a7385936f58781caa97cc3c4492d05d3c88bcc54b0f7a9c27cc2cef4587ac3d1d13610add43d530d101202f58784db76132308b12d45a74ba408919e5ca52886a148b0693ba1e10a671c27745a7413b31278e64fbbc1b50d33a5a957a81dd3af53e42a503290853ba95bb0b7bacc8581030b7bc34435f6204b185bd666212096ef8693f80a5e264041ee8b3881ca7391a5c8b3acf77792c1eeef3b916a51ca75872bac8b03d38a5ca615e3bcaa4d4dd3893c8795e6b39a05120a97382a6467377845bedef0d0375ca7391a26116ef3dceb9a9c30102c61670ccc86046c34ce72872b848d3bc3c45e1eeb21a8b9c2fb0e558877a1a8d918374932940c2ce6f54a854b9c85bd41c2678981944f86c8dde8590d08124c2d177a8a90952abd4e7879cc080c3cba40bd4ef85a2c1ba87c355270843d52849c2779186ec2422d030d29442885409c291877a2d4af585bdd66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block438 : Impossible (0x1800002010000000000000000000, 0x42100431281fea84200000000000000000000) :=
  checkBlock 7 9 15 0x3fc08f73a062705096bad3d3fce18488906f4f9669b08536cac44e8ee739436bac5892b7b87b225ce1367b7083dd1f33b849f395673d82a553104791f77c25fedd09f5981acdb2329413926a4f5b33acc48c5994a6749c9ef7909231124852ae53bdfe07f9c4db31152a5085879fe9b39443e4209a3591b0f988e53da5445840c9ce585acdc2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block439 : Impossible (0x200000001802202000800000000000000000, 0x10043128160084210000000000000000000) :=
  checkBlock 9 8 16 0x2f60a01d65f3586c5ce22c44a9055897317080a1cb14162ebd4681b486a1512bd70bec215624498a485050dd82a8470ad5164141b4ea09eff46a84b14abd41c50a0798c9c4dd5a88abec7d9fe849092e87b5887dcc56a710a13da3487b4c6e8dd1f6879fe1ff317aa16a110f3ee8685ad4e21b4611dc1ecf230ad5a7214a89507d9de2633d2a7119e0e2514392a8120a3851a213134092ab910a0ef0b4087b4aac61a226fb09158c35192541a695a08d3828e20d39ec261e7b16a698d3828e28687705ac4cca717d84aa2c770b133c352185b757aed0dd7d82ebd4dd8583dbb421506f51057db749533d1a10aed3edc20fb44dda811ba7aac4ff1623d47a9ed0121acf2c86d33d2a0f331405128d1137688d0ee23616cf8090b7ab8485882c4dda7a882a25fed35a9190b10daed45e4efb42cff21609bc4e5e6d80889085959123c89e6d7db848284fe4313405fed35c83688a9b5025a917010851e5c20dad37fa16828d31dc85a2c8d80a242430b699051052c62e8d7db757a0bd6ea2b0b05a9b51d3a829cf289cc5012551a05d5a844c762721455014088908989a02d35ebfd8ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block440 : Impossible (0x200000001a02002000800000000000000000, 0x10043128160284210000000000000000000) :=
  checkBlock 8 8 14 0x242a10c97a9ce2169f22ac9768f695314408f53fd0b46912102ff12b0547572e5085b95157f90542c42dc240c55dabd0671e4959882e612e514a5ec150d739c21fea1063369ba95434e5294414e286831c4d0544886c4d056e92abd768255fe9f23b0d14e29d4a70b95ea851010893a90a6ec148590542af4a5728e505ea257252c15ce09585a7c2253e053c4e4e6d4ab24e508572a94374718292a37473c1444c2e4e18c494e26ec146ea1c9542af5da9106ec2c17642414314eb2130a1611a858be619cbfdca112e5254bd0c58a974a5242728eeff7384aa149c90aff4548292a4e5cb0b7a84ac143890210e5f13e71254dd30ce4436121ba9585a2727043616614a895c262682c540c69595844c143b93e872561a0dd84a1c18d1313414955ea15dab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block441 : Impossible (0x200000001802002000a00000000000000000, 0x10043128360284210000000000000000000) :=
  checkBlock 8 9 15 0x6137c141ba6144a961642d8a25f0f19f0b70843d12102892457a5a882cac895c8bd8598dfee503749e42cd4e20ca44cdc95c3cae0bf4a9741c28538912b52959e1ba81085449babd284829c4245211c57b197fb9c8685d0e13da548e8a12058aa52784ab2472b84314e2890baa54291916a5291339142224e28c8e56ea15fe8a889142142c5528a509552a84818a9052942fd9240a0a52c742860a5fb750b1702fa258a4ac342554a5ab9616f505099335386261cb1382a1e4c616112bd2945e8c20e2bd4881ed131952c1415cf652852985fe243313d616959c842d225098ce105d9aa32325ff131ca0b95e9cb193752227d4270c162a16a810f52e912a10cf82a1e18c2860acf2266a7110f3fe421bab51ba44af42abfca589a0b190714494a6e8869847ac3cdd829313750d3d52b0b0898c889829218593f87b850aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block442 : Impossible (0x200000001802002000800000000000000000, 0x10043128360284210200000000000000000) :=
  checkBlock 8 9 16 0x6eae4f53b4c5086b75f6064b75425894b177a9da8102e945fe70902204174eadd52867c35622946e82e9d4c6fb3fc40b14e15cb9408190c3d8a6e8a5374115629b662529baff435ce70831ae42e4da52b9c5cb842427540887175ce7f92182b75f648443a0a10f216e9c4792c5dabd018e2efb6e9da184414a6dd0ff6eac48c8465ba369d4c6b97287d88776ae5054047688b9fee58085898d731529442dfe2c493c2dda2671926cbf7385326df6dd5ea444166a4146eac5da21c3756262bd4e70877388523287769ea085cce2aed58c35023b505085a94cf37683010b146880b3ca540ce4588f23761667c9dca101989c480c541d438a1d0211576a0562dd2957ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block443 : Impossible (0x200000001a00042000800000000000000000, 0x10043128162084210000000000000000000) :=
  checkBlock 9 9 16 0x9faa482c8422a718ca02bd05c9ee26376160a53d90c25643392a4908bebb07b1de8e27b05476725482e642530b98ea0a7b5dc4c628892360a0bba0cc5c206d46a257a6ec05fee5033c360a2141922352d52cbcd6a92edc222406d209c662c914ae5858a50899c8893755252976e57fbd410b090af3dc64953768e868bb095408678694b0507b86a42f5878436424d131908a91130506f3ba1e1a7111954b742f5219887b0ee672a61a455317aa561611d6e912296327aaa42553ebd0bb4a93e14b193d55321262177314ab95feed03ba542f51289a430998840cd44a8ee44a430b868869c4790ed8697a0c30d4acbd40a24448254be813865715040ae5caa5828c52e41de16950899c9532112a9c952e50e54ce62448673bc4dfee71099889b232ed39cf55488104ee4f013a843cce4329c4a984112411e617271ce2770121e160a68753a1503050891e49f2566226c4689f9cc15132a410b20ce472953889cc148992a4fccc21cdaa71394ac2d02ed8682e61653a044e50e4e52d85c0442d0298bb44360a84b9dcaeb1524c49fc05090979ad52f53682bbd415e7b017594a0f30d21ef50c936a542a54a08d43a9c0e279254da6eaee1b3b768751e4216122a4c58acbd010194ba811e4859e8794dc74428f24da7c1bd7a76840cf4f58e91abb7f90d0214da5186bb4ff2f416c859a82bcedda21a9aa048527a1373d42a1aed849fe890859a82f4ed989440da6b2f95e81849ff15295ceef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block444 : Impossible (0x200000001a00202000800000000000000000, 0x100431281620c4210000000000000000000) :=
  checkBlock 7 7 12 0xbd13717add85846a3b3f7fb940daa9709fef510a08ec865ee52f612ef11a3fcf52e91303dcc49e77bfd0b7286713190c2c369227b2352a09186a14950ff898a14ac544a92185a267ab755242c42ce3152543bc718c8714884f482914a9ec2460a12b0d778950da812a49185b757aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block445 : Impossible (0x200000001a00002000800000000000000000, 0x100431281622c4210000000000000000000) :=
  checkBlock 9 9 17 0x22a539bc10b4ac961a14f80c2c216852ec24a772bac214a96e8484d31d0dd3486ea14a98ec4d0114a27b5777a0223b13098c762677406666f0779b51d3c9054750b0972bfc0428da7780b94a537b8413199b950d24aa53090d12a08575974ff224ea10d42bad02e5236121d610aeb40b94a553b9c95909778ef0ef43aa4de048cf60a6d4349084361731454eb7a9fe779bca74a821c439bdeaa914eef52893bbc50836a45de1fe8744d52850ef2630b29e4e1c43bd0b3d9d61de4329c86c2cdb27488488da9f4283adeb0b54a55dac9048b9dde8290101ba877fa1602e5044a15fee70448dd4890a6b7f8890813c922429adceef8488082a4d2772029f72bfc86a0222a79215feef37842d2a8c9ec38a241dd2a449cb150a5438448e26e8ae0a4a93b0bb090a573c142260b0b93a44254898584a9ba91828890ea4ac2439d230542e4e21a813862aaf0e2071829bb478990d7786d225054f8ff07738c54a50f226313289053890d48a249573915048b74a533c16168501c5cf19375fe14b1949616a976af41dec980a0a11d044d1b1d98a028523aa972bfc202ef6482bd2aeb82c94c205ecc4ee1126b2f5deff414f53ac77b241d71d648bd13146c04324bd21bbdfe85095759deaf8480eb86a060a649e54ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block446 : Impossible (0x200000001800802000820000000000000000, 0x10043128362084210000000000000000000) :=
  checkBlock 8 7 14 0x105011abb62b94e17f88b1fee508b709fec57b8709bc70b148b822e1b0b2a52a62b25eb310b127c09aa94591d234b121d76e57f884c6425516ff738245928b12a2bd9246c5c4f8a93162eff7ac542f55e1177fb94955d9ec23a8b7f88b17619516a9040992a945bfdea2f4244811c57a8b19c2048595238af4e545bfdce048aa525859fe610859d60a20552628c50434ca9185aa4ff64a2deedd1ee1ef2522e0a2a43266661424086bd4deb13250a9f07bb75721bb3564a2e1613e45c941ba4fae4c245c25ceeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block447 : Impossible (0x200000001800202000820000000000000000, 0x10043128362884210000000000000000000) :=
  checkBlock 9 8 16 0x3d47783ac742d5deb172bfc0f5459756ae10162ff2c9e56a21b0b162162652e8eaef4abb408746c143edde62bfdca1df0f0aa1c57250a35da21f170c53d51ae53bc3fd0172af43d64a7d90f3ecff4587aa84235f6bd3140be792e91ab577b84235fe11a95466167d895395721f6ff14e8d1d56a5ebb6626d058ad5ea21ab504c62e869048bbd61646a5441616195c22c4e2bd76876c4d1713f98862cfe267abfdca1c2ed0914a8f2f50f54a91ab11424ab1407932c34e20ed3cac49585af5de7b0b55e8bd12a588c543bfd0b728fb08d8b952a122658ae41c61a216425030d11a955899416b13548589c57a72c65da0fb58bb53d1578992a07b23633132c4e2ff040b157a5096a2d52a2f49510d32b94b5235630b77854b94e126e579ca08d58a54a976816b2d33aa5ff1702a4deb185815246c2e6eb176858d5d177fbbdeb1506f2d5524a886984117869966a912d5de10f0b242153212c4cafb0e205d48ac616ef5e82c51afb02ec5d2af53160a434bd17b050589c48d3282c51a2c5531722deafb054a44b992858c34b5486327a84c51986ac454c869e938b1484122b198a1a5a99458bd62f0b048996264ee4226221a91589951948616213177abbddadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block448 : Impossible (0x200000001804002000820000000000000000, 0x10043128362a84210000000000000000000) :=
  checkBlock 8 7 14 0x376160f2857fb94090a96728aa2e0ae70a510b5ab84294ba3cb2516ef10142d9242c2a8dd216a1324c28aa2e0aeb192405fe858af3da0a117057588108b54b24ff6ebdc042e2abd15ea545c15ce7285cc2ce702d6168182c34e52a5d614b1316a374a54593f0513e5489f2a56a728eb152a50a564902dd45c2c4c53eff7bc640dd2f49e815283ae167ba340bd27a0516a55781d64f728da5ea348b42822a8b3cb843688545b248a8404bb1d6490b70a056a3242168129516ef3fc779ac5a815dba8b2d59252bdd526522a75909579520c998a2a5d08127a2aa52a51613e8d121395c2792a410b8aa2cf21b4259c552c90ff3bc8b8a8a975a056af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block449 : Impossible (0x200000001800402000820000000000000000, 0x10043128366a84210000000000000000000) :=
  checkBlock 8 7 15 0xd22051ae51ca708152e790c64b97d93d11ae580885244b976cc41c2878096214eff5c8ff39c2e5da73c14215da1c5ceb18cc54809c205370c04ed48832a056a2d45ca0321070ae4da40a1d52a50fb42e421da718292a08582c2c42dda18dcf194888111985bb4fb5a81adf673c84809fe7da1c195feb154b74172389050a0e789a0a7114e3b616549c220aed39632b92562a1c24f2a4384a9728cb011052194e42dda70ae432a554a1db211198292b0b3ec0d2c9829fe12a858589121664c54858c98c20b1573885329c47d9ce0e24d89aa5ba8b20a0a585a2ca9a2e45bedce70a023244f62e455cefb1c28bad4328b15ac2dde39c0daa97dccc435de7da2e153215883bd4a8acddce6b0a5328a58285c8ca7b58c2ddaaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block450 : Impossible (0x200000001810002000820000000000000000, 0x10043128366e84210000000000000000000) :=
  checkBlock 9 7 17 0x9107ac9e2eeb0a13d54a4a895868b52847aa55da8b0795a90a9f08b9952206b368c2af5a8690eb328de91162b54a93e08a995f6dd16a508414abb42850af5042c4dda7aa1af70a182842ad5da6e8b5868a14fc64285da08550bb4b529442bd60a3d52a0ed37633213d50d7bc2d1663010cca122dd7ac15160864556a8b2c61a08b7aa153e711057b8a50a54590a959088aa2e1ae107693d2a07acec9eed6e8fb04aa45baed4288ea956a1bb0b10b45dea45c7bc2dba8522e1631d85ad5d62d495042d2a5729cca3a824632dd5293c10b32a45ba6107bb7496474dd3d54a854581b522dd294b516af70615a94b0b57bbc1631d758693687b877a2e437a9bc8b4a812a878a8359ef1d3699c1ef1d42cdaeb22d6a3bc3dcce6f3ec1174a9ee673acdef52d41ef1d2d6024a822e873dc866f07bcc48270ad5ea6d5282c5eaeb2267b9629111586858c55eab50da216eb2c5ea9576876c642449e474459a4917ba1442845bdc45bfe32a525409545c2cff77858c5c8b94b01435f6244779bc86838a44a5859fe8b3edee65014a8b99bdc958582ba169521c948674a95eb18b8589ef0b77bd5baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block451 : Impossible (0x200000001800002000820000000000000000, 0x10043128376e84210000000000000000000) :=
  checkBlock 8 8 15 0x4fbb422e16216e57081b602ff1eeed54a947b042840a54b586c2c71829271ca1225ace61a4fc2c7baa5daeb1ce4f93524eed39d21318394ed52bfceb39d520ed54916a570cf40c646a16b5868a70204a575b760a76c2c86b8516116b54f882a9cf70e7116a73fe6a7b98c4284360a58a15d65a86ec14ed45c2c0a28b8591530962e172870c841226d76bdc1dadd3698552531ee0e2f76e846abc185dab5042bae0a70a2e1a3ac0f31545886c15d6b52353e1ba7bbfc1ae267b94aed5486ec847b86d52b84ed00d6a97bbb54a6e94f045a05ba2947576c15d70b1217da0a6e831a14a975b9dcb19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block452 : Impossible (0x220000001810002000800002000000000000, 0x10043128362084210020000000000000000) :=
  checkBlock 8 7 17 0x6f3b42c4697b9d6ef294768fb3b5eebd089769de3740dd2b93c8577842b757aed435ee254ce75a4449d1233d0a5282c61a81339d6b50374d2fb338475fe6776842c05d61fec509142bb4fb0856e98a5a820ad4dd2559e5299deea9015d7afb829350893761ac57b9de0955e95d0d0bd529127d96af73bdc21d42f50da3c544aaa485768ed07b769bb190bd44b84a93bdfe8b02d61af73be3a24f0d05095cea0573aa44a16ebbc48a2abd2a5daaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block453 : Impossible (0x220000001800002000800002000000000000, 0x10043128372084210020000000000000000) :=
  checkBlock 9 8 17 0x37a54779ee82b94728ef6ea44434e57baa47396249d012c5ca778769293b5ca86c9c1df1d25a15ee548851ce41562812342a8e19084b38a54588819383ac84c2e512f7d838cad277b8134b6497faa4ceb507db95c21baa9768b11de395fe70a14a708eb3dde72ad4b64bc548dd3b44d5cb0999b9cf7082ad61a54b3dd61ce7084164a953759f0d11d2c5ce829c2e50eb0e776b3d2a6e87b9d48572a44235da73a0a3ac204c2cf2352a184ff29dcab503bbfdba374285caff4044ac777fbb66608d52b8416b21529baff7b83b632fb115709daff0e13764249dda86bdd9ea9338eb102376322954ee506eaa5ee14b39214b529c225ba7daa5ca77bfc4292a07f9a4dae57b94ae10ef8e8224ea4f254a78a852c7552ed4583ad2a3bdba425055ab9c928f777952ed57ae41021bb1d42b94152f733ad4a77f8b529c42c740852d5cb333394eff3ac2061b05738849b4890a1224a3a94857ba1282a028b11642a2a33ad5c2c50a97694e29d4a0e215d5242bb5ba3dc58a14a90dd589bc768b142ad4a72d8375cf050e527bfc29dfef71da0897fbec2460a389f6e70b92983dae42ea4512ed9a8fb0ba1c5f615e0a7fbb4538710e5279a51248b9e3239d8a404ff70c541eedd254d25c8e23dd8a0b93887db8439666ff3493c475fe2333570bdd1285044b9ce17d88cb74a510f729da7d8e573a25fe1fe768e35b05776b75eea94585a88b2d60ae711948891588dd5a8245ba5d4362a122dd54bb55ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block454 : Impossible (0x220000001800002000800000020000000000, 0x10043128362084210020002000000000000) :=
  checkBlock 9 8 18 0x2e41da7daed6a52b84215c273b143adda8281ceeb829da815a905102bb33c7681d6a782a14ed40ae443962112cf19e829dab940ad51a1dab97099216ac939ce162c3429e0a0f741502b52c59e5d839d22b92d4b17683ed72e7045a9d725d96a6ec141b42eb9ca55c96aed8c88108750afc166023dd12b51011f6a12c60a2c4a1769febb46849cceb50570fb46a148b50afc14a8b7d9da06b409b419cd6a55aae43fced36811b0567bb4fb9b876965620697da4a6d5c88e974b10b93699e812356abb70823b0f39cdd4285da054e11d9faed6aff0ff4056a84b858ae50813694a15ee73b4f75c88b0b584bb4e53fc76bddba26ebb06e86980963055db943ed5ee73dd1a06944844bec64c04ae8b22a045b94859aa25f6242897f845502e53fe02bb3ddc20bb7fb947fb9c21516f762af4648bd708dd0e5434ce08544af486b94cf5db845e86b4dc872bd1a0b5245babb58bb428445af4b52e66667b9df608545b74eb0c95ab845c845b2427916bd6ebb4242b539656cf7baa443486cbc5ab3d7614e8b73873ae457aeccf0bd578572c577357681dab9314bd2c62abb7f85a9da6eb9ce11daf73fc455da73a9c26a409adce7b9fec51ce2254e7f9eebd1721da9dbdd6a54b3cb63dc05aabcd7315c9bae73b4ff058b75da0b17d8b15ab94ed7faec7683ed52729725048eac56b3f5d9d6cf9082e5daf710a5a8f75e853b9cff6296d0e112850ed57af43b61a10aed44889679d6b52941531d86a12c506b1229395215d0af7769fe67b7592ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block455 : Impossible (0x220000001800042000800000000002000000, 0x10043128362084210020002020000000000) :=
  checkBlock 8 7 14 0xe57fa34c53bc0ed95b959f271c2738cf315ca0775c9ac1c52acf93862b9c4d5db0d8a8404ed52a2ae1115769eec90f739d02c525625efb3dc12dfeb13bb3d52670ce17271314ef8a9ee224809fe710dd388bd449dc6754a2c414ed3261a0f72d8d6555e8455da0b18496dce6b77abc11a459b4cf1015497aff7082065e67b84113054be7e45bec27f01709524ad8aff728879ac6708d2a52a6e871384ca2f4a98ccfc1c4f212acf3595225411a9598846a54a967bfd0d414cf2b06ec847133a2dda23a769c43a9026d19e7f91d2c4e279097bedc24748e9b4234da4a952cf769addebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block456 : Impossible (0x220000001800002000800000000002000000, 0x100431283620c4210020002020000000000) :=
  checkBlock 9 7 16 0x122e14141c2c92e4ce17e21d92675488d0bd77952e73255e27f052a420233a360add097a7e6d2a5ca0a932cfc08d369adca895eb840815ea5e6d235c2163210898aaf5feef5dbec22ae5255720ce95648f75e88d0e72dbbc36b242c64e08696dce64c9ddebd578294ee224b6077679ba529acce21b1506b44b755eb90674ab24224a57f83ba940aa711dcaedd7b8449b47757af55206d54c94328ff5e91a3ec7dbfd2a710959587faf4e206d95a551a0f32b195de172ff5497433e56778950dd33a34ef5883be1e7b3757a19efb54c3420b3750877ae4b122aa9468489ec6d3fd7ae15dbb4294961c23bd92629b4ae384829baff0ef528ef6eb24384aebd05ebdcef70a0a0dd2bc15cec5070a957214a896487b1ee711fe80b84895e8952fc7ba0a890e17ba9482850c15cedd62ce49e1dab902ba45babd0fb6497226afb06ebfe6ae75e9c4294955c8956488095d7ae13bc39dde80b162a1c408172bfc7387db9ce23491d39ceebd3149a2bb7434832a04575e99262a945f8202ff9995e4f0a57f8af1012db943fdce709eea52e9dc23a657f9da715e98a895487fb94ef172212ef62839512fb3fd7ae117a0e15095cda1445d435ba3dbb5768b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block457 : Impossible (0x220000001800002000800000000000000000, 0x10043128362084210020002020002000000) :=
  checkBlock 9 8 16 0x17ae70bd73bbced03154f0172858af5da77a145e811a6b5c97aff76a4aa9052b84c93084a885548a90514286b54b757a572e5da3bc295c2bd02e4dacf8ec94a703bdbabd33cae58bb41debd70867cac3d97a58bbdda910895e870a059e4a88cbfcee3748eb3ddeb52dbdc1caa70f6ed5c98a1daa93bd9213ca92d5ce2342d42048d5ab94a99f886ad5de5b67bac4141d695828ef84b9cc2062c542f62a6e94aef35b9ceb3dd6a2342dbbc35aa454b241bb191de4e10d2d99327778f754af5daaf17a16a81067b856b0507098a959ed6aff7288cc246e8dd2d612cf11953bfdde11add0914aa1a5e9ec1628d43c141baef86cec10a778481ecc30d21aef5c83dc1484bbd6a54b3c4662a678468dab9254d63bcb91de81050cd4da953dbfddabb0a976a0a0f6b5255c20f6ed3aca96487fb84ed5e852bfc0dd5fb147182b9c1c4f61531d648389eca95ebb68e18b010de17ac54494ae10a90a5549deb98ebb46e9da5a85a97a1a54a395bb1d54bfdee414e53bc3dbb42d4a577b247b9da04f44b9cf738af43bd92738e78cb154e086cbddee11ca1de1c5c25f5a97aff038952ff8ebb5768b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block458 : Impossible (0x200200000001810002000800002000000000000, 0x30043128362084210020000000000000000) :=
  checkBlock 8 6 13 0x54bfc0ff459a49f42d2a11d376171558bd4136852d46ea2caf9086787fb3d524115221afb2b93e85a452a08bc5616672bd62ed05085d52985160696e9da8b27c6294a5d4284fc050b54884bb44fc5d0b4a91713e4ac24dd1dafb22ef558bac4f8ed5e84a9baed868f50dd255db0d1bb1942c4363ac5458bd294dd57847602768ed4ac846287fcaceb7a87f92dda9f08cbb51242d1d3fdbabd4283eccadd21a769ea953140cf339b48275ad42d5d61a434b14913d5ba8111d1a4a5808ff202a53acdd7a8cf3746ea45da851da8587fc054a3b48692ab5214a56783d6031d42c1963acf2bcff6ea2d52f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block459 : Impossible (0x200200000001800002000800002000000000000, 0x30043128372084210020000000000000000) :=
  checkBlock 9 7 15 0x1f676c643ee42dd0435f6674088d07fc84ce1c516fb76a541f73576886cacfb071255da408775299c0718ec34ff768852054a8b54bdc10ae515210b098692ab57581529b92b9442d0a10b1d1578599d530d7bac4375ee3dc10b217d87d9ba81116405eea554a16e57f8455d645bec4761af76782556b090ff6e82c50b0975b95ce12b7f9f62be163fcfb54a542055eb10a58c8954895e13ee5038ad495a8c34ff54bdddab901ea72974ce0dd8ea02e5202b57ba14404f539cdd4094aa97fb14524ba1ba8b9085aa94338a511952aa56a45b75ee12b2f07d912a93160217285908d6e52424b42a5caa502d5532f235cadd80bddfe0e59092b311096ea2a0a972a25153749545bedce242ff2c50d0b94490b52886b748948885a955ef70af3b85ac2c40abd6245c543750238824616dd4a8d62556207128a2486848c3525858ce7fb75ee8504f9cefb3fe420af8ac2d620b586a325ca241225786a1657b74ff7baa5dabd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block460 : Impossible (0x20000200000001800002000800002000000000000, 0x200030043128362084210020000000000000000) :=
  checkBlock 9 7 19 0x758fb70a145490add29408b85bbdc2c5212374448e26ec2dda08942a2ce77daf40eb629da6eb24c23b57a109629db0b2f55e0da6705cb954a615a867ad4b90b5679d69f0b984b9c3bd8a0dd77b24bd529730b42817b2576c2c7693e7385ab9d9efb54974216e58089f759121c48921516076905ce6e99c07144bedba7090b76a2c4896a9f076c2c37616857594e0ce752256a2168903b50339859fe70a94b50dd85a1516e55c8769ea671daaf07d9854a5a90b429150dd85bb4853d62e8b16a9f648b50dd0a58c91944985d68b27d8a214112ff8aa2c214b53391506d8aa04910816e97244a1516e50374b945a24e2216529b45cabd0226f1949442cf61c512b91124de167f95edd48bb42428520476abca76eb9d7b0519e1d485aa5da20485aa485308369daa51da36b851620aeb0f610b3d758ceed0cea725a122653d5ba0ca209b43bcf6712a4857683da1715214ba0f6430857d9b419e91456725490aed70a2d925784ac8576a443babca7038ce4857690f3edc28b5e870884b84e7579526112b779d68b6281c4da2f5ba5c88110a11a717d88d7fcac184ba4091a776799c858e762838a7d0b648215933d19d9eeb10b38972216712e62a2e50a1da7154a2c216e139d8a5eabd6a9517a125429255ab3cbd05ac2dbaed16af533876c2c77838a7cef4281c50aed54b24cf0769ea715490b7788cc150b678ceb57584abb41eaef5a9bac92161227b769ba73af55eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block461 : Impossible (0x20000000180000a000800002000000000000, 0x20200030043128362084210020000000000000000) :=
  checkBlock 8 7 16 0x86bac117053ab748d086a55de7b886bae0ab50b1848eb8286e9d70d7b8b112d8bbac3ddde54c6616ed084bbdc212add2948cbae0a1ea7bb8410d2564aeb3dcc21ee7b07b975424abac42e4a4aa943ddd6dd458812556b059c952c50f53ad6a1ba06185c960aeb3d486bdd1614a7b048bb4aef71ba5aac5de116f53b552c90858dab5778529bb1914a6ead5ee06ec14a53da449516a8104d9ed225292a434dd2556b270a57baa5dabd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block462 : Impossible (0x200000001800002000a00002000000000000, 0x2020003004312836208c210020000000000000000) :=
  checkBlock 9 9 15 0xe3197b9d4385ee85a4aa51c2950916e842e021f6536ec854ac91197390908990c15d60dd53c150b385eec51120eb09f0b52c1470a169510b384da10590c64e152bdd7208bc1522dd0375d67bc14e190a941ea6d3760a33c1c49e91768f5858711b5c295648dd21e1bae721f0b82bb50101c4819aa9e0a859c22170d465daf75e8e1192f52545381a4e28973a0224b2110d85c5c1bb2590886c2e2e4a985d705105959ba386024340f7213d54a6ec154ef762ce4295920a585bb438512fb5e864bacf562885b74ed0dd7d90b75ae4396024094abd8283754ac90cabd20285b14ba2245a94a80b24449d66eb140e18092ca544876c650b6eaf43ae5e394bd7098a6788cd0616b97b882ae4374d2c92f495b152a850e12f60217aed0856481750a895e94a5a81c482b567becf5908ed1c276ae4435f6375ea42c5733ddac93152a23aed384409548ca02a51ba8688570881216a51c49576ae4436161c4b976885ae501528388aeed475babd3141ea9576a0210b01528a512a3894ab510d38bb59e20341122ed6eb25eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block463 : Impossible (0x20000000180000200080000a000000000000, 0x2020003004312836208c210220000000000000000) :=
  checkBlock 8 8 16 0x1b5ca24e754aae41f6f54ab245c8e21bd4abd1051ddd65281caeb7dc15ee0f585c5d9209564bacf7628c52e45ca94f75e895040a360a52ae41099ab9e0a7bac59e851720fb95a54e54659e20253a04bd0714681c66a859ea5c8f5030507167ac411776bed9e7a9d6959c88125464a94eb2e41ee58c3495409cacf938f7082bac2eb3d0219ee74aae45ea949b42ad47a9f6192b57b9da0c94ac2cfb1da5e992324b95abdd4a1015abeced1da21afb4056a64a54b11f61730d769ca588649c48110d4a9548ea9480a1ab95abdd9ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block464 : Impossible (0x200000001800002000800002000000000000, 0x2020003004312836208c210220008000000000000) :=
  checkBlock 9 9 16 0x12ab914a4ab24bd085a0a6fa086790b36ae44f9de4ab242261a8caf5db271015c8dd6484060a893757a12f80c15f605727cda9110b28af4b133dda850dd858e17d8f506ea151252af46e93eb90b986b3ddaa9080bbd126e99e15d0b1ba44af54a0fb435dab90ed44885a951d6ea02bd14ac9192768494094a2950acf54ad4465121cab92f5c21ba52af5da0fb36bb470821632511ba5376af4a720a5e9ba27c5e9c4ef254232ef2ba1add7694ec94885ea24435220914294add1c57a294dd5cbb5524f021ab173b94dd2324090d0613a902e52549f0533d72254255da7aac47da949b0c213f1d76895349365293d921de4ab258a3942c50220a58a15ca1d5da4a919040c25ca86b9c298a17292b05049e33053a92aed27ae42c5ba0df0b4a812b2542bb4f54f90b07ba161684b75dec9488e511a3ec205caf77699eb93141ef1d8087b94dea1ba3763292a147aa55dac95482097438a54464ba449624a9842c49f648e75c8475eeef52936852021da714a88bb25621dacf3250b7baa56aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block465 : Impossible (0x200200000001800002000800000020000000000, 0x30043128362084210020002000000000000) :=
  checkBlock 9 8 17 0x5cb945caf5f66eb9c4f8dd3dd7a5d85ebdc7939d721babd58bb43d5620bf48976dd1da1da85588dd5ac35020c986ad490a9432642ed4581dab93aa2d3e0b958bb4f70ed17e3bbdd0a5a976dd5e89cad46eafc375021cab17b94a7f8b176ae42e5da7b88b17e7b83dd727545d02856eaf41bab17a8232bd40b75dabb2ac2c4083accf26b95013757e10d6ea05721727b9b40966b408ff7bb74b15e873af55e0429e4f786b3c9f0af739eebd5a81730d21ab140bb4f52f47d9fe33d7e1f6dd33d62e55da3409f7fb9439522b15f89f648891bb15076ac4ce7bad4455daaf044c3dfe225da7b84f0d2f76ea157a9b08104664a816ebde1613e4d29c11d80c8516eb202435ba37616f76484f8bf0bf879ba5099dca224449016eb94bd7ba1411a6d204bd224bf72aedfe06772a15cec51d62257a5d83baf4bb02e954b540922b16e972048b7445a9ea585cbcbf23aeb8083744690abb3ad630b08ba14ce578ed7589f80897a2f0b6eb25ea3742c64aa3915077a3b75765c99eed1195e96a5f85fb95726eb9df62244680ca69409224f026a04d28e97248a2d7add3ac8e90175842cd28118a42d0a8b6eb240deeb5c99220442b24b5048c2c3bac4aa5caf5baed1721028b06ec756ae5858b11728123a3b48d204ee671020eeb5769928b86b3deea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block466 : Impossible (0x200000001800202000800000020000000000, 0x200030043128362084210020002000000000000) :=
  checkBlock 8 9 16 0x9ba0416b0540b3cdd05faa5c206ea860b170454f25d58b9616f51172f4f6262a1374929720aabd45dba8ac1498a2a5c88ba05bab185bb40eab16ea02162e52f4404a14480da818ba84b90899baf5ba7aa360a2c458aa59e0e582a34173178a9bab1768173219f85cc1513530b545b3dc2fb0c5708dd0ed4290b67ad420616c51c276aa4ba08d6290b5ab84bd046a3ae15a90f6297a811217abb4f221457bb433cea474b585b7422b37374a985bd562ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block467 : Impossible (0x200000001800002000800000020000000000, 0x200030043128362284210020002000000000000) :=
  checkBlock 9 10 16 0x72880c5d7a778ef077b14ba769928903ba257a5ca950a3bced0c52f4ee872fd530b076bbd72628829b4a55ea9c23572648f5628739febf102385721c321628fb39ccf204ff5fa14858a75c867984f258ad5ca38426d0b8ab74b90eeb503490321278c52e57e1fe85b94ed8a870c04a75282360a8127e8ba1c7fafdba855e86ebb47688bb24c585bd4e719efb5499c08573962a702d5db19829630b5c9054059e62858884a14b585b243964258b3dde058bbd926290e5fc2c2fcdacf54bac18b0b70837616ed3ed7a102a914a14aef3850a0c28154b241bb0b768577daf4475d608570c2d01779eac52e810b7f9b4853b5cab90cf42d723846491d3b59eef42ad45c8857683b616b970af41030b77a0210ab51b5925eb14f21d6dd13eed0b97daf4b51ca3b5921baeb0913a902ed5c8454b98c9baed5ec2c14a5f40592204394f63b502a521572e11175286e8811baa553880c3e166175b160a0cf708cf54b94bd1d6c51f63fdca75ae43ad7262952dd5fa2c8283cbbc375d7052a4e70fb708b177a2e54b24bf045dbb05738e777a027daf4aeaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block468 : Impossible (0x200000001800002000800000000000000000, 0x30043128362084210020002020000000000) :=
  checkBlock 9 9 15 0xeb869ea10b8684f76b24e2952941ee55255dabd036ae5da0c976c84bf85842d2ac92e4255ba44af4e23dc3690275b24e762a2c10b40a7c8b45dd6878b9076ac4bd38a5412c873894a3098a8133ad45e8769eac91da7daf4e27283eced3aaf5362fc2c57e42d729f32517758769ea71314e7064bb4f538a5421ce22c536bd2166289b4fbad6a2e4bf07daf4f55f92a710f55f97a72c2c759cec545c542fc7daf5ce2fcf50f558c34dd324ed0dd7b86ec646576af412ab15f87bb750d5c9da3dc3ddbaed5e956163dc43b244356ab9042d9ef75a97e64a2c1f6b13b59e21c244ca21d6285bb4dd64a54232fb73890b9c90c2cb17691942deebd388bf3247d83590e6e99dda3b47fcac9f7baf53613e454dd40bfc85880c3dfe29dee73af4759ea0eb5aa04bd8ea164fb258a8500a58bb256af5052c657a8bbb4e78585285ac0502428dee50c95a97ef505cd04e795bb5fe14a8105ecfdff2f1215c86ebfd7a4557ee77d87da02e51ce7ac844084ac2dda7d82f5db2122abf739c47f9f66f4585a88bb25da37c2c22c2d4ca2d5365fcfe3b011da17e8b73bedd60e20e2b5375925e808552af6a686cf4bf80c74435923153e1ad6a379170b1315c844a7c8b808a5325ea2028b6ebfc4ae1a7d896bfc102b5256a30d09f75845a054ae55c9624644356a4ab3cf52327ab759216a712e40d70b5ca9424b190d638c34fb27b74ff5ebb5eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block469 : Impossible (0x20001802002000800000000000000000, 0x210043128160084210000000000000000000) :=
  checkBlock 9 8 15 0x3d4ed1c21b56a48b94a521617315295da085989b5c2bd058c16428485cb9632172ed3884350558b75364642e5ca19e774aac40ee729752ab50ca25b0d12b0958a2601965f1920a04790f29553af5c21c2951053850a10ae51da70a54dd5889552839d624a98c2e63232b85215e90c3757a5a82ea94b53a89b1092489e6358858b94204c6bd1dc9b97c2c7284357a812c45c9c5da12ab104ac241967f1920af5c2a7938294bd4089538842ac4428cabd70a9c212b129421bb6563d409690cba7698d2ab12e5ca2c45cb942c5dae15ec2e1e971624340798acac86950ba86af5da5a896c5c21d7a589dcf56e844cdd72894b756a4a9f276a04254baa10f97287ca15da6e96ab12a87c962950f95e9621024f21cbd2c4ee7ab741225d4a842d2e951e4dd58a1a2144364267244795e972ed3890d3e412b3c9b51972ae4a12624bad410f44dda713681950a3c9bdf20338ee41428da3c995014baf5c2bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block470 : Impossible (0x81802002000800000000000000000, 0x210063128160084210000000000000000000) :=
  checkBlock 6 8 10 0x5acbd7b01414256c57c92b26b013b61e8ba2c49e0a1cacf314e129df202058b015eccc0f29582a02a787a5c0c538a5e0a28449e1a45542ed242a57c84ce63013b422e42a54561ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block471 : Impossible (0x8000001802002000800000000000000000, 0x2100631a8160084210000000000000000000) :=
  checkBlock 7 7 13 0xbd5c9c281629364ac2d1710b52870c54828c942e2eb5082c2e2ea54581c4b19a9a72b177170dae142d2a2624bb848a8384b58e879042a5486632ec2d2eb172bd44294a1c25712b53a5cbb14ad34a82ed225ccfc48a957a04b9c34d4aa2b2b7a81c2d3272b995a541732b4aaf44a972e500b9219be4f2b4a842ac5ca1943cae57a97040cad2a255215ea9616ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block472 : Impossible (0x1802002000800000000000000000, 0x2180631a8160084210000000000000000000) :=
  checkBlock 9 10 16 0x69af425d2a5d97b2705899576284bf628285da6d255a634c2966a0e2bb9398a49da65fb767224442ac4bd0c993b4cc586858a54205165d97ec5042d064ebd70be40bd908f2c526d024886d4a8e16790d0972ecdac507962b94a52f426c49d02a5314bd0651dd27339cab14b89128448a95a614f27a84bd075154ce48ac576dd7c8f91cab52944b54a5a992952fc96896b3d6212aa51bab17c83bac5ca9704d50a4aa7d425a94a10ea1255f272b4c415f21752a3856a0974a9ba770ea4292a6eb9562bb7a895324bf0a12e62672a42102b95f831ae66f150a18c8bd6e94a21abf3966e8504daf5624a840af47126c07681338f2b1294ee2044aac5721f2c91021029b6e8eebd2e410c0ca912198c71958ee950771baf9394ca136671dd7a122631dd2ab193a5c7c83c90a48be418d223b9c2974552a105939c408598be4e295082d3e4e72a457a4ad4a1e4770f93a89548c9c4ad3e0ee8749d137ca1542d303bc852a0f34f7c9c21230d2562aa55721dc4161a8539472897388973ba55621bb454c47924e910459947798858cc4916e9c42152a15d223cb4c12e8598a2ae15eaeddb0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block473 : Impossible (0x1a10002000800000000000000000, 0x210043128162084210000000000000000000) :=
  checkBlock 8 9 13 0x254f62548715248c35f2ed1c214b1d5485e9edda80c3c05d489428aa54117394abe454c75ea434f9242a12a44152242af41532d7c88a92e1c2792a5eb272f83d52e3d826a15f32748a55db0b10b52825e5b050a185bb52a24305042bb66b0b4f876bd4121209229576c2d52080a54798a91d829da89c9c13ef54a822cbe49d22484de49d3e9544ddb0b7cbac3ba7a2861289a1a0952a6270d76a0218a122955ec2429d2b0d1da4261a9cc4df2ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block474 : Impossible (0x1a00402000800000000000000000, 0x210043128172084210000000000000000000) :=
  checkBlock 9 8 16 0x1232701950a5492ae1978e15293b76be4244a576c3c4b870a95f20f920c4c08742cc4e20f67970a5470aa4a50e203ac9ccf4f4a9ba8ca2672a45db0b099a144b90548c2e02529f2122a50212971ecd29524617013e516217015a84122a7c9c43d879214e2952948283e627273881d49795c9c854aa45dae7028c350a808790e3155a94a0e73bc4dda10d3c8d66f21aed0979be2b2b1da52849dda5b1c4d61527121aed5dc4df2ef12e14a2a42167a916e84aa44a53dbb51d89a1212e9f8e32b82849be40916ebb4a0be67b13032a5448bb51d2d64f0d0f9389220e28525c91242ed09b38ad64f059d8a512ab916a7137421e9613b29b74a54292e912420852a64e165226f8689184be42569584b865e1233502a64277a3a2c26a912996add3e449d225a854c845ca44e14b82a63291173214250d6e974930f20e241429521d43e6572748bb44ad2208595ae491458dd5aa9616f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block475 : Impossible (0x1a00002000800000000000000000, 0x210043128172484210000000000000000000) :=
  checkBlock 9 9 17 0x374c30b44c44dcae111587a263943a9cb2101b47798c84ba3da5616ed12a42dca4e427c2cef6e87cb95c23d421add3e6268521689a543b86ea149585975daa9075c74a53a91d085c84ba7b0bae73d403c9be030d3a92aeb2960a1c412ae587c0422a5d10aa597a3a14b2b85bd42026f4f90b27d2a44d0f42d520da793d885aa54af770ad4216612e88b6e845a554a085abcba950879a45ac2e9f0d7582552f0b04fe3aa92556a4154af77087085d42c498429761aeb8294a1d7055aa544884bc2e02e573ae4458459a490a025a9ec5ca5d2a242610369bb2130a2d4a06e9d4c2a509cc06163489306f80c2cee09e45c2c7b037c9e167790a55d612786c04868b503bc9cba9743c184ea43c22e17212e926eb4a8484c29552c15ce06180c3410a6f85893c041266d379e61a691ba9081bdee1dc439bc9385a2731369411ee6f4290d374256ef3593105336c2d1d405ee8992a6f24e85a4cd2a91133dd0a1bb0b44c36c24ea29d26a10859b5528e87b845bde168a89b829b51d11622e16549de89b74c20a66d25410b20984da8b50a95f2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block476 : Impossible (0x20000001800802000800000000000000000, 0x210043128362084210000000000000000000) :=
  checkBlock 9 10 15 0x127022dc26d33e1a085c55ce8b5e857b9c04f5caec8b36b85cafb1525e81d67e939033542c6297a6ea4cc9578549c2e510d4084350257c9ce554b743684d1ca6d7080e33934a42dd5492ac55dbe407b7d9f22f10d173150755cb76173343d160da4aae422ab94087cc352a5098c42cda7c9baa9578713e4e1086c2d02216435ba67a04ea1ec286630b33d2a70ae4155ba21af94aac405536c345d6e9f6679f242cf92c52aa95dbb415261195da1531d629ba0a97cb9442c9ea3aa9255f2c5376720e772bed09414ba12731cd50b41433df285aa43e5054ab161aeb0636e8712963899437af4955481b52a509bc3786f45aa4792bd8a07ca2e6aa12c46ec9c5e9628504abe4b99f83e4aa6d215ba75aa5da0fb464d276d1c2e57a72c741731d72953311da7b0912a57af9708f91424b47cc9d2a282eb42893bad52ed1277cb1449ddabd086ae57a19c7c9846f3b486ae41a68e939dd52488102695e9734745b76163948eac46eae42c5ca9127e12aed1dae513f3b876a14c6dd33aa59ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block477 : Impossible (0x120000001800002000800000000000000000, 0x210043128362884210000000000000000000) :=
  checkBlock 9 10 16 0x1caeb075a2dbac92bc16add4baf40cf70a84bd729ba1bab12f4e10eb8e9ba815aaec428eb5c95e2bd7a2e45497add3ad763746eaf4eb1ba45dd6b92e8a3bbdc2ed1219a84b5c2b53745d9354b848c2dbabd77c242edda1b46498a5acfc3759224eed5c94a14e8b172bb6282ed8b1d1b4b95aa05d60af76c9d7b051057586d5c9c20dab97283bd0254b3cb11764b5de72b8433cda71072b84dab95a83bd02910eb12e0eb319b522e52a4bab92c4bb0b15d9726794ae1768488975cbb50501032f32aecda0caa71acbb4bb842d429d72e12a5162d55ea50af048a2dce76974b538c557afb040a955224458ae45ca9449d225c962dd5e824d7b1d0ed5c821572b15ea5c62842ae57aa5708ed1215c86d172ed2d4fb5ea9458877a04589233524c16a7777825ca934c866b47081459724880ad534731927335eb74eb858971211deb16eaa4e50dd2d885a0452e16a54b8e172852962dd54ad59ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block478 : Impossible (0x20020000001800002000800000000000000000, 0x310043128362884210000000000000000000) :=
  checkBlock 8 9 13 0x7142c102b54ab1417ab98795ea524ecf0e78a90d0489e64ec921ab94b97638419f415dc9c939c30f82bb42f62a0cf709db2d5d85dc2c4b576e184a1eef1ca2a439e1a970ef49abce15e93317a973850d127738bd9ca1aaf62909054cfdda8b17a62abd9211d70b1470af4e53b576f91ca49d0b76812a8b54a95c223b3f629f24eca0bb49685cd05da8ea5c2e4385732d76a9424d2af943d7a394282a976a1ab905b709ca86ad59ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block479 : Impossible (0x20000001800002000800800000000000000, 0x20310043128362884210000000000000000000) :=
  checkBlock 9 8 17 0x1bb335499c7b8e772a0a204778c2756ea5c162dd998589d423b3f32b94a577a0a10d94ac47b16226b0d9994b0b475ee1d43aa04a575ad4858859d4415f677975ba085858e4ef0ef1c974af769ca0f97db95c210a8107105586a05ba4abe4e10aa0fb3e482a1434284ba43b750a42cf924d2aed5483e5f6e5085868954b8f6ed1260c2934087104bc2dca57bbceadd58885b7421681828e254bace106ec2d628e85d70bbd6abb21a15ea9284a5215ba214a505754a2c52abdf20974a98c712a4474e2b522e54b75d608599e6f4b9170d0cf869c28ead4212855092e5894add7782a4f93391643a14751521d6a91d68b2e92e8684ba15c29576b241c2972bd0212eef3c8709450a5488b05dac50af92a4204b620485709520b15aa047ba14c69732845a14b50b5409ec0f2bb2bdde116ed39df71505da15167b95ef93882ece28b0795d864c2c42b8516f92bc7685aa042d6125785ac2deeb13187922a8105a96cca1f2492d55e7bac5de0414296ab170a5ca54a8439c44c4da1768b0d2f7116af38aa4a50ed5da3a05b99c2dee810815d95e0f93a924a94bac5babd085af52e1352d502e70578e3350a52d65a6ec2e2f0575887cd5273840b15e92a52c9d2e153173950d758869d4a90ba8692695395762545e84a98d2e4b5d65d4355f0b7685e852af5db413741db4154b3c0ed2f4b1a8b74b586a421c2972f4eb72c2deeb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block480 : Impossible (0x4000020000001800002000800000000000000000, 0x20310043128362884210000800000000000000) :=
  checkBlock 8 10 15 0x20a7ca5cf70ed5883e5da5aac5de0b17699efb54aec82897769f2122ed7b88a9f24896dde0f93ca2a8b244194b53d91609e2ca9cf29770af40f975a44972d64e0baed54845be5097784554e7b1da9770b243947daa4e15d842bb4f91f2a938592a10e53e5761eeb5057be64ec90977da0a3dcaf93af4c62ecb1057b9cb6bd0af5e94ac90f95d858b3d6a5283dd025b5e82bddafb3e59265778cf0b12ebb42957af7058aec8b9982454a42b24b10ef29af4cf9c9eef954b741275e98ce18283964eed0e52552e5299ee17bae45a895053c3d7a812841b5420875393c1056a5c942bb40bace18284092a97295ee3dc376727bc8439cda439927b8811b414a6d739ba64ce445bdca6a1082a54a1368795eb85f2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block481 : Impossible (0x20000001800002000800000000000000000, 0x4020310043128362884210000800000000000000) :=
  checkBlock 9 9 16 0x21552bb3240d6812c59e64ad43850a384f61e481214a94baf438410b729b5c22e8eaed5d83848b42bb592a1058902975a8205f22149176962a92d57612152922630459d52252bbc22d0aa96484bbecf70589752e0813498dee5dc2c1b5024243b592af3941b616f748bbc3dcd205d86c2ced489f258aa57a042a2cf93188b54b24174aa1da5d54aed42dd05dbb48b8b89abec12e58975bb0b04bbde16ed02ba85dae1728e10a5859eeed5480ed3197616972bcf71ca1b43ddba8176aa41b5dae15eae4429521de3bd2a54c34408d248b752e2a484bbc1cf0d40bac14a9794bdd6a1cb2d1f20e31785838975de72885b95c2ed0970aadd39502087bbcbe3d92eed4aac4175ba02aa05f6dd162e56780ab0d4088158b74e57c9c2a9058a530d424e167ad57608b77a542bdde549f221a42dde910f930aa516dd10b3bce142bb5924cc2965b0b0ed96b8470aa40e753a16812c4c6162a71630b778e54252d708e554a5c25e1a1528b6e870a4ca97c817e1671385da7283d92e7cc342061670c24e577aec37472aa5f6205da24efb2d485c24e510258bb5deaf0b1778b108142bbc717684bbb4f9708394fb31a5cf90813494add85bdd7a65 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block482 : Impossible (0x201800002002800000000000000000, 0x230043128362084210000000000000000000) :=
  checkBlock 7 7 13 0x1ea714aa141ea95769ba57aa418c2064e85a560a529ca1eeed21695578a514aed54ae40daf93252a1f253578dd0e543be552c50205f3050ed315025d0ef7c81dcba618598a955081e58a76a04e5050c141de16ed2a98a955c872be49510a42c6ea050e4abb552bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block483 : Impossible (0x201800002000820000000000000000, 0x230043128362084212000000000000000000) :=
  checkBlock 9 9 16 0xc909522e6acf9bbec3ed760b990bed9e454dd3b59227c214a6b92d4bb1162d57664c64254ae3db160b170b9063549724fafccf0f5375925d98aef9d8950957ab242bd424a89564972ed1ea16a6125485375920d2616289cbb50d03769e614594c37643195c8b9314b51ea955dc162f0b0bf4f91d18ae78081928576a54185925d98af982882ae45ab3cbb7d862b961e3b476be4a92d42e6424a96ae505d629726e9928b0ed5c9929f05cad60a0c5369ba8b27d0f3b6421db2172c641deb56787cc149564bd4242c53b52a08b6ec857209590bb4f954afe174304fb9e02314c97c8f912acf232e77d8b90ed5c8a52056acf3e5ee3241bac9508af6294a232815c86eb24c52ee4f2111962a1c09ee75c96a2a5922d4c932876b24bb7aa541550252812253465caed2957262bdc27d923744c4dd86bb572374324e240a42ed54afe1733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block484 : Impossible (0x201800002000800002000000000000, 0x230043128362084212020000000000000000) :=
  checkBlock 9 9 18 0x94a04a5020c5d0252c14415012ea5408cbedce8ba1681294ed2e82bdda5a9dd2a076b3cdd8bc6427e323bc9c49d3e0ed4593caf1de2e86c2e0ab904094b218287c90c578b91715e0532ea2d424b8f945d4a5ac149585b140ba855090b425ba528859758a18b0f42c2185d4895e4756a244a5102b510b2e9841baa585a1517171ea858a562be41424f2450a9f8284b5f24893e6f2168b2121dc969c48120ad44f87aaa48207154c5c22deb0b48bb52ac921642c4360a7cb14c94a87cc2c3e616c55082ec2c3e616a12e55e32482876a7d36a1042e430d829cab942887c74879f6ed0f993b3c21a3155f399b84393c2d52bf20a20aa53b5f612f6e94a76c66160a58597424542f93bca927c87a0a21ef52165d4593e95648e741432642829054dc2d8a0a547602cf10b64a5442617055a81f2c532672950c94a9da1f30b62a84216a187abc1bb0542ced12764a7e42474ed72a14878f933df6045a161eed3e616a95fd0c84884ad59e6286eb9c09f50bedda85b24c590819f1564972fb434324e73b896b25eb0b4a864c042e5ce6484fa84b919ea976bec9790d5783253f21434b9428f50219b64eed54c2d7e2148e84f2328525616a902bca95fc3616b91ca12b0d42d523b5725281f72f94a04a55ab3cc53e5ef33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block485 : Impossible (0x201800002000800000000000000000, 0x230043128362084212020002000000000000) :=
  checkBlock 9 10 16 0xc573c0421a4da158af90b50ed5c96b0d679f2f705f992ed2b8ed7c876afcb973bec21acf5a9da314c91725aa7c76992a90ed5c98ae58c84b5f2c97a8b90c227c95508852842e9c4174e2439b552ed314174754595e48b257e324f90a95f992ed11d72ad4314c997864bd52a1db215fa2c1ba76d3d7264876c857e9fa180e2dd36aa452b14cf1024fb24b54dc2c284c55f8f20f31d0f2f9808a514ac5828ef10597aece70ed908f98297ecf7d8a925f050bb549caed18ae787852b246eae42e8174dda7c154a5cb14285da52809745a969f0562be4242ed2a86eb2476afcc5459f2a92d41daa19088ea04ed3cb9406ecbcbac92edeaef85873c04434f2f9076ae4a52d632869f2324cf4d843be52f54bec5c850972bf152b5679f2f70dd768c9315f22d4485ceb926c7cb15ca0c927a040dabf769f25510ee51f276bdd523947290ab9324a51cab51ca7cb147c9da6e88772840afccf2d4c57baa4ee0815ab3c97b247c992408c9979eec50ed5c942628649da8531552bf45c2e6653 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block486 : Impossible (0x20001800002002800000000000000000, 0x230043328362084210000000000000000000) :=
  checkBlock 8 8 13 0x14ae10a976b24385020e3174383b6665d5492a3caf433cdd5c9620638ca942961677b757a1dacf3742961670af4b154bdc294756485fa55720e14a99ca51e42c536778f3151020bb31294e114af736aa57aaf05fb85ca1de5d6e8e54141b4baed4a82fdda81394e15c838bb42141c50aed8a842caa21686984e2ed7ca54dd5883e5ca162713d5da851da1dcf54385558b744356242c3bac4b93d5da95548b112f42d020ca7925562ef0f93c8da10d42c847ca541950ab1769ba7106ecbe2e1bb218588ca14e54387158aa442cda24f0b7cb857abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block487 : Impossible (0x20001800002000820000000000000000, 0x230043328362084212000000000000000000) :=
  checkBlock 8 8 16 0x1212160a590c65da215c2bd04099c33a156a48876aa4e514a67c6572f7070a14e210b82b74e110b7bbb433dee82c65723b4255da86854c85ba654646e854c8442dea9576ccd92232712a427c54be50b06ea16168c94ae79092b3321612319769c30f5ea2c709521eee541436bb6324a845632e70489ae7a43471029c54ba9158bbc1630b278d6e10ed386422448158aa57a17add17a93b84484d61db2185a4eef0d60659e9ad7a1a54aa964abc1daa12f6165484252785b74e12d4bd82842dbabd1ba75214a9588b50ed0716ec2cf92a57a5ac8505070b961a768384f25f5e854a44696eac4ca1f2a10679da65122dd5886ec5cf95ebbc1ba5aaf62e0877cc5ddaa919ee19e85897a5ac542056acf8c8217172ea2ce507cbb616950e570ad42d52ab10f94388bbe4d2384b558aa5eabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block488 : Impossible (0x20001800002000800002000000000000, 0x230043328362084212020000000000000000) :=
  checkBlock 9 9 16 0xa50a952a5452826dc271908a54aaf4768715e9921b552bf00ce532950a06729c355221252a6d6add5e8a92166e86ec2d52b92c48c848b74a542848b74a554af5da2142d48585a5412998ac61a76aa454a1a0a5abad6167699d9ef70e154870a330525572032b755270a3321648e11ba2e92a85232a95e854af45490aed5f8dd385051ba76ae4708508413852b21769bac91219584ac265ebd0866782853f1703dc5d2a42b3ddabfa183da165d22e8587ac55da86a542164214e85975da10a549749570af48584a9ec76c2d42454855e952bf879ee0f7859ce81102a506ea1b297b83961686bdddab91ba7c81ce4f4092b218a9ee1c4289a4b914a6ebdc5d1f295429213dc5290b7bbb4f954af415265174a56e88590b435f21f31567bb52ac9085ae5da2e57a0255525576c2ce78a864bd42153eed67afe668b07bc151510b99c352a1364347c9d6664321af76e8952a47bc2ce704ce1a71204867bac4829c20f540ccd627392c1bb2199a956a414116a585aa4e510b7b9337384accddb2b0ed5486d3b5cb195c8a70a72332170a0b2f032b854e16ab185c3c49d0f709ce82a420b590c0470a56160ba2e54a7b08c9edc273a054f433dc05d40cbc96ac40659dc351997bde163dc2328521842a44b97bac4f9769274645c85cc25624a9230b13584a16b573ccd7a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block489 : Impossible (0x20001800002000800000000000000000, 0x230043328362084212020002000000000000) :=
  checkBlock 9 8 17 0xbd10a17abf85bb42957a12b5cc2cb10374e2852b8dd85af5da216b5086a04a585a541be1a76aa59ef7073905025287acad6209585a04a95c81adf29b0f787c2ce75ea5c3b5ca122bd4d9921ce76ae4b50769ef0b54af50212b0b3e4648e75a952bd38abc769ce0977bae476b24648b976afc978977b97ebd03690af75c97e558582d502cf172ed3e41f2ed4a97ec91ba46448afe2a0824f42af4e206eb249f0b3e41925e8dd3b4bf2e8c92f5024f858bd7c9c40a17694ab91da6eb26167c9bd528b052b84ae2fc38602bd85807b1d5025d5a8a95fb3c0b997b84ae1dab91c222a70c6642bd0b98a8b95e9eabf85c3d1610597962b50e5708e154ae405cb86430b87af52e117648bd4d9277095d5e0f942bb4b52f4dd1ea769ca7c8dd0dd85b94f95896a55058c85baef0a13b8e5162dd0dd2eaf4d20bf50bb4e537502a910b4085d0dae50a936bb50a0da7905c9b50a1726d3c9742e59e815a84be32655eb8576116e717e3756252bb4f90dd10ab9172b54082c5ba76aedf2172750817bad4f529516076ae4ea8b4f884a4422dcf210ed4b9bab11479789f1ddbaf72fd7a1eeb519e768ed45ae42e5dabf1f21f26eb95625faecab0b04fa857e2bd925296a3b485bdcaf0a53487bc2d0258a5d7a9b02056af786a2a0f794b74072aecca816e90ab12946eb242c442848bdcbb22cb940c35ba72af6162bc1630b6e9cabb33c244b16eaf5f20b90e535a44ba52af442d761bab95e97e6d08b648f76e94a2edf222d3e3dd628576aa66653 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block490 : Impossible (0x1800202000800000000000000000, 0x230063328362084210000000000000000000) :=
  checkBlock 9 8 16 0xa9708e12a48aa4d33768b516ab11f2c50cf84822eed4acb5f29377cac0a96ebd4484ea348dd5f8dd2f563350bd07521562f52a5ca1c32b3d40b3157aac5de5d29a678e5212dd2c5f22432b77a040ba54905426e8dd82972484f90816eaa41430f8bae57e0f2bd2143e50a455ba8158bb41521ca811d562dd7c81ba5d2d5ca21552b12fdea46436810a5540b755250afc2f4f2152853785ea5cf90aadd2a502b176ccca633c1b454962dd0dd50b14bd298245bab1254bd3284250293b757ef9040b14f2375620e56eac42c4a6bd3288a9e44557a6eac632ef08bc3cf60ce957c90508590a84a92e4122dd5eac4a612b31384254f6778958a9f2245bab1328bd0bd58c542e69e8eb76320c29500eb0d2ab75020c26d0f27b4aae42c52a01361a55409b5baa95fbb40cf8297516779ca08b1cbb52a1da95127349c2bf548175dee15a8769e44285d70b941752233a543b50a5a848995baa958bd5063d45892aef0a9708ed5e9b4255625484aac5de5e8969742327190af44aae4254bea1071428711952a5c8952fac5db1502c4aa812f490962a9769ca1625e9ea5d77b74204ed385420e53b9ea873b5522040ab2d76a5485588588f253162548e2ed5ebe5270b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block491 : Impossible (0x1800002002800000000000000000, 0x230063328362284210000000000000000000) :=
  checkBlock 7 7 14 0xbd02557eed5898a3b57b152e4a50ed5e94a6299c5e855769ea314bd7284abb476af4c533aa43744ad4aa91e5722c43b4c677b74a51ba294b976aa57af708aae52a3857a6294a12ab93243bcf23a90220552bd295daaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block492 : Impossible (0x1800002000820000000000000000, 0x230063328362284212000000000000000000) :=
  checkBlock 8 10 17 0xe11cec52c4b5091828a5254bf769cabd14a6e83694d8a1726d0ed6eaa57e0f558b3dde2d45ab14a90dd54ae41baa93164e5cafd3e2fc18aa95fb74a50dd5f8950dd54afcb59398cce3940c64f54b14b100289024f36955daa9245babf2d45f8b14f8e5488e54642a98c7aa7ca55ab3e66f71f2294295baf90412957aed909ea1f2e51925e9943b592f54a854bd412b152a898c343aaf572ed5f8ef3d42e445d72bf769eb1508294dce0c58292ae75e96a25572a58783761ab911d5c96a52b3cf9315ee8b0ed64816a7127b8458aa57a3b43b562548ed5296abd328bd2e417b2176c543b60a7ba96320a58bad4ed7a80e162974da7ca5473af4081368eab95e8754abb57eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block493 : Impossible (0x1800002000800002000000000000, 0x230063328362284212020000000000000000) :=
  checkBlock 9 9 16 0x12a4376cac77042a6ddac909b3389b5aa0abd04aae4b5738729bab17cb3c1168ebd4385dabd3154a2544abb50110190962091769df2b4aaf477a0ac54b97e09545bd45888b4abb425dce77b141cb21414a612aa5455dabd064c5d160bd338553d55245c55dabf0ef40a0a0975892af564877a0272a5c64a6ca55ead6870f070b15de21ac52fdf22848692abd24eb90509ecf993952bf1053a92a3e57e52985da17ef52625292eed3e5161732b10943d62ef29452bd56a20ae7052c858aef20a4a962243195e8752f4162952f62b0f5fbb4415da779ea0815ebb57e17a254a15fbb429592f52e862bbced3d4255dabf70a2c205ce0e162a544557ab1779ea3d54ab5a1abcf711d1319097ebd7385ea2c25ab14bb75f225416b2d4aac44f96a0974aad49f589bac91babf7a82851657a5425d6245819e4e914a95ec92625285ca2caf4a84090a972bd62bd1425e8a912a254bd5ca2c9b0b95e84a9861aaf8a820552556eafdda12eed21add394a510d4d84f6eb14b50a102050a4f0e240a6cb954962dd76afc1630f9a845887a556b09408a3abdda136917c817e8525c25e3272aa4a68105492e53409dab91095a8475524f409da9b033a149729916916e890ad48b52af40cadd54848b75720bf86a5a9515242b94378c254b756252894a042570d4b90d5486ec9caab1152a55ab3def33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block494 : Impossible (0x1800002000800000000000000000, 0x230063328362284212020002000000000000) :=
  checkBlock 9 10 17 0x90af4135909cb4f5eb9cf51ba0eea55e82060a6d1dc7962be4375eaef03862aa176877952f50a190bb5921c2e520a5fbb572102e73bd8a12f2ea5c2e4214d2a5909224085ca1462a029782b9c152bf5cbb4ef5ec3c204a5040a2e425faf5ce2bcbd040a6cbd22d2edd7c84a8955897ecf13e14b1d549f22a49f6eb25ea09ca2c972a52b2b464152b1428ea03e6569793a452ac909764a1e09e8b2a49709b649bb2739642438b9065408f24da5ca9152af58af426d425e8bd0715ca4250a2c3aabe2a2a5babf768dd04e52aa5959caed1720e2a92448b6eafcb5050cac52a6cda27dbac51ba095488795ca5c43e5690a949f0a55492e42852aa4972149e2153edd7690d06b5293e58b74e55a8b914a1b4716ec645cafc5292f2b45af4102dd295721ba912a4205ca2548137cac9f588172dd40c64a53d40954b952b1474822a94b2b5ab3dee17eed39c76b94325ea294102c52f5baf90a95ebb64217aed3d45e98af93c8cf1155c88154942ed4057e8b0a50695c902bd9082959262c84b17c829552c97a8b1033a0479588eebd2e5da9700c2554093c27d22b16e8040aa4daed86b74e55c96a2140332a8d636d84a126d0237aa58a05aa061a62840b14ee21a813b5727ca5c162692e6421da85109214ea9f22d2217eb910a77172c51193b9ca22d228e83b9746d5caa49b40b757a08b40aa48eae45483d53f3742ac421562162f5152dd2e502b567bdca733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block495 : Impossible (0x8001802802000000000000000000000, 0x10043128160084210800000000000000000) :=
  checkBlock 8 8 15 0x216a941bd47aa3ae54340eeb17a8e13fd8a1257098b213d50d4a89512a2268d62b950d989ec7f837a2e3a27c4daf439bee0a0bd8c9cae12424853a5c8b972c14415228ec369a4d40c57f9e63ae54366289026dc24d7a8648811c41fe7327a85ea6d4f84ec140c550a7c9b8e92a4753af590826e4b191253d89b44c157a12a6f09d8799c9285e9ed364744ebd52523aff415061eae14152a4f041aa5ea1eaff629054a91277041bd5fe829364a9129f72c8c235420e12752afb9083bac44855258c745c89558c161a26c38512a92c420ae1589529572b3c7a819240aa5eb0f0bd4d839ac48154c363a075418ce9d1124aaf4408a12c4ee64bd6160d29d0ea3dac4bd01de6a55509741d4e21dc3a9cc7b5092226acf58838c64955ec8c285ea38b260ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block496 : Impossible (0x8001802003000000000000000000000, 0x10043128160884210800000000000000000) :=
  checkBlock 8 9 17 0x112bd0e144a4a0b332a2d7213f23224b38cb940eecf5082892a8903bb3e3aa12964219e9509f043a461eb311320936cf9aa84e59282084fa4646890245426721e1eb3021cf4dea58cbb427dda02799d3a832849b0469364f8e895043a6c9a286424f9188326c26c9ae1639b476890bb40a2834598ee137a244583b49ec74d8106631d41a944181054a408ea58c7492bb4ce0ed4d92a649350eb3878e1166772348c82054a4f27d3a27cee2951b35027566b1386464494ae5858c904a9424f319370f0909b43aa7c9b23091c85da891ca9093539506a57fbd42d562136752c63a1bc42e9abd17a254bd9093e46522ed448b10b1879031d2320e26721e1eed5987311d37a2cb327c44c3cfb0de225165993e2548926e1e205217dbb59f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block497 : Impossible (0x8001802002000000008000000000000, 0x10043128160885210800000000000000000) :=
  checkBlock 8 10 15 0x70a1731142a51ca26b190a563966f5858f5142539ec29d421dd72a5122508a54e8a722d7a1624d7aace0a0a737cdc29e0a7b08b8288b2e902b386cbc7a8f54d94e20c4d98a1069d314b970b941c2a17a820dc2f54e992c798808d58a0deae5142c79188d0269bd425c885bd5ca8302cb1dea9b52886841bd4ed5098c50818d062862653d4e6a52c643b5424d632163497a85297b1972c2c829053d6463d54a0f55aa1dda9b59c3c52841a94f5509722957a0b13d94b1902369f0f326621354af56391d0989630f4193662bd5132e5caff10b8287786832a741553a0ee6376a84b903ac14e30d599cacf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block498 : Impossible (0x8001802002000000000010000000000, 0x10043128160885210800008000000000000) :=
  checkBlock 8 10 14 0x48c6284fb157a63c7443c5994abd8c859c6442ce198820cee538dea58ca240ee83858e26784dc3d0b59a8642ed0e1878e14f89b0b13bc2d661214dc745893a50b844653a5894a64bfcfb11a58c2d8ef50b35e84fb8485a942169d3fd0653ac5ea21643e32a50ed8caf41173127d194eb851208391c7470c6453a748908ea0e4620d129f62b9413ebd599126786f27c42cde2f53e2cc9b2c59e62cdc4d840a6d7a4e96262c3e3a24f1f1670f09b4eb3ddb0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block499 : Impossible (0x8001802002000000000000000000000, 0x10043128160885210800008010000000000) :=
  checkBlock 9 9 15 0x14270bd482b3c3852a20a0e182bd4b537a2c829057aa7d12112635284fc149289b50bb59f21242173054483bae54abd053c761e64814f0f92cd427a8787c85da038a7cc7350a17ac2e0ab30a51c2b90ff5e93ac5052cc51227c7faf48d2058a58c75ca19f0f09a9371d98a2413736cc61619f3107785c95661671342d0f90a85da0c9318ee9f31c70962e50c510246a7cb191992ff13a26c8914ea52c5ca2344d9ec50a242249aa56389b1428729d670f7a82cd3a46a8470ae4598b35a8b35e852b1c9f1da1dd4ab3508bd5cc94224c94f81dd42a56381373592a8566f582845cc49f13eb32c4469da5886f44885a7d6622d9f372622053614e815999e136cf2cddb0f05e9c5120b57697a7117a9159838a74b967c161a0b104dc3d664fa864aed16a0c6bd2cd1242c33d1a90a7c4f5da4eacc1d5660ee8d52b1d42484bd5cc14050c14c99aa253e52850a2429d0250a958e2c44d5429b077409430b59bd42c5ea0bd90c7426e430524512102710bd40a6c27d6b0b05e96335879215abb413eb5389225cc15661129d2349b2c4b967c344b59 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block500 : Impossible (0x84001802002000000000000000000000, 0x1004b128160084210800000000000000000) :=
  checkBlock 8 9 14 0x52c2c952d452aa4c50c94f89f11a4eb1c314838e94ee53c8a93257e510794493a2d49b2a49576a0a1444d9528329d4b21064afd52192952fd0517e8d36845a7cc72a413f317693a954481de569512ac76e9c40ee9f13e9b269ba09f91a74a553816d524e934dd3257e193154aa04113052fd3e4a8f65283da547137656224a511252845a349b6ecad8e2fc5f92b314162e29c176833a94f1d09d44c14466624d95227ca991bb453a9642a101073146b9419d0620d3a8aaa4a2063a9d0203bc8e3a4d72a34f6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block501 : Impossible (0x4001802002000000000000000000000, 0x100cb128160084210800000000000000000) :=
  checkBlock 9 9 17 0x70ad4538e14aac42062ea112a1c2a12a4de53a2406d53a366a10e4a97e6d64821cdea9274c514e284f68d0c746ac40c71750952c98e843a6c8328413552952fc4d63e7b1920ca951e4c9284de8970cc4384a9338955d869a054e2740e15fc34a2a92541b464afd524a9ca9b0314a28186a9c9e18aa7163338bc8c0a990934de0c729c9542082b1e4a4f4d850c8426e42e50cea94181e4818eb94224de3db1d4ea5041ac49502850f1d3b64a4aa6d190c9439da4084d5f839a5562a99980dea131cd45881ccc7350b141850c852aa93790eed8f94eb30385529b1baa143826aa57e8296245c70b1c9f059cd54252c140de835986f50ac44341070f9aaccce1669d28516bf1a85aa044bd16a52c4388bb508a944962528a90eaa120441ac56735232225ba34d058fb1c295ba4157e4fc5c1c4815a8810da7138444a5445afd5258c34ee2c418b0d97822dc2675fc541c58a142ed3a9b420c9ea50a52fe2edd4684fa6c952460f29b20d8a5489d4ab84275060a926a5499e1e8321e9559ac5cb0b03bcbc82afeb61da8153876aa421ae162917509ba4acbc435c282821b4791b84ee07b589428d2542c646a98bafd0f2463b43852a3895cda9f16213eed8c98aa7398448956490e9f294b113f050573794e1526d4fbb58e142ed0b12962e76c3d76fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block502 : Impossible (0x80401802002000000000000000000000, 0x1004f128160084210800000000000000000) :=
  checkBlock 7 9 14 0x48552699bc0bb2154a2c5a882b1d3643da62c55295053c1469a253e2255226c91845975120fb44c9a6f1dd9e4aaa642a103ba2e262f4295cad342c9b3c839d17215096210b36cd4e50f699a1653c252a33cc44482254b4789895844af4b12958e4127d4e162a90bb29e7ebd20a58b1c1eca550814a6f4598e5144c85071913625709465055e853c158edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block503 : Impossible (0x401802002000000000000000000000, 0x100cf128160084210800000000000000000) :=
  checkBlock 9 10 17 0xb38ccd450870a54f6435664648d6ea2c1bb4345c7c374cecf0a75e82c4c6b35089b34d2a053af66a650a75e9ca890b141a269a87353ace3214f3f224b333c1669d8987b0e2b35899c52d3a58c752386c3c2866a284dd8c841a2e1a0a7484e6bd4348b8f853a3426d2a4194e7b27e8987844e1a9d2859ee70a1174e12b85999d4e2243887769af4b38f9760ee50cfc4aaed9e1665ea444d8b15399e95033cce6359a84122bd3699e033cc7354894a4dacd421ec38542cf48cb321d2b2511219e9d254bd3882559e71708892cd222cc2f4b1389a6a726ccf0d8781c57a8325436a9c1bb214a9255e838962776988c9dd171f1099e84dc349529cf6435122854b0f08d458224e7214a90d72b3dcf052323ba4a1524d8689d21a89255ca4c412b411430592a32b306f8c88ca6c8b6382856652c9422d07190a528b74ef2105497495448638ee6322d670d8f848cd40b131a84953966a90acca50e552883142b13948759c661e26c9504daa61a24b215087726d2a6d24203741a2e32869524aa24464779a9ca8692ab34fc2c122bd418ee2f54e22aa137829e1a509eca58781de26a967848542a91e41c54f0f0389dcae53a7c4f92a2556a25552cf39821a712b9bc4d92a464a944a7d0f037a247b2961e2253ea7638a108736c3c9501764277898434e218d52774ab3d76fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block504 : Impossible (0x20001802002000000000000000000000, 0x1004f528160084210800000000000000000) :=
  checkBlock 8 10 16 0x1ec7720c434bd3dcbca505c9d57aff04dc94715ea1abf14220aa13bb3c0639a95d7a67a0a54b848690d0c527b9cff0a746830a9d3648c157add02fe4a6520eb61c29d13548dc282a6ca52b862c3c2358a4dbfc4dc154ee50635897a4685fc55522a414ebd90a2ac5255fe21a5cac4918291705ea5612ff33c14f2f9399e284cf46c15ba0953d94e29dba4f0e58a8dd3954e33bfc0ef0943415d2b15a3afc0719ac152a1627117e8d8682fd3a4ac3552cf738a12e4952328719c284e24a9dc15e0a2324d494b972827c8e1a494b903ba2612955eafd0f27c24a958289d12543d7e9586b3dc2730893191a1630d2560a136897f86489b82bfc6f6eb1c37846a9c6f7f80a133a2f2797c1446b3cc56e8828bd448c56e8dd529dc2850620a7353bfc3384356282a54a5234eecf21dce10d62a1e67a3489285c2bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block505 : Impossible (0x1802002000000000000000000000, 0x1006f528160084210800000000000000000) :=
  checkBlock 9 9 16 0x46a850d9f9b45e81a69534c3d4e8907121ae1399164db3c34d2a10e5f91a7b33cdd10e5faf5229083b97e955085cc34172bf95a1a9510d4eb95c25d1420bf90a545faf64a17eb1868a12562a0cabd2d429cd2950709dd2a46ae43852aa112a394955c8309225526d7abf3d84ac7c1cce24d9a6a7116bf4488d08d4e96a8b24a1dd76539161c2735fa54e567cd43751a46429c9b30922dd2e5ca34c4db74912e57aa5013b1945c1642224294cf132c4952fd5208b5da0c9b2e40958acd49e95afc26dba44858c54dda38316631599862a34dd12127a2cd38f9dc414e6a75e85ea6c29e1e3cb142e54a6e8b93745c9ba8b5e89558c541858a136830a787b1448ae4dd0b987afd7a34d63090295125c94f2f2e852a241ecce53b14f2374b95f9631d048c157213abf4681d4cedd2553614ab9548224f24e97f310674ec248109d3d9132162cac13ac52e41166f5498a89989622a4d31a6b93742548969848a24ea11a54cc5165b8a88909558b4c8d8284a912c590c4dcaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block506 : Impossible (0x1814002000000000000000000000, 0x10043128162084210800000000000000000) :=
  checkBlock 8 8 15 0x7b278dd7b9f72150a2c0f29b90a547b87fbedbaa904abfc4bcf6e17d8404c29b136957588b255eebd142117759176e8f6a14582d537214a88b03765eeb91becff11d80bdc50916f55481172f3d89b22dbafb1164abdc4a8496470908793e47014dbad7a1ba9d039a2ccaa1255de870f77d9c206991bed520693080c3239fa6c9584bacf71011014d9ec8775839a6dc27fbed7a8b82861280bacf51f7170a97a8690dc7975c2c25efb4ab8516bf03d9128b7d880a8414df6871237da2ebf7a839a0cf522469a5487778831df1d16a20df67fbd47ac05ee9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block507 : Impossible (0x11804002000000000000000000000, 0x10043128172084210800000000000000000) :=
  checkBlock 8 9 16 0x1430f06391831d7f23509314fbdcef1498697a131728e75ec55217f8e50898793f1d7b83ca549f0955ebde4a6110d91a2a202e527c4666a8aaf5fe2ec1431539977353fddf090573b82b9dd7e7790108d3bafcef7b872a1a8d5d850a6c8702fcd2bd4d9425d9190ef2fce70d46c8c9f3684320c4f8a67348c4065e24b011365092abf91bdcf64644650d739cc2557a86afc9f2ed12fb1de7382543bbbcba18e5d5fa846503bbbcba438610e6815fa34da1947aa84508ee44dde0e68d2857e5d039a7cf739cef50a04f61ce4b1065d0ef2eb1c3edee9f0952eafd128b0f73b8359dcda3fd2a4d81b4e273031cc4daf72553eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block508 : Impossible (0x1804402000000000000000000000, 0x10043138172084210800000000000000000) :=
  checkBlock 8 9 15 0x1232342fd161728348e42455212fe0208145cfdbafb13527b0f4be6286829e464f7dbac4387da1c53a0dd614e835d8439ac849e44aaeda6ef13e13f2542646425ba095929848f9028b0254c73598a0226b2f26b0f90c2409b9298646459020c248e427984afdd624648d3ee537448490c36666105fc3512435d66ea2dee0ee9503c9ef234e94c1e4bb29c5c319770977c2c84a0247431dbaa77b89a85ca3b2380a631512f7d861405a709778919ba3762e5384cca79d9862a2343491b0f27e133101cd3a898e94e8593f2110e106bf8b846c3d4e42c91a7cb990a1217e9f0bf2890e6ea362b0172bfc4a8131309ada71722ea78684fb94465ba4c62aa77f9d6026ccf3f2268922eeb374b990b9409f44cd6a290c340bf27cc28ba0c55f6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block509 : Impossible (0x1804002000000000000000000000, 0x10043138172484210800000000000000000) :=
  checkBlock 8 8 15 0x13e274b97da2629c3ecf69d7ac841733d77c5429c4493aef3de6a13ef55484f89f30cc5ca31c0ef09779ea1413d9bb171de6ec25caa12a434c5abde0242461729ea9f3a81cd4e5ac041cd4ef522e10e9f779cb15048d4f013953a3dd6a34c7285d398cea7509ec10ea750b75031d0677a85a8b57b9a6f54f8f706b53bd58e21c69ad4fb0ef4111550869cc4a19ac24f5404a0869ad6460ef0918ea73d850c24a76ec75de1ba6129c07328a1d430906980830a1d43152829889593661284bf849eb351de186621cc44ca6875094e1df0929cf61d47b84393e6261109439ee53a84816ec75ca8d05dbec4ebac464d3150955fa5e4fa26455df0d027d6aff11944e8a34bee2a1a634c772d4a3312a21acbf44d02fb86a366a0dd4088bb4c8998a430d014e5d5acd662263153741ba7340a9dcaff3ae3ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block510 : Impossible (0x1800822000000000000000000000, 0x10043128166084210800000000000000000) :=
  checkBlock 8 9 15 0x4142864a11d91a6ca11528b425928b82a61ab14bc2453643849e6a9d284df2514204a9566b2358993090814e95250a2c1425322cde2848cac47909b2863ac992835a1c7b029a756264952509be2ec785bd48090d8582c4713b9369d2f4a11361429f9ac8c1424d9a9ba0b186c149f938a10e250a74dd3b86eaf4c30b23a48dca6e81de164d8e29d82b3e4a071174c967aa40a12048a9d8cc140e277284814e854b759212b0d3757a05d829029d374c967c2d16f71017a9ee849094057a43413e83464def50a192837a549b106916eb243b8dd4584ac948b08322cd2c92060212a6ea042564a6ec853584af6160914daf41a4e21c5029d05d13f8ea053aa113a282509564e8c8374aa9d0811a53a23a5550c96166f0694764a3de321a417a713ba74813242049aa185a2c4d477a38324e7474da3217a7785c260aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block511 : Impossible (0x1800802000020000000000000000, 0x100431281660a4210800000000000000000) :=
  checkBlock 9 10 16 0xb91099aaf48d13641406992c8d7a459530f70a2e0bd90b849b2a4879bb13045ae44f91abd70937017fb9421a955d87745892a1a4a9b45e9ec2f516899a845af42f64a91384ba05ec84e539c24bb098b955204f39a25195e9ba8b7fb9c0dd3ac8eaa04dcc69ea6a8f2392916085cce42dd0a99189b85af5924d44d64b231ba2470f4dcc91214a972795ec2c5c8e558813d2b3513e9b11a8b5eb9e120715e9164f8611095ea7d374709e4589b4fb9c0c2185364faf49d2564a24a9f162e5048c9536bd8495c2764a1dcb99082360248ae4b186824646648e25c89d3b8324c29b4fc94a38ba4f93773a2d7b0b82bac5899286844a544f92a4eb943258e72848b2552dd1d648c8eb85ca1fe85b25bb333787b0589dd2a2c53e2c58f05020c152a5ca3ae192837552e511223573050b972b844e885a0b216eb2516f711d13e235bb053884f9bc8b37445a3436826a7c95378e54591ae1548235c2e5117868734e91aa9092c2dee9f12a23b177fc542561a12a5d7091a7b0754fbad620eb92a129f22c1bd522a51717054c5dfe45b1d92f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block512 : Impossible (0x20001800802000000200000000000000, 0x100431281660a4210820000000000000000) :=
  checkBlock 9 9 15 0xb17589512ab1235ce1133348c7388b5c962cf70c345088b38a7a8686494227d2b378c9459b44481bd63474bd9f0d7093602b9b53ea143486ae51a08b7b9a44d8e2213251370d73b3c2061a1ef19235164fbad3b0509f0e28d918f62342a47b91cd56226c8d08d589ec484ca0e29f4356250bae0a23458a470d7081425736a7c4567a12aa936c5d92f522603dc549a5da849d3d51a44c9558822aa14697335115898a94a972b173811319809a48112ab10b19e93a02b93c8b269ec7bbad1aa111986ae60a20a951761bcae255eaa10a136ae42674d979251de470d0f5588409ec6d50a35c2e501a602488951c66a93c8e0a22422c91a6c8d829522a5ff01152b9728714049527c49d353891a0e2809153612a38cd5277bc15d60e2b10b99a858c8e4a6d1364d5232c52a7b05cc65099aa0212f459be1a89708329131322a2249ac55058c9c420a7126dd6415129526a1c5d63d92a44ae5cebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block513 : Impossible (0x1800802000000200000000000000, 0x100631281660a4210820000000000000000) :=
  checkBlock 9 10 16 0xf501ee1ee58082861ee57ab844d838bdd7b051cacf0715eb9c10305759ba06d72b8542739dc050a6c719ac8c4eb3dee9f19e404dd101374d6a97f80d66d54b247b1354086d4f838a024e9ba534686e9ac9554bfdea21acf454509741adba13a712359e8173c5c4aa020bd91b84cf05eb86026ebfd1372891c15ea24a9f0776e99f210dd5e97250b94143354f97a729baff45dce4344daf42851a2359e232e5828815e9dc16271254a1a184aaf4a14da7dd709092bdceb4a8f73ad421057baf4275caa18c8325d701050b263af70bd04a9362ef52267a1ea4d404bb44dcaff5493321299bfd1320a12a50b95ff2b05ea55fe9f709bc448e5275423d5fe0dd2260a9d112bd738810cf3750234a74b90874ab2422705759fe6e88cc15cebd388404ca33cdd2f4e29d0cf7bae404d729ed157f87a880995ca7b1b60aa146867b942430d4059ef73d4e7089945ca5e832af512202e567889bdc1031d26a26e513372b9dbaff54824b2b4352a5cc1450952f50813d87f934da0f64d46912112f721a46c04f554844bdd0d41572e50ff3c9ce192f712aff44af5c28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block514 : Impossible (0x1800802000000000020000000000, 0x100431281660a4210820200000000000000) :=
  checkBlock 9 9 17 0x26e4abd0a172aec39d364884309b0b33d1637485af4e509b5e8ee50b9e12eb07297a8b709ba73bfc2741d6e73864abd38827d1b051157f9c2102e792b95422f44697a8b21d72fb24a1f6b112238485aed43253d8e21caff42c22d9258977178a84ec150b7591722ec92a5baf50a97083fd22c76487fa84b107fcc5421bd72e17289b0712e66afb11d7083fdc3012e5cb315e87fb9c7d870c04b97fb942a5c20a963a1b0b1cae158885a2ec764bd62a42501064aa5ea08b9bc3442516b90c9aac057b0b0b972846b961285b9dd6090bde3a9d2c41ef2572a84712e59e10172bfc7b867a2d524dc7408b26dee818590b7f846c25cebd085bdd3a488eb4db25bb3308a843c9469235f6bd708b10475c3253ec9a3ed92a97a85082b9b492af4a980972e10a13681226d80a85252e5c2fb33c1ba8d3bbfdca0ee495c27d992f50cf3784e9ac3fe3a4e892b848d3da84494f69b278cf2025ca84e1234eee506f488ee4e936bd07a9bd424d8ee9f7b87aaa44e9f6046a8602588a15cbedcb050a94e838a74a12a4ee4db3cc91ee6493f4d9520714e9dc7b26e16bd7582c5257d82bb84495c2bd27602e537404dc74daa1275ca0ca4dc04715e83da44770bd92a6dbaf763c8c06d48ac49d72843a357a548549c26f6380dd2a9857a5ca34739c2a9458bd1bac718e87039dd6755e93a1ce7ba04c96ea2ce239c2130d5c9623890e54a34102eb828a93959e9d3b89d022e6afb7388ea2dfe13a8113946bee0a19ef71fe8d70b954313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block515 : Impossible (0x1800802000000000000000000000, 0x100431281660a4210820200020000000000) :=
  checkBlock 9 10 16 0xff7b8f71ca5ea2ae10dd5e952ff0e15e952c933a6c709361f73f33850b9cc975a1c678729bb2b7fa163947f8e13fd7a86a247f8c985b7472a1acf7b84fc75d66f0b93a834a550e5e864a849d2f53e0bd274e2511742f55217a64954e27509d2a5fe12aa97085d1baff5e8448e2bd0ff54a16dd649a49e1fea91febd0f754a32c942c859fe0d28933df6e137a2c2032586a2e3ac1ee2ef5435623ed176483ee1a6770834bec4aae4a12c5170a137b3cff0ca1bc7dc352a4d86f1ef1d50b85ca0e13386743bec21b0b588a10f54352a4eac43dd2ae1279768b9bd520e212580cfd365c92afb092b85f67fb94dd1010f6fb12a6f1e49ef70859449e1f69504ac949e9b3d826cfb64cfd0e49cdeeb5e81552a449bc4a824abd4d984f637bad3f231057587fb75ee2f433dc2f79283dbae127d80f6fb729d705050a35f6ff1fe2edf67bb851713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block516 : Impossible (0x1808022000000000000000000000, 0x10043128166884210800000000000000000) :=
  checkBlock 8 9 18 0x10f10d4664aef09292a5d37a2ef505093b0b378d353886c5c136a5274d3026e3a819c92280c2cb192848a030b8b880a754f0f7a842d3b0f13a8b06714245cbe32a77bc14929256e83bd16dd7ba0a1362863b0f050c3e3b0b0475424ac961e49477b76166f1128b0a91258ea2b0b3790f177ab2408b33cd486a42434f55899226cc62254b0b8f8de2c46481ad22d358a5418d630d054a0d12538e24a82a52b3591bdc5493a588c94a844cdc718cc2c0a52a63a514484850526a949d14aa719295408950ce8329c649ec193053de4a4ac2d2221a63041a449aa946562f587890c7c4e9622950e319170b29c1bd4a216a54391921a85a7431a95ee063419943dd0637a7562511218e962232b186848c9f0f7b8529bc8785aa5deed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block517 : Impossible (0x1a08002000000000000000000000, 0x100431281668a4210800000000000000000) :=
  checkBlock 8 8 17 0x10199c5505089a25c28b94e1054dc3d0b27d7a50802c6464d376673130a844cd425e9622c52a10ea12562715414112e13788593f335e943017fb9421e1625eff1cae1032aa5c2828489ec6d64a54de0ce8153bd4476020dd449adfe53bbc868a74a8bd0d6953d94a026a45927b10570882a054e44a95ea1233d03d9e53a58837ced530d455de21b1f091649521ecf2958581ca7b529233d1ca06b54a1c7977a6c06558993318a8ef7aa55feed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block518 : Impossible (0x1808002000020000000000000000, 0x100431283668a4210800000000000000000) :=
  checkBlock 9 8 17 0x3760a3746ec15daf706eaa454af62e1eb191c60a1d5da13add1224ebb41dadd64aa482b85ee6f1013d4469367b82899c8c404f61848b1235093a6f72bdc5488e9bd123dbd5c21621232386a324a9ea6d136194953857a12a91589ec1c49b3c8de434915e919232f725490922f554a25db0f058c55920f6e5829313d4950b1539ec2f517324a99092a8976843552ed3842860213b013dc15ee9f11d809ea0a17bb944a837a54c9286628a90191c9413a6f44a2dc20b191bec3d415df7214e99210d4489b3c9c29d7b891c34f50712ba742470d9b9157aa45625110d8f86e93c6f358374d6912557612587c8c86b75eea976bbc13398c745ec05ca8c865234f77688caf45085daa4e57a97ab18a8e1202455c2bd13e1178e9d4e12342348ab15092ae502a53e46922718cbb4414ea5391a0ed469acf75484aa7c6964bd4da1cae10ce9b0f57d8f51c29576b2429dea4a87a92aed7091ab13d82866613a8b7089f3bd1747592f511750845a75c2e504dc74a226e324a83d945ea1ea3a93c9f64848cf4f50ea9f54bb41c3151c2e53781370f98b963a76826dca70c84954faf512464ef202489daa906b77877d05f71307b76a020d2a93bd92950fb46a32769ca8bc1411a9d324a9a4bddbaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block519 : Impossible (0x1808002000000002000000000000, 0x100431283668a4210820000000000000000) :=
  checkBlock 9 9 14 0x27e1af7768f70dadd1197bbb592911f6202c97b8f709f7284053e6f435ef3309f7fbec13f0d7bbb522bd07b2787dbbc1e5fee507b7fa16405c2f52e9310eef53bc3de47011017a9dec98e861153013dd1907bcce3222c6f80b25ba1ef1d0e1378309ddef3308ebdcde8b1fefb5e8dd1ba7b0dd549ac4f5de7909a1ddde6e87f9bd52f776a9423b01202dd7f90b0d6ff1ba1baff80a1af75e99242c4148eb861e4fbd490bbc4154a0809c4c3233757af7928dd07baf53f050809ba6b9e8f282bfdf60e13c964134ef27a243dddedd0dd82b24388879c5126e86e95e0a0e2893747f9de4fc8dee35af4529126e81c5130f27aff374d610d87a244651323375eea976a6c7d87511d649c289454b17a84683a8f74fa4420a70c8dee9b368e14493c4690536ac5ca13444c747a87ba263b0b0829b4c29b2341de7abfce1089779ee225eb0b3781eb0b809bcfb20305112e13b9741c2f50ff85c74ba7952864aa4395ee82c2c77880ccdfe9b2023bcf58e8fb1eb0b82844dfe6f64975baa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block520 : Impossible (0x1808002000000000000000000000, 0x100431283668a4210820002000000000000) :=
  checkBlock 9 9 17 0x1eec93ec6e850b75de0a1cd62aef115a0a0add7dbfc8e8ff8aa0a2864ae11de0516e9de38905da1dc5d0a210b90d0ddeed1bdc23d43b8d6ed5486f0f6ed37476a748b27d9210d70877bb4ee45a74406427b8e29f0e13d9161ee8b4f9a41ee473d870aec87c4cde915e81db0b6e92177a024f3841caff8582f576ff42ced77877c2cf51eb017087ab84374ef90bb513549bc394fb1f6ef7f84051399c3dc20f54661e35bbdda770f53b410197cce164051370bfcee0ed90c2c7fc4dde8b5283b6167b0f63b444c2d4a790fb7a9c214b0b3fdda8702f5de874161627427cf6bd7b8bd1de573ddf615c3bcf21e4a543a1e82c2c7f9de19d7a224dd54bdddb2303fd4a70a74f21fe5109ea92f5ee1db0f1db0b4bc1ba8129602122389d4ceff35833bd476a740a933b848126885b945eb8602a543ccd361ea6ea04404f70507ba247107b4d9e646ed1ea0d61edca9b1196ea2a7a83dc8e02ef7f8136893cbfd0576a941de91769eab11054d82253eff768809053fe3323136dd7b90d080c8cdeff26ddebd5384154ae104dc8c1b602a582810f0199a6dfe44c8e892c7646f70894ec05c2e516243864cc4da1370129d122670b10b70a0b250859c3332e89b8ec04a752bd44d872c2d4a02bbed3685c8e0a3fc3fd0e82bd41ea6f54916f764b754253 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block521 : Impossible (0x1800402800000000000000000000, 0x1004312816e884210800000000000000000) :=
  checkBlock 9 9 17 0x10d6e91afb17221b27235f6eb1661027320c145125cc251d24614c247319ec3cfb75827ce3232051d39c34f25281bd12791ac37502955dbbc1cc39a6c9e3791a0a54dc3c117139793efb72880b7422426e030f3749e0593dc04894fc8ca504488145cbc9f8c88cc048ca044f9e4e2b37b94102ce868b2267e101a7d0e1e24f0108b41a253e7104750e53101308b9588b938a0c9e4fa341f72101a64652c068641c9412521c8d0f0f2780699fc064b234fa6dd705082cad36256dd27d057b8dd081405ba4493e9b728714c49509540b744392a1ac951bc04418474f27323a834492abb77bfc22c3bd2afb3fe622883fe626ea2c1ff1345944f7021313399ef4128bbc03993caf2187a6d122cc0f3094167a950ef4a936dd1366d4082324f7da2c9b089899766f10f44889242eb4560a0bb779d72504666b5390c3df65708b86a4a8c8893ca7ce2166733ac3ae7a21aeb20ab33884261e5b77a5562ed0ff388469e42263e4fc1446c4c435d6529ba871ac3ae0a1d70d468071a3bb5fe518ca2ca61051124f9a9c419413f219fbec3ca26ff28c643b51243c9f8282e4ca3893d1a24a9f4dbacef045c65fe225debb418225f66e845c163e4f43c4c482b7656ff27c27dd62240db2b25a7df626289455fe7109f758879ff2b0e29f4a8d69b03b4f7094a91211287c262e1e44c62689374a212a1462b35098c4ca28bbb4e22544bd2add40bbce6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block522 : Impossible (0x1800402080000000000000000000, 0x1004312816e884a10800000000000000000) :=
  checkBlock 9 9 16 0x21c0a23bdd731384f2830ee1a60c930c94b582bacef10591bdd360c975a1d050b582bdd67010532886d45839ac42bc145a9ddd60af0510131bdc871f60c64f0c92795e0a246637b864c050d3b50eeb4d885bbc42d016989d82bac3096a648eb76bdd667100d31938a03211db05298e71c239cd23b4f27103fcd24f72c04c61c41c5ce709da410739048e5d0e20ed86b848279216105ca11938905cf0541880accfb05d31a1a548c9808e24dc843ece20832ce2f3d779e4117212461a0c985a2cfb80c15d60c6ef077c25ca0deef3b61a03b6833d77c24ff259e5010eb809db0569822e670104d8de4653216123199190d091c649efb3b4e23eced778ef1d705385230e5709933300da692449f23829c2fb8098c3b61a829de80acdee8909b7689b20dde26c26c82ef3ecf6202434ed20936ef599ce2cc24727829fe70c05ee45420b0945d12e7044b9e7a1c61a0ef0b92bb501030922589927fcf51749612868ff32602ef6984962f0d40434e4aed0b585a4e4950169c143be4673a0a42501414b169884bbd0521282a02d320cf442cae1f6570ded318ce242c4c50120a12d318cc2771ce3edde38873bed01415093b4c620b17424ed69a2498882c840c2b582c0492768f70488c24391c14244c6ed39c3ed222c8e2c992a6dd695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block523 : Impossible (0x1800402000080000000000000000, 0x1004312816e884a90800000000000000000) :=
  checkBlock 9 10 18 0x70c8cc93383be46c97583ab25051defb52c04778fb20ac975882bacff3be7e739c41843493f294c2769043ddf6769c49e3dddedd07db74e1339d609e6712527bac979fedd3bd4a7394c00e4c9294c32582cfdd6434759c43ae0a70c061e10972c04dd3b5fe3741c56a3b61aa9424eb07b8e88ead5ff0177b4c1df3f4d87690434a6cbb08b70c4c7d9de9e9cc45dde28219562410827776b4cf6021f254260a6493c2d616ef919da9b0ee10277858de42d13779cc06992c14c2849da0655a9cc7b0769849e9b1dd0b878de45dded37593d022beced278b577a6cbb1df131fe1032f3fe161dc2d5cf093dd0d779cc2d517759fe44dda35976d36ea543bd224a8309ac424ee8d1948b3688d12ae7394399a621a952e8fb91bbcf63dc39e2e14df68d119298de3dcef0ce7b9a63ddde530859ce4129c64d6916e81def72090c531177f9ded3010b80ccca70f2d8184a6e5385167752ae4116a526e164641c5164d8955ac14374e5338394cf2587c2dee254295ba4a852c063e87c2c878162731be0b3d4a94ad3202424b5828374c2388dd5290e169b758dd0ca6e92a7b04360ad34aac50b76838c2c89bb5170ca30884bb50b40482952023b5ee698f735a94476020b552bae1676a6ddeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block524 : Impossible (0x1800402020000800000000000000, 0x1004312816e884a90880000000000000000) :=
  checkBlock 7 9 13 0xae832cc759da7110985b7475875c05a60e6eb389020ed2b9c4374f621e571eda66127c14077c760323294b21fe616e876bacdd3988698487bb566f7069aa5de2a48107fb4cda408f75987bacd4a59808699ec3ee5e7fa04670d320902a96e9ac0af0f3bc42492dd318b503096dd63398cd3388f6075b74c26334d0295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block525 : Impossible (0x1800402000000800000000000000, 0x1004312816e884ab0880000000000000000) :=
  checkBlock 9 9 17 0x6e8fb3fe26830e77d9fe7682d944570e77d85b7f93e261ba7314dee1012094cba890bb548466022cdee75385722e5050386273372c043b552708ed2d46f3188098d66f71f682a167785ac2e02eb06f80870914e77d87098c85a0d1377aec1ee51769ce106e77f9051fe832ce1607fa0c9e5110129975520104bb199a9db1303fe6b132ea0dc28b44a941f7133882886d389cd620eb809d4e10ef848d33dac5728d03bc82712a5d652838916f71058086f38bac1a71320d620deb138bb566116830ff3b626a934c3b4f2ef0f754a166995546452c15ca77c0414c6f2b9c4242899da5b879a67b82127fcd6274340632474ed434f2e144a742a8b569877a0c434879746f76b4d0507798cd384a0a7b9f65558845da6ef5c89781a6412e9847182845666637fb9d01098b4c824c4e2ed1720d320986122630f8688a96a5dc5cff80bbc2e83fd7315434f2e14490b216e722c739050e738902639a816b432b9ce1610485c04ed69c3c242834061607976a24e21052ea25a64093c24f05388c61eda66f0ae21b2385a02ef75882954d3124ef22c06141c2cd320a028916a20313208aa1de57399c420875c7d01859de16b0b69a05ba95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block526 : Impossible (0x1800402000000080000000000000, 0x1004312816e884a90880800000000000000) :=
  checkBlock 9 10 16 0x404174384e6b128a74898eb489624e9c422f01549fe8281c5db130e23fe330548b741a6435deb1069779c5014eacc0eb19208295063a93c374caf7548218e53ad07053fc6b106b148ae43b4e13187db848ebfe262e89998c434dd769c21baff8ec4dee1c2631c234ddebb07b5d9ac698779a5f64347fa03157083ae1f3d069945de8795c9d9eddb131da18dd618c18dd676b4e1f051ca768ff6e9191ee1a386024647182bdd221137688b7b83ee266977876c4da61db13549441d65720a69899c40e580bdce622d063bcf20a4bee5f0d0ed7f9f63edde0e57f9f64f45cc626e14e8ed3fc7faec40646f707bc65da7f8f7415018e98c48dda325d60b589bfd76ef06b7d83963a517f82267b946324507bc845728b75daa90ed8c8eb1da6ea460ad301ee57899463280a2ae152a240caed3188b2cc43cca6375818d237bc151722e4960aeb06392bb64e45c929391632f2729790e1f050eb2ce1e89889904f62270958bb4ff6987fc043c80989e67b0d87904e602d67b3186c3d6635c5dde1130ae79404824052344cca7b08b86832c360276a25c295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block527 : Impossible (0x1800402000000000000000000000, 0x1004312816e884a90880880000000000000) :=
  checkBlock 9 10 16 0x1168304e9040f7258ca44dd2950645c1404ab9e7b3526e1220c9b09eb9d065782bac22e8b5c8d612ae11921a52a095709ecd7234d83da74950f61852a469165507b07120c164a4aa4482a6d06fb12b6e8813d839bed723acf759848dbafb3ad361d717184fb1943da2c3d839dba5322ce620aeb6994ab908b52880a2dd610b4a94a8b7bacc8080d30591b75f684a6c9f2f06509131a54f613671255666e94a4646e9250e28b26d6705385ee2021da951929b9089558c2dd61a69520c9b1164644aa6c75ac616ed07141892d0cf62562a5284a9cc3b49e8322dbb0573c7c0e1959cc913182c67aed6981c4e631d0c1041067ab539b4dd625469bac3dd16535c9050b569a3e416161c516eb08b2d60a396168cbdc3288b3883d964711043d9a70d4abb56612180b94244a585bac48891b861a4abb420aeb4690154cf47d859a7491295db19418a91f6769c42cdda09e917581c566ed3ae1a018e166192bae030526612527c064616b053b566f7082bb470b24b23490920a84b24e70244e25731bb5d610b31bb4f759a55370f04ace67134dba0f729ccd721b4415f65a8fb769c44850572c04394e122cda52ae4950fb468e711935a34a5829164ab750623435905769ee5a9c42d5ee0f787965cb011c29507da4461469093b60a2d4184c6fb3b52a3a880cccb57bb7536ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block528 : Impossible (0x1810002080000000000000000000, 0x1004312816ec84210800000000000000000) :=
  checkBlock 9 8 15 0x112e13ac1a7253ec9b75cf441818e0a59509121f7172cc84bbc48b4d2a05722543052027dbdc871de112e12849137850a0df695368829bc2032539c5c1bdd609558c94e6fb045e9263938b11018ba1295779747d917449660d323a452a12a57122891f6a934d426d9e89b1de0c7178292b7b90ea102a4e675935061668150ac63af50da1d67bcf602163150b12ebbc6d7a91d02e9667b010203052e9ccb2f55983be02f50e31d4d8ef0ef5888ab84da59bd49b045e0a1ea732e8da59206021de8358cf52ab51c21a72b4a87db84eb44a744d9660e6b121c3ad230592845bdc54b8492ac42a64a9b12258acdea3dcff0b384a0b3d3ac85c941c662048bacaf050712466a77c2e4a9b162408e2026acc7b39c2cfb07198bae4af54a912233351de134e2319526d10b268a64d92a7b04d22eb14849585acc67889419de33c36912831c60a43a2c5888bac6160e6b121dfed308cc25661a685cc62e2131942c2168293451cf68327a6e42eb1ea3d5668ca62465d61d71943875c647aa330548bdd42ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block529 : Impossible (0x1810002000080000000000000000, 0x1004312816ec84290800000000000000000) :=
  checkBlock 8 9 15 0xd3529647a8715a9da3bc295df013eca6202ef1ea3d4e2b51deed69aa43d4dd3887b08717385160fb3dbb4f53746ea040ae6589a2dde1165711d8a9d6ed2748088b1eaed2b889bdcf53bcff8eb7552a11155488b9df2f1edea2d4ed4d88b08b77996263ac6ebb4374aeef1c2374ed77994048c5d522d5df2f2c47b269baf539877bd445dd67a836bd5deb52740ef36995627abb5a69511d6e92a34e0216a9b12a80b4cb18285ac14dd7b808b3de7aa580c7447612dd778464b187cbc268a9409427796280c743dcefa9b74284b5298b522e69102809431d2c5522544764a848955ac3da62032f1ecb107bc054a5a9171d77cf5ea09aa126c1ead33bc9a37426e12a1309ec34cef328d3508e2109699533d4aac5dab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block530 : Impossible (0x1810002000000080000000000000, 0x1004312816ec84290880000000000000000) :=
  checkBlock 9 9 16 0x1216ea743dceb076bdcdadd488195ba9d45bbc1d6ed4893a5284662614b019093c3b53a13b89bb498c2ddef76eaa43b4dd90882c641eb0b2e90b6e98ce1528ed0f776bd444dda9d2d44063a859172031d759a64743de3a833d516a577a2442cc61eb0b398ed3d5620caed0837591320dda52c64dd101529db0b1da2946ebd4ed85c5d16119769baf7042e62ed375ee909cc0269b4899899eed374a3132162031d23f13175127a8f537411273989eaed7b9628377824b0b758ff89bb4404fb298fb0858a49a731138aa44badd3d423a759b5ea6790b3fc77bd501245baf754a8444870a260a1d71720275bbc4487b1a4a12387b419b5ea0d382bacef080bbdfe031a44a136aa5270e641bbe2ef59e90b202e10589962eeb4e81428318e4f17484195f67b831c5deaa91fe216a1142eb84bbdba162632a4d302c4c7172ea44374e61eecf37457999a72b0ae44c73509021df131df0b4881c9b43ee2f15069c3e7a50bad6265087a462e891353846eaa4d39589ea4b5309ac3c8375ac62e13d6e9131777bd5da950956e9191531d8084249f0b036b4e7a6ea54449191bb0b509a6a582814144a963b01032a5612dd7780f25144a948ba1618c77b750b408040c5c9b0f39cf562950ef368eb42c85b760a216634a90b58a85ea2163d562548e241a54042ccb3387ac52a04d5898c8bbbca911d928b1256620b18ec3cc70b509cddab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block531 : Impossible (0x1810002000000000000000000000, 0x1004312816ec84290880080000000000000) :=
  checkBlock 9 10 14 0x80a84dd0fb76a0222d420ed3993d36ef0ed4daa4136fb6e845dbafb8a8136dd399eefb090cd5f65a916eb8289b0ef4d9cc8b1c2f70718ba421cdc30576a54414b17a8a61640ca4f28a7429427616eb828cf6e884c64cf42dda216ed3747a9762ea145870c1433cc670bb4dd098bb5c26ea6c93822e0a7d93c7db3dd60b138994d342dda0389bb2f279fe7320deb174a8245da2c4ca375ea731ba22eff769f61dacf0a67ab7516a10ed7b9f67a8254b17a91434ad48b3b5fe830fb6e94a1baed384f5358ed0697db752a9b548b50cf45c1442d16dd04593cf79e89b06122c9ea15288ea6c40a556a04ac25368bcbd1f6ebac26d6a4590b8fa2e16a6d04ab4d6a136b54260a18e2f3d0b150c748b87bd489875a460a106951133dd0b41a463e4d882a449b12a09b99c2d228ec94286122847b9c5231910509ab192842e2e9107b42522b12052af58781ed2a50cd4a967bb56667 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block532 : Impossible (0x5800102000000000000000000000, 0x1004312817ec84210800000000000000000) :=
  checkBlock 8 8 13 0x34ddf092a434ddf15109359eecf084a85024359e235ee029ca74343835a35a6ef3dc4088710e7b9d54253b95ff1d1f61de6998445a0419d0e7ba840d68154c65fe67a94232910a746873938679cd1d73839c2dd669c5d020a167a3433bdd0b0a78c8296168337bad1622ca725e6799c2952f2790b09093e16a129cdeeb59841b9c41bac39d4f1934c3ed424894e1d7098c8eb859a72f1061f72f509238c9a6107418b82ce82a10f734c6448b4c45852acd4248a1b0b10b0ea9134d121670b50cbdd66f3fdcb05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block533 : Impossible (0x1800102000000000000000000000, 0x1004312c17ec84210800000000000000000) :=
  checkBlock 9 10 17 0x1f6cf759ee3eceb73ac43786703da25f7013cb8475840b9c1dd06eb0eb3b8384ee7345b3e1a0d33d842ceecf75c950112573c24699017b81dd9f25759bc256e120912fb07b2e9179382024137acda610669c5dce7bcf433d160cf33c9dee33d177386334c0f30b34e4a459bd0f21e45b3dd70d4ac1448c0c6f7378b34594ecf7791708729c2263b1345835a1da60f2a122d9eef11a235dee18a833df608f1d73c5c8ca16090c2d425d75ace0aa508b0df0d67885a54a510d8c845a1e16b32360a097c05673d12a256030d2343ee0a849015489503bc2e030586b3dd61a687113458a569c742254a4a8204f28d2540f791c051a202bb52c750d3b87310252a2d4ecf77846c740ef35a34959ac34a50a5408eb33d2b057381526b43a941dc4accecf82a5467c741ddde0daef8aa0a8d70ad492859a54a5a0880a94f2112e106f85c0480a448788bc2cd3808e17da129529e0a101256b14a877528f4206423ec3ae166f20562a1368849ec34d426d1de1df4111250b4e2a5488b034a826f1eaa602a503ba8436c25a6b101d6d33bcdab184b9c8c9197583da54a769919102d310246542809ec50b9d4a3acb3588a523269869a254f0120418d17378eb2cd4e44d0187a44bb059e8a529c205c285952f7037ac6162828b7094eef044aa5163bc3ca0a6122645a054a42cef2c4d30bb77a1617717699ec77a160538ba1da653a9542ff8e819d2ab1087c062e232fb489161d659c643acb348b4d4f050fb07722602791f7054ab861ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block534 : Impossible (0x1800202100000000000000000000, 0x1004312817ed84210800000000000000000) :=
  checkBlock 9 9 16 0x7797444dde4abb408d36974709e4a68b0a939839b9e3e41916162e52a40d3769cd2a12ad344dca7b14a394a98ba0c4180f71990bb4e5898832e85d4aa2dfe0e129a2d9e6705898cdd1c5da11952a16f52160f31942e42ed3851622644dfe85bb4f5548ed3fc22dc28ca17050ff8e870a0463769e442d021b4cf31ac5ca1da384ed3c9cc3b5ff132c43d5da52870a2476aa6261c2ed58a0dde6f12a0e695090c7ce6dd1ca8373812acf73c14162e136b9411397c164e54b75f61052c6166f02964b0b2360a70c3dea2a458a0c1ea951bcda2430b34cf61071752c3c6ea26234e182870a2ca944c31a55f6cf7683dac4474de4087092d1ae5041c54f52ea26a5067c74a52e92add0e607b33e865d909a61ba730da15cf6174e68334d2a0a522a0ca0b3d1d898419b445e12859ed62ed779dc2340f3153d506ef528797287db74174f2a57392a08346c5c374de7f91ae52560a1a6731bc07b89c65fe46a2c7fb9434e1e951060813d9ccf269839bec1ce32ff898424f53d8da1ba392b9ccd34abbddaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block535 : Impossible (0x1800202000000000000000000000, 0x1004312817ed84310800000000000000000) :=
  checkBlock 9 10 16 0x708417f8de8b0dd4885d3bbbc13d8abbdfe3b43ca2ce57a873b94ef22dbaa7069c55fe709ea6e9011012ebfc7fa0b171c2fb7288598c18c89bbc82b84ba6ea0d160797fbbc405de7b07b7fa0a3ca2d4e1eb0b384116e13790167b940f5879e4e52e87db3cc66e83ee42e741a26ef3ba2408ac2cda65768369dd1a7283ece6cf1fe42dde67b943dbd40fb679cc8334dce415ea1dddf0d0ee1ac435a6319dcf61c4d3117989ea877f81070ba09a67b77bb52ab10ee0ef349c28b10b3783c9bccf77a254a21a8d0e7043c351aed8781eddb19235fe8b07941a261cc8b738830ba294f28b76bbd4e06134903053bc434339cd9e698436167b7a84359e8b9dddeb11ea0eeb13d82c6633534dfe6e869ac438902dd11538902a7778414c59eed4aad4528245dedd295da70852bb4e11177fa34d63d41da517aa45620dd476020d715202e57f9ea85a9422dca7ab84175c20e567c04fb3d477b9d4a774490e07a90642b52443d4e248b743b5fe778435da73ad4da3bce567ac52aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block536 : Impossible (0x1880002000000000000000000000, 0x1004312817ef84210800000000000000000) :=
  checkBlock 9 10 17 0x3940eb4ea060a103131fe05391954e10f73acaa638e829b8491bbcda4e9bc14cc69f04ec95ee7f913779ddcaa1092b847bbbc7fc55ca0eb7d8de6312537871385f6539b419c860ca6f0eefb384e69d828495ce709cc53bbcf700e2818b9cdce7b9c275c161a951da2a41e4a68b5280ed409ce0a8b07694ce69f0eb86a341e5da1da794f90110209095d12ed3c9cd16378d658bbd4e03b5ef2b378e145842ca9759ee70886ac4ed385de6f27e4643081829317683ae470d415621dc45bb5c20ce4f9030d374d2630eb589c23ec92bace74f60a80819d6290c148101de4a818290558916eb3be1a6e815e1a11777c866241204485fee1769cd2ab506ed054a43419d424ec4c9b142284e24d8a126cf64fc14a9768b525412591c353a0e29f5ac748989f5a92a54bb4528ed1430945c8ec043763a2254b0b9092a14b1d3b50d53a2dde0719a902284f72508eaa4e6ed2d42930502069f054ec34a58582ec741431d87bb4a554a2c4154a1629d38840852d06429a8b172c944960b0d85880a9482a1aed4d91d08093d4a8b14ab5089286260e30f86bb4b1549dc868285cb0b40438c164a048c9543057681c60a695aa7deeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block537 : Impossible (0x1800002000000000000000000000, 0x100431281fef84210800000000000000000) :=
  checkBlock 8 8 16 0x4aaa41668186a0225421ab34a94a814061e255c27fbd41254a81346337a549b08b9bd2aa787c342947e10f408e295294deb310d40a0258917434f55381d603234d82ec04218e68159a7e0aeb02c52a9f9aa2e12b04158cf4da95224224e258875a9d030d828263159aa55fee700c30f4d9de1a10d43a6d52414829eaa50829361e9b598309623cc344166a869371f4fc2c62e7abfc1668bc24f59e875a044d612e71ec1d64b84ac61b0f4a8599d61d675869c459bd459895c242166d3b875cd51784cc492954fbb410d0e52843ac52a44809b28cc66b0d12a0eb35869ff152948973844c5c8689b3b93e4083ba6ca50b286a267a790f5289523885293f3d598869c44fa054e8710d5391b1304184839905ea2626d7381c66309434f54fa544f813e3b90f09436626d4aac5daef (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x1800002000000000000000000000, 0x10043128140000000000000000000000000) :=
  (branch 101 (branch 97 (branch 123 (branch 89 block0 (branch 114 block1 (branch 84 block2 block3))) (branch 81 block4 (branch 75 block5 (branch 135 block6 block7)))) (branch 98 (branch 112 (branch 125 block8 (branch 119 block9 (branch 127 block10 block11))) (branch 124 (branch 110 (branch 123 block12 (branch 125 block13 block14)) (branch 114 block15 (branch 119 block16 (branch 123 (branch 83 block17 block18) block19)))) (branch 100 (branch 119 block20 block21) (branch 127 (branch 123 block22 block23) block24)))) (branch 99 (branch 112 (branch 119 block25 (branch 127 block26 block27)) (branch 118 (branch 88 (branch 86 block28 block29) (branch 86 (branch 72 block30 (branch 56 block31 block32)) (branch 82 block33 block34))) (branch 124 (branch 86 block35 (branch 82 block36 block37)) (branch 127 block38 block39)))) (branch 110 (branch 123 (branch 89 block40 (branch 84 block41 (branch 114 block42 (branch 124 block43 block44)))) (branch 125 (branch 87 block45 block46) (branch 127 block47 (branch 133 block48 block49)))) (branch 112 (branch 119 (branch 87 block50 block51) (branch 125 (branch 87 block52 block53) (branch 127 block54 (branch 133 block55 (branch 135 block56 block57))))) (branch 114 (branch 103 (branch 123 block58 block59) (branch 118 (branch 123 block60 (branch 119 block61 block62)) (branch 124 block63 block64))) (branch 118 (branch 119 (branch 105 block65 (branch 87 block66 (branch 81 block67 block68))) (branch 89 block69 (branch 79 block70 (branch 74 (branch 123 block71 (branch 127 block72 (branch 125 block73 block74))) (branch 124 block75 (branch 64 block76 block77)))))) (branch 122 (branch 100 (branch 86 block78 (branch 90 block79 (branch 82 block80 (branch 74 block81 block82)))) (branch 103 (branch 90 block83 (branch 86 block84 block85)) (branch 127 block86 (branch 124 block87 (branch 130 block88 block89))))) (branch 119 (branch 90 block90 (branch 86 block91 block92)) (branch 130 block93 (branch 134 (branch 124 block94 (branch 103 block95 block96)) block97))))))))))) (branch 91 (branch 98 (branch 117 (branch 124 (branch 81 block98 (branch 95 block99 (branch 67 block100 (branch 60 block101 block102)))) (branch 130 block103 (branch 133 block104 block105))) (branch 119 (branch 93 block106 (branch 87 block107 (branch 81 block108 block109))) (branch 124 (branch 93 block110 block111) (branch 122 block112 block113)))) (branch 95 (branch 117 (branch 133 block114 (branch 103 block115 block116)) (branch 81 block117 (branch 69 (branch 141 block118 block119) block120))) (branch 94 (branch 119 (branch 93 block121 (branch 87 block122 (branch 117 block123 block124))) (branch 117 (branch 130 (branch 128 block125 block126) (branch 124 block127 (branch 128 block128 block129))) (branch 118 (branch 133 block130 (branch 127 block131 (branch 115 block132 block133))) (branch 124 (branch 115 block134 block135) (branch 115 (branch 130 block136 block137) block138))))) (branch 100 (branch 118 (branch 89 block139 block140) (branch 122 block141 (branch 119 block142 block143))) (branch 92 (branch 118 block144 (branch 119 block145 (branch 117 block146 block147))) (branch 93 (branch 86 (branch 119 block148 block149) (branch 90 (branch 83 block150 block151) (branch 82 (branch 80 block152 block153) (branch 84 block154 (branch 114 block155 block156))))) (branch 103 (branch 117 (branch 81 block157 block158) (branch 119 block159 (branch 127 block160 (branch 133 block161 block162)))) (branch 124 (branch 82 block163 (branch 78 block164 block165)) (branch 118 (branch 89 block166 block167) (branch 122 block168 (branch 117 block169 block170))))))))))) (branch 86 (branch 141 (branch 122 (branch 100 block171 (branch 112 block172 (branch 118 block173 block174))) (branch 123 (branch 118 block175 block176) (branch 125 (branch 118 (branch 76 block177 (branch 153 block178 (branch 43 block179 block180))) (branch 112 block181 block182)) (branch 127 (branch 118 (branch 76 block183 block184) (branch 114 block185 block186)) (branch 119 (branch 132 (branch 117 block187 block188) (branch 134 block189 block190)) (branch 118 (branch 133 block191 block192) block193)))))) (branch 146 (branch 122 (branch 100 block194 (branch 103 block195 (branch 95 block196 block197))) (branch 123 (branch 103 block198 (branch 112 (branch 98 block199 block200) (branch 118 block201 block202))) (branch 125 (branch 118 (branch 95 block203 (branch 99 block204 (branch 93 block205 block206))) (branch 112 (branch 93 block207 (branch 81 block208 block209)) (branch 115 block210 (branch 124 (branch 119 block211 block212) block213)))) (branch 124 (branch 117 (branch 80 block214 (branch 72 block215 (branch 56 block216 block217))) (branch 133 block218 block219)) (branch 119 (branch 133 block220 block221) (branch 118 (branch 95 block222 (branch 92 block223 (branch 99 block224 block225))) block226)))))) (branch 151 (branch 119 (branch 105 block227 (branch 117 block228 (branch 93 block229 (branch 99 block230 (branch 123 block231 (branch 81 block232 block233)))))) (branch 122 (branch 100 (branch 88 block234 (branch 112 block235 block236)) (branch 103 block237 (branch 98 block238 block239))) (branch 124 (branch 98 (branch 112 block240 block241) (branch 94 block242 (branch 93 block243 block244))) (branch 123 block245 (branch 125 (branch 134 block246 block247) (branch 127 block248 block249)))))) (branch 156 (branch 122 (branch 95 block250 (branch 100 block251 (branch 93 block252 block253))) (branch 124 (branch 93 (branch 114 block254 (branch 69 block255 (branch 51 block256 block257))) (branch 99 block258 (branch 98 block259 (branch 95 block260 (branch 94 block261 block262))))) (branch 123 (branch 118 block263 block264) (branch 125 (branch 118 (branch 134 block265 block266) block267) (branch 127 (branch 118 (branch 105 block268 block269) block270) (branch 119 block271 block272)))))) (branch 124 (branch 93 (branch 73 block273 (branch 82 block274 (branch 118 block275 block276))) (branch 99 (branch 125 block277 block278) (branch 98 (branch 81 block279 block280) (branch 95 block281 (branch 94 block282 block283))))) (branch 122 (branch 127 block284 (branch 133 block285 block286)) (branch 125 (branch 118 (branch 138 block287 block288) (branch 132 block289 (branch 138 block290 block291))) (branch 127 (branch 105 block292 block293) (branch 132 (branch 118 (branch 117 block294 (branch 133 block295 (branch 137 block296 block297))) block298) (branch 118 (branch 138 block299 block300) block301)))))))))) (branch 81 (branch 141 (branch 97 (branch 123 block302 (branch 115 block303 (branch 125 block304 block305))) (branch 100 (branch 117 block306 (branch 123 block307 block308)) (branch 103 (branch 95 block309 (branch 93 block310 block311)) (branch 112 (branch 98 block312 block313) (branch 115 (branch 95 block314 block315) (branch 118 (branch 92 block316 (branch 99 block317 block318)) (branch 127 (branch 114 (branch 98 block319 block320) (branch 119 block321 block322)) block323))))))) (branch 146 (branch 117 (branch 100 block324 (branch 103 block325 block326)) (branch 125 (branch 95 block327 (branch 98 block328 (branch 92 block329 (branch 97 block330 block331)))) (branch 123 (branch 97 block332 block333) (branch 119 block334 block335)))) (branch 151 (branch 97 (branch 123 block336 (branch 115 block337 (branch 125 block338 block339))) (branch 105 (branch 90 block340 (branch 98 block341 block342)) (branch 93 (branch 125 block343 block344) (branch 117 (branch 100 block345 block346) (branch 125 (branch 100 block347 (branch 98 (branch 112 block348 block349) block350)) (branch 137 (branch 119 block351 block352) (branch 119 block353 block354))))))) (branch 97 (branch 123 block355 (branch 125 block356 (branch 127 (branch 114 block357 block358) block359))) (branch 105 (branch 90 block360 block361) (branch 93 (branch 114 block362 (branch 51 block363 (branch 42 block364 block365))) (branch 117 block366 (branch 125 (branch 99 block367 (branch 100 block368 block369)) (branch 137 (branch 90 block370 block371) block372))))))))) (branch 76 (branch 141 (branch 97 (branch 122 (branch 93 block373 (branch 84 block374 block375)) (branch 123 block376 block377)) (branch 98 (branch 100 block378 (branch 112 block379 (branch 115 block380 block381))) (branch 100 (branch 118 (branch 79 block382 (branch 61 block383 block384)) (branch 122 (branch 110 block385 block386) (branch 110 block387 block388))) (branch 95 block389 (branch 99 (branch 118 block390 block391) (branch 93 (branch 114 block392 (branch 118 block393 block394)) (branch 103 block395 block396))))))) (branch 146 (branch 97 (branch 123 block397 (branch 125 block398 block399)) (branch 98 (branch 100 block400 (branch 112 block401 (branch 115 block402 (branch 124 block403 block404)))) (branch 100 (branch 117 block405 (branch 119 block406 block407)) (branch 95 (branch 78 block408 block409) (branch 99 (branch 118 block410 block411) (branch 93 (branch 74 block412 block413) (branch 103 (branch 90 block414 block415) block416))))))) (branch 97 (branch 122 block417 (branch 123 block418 block419)) (branch 98 (branch 100 block420 (branch 112 (branch 137 block421 (branch 145 block422 block423)) (branch 115 block424 (branch 124 (branch 110 block425 (branch 78 block426 (branch 70 block427 block428))) (branch 127 block429 block430))))) (branch 100 (branch 122 block431 block432) (branch 95 block433 (branch 99 (branch 114 block434 block435) (branch 93 block436 (branch 103 block437 block438))))))))) (branch 71 (branch 141 (branch 97 (branch 93 block439 (branch 105 block440 (branch 69 block441 block442))) (branch 105 (branch 90 block443 (branch 93 block444 block445)) (branch 65 (branch 95 block446 (branch 93 block447 (branch 98 block448 (branch 94 block449 (branch 100 block450 block451))))) (branch 137 (branch 49 (branch 100 block452 block453) (branch 41 block454 (branch 25 (branch 90 block455 block456) block457))) (branch 49 (branch 153 (branch 100 block458 block459) (branch 161 block460 (branch 87 block461 (branch 69 block462 (branch 51 block463 block464))))) (branch 41 (branch 153 block465 (branch 93 block466 block467)) block468)))))) (branch 97 (branch 125 block469 (branch 115 block470 (branch 135 block471 block472))) (branch 105 (branch 100 block473 (branch 94 block474 block475)) (branch 137 (branch 95 block476 (branch 140 block477 (branch 149 block478 (branch 59 block479 (branch 158 block480 block481))))) (branch 117 (branch 73 block482 (branch 65 block483 (branch 49 block484 block485))) (branch 125 (branch 73 block486 (branch 65 block487 (branch 49 block488 block489))) (branch 93 block490 (branch 73 block491 (branch 65 block492 (branch 49 block493 block494)))))))))) (branch 97 (branch 123 (branch 95 block495 (branch 84 block496 (branch 51 block497 (branch 40 block498 block499)))) (branch 122 (branch 127 block500 block501) (branch 118 (branch 127 block502 block503) (branch 125 block504 block505)))) (branch 98 (branch 100 block506 (branch 112 block507 (branch 94 block508 block509))) (branch 95 (branch 89 block510 (branch 65 block511 (branch 57 (branch 125 block512 block513) (branch 41 block514 block515)))) (branch 99 (branch 89 block516 (branch 105 block517 (branch 65 block518 (branch 49 block519 block520)))) (branch 94 (branch 83 block521 (branch 79 block522 (branch 67 block523 (branch 59 (branch 77 block524 block525) (branch 55 block526 block527))))) (branch 100 (branch 79 block528 (branch 67 block529 (branch 55 block530 block531))) (branch 92 (branch 110 block532 block533) (branch 93 (branch 80 block534 block535) (branch 103 block536 block537)))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = true)
    (h126 : c 126 = false) (h116 : c 116 = false) (h136 : c 136 = false) : Goal 195 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x1800002000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h85
    · exact h107
    · exact h108
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x10043128140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 126 ∨ i.val = 136 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h116
    · exact h120
    · exact h121
    · exact h126
    · exact h136

end OMA.APcell85

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcell85

def c (i : ℕ) : Bool := (0x94001018a002014005a000a24100400b0008120014000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = true ∧ c 126 = false ∧ c 116 = false ∧ c 136 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 194 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 194 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 194) (d : Fin 97),
      0 < d.val → a.val + 2*d.val < 194 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 194) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 194 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightcell85

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9.H3 := by
  intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 h116 h136 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcell85.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 h116 h136
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
