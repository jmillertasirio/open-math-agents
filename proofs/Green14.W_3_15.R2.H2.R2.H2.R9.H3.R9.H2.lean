import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H3_R9

/-! # A sharp bound with red positions 104, 105, 115

We need only positions 0 through 209. Two red positions of a triple
force the remaining one blue. Fourteen blue positions of a progression
of length fifteen force its last uncolored position red. We check a
binary tree of color choices, using parallel propagation within each block.

Credit: @jmillertasirio for the 210-position result, search, packed format,
decoder and certificate. The bit-parallel propagation lemmas, lane operations,
automatic closing steps and splitting argument are adapted from the related proof by @elisemory (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

-- The tree decoder is adapted from my proof in PR #324363. The new tree
-- and the avoidance example below certify the two sides of this bound.

namespace OMA.APcell115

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
    let pm := pickMask g (tiles g (low 210)) s
    Masked 210 g pm ∧
    ((∃ p < 210, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 210) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 210, AtBit j (pickMask g (tiles g (low 210)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 210 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 210 := by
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
    let rj := Nat.land s.1 (low 210)
    let bj := Nat.land s.2 (low 210)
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
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 210 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 210 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 210 ≤ 218 := by decide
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
      let rj := Nat.land s.1 (low 210)
      let bj := Nat.land s.2 (low 210)
      have hvr : Fact 210 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 210 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 210)) (Nat.land s.2 (low 210))) 0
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
        have hx218 : x < 210 := bit_low.mp (bit_and.mp hrx).2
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
          have hv2 : Valid 210 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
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
    let M := tiles g (low 210)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 210)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 210)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 210 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 210 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 210 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 210 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 210)) rStep s
    have hs1 : ValidM 210 c g j s1 := advance_sound hN hjg hn rStep s hs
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
        let Mf := tiles gf (low 210)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 210 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 210 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 210 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 210 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 210 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 210 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 210 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 210 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 210 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 210 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 210 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 210 c → Valid 210 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 210)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose 4 5 g z.size rounds (Nat.land z.red M, Nat.land z.blue M)

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 210 ≤ 218 := by decide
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
    have hvm : ValidM 210 c g j
        (Nat.land (unpack height code s).red (tiles g (low 210)),
         Nat.land (unpack height code s).blue (tiles g (low 210))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn 4 5 g _ rounds j _ hj hle hvm h

-- Both color masks often have many trailing zero bits in common.
-- Restore their full indices before verifying a block.
abbrev Offset (off r b : Nat) : Prop :=
  Impossible (Nat.shiftLeft r off, Nat.shiftLeft b off)

lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Offset 97 0x40d83 0x40310020 :=
  checkBlock 7 8 15 0x9fa068bbc49583a3625c4bbe5054c8446424a937034bc92a329792b83a3644c151e4bc950459234d47845c95e30579a9420a87c6d1e4150111e4da22f94c9110f13f93aa54048bbe5e6a70789c60e4c888a1c9579aa40f305404f925d1e1e44bc04f94c93f44447a3f01415e6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Offset 85 0x40d82001 0x40310021000 :=
  checkBlock 7 9 16 0x9ac4c30c6d1745444d1b013bcf942c12f053c4f94a94224e9092f053c4f95292b3e501097cadf2ef42e222241ec892ea2a8ca1aaf22ab508921aaf82952f13be368f02249e8b11d2963e9746e0a444978089d24c8e93a8ba95117ca64ad093494f10f69d7c84c4efaca1e224b51d22e88be6022549b24cb521c255e24b6367b22429c8f4ae5aa53e60af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Offset 85 0x40d82004 0x40310021001 :=
  checkBlock 7 8 14 0x22705404f91f285a0a889ca274892457a4349d244e506144c757888182a22a50a52460a7caf4f70712b77a0a97854d2b05274a93e4f13960e41cf942c16c7b29c3ea3a78a0e692e913055281754a4492f053e50115352c7b82a03075ea3c0c248a95e2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Offset 85 0x40d82000 0x40310021005 :=
  checkBlock 8 8 15 0x13220a8f83843be503414779f23da3c10f3389a069d609e2a51034c926a9079838f12745e9327944e06ad20a439164b93a2648f5494220a80bcc892556a1e55a9b125809e21cd0d1e6183014ea2286c5c60952183014951979c2cf14381ede62357a60c04e53c51b4a88f11e8a846a544a9168ec7d254058286ad414a918d9e6bd8295a9f086be50121a87888f13e49721d1e11b2f9171110345e7a97be5057990d1e4f15681028588bbc5f2568f25e8c888bbd2f23e561f2ef45a2ef326d264451b414888877ca0af3242102952460ac12b53e4144891646c9f8290e22de64ea3c819e2ad10e3ce0619481a75f221e8f1031b82b054a0959ebe447a530539444e061223fb060a72c6c1cc8510ef3888972360a2048f8089d24c7f4adf26b0737ca6d32a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Offset 97 0x60d81 0x40310022 :=
  checkBlock 7 8 15 0x1ad7253a5286926a323c0894c975355597258a2a16c8f4854b1b08925d4e27e6d0be97589134654b1122a0bb1b10ab952adc08b9fe7ea714a4da3e3641513294a921e4cac62214a2e65686c14a9126b15bc0c0b99cc7c8f51a0a2a6224556f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Offset 94 0x206c09 0x201980110 :=
  checkBlock 6 8 12 0x8f087a067b47c0441d022373d478496264da749523df21fca7ae44498292a428f22e0aa51328d93626d0579ac417c2e902234812251f0911e7cc041ac739a88d9ec8952c15e6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Offset 82 0x206c08001 0x201980111000 :=
  checkBlock 8 8 15 0x12105ccfc8aa31568d902e941cf122678c0d0f099286260ed1351be48da2e44ca3185e211147cdc88a2e8ec6e068787891f252ddf31512a5594b49d035c85190a44c4c8bc1de22e4ab1fc1b49523d260975ccfd1740cf63c53622e7b558bec61127f14e3e9364495c8195341d152ea3644a3c44a4e3aaac8fa4a3cd1f2ac979387f19c8523e36b916f2a31753d1d928972448b13f79a372583912f1a68a726c890ce53946ab16e499124a93f51956b922e4764a0d244ba4a38994345d1b83bc4b646483a3281c5428d56254975cc7e4305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Offset 82 0x206c08000 0x201980111001 :=
  checkBlock 7 8 14 0x11ef95185ca1cb14bca33c60e9d0da4b88925d5629c8941d6e25c5192f07588970f34ba7e5ba9c8892e48aad724048b4a4a32e5822349923c932e4609328d91743c8a9824cc6ce60d68d9749924c8d47a9c46d0a79932b126c1b4e228cba9aaad2b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Offset 96 0x400081b01 0x80620046 :=
  checkBlock 8 8 14 0x132a309f2e8411553240a9c1367a8e881adc125069f0ae3f92a4093ea78d86d4749f4780f4d230cb41e902308eb1d1465b97572a5028a3ca32254e07b40c8b5ba3c23d1b4290234a9d4a4a81067a96a52732048f08f8da3ea2a031d4fad42528f2051b5a9722248f12b47a369f11ea52e56e23a83a048f2268396e41c6d0151a344788b46c85a0c39a168da3c8911ea55b8852244850f40c7349652995988929695a4e12b1f49e522551d20e36809cc4848610121adca585a3d3ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Offset 96 0x81b01 0x480620046 :=
  checkBlock 8 10 15 0x23290ae5e627c90c1d0f7488f04bc1e5a9d285f240c475021f51d47be62aa5089c0e2212e4e90979ba63a24d1140c81a16a58aab4444ef79a02748f35280d6873693a45a3a8ac0d4e5988b04ae3aa7889d2f30439ce23014f843c8f2847b529133a54f031d2f30734f947015bad47ca324095a0859cc8f4a90f09025a733fa54798bbe4a591612b0b4783d9068591247a1c954ec053e08545be49f08f7c9e6a55b91508fc4c914ec044a47327d0f4c91d4ebe566bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Offset 94 0x8206c01 0x20188011c :=
  checkBlock 8 9 16 0x1371fd0b48cbe83916952d44f9565b92e91a424863226cab2b49f2369577cd4839073ca431d13e8da0604fa14f34b0d29aa55212c6622de46838ad27c4faad2f2516e558992ac9b2e4494e2195724ca7426e7e83ad64205d2055681a465c9ec2427b2132d55972892464b63e81a5d074ac04848952ae2e8084a9fcab12f0709f9b91e329570992884a06798ebe42048f11ea54d810aa524c6c8f4f890a4e8f1131b1cc8da7c46d274850747972a55b9213e5190f993c0496a36938e64bc7c3e5224a96252c955705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Offset 91 0x1036009 0x104c4008e0 :=
  checkBlock 7 8 15 0x23c3fc4c89a94990992ae4213548aac9989c0443d154365e4f89927d0d43d153c956494852951589be43da162e5153e45a9f2399168d11e458e60be7322d66915587c9cc8f0838aa4b1b4f8246c283a3c0b635a43254791241d0689c6c16a8122d1e1ad12ab05d44847906894650ab9529033e439a074520e859672920e214d641a4239c6d3305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Offset 91 0x1036008 0x104c4008e1 :=
  checkBlock 8 8 16 0x414224a582a7c27d0f4854a28f0b809f204a94af98aa332743c26e4f097784153648a94b981812a5b13e55cdddf0942d0d22a9291549d0327c57c2d2152a1b058da3c21d3a3292a2271d059a952340e2e25c94a06b389937257c92723c153a7a94f947c943795e13721529631b82a643d8b90ee6b20d6204b4ebe40b98fd2e9f05528b911f254751507b25d3a4c91ef90fe10f30a44973d87b4c89754cb947c155e17282a5c41502a51c412d38a1e6f25caf25e7b7ca7425e89a3a3b962f94e9024a60a9959c1c51e2a8694a0feb123c954d848c356611e5c9568189f26e2a4bc25dead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Offset 90 0x2206c001 0x20188011d0 :=
  checkBlock 7 8 12 0x13e2c6612a52752cb424e9f9194349d1f4953d52c7422a8f274e55291d06d8a9cab106b479e64d89d74a94ad53c0c2349f2c4858894608d96a7b1144a3a12b1b52ce90892563689aac51936558ab74ac62b0911a15646c75e6928919e681cf444a8e2301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Offset 90 0x8206c001 0x20388011d0 :=
  checkBlock 7 8 13 0x94c25011212c6b283a02107b79cd2711a4faa5d31102369b13aa781a95d28092d2470949c17296a8a5f479164da96232511f4e67a51a0e2e50790881d345bc1e1226f2341e031d16e11d8da169f23e88a3646e7e40aad033d8a329c53adc872e48da5a84a4eab4482fc45274750b2165c94f210c24294e90a4e2aca35cc7c236969854d4851e17573250859651e55ba54a172a32560f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Offset 90 0x400206c001 0x20b88011d0 :=
  checkBlock 6 8 11 0x8691b399a8b382a3aa341c23d3622d465c8850f6814348f4f90f45d0b44c8aa8d571108d1d5254566a41e3a18ca742c75112ab8888942d1541e0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Offset 90 0x1000206c001 0x60b88011d0 :=
  checkBlock 8 8 16 0x42c87a16a6a42a5046a95092254e4f89f2ad030815594e894542d92192a951f1b15e11257d0d134555647d0d4f843ae446a6c2054a46a9c296368aa4a9f4285c8fa890a72e67a3e95ea527c0bb0352c9446d130d47c44529662a31b444b38691110245a7c2e4f644aacb12365c956a58f8a493c8549d1529d1d0ee55c7c52a2a7f2be26a32260a5a164f449ed72578b117223e36a551c1c4a87b41d1151886cfc8f5391b42c47a3694c54b32353e25413f453989e9467d8dc55075890b1072da1644a3d4a2bc890f2b321ea50ba2129596c5556e911f43e7e56509448e943d154951e21a7d15e1c61a55a25462050b10b1b11e74a17154f85251a4fa271b08b55a24959d24ad072f921242615364a8f5282a9ac8b2128928a23e89cf6128ea5b1510f4795640a954eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Offset 90 0x206c001 0x160b88011d0 :=
  checkBlock 7 8 15 0x4444690eb1294af162294898a91186adcb30f2439d24a9155884564a8da3c9d2c42764ae952823d2b4dd138895b0d47426d0d23686c55d2b111b8a93b479152349d74a954e13d9fa1f113949d13ae9598890f68d07d5287f11252c3d4e8b08d4455a5382ea94a943642504a574a3d6f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Offset 90 0x206c004 0x20188011d1 :=
  checkBlock 8 9 17 0x4b9525bc0c90921548b751bcc89bc425ef358a6a44c1ed46f3888a37888d44d2f1564b90746c249e926f18eab42351e83a02518b725c930ea87ac4464eaf156c344ed2e25d3f2dd4e3c47316e911e289084a225f79a5d5604ba345d7995eab2c48507b8391215e5d20556a34a81749e419020df074ac8147d12b724c184819e869469e20f689234815b8839ec8720d6685049494f641e9e9722e8d86721c4fd213d883a24852ba363593c939790720ef14851b3f91b47889204b714d4a90246cb7449fd1d1561f4951fcf635a5e3ea352c1441d1b8ea525696e58856c25de80852c7d1314e14a8f559631b14b42c2ecac975796212e7b4ad0b52a37070ab4894647848abc214faa383829cba9159846e328552ade0ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Offset 90 0x306c002 0x20188011d5 :=
  checkBlock 6 8 14 0x99444379294361e49885a4ca12562b54253c549941ca53fac44c90751a430110342d6623d1b1163896641a02a1a56732160e46d4528b0728b0d5888f10690a324fc6c85a368caad4b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Offset 90 0x206c002 0x20198011d5 :=
  checkBlock 8 8 16 0x1568908fa5885a02459232d4a4e6429e307252959e643d56f912b46c8543e0e0e713435f284ac42a48d956a379893a1683bcdd23cc89946ab7c890c0de208f9ba3703226f91411d46d83bc62a10723a23152350321e7488d838a71fc6b0ba8b95a8a81a3c4ad0a46a062451911f212e92b44d12224834ad2529c8f4fc6c44cf611b279021da1eaf4794e59853c3c85a1e44a3d16ab11d2431b4be4a29c42916b38f94347d1b234459065991547c8b46d132d838b389bc60aa52725494a23e2a8682131b3cc74e911b3285d2529cba51f15226498aaa8b117496248c360607f49ac49f23c58c242a52742d092530774c75e6226992948994b15234226798e9d30311a59c35e2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Offset 90 0x206c000 0x20188011d7 :=
  checkBlock 7 8 15 0x24a6b42e0eb12ac7481953a9925a83a8df2226a33a5e21d228df285a0e812ac83bc62a49c1d24d23a231540c7493248aac429324fc10e6b47e96a1cb437cae0e45d131171d41dd2f182a94749254b5e204962e7b22c9983a3af1528435294b933035893e55ab420e52a75114c84ea5c8720e6f13b0f58892a221b55648c494f2518fb414ea660214652ac43ea5213d0f27d0b55a660ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Offset 98 0x202c5 0x20188410 :=
  checkBlock 8 8 16 0x2d41c52e093589c55f0726213b53c3caf89849c5562ad0a50a538a9d0e58847a4a5487f8fa6c978fe8f94aa78d8b130e06f311591a1e2755e8596a4c96248c97434b14562211e161289235ea527b4eabe0e48d071ede70124a89a0e81861c1cf34e94527a8ec462af911b8a847a9d6a4c8b50915782368ac351ea743d075a9aca997883abc24e0e7990a9e9014caa483ad4f218652c350727a83c5488a0f0f43bd490a261262dc1cf35490d404808910d64391680bcc8ac6e1a8f538052d347e3ac6d2786a028f27298a2a9792d4562640643075784b91e57a4b2f44c08d92ca54745e2703145538459b44b95e459ae5e1d4632347f11eaf26ca2846bcd1798a2aa73c84f93a812768b06d3d9454591a9789c355af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Offset 94 0x202c41 0x201884110 :=
  checkBlock 7 8 14 0x25c26d6af504b4a90e9096e57884a54877a9f23d450adc295665792e47c1d131516e79a0e3ccb7255eb0b1153ccf64789b1194bbcc8f709de455073cdf24ca7426d0a4a93e16a90d64b94753a2cc3d8854ba753224223d154eabc5790e59a5c9583840cf644a6de622685424b52556f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Offset 83 0x8101620001 0x100c42088800 :=
  checkBlock 8 8 15 0x25a78ba44361ea306d1fcf325c9b849524489b46cef4ade2c31161333d358f143dd25491143ca93e441acc8951adc3a52546e2a1f2a33ce1211b3a4db1502d9c51e45aa422e12f15ba54435d259874abd223a5e279a944c5152e91a8e8709e4894bc87888529226b1e42133d8aa56362028f9de88c8ca57988b27c3ccd68d2a49122422d52194892062a955b89b0a984a028788b889e61e52d2a6366d13696a028910e1ae1eb3519232251129a8fc552d2368ac3c2364659a1e85923296368ac35d2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Offset 83 0x8101620000 0x100c42088801 :=
  checkBlock 8 8 16 0x2369490286899435e2b716643c81254650e92ba6e15c8138c3546b520e22d2b2222ba86d2e131f5b94a57a4c20e7ca1e955b98643d2b21ec35290d4dc9543c4ac1c4a4e14d894c1d2b1b5a825278a36a34aadcb32368688b43586599e2a5065205464d92a878a311b22d464dcdc8f06321c815195e529c45f86ad51211e83946a513752abc41d234aadd27151322955e5aa1216a2d67aaf3c824c6b4787f27c992a46b8dadd2a14aaf166910126e136a955e4a96f1510d0fea55793e4a966b574c2c2644bc1d11599861e29908fbc51aa308f4289978a556e3ccb715e4da4d5221e9b21ea345441d464fa167f11111a8f1948151a256b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Offset 90 0x202c401 0x2118841110 :=
  checkBlock 8 8 15 0x15a9d29c1164f53adc9896e8394b150af5696f0b08f4e9234a5622c4569731f23d46858ad5b88fc8d0342ca553bcc3f87f2bd4e24aa779a0e7789b3ccef58c248e91141d132762a206a7275e6e12422bd0b46cb3868294e14eabc952cc86a52386364790ea38a829d3a588b1928a72ccad86ca45b95e274a52cd2386c2c5695e4b50d2b53622c9526c56a1b1b538224feaf1dd3b15819de12381a17251625b8529129b2de3e85852cda81c8ca553c35e6e9015e7baec3d3323a86c2515918a29c31508d8697242acd460893dcb4919454262b255b92d45491a16e12e51d14e4fc4c4dac496a2a8fa2624689cb5153d847c3d1f45936a38885196f3f29c29e6b478f64d92d77a3f237984a4e13dabca92cc4292d424f654a2aa5a8e0f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Offset 86 0x202c4001 0x21188411110 :=
  checkBlock 8 8 14 0x1de2529312ea70b72f92eb179c249d04aca6121135cc1d3a07f28c934bc24a553bc4819de42e1245c14f13ab9270378c741267f6194e57a2640a0e0f69b2dcaf25e3645c3d93385ca489c6c185264aa528d929184694083fa1e5509b3da37454ec0dd20a32564b23252a6a9c7f4751709794a2e1ed46498554ec1de31522a2a474c2c5168298a12274978989316e8392e539fd6208b9bc652d44d2974c560602a63f1b4ed149294b2d12f94c25e62e50912e0a52fd6dd25181fcea51a5c3fa954e1727528d254ec7c28d171fd4a24a2047553cbe8a9e875514459263fd361298a7606b97a274527452cf27f14e498e24e94aa3a0c55e30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Offset 82 0x202c40001 0x211884111110 :=
  checkBlock 7 9 16 0x999d29d1177cbc4a90b18da2206536851506af26d3ae98184948344d46106b174a75f211b8ba7e958a361917599530778c545c96206b1fd46b1121619d20fea358bcd3a548971529ca5a14e9741ca990bcc126f30893f8f64ba8cb35c94e549d2f18f845c44d3b390e325518c3464b1274b374be4116c32a54659826b0cb32241474d91a7721275d2f11125994630a07078a82be06e93ce170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Offset 82 0x202c40000 0x211884111111 :=
  checkBlock 8 8 15 0x928f94054654843d0a47943073e48089fbe507384f13d849506f94f926a309f3c67649c8f28cf194878c762e22e8323d2b2840fe878ed2d3dc0dc2e9578f90ee8393649443e721964b457ca8c22e4993e8526c8ba6e41a8df2e958853ae4b108dc555ee921624c891064db847d74a0242c3c52140c6d4bbcd727b1e248a022024f1c293202755781e48780a532523685a0e789d57254a3c4790e1e270c55294055e1157cd15624d501253255ca8e1a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Offset 86 0x202c1801 0x20188414000 :=
  checkBlock 6 8 10 0x5494a88c4cb1162f308ac4c790fe3cac606e5094c1e5e81929232a5899523cbc41ecd24693252a0e23c934a62a08baca2a4792279295e305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Offset 86 0x202c1800 0x20188414001 :=
  checkBlock 8 8 15 0x7f58c34f13d440d0f274429f24e9226b538f1038a44d30513af95295625e4d61e8a8f2f517b031564d88952c16368f0309f2a514a8f8a9ca589524e52d394a912b435f2b142c445382f54a912c4ab8282c64b23246978089890b2f4851f4150115252c45ea14f11275f2991052646723c46e0a4aa5c25511479328b5291b24c5b21c4adea8092a8993a7894a8b548869f28da5c875888d1e29722c9d1113e48fa1ef59997c8fa36899ec2a5ea7ca0a990ae8292e174f28f55c1c29cbd429014895621c464d694a068dc350108ea32a78194255be53a10ef540c81c355213af92328ba1a05d9a97cf92353aab2a41fc9182a95e2f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Offset 86 0x202c1003 0x20188414800 :=
  checkBlock 5 8 11 0x7935a6f3d23a54a5288c4e1b0320e5293ef108cc6cb4a1e529b47927e2a5a9e305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Offset 86 0x2000202c1002 0x20188414801 :=
  checkBlock 8 9 16 0x13a04b8bd2d2b379224b9ac1ca7c9cc814a8814b52eb10812069d35af4174814a8811e52eab1031334062f4b3587922b051f2b112f1dd6c7c92d78a547c89d295e28ea2272c965622b058581b4a92fa4b150f5448b13c8ea529524ec84f93c5569311135a164a8959cc81c350b46d621f26b42d1b5ea1406e2fa053a4b88ba2285a33213e42966178c4c7c88144c154a25c818f280a44485297a849809f29d5e83acbd290a5a5c8478c15267b1f2a9889888957283abd4f1254f92327cc154a244971e4859eb535e8829ea549cb5312a5e98c549e23cab67c879928f94acad568f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Offset 86 0x202c1002 0x220188414801 :=
  checkBlock 7 8 14 0xf522a7c93a3e4a1558829750125e9ec8d7a41424e2a78a1a82be54a3d44b5154496b053bc2aca97a9e24a9151e248a250382a942331582886a1682a2a7120d297a9debd8da3c2ac529b50b8a92f7296a394a905aa24a97a88aa5a8982a027caac415218a8f554a951e5883aa247ca7c24d17286061266b8090d7cac50b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Offset 85 0x1040582001 0x40310829004 :=
  checkBlock 7 8 13 0x8387b174ad86a020ef174649f7ca741b636809eaa90872f91142cf521a7ac6d013d90d24f0544856a23352c54783ad4528f20db1747e0221a6d495315142f95247a1c8f91a8b93a951e60e07992c1c9ea5f0d7c8929b4894c52712623e5f4ad2736a2e0af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Offset 85 0x40582003 0x41310829004 :=
  checkBlock 6 8 11 0x948d288a366d20e4b9e62a46d0f49c2e89f23c7d40c556b0514a2272f838f210238ca4204b64b898a045d369e4a58293af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Offset 76 0x80b0400201 0x8262105200c00 :=
  checkBlock 6 8 10 0x25c7b085c6c1fa1f077a887a947924df29d02c4ee88cb60e7aaa42227b44d3343e024050f7a84bc060ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Offset 76 0x80b0400200 0x8262105200c01 :=
  checkBlock 8 8 17 0x454e52de8aa028591b47d217aad42a6562666718d2e07e499cc469524e91223b434a88d4e4a91f9dc9992a52a56204a92947e9722e3e15982a2e8ec84f946c4b9e27cccc16a878b91614578cccb59f8829f34b1f3334bcbc2547933882a0359295114767e41529475114bc7cbe0e643916812a446c44a58793f04a9f56a398f24b867236971fc7c35a3e8da268597cf70720a14b054061e25b05395152961616b611ca5a9f2369532b1ca9094a548894a60a809f30f42e22242f10894856a548f2f52422f4954552e4550d494f55a94b058d844ad5192a4f90a14997a4092e80888c152f5a9524309582a028aa36729e27c93342d163d4e5294f94b8a55491d2a56b4b1ca3c4e54b8f1548a95acd60e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Offset 83 0x10160a001 0x100c420a4014 :=
  checkBlock 7 8 12 0x7997c40ce6789bc4ad0581905446168f1ea2760227645c4cf17c8b54849182a7c43e0a4e88ec847f2448293af58d92d4744b51d909229ec148792688bd6161ea5d4047ca7a46e231d10f7c9017aa74d69911e1b49525c8f8d846e0a87a2a69097244d649a65ea1a5197886d4741765e4550e79a063c51589a75f2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Offset 83 0x101608001 0x100c420a6014 :=
  checkBlock 8 8 17 0x11b352c43e52f4693e217013bcf989880ce4a94648abe50e40cf942d0158c44ab90a42d3e12e7920a86be51a41482bc477a0af9528b522c4bd0f919f243d152a52d485de818b582cac81a430b888831e49718d0520a9f0d24aa0aa58da3c4050b7a90512b77a2680895a3e066b0c67aa0b1b4b94a4f48d0d69d7ca6413f1b86a0a78a0621a78a145d3693244423e0678c343bcd64dc06464350525421e1a9d20af15284ae7a9d036a347f45c9d86a064aa0af14cdf2f314a4a6263c885589521e51b2c4a927ca579812e8d898f20ca9758c0dca14b131e5e223c5711ab516a3cc5425cf22c9294993e52bc60aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Offset 79 0x1016080001 0x100c420a40150 :=
  checkBlock 7 8 14 0x3d448a33050872562a8291724a9aa75e2f921a859de788f5404c13c4f3438436027894d1b89aa4416360877aa028f41434a0a909ee2246d3910f2349de6243291649d10ef512d1228a9a6530560ad448a0a4050d41477a452147829523053be3611e859330579af4295e204994bc44548cc6cf13fb043491594ad60aad1328da0a56855c7f86cb486aa48d92d80a22b5415e6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Offset 79 0x1016080000 0x100c420a40151 :=
  checkBlock 8 8 16 0x23d3af91f23e51e1ea9d4c88390e78bd50314f4cc140fa49478874e91321c75415e2f960a944758220e81b054a08f276028b46c808f2f521d32a92528d92982952809f22030d2071b428f941532b10b124c1e57a94a2252a2649929295630d818992531514ac182905272919494a60a86a34a57893aad0b58897a0e53d5013c912b50f992a1a80af51e588f54047b414f92953212535a941e28dcbe1a88a02a912f8688982a02b510d5496a7cac5e61e446e2a25dcab13cc232a5868f2f11159496a4c9151e4b53c519a48993c4b592c155a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Offset 88 0x80b0201 0x8062105400 :=
  checkBlock 8 9 16 0x91c2446e067c844c7f07f4dc95f283a8d3a126204ff0304d9fe06519562149377c255b150da0b9819f244a3f2d0b7465f315428f3549033cc8d14685568ad22a7ca8d2f41c40a4225d4a43bcd3b0d07cc345292e98a227cae486844a9483cc57274c7d0a3c91b236b71f4a528cab12642ab62a1358da14b73cc28d124bd1f24c7f4ba348aab6130520a12b47d334b90685838f926d054c89b5684ac04f942445df226c9721613252044b95690c350579af40da8a9acab26d462548524d5a14e7f4450f26421a409fd36052925367f2148d2649353ab487884a54993fa1a49ade060fe8f88fc254f1b06d214ab88a6435a7655844a963644d1588a8c10a6d9891b8a94aad11b4a63e868869b6628a94ab7828971158888925d1a26d3aa32de02e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Offset 88 0x100080b0200 0x8062105401 :=
  checkBlock 8 8 20 0x78844a8cb960843c49a3d8223e479dec12450f41d728aa8ca726c2e907488f28aaad2b0508eb054e4e424d8240956f938546548a323e909f2f386a743c4fa4e91e1369523e0d64dc8d0f9298279a754e205110479ad465392e424f29522a21ca383a755614e955b888bbd073cc4ca6a889c246c7c51a430f54bd487a4656cab29d321569d2a48b8f691a344c92e70a4687a2b25518ab146a988854c8ca75bb944390f47a0e7981861e8a92e266914551f071227793af355982bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Offset 83 0x80000101604001 0x300c420a8020 :=
  checkBlock 7 8 13 0x46c70aa47ca5ac110ae51c221ef946dea2068f1cc47c6cab11e8da265b946e982a547488f5b829ba52e4352f44c44c141de8f9e9e23e4f540e1ae9429211f278a0a748b62ea147f60a945291b43d1e05145df286a5e78a36815188ebd451a2ef940d829d22240840c25e24451d8187f28c2148f3cd34949564996e0aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Offset 83 0x1000000101604001 0x80300c420a8020 :=
  checkBlock 7 8 14 0x2744b4da8ea961af312d10b094750f5c86096e4cca43ce56224970eac126636732ad2a4b50946c24572c15684ba4443d72c10c12e4ea3fc854a294296969da572f0e7112969d8b91cc9124e5631adc2e5122652e1bc971fd4b1b72c1425e74a1474a948d8da3a558851469d10a519ca90aa61a11b6091a4ccb5218285b96f1fe3655d4ca5bbe12494ab12ba9c6e1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Offset 83 0x20000000101604001 0x1080300c420a8020 :=
  checkBlock 6 8 12 0xf93cc1265bc249126412275264e6c14ac144ca0a24677c24a94a93af503fbc4a9246621d3033be4641582ad21a878ad818ad23c469b6621ea7f21ea323d124451340d2ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Offset 83 0x101604001 0x21080300c420a8020 :=
  checkBlock 8 8 18 0x232899d63a96bc511819d20818eb061287ab4789c27c897798918da87c0cf14255a1e687879cb60685121799f29d52c344493221d7225c893cc87a2e8da26952b61207f4b96e44ae44351a4989944cda51ab5e22368f05b5c91ea51264a91ead60c1448495bce1a88a12294a915660c2452a462a4be2a4a55096e90c445284c9b45b254a560c163613a1f26b2ad1e868f9264a91cd6f2b25e9da46a984da65059fc6e1ef520a7aa1a2a482ab6621331b13270a8c8f448409321334d82c6c1dc0d2e3d45bc0c16d0f264891b50b0552b94255133a5f20c18494af33bd0f569ca2ce04f41a667f1b4ac919df090ab4ed1e5191d4bca38dc3deb33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Offset 78 0x202c080001 0x6018841500420 :=
  checkBlock 8 8 13 0x1e3070a960a36519563cc5592a78c94e10bd9f85e94a8b97c860ef5226116799fd4624695c3dea1e6b922ca52ad7af9107819e241c91be57a2b4a920ef93ce1a17244d5b0372812a715485f55947073e5eb2909789b28e36172a590c35e626ca32ac4bde6519530d054d652a1566097a9590947077ac7c1c3072b4c18185484b28e0ea54a51d788928c15ea5670c3c9495695a37077a82964aa6a8c878bd0fb131754a0a13da1c8b9fc8151b05f315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Offset 73 0x40581000001 0xc031082a008420 :=
  checkBlock 8 8 15 0x147052a44d907415ea9516e28d524db94869de21283982953a60624e47c0cef82ab48692e778e525707137092945b9470d7a8ad30452ce996856d6dca90c34730b712550e2e7b4be962b4911fe56b982c7c0c150a0ef55b9ca1e286a3af5222e5549113a52f1054298251a3c83a5e51a2e22ef941d032a5d30d12f1fca349dd247a0e778449832b829f2f15283ba2f074348ba4683a1af112a52a22868a6a2f1174c0c40d2b479e22dc155b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Offset 73 0x40581000000 0xc031082a008421 :=
  checkBlock 8 9 18 0x549e684c34e508b2956e2dc52a1a7f3bd464b816c6b4a94aa325d7239814d36a54b91f642849d24c92359444a555c145295284a664b95625c609fd461fd052acbe2ac51c342a4a3529326097b5b3889b0fe5ec343f97b092ae6e07955a53051825497b091524097a5290f55c1d2a253112f5052addef504091e955186096e51902479a4829e319113929825ba2240a0af92541b6225191726c8f40e1a2550222ef93d582e95288ba6c8f1364343cba51f03252f10b78d8a57894d47c155a146c10a370aa4e50fe879de5493625b053d547204f93bd569520a20a615b877a068f0c30711eb71de93ba5164cd0f1fc8ba226b1e286ba50a1d24aa2c9b2ad5210d4162e89a3e879ea7f23c4bde255bbd46a511e10a7b23e0e60af51315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Offset 82 0x202c04003 0x201884158000 :=
  checkBlock 8 8 15 0x8f2148b42d15819e2e91e23c6264e67a7485d4b4479174ae5e899d29d8abe4878a2d3cb54784fa3c818d87505b8da064ca1e85205721268796ab90da749724c92ef12063e16a8f0e94652d2650aa5a3e81c6c23cd6419324989313da0ab2388d230cb50ab98591b3e48796a45e7a49ba5118ac141331b3e62206da5bc41a63e74c6d213e60a2153912b2c28b9ea2a8f0d647a744b50a9cc6e1e2360ed069911d26b058da2ae924e16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Offset 82 0x202c04002 0x201884158001 :=
  checkBlock 8 8 16 0x1bc5f12b40cb636bc485a3c8128c3c88f456be409e20f13796d2111b23cb673204409fe3a9f0afcb6524090f42d1b4788b20444c6de2b711e329024987f23c3fc6c368ff0b39946174d69908323c8b7ca169d111849118d8752050f264408998d9767a2648724cf111f788444e6998dc14e93691f27c872dc5d26e8abe442e0a7ca1e999686f28c8f42c4acf122474a5a44c6e0a7ca7c236859e7093a60a405f2b710a23a87cf4a382a0221f3d4749385a652a3e448e0250616994ebd477a021a42433746cbb117a9d2252908e92525d1a65a7320440c760a4441d6031d05d1131b474e6129289b51d4786d2131d22503055bad4206128a9037882461281ae44292b4a4b93a902f128c8f828f111674c242090242d1e1027f78c153ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Offset 83 0x200101602000 0x100c420ac001 :=
  checkBlock 8 9 15 0x154a28ea7d46f92a421f0b1169f5b94543c48a1e44ae49727cf15992d49d3b22d4b25c35a3c44926f15185c9133cd2742d3eb711a1ad1e498897893247c8f23e89a1e93adc1e65d359129da6572a34ac144e8fa4a8f103ec75329d23d4611d4cbc427d1f42d329d5984c8d67d0a94789978a556ef513d5c89d5196e424b31c47710946a3c652753eb50279fc1a50544a2c1170b48d1e429ad6e090a1f054cca40bb039f8492249990a269d598b52141fe16458f68908996b091fe16459cc4a82fa2d123f96a2545bc2c8b39ca41230b3990a4588744a3c2474b96a2e2d51589a4e24ef94a82451d24ca4514655924a9990a753ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Offset 78 0x202c040001 0x6018841580020 :=
  checkBlock 7 10 16 0x1073bd032d48d23a92a06a5052a531583bc427d464791320f2d43c49567295e84ad1c21e8a8ea7c3e9262272f23e663f9134fa950f1135e9d2b311e0ca8c9551d4f8459268745c6b52a8e2af92764c96620451a64bd15b4c902598955ec7e0e1d254a949f2f45e85993f2322d2b3a493998fe8792310693a949351be62a12a8714ae92ce16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Offset 78 0x8000202c040000 0x6018841580021 :=
  checkBlock 8 8 14 0x2566abd2d4e94440caad2f4939491224eb52451548456a4c89478ad2951d4649920c419328f9fc898dc14528fe478a54991227a829131b23d7af520a839325e9ea2d5372e4a944acc7986b44cb35ea2a3cdd22544a97a9f13ea50bd24d3244d0916b27485154fca42336f47d3223d1d1fc894fc6c1fd4ab98290927c47515425d3370a94a90982849cda8ea94b54250574a3c4c87f14a8e9329f4a88382c6deab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Offset 73 0x40580800001 0x10c031082b000420 :=
  checkBlock 7 8 14 0x27d2740c495e281a2274813f2b79bc50949d0382ab43c478c24f356a2248440a3b07425ea09540a8c27d02ad29412d4652a564244ad2ae956bc478a4e8486f121928ea378be5b9ee96245212de56b982c7c7894613e8112a3ea3cf17a87c9eaf15291d41d1113e28de247a530540d5b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Offset 73 0x40580800000 0x10c031082b000421 :=
  checkBlock 8 8 15 0x4faf4012de25d20546b72d4974a82ccb935a649f2d4788d240a8c97468b32d57b0508dbc60a8891112a1469578c156e2553227cb52cd7af5096569651f3395293912a43cfa1a55ae93e54622e89be445942569ea5ea56530e9828954ee2e2d4f1076ad89a227b0f6459e21a474c151156a8c77a2e88a3a7a9090a556bc496a2e8382c6d3e102b50f12e9028da548daf44156aa30f97a97a78a849c9053d5071f48f749f2a55b882a54147054a8fa5081f4eaa1205052556a54adc8709f8284bc6c9f7aaf51315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Offset 88 0x80b0041 0x8062105700 :=
  checkBlock 8 8 16 0x8a88abbd25416129526a2d60a70a1a9f135a689ea2aaf3be0682a5c418895789d2bd561dc2e60a8aa027c8834eabc21b2d45533959094cd1f8da5d0b07052d73394850b4ee4a4d925119969ac9f26df223626d312e6426f82a640de978689b0fe971365591b26aab4bbbe121ac41d2e4d93e8dc544f92a3f93636827e8eab26d1b4bc260aad0ad8d9012430d3e5091fc9d11b4150a848e690d1cef2587ca12809728f907869ae464085a87f1f09d92bbc46e0a80a124493a40a1a25a9d7c92e7f4d90d4044acb64dbe4b523e4dc8d3e2d49d09d3892e5ad1c449745aa0556f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Offset 78 0x202c010001 0x20188415c0400 :=
  checkBlock 8 8 15 0x173032527a89713e57c8d1580810157942f52962b2304b54b3d8ac0df21214d95e4ab8485a524d93d4bd2926e2a4bbd4ef8da3c5790e908b323c972263794b257c90f46d2f7aa645c8f906d96a43013d84a91e6b2262e51e42a02486168306d8aa162d5034a420d724496b13809ed5e1019f881879dc6b2bc205132be023c94a7c9ed564544cd477ca2b2f15e4551f42c94957013d8f54cc8442c5ca6a7b579327c9c297c4d67072427c835cbc4b94b1b27d218684354b212544f92aab85a064cd2d2ac26a913d4974497249533211f25ca5602f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Offset 78 0x400202c010000 0x20188415c0401 :=
  checkBlock 8 8 14 0x91a6caf2ac4292248d6a75136579fc0deaf23d72948fe991295981227b3091f291213da16b957820a872ea446b2bc5a95e0c33551c81489ec9722a2433350d0f48890a0a3d09a9de67155aa3d5707246255120fe4896a9523d0d4f97212e890d677c247a92d4a81165f8f91e4fc860a91107254d622e8f97d2744ad556f320a172879172d11691485324ed0b03fc2c8b39a5255e1b1316a8ac153e06b415128491eb522682a455625a85424912d496a2a1728948e7641e16af22c1e6895aaad2ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Offset 78 0x8000202c010000 0x60188415c0401 :=
  checkBlock 8 8 15 0x90a3c958dabc528912949557a1eb7212f314a5b92a2442862a91c94f312ab72ce12f51158284aa95e64c820a8f2e93e4c895a068f4354b2512290932529ea22aa582c6c4851582c1d5e1e6a52bc9f15e79c240f7092652af501765a99464b552a2a48485454b52be0f055b9fc7a93e819033d55e41446cab22c832652a82bd56e08babcc24789e4c85792b4142cb41232d50535a596b2108f559671522a82bd60e2430d3d4952644892a5ca130503ca0a90c9d0d47aac4861a8490923cab82a7de689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Offset 78 0x202c010000 0x860188415c0401 :=
  checkBlock 8 8 15 0x5cce6430d16e16ab78684bc84b383835ade12f50266831b428a52ac9927c55cbc4f8ab95a131b5b84a9564ba442565a8dad452966174715592f218394124e4b9572d485e70507cc0d0f52a8e12b0312f051369b9033d50d415371e55e8f8d84bc6c9b4948e89786c0c4d93e4792f05568ad0f247abe0e1a44796a30a947aa7ca11ea528f50f707409f21f281abca547a556e2d25aa66af26a9f25c13397a530977a0a8f01854a4aa055e23c9795ef525d570714a4a855a531343d0d7c84f984a10ab4a942b57a83eaac8da949f82add1315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Offset 92 0x1000c0b001 0x806210574 :=
  checkBlock 7 8 13 0x274813d9569922655b848fa468b93a55ac429dc25592e2550f2ac47d1743d0a2153a55ac54610ab31ec9725242e9a6d126918a321cf648cb385a75332505196657a3ee1075484fa44d214ea64f647c4b5054cabe162427d12143e0a255632d55c1c85a0624ca32a49123c99162549330b15e7b91831ac4a707582a44859569959882c2c2171f82946909572d242829f60eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Offset 92 0xc0b001 0x1806210574 :=
  checkBlock 8 9 16 0x7b295464b84b55a33296a329695add271f0a525d5a2cd6e0ea5bcad41425198d91b9491b26259a36b78fa9c46d0a13d5196ea513d95a3e2de62854a65a16698a1475049a16823ac7d298684294ab7040a950aa32ac792645191b50d2b24cfe9756ac429642a4a12132a72ad1916aa58d85350d52ce72105b9fedea596a488b1a084c962af57d1f90cb60f0b236415324951b568b35b84955a932369912a53ade5210d8dcfc9915a4ca9c932ccaf0a58292692a1ab7588b72bc892cc879672585a0f0304ca9cb18d88109711ba592e6d5195ab1848a524ca72c4a18a55392958ab60aef01d60a415333d538b7242a512646d4a5bc1d134241ed125988da8c56a36a75291b5b852ab49e94a3a96f2f0b7a5a570749c163ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Offset 90 0x1000202c005 0x20198415d0 :=
  checkBlock 6 8 13 0x10f279667b16d1b51a94519e6ab15e294b311f839e6895595a3fc2c12728cae892cd0755c048f885a368f2151240566063110d6f303aa43253ce168f52946a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Offset 90 0x1004202c004 0x20198415d1 :=
  checkBlock 7 8 14 0x990f92ccb6853ccad096a8d6e05ba8e5a4b91a955596610d33a369d9665ba8cab52856bbc7f0979fbcd4b4ac46946778a35694aab49871214b32dc42a940fe714b8ea42ab4a353c7c4b9e68b8a1a2690cb5258391f13555c1c1e49155bcc7f1e683add1b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Offset 90 0x1000202c004 0x20598415d1 :=
  checkBlock 8 9 17 0x8fc9c94a9c87c051b0b49351a20c992224c9ac7f5291b2568dc44f90974a84952a4a98855236418faa52b622495f33d588a509926a4c4c8a32dd4a8921e2d8499463b13d4a14a4d56ac421e2d9672b83cc44b8972dc9958912e18f841d5e87a542256e49a9a83966a53842d72541d033fa1f3185849a8c589f2b725c5392e4ca36022bcab12655ab4a72cc25d0794a64f91265392e5988d95aa7948b780a35232d041caf2e8519747b5b90e91294992c52b2124e224b746e3e0eaab8592e1315ba15255885b9261e616ab10ab104bcf4b32630b47cf22cc974885f2ccf93cd1b42a9d1a085499567b25d5b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Offset 92 0x80b001 0x4806610574 :=
  checkBlock 8 8 18 0x1e647ccd074ebe48884bbcd1a09797bcd62235e270851aa52d2164ba3e77a0e49c245393af18eab43cc892cd4e22556222a72bc55bcdc23cd072cc2168f3cd4b44e4659a342254624f3f7991e11a899d60eab80ad4484ea42a161e678be4e14989720210f251259192e6b20d4e8f2cd0724c368f920c8553926f3469073cc92892cb5f279a0e8da8d6205f1b4973867aa742c9d2124eac44e93d2c6060eaa72c612f304e9d63af1569392b4f92364ea42f312d4293a7c91b485e6b12a44b96e5594e25e422365596e6b48456a2f1316e4ba8de31f04ed3c7f478855b92654966485e683c2d4a10a88912599114e51b52a9caf11f5584f51f484d6a528d4ef313940a4a59853956798f71146c056b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Offset 88 0x80b0009 0x8062105750 :=
  checkBlock 8 10 14 0x3f83fa0e3640c0cf9212063254a527dd27f1e62aad04a9fcaf3ce1211246cdc5087f4a93f297493b42e02b51321d25a96d0908e2556a6b408ad2bc7328c29c734693e4aad652112851e41066d4a94639c248c87d4a95b1512a09f84a14958aa0e528a528d12b58dc142ce5648ca585a0e2be120534d2afb49b42550b94a0e52826f094a94b6f8d9fd0f8a82b66259a2a84a172922a10a39a660e52c6e0a253234541668d8fa0687ced0726e59a0f0b80b9459a0a4156a11f48e77017284b10135a8c40cf32cd06518859e683548a329d6aa54483e65a54a2a8502dbcd0aad202e520a202528ed052bd02b54f89ca15090959fe0684a0e82b95261e43ce128510b41aa443e520a928e7685ace0283a0ae51d22066f2026b5385b20289a36425e66b518ee39ad51b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Offset 83 0x101600181 0x100c420aea20 :=
  checkBlock 8 8 15 0x254852a50310f40d1a458e642c1420a55c7d0d7a92981a661d2869cb290d24250d949d2214a942cab4ae22f509a309d2256530536cc49f884d3d1f7981e64a96c2ce180881434204d68d7a93f4bd1f23e809acbe42d0f4fc2124f47a3ef312a2530943d1af536c8c18c879cc5f47902444e1475161a488a5286a04e9385ea4e5118088d9450105189a0685a63090794592f47ba60b1508293ce68d828c1503859025184d09e3f9a4369d4814591a445012043ac147aa0a408da8b1228f55a24494858ff0d74a263a5e622a6942c8923e22c8f8aa42e97a88aba60aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Offset 83 0x101600109 0x100c420aeaa0 :=
  checkBlock 7 8 15 0x8d48d1e409cb3d26424a8f84a542df3747a7e14a949b61ae944c9e9d270c3c7093d86a12f31231168a9b63a4081fca924cab8e97d1a1230d52932f1132499220939fc0d1347d0b2968790a2450b426064c91340d0d789b66223e8da0689c24e908143ca2559e62a2361c50b7292319264f122a48ba54b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Offset 82 0x202c00203 0x20188415d550 :=
  checkBlock 7 8 12 0x26436c548292ae523e79a6681bc4818f940c8c91f74a1a7c9b62a3d5ca1f31340de28b1f24b446d32f53e44f5157a9f32f35886be4f18980d699224af1b22a96a1644a3d0d3c60a850f52d855c14f3434f14590d0c246c147aa1a89855a249982cb4e985a6691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Offset 82 0x202c00202 0x20188415d551 :=
  checkBlock 8 8 16 0xab489e2474f14850b079789224292609194a3cab2144cbc6626d0519e8da52c28c4d0342d31848f12add315132096511b499235e2559028911595855bc6262568f244813c60679be52b0509e91280cb407336c6e0af14c8e154846e0af1146a110642d09445d2a94688d10942922404e15497c456528e891829b422cca11584c6de240956891238aa1255be52af51ea27b2b1271f82a0686905435031426d9881e2512060a7938440956476370915670a843a90f70aa62a23451a5ea90d64048587a063d50585a6566e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Offset 83 0x200101600100 0x100c420aea21 :=
  checkBlock 8 10 13 0x83bc48911685a0a488ab78a42f5046a8d058388d0912e8fa559d566e513d72a26a9102265154788a9e4915583cc1d15225e24b5294148d212810914f95e54a3cab2464b60ef17a90b17c70c5485a46819ec908fa7091a82c1dca9520610a938b69f15b519aca99188691e9f254a98a8ada8d0b2a44a8a344d1a23ceaab8383ccae57c3422d464aa052d02a9447d519563a9230501ae7e3f93ca9205464e52d3d50955a3512b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Offset 73 0x1000040580040001 0xc031082ba88400 :=
  checkBlock 6 8 11 0x10907f81a1255c55d2ad394728479b49f1fd2a1022a6230912b15265d2f525222d5608f96b9532869094555b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Offset 68 0x2000080b000800001 0x1806210575108020 :=
  checkBlock 7 8 12 0x12974c54f30f354a065792289854c845aba51352c342bce946c2be5aab4a90f4552109f2cc952ae5a74a454a12740e1aa52548fa1e425d2ab5ac142644699481116ab4a8a546d294244354a43caf205564aad499828b52730f2531507120e2282c25d2f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Offset 68 0x2000080b000800000 0x1806210575108021 :=
  checkBlock 8 8 14 0x11f0513c94a04c9b64ae54a8b542425252dbe6f1574a1e3955f0310386a12f3024652e511a8ac2484aa52a45459a2b0974bd47288dc256a2ac5aba51b8a83bad44a96a48c845a87d4ac560e598456d24889190c6423d1b7290a992d4e952c143a542568af7a83c90aad82847a5415e4fc252af543426f093a50d81ab4748a17aa0ab59880ec794945f47ab451e0a950e5254ea7aa862a266509333cd5b6f20a74c7c95abe0e0b54849181932e93944f4d6455d2f51218692a21b034cdd2f323607547975328a9d25ac154a7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Offset 73 0x40580040001 0x10c031082ba88400 :=
  checkBlock 8 8 17 0x1074bde2950a35090924284c1d2af54344252a88a1a9789ba45d24b48ebc5094bd2b82ab4435ea2129581b9472851b955214624af95795278bd40f242abd3f1fca12a4e595a670715e54c0d2a47425288ccdd282886ba65655c1c20b5b3d8e910b054365645c0d5b1508e932f1568456970941dca102265e255a54910e545479bc4fe5584fd27558f65f48ab60a2aca911149d2b469caa10a93c4ab838812ac4c93ef182a55eb1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Offset 73 0x20000040580040000 0x10c031082ba88401 :=
  checkBlock 8 8 15 0x1f25d384789021f2630cb2b40cba05d31a5681a3c8170abc44e0a7a9f295902213053d6369f11e06b2ec6d02204954354623a813d50d4fad43c82fc1d0f748811760a4150d4f83c63a38929849d4237055a93e814aab48988f20c8b205ea27cd282841e6af111f8dc163223c81434b520a89a0ef174892b85f2a50819ea8f8ed2923e56227031cca33d6363c433c741d23b47a26338a53e52a6d0e91dab4f6a115648490b85295492919531384812ac788e998a132d081709e2f54a8ab4143e5059e9f47a9f2415572d1464f8379ad1e20f0f28e1a85045c348f46e064348f2adeaa91614860e339527a80a0934934951c165a7c94d29a83c85234d527156a33e61af1528a5111508e946d4a4ac0c8885107d268be388d6ab5292af51461027d4b5562051b52c156a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Offset 73 0x40580040000 0x210c031082ba88401 :=
  checkBlock 7 8 13 0xa32ad3578855bcd095ac3408b55cb50d21a850650d7499683da7c8b2ce1af152845a8c234a52faad6a122654243dc6c3b8beab2424b5221332d52a12f14ac143c452ad49f2160a7488b2a4ab51835a94a927cab2f8a914a7b0eeab22c27f0746d052a65a27ca986d6ce2156a322c295d222d4655c35099b88142449d5650d2f11a9ec6c8b78c1428e365488d14b2d2a5e24096f55c1d2af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Offset 81 0x405800281 0x4031082bac00 :=
  checkBlock 8 8 15 0x52c4d62a86c6c871124eaac4494b032a269b1b26c43aae2aef04fcb62220f2f27cef8492d13737424a704093d1253a464fca48d9024f89f52c7e1af324a7287d2150d24a729b6461f51126cab214204ab9cb9488c35122da7d2752d4341027d559c24dabc8693b25027d57333ec462a09d3b8ce4690eab83c048a85704d29d072b94a8927c5391283a347d8d835a37112961a25f3b21e6b14e434e31b40887234878813b90e31a255705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Offset 81 0xc05800280 0x4031082bac01 :=
  checkBlock 8 8 16 0x48d0507da493a86a171529496a1e8a8571094c51a6b27c7f8d879c6ce6294a92348da24849124393e52a2a8586a9c1b4e60949b4ba7319c4550d38a74fe1cc4560682a132d1f4a1017e36738aa7ca54350a1fc21705539cd12af12a0db1143d1511b0594877c2416e4a848ef8ac0d0f2224487d45c678a94b058d811b3d2ea2b034e82963e7120647ce2a74561a9b01de9b254fb0542d0d2762a798414ee8d10f3b95e43a560e1332f89e8d29c8abbcaf08d436122a9c512ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Offset 81 0x405800280 0x4039082bac01 :=
  checkBlock 7 8 15 0x9d0813993a950871de5a82a1aab1158da0a86a02414ef4250b0fe77844c24a582c6d0153885a7ca528450c1c1258ad34e184a228694a77925435072960b1b57a1420a572963e7790e0369c4ae8913aa53f89b47ca54f84a936449c46709fc7cbe43c1c9f5588dc348125e8fa1a77c8c70a954ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Offset 83 0x101600085 0x100c420aeb20 :=
  checkBlock 7 8 13 0xf522aef404aea2a7a9de80c4444a2a4550f225ea77c6c3a91a4084f47890bd50d23647e430552bcc52e0a8488d1ea7791e3ac4496a130544905217118a843c9e8d2249142c87bd56613a489d4479224d90e7152ba40be8b27c8f26e2a779e6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Offset 83 0x101600084 0x100c420aeb21 :=
  checkBlock 8 8 19 0x8f14a0f295a3e0e09f9ac24a511f1543dd30510747bcc44c9b8884a9225f7984863a96a5470a3a8f07d474c205f84a1e7139a360e0f71112247d0f44d1a578614551f07030a3d1f83a4ef33ac0445a0e3891b43c4f227113d877a040ef29ba47b4687d4343bcfa8114547113b84d546a5444889d2ef22241c77a8c83ba51152bd48b91115ea59682fa3c88a8c57ba4fb058a91f41c1ed5ee93cc14a84a3479c34e28f8588d11a135519f447a3503070ea49e0af321a3cd2744c3cd134091aa33e91549deb1180a2496a42205ea5290f47caf22690c04f61077094a46bd4043e67153e925079a9ea8e9394a5c29291b015195a3d490883a254b0d11240c05e610742d597ab8486892c3d1b42c85c35ea41e2aa53bdd29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Offset 79 0x1016000801 0x100c420aeb240 :=
  checkBlock 8 8 14 0xa522a8d88f46d1552ba448622242e92a54af32464f4a988884a432379c04829058da1a808a1528ef15a7494c7495a7b0ca40a0aa3074cde223a5ea2149523a812960a86c6e2a7f02da95d22349ca961a0b346ba48f46d151152951e22ae122aa574c2dea77859872cd48d38672a30b23ca4ef380a74399372e91a869338d923046c8ca528a0b0b21652a0b111df1b4790548d5a08d9345d434e652852c6d1f0523e14a8f2750d41636f5748406ae9b08f9090a4da95e6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Offset 79 0x1016000808 0x100c420aeb241 :=
  checkBlock 8 8 14 0x4353720ab32268d9de435133bc813fa8c103869de4151e9b7483ec144793d7acdc0fae94155e3d5471b1d208751d7d1b2bdea40e0f0d44c541fc8da24f61132b1ac1d6067b478888af22dd289a4b0d4dd670b0e511542d1e7996647d46f59c851c34f544907137250e25991e4d95f0d206778a340caf2cdc31574a7440e1a414898d9de088a1c92709eb39082c36228947821e16f509ea3e6b21e7244c34525164dc15e62244da347f1424888b3691a8f1131172ce170392a2a9d27a57a3e87882c6d23455217a9e620a2bd133d15f0b81c35d2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Offset 70 0x202c00102001 0x20188415d649200 :=
  checkBlock 8 9 17 0x1c49e30902878ea3bd0f819ac872a48509e429012d81ac9e5718caa1ad0e8f040cf6224352940d1b569d20c6f540d1e0f547a7e8fa025b23a4a51f7aa02799ae465f0349364590f291e4852a546444f53bc5661b057483a51e409848194674ca6620a3a5c95033cc96ba4779ea405464053d79c74851d23d63647e1a10a6b408a92ae27c0c84c3d1f11919b408726ce2577483d5094396d1e1027f3bc4796c9b51a2421c8fa1e43c04878c643bd54610394a170d087c0e529d425d2b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Offset 70 0x202c00100001 0x20188415d64b200 :=
  checkBlock 7 10 12 0x21a384e5819de9d10943a3a3c8791ea898884a4894e64684cf53f79c04358b69d9363bc4da522aa0e8f11e7f222212f34461a4089b47a26023d4ef26c710f38683c9132380880a6a7995e0e8f4ea8c41cde0e93aaa61610e9b28c8180877089379ec05f489c3033d652e928d3ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Offset 70 0x202c00100000 0x20188415d649201 :=
  checkBlock 6 10 10 0x91a3d364ac04798f53cc2890f8aa0e79c05469d42c39871214a39688f23a4d8bf230815190b1ad1f152ccba3a53aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Offset 86 0x202c0001 0x20188415d70 :=
  checkBlock 6 8 12 0x819b50f41d330e9838f14c93e9d083a7437a6c86a529781851884a5c9926c9f55a1a790e986a160ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Offset 78 0x602c000001 0x20188415d7100 :=
  checkBlock 7 8 14 0x3e4a93c42c5292bd2143e0611740a1670906b122e54a960e4f841c4d0f11343e8a7b13e87a8d031572d07b8789f51c5df31511a96891c3d4e0fc7b8181ec6f46c0d072ac81949e22c4ab48c1471770a8a87a46f93c47c8f98b90754a962a294b141c9f85c34146a786891947334561e2ac559dc838392727e16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Offset 78 0x202c000001 0x201c8415d7100 :=
  checkBlock 8 8 16 0xf5057a463c8af489630305a07e5d48c05ca7c897a668ec3c468f294c2cf97ac9414b1f9c8491e4233354081fa46709dd631523e3eb944a5ca5893257c9602092a7caf93a1e7894b0d08b9ac928e27b5794e1dc8bc953f157c81ed3f15434266031f08b4c94b0f7aa8c4c9620917aa6475204e142cb12465894645c063e226588e2ab8786b2ac8b4b91342c41a16a50d685ac43c480c850f42dea47d0f2c5134bdca99378379ac7b28d0b266e510685a955f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Offset 78 0x302c000000 0x20188415d7101 :=
  checkBlock 7 9 14 0x10b47c8aa95010b186a140978fca52743ca5828ab1ea0de6b42e06a72c45151a368ab43d4e4f5213a88558c064a47c1b42c64a89a365303216f504d9634543ce61630f55c06229912958a2a29dea11b1f246246b18fc34af43e0204e63e6b29c9f80a0a992a4a578a8c4861a0af52bc4992ad120a0a0a6b4cbc4ab8090d42cab28d6307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Offset 78 0x202c000000 0x20198415d7101 :=
  checkBlock 8 11 15 0xa796a0687a44048c96966b28c9f8094ef144428d0b2ae12b1022d4648a354e1d212386a0288a9cf151a34ab5483c50f4860e8889f8def14688120ef142842c1d1144887a0b45484eb01037c3d1135a1647d1142d0f46a9d32f522283887aa5d22265593e88c14829e2f5090ba61b0b090bc50f2a5112ae0e1747890b0d43cab748613d50741427dd2f151c55122aea2a3f0d4547a9e28e9569909ec550d429569088bc2d22455e2e9538409531504fbe62a47c7ca17154290726ca354c3562a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Offset 94 0x20200cc1 0x201882100 :=
  checkBlock 8 9 14 0x11e49cb52448f2761aa511514596acc9d2b4b77891514a43ace1a7cc4c4e9123fa3222f2b10b197c889a14953e5e227447a961ab9087acd294de26809e20955c90e1bd5a970874b91e5a95ab323e9e8c2a53e65a12a872851f11f47a26a52b62a116b323c5ca8cad2949a875245668a849245425c94a514a51851556a5e1b090536534f89a1e3c61a12a5aca447a5e5750d4d54a4a96a51c9d0f8484a93251c9d2b40494ce45b9668696a95cbe2af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Offset 94 0x200cc1 0x221882100 :=
  checkBlock 7 8 13 0xf943d36438997a9c22943991e4fa1ef544c544496e2d45aa551322a5aa8dea0995b93e4c515519fde30b1e28a9c28495a5a9092d64211eb30fe9b27d0e1153c4ea43a6c379158fa5c9f89837d3d1f102b923c25d724561e858e14250f839fd470110f26e1a26c4792d838479d61ab9789de227191fc21d6a3fa6c20c9f23d46e110e4492321d0f4851e3c52121d134b90751ae6029d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Offset 90 0x10200cc01 0x2018821010 :=
  checkBlock 8 8 14 0x51a3426c2491c3451c1c16e599346d4483190e4aa3c86c1c7c8be5b8fe31a531b49c5429546548a53cd265bc2c4552321d134d8a196647a1d0f13b4a5072250250c8f2cd0eb951c04439729b887a222766d8acbd1e2cc8f0de47a4d524a91349c44926b929430a1242a2a44a268751bdc8e841e6274a273739895244b32248d9481f301a2a528e9ac729ee87cc47ba1637a1eb3408912ee144e6899ac206ee9d9361e49539cc49691ae98d83cd0f3dd0b4ec46a504f55d2991a364f515879117b97c12b093ce168784492a3c9bcb7a4cb78d9cc1ae2a79a027ba1d1e3cc234a524461bcbdc368451ccf21cc6d21d02184a92051a21c8d22d4b3d0a948861244a94696142444c97c1d3f96ce4e540ca44993143936535295494d1c46952c561aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Offset 90 0x40200cc01 0x2118821010 :=
  checkBlock 6 8 13 0x1123a9d2a542489a123290286ac412644a8d7258a2701212098c44e952a128993c61172df86bdc8994d47421cf30d8488da2e89c251d4d92b3a5132730d2254b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Offset 90 0x200cc01 0x2518821010 :=
  checkBlock 8 9 20 0x22d6e37d0e48c4c8988981f9b67635d36421267d1b48d244a914eb123d1598843cbd170b3439454794685c9d1388a9409e95a3d4a2349159ae429b1f42e42484f74a50b5cbcd072524f52d172ad9284bcb183ca61a45d1d2c5077794b4cd270d653c4c2628f52c54262932cc8f3e9468a859a8d0e24c0a72cce26d15e5e8723d4a48c35ef0923e094c450b90c9c43ae5070a553a170979b942228ba17277989892a599223ec4c24e9d9b51e4e859c4c1c50e47c9e1aa57bba423d668389323c9d3e88f3bd071f4968fea2a751544c4794677c250e11d49c874e92748509478a32c51386c8c49443d14be4491f84a3a89c553627a9090f2320e7b95a930874864689a6cb30fe839364e9121bc37c1c7f499232cc891fd0743a8d7301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Offset 86 0x200cc001 0x20188210110 :=
  checkBlock 8 9 17 0x4ba4e9d5c9c301089962751464ab86528d8f224ca525c518854bc0573090938489ec05135cbc406551a4b094b513226928e151a760210baec25131470178c7420249947097894b151270589f66a92cb53a28d1d146e154825c8b3a946539631f4b48b96687a4735091a6cf325848df44e2a25ae1294b922e3c892984a994a03097992d1424987f4bc240fa3a9be4ee2693a2c4bcdf369469784a9413a55a2830a5d4ab97b81d627013dd0b274109a29e45d8f9131fe02518a7047cff093ca267524c9d8aa6c44d365b8552752e51ae5e30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Offset 86 0x300cc000 0x20188210111 :=
  checkBlock 7 8 13 0x4a50b12989846ca6168388d10f45a961aa70f585a2a438839077aa350953bc442e1212b1f29dc22169178899244a9093a3c6b858e15392e957aadc1370921283c7d262328f04869a6170836a5e3e25de30d44c8fc1d3a44c24d0a47a8c5bbcc8384cc74436468f4e96623c7f4ecb351bc616b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Offset 86 0x10200cc000 0x20198210111 :=
  checkBlock 8 9 14 0x15227c6f43ca544c2c21d0a3a95213e5191ef12a51b011525189922aa544d0e253134553f4cc86a2b2f4b87d11146aa4a509142c855291a7522287a251ef710f27d2211ef7548f71d24cc2ca793f137890f21a96a454aa7089a1af74895206d3990b3e9221f5ee992a50a44c4c8a724de26b053c350b949131330b78ba4a7854ca61680885878a73c4a986a22f74687d1153fa7c973dc077369a526a90d248a0e7ca9d2ab711a2149124c951e483a464aa3a4796652a1aa38584c926425134d91343c23e1691a261325d4d61f2d51a160208987cb50144d112128988f4aa8c518a385a0289a1e46acc858b323c9d90ea34449784a95eeb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Offset 86 0x200cc000 0x21198210111 :=
  checkBlock 8 8 17 0x22a10f158980d71146a5ca32029ca0e78cd449d13788879ec7f08da2a423fa5cb180a5285a0f2503dc068a23d2f44c8724de27ba0e755ca7410d23d0f45a2e61538a5a1651a3ca9122399461d4834c51e53c35ee8389d11744d0f3986d8dbe50708b84a0e4c414e5daebdd093e52d1ee74c547b906358e2a336879a1d3a54c35620b10599b50e498551b4934852ef786a170908fa17210249f48d1cc6d4b946445214b53947bde1a9d21572a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Offset 99 0x812065 0x100c410a :=
  checkBlock 7 8 15 0x2ee5fa7aac951fd2f89844a8cab22e1e2e4ab12f0d2cc259671394a744480ba6b7293e8924d3a5b9662cc8924d4a1d252c3d29444899563d9135292a9d24d531512e8a84ba2b13414933cd5210f134450f5c9670112a2953a49847a94ab5985193f43c8f52b948791e59a7572254a34141ccde4f92d46ca547a4d530b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Offset 99 0x12065 0x108c410a :=
  checkBlock 8 10 17 0x2e44793e89aa5291732d43c9c9124c855c4ca359859ce43e90e995887d0da2f90ab154c543e9394652712f134550f4e83c94643a65665b89b23ca328a3fa269d0974e88f51a4c598b38990f2cd46992dd72e50898da8ca1a10b0d4661eb18abe4e906d42c5492990a1e9d86886891c35729d119528909428e9273f4949527d0d43d1955c2dcaf30fa0bb1f2556e09b5c93e548ab3947527c3aaa54b1f4984caac45526a92cc4f896a2b2b07328d72e527d26a5858b310a598eab9808f91f28d9bc41a4c256879b62a95085484a995886916a32561e2147d2a4954fa956305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Offset 96 0x80329 0x80630850 :=
  checkBlock 8 8 14 0x22a7c93aa508d27511559725293ead1ee1ef29748b9111474eaab8088d3dca52e5f2b508d2550e033c7d3154932930ea5992e8d2d572568b911d4790e899570904aa7c95a3a8493e8f8581791e45cac2827519d2a12b398bd0b47c7447a4e9f8fa4c98a127ca324694611eb942526f752c140eab94e9113e50525546415111a5524f88912644ad4249392a4e943ca4a063a2a4812ce229d5584151e558799bc9f093a13053987d4393e8f49c2c1c67244d72548a98a85190e8f27ca944e169d0ce488915190f424912427d2228a9529d47bdd4af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Offset 96 0xc0328 0x80630851 :=
  checkBlock 8 8 19 0x5683eaac27cef4d96ead82a1a7a852bd4f1265131516e26d6a414f32657228c93ad484bc42956a1ec51a94b75cc163e3d43e94249c9b8dbbd17212b78aa4c485110938ec35e623b0f167110895a9665cca44752943c8955c55ea9d0ad8a96611f1f44c9f43412d4850da69cca3215724fa3255a4d4a1ed271728912147956829494849d8ea768c88c97282c761a84a95e62dcb3157132b456a0a8f91259c241fcad4c8eab978849ad4b928c87a2aab156b311e14cab4387d4252a2ad464fa26a57ac2c21d0524d564156a26487485225b82652e87a2a5a84c9cd66ab8989495a59ad6120898ac44814d427502b52ccb77a9052dc2ce261f4b328e8213a91486522cc7b82a657301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Offset 96 0xc080328 0x80670851 :=
  checkBlock 7 8 13 0x105444b913182a22b509b42d0f4456a51874cc497a249d0de9328d135485165288a5e9d11141a1e48a5e3aa0aa959a3412b051f48891187a1a49a351354adc3a82a6430544d0d456561530d4252216e4591e23d1228c8b4ecec21b394546da092f45622751415ca424ce1254c161ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Offset 96 0x4080328 0x88670851 :=
  checkBlock 8 8 16 0x4296af32125a922829f24dc6c1d56627d4a2ac8d08f5993e5188f28d7255952a58782ad2f690ab87acc2a4ea909e643cfe221725496a59c44259671394a744ea1a0ab4e9d4938e854887a6c8721e752a55659a762226df20612a47543cfb4910f5a9573315616a54cad33425de4fa4c0b287aae7214155c3c9f449529d52c5416a9327d3a51846a2682a7ca31464c60a935487b22423d2a4c60aa95b83cd129d244448fe4553a9f13a4d51144a0b0f558a928c5191e9d598871094aa3cab27c9144c4faa49f83d9aca387a262a53e47a2449d1d46e0a2a4a35c88f5a9569321e4f91e89a754b0b0ea5c84f9565c9d4b3049e1687d6d1355a053a166829f2ab2a56b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Offset 90 0x200ca01 0x2119c21440 :=
  checkBlock 8 9 16 0x242b9061468913cc4991ea952894c3c871fe260da8d2628792679a22a55cbdc2c4ad548949628921e58a94ad3dd2314a91c35e623a56c5449de687ac5df0901de8979a1e39ac6128684351a0fa8b58a2313425eee922a899131671145443a2654c74ea10f55c4c4d5570944484c74b9408ab42444a1c732a5630125e7488dbbd0d43ce915652c4e2a8089291e4990e8aa6cb33cc425134564a24af343d094451544e1aa5405ee0459f672a143c9ca1f0921e799265ba9562f9095558b10b14ac54f92cd018992543cf32b6122b57222331202ab11d49d318fa368b9de0548ee3b1595a4d3623c938750ceb9958754943e91e37c2d153e63a79a4c2a41851e97a7ab9456562a41d53659ae48b3e61e8493d4252b79bdc3e5091c4a93eac54b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Offset 86 0x200ca001 0x2119c214410 :=
  checkBlock 8 8 15 0x2ad62ef01e689a235d30a2d4a13b42e9aa54a5118abdc2264fc74a38584569e8fc4cb9425eef113608551ac49926c975c96609d3ec4cb14462a0549327d8ac4ca38ec041733d58a16788a3222ab0fa48adc5cac60213713444b9222b70a184972b109121509518454c285425360aad367679c2516a57bc345894908fadcab3c4fe992148b8a8b142cf7848369e2ab0da991274462b010f14cbdd3625ca32c5721198a8a322c9b84bdc2148d5184bcdb1914d44c5b30c248545ac54b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Offset 82 0x200ca0001 0x2119c2144110 :=
  checkBlock 8 8 15 0x13e24f3377a4c2a5de4fc5427d091b519474ef087a8443ace7a0dab12dcab3dcfa8ec4e2af9036c244fc55620db094842a49d2ac8f90c2de609ba191692c3d1113b26cb722e1e9c95c2771f4be7279a1626c26cbe3d9465bcec4ed16f32ce1f5f22a44d5244c49aa4b7489170e64da1423c6f22e772f4961e2e4a908f22e5e8bc25e66d7bc3427d5247c9f44e123bcf306742ae45193e1ccea1bc39a3e162371d8aaa52643d2b26243d3384adc1ce1e21f3d42ae45b87328c9b478ea5990949aa5ee05363288cad0f3e4da3e4fb1548492a221254aa2cb7799460faa34fc24429264aaa56305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Offset 82 0x200ca0000 0x2119c2144111 :=
  checkBlock 7 8 14 0x28e44c9b80a160b32464e8a9727503eacd231fc8724d72b1058acd724d926f70f75c962f386a742cc29ab354ac6264d81669926e6243df28513659bc4971ee1d526a95c839a4c7f09384ac407d3ad35524f93643893265727b033a6d261b5561327f13f095b82dc6d2add2549f436c25631525d2b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Offset 99 0x211064 0x100c410b :=
  checkBlock 8 8 18 0x86a750910748a1255b94044d232f9dc79a69d242a9d1a25283a34ab4e84ea0239c1d1d0771f49122c97808694494e4ec4d32f5099c750e14e878291d14e599567bc144389ec4d07539ee2ad1d8a90741602997ab044d4852027bbd51a09d0deb326e2690c042ac7f1be167a94d47e02e54c9f2b920a4f87727c1bcd6b34c8499025596705848e543425e027ba1683a3480894c4dca9948882a1a7bcc43dca746a5c8983f97527154d846c7444e02859ee995cab49aa8e1229f2b4ab09aaac83a8d728485d899fe164551d216910758692328e16b912959a468a97248e0e86bd53a4fc4e61289a841dd2ea302872989bd430c34f948acc4ed054b9664884ee5a975cab5eebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Offset 99 0x1811064 0x102c410b :=
  checkBlock 7 8 15 0x94c35110a72766aa393988aa42ea2a206261067d1ce229912b109434ae4893b274547b47a945984ea365686a2a82a224993320a5a6228d45602b512e59a1a2a4b5888972cc9d4453284890c35091469096b1152ae42a6228a90516644d3b114c8b92568f22a9d52b042ce564aca386848cbc9528e120b3959729728c519665296a9189a0abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Offset 99 0x20811064 0x112c410b :=
  checkBlock 7 8 12 0x1028d3849f949825844ca2b453053ab30994b98249c1bc813b92e9959936b90a37c98225644a3c46a22a09329d598b33e47c98288a5690a65722226b4aca34840e6b3304f95ac15570f14e10e90a3a7d5582066693051d4e669590eab5a843ca33faad72243334acab1cc2e6961ec9799839a9c974cc4d6707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Offset 99 0x8000811064 0x312c410b :=
  checkBlock 7 8 12 0x2aca7053c86468694655a941134bec2429f53223ce952a741f49d8e89511311087946224abe55610e9d29c5190e8952ad413aab27e2211b49ad5f244d1143c3eaac48e263ca42b34c83393f332d447a122d5d2a7132479d29d52b045a95625c9f021d1e1e8d8b28494aab4487329452a264a9453abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Offset 99 0x811064 0x80312c410b :=
  checkBlock 8 8 15 0x4450541c13e7b4b9464752b39448a7ce12956614b413a4e11d3251c2919d31d8782661f4148d253860e23c146be55ad48994a4f91e27cab2d50ec13a42f9c20f64fa64ab3e8a52ad52b3888b52a4ab43408d72a564fd156713145898929673348d1d51c1e529d0a527e2623472a6445a949f8789911341d0f4693e48a74a502461e9d3592eab999090914cc4c48c1e5224c7f2a47c9528d26c4e91e319360973d529570f21e91083ccd13409114a49b4351a9e94ae55a827e224c84fd1e0b1b44d0f13a5290e8289f899228383aa6447a7c9a94aab87ccd82a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Offset 99 0x1011064 0x10ac410b :=
  checkBlock 8 8 14 0x13649ac4b313a49946849095989327582a508b45c8309ac9cea8f29d4a28b112862a52128e722a4a09669d3e52195a95730d21252a3e86a0305137528b9589022c481266022265c9368d0619c9721271784a961a084a04a9266628aa6c08ba8e1260c7d02a582ab42ce1a08723d27274d8c1202b1898f911e3e5364895256c357224c8a9134d94e5989894e9b2ce1b2b2450552ad48c94a43a2a15a8527451acc4ea957229424521a6a2a971224a55a95ace2645c8f21ab97ca0a2c55728c25ca38994992a1a91045a94599dd463f8518fe979230d12f45cdeb94bab612bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Offset 99 0x2011064 0x11ac410b :=
  checkBlock 7 8 14 0x182849670521e3a58210f478e64fa149125a959154152d8ea0ec153843e5a8510a51c55625ca942951221b0f2ac91a1e8970a3a096a303ea7e5a27cab8aa0ee142562bd13114649ac495a1f1552841e529308794a2aa710e48c063a22e51aad72b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Offset 99 0x20011064 0x13ac410b :=
  checkBlock 8 8 19 0x29d3370aa521242b1304156e15991307f998f21e63217532e158844cf291226e147425d2743c8ba1e8991eb346ae61a9d037a66260ae55a34899464f9569d1453993a55a65c28487d1361b52743d56e101ad664da1491484ba23227e599265ae15654d0ff212448136824cb4653e87f41d294ea6572e513a2061a474b184849a4e59956a32648696639533134891d0791fd5689a1b1525d361058b8e543535276264c9569702328199c151372a3b071564f9622acb14eacdc22ac1ad1a44d324ea5d72ad0b346902225154d81ee7e42e0e60ca44daa5158e8515669121cc11cc10b839f54644ac49b8989d012d11898f2774eacc8710e9b2b43f82cd1e8bcf4ea244395129fa8cb34091726a790b3358f244c848746aad72b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Offset 99 0x11064 0x33ac410b :=
  checkBlock 8 8 17 0x2cc8b47a36a526ce187884a3c3e94ab5729821564fa6c8741c4f96b1338421d135a89f5ea262a11e08fa2c763ea527c26252c7dca13647a1b1f137298ead441e2a4549b109608a9aad2e3791651a1aa521272952e18fab52611d23a4fa3d26a51464faf40fa930749d6a68f52a1eb53847091b4353e2944355272a12e149a52ad16a2b612132c12a423d6a8923a98a1256a4d4a70aae16226e110f434e54593ea510f27d4ac11368991d11e4dc3ce552ad425e3645a264f810a6d4990245c250d2654a2a50723e89b95c2ad5380fb158db84ab1d298a0e2949941c2650ab3899092d50254a5241e363848d41cb355c3c8481526fb394ea58da525597a9f01fd5689a6ca58a8b32ac8fa528aa6ce108b19e3e8da4aa584ab56305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Offset 99 0x412064 0x100c510b :=
  checkBlock 7 10 18 0x1d48527c90a3e8794ea54247a89e92b1f20e25440a2c8552a9dca80adc0b12752552c861a43c14590c450742c9b9fa5e86a1e43d1e9d7a84352687c7c242978390e86a742953a54843a74a9499570b72ae41fe1213f2fc350972887a1235a9c979791d24b0904ed661e4ba4e4650784b952a1570913a296130d58ab411f90a3b0721f0d4e89092aa514aab12a9f85a022542849d3f8fa4692aab27d62bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Offset 99 0x812064 0x104c510b :=
  checkBlock 8 8 18 0x1d4909128d21629c8955b942acfa129868ca47a9d1aa915685842e5a9153a94245561de162947b0a7858e9528f640a8a5f9f8753948324639626a797880a1723478790eea3088cd51555c4d3e9d04860e8da1e428fa96b94e9156951ca428da4ba9487895498953954ea98a81f60aa93949180adc7291341c20d330f20e1fc8f4451a41d27294e91d23aa922687ce4224a321d1342887475134ecb45289d295261fd56898875989d13a94a14a951b96162a45490b4154b44e5a8523a4f48f4b61689a1e83a7408742952a385a1e43d072ce26e580ae407f3ca544f82eaacf252a262a2444940412c5597471b493e9a9e44062a4fa245190e4792e8994aa2a42b914344c4b96647c04923c90f21e47a032341ca55cce53abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Offset 99 0x2012064 0x10cc510b :=
  checkBlock 7 8 17 0xe94050d5885591f1521e55ac4b94ac14849095888b10a2154eb72364592b0a7428da4196f0f27e1a32ac4ab25e2a48a9446d0f5196e4a90f5095648d0f13e87c4d1210b2d113429571580821e5a10d1f61e8bcb53e4aa142164a8686f4fc24285234d88343d015190d4f92a55c5562bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Offset 94 0x400240c81 0x2598a2160 :=
  checkBlock 7 8 13 0x44d194942266b93a448ea6a8c848e733587a748c848e2658cd53a368491632946494a2412e8f96f4d8996225d46b942cb44350a0a347c8c96946839672924687c366a5589f28d3d2c64b090a344d0a58836a25562473341d3513d44ce3192253b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Offset 94 0x400240c80 0x2598a2161 :=
  checkBlock 8 9 15 0x10f5c91f49d3359a0ea9004fc44eb4559c9cf2514b12ad5251442cb50f5c91f44c25e3eab222519329f2468f96641d1748c59ce4f28c87f27d3248d0f53c9f54ac62a9d2125185ca12852464a2451f2c4519630f14348c9254846a15732d12396c261a24e25d728394ea943e0aad0ea538a721d1e27c8f558752525191e55a35520992791a8f91e7928d132164651525e269f4e8a2c1414543e3f0d2ae0aa92456e1fc9929a919664ea1a2749120e959fd0f55c4c83a4e59c1434841cfe3b92e37cfd2643d56598974fa8d5a4cc999e47f15256c141660e9191ea32464cd0f89a0a21e7707d49966369bc8c9fd46991028392711f0f3e90f41d5aab09392f1f43e0ab708f559134d83f9f48923c8551849a0e91cfc859fc8ca8a8f4ea1d72e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Offset 99 0x12064 0x32cc510b :=
  checkBlock 8 8 17 0x10246c45a956e1d4528fe4bb95720951d4b7548971fd0748533225cab90818493310737c6d095490972ab52612147a9446c934c88f2ad2a2ad4ab78a855aa423cab44a950d07f309414250d4b50a43552ad11a5288f449522a47f90855a3e8928d070de05d44aa4734652128d1ea52cdcab98588d29427a554a94543447a1a8552adc849524c50d25cab72ab54e29c90946549bc9323655972950e936a36869720a324cde4fc6d0d2e50a10f2dcde4fc6c4fa3687a5a90c3552a5015d0aa584ab56305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Offset 96 0xc080321 0x80638858 :=
  checkBlock 7 8 13 0xb928d3a5ac445c96a51c1459a1e4aa22518a3222b33e90f454810cb114ea6442d114249143c959f51e28c95a1ea3a3c975c90f45487841a1d725492f114ea9409985a428492282a1ea547880a3d3f1bd2f44d0f518a31128f43c47a7566bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Offset 96 0x104080321 0x88638858 :=
  checkBlock 7 8 15 0x14eb52a40f18eae4ea9d1e21d53a9f04550f328f289889227c889953114ea0a3e56aab0b327ca7789f249c875c91d0eab32224991eab2a4fa4b48f2264fbc444ccb114ea644f92e519e25a87ca44750914f91e49d059aa255616490a2a892653abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Offset 96 0x2004080321 0x188638858 :=
  checkBlock 8 8 14 0xa39fa4c04f5597c4cacca3a78991bcf128c4cace7e87074c750f51939244f309e8d8fa74851a7274965e35f22b0f559fc3c4789bcf3a78a51d2599d4919f84e92a48a94ab87a9c10b055496a0c71d5194e2444749140ad5561ac95245054c809c9eba4879ca8f5314f1aef691a4e4f0a74a90f7490f82cad4a12a5a8752249533cf43fa8c4c94b055ea3c14ef146ca98291e4a8a724c244a31ea3d4a558ab01766a79558ce47a24f11fca35e84aa3cb32a449cf12a63a8aba53a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Offset 96 0x4080321 0x2188638858 :=
  checkBlock 8 8 15 0x4744bcbc2f5e24890a7f1325297a2947ba192a24e9159a7c4c90a5492a748a3146bd2651e294992a4954f8ff0f0909fd0f4c94a3a9252cd7b070871967209f1e92eab4490f3cc975c847a5c9f4c9531105ac448ea5f058d83aace26425e62049d2acb527223cf942a961e12a99040ba63a226224c8f95aaac46e0a43a267891e0ba874a8a94ea7c22c873cea69f92e475134ad3f46cbe878276aa474f90f21d1ea599a9c24cea0ea87aacb52a42a4ea9d888a728cab14e87ad5f214e599563a9744d22643a74519522a4ea28cb3419f5321f50708f5ac6c3a93e9096a25a8f87a9c4767223ca329d324855274a754a1bcb52ac27d563996a47a12892949c93244a757b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Offset 82 0x200c84001 0x2118e2160000 :=
  checkBlock 8 8 17 0x29d3a2ae161164fa1f3d1d30b2e6131d2f51104bd4d1728e329b85a93e4a20cad8a88f29d0f2729588f419399aa1f1574bdd0708da3cab3a4a38e825487424c274a7a39c748ea271553888a27250a39da2687c55eef93bc465094749f47842a7a548ea30946b911a5686128d729727c06d3a91b2795a124fa428f08fa426f5c81853d95c9d1b4251d47c2c47c9f28d0b8d8975583d47c55260c21852e810b5484de518a320c0765f99946ad4bae43e6568792b4697a8f7b883a274f0eb1f037a1c713696a4fa1e811f2369618ea3c226992b4934293e4ed1d27d1f1b12e0e3094988593d174552f1cd0e87817cb284a1e6d47aad4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Offset 82 0x200c84400 0x2118e2160001 :=
  checkBlock 8 9 15 0x24ef74987955947013c442de28893a0939e9d52528e031d09e9ee569d41e50f44ceaab03aa1cf74795a4a4224911b4e72d09193c75568d809013dc957cad423ca3265264388911d4782ea3a814048949aad6a0214be714b825e8a9692a3710a8dad4a3378814750925c8fa16f73fa4d5a0a656a5c992d43f8f343ca985817e4e3fa26879ac2252e54c7c88a3e02ab09721e022a44cbdcea16b2711e37c048343d12b30ea19c852f85f23c399fd561dc7f5687723cf30fead5aa4d1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Offset 82 0x200c84000 0x2118e2160401 :=
  checkBlock 8 8 15 0x10108123c9f4ac142365280a2240495455f2b51f22acf920f293c602bd15a0889fe027caad6a454147472b5238abc412e4b55c057a1e250af4b5274a720a7c87d29c6b80aac53cbc4a8ab5a88abc4f73e4559324ec048b5e9fc74878a34818290b3e44e8ee59a47015ea7d0f13094a356a4c885c94554b5478b51d5564ecd45a8ab9ac4c4c92194c757a74894a031d2f5f29102e902875394646cf10918ea4a82aac9f5687b9e6a123a2530779a021f27320522a72b449844c550b404fa1b51d2027d4392d2031d48aad6a0a127eb2ef0e61762683a3e44a471509f43843aaca32cc9f2b5e279c2c2cd2e122874f8915196a174750ad1f5222d5133555c0413548a5ca15989151bdd7b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Offset 88 0x8032041 0x8063885900 :=
  checkBlock 8 8 16 0x7ca4280a2aa311a4a9f2ab22a90a7c9593e2cc9d27e02870ab82836889d1e3694a6b051673f91686be5018a88ac053a1314561f0510d899eef91124550d89c04f35aa6c50815a8519c838690255a8c9510a59a020ed1f869569f3e8b33bc204b333a02a310d2cc89329569f2550e4949524a891568da52f94d446c73434de4be6b150e6799029187586a2c22a7f50902a3077cc4f93dd238790d809e6b54dc24226124e896885243014e9dc875989b2555604b4de8521d67051253689cc1d232cd3a828439032d0fb070deb342c040b325c3d2f1fc774248742be546b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Offset 78 0x10200c810001 0x2018e21640400 :=
  checkBlock 8 11 16 0x599e472b49ef35265410f79ca830d11e8690d07578c1e732921e86a2a4fa1622b0d13e87ace26295ee23cf13bc3b8fe559373912347c3cf327ede3b1661672183939878102b378a43130f1559728d9670794824ab33b9464794b0f7bd640d68926d565c87b9ac89acd0d4b921242a52553e48452c343dee30b0a0cbc895249f52c549547944166912953e7b8fe26a90bde1e12e2e56652bde1b4305be1e3d5993f3bd2e48d213dc5d4790e4f848936a30f75ca5c9f0d687ad9071ef474541ed36226b25d23c83cd4813f8b320e51a1e59a2a5928643a4250cf342cd659a255701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Offset 78 0x200c810001 0x2118e21640400 :=
  checkBlock 8 8 15 0x25c9da963e8ec852d08f4892e2ce2652810ab321c97590754391e90a1ea55cbdc3b9192663a465213dca321e28d1e28d3e55acc909331d0ee3f8ab5a93f134895523d1f4351525c8ac4c94a331d4d8869d4a88949752344e5a8512e8394659a7e8788f28d074ecadc9cba4b6468ec9428d4b1764e89a321fc1fcc6a309728cff13968a323d072cd2390cd5730112a133018e8164ab35202859471d25448ceb1341d222330d3cc28d152cc05362028548c952171d2ca41c9748d0b0d146838a32547f21c7b41d218587f0ff2108f8ca0e48a1ca380cd572f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Offset 78 0x30200c810000 0x2018e21640401 :=
  checkBlock 6 8 12 0x23e868911a409134348d48a5c78922b711eb5040626774fd274bd2ea327243e124252213395a250943d6aa510d43c8f2e54a21e615184893384a268aa0a5f20a8acbd0123d2eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Offset 78 0x4020200c810000 0x2118e21640401 :=
  checkBlock 8 9 16 0x4d4f907f85c65174351f12e2ccf95094525e8fccca1529d4448509d4a51fe1a28a5166626c65294b485a529ac950d28a7ca3e86bc6729105a9425bc35f22dc890ea8f528a2a1aa51dca359c3c48a2a10530a2aa3081459225cadd4a0b730a44a128d660fe9b0792cc77519223fc3444d1f464de5bbc497a2e52ae52ead26e508a110a5ca4e1727536a951e0fe970216668f25ea63aa2e4da96322949786bcc598ad224b94d9462145c967254b51514690cd44cd668aadd2f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Offset 78 0x20200c810000 0x42118e21640401 :=
  checkBlock 8 10 13 0x8547a248aa2ef927228c8b21c9123d2b7cc340898fcd525808812dc4d63e9791eb38693516a12ead2d61a5f21a45902518ee8f4d82d5128f515192b45150a5a9230d52c9c9a96a43ca396a5bca5377c9414053912e245668aca44ae1ef986896accf90b39be9e8f96f1578c4c489662dcb390823f4148c94449662b56ea3a32859684662e4052b87cb5f214a146972dcad2965a850b3359025b8ea9186849405291012ce1ef91472182842c04953e45696525a3796e93a152f0d0b78f9f259c15e2b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Offset 68 0x1000803204000001 0x886388590100400 :=
  checkBlock 6 8 11 0x5aa6e0a3593243a3c42936244854153e4cca4484da4291e828854c92224e42974874dae426c87204b94b90544c8d1029736889cd443c9490a1289bd5221f43991ef52449b21244e6a40a1d6aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Offset 68 0x1000803204000000 0x886388590100401 :=
  checkBlock 8 10 17 0x10d91a0f3f042a346f5c84b48c7c8a8971bc877888522d6e48a6406d429e2b94b83c4b942a5d22ad2d44a4f946878a352e226f52d522ab11a2266f25c83234812648b3e44baacfa204f144c44cde7791e852ac41d0977a7ef54888facc1bcab12cad24a4a973e572a312e27cb92d493a66ab26c4f9564256b3d43850e1e2d4de5590e9b0918fa5c24556328871f4f5245e29f899d411e5b92e8596a4247de21225ac851507b85a3ef18e89742cf34550743e1242d214544c947071095cc3dea4b4f543486bc41728596a1a7a84ecdea396ef5434854b5e29748423e4f9f50f558a3a6519425e31512b4a4912e61ef91565c88735851ae43b9229590eab3ec1e267f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Offset 78 0x8000200c810000 0x6218e21640401 :=
  checkBlock 7 9 13 0x528a592a3b0904f9e612f54541ea79156b91cc7d2867a48842a1a9f47e26f110f5b93e4849f47884a7c22a8f20d4a4a816d1ea544d3e8514a4a90eb5828146129f07d89a4421d4a4892ab57aa244ce1222b1322b091464c61290ae60a09aa34915590751932b922b0922a558914f89f5bc4de2454329129f2d44f9158990782aac40a8dea7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Offset 78 0x200c810000 0x86218e21640401 :=
  checkBlock 8 8 18 0x97a450f27c87c949484c9370f5c8b92964212179a956a0ff492e33312da1a42989662ce4b0f84c142564c63e8dc1477be50d4d8214af2946c43aac50814938d1d3f1b43d0d2acfa43be428c09529947677ca7c8b2ae8e5bbc62612a8e8f1569bc136ef416360873ea3aef83cd4b7848b516a4cd1c5aaddea2973512a9f2948788d9f44f933314da124ac42c6cab43d4b0509593e5bc6cab4a6263bc9f84be44d90f4ac7d5592a4ca124f89f2ac953c94a12a6714b0f5abd51315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Offset 88 0x8032011 0x8063885940 :=
  checkBlock 7 9 12 0x1dcf341c4ecb74293693c0412431a8c8d42a0e4250f25a7ba0e7996e855289b21496a42b324c90bcc5648524e7e24ca352bdd074ec343fa4e518ad0be39a4e44a4ca55b843a9501599312ad0724cb7908854947996ea510a4d88552ab61305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Offset 88 0xc08032010 0x8063885941 :=
  checkBlock 7 8 12 0x4dc450b4344cadc235365196e4c8a33588d2651e891264e96e4a82461b290ff0507f80c451a9709d4790e4452e42c0ccef0f25d1308323d3b1120532226975bacc9c87588a0a96a4254c4ce222748586cfc43acd068990b16a90c3513958b724a9596697a3e1ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Offset 88 0x808032010 0x8463885941 :=
  checkBlock 8 8 18 0x9b4c9b48d1112231f80a129729aa514a0858bcad117c8a54a4ad40424d362354a51be64ab512b3e56a4e84dad44292254a429712f4eacc04bc94db45484831d44792eb34e9521670124cf35ac44f94690912e41a26256871069595a51a1f17969193e612851264691e11e6120d2e5baa44789b23cb38792626c214ea30a3de6b50d651842a0d1f2228cbcd2e23279a226d1668347a754b0d14649902438935b9197c8f928d6a4b8429529313234a12975696608959a5c9325418a142767f4b8974d96e59bc456927449f259ad405d20d2198a025f49a1e44512a946879984a343c2488f47cad51c22461479464d9668bc3e624350f495477c88793cb309328d5b1f15345e7b1984a143a85bc7d12a90f31d5262248d4d827bcd0e0573ea4a4690f99cad0d47ad54b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Offset 88 0x1000c032010 0x8863885941 :=
  checkBlock 7 8 14 0x86aacb71463a88925d565b8b7568ad28d1325e52810814792e25d5a2a56e24e971214b52b45c97214fa56c1d270501bd1f59a15212e8f11e3255141ae272d08723d123fc84da44d5a48428dde47c8c21c8fa7a4d3a2472708ca3c971fd3a3e966870fa498919dc831f53a4d8d6a3a083d11fad8fe9d2cd2113a9194844966224b32ea141d5669096d1272d839f43fab60a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Offset 88 0x10008032014 0x8867885941 :=
  checkBlock 7 8 13 0x91a744788954accad1231ec874e9129b2424b48d1f5124748728d21918a309d96a427d21228cff1f839f2932529aa5a2350e519254b60a224879fc1b64e879f82ea4a3c9467f3bc44e5a87a427d2131f8380db0f3ba34468b4a17278290e8487921d0544a3d662c288c3df2ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Offset 88 0x10008032010 0x8867885945 :=
  checkBlock 8 9 15 0x3ca269b1fcee4391e2530f4443ca3d664d4853c521243254ba34175564d926a28fe2ac9b3490a1129b20e24b07224f2ab0d6b323e799de4490a3f93649a5de21292e821e5daec9e2290a24a6a2242a4d53051e284a4e3c9461d51309732a8e3a16e8d26c9d24ca316e49947230f146a5e1a03fc4c933cc4c9463fc7d2e2265b9fc934960ef182ab41a5465b8da1252e9139e9def129a282f94a4ba0b25d3be0b2d4c86f23c4891e43c9159a64931263c89347a6c3c9131d43992e6b2cd2220e7f24e83bbc8f2cde2ab2a51a246839d42f91e87a428988f3f8b33bc8f44e524b52144e3a1e48744e228d1453c54690a2628a35d6d0e4b9234788f25d113fa653af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Offset 88 0x200108032010 0x18863885941 :=
  checkBlock 6 8 11 0x3d413a3f92721465ca99055a54a3568ab28cb305f469323fa75ea908932aca32cc21d1f4e96e3fa65cb1d126839662a49920cb328c23d56e54487b28c2adca8911f96a428dc1cff05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Offset 88 0x200008032010 0x18963885941 :=
  checkBlock 8 8 16 0xeab552a6244c9449c3449d0943495529070e62d51e43a952621ca9244992944ad0d5a8f254a3d560a59e9d5215bb9451849cb56a04990e6f23d4a21d56b5398ad28c224ee166ab0ea39a949547ad64e2b6a5535072cc87967314a44994652ab414a8f9388f2ce5ab508152c245191e2256643c8952b950a254479461ca8f5583a906a52356e8929e107568f3909ca84a366f8f88d2d4950499096a51a951e9354c1451a0a0a34165a931d451a7482d54b20deb517c9114aa30874494aab2dcd605f4996f3f1565b9fe1a27a43cfc6f0a913a992acee5bc3d662a45594672932892541ae7a24e2b4a9472310a5a854aad123a93aa520a39491449464eacd1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Offset 78 0x200c804001 0x86218e21650400 :=
  checkBlock 7 8 11 0xa54784688f4654b1f9090e43448d1e4392e99119479364ba1aa572bcc2361af10fe282992961e3cc991d4b38385494a752428721ef309323c87278872ce4e3cc8f4ba662248d0725c5492386a0e89a34247211d6224852d83a6652f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Offset 73 0x40190080001 0x10c431c42ca08020 :=
  checkBlock 8 9 15 0x9092a3a974715490b05054c2451c350af510d424a2a1251aa60aad21a205114742061b077a890a1b074c60a122429471b43479a3a4355683947097cad42d5217994d48c2b5de818487b4c50d82b9412179b960e097a66a58e851a95caef84897c745a9cb2123af14261a52cf34ccef08d396b690890a128f5a946891e253552428a32a5ca2a4e50fa4690a518fef14255a9708551875394f35a872ccd0928aa91caa30612a69a90ad51e39509445211ca612a454a9b3d4ba94939ca8ea2e7787f48563264ad24e5b87946d352f4465615a46bc45bccd2179cc4728ea788a325929124b798a3a3cd1d214b50fe5aa8a8ed8cbe2572d1cb21252729e61d52995d1495c74e611d292e54c65a9096f4b54cf3a7c1e0b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Offset 73 0x40190080000 0x10c431c42ca08021 :=
  checkBlock 6 9 13 0x20e78b94097599bc81728b5558972ac7f5b898a4284b949b24a84956212852a4992e96a2a47325a84859d85ca79a42b53ea3c0ce5d54a12b75283fbc52d1e625ccea90a91d51e4d92a3fad51b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Offset 82 0x20200c80201 0x2018e2165400 :=
  checkBlock 7 8 12 0x12b2650f3e407e8b3690942c14911092d60a7aa0424f25849f216a959d50f3e62a21e894249908b8c96a95d160a424a90c25a9747d22244617537aa3c2135f2896a3e60a4c5e60da22d6ae907ac3cb545922a91274be6a79c24ea22c911cc1e65f44d0a45a761e63aa448b399b54e56c39906852d416b1f43d2f3e8de41a2d630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Offset 82 0x200c80201 0x2218e2165400 :=
  checkBlock 8 8 14 0x11321a2a5eae91322acb354c1410a5aa4254a3c54a56ab8284263611e8daad5211eab5ac1456c925484acb52215749414e941d135abd6160654fa1e612668510f7aa0aa90a141c9a43cfab58aa243d4f33584fbd6261ac7311f3ccbe1b4e68f828799ea8f10b749cd2223a72a1e8d0f93a51a6f2241d25d489cc74922428d69d88f97d5623e87bccf942ce68f5a87327c749ea7c9ca82a04729e64fa3e8ac341191f39a3d16a70b508314e569068b9da130d79821f092d49a3ea2c22627e3e85444f38488b5aa046504f4ad4e4fc6c5aa428c8419169f54c360ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Offset 82 0x10200c80200 0x2018e2165401 :=
  checkBlock 8 8 16 0x4543e91e49c2cab3dc46922a722a4550b405ca53410a3f9ace9256528d1cb1d78887883224fe850858fe6b9e91ae5398454fee5236419ca4fa14fa07f29e27010da59bdd229901cd4e85829ca39532888fa448f71eee9394a18fa953a82160aa72024a5224ca1ef706d2450f1578e93e48bc61642d0d4450f7bba49546aa4808692552611e2269123e028a9fc950369ad1a4a922890be454fe4a91e9355881224a90d6749ee8d11a22b0d46cab879e66904b23d527c9023cd01449cc83874ca5f244a454eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Offset 82 0x200c80200 0x2118e2165401 :=
  checkBlock 8 8 15 0x2c50b548812ad2a42c14588792728ac3481808a982ab422a7bbe50b41d42085c1e028fa3556b5093075459073cd1b49aa41d4f9478f340512a70f941de674a856a27c972a4f72c458a228d9022c48182ab425cad2cca982a02e522a8087f1d482a0e799f2935592a5487f2247515a799ca9350842a849325562b53ec2425e49c747ba0e4991d4054f0d569093a47bc0489142808f744c8992b1d53be56a2542561285a0ef1405ca91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Offset 82 0x200c80103 0x2018e2165600 :=
  checkBlock 8 8 15 0x43e1a92a151584a220854561b0f74bdc242e94e61a10d72ce4698e9373dc9e91243a3d070ab9eba48122e8790f7bc3612f308d11a4998549454d204f17d0f559348d4491b22e478ab599170f3cdd23cce51e685a3a10244b963e732151584c148288dd7442a572d4e489a0b1d99896c3d11425132561e66d429230d7b84ae5a43e1b3b475138abe446844a750d4ad1b42c25a373b4144691eab8787b8452065a4991639a1cab4890f4848784f65f094750f4451f3311e87c2de610e7121a4ea5a8125a46a2479a2285c25caf5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Offset 71 0x100640080801 0x100c710b2b01000 :=
  checkBlock 8 8 19 0x1090486ba9e952519d2396123d2132f0b630aacfa4c4e92a4f31cc2b9472746c1443c414ce558eb4910521cab958ea87cccfb152128693149d0908d1f512548eb4d21321828439566711d7ca0a869d62a93039623274750d799110b315435ea9d09e9593b21c59c9e0a1d275184a921e3a9ca89044d4e4ef30519f48d44bd5570b1f2549d243e124e882ccca9276f913a7aa6a3a92b8aba4495e687c247a868f343d1521ef91118a84eced2786ba68a1d44ed16959f259c3c9107cc367684bce5ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Offset 71 0x100640080800 0x100c710b2b01001 :=
  checkBlock 7 9 14 0x82a2e798a312646a6d63452250b0ae4c48d12b82c7d6220b0f518e522a85c5c97c14911d5271b3dc729152c47549916212b111587882aa5e6f74753659c34558f73a4ab3cc8a879c3511455ee5f9f8515ee58c35151cc89378f53ccb104f49895a3a55be489275073ac5479bde5e1624ec55de87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Offset 82 0x200c80140 0x2018e2165601 :=
  checkBlock 8 10 14 0x20b0f0de3fc042761e05d958ee8d20e9d3f92aab0749f297aae567b94f1fe02871013cd0d4994227a85c3d0107f94a0285bcd4e0cea30ea79aacfa2ace91d42ae2a86a47011231cd11539de4a47f434368fa86a7b2f3bd26f343c243e4ef0ce55a528690d7b9df0595854c34f93bc86895c45530587848e0274c3cef0930922bbdcbe77a1e4e21f0d44449d1b2931595a1f051161d30f4e61af92461b61b01898ef4a51f1157ca467509eaad2946e62869f291c3c91c04548e67ca4686bce129b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Offset 82 0x10200c80108 0x2018e2165641 :=
  checkBlock 7 8 13 0x12710b4551144888a35154e9370f0f941e028dbbc4a51597849a4e83c05de85a1c25af949c444fa43c2d1544821e173126d014548dbe5268f07ca4e52808932067224c9d2784893b0b3e4a3a5684882cb5f301398406964da13118a9fc859e623c7f13e960b3249129d1e459a62749128d252f99c907089839017c9fc839227cc3ce63e62aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Offset 82 0x200c80108 0x2118e2165641 :=
  checkBlock 8 8 15 0x1293bc94a1629de6779a44460294a2af908d2261e1a42563bc060e7ca349d3f92a11d829f2a72747c9670142d0f1301edcb1d7990749c29e2647a3ab32260274894a9c89c05f29103dc75e64fd13223158093129693952890da23d129490f4bd1f8986d06d5255a692a489988a49a4592a63b158282227d8ec55f29b088a3c9b3a83bd1e25f1b47d37153f83ce227c9b45188fc3ce5829f23cce5889f5120f385a0294a241ce22948d2748ad3be0a85c5477a3f073e5262267993c4893656ce480c5422626244873f891445078f9054751126cf9879cd4f09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Offset 73 0x2040190020001 0x4031c42cac9200 :=
  checkBlock 7 8 12 0x1075397420ef33954f0d2743ea1642e1a4a50b404a325e72c1d031d15251891c34488ff0b12a51c1e528d0fe4d90e4e4a91527ba6cce23cef4560213a8757d0b13a47c0451a5f297289b2a4a723cef79c4423677944874062a25e871a51b519011d2f353be43dd367c94e29d2949ca98e9073dc8f8092f42d0d4844ad4e3f9df0749de705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Offset 73 0x40190020001 0x4231c42cac9200 :=
  checkBlock 8 8 14 0x11e8abdcef05151f1f29d174352911ef795c143cd054bc80bbd1f11a4050d3de220a92fcad291d294c54988fa2ba24f382a3d3727129799151f60a808828a177a03157c81fd1f86bcd013e5222548d812a6197cae2a80be44a62a4b5157cc15371d10748e028583dd34892b5234547b90786a065241c1028f41d29a7c051f3be3a136f72969395239902f31124bce98a9e6ef88829b1f72a24ad1cb311df15829391cd1b41d1525e7ba2b0d11d8dbbdf309 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Offset 73 0x40190020000 0x4031c42cac9201 :=
  checkBlock 8 10 15 0x1a4e530a9c732741bd663f90f13074a74753b84b51d80c4cf93943ce3a3c9d29d53a448293a869f20f994a3e79c35132754e1139393a53a3b2308f93a244361ef98088f275130f61bd110daa79888f7cc35ee9b1664151d5180f47f44a3c811ae022cc4c61b0f4444790301245ee1fc8f14643c7421c7f3c8b308791a3d1274c453a4a4893a491091318e55982ea042cc7e9d23e96610409226b1fc893a6520e53ccc25f4048b43e2243d01435f33920a4348723de63e60248a148691e48aa54ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Offset 82 0x200c80011 0x2018e2165700 :=
  checkBlock 7 8 17 0xb142cb426a91536721e72d4e51549e3288bdc1f4831265396235a26852ae2b05028c858a92726e0a48c6cf32ad0d49806d8fd150aa320c9b46c654343088da04f34350a9f58835a8c8fa7689a1e45d4647c359072f3cc1e7593692251c5c8b4bc35377b86d0d691048a1e9abdd0786a3625c9b2c50f2060a8521a4090f27c6b79a0a8b53c242b93e4894686956084c6d0a45a1b052ad4ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Offset 77 0x4019000201 0x4031c42cae020 :=
  checkBlock 8 9 16 0x17c80c74e502063e7f2a60a1564990287c154e143095881fd0a0813fa14a982a4a9303cc3612b17b8829fc126f14343faae0aa70f182932f70f743612b136cc410597bcc0f14fcc60b1f49a2620a1e30d89d360223e8887f84a4c997b9ec274b1798a7275e2274a32c4589ca49c360323075444f784a1a808ef11947e5f1b23e93bc60a20af14353e0fe87a025d11f849e41f4789e4ff055582266d8d91b548f2222729fd5645c14f7037c4cef82a0249a46f14c854cfe2227f55a528b9471b1354a61a88bdc2ae3e86c040b32f47e3623677a3e7f55c156315122059728f345244244a3948f2f15388bc0424f013ce22792543f88bc252d3954e78c155697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Offset 77 0x4019000200 0x4031c42cae021 :=
  checkBlock 8 8 15 0x4e422a994e91d23a9f204b14e61a2744ca3a2ec54e555c042021dc4ea469fa0a3a998a90a72bc41c55625c2eaad3213e7f2ce1628a96c3425c7b4c902f10694b9021d532ab808526371558c141138a9fd3e7b87bc4409f30cc51525e3f05498b341c1d63680851bdd072861a1de7f55c542ad3e459df0558c245195628c4a5ca5192aab4081bdeef101026b29e5254c4e0298b9451a26418417ba0e799e30d040cb4ab80894c050b78c751a12f1d22644d1d92bc44b894c2c29cab1fe530189b953291 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Offset 82 0x200c80081 0x2018e2165710 :=
  checkBlock 8 8 17 0x10d4283948523428e4e39d4e3e2a6168f1caab44847d16439bc27e128110b549d30d5882c9b50f3944f9ca05f2d8db1f47a1a0be8f4361e8553c1443d2341c99c25394293948814f0f48e1b2d44c2150d4967b095894543c07d4398562a328a47a1a858abe49d08f4150f212912a428d1e55a261601d25fb08fe670f4350b1d251a269f4e8879d4e521e454e543c9f86a14ab07c9124ccb666910853591e1cd121ac8f224854c90f455d29d53bd47a89cc34f59f84292281122419470d9787aa750d4ac0e66b2249645c3c8c8e642887cb5ea915392721c41c24f914148a721d50687c3454a4e41a130522a95a0a8584ae2a54a1248d4c53c34d24252b2751515284a7282c350f97bd51ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Offset 82 0x10200c80080 0x2018e2165711 :=
  checkBlock 8 9 17 0x7d44c0443d1e3b8ea78bdc3791e878ea227013950f1ca7883d479e4be10a6548a9c1f49144aac0bee91f4ea0184873b3ba8c94a22e94084462683a1e750be1d23c9de1e21e5f2453e8155841216728818792325e0279226a9054c2d2174c7486a160834f2ad2f89ca41139c9648235889a72859ca87d7cadaacf27489754c442ae1e4b91e7301fce4b24a5d23c901538a34fa451a9d10e43e02414e910f829221bc9f89c0447bdcea0da2e8fa5190ae508d1f4de478899f48d4150b4fbc51224496a1e78a7c8793e3a880a7ca943d228d23a3c48f43922e5538a28592055653c3c1ef47a2a3c971ca3aa4640a3a07593a3d1321e3aa7e227d10b479e20e93b8f240bc47b4fa453a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Offset 82 0x200c80080 0x2118e2165711 :=
  checkBlock 6 8 11 0xf101f51253bc50f4c8b1224f154c4c0f3013de1a2052941cf72528e9d28d48a7489952123134242a49989a12a7047c2d0748a75e24848708d4890e27c6f43ca2a22919f5331342602e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Offset 86 0x200c8000 0x2018e216579 :=
  checkBlock 8 9 17 0x119aaa3f0128e0a9259f45d26e0313032a7dde1469f21c24c7d4ebddd20879b68a7346df2a522679a0e2732d44c4e62e2771787c244291687a268493f1513622e1e9c84d946510e640c5d063a826d3a7c90a51a733f0da276831d53a8490b2f4386d0813aa154ef741c85887a0e8fa154e54841a74a910b094fbcd4b0d15253843663214d8ab2a41b4a93990255a6c4b5f224cdb094a85490a6f10aa726229c9ea7c833e52d06d5190b4584a0441a1e959464990f5381f6131f109268fa8508fa8cfaa94fc6c4c52f429d214541a3e3aa272f43c429363e8ca2630b43d069f54c354b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Offset 97 0x41983 0x40310430 :=
  checkBlock 6 8 11 0x1f27ba0a838e943c83be483a068da3b0547a9426e22749294dc9d83a36a908d4e952488f93dd0a2448189125e0f014791b3dc91097244f94790248cf94ec05324750540dd2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Offset 97 0x41982 0x40310431 :=
  checkBlock 8 8 15 0x44459b04e91662a49d23d4e50a1f070ad4e9025e96604ca753743602a710f4c94eb30f910f35c04ef2cd82ab43c4c46e0a819de2844051a4ca0aa720a86ace260469c4815394254c1c8390d4697aad06941566c102fa9c7546ca983a0ae98ea44226624e9054053213aa920a7bad4206b59394e80a14468a98ea3c5495682a068094e2ae2699889112ac1d5563d88f4451a25c8b2457b0d2744c51112ebd8693af72468aa264ec055a11594c4c4691e938ab2b49d89c0dd29b083a9abd18247c76068590f2068ea3c478f71b2270701d53f3b478d683a261fc8f55b060a43d072cc3ea647b11e20a9f23e567794507f3bd0e23a8750aae2683b05f208d47e3b071551371923527a6a270310349ea624e5b8da260eb3b23654a2b1d55c15d2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Offset 94 0x420cc01 0x201882190 :=
  checkBlock 7 8 13 0x23e3e80842acd31869de23e5e8aa0aa308f47d4689886a3d5e77c6c8084be27034063a4062a166459465591e9111e1d63a8aa4621437c4e5e9b0a34d956b90b34b94622a7b0fa754d91b47abe1aad106599054d4758e8832ce2623a93c2d0540c56a0a41c4d4a26e8f5785290a82a0259a3c17d5e56a0a51851c7c8f59a4572b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Offset 94 0x100020cc01 0x205882190 :=
  checkBlock 7 8 13 0x11e91122598f6b92568e90681a2693a94af1322bc8f4b8c32ac5b946b94754a26d2b2667e2125ca3c26d1235a1455a94b5265672523e47e2a2bc85a3d4b1b1ee80846d0f3dd1ea52d65612a9109547a9451b0e3e2dcb52acc38990144c519332559b0421d1b495465288da1eb721eb389843a4a21e42a290a8da8d7223c48a8d8707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Offset 94 0x20cc01 0x1205882190 :=
  checkBlock 8 8 14 0x4dc749786b1f49e8c25bcbe262dc8f21cc383c5425cc3276262751e172c34260e2e429f5b44d2e45ab53685c344d6322168f1fd0f928ad056d3c8f4da56972122dd72b386bdc43946051c1cc196a444da0f0f1074790746d471d84bbc3d9664ba2a2e48691eaf13543573395684b5224ca2b1315709044c2d1eaf15651ae56e40d151372b66a4aa2b1310b5193545557091352551547b0d824b5091731d838b33bcad23c0ca9d254974550d51b0c28d3a14d47abd0728c51a769e48cb728c51ace76b91033a93b1d0b951832a3cab2e51241cc14ac264b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Offset 90 0x20cc001 0x2018821910 :=
  checkBlock 8 8 15 0x14f1322684c550d06b6095a14b135b9260a59c88d294ab87ba41266f43e1a4e956ad4d8b711a5593a21a8d5cab54f0311d2b6228a94a474ad5390f08dc462a52911295829f1471d84bbc136ad43e4a0eb2527e122342b64e818f7112c4a32e5092de1af716689843a84a58381769b252948d21287a0f0d4290d41c4be462960e06740a1d4d274ab77c748684e9f4a577a7d4611d509464fc24af294a75b82750e5bc4c28e0e28ddf0929582f907f2ad364996e839665789b14e4d96649a9447d5653936b904dba4ceaf95843a9c46d294352547e0ea30fa86853a95135150d4695eb7166c126e3a172a52541728d22c958f846b046094ae989966ab086aac7b2353f424a574a6e1e24e1fd82732ac22a529cdd255a6c52a9c2be2224b096094e74acd3f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Offset 86 0x20cc0001 0x20188219110 :=
  checkBlock 7 8 15 0x29449532898af11eab2463b01058c35012653652bdc4064a52bc44061a8d832a769a9568084baad1b1d265220ab23e071522a81bc4f75289723c4b91ef157adc4052222b033bcf752b042029b49caf44e2240de20ea5593b0342c46952969232de070109b16e7b1b4ab23ceaf12963a206929e33140429cf1469632341e1ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Offset 82 0x100020cc00001 0x201882191110 :=
  checkBlock 8 8 19 0x1751d11242bc4ab22707055c3e7a83a262bc8f28c89936f18eba43990a51855a3c8329d138d841a1421552b324c8da8e0eb914629c87a3d13474a38d88fa5642a368f838939e28dcac78c75d2c312b41a2641d661065b09fa1a0eb34091f43c87a2ac309f2450f8fc24214a91ce3e8391d46d151e12b2bd0f24507476920ea7f4650392a3c95a0e8310620cfe4fa9d138d91320687a3c4963e3f912408d6a714d4891e35acd5623b25074d6d258e9131f11241c4de220c4746a2ea3440a3c3e91a20d1ea928c1fc8d4183ed05252361e3aa1572b71468793e30c9328d7244d2b27c95a268124283a271b146b94188397246d3b42ce60e6b98e8f4559ee6d13b46d1d2e6561565f30e3e83a351ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Offset 82 0x20cc00001 0x1201882191110 :=
  checkBlock 7 8 16 0x29c9b30d070a33fa4eef1210c130e4247a1e4696e5947d0983ba454451ba5665ba3681bc487a2624a83a3ca3619564acb35b8a11d44fa1cab60be451847a64a37c84c93ee9788a32648f0299f60e4dd065389dd350f4751f03093a3ae99ba26f12269691355be56e1074756e55c0c87bbc23a8f9594146cab8988723cab77be5825348f28d1b1473aa7aa0a3a53a1f033c49b93f2bc8f43e5689be58715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Offset 82 0x20cc00000 0x201882191111 :=
  checkBlock 8 8 15 0xb15191e74a0e55888c8cf12250720e8d2ccb15c87b0835c9424d94e852bc469f21f31b5794d40d075ca3c41c40be4855397258a8d869d1131d31d2ad0d48a122450141c8392eb70a744d0f8d874a9de2a9618a7053511809013faac53906a944adc05f3d91f2d5b92623c914fcb72154f075c89128a8db0d1310711f80b0cf947a3648a8cb912b11146d0f3b91f1f5c90e48846e1e80a228e9ac3bba448c7e26ab6088fa8c8f1030720221f0746d521158da3d0157841e02a326d72c310727c8323c8d51b052b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Offset 98 0x204c3 0x20188a18 :=
  checkBlock 8 8 17 0xef4143daacc108b39532b31324093e468e92b4c101f47347829ca74ace3a9110d3c52225c2da16b34c83bd0f2849d25cd6408a644966c155c4c3c4f74f9010eb1124d32113889269907b82a064eba5561124eba4348f78f9053e5014461e4747d47a65663dc3aaac889d24c5ee78a343c859a4713809ee9956a6c47e3a4f84fa0b113c49b8889d42ea24f14149d2464ab34788ea270503d828f977aac9113a489ee43c9d7c822e272f4960ab34c90547511049d568788bbde60a18ec0c09e984993fc4e067988b235137bc44565ee45e4aa09428abc55a087a22859ae0a25c7f1052763a879adf27bc4c888d69d92a7b9f21b51d445212548d11d9292b1f82a3c49c4b50ef388925455f2ef60a9477877a0b1b20a859e2a547878a955a0f659c15d2af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Offset 98 0x304c2 0x20188a19 :=
  checkBlock 8 8 16 0xa50912bcab29626b30524b923d4ab38f83e86b52acd0d89a8c8590b95a322444c966a510ab911e61a129dcbe3eb7090a951e58936869564ed2727c9b1275151e51a764d986a58fa271b0af294b72ac4c94ac395a3e8c8b4a5c36acd0d89c445182cd1592a725bc9c57b0d134c91f8294d51444d5644d5e9d11357ab62301058c542ae2697518b10a155a955a15b27424b980bbc2e4295119bc651e2166188ea16485864f572a582a628f9588e942ab2b4b10ad52c444ed1b52897568ad24e8ca3a8d942a5559272ad1b58c25def3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Offset 86 0x204c2001 0x20198a19000 :=
  checkBlock 8 8 17 0x2e43a973111e2098c0cf289c45361273cc04f157a6440d2e4aac444cb142e06799310a24ca6d137b8b10284eb5d43d3330a06f70f658a223a875284b122e9aef0ab22ca349c9777bce1278a9407f1ed22ab111a29d28493e123013a66ab7349034246544ce910f42de73546880acd233cce928a579943c64e4d90b57c95321e257973013cc1deab2de1257cbc15f33809de78c4ce93a83596677a27033cc4660611e57503779765e156ef51c2423e57933139c9e61365b9671381bc54b1d2061fc974c9624f81fceaab24678a22994d844e0285a655e44c4965e8c9de4a96226c9525e27033c54b1503a9e4f74d81d537013a45d3c5560b93a9d31d0695c9d27bc456e48c97a2698c745b8f689bdc2e41d4f251c8e8af146851ae5630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Offset 82 0x1000204c20001 0x20198a190010 :=
  checkBlock 8 8 19 0x87c941fcab4c861bcd1b1e687a367b8f79087badca0b06165f0518190b4cd5b4f52d93a3a5798612da0c2cf748583250f3308499b5212358257890bcd1b61a548ea4287878a1442aa4ba28ef311d90a4e81c2d1143ce606790c95193cc9b42cc17bae51f2b21e4a8a35c91b05dad8d66089f8da225f2b69da3a1234d6186d43d3d27d1d4d52160c941223a8ce8d9b48d60952950f619e564461e494c18eae51e13e87a4251c94a5c451b4dc7c25ea32dc9514687ae4d623f110674bd1146e3e43a64a7a8d37130b99584897d492e63e2927bc7d19146b91365b947139792b4651388849d134c8ec512e4b128e51e1257a768ba26910994590a5791f2b22688a1219d172e67a11f272c65b0f11e519270bab745ca34888b21c9b103398ea7ca3d325cc764ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Offset 82 0x204c20001 0x120198a190010 :=
  checkBlock 8 8 15 0x2e4b3928a6a3c9b95a2623ddf030754994613dafcac43cdd0f035cad1b5cbbd1ef318210e8f174b7928b725e4bd725b9472579a3e46cab11e1cde651ae5df0908fc4c2e56647a8e721732b79899226b73ce06f12364d9035991146cab778b72649b14678acc4dc7f60a8626f9033a4b3908f30d3d4669a88a272b27a889630f050d36429784dce51b89913285df1d819e22cc751829284ca848eacd1b3388ea8c146674da642867297946c12dcfb1323a87bbdf315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Offset 82 0x204c20000 0x20198a190011 :=
  checkBlock 7 9 15 0x8d9d259962534b3246b944e221725995f11808b31edee07d41ac4b32bc46d5e8f2264793659a8df29d08325cc195861aa4b11629730460ae63e1726b1dc9b3e443d5651b06264bc46d06579e6558a2c6c57956e98a97223d2e60cac2ad364f962849822ac8d91e60cd58611ec32c4c15cc7c43d2f4d547749462152e60c4d2b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Offset 87 0x10260c01 0x100c450d000 :=
  checkBlock 6 8 11 0x10512a488789ad1b4990e4b8892451711256d265f10e449228b9acf707092a960a7c84abe44551d29657058d905474204939590e0e8f256a7a26244594445490248c760ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Offset 85 0x40983001 0x40311434004 :=
  checkBlock 7 8 14 0x25f1347c25687a3aa5819f23948d3e48b2962243cf914a44c14e50ba44a1e729e6368f25222667888ea1e49505d8ac4dca0fe4b94ea582887c749d7c85d446029923689a5a1743a91aa58e92b29d1381ba44441527b4a91a4c92744a3b053b81ee3e771327f4d90f404f92044090f4151240d0f529fc1011d9863e4065672a0678a1e8b4788d284991113c50f29b053fa94264fe4a91e87be54ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Offset 83 0x10260c001 0x100c450d0014 :=
  checkBlock 8 8 15 0x13f379523992e8fa1f2b11a49c6c7c88d839ee25ee543cf921cf788a1420a792049d809ca4181232b43e4b0309143e570735a7641c4c5cb033e41d923058da3c236227891140c82a232b8387f23d4a1038ea2f4f2068ba56809ee7f09583a569da36828fe8f43df2f310a3cd0612e8f20d0f398b6052bcd152165689a0c9135888c0c8ac144abe636214792048d4da6423d063dd0541d22136a50c681c1de6e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Offset 83 0x10260c000 0x100c450d0015 :=
  checkBlock 7 9 14 0x23e4da2de64982352178a2dd21331347c3c52f4149579905254814c88174a6cfe3c45f26c40ba52e3c49788ec448d748f94ac1c4d8f19789ba0e671d6424a83a99cf3245d3031222448325a93a0678bcd1da6a3649445c3d1d20e430547a944b93f111b5a1c80a5c2c92e8b4ad1b8388092a7b132829e699a2c4461a45a371f3b8f346d0646d0d0f78c9137490af127536a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Offset 87 0x10260801 0x100c450d400 :=
  checkBlock 8 9 17 0x414529371309d7cbbc4e92a7c9113963a21c951e29d5e95b20a4762e6b394ef0ea889de0d6f14893a1863aa511d21d4a4e8414bef148af4f70710187806949957274754a59c1616242ef42e2214749a24a54544d61a14b2b82bc44aa0a4144a94aa5936bd20487aac829369793a8894e9395be4ef8d91d25f111dee52943c52233a1e80a3abd4160e8f25e048c4e0ef152832c043c92e8591e779064da020de7b1f4834354549c0f2b3378ea52a5c488ea9b89bc57a4fab40959f491a693a56a26a54a5e2098c555b110d248c748ea960e4551d23a4d881245669f21e4fa3aab1177891e27a8f8792255a3611e9ea372b27ab393a0e898ab8ea960ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Offset 82 0x80000204c10001 0x20188a1a8020 :=
  checkBlock 7 8 14 0x819ee7c91640a643c4de4eba478ab4438ef47d825e8c14095a035d15f2819dec12653a2a4ad78a5c0834cbe4e94e8e97886f1eca91ccf143d0e56acc0de834e92e48841d1d3943c9d26483c75d2256878657c9229d08292cfe43d071b6081862ef122d5aa70ea3bdf285a0a0d67f29d3211b4560b1d74847502a73a42d90e2830f4ad4f0510e22d4243c7f53be50b608538ff0342d5aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Offset 82 0x1000000204c10001 0x8020188a1a8020 :=
  checkBlock 7 8 13 0x2430343d0b12b3bc994bc27b4577a0f2181a164952b093d65de8ca9683a1de711099779829291b1de839ae5e264f323cc141d0ef911b0ad23e6e8fc2c779363be3622c39bbd172a49b55c3de6514b343d1b2343cd168da9e0ee908f9592b49536838732054e0e93f92e9b2ccc10a7c9606749668da568f11546dd24c83f9a48160a9d5705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Offset 82 0x20000000204c10001 0x108020188a1a8020 :=
  checkBlock 7 8 14 0x1e28893a4c90f4151e43aa42570521cef0f5032b4a947aac13a3a8e643c951e4940b65d20d1e4daa49d7495ab3105489f2888ef5484b5ee82aa4ef3e5e61053e9224eaa5d21ee859268f23611a96cad25858814ea0d8256a7c4ac1ae56ef26df20da5697a4ec960626d1f1253c4bd1d4ab959228f27e0a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Offset 82 0x204c10001 0x2108020188a1a8020 :=
  checkBlock 8 9 15 0x41d344ad1f4f96656a068abc4183159591545cf392be427e3e2ac9f20c913e64a45448c7c83166489364b8ea55c953207fa99e28d91b54a6c47902a779895a3e8ca3c0f483368838d95640a9d8305092a7c2a62ab3858798f3a6c951581a1e1528f2ac254872ad529b08196d1e8d95640d1b43ce6a710f40e7ab382ba4778ad0ef35cf525116f342d0704f91f2d43de68702b516a7132b326e6e4d49ac7d030f3b3a6b2547bde22125858734ce2254bcc2ce1612e54a3e228bbdd1529a0db554550f2352588c0d0774888a073d41c20f555ec95f20ad47879a728a9d256a3d3e59c2cf9121a6c0c9ca4256895484f9929d28ac1de331 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Offset 77 0x4098200001 0x4031143500420 :=
  checkBlock 8 9 17 0xbd232152e988bcc8691f21d0f26523889e2f70f14851a24a46c45321566b5ec0c8783cc6d2343e1af916a0874fbde224097a3c488cc44956a5ebe45ea5e85799051f2f3404598f79b854cb48d3e50d27603110751dca127d6a0da3aad4a15593a244852757b25478ab1058aaa4a12241f622b34c899274829ee4451a4ead4b37490343ce545511404791e2e9111434f14693247c1d52f0d40d235ebdd5b2711e4c9152cc9d56895a6455ab5193c843d2d218085997a43a3c46942399013ca65f27485ac044c92b15687888ab7c97b3d2072f24e17e1ee9798f30a945652494a72f4a98da029909355ba60b1d0101a59acfeab81966428b508d46e0a8193aab7497a3c48196678aac789232cdeebd56807b11559425e95a7f1665e95a4f48d2f4ad949bd3313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Offset 77 0x4098200000 0x4031143500421 :=
  checkBlock 8 10 16 0x217371ed1e3e4bd77a7c9307496e7627473358234e30726ef330516a7040ad53e41ce540532b30ee234b52a53e1015a93ac1444e909d28582f353880b04a92f5660f697a02f377aac08b5ebc55a0404f9279ec35a5d3a9ba6566012d16789c60e3c5d21ad32a7088ca5014dce54cacc77887a6b053c5d225c8908b8e8fe77a1e59be50b0d659c0582ab43c4c2643dc872fa0a4baf53e608e920a729d291a644795a97af56608f902b34cc04930f38385eacca70f329d3260d2e0287a1a8716623cb386cbc41cc153841ceebd435670508d2650f2cc978391b82ba63a1e25eab4a10829ca71838276731d41535204857483c95cf7116f15690730532a723e4b97a2face2691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Offset 97 0x1060981 0x40311436 :=
  checkBlock 7 8 17 0x8ec2425ab13689b23d3b1102433544505a1a4e8d91681a3c4a9469b20a9092a88a9d4b190a52b298ac4a92ae7e2629fc7453c44b18184857254a242dcfe23d4e97242a582cac4da360a525c7b2a6b68da8c2949b4693ab18885ccd4b1444b712143d2746d1e25d215ca960b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Offset 97 0x60981 0x41311436 :=
  checkBlock 8 8 16 0x3d9171f47a94930a74d53b8f88a9ae26a3099484a9449132c51f8a817d3b538f651c7c4d8a720d325196c8f4854b1b052a2b0f46d29434b1958b12944cd2984a1aa78f886a5c2da962711236296a7454a525e56132772944b94952a3c5292eb922a2347f52a9e3eb707f4d82a4b258cf49d23458c354e09d53a6e20b2b52c6d1e4743ac6c97c4d254c847aaca52c426e8f5295258cac4693a4c61a4c84be56a543d1ea725f138888f1054be365284bd0a3b95a9d6f0304995e91c9532828a90ee479069929d6e14e8d11e4ad6e7d1365795687aa42bcab224a78992351a762301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Offset 94 0x2000204c09 0x20198a1b0 :=
  checkBlock 7 8 15 0x42a5d1b05d3da3c4a8b92547b20d2e1f3254143d93ab947a942e4834b87d255168dac44088fc8cf3378b7a3ea992f79a7e7c9bc67102206663c5e68f3588f47d1615b15d152d8f66f23d1f8da8c91a0286a2a28c8f7892f415672673f44c4493a5191f5b45cf620a528b28f9589120c89255154cd0520a51a3e36af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Offset 94 0x204c09 0x220198a1b0 :=
  checkBlock 8 8 18 0x7f23e09555c7e027c8ab09ba56678aa1282a960614a5591543495959370343d09050e4a752752af947c2acba90c16368f026cce4aa2715246067b819d624788326c8f2554b257c82465e8da94b182a0299048e266524a4cc144cbe63a7b88fa264b94af70d64b94b050def94893523cf90fb15052cee3f9367b4548f25e3f2580a8c0b145cad061ac234eeab46c518449dd564bc050f8f844c04a313740e125360240a1e8289540c81225054b9f2ab0958192712a4494737849e22a71f40c99a4f2b233214960aa547814f78cae3a87a428cc0c4bc47cde4a87c251f1124b84ac951d5c9f251c04037bdd211ee3e975c96222c7f3dc973c54b054dbcc4151b4dd0621e8dc151e122951e6809dc808fe4392e97c4c8fa3d464ac80a0b131054051a7c9027720a80a3d56c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Offset 82 0x4001000204c08001 0x20198a1b1000 :=
  checkBlock 6 8 12 0xf31e71929e5783ec3e2b2b11b3a94e5b9434951b2a4c18787314e28a692269a8da3c566ba5492e93aac39952b979c7c2668fbcd165c91f5151d958f14763707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Offset 82 0x1000204c08001 0x400020198a1b1000 :=
  checkBlock 8 8 16 0x23e24e818ec9b20d1e1d55647d074bd7215f074bde32b25e8b92d838f12aca723d0774a071d0ab8c911958f18389749cf74b63ef322e15649cac83478f7222518b92aca925c8b79c7cf111ee94d93f45c23e73a2887ccd1f5c91f2b22e0f6323683a327488f3c447c8fc9509369d281a33554888f2dc4d8da558b93052541d1e7520e5591e53a4483a4e27e579f48f8da0e5620ca72ac4194e4d91f1b09b29e4a504e995bc483896c1cf1464fa46ae63a47d0723f1b096891609d2819fd4eab24a83bc43c51b95a0e2228528c972a63eb91365587f20d1647c9503b1b4d64d9e28528c9717a3de74d2b62e4ab4d9062e49b2370f8986f2e4af1cc998de2ba3e51c6e0e11a40d225cc7450d0739a7e8b9720fe9955c3d4e5b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Offset 82 0x204c08001 0x120198a1b1000 :=
  checkBlock 7 8 13 0x11e591172cc6c8dc251f22655a13032069089b41c8f5190328c4de5e51c642e65e9bc1e120bb3f23d1f29c45c250774bcc89bc45088f26d462dc9921ea116ef189be451d2b29a88a268ba364ad1b2850928d118eba60e5348391e899f44dd074969a752369ea232b2230f13941d1b26e271d8193d2c44467a8ecaca323692c4df315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Offset 74 0x1000204c0800001 0x20198a1b100100 :=
  checkBlock 7 8 15 0x1a4749828d0a923d7223ca75583991a74a9c8328c539163da3c47ae40a979c7cee5395e47aaeb25d0c146e3e748d61d2a72bce60d6a74788f28c8d91f07305726f1152a4b93065649602304f9156a720de6156518a723cf97995e41974b19e85354620dd2690f979a2628d82454a7305d25d2c65a13f25e3ef344c425e63aba4c146cd447883abcb915e47a0cc129e5623c83abca928c60ae60293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Offset 74 0x1000204c0800000 0x20198a1b100101 :=
  checkBlock 8 8 17 0xb126c8d93214d20c9154c34f15b9d2a7172548a9136b98fa267b0ab2dd133f81dc871bca7798ce3aa1e5b9e5721333c4bab7106e928d52890e90e92663e7729d52588446568fbccb75ca5c2e84ad1f653c51f46d6e25c911e31b5c90f2e52b25d624b51f4848fccd0f3cc2fa1e5bcac17cfa499068b1264ad1d43c835bc6d53070e61cd064491e23a8f519720445e65f1d496a4f013bc7c43d1313101998674062274a3d56c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Offset 82 0x204c08000 0x120198a1b1001 :=
  checkBlock 6 8 11 0x25e065895e788f92acb940c7cc1cf62c441c44446068d9e241c1d0a46c43a34912bc88a068392eb947844de2f908d5390e47a44409f25791f01215469d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Offset 82 0x1000204c04001 0x20188a1b8000 :=
  checkBlock 8 8 17 0x9f12e4f97a46846d150223a11d6e49caca344e36832ac08d7ba3a39a5ca32563e2dca320e2647e0eb912187a3a2ad0f0b55597284c76067b8ab23655af4b94763243d1540d450ab8dc74484bd495ee879262f5538588e9d5568dc9c3a80c30b1e9cd6e4b9eeb9959610da39a4e4f97a8ec94234c23d8fe3a93236a5446a3a518eab98f8b92dc9328c8783a3c5c93e0e65ca14951565d2067a4ac2da431b20448a1eab10f2d90f131253a51fa6a1e0e942a270f51cf347e7b0936847cac43cd2b923e8b9e7090fe87c4e5a2441ccb690c6c2449947cb611e489b50e90aacb92063aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Offset 82 0x100000204c04001 0x120188a1b8000 :=
  checkBlock 6 8 11 0x5194189a1e56853d1c5563645a7c8d88f22d5650ab612ef13b478834ac95a2633add0b9b8ad2de3615aa723a8f55c0c5ea7a9c8959592f2848dc25de12e5b9f626f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Offset 82 0x204c04001 0x10120188a1b8000 :=
  checkBlock 8 10 15 0x3dd073bd131274783d94685a3d1b2e67627cea55c2441dde27ca31de93bce121cc438fa51bbd2b7c877c9d4529d1314e83ae42161e3aa07090b73688f4eba48494e50be64ab52325149f28cb51acab778a294647a6e11ead55bbe5a28c44dde83d1d0f9290f1562ae1e8da2e3ebbd07089a1509a192a41d1eaac95f2bd16e43a2e4252e4691b51835c952b256a72430714e8da0f0944e061470725683a0c4ae4243a9c4f54e51887484a32e60f09045839c251b49e173741a1e1452ac979ec254e26f094e50f83ba5e62068f0d64ea36a725f2b0f345897a2d1784a1e81a568dc1c266ab1cc9750c4df31d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Offset 82 0x204c04400 0x20188a1b8001 :=
  checkBlock 7 8 13 0x24e1e55689c443a89291e9e9470155c747b9e60278ff433cd56539471d8082b54e931273bd1346902103479d64a798174f221d1346c05093ce3aab88ad410a44a9c0ee932e89a23a8f21d1340912ab5a96e1039583f9ae2607325c7f5ba1e6b0b52b897999178e9dc16c55a796a8f8faad1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Offset 82 0x4000204c04000 0x20188a1b8401 :=
  checkBlock 8 8 14 0xaf9cc8f4f8daa70559ce3e122ab89a34234ab8ea4a4fab480880a9d6e469661058f9d2779e68d559052222cc8182cf5254b48291e77a3482c753e12747a368d14647adcb33e880a9cb308b9754e3b91e599029f23a1c489c151d46aad0eb50d60d6892052e4792a23424a553e08f59a5c95079a052a52d6a8ea3623c818aa8cfa047c051a40a8c87a0292aac9512a47a469f4387323c8dab49508290566414872551947a7c8112a47d1382a4a2048f4ba8c9a8ea569194151e21d1322651e4b0559aad22bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Offset 82 0x204c04000 0x420188a1b8401 :=
  checkBlock 8 8 16 0x47885a0c85c1d464b956414f940566bd08f7c89d2068f1f411eab28cf2b380a62142a704b45901859e6a383ad413b51add6a25c4c94632902b75e93a4141671d16125966166f93be6b0f19c59c0556b5083518a35990f40556bd43c4c495038e84b6cb250f78f91a96cd51909d9ac4c89a5b1d22e878ab2762624a792352d8ebe57a2342dc859565bcac954784fa8cab8f84f92cb0c952f11f45d0fa185ba3c7321c9f4d64aab5988fa8c9f2ac38a4e2de063992e8f10f40d0794827ce292ad64092d2f25692a02b755ace3a07749e5281a1eb310f49d66ab89af60a91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Offset 92 0x10813005 0x8062286f0 :=
  checkBlock 8 8 14 0x90c642cd1f4280df6342a8d215b8a32acb723c8ba5de70128647c4e506a32b448ade165360212b4b9949109d5189756a544b8ad20d464ea960f2d11948672485e68d8464ef4b93a43a96062b6031d0b741c9b20e9187944cf748ab49d2a826cf6ad274a2c1cea4b94606b5b83096f595693a9726c20e264d84b8386b20c8f0d29b41d2e40566a342c3423ea58d9661134291a9712eb346ca55b84bcac3dc734b84bc851d52c7de6404f3091435173da574546c4ae5a99c4e0f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Offset 87 0x210260081 0x100c450de20 :=
  checkBlock 7 8 12 0xa50d63fc147cc350b22a89859c4e0a85a02990a589a1a23e5e779133bc2462623b1577be63680a8c44e72808113599568b590a31ad3659c8c8f86ab49ba26b70f623cb32428a9ae96254812949923e561224795aa5083519320de7f56a550d0b74bd5a95c56620b356906a55145ba8c439322dd471512b51c81264b74892d80c162707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Offset 82 0x4204c01001 0x20188a1bc420 :=
  checkBlock 7 8 15 0x464959673149c0fe8bab52b89a3223f3144e160d3212448f254ad26418696779063f90e23e16a304b966519bd5b1383cb425689a771b2ddf24ac959671383c5444c87485199c8a379a363bc4cc4cf37c9210b35696f1321e071d23646d1d799662cd2746c799234913b8d92779a563e8388316642a462705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Offset 82 0x4204c01000 0x20188a1bc421 :=
  checkBlock 8 8 16 0x216a3022c37acd2ead3e813cde3fa0c22e0f0108586a3a46e2a46ab49796687519565bc4c42e020b39ac2e5a8ca062b416cab59906b746d2f8688f09f95be4b382825c7751a541568a09caceb2ad0f99ca8d0b0d1075195659c1626089c356ead26489acc9f226754d48728c559663e52b2cd33058ea4412af913f0540d132763626b0d0ef489ef2f11586923255f31b518226859dc35012540d67bd6c389671386a026f40c1224bd1626809464bc5f27d0a7b9014a897c362b23569233e5030a325e0b1d4c5e69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Offset 91 0x201026009 0x102c450de0 :=
  checkBlock 7 8 13 0xa343c5593e28c8f27cfb09044caf1d4c90a1e484a56f72aca30f3139288f2cc27d1e8394641d4b4cd671d2370916639a0255c4e0a9104bcf72dd0d1e4bd0549c84bdca35988ea3687c14f79586523e0e22a829cc4debf1b43c59aae26a5091449464c89925c918390621e8aa4f2f257054f51eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Offset 82 0x40204c01001 0x20588a1bc200 :=
  checkBlock 7 8 12 0x57a3c9b13657933455372751f1b20af31052ad471312e519314244251d9bc563645d0f244991331d79bbc4793a8484eacd1b25c8f1321f48f8da2684a8e3a82c1c5592b3cc3292e55bbd2a28caf15e50c5951a75064147ba368293af328c994d8164de1ec9957a74ab5985ac75051279b90e59a07151052d63a28c559473779c2452d5e4b88751c1d1f25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Offset 82 0x40204c01000 0x20588a1bc201 :=
  checkBlock 8 9 18 0x20c9b44c57c1c13941cfa7f2bc20cfe5795e1a2449b2bd3a3295677a8c1a4ab3dd36f3019d629b798af26d1e0af1fcae9b5191316657a37073cc4f96623707579dea325d1c5988f4f83bd0680a8e2646c20e4af311577a268688f4890ea384828f2b93a1e9da1277c6c89a1e51e369924a425de89a8c8494b4e52b1864a86a0b075797412aef3dc41d1777a8d22598b3077a752280a8e260b177a7c8987d21ddea38483dd0592ad4ef21cb31224796699083406267b966a320a414f727656989de23c4fbbe1280a1ef34d8123538da269b2cd0113a15c9b40626a3035c6d0f4ec1d5e6f09d1038e95e89c942c55e4dc6d320ca4eacc2553a8dabe0e0a79ce128793a8ea6de611d8aa6c8527c46cfa599944893f0d0954886f21c854d83dacc9557a754723 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Offset 94 0x3000204c01 0x24588a1bc :=
  checkBlock 6 8 10 0x5f244831325196a5154a264b323d2511f1b57c749595e8c8af4ad1543cb39481febeb712251abe371310d3091e21d4a5892a242599ec96a430b15e89c6d462cc14c929291e429ed2eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Offset 94 0x1008204c01 0x224588a1bc :=
  checkBlock 7 8 12 0xb91278f9360429dcf69b4acb75ccfc23a90ae65612593a6d2116993840a6cb12ddee90ae63e971271728da6cb690893a5e5b4849793e8da6e3246ca2a3697c642e549479329fc86564850b2c6939562373b4752d49e162249990a3c5c919b1a369293b2e53f90a6e3ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Offset 91 0x8001026009 0x1126c450de0 :=
  checkBlock 8 8 13 0x27c2acb946e3290a94af13e4b90f42d4a45424e5b8d821f3da0a1572a547cac3b92e25e1247492a3d4a28c4ad43484d69725647946a55cc7c1726b17d2e21693a0687d6d1b5291b8ac4c4f90d3e89943c970e64792eab4884191e9128d4a40451c7c52c3c5592e8f5c909156a512e51ae42068f19d564c9165192e919785191d4792d2161a21f0944c06d1e9751f2755a4484843d2b2ea4556a512e202a323d0a07b40cbaab48828cb28552ae64ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Offset 91 0x8001026008 0x1126c450de1 :=
  checkBlock 8 8 16 0x2bd1f1231321a9f89b4fc86a2623e7645acd22a311d2156611f485364190e9744ca51012bd1d1e61a0de57a0d1d23e3b8f6915cacd46099a44872eaac37a6c9911d27e8640e562064fd0d0e8f941464b925a938e71f85a42a525c42a3a4d93257886972579749b4889116493d4c2caad1d2e54a2e481a44a52b834838a025d4893637c9c2ea02b94244867687a125ca9512b347c9427c47a6d132642164f3f4489b28caf1365595f138a893a3c93c6421536579274cd0f47cac4d94657c4d2147c1cd2747c2d4b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Offset 92 0x1000813005 0x49162286f0 :=
  checkBlock 7 8 14 0x13909783a551d2145b92342c344b88f2a9224e88fccd0a27e87a2628e727b17c4aa5d5a4844bc4c49d0aa35b893a15210774d9094ba541df09484f6425214ba8de735119429660d34d41c9d908971564e95e8f4381bd2335a765ba5cb31124788fbcc8f4296643a6dee05132a74ad12e20d6683a128551828c9ba7906849ecaf2248f069478849ac9b23c698fa5ca7c1d2b25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Offset 92 0x1000813004 0x49162286f1 :=
  checkBlock 8 8 16 0x11f252dc4d89d4349bc5c9bc2d6647a8c558b392a1a14659c969627ca32dc4348f92acdee12aad2644b96677a7ea08899ac944852e91bcd3613543672a32dc992544796e518ad23d6690c955e8ac9c438b324a9b41c92abc87518875582be0e871252b515204b759a8e6e10f034861b1d022eaf91cd53a8a91586956123a1966969228ac34ab56842a6b0d2ac8a9564d61a91ce56e07f40abc8e96648a760f130469a455a466a156912d455ab44892a45443aacb52b4a32ea3a1de2ce3f3b378b325cef43e6a8f928b347c1d491cd4b59d8b555d0c13b47bdd23255b88f8393515a4953f3712e5a94683a3cadaade709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Offset 94 0x4008204c01 0x164588a1bc :=
  checkBlock 8 8 15 0x242a51b4474b7529562946d9b9468f0754885c9252a1b4f75296243ca54bd0a4d4b156a6c5293e519722d43da942d85b93aac245564f9ee4a8e6484f72dd4a51cdd1e25e295ee51a3c9f1ee14af7479633721e4792f40c9f558952c573434dc9423d4a5897252d6e4bc8f51c1c52893c6c226372f15a5a9023fa55360e647a553e5891d49c4494a9792f430952ecc44d89b9792a8f2c55641d272361f4fe4f91e27e4ea50b92ac8d24485b2a5d46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Offset 94 0x4000204c01 0x164d88a1bc :=
  checkBlock 8 10 18 0x8da5e83a6347052c951e83c74598794796223d134a62a25e6f48d252ac4a4feb78688d4643e972798eab449cb9a6a1626d662961e06f44d1f4b93e9151852a3c6b02951f252e68e89a3e87a1a47d3eb35b8954645ca9442d1e94cd42e5134b89ad0cb759c3406d1ed1e86ace5e89a16919722168f12747acd13a3a524a4b987c955af709b4750f0ab8e92a1e53e979371b4786b23aaf838b3a4a9127c92a0e8da2b1d518790952790ab90aba7a5c8dc544b515495464794b25d5f0717225d564d87b0ab3f90648cb51b13655a3b1951a955aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Offset 94 0x204c01 0x564588a1bc :=
  checkBlock 7 8 13 0x2048ea8c4b94a4ca3a4c51d47abc2367d2ae260b14c83faac6f5691f4748d3623c95acc839df1d0b739877cf49547843e5f253bc87255573116a8ea821674dc6cfb1352c0c0d69b25d1e02fcad72978384892f2356889a440792a90a7f42c755691355ae56e12b2bacc2f91e28d6644a5e9b04d922ad21d0f2dd6644c4c15a4516e4ad1f44c22645359bcb756a152e122a306b4ba16b759ae5ef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Offset 82 0x204c00501 0x20188a1bd000 :=
  checkBlock 8 9 14 0x1318793a9e90f24ca728dee2753d29de7253bc2ccada0e8f818a720f210da5389baadde83a1ca379c74495ee9a84297436cf48979a0623c672062e86777a0ef328d218ec2441de69c88f28c859463e849a8e0ef38e851bbc778f6499123ebcc8184b940b63ec6d1e4447d7981f51e51c6c43d2b4794e51c4427aab4849b4794e8ebce3e28e2608259aac479e649a12851a4a3103a0ab284c752d9284291ea70e54390a5392b42d1e87ace0f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Offset 82 0x204c00500 0x20188a1bd001 :=
  checkBlock 8 8 13 0x3bc0799ac04f78692aad202206892150182bcc3b87753481c75053c9133bc8e9df0343c4420f0d428594051e799113dc1acb63c90a7bc8d0756a9c2361a1eead19caf889ca26ca32bc3abbd0d0af3bc955686b29c7d7997e461e68da5e81a6cf6206779e711101869e684c1433a35120f647c14f346cef03ec14f62ce72a3a52d2f25657054791b77abc2144760a4091a8f2b6561258ec14ad8da9e0e9308d222b34784751a4acc4e5568ad28dde2b4a30899f88f59c460223ca344c47946890ea21e84c44a947ace0a3bc09e8f2564a8f9eca70a746a25e6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Offset 87 0x10260009 0x100c450dea0 :=
  checkBlock 8 9 17 0x10d21e4ea1ab111e53a1e5996e46cb342d0f2de1a2cc43d369f7491b11d8aaac88a94b30b193a1e4fba443d0b52ade56224ab147152ce2621b2b0e258a1ae516e51c4c49893478e259c760f051072dcad44c1e4718e95a89c444d91e4fa1a59c14ea11eb71270720e23e4e8994e2cca744cab8ec450301226274938389b89492a82a4c2fa229285b8292aab95a1f1b4049590546d4b07478b341d132ac9b1025393a3e87d11eb3529571d27c2253a4788f29d03015185190583a24a10b287a3c9f5bbe451a3a49d1b28ce95295a0ad4fa3b1b4962a14588a05252b60211b9094d74946a510e74ac60e2951d2028989321c9f26cab8ea8df2ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Offset 82 0x304c00101 0x20188a1bd420 :=
  checkBlock 7 8 14 0x8f2dc05ba36634d4760f091314e6264796f1100ee9a6b4863643883a1e221fc8723c47c2546ef05396e365b85196f1b15b24f1b484b32fa3c810815ba22a78f945156a38994911b51c4e0f05222859274460a29290a4f054463e2dc8f274b6a9ca123b098382ea0e81c742247d9e8a723ca1a693d28e3b0916284a5a8ec45def3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Offset 82 0x1000204c00101 0x20198a1bd420 :=
  checkBlock 8 8 14 0xa494974a229b1d2b329c16e43d14fa11137d15664f8b353a0427c90bce3e27dd28ea0e22a74a1e88cac526769385b484b3a2c7d072f81850a5d1b51d2264a05b37a7c48516f311a44903094754e8f1264f8749cc16e3e7497ca30b6a68ea909132541d1e89879a571f23c478fe8e9e62148d3a53e5b092cee3e95c853609ba3c7c26e3ef343d074ac349031d44ce953c6c798e94d8e9598e90b38f8408db3d9597c0b3486ba751ec79a1e10ef98e984da44c951e164892051111ae910f44902b7069a6a424390284bcd4eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Offset 82 0x100000204c00101 0x120198a1bd420 :=
  checkBlock 6 8 12 0x11311b4cd174f84dd1f1b8ea263a4a383bbc1d2929de83d35113a8a0aae1e12f8da228f2de3b031114796e11f2d9294623c2ae6e92a8dde2de26f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Offset 82 0x204c00101 0x10120198a1bd420 :=
  checkBlock 8 8 15 0xef3dc3be4e39a0e22f4b20e39a2e93bbde70920e95846e0f319ca4e212a2c1d271e6878f351a5eef88be443dee8182761f033dc1b49d4d81769a369849d47bce4e89853a0e25e85479561cc8f2acda44bcc779428191211e889566d79cf43cce6329669391e44cb6120a1a3e22f31129c84d91e44c251b45d0779cb447946449629d7c881a127ba222ad133d0a6bcd2b43d420b750a3c8724e6e566366d126449629d74c941bcb73bc8f29e0685851c1c51bbc8394610e6d9295228d0777a3c11e6d21d1f3095251a6c21d024e8d2a77993513d2acb33590f0328c22f45a5a068dc1d1f13d2e8814bc55c0d1e51bbe122dc14e5b929de59a0e6b20e3bd07204a14788114255a5eef79a1c2ae22439425bc4c46e26136f32ad1777a8df31d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Offset 77 0x4098002801 0x40311437a8420 :=
  checkBlock 5 9 9 0x1b4f94244966209d36c9487c364640c9f19c398758da1e55c162ae91caa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Offset 70 0x204c00100081 0x20188a1bd461000 :=
  checkBlock 8 8 14 0x24e74c250110189a6284c449c851bbd0188be498a4624e75888ad1592fa26a2c46023a42b913809163693f117b86f0f28528c7b90127d2b9394e89c45f30d20281a1a40d0110d369e480a268728e22e50e247cf68988f202389b47d0db1314d74a27094484291f1b3cd01425f305019cf34d7c8f63887704064e87be47b3c8e28f8888b14f2b404919f2ef2123883d91f3d889e43da463ea1de648c8791323cab81a4e79568ef23d471d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Offset 70 0x204c00100080 0x20188a1bd461001 :=
  checkBlock 8 8 15 0x394870ef848faf315b1d06d4562244815b253be9b118488f2b480bce3a7510a405e67491522a7547c144250a23a429b49d1f50110d1f48224a6d8493a40c77cbc92c163a7547888a0a8f0db0909d928611d51e33c75e6f90a1c9e1a56a3a2be7b9df113cc7b8ad88c2421b1f3ca431d3a8426367bd3422249c9ebe11f849f5d28ec5423f09889d28eace0a3dc0a234c461a8524e439eef30a29e5053dd01093a59ef113e9422bf0d1113c90f1d3aa3df29f1521d2ad0791ace93f9265490f031d256bce221271d44ce91e6908b389897a2674ab6121e481cbcf3485138ec44ea434e94749314d478f68989386a3a758286727d0f11d434ea8f088a3d0936a3a4ebcdf2ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Offset 77 0x80004098002000 0x40311437a8421 :=
  checkBlock 8 8 15 0x4760e1d51e8fa8423e961e6ef3a63620b0f25a9ea36f35885b2048910a87a268f9131b0f941e1e1751e8b5ba9cb3082c553112af947845bcc47e0b154c40799769a8ec9636f95388d474f97781f30d3ca3c8159a7c29a8d2cd0d74840512a724d6eab2027c88ac6c7f2048f77a0a23d274696207947ab48ea841e65183a26a35b96611b8ac150122a989f24aa028f2225891d7cbbcb34f9f41de0e22dde7991e2227492c1ad164691ef314b8391246898c1c8981b954e5990b0e68691ea7116ef2224350a508fa40acd3e3e531454b32247125423a879e472bbd1e89c4477a2672a02a3050c9e792251e12747be5de80bcc7993e59a2a86ba55687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Offset 77 0x4098002000 0x840311437a8421 :=
  checkBlock 7 8 14 0x2cd314d4ba4983ac0df237852e870343cef88a3c53c1c929077c885acca745c479668ac1e02559dea3055d0d017c855be5015383e8d7230ab45d27286b297be5de23c12cd6a783bcc4685f2844351b82a76a35b9660e987ac480a8cb302ccb125c3c6774aad0f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Offset 90 0x304c004 0x20188a1bd1 :=
  checkBlock 8 9 15 0x16e8dc0c4ebcc4050a05bc0e333d4b65283a1a8120e4243ac1dde27475798204da54bcca3558791f4a90ea54bcd6f1d1194ae3679a022963da3642a8c9092a3292b25b0b3eabca783895bccb35581760e9311e5594d2a56691042e96932a4a3839664b9f411f51a0e5d5992e855bc145351d8d81ed35195687b28e0e46444e0e5bc760611743d2177c251d2124ea1690a460da9d12f2f216a38ec65e623c8590a26d471b02eaa485217194792e0b351a14599528f8fadc0fb750ba858c91d11e4da164bc64a74863ef31213ea261036153e5a08f95d0519484978ec1e0aa50b794a0e20e85a4679868518216aaa556a0f0977898c1c4b89777a0f0979843a9452cb442c360ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Offset 82 0x1000204c00401 0x20198a1bd100 :=
  checkBlock 8 9 17 0x24a4b5368394e41a3c13e1e418878d458c445d4751a20d2b47adc41907478184d68391e7d1fcab0493ec748106b3ea0d6e29c24278c7d3d95a06730738fbdd2579a5c4d83aa1e95acc938388307b55a3c9b7988f0f6224ab4647b479747520c1f473479074d5b875055a3e572726c97a3f1388aa44ad6616e88c3d1909b29e3295a12f321e445e6106818b3414256e465665d9e879bdc41a2683a3e4f4a91cc891746195adc878b243906b33e879c252b41c7bc451a851668d93683a2624c8f08f1fc7a8323e5991e7d2063a1361ad1f1f41de6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Offset 82 0x1000204c00400 0x20198a1bd101 :=
  checkBlock 7 9 15 0x2ac3c63e868e69b44c1d95925e87a7f113c4789fd563cc7f5391305d3b91e53906b754a2480812635a6a3a42a232b0f72f8f63de4e2c4859da3b1f798558be378fe256ab899ac1c489205563d90a8f5ba5c28a89a3a428489ecbab721d521e30d4748753d0f05bbba3aa7a26b753c1c23536898ab4f41dd56a3215122562344928e3e84a32478fa42bcd254b8a5abc47a8e0e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Offset 90 0x10000204c004 0x120198a1bd1 :=
  checkBlock 7 8 13 0xf6839d47888f25cf712e47c062283a3443d0a51ac43dd078884dcbcea1d4915589292f44d0a9a8eb112456e1531d083d14f3111744754525d4d3ca27013c44bd1106b26e5278a7697428eaf74688dc1c9d13b42a5d0f48c989464ac9b4bbdd62ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Offset 90 0x204c004 0x1120198a1bd1 :=
  checkBlock 8 10 15 0x1ec8989777a0e598ab21d194796f032664e9024650725cef43854a364247cef20cb741c8f51bcc8b836c95078188da068f41c88a7a79a5c12e493ea8dde59c249c91f79a361371b52cb7242f381bc448eaa1d4f7079479464992eab03a9ee8f2fa264b95eb78885d3cc29d1f44cd68581e641aac0d368bbdc25c35a15e69a8f388a070911312a4bc0e82519eef152844d31b2a5d2341c93bcc40d36f704b9dd037b842a9c7720d0f445e683c256228d3d1264052e48aac4992f4b922b71014453141e269e8f216e8991e839e4a93aa3484a067892621281a266b3bd074b823d3b849e27d51a963aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Offset 82 0x304c00201 0x20188a1bd500 :=
  checkBlock 7 8 14 0x4260eb105393e419167325cab04f3fa3e23f074450b424e693a3e4210740a0cab5188347c84a9cad58bcc4768a0fe90c763688911081a9cba88aad0b1439ec6e321f449c54d151b2fa3c8d91e40a9e3e4ac3e89aa693f8dc760f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Offset 82 0x1000204c00201 0x20198a1bd500 :=
  checkBlock 8 8 16 0x1074c9534944c5fcaf95916830b690a9c0de8b2463e4facc2d9065385f0fa8e9d29f59a04909d28782bcbe3dd072b9384ee931f84a0e0ea7d41c8d05490c7b8f8d6838b39597c8391a1ef7f27caf95a0c4f47a4690245a9e8a8f11d838f349d07418819cc9f15e88c850b478a1a1e8e92279c2492a3f3b53a271b09143e260da750972bc6d1d4a99597c2bc8b244ba1ec8b36c951e2648e91e2264a1d51d40ca989a2c4787b1d46722c7392a2617c8f44e4e9159889265132043682e9b473444e94acb279a2c16cfe43ce69153aac11d9dc0ca749c1231d81ace4a4ecb31aca705b53c763e83847d672d23459c7626f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Offset 82 0x204c00201 0x120198a1bd500 :=
  checkBlock 8 8 17 0x8f2acaf44c3cc0d35d40e9a9aa16f74790355963090af83a267bbc4908a5c24999b90287897c4c92c25198192b256a29572128c83a070920e95849d3e3f92747a3f0b213079b8a755ba5e61bd4b297372971b3cc92845ace2651aadf22ac5989aa4ef3264af24e8f11f1f2cdd29085595f4f47e270b22690c0de31d25e55622898a38e895cec5156683a6e98c8443d060fea153966b111e22d62047c65234be6e83d36129882aeab0943d2b88ba4a0a3a7491b2ae5e87c4e0643c0deb32bcce87c4c44cd659946ab7c849c832ce9a4de3ae946c2b6830711d4cbe5e315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Offset 82 0x204c00200 0x20188a1bd501 :=
  checkBlock 8 9 15 0x41c4cc6d0d206267d11d839564b81b67e3a60f1d25c42e0f1354a12910ca514852c515868234751750147c74b114d58c361244c27689d0d01819e4f312e86ba43de6a4ba0e0aba29e49aba63a42a34195d281a020b381a0283bc64a994881332d32c74264834251e86c5425c9989c0423c834063a25b074cbc55ead25e047a525b2ad32b3828819e4a3047d6ca72e84a63eb341c974cc163a1f43ce2294ab5050fe27c978293125c45c1de6b140612256514a920cb183c14a12b55ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Offset 82 0x204c00001 0x20188a1bd700 :=
  checkBlock 8 8 18 0x2f8fe134d265ee8f3c4ab0a384a1687883a269ea331181857c1c872ac4bcba8f1379795689a6489a8df2052e73135793ea323c22e8323f134dd462649f45c8f49c874642be26a32add30b24b0378c74107093695a899134ad378e83dc1c993a4ad2568f10b47cdc5495aab818b10a32165e55c4c5191f257c82a527a6a3ae9025a0e8295c1de3151452760e5691ee50fa96a0e7489944425f0f4ae7a93a16e941c2148e2267d2152d888854ce0e475d345409251d242c85939747d2163a61e15ee907327c57251f64e44436c944ce4a9ea5ee984d4d074740bf113ea3a958a722e0e74d151e14e48a320ba818752264e9192a3c2e90f2a48f42e3a89ba55623e912bc2bd1f48a648ea8c8515f070579365683a4a49cda2565f22c4c91e45d049b8eba5e305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Offset 82 0x204c00000 0x20188a1bd701 :=
  checkBlock 8 9 16 0x3a43e501519d2af1d2ab2c426d1e08f88a6dee7493a7881d6224f9e49d244f1559071037899413a79809d27524e8987908f3c9ef013c53657c9478847c04f14d90721683a46f157c55320459d5158695625c7d43c9f7ba6d62ad4142762203ecbe231310e11e9183879087c1d113ea74ab26ca189c75321328726d6209fa5c9d1314b88a4221c399f4752b488a755e0fb450f29d2ae269980883ac48990e06f3ed160e1b485256af1571388a660ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Offset 100 0x418231 0x8062186 :=
  checkBlock 7 9 14 0x8da532d83a16914540fe869b62a7884c90244851a54f230c544cbc54e50b0c4d94e11e21a6d539471552abc4a44cc54f185829616f14554e23d1128b1562acc42ce611553947074453d42e524a52727252a521269e9ad1315868af052c7d0742e1a2b95e89a9e36b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Offset 100 0x18231 0x8462186 :=
  checkBlock 8 8 17 0x13a56abe2a24e1872389a768ba16a52353d47c09b91a9c9d8f8a5858af275178aab61af122a122439664eb14ad8e8c522ab113a26e94a444ea1d8a5895aa7252b38985396256888a149129e5ac50519b54a28c8556a1b1561c1c24b2942d6a01ae268948d075a95b298684ecaf30c879ba9c52c1c2768e5789b2bca79d83089d56a6cc32d4224d62d536af04dda55a5a94a4ea9e5f138a81ad1683a6ec32d425d5a2747f5a94a9b081275364554a4947f61a9d8b0309d2154a43c4da4ab14356a11d26ca72255e9d0b136a3a2bc9b29d3aa509b46cb3578b39389d21aa51a626b58a826e8db0d6252c549d14e275368dad58af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Offset 100 0x108231 0x8072186 :=
  checkBlock 8 8 16 0x42c8f5784551e85a26af24a4954624aa31b47f6fae61a9d23e859f289a0637c49a8cb31670b3dcc386857a8c47d46899332508f86a1684a3f1b14e51b7e2aa522a85a3e24cef1865792b010c35393e5490d42c7d57c6d1e12d455292554f134050b4c896ae4c3454a909744a12b3021e73094056654a3685a3495043c351220d0b455ee49a9546f504ae368f3bd5e4d9660425372f8ac7c2cc8f9cbdc1ed1586a754644c23d314563ea311385abdbe80af4057a9c9d92a5a5eca60623a8ab7d1b85826d2b1d22a5cb7c45d1d579156191f146579862fc8d73258093d3dc619154e901578b929ca5ab96c619ee4994a0a52883ac04fa492352e4055e04babc7d2e687013dcf34508f5c88fa2d4a619b48a8b35788aa04712347b6197252a8e1aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Offset 81 0x20411880001 0x40b90c300000 :=
  checkBlock 7 8 14 0x8325e47acc11e6d30ca51ec12abd30c998aa6e3e85831ae4bd26487839fc0f79ec450b428958a91f137154cd1b3dcaf0818a9eeb35aa24102b921d6a10ab92bca547a4c438368634bc24a96192207947c54a94a82361b3b2bc9323e3795e63137292461bc7f83a1d6aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Offset 81 0x20411880000 0x40b90c300001 :=
  checkBlock 8 8 16 0x9f25caf047ea6a52f62a2548d0f2a745452942235660fea5255731f2f45e95f0b8484dd4ac32bc294bd8ac3427cbd9bc2c4a52630c912a4ef5397a85c26368f15e4a51b24c2ce2a9ca3a999eec55497227c9326d6a0a746c247b88a9cc871a47d4753962aa4af47846972b32bc599730945430d2608f36c553962aa40772ce9ac5184932353e13d91c55271f48d4dad50b1108942cf716657c448da46728091331453a16919691b14e62c45015482cd0a5d1298d8af889b4bd8aa642529bb155201cd1ea926602c5599723f96a11ec52e49911ea9152b5538a92f4b92d448824d8a7123d522a56aa78d830e3e1871f47a9c4d54e5997b01848c32a4bd10129cdab32947f09553ad62b07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Offset 100 0x1008231 0x8572186 :=
  checkBlock 7 8 15 0x8f61851a9c8923d13578754040df3ad157258bdc26d4647a2653c561a9d0df28d0e37c51bde1a4291b21c496763dd66a30a757b7d138aa0ea52261bf1144d4e7782bd0a539364e9be99c950d5884b66f3b1ad27424b34ac8d9bf0d44e2a1bf0d7bad412b58b0d1d276a544e2a0c353a3c854e813b034dc4427c9b89a156ac5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Offset 100 0x10008231 0x9572186 :=
  checkBlock 8 8 16 0x47d151d44c5191edf5782bd1e3d9474526e8fa571141d861728e9124ba228f0af92a3aa312d4ba2a51a3a4491e5cb7e1a9d2424ec4794681a74b35ca3a1152cd1e85848b304292b0912a42a7572a383af41e49d26d4e37d525e92d087a7a1f0720e5894edf8983c8fe4b9069d097445074ea64710ef3d92e8792d454994850f83aa4b161b141366b2c49341d722071d0dab91033dcf624a94c0cf74bd142652e23a9748ca337d0f4d8612146d264815793514e83b14954958620c9292a7b24cdf1f48541c995ccb53a23c6540c15465a292a9d09f4e889cb50f4d986c55485190d89b7d110b323c59c468a8ea2629d1345c8f6fabc47e8a8791f4ad0f88a0e89b0e2aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Offset 100 0x8231 0x19572186 :=
  checkBlock 8 9 14 0x274c542c61c1c4a50b4e89b25ea741d6a2269709743e5e9b089a74de53b0c4b89753a1eaf8aab425b134ea42029a2626a75a93714b3114d5165f1348e2a53e1614aa72268e82aa268ead6529b62b7c2cd4623cb32d493ab429cb598b7d4a0895a93a52b7c5a94aa30bd51acd7208753a8c29c778aab586f7083a6286ad4bd94853c1e2a85825c8747a9c83ad4bd7780ff2d8faf4b529c598286b330ce48f5e96a53c3453962df445ef09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Offset 99 0x18063 0x100c470c :=
  checkBlock 7 8 13 0x8a88f9de93848892de16f10a3898a3868c38888d8ada372f26e1228e231f498af4348f2dc3fa54215122128f2163630cb388a962a23c47c7c2e547130a55196eb385bd4274b14182962224287ae61a9d14b0b4784a61e9d0a58885d84ac5def3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Offset 99 0x1810063 0x100cc70c :=
  checkBlock 7 8 13 0x11eb32a421c8f59a34599124391e9da949d89dc7cb386a1e8a9872f05cacc47966a9286968988d2d4c3458b344e1711044d0aa12d56661ba44550110b4366242d2f8aa3e562840bf151ed0f4aa025ca3e3e11f35a8c8b244b52844369a509d3158983aaa566b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Offset 99 0x810063 0x110cc70c :=
  checkBlock 8 8 16 0x5b9f4998fa850b33e94a14a4d93e77c4d0b2d0513d94a4aad4b384b6728d2961af10b51b4a98d8a92d63e16a6188f2dca35cc7e1a25c49e371f849f29311e175364b656254b70954dad63e13eaf2cc550a344d6e459b49508f186a330843d11979751328ce142a944454a4aad51208595a6c83254a30955b9d22556a549471f49c5407f3ccc4a512749a5443cd64acad1e2dca3093224a398a3c6b8f8519164fa228989844d6ea122c7b1e49123c4891e09170a9511235468959c2c96851c4d0f42d6e79a222dca354825e4aa32a4859e654add2a4749ea2711152b73cd6b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Offset 90 0x200c601 0x21198e1800 :=
  checkBlock 8 8 14 0x1e63ccef88ba4899df090f774be426e522bd135b8b313ab9166e18890979c0489a3e778f35896608957a6259c0dd21133b94ab17c9c2174e142444cb41f28f5ca749395e23d72ad80c94479de8f95a27e59ab4b7226569671180c7415a9b44e4a709130f649a6cb37484f89f70ba4ad7b8b12cc4955e59ba47496f137c94512ae1424b14842cdc28f9631180c545b8e25696613649ba4b78aa161124eba4b77c887484478de4f8fe40e4a45ab450d1e8fa26b703cc9e9689963118088f13ead2dc4fba5ee42487a365694a39ae5e70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Offset 86 0x200c6001 0x21198e18010 :=
  checkBlock 8 8 16 0x40d4a59ac45ca4e30d272069392d4bae53a1632325c4dace130111f5c98684a4e9ebc423e85a4681a2f0901ad7291a568647d232ce4af12a42e4c34aa469aa2223e4a9d80c74e916e579668584d86f2049945d3aaf136c34c4b1749132260ea8b019cbeb145a849ba8c9974b0dee18684c94589ef1180897c7c424c392c0453e3e44d86f742de31513a0259555e830a1294b19b9fe2a85823d3ac32e509798e942de2172f10f3093c4536754b8a19f5112bc8f28cb159d1493a5a3cc7f84cd451963254560208354acc9f2628f8ea59a2f092e42856e143151ecf33c516c30b344d154e50384889a2c7f0c28aa3c9f78a95ef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Offset 86 0x200c6000 0x21198e18011 :=
  checkBlock 8 8 18 0x10188a3611342b0d6210685046dc29d9ed2b44d061ed36e92644acb188c048d8f645dd2479360ec4da8d0189be50b5785cb0c454b126d5ee911f3de2211574c0c9b9d28da6d5e40cf343d1b42d1f5c9ec21c90ae4a980887ae5e6749ee8f04dbe55e3e4f75ca8e1a9d0a223cef4ea168188993ae1070acc6b97a22f725e096a26468bace4a02eace7a4ea8e26f914692bc62a47c454912750b929ee8da3c13944ace2a0a28ba251542de2216b37ba8c12b42de24eae5ee61bce1aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Offset 88 0x8031601 0x8062386800 :=
  checkBlock 6 8 12 0x97889151dc7d3bdf27ba0e851162a5ca809f2f30f72862a42ab441d2640cf341e5a09736a9d2b26c29cda4da26f908b3695af711b294ad36c1e2ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Offset 87 0x10062c01 0x100c470d002 :=
  checkBlock 7 8 14 0xe52069d89903485de1f27ac4c49bbd0a53c4487a0210f9e9ac35a1d2188879486368f22681878a6f131ea7527e87047a1e5a78a06030cb5de81bc6275b3d879244f10f11ccd677a140c2f13e50135a3e56252f144e370713a27493809de0ff0d41c9d24de250ab47c9de15b2d4549715aa78188f2948abc478a527b089398de47a2e43878a94ad44c91359f32b46e0ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Offset 86 0x200c5801 0x20188e1a006 :=
  checkBlock 7 8 13 0x4544e953130819ad3af307b4e94a5091af71e629d1522e263cdef01041d1e91a07113dd0a103033de2ae920e809ee11aa789822ca737c4c9341d0192a7a12707294f78a8899ac933dc9d126a908b9ae5e7b9fe1af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Offset 86 0x200c5800 0x20188e1a007 :=
  checkBlock 8 8 16 0x79a743c5e68b079a2d1b265063c5de1e69d3c4e94d9fc1c60e4d93212136c6c38bc49b74a5c20dea779e6435227c90d4e9073e4e978a3c35a364a939404e512a7c9c5e63c47324297a744ce0e88a5c3c507254f91dc6ca589191a0e878ef474e5245111e2879f27ac1c0f152d2e1a8ca2272bce566b4787920ef111d234f29511536a9407794cdb2d296062372d1d60e8ea45d220ee9107404ba4063b1525a8ea4488a2a4b903839e69d1ea779e6e54ca9c12e419264f26c4e9de808e68708b24c9b7a93a8588887c051b11d88a36f54c890a4c9525c671bc7721487078a1a532552e4cd0e8d9ee0e1073bcf6459368729de6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Offset 87 0x30062801 0x100c470d400 :=
  checkBlock 8 9 16 0x454b648a42f10fa45e5a2948725c3ca9e2a1e294cb485a531546e2612922f1b2ce72911292fa1e9d8ec1c9da36319268b81ed3a53a3658cee3214489a433b45de209b39ad48511331a75178889fced1149d079480fc833bd29224f61ed4a9d9285294d4490a409b49b16a42cb452ab49da1e5a879165112968a9d8ac0c095a951e53a266d4762a047c451b939f56a2224ccb521ca589a328bc943d91343e731d22695926438a8a365d8bc553af91298a9e246cf152827e53132730b43d221367321e8f46c4b60e88a7a85ca56af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Offset 87 0x11062801 0x100e470d400 :=
  checkBlock 7 8 15 0x12f0a785a532109b948c226329516228ec4c25e94a2e6b25e9d9ec4dcf6378ba9b8989326d4558b94939074387920e3caa64241d6220696a7440e5b071365384fab4872153b151524861a27c870d64d9ed3a9789c048992290895ab7230c68a90e8b8a785cc48591f272b6489364fa562465e18c9d2449f9188927e168bc4e1a2d25690b1349c9d42e0214a909525395a42922245ca4ec4e0ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Offset 86 0x200c5003 0x201cae1a800 :=
  checkBlock 7 8 15 0x9726c94a232f1064a52e5ac4c83a2a25c5496a9b1525a8cb11455071024f87b214b52a6228a88145e0e9d89c044950d41e5e4048089ea5c3a8de8ba2a598f69b86d149d20e7f3c852c350742c1030d4d96c4ec7b4b840c35034dd1626f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Offset 86 0x2000200c5002 0x201cae1a801 :=
  checkBlock 8 8 13 0x10b2433721c42e1a5ec9478a5288bbc244ef78a1429de2888f9445de8f0b5244e5a5a5e1ece54450d90c74488f93952e3c4732cc46cb11d46d35a5d0a121454d69d1032f53af91034eb9448a5290a162752192a2a4552172bc4f713091a2af147498a3a8ac6e9a5e847aa4e53c44ccf1298a73fd2d0e2520927890271ad80fc9395a3d4e6b03b9f9ecb39783aa44812248723646c8135a16852f459c94d6e369b9ca294bd789ee26f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Offset 86 0x200c5002 0x2201cae1a801 :=
  checkBlock 8 8 17 0x4bd36778a2c54b53c48aa74bd89be4778979157c9e34d1d49ea4f2989a16f502d62af943e46859de28a77a3a5ea7602031cc52786bc42f51586a16f504f9584f54ca9a2a29d272b979def98da3c81a1621dea8083950f23485037783bd423eb94b52942f96685a064daa41b420cda5a8fb4d484a58182f9372d4ccb5809f285a762626e4ec0c12e0d6494e9664da6f2d89c048aa7a227358d9134ebe41458dc4e9a04f9767254a2b1b9ebd50a21ef90b5456368794af542c57ce548d297acbd01087c8dea8087ac3ce577a4e874851f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Offset 77 0x204018a00001 0x40311c3500400 :=
  checkBlock 7 8 13 0x454b3284a52f4a923c86847ad4a73c89f25e271b21e8691e05197a266b5a94a5395211e4fc8d0f43c44549113e44394f0d5a9425297a80bcc444a64ca2a28b0f10a78a1ea2c4d6622b1107d9d9e643c3c4a4e7135a94ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Offset 77 0x804018a00001 0x42311c3500400 :=
  checkBlock 6 8 13 0x23a52a75d25d2360309753aa579af4408a58a9e2b32c44380ba9f4bd15a691b1b4291b43d1e7988f46d1743d034541762688a2e8aa75d2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Offset 77 0x4018a00001 0x4a311c3500400 :=
  checkBlock 8 8 15 0x2272925e12f359bd0f29e2658ab415a98a2b2929e26df2225885aa544b9128ac4cb16fb94569664a494c44ad5a9624e446c6d275149d928ad2364ea53138a94ae914e2352d888b52c5d252811281b95625e95a0a248d6d5252cc61af317a2b72f4f4a77983490e3c93a48aa5be1ad2723e11b5167af345d15989e43c9022d88d2a41d9022568b8fcde79a2c4d5a25e29e26ad4841fd5a44d66234b32764a90ba606f128679a6a2c50f4862a2b4b14b83c90f25444b159854ab4994b443b7d114541ce07218e84f9ec9743c1524bc7cde4f96ab3086a7e5a81c440755395242963454852e2d4851e24e9029da3a5aab4998ab7e2701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Offset 77 0x204018a00000 0x40311c3500401 :=
  checkBlock 8 8 17 0x8a9ee0e4ca9423cf78888f4bc871423b91e7b83aa42791308f99bde220a6a148b2350d89843a3def110ee0fa3b2468a9c51ee95a97a9f01fd2f4392e561034b08143cbcd62da164bd0f3e43c90246bbe264f52f1ee9786b43c443bd2b43d0e97a3707478b5294a1122839527c94a22287c1cf92950e711ca4895243d01444a991a0e7c94a43a3de60e6792a49729425d132349a914c83987f22d4b15047d168da0e6d1e47f2f90e52bc48e9264744fc4c46a7e3bc1e5a9111e498534891ab574a9c89889a1ca723e1e27d0f11f89a5e9eca50d05a9765e1d49921dee8f8884696a4bd2c1ccf2438874ca9d1383842d15a9a044b9061da0e06f9dc3d1d4450742d4e8f22683a1610e892662b2922a27e160f69f29ca589bc5d2b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Offset 77 0x4018a00020 0x42311c3500401 :=
  checkBlock 8 8 16 0x56ac456c4d210ad45accdf0ea48a9c4794e5689f08748a2a85895a0c8716c96a2e26a76fbdc4ebcc4ecbd478f323d131653af91172cc9328a8da5e2a1b52211a799748f08a9ccba994eba41135e8e27b23e0e44d0d41dbe928249168fa67130838986d8a895a0d1f44e1af7569d212f131fc2f49521e56928972748d89b7c4a90b435be9295a8f3e4ef3a53e1b496a1adf0da46a3cad1d222dbe20c8b5693b13538ad3a566f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Offset 77 0x4018a00000 0x42311c3500421 :=
  checkBlock 8 8 19 0x121539d286c1c494df2a411f1191a0eb5a5a430100d70f47a754e5996af91323941332d247014e84688d5ecb5e2ad1e240acd2e2b4b54844093a5143d95a9196a9d196226fa43013bc4283dd0a74cd56af93942b4a946cef4065a7c9ca59bc53e1de83aa410681369013be5286ac407b6faa6027c962778be0869956a5497ce9264df7ba7c359322d5074a42431d2ea2a45a74f17484ea1af713a4c92b83c04469524ebc5bea703da7d2f88a4a839e20854fcdd293c5d2b343c4cad885a9ca90a727e26f741dbe479e60f71313241d196fa9c4bd3286acc237078ebbcf37287b13a4a5199688d93a478e687c1e3aa7092cb6268eacdd210b74acc27d524b4e511720e8b88b38a365a4ea16e909721e1a4eb7d4e0f727e5ae959c4de291 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Offset 98 0x320c4 0x20188e1b :=
  checkBlock 8 8 13 0x2bc52d092e95ea7057952a795a1c5795209d5ca5d4f134544ad4f0b12b94a0e50a16097899372942e120db0943c9d294a1043d9e5b318aac470a4e4d851b862281a1a21ae109184a9d0b5b825e3e8909725f1f42e1a9d2dc4267aa6a064e929236892750b25c26e7a85a961aa75c82754b1142562f314e14b1586a0e4ad0711786c4e1614e86a16912bd6e13649d1d4ea0e5ba131f0b72961a4360e4ca9c224a541d4644d21578289d4994b49d474a553c2d72f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Offset 94 0x220c41 0x20198e1b0 :=
  checkBlock 8 8 14 0x878488da7d0747c8f276a3529c22845094ae13e51315014b318fa0e7f27de30b0af8aa167984352ef37088ea0d19494478ef1541df22269f1f283852c2d073e572a31073e546af78a742e49138515294a304bae61a8aade3e25612b1f4adc3152e412b154a63e9b93f0917285c351e26a97454a512da6a4690a124a47313e9d8a972e109f918438be85274954b94a47e2af122a2f94a2528aa2e6b4bc3626f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Offset 90 0x40220c401 0x20198e1b10 :=
  checkBlock 7 8 13 0x11b1ed3a809265190157a3c23b0157c1cb707522a7324cf35288392247cac74a76aca6283a3a86c6d5e10d95c04a34bc86bdd1b5ca9c3a5113cd259688f24f0d12786ba62a45c92a3b034550f14ea32c6029b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Offset 90 0x220c401 0x24198e1b10 :=
  checkBlock 8 8 14 0x9b22683a9cb712989c5452d4f0b14547d0b53a52f308f5289f28ca50a31c5114394aa78986b089af86b294a32630b36a9d72f7089a0e9d4c4938e90744e2a859257988f94e88c55eee112d253131465388f29d1f45c954eb862a86846a17252530d08957849a9443abc85b854e2530d22670a569d4dc56060a788a26e109d5286515cb770c5452853a1c7d2dc9189c35eee91464b5369282532d49e1b1323d5e102a315e43a6d7203d9dd471f02c4db0357881a1d1f2b4895c9c2a70af525129b9f8516268ba9288a6c4368a47abc22e6b4dc8fb5c745b936898e24293d928f788b862a28c9521c0a735a1cb91f65b13095a1d4e4992942d5f1d24a15f678ab860f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Offset 86 0x10000220c4001 0x20198e1b110 :=
  checkBlock 8 9 15 0x2bca322e8a07553b84b92be463cd0144c793a489bdd2e83a742bd4e499ee3ccf73aa0ea904c52379a27292954e8f91f44cf340e0207f3ea5c1d4f345a95ee83c244ae260ea7f44c934c6060a72ecbc98a2ef741ce9528959b50141ca342d5f150754752e2024ea5c8483ad050989a56989098bc553612b89c050b41c1d481a29d2518f24ea17155788396e4d9d4a35c91328c3a94f0b2267492651c54518f345bdd4af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Offset 86 0x220c4001 0x1020198e1b110 :=
  checkBlock 7 9 13 0x1725794a09398ca470a5d0b14e47a95e70910325a84c7d72579c28b8e183c044c4a5254a3538af8390941e02f112981852e3e81a262553a9709596a4a84c1e0217228d135295f0b12f0178c7414f1324dd24749345de247c8f4f60214f1b3dc41d1e42ba444cc2839d241d134ae16226832568f216a77bbc54a44c89a3a81ba42d89b4ed46f108f35c055f15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Offset 86 0x220c4000 0x20198e1b111 :=
  checkBlock 8 9 17 0x12e5188fc04f94d826cf6f941d0b3c48090711ef9749626d11349c8f80a0ea35782269181ca4819e31508ac1dd278c2c22b1342cf6224f94554647c044d8f75195e5384b9f2519bc4e5e678a2687a0e7c9ec879a81fde31f42cf928b0192835be41b5034047ba36f9a29e2a728a78abceab986a74256f93c53a41d0353881c2e1a1124983a636f942d034ea0c8f2069584cba51385a370710e4b91e23c8774a4249a9e2a22695a9c10345a5673539373741c7ca5b1b2756204ca9d17859f2f141d0304b94ef141d098fa1620c8f2164ad3a84a9ca37bc3572a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Offset 97 0x60189 0x40315c36 :=
  checkBlock 8 8 17 0x236236a52a5252de2a24d1322a52a9cef84bc44285487758c44a71e28c9721ae264aa3a9914eb79484beaa994342654eb78ac0c8789928d4a09b8dc250d146548f28688f294b728e131f498992bca926d130f123c8397a220bb2f04c9fd36a344e36a58a888cac43d153c8ff1b11b8788d88a642364da5d0f4694b4ec88c4c4ca771b43cdaa30958aadd4ef510d5284b9ec4fd0f4e44bc7e1a81a3299ae41b61a4ba06a54e8952e486a1e88a066d2a41c29d244a34a48786a1e8183f9470d40c9543d368913247a069721a878309e248c350f40c979790947d11086cacd68da3cf125c9943e4240d2aa55384c5279fa1e778449374d2348b25c9d8fc449894b091062753651a1e1126d4850f2954e43c4c497539b49d948891724e96e9704b94e9b9ca22a58fc3562f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Offset 97 0x2040189 0x40335c36 :=
  checkBlock 8 8 17 0x8f529f63620e52ae65a850afc6caf4bcef84887254e906bada8e0e035d6d2b96952748f3074344aa1a3a9462a48da8cef94c263e9308794707449064788321ea15b952147070f949add2a4aca343c4d91f1f0a39d81fcba51a3d0a435e28904c9b52a434f141dd251a4d4b1502dd2aa33cd072be1216e8d78a2a44ca30f707444f354c04212b708b5485ca1546749de3e2a4b90ee52a8d0f29e0a33598e3e87916b789bdc23ca31fc47a5e1223ce90f786a027f0849b636258fe4da5c7ba0e4bc8f2247f8da8de21ee652dc32a8d5211e23d464c8a354c77748e9494f315051cbd073cc1fc7325e9b1b36c2411b1f328e62dd42a94a846d2b479b47b9365792f0907f359ee3dc9974bc54aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Offset 86 0x200c4801 0x2119ae1b000 :=
  checkBlock 8 8 16 0x40d274ec0441ca55192346cb1123809634b4e52740cf247d0b0911320ea394a7a48c3da8d3d8094af12261dea78490944de247d0324a77a068992740d2b2320707809d31d20e41c7ba3ea530903065a6a474515e5391ea536881d141371f79a26808899bdee479ec4960323092c7e5b074e851bcd0126253bdd52226919e70114e1be263fbdde30d2668ea1a95851a9c758d8f64651307f4d92624d4e29d6222caf89c34499165b8f25794e204653fba606226814a424d3720e7220c5153aa797c35110778f83794a8b28c838988153ba5ee1133b94e4e90283c7c2764a08e9e63f4b43e2283a3c2764b0d8088da272509b9fc4ea62849ae5e495460eb2345dd289c350114e898a5a9d1374bdc4cd13979d246d1351c1de315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Offset 82 0x200c48001 0x2119ae1b0010 :=
  checkBlock 8 8 16 0x47c247ca743c4f9479d283a9c2563d90a3a9465883fa9d2b44e067b9b5d21631b28d131d49d23c1268f126a744cdae97c90944d2b2268d88951c1cf7045c4ca77ba3ae978c544e811e7f444daa707f4850f5390f478f651a75e67495208f1f47b22c26d374794e6125d3a54bcd098f92123cf908f0fe9b78a0ea30a9a574545df283829cdb4d225454d453e469dc85e2e98a851926799ac97113749e68309774a9def0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Offset 82 0x200c48000 0x2119ae1b0011 :=
  checkBlock 7 9 14 0x121478a2a9d463d853a651f23c1331f53a8e2228e0e58826d46a127a8ea3df24751b23de214e992551326c8508797d5253a844794683c04f7708b91f27ba7aa72c420e8744c6f419361ad1347c8fa27015c91b579ec1d8911fd2143c878ff2b3592924b0157894c943e5e67892743e02755ca3c578f93c53647883bcc7ca1f010c2f71eef10f72a9c31553a8e1a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Offset 97 0x1048188 0x40315c37 :=
  checkBlock 8 8 15 0x80875296429d3d444852c347d28d2642c85a0f191470d4e87521625e9090ea541e322249786a754ee514f1370142c5192aa78490126a518ba74cb497aa4147292954e28e030986ab4838396229d42481c05364051f3a496c94f50710d68f2b6925f10b9292f23f21425ca74c1c489164691e43c7290b479ee8fc44e94ea954eb51078f90d3d5014d90723c9d24f013dd46bd095c1c8f28c72a0e869171f498a928e0223c84af4837b823e47a2d035aa1b2339474a97072254eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Offset 90 0x10240c401 0x2098ae1b80 :=
  checkBlock 7 8 16 0x26c85a0e89a52a321e51895838af28d078084dd2b3a4851b50f47abc9f859fc30966166b92048f1fd4644d6ef71d21d31b49c3bc55333dc11e9b3c89b1f5d27b9731f889152dc8a9ef1128e020fe8f1aca38583fabd1d2344551b47a8c7d83a4c052ce5ca80a1e4a8a52546f2062a7b97487a2283a351e23c46a1f071024388f46acd4645501254a924487c1d6e05d8aa5a732349690b46a3dd2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Offset 90 0x10240c400 0x2098ae1b81 :=
  checkBlock 8 8 15 0x2965a1eea2a64955b826e26226a3265ee49a161324bade032d5ca148690f17a539263ec2e7243453a164c90d528fab32de5a910e95088f4341fc534bd1e6d23625a979b51e85529664a8831b4772bca11425190a2a902955b89b4048929440513838a12bd6e388419fcb344d01519b44f946795ec5411aa322a53c45075983abdca31264c8ea954356ea9099599260a3a6a1a8ec1c94acca91424a89527ea349ade2a44c8f042c1d46af2a44787b172a323d12b38588d14a46a3c172a52e91a9911ea325441d2a51add4ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Offset 97 0x4048188 0x43315c37 :=
  checkBlock 7 8 14 0x44c29c44cc2b356a070109f59a2698c444dd3144e22e923280889a5f09569190b389c256e25f1940423e024f820626a310142a3c9f29612ad11384972214b528cb380ade5abd045952959d28f528b712759a6e8fa631102ccdaa547a524a93e538a723e794eba56a12b478e694a2680add7b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Offset 97 0x80048188 0x47315c37 :=
  checkBlock 8 9 16 0x9ea2611f374ae2a13335a6f4b83a74919234750f4b459a344752ab7096946468a91a59a8e4a28ca720621cb728d0396a4b2344c2347d96a4eb325a4ea3a16f239e9471588852e3b0943c2271d9b8519753544d3b1542e0eb50b35180af479ad47090974ec560e1354091e86c544ac244a93eb55baf45aa1210b2d2a50d26b0925ab58988396e89c745a973254a89d14ea941c5791e8787b92a0f092cc4d8899ac8f91a0e59ad546ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Offset 97 0x48188 0xc7315c37 :=
  checkBlock 8 8 16 0x4341268da626d2428d94699a5628d334994229e2e87a755e5b842d1e5992a6d11e23c875392a9d5ac5420f1d5aa1a7285a91d4355a7290a5ea6c1ece9214e54d90d484e983abd3a10756c750d25ee5538e93951b8580af97cad1325d0b1b0a5a153653a4259c443d94e498871ca87cbd2146cb55787b4acb559c1c0fe6d04b3f88bc1d3724c9b4ae420f69b41e1e9d5794d24c4dcb444d365392a9d5aba41fc538ea49a554b7289528a9ba9d135a8955eade2b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Offset 97 0x460188 0x4031dc37 :=
  checkBlock 7 8 13 0x3d51e3d5729b27c8d95e548f38fa0e931725491157a748c9ea236a52050727484a0eb92a5e61cd0941d1f1e62367384a0eb92a5111118792183abd1e222f541d0326c7aa069094383ae532a7057c0c9d2364591b094283691b094449d14a5ca9c276224c4a184a6de6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Offset 97 0x860188 0x4071dc37 :=
  checkBlock 8 8 15 0x22a994350b08929e2621b1329e16a314b4ad4a5493a1321ae272d4352185c1c9287ac7d0b21e0e81881c944684cbd4af85a4a81c1d4eb310d4244ae0f3340d4e2472d29c0eb4f92a4e8e92179893275470d10b0911796a124bc9528c997aa9e4ec1e3e2cca52764fca553c6c44ca351e5a1e4a386c1c83a12f385ae44a8a347cf31eb078585c94635c7c42c992448d7ac1d2659881a161668b46d0b84a440fe5f4a8d639bd43c8d651ae54eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Offset 97 0x1060188 0x40f1dc37 :=
  checkBlock 8 9 14 0x29487095498f52431145c28deb0d8fa6c2974d4350b43c51c1dea425110d64393986a22f552a9c42e121068694288a0f0b08397d2a51a9deab7051ce4978684bca386c7d2628e1626d0b40c9741c2429ea5e3e8589b0938fa0e4d9dc8f21d470d4e85192f3d20e12e98c267a819b45292e81a0e9d1394c5122752e25d4a14690a249d25e5214a9741e3e0a5a7ce51f40d2185c354eb90a2a628d2d49d88a1a23f1141c5192e9e90e98a230d5290725c1c52e3a94a4ec35721369b9428d4f40ea9b29d4a26e530d41e12b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Offset 97 0x60188 0x41f1dc37 :=
  checkBlock 8 8 15 0x20e4e937111728885c9668715e0d6b3539131325532045cec98a552239a9caf95e5cac56f2916e21297089a665e2960eb32dc83a1a3dabcda21aaf20e4c55e2370784936b1474fe2750d2de1f1516e57a22425630b1464350759897c34599465a93986ca50f5c828d2589a0e8921ab31424aadca98a909444a346c28c86abe0e4dc5451a0e1ac46e0e955b9090ea5bc35731f498991325aadd1b1e42e51b41d6e9509957c4c8a95e4788aa660e2348a98c5c94a46a65122948f41d26a385886cbc9544c95a168a92a2971f2bc8742e220f297ab32b42c9583888ad4949ce368f13d4752942cda23f292168f5985d10fa4a3a44e526d5ca645792204b9da5d724a50b23d1a0635c91343936892a457acd075a92aa31325c8919781d48d549225f4a89151add4ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Offset 83 0x8100620181 0x100cf70dc000 :=
  checkBlock 6 8 13 0x1021ee6d498de79cac468fe4996c2344abcd02899ac8986b44d1a5491244ca94ac6c92a3a278c222d5221a32a24813a62a690d610b22cf343cda83ba512549cc89a0e449f291 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Offset 83 0x8100620081 0x100cf70dc100 :=
  checkBlock 8 8 17 0x21c22b0d47cd72f44c122b92571b359078f880a0e6b1531f27a3c90f0d38bcc46cbe578e68a8a7a1ef35284985da68fe512353b3cc288fe48d72578e73d3c83fa1e5f0a5459673b46c35a561452659abe5e10711b0924e96235528a9165f1263e63679a0e734a9ee4950702055e87c54f73ce566b43a3c4b4528c71b2b894c5436c6c41cf343d2b2d39896a449b22c9f0daa509f8da5a859ee8d14a46c6113d0b454ae4a52d399c61a49835a0f1b2cc8b0839765a9111b2d916488da8aa945293e499cc528c6af21d1ee908b9d91231926445072371f20f0b7993623683a3c931bc9b57841cf347966812249b5c8278a62048d2a5663f92f23cb73b1152cc6d3cd023891a54a2c8a9129b41d0ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Offset 83 0x8100620001 0x100cf70dc080 :=
  checkBlock 8 8 15 0x21c9910d41d0f9690744de2e915278829a2d0e0ae2692e439063f43c4390678aa522a320e459461ee3a9a5e23dc45a8d52252813dc2cd168da16f114693252788da1bd46a948adc1b424d1e389e497848993dcb721c3dce2934881fcbe43a3c4b922990feb778ae48a8a3788329dc8f28c8d2648b5488908996bc4a948a547488f3c43dd1f2d48822a6d1d491359e243a168f21e4b52278a6421d0d8a9e2e9578479e66d2cc7bbc572a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Offset 83 0x18100620000 0x100cf70dc001 :=
  checkBlock 8 8 16 0xb311a0f54a2273b43cb342c59a16a55c823f1335a5d152948f11f27eb68591eb35e8479068b4fd0f0b930a1a8aa1eb397a8c5188f44c4391ea35a90d04b94685146b535a16b90be45545809065ca168f59c443b91f29515478fe0ef0d4a48f518455324a6272d21e4b61a8590b78a228d22a21a8978a941948f4fad566e921a808a32d63e25c30a7c1524bcac7b22e9e28d3e8329e28cb58f8b9879ae260f69f1151e3012e6771f42c0e72387a160a95a8fe94a8a5f1ccbd8a8b52a531869732b4784ba8a4ca44a913e50839a64d647c9f43c8f122f1448549cc9123cb93aa1430841a444b9466b9491212f092a45b244e93a847cd6f12a4914ca345152e519424ca2680822e8a9728cb942c8f27e1217c7b23c9f789393c50948af566b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Offset 83 0x208100620000 0x110cf70dc001 :=
  checkBlock 8 8 16 0x2da34b327c952bcbd0874d93e4aad47895e0733c51f2bd0a6b1d5665ea641ee1e1272347a164180c67b2ea3a4b97ab98f852e3e9b42d0f1e294a2566a30755497208f9390f9ed7c5ca8c0e73d87a1d295aa27110b378a2a5a80925a94c7f57d2d0e17245532af2d6264a91f023d7a692d49935d2c2bc9944d0a54857cb4bd4a5e30b51c1c11e4da8d6af31665a8b522c972a52a0854249535d14a1c3c892d49f8988aa045ebc4a92bc16635cb49342ae546b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Offset 83 0x4008100620000 0x310cf70dc001 :=
  checkBlock 8 10 15 0x99284912a5071e48f08a99d0a4891ae9139455320bf132550f3a5420fa9554adc5990641cbd2662647abc4186912a3ba7647af41ad4a838f6b9518a3264455d245a3c7b11f2b0ee2f85f98c7c4552a789465ac1d6e14ae928c8f1157494b2b083294a1265461f4a52d5d307579fc0d31f23d2944c3b9e247c771ad1396ae5460fa7f22c8aa843d9069f2d4949e64c889a0f2d43572a35b82856e748f251a3c9494a3e8ea5ec1c7896a998a5266564fc4d5e0f2369e25acf50720e4fa224cc4c2dcaf27c8f4288d5aa2252932a316a42a1e4791a235e2e959a24529e686852a3c79a8d6a152458fe5aa54789e6e9122a35b83c96e949333d07f53d1e35ba4a31462d49974c1d5e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Offset 73 0x2040188000001 0x10c433dc37000400 :=
  checkBlock 7 8 16 0x11b9c95e8524a5ca569bad44dc9796c3497a3626e464b8af77c242bc3a55e7b4aeb611d57a8ce98dc1c868ee1dc8f5190d07baf9e4e92553611b3cd6a78922214f29b2650725423e0e2d61aa35c851ad4a915278c343588b4ac243a4b546cbe47c1d6f1f08da57075293611642884aa47f2fa556e0318ee36524e91e4874949595a3c3da1a4a9d29b2228e87497c6b31c7c57821ae944abe5243c1d6b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Offset 73 0x2040188000000 0x10c433dc37000401 :=
  checkBlock 8 8 15 0x9ea0eb90fa529725ea5e89a44488912556e0b33bc9b8984b83a148d2950d5ccb459ca52ce5a9e8a3294b383875295411f61af101c5d2571e5134d92a5b865204234ae9b07f3d8dab929415d362e4a54796e83bcd46b521e50a5a1463a9331b14643c1d4a2556e051cdce94a4958da6c7714a23c572551d4dc7c4ac1d6a01cc768f13f5192a9b9bc6c4f831a3c6b518b516a508ae4aa3aa3265371f2c616a955b90e23d5e12a4b2bc8751c1d7a27c4da650f10e43ca342883a8ce9435e2a51e24781ae26439d2f152a1ab315e3f844d32af51a1e4aadc2549b2cc9a10ea336874a6cb713b9c91341c9b46d1f388af1a4a521dd2a386ad410f57a64da2bc9f3c8b75aaf51315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Offset 94 0x400200c41 0x2119ee1b8 :=
  checkBlock 8 8 15 0x7f4bae52710a3dc7f1eeb30249ad72979ac241f47f42a3a26d2af1044d732d22681a528fc250a08b359664fc4de212e5192a5a8d70911eaf4ac5688f8483f91e7b78ae686b708728c992b440d6b1d4d88723a59a8c6b5793b49c47d2e12f212551e0ca419ecf951a757210e4a8af1fd468584c9459859a1cb7898ad28e12102a325c9927451a430913a274992b5471357828cf7090429ee13254745190e8988942889a752a59cb573071120f74b9f44a9469096a9b84890a069d424b724284a4e973dc4d86d3e50d4e9ee83a8d72f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Offset 94 0x4200c41 0x6119ee1b8 :=
  checkBlock 7 8 14 0x2b6124ca6e3e959f32f01e61b37256127ca568ec6c518995790e25c9521e1307090a3d1357879cac2f93f1f17223d5f073fc2c2150b43447d15869de8f8d889ae411eb985a2aaf8389dc7d0742de622a7cc347cc1d469d11e0a556a2a9dc263e272569e65bc2412e6b274b3528eab98684fcb5451461ad2e458b342c9f86ab4b745626f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Offset 94 0x200c41 0x6159ee1b8 :=
  checkBlock 8 8 16 0x4bd5a5a93a8996f152430b1364841ed2e83a757213aa385bcc2dcad93848a728aade26798a52b572f70a52be0e146f32cd1f44e167789f2dd0d0529d55a859725186b172b723cad86acc4ed4a5c937134952e55a5bc7c28699a5c52a7d5a4548793eb35bc4def091469d81de26a38e9e62725cc6ca141cf392903051636a321d0a3cabc8d87986c251d16f2b0b78992a43a4a52a2446c2465992a951e8ea2626c952847747452c4d469d8a889c351909747bcc8c9272e61a8aaddeef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Offset 90 0x10020200c401 0x2119ee1b90 :=
  checkBlock 6 8 12 0x1662b4e92c4b74f85194e4fba50e48c4c29e765688f1aca75b9e70901ed0e47acca7888a9212a779847a9c8194f130a3479672774a942948f24de6569660c23bced0b44546b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Offset 90 0x10000200c401 0x2319ee1b90 :=
  checkBlock 8 9 17 0x12b83857a9c3da26938e29b15e93a44937489d44ce9568b129ca92b56e15e7b053c867649a4694ba413a7f3a5314da2645ab4b78a85c96ea715ab385c0c424a58da1e0694dcdc0da7984a9c4da72598d653c4d465b9131360d2a72cd13579e489274092a6ceb274ee8a89a2e9a8af9ca95d2f9023e42a33a63e8594e29c26cad41d2653ca61210e8f0ae23c572463e43a6c88a728494a10943cda81c8e525150f48e3e7ca0e85a9d72f30732a6469f9f228d1725a8ea132306b28d364facd5a21d21212b724e8aab48487cc9d094553623a61225724d49d57a8e4a10f13026cf6af8996e58c0c3c846a3b4b2cd4626d621459ad6d0b89c9e22425e701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Offset 90 0x600c401 0x102119ee1b90 :=
  checkBlock 7 8 12 0x20f033ccf70f74a6271104490e42abd627bbe42950b43de6057ccca74ec4d177c9135144695f0b81c944e89d15c4e8d2f94d82155a9690f312744d8ca568569053b0328a46d1e4ebe55e14e07520bdcf947a365d083a9ce68d84ed464ed4ef73e51e6d1217b892a3c9345c892c5f283a754b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Offset 90 0x40200c401 0x10211dee1b90 :=
  checkBlock 7 8 13 0x48d1b445314248514e41d5e93a124dac4f72228384291a93c45729dc048d85d236124248dac496a3628e269d998445074eabc8b88ba1e0699a0e2565ab980c9451851c4d2b3bd3a2275f28c2ce9651a268745e031d014f2f8da4c953dd1e5b90949c84cb54511e2468f29d4a9d929112de020c63a90e6b2ce2715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Offset 90 0x200c401 0x10251dee1b90 :=
  checkBlock 8 8 16 0x16249497c1d4e59ca50b13659a5a5ba2621c43a4ca52ce0f1505126681a954e12545d4e519ac7b83bcc97a8693a2a4b626f70a52370753883c6d62ef27e4a43bc7e15f092ceb994c8c26cd6b356859ae4555465895a779ef2704e946af27eb62e5671388889425e605cd6e522bca7254a343c4c359e640e53098389fa4e99a1281966ad1669e92340cef43c442be5252d0e45d292de0652e120a64aa1d174a43e90e2f974b790c1e3a11ead206af47421e3a84aa7078a8918a7839de29d6623c47accef43c245162a23d664a44b48da995a909de8f849278ea6c969290f28f568891eca2a3a8f41d3aaf1034753611a53a751257457c0d2d4ed1d1463cc8e95a57a3d1f254a3a5c26462174f4260e11f2740d094b46b4752110ea7112a359ae64b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Offset 82 0x10000200c40011 0x2119ee1b9100 :=
  checkBlock 7 8 14 0x8ba0945749b4934c44665e74bdd0704592ea7368458ff2f0dab124e2a8f8972cc97c546108f9d845d4e81ced272cc4b9d65e28de66d7bc242f8d64d8971fcb2ba4f3538e928e162273109f2cca344e5aa698414e38a5cb9a29d5ee037cbd16510a714528a5c7f2bed2a09d4a289b978fe25ca31fe1229c93a09c62af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Offset 82 0x10000200c40410 0x2119ee1b9101 :=
  checkBlock 6 8 13 0x8f8fe3da4612d2ac066a58855928f740d3941cea9d0811b6528f8247439a87992a5c6d536027b86d3dc933ac2480828c8a6123479147019285b9271f42c4d9263693b013dceaf1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Offset 82 0x10000200c40010 0x2119ee1b9501 :=
  checkBlock 8 9 26 0xeaa90a2bdd2e9d0eaf123e0da970ea47e2eb37b83fa1f3580c24143099283a9fc029a534f6219077b1d9d4813c9fd4f849532f24c12f3f8de7984ac49d3a4878f7138a83dc249d47de642428a84a9c9d1fcea599471f1095392625f1305d44e5f09504ea4ec55e24ed0f4fd113cc8991396a1e536133501fec2f10b384a8c9d2ac94024a764e972ce8a24f45495e248c14db09e69725849d448e128ba831580a6c2a50944ce942c514933689d24cfe87c5606424196ab0b0a7a29453f9d2276431ec9f45cb35193b15789152068484d9ecb378a7a8a9e42cd360ab451e288a4e754ba2b1309b3da2a59a8e02af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Offset 86 0x100000200c4001 0x102119ee1b910 :=
  checkBlock 8 8 14 0x516268111b4a48528a9d89ba5110a9cbe3ea6846cfe45a267592bc407f8fa1e519e51e598d658a23010979263624c8f7b91b1274edee8f089c1d0b2491e857484b62e3acbd254c5130a374c2c44d2e51967070752647f215d2f778a9444d022568f10a9329c106a151c744ad3b130611b50229a7f43d3a52c0dd21134e9ac9ea0e51a3e021ac80c4c5d226809d34512fb4969748f28ea8a7f053966e98590949e0244c9d83a8de2af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Offset 86 0x200c4001 0x1102119ee1b910 :=
  checkBlock 8 8 16 0x9d20693966af1623191a09207b3aa14f24c9474f515111332d4eae4116a38f90f799de898f33bc7b8d96601d966753c9470147877a9d0b2521e4a347c055e23647926ef01da9ca38d92e29d1ef35285b2624b9fd0b04da152625d6241c972954ef30b191a0e41c589263d91b234bc057309091a9c859893a44d5e29c89abcb98382466b5792b294cc8384694679a6cb94b94aa7848b324e45cb351abc4d8974a88f9ed46b94f602f1083a9dde41dd2286478fa4da4650d1381913277352e5072565a9d09d3c8514fa9d89a7a51aa408b328ab4b3c8579945526d4616e49ae52b09808ef14a91a9c9294e95a62599de5155f031553291b52c2c4fc9728c918a348c932757295a194b4f48f2ccaf13fa5a7ab992c05e31d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Offset 82 0x10000200c40001 0x2119ee1b9110 :=
  checkBlock 8 10 15 0x1763623d4646c30a8de281a0e22e53a265a4894ebe4b4bc50774c549d91e83874a2683bc62f0b226272a33c50341e2a05574bc51141c758588f44445de281a2a9eba54e2a4038c24c2873da168b8d6a3122e97bacc275e609790a0e9d0d626d0790966898891b47b41cb351bc63e3c5032ce16274479e2242439ad2ef308f9da268b96623e16a37bae47c8611729d444b306d9b9364496715034aa53e978fe4b966f741d4604928caf24ca1b8be4839363ea75d229d0707f25e5a07f38916a7368a77ba0f0908751a744baa5e6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Offset 82 0x200c40001 0x102119ee1b9110 :=
  checkBlock 8 8 15 0x8f3a44c841932e944de284a070b11f4991f26d3ab92cc0877793e459670910e8dbe50742d1e4c8839f29d244f10f126a7ab374a9c518a37c87ca167b8ca839b489a064b9264d8d683a75d241c1ccda4e88ba754e8992f44451c751383ba422e6d748f610a8344e36518e91ec8ba9d134e8a33a50f1d32b47be423ca77ca62859d225a8993aa383bc55e1b48e86d484f939cdc085749d52d21c997b85d475f254a3c28df22260e7b88929dd28ebc56715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Offset 82 0x200c40000 0x2119ee1b9111 :=
  checkBlock 8 9 15 0x808f94053620ef140c93ba511099214a389aaa2daa35083193253a0e8bdb478a072d749543d92623c9bc460213641a14a7035ce54ea323df3451117ca024a490c1d0f09f1da564985d8bbe5d31d5784190222a8091af94da8cf31f47c90b8382ac550704d8ec30c4c9341e2a7b7488aa4af141d290828ea2243c051e0ab1522a53922f141d2940546af040e27111dc8323f071f283abc819f227f1f79a6cf64bd3d0f38fa027c90e94c94399f28390141d29579233e51b4d9d51e1f2f74047c939444ab3520e78a167c83d8d48980a532551ae61a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Offset 98 0x10228c1 0x2018861c :=
  checkBlock 8 8 13 0x99899ee8323c2b7133dcca4150147a7c21e2682a6c41a264c89952af427cf72748d21d36b513e4561a1d50d24296c15152228ac063e12d3b47d2b8d9051331513e41c440f28395a3e4893f0d7b92d27c4084ecf533150834d92246932970994e8da48a96262d4429d42151a265528a93b0112654932415292a4998d8a52650d90a460ea717a749112f5324445ec55070915ea5b454088f97c83a2a88a9c2663e88a2a54c04834788517a912d4a994847c9a539071141c4192b4752e5392225c831cd3f132228a87d4ca3b014e89792189a251d22a96ca4235222056a12281234a52f8913ace61ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Offset 98 0x10608c1 0x2018a61c :=
  checkBlock 7 9 13 0xa7094c8d05488ce2a63b0708d2751d55a8a94c4c85a228290522682a7d0b5a84ec2c2449f94c4d672709f919372951f89929444750913aa5254c760f21047a8a89a7d525a91f4dc3fa3f071573f93f13558bb9870714a475f283c4d4f1b1520fa36aa54a13296a746d2d65227a599525aa932b152428fe538a69756a9f8893729c8f0b52ad2b9bc6c19e564194e2747d13ab54fc4df214a9d2a63b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Offset 98 0x2010208c1 0x201ca61c :=
  checkBlock 7 8 14 0x11a52ce4274ef2913a3394e2ceb34891652a642526d8293a2950530aa45496a2347f21ca55397a13b3929529224a955852b0cb32d4f61572912259a248e9224e9425e9e452a0288aa51e445291228b11a7528533210a96196a3bc6723d1f5586184c8ed0a3695275126549329153c6c5496a5988521c5992ea894a5a99ca79589d294b32a438ad63a444bd4760315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Offset 98 0x10208c1 0x2201ca61c :=
  checkBlock 8 8 17 0xb329c832aca925a4ce2b13113948ef1dc419864ea9df24141ac832152e2a53e61c4d0b08d89a16a74c8ef21a29e0a77cec2168f93a8aa7d52779cc1d50552827b0d95a0d1f53b0d1f1b22a1f220d869926d3a3dc236494b9f3390ba4e8db15429152029d5589990e8aa147ca2a04932a0299144fa9088f4da756647444cef4a51f909ee9c90a559d49d0fa1214e4c3b2a2a654ea650554867136349520a1a6a1af94a4a942a7d6b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Offset 97 0x41183 0x42310c38 :=
  checkBlock 8 8 15 0x23d4a58c1d134448389147a22a710726d193789d2451e4649153ab414a912755af708aa1e8f83a4a2430745448a2a8f5392941d1556856a3b0702ea9e7e8fc6d53052728189d4449103d3c9224bc1d1e2451522a40e0e48a75321de9492e4e89d24c973d88725d3307548995897a0999ca446d2a43d887a06459bd362454e2751f230a75489d23e1e43c8f81c1c2051d494f2548994ec555b01099475112944cac62a41c14499a294a8ea9d3af90a98e8a72a64229c33aa454ab65a11e674745151e5493245ab62a29693ab456c5453aa60a29475244838911bd4e4d88b2451ead8184a90a5292b14a8358c55f2e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Offset 82 0x208c10001 0x2118861c8000 :=
  checkBlock 8 8 13 0x11d1124da328f27244b7cad04598440d4e59a455a12339113316fbdc478df2662a1a483a6414f3b8dc852237c1cd2e4f827e3f3b47c6d5215a54d4c8ea331b236779192a51e9f15225c7f19d0f3595a0e34f47aad830508f049c968232a647b4e881a0e7d20683a748d0419c6364793b1d11e879057791d43c9d414a48be8ac6e269f10723e561de8723e1e45440ea30721e8f8eaad82f9089c8489a1f152422cd3a609521169d12155b051b1d8384dc65252c456983158188ea7a818559962a9d2068d91e21d0f1d49a89d438eb134f88aa1f1341c83c7556c17c86fa0607daea2a9f8d91d1d556a92a68d88995b1b4f9134744b9266b2b48f55b060ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Offset 77 0x4118200001 0x42310c3900020 :=
  checkBlock 8 8 16 0x11129c4a5024691d4c56adf2c41031d446722734f43cdf8c8852743496a9194ab448a5215aa7888b558888a526f17d0f93845562ab20425ca49d44626e922206946ad5152455a0de9ba3e2d53ead222df93bdc1e51e0da54cc5132d5218888f11ea91e48aa27114942ce1a2cd1555ad55a23cb32a4a72d4a88b3488912b56b290524f30f47e2a44d5210f44d1f40cbf312cc895aaadd2079244f75991f54a3c48a422456b2912745c8943d0329c46c4d6b0d6fc1488848953034555a908a29231f485036f89f40c3786f8fa224fa068a8b32761ead1624349d8a8f610c276866b0df1f59952df89c043f8ab4e8992ccb12ac5389d1f44eaae26e923e2a274ab13a2ac9d89ba56af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Offset 72 0x82304000001 0x84621872000420 :=
  checkBlock 7 8 13 0x11ebd0df41d2f4a63aa700be775eab5664fbdc133075393e608c14a50d2b494932df598a715a54c1c21aa72a52e3d966df0234e69f2b49d59b063b0102360e998988d9a848437c9740a53395396654c1e3ae91293a50d0ad484ee1c53e54b7d6627c4352e8d8a93a48f83a9c2b4bd25e5243d1986952b38e840ab51d2f50d13e53c6e2705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Offset 72 0x82304000000 0x84621872000421 :=
  checkBlock 8 10 17 0xa7152e94949588d2a49759b04969be2cd8292c04478b587be42a5d2ef088aa4bd2ccb59692b8a8167593c93a9ca34bd2d5292a4a1909f287c1c4195a5e91b10f7ca1690a0a4e89d54a0c275f2ef4f8609328889f9b9cc4ca744fbe505598c11c4990a94552146cbe3f8f9455054742bab5de97222569d29f5582523993af94150d5aa7cbd0df809de22a90915485be4cc060e7ca9c809f2538809829929e529ba1a16a87a1a39be50b404235f280b053eb31f217c970cf154a41fede87c1c87be5d243c339ac8280fd0735a75f25910f276027788d4b60a455f33560aad0f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Offset 94 0x208c09 0x2018861d0 :=
  checkBlock 7 8 14 0x4848520f093041a51e3d5323c5056088f57887bbd4605147a144ca0aaf4495b1511b3c6067792b20c41973132422962b077aa7456a12b110d28cee0309bd223fa1ea31e2ad4dbdc579154c8b921a8ea0653487c8d728f4e848d363b91f353d43d5024c91f151152653a84c95463c5154955a28c43903255154792e9d838478ee4c9fc4551e9d069067248d2369d51e51ab58301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Offset 94 0x410208c08 0x2018861d1 :=
  checkBlock 7 8 12 0x653a91278aa441c975382472541d1e792657222653adc16f355c8e7074751154a3423e8f8488ec5509838a95ba5429e3e7c89bc54994744c91aa39291f07b8fbde228986f11eb925c4c9232551e89a9e0e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Offset 94 0x10208c08 0x6018861d1 :=
  checkBlock 8 9 19 0x1ee8529a4c9eea502d2af294da99a3e3629c12f3fa94a95169b1f234ef84877a3f1527446d0a7491a4e93254a9e264a494c25214560e7b8994d4429f290a6a78a941fd2152c349aa344c91529e3605125d4f293e60e9d9c9d42a4a14491f3c44c9531549889a65071e2ef25c9b2664352357942174f95ca3d3a5b852c54b93394e4a4a9274479324a60b210a7829d2f1133528a72dca9436522aa32a95f3153acac23c9fcae360b742c34a13e6260869d5724c952a7050a5e267ca1a2a67507547a224ca9c7cae60e9d9484c91147a740fe854cadc988faa9113a089e9fc8f3bdf2a58a9117ba0c3c54a2948d284b947d262a51325d0747c12d7496e51a0e612a4798aa548a97278a954e07f5c94a579ec18e229291f2960e8f11f41d292ca8d3b1d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Offset 86 0x1000208c0801 0x2118861d100 :=
  checkBlock 7 8 15 0x11ec145460bc44a5254ade28a9d44760e81a368688e97286cb51b28c9391b609dc1de9293e5a8f8f9070af8bbc6022bc49d0745dd23ebbd1f131afa3e8f8aa4c0f192d3cde4345c89360a1a8a9dcb78fbdc81a0223cb917274a165a4a5074c41072d83ae5523dc4795e519233110a48a95e241c264af47d347896e2aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Offset 86 0x208c0801 0x12118861d100 :=
  checkBlock 8 8 13 0x3068a51952368a346d6220517214a92a2a353c5449936222a69b4a916d4f0313a2344967a89c74a55384be6f157bbc42355241d138181eceb4d0eac1788818a72228f91847c0e0e9d05cc75414a646f11e25193a23af140d1f43d1ec19281bd3a789f45b91d41d0241ca74ec7c13b451f493a091f4ce229aa3a8f8ac0410aa720d375165a8a89ca9c9d12341d3b2910753a1e8993a4dca758c560648c58c56020a79ca9494a449d12f53a3f157b91d0a77ba95e30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Offset 82 0x208c08001 0x2118861d1010 :=
  checkBlock 8 8 16 0x9d3c47c91b47c78ba50384a2e83a9c47a368e87545c54e9a8e94707075a6c0dd208941d34f74ad1d7887d44c3eba4a311e08e7f23cef60851e7b19195d27524a48cb746e56898fa519de938ef44ca720dd2997cc541d4e953936879f22dd218f9e228c87c0c95bc441a1e49d0f3abe62a10353a1eb77bc3421f0947a1a09e8ea3c91498a6847ce7453c51b748e941d1b4987f44cac424ef3e48f9f283a36e949c750f8a846de29692d8fa7a3c62b2b084c95072e51e1725d23e915b89174c754e10660d548fc3def05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Offset 82 0x208c08000 0x2118861d1011 :=
  checkBlock 8 8 16 0x3be228d9f4a7024e8a8eabe5681a1e5191d305de8f7c88fa4681a0e4951d57a3cc10aa3e9822c4993e48fa2a3aa3808107115c9ec1fc839f27521d11539364bc7f41d0687a143c4ea27259469f21d487be55e21f0141c8da1ef95ca3c4d8894548a9f30153a0ea386a741e27ba656e18278c04f726d7205f5ba2260a1e8f8e7013dd5204f5d31d40552f143478a36224a95b8e24c9222a60e42ae54e1d248835c04833a65a404a74963a2a4e939ca420c975495e10948c7d4f1b1265b887c550140c915791d22b012068d8ba9153a3c4d9267b823e7791ec130a8c49982519127baa49b80ae52b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Offset 82 0x208c04001 0x2018861d8000 :=
  checkBlock 8 8 18 0x2f8e60c25b4cd214f94693c14748d627c738f89f3e4f11ccba4f41094aadcd6519d31b13e77a26f14191e089c25068ec150f5e823c839de83a3a3b0943c1850f4f62677946f93e92723af942417d1f1f45d03106479470749c545188fc6c9f4ac6fa6687a3a3aa36476128f44c23e4b11e755bae60a47c8290e45441c74ea9f13e4185ea0a36d1d3926a8cc74eab778a070b0519571d839de0e94fa3e3597b0b7891323c1276712e7d3a50647c55f29d087c14fe78825cb795c541d53e5b9265c8cf054250604ad0d0f28e12bd0bd8495b152664c53b485159583695b4d0e69dc94df8fc151ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Offset 82 0x208c04400 0x2018861d8001 :=
  checkBlock 7 8 16 0x3c8ce5f3ac952d4794648aac0479d602ab8ebc4559de59883a4cb33ddf2b511e106752255216e612648924d4603bc7d26ab28d6a07f39a3ca921e1bcea4491e40416e7e47a1e8fa2552b324c1fc914989296f1f3bd112a5130731fe9654c850f2268fbc602ab4689311e519220ce51c7c8f49aad5b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Offset 82 0x208c04000 0x2018861d8401 :=
  checkBlock 8 9 15 0x1aca9808fe8d2d43fa02bd1f287a065a90183a742165aab63a26a4ac057a03b9be991d53a5aacc5a8809fd3aab2de2a0b380a34b5089828ab80a16bd0b54f97a2f478a024f9dca155a750f1305b95735809f227425652f91035ec063a1564f87749c7c8fa570b0df5ea56949298fbdc418a32b51b8588d23c35af4ad37e031d13e858ab80c4e0a910e94f966519ee498b323cab2a48928e3e778a34a892926a110ea30085269dce7153dca13f9269f0fa4487723f0749aad6a11d50adc24539405ee50acc5991b21cfe48a8c828449fe2a07d23d0f4488d245193c4eb354951580aad7b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Offset 94 0x2400208c01 0x2018861dc :=
  checkBlock 7 8 14 0x24691055a52694893b214544a49d2725995aab48c4c0b73fc4d1d2765a07f55932914949d90ae44fd4655811f4b4a47a23d2eab28c9948824a8cab264974e892a73418abd40ef47cfeb923d461b4f523a7a9294b56e51a455709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Offset 94 0x400208c01 0x22018861dc :=
  checkBlock 8 8 18 0x1664ba2b3b11a23cb3429192162b090b37ba162771f485152ad3af512e15eb93d4b345426d1a3295709448224ea4b47f5ca6c3a8fe21e9b5c899c8d0315c7f3bd0b84abd0a22a7ba52f5025b2387a1b4f4855e7a9213dd0f59ae51d4e842847acd3ab90a0c55214ebd532254b922a7f136b110b7a81ecee43c8c852cd728ea75472506ba190f2cc8b2ac534de974562612989cb42cc4ca5c8f1ee86f14552510a12e49788d2755786b1237ba44429e2a30d678abcab5cab42bd56408236263b90651984b323e1209726626af12d569465993244ae42cd47094284692a2cd32f5099254a3428feb900926ba1d5d21918fe8584aa466b48626af7880fa8fd34ad8997c8f20c84a244751312eab3a90f44acd22b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Offset 94 0x4208c01 0x6018861dc :=
  checkBlock 7 8 14 0x11f44e124ca1b2f4ac778ab2be271b15651b7c23cea23c56c7d13048a846fa953f8f95e7f5b94659c2c57841c3515518a528c217374ad1e77abcab8d8af42c528fe85a2b0d6fa742cc7a89786a3282a454628c4e48f294ce49cb911f7a935869849d48acdbe23e48a3c3d4c2b35b8b322cb712a828ea8aa6c37e4e47a940eaa5479463bae55af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Offset 94 0x10208c01 0x6058861dc :=
  checkBlock 8 9 16 0x273090675292a50936b50df2762fa3d562262f91ea1254939beab5b936911de09dd1ceb09474998f85aadc9b8984e51db1a3643a8c8f0b53e90247aae0e1134b9de9cabc3a92aab2d4288579de675aa949b2651315084a3d135790751883ad4519665791e4cc544f53928e3f095bc2c0878aaccb93c8df2dca5848a54250b166df0da84a16b73a96a4145bc54b5958b71be85c142e6722e56e2569728c9ca4294acd372e5bf0d11f5b88691e94972b36fc2522f7059b7cea2bcb31155784ae67294748f9220b58f9dcaf25e473945566df898af0b348a468da2a41a8c8aa8a8da3a22aaf1ee972ac11f1f5c90689ace72df868b328e160245476321c972ae72df0ee2e56647c7d0b4560e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Offset 94 0x208c01 0x6158861dc :=
  checkBlock 8 10 16 0x1072c44ed4a4d95a2b52989c550b24a5681fd4647ce4894d87705f12945ceedf4890eb312556a6e4e26c12b2dadd1e29b394d93aa50a528cdf4293a2749b2dd22b35cbdc20d6e559be2ae0e4d87526c8358823d5e5596a4d91d518ab2d5131512e21e7d26cb925d46b177a1629ea521ca302874721d213aa3e4a48a1e9b1721276f91e2e49b97a450f8689726c3ca3cb5085479be51ce442d295ca1b0f92acc5b89399d462472587c7def0923e2267d23aa5838a5425136f91317284a26a52d41731d83a8caf8583c89ea3d314ccdf46e1216ea52549b5ac3c0df2f966b723d564da4441c8496ab7529132cd5e4cc2c839bf15448b323c91122ad0b98795b251092ab1f48b7def05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Offset 79 0x81046000801 0x100c430ee8000 :=
  checkBlock 7 8 12 0xa921a82b7d252dc2ae2a37cf74d887779fc8a812a67748f71f4d82231b8aa15de6fa4c3d9f24681f62af9778e91ee86a2a9d956df28d669d21a8d88291aab2a4857485b2771b166f726c5994a43937136f8214ca38a2d6ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Offset 79 0x81046000800 0x100c430ee8001 :=
  checkBlock 8 8 15 0x1150a30a2859f2a58691a890ee5595e05f88a531f4da4c11ae9378e937c8d3e5565986fbe50b578f75b843a6c8d0874151f5291a5491110f154da242ddbef720e9333cac5591385859a8c26cd63b92f2ad66df4e85c91a43a8c46adc4e90e0d63ba75025491341ca946b7d4e03e9dc7f2bd4646dbe93081234a551859a048d294ab6fa74b246c4a95e4d9de8fc541dd464d91f41dbe9333c743e4895391f13aab42c9325a5492d3e50910249a0b2942a9e0e05f4994e44a530508da4e52f9748b3294a72245589d94c1c908812354d29453aae3e4a5ef0d12647d13539ef056f886a24f708d22cab2165a54a9d6e91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Offset 90 0x1020208c001 0x2118861dd0 :=
  checkBlock 5 8 13 0x12b1118fa045b90337c27dbe5694695c9c5743d3613edf28d0f52c3447d0f4d88fc456653a56b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Offset 83 0x800104600081 0x118c430ee800 :=
  checkBlock 7 8 15 0x42ca341cb71d4872121229357c6c3a4855295e11b8eb7d032bc34488b74f82527ca226b89a768514ab7958b720e99a3e52b7e3a0932fb7d0b10b37e2aaf56a040c281a4489a7dd22442463e7c91b83c749f6f83aa2c4351f3a50941d0344cfe915b8838f31d40c469229b56aac294f99594b2a494a1a85839468884695647d0b4991f8dc1d5ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Offset 83 0x800104600080 0x118c430ee801 :=
  checkBlock 8 9 17 0x3b9367513674a3659cac445073a4fa4fd311d28dc267a494b9444e90b3529365ca133d4689b0be74972a586c3c26e5221c07d42c6ce989a5677a7cb7398af40817c77459f49b559132bd1b3bd070fa0e93eaac8152cac4f483a26749f55694c3d131513f4da0e0ce4760e99bbe2a093ab57277041d5ab91ccee528feab4ac1cc519de128e95a52a7c1ed3e2ad15568929de8699c849edd29090d15686c75be9b8fa4c0fea50e6778f8df3a50d2e62617252c748eadd13839073a50920e74a25670b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Offset 90 0x40208c001 0x12118861dd0 :=
  checkBlock 8 9 18 0x4ad114943dc4c4961211b4296f2589a9c4da0e8484d93b4d41ca54dcdf21288cce4a86ac4053a16371341e9a6fa062e4a327d3a21e5cc1d379689b0a1a36df83a5689a9c4d90343d1b83a5689a763a1369f23b130912e4732c51d48e13074ac899730f86ca426226e92b7c6f9464eacd3e5bc9d5543c05151a4ea5a6b2948153ae5270ada1cd629a979ad72948a598a6cb76fcae1af710d42452a7d4e49414f234fa1f0d59a3a21e8dba45594e21f2751caf47536df2de561454996253c6c81237092949b15e5293649c939129b927114bcfaa3079274fa5394d26c27d469d93ba5de2bc53a7c4752a2c53e53adc4353e10f4ad27a2c345d4d92a4e88699ca752813b452aec29dc3c194ab5893a9f3eba62715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Offset 90 0x208c001 0x12518861dd0 :=
  checkBlock 8 8 16 0x139044c4d3a498b14d96f2904db7cb72b62683c550b14a85a0e4a50b216df8e844b7d0b4891520e204856f89157ca55aa725226244c44889be8d2c53637c8514653833cc4911d5be895285990288ca48d03aa6dbea55cbdc1138d9d50a8e96e14f2923b158392513e53a8cb77b813552a7c9143e365c82731b9ea4e97a5a92c550788a1423a4fa3e4d9fe2a11b8ac749f21d264554e8789f58a8ddf0901572b43d4b138a922868a52c49143d1184829d5b112c41629b87c950b034a252341e5285c3427e6fa94ea26c4a4b789c3d628891156c560614a88c548da5a2732541c47d1b4fa5b1555c25dee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Offset 78 0x10208c004001 0x2018861dd1000 :=
  checkBlock 7 8 14 0x8f9190a48dbe839d441d0d96a4e89a22f913f3d911435f2931be4848f889f22227c86d388ea4890adf0b6839f28f53837a14488ea42b7c9a9f288a3d668d03ac1cf942d1e20e830836f8e27c91e75538df42c8f41d0ea51f2599262350b444f13a87ca0e42d1ea722683a16b324d0641cdf217293e52237c41cff2d0fe53a2685bc5451be92ca448e5af926659c759cc460299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Offset 78 0x10208c004010 0x2018861dd1001 :=
  checkBlock 7 8 14 0x83a9c09b539ee49d1cea41a0f0903aa9c36c344cc15098f905435ee226b785bc4112831271d78a8c05bb4cae822167ca0e1220a3d1254369a7525a83235e247cf742c7504d4b69a46903090a72dcb6978fe4690e51c36728511a4252624e1623f09415eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Offset 70 0x10208c00400001 0x2018861dd101100 :=
  checkBlock 7 8 14 0x7ca0e7f23c106753d91ea90df3c92208e9ee3e44b7d1180891415ee9b0f2489ee122752253221c808de7badc369be8954acc1e5128e92209159c7cf93bc4887f47932205094b4b36fc1e02ab222849e224c41e9678a1288c04df1c4f20da2d936499d41e859bc4d23c8fe3693288c050a111414b6851054e56641adc475111b6028f5489337c2163e43aa45b91d264f96fc0522a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Offset 70 0x10208c00400000 0x2018861dd101101 :=
  checkBlock 8 10 16 0x83a0329049c6cfe4054711048d565288851c9194a4df30909b2cd32f11e220af14c9027c81325588a035529a7cc244cbc4ba54cf4202654c8ea548534b33a9f3551951184925789b427b414a447d464dc04ba29c83c05f21465995f010af1e9669126c80be414f07809ee84c1502244673e47ccf418d061fc933e50748ca41364d29c6ba68539b453acc933e4ba2cc7b3e60b014ccb4245365b8891fc935183f9e3391135ba0c408ea7c845499e29153c3444cef0fe49c1e024050b4742ae26b73591d21278c2c4cbdc143969e2af2a4a3919de6fa0e7bc051e26c991264dcac28ca92ae5b011464d90255c763e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Offset 90 0x1000208c004 0x2118861dd1 :=
  checkBlock 8 10 16 0xa720224a3d53926f1264494b71ee022cd3134a22224a74741d54eb71ee121ee4da63251598087553adde2791017c9663dd364985b1063abe5074054e850a7838ab202a75b9369114e2028facc9329e220eb214b50f24301839113dc2130f48622a6a2446d0b2d91e41a9d6ea908f26e1226ca32bde22bd0b8d823dee89be47b2a4751e2895b84a636a94b60e95136035a5489204c31f5b9461128f14f1b23a46912b728de211b95a1f3d21ef927a41a1f0908f7ba3e8d8835b946f14288fa3c891d4f70757badd52a520220e9329d52529ee05b53c1c53a94f70933d8a7839ee9102356f0753837a62479ed0749aa65a0f32523e42e027b1264d8f751a95e2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Offset 90 0x208c004 0x12118861dd1 :=
  checkBlock 8 8 16 0x77a9d0b1334ebe41bea728e1246cb785a06f108d2c45891b2d42883ac53a1530313b2d8e9013dc4789d26cf6369564050b2a4914694b1d78ab46f92340622519ee838f10f743e8a969e2df41df23e50749881a4288a3c850f77cb7c428874792341c7ba5a8dbe5bea71f27b9013dc8f888f743c2168a8ec05be83acd1a16685059a0cee49936578fe83a8d6223af11e33113a2232d8091d78c8c8ec1d5a2122b4754293aa72ac5b9bef90df28b393a89d8e95b1f08d9d4214eab724cb328c5b90e28dbe832b5e283c2c1d5361e27543d0a164754e825f452fa7641936a75684ea1c7319c47e7220c753e487959027f12b428752b53627506a70754291e7ca2eb36f8126723691af108f3a92b43e76a09f2855b90f15a6fa6cb308978a4e1374323d3742dbe8351bdd4b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Offset 82 0x10208c00201 0x2018861dd500 :=
  checkBlock 8 8 14 0xd6670ab549e286c84a321a911075191f1121325599cd64f86d3c54741c4c8ec1cff1509f3c4fe5488f9e2899fd324ad0721247d1b78a568982842a3a54ce41fca91b69b1541489c2486a3af13ac2c4750920cda4f83a93f13788849b48f87f8592189bc51612c5f23c7f1be2363b3fa1647a0c2da7d0a23e4ccb522a7105091a6a0a48d1f1cc834850ba9c251e24e8fc2498c2c1068993a3f05788555e290a248fa5f090ea0969d9fd2f28d0b49d0a48ce61af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Offset 82 0x10208c00200 0x2018861dd501 :=
  checkBlock 8 8 15 0x216910e60b32ac15e23dc833e4a748a34244af9c86d2bc419fca79682e9ccaf03f9ce8a9b9f62a0d6368ea449cc59a44af78a148487c9570913f3a932f128c914689928c424da4c88941cfe519223ec2ca712986a2284bdd0aa10752685990675106a73688584cc8511426027b9d4fa28c1f4891b4ea5196647c2c484fa599e24491f0108978bdc44e362f85b2cd010b348a0c8b788691946d47a9d1aa9256035c4d5e7f8a83eaa4af27c36a44849138a9e27f2127895e89858af1f469244a91f3154242bcd68993f2263e85bc6020a92fa3dee153012149f11d10278913013f823cb66f549565f0369d48f549027ca022e8ab0ba6d0c2f996a454e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Offset 82 0x1000208c00201 0x2118861dd500 :=
  checkBlock 8 8 14 0x93a26a908f4f8e937e1e48c250d21af111d2f85f3c4ab20e8f2e83aa3c7127a833993e2131f44c8dcf507152559f5131511f8da1a7882127347a371f41d133f84263f1b434536268fa1af144c2c0918693481419e22124ee4b1f50d1e12778a248f1ac92a33092a566f713e20c9f84a1a13f1317de244c47d138e95a40a06ab43489912f145896c4c0be5b44c7f4fc24ad428558da418ab38d4423d562d9167522522a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Offset 82 0x208c00201 0x12118861dd500 :=
  checkBlock 7 8 13 0x818f1212789d4f920683aad3b53c747b86d15341aa45690b11ea929e9a55c0dd23dca70ceab7c9130ff1d4d455be437e2698c2c8fbdde31511584a1623a9c95a17d0aa7097ce50f898ad53c550b819f21132b556a708929d3e56c5424f39555314769b0b7894143c4664e84d3478a32849d4f90fe11e1e4f9532348922d1e1b44793e8323eada428b53cedef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block377 : Offset 82 0x208c00200 0x2118861dd501 :=
  checkBlock 7 8 14 0x87a248f202859f4f729d523dd010ea2cd4ea94888108f4f95255c242a5011dcf73a85d448fe12d2ecc4f9157131092e93e3c5097cc754e91098c2d1b95846cfe6b2ac25cd6559f30142e26af4ac14153154b485809620df829054044b4c29ca07078ea9d220999ad2e4f88ecac24a1e7547c055ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block378 : Offset 78 0x10208c000001 0x2018861dd7000 :=
  checkBlock 8 9 15 0x14648be43e9226f9d41cc24abd0a8389f2524fabdd215e631068093f2951971139318eb113e49594e4193e579221eca329c832465f296fa041acb6749be3685d214e94d9460eadf27d228d20e78a42868839d89ace490ba4f92a4eaa50a38aa224894142d293e428d5e36a523ec5457c46b64ec3e4e657c548f8756f85940475578fa48c4c4883b9ce52539f30711f44e0241a4e404fa2031357c468a23c529d489a0e832465e9913e25c0ee3f89a7d3241dbeab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block379 : Offset 78 0x10208c000000 0x2018861dd7001 :=
  checkBlock 8 10 16 0x652ec5475a68135224fa9e5b29091808ea2454e810872be02858af1b4731a5121354ef11156fa220f315244852bcf1486023a8f1449f47ba1647880a44872154e449011d30542de28d09f244ee424f1858213354a5bf0d15b3a92f41a4b117b80da813a93e852454ea10559d4893ea3a0909ce0e6fc043a5e2890439851ef70d2445078091323e89932df78a9d1aa92122a5d283844dbe6727c4951e2161a549e255c5413ef12a48f74a0e92c2d121ec9b2a4435be9f10692a3c877b82e91a369068f12f23d064fc34348d6f109937ceaaf1ee4390696a454ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block380 : Offset 86 0x208c0001 0x2118861dd70 :=
  checkBlock 7 8 14 0x4149d2c41053cbc51548cd605f829ad22548ea214b11d4a922a869529d082a04993b886a0a9c9ad356f9569106750e3e87a224f92e1bc4e9227719cf1162409326b6fa6e2603cc762a82a048a9e2928ea223154ea655f010b14a61a88a0a1230d455055280be776fa04972644a49f828df27e1a9b0853c53e48a964ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block381 : Offset 86 0x208c0000 0x2118861dd71 :=
  checkBlock 8 9 15 0x40453aac48a02f123c11e8753aa423b016f88ea04f93dcf12ac44dbe74a5c8f4d84450244d411398bc45330113b80a5697a4ea29018984e68b014bd1307940932e987be55e0f9748949dd136fa0e4784a60ee93e5018ea448e922245e27b91e08151626df494a380a6c788475be51c04889be3abe502af86a7442d3a1e283ba54e4d48e946e90c24f48f2052d4294149487a5f2d4e956f912b969128b85393f0b748495f32347c4fbdd136fbc62a029e6f4549c2acafadc3d0944e2af914e2adbe23e6fa7e2a13ae985bc423c8fa7d1743d4627c8f29c8f8838bc25bef786884a3ca943424446c251e4f878a1246ba50785883a3e87b7e2a8910a9890d12786a668fa25bef7074c251e4ade25780b71f41d1edf48a9e0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block382 : Offset 96 0x408030d 0x80623870 :=
  checkBlock 7 8 12 0xf941447cee3791ea920a1d63a4e8a123d6a9f2cc3a44bc163e4cc8ec7d0f11144a7c46c974e9ae260f69d599113e4b5204889017ca75deab046e7254c7c43c3c9f25e3f92e8785f43d566b899113dd0f3e487414879f2829c51e21e489a44391e3d9e6a909ec9e1e8abe5dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block383 : Offset 96 0x408030c 0x80623871 :=
  checkBlock 8 8 16 0x499def9113949133bdf2af2a48294a27c915a8f91d4549f2a54155e8f2ac4d849abc9b8da16598a92748d395de3bcf726cb38f8833bce521cb52a416a8693af925ca989a7cb31065aa350a10e90a248113aa510680acc3bd268093eb50874154aa947c448293e222ef52887be450bbd6a25a8da1eef55bcc1b51d88a1e1b49f1f60a4147ca1e2a5362fa7d5e3e49b08d9ee0a898899f49d7ca7c7c88f4f94910f7cc4d368d5a84bd0f42c4d663e4b32628a9f219ca9445670f0ba2a49d3ea224484ba349d359114549719cf94d85d22b2f43d67133cd56e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block384 : Offset 87 0x10061801 0x108c470e000 :=
  checkBlock 8 8 15 0x4b5893622ab177829a86985272ea7c8127626f91123bdf20f2f94163610344c35050eaf920a77c6d4a8f1668291b778979f26b11b7ca7c872ccef202112435f272a8501899de85ac50a3e50142d0513124a4a3a93a44cac729f28dbbc7c8eaa547c448087b8280be8f44cd24fc14f13bd4aad1311b4ad244b315656c4487906559392532b222ef2d526b181840d367b49cf144c12655aa65a43c9f2448f1ecad5a9e33109f2ac9323e5605f205628ea542fa7e2607d58a5495a4cad77c54b38287d051562834f95647937151e4056cc293c4d369f23c933e8dab521e4fa75f2e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block385 : Offset 82 0x200c30001 0x21188e1c0020 :=
  checkBlock 8 9 15 0xad2c422248cc51e2455af72060b73754bcc0a6d6c4bc6e32ad444998a834ab42ce5a994652208b2fc4c79922ef0ba242953bd1e99099479631fd1d1224ba3a6b89c658226cef44c47d1d47a271b11e3a8f689c441ee734a90e38a2247527445def3036aadde4f9261b51d47b05530508f3084cbbcb326c8f4e8f74144b93e8d8fe274970fe46e3a87aacd71321e92a2aef60be42329193786bcd1e03fc0e2608ba6c4def194155a08b4f882cbcd7130ad1d51f85a0a8f20a8a95aef3cd82f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block386 : Offset 77 0x4018600201 0x42311c3800420 :=
  checkBlock 7 8 14 0x21a88bdc0d2b3359d2409ee24e47acd6b05131829ee86bc4e51d20ff133de020b33e8ea3d92241aa47982a644560229a4093288c560a3a474c44a9265053c41d4be8a9e3137ba7c4550d444994760649c5992f138084b933150972ce2693a4af12628a9013ea4e598b346ad60aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block387 : Offset 77 0x4018600001 0x42311c3800620 :=
  checkBlock 8 9 16 0x416227883e8eb053ddd29f21e7ba0282a647292d485053962229e7ba265f0bf0f23dd240c24296a2b472051182a031f1033e686978cf0f206494a982a2a889ca7ca028f4cacc4c51a4f8468209fd3e87be44050e26f0d988f90f746df29f40e27114282367592be5013947b9f29f2061e60a24a754c5113dd0f7c93e72a351e2549881762a7d2a4911d60a2267d7ca7c889ee03dd1b34cd53f134450343df240c2f92b271f259c4e0a8d74ad482a020e592c041ed1124d53053e53213e8792d8e8f12a43c95278acc9789c14878fe4bc5f105a3c3e270310343d6a4ebe5d2ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block388 : Offset 77 0x4018600000 0x42311c3800421 :=
  checkBlock 8 8 15 0x21e831d280a0a8f3bc0a6e91eddeab10121ef9478f32a4ab77ad418288aac8f469521f2c12a445c048339532b3081ba51a2a532096a930412960a2d1aad2ce0a26440582729deb5105748d64cab48280ad299e51f011030539532b38ea4420d624c82cd3227d628ec04f112e4c9528dc155a01ae5e2f9de879024b7caad8212a4ea2c992a4237058f88b7b8a93dc42be4f141a7c23ef143cb526b158290f7c85f43cd61fc40a5ddeab7487b98211b2f98d2ead11f1f92e4e90687acc5992e9927d223bcb31069912b4f845a7d6a4545abe42fbdd6213248cbcf943cf13dca959843d67053e49f55ba41742dad49d20d3e4b96611280a7c7ca030f1fca783f97902414814061e6b1527ca1678a02b30533aa1eef55b050f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block389 : Offset 88 0x88030a01 0x8062387400 :=
  checkBlock 7 8 13 0x1170903ea8d2f4e92a74845c255b1508a92642cadd27986d21521469f21e67d254935283a4a547d1145933151e48556c1424a4ec04b94c8852349d51880a2c8aaac8356826327449275295b09077458ad5589d2b50f94c45e6e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block390 : Offset 88 0x88030a00 0x8062387401 :=
  checkBlock 8 8 15 0x608a58790f39622f50f9829ca072a8eb70925e222a595c163e930e94a956608829f29925681a127cc44c15292944489c1411f2f81882ba4a589c255a264a90e584a067ca1e3950988a94e930512254257054aaa4a11271172b82a069290528e22a549c5494852b94c1040cd5830f3cc9590f3963e1532b8ac45ea0c187ccc3aa2211350ce61e41c55f281a74266a360a2a23c7b26488cf4954851d1327ca4e88a3aa34e896a1287a2a9522294a3a4b5f29d7a810e9988abcb90995ca0a55a8dca2a5153048ac144263e8a88fc1511609fca323e23c9b22e468a98251a755b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block391 : Offset 77 0x4018500001 0x40711c3a00000 :=
  checkBlock 8 8 15 0x48d1f0328e1a25f137aa74ad0429fd72475252a54a15284a4275146889570f0a35cb94849ca21572509529321e296229d7ac7c1fd32126f5424f1415524dd0525e82905889e2851117a9e27ca0a8f1e20ff1b4460a991e24ea8d4a0752951d266060d288cac56d132ec7e0a7f56c5410e9ea4272a74e14141edca995c88f91e89a762213ab91f54640ca341489a1a394954ec8c4089988a4b1556c045192a749324142149587a8c995c891a2645923338bf0f52829511a1a269da0b0f1dc42a064e93f4a4a54462a14a889ed03869030f71f43d3b8297c3a932789095283c48ea586a2647d138a94b45511829fd5af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block392 : Offset 77 0x1000004018500000 0x40711c3a00001 :=
  checkBlock 8 10 17 0x395624493a60a2c972dc2b5562724e9caf54052e45c7c4584ea2d828dc3caf02762e894292a2955a234809154255a70a556e21ec13950e182a5067a7a5e8f87ba951f404b6389014eab44555a7a83fbd54ab7458e913a46891234893fb05561e32f1ee1fc7c809012c69a22652af22a2024f8f89d3e4f12c5051130145d5f4b43c8fa1e2b4a53e4de8b08093c470fe3e2c5050fa4ac061e274a520258a255eab519ac1531525c45adcde3395615b372ac973f855ab445b9428d5af70e5808ad39563051725b91672946f58f9dc20a869eb2b224f74ed6e0895495ab73789ea18fe099569fc9d0874a9324bac65e22c43b04f946c8d9ee459f2b78782c60a449ca56a029524442a755e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block393 : Offset 71 0x100614000001 0x40101c470e8000040 :=
  checkBlock 8 8 14 0x414c139487852c3dea0a58ec451b7c84be1af348d0343e529d1f213b392b60693856c0ca30ba5192af58d83861ef51263f95a2b4d70395c54274b72b42bd3a56c0c91a2e6e2dcaf0d63fa0a79ab6570115a46ca32223da360f71b445ca92a9526254a327460a9ab910587846e6f0d494a6ae436c24893a8a3445caa57a80ea4cd2cf72530417295274d6a308b4a8fab710213a728f34b3d87f1ac9d28d0545ab6031f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block394 : Offset 71 0x100614000000 0x40101c470e8000041 :=
  checkBlock 8 9 15 0x2363dd1b45cfe21a1424ec55ea4a95b1b5780e53fa5ca12a5630d10f8abd4f105ba54ad43e2a0f29491b549b417c7f72a5c43c55630529e578a1cce1f0195a0c848fe2247f2c6023dc5696251c043d8a524d6e2b50151c16663a51116e49922f70a3498b7445ca10aa356923050c10958296240a8c9e3f91701a5852a4c52bd5012b4829ea08b58c154a50ade562c4494954ebd46088951c055606b51a96454c155ab458835916a3a5b9407ea356bdc12aab3a53b3d84ccd65d444e91014aa4d461ac7b15a458f74b4ed6e042b85623db96370502560a933dc892054621a829ee750b73dc0552284c155bd4ef1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block395 : Offset 89 0x4818401 0x40311c3b00 :=
  checkBlock 7 8 15 0xf7146b107ba0aa95b85087b23d52f746bd40a33e902479862a224b7266562723ea3c8aa4a992121329cbde2a44a1a54adcea24b0b11af748a945882254a50c2d132ddea1f4414ea991254c946b180b942948d3a8f70ea8f8884da2296a35d2b522a729ee0e54cc04f73d410715244a57c9ea72cbd460f70d465133dc95a3e89956f540622434419023d9571521a2ae2af922af73d5d29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block396 : Offset 77 0x4818400001 0x40311c3b01000 :=
  checkBlock 8 8 17 0x11b7ca0684ad50d3943a4b52adf2729ea9d0a5a5a427282a4da4fcfc23e564f9caa58d8b91268296a1cab92d50f4c51e55c6c13e7b3949d43c855a9531112624d525aba5ea84c7c1fc893e53221e9d74825f2b829ea95083749469d57846d0a24dd247a74994148894a8f92a2953a49bd5521ea7ca271b0a97aa1282c4495a265593a27d26e95ac544e822e8fa65cab922ab592851abca92e421d5251896c3572729569d24687a3e82a2a89ad623010a34454a4be0a11ea524c9f12b44d0e2767d4fba5ea4442252188946f55c852ae4f9212809266d2349f04ea5b438794340d1544d1f809134fc44445238780f66b4292f23c7b3e51130c942161e88bd51a4988d4fba56af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block397 : Offset 77 0x1000004818400000 0x40311c3b01001 :=
  checkBlock 8 8 15 0x29472ac44194a9f0897aa06829cb112362351582972415ca52a6444a160e527a744e49cbe53a80a0b0f27d560e552a74f721d0b5c91b21ea5435250f94561e8093f05202e558a8c1129f21dea81a0a11f44bd41135b252f91464fc55ea9d4155601d52343cfaf98aa740de7d8aa1e46a5b055882fa74750b5bdd0587ac48a89d7c922ab2929f5aba45887f03e9be568fa028793e4cac62a2552125cf91f20d6418be4fa250a46c852ad522a5251f45367694a3ae94ac55ea2ac43c87c156222c7f7b9ad4a2ac459566b122509dd6ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block398 : Offset 71 0x1000000120610000001 0x40100c470ec040040 :=
  checkBlock 7 8 13 0x22495404404f74fa7505101254e6a7a4c4c81ec938da22f51530552ae44950b46c7b499020ea4e9ed154f90f2a52f0498ff478587f8d89388a5f05152f752ad49d91b4984956a5492a5ca4dea2560221e6d1017a91543d015a9f5eeb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block399 : Offset 71 0x120610000001 0x1040100c470ec040040 :=
  checkBlock 8 9 16 0x11b0a32be1a7a96a9d0f7010f94250343a762630f7abdc1eef34751a5296e4f8448ada1d3a5295b49c8c4e96a52c0c4062a4b49127cf54556af73d8e916a5bbe50d05aba4b728df254a1af5396362030d1264e94af51ea28dca7bae41fc9d295ea3d4a510ef74064ab50e5256027aabe173707996b0b3685f42d197b8af0af27602e53dc42d3a879025b9ee4594f444f33dd26b59188727c07d29aa69af539512274f712a4ea4d0b06b42d0e20a7aa02954344460686a1672a0274a7526af0af06d49aa47d27d2a4c895285cab72525483ac0c4993ef774ad62a23254c6cf52225bc0c21c90a2a8796b038890321ca92552179c2c16a6d5c85c9b56e2e53279bdd4b2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block400 : Offset 71 0x120610000000 0x40100c470ec040041 :=
  checkBlock 8 9 16 0x2067a9ee1ee9f17c4e9caaf2dcf6049abc13e4995ee943562f94e89d2dca9255ea72c5636172f7434e50e948499829cab104b56f0f2750d405ea81a243dc7493305434e540562404f50b124e0a869eae9578729d254bd50514d21424d0aa9206e982897bdd0146dea952656f1595a0c08dc154ab92c49722d0a29e498957aaadd22c497095c554af7434498975292b051391fc6d2d4e55290d43ce550bd56e0b142a5c932ac8087b2e60a992468da760897ac3d3955ba425562548f6558ab08b58ced1b828a12a495415017aadcef1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block401 : Offset 96 0x4080309 0x80633876 :=
  checkBlock 8 8 17 0x754eae4a11cca28282757275284b5414a33bc7c1d469549428307d1524e96ab993834aa4e610295c2d0e8f105274a1255062747547a7c47d1242c93404a98e9f21fc890399dc7d8fa4c9f5a88915224dd2226e940c74226892e9028a9523bd0f1104b2447535a023b93e2230146d13778409230f59be53aab05f448910ea49a863a2267f405f207ba849336c44284fe49be44f9530542822ae92e5493ac740bf1f23d7274c152a1268f2227c91ea12ad6ab703c68e889d49143cf78489710a275273aa4d721fc859f4f727c7b9f2a12164e8a37b9ae2601847595a37054550949c7d0f10e5188714d498ea87c1656152950ea49c14a38fc2c2e64a88a1e4891543cfaf71525c87b1ac8b87a1643d15445ee7c9464ad372e4f943a751e07b548917c9e628cf35ca75dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block402 : Offset 96 0x400080309 0x84633876 :=
  checkBlock 8 8 15 0xab8f87559906799d28d13e59ad4ef0953a895499de3f9ee87055accad24e16206b37b8568b55b90e4fa327cc74a6c4c9924e02910750bead2a51e899665181ae3e959323fade020a946a3c3595a88c7cb37b81ad1b3b88ea8c991d51f1f234b549ae47b842d333a9ef094a83a8f646a4d723f84252a6b42e2626213e54a4e4e0fe3327c24b1d3987593a4ebe87c2c928ea0b6ad5ca2af70ad15a75858911ec358f68d0f6ad7b890838d3656859cc35c9d1b49c7d1e44d3123ddea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block403 : Offset 96 0x80309 0x484633876 :=
  checkBlock 8 9 15 0xf91f280946ab1560f941942a32a6268708fa3d13859f2819e612f78a061ee7d27df31304acea519f5257893a0754ec95f28f03fd1cea87bbe2aa5048bde4a12ab9789d20e9899231d495564f844e6a88bbcf303a8f72547bdc47ca3859ee77bc54aad1152b51392856c55ee779e644cf3425d21728702b6132949e4a4a4ad2e63a75809151094f922f70874ec04e913a80acc80bbc2962a80823b15404fa4889159aad3a4fc4df2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block404 : Offset 96 0x1000c0308 0x80633877 :=
  checkBlock 7 8 13 0xaf26ca8ae420cef26d729902cc9313225455ca12b114549841abd622bc225361b49da2a165064eb94cc944e556918af44d150af1f6269d4c847ca335a5d6282ab44180ea9591ca41729391a65054792e2530912eb912d94bd63e424265623aa0ab93d566b71668f90e2b60a1660da998296256c9d5e07f5693a9b2d45688959abe2615e55a2659a75eb11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block405 : Offset 96 0x40c0308 0x180633877 :=
  checkBlock 7 9 12 0x2d45c96651a949f1139488ec45422bd1304b556a34469a8952c5412aef84a1a4b91b4245ac463e28455a962a9308d454a52e54611aa3879e623ea58690f3cd132acb347c9f889a3567291671588a7410ea50f34454b2b47892ae42e5294a946b78f82bcd6a38991128c23ca388a94ab2dd670b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block406 : Offset 96 0xc0308 0x184633877 :=
  checkBlock 8 8 16 0x13b52a12ad2acaf0294d72f08da96131f4c55b132560eaa5424b98f82964e9d9d63689c2c1371b42e56444952dc14a6b97a36b98fa4c25d72439662cc4ed2f4451b84a944a92b4ed2e49809f4b35a574f4ee5e24e978dae63e2cc4c50652842a956657956a3084acd4a41ab51b0b343827e12ad2154a57c4626b10ab8a91a454ab4981434d36c548da5d3908b52956ad5882b4ff152e4b528c4255ab10b5498a54254747caf58c460aef2124244c9095bc7d26057a64b782912252ad84cbc4cc962a0af89a5286a24ad166b785bc410f5cac50616a43d729d07384a4e03990a4eae4b52de4ea595c2d1e2429d44488a0a15b055c88d126b9121459464ba94ab84ac5def3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block407 : Offset 91 0x181006101 0x100ce70ee0 :=
  checkBlock 7 8 11 0x8aa84b92450520aa908b1fd4a499471f21287a221733b4063e858a921e82a1b314548696a829528aa96568f1065193e45a1653e2a52c4c09597d066b42d422141d283959465245f3da35520611fd35052725c8da42e12549d54ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block408 : Offset 91 0x81006101 0x110ce70ee0 :=
  checkBlock 8 8 17 0x4ad1b434948359d478c341566b3ac249f43d1a0d65995c8f0aece61a84bc54a2a4b922695972571466d888b91dc9f2624f8f68f49c7c9592a474958f88e8418ce637ca3e4f90255a84559164a93ea58983a96b1344427d0f2ad42f922647c1d4d6559e24fc4e827ca22a5448a30b588c7c9549c5413d93a4c8a8ea8791235cad1e0ea3f9129528c3f92644a3c2ace614689156a5939ae3e1164e5092e4fe518915793ea51dc4885596a54ce49551c9128d5e4fa262643c4894242a94b92a414a899733d359468923d670b07d3a854cf459807b5b94ce502349f32d5c847847eb74396ca515534a69e6788494ba4b1d0f395a1e78a27054a888a05053e56b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block409 : Offset 85 0x2040184001 0x40339c3b840 :=
  checkBlock 7 8 13 0x8093eb521e23e9b2ccea4fa744ea4e1f4ee1158788911a52c3d3a13940a76026b8988fc3c930818a94a1ad222271f87a744ac05dea30912750177bcc1528d8696a84a1e16a8d88922444a98a88aa6c4892f1f3cd2622279a3a9743c9791d87a1a88acc8985d04996a04938e84dc7d372cc8188c544562679be53ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block410 : Offset 82 0x10200c20001 0x2019ce1dc208 :=
  checkBlock 8 8 15 0x4d9df2f15f1342d0511b4da6685843e4af72756626c8290e85accef2264d942274f747d67391ee44ad41b443aa49d4d8a97786759c550b11172224f727e1247c95bde1e7c8f98a83aa0a7f13784a56162131f4550b0b985a2a54a548fc163621c3a9124ec7c47521534a22bcea0a977a672f43c5443c2c4fa1e3a9664383ad2d0f42d72f788a3c224274f74561e9b02e47a44e5ea1c3d3a85ace7642d133bc9b2744d96689bdd0e49854c7c4dbde0aa30a32d416b3d93cae16f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block411 : Offset 79 0x81006100001 0x100ce70ee1048 :=
  checkBlock 6 8 12 0x2671b202095429d251c6d3a832029b42c3482750a22b1b3da0c4450542a6cea25d1aa90931f289c44888fe1ecf949ba5364549392b3992b4da4c7ca751eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block412 : Offset 79 0x81006100000 0x100ce70ee1049 :=
  checkBlock 8 10 16 0x419ed2b98a3c4bcef479064ba249d1d444899a3c914e92a257291f29d122f74dad44487ca1488a26971f28f4ea16b90f651a268588790a47d0b47c44a33a53a26c0be7b5494242e1e41c441072b86a268784dc3c8344e22e911f48a1e82a8deeb30ea369121ec88877c6d0b949d3151298dbe53a08326cdb050f346ce982a549d0873a50647d3620b110da4ebcdde750857794607336cc48947a355220b1b3c44da5420c8f54a341df298d91128e3e85cfc10d548d311429020ea47aa51a8913a9721a88a12f95c80f93f95e88c6d01429ee23e95c94953ddd29b3cc8890179bbc225e64746798a0219c818a83a62a949e71b7ca3d6a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block413 : Offset 90 0x600c201 0x2119ce1dc0 :=
  checkBlock 7 8 14 0x1672947d050f94984454b40e4a8d455ee077c560a7ca069393a6c1564f9fc4fbe62a40cf927d3a22af927c5b9565493f0503accdf2416568184b48e1e4fa1d620ce4a61e8fa6c7f08adae1eb1116b70f925b494da7def1304fc562203aa4e8e56c54b38289c93f1322a24d0eef58c24819223e53a0ab8991e779270513ef98a887a549d1648aa2282a1eef27d62af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block414 : Offset 90 0x1000200c201 0x211dce1dc0 :=
  checkBlock 7 9 19 0x671cceaa5254af09eae54a84bdd0113677a5608d95893c7cf753c9b21d213aae4ef3e54a931363b9f227cb189813f098a97224f0b24d4a87c7cf947c6c4263e9584fc7c4d84fcc52547cad2659a1e09b4fc7d0d7b8b32e6028996311025a12b37b87ba6d3e02e86d34a6e2a489fd0155ab45284ee931549c7324484952a58f89f23e5794b0b0fa3b952b140626b721623ddef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block415 : Offset 90 0x40200c201 0x1211dce1dc0 :=
  checkBlock 7 8 14 0x873dd15202b30ef8a893589251ef012cc5ca62ef28e27e029cc4e2285115475092970343826e9380a674b88a1e8d824e4b293bc49dde86a1e8ec565e13626f234fa0648a0286c95ee8f087244a54ea12425ee21c1b65ef7868873de02404b12addef3115979ee22aab27e26b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block416 : Offset 90 0x200c201 0x1251dce1dc0 :=
  checkBlock 8 8 16 0x4783aa3d26559625b95b291620af9cd04b15295b1505696f2b478ab599630b09f4ad0f4688f2dd4a11aad2de2623d115cbdc235729190b52bcc11b929d51e0b724c87949d5114762a2228ea3e1658852c5423d3e89a1f1111e35adc5b95246ab4b17b899a369d8819ac3e94b2f254ad8aa3dde224a5434ef79c245ca12494f73ce1a599232b491adc13e8f9195a35bcd158e89ccd444d66912bcb922ab71125cbcd021671d0aba58b32a63a899ee9b1271371391a2a59abcb98885793eb73cd6301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block417 : Offset 86 0x200c2005 0x2119ce1dc10 :=
  checkBlock 7 9 16 0x1d30d09d9c84bd465bc6455a660a8681069f275165196e4cbdcef415d3150c23686d828a127e2b090f7414f3869130239ef2f46e33054462a53c26e3f41516359471303a9850525d1545bbc41516b384a944aa0a80a1a4c8855188fc04f31133f896a126b809e70d024d3471358491a53186a13054b9deb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block418 : Offset 78 0x200c200101 0x2119ce1dc1400 :=
  checkBlock 5 8 10 0x2bc8f12286a2243488c0536ab23a24a79578fa5c9ee8a881c55d299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block419 : Offset 78 0x20200c200100 0x2119ce1dc1401 :=
  checkBlock 8 8 16 0x1464cc54f108fa1eb348d1a4ca4511232185394685bc7e0a28c4a4d685acc91966b748a230907523e122cc338f67897c8f8686b207094ae0a0e9989fd0f23d321a4a9205154142862a8690d234f184a0a7511f3d9fd3e9b07f2f87f4c883222549224ccc5235b946b9030cec7e799360db03184650fea13a86903e97c6b4591e6126c89cd517217118a80fe6b2ce260fe9b07530a3c912ce121131f4b330c24998ad35e21733d13659ce481a45150ae45d364792245c9b13b2e51e8ba264dd34db091e68482765b308d68f0fe9b5c83cd1945c8d3096648c241ac75478514d91ab9a6bc61a28c456622e5e23a89dcbc7b495118fa3c0fe8fae5e284a32424f192a229b12547c9184ace0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block420 : Offset 78 0x200c200100 0x2319ce1dc1401 :=
  checkBlock 8 8 16 0x23e8996e2771f0c24b93e50c4d4a22688a95df09089add5e3ea3a464286268bc249952c0c0b68f27c9957a2e45c40d32e94c4714449f46d3613278a3a27d4a9b8f852c7481c25de1ac42519979f45b8586125d5293f1f4c427cc20eef14c85f2dba6270508d81a124aa3e89857c4c9578889c549595e8fbc4529668ac260a0f615f094a82fa945babe568f20b1f2128a852ce49f78c4cff0b08148911415362cc5ca129722d6e08f9367b78c751342420a913493e84a5c3bd5e84a27153f859abcb911d2051121236966af2e4f33d0f14264a2860da9923d7257bc50925d158ea5450de25984badcab4261a4e4f18ac4c8aa4a5c82bcb98ec95e279c14eb01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block421 : Offset 82 0x1000200c20001 0x2119ce1dc110 :=
  checkBlock 8 10 16 0x1e29b244ef11b4791b4daa48e84dc6c7890a8f3aae43bd5e11d35c4d6e4f88895e8f0fe0ba714749554a6c8ea4e88946ef49c549096e0eaf12a4b71fd3d4b5e68784251e51ae4b73c4a98f8489164fadca38992b44d1f08f21e1242c95670b054853ceb2521a49a5e54bcd0b78ae44ac6b43d6e88c7d1e25687c94a3445362dc914440db25849d566f711528f091fd6e2dc216568491b879ae2608b4ee1242a42f3778849f22cadc21b3b97a1688a8d66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block422 : Offset 82 0x200c20001 0x12119ce1dc110 :=
  checkBlock 8 10 16 0x11e495669d1e62dc13190ae656f32cde30b044ceab74467208f599632529a19d5288ce4afa7dee8e823e3646d471d7788f2067ba5ab313b5993655c645184767ab3338b723a5b9323acbc3a9331b3ec4c8ea1eef7c84fc4c7c8f98e9ee95cbc11f09a693e95c95e31522644c4ae9a8f2c50f22690962b78a84ae4e874ed1d0752e53195c451b2dc43a225bace1628cb7089abe365193e5ba1f157c81725d5bd044893ea325e4da4d150b322647ce56f0b7886b08edbd0f372dde62dc8b1465b9ac878ea9593e9b3cc79a221d56e274a92dc75425112869595285bcd7213e79adc9292542cf93a854475a691285cade6b978a3c5191f45de28588f958ea1133aadd1787885a8cb748acdef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block423 : Offset 82 0x1000200c20000 0x2119ce1dc111 :=
  checkBlock 8 8 15 0x41a444dae4ab049aa63e898a95c854add670b0a90b73aaccf35cbdc748872dc2dcfa42a2274acc9754879aac9328cf925c20ce647d464b956b38487912e855cac42dcf37b846ba44f9e6b75889126ca92dce92c408da0d532b58a1680abc1cd267b82bd6e2bdd2a93cc44d6f0958cc4da3dc499562456e3f847a4d731f09b4997255bbcf61165594685c4c28cab89abc126a92c4a32bd3210f58c4c8991e87abd6f2f0a92931d57a4e5882dca33ec263e095abd6e589fc1367f2acfa9f476271b10e4d89f13695a4d5e13e7f07f95abd6e5588487344cef579b4a394724c853bd5e20c17d2741cac1850655a7d0f899f562e98a82e48ac4c8f5bc047996e5cac52e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block424 : Offset 82 0x200c20000 0x12119ce1dc111 :=
  checkBlock 8 10 18 0x4c8ab27c27cf7588409dd56f95189d8992ac4fa8df281ac51d748106a30aa0837ca8d2f265033eba501589531343880c7444dd280aad364448303890b2f41ac44c89992a6a8e88728cb32c6230113b87a024193e89888c05171448091e749064f9568a44c59a6e3acbc266271b0a3c4c7b23c9b8793ee93e880cb4a18ebe50b5789f226ab2bc28ae4b310e4d83da2a935788da3e7b3dd7259888c0cf3559d48d90644d3e474f346d7259851c051524cf355be404e64b2974accf3488748f65191e8ea3eb34d848e228dc0c7c93988bdc9589748cf912f7cbdd1ef35ca344bc9f51880a8d233e88a9f28357840d2380c44f943cf73cc87a7210a6b1dc83809e6a35cac61a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block425 : Offset 87 0x11060881 0x100c470f000 :=
  checkBlock 7 8 12 0x2329108320e8ca449f9091327e2b051212b71b869154860e27c4193e8ea7482a4626f513a5284ae4693a3c1226b91acc9e92f45e731386848c4c8f8284e93e52a2b138583aa55392b424a429727444d05434d685a460ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block426 : Offset 87 0x11060801 0x100c470f080 :=
  checkBlock 8 8 16 0x1033c50120680a168f04e61a754a5157aa0a8b93112fa7c75054dd1181a6c445157aa0a2630585a02514e94445691f0506b2fa2a4ba871d81a9c45d1b4a50221a6b1033594e4b1eae58e8e988885ab51d444f582c1c8d844c2e56829011028abd50512178a230b89889bd501127054d816b114760226c5d7ac4d2116a78c154759a7c569228e82752192a2ae98182b5d244c549111e8982ec74b327e1aa982848cb38382bc3533276267b26e4194f2b09ca573329e267485382c6dea48489a3648a430d121434ea43a2e5395a48c1c83a2656923050a71d28395891839172ae48a0d15484a789c2de2a50ce12e4090b2b0a29b424ca736cb622e5818a3d0ca741d13828899344a50a4a9530745441ce626d1341e6e41c72a5c9b949b4a28674d9524f9f602b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block427 : Offset 77 0x204418200001 0x40311c3c00400 :=
  checkBlock 7 8 15 0x4297c4ba351527c3ca644e9d24ca94748126868f9d26d828789d4694f88f4c93a4b9130f63391e8893ef711e871e24ea22e952aa43488947d0129e0a414914f87727c9d23d1ab507986a0a48490a6602504829023593b49404e94ac8ea0a04cc7e0b0117ce947cee1e13f052652b0a2a64f18f93b01455ee096972644161a78902a516f218f17ba7e26b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block428 : Offset 77 0x84418200001 0x42311c3c00400 :=
  checkBlock 6 8 11 0x1eeb34fa05132b429e3e8b815a5f4063ea99383f94f134fc1415a48a4a4793f05598358b49bc9f829eeb389a349d95a2b64a8a810ef747e5679aa4ad8689f04956a4e4bba4891134f9e690aa60aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block429 : Offset 77 0x8004418200001 0x42b11c3c00400 :=
  checkBlock 7 8 17 0x23f058693a79a2243a4c812c51509dc7c05696e3f053ca3c6b2049d378a29026f4c836a04a95884896af72c53eb311f23eb53d95a4162a16a794b52120a90a649f59c744f89d2a52e2c51d41458a0a812750d8a8ad10a97264b107b2d5eeada7d6713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block430 : Offset 77 0x4418200001 0xc2b11c3c00400 :=
  checkBlock 8 8 15 0x2b44bc74a724c548a12ea940975996a53c4c9546859c643f94f134c895c4494825ca6231358b9490a2a16654a6490a2aa516ab19889d4a51189ba410246ac622294790b547cf65394b1d86bcc429224c498c4c813ce2229cb54851a28289aa4ad528b10ad8a9228112b9da228c852cee068f275d2f722a0b34690e4fad4a5079c964e2949349c52c963f53478b12a49108d8ea4e898892451e8aad5219488ac7d25024da55211f49a256a8ac9c52c74244a94fc4e360912f9064f85d4449f3cc8f20d4a43aa4b19e64963a538754f8894451329d1a43ad61b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block431 : Offset 77 0x204418201000 0x40311c3c00401 :=
  checkBlock 8 8 14 0x5141be525f23c91202245011e50a47a5c748f22d440a145d3484294d2247a9c2a51e6087b44c9d3e89d11f2313a3ea0a814889122a729226912946a767490f4ed143de024194e9da2682b04e6991053a61e1cc6f07394982245e25b8981e3337bc4cf629d473a4f70f12055b899d24d523455ee5b95a7c87a0e82a260e7134f90520d0729294933134b8ad9070d43c17cba448924b9224cc4d074eaf48ea2254cda415e2434a722682a3e86912f14887ba0c8b0cef1095bdd068f5487b2ba4cc4c88a2af723a88ba53aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block432 : Offset 77 0x204418200000 0x40311c3c01401 :=
  checkBlock 8 8 15 0x5f117132724c90646d054acf109d8984b83ba582a507d21d3223c9308692e569fa0d4aa90f31a54922a45a1ee91d27b90e809e682a1e1f4874349d43ca122e26a902e9fc8b7883d917134eaf50643c93c6d0120249d3b7bcdc21e2280a1e7bcad1e9f123247073585f20a8e9230714242a2b233cd1614d3ccbf770d6738d8e90f734aa5150f189a0a7b952244812149d74b053e274872442d9164392249902790913c646202f1244792d511839a427d1123b0f9192e4883690a7543c9183ba51a22a11e9f9191a7288f1ce56489265b087a42729749d39c6c24d228992b24ce607f83b948324448b050e6b4c8459063f1d4933cc1b5073cc418bb05525828a9226907f1cc916093a9905b6093a4884fc749344447583058da96102c12746d43c9145ba54aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block433 : Offset 77 0x4418200020 0x42311c3c00401 :=
  checkBlock 8 9 15 0xba4be26b325c2a50ef31130a6a2f1324a7427cb389a62919c91209133acd52f70c1225150b324c978fa0e0f38fa0683a2c3049153c2e635347853c7c83c75270c1538a72a53e81a23138d89110f59a2279aa61b051354462a10b6091a8aa9d112a4b38e9110da4e98258c94a6c560644c8993a9b91e85c951115560a225993b157b90f2cca913e49d1e4ed0712e53a1f1349e36c182ba47b8435073108395c4d5241c495ee82c4c8f748869331d24a9ef27276172b4144ad1b41454c2c8621aa92f50537c4c254e9486162472786a0a8f4f8829a44951536ba410d1f3490522dd31353854a2f130ce4794f0712b117278691722cbd89bdd3b0ad4588922ee948c1566f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block434 : Offset 72 0x88304000001 0x84623878008420 :=
  checkBlock 8 8 15 0x2024d49aa3297af4997b9d22527497a7723c992a42da7e0ab324c4c8e94155a23d3e20282a4c90a028281fe728d415d272880a0a4ed6474a0a3a90e932fc1c3a9053a48146932970814ca3281a4246d1f4981d60e937488f27602c153872c0c206999093f0128e2528d08d9493ec140c15671d21a091ca5e2329ac9909cc35e2bd569521053c49aa3b0150e0e4044c98c8140d2e8d5381e50320cecf743486af415e5248de23993208d7b9e30d4157a6b11d9186b20d0a4ca9c675981d499808a5bc50f49e0a4d5233a4997bacd3f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block435 : Offset 72 0x88304000000 0x84623878008421 :=
  checkBlock 7 8 14 0x4ad1e9f24cb5054ca5014361612b80b05e6919434ac8ac04e583a9cbd020de2bd5684b42ca92f50f22d3e1324083dd3e469cc8b9b8491ca994ec05051051ee9f5ebc5662f406d35ca60282ac49f23a809ca46860c050b4ea0a42c8b1623691b0504ea7d83013965222a9f8689d234c178a9d0f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block436 : Offset 97 0x60183 0x40315c3c :=
  checkBlock 8 8 14 0x87a1aa72c443e3635a2a1d55e3bd032067aa1e4ac6d568f15291a1e23a5362aab040aad2ea72c60648cb11ee02990a72a41b4d64dd2955952ef1562154e57c4c4b9328aac606264a709d5794f132c602133154c4971de1de8947a1e4547b25c4bc4d32ab090a3c8544abc2750ea97ac4414789a472903d9fd2f2be27111e41952d22c798aac60648d1508b91a2a4c83f9ecaf8894f131118aac602ad1620b13f90e9b2548d55826a5f40a22ad1364692a3cac4a99891122240ddeab3d91122223d0e3c92aab11a86ac512f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block437 : Offset 84 0x180306001 0x8066b878000 :=
  checkBlock 7 8 13 0x22cb1106af0ef29e067a8475df2b47ca78382f94f0714f039ba0a73111455078f89fa5a58c1c8fc145291f1d60a88932f54b91d2c5030eaf5414f353907444f515a48a3a53c155f1b20e889de82843c1d0310eef959053bc8a94a90c1e3a41c8719d0379aac7a89710e6d4ce5624c75569e64886d3cc912bc45936799f54af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block438 : Offset 84 0x180306000 0x8066b878001 :=
  checkBlock 8 8 15 0x5393d2356256840abc838952648979ac49a96227e77bcd2988ab65a850a6c454a2544ad1d4e60e81aacaf3cc8447505838da46812503074155e3dc25a818e93281a0b071b55a40d0552a4452836ac4a52645789b3bd6211f4d3e5055299e568e83e50b1b44cef3dc1de42a2e89be52a53abc7c9de82a94294da3e86d102578e67d7c9137bac5062148e94a8f2644ca268b01fcba992c461a688588c0c26502f70da5285796e3626a79444a555a530556c54093929b60a092a460679ca5073dc8dc151a11e7992f054a4818959e73583a0a8d55935049a0c9144c155e0654890740a2a3aca43c9222447946c93468eb055688a95e799a41226982a421e64b1e68b25c4164a8ba0e91a69b40838abd62683a0679813334d362b2b829f43f92136881c950548a3482ab54af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block439 : Offset 97 0x1040183 0x403b5c3c :=
  checkBlock 8 9 15 0x20e1751b7c829cbb3d435625e8f50694d91e46a52ad2c65a850a53588cab4a70389ad4e41a95ee2b6021a48926447a1aa582a4426e1e05d3fa1f395165e4384da3ea509b46672a72b5ee80896c1d3f272a57a84dbdc77aaca121c4ee7a43c95296064edee8da9df29d14920d01255368388fc1c4a9629b02491683913058f836c151d3d5deab3b899aac9d10f77c450e3d50753aa48292b4be2e40d0102f537034ccbef72068f4be3220c224a59781fd4a56cae0a43a3c1ae5e438a52b4912a51b8288ba94a12a5ee9b0959ad05529f28da9e1a2aca9133539254590e4a6565153155cbc2b4a592c160ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block440 : Offset 86 0x200c1801 0x209dae1e000 :=
  checkBlock 8 8 15 0xa99b94e92cbc54c4c534c21a52942ac48890f14a912149d10a4e92252a6c195224693aa79c84dd0e3254bdc8189d40d330af3794f2309d3595e5594f078982754f237b9621324d60e8ec4c88bdc1569926cf2b18ac041b4d22491a4c94a839110f65651383c6c1d516053a02693b9063a9b52648c355208ea92224ca528f0a5979164c9353caac1531f44c89a4f19444bb1b8ac141455653183cbc40a0213691122a719c7f46a2b1394886903899221234d7bc654a2373d41c48c350105c54a49464793f92d4050757c4c3f824ce48ba5f1945536f75e89122caf2a447974948f2549226f07524552932960af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block441 : Offset 85 0x400040183001 0x413b5c3c002 :=
  checkBlock 7 8 13 0x1ea448bd414973c94b2108d20473539164ba745883aa5d4a1de8b2949d22622a90a52767219c9712eaf9585f2bca980bc43b8f5226f13e5053a84392aa92763a11620a978fccd03206ef44caf809ec4fc9719d0f54a64077235ea4b93980a06799090320a6717b018a85d08d80cd5e28f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block442 : Offset 85 0x100400040183000 0x413b5c3c003 :=
  checkBlock 6 8 12 0x48a3aa90f590a0a58a5648895c163e970853aa3e488912161e89a9c9088d2750f529212570540d4e8f03dc4cb12568e24d1d2150f2f89d2449092a8793a48cd48547882962931628510a8f44d4eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block443 : Offset 85 0x10000400040183000 0x1000413b5c3c003 :=
  checkBlock 8 8 16 0x14a54a4c8711154a5c7790312f52a0a9497a89bc4d6af1225892a10339048962ef2be022748d86c0c52922f13592e54a9c588284913c50e3e4f14992a6b5782450f3592e43cbcb12545652d43cd64bc4d4e850d64b93a5292f4143e53a489ad4e9912a1cc1c495489ad1f24c1d4993e5de8f92a8b529050de40c0490a0a8e90a7520a3a92d4750d4bd226b5383d20a6708ac154a5e8ea4460214e80bd61e295053c481489ad5e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block444 : Offset 85 0x400040183000 0x101000413b5c3c003 :=
  checkBlock 7 8 14 0x8714a8f22a3a882bc49948a9d011e25890e2449d42a2a4bd1eaf28e8a88f11e89a5d4a22a999e2870a6975482a5e2a53e48aa071d244408e621d3b015792f44c8722a81a26a520a4a90e404774baa44a448a7452a0694bc626afad9ec24288a2aad92a828f921e3a9233599a3e8f5282c9748519ca53bc9724278a068f92a3c60a775487cce47c9df0f405628b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block445 : Offset 76 0x8030600001 0x88276b87800400 :=
  checkBlock 7 8 13 0x52a44b14444ae228794aa904ba9d3a3d92212e55a9c87aa623011064e5494a48d89879829232f4a92961e14e294fe87c4c3cc16368081fd063bd5612e7ba428353a74329ee8785143a0aa988bd42f4ba3e8832ac0f52ea0d4e854050f8a8590feab21c43e268086b7ba9d3af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block446 : Offset 76 0x8030600000 0x88276b87800401 :=
  checkBlock 8 8 14 0x40ca4bd898f2f114e3c952f5012a8794e5d418ff135787d2f51558be44bcf147606778ab23e971e3234560212748c8377c551d464808ea78c0df22944c4f28cc8422642f18284a6068abc41159ca432f474ba14b3587bd47a93a4abe44743f9232b578952454e878f14751552c16368f041bd4284c2ef47e2a8088b91345d5e77a0cab02055e49899ef014e913202ef20a5d0e64193a875492943ca50ef4dd5e3d5034754208982984f952a03151061f2834055e4694a9d47843887d153a4550f5787d45562f9094c6c8da1f155795246bd50b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block447 : Offset 87 0x30060803 0x100c570f400 :=
  checkBlock 7 8 14 0x974b5073bcf912d4a8e217c9b21e9f3e87f42c53c3d0a42d071452570542e7677a4a7ca0c4d94a3992a83c3cdb150419b50f10f2ae5b1121f158187346c3eaae0e1b44f9f4ab82aa41de25b073bd2a6726e565389526e1e3e48542d3eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block448 : Offset 82 0x600c10021 0x2018ae1e8040 :=
  checkBlock 7 8 14 0x13d88945192067aa0e5684ace34d2168745e2245df224e712042ec6e0b1523a82a4410e12d568bc760e535111944ecb248c660624b41465f223c3daadea9d090a662ae1f1183911106899311f49d88c560608783a168f2751b11eab7a8ef40d0f26b1b21eab82aa414782a42819574842da16a95169b273e8f541d3a4155af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block449 : Offset 82 0x600c10020 0x2018ae1e8041 :=
  checkBlock 8 9 15 0x1158197145c454f5a9a5b2914525c760e81115274892a5212d60616aad2a49d475218385a975eb1111b5482251f2b2451b5a87920cef2d52b8a88920cf52a440ab49178c142162a0f244cad6a3bc9b02e965073cc741f64e8e9ea832d53af9090a749b10a21d223fa05ea77844e2aa192e2fc6c0d289254ba2a4913e95af1828204fe8790b150e6b50b57aa3a40a75f29f09d2d4a91027c821c14f95a99e56454409f23da742eaa63a113054a4f944c0b307409f29d0a3c14ba2d4a9889028f23a2d4812a60a205f29b87890c2c415e21f5521ea7d5aa6c0fe892d49582830c549d7cbbd3eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block450 : Offset 86 0x200c1003 0x201cae1e800 :=
  checkBlock 8 8 15 0x36c348892725692b9652a49532f25e85bc4ef40453d2b3bd0725d222568aca4ef41d6a41de21c4831d49154c144e82493a5a905154089ca05e2779190ea779e2a982a7c2331582919415e2a521e4d92e5292d1e4a54652206b42a6c970d691809de12e83ca446d071e51e4b93f158288f2028694a9720a9b0e220313415365291e3c96c3c859c0d131ed074bd2e1ad364fd1483a0a3c9fc10b4094a6b898794061a42c38ca50d82a45e2bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block451 : Offset 71 0x1000100608010001 0x100e570f4008000 :=
  checkBlock 7 8 15 0x1054047527448656a387ac84b53ad4d1d0da474f95a9524ec442a495485198e881225191a4a913a5aa1e22e50ce3a9221e275246968e9114843e4c24e9528721e2a5eb059aa9480878a1a80c8c811e52213af91230522af5a9af42565e3d60a21c954147c96a5494a82cad1d206435f2828f98e984819f311338a2bc4ea0c2b52f6021f49792a90a331d16a44a323495243c45caab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block452 : Offset 66 0x2000200c100200001 0x201cae1e80100020 :=
  checkBlock 6 8 11 0x21a8144412b1b5a93af912272cc4548f27cbd425b45129968fa6b42e024ddca2533142e1ab120244c3aa1de23e52a3c4b34e90110d48bc52ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block453 : Offset 66 0x2000200c100200000 0x201cae1e80100021 :=
  checkBlock 8 8 18 0x17a43880d650d394529e25a922438f15ece4f9a59ac0faf13e5155290d25b013bcf9588f15ecad1b054a72a52f5e28890f7c8f11e4b5274f980aac4884b4e952889ca3e54a24b594e4f95e8b52027c8f2499de9d25ca92027c9847ca431155c744e8b20fc87224615e8829f272d34309cb2d2f562294275e2889117c8793e4a980d2c7cac557130f2439522451b829f210f3910ea91d4f95281ade2910f1358f29d18d7a2f421e87549f2a52d43f926405de1f27f4749cc3cf125c40c04d69d55bd4829de2b67acbd294844ba2a809e277c14d610272a755645cf9166f115213de27513a51d0b27493549f31d10e21de24746d82a454a01ad2ef19c8da8ea94908493e6029d12986a0240840d0240632948f2449ac874e848d0b434be6b414871e4b378a457a7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block454 : Offset 86 0x40000200c1002 0x2201cae1e801 :=
  checkBlock 8 8 16 0x979750142c9f21c868837aa0a809179ba6c4e9033d50552acc21c5d548875a844952f526af94e8449f29f13e72a74534f94e9ac971ea909f2415013e4174da409ae069b55881a5a8ca7482aa54b1311b1b62a72849bd50111355c15520a589942f540d014ebbc7a8e54acf916af59787cbbd0b438276021127f2d5ea26d1b7cc4d3e050b94da8a952a2a1e83262a2a9c93a27010b54554ef9101a6a7aef58a140653699e569c903728f94e83a924f93943aa256a414f55484de06435eae522a40dcaa1033cc5027c87ab9512b520680a0a7aaa55608910ef98a90f5499c9d13a82a4243d0b40d52831d54a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block455 : Offset 86 0x200c1002 0x42201cae1e801 :=
  checkBlock 8 9 16 0x22642d7af1102f5137418ea8ba1a29a4ecbc95959de43c5a84d9fd0f4cc5f275272e89d40c4d3e22b4d07f958818992643d4f0d58886c4d232464ba1eef5ebe4474e5255152e9f24141d60682a028aa54892149d20a224b581be5261f25d40480a7b235e82251948c1491a2a8cbc491be54a252f121af53bc3d52929e5e454a73bc754abe40f193a2451e4e7abe6570520a7c84aa05050950da3ead656f9338224923fbc44adf277ad4eaab10d7890b2a5ea0b6f1275f254d0322a8ea423e5eb2b82a943c50f869ea43e0a43486bd4f940e6e267054f44549d7c9eb5340c8a92e7c98c788ea87aae5625af1041c552af977af6368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block456 : Offset 85 0x2040182801 0x40315c3d004 :=
  checkBlock 8 8 14 0x46e0a23f3388a0227ce98a96a11311414538ee99132a59e974ac852c860a7c893a370510544e4f114069a87887a43113e48d9e3059e9b40daa92d444a060a1fd320fe4794f2b26b0f23e83932f352cb443e5a2045d8896a548ef2a444e2249a5c359fc8f4c812f1335a3e3a51f2b11e79a1e8b21e3e50e47bbd4a7d22214e599751f3988f9dc8f444fa0d24c9747f5089312699414438fa829424c907499d55207aa725ea787d29d1e8fcac21cbe878fe5081d8f51e1a47543d4e8b5281dc6b23d267d29223ca727df2815ac7444885a3a8aa23390f12ca228910727d134ae5ae94087d22a7f22a8724c41e8221d6a813a5f2404b33cca727c7d4c8475171310e1e32b899ac2c9e6ef09621ce979a9d4a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block457 : Offset 85 0x20c0182001 0x40315c3d804 :=
  checkBlock 7 9 15 0x8e9443aa65412251504fc4c5f82885875839664cc4f9fcb3828f51a14d3e91a6752bc42431d11d4f6431124cea2227d4c84d1e241d2e879053c51e7d52aa4174f20e7053e4fa0714f8a3c1511879cc42e533946952b50d6599073e51b099c4d1141d2e43a421dc9b1152e9327cc1cfe598e91d44411b2d539c4a90ee99878f91392a60e4d92d53c3de6454f922a7729c40a5644acd3e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block458 : Offset 85 0x3040182001 0x40395c3d804 :=
  checkBlock 7 8 16 0x20e10f779369ba3f3d4bcfe2947921ef95393e20e5d43a748d843bbc9b23d12475114a60e26c49d2640a3c7b7cad485a224351144a1e22497c3d1198888ce4994cd0f83b944b50f11e7793688a950e222714044c85ac7e4e4c61e88bbe0aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block459 : Offset 85 0x402040182001 0x41395c3d804 :=
  checkBlock 8 8 14 0x7743c1a54e339053f92c8aa1e829e25489743e9e5f01e4ee8d296420ff2b23e778fe87cb60a731114e90f538ce0a5444b2ef4bd2f1306b3f8404724997c7f458ee14aa93e61e484529fcb525a4697b0f77a1c4380bf3345a1e5e1053397e3e101319134597c873f810ea91e642485e2751e28ac04a184e63a7f445474bc8789b95de7b1051b94e4b8ce0e53f8f229e1e253434ad1b77c8454c14e60e64bbbd0f0732c8f27f89a647282dd0c971ad0b8087294a8ec84ef43ca920287c1487d3cbe11b393c49cad44d4d25296677aa50e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block460 : Offset 85 0x2040182001 0x441395c3d804 :=
  checkBlock 7 9 13 0xef0a9298ea4fcec82a5e77c9c9b0732cc9b9089b8da16438b51de8ec844f9de90a5e59b96265a51504d97c7d448d243b94395024d86b4148744ad4296423bd0143aa51f1120a1647926ca98982ccfa52953610753ca6e1e11f8aa0a8791e670f93993e52a7449a0aa913913a4bca62690a1ee58d87325c7723489a7d011663b91ea911b909363bc7f27e26e54162299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block461 : Offset 85 0x2040182810 0x40315c3d005 :=
  checkBlock 6 8 13 0x41a1c551cc6fa984199d2d2449744cfa8ea0422237a0c88c04fa8f0d67b84ba26833e9229d16a4751e78a8a20489a1ef924448a653a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block462 : Offset 85 0x2040182010 0x40315c3d805 :=
  checkBlock 8 8 15 0xf74144e896b948d4552794c4c244794394e22d3a26d1f0f13a52889a24f90d27cad53e29c972262d5ee9f428f91a48913a44a7c4151620d1554a951e28a734550f20489885468fa8eb9447a52a921e2068a1277bd6d1313e41a2687a03453e88352a753311026516851ec9d9785ac2d2f43cde2f4872a44e91525321414e68990f23d0e9980887244438f952a3c23c91214a5122879ae5685a654f0708797ea694a26789223c52e25a8123cf153887a6690c751120f292453a04d96a451d2a448a3c539229d4c8369528f0593792253902548f685887a0c811eca723c914ca7423cda4188748bc54a0a77c96b234450513b4ad1e4ec3c2149149e522447b2953a11a915152178c4c0679cdbd22244695ac2d3ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block463 : Offset 76 0x408030400081 0x8062b87a02a00 :=
  checkBlock 7 8 14 0x852a50525c328452950540a4446df21f2a0a0c4cd064fa1e858a843a0f4d72843d06871fd372264f8889ce7b1b60a425d1de0bb2142c3fa5e83c54e59b8e594915415131828a95289922731ca48a6e371d04dce50f3950a3f92e0d69748a34222e51fc83304b6214d6488910719e849889f283528e9111b2d151b1e68d9fd0b10616d0b46d3e48b04e69d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block464 : Offset 76 0x4080304000c0 0x8062b87a02a01 :=
  checkBlock 6 9 12 0x23c7524cf31057988f78a2a1b549609a4076611c53a1021ddbd5924d052268290244d3a498db1b60be420e2a488a09c4814e8369228d275e20e65d1e2829ee89a1e909b482c7479a7582e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block465 : Offset 76 0x408030400080 0x8062b87a02a41 :=
  checkBlock 8 8 15 0x1cca4793e49aa261e52983a220b54da271b405f2851071d4e52f8e520c7943a3c7290734872cc51d415013c90f415017cbcc13d2f8ec428e29d21e72275299083b076f35a84e476757892243c879e64a523074165ae90792d5e690a2a08d83a440f60a3a8daa93882f8e98f9f277a5f1b111439d27cc1c4b61a1d32d83a02889f22231f3be36f34292d414f3204f1035a56753982fc163e97c6d820852d4e5284a92797c1e54254a0a5a9cc85a1d1e930a3c55f22a51e828f74f5133e4275527ca3e220692fa1cf92a5e62151b42d112a4549024e4f12a51b2fc8c4e9531508d5a8874ebe5d243d153c4f712d82a224eaa425a912a63a204f182ba474a264ad138789d284813a63682be5829f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block466 : Offset 79 0x81006080001 0x100c570f40550 :=
  checkBlock 8 9 17 0x21c912841748738bbc22a5b48490c6ce6475027893b42d0f46cf33e48e902879e6e91453a830779a4e9484f74f47a3a53a8f0998994a23e0a43d1f03d9d5064e94b1341426475436724149990bdc50a0a87888296172d3bc8686f294e28793288c15e6069529332d20b1d3dc20c8f3bc873cd4a9d60888a3a7521e0fa651449b88a0a9920a8a9e2476422761e48a95d2a908d89a0a0877cc4d3d3dca91214cd1b3e6264d9ec949f28f8884dc8cf9222409df057987b9a48288d97626f96090520a77046ca6269b0c254922414c138a3dd2b50993ce36bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block467 : Offset 79 0x81006080000 0x100c570f40551 :=
  checkBlock 8 9 14 0x11f1b0ef204f64c8bf072724791341d154c9072de2fa3e479de95a741df1341d328288ec4d057c93d275d31b1d2f160a9447cef0ee2fc1cea1118da0a7d0e6889ca9490e9d4c81cc912991678c1c78bbc46dde86a0c458f68f52aa47993212334a1c7908d9b5d288c1421c8f798f1275d2a504d21cae3991e1e4fa9954854c45011e6f905f8dc1487a2217c87405e617d2b13b13748a29e45d17c3cc047747a356a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block468 : Offset 82 0x80004200c10001 0x2118ae1e8020 :=
  checkBlock 7 8 11 0x679c8fe4baaca72cc2cdee5590b20ca28fe9f8a859936939b4958ea4f9f455a360ae9296778f94e4fe8f92b4e47f47c754b882a326d4552d5382d8fe7b9f28d23e3da369d4fb045ea1a9291748d0b0c17ba7d2f8c826249458972351560c1519245d2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block469 : Offset 82 0x4200c10001 0x802118ae1e8020 :=
  checkBlock 8 9 17 0x3bd1f15a41a3c86a427b90b3dcf3959210e985cad1f1058fa1695bdd1e2430577a7c959193a55a0ad829f27577aac8da5611f82a06a97487bc349541474a324f91e43aa5e610d7ba0a493a55a9b043c951e41447c2d2374acc929224945984669a6136a1a5ea449f20d1e12ba6a2a6d0679593e9c9f4829568d748831338591529d1f82a7d82414a923c414fe8f90547d529b10723e9b3f87f3a4872351eab1054689cd64309d26d2351e20b2d60a9de60398694d435157bc64116a727c5d82ba55b3110e116754e5562567ca0692c152f8d87ba168fcb5053e52512d495194793aab799150f78a9153be0b4d27429e6f959064893e4693ab37484dc3425d3324632f741404fcc5168182ba55a1f2491f33320a819f279aac3dd05958492349d3e51e77a7d8327 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block470 : Offset 82 0x600c14001 0x2158ae1e8020 :=
  checkBlock 8 8 15 0x89bdd0721c45a0435a061d5163da3c7ca0e81a7426a7545e0e7ca0b1b1ee1ee8ea4f0b3e421f27475f243d157bcac9a84ec6d0f455f2859431edef134190b464ad43cf923a48a2b05478929178abe505485de9f0da8a8819b67a2071920705568f9233033dd2543c7cc553a24a82a42879b482ab66220aad2762622f1b43c79a0a85a364b27290cf63aa70f977a061d4ad3e49d5390f3cc8c87f8292ead98812d0b9aa067d43c414fe4bab49d21e81a362643d2127290cf417cfe47a1e90a363aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block471 : Offset 82 0x600c10001 0x2158ae1ec020 :=
  checkBlock 8 8 15 0x89c442b48f539268294d1f4f926c3e9630524d162261cd1b58a0c8f2b52f151398c94d2364a3cc2591a8cc1e3a82a4440ea24094d9090b24303928465f23b8a88c93287c96261168891b070712051af93ce3a1157ca230f3cc48477c3e0e455f243c9b116a721de71d55847c7422e4c9bc5f2768f4192287c0cf71158784cc3c9da0c8b5391e23b0f4551723d3ef959a7441e6a77a061f44de073d8ca221064dd3b7b93e77d350706d9ea4e83c462a08fd467aa0c3d034c456c91a6ada77c9c2464e27e271b1138a88719c7344e1e3a9e6ab8284468a9cbcc8aa33071318ac163aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block472 : Offset 82 0x40200c10001 0x215cae1e8020 :=
  checkBlock 8 8 16 0x19e4a3f92e43cda49a3c99166498fe455252331d538ab0f68c90f3bd075153997a2b1d3581ad4e991ecab439253cc59c9dee4747b12f46e1e0d64929c9741a66269d08aa1f2b46d3e8c88313a9f478959b443a4a7ba754e778959169f10f0ab87cf6568f2662349d4153e25d56ef93841a748d0da3bc9ac3d154ea9c3f83fbdd0f46d054687b46d154ea7c2674f2f8fe4e94e164ef1fd3395893cf5154d49ece61eab89843a0a99cad072071320a43d1e2a30546515286269f22a87a064149cc3c9740e0e43d0722d1eab02ae7b511ea22a2a0e43a4a10f4cd3b51516320fe732ac8f21d4246cab1c48782a9e3ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block473 : Offset 82 0x1000200c10001 0x255cae1e8020 :=
  checkBlock 8 8 16 0x24b3b47c64838999313fc655a44c9592f2ac3fc6d5b19444da4cc5483927568f301ea9d1e4fc942054ead536624488ea3d1b11f314c840e4a8ea3d132271ba484347244a3c1c57a29e369990a44095909ee96d3479a65119891f254ef9390f21e23e4e89c4489a3a87aa690c1c4d838c9c9b47bcd5605f93a3c8ec1cf344e1a41c8326c4ade69f1498fa064364e958524932b8ea0e8f8daa48c8875392e4c899056c64f72654e879522a53e29cad234a9041349529f9888d2664f5347919083a4b418e91f43d0389a9c489272448f8c85d54a7e3629c6723c79a3e4787522aad4c4f34754f1903f934d623c8153a6419d1e89aa556c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block474 : Offset 82 0x200c10001 0x1255cae1e8020 :=
  checkBlock 6 9 11 0x90c1c3a92212489454a990a3cb105ece4c248ab498a728788f1319caa46d88817a6b20ca6a9cb39ca455af704b662f75386b14e4d91af721c4463a7bc64894e89f24c8f2c447e5e589317ba6d52f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block475 : Offset 77 0x100000c018200001 0x42315c3d00420 :=
  checkBlock 7 8 14 0x8a87d8795ab50599cd6a8aca456d125255151e2b1b12d2d4ad4e521948b32a53216b2946d6212ea713a15a2e93b478a9fd57030b308343d0536ac4ab8a88ea353a07d23687a34a74f9cc9d11a8aa1e4eaad6af91622c5024ebdc468ad29c3f95a8faac54922539669f829eef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block476 : Offset 77 0x1000004018200001 0x42395c3d00420 :=
  checkBlock 8 8 18 0x20290a0a21d6a59a7c15f729fe068296646cf94fa3e90aac21e8d08d26b0d4fad4bd7c87ca9c871525aa5a408b52cdf21fcb57ba7e2285088a247b3fa1e1572f4441fe2a489131b829ee07359b943793ea92ac7f8091b10246c8142957157ca642d6fa8895221ab121f2945c3fc45ca0b12f4d3591172cc8d5ea23392a5ee4552740c9727cb52ac05b2e9fd1f27e2a4bc6c2ad6a54c360a40cf72452325d0f02b9031f379562153e35acc9d25214540cd54d2f47d2662a16a9f40cf60495ec34ab4b93a15c812f49d2ac4ec3c9f59ce472a5a16a549163fa7cb1869025593b118084b93f05091216528d01fc25e9e3fa45ee80cb50d9c8489023fc16523dd234552f8caf5e2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block477 : Offset 77 0x20000004018200001 0x10042315c3d00420 :=
  checkBlock 8 8 15 0x23c16a53cf525358f254ab427a79929520479e567254ca22e525495a4a2328dcbd254c9314b51556848a372d040ab50f254fe9496654c55d305105479434155a88a2a90c044c9425ea0216655ba48f4e880846ebb254451a4e84fa1d420ea3b9571b43cf28f5abe41039ec368a8fa5a808ad2f5111ca2b5d323414be23f054451b13747ca986b9480854a5b0540687033d8559ed0f49c8f10193a0640d2b9790346d2b82ad5f2f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block478 : Offset 77 0x400000004018200201 0x210042315c3d00420 :=
  checkBlock 7 9 17 0x2f493041829625e93a6f2ac23e92c151ba59114dde681874c44f33c4bd0ba5aa1a47a4a5e95658c14f736cc4889ca4de1a3de032314d4d5112225897a4cd15232d5ee8788b1b50143c4fad60b150be558ae43415d6a54c1494953013c49d3786f1053de02749ca9912242af50301d56b053c5033caad1e3dc82a0274ad53eb30808f291469051153791af75e855b956297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block479 : Offset 77 0x400000004018200001 0x210042315c3d00620 :=
  checkBlock 8 8 17 0x9f7cad45992f5aa1f112f440cf297a0a3dd2b22af911f4fc14e50b391a0a7bc062224443a0a7c8f28d159244e544a929c93e27c3a93e9c90d80a349d7cad41e60a7c87c9e51a4e4f95a942ab112429424e81cbdc4fc150348af64a8f16646d112cc898291515623440a14a988ace0243c59942857ca6409554c163e888949bd6a428bd2143c60a6d9889ac04e591825656a79e211eb53c4a98fc15121e2ab2c44450546e4ab57cbcc2ea0a20b15255324e88ac1453d1ef90be39a364393a2932b3dc3ea63031dd1e8d1e624a8d3ddf29f5a827d1f5b2b67b8f74fa325f2a6829e325598399b51b10540e36a908dc94819e69539ad562e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block480 : Offset 77 0x4018200001 0x4210042315c3d00420 :=
  checkBlock 8 8 17 0x1152a45692287a4a6b484b11e4435624ab949293d2ae5215b1513253906a92d62246c8aaa4b558ba44fc8f91ab18892916303445d208772aac4a55a46a22a72f4a905f4a49f43c8972952b186bcc4c9622c50247815ab588a728d2c61af705596654cd4bd8693d236919ca8d27a9092abd81bc4465178190d3a61e21af714756c0d6a0d30d091478ab56858912ab74ad44455629e1aa99688f4364220d292f417d6653ab416a54ab48f95c442b51e81a564a94e8b84f95ab555906949290ba3e95a94aae1ee98a81fd565396681ba48f92b47d253c8935488ac5d0374ab414e6d9589fda47b96ca78fbcd2178c1443c7f539665088da3c5395650bccb37892908f4fbdc8d9d30f40d6af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block481 : Offset 72 0x20000080304000001 0x8462b87a008420 :=
  checkBlock 7 8 15 0x318713581ae47294c835c351b0358f72d1e69af13bd7aad10580896a4a77ca479789ca12d789cb074350a4a4f71e32305f408ca8281ae5a92ca5e272c1c18de232a5d5a22f29204839ee81a742730796a0af174835a5cc14ca9c4ad2e10f38902e953843c3d1f25d325eacc2cc9529e0224ac10b560c6e0a7ba1a7884c902f73c45385f8d8a978c15d29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block482 : Offset 72 0x80304000001 0x2008462b87a008420 :=
  checkBlock 8 8 19 0x1dc6b498479ad325eab4a91e674932608a9224c147860c044b9830577a7c609e286823e4b2fa5c8322d5a8793a08d7ba5e1e3434be0aad5e880a0aa3c3c829d2919ca43a3d3208785a3c7ba0ac13c41e33585a0ae94facc5483cc34e92363dc155a414e90394f6872f5e6608609be0a74a3d2b0f380a0a72bbd3e27254ab48f1d3230653a95a7282430191a0b594e41e61a82ab42b29d9cba4e54691e0e91a9cca94e5054cc1c2b4e9469024786b4ca5c2650e0f6424a89f264204ad3bca51982840c1d0543dd2c15392143c9789972c0c4c90743823d324eb04bd90c043a652838991d283846c84a92d47329a38ad0bd5693274cb4235079495ac140c15671d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block483 : Offset 67 0x400001006080040001 0x108c570f40108420 :=
  checkBlock 8 8 17 0x9d3f967013bcf9484404da3f84ae0b0f3c52f3bc7f2e9627c89740880cb62207f3397c234a125cff173bcb33dc1c87a425656a1022ec15294751123a8aa5aa93e48aa74b21848d20aa90b3339de3e53eb59a89ac550f58ba4778ba23a8abe4839d287c1502404539fd113bc828fe275f29fa583aa0a5d08ebe4ef4ea0482a3a9ca427cc44b241c53a1e46c144f8a18a8fe87be44e80968b3e97d0f2cc9f46c066ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block484 : Offset 67 0x400001006080000001 0x108c570f40148420 :=
  checkBlock 8 8 16 0x3593b0da549ca8b94a1ab113a548a93c5d22742e93ab52358213aa94197a0c1a293a5ebe4f177a7c2d51a22ef73bce51f24a5e23e563074291520282a17071459c93a3cbe53223454a2b1d11a22d3b0f1024e8495ee8acedf277a0a7895785a7dd211d4f505456525d3c49d1b582a71621b4c14151d39501948e678a1a54822d627b9e285087ac51678ba4c15382ca2c7b3941ae1e72ca5374c8e9286339ee78b0409733608e919d6b0b042975825a9ed3eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block485 : Offset 67 0x400001006080000000 0x108c570f40108421 :=
  checkBlock 8 10 13 0xf91e53a992345a87916307569f21f33547cf1608c14e932ab16607b5698259a744e55b1b205320751ede2ad5e851456c14f99acbc999211b47b80c7c15a4b359327f1059aa228f902ef55a5c05d2d4b18aa15f28283e5669d2a5210be7b9f254ad49ba2e779ca8d93a850e54152159a66220b51fe37051564b93a454974189d21567013c55a217053e45a94b4ed0b9ba1e78bdc858f64590a22af942d05588f154a0c3c4b58284e956b57cbbdd29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block486 : Offset 72 0x80304000000 0x2008462b87a008421 :=
  checkBlock 8 9 14 0x13aa9012160c2ce6a94190b43c94a0a20a5b7cad4bd47874bcd050f9396b290a0ab52f5de9f0e51f2717988122a9d749071ac4ae0e879e70b478729e67c9e48a9258386b0f3157ca74a94c840a545ac550f0f343c81949747c9329d60a9c21645a64f225c10f41976521cc8f7c88f80a65827288f54882a3c2048f608f69f2a56ab30879f254ad4e547892cad0f4649aa2292be45393a4b89385a23016082a65a8a903053e5d216a54c144aeb6e91522d47f4a65685c540c13ba4e0a2a52980a2250dd3211de9a9670f3960e2a45a9530544460952e9024d1eb5305f3270f91d2c1539de25281305392a5354460f0f13e77a565393912a85aa50f83b95e6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block487 : Offset 97 0x68181 0x40311c3e :=
  checkBlock 8 8 18 0xab44cccb71465696e99ac495a268dc54126a90994b936b18d847a4d3129d5a12e539328aaa423d26ad88856a4c4995245a2ab10bea725d6f1f0b79892e0899ec8f43a5e2551356a369d2dc16e5f9892ea79488d9370d5884c95258c6c54c4453ade2b0308892143c9786ca5191531f4e84d92e8f8975bc35622548d44440e5643d1740d214d88f43d568915681a5d4ef32261bc97549264cd0f11f79a370d12e4c9565195e47c453a21e27e9d2ae2289226975382ae2229d469d04ea9d2588a644c96e1f546a98abd48989b2ac87a8c8a95e28a735894625d7255a664a24a9506a86c4d031031ed363b95e254a347c8d5a44d0f092af29c5387b5790f51a744cca78fa1e51aa48188795ea391ab62225c4ac548f91e48a1e51c8d6f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block488 : Offset 94 0x240c09 0x20198e1f0 :=
  checkBlock 7 8 13 0xaf41936f90f98a884a1e96a44b98081fe067c92b152067ca76368f1012728d9fd2f43e262c4911154ebd444d221fe1ef740536a3109808409729b7bab42ae2a1218ea1a7aca490c7c8b90a51c553a10992be5352b56212e47a322ae4a8ec250311f1580c1c9089721a4ba0f1f4e883a8d1f8089721e909f2929729b7b8851364a9fc8fa5c3fa1f4709b2164a4a97562f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block489 : Offset 94 0x10240c08 0x20198e1f1 :=
  checkBlock 8 8 15 0x29d293dd7247c2ae3e539e52b210b7508479743eba4a314b57946559366d04994f1d748fa794ac54252b9469323e886a3e0da89544f987ae65a4a81b506af29c9695e5b9469907b946b74494ea18aa1451c434ab7496f2b43c969e657c0428e7520ef374c7d121135b93651ca50f2e5ee1b47ba0c7b8f2749468d26c8d90183a55263a4959e64561f0d23a9510a4c9468d53aa44191e11589c04f711e26d4e579570f51842a6c8f22a87a0e3647c4d94e47c3c4491e43d1f1ee2b012428aa1e838888ea54a30a929cea22d0655c85012264788f29cab9091d51c5422cf64c847cad1b5c9014cd4746d5e5195944d2f538959aca721d570f8382a65b0d04e4deb9284a31fd373f4044861a80a5c94a02f9054cac8b12eab90c1de69d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block490 : Offset 94 0x240c08 0x21198e1f1 :=
  checkBlock 8 8 17 0x11b484a714e548fa58943073aa2211e1532b5396307878479471b7c9117b91323c9b11e51c4415ea39983d9f49989a568f91f0780890962505292c62a8ec1d113e4899528fc044854e0f953a1e479632d486522c458c6d0f223218fa02f386a741ee795c8e928c80a4d62223012c4f70e986a9d5222b2b20653ba48796248c6c0931fe571557841d226b53a3c41e021e54e58aac5490ab94ac142449d2a63e3dcb14d882a1a8c9d32d095539e67baa6620778da1247c1427f0d40de69d0a984a724ea2679a070109ca632992bdcf6058d167b0d1399a93927257c264b011094e6525cbde461d240e028289528ce94154e86a444a61a80a7412b0394874c7e1a8089329e0aa910a80a365590146d038e92986c260ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block491 : Offset 96 0xc080303 0x8063387c :=
  checkBlock 5 8 9 0x1265b8a32de0287c7c47ca320e72445352f6021ee1f13087c7ce99d84ece50143cd6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block492 : Offset 96 0x104080303 0x8863387c :=
  checkBlock 7 8 13 0x1115588f5ba64474eaa90a739836a3a1d52b41d0f35a9ca347887a8ca94257295089bc572a48b9888f10f15ca3c5f4cb114c89ca2b0f2e459cd641d72519572d7ca743f92a3c53a09790a1e8aa2556bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block493 : Offset 96 0x40004080303 0x18863387c :=
  checkBlock 7 9 13 0x1131425487f13d4cd054a5e8a523635a9df253489be52113a50af6727511319d7a47c529fd2f13b2129e222f42f91f333a45b94e7f7ccac4b4a59ea425497a25f374ae364851b3a60e1093fa42a5089508febd0fef989a0c445529c9d21d28f44df241e4229d464dd2b47c3e9d3133fc744494e12b538f4529f4a9af51e17a7cc4d1f29ca997b2b4e844cd6959fc8f29d570f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block494 : Offset 96 0x4080303 0x4018863387c :=
  checkBlock 8 8 15 0x2561168328cfe1e27f3e5df131112f8f37784094a8897d2e2648728d1f0705c9845197a8f1fe7254c3c29479c447895623e568e92b058da4612fb79d428e5e90a862611b444a14753b390b995a368513a5caa61e14274c4d2341c3be26888e923e36833cc478d61ac5d21e5b0f21207a811d499474a9879214750579a54174c243c79cb50a44c951fcf34b88e9e66120c749e641972851d2f136a9425e77a86262848f8383591d30ce4852a4ab87a7666a71078e817b419cc8412abd90c1d0520b09474ea146892949d0fa46d3b2115612b1b53c144e89d4b4ab2f643077988da8cab14655cb4bd2a4358892651e55a7425442a3e363ce5a559112ac992a53a8ea9e1f1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block495 : Offset 94 0x200c0d 0x2118ce1f0 :=
  checkBlock 7 8 13 0x8d4d45d82aac15647bbe122548346e0a1de3bd1ea57c8ab44c5446489c552d83a3a798a112d83a3a8f1255095729087508a528d1f157ca742b50f89bdc12a65246527893a06f838459bc8d919ad1e07b9949143e52789dea30fe20e81d6c4535a3d5a1472512144a1f052264549d51d1c2762a0fe91828ea5d08744891568224733bcd28d28cee24443a247d47cd55701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block496 : Offset 86 0x1000200c0c01 0x2118ce1f100 :=
  checkBlock 7 8 14 0x2544592a4784974a32a5107b2a9e2368311f078a8174d61467b1ac913b8feb92368f8fa4c234913f926419131dd073592d24c87ae4ab4563e24c1688d5ca2a878f248d943a9274f47c0451972f709132a224981d65e379ee9378891146488b6935c91e3a44acf51508f959d28f91c1d5265d8d87924556a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block497 : Offset 86 0x1000200c0c00 0x2118ce1f101 :=
  checkBlock 8 8 16 0x21e419e20e66b47c04f703be02879ad1e7ba8c789267b972419d23dd0110e7bae512a912747877798ea4cc878fe43c3bc9cf1779ac2e5113ba3b1f112939e288a3e02ab093479727b90f454f70ef1b01dcbb1f4492647cef41e02b905c9ae0248a3d461cc25c79a1e95adcef22e3e8aa24f70ee4190723b1f5ca4d5246c244de9a926548e24c87524d594d6522e8133291ad0ce93cd1f8d9cc28e3a0ea6b2443a9231b36a3d4e9520e27a594783a91f4524e84ae63a4889523c418d647a4e2a14d799b50f1223bde65ccb41fc8f30c743cce9a6a1296a1e4ac8f8ec7c3cd2b43e36558731fd0f12e855c881cac8343d1b47cf487a4223d218ec554e47c79906b93c5eea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block498 : Offset 94 0x200c0c 0x12118ce1f1 :=
  checkBlock 8 8 14 0x28a47a3a2a4f788a6451a3af10873e8a123d1b538a72029c94289bbd46f913a0a179c242860684be47992b3c4e97c91f3347d4e4e52d40d1d1372ad0323e9a24e3ae91064ce0e226837ba3a51bc50f08b2372b40d0f479ee2333d3a54e0e9af9fca129d0f8988b9567f43ca377be62aa526e1d4a553a3e4a5ee1264794224d1b292949d7886b212952740d28f849ee93851c1c55c7c8f94a3449cf724d1a4ec4602029d032d46e0ee92745383aa9e068994af108f11f034cd1f42513226f13a8b92a54347c518fe8f46c063a3dc7b9de89c250343c3ddd24b47bbc47ba06e99493a8110774a0287a071d20283a07111d224dee8882869a40bc449946f70ab2051123cfeef84a1e81a962aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block499 : Offset 96 0x1000c0302 0x8063387d :=
  checkBlock 8 8 15 0xfe8ba641f66a4d94e21ca74c9629d1122652e91a342bc4aae4ab94844a1e14e6543cef2ad1a4eac54647c8ba064cd2b40d274d4544792a2555e4dcb927563234cc944c91f4360a45c96a122e6732925211ea349a342451e1ed5e13d35a3d3a49a641e4a33bac64644c9e8fa4aa26992c5058aab44e4a9ad8b14162a4b91525caf81a1e1dc5683c9ac8b47d328f91adc4d9135595e8f849968ef2dc20b278aaacfa1fd2329c89468a31124194e86a1e8d548a5a8d0d12e8d4556223c0d6af47a1e87152578834cc4cb111f3594e3bc9b23d1f29e72a2a1e47e2aa34e90323ea1a1a54c4c132b1436b289c8c58c555b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block500 : Offset 88 0xc030201 0x18063387d00 :=
  checkBlock 8 8 15 0x8929445936559153689b2251aa323ea1ab44494a11252c44d69ea2a29c11b2935c450f14eb70da84a4a1fd0f8aab66215ea71dc9b0a75696e7f15b0f5161b0307708984a82a78fa1a1131f2352d4c494c362247cef08946c45324ec8b2ac1b55647e1b1111124ca58f85cc7e1b1b51831434436229acc48dc5484853a3684a157245a955a22a8d91b22b0f53cac3690d2a54a8a92f1f5bc1447e0a081d9dde95ca53347e2213ab92361a26c4d8ef47d1b1125484a1ab702ebbe1228ca720c9b88887ca509869b6624441761aa719c871564d97c28d0a1ae067f05c956485272ed36128288fa4e6d1568fa362240bbd1213613711435052dcff2b11717d2522e225bc7d2e1365349d2a4ad8fc450315247e3647d215cc15093bc41506968409fc975386d8fc354af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block501 : Offset 83 0x80000180604001 0x300c670fa020 :=
  checkBlock 7 8 15 0x29440ab45293a54932f11325b853612a52752544494ab492a2289a64da474b72572f15a8e9331345cfe2dd1187c0c948a34453a2dd522dd4a25f0f44d1f4cbd48f9310af95a3c89bc4ab97a224ac9fa131f44e3705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block502 : Offset 82 0x300c08003 0x1006018ce1f4040 :=
  checkBlock 8 9 17 0x3d51346421b2f42a3a4a91e0b94265e5d484952651d7a886a5647a160b1b2061fc8520e0aad2364ad1b2560a2368f25606b72422429d5c92e44835c651b4844ba968dc5e1223a6d12b359fe0626a989ad2f4ed2146d1d878389b50f21e8da1a959127f82bcc3c4ef2be128884790a89c6cef13a88bcdea254890fe9152caf0895ca143f9225ba3644bc60b3311b23688a644ad1b3fa5e4aaddea12f21255e63cd110852e9094b4e64ba271b10a8cc34212399c49935a368f08f3f87f43d0a44ae60b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block503 : Offset 82 0x300c08002 0x1006018ce1f4041 :=
  checkBlock 8 8 14 0x2222e61af53c44ce3677894add1b4463e86c148688dd9d0d94c0c16f1d4152a414444957991378a055a10a40cf13cab4788ca8faa51a11e512349101261a78ca50940a0aad2e4db3100fe9b38bcc499e254a8c8594827b094a50a51c6c47d0f4355255972f38284eaa622207114151f20ab922287bd53289079a763a42823cde9582952415253d5134c89d2644be067ac4c4c9730510a47a544da368b9e6a394888a644b26c952e43691e4c89951bd44460a4cbce3e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block504 : Offset 78 0x300c080001 0x6018ce1f40420 :=
  checkBlock 7 8 12 0xa6bc408f99da63292a424ad290428dea35295b1f8895922223a8ca3c9752c7e1af30a58fa3614b1f7983ce3f4148515878971725795b4565e8da6418d5e4588b4d88d295dea38983fa945295e8323d230a232a1a548a346ca40a2992a54b1f057a3d1f9785595eef47e4226d1f51c5622f5024cd699959725688d4d8b92bc88a3cad778ad8992f44c8f222a52a488c3e2b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block505 : Offset 73 0x60181000001 0xc0319c3e808420 :=
  checkBlock 7 8 13 0x8dc250d2a5ea8ba0b4308f82a2e15e3f9728f81cac11181a0a9957936116a326d524155aef088952f50a79b51f03132569525ba370595882a64a9051bc65ea521282ab5df150a32a415c6d94c24990a3548a94cc45ea434a51ec5192b5692e54cbc1de96a1a5e95916b70fa549455288f56c4425ca93b9361dc8f9387784c6e0b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block506 : Offset 73 0x60181000000 0xc0319c3e808421 :=
  checkBlock 8 9 15 0x21e6fa1a2ef308594a6a0d28582a8c4d91a4b946a90851ccfe132f528c86bcc435170547a9492a3623c494da3d936ef0ef4792aaf1ea78add32464978b74aa270909584a043e8835b90940c8344d058d9054bd21889a4205033c53647823cba39c7d2a1053c6369b1ac8f2ac4d956ef3ea654a25e89c0c16cf223d293496e4292a4c85b12b0906d55a368fa32692769952c155a03f9746b28d133692a445133e887a0682a3c889e282bbd5e9911b444ba3aaa4414f522677a8e5e0a92e9474d0fe47c16363d5034b48da130588a951315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block507 : Offset 88 0x8030241 0x8067387d00 :=
  checkBlock 7 8 13 0x1391e641d4681a1441d7241a7421e954294656883a37154866a79c141a64a829078a85cc1cf325d154ec04079a54994184a9f50d83cb50a214f30a1a28f35cc950d4e84ea64406728da8e2af908d9d4834b89b43c2725540c054608bd0d0d4d9fd0743c0da5d55bbd0579886a6c77936a31058f9de770be26d0d214958a9fd5b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block508 : Offset 88 0x808030240 0x8067387d01 :=
  checkBlock 7 10 13 0x1475b15a5c87b454458773b519dc878529f22e6033943d460fe6b0f6770fe454eea356c4c0913fc94f55c9027883e50d3c4de911fc2274f3792550e3f0111697a2f0f518308e2184f1518789ed226f040972a584a0220496a330d4162a4bde27f56884a2e87ae453df24bc64378ff010f1379171de862067f9bc348ba0a14b39214245469786c7de69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block509 : Offset 88 0x10008030240 0x8867387d01 :=
  checkBlock 8 8 17 0x1213fa0a5d44aacaf15e1032ed344aa5cf955a4440cf92068ea664ba73235ca742e5228a93a990ef2b24852a7aa3d1347cf613a12281a2b13ad9ec13a833892e47cad5e2bc1de872e902579ec971164b92a1ad228f55c1c4b9f2090975366f2640ba36d66428f4e87a9fc839ea4b8f549e3f211224ea54489e2939f30555bcc4c849df236a0a89a0f2d0af3d956478da82c8522254f341e12156265eb0778899917074962a2544263e79a5cf9084a0673153f8af07f7ca520de7b5c90e55bbc3ccf97790e3e4fe9b0969464a495f2799213c60e8aa3d3aa30914361278836c24f11d64606b9a8459acaf4ac25053c60e28c409fe2aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block510 : Offset 78 0x200c090001 0x6219ce1f40400 :=
  checkBlock 8 10 15 0x121121aca2b0746d13052cb65e07f9c9729b23d464ba42f315948451ca417c8b47a26246532d11341943154360ef112e57915518f3475153c5298684c82e6429ca949547c7c28e4b158784a92f4d50655a72959e7210d655c7c9089928de3290a189a431583bd423725474f328cb24944ad5f073ccd621d4250d2b08321c91969ea9cc1d1e226914ad0f0a2c1d254aa7a4c88dc1c9cc3d474725a929eb23948a14341ea754ad1e51c9447c6e2af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block511 : Offset 78 0x200c090000 0x6219ce1f40401 :=
  checkBlock 7 9 13 0x52a1483c849714a097acaac47916a548841d1e9112e1755652bcc9990c144b8797993252bd483883c3c2870592a0e9147c24294951064ac6d1e3bc950ce4192aa54c877cdc89a12779f24ac7477a4a97c3d4647c3bd1e8ca1b030ab23e5f0504ca962e8991e435134ad058dbc55a0f99b8ef14af94350f10e21f3d3c94af592a0a8f21e9c9069921a528852648f5780faf5414da8f55c1d1315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block512 : Offset 78 0x18200c080001 0x2019ce1f50000 :=
  checkBlock 7 8 16 0x7cc7443a5e7c94a2ad4707097ce63e7c883cd65254c342ae3e4a452c7e1a80a5e08e8ed725091f529111c4994bd3925ca953cac7b12e54aae0f2111e14f2114ea38f897c7cf986c6c29c4e5437cbbc5594f079982a642a541e3f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block513 : Offset 78 0x10200c080009 0x2099ce1f50000 :=
  checkBlock 7 8 13 0x83a9cb9294ab1e223c9b2662a59052994b2509024c854e373b41c87444c214e77ccc55c7cf79c84cd044cc445293283be50a15688a5e83a04f92644d9de4c91ea58ac3c7c8893e49b45453c442ac875794f074087f29c8f468475deaf2e48729d3301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block514 : Offset 78 0x10200c080001 0x2099ce1f50008 :=
  checkBlock 8 9 14 0x2575f46c8b2bd330f944d115791b53ca44592eab0ef47d133de02259133bc77abcf7295061d4a52ac7785f3a899a34b93bd0635a1cc18284c27ca235b948888f47521d56af839ec267399a89794a2a0835797252c4d0d7c935294f925e4ae264aca60e21c21d5e5c94f0f29622850797c91a3a8af9e5290fef9358839f2838d877a5624297c1e52750145262e9ae561d47b8dbe55e10f4764a8688788c8c95a370711b4aa7a88be5724bd1d0ea90a5e8ac3c22b5f97c1cf94454a8f15e3f88722283abdde4b86b4844863678abc78ae51e23cef2aca71f252cf747e2b1110e55a2653a3f0712144d5e41d72549660206b5792e7d2027797252a3c428fe13d97a04788e68f369524b94aa73a80ef8ac453d97a3cf71fca90894392e25cf947ae435a3647a9d0699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block515 : Offset 78 0x10200c080010 0x2019ce1f50001 :=
  checkBlock 8 9 15 0x54cef1468791621a82bce5a1fe12852a43791e485093aa3a930a34d8a3479133a51128d0a78874a3cef28c954094d4ec753082699c95102853c5324ec1fd1e8987f8d9460fe5d3a4a386a1416f4d899d251bc428e9aa944847e9ae911b4851e4ce0e3e5d27511e4d91b4295278a6527151de4795e4b84a91eb78a84cae4e92bc48e3686a5c3f84f4187f8792e2a643dde9b9fde7091f25b93220d112371d74c54da4151309684a5c41a3b15788749f278c5444e9a28f4d3e67a74c241fe7278c3505027c26367791120a3c5d31b998a6a232f44c7cba62a830ea9791f454ef8991b4260b0f12f8793d23705969d21b49dc3c8da6f3341e12f342a9c8982de128987f86ce5053a878a9c455d282a232f2dd134181171329d6e97c341465b9dae61ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block516 : Offset 74 0x10200c0800001 0x2019ce1f500110 :=
  checkBlock 8 8 15 0x20a1749941d4ef33dd13026e3eb923e82579f20d6f92249953c3c11a97406524050f8e8499ee80c942795e55a660a4049e9078097274c743ea3a80c14f32102dc23d2ea1929b6527c9060bf353e489bdd1f8789dc3d1b48425df33325a77ca5e612e8d0da96a7b2980c243a8a0a52959b48324a83c053220c4788dba55e5b9572b06d92c050f7c883a5249174f9046e7a6d3a90651a6412683579323a9421f24091e611e54e55ba63b15014465949434d3a4711f4ea1127b1eee94687996f2d46ca73dc4763e3e8e6559c48511d8fba60a0ef3b90e57a4c194daa72ad32a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block517 : Offset 70 0x10200c08000001 0x2019ce1f5001110 :=
  checkBlock 8 8 17 0x1075349736c05112dc852424a50a0404f26b918fe4492e479d483202b778a9c0eb092650f53842a1278926a7518e655916a110a213013dcf1214484f2974d8970f3424f288c055611e79083a3e0286896972464ad13839e64ba154eb91d2518ab2e487adc8321c791465ba260213c792140bf0583906b73a4a34990f0f645a0ca37b8749333b20e799325b90f2b21a8993220e4f4c51f5b878cf51f3cc997490f51c6d4ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block518 : Offset 70 0x10200c08000000 0x2019ce1f5001111 :=
  checkBlock 8 8 14 0x484579261ad6e12e7c99cf3152024055ef13dc9083aa24932de2aa104146f8396e75808897baa43a87710f8a9ee835b89c96c973a48310f4152947e5af35387b0a39c90f28e2ab7146f714628e7a16f7c9d49936879a2a8121c879d61aa75081eeb746cf33a9472909328873224da24c8943cf71a43dde2949d61b0512d20d4e991f55226c87932a325ca91054b63e999469314647d0f4dbdc7c94679836a7a4c9d4f38f80d70f969e32b0a31da0b1b4788da224b9ee83a0c7cc3c87a0ef386a9d7285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block519 : Offset 86 0x101000200c0801 0x2119ce1f500 :=
  checkBlock 8 8 15 0x14f53ba5314048b9527ba031f22281bbc8d95707156479e22ac8f7780b236a6cfe47aad298883faacf14a5d283d8c8394e89a3e4651107d28a223aba4424da2490a692568d93645a64174fe794784d9fc4aa8c2e87f349624c9b41752726622795583eba429ca23a9e4748faa913f3f9074996e49d4a99789ef4d20e7b936898175d3132270724e89c7e3605f5894e771fd56126e924eef404b710a89a37073dde25b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block520 : Offset 86 0x1000200c0801 0x1002119ce1f500 :=
  checkBlock 8 8 15 0x4050724e81a948d90d3bca7a1b0794853c348f94e1e66b4ac8b58c1d31748949ee612627ba3488a0eb127a308490d33144562a55c8434af3f23cab404819ee7b10f2dd4e42c1c539eea548cb425a26e1a5b972617b846d371f09b8f9ef0d0774d8b645cc4ef050e5a8d9de3e819de7b2528dc1d261267b9230d10f4aeca7b84dbdd298688d1e5733129a0ea959731f4a6370753aa4206a723e2dd72f744e621849146c2acc246d5e0fe47985034897242a9c185728fac405946a9c1da6d0a41bdd4b0923646cef11d2f9333116e89a361e6318394f2454b3326283ca54e45d2d4944ce268bc1e020ff0d131a1852c249992a52a7405eef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block521 : Offset 86 0x10000200c0801 0x12119ce1f500 :=
  checkBlock 8 8 15 0x424152758dc5445946b123655a9c1d63a52896a15194e509589133a41fd0a4eac652226b743d23232749420539d4d685a0a9422c9d928fe1dcb78988553ac62b0310288881948912a487a57070749fd0f8492d8fa954e0ee52a8c8d07f43d4a94c249d58bcc246758e814e49042dc49397a768ba0f0930d362af113526a5b9d6268fa4a287351e32544646212b12a62b010a9889e222224d6294a14f12a442a4a25a852849b589b66221ea92444dde68b90680a049d0759f887c26632925a9c953113d8e94644d4b740ca424cb74593b44ca11b49d40d36b18a89328c16d372dd1651a228bc4c3cd1649a0c4ec753cc83458b9464f13fa6c78a2a21e8d07f979e69b4286b48a9d4af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block522 : Offset 86 0x100004200c0801 0x112119ce1f500 :=
  checkBlock 6 8 11 0x7ba27090f79789383a369193a81022d239bba50184c74539d297a0244c53937297ba3a991ee3dd1384854cfef74c9428ea82a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block523 : Offset 86 0x100000200c0801 0x112159ce1f500 :=
  checkBlock 8 8 15 0x4794258a9489ca40d2792c66e83c451d2229492940bdc23e0651a6604d9a69aa522f118f89cca51749a2652d3344d4e47c4590a49a8562ef14e14d8ec7cb14d51799a264bd1d558949ec8b0a9a2a672b14a8ec6c4795614b3528b1d28e36a70572051622cab51a36b183832d34a2a14612a42a68a84c44949564094a1565f88a9c408ca55ac4589659482ae6e8f26cef4ae227f8189909989ca49b051ca6265ba6e8129deee91459ca0e84a228e849c44b12648122683aac4ca2289a0e9d3e89322c3c8b188a0e811464d8993f94eab0589df39445468e9524ca0e53a763e0a6c7d2788a3a792229ca3211d889de794e5333d07988a3aa341d1f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block524 : Offset 86 0x200c0801 0x1112119ce1f500 :=
  checkBlock 8 8 16 0x1074c91e9125a489722c529446462c49983a747b942329011229c8f742ca51a0aa429563dd1b291762210b233bc4a8792848b7ba466d2b655a370758842a26819119ea9c10b4d5cbdc429de45ac54b0909b24d2323ca1123359ef091223f8262a349a27073dcb23dd2384a3652282949ef0324701094bce5f074c81d5ef4d52bc43bc40e530748c1854b3a4af40d3948d4a83a9e124e889891a6292cf5135394b03788a9184a19e677a4af12f3030f14b4914d686296f140e4a88c8c13a9530a2650d232a61281c1e031d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block525 : Offset 82 0x120000200c08001 0x2119ce1f5010 :=
  checkBlock 5 8 8 0x4bd234ed1327297bdc478a955c1444d6e4ae22f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block526 : Offset 82 0x1100000200c08001 0x202119ce1f5010 :=
  checkBlock 6 8 13 0x445df091def908e39a044da3e1f5e29920c518f94e50347a2220ee928c3a5f3370f941656839471b3689b549093e5e2930c288840cb56e1b53220a83899889b4f174a9c9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block527 : Offset 82 0x100000200c08001 0x10202119ce1f5010 :=
  checkBlock 8 10 17 0x103978b13de6e9b1d29094655c1c3a69a7c93313097c0d1fa6a6a7b94d2668dc1cf77891b7c83e67b37484779ee81a0f4d7488395b44ca7a09ef0d0f726b074861ae91d2f99c9d444df28293d415323e449c151e10a2151e449524da4c6b12eb1485d210782a0688c850d035abd124d836a150d47a4c3e50536a42b11e27490a4785f1f29b899111e28b9f288ba5de7f3394d3c41128c9d34d81889c6d0729a8391ee978c3424c891fcab23d3d215d25b847add0790a3705089c349d8d94549d172368bc347d74be4eb2b058a2c9d83a2e9da224253720b078d9113dc459df0907d4f49d4cbe68e1f50d276f71d29e9ee89be5119c88f1d222ee92dc97074448d825c1d1b49c8f127a6ba5e30516e82a223bc3aa2f0d74be65683 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block528 : Offset 82 0x1000200c08001 0x1002119ce1f5010 :=
  checkBlock 8 9 14 0x3e4b92243be2e45e3a46d112de1e11e4d9c4892364da149779c2479a3a184892bc978483f984184d68f0c24b8feab4890f23c22612b94284723442d3c8978ccc5c841ae6120b7879470d3bc735487d3a48910ab999ac4ac91b5c9e6132a72c6421465d1cd252dc8b08955a7613e365bc3e1224ca32dc9722677ac5521171ac4b04f1b079bbce68b8feaba8871434eaa71164781cd4f1b2a447aae5a2a61a8948c7c24b0f2e4f110a54a064257278bcd362dc4be770f0434f1add4d03359034dbcd4ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block529 : Offset 82 0x200c08001 0x1012119ce1f5010 :=
  checkBlock 8 9 14 0xeb5b77c2428c20cef3f95f137ca7413389a74e97c9033bcb7232778408e6ef22e979ebcc56cfe4887377a3691ba5078490978a9c2dce97c87f43c2746120cfe5ca6de6548b7444e943c5b9d2f91d240c830ba3889b749b4978483a502479067f43d0a1c45d242879ad3af35389cc252122e9786d8d9534fd1d22e1e2a5072e52b2a695a72a7054a352d3a4da83d14564a93a4daafa333b90bce3e4bcb71d33b10a909525b94608945a6cb70e29aa9a0fea75b9d5e208b89add1141ce444d068f83f45c75538a75b9469113629c8b47d6e8bc3c28e3e40c36c7c8fa5c4de124091922d034e9e27f4d88ba1e819ac0f1a797d438b94f1fe069b53bcdef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block530 : Offset 74 0x1000200c0820001 0x2119ce1f501100 :=
  checkBlock 6 8 13 0x1d298a571513242aa491129498fe899628f82ea8a8ac7ccb1b0f21ac0db1595a0680a4c7f5792e1ac851fc9153a3c548998f811f2ecb69aa92660242521589eeb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block531 : Offset 74 0x1000200c0800001 0x2119ce1f521100 :=
  checkBlock 8 8 16 0x1b48d404af11a5590aa707f579564790f4cc35ae455a3c7f809ee3a48aa3c74aad4e0d6439723fc043cc91478ca44a0241c894248f55a9eb25d0758e8e93ce5a494e9ac8af28c7f8d853952588fa8508ecec79c6d4ee91ece63cc87a0e8ac6ca302ec1d223c9ad1e3cca323d726f054bcd2b538a980a2a7b8185125c9525d2c67a4547b94e692a4404b94795246d463e5093dde65d2c441d093e61e10e83a9de685048aaca71fe3e58a2ae9968558ea13383c852d798ff012c4f73e844c7c5ca0f013dc1d2f353c24b1051c7d127b96253aa51b35152389d210ab111583abc3a4daa9047c54b126d0a909323c9532b41847a1251847cad07426364cabc51ae474946a98e81ccb9908959cc3dae5528ac1e0293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block532 : Offset 74 0x1000200c0800000 0x2119ce1f501101 :=
  checkBlock 8 9 13 0x565012441566d90a0e42a2278a9c3dce647847c04f778adc809ee113012448525c2f92ef74d81e711909e4448f641d22968449e4971fde288c05561e6850788f4b73ca24910917890b070711bd1e3cc913dc9b429329753ae40df013a8ef43d110799dd565b9471f3dd123a442ae4ef0889ee02489d27710a7b9d2834984c8e94061a5ccec20c8725d72789071bc6325c8321e1b2b0b283a3e748979b4a343c74c7e1b1b53aa4868975c8552ac0a6c7de711558b711f3be9af35ca1e799083bc9788bcc738491141c1f5131b23e3e9067314516d215ba1e7494621f313a54f0d0ee2faad52b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block533 : Offset 82 0x200c08000 0x12119ce1f5011 :=
  checkBlock 8 9 16 0x22688a4a107111ec21e7d58a43074c8991d5071074cabd1e07d1a91383a22814743e94e9906d4dac48f51847a0241cfa99475e210a518af2c4a32969ebbe229c9f43bc43a9c9b51a8428d0f4ee7a28b4b0f71146c7f43ca357a3df20f741857c0cf747e024a51f839ec7b9f23e409b53c4cb18d9fe56236f93dd074190787a144847644494c1d153e4d62528ca36753e55e10e97a43293c50147d728f036a9e1e5ca2278a0e2730f41d157c844a04f92bc8f234f111e91c445891a44c9602a307f3592e21c974d9520ea7c93f7b9469b10f10af74da1c4d9069726a88a021d50f8fa3d723e48708342a42975892d40cf13dcb924426dee47a5c359562ad2b8fc1c1434dc3d2b9ea02789ee55a36f953bce1a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block534 : Offset 94 0x30200c05 0x20188e1f8 :=
  checkBlock 7 8 14 0x1e27b4f94628c84a02b735c7c488404813d87b878fe7742d462849928cf15b8a109d3d9dd3f1307b5293b5190b3c4aea244ae2a8594a9d4153e2763dc244fc7d2743c82cad0b5ba3c4c8974091e25d212730f13f0b4544cc053a0679cc24994149d047cd7234cc05e2b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block535 : Offset 94 0x30200c04 0x20188e1f9 :=
  checkBlock 8 8 17 0xa324c42e628f9d2a70b752bc447e0a89a022ce22b90ea05b5994f092e60a549114c85c947054a96a1069f1393a6a68114eb95283fa0c74a9c10eb313ea7a99264a9464256a8108727c9524d0a50946f112a1e282a1532214a321c9329d4ab92ecf442a1e216a7122b78283a922a7172809e2b310e954c88f10921495a1e8f5c847d1de2b724c879e24844cc150f95a9d4a6d0b721d3788847d0f3ba8c44d1f43d0135a1616d1eb72268791e4c69a1074522622b34c84252ef14dc4ee1295a1e51a2285a6e8f529f41522ce169f88837c2d131d49311f89c849e8fa49c544f89f404a21ac7b0df0b32c45324d43fa3f2125617e4254c3c499470b1331521627d52538834c8835cc454a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block536 : Offset 94 0x410200c05 0x22188e1f8 :=
  checkBlock 7 8 15 0x24e5a89520ce69f28c08990a1e8a92ab74c96a4f80f5226b51a3c47c6f28cb712a5191d5b9fd323abc43e52221e8ad5499a4e90994b524a47d2790a1f0544aac227352c9591cc5aa1d152451221d0b1bc48cee85a8d1d244b34c85ac55f29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block537 : Offset 94 0x410200c04 0x22188e1f9 :=
  checkBlock 8 10 16 0x3c4795489d5c9d44f93a5c9350933cad49d5594d112549f51d3483ccf5133ac4417511538a95b93e126a728cb722420d072a48f5b92eb94a95613e8f10facaac4b4bab92256b0508aa3cdf538b52cc950ea8f0ea599169d4f882a4489853ae48f828fa850d614e3d478fa955b8127369e63a968fab510e539665a4ea51a74b955be4538e61a492c15e25544454e4b926873c437d11a69f31312d2ec157206d47836a3ce6a728cb703b9ae4e09b057891f1063b9463f9ad6e47ae52a0ef78a8c448eab311eb711d3b94d5ba420598991d2de3e7c9dcfe4f5be8791e778591d50f2a51388aacfa1565c94e59d541b60e91972899532d24643a3e8987d51bc45f45d32c44174ca0bb3d0de5c9223e926a396be53a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block538 : Offset 83 0x4008100602001 0x310c470fc000 :=
  checkBlock 8 8 16 0x1132e4ba36c4427b1b79848d1cf343c78ae56e4384091e78cf40f4d23c6132d2a53f0511b25a88ae4ba788914450f21cda990e91268128e3a23ca946c8ea564fbc60a1e623cf143cf4a34ca548a93927d1f3ccb94082b28744cba9f88887aacb913d4b63e83c6e0ab51152e612499e68d91b09f8da4c5c8ab2e6b211f1d93f1b499767a49498bcc914fd1143c9889b97248d1cf3a6a1e20d0f3ce7b093c4da0e95096a82c6c8b15640a6e47c552b0da9caae959325c93e99a6af18e91d20cf313e83a7e87cc40e7052547a20c9136a3c27d0f8295679a129c90f5c9331f96a948f9d2478e9245564552d3c4f31d4479e31d237114c844cd68fa643586b47ae4acba54a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block539 : Offset 83 0x4008100602040 0x310c470fc001 :=
  checkBlock 6 8 11 0x8f0fa992f4a12e4a911e27cb713f135e972ab1425492244cfa5a823d16488fa438e6ab5ea24127359bd325e8e92253e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block540 : Offset 83 0x4008100602000 0x310c470fc041 :=
  checkBlock 8 8 17 0x22d4a4c9bcbd19d1308dc74fe4492679c1c05093e7e9d4383ea648a9e2a52e4fe87a0c8e87f5284a8cf6f1f57a8f08b4ae26499227989123e78a2a88973073cc2442cd7e0e7985f44e3e6b3fa1e0b93ac7449884c14ea6d11243922b513217d0e07f3c4eaa5225d2519f43c84e5025297c272812f94a3e9d4899ea0a51af51eab0f14483fa1ea127428c9d24d27528a54747f3ce564550949e26e94188e9469322444af49e94a519d24aa751e9f142928f14a8a3295722e4a30a54fba453cd69ba0a5ccad0616a5ec7c1d4835293e49a3a9592b4b51543c9f4c952951254593e5c8b995c141d54a82836bc52b4550f8eba51e244b3c7c78a7e262ac2e68e8fa7f0512a82c6c418eb153a51322651bc60eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block541 : Offset 94 0x100010200c05 0x862188e1f8 :=
  checkBlock 7 8 13 0x9f1e24f96a5591f4703aa3c8722d56519328112a789029e8c24f88b21ca11c48f558b51067d23d46a523e4e4994260e20c4a9331f2849c9325a9f626b713e4ba362564f8ec3c96a509f5568914a12a9f2aca29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block542 : Offset 94 0x1100010200c04 0x862188e1f9 :=
  checkBlock 7 8 14 0xb51d4518f174a927c9065594247a9446ca322d4a5a96e43c52a564cc1c1dc8ba58b313559f41463b3a49520e3625f1b3c6568f83b94252aac6b4fc8f4ad1b83a4c4c8a6ccdf251a1e05d888c33746d0f25688932ab3c54a1a5390a189be56aa7121296724b4a33c53228452c84f125552091d253f4ae5a8107aa53c5d209b8b3a4a568174cb447a5eb50ea308ba3ea85f29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block543 : Offset 94 0x100050200c04 0x100862188e1f9 :=
  checkBlock 7 8 12 0x4fbbd132ac255465d10f4ad4a1071343d6e44d0f2dd567d23695a4c4f895a5428c4ca38d84a94a8123cab9e91b0e98d9569f4bca313b28c873a4aba9c3e5aa71665092628f3324d454ac55a84ea0d6a728ce9284b324d060b54a9468f2cc5a94643ba53e27a7d29c969469f07d8996677a2253aac5393e77a961e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block544 : Offset 94 0x100010200c04 0x100866188e1f9 :=
  checkBlock 8 9 17 0x2dd233ece4f1039a54ab2e81ae8e9cc1d0f3e93908310647accfa459570f4ed041d339524fa3a54e9183f9d49daa677a0c3a4f1539de47a7e1220e7d13b3924e9e87f2761e99a0a940879cad5460e67913353974b7179424bab50236832ea64815395247a967a0ea87a0e47adc8711e8da1e0992e9d50f77aac0ea9722c7f43cb51e4a32a556a6a245b81ccd63f91e7521c795596a51a4cfa126598fb3915689051a0cfa49a6491a56156a143aa53b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block545 : Offset 83 0x1000008100602001 0x84310c470fc000 :=
  checkBlock 8 8 16 0xa8cb45b8f279a1e4fc440e71b2e5e63a4b94252225a78ae4a95b8b71d31b43c8f16e47a372d3c53f050e61d49f89a6496a3a8488f0378ad0923cea8e9cc3a4793c6369f1128493e48ade0a4749f4b5329513e87844cba9f8882047955a5af30ab2e9125c9028ea4484822c82732add29f82ad4889027492f475115589f2830743c39c45329d28e41522445e64450510527e2298c6c414954893f09a693104fd36770948484874c3d134450927eb25f4bc4c91b82827ceb1b23cdf84a4e7a3c46d10ab94e4a692255c249996843cf3309566927e991e2e94ac95ae63a0ea87a264b522990965bcea79ae490ba53aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block546 : Offset 78 0x2000010200c040001 0x10862188e1f80020 :=
  checkBlock 7 8 13 0x52c85352f46f94a911e2295334b8972ba775589937c2aceef159c745584f25cf67492751a3652a7c486768d9664851d2a4e9294994f85e93339474a937ce9295570f0a38e91d5594f1cd3223cb95292128cb32557b0712e598b93a825a4ea379899c4cef41c9e902891133aaa55613f210732887527e2741554ae92744e42929953311 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block547 : Offset 78 0x2000010200c040000 0x10862188e1f80021 :=
  checkBlock 8 8 13 0x21e839f49f06b5b8f343c79ad5571110a254a95b96a245570516e4b93e2a9724a883d05113ea644c93e4a9099b92e1133592ab727e3611b92c845f3bc97c1d1324e87a3613e4b2445d4d4b790c14a396e4085ba449f82c2556bd0b55c84c8eb3717d252e4ee2ac9f2e4a3478a696a4f94711848b5294ab16eb91724f8e605d4f6369f5a9567712b36a3a8f828b5254a31f4f32e44c8993cd4a2e491254f382cb44b5565ca569fc760e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block548 : Offset 83 0x400000008100602001 0x1084310c470fc000 :=
  checkBlock 8 8 15 0x7997c82a2279b7c44d027891e46d1382a7c1aca189a64798f3438f924c814f89f4ca549f9be479393e421d12478f248b7d560a12ec4447c142ccba166812ae3af94fad45490f41c44c446f92e74a2243be55637c958d69da3647ae4478853c4d6874ca7488a464452327e1274849893799ac8dba4559165d9e8913cc929e6958c3051be30c440b93ab7c618891184d350f0479728537cab8788da049337c6faacb979cf4da2123c60b310f32460a89a4683a1e6b0d6244da8f9688f2e44f4b979c146fc3d138e913089a22811b50f4c9724590f46d137c9ac83ba53aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block549 : Offset 83 0x8100602001 0x401084310c470fc000 :=
  checkBlock 7 8 14 0xdf48d2f3bc1e499bb8aea432b3bce71b09f89978a5f2b4ee3677c140be39c4413c9f9b89577a95058dc2429506274ab1325593a7527d422d45ba7d671311e79a369d91337d561169d1beab4384723c0df2b598d647adcb52ad721534093a8b46d1309d43a2739045933534086d478e94e81b50ea7a376723c475ca268511e4f9064588b55b7d4b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block550 : Offset 83 0x8100602000 0x1084310c470fc001 :=
  checkBlock 7 8 14 0x10677a9426b3977a8cb3097a5c914acbe3b85e94af1244feab08e93277c6caba18939be8ea44f959a7c3b94a478fe4acef22c21d2777a8c1ec87a18bf132553e07a54c4d5606b3d9be92c4ca31229f23ce959c3c44c8728d32132a32ad4a0974493259c857a1beab4944ca363cd0f55cb5f3072422acb3358a52a4a1224b32ac9f8988f27d4627279a5c7723d0f4ac45a7c25e7997e0e89aad0f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block551 : Offset 82 0x1000200c04013 0x21188e1f8000 :=
  checkBlock 7 8 14 0xab4792e614447b90347849916479b51555835c4e37190f73a8ab0751ca3d034467a50d3b2164f50b55a2b4f8c93b27c811e249a2c8da765593e12240b7d175310285c5e3e20c8f77835bc50b2ae2709040c268aa088fa3cab3c6a237d1d11d7888b23c93475bf1f42cea277331fd0f8a89da2c479b4851fc8aa06819eba47b82fa4d13429331fd2eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block552 : Offset 82 0x1001000200c04003 0x21188e1f8010 :=
  checkBlock 7 8 12 0x27e879be754ac8fa0e95a368c9d30b236959f31500f46a69ac90347d19848b0c552544d5141d197c9841b4974ac8b4091e22ee94ad138d8f324b0920684a2a439bef9102e90fe85a9a6fa65573d1020e68f21cea40e7ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block553 : Offset 82 0x1000200c04003 0x100021188e1f8010 :=
  checkBlock 8 8 15 0x1134ac849d279922ab04c96a4f3aae44be3e929f2958c28991f3dcf3466123a4f14443a6d2888c3094ac4ade28d91e8311944cea81a56912628da12749e2f3a69b48f8738d898c2d02264935581d4d6851023fa5d090f342932935c822c933a8e63f87f4caac2569320d0a3f8851fd32b92e9093a42628784a8a811ee16f99c261e9591f4ac42c3e8a8f23e40e2679824c9e81d1d0f3ce1295c6c2665640cdf47e1e265093e5e6ab36cf430a4a2449ea2289a2a1750648cac81881a3c812ac7f9ea2b0f0ab3c662f34c847cf51550df210b268ba9f0852b69da3cab9ec3c913ce1209a0d639a146f23e7a439072b27a47c3d732d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block554 : Offset 82 0x200c04003 0x121188e1f8000 :=
  checkBlock 8 8 16 0x1132233d1d417284926f7a692af1206222ef40c852067a3bd077c823e7a7527c4fbdd032448723696a76849eef90779f33b4eba64ab511baba1697a3227685a6e0eaab50cf5e68fa0e1568da6f0b51c0e68b88b43ca155c267a0e73d2761683a3ef374821f19309be95a1d2f44ce920643dd2544bac0d335163250a133d7c895a1d13117309174ccb98fc250312b4aa2655dd30b78c74558f73bcab23d3514b399568da07112067a26683968953dd0356a3a44cad4748e875215131c48156c24997882d5ef3b3bcf1069569e30923624c8556cd447c8b90f074f4971d7484d03b9da749789547a1235cb49305d2865e88a3647a5a4f5d289c75f315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block555 : Offset 82 0x20200c04001 0x21188e1f8002 :=
  checkBlock 8 8 15 0x733aa7c399e2b72740bd7893a56c55112e42b5e21fd7248c152e4ac95c151143d095b9034ac95a1e5cadca3899ac28d72425e20e93e53e81c4c5b9260df3e92c9d49c9f788979be972ddf32b8a89f2e44f572b782a0c84881ba5092e42873b49d0384ab41693da167540e12bd9287890693a7c789331f40c49dd249df32b8a90327c24e6badc6424d3f1f42c4184655a78985151d53e1193e4db4545461234b95bcae0a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block556 : Offset 78 0x200c040011 0x23188e1f80020 :=
  checkBlock 7 8 12 0x13b41a4ebd11147c74b3a264ac438329fd464bc4cef3e843c9d454751f1507ca0e5a1f4a1c4c8f11e89a3f0b40e3a3e50711d7ca0ea38abc43e443cfb073c427c93419568c91e13e8323de30b8e94d1470743cef059257193e9268b824d3e8f5abe62ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block557 : Offset 78 0x8000200c040010 0x23188e1f80021 :=
  checkBlock 8 8 17 0x1e67895744d254552143dd2830ad82a3c414be6fa1e8f8f122a8eba43390992a0e5a8e25cc151eab20622b1378878c7525748f12e4ab2568f82adc0e68315651c1c4d54715495d244c5ca370723c20e4192c7523d725a9d289adc22a5f5690747aac9f8284391e47c56c4c8f5193f2d1d29592b988a323e1215aa327cdf2de271505b974f383915146ad13f2b89c14519d22dd1e4648aba4992e65627eb711ea327e3e0873109f21946e9284aec7e271d789fc9387492af1419562124ad038ebc4a9927484a34f8e9455212d41b4a92e69e5a8feab95c151e0b94549520e0a88cc4478234beab23dd288c760e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block558 : Offset 78 0x200c040010 0x823188e1f80021 :=
  checkBlock 8 9 14 0xad15a12e3ae944456a3a25e4fc7d1741c51ca6ab57b137888da0c6725c4a9564792ead22645906446369f77c250f0f14191e4c48f1064faf4ad8c84b9564fc4c4f897c7c8f56a2241bbe123c48b1748ea54ab1564f88151ab48f74c141471b4184450655c7656849de2f478a367796e4589921d461df35559f626f91d222f1d2d612888938b94b96a399ac0da8e8e275558f14851b05f95c9c674fa3e0a15b0507492a9f8da0d0305692a38c7e0a7ca068f0fa828e94151156935849038ec1e2a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block559 : Offset 82 0x1000200c04410 0x21188e1f8001 :=
  checkBlock 7 9 14 0x95bdc10a489ad0746e3e03d9464b1f23c8151835a367ba1285c7c3aa3c35847c7c4cc8f8cbdd039589123f094fd0728e174f53a4c49d2b3c5034794648887a4e8d0f146a5c444ea48a3e020f350cb546c7f28cef1f07f2fc1c1fd0211f4056a4542c7f3a9468f498813c440a4c9125d4eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block560 : Offset 82 0x1000200c04400 0x21188e1f8011 :=
  checkBlock 8 9 16 0x2e9ae020bb0143cf3449ee0ef1f23d26a313b44cfe47907404930933bc7cf751841c048923e933dc8f54adc8fa02449e620684a4b3d4041752244cb48f0959d45f1ccf941d0280a4a48c754e112225273d04ad013990281a44bb2d23c4783548883a05271d55ad423cc6498f647c3f9128f1e64787f858ee6b019e3e7b20d122367720c8f49aa56e5a8a91cc971e254bcc7f20e4ad1d09e6b1fc45e3a095e6770811a4f1338b63f9528f8fa4c5481265b1fd6f1f358a68788e96a94a12819d4a947c2c21eef3591d3bc928ea8783996d2143c7f5b9ac498ea4496a778f82deb2888d2790f23f8895a9d51f0155816f1f44d2e8785ac7d0f55c041a49990a1215239c853343c3b91eb58088f7b9d44c9064b93323e93a0f210ae83ad60241c88a5e83aa49987a25668d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block561 : Offset 82 0x200c04400 0x121188e1f8001 :=
  checkBlock 8 9 15 0x245ee3aa343a893c45564ed2b41cab46c04f10d61d49549824c8f3abc43a92651c05571d11f4992524b2920f1d14eef3cd564742b63a751112b52108f1fd1f4852648c74eaab01d4d6411ec8944cf73b91e07f899449991236a0f2910e89c4447c484727510e519a92788c943b91e8fa2612c88cf513484ea23d1137cfe21681a0e8f49c75568d8087ba4449d1e46ca33dd4e9311a47491538910ea889228d29c9328d1380aadf2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block562 : Offset 82 0x4000200c05000 0x21188e1f8401 :=
  checkBlock 8 8 16 0x9192902ab23c27c47a8eab48c143be3613e951ae3e1d44192a5096a9f8990e5195a07892d429728c28d167792eab23cfa1cd032d5131509f28e3209f4396e7528d1e448495564fc14a38f827d393fbc62610e8f414f159c2c518245663b9cd3e5682cd2e5195cb52549f0474eb1f4f9ce522b4b501ca54ad216164588744a7c49cd6a34788fa7cb303fa541ae0f153ea8de24d45991f252d42363e2f9de097b1cd4b31750e47a24ad07f518ba23446ad56e479f442c5991e872de4a0d6871747d07d9ac4d6a51a4557010b728c788913ba7e264948790392c044fcdd1f47825e966b0911cc94adcf121d425191e10e75134894f9ec5685f2932513739c4cf14fc2d66f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block563 : Offset 82 0x4000200c04000 0x21188e1f9401 :=
  checkBlock 8 8 18 0x16c8f3a90250cf34387491e730e92e902914fa9ca31ee44adc3592522566122b37b9262a459a7c952463e77a3440446a165991eab204404ea23e2a41a4e3a20a081538fe495be8992e93c14a355ca501041a4e521572580a35224fab4a78474da753e495478829d5018f90747c819f23ce0a74a9d6e4696614f0544c404da891660ce51252892ce028d5583b9427f08fc14e92551e931d24541750a40c15499e8ab5265a495018ea9d3e0f340526a3226126815191eb70484eb0147e3a7c8ef3e513225013a62aab3e8749ee8d1f244cb48592180a3f1d1251c881c74ea5688f23b1f0ad53c4e5244c152228c475074c4e94054e9308d478ca409de3f8509d28aa3a5d23d4e9f20e4f49120e82a4b29539138581747d9aa3602174b32727d225018aaad0eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block564 : Offset 72 0x400080301000001 0x108462387e100400 :=
  checkBlock 8 8 14 0x94accb51465996a2b557010b702faae0274accef4692a750b74a89f2551b2d43bd2e4393e11f2badd3547aad7a890b506b2b902559bead2263e930b52ae0e0d63b902ad8f88f2cc4a9d61623e7323c47adca30df40d56ad050d265bc1d2b47d0394ad54e12b594b5191272d63e53a0e42dbe47d2b14e5bacce729051af4a7264ad378a75ba3c50c25acc8f5a8b75e92d56aae031d08daad7a27cad28c2f5124695aab8588e84fc75024b556b528cad5381353bcb6868790f59a3e0e68d2d5bf2925a87aae0313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block565 : Offset 72 0x80301000001 0x148462387e100400 :=
  checkBlock 7 9 14 0x49452cb794812d3a35d664a4854b3dc6b2972d11f359063e93a8d16e55ad66a12728e52113294e846ad4ad55cd626bd1265aa324c84ca328f1465aaac9d24a11e4ea54b54968e5bca57b1d02853b29113949be39a06a70ab24c9d438b74aa27018e89d1165596e8dc9494891d2d3b131278ca4a1194aa4aa328652918a344e031d5ebe44e81571392a3427cab4e92653be56ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block566 : Offset 72 0x20000080301000000 0x108462387e100401 :=
  checkBlock 8 9 14 0x10f3bcb325c7f03f9adf27488f9ac9740aac40474a0281aae3aad2dc13a88c044460212df27f558f903ca34891d557013dd6eb50559fe2a47437dee097472ac8b264ff15788b315af112e11b3511ab55b8baab80af41ad4e5492e3a4a94f942474a2a1e518f680be44bc777ca0e74a05561e26f850e1e3f93eab28cb380a360a0e94a4ba4687cba5014ea7c03c9761e2b2818e9d2a78284fa7436a9d117c90517507077359664487f3ecd51180aad6a42c1ef254e8f74750f91be427c9d8a96682bc41ec1ed43af9fd56519662761e9189ace44ba0a3f91226b5d4e957430e655912b34fc057a87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block567 : Offset 72 0x80301000000 0x2108462387e100401 :=
  checkBlock 7 9 14 0x14ef9075549327cc047cba4252819be4f90227d1e78a9d2b050f24692a08149c1c9f2cd3d4948d9488d5241c93b2980820aab408f31470749ca42ae5e6fc5420aa72cce61ad1e29d3a2cc9a8a779c444794e9355c05f2b5091a75f283a0a07f55c1c55a3c2ad1a4cace02bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block568 : Offset 88 0x9030041 0x8062387f00 :=
  checkBlock 8 8 15 0x92a1a4b21a834fbe410159907154e901559f221a8aa742370992a2a86a5d0b07044d3a5cc3d364f96621a5c8af42a0c89a0f0f226598fa55a7df226cb30faab2e44d90a419669a9722331583a750d80a8c4054612d359170140d0d4b82ce528695701025caeb394bde12ad055c1e2a13a4bc54ad5984f973134ac4acad45a96b37b84b94655c1c2262a83946b37cb7c4360e22c952d4df5589547c4ad037ca62449fd3641c2435986c7cdf4b93ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block569 : Offset 88 0x100008030041 0x8063387f00 :=
  checkBlock 8 8 16 0x368fe9721a21af94187d77a7c4052f0713e1fcef2e47322d0d48cb527c4aa4a5a9125d4dbcc5992e8aa162cdf25c89721c9b7792546c57be4ef09b9795e46dde5cce5062729b0ef9399c77927828af42cef42a0e1e1063ba14ef2ad1b1de22af98da0a7d4f846cd41f62ab51665c95e418fa850b92bcef4296a4dc945597307808ef2e47c9728696a9b79a8c2ac5592e5c95f39254ea28c952861e20a7bacd3e79b7c4587f07546a2a8b5588aa1b0710a6d20ab35190d22d1b2ad3e26aa38465de829ee50cbd1b36c5423515254c245523405033ccda434f75993e8b10524b153686f43d0d59a8c276f71431b2b88d8692a1fd56974d841cfe8d26c1b50aa30fe1946f154f241c83202899ad0a46a5d72ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block570 : Offset 88 0x8030051 0x108063387f00 :=
  checkBlock 7 8 13 0x859ee459284c86551a0f258092582c8443d4625caf41d192364a1e683a8c8d868df26443907809beb30ad3f92b1ac4946e0a48df241e029720a41df242cf941c20e7283ace02a396a1441e0612e7779a6a01be4eb32be4a993cc369258396642a8e02236831664dcacf343410d42a0d5e5186506f4186f87a15664dcb5f29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block571 : Offset 88 0x8030041 0x108063387f10 :=
  checkBlock 8 11 15 0x42994fe4084350a909be6537a8c4555a38aac156a3264739c82ae2a82be4ef8d8736fa7c25d0a4c8459570f0ab7ca0a9f1662995641a0e3fc054627dbe870ea46e0a0ff2b4952302651b25cdb2f82ab411336cbe0a778991f5f2a34062a01568b157ca8d3a10d878faf93dc93c047cbcd6a9b0974284da64a33bc2548944e5655946255070737e0a3bc455de4d93a9906b8989d2addea328a55a6286c1cdf7c86f1367788392a8c9b95651c1e02af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block572 : Offset 78 0x240c010001 0x20188e1fc0400 :=
  checkBlock 8 8 14 0x86a5af912e455f225cf909b9ba57157aa3c4f89f43d0b8c90d0b58e89f4e62a7bc4df22269143c50d0d8ea1f1b09b878f9454a11ee97ace27397a8419ed1511ef91358c972b380a8c5c91e8688f21eaf2329094494c5e2a12b1d7c828e73350ee59a32255131580822a6b3f906af10621c975586b42d015788aa3f21405667b03c9d4838aa1e8f057ca50b9ca4287a028aa8deb071ee1ee0e4191f4aca54f8224d67f0899392e839f27727d56295071ad4640437921529129f26ea347897a430d404a32325cbdd36f323a089a1ea287ca61a2ccab2bcb543e2a40d0d28de62452d5144fc55ee23aaf22e45e2ab32ac968b34b4a18ac650710f8ac35f20972cca59cabb133e48e855ce5455651b94c1c25e3f0d09f44a7294a567c9694e4f928c55eadf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block573 : Offset 78 0x410200c010001 0x2018ce1fc0400 :=
  checkBlock 7 8 17 0x15b23e948fe419ec1bc8f2be4621e789724c8de4f95f23ada52b32ac2862bd675b91a52f911fada2a9084ac8c4a9744a9666f47847e73232525caccf92827cc55472507b1729912a43a3d5e59890ce4a0c542f95e7b25c873c55622a593c4991e2b93e5470723a8f91d03dacae642f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block574 : Offset 78 0x80000000010200c010001 0x6018ce1fc0400 :=
  checkBlock 7 8 17 0xb29724420e4ab327c24652ce4b3488a5242b348e3a14b1b49cab4fa8c20d3e8e946528129489dc731bc97476726b20c9f59b7c9f9f224b512de8dce5218f8599460529bcc2a31cc7b4dc95ef0f139486262945994a91a8cf304b9ad66529568db7e3e2cc599464fb7def0d1594acf390a3e4e42ac560971d4bc844e546df08f25cea50bc65307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block575 : Offset 40 0x408030040004000000001 0x2000000018063387f01000000000000 :=
  checkBlock 7 8 13 0x16642d5e7b2561fca58591f22c9b16690d1c4abbe1e216a525c85c54f98d85f21e2962a85abe0e8f0f1579662cd0620d1542caf46d3e9912127225e430d12f078f93985bcc1670792a3a273252ce26226b9294ab43c2d4f18991e83ace3e4e54913f0d7b8f947483aac9f0d647abe2adf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block576 : Offset 40 0x1000000000000408030040004000000000 0x2000000018063387f01000000000001 :=
  checkBlock 7 8 13 0x17252964b33dd2127c3c51b8e8b347d3ea31664e5065193e48d1b4e63adf24228a5aa36df1be9192ef38f89f7bc347c921293253e6ba3e451932b31368987951c7c57d464ca66f79c8959164caccab3e5bf0f091ce4f392a4246c9cc74266563d8af8d9168394897ce4f14863f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block577 : Offset 40 0x408030040004000000000 0x1002000000018063387f01000000000001 :=
  checkBlock 8 8 16 0x27c2ce168688783a3c2e49cc4d2e5588e9ae0e7ba1e0899ac8b489dc972ad662ac5793e83956b32e88b3dd0f47b7c4e425c7d0b23a8dca60e244af20c6f26c8b15e81598408bb392e54a48ca57ca8c7c90794841ceea32248323c47a7c5cacca59c9e29908397e725c90723e3a4c9e611e753cd2a2970d1e70727d0f51846e3f0d43c87a0e4190743d5e4cc565e0d67b1668f93e8da648791f454fe294ab57838a953ea321a8f81be724fd6d3347c9722c41a3a9959b7e2643cb9294a31664f94a44972df7b887a167ca0ef31e643cb326e7a41e5e4d5497ba3c11b393c63a4193e79a647c956579068790f4bcaf2ad6617275838af41ca514a5793eb389b7c1fd025c91541cf95793e20c4d902329fc2ba3c9f52a8ede3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block578 : Offset 78 0x4200c010001 0x2118ce1fc0400 :=
  checkBlock 8 8 15 0x1014ac9937c81a5646e1a80a3cb33bc42c8f26cb386a064c9ee434ef7ca9442946565015784abe46d2cd2247d15051bddf30d4d54b2704e6cb192650a20c9f528f986933484a54062b1303a92290c652785857947071464cd2e83bce02554226a346d0785a068312a9120f0196897a427bbcc9aabc972cca3080acd073e546850f34d90685847bcd4659a961ab920685a1a2e4953e427d22405365c9c429ab980a068594a7ca3de644c42cb34894b0d21af96f84d616809949510b1fd72a545425f134666621ca58aa7286be5461bc578e68dc5423cb385a3ea5405331d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block579 : Offset 78 0x40200c010011 0x2158ce1fc0400 :=
  checkBlock 7 8 11 0x2368cc4cf31278c96b1d1be798df87a4a166b983cb44fa3a257251468dc344be1a778ef92c9d1d9686b37c1fe6e4d96b0d1464face2f1509bc550d4783ac550d28c5cbcd134d8939d4731ed3943c23e4a6fa7d66f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block580 : Offset 78 0x40200c010001 0x2158ce1fc0410 :=
  checkBlock 8 8 16 0x8aa8d07077a8c971ae464cc74ab11e8d89292586a3687a3c45cd68dbbd461ad665587b9321eea32ae725ac96261d4952d52512a0d495285472948c20f2d4aa4b018ea44404919285abdcab1c5e64287121d152442d49520d1b43e861228f779bd46123869018aa8e2623c95226808958aa8e3a9b21e44d23226919beb323e4a0a325acc8f48e3a1664d92b4511ba296f8e859e370796d1d0d20e89a1a4b5232394845d228ca0e8ec960225b0d2545993d434952ad145ac762aaf04acce3a4ac2be2647c6d1749d033cca38de91c750d146a39664786fcac25cdef32ce1a87bde8a80837a0e991ee20ea33dd666521a1bf4541d2b3bd1b87a028511737e9a4050a9506f91e81bde564349b4ed2780c965ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block581 : Offset 78 0x200c010001 0x2558ce1fc0400 :=
  checkBlock 8 8 17 0x4e54b152528da3c5cc1c839592ce2655a4612f9ca53138aa16df0b325d724f8b916647a954614a912731321651ae5bef701ed46919ca3297a7a9083dd0b9cd7c51a0c90c754a10747a8c093457ba5d72f30b99a80c28ccb50ab92d4f611e4d8378f6812648520c8f579544883b8de4c954378d6af26d0ab959a2a12a8f21691a2aa33bc0894da3eb24b93256459a8c9948a2b2710312737a66a31d06b3dd662470321cf74844aabc35a424aa5c4ee42b34788ec8c1750ab351ae64a2ac455465aa1c9a96a8a8d64a8fe0f6871c5155592e59c4c2441ed226110659a8c9996a2a09329464994963aaf24a26a8ed650b2664223e7b4750b2cc8795e59c4e5ab98384cc7423d128c92e8ea6c908953bc8f215075186b3dc476b3214bae5e701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block582 : Offset 68 0x80803004200001 0x8062387f0100400 :=
  checkBlock 6 8 13 0xba2b91a4f90e3d89791a6c3d56a42a9417252c950a990434d71f2452e2651e4348f4fadc294b53a9322847a9f2972d6562947710d35a0a97488869ed3edf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block583 : Offset 58 0x20200c01080000001 0x20188e1fc040100400 :=
  checkBlock 7 8 14 0x11a79244722ec2c972e44b90a0851990e6d91a6c4350a4896aa5024a5ca1848f2ad24e12e4593e9144e1a14315708970d2917a97202fa149139a1a479ec529228b10f92a270b2e612b711327d225288ba95197c892a44b514a4f88b4bc55c2273157a815b0d4b8e66b10d489ec8f26e2955a9c9228b84972df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block584 : Offset 58 0x20200c01080000000 0x20188e1fc040100401 :=
  checkBlock 8 8 16 0x809ee265c8fc9b43d0b15b26c85ae61e8725c21c69899c2494e185a7c869e28aa5e13f0d07d4294af1899257088aa0497294434654291a4ba7e12ad116405254244f92ee10974894645bd6525c9150429ec8b96c4c13f91a52859ed224b916f578adc2269f12584878c5e2681a1a91234f63d513454455ea979588486786a44971c2294a384ab516df1458f9725290e21e5e788ad826d2717d6e024bc7d4629e25936918911e48b28e271f0a386a464c846c7c5f78a5d5a2649742c20a594b94b2b04ba15727a9c284c043852ead5b8970399652e70caca30e628c265297ace4ee2f85738473049959464cc4c46932b94ba443b848a468abc4b78989ea2f1311a4b94645a462267740a461270ab5be6b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block585 : Offset 77 0x504018020001 0x40311c3f81802 :=
  checkBlock 8 8 13 0x43c57e5a2156a26e6128de30d22e9ba02233452d4f98284fc04f911f82a026b1d5e32714549c52a7b43103294ea51d1337478a6c5d23142528ff3709f214a34f66af18c8408ad1fd1f3726a4a92ef18091740d3b43cf922480a2f432067ccde1b09119233094090126e9ea068088b27c9792c251ee1091216027c87740c3ba068f84825e42914244ba127cbc60a0f925cde40a44a512e52c240aa6f489464692e52bc61ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block586 : Offset 77 0x404018020201 0x41311c3f81802 :=
  checkBlock 8 8 15 0x8cc34e108d5cc040a2a52047b86a33390286859491e4a885495732d8081fe8a971ee0a11e08d2b9bd729786a444064e8981f626a2ce51986c544ba2a16d0147ca54dc8aa527f4089bd0d2f17d031164fc7c0a54b9ee064590a48c949a9224090a8ac051e0de44e6a9729a94c541554242a32a5868954942446d3790a970818ba06a55cc2448e268c823ca352ae42953f5ca0317868424b937a5c7b2960a48cb907d89a12a514552a02544754062f0d9ca2a01bd2f694563f0540c9ca1209d9fcc23a866a55cc365ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block587 : Offset 77 0x404018020001 0x41311c3f81a02 :=
  checkBlock 8 9 15 0x246a110940ceaa524610f235c9092251552a14918f61d53e0ae1b50f37cad035ca4443d154350540e5212347247014150f848914249f2348a89bd1e12757c82b94a8b0f58aa1e86cac1b4de52c0d12b51ea9390a488f921e44c15035c84a65715414b94042032d5c93e851055c8f69192a640f67719e1e9784ba2691205152d4950718f94a406864e6270d3c409748c94eeb93788f0254b94b9bc8fa193989a444542e687253794347c04d609cae68621a94c54f989c3c454f14093244cb9384f14293b92c04fea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block588 : Offset 71 0x10100600800001 0x100c470fe0600c0 :=
  checkBlock 8 8 15 0x22ae14247b01be91404deb920284b84d63dab412b3a8ece64597212279c7c86a0a8a9eb2b1ecd6a510f3996a244e1294df3ce16244b547cdf3d4e1294f65687b09b8ecd2a52b5160b691091939ea84ccc9944a7c14b158f816f47e875322e4f5b35a16a30d6224f62248290d2451527c7593a941053e65a8552ae42028b42d228a89f5abd41ce1e3589f8ab8656294b92b6568a541515404e13d6566b13e469ec3d6562955324b3d9d889398ad0e2799d44f9328993a2e3eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block589 : Offset 71 0x10100600800000 0x100c470fe0600c1 :=
  checkBlock 8 9 15 0xeaad3cd163d9721ea7b4f89106f368f691a2cb9518928b9385e63da94229234a61252dc23cc09345788da455c8a7ae4e16fab4ada8c3c6028695a7985f49d721fe963d5233cd16384f54345292a8b0851e4f55ca5e56b735c7c0d69122ca52e5be2443f91f50c7b35d34455352b6a5a2e95c8cd6df56878a2a3a8fead12e434b50ba5a9d4f644b7d3e212349ec951e28f90d87972858f53e5154fce432a1a5cc9421a7b16d3e25d5adf1167f0919dc3d8c6973e4a59c88fd6c7f456020fc5362e45a3e6f42c70a2a8f9fc0a49beb7233b9168bb7d5a6b518859cc974049f2b42455a2253e7b12e2d5473a8a32d60213d2b25c7094a8b569ad6f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block590 : Offset 68 0x1000803004000001 0x8862387f0100400 :=
  checkBlock 8 8 15 0x2e5292165a847e9a8a974b50ab2be9b0b4d64215657a4455ad50e484b9156485724f9ea9124eb52bcf982a3c0da9923d662047b2448f24242a123dae55e4540ef214547af53841850321d22579ec971297a9728192e57a0a7090e8f55c1c4149508d8481ea450990ae5362553e09f9092b0920a9121293ad556f309511f4252b15415564f84ccb4af27d090fe17257cb5154c93f133844b5729542889aac174af558939764305156954889507389916488f52bd1341d15828af4aaad6ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block591 : Offset 63 0x120010060080000001 0x110c470fe02008020 :=
  checkBlock 7 8 12 0x474e10f71323c899050d670a1e8ac4d5ab72d4425c24388a9f4b7a3ef578878a428fc2d7247a8c4884892e6b099bc5eb052f9c2438489467d50c8d21c2dd1a2b522439ae26ab05f23c78956479ad22438f120ab94c87c8f15ccac9a90a7096b0b4a8631ec3c51eab1ea70c2d46af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block592 : Offset 63 0x20010060080000001 0x1110c470fe02008020 :=
  checkBlock 8 8 18 0x429ac5aa6c778f58f9c24d48589a5cf910a409ea4cc545ca3a2ac952bd1e08f4dc7ce142d47251c204da15727795647cb428c9f4350a468854891e4ac24f10e18f9433c5373f3d85c889d0d39385232d172f103ebbe2e8f92228c9589c252e125308d3094762aad2562548f81a16414a323a70c547a9c284a7651a5e3e12a6b27ca69e290a12272638f93e9723e55a1a4dcb5266731521e8abe626b704c9471d4d9c2254e123c908f1424a33862e81a6cf6244aca324a946f1156f509abbe2e99c24e14b9f2f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block593 : Offset 58 0x400200c01000000001 0x22188e1fc040100420 :=
  checkBlock 8 8 17 0x2d4b92bc48d3642522468913e56a3795e871225ac849508991e23cb943a44424b947a555e3d44ce6b0947484ad407accd1f35455e284a3a9511da385aa3e6b2121e5792f1355c1c212b94d9564b8f14a81966b090af27eaef11b487a1a78c5626ad081ad5094d92e26c849222ea3a5a972ab11a48a7e42424849722e63af14abcc172ad4792e42491a3293a3e20f677aa3a8abc52a234b908d8488b78a5441c5f5596a3c52a9190846a3257c2499bc44cd5e4cd3e46972852d441cfa598ee27c974aa4626b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block594 : Offset 58 0x408200c01000000000 0x22188e1fc040100421 :=
  checkBlock 7 8 14 0x1092444ac9541666aba42b72d44250d3d4b9a79c2478ef93a8c7a9c208f235e27a9deb9424e14b96a3d48392e3da3d22ab23e1bcab3d91e2425a9bcef2423da3e462d4ab2e5f22e4f52ac9124e96a1a78a8c9f9234fd7251c852e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block595 : Offset 58 0x2400200c01000000000 0x22988e1fc040100421 :=
  checkBlock 7 9 14 0xa7c24dea32cc8715a5a94648505122a357a3c40e5a42e421226f036a465a9092d51abe267a9c228c5191eaf2dcb384ca4045a465a8aa8cb73784a50b2dd2a8acb494c155e1469515e2cd464bcd5152de12226b308f4569ea305f23d224a9328aabdeaf112a478349dc17cb33bcc27d4b90e3851321d6a0712fa549703d7aa068e9c24b9468f488970a340a3c3e90e258b540a555eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block596 : Offset 58 0x400200c01200000000 0x222988e1fc040100421 :=
  checkBlock 6 9 12 0xb95692157a124ca3cb328d0b1163c60a5a8a1bd509908813d4b951c7c09937d5cab4ccb528e9e13959c9c2ad6651a12a6a4245a5e3e28c2e4aba6a5442a2a8492b90a5d5f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block597 : Offset 58 0x400200c01000000000 0x222988e1fc240100421 :=
  checkBlock 8 8 16 0x117454f59f94d456266f0f1205ea1eaf12acfa44d273d4ab4895b2ad731f07d26e125c9f2454f97abbc428899df5b2acf62cef52d485465661e25cc8c8342cab2dabc25e3e7c87aa6c28abc8b3e64685a3c0849b6468fa1521244429c284a2ab54d840cf64ba44b545556256634547b57842857acc9b48522b94a5154c91538411f1f3bd2270a1642ce15cc9c245728a96a949298f9de52d2347a6c2ce4699a4e419de55a1647abd4725008a9770926525c844e528512e9526412eb38f95f052e5221574a8972ce2699a2f358482493284a3a950af4c8975cc15e220440c34b9086924b9489561728ca1447c254735454999c89108fd3e5a81922b93851d09b91a1628e3e59c264aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block598 : Offset 68 0x20000803004000001 0x18862387f0100400 :=
  checkBlock 8 8 14 0x42843a56af47892a3d670d0f29096a11e4a9e612f322611e43a966d46c951e62a0f29ea3c2462687ade124f487244a5c1cf344c4aa1e47add6af51154251e869067aa266f846cdf478b93d5e64fc7d132627aa268a9bf0755841921489eb0746d5e11e5cbcd1524252a124893e2e479a949f2651f1f2b66fa2b1312b4851598a267ac1d6e10321d564f9322d54a8f14a14155cb46727d22b711598a267ac1d6705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block599 : Offset 63 0x400010060080000001 0x310c470fe02008020 :=
  checkBlock 8 8 19 0x16e79a542e4da2bd4aa313d9d88a97d56213035793b2d44f5ea81abd2a4ed468f1e63d56e08a9e4bf312943c54b2141498a1e7aadc3c67a82abd1f2b1ea0faa5478ee01760adf3cce13d5252f8e7310be7b06f9e25f478e6a55584c47b78ae4416630921278bd4829e24a91643482c2484bd4d651a956e4fc7c157092d50d4a6626fa2a11f52adc26e9f5bc55ea29420cad27d4aa317f4f8af9cadc528a55196edf78c4c3b9065c8b926af5384964388a94a409eaf189852c847aa668ac14989ea70a1c24539b788d22c914aca578c4d56264b911582c74146f12d6eeb1bd5135b90d23b2146c8995715113254a58abd417d2243932519064789496f2d4562611f1b44d2b7abc55f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block600 : Offset 63 0x400010060080000000 0x310c470fe02008021 :=
  checkBlock 7 8 17 0x121056c96121e61a95a3c5b95a24325849c2b3139173213861a84bcca588b2562a0794a8454f33d5595e59a3c2be2687ade12f511e425e6245be56833a548744d4a09512133a446d21cb9528f68f1dd1322707558f511e52c7d21243070a28e9ea48c4d6e294455be5bc4c2950e48c1c90a3d5ef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block601 : Offset 68 0x400000803004000001 0x218862387f0100400 :=
  checkBlock 8 9 16 0x11b14152a53311419ca1e2d56e94c4c5b857a0e0e479be21494ad6730904191f2b254afa1f135b8b323caf25cab255136f82bcab97cac8691e52c3e0ee109f478ab83bbc9491e849560714fc7c4f96b138d8ab21e41abc2961e41a531383855c3d1327dbf0515e21486adcab89877abcb7086a7e369796a3aa1e55c4cfa226b721a959de828d689a146f96e2368589ad54a11e6f9d441c4cef086cbe3681a262bca52ae6623ca12acb75ace447956869be9f8482669f8992b1b43c1427f1b5064fa1eb7035cf49595a1edf70be4388aa8a2af1fd0f27dbe43c9f5b8908b32bcce3ed5412992a5c9b2668e2ae1f4124a4ca266f96ea13682eaac5093f1b15e558de4bc1c46d5e46c8f5092a4f90755b7cf22cc9b2dc2ccce6f96f2b1255994a4a84ab7cb73e5564dc3d6af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block602 : Offset 68 0x400008803004000000 0x218862387f0100401 :=
  checkBlock 7 8 13 0x14731133132524788ea3cab57c1c8989592b98abc2ae56518a14a55b1383bc44bd1b8e852a64a112f78a8cab89be410652c6d474783e92a7520d1d83826c8733ce51d44c2be3655a7d4644cf123cab16c4091e55942a51054792a4fabc25b133c4478fb052e8f14a94211f3951a6d5b0914641c9fa391b41d020c250be436a654af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block603 : Offset 68 0x408000803004000000 0x2188e2387f0100401 :=
  checkBlock 7 8 14 0x1350dead21a20de24091ea5078d2c41c6c96438f189a8c3c505258a12b4909094aa0aa52f8a50ad789026b284849f626b707a9e24bc85054bcbe4243e8ee70a5d0f89890b7c7128d0eab02d84cbd47121ca52dcd6954084ccacad20de2558ab12b2b12b030a5bd65e424852652a82d4c7928d1eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block604 : Offset 68 0x600000803004000000 0x2988e2387f0100401 :=
  checkBlock 8 8 14 0x15e52ce45b956e105f9c8a12bc9b418868f33b21b4d2852956c24990a39865228d564ac9f2b51f8d91b6fc142bd364b82ec353e1dd3d284a54c82863a4fc6c5050a5a9430d519560a38d81cd071b4fa3a87916559f56ef905aa954610f40a8c9f106a56f84cc7c832850d282434ab5096a4c9f56ef5057cf4b723aa34344a57184a562df4d86ab65e1471d4ad0d21aad0ab3e9ea5b850cdd061744aa95369f8d90d28cb727dbef1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block605 : Offset 68 0x400000803004000000 0x22988e2387f0100401 :=
  checkBlock 7 8 13 0x4349d8a3c649b2e2ad84a3a28e51c252f3851d7a81da8c18d5e5596e8f0854a852c5c83475469b7cc6c424955b8732bd1e4bc9521d37031053d53e3d56e1e29557882abc2be5e6f9c27aa4b0f2727083b24aab57c0d1e11d7c9e27aa644a4f182ab435842be52a82c6d372b11e2ad36296366f815aa54ca930537c4d84da955aa396e26e97dc6366fc25e20a52debf3943c9c93f09475eb1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block606 : Offset 78 0x200c010000 0x10862188e1fc0401 :=
  checkBlock 8 10 15 0x2e425e4242b84b5035a3e4b0921e16e57898b306d558a55c8a5386370f0f25296f0d236949e621e7992eab284f21f523079084d96e89c345592b072264a9365bc3d6a1728393e41d3927d0f92a3c44c975994a2450f075a3a1e6d41d56df1429c8d65a8a54a93eb784bd446d3644ca9cc54a9483d936a1a370f5c84c5e68da4a8692b2710d46d6f13156428ab26d66b94884c483bcd5659bd4b927ca51252ae6211f25434954a64e15d1b64a38da5ea0799749537a6c3593647aad72919088f15155b7c22d1e598eeb708d92755c951e2ac9546d6e12547aadbf0f0978da5255a7e121be1168f44c6b5ba94479e69b089c947126e1e23c4acbe478f2399beb7488f579aad6b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block607 : Offset 88 0x1000c030011 0x8062387f40 :=
  checkBlock 8 8 16 0x1668525a1674124832d36426d15e9d12e15f0b126ab4cc1c2461e63e83c952e2cc42d4e59c950742842a1eb31b5074ea8c47d0d929021e4a391828e3e93a56919e499079868215463fd349d8fc942ad2a518259b5233bca33c8a3429063fd0d2e21e89aac51c7e0ead10b83841a4e51a156648d074852eb7090a9e168f89f94e3ba26471366b14d3694e51c7d120d713077258a7cacd61b4969126f4d49d205371f4b88744c448595195f0b12145e86ab838206974a4da892742246b5392e4ec6b51a1566df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block608 : Offset 88 0xc030011 0x18062387f40 :=
  checkBlock 8 8 16 0x2b47941c2769724e7a0499fd2f9ea5d23568975ba0f0d085052a14ba1e4daa3097a18978fab612ef06d28d0b2760e1474d12f48e9a6d1264bab507053a2493254a521c97a6844a9cab14aa314a49a5e7a56bbe12029e1f29428974ea4228ca726c9d23e971ed5408736a15464d93a0859ecbc9c93a90c7d2f4107725d36498b724d4e8589729c9346c83ce449c863e7986bcc2956e16e93254af224972cc77a8d0a2949592a83a629493114a5992eb72630726a165a2425ba62a525e959e68da161fe3e28d1744e6294a161a26c21526539464cc1c1c4fe20e77a8cb742a943b9173ca522628fd341ad6e5292671424fe2264263f3b51a5d5b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block609 : Offset 88 0x1000d030010 0x8062387f41 :=
  checkBlock 8 8 14 0x9d5994f0b12f1744c254ba868851b50e214b5254ab5184b50f49d125d09528e1687a3e6d4cc944ba0a5384d92a8fc8ca325ca749881a5c9329d56ad0895195e4b94e2168f25d3a12e9d11e25e0a42c7b49546ad498a0a7289cac4a90e829ec9cc2d3214f191672555c1c4fd365794e43d0b26d174492e1f60e44d1f08125e268fcb48384ea8e73194c84ac644dc3d2742ca695a4ac1d56df056c7d074a9232cd4612e4ae9b1f05f8fa1e43d4595c1e0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block610 : Offset 76 0x1000c030010001 0x8063387f41000 :=
  checkBlock 8 8 16 0x22e2973f92a7224a6d27643550ad35a3e9289114e778d6919b49d1a6426500bb1335c5c47c8e72a2a4a246519de174a723cb31bc976f9b489a7642f115a113134ee462b51385cb410f92abcb79192e78a4e21edf3c5661364ba0e0d65d205be6d1f45749783a750e0fe6d04dc96466fabcab2dc3d527074a8498f635a541dd36579024fc973f92d21e83a17254654e6d1668384bd3d267d05d47d664990b8381ad5eb347c7d21e469d51d0421d134295a23e85a8d3a2b26d2549d9083a9b49d2dd2d097a1ab5232906b2cd0b5b8899134acb4a293f4ae428992b14790a4c8944d0b969f447e5a95a268cab60f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block611 : Offset 76 0x1000c030010000 0x8063387f41001 :=
  checkBlock 7 8 15 0xd643b7c9e92ab725a3a8b70ab5a9226fa8cfa02da4d470744d5a0cc17e4636ab412e95a194653adc3694656a26df94a045590215a3e9470b11f4a92145ca325cfa47cf156d14a79194ad213e9614865a1f47f23d0f14f1356aae0e47d0b093a44ea14f3b4292eb3242486664861612b24cab3e903615351909728ab521a2c1d6f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block612 : Offset 88 0x20020c030010 0x18062387f41 :=
  checkBlock 7 8 12 0xee47c7c264933b91f0720e036d3656890938db2b5a946a541d1eab1051531d3d60e529332452128d26b721e8f946414e1a688fce4435c282c85338384ae7a78a3e6b0e1484f521cd69d414408734788f43cdf43ad54aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block613 : Offset 88 0x20000c030010 0x18262387f41 :=
  checkBlock 8 8 14 0x870a52251f2b0996fa1a4a5125296e92a9c057cacd647a64b792acc598a52161a2541d952a549c48946b38f85393d4a61270a4f1f8d886c654114d398499ce1a99c84a4c4c5065b1d13251849c351d486562ccaf99b860f052268f896a651227699599132cd4a1268ea3c2ad662cd46e113a28e461d49d59a664a2ac930a34c95652a9e360ea28c9555a271d24a4b63a992362551b51cb344e5aa50b347c9328d138ea1a99b860e264ab1eca52cc1fd1e2963e84a54499525994ea35bbd45594629d6e5991b2cc29cada7c1e0a3d507226839ea56d348fa0e2c7074f69a49c851923e3d889a8c8f2de46275671d20e95c153210e3fa8c5992ab70a38fc6c5192a439218287f8988dcb4a37ac1c5196e44c8753b7d4af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block614 : Offset 83 0x1000000180600201 0x4300c470fe820 :=
  checkBlock 7 8 11 0x206530928c4492e2051b26d5a51c142b52f9583ac163707040a8f137a8ad4760a4ad1b414a353e0e990f3828da11e84bd505598978f32b1331b83adc465e64cd092d47f13a4292e849ae5e2730d14d95a370745d09908f11eadf8988f2651b26c81102970869cd1eb51325ba6616cfe87a160aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block615 : Offset 83 0x20000000180600201 0x1004300c470fe820 :=
  checkBlock 7 8 13 0x10e8104ba04e186932f312f4861a13a992ac25a6b2ad326face26f5102475327089f97d2643440907312bc9925655acc6b9782b25d5990244a64e18984b513225be8124d0f0325e878ab2652d435124b881a6451add6705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block616 : Offset 83 0x180600201 0x21004300c470fe820 :=
  checkBlock 8 8 16 0x1093d41b497409524ec744b89755946598a35bc142cd0f7a84fc8f36c742e96eb3819e6448754760a99132829e615b130992dd664bc744b9671913b0d81b8444d5a8e931040a166a0e26b21d2177c2443d2f35826caba7c5d2b43a4270c35e625f1b11d8dc3484a430f1bf137a91b4e4b73ccb32322b4b7a0c3509039a3e3679898ad5416f96f1d8190346c5b93279c3c9716e21481569fc425e6b582a942644cb7cab598a09c20b36fcb54af587856897c6d0f45d1321c81428f35aa9612424f52642127f24e4220cab898ab3bc9d43a948c95ae1838e14848396f310b7388b728d0a44d1746c5b9e64c90aa52ecf4218912ac815a8ca2570746d0b2d14b1d09328c831473123e0e52ab60b33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block617 : Offset 78 0x300c004001 0x860188e1fd0420 :=
  checkBlock 7 8 14 0x26d0341c43dea1194d92f2979a0e23651bcd0323e51c1d26e11c23bcf587890cac279be599e289a4a7b46c1dd4690c7e0e50489a7b1981a6443a0e598909670f0939088f51c1c37e8270a4228d13485e206f9ca8cf1485e70d8fa06a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block618 : Offset 78 0x300c004000 0x860188e1fd0421 :=
  checkBlock 8 8 15 0x9b949c283a1ef53ccf10a323c97166479f68e40c1423e0a485e63ccf16f94b37c9926d662769c9be839ea7f23d46a50f657a0620af320a8192d2d50544d0d3611e90bcc4485797d3611d97cc52347c0c21b319790d4851d79a364bc1656474972b48ec0c2aca997897485e651c15de46c4d92e5296a384a590a5e51bcc2952f2de3af111b7796a568f18e94b09078cbc4ca55215b87751c1c17c6b528379dc5f5681e67b3b8dc4b46d46534519ec17a5c47c1d6e0fea503f953454254b1b0989bc8f3bcf6435122554af34dc163e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block619 : Offset 78 0x10200c004011 0x20198e1fd0000 :=
  checkBlock 8 8 15 0xde9b16aa725c86a22f728c0eb3343cf34282cd4e4ba67136f888c84f73e50b479463d020cbaf76f9e644d664988326d4643889a3f333dd2e26441b7d0721cf353d6c4b61a8891d5a9f20d64f2ce1e20e79a5c9da966f9e683a36a7998969e30d0a73ac4c96c8c519e7078f895966df484166759c9525ac44598b34dc3def2f10728946266859b50e0709ac9ea311e4ca9cef878ea28c86a168391ea724c9b0a386a1647bdd067f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block620 : Offset 76 0x408030010005 0x8066387f40040 :=
  checkBlock 8 8 15 0x1acf72228312188bcc3b9064790e7b88d24d1d35c04378591ad0621c7f3c5de2cb453bc2775d3bcb6590da3d9131f1fc11327779f2899aceea3202919127c87c9acf1779071d50f2470142d1eaf0839d436a44978f81e307224f92dcad1b42d1e48c41a5c89a1e80a5af935a9c519ee0a387c75014a5110ba21e8992e85d064a404836fcb48e92b1ee2685bc6b6908928df496527cc4c27a4651c1c21e8d20cd620cf711a292741c1d55e41c441232d444d62bcf695c4e5eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block621 : Offset 76 0x408030010004 0x8066387f40041 :=
  checkBlock 8 8 18 0x853cc87a26df0ba47887c346b23d076fa9c4790a6f93342e0eaf13685a8c1ac9b6fa5c486462be0e237113cc88a17232028590e78c1cea4b81471b83a4f2924f017c84ad1f9192f1128c8f96a47a1a7ca0285946f323e20e370770a4c3981266f8da4e5164297cfde61ee14622176033f6f90a478484f71127297bccf71ee2423d8092f4061e8f9186fa4a79a27017c849a148f1263d9be47c746f87f47c04a2a0e8090e0f28d9371121cda41ce144642f34b843696389f28092e54bcc4d891359f225c4b5f24b9ace2df1e24360e4b9f285216438b60476026fa3685a1e3d2f90f233e4d641a3d4e4bc9b1cc7942d13077a5a6685c1c8792e851ee3dc3cc8cf9888909ce0e85a3c20c9143cd64d89b4292e4790120c772448f3db7d668d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block622 : Offset 70 0x10200c00482001 0x20198e1fd000100 :=
  checkBlock 7 8 13 0x5b2d52b4042024192e5685c1c0f290cec2160a878090688887a1e0e8f11321d0a4bd0f48a6495a464c8da0824b44e1e0ef01489052168785b3b91e4f54adc12f133b88110a9795895954b623a48c8d2f43c25b0da7cac4ca1e5b8b7a5c4cd61e49143d0725d56df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block623 : Offset 70 0x10200c00402001 0x20198e1fd080100 :=
  checkBlock 8 8 16 0x2dc9784d9ea02851236f92f65088cad4f3bd134290144dbe4c87f5bd2c244758da02245325b90f44dbe1de6d1f253e1285a4c42e126fc050f79d9c36887b7d2237c715a8369d4426464b92296a17294050b5521e3a848a7a3ac6c25b051e4bf0742841c9a914053224c51404a97988e88525c3cf31d4910794496a42852cd6854b92183c04a96f83dcde5b24c77036aacfe499225d44c3c54a1b4a543d13429ad6f1f0b52a50521453556793de7648c4ba465b9be4ae0e7cc0409e3b25c7a2d60249bcc429f2499d4be1d4ab18ca916c8343a3c878ea9492e14a4192e7cc6c3c90f0742824cea5f4ec8710a834789cbc440a14910ea87aa56e10ea90a6b525c3e67a70c3c549d48d90a44d524393683245be27227a1e6f90ab5245212424890a5aa4c85aa5e70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block624 : Offset 70 0x30200c00400001 0x20198e1fd002100 :=
  checkBlock 7 8 13 0x21e80c8cee43e56225321dc49a15132662243511096970da788f284a2289295be9b09b2a4a54785ae4a6b16c9b10f48a1c9723d3225c8323c9b6facc3fa424792241913445523c4a90f1214fe54a0d4a26447aa49724566b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block625 : Offset 70 0x410200c00400001 0x22198e1fd002100 :=
  checkBlock 8 9 14 0x1112421fd222728993c88c151f25552b72d43c82ebcd264b905485131329525e3e2249712679478772567ca3d111253bd392651f90bcd130f38fa268791f3cd1395b7cd69b1de37cb7264788f237cb754d35123cd130479e4fe444da265231f4b888ad5f216e5f126773bc1be89298fe2d4a91e4873b92b4312e5ba561ccb51e4ef1f0f12a4df53cbe43a3e0eab048a43254c96e0ab9ec3c5bc4dbe444850ee43a4442a0e379be5baa4ea0e192a3cdf444909321332536a5c828f288aa41e64a88ad512b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block626 : Offset 70 0x10200c00400001 0x62198e1fd002100 :=
  checkBlock 8 8 15 0x17e569b2dc7091e3d8b3549325b9d42acf22acb35a8b754c3c3c8b7548229ac954143caad6af304dbcd072dd22095be5072fa3c7991e4292a9b5a82570720cef2ae425a93c9554885054a950747aac5a83da36b5799e2428434d682a12448f2b54851e9b1225490ab78fa4c1e282a94fe49922255521d43a84951e5bd345f43de63fa241fd1e89a943f9052563e3cd1f07558ab0da5ba0e08f87c44b744aa499245670b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block627 : Offset 70 0x30200c00401000 0x20198e1fd000101 :=
  checkBlock 7 10 13 0x92a230924a849463fbc4b528e8296a217112652187a7211f4291f26e0a28c2521030c3d0a499be3fad4bb3d21e7890f908b3d1e12504b5121ae95285c3e226d0b31ad0b0a0a156e5a9e305958f12a659c251324e92c2d063849927e21d66a32124244191ee142952b787cb44190f51822672f14847543d2b2a420e7296a1278841cb4f182a156e0839ca6c2d521a0cadbf0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block628 : Offset 70 0x10200c00401000 0x22198e1fd000101 :=
  checkBlock 8 10 15 0x109105214ab5989ca14ba4ccf42de0a5aa12519232645aa36709530587cb41372b2dcab28d0f2b9e62aca928e0e78c348496a2d4a90eb099e883cae5a12578c14b54463a4742d4bf0728cafa42f386a4c16f0f25cb384846e1b554248790f8290e4ca372d24d0a2370537c8f088a126b429024483b2ad1e4252186bcd6a1ac9920c4790297111222899673d849e213283a370f96a141be8723e1e1568f225e6b599884932385052650a37d6b0f11e4c84266678a4c6d42a42751215abce3ea70aac44ba46e1a29c9290eb30b344a0c5996888a14b308549cf50f28c28cb61225b0521c44d6e7f28de222279a1c86a2423d5693548479470f11e11e87cf4874750d4ad4e83bcd6b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block629 : Offset 70 0x10200c00500000 0x20198e1fd001101 :=
  checkBlock 8 8 14 0x21e59bdc255365994654c04f305b26c6b2ea9c0ce85888405f2851f2894790d08f8da428ec7d091c27cc05e642c409074acce8591d80a3d5e1e44146b3dca948886be45f41de6851f21e48942de68f5392902c9dcef839297cc74254ba08196c1d118ea7a44c0429d074050d7c8f6f351a4c445f220e7ca3c9126cfe08147bcc4b3e4409e701245123e41dc7f478e677c1d260d64d9267cbcc7c86d799228f11e1e5122430148b7d4eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block630 : Offset 70 0x10200c00400010 0x20198e1fd101101 :=
  checkBlock 8 8 14 0x54bcd1d16e5595e4d9073f879a6cef24291c1d27010934d96ef7096c4cf1858b71269b7b80ee674ca6c70932f30af4c956df1320f1424ba8915e973e4ab89ade026b03c60e7caac4c8af25cb795946779ac4c9fe027b847602af264969218ec1c42be4a31ed268f08548d3205d82902771fc48507809e6995191e4b8839fc369e68e8f11b51d3cc913ba0ea325c4749242aa56e24470a5c23b01839d4931464c9e66f8a325c915ba25571f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block631 : Offset 70 0x10200c00600000 0x20198e1fd101111 :=
  checkBlock 8 8 14 0x48c4d0b4041ec25052729abc414e4bc1612549464c848e02997892942456c7f4cbc4bb3d0152f73aa227cd5612a09e26d12243c83405462454e1092eca448cbb017c8404c653cd44ba368594f2914e7b92f054082254e51926f74a4972bc479264b95e21e8947d2b3e4972060b01708a7244af0ce489b429df20d2471acaf44880a9d665d4ccb4518e124c751fe3e444f94b50525a5051182c7c52e1259e5a82a57293c54e4b5413c478c1616273114b4f10f12a5664bc15ef0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block632 : Offset 70 0x10200c00400000 0x20198e1fd301111 :=
  checkBlock 8 10 16 0x14682a52416032d14e424913c47f578f33c5015183f9e2753e453bcca309ccccf93c55e3e5465d9e9070519372580a524b952692a22470746c80c14baf910b83883a454e4148fa0b0151936811468db865a236af1ee9b08783a721073ac7e8a2a4f93cd227ba9c5391ea386a4ca68a08ca59a0e5d9ca0a2571329a92a3f010b32bcbb057890129c59244489c27ca4c810ce4090149c144069a14e48d34de879026d2525794e29e0e20f017c89b2bd1237c87c0442cde3b95e8910609a6540522a7599765a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block633 : Offset 73 0x2000401800a0001 0x42331c3fa00000 :=
  checkBlock 8 8 16 0x1175384da568f1ef2f8fab40a6ab52123e968d9e62a4854767f1f4d9ec4790a1253aa628f46e565192728c854460248892a3521053c951a3ec250d79a243e875164434ea98a3e56518ef11f3ea8e3a11d8f9bd0b21a8e9ee818a919d5651a3c21a889d48d4790aa779a94095c3536f74cc4a65686c6d1e519de23c86895c35ee9b28c86a0277a9de6f900be3e7723d293d8ad404871f294c74a91cd562c71f21caf08f2a63a92a2242c0656224870ee53c761629c38656858f6185112a5568f28e4210b293842568f94c763707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block634 : Offset 73 0x2000401800a0000 0x42331c3fa00001 :=
  checkBlock 8 8 16 0x4f425c2c95bdcae851ace2283c043ccad808f32b5ee1ee7515c80c44428439d50f83a5e7baa491598f306b52c9e44487819e6444f354a3c40cbead03c8d2ad88a4a8389b25b2941d017c844cea80c4442e5b0759a154e8d095a1e3da3d665188f1073a946b385823de71f090cad0f47854c5d4621c8f225e69b14643d0b28d1e35acdee23446d119591b1849b87a141863a879124747f184ea8f08726d0a43d1b47c84c2ce6f353a944783d10d1ea3d2d879e6488899eca52cc598755295a8f15b1b0812947b47bcc23b213a9e656c1e1600bb27474eab34795b2513644846c3c3aa3d67113e4449f2f312187888aa52146a3a56a5b0780851cba91234838712354a7cbcc0bf1f43c87c44ef3cc9e4748107552974c223b25444f33e6068f20625a6183ab54eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block635 : Offset 86 0x1004200c0041 0x21198e1fd10 :=
  checkBlock 8 8 17 0x1e73da2cad2e3f8b655a365f1e65290d3bd2f270f652a6c3ce3e8988d9fc855285195e4cd3f3fcc60f0b0359568d9371f1333d1852e4ad1710d9582fd3d571f46c4cca398a270b8381d4c27f0a7d048216c931fd13309368552a9c29d6e24c359368d12b93a652e21a06b4b91e4f1364994e5b9fca38fde492a56869d54af725a27696a4b1f42cef9f91d2dc9da4a798854991f5ba3449caf44cf32dcd63d956994b84ae8a89a172d4960f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block636 : Offset 86 0x5000200c0041 0x21598e1fd10 :=
  checkBlock 7 8 12 0x4a442a1681a1e8b952a7126558ee8ba2259d6f1f0fe499ec23e419de4910a4193677a8c23536f758a5c47a264d88f518f729cb12552e04ce9f71499031f1331863e3aa1e205119ea9cada6229c9b8c9530d620537178fbdc2054e77ac50aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block637 : Offset 86 0x1000200c0041 0x421598e1fd10 :=
  checkBlock 8 9 15 0x47c4be0693bdc8f9ee971ed0711f3bd2e839075389325c997bca441d0a4ba4f0116e16c4b2dd4e4f51f09781a6683a372940526a9053cc52925cc242d278083bd267b02397ca73bd27073dd021ed073dc404693fa5d1a0b72f946a7a270707bcc61a23e95d34899fca316e889c4d6975888fd0511222f742c81085b85073de626112729ed2858f798a233d0a321a9724902124611a66288ac54a25c41d2510a40a06a73dc4088d8393281c2ecb31524236714b89783ca4428994b8852964bd044bca60f014884060e4b88f214835ba9c5b91746d3142ca33d8712452e23685ca40d2372bcf685a570183a4d532d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block638 : Offset 82 0x1000200c00401 0x21198e1fd110 :=
  checkBlock 8 9 16 0xf51258c9441d2e7b84d1748d538f7166b13390b04f4925d86a24468fab141cac24a88bdc5ba3692a22a79e81854e5b42c71216b3448a722241d25444873de5685acd630f0ea1064f26ca32e85b9470f25e5a0ab29e1e589fd1a1f4ef23a8fadc971e677a26a33093d4cc4ec9b2cdee85962830f9968ef495623a885a9ca326c8facd173be7b0f09b7b9195390f77a16f342c244490a5982c72fbca369299c51bcc26cfe751e61fcea59a9c0cf2b3cd0a51a263e44d2b1470711f518e653bce1609b95a8e5992f2510b41adca316e53823e564f2353b26d2e51bcdeef127a3a8b311ea324cab26d12055c860e872dc8524c106755b90e5191e87893a3d074251f79a26160c2b70b795a3ef34442254647a5647c47a1f0d79a6deea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block639 : Offset 74 0x1000200c0040001 0x21198e1fd11100 :=
  checkBlock 8 8 15 0xfb010b78f9620b795c2c4bac529418b73e4af2368596eb1878992c44ad5e4bc1c448f61334d899f228b2b42e0e47ade020ab2eadcf748cb442d0125cf72248da6870aae4a40443a249715e518f64b9eeb74893321041e9b013dcea428535562667741d6e4d95e5d12e79a351241c1748d23cf647d2b20c9b44833a3b1f0a34865a70c060f4d21526a907b2a497479462c45490a58bbde623a3da1f1f041d1d2d43d1258c4d6f090994d956519223cc915b8ab2649b214a308941cb690946f34981473d475e71f44c4c65a3ec1e161469b23c8d25c8faddee23c8fa2e8e92e47c944d9465b91e4952ef3024a79559523fa3493ae91f5150b0ff1396c1e02f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block640 : Offset 74 0x1000200c0040400 0x21198e1fd11101 :=
  checkBlock 7 9 12 0x809ec41d1f3d9067badc1ee027b84867e87c051f3dd6eb30ab3d9e64b8ce5b88f3ccb30ee3d8ceb72e896c04f788a243a8404852f9070747c4190a3b8e68f5ba4c4982e9bc891e4834451e10db5c1cb342816e628097c8310d24cbe41a27070a696e7612c8323e562150785acd6ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block641 : Offset 74 0x1004200c0040000 0x21198e1fd11501 :=
  checkBlock 7 10 13 0x1ad1b42c16f01475074b922b324c47c4ba3ef380847c94245f28f9124bbcdee9b079798839e4911fd2644c3c92289c1cb38585bc1c1ee6a7996e4cc69929e49916e17e0e4d9669180aac4352214d4747217df2911e5e651c934787f2441fc9189936439bd594c885c4d1b08d9649a1eef93acac2452637bcd014291d05f79925809e42f96680a1417d667ca456ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block642 : Offset 74 0x1000200c0040000 0x21598e1fd11501 :=
  checkBlock 8 10 16 0xb125c448893dc23e4b014d8879e6891e63ac2c0b3ac92e8f3cd0792c055623a25d07809268f10725cd2f3089acadd4e25c41e2253926f32dd622ac157331fc9b3a8a787a3cb129a23a87a9d66b725c43d4e2c49377bce127916620e593e4e146d11222495f33d23e5992eb19589729c9926e022029b08ba1a9eda5012ddf24a50141d0b59a9e1e3bc3dd361d4f73ccef53be427685c3d4eb31ec9784a147996e0feab8581265f79a6dee5990306b929e683a5d4e29cf70938f9ee41d33211e65b8a7599df093a8559fc3cd253596e3fbdc41c6b2f936930f92cc49adcef81859c24f943441e1f2d42886bcd1b41d2ea79484c9cc86bcc558f6b709305d42a9e0e1665d5bcb429d6e41c7f12eb74cc860291 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block643 : Offset 82 0x10000200c00501 0x121198e1fd000 :=
  checkBlock 7 8 12 0x13ceadf0909d51f0b08f26c932128535840c750e28b2137c0ed1ea38f88f2428da9d0785bccf914d4ed2f43cda518262874d9b4576fa2211a4288f2148ba1cdaafa6c1ac9b429be10e479254ad0a6b36a9de6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block644 : Offset 82 0x10000200c00508 0x121198e1fd001 :=
  checkBlock 6 8 15 0x41e0609f2f79a3cad28d1f262599be798206068b9e66b41c7c9268744513949078fa9c8da229092679a0f0b11e6f9468887b28ca72b67e11e89c440ce753591e40a42df5990f44df301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block645 : Offset 82 0x10000200c00500 0x121198e1fd009 :=
  checkBlock 8 8 16 0x3cd1d222858ad94844c45092b521808a71ecad799ee7506b41d467b830947391ee85a142466b2fa0ead53a044bca384a4e808479e69b28deef91e63cd261ed0e484909e5238f888a724492389a4a909ac91a3a44945889e4f90919128f92a7240d138889592c6f445136fa1e02021cda8925b7cad3cc93263110889266b428ac92cf3445bef97b823e2207b3b8be6b2248f6fc0488bdc6fa0ea90f741cf947a75660eedf3e5073ccad23c930ea94a160dadf44539496021bf1d799f26b15a2267588a164450979848e4b1d0f381c46027910943d0a478f941dbe0d654c8c8941d0b79a1c11e517ca628895a1be49ca4f30df8095b11af8f31bef913f3e6031136bdd4e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block646 : Offset 82 0x10024200c00401 0x121198e1fd100 :=
  checkBlock 8 8 14 0x26c06d3f90a46a6c976fcac9592b4d92b42c8b941959f29b6f8855b9d495a762748f2cc895193b44d6e2ab430855389d1d536598a721c6fa9cac95c2dbe831391fe76096498de46a6c6f86124c6b3fa5ca38b8b725ca312e5183a9fca3478fa6d2b216c6d3aa169aad11724ea22566d539524c53b4e4c29093a13116536d0ca34da171748415298a8a6f23ca2b7d362a3452149d53a432ba68929c445d3647a6e2a25454e478ea2dd152595a149d28df2f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block647 : Offset 82 0x10020200c00401 0x121598e1fd100 :=
  checkBlock 8 8 14 0x1d46fcacf343ca68ad4bcf343cda2a8f37cc242cc521744d2c51a4453b24a95d044ee1e3fa349ea8258c650643c16c7142d6e832b451a228702ccbef995a1e25e929bf594455b179684688420ca725ca39dac4814b48ba6e92a4e89966f984a145550643d390855392659a0d114793b0d643ce459c3d4626c50eaa85a0c8b81668a6d2cc12e9b2cc9683a0a1626c8f29cb31d5f32b6f8a720cb140c8d29b21444f9464242439ad3b4b826e4b1bc8795a0c1488ccadf26b538819f29ba73191034de22589f28d4dd15e69d11e37cb723d065992651823d06b385887906a306d9591241b7c88bcd36a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block648 : Offset 82 0x10000200c00401 0x123198e1fd100 :=
  checkBlock 8 8 14 0x2426d22226d0f6fa74ad09cc44ea37d3943a144ac87b7cb796a12f91091ac874286fa1e81a1c9091d879ad3af3043cbc4ed06359fca0c3d0a90a1221ea34ad092ddf21094b93a49a6c1b50aa779ac414528ebe8c851d14db1b1464dc3d3a46d0f54883d3454a364241cb7112559366b2732104f3aa3a16c9b56c4c4e89379a8de31f042a228f37c7f4396213b2b2ce42274a315251a0f3914721798df3cc832cc5b9bf1306b36a369cc840fe25418831ade61fc8f56a8de30b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block649 : Offset 82 0x10000200c00410 0x121198e1fd101 :=
  checkBlock 7 8 14 0x3849d0f2534972a6264e94658909275e7351092451a2829d23562349c278c940934be3af125f3f3d87924c9d2a41b63af19190b3c60e75122519ee838478c63d92683a0497226e15b85f0a784bcc7b47c7944c25c8389c041fe5204b1bc772dd23294bbdd1a2023f90383a4c4b4f336a8c9d0a320e027ba0604b3fa0e560fe51cf63608aa691b013ccd697589e285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block650 : Offset 82 0x10000200c00440 0x121198e1fd111 :=
  checkBlock 6 8 10 0x10308fd152e43bcc1b4b341cf91fe4aa3083a02f940d5e07b8fe9341a0e494b88890685a0e7725d6685 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block651 : Offset 82 0x10000200c00400 0x121198e1fd151 :=
  checkBlock 8 9 16 0x3cd03baa46202859e519889d47992e145a0c0d0f4b6027ca148e896c052f3ccf113651bdd0746df220dc21e23b9ac3f9ecf71e2f9222243233e51b47a0eaf3aa4c858f941cf624206b251dce211190a1f1f3da6c9092f4847538a9de6079a3b1f4acd63bc945507cd64ba9a8f907589a6e87c044bde687c7cf69b0f9475119284b9f26b0d69b2467538a9c244713593615b47cd73d1e3134bcf64bacdbe1071125e8793d2acd478a428784a6966d43d21799f221d218092b3cc3e4f32cc83a2c452924def2511f3c6467b9f21442c9ac631c47953880c850f4d56675478f920e10e597ca267ba9c7b0f244602b3059358f641d4e499fc4794e838df41cf959c3d0a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block652 : Offset 90 0x1000000200c005 0x1121198e1fd0 :=
  checkBlock 8 9 15 0x25283a4c40e46a69668381ce7aa577a3ea709d2548724e5285887a069b2ac40ca2a721e8fc1de6e109357a2621d460c35d37d135388d08d2ac40b7e5e51a9c47883bcc4264a95a368f979469394be423d07a5a4a29de689881a6ca741d136f92d49d4613a35a4243b7cad1e690c8c79a22f90a991881a432379a0e12136cfcf96f95aa715221d21479034f52d44d216facd1a0a194e8fc44f3a5a7a90c8c2229d2547d439e63d946f912d5187590c1d2628ca72048d23edf0a1c0d1f4d9ec2067b889beb304b6563ba3cb34388f47d2a51a2690c1c9292212d1124e9625a6b3bd074a877c9d174cd4689be55701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block653 : Offset 90 0x10000000200c005 0x101121198e1fd0 :=
  checkBlock 8 8 16 0x24c87a9d2902353649d15132b4ea94bdc568da3ccad22440de698966ab88897ca42528f4984a6972341d4ef308f4d9662b4f381887a9c47a5e8fa62879669b88bdd1a1473abdc859034d8534da8f2148740c8d2254e83bcd4b0927a3693a13d24cf2ab2741d557275662229c29e13234844269690c1c10e4d95d559e51e6facc43e7e5a5094e6460379ae8adf59a0f290793687905140eba8f214df59a0e4fc3caccad93c451a2544da0e599b43de4683a4c42e7a87a0e4aaac4d92653847c8f42bdd0f29d39918a5aae0e23c55b7d0759a35c3010f34ad0a6f8f34e88d2ac2461242495469469303aa468a9da269d9484dd1d2b02948795a6e2edf28c2126b4ad4e5149388d2768b1714581c2536f37b823d3a932ac446069992211118a6caba5853c45ee4aa3602f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block654 : Offset 90 0x200c005 0x1101121198e1fd0 :=
  checkBlock 7 8 14 0x11356c0c40e523dd1a43d4a3de23091221be8741ca353a527bbe483891c9e22103117c8127072e81854689c1d5a0a78397444e0e6fab65288a040fb4588be5562cc49ab410a931f48191a2659c444450e7c966df708a1a6c3daccef44ca723c1df4b43a2690c1c2fa7283ab47ba428993f3e507254ad4855644535384f953870c4453c4cf72ad2159b7d1b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block655 : Offset 86 0x1000000200c0041 0x1121198e1fd10 :=
  checkBlock 7 8 13 0xf30a92449777a4c47e5e51a7a103979fcf352a9c859468990342d0728c89a653ae1035cbca353a7a2ac932353125e062267516e9528c40d2b29cfea585bc44ca1208b25275e221278aad3d274f22dd072ac0cb4da2a6a83a47431bf1f89834909245566551827e7b48cb71565b8fe57c1c8e1ecdf11a70a5cd7430da1dd565b88d3849d4b8ab51c7c3849d4b92d274a3132f1918af83a3d2b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block656 : Offset 86 0x200c0041 0x101121198e1fd10 :=
  checkBlock 8 8 17 0x8cbdc3d8994d95625c25d2342e9ea7123126af538f625a589ef3f48d2737ca795e70a5d374335853e5a9ca772314670c1d1e24610b58b865a851457b86d4ca444c87f24c4e4d64da4e96a5d0758a763f010f7aa89b25cf724e2229c358f30112f110df4b83ce9e919ac23e5f91a62f741d0a1272f0b2f748ca51a10aa709ef740c3ac454a1b449a9507050de7674a5ee81cc43f94a819030da9b53929899ac4292e26dee83c7d63090f714e1073fa5603414c884a9c0df1735a12f740d4af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block657 : Offset 86 0x200c0040 0x1121198e1fd11 :=
  checkBlock 6 10 11 0x12581a9cb347c53bbd0720e13b879371937c8d966479be0e28d4668a4acdf96ccd3af90ef2cc8f4ea12818b323c51adc14f3189b7c4ea628f946f346e16f1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block658 : Offset 89 0x604018005 0x40311c3fa8 :=
  checkBlock 7 8 12 0x3aa3491122f1454789020da6b09136a9c89398fa852224c8959b50f28d0a4887526448ca51a70a84538ea384243113ac34993e829d2251ca423d4e2b8a73ac34f146aa41be8b26906848912354e0829cd16a747854d350f24442a42489527515305868848df89a2a4fa174d22a9924a4fc15e2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block659 : Offset 83 0x18100600101 0x100c470fea40 :=
  checkBlock 7 8 14 0x1124f9cc91384858d6788da44a64888732460a519c24caa4548be054ca4ca6d48c5b22c8148a3496a0228c91408454e1416565f4789127de2950d28091517d3e48ad44186b1fc8d458a5a228590f95d4d1e1d49121e6d42d2b2564888acad5b44d0a8386913414a7c2de2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block660 : Offset 83 0x18100600100 0x100c470fea41 :=
  checkBlock 8 9 16 0x910998aa0a4ad148aa032911a40a0a20a9145411b5743d412467282a2a8508997aa54b0d21e5a92a20b0d1cd29958992d6031f052b7e568592b42d3e4049116a9f3d8992d44c96a4f5432908d4454243d3952c349ca02f135929444e12642a5150fe6fa961b2b10d87895d3d5b6f8fe8b2562f9e23d947859169f41c4c5ec9e4f94b030a7d2a9ca1e13e8d80a1b3b8fa1609548d4b0f24e4e65b0b0749d4a905d9da0cb527dc3152028ad144550b3690b4149748d1b292722949f388a5244a941c36568f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block661 : Offset 82 0x10200c00203 0x22188e1fd400 :=
  checkBlock 8 8 16 0x3ccab45c244263687b943fa1e1acf341445be65a435ca46c2793e59c4cf384a14968ba3891244d0f84891c3d214bdd2b51099d8d64752a829093c5d23a50922485242849e2729fc72ad47626487c244fbc48793e78a143a5e64fa3a44ad6b23c484932e51e2185ca70a2c729e285121799ca4fad4a24e47988b2ac733c5394896a8910548a464fc249996c7ca7932849f20b58fa1f3b9792a264833c49d9c255ad5d2226849fce92d4748e12ecf45a4f12d4284f1a6b961290a26749b474c34a246ca3a3635a132f11284933130e54593e9596c54368e9265e25a90a728f1212435e2729fc8521e72a3682ad4a21134291b47cdb0920a55932f139474a1246a723091286a3a899cab5ac92208f45922951e2245323c61286c165b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block662 : Offset 82 0x10200c00302 0x22188e1fd401 :=
  checkBlock 8 8 16 0x13e54c1446d138a95680be44a5117293e810a98d9d284a2655882a25e63cc898f87127c9593ef339652072449532b2ae028d11341e522ae2a3e511878953a53e444e942d09484f92168fa3625612909526fca5e66904593e8123e3a7488993e691ace5889133cd017c879a0e8110779a0289829cc475133a489a3454c160e448e910b2d405137ca448a8819e90543cab10a489765a25254c548a9265491672a030720a89be63ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block663 : Offset 82 0x10200c00202 0x22188e1fd501 :=
  checkBlock 8 8 15 0xe10d31306b3f8829d491369cc124e61f2730e7134bcda7094607cd66267328c95b861a48a842649e435c21b4e105f27a1e489c30d2660a26486b8546a92125485d1213f922519b532e50729ac893f92609f42c144991e4f08ec2de247ba55221451bc44490b51a848988b20d46a9348a316678c04e92ac3a956a113246c9f829d21be831bd46a948a342a5e63aa3a4752b43cab23c25bccda4f8632048906b409123492b46df28511a3688d8eaa4be20ee523a51c550f2adc21572d08f3a65a849bef922423cab3c65a549b52295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block664 : Offset 83 0x208100600100 0x110c470fea01 :=
  checkBlock 8 8 17 0x23446a1696c4c41cab399be4b96614520c852d46c14a31661ccd648bc5151212bcd61f4b351b9459894cb493bc4af828789a4911f4af519372441ae5a93ca49695e48bc6268509b9d455c148f28cfa21e20e9591e49ca51d9093ca69e2498c244a230528d1a72aa4385119c90507f5595e48c4df28493e548ab44c1f5468292254a522aca34451b0744851a247b48c829470714648952224a955c4cee2ac4e552558d72115290a1e27df30547ad4839f291a1e49850e526f88542523788b555c4c43cab0a27c932af17e5a1ca692d51a8ec1cd612491265090758990b24e0e799beab3e82465a8eca4097adcb4e594ab2849328125282a6a46929494998ebc441d528aa12359264c88d44aae3e2acaf4249916a4295e6b12e7f16a3f90b57a4d1e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block665 : Offset 73 0x1002040180040001 0xc4311c3fa80400 :=
  checkBlock 7 9 13 0xfe5a95e8f11549cb547ba4a30955793e488fe4b44295f154149b95682c9d1f2b0b528c5e3c47f244b51232728c27e4f4f22cee49c9593f311ed2347c7c4a499b496a23e4795f2d1524abc60a14b46bc4b57482bcf39f9ad1f1fd4707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block666 : Offset 68 0x20040803000800001 0x18862387f5008020 :=
  checkBlock 8 8 15 0x4ac2cd134dd2b968a38aa1457bc422711848a33c51a3a844cda752650aa12448294615678ba4a346aa451a1e20c914ad0f988ab41c812642460ef18f82fa35d2950b33791e20a832ac8f578f305d4191e8523e04ba0ce6268391ef13f8b3878899ac2a4854fa1e8327287acd4620c5999c44ca355855d050982cb4a920a549d30d48a944a52b51e261054461e48c7cee15651a2657cb5158382951155a0b0f14af32451eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block667 : Offset 68 0x20040803000800000 0x18862387f5008021 :=
  checkBlock 8 9 16 0x429668f03e93e46aa5d20faaf10574aa52a5b1320f14564e399ca34a3d4a0d299428a123c954155e1565793c74a55526d10a8d952828a974c3c5082ad4b275991a3e952264a98287d142a94a852c244691ef174a44508fa294995182fbc51574827b3b84a2a9cba45f2bd1e0b279a3d3f9581cc693ba645aa127892a2fcc47b1255092a459322a7254dc8b2551ea58f84de128692d47caf78a949bacf158984c94b0525255932a31225aba51312a47475244949423aa0e7e4791322715414e595abe0e7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block668 : Offset 83 0x80008100600100 0x4310c470fea01 :=
  checkBlock 8 9 15 0x1464a9f283047c3d2942a972b111848951c2b5075479568e9e2a5749331f085254ea1325a92a7d4b49ba1a55ba5299591d28e37070831ad0a559e212f2b22c9f10a4584b78a0d4a0faa327cab5a90f1331f1f4788fa84ba52a3e4e105f958f64f9566706b39874a12a53e61a534a694d9cbe51d8d9567d50c4c70a1e4c883ba47494689b8552129369d4a68daf90da8787d8990f519f2e12a43e8e6578fe4f94687a650a06d7895657a6451a1e55be455b852a20c42a649593ee12ac78c843850647d3e55a8c22683a161b0f5288691e445569dc3d6a8913d09e5792a284a92d6368f959252a4359d2992d4958f84a90a750a10733591e99424a9a5b94830737285f20d425490a2ac994a96a12172a6485090c752932ad296a54b557cae0e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block669 : Offset 83 0x1000008100600100 0x84310c470fea01 :=
  checkBlock 8 8 16 0x24e7720a88952b311174852a44f3122b527e0a5f1324ac74946ab8384ad3b8687897d570522c1d95645ba51e534f10f12460a2460f2d0911ec9f52867244f35ac36b6710e990a7216ae928c49dd290a3e1a0ea74a224fa3e13371c241d0f4c851a1ea117d1a28c51a1441d393865a913c54a0d68d1e6a3244a111e83a956b250914f82ae427543cd6235213c490a6474aa4b53b92921e4fc342ad4a46bc567131020913bca50f8485597ca53c4245e24c9de0a14a4893e2fc6c8b21eab13e9ebc6261e295d8cab1ac770f64b9565f83a541c4b56f8b5214be11aa12664a147054a8a315674ad51b23635c34359464aa360e74b2ad1b88c2452cab46d6a4c8ab3c51b4ac14ee2224fa5682cc47b48d1e074aa4abada365f23c52d1b90a0a51c943f8f12f95647a560e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block670 : Offset 83 0x8100600100 0x1084310c470fea01 :=
  checkBlock 6 9 12 0x46e5683246242732bc98cae368f1e245878d0d5620aa9434973ce5657d050be9528c82820e8e8e984f14aaa651abe3707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block671 : Offset 82 0x10020200c00201 0x21188e1fd400 :=
  checkBlock 8 9 17 0x82a229096a51c9c549228286fd3de604d40c96911b49c9128d4f448ba4505052344a43d2140d62a99d9353e4910be829f33f10a9f37e4e830be93a1e414f310956a1e7f4544464a753690349ca19e71f78843cff3b1e63f881ce5193e50a489532b41a3c2a49195a1e8592b42cad82a1213e56d341535b88854d3539859d49595b0593acc27290a164496b2ba6a1e52d0342cad3c60a0ab9ce5a48a42484db2b43de6116b12345aa2a90ba4894e410f4491b2d4e50a0e64b23522839d897d2c59d1541cee12a721e37cb343d160835894e34a2c36cac2a65627285424a94f95a5a9469a1cc95952749469c9211fc9f87a0c12d061cd16a79d8a5a764ed3d909398f840d524896a4b4f6574116a4e4a92d5be214912a567352731102b5bf4d95c2ceb13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block672 : Offset 82 0x20200c00201 0x1021188e1fd400 :=
  checkBlock 8 8 16 0x20e127d26428a1e3e93b41a226d048a0e562127c93285245661232b53c147c90f12b1f11651a1eb30ad849f27090f4ecad96a9c4651f4acda213114ac4acdae12d5139e95b458a89520c198f6b31bea782a044ed2784853c7c40d27848f34ad0f74913255a93b47c2b53927d0f4596a3e952e93e43e8a9caca72a5064fb862a53cb32d51f059a24ae419332b1157c9e6116998f88a923274453d426334582a3c8ca1227c994ec7544d1f226ad8a879da44cd4e225670911a9692d234a97993b56c7e0af1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block673 : Offset 82 0x10000200c00241 0x23188e1fd400 :=
  checkBlock 7 9 15 0xad4bcf33e457a767295227685394ff2b0a93e60a22c2153725a36459fe07130f94290f20687c150954acc1427340d053e4da3e4ad1073939481a1e7cc250a3950f44d053cd6aa70e946489aa60a394a979c7c226113259fe5e394a90ff130ad3952d224ff379da0cb3276709caa78192b097c6d0689a15092cc9f7cc541579fcaca72ce0611990cacad3960a2b282cfc24251a7d073b53de70b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block674 : Offset 82 0x200c00241 0x1023188e1fd400 :=
  checkBlock 8 8 17 0x966d419464fc54b511a4b84b9d3059d915234e511b059585488372a4ab305a9cb2d268227093e49a74a4adf36a9d1522a799f21666fc4e0a7d458449164fa9d13074a2c853a9f21033e4daa122d064fc544450979b966e7310979a2a1e71141d1f72823a2c7ca1447d0315b133cd17090d6e5113849f237d4eb582a0404b9c60b2b11382a131f1192b4e53e60b073581fe3289a567ca0f153cc15e4b70a4e1c50f898a383c1493a0ee5419150a181a0a9291246c24e50838a909729f247c6b82a143ccd64f826a24e539ad54f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block675 : Offset 82 0x200c00303 0x23188e1fd440 :=
  checkBlock 7 8 15 0x139424e1454913950b21238435a0e81c2642f322670be40ea164759591a3f88b1ce1e79aad1b4481cc85455164fc7c29a732ac8b42e8f13848df435f30513d1b51648873045c95e68aa1e6d2351e245150ba44cf4489168d55890bcc9dc0cdf454f941c27e2a8fc261ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block676 : Offset 72 0x80300080c01 0x8c62387f550000 :=
  checkBlock 7 8 14 0x1e33584889aac993a5f31d12ae5089788459843fbc4df55c1421ee979845ba5e209f37ea23a912599cc958b337e76969e25b11e226b27886d5150d2065a8b0df4ca32849127491e3f92d21278902610e6891d516ab82c7c21a72976421571d394894a8897484c9d3512260a3943c63a72a55130819e3314251344c165b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block677 : Offset 66 0x200c002030001 0x23188e1fd5400040 :=
  checkBlock 6 8 11 0x10b848454261a92bcc1e24f37d1fa7a772f116789c27c8f986c4c3886b1c502425194791f49496c4cf909f56a3e8189f89c263611685a24f9868f91f246c25e305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block678 : Offset 66 0x200c002030008 0x23188e1fd5400041 :=
  checkBlock 8 8 17 0x6b2cc350520a4fa3a7c95a41482ba4f936c544ceaa42d1d2b6062546b41de60e73d4445d2360a03a92a3f8f51916e3a56a3d1324289a3e42ca5a1e9da671f217133ce0a59aacc226e7311eab434898e66b25486911234d25650540ba4db09090c15e65690d21a56ba4819e705848e923482a041e64b4aa4a358e6909863a4150d21a15a6d82945150359855a41cb626f10f3233053a91e23c4248f82aac1ce12f1308df4e502e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block679 : Offset 66 0x200c002030000 0x23188e1fd5400049 :=
  checkBlock 7 8 15 0xf323274c3505025a260a4fa3a7c95a06b4c92b053e4db1510779a2a1cc812ae0a10747912ab20c5b42c95818810e68f4142d8d62593e839f279c6c83a3e89aacc223c8d254859e66b086c85e689a0aab08f55a164ac0cdb09216a59562071d2f87cc150908fc76168aa06e9398ab40e26f111e4f89f13d415e685a0e78a068f1e2958c84791a418f33589d96d2b1b23f0b20aab8482e95ae12544aced32e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block680 : Offset 68 0x20000803000804001 0x8c62387f5108000 :=
  checkBlock 7 8 13 0x3ec1dd244c89cb5e3152ae205d2989211d25353b89ce5e283890a0d1f24251cc4b579c343f91623f09a493257a0e46a3605d54a127511e59c3c47a0ef307120e899ec7f96a45562bb1304d98a123cc9583a272d11f79a35e225a41e432b2568fbce1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block681 : Offset 68 0x20000803000804000 0x8c62387f5108001 :=
  checkBlock 8 8 14 0x4ac9508ea3e9db96428492af344c83835d349cc348c93254c7626f11532ad1e16b470b59bc24f14d62a152489bf030834594256952f186a0e48448952f31164891e4f841cde4ef18eba48695625487a564ae4e8f8f90d4ad25838424e92a51622c8f48aac245530d5990d24ef189c143c4f327e325188aa130313f8e95ef174879bc5090a6c550d81a3a45ba51e434829e68f958f116b1d20b0912b799164ac8b82a3e3e09fbce430d494b52325aa1b05236969053a5223093f23d1f1154cc15ca5ac760e2ad0d15e1d53e83bc6267f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block682 : Offset 82 0x100000200c00201 0x823188e1fd442 :=
  checkBlock 8 9 17 0x4f52f23c212e9216764592a0fb4b2b4833944a9c2559ca8883d94c8b749f3092151f0323674842a0df252e072b212459321572b22d1e78c7c25e8faad2e3d92a2b48e95b1b22c236951f656b3916f93c4d62367112b3e916f907d22d2d254970313e56a3a33bc5071321a7095611f4b40ce628a70cfd035783590614c83212e5a69b439c34a244d0514672a65394348ec265a4742ae5f09444395134cc14479c28688f5aba4fb07041a571b2ae0a41de243c226959763655c14f99e889cc4b31c255be507226f1033c6e5644c8f4ac7f4f956166ab87c165a1f287a3cb30e9485053aa630720e27e3622c7f55c4cfa4ac8490f2d62674c0c0a3969428570be45c53e3abc61a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block683 : Offset 82 0x200c00201 0x10823188e1fd442 :=
  checkBlock 6 9 12 0x79a120ab9cc4d27424f378c342ace183887a56939e6b53c4d64f89f22d1e24443d5248a0f0d424358e6ab3c56705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block684 : Offset 82 0x340c00200 0x21188e1fd401 :=
  checkBlock 8 8 17 0xa983856e3284a92ad2a43da36459dc38a3c958fa4c166731668f4363e515332ad0d83a9c29e3e8383bc7d078d88586ac49587f4141b656214fe952cca98a886cad292cd071424ac554e1664aa1f1541c3b846e12a115e9325d0625d6653c35630311e4f63e25507539074250307754a1228c9f25ca794c3562f30a93c9335696a156409f48a86f9192f3d1298fa0e9b9565392b1ec84a0693a7b2347ab52a41d232cd4612b54c353343c999150faab2a4ad5165707828730952147f2d63e87ca44a55a5489742c356301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block685 : Offset 82 0x240c00300 0x21198e1fd401 :=
  checkBlock 8 8 18 0x125415094047b5696201f4be5b49aacb14a8f3455095083dc6cab12a559628ac04ef1f09f0faa12adf21f2ab809ee1aca32548b58c4c2052a429563a881c74af2b4e920a8ec7c818ea8f95e359d31549882c7489a0aad8088d9f49558c1c20683c74e94b449c9582c7c23b054fc552648c8a91d849527ca543e65656a77058084f92356c7c404be87a2a7c905454db2b7ba3c0459ae0e479eef33e61289a5682a2a11e819ee4e6024fc567a0ca27ce6851f2912ac1014a5f259429225d9688f098a2a97cae068097c40e561032e8f2910f295559170710382a26f98e854c14889113a5134242d9be6b2fc8c80a0a74c1d5aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block686 : Offset 82 0x240c00200 0x21198e1fd501 :=
  checkBlock 7 9 14 0x489271d2148aa3e3ec6c538858a90f41c8a9ee6da2895a3e4fc56368f23e1152595e47c752647c8ec1cdf2a4918089153aac1ef194e44062614f29465630d4165a2553908341dd29329c22c7b47a265390259bdd22119285277ba3cab46c53a0e8fa0259c74588b14bd1394a3e27b2d80c34479025995653c161244d0503b91f1f82a4c414be22e0ea73dd52ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block687 : Offset 82 0x2000200c00220 0x2118ce1fd401 :=
  checkBlock 8 8 15 0x45445657010fab112658cc451e3625d5685c4c4b48f85a021b4a9205313a48f8ac743c5058d899222828694349998a3a4a47584a3c7888dc252a359321b51d2a5093c5d23c51b4760a938a9293a51b0fef185823cb48972b3c68b050d685c4d0980ab43e475809621bc732c4809124a90523684ca50156a4cbe8589f89e890f944a8455a543e909808e91030556a4cd61d2ad0811d2935691212f84c0c71224eb1520b0b22a4163a84a230147ad44be0655942788992a5334990d23e1607d4ca6a56a424cd214ae0b45808732850d42d62e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block688 : Offset 82 0x200c00220 0x22118ce1fd401 :=
  checkBlock 8 8 16 0x3c51140616ad0b142c9181a023db94f9252454972263608125e2b0520685c055a2161427f24d0b58c0dcb2b03e63b2b1ee06056c44f6559cb033e444a768e856d2d0f214892a41d8568ee0644a4e0a106957ccae2a0b5889cb0314d087d85d294c560b2b858444fae54750d0d69092a829f2b52160f675204a93c8992052a42e0aad80a3c3f84fc2d06299560b131d1d0f2aca6c050b1122ad298acacd62649f1e30b09f3da464b8952b699a5cd701568b12ac3d93e4ac0444942558ad287014a9ad6b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block689 : Offset 72 0xc0300080001 0x8463387f508400 :=
  checkBlock 7 8 13 0x4844788fd2e3a950b32663e83a570504cc1495839fc254a384c04265063c81b5311ee3e2f9dc834060a51a4c818a98288fc150f435034c4da42c97c0d0f23e85a5654c156621a8cc148dc2d038392f28d054d49ac1c146a946ace12a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block690 : Offset 72 0x803000c0001 0x8467387f508400 :=
  checkBlock 7 8 14 0x404f707f8082530540d218e9d29311325557012fc1c2260a414753a60e7c83a913013e626770f97b875448869d48923f053e6128ea3c23707829128690d7c8ab11622c731d5568dc1c894145364a96956869eef98484364297a261e4592a60b072266fa560c25d0c2959491380be63aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block691 : Offset 72 0x80300080001 0x8467387f548400 :=
  checkBlock 8 8 14 0x77839664b9e22acfe0f185957135389321a083292528dc4cf7174ca1d50141ce978a9d520f68391d809ee751fc8d82531320e5a5d1d5e255a244b6627c8559032d8983a91e6d15247c1c4a4c26f95678902f98ea9d2b0504ae623da3e0a0772fbc4df40c82c0425d1e3ba0f090f72f8ee0ab3ec060f133f9071073c50d8ea0684ba4f705f4192e1322e9d32d83c1526055a05e31d1021e5570548c3c63a2642ae12548931262f8c6df4093331829b42a60a3ca721850b2a5d246c74a348b2061210545ba50942d0189c1d4ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block692 : Offset 62 0x4000200c0020000001 0x2118ce1fd42100400 :=
  checkBlock 7 8 16 0x46d127b8933a5620519fe2b1303a4a249204974f95224d571f2c52b0508fa02851e5624063a20e80c7455a0f1121a27d02b18a81e4b1206931f1631382ab48a856a1654c7cb3829e680b94455013e66e4741527b0b1a2cc423d5a8ec56921fcb14ac163e4049f115404fe21eab434a13e5121cc8142d62772023a95a40495559ae264540d72d79ac44595a8e94655c060eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block693 : Offset 62 0x4000200c0020000000 0x2118ce1fd42100401 :=
  checkBlock 7 9 15 0x10b11f1f3dc3a55249ac4484ea4690f5482ce029f25c86a850521e8506fa0e81a2d4e4b840e6e7f43d0737cb347d426d11b8392e414a940ca159a3562e511d395013b942234b111a9f1f2a1899013ccab12621a753cd12a91e687a3ea18383a6168f9d4f90b280aa48093747d0149a7d1e25a8da1af32167293f3120286a3b2316f8193e8ea03151134588924d568dc1c27e3655a1e8ebe54eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block694 : Offset 72 0x80300080000 0x108463387f508401 :=
  checkBlock 7 9 12 0x3ac050b236869d2b15484fa3b1b22a96aacb14ac142730d42813cf742e1a8d9d5521fca122cab4351b20427e324ca925489955903058aab427e02285623589cc04f94091547d0b2064ac066e0d68e913150a344963058d89f08b3f8894063e859dc1f305535395195a6b8687483bc3e0a8940c950774e5114492a26a909f30f83c0556b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block695 : Offset 77 0x4418002101 0x40311c3fac000 :=
  checkBlock 8 8 18 0x11529cb311e14b5322b1743cfe4549146d0f53c7c11210e751b4731fc8952a22a79e82fc74af0bf313a4891ecb394857ba50d24cad4762b03047c7e0a87843952a58e853c450f70bcc87823b252491f4353d374352621a444a5959664acbcb121ae94162af90a5449d24f835a24f946c9f2ce521f32b222979d24ac6e2a2cc2a61e29d0f23de6598ce499b51d8fbd44995e11d81a566d45c0f3038ea9c7b0751ec952c51181a5693abc9f9f90f47d254ac9ea428ec0e2a1d488a0a2ea3a819c28f27d660fe6743cb141487a4f351438ba4c4ad0e58c45f301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block696 : Offset 77 0x4418003100 0x40311c3fac001 :=
  checkBlock 6 8 11 0x8f3aa3a448204d6912349f7a87370c0487a7411b1f40e0a3e602244408da83a3d4a2455b4ac39c1c44a3a48c7dea04b3951a6b206404e69120a8883ccace981a0e8f27dc2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block697 : Offset 77 0x4418002140 0x40311c3fad001 :=
  checkBlock 8 8 14 0x10540c82c1cf312b4450d79a1e83be44150d4e4e58390124df2912161538fc3e0a728f939421d0387886a25cb05989e621b210d30521cf98ea949ba561fc8727c8f0879981c6b333a7ace8dd861e52d012447321ca5cae0e17c95a9483c048391252a463e11f0509993d0d44a941ae1e95a364165280be5e6f520a81880c3d0b40e2a3a54a1a4711fc732744693a498e73f21d2b22b0315ae9838f310e4091d298fe47c3df2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block698 : Offset 77 0x4418002100 0x40311c3fad041 :=
  checkBlock 8 9 13 0x4893a56926e13d424dea24dc25284063a7a89124cad7097cfea78b12a50b102548817a9c251c048a9ea891f22c433a4dc27aa550e10243a7451a4c415ca1032b7aa243e45191272a04d61ca2e9ace949a555f07054e1e48c14f352846a1a83a947d245ea0f2e11c27d29440a223a90f1d54a898a91d4c4e13cc22454ce292a960b1f41c9585847de6728fa43bd440d152f90e79b843e8ea3f90e81a944de368587519ce583abd262bc90a3a82c542232b8ea1a4560651a0a256814461ef912b438877a88297ca321dc22432b23b0328d0557c1e028f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block699 : Offset 85 0x20c0180021 0x40315c3fac0 :=
  checkBlock 7 8 15 0x11ea541c0e24d90e459464f9f62207133cac4f22d4b1511a27b1f3ce2225a2a7c8928e28f2444cd0779a1a48c2d1552a2441d113e51a10e3b95f072ccf97089b164912cd4a9d0695293313715258f225ae1234f92952217511216b33e47cc553e2b74b1cc88c1c88be413ce248a949f79a9c4a4f946854a3c8fa0e2352a67958294ba732bca94884f19ca928c7ca3de693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block700 : Offset 85 0xc8180021 0x42315c3fac0 :=
  checkBlock 7 8 11 0xf62cd4e49963033e4136a53e5e72541c27a8f9b91323ca787824e6a7d274a57ca124ac339267d2744ec3e0f1520e21c9b2bc9f8a88f1f49120ead499094b49f10346c3c2fab54e12a5799d0f27d6305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block701 : Offset 85 0x8000c0180021 0x4231dc3fac0 :=
  checkBlock 7 8 16 0xa707993f4d46a6259a5a3e9525688f0fe9f4b43a8d245ab62b110692454e8f91f2451a28e750873a9f62a14d83c551f86a941ed130693aaccad40e16091529744f8ea44a0687a34ad5393314e9f03a964fa4a8a4a6d3334ab62b0520a1d499bccaf4c51210e751de9f4362a03e99e6a44927393cd0f4360eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block702 : Offset 85 0xc0180021 0x84231dc3fac0 :=
  checkBlock 8 8 14 0x1f258c0c58a3e2c4a7878b1818b11145d8ac1409eb30ea48a3d124e9de4548aa6d0b244ef3f847d1cf9434779f29111582a06909df0f5387ca3448a1e99c1443c891ac933e94f1598a94416567c8225630f244225630507d8a93af94d89d12ab10fa21eb14465b318391b09594a7f3e93a4990f27e631577abc445352c41468793a7d5881f66a4b43c9d5295b1583898a0f291625295b158193309b28c46d629f3e87f21ca752c55117c8568fa528579f5131542c46a2a4f95a0b3aea0638a3515434ad87a9c12f338932b27ca39a88988ac60b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block703 : Offset 83 0x4100600085 0x100e570feb00 :=
  checkBlock 7 8 14 0x4050d20413d0e8f23e8691ef51269a9ca23d0f4392f21a47a1c58a1a738489092a828f48712b3fa3e879de737a92547d2f48497cac47cbe47a2d0370c1c3d4be43cf5424e143be41d47f9c90b40cef1df3d84820b091a49d469226b12213d12879cc4893a7f0398daef4350784a1ce247c4350527a124dd2b81a364261e4ac27922f599887ce63e5f0612188927a1d1ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block704 : Offset 83 0x4100600084 0x100e570feb01 :=
  checkBlock 8 9 15 0x44ce4449ccad2127a94a1c4e624c9d1621cdea8912270ab4bf071f2404f98494a7abbc1ea5d3853a45e3e3e602424f958a6c87917425033d4d6090c063a6122d03434f52f89f9c295a1e869eb2904767f033f95301295364247ca2e8493f3d50311d3fa2e58c260f0177a1c7ca7c2969a44482a948141dea1f2f541d0321a425125492a83a1c44a6c04f2fa24a926dea70893a24a952c7d260d646d3793a947b41c818529ea72d3e564fa1e83a1c958581fcbe43c1c41492a224f9de45c9c93c0e3a86be6028f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block705 : Offset 85 0x40180023 0x41395c3fac0 :=
  checkBlock 7 8 14 0x2028d27c26b39408fe88a748f88f1de818d69327d0b8a8498d6810a383c76030920a77a0225305435392530905d808d6539df1383966912264a9291ecb31114749544e131581929424b32069ca2a1d42ce4e8ac76227944c958086d2628d86d81a9c7b2cd011291d4fe4792a59a7e2931f8d834cc509406231582a6c94a16262499672942e3a41c849670b0bea782813f1359ca452d1383c2602e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block706 : Offset 81 0x401800211 0x41395c3fac20 :=
  checkBlock 8 8 13 0x2247b7a9dc3688d1f4b3a95121f23c8b29d1ca87a255e21c9f22b0122a205124fbd43490ef93bc4c0891a62643c3cee034c54613bc4c873f8728e5113019f8e50fe44a13018b9ad5f071f21f42964a38bd487394f9448af1f487414e5498f53850b41c8720eaf80a3c93a1e4f9132727cc3c4451b2bcfa031944faf94ea7e2a729131054462a9f22a72a1e870b21b47d45512af5880db27476221034f83bd44751704b8e8ef0723e868708a9ae2e3e5113d48f8391113f93a128945c0f68a7aa3b07a1abe02ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block707 : Offset 71 0x1000100600084001 0x104e570feb08400 :=
  checkBlock 7 8 15 0x42c29e870552d2f20252cef4552f40e124151f213155281ec84811e4f9414a9089999165395249d3d117a895c543f99c913941e69687a0a9bc05c25f0ea5385499d0f2262a4ae164145499cef40c84c3e0287103979124a88129505222790ce77884c44ea9310f3590e82a262a4e6161ca30a126d0f24aa427d2524aa1290c7602af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block708 : Offset 71 0x20000100600084001 0x1104e570feb08400 :=
  checkBlock 7 8 14 0x40c43e0a7c9caa508924d011e4a727e3ef5206e104997caea1a897a872a4dc2224673950b52c9c19c8927e3e40c24a794999c47cef849d49f8a823b1f49ce5a59e50343c9495243dc27ac16029b07a9f32b4143e4eaef8a95b486160efa58fa7941602af0af394a5c9e0223a7a8da84a9c7a9f270c061e22b1d2bc8949ce523a709ca93c060613e95bd43d4e159c061687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block709 : Offset 71 0x100600084001 0x21104e570feb08400 :=
  checkBlock 8 8 15 0x1c29b244434ea2129b469c335216808415c2878797aa06b345421ef53856684a2a8753974f920a3a90112a43c0df20279b4ea870f23a8da9b2bd129321a384f98a8f92067cd3d3b06d3aa1d4e29f093d443d1257c1616a51ea4ad0f2a60a1026b3e44acbe3e5363bd25579e50520a3aa249527e2a2bd03858f920a84882a962a72a53270449ae5247e0a869f27785d1f2ef40d058aa6c9582e92a82cac9ebbe2aaf42d260931ebd42252252ced4f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block710 : Offset 71 0x100600084000 0x104e570feb08401 :=
  checkBlock 8 9 17 0x1053b97c1ad3a808394f94eabd1f449013e4ef1322a3e53a0f587d0d1f475031f31380a6c274fa34843e027d4d880a870f4bd0e0ba9d4facc2c61211d3f8ce9120af52c4e12124148d7a8a719c7f709cc1018ed0cb3538ce1ea9d3fc4c70abe8e21a8720a86abc404e68aa5221e72f5094a762a234958ea0ae10a72550f949c21d63b0940909043d664b539c28b14e339623e9013bd1d42d0e8d2bc3987f8996257a762222a818e644a9c671127f0848fa4b184672a62a85a1d4a50c4a97c4048b2761e85c4c395154e888c3e0285a1c438913d4d67f06b4090e07c9ea48c4cd69d44abcf707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block711 : Offset 79 0x1006000c01 0x100c470feb040 :=
  checkBlock 8 8 16 0xad094bd6222532d6fa0488a4e52a2a25253295ea14d1570a3c9b84781d91f4b88a6e4e29487a56694a6267ac34295093851e14a8f434e174909244e1474214f249d133e8f98e9c31122610a4146f47a6cf2ad09b8795b4ce26df80887216811ec9b11547d0519d2b1dd360795691a39296120c2ad235c28f136122df7c8ad74a523a52989935296130d7b9d420b1f3dcb6122751bc791ce162270b2168f88886a1f3b20a8691a0a6872447347c2dd221e1cd3716e2647cec3991a479f32b6fa9c07740b847d519222e851abc9123cb21f48d2226fb84f211e9114b131d21ee2ae17b89da5685a3c4694aa3256df22242c791bd1ae97a85b12b47a267095ee937c0ee8123e76a3226409467b9edf29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block712 : Offset 79 0x201006000811 0x100c470feb440 :=
  checkBlock 7 8 14 0x8d4340ad4249a0a4d8b19691a86c6c4edee3de220732d9eb058da3c808631ce367b933404b123c42bdd163dd36f3115399132d9230a713459364a4435eb158dba48aa1e8e91d4550d48c5b3de5624b053a4455d282bd4b18d886c3c4163a46a1b1b3dd36df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block713 : Offset 77 0x804018002005 0x40311c3fad140 :=
  checkBlock 7 8 12 0x45496ac444c24d5ee98a8f344e023a5623a4f30f649a6e79b7dee2027522a58a4c215e613720c9dbe589d2f724c342928d435d23a4953bc8d886abdd28e9be938a89544e0224c3eba43cc93254fadf589cc49e46828524fa3d94c10f25468fa6fa2a49e1a757b82032779a370514994ba482a2a86bdd268f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block714 : Offset 77 0x804018002004 0x40311c3fad141 :=
  checkBlock 8 10 14 0x3dcfa1d4b12350a21a9492a4ebddd227213a4b74cec174fa86a3a115429027d435624ec6c435257b87490c30922f746d3a7b3bc4c9391624aa5385154340fa86a1cf6459d5ee1498aa671b0808ecfa20b011d3153988ac6dc27b9050b6f752cad264950f25487c041ee46459ee1d293a668ec5637371153cc9143d2a23715748e17b90f2b4ea3c46d46928a31d289c6c1d31b579ea8ea4c3e91e28c8f74a762a2741948b3e8e94ec55055884165a22cfaf308b7aa3e02ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block715 : Offset 79 0x1006000809 0x120c470feb440 :=
  checkBlock 8 8 18 0x22d623d9f407d58c35d24ebdc0fea3415263a9625493a748f322ae947542ef04364ae91c5094dc929d286bdcef3a81d4f6959e674c14f5105435092dc9c6708dc252b288a9829c286c543a6563dbdd0b49847d4643a66485eb390714550f2464a869ea77ba53a8f046c828519c5d152a4a3e0a153053d4104bf0d748730e91d31b37e0a86a4e2a1cce904463f4939a1af33bd62076693a434833aa5be929e6849d35f2ea515d286a3dee9b10d1627ba1adf34872a1a7abce724b48d43496a1a46a228da3c4da36469057a88b77a1af3848798e73d2343a8e68f0f33dcdf44cea38892488ff0d079a2cea399de8a9ea38a75d2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block716 : Offset 61 0x40180020040001 0x48311c3fad1200000 :=
  checkBlock 7 9 14 0x24527091264893af522a5492ae11d24e909244937b97c408ad37c86a2a70bdd0546c733a84a902f71458092a749dd3a3fc4c1f5c24050505f245ee39a0309384ea13c7a8ba4a8798fa4ac75c273498753d48a9e6a1b853a8f0e11c31b2548492af30f58d8f34950d2121cdea9fc6c8f8fc152612a7d1153ac34414ea6f9e68f80844d1f34c444c6870503cd263e91a3dee9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block717 : Offset 61 0x20000040180020040000 0x48311c3fad1200001 :=
  checkBlock 8 9 16 0x81829df1312d21c8f7491111e9b29d5b093d4446124a5ea1ea80c4c6fa9dc33310b42622828444ee77bd505405463bd134055a21e89902f542d016fc741be734dabc0ee3638446d0a3d5be519fc194fa86ac4758992b22c384ea4ecec1d61274c9c859d24e9ea7321d1e2230508f84a3a6fa1c8e85d1a622f511e1ef312848f275be74b854e5790d22247d1b82871444933d4a7435d24050d24dbe7308ea13013a87ac950149a3d360af3cc45252c458a3a07da6ac53d4451d8dc24f51d30577944a2a567ba669495e2c453bd50543636084c1526539df1b09b809ea29e0a7bc451e07b9d51e53a1a9b11b77936af56847a1b3513a7bc44779ee932227b88f11b84a4e0a4e9eb49077a0a854993a89abdd25f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block718 : Offset 61 0x40180020040000 0x20048311c3fad1200001 :=
  checkBlock 8 9 15 0x26c8113677a36212033ba50a92a6e0b1f256f747a4c227113a6ae4788dc448da3c469c282a52e97a8e92568f7ba9c10d3e94f0546e2226cef46dd2b1051bdd0d588ea8e926404809ee43c24125469cd2645bd51e3d4af2c51377821af33bcdf8ea1c1a6520792e91a4ea1c69436221a63af5539094a47347d13484f70f57b8889e4f725602930958e91aa71d257ac5361ea80a5a3ea1a24d5f1110d4251a3be364048f926f508b7aa5af788a3c21a9b1f495809eead03a96254a5a56d25ee77ba424cb68d916404e97796212195bd44850f3a5ea4de127ba2d4e11f39849a351f494344992b1d4dbccbf23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block719 : Offset 79 0x1006000b00 0x100c470feb041 :=
  checkBlock 8 8 15 0x10ea52547d27421a40a1d4a10e732052a4e9ac359de858359d50b40493538f940c3e61ea724cef8d8a1202a70f9529014a94273095959de4b60253a4e0e85136213157791341c53a26f913a8dbbd0b8794b1024ebbdca08ba74d6ef13b42c92a8a7ca1283ca4da42e1aa726e02a3084c360e0fb1b7784993a7d1153860621a53275f29b089be5368587d44c2364b4acb50d8391b7799e5621ca3043a750d384d7073bc9490b8d91b86a9c4be06275f284a0a21b15174fa1b47d435129b87ba41d64a42d0583a260b30306f4d94ef99589d2850b415ca113539264da0e6d11225493539c24dcb4205464d92a829f43e8934da7602df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block720 : Offset 77 0x4418002801 0x40311c3fac504 :=
  checkBlock 7 8 16 0x98a0674a4c7513da48da890fe3b94e499117981f61ee9127799c28983891a888ef1f72a1e8ac6c3950f3cd1246ca60a1b51544e0224b1b4a5171399287f29c6795a1f1507d2568a9b92b70c05f273125809d28184adeee9528e91643abdc70a6a88c062a1ee8d4547f1f49590e404ef2721e809018ab85f29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block721 : Offset 77 0x4018002801 0x40315c3fac504 :=
  checkBlock 8 9 15 0x7c92580a365722a29444e4af7424a194af948e1e7291180c34ef01164b89be4ef87828c8c9cc541f46d2364e3f9c2f980a7439a1a203373be121b44264a3e93a80be5c224d2343c2a50384c349d3bd0e1cd0d2063f88b9c5233e61a809df093854ef306f24cda1643892a7f19c773e905455273cc8aa0696b843aa1e4560a7c9e6739488989238c152522a819157ca5b39125254a2b8513828673bd133fcac2960a849df0f14ef38d9131f2519e60fef340d4b250ef3e4ea5192f1dea387c553a0a581a2e8f9d5130ad9bcf7938fe1fc8abe5053de272b082a95233e6b6539ee1bc81a952389a130f1ee84bce1ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block722 : Offset 77 0x4018002800 0x40311c3fac505 :=
  checkBlock 8 9 18 0x212799f42027d284813f90f20a86c043953ae11ca873bc4c1dcde45877438871a4e5848895289d709e70703bc248b4093a1028b43a3643c8952bbc398258f994c3d010a398b94da3a53110f394daa31a61a4688f91687a028513d4291687ba441cfe4f51b87a16f311296822e4a359ca40a0af30ef3a50579a14799d254a2a72a8cda46872a8ce910235bce1a878490d081849f24ee1a212839ac8b4ed0b46e1e850da41e1a08582a2a7323484c361ee9046d3b42d1326a24a2a1ce646926df1128f834a145d458859cc96a043bcd639c6c24cda45a1e7ba0f0d84bcd4a41c37c8521e84bccf941c9a41cf337e6e7323441c9da128d4f64a2365a72ca5c2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block723 : Offset 79 0x1106000818 0x100c470feb241 :=
  checkBlock 7 8 13 0x2450e21a469c46d21d1e5b0e98784f8988723c912d84493c911eb1321cf9958e98d88fbcd072370520ee944e167310d858578e644c14e98da4c0da852f86d21e1a0ea93224e60e938a34752247f1cd3a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block724 : Offset 79 0x3006000818 0x100c570feb241 :=
  checkBlock 7 8 15 0x732063bc7f06d39a3e133d2747c89d4f4f98aa6a06b8ac1e1b391ea81a0a468819ee45c953a3e52140cf786a449e822e85244d6571ccef8d8829ea2cc8b36cf48d479133d5154e9032074146d0745d1512f8abe50586c3c4f46d43ce6213330739e9514f6127c9b4e1234894793a045c951b84a3e0a2468d9b4f94e5211217bc25078684792243887c951b39a43530d64f13a47a2deaf3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block725 : Offset 79 0x1006000818 0x100e570feb241 :=
  checkBlock 8 8 18 0x2170d43ce48916440cd68dc24455023e489424e13a8468ea8111597a16829f30d83848bd41d612489ea6b1ea1d5df130c2849f244c163685072abd2f22a8721a709643951597926f59c886c0c83a23053dc445caf546d1220a7090f0f11d51d0f23b053867a869ee7505d1c9ee438ea9108b3ac442074b3587345c1c819de1ccef27a82abcd71b8489da368aa8e70cbc46d1599c14f77ca3c398932448d8d9113e53a4ad0b46d1f21a48a364690211772a231d3d53a6b0da398b29b3884dd07849c27c9cc3dd0946896c260a4f5ea811f2888534f94d4d649936f741e130d428f703f8cc9321ce70b09ec3488b8443bd67210e429ef337c8712068720e439de9ed2c7346d0b849ac2f8e640a2d1ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block726 : Offset 79 0x1006000c08 0x100c470feb251 :=
  checkBlock 8 8 13 0x4351141c22687869074251e87ba41bc92a3e0a4b40ea3ba4a2641ca39b9f423d0e41cea3e50341d3587c362a08aba4e581cdc122f5123039c90515ee941e564450772c361689044cedea21ea337c5d7c90f22ce11d5d2083965ea70c8472a8c8aba51e10f3dbe4386060893dcbc87a8ce97c9eb150e981c2d5e9d10208943e1ae920511438df2249d09b43c3c43a0a86a44435f251c9121c51e7ae17487d849d51ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block727 : Offset 77 0x4018002021 0x40311c3fad944 :=
  checkBlock 8 9 15 0x2b844e0a84d24e9379bf1b08dd65ea72a228487d2360a8f0729eb5b495092ba270d05d3a4ce3a51d79874bd61a84849de63f8e53ccf56fc6c396b68ec3417e563a50977a3e0a93070ce4e9798df1fd1322470ba5ea9d0de1467d47a6e4391f1d25786846d0d1ecdee92143390edf1c2089434872fcac22656ef3390d2570324243bbcea8f49895c148ea8ce90759594646c95ba4af0d033174ea73112126e943c893390548477ba4ea8f3f8a490f445d28ec0c8e9393a4ef87bd428c748d651a3d132cbe53b1502599cda6f8224a9438fee9878f91bc8910a7f081924db0937de6164f30596f9462247f79be4174a31c4b24481da1e713f90ee94e89b93b879e654a2c109414da74c950d79c0c40d053cd237ca1e0499b47d8aa1f45434f574cad1ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block728 : Offset 77 0x4018002020 0x40311c3fad945 :=
  checkBlock 8 9 14 0x3e6269d13a429fc8b24cdf21c8a8204d66f21d3aef10d898899fc87838439ca7f77a2421635bcd0f39438a1d27278f33950f21ea6224368fa37a747f458798594ec9dde8f047a1ce17a8749f4df0ef87a0e8f7c87f21e8921ca313a0e6e944d421f43fc35051057497c46cfa424f58693a6b44c1cad84460e7ca0ae995874a272b28d098dbbc40d1b414e943e0e8e8891fc384b2939589323a3e449ba6566b1098e9d31b77a3e2a2230d2721c51250a2621a67245d307049ba5093f824656e946cdf81a3e16af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block729 : Offset 73 0x40180024401 0x40311c3fac9240 :=
  checkBlock 7 8 14 0x3e60683a163e602113033d5073e61a749291f3073d4e92eb7c7093d23635a1709384ea4b4839d285c352225b073d50b424e180a1441dc27c9de849d20da6b42c893a90720a70a22514e183cac86c2e02216811023aa25ca8f1337c87792c8dbe502439170359448994a1b0b3e60221683a0436a25caa320a0ef889a4434d248a0e47c1483a0ae1428454dd2f2131b42c82882c1e16405be849ad02ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block730 : Offset 73 0x440180024001 0x40311c3fac9640 :=
  checkBlock 6 8 10 0x1d24d8f92b423e0a28a677cba656474888a323e3b093e449df2e98dc5420a4162283cac7ca6d1e5694701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block731 : Offset 73 0x40180024011 0x40711c3fac9640 :=
  checkBlock 7 8 15 0x95ba4df8ba46f906b9fc1492a4211f2b3592a3e5d3031ea569d2056cdceb253a606828730577ca071b434338339b50d1f5f28292a4eba44a60a86ab482a1a48d053a5f22252581a3e57151212b49595886c144a4c2ad37e2e0f28f484ad25429e6b3a92a1adc247b7e0701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block732 : Offset 73 0x40180024001 0x40711c3fac9650 :=
  checkBlock 8 8 16 0x1011d28908dca60a4451b274e174a02ad23619cad3950195a5448a020ea6d1f494a170d44840a8c46d0b4765286c1482a1a4e9c2e9568f92051d28a4290542d47013947090940ab52a6b2968da0a48e0299852ce94a6067b07a98d038a95b1b2a6748e981c2e6e29652e026b121809ec1d2ad1da175303ab850d3a62a7292180c0e0e1ea828f54351d4452f8391d38607290e147606444e1255ea1d25f15a9582895414e90e970a5e94836b852f5151d434ce1aceb1b7cc54385d2888ea3d50520ee192c2c8e9f27095a454891e4f92468a9128788a0a105484c31d14543a52f520ae183c06568f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block733 : Offset 71 0x100600080045 0x100c470feb34900 :=
  checkBlock 8 9 15 0x11f11b8a8f38f9eb051eaf71c2799154255ae907cc56567a83e50d3a8cf153ccf24390d4ace14c4f57bcdc0e582c7ea63e44c4f54863e7c856aa4898ac14829eaf79584c65f2b21b1515a435e6889bef7396065f07cc16369784e63b43424e53a52b8183b11298a3b053ce3e3849192f95a7281be62a1233855a3f9dc84a0a93a46425e70321a8a9057a91570cadef25024f5388a4a70c563e7c84467ae14a4ad3dd2121e46798909ef2324a9ea427bc54415e68a88ad15eef995915256938e1a7c8cdf14b8e9c26fbe6070103a4ad3ce4e90a8b2b82a460f5338eb111ea848b2939d2f9074c9cf947657058a8f9414414f2449527cc44ad11d44559919f284bce02ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block734 : Offset 71 0x1006000800c4 0x100c470feb34901 :=
  checkBlock 7 8 15 0x3fca49cc8c40495378fe77942f91f28a9c2445eae905994a2a749c2404f71dc5f21df2207151018e9c24ddea74be4badf0d63b9f24a8396227c9d3293cdea01dcfc777a9ef1140cf90f71e5bf012542465a8aba5c27b03de028892b293a5c2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block735 : Offset 71 0x8000100600080044 0x100c470feb34981 :=
  checkBlock 7 8 12 0xbee91ea8e9ee808488f26f3dde63d5d27b0749ee7a90979a9c672f879a12693a48aa36f9404753fa144248d1fc4c4d2549d3117b93f24a17d4f313a60aad053ab5ee8da2a47cf727f014547b94556e029cbe64e1e6a747cf9454f77a8248f73f4c410124d0e2e8dbe63adf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block736 : Offset 71 0x100600080044 0x8100c470feb34981 :=
  checkBlock 8 9 15 0x359b4892144c60a12f3fcadeead2469787f19e56e9011d2ecad1a549126f1fe7e414959ee74a4ef9979272a47f29c898fbcc7a83a60b1f3bc3a4da8a824e6d9fa2a7ac163edf3b86b1bf051ece9082cad5a3d9bf15072c24f582c7cde3a4f51e6449cb1125e74be54e1f27abcc29de721029d226f798ce5690a779ac4a51595829deaf34544262a53ab63f0507cbbe2a3ccef8f8772254ee92bc6c4a480c7cde03d653252560b1b0ef44636a1a9c67428a4a3a77c1523404224a94aca44a9fc3bd1f42a9de64247f11b8a9e6ef0a3c6d293ce0b1f7484a50529cdb3f1013b882c05f244a63170fe53bcc48602829d303040e5343929f27a9e60a79fa2b058fc6dbe73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block737 : Offset 73 0x40180020401 0x40311c3facd250 :=
  checkBlock 8 8 17 0xa13bc85b7c85a8c4550785a3c7c9ca77881a0b0748c82be5be4155a9101be534f3bde62367ca0e809d435a16f34281d36f3bcea869f282a3f1b12b0b47882ba450e3635a1474a0aad42d2211e779ac979de8b0753951e79c2d0f090d26f86b09e7ba2243a3cdf28e0220a23d1b4d236848818092b3bd1f37e232326645a1213335d15df070968491e6fa36f979894a0e888f244946223072250e8108947a35ca1def30f924b7c7b9d25488d9cc2345d35a04a982a1522f507290e81518174ad40bccbe3784b5e7234544a4ba56c1e3e2027ca2a41d0145652399ac8a8839450140e530b4ddbe101a79ee061a59e64f16e3e6b0909d4c2428d62dcac328ea3cce51bf032e9cc35a1d1ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block738 : Offset 73 0x40180020001 0x40311c3facd650 :=
  checkBlock 6 8 11 0x23e771fc22cee3fbbc93a3c12a67394ee7784b4140d26b3791ef33ebd423e164584777a1c1bcee6fa363f80f39ba1d27adc2c6b46d1ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block739 : Offset 70 0x240c00102001 0x20188e1fd649208 :=
  checkBlock 7 8 14 0x45a164b03d1548b3597c42dd21666f51cec4bd212f9d2518e97ca6c5990341cf5184b34c64617d072a531394b388a1c569094446937d1d3d6460a394c753342c405168ea5685b960e080bde5a8ebcc45a8c518d6df7c8a312935b7d66810b32044611d2b5074a4e53796c13c43dd30337e4640d23a586f18c3dcb2f9959acbe20e5b1d41e46f1d5670b43a3c7289197c48966f57490f20501226f5475f29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block740 : Offset 70 0x200c00102001 0x2018ce1fd649208 :=
  checkBlock 8 8 14 0x1e4a72b6fc344dcf385a3c4a61e74a02859de1d279c2d1f0944c8ea749c86322de6174876f95a41cb33a50b46e120b335a140d60a8687720a869ae3adf0d682a0ead408e54d50d2527990d14b35acdbf1d4ea444161e889ca56a3a7988fc8d3140cf9849294c4ef47c919f3098d817cf2ad3a487a8c428f34393105994be489519d25737e1a3e4e51f31d4ea6c2cce99c9524ec439adbe4ec87a227ca0a9b8d8a344426d0a51bcce5216414e5152f33791d918f3216e53e51f8895e1a252851f244b7ce506f92cd6f309612d3092dbe3890a4b5e669017461969ad0a6fa45021223cba42525b1ae0e749c422536a302e92cc6359461b536df4e838966549123d0b641e36e505d728d679a1d1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block741 : Offset 70 0x200c00180001 0x20188e1fd64b208 :=
  checkBlock 8 8 15 0x1ec1e53654a3c77146f51c21cd520e67b23ca344c2c07586ab47337d364094622473204ee4381f2614386f3ca6c828875190915c2226d2ba8d368947c0437c3a4be9b2b4a32b9020873da56a92b43aa061d6461d50e1e4f69b47bdc14674be65207aa30b2474f238b7c89808f9394e90596f946839d32918dea146e51d430be4e97090721e44ce181ba4224f63e47cc04f74db7cee394751bc40d2d4860272c742c91141d0b928f94a5112227bd1e02f507ab94f274b851e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block742 : Offset 70 0x200c00100801 0x20188e1fd6cb208 :=
  checkBlock 6 8 12 0xfa7f0691c27f19d022b9ac3e602ef27487049dee6f224ae0ef7c9647121a37916779d2874ea6c3f927448de0de6b42c7f275077090b43807729a99de9d0d6225df013dd368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block743 : Offset 70 0x200c00100001 0x20188e1fd6cba08 :=
  checkBlock 8 10 16 0x79c6c6d434e62b9bc33857378f68f1ea819c27c88912386bd5131ec24a6f97be4d62250e226708e29092291c0c70be488bd5d20f27491e44bcc1c30f445133791e43d114bd133a646f58fa742990a11d384de9d3d83d5093791e82bcc89b7caca267a8fb112551223a878f6369e4894a48710343a3a708a4a7a9c9ea8f3ca2711047509479e4ea948aead23a869299092af391821e071d23a86a2e7a81f64e7aa1e8f43c449506b39a1a4784751f0343696df3cc799be8bc15137cc041272f9123dc7cde15a6f224f31e61ec8795ae93ccde5737e1a3840ba6f93bcc2f8ee1bce2868f6e909111335a1b013ccf6df4e8989274464677123809d27c85b82a6e2d7274c61b2b1f2404f61f26f26f11435e691c0d1ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block744 : Offset 70 0x200c00100000 0x20188e1fd649209 :=
  checkBlock 8 9 15 0xaf26c2448f59c2c57946214828d654a3d37011464d9225090210137d05959e6416069b12b4453685acc91478caf7075399ca389461d29196897a0e4a92c9105492e562ce16519373721659a3c92925799ca2a50940ce93ce7a8a8919689120e6f8ea08e612cd2272a063b292ea9c80891c051e4ac969ef01798792267b1013ac541ae5645d1543e02f96f8951d44ac55d225442e0e8886b444f9809d28f578791ca3cc1c969eef91e6858eae9072a16813a475359363e4793a49b2eb7c7c831a447535a3d4e1169b0f23e91f011361366153bcc8107b41e7294b95469d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block745 : Offset 88 0x1000c030001 0x8062387f5c :=
  checkBlock 7 8 13 0x10f2ac222733790e5593e10d8fd150f27d5a08b87a74892ac9f6f821b451a63e4fab50f09acee3e4b8d61e53adf89a6c4f8ab4a55a0f214c852ad1a736fc24274ab83883cfd4609d8fa2c8d5688d4ac236265195a8b11a25cda2d8f2732ac11541cde492651646a75bee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block746 : Offset 76 0x1000c030000001 0x8062387f5d000 :=
  checkBlock 8 9 15 0x385132bd3d0af829c26f9467d1ea8d24e70a1e57ab487a42495224387721c9f0ad26e52df8991547c9395987a3f411136fa5b297a856a3c4ee3289a4e83a3e82b7ca37097422c6d1e4ea2bc73948750f290bd4e1478f50fa9b21c3eabc3ea2457a9de20e6f5384448fa7087d51abd3a6f1393d5272b8af789c223d2144d293a92712d94bd447b847d448939ea4fa447d10b1ad1951a42af11e8fa26e14ec8c2260a2a50740d275789d29c8728dea2747d29c871570528dc23d4872bcad0a7a2a6e732ac25c9f1d4fa28b1957a762711 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block747 : Offset 76 0x1000c030000000 0x8062387f5d001 :=
  checkBlock 7 9 13 0x37e263c9d41ecf26f946e12226faac8988f28cf2489120f2df28d2907b23ca33cc44917a889ca5110df9c94544ca3889e5c28d0224fb11274414ea4eb7d135588f2150f11e87a27070571ec97214f189847956e182b7c4794ea346aa42265720e1a22651ca5e21e4975588995654b853aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block748 : Offset 90 0x4300c000 0x60188e1fd7 :=
  checkBlock 7 9 15 0x8d21682a0e3e8a6a52969a49e9f62606d234ab89ca47d7aa641449985899a43052ad1f10e55c2e0e13349e2644ca38fc15236fa9442c55c1dea09dc4e3a7d20e81a4485a4281abd324350b37c466270740cab52a741466fa1a4fa451a216912bc4389d579bd3242c8cc4c4e492849125093247916872ad0520a55b7d4aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block749 : Offset 90 0x10300c000 0x60588e1fd7 :=
  checkBlock 8 9 17 0x874f486a0f1321a9289f14a4fc36261c2a904b6272938521369133e90650a6455a1aa58a89495646a6443a1a4f9568791f1121a55c1c47c9f8691ea385a241568d6f85190e16d1e8d54844a1243a168f1134591e398dadf528122399ae2647617292168f22a8892eab4ca9c444f24494623c897091121edf5583cc4416e228511f4a62283a168f21e21e6b89922df08f9bd3648a8d1a1112c9c251ce421a8a9750b44d1170a24a92ad4a56c1be2b0f42c99a17072428a90f42d224a435c2d5f251074793e43e2a94a1683276859072ad0b5292b2570742d5e48a9c15f398e933889164b847cfa39a5311a287d12b32abc8d9794a43ca555c4d329d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block750 : Offset 90 0x300c000 0x61588e1fd7 :=
  checkBlock 8 10 15 0x23ca92ad1311a5590708b70c7d0b20cab0653495688c4d320e295c7d0b10eab089a4e5727d078fc354a8908f10d2ea223ab851a2451311583a16af23a46a26e14c88f9568ac442ae322ad1223cab4cc1c45a7655b7d4aa72b48391f4c5076f91f1be2362256c4e5211adf2b4875588fd0470c1d292b51186ac4385325289ba52993692987911414ad8585155e99294264a98a9572f12270a4e79087922af4c9c237c852449946887a662a52c4d3a24a50a0e8d2ac12f494bb29488918984ea528a9ac47c2d5e455c29922252e0e1058687389a2d1523dbea553883b84214529b4ab43cbc4bce14ca0e5693a14a34936ad41e1a6f09d2ac874da0e2b54b0f0a79da0e23556089ca4d7111bd474d8a2a2c9d4154a15994c4cab1564ec550570b7d6303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block751 : Offset 86 0x200c0005 0x20198e1fd70 :=
  checkBlock 7 8 15 0x6fa6a8ca743cc35050659b91655a0a10a7727e1b090435ee81a028b0de4fa04ab04bc05564e61a798a90d089a5c7d86a4af712e3ca263ec053a4143a83793e6f9e4e982a043c80de6da69e4eb0d10128e4093f053caae129b06f3680df4f3de0a6d4353784822705379b482c25461073793ee911619d3f0508b81a0a3dd3f0d42a944693e3b92e3e8ab4151628b034053ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block752 : Offset 78 0x200c000101 0x20198e1fd7400 :=
  checkBlock 6 8 11 0x81474f12323c915409e2af21ae1202788e90793b9bf013c53641c9727dc248aac3a923276f18aa22073251d2809ee8f488f11153c923446270157903405c299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block753 : Offset 78 0x200c000100 0x20198e1fd7401 :=
  checkBlock 8 9 15 0x22ae9529c25495e3cc0d3343c2ac792a613051054088ea4a4b8be9138492c261a09ea3b59829e5e2023d162a810514de79244df4d87d48c814555ef14c83b9227910544c4f445078f8be12c3cc24e16fa5d561b4429093c9533d0993cabc7d3844261a0fa812ae2b1322a22a99578fa70c14eb010be3851e21442a6ce13c53e0ce998409ed469f22ce1045c247b3869a8f528e11e448de232902879be910ca8681be9b25c150d78a5c4d9223c882a449b78a64a53581b51e42a947d2a408552a1ee91f62a1e48d2a61b130ee4b84151123d0a9b4f840a7c85a3c0764720d1e8b52c2414a8b27ca984b84eaf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block754 : Offset 78 0x10200c000081 0x20198e1fd7100 :=
  checkBlock 6 8 13 0x44ca92270711540a7c44d0743c7553840c4c87c2d2b4f92ee92021f4811ee1e3a9c24452e244891dd4e1e45d11339a4f110a739ba53e9904dc44d648a0287a4e4fa0e0e6991ecf213353c3dd2df (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block755 : Offset 76 0x408030000005 0x8066387f5c600 :=
  checkBlock 8 8 15 0x28c911ef0f049d3e3aa271125c3ab7cfa47c91c94a73a407793a8e721ede29f37d2222a9ea168b20c2ca8cf107e6fa9d4a27315203110791946f3d8b69594f0f09137d0135a561bcf688c4c586ae1e46f518f678c2d5f5b22683a1e28ca3c3ca58e995c1c2d8f63c8df3e8794a49f1ed5f1337874c552d4048788fc05ee7494114626df22a879d27c9c294c1d023e4929be749f30f21e90c1c1f5ee7c84092273256af94a3f139189f0656f93f1314e166024193e879cc404a73591348cf6af88d149da2248c8343c919383c94a70c552b25c910911d4d695a9d29898879ad2b23c3d94e3e91e752455f2f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block756 : Offset 76 0x408030000044 0x8066387f5c601 :=
  checkBlock 7 9 15 0x37c8f26c6b0226ba78953136f82c9137ca3e92c548aa3d3327d0b518a71531542dd33b0288f7549f311428a70ca59244f95251e25f0f3dd3323c911eca93e5be115379748523c5067281244a9749d44f848cbd1e2049127d463e4912a5072724893e54c4dbe435214e454c55d2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block757 : Offset 76 0x408030000004 0x8066387f5c641 :=
  checkBlock 8 9 14 0x4da168f05f6f885c75117492251888ba50737ca30a3969be91af98c48952222918de5f26d0a136399e51e7503cc044bc4dbe09b9ca8ca927278a02df10b9ca5a90ba63a09b519d297c3d0d7ccec53dd2519be47a0e44d071365195311a287bc4448c4cf941e5f2901b4ea41c445d4789ca0f012454624f0d44cf741c89ce41e673116f86f91e97a0c44e5a9174b8487a167c885a3c7c8a2a42511d485a26e13c9ee2210291102e149427313709ec385299c91588c2d460ba3c885246564b28e7b9edbe28f1349ca39230f0e117a1e7b9ecaca228791e96a2b2b08d4461e949c251c2dd29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block758 : Offset 78 0x10200c000010 0x20198e1fd7101 :=
  checkBlock 8 9 15 0x82a3c89c450710a19d2254ba43c60a519563c64a132f12ae262a4ab09da15061ace937c8189a3e83c3421cab89a3e83bc62a1528aa5a83c34ab0872ac8f8384fa0c46c4dd2f185a244f86d41830842e1283368fa489d489478571ec87a5688a1c9f036cad0e6fa224f97c27d114e4916fc4c5489f448d6838686f91f4d09092282b7cce2453e891ac8778bdc419e2424f174890a126d11341bc5be3c46120485a3d5e4c91d3c42651f2d488424da7527a36a2b0f24427dbf2d10f3dc968da3ac1446ba487a9a3c4560e224f91f315424916f8f72450742dd30d08982a2a749324685b4f92d3a50b48bc50aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block759 : Offset 76 0x408030000001 0x8066387f5c444 :=
  checkBlock 8 10 15 0x3a9bc13ea7968e72910e516262460204d3ca0b3d3a93d2442026b1dc971cd232d53a044890625a811bc37976020e99394627d3657975122448327d4ef1088ce52b43e2643d0614548a04222df244f24baac1bd1f2be0e4f5276fa3af180882c050b20a7baa4ea0ce20adf4e4ab8989f4e4ab80bc5127d091a462685a22879060919495cab24697214871bc8f8de6f90ef1808152571cc9f9491ef708793d524f9ee4450f2ae724791d2528e9bd2390c04ea1234bbc512244489944ba3c1c3213c92eab10e48bc54e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block760 : Offset 76 0x408030000000 0x8066387f5c445 :=
  checkBlock 7 10 14 0xdf28c7c9d288a141d6160e16fa45111d48910651a1c9f7b86fc84f121e8510937cf13490ea32454e8d04060a10ee144aacfa156e941c1ee0e2adbf01088a1e1a4ad1e0f6879d31137c973a9e2f70ab6f90e1d288a1cf610e88c051e03ecd51e94a230120d46892b6788656f90d091748919d24b6fbc50a1bc48a3a6521e9c8829c24b48c3443bc5460839d96c839470b47a9d1aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block761 : Offset 82 0x1000200c00001 0x21198e1fd710 :=
  checkBlock 8 8 16 0x23d0711e55952488ab84ba4788f13781ed223aa12469c42161e49c731ed2246c951e09b4788d215e270c953e156a92146f9d2f18a84292246a3c99122262692ae8e4849121cab23e57072128a89128c8d455e2e985a244c91e3c4e1928849d484a1a85454a98890d2a4a391e4d93e896fbdc92a2a838e67881b51f093c5d24748d1d2849b4f144dbe145748754c9be8690f479b442d06f1578f11d4aa84fe5a7320ef13de565b0f1435063c6566d09925b151bf0942d024ec92c2c8b47c3d0a11f2510b073a447d162d94d4348d55b7c84a3a8c9ee868993a4df23caba18991c4854362e7511f3e4e986a2522a7107428959b5d21d28b6f8e91d25193f090da46a5a22698c261e4fa150213d8790b1ef2b1ef0f43aa61ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block762 : Offset 82 0x10000200c00001 0x121198e1fd710 :=
  checkBlock 8 9 15 0x40c9f21e3393ea306f4ea0684ba48e90a579064b49ca75097ca9c13e89519be83c7c29e960d7212c4df15e2a6567529c83113a0a469dc3e061124653ae90a0cee1e8b88344d6220c9f4ea8df24ac45e4a29dd290a3e9f78c54122891592ac8436a431113a8aa42485419c8339524e9632713a54b8656e98190712148a2a4e847c754ee978c2c84a6242c8943898aa5212751304189858d7e8a41a160f9a2c4d3a90a7e2208999eb70f08785a3c8b92744e169f5186750ca30833a90e8f10a7893a9f08748a1e0ea4394687a2e85274914fc4c43d4d4e65e27c8343e2f097489c99c83083539524e88327ca34d29a8882852254ba4a2a2a90a7341446261b612751064fc5dbef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block763 : Offset 82 0x200c00001 0x1121198e1fd710 :=
  checkBlock 8 9 15 0xe911915b4cba4ab78828c7b8cabce91468f2adf281a740e944e669d7c823e1689ba49937d1f78a9c222a72c4da5490a5191238513474a345c55a32a94e8163479ba3a6d514888a70ea9d2c60e44cb1275bee128a28e53a567092b58cdcda16d174e52b43d1108f32a32a94eba60613e8f2a451cda3e9527509f23e4a89a5e8745c4450a22c41c450f3688f54a2e2a5174eba4184a7478df23d4654842ec2831bea728c8c9d29f4eb85ee09b2511e87816e568b6f84f95f3724a8f47546610a11f68a28437e572d4088747a14898899253e8e9460af27ce14bd4713464fa0cb7d5a62e46492a573b2ace14765a9d7c8f911e6fbdd1d1ee5391e13b2128e0e0a7859ee84d3453c75d21f29945dbe8307ca8d3a53a1244c8bbdca76f90974a7de315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block764 : Offset 78 0x10000200c000001 0x21198e1fd7110 :=
  checkBlock 7 9 15 0x204971f23e4b11e53ea337c748f23e4a33a54e3e4e91297b9e280b7e2623a5d55a4e4788f3a4f92ad13146909d31d4fa4487a0248887a02df1bc9789903404f93a63a226e937d5625d0158a6c7c91137d2b80a16af22a6f891c55077c8244abaa99454962409d495c56061d52d0a29ae7a51a268ab7e02e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block765 : Offset 78 0x200c000001 0x1021198e1fd7110 :=
  checkBlock 8 11 14 0x990df07162df2ac4cbc437897a9a6f27d46f9097749be4bc809d2a308b9bc791f6027b8a0c0626df58a6c8088e9d27b37c3ea8df285883c3d1d27c28e16f10553d88f1ec9f2d81f4713da7d46465113a61ef927a9390291a2227c4e64683a227b51c0532af042c768f1dc711163e8f63bc4c47a9c4b8ee3eac4ea37ca31466f037cbdd283ac50637c89ba42c5d26f946f74f8f745c57a9c3ca5a7b947110369e6961cd6289957070997b96244cb1998bda8a40a22993691341c9b51b7e02e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block766 : Offset 78 0x200c000000 0x21198e1fd7111 :=
  checkBlock 7 11 13 0x731c2538809d455b847d21cf3212167b88e89f55a9cba910de4488753bc42add27b8384aedf8087b28c871cd0f3a4559e26f91f090ab808ea418a34452186b85124a4f123d0f0ba2145d32a1a749e29112147d114ad0186b854ea908554851a1b214d8a3c84514dea928dc21be74907471be21c9b51c3e12b1 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x80300000000000000000000000000, 0x80620040000000000000000000000000) :=
  (branch 107 (branch 108 (branch 98 (branch 97 block0 (branch 85 block1 (branch 87 block2 block3))) (branch 97 (branch 114 block4 (branch 94 block5 (branch 82 block6 block7))) (branch 96 (branch 130 block8 block9) (branch 94 (branch 121 block10 (branch 91 block11 block12)) (branch 90 (branch 119 block13 (branch 121 block14 (branch 128 block15 (branch 130 block16 block17)))) (branch 92 block18 (branch 91 (branch 114 block19 block20) block21))))))) (branch 100 (branch 98 block22 (branch 94 block23 (branch 122 (branch 83 block24 block25) (branch 90 block26 (branch 86 block27 (branch 82 block28 block29)))))) (branch 98 (branch 97 (branch 86 block30 block31) (branch 87 (branch 86 block32 (branch 131 block33 block34)) (branch 85 (branch 121 block35 (branch 86 block36 (branch 76 block37 block38))) (branch 83 (branch 96 block39 block40) (branch 79 block41 block42))))) (branch 97 (branch 88 block43 (branch 128 block44 (branch 83 (branch 138 block45 (branch 143 block46 (branch 148 block47 block48))) (branch 78 block49 (branch 73 block50 block51))))) (branch 96 (branch 83 (branch 82 block52 block53) (branch 128 block54 (branch 78 block55 (branch 133 block56 (branch 73 block57 block58))))) (branch 94 (branch 88 block59 (branch 78 block60 (branch 128 block61 (branch 133 block62 block63)))) (branch 92 (branch 114 (branch 128 block64 block65) (branch 130 (branch 90 block66 (branch 120 block67 block68)) block69)) (branch 91 (branch 88 block70 (branch 83 (branch 90 block71 (branch 86 block72 (branch 82 block73 block74))) (branch 128 block75 (branch 133 (branch 73 block76 (branch 68 block77 block78)) (branch 73 block79 (branch 138 block80 block81)))))) (branch 90 (branch 88 (branch 81 block82 (branch 116 block83 block84)) (branch 85 (branch 83 block85 block86) (branch 79 block87 (branch 82 block88 (branch 70 (branch 83 block89 block90) block91))))) (branch 86 block92 (branch 78 (branch 116 block93 block94) (branch 114 block95 block96)))))))))))) (branch 101 (branch 100 (branch 94 (branch 123 block97 block98) (branch 90 (branch 122 block99 (branch 124 block100 block101)) (branch 86 block102 (branch 114 block103 (branch 122 block104 block105))))) (branch 99 (branch 112 (branch 122 block106 block107) (branch 96 block108 (branch 114 block109 (branch 122 (branch 123 block110 block111) (branch 90 block112 (branch 86 block113 (branch 82 block114 block115))))))) (branch 111 (branch 120 block116 (branch 122 (branch 123 block117 (branch 128 block118 (branch 138 block119 block120))) (branch 123 block121 (branch 124 block122 (branch 128 block123 block124))))) (branch 112 (branch 121 block125 (branch 122 block126 (branch 124 block127 (branch 128 (branch 94 block128 block129) block130)))) (branch 96 (branch 122 (branch 123 block131 (branch 128 block132 (branch 133 block133 block134))) (branch 82 block135 (branch 92 block136 block137))) (branch 94 (branch 88 block138 (branch 78 (branch 122 block139 block140) (branch 123 (branch 122 block141 (branch 132 block142 block143)) (branch 128 (branch 68 block144 block145) (branch 133 block146 block147))))) (branch 92 (branch 88 block148 (branch 123 (branch 122 block149 block150) (branch 128 (branch 114 block151 (branch 90 block152 block153)) (branch 133 (branch 120 block154 block155) (branch 78 block156 (branch 73 block157 block158)))))) (branch 91 (branch 82 (branch 123 block159 block160) (branch 122 block161 block162)) (branch 90 (branch 82 (branch 83 block163 (branch 71 block164 block165)) (branch 88 block166 (branch 85 (branch 122 block167 block168) (branch 73 (branch 122 block169 block170) block171)))) (branch 86 (branch 82 block172 (branch 77 block173 block174)) (branch 89 (branch 82 block175 (branch 122 block176 block177)) block178))))))))))) (branch 108 (branch 109 (branch 98 (branch 97 block179 block180) (branch 94 (branch 120 block181 (branch 130 block182 block183)) (branch 90 block184 (branch 86 block185 (branch 82 (branch 130 block186 block187) block188))))) (branch 99 (branch 98 block189 (branch 114 block190 (branch 86 block191 (branch 82 (branch 130 block192 block193) block194)))) (branch 98 (branch 97 (branch 87 block195 (branch 85 block196 (branch 83 block197 block198))) (branch 87 block199 (branch 82 (branch 137 block200 (branch 142 block201 (branch 147 block202 block203))) (branch 77 block204 block205)))) (branch 97 (branch 114 (branch 121 block206 block207) (branch 94 (branch 131 block208 block209) (branch 82 (branch 130 (branch 144 block210 block211) block212) (branch 130 (branch 74 block213 block214) block215)))) (branch 96 (branch 82 (branch 130 block216 (branch 138 block217 block218)) (branch 92 block219 (branch 132 block220 block221))) (branch 94 (branch 120 (branch 92 block222 (branch 87 block223 (branch 82 block224 block225))) (branch 124 (branch 91 block226 (branch 82 block227 block228)) (branch 130 (branch 131 block229 (branch 121 block230 (branch 91 block231 block232))) (branch 128 (branch 92 block233 block234) (branch 132 (branch 121 block235 block236) block237))))) (branch 90 (branch 92 (branch 82 block238 block239) (branch 87 block240 (branch 82 (branch 114 block241 (branch 130 block242 (branch 138 block243 block244))) (branch 77 (branch 88 block245 (branch 70 block246 block247)) (branch 132 block248 block249))))) (branch 92 (branch 114 block250 (branch 130 (branch 82 block251 block252) (branch 134 block253 block254))) (branch 91 (branch 82 (branch 114 block255 (branch 130 block256 block257)) block258) (branch 82 block259 block260)))))))))) (branch 100 (branch 109 (branch 116 (branch 122 block261 block262) (branch 120 block263 (branch 122 (branch 81 block264 block265) (branch 124 block266 (branch 128 block267 block268))))) (branch 99 (branch 114 block269 (branch 122 (branch 123 block270 block271) (branch 90 block272 (branch 86 block273 block274)))) (branch 98 (branch 97 (branch 88 block275 (branch 87 block276 (branch 86 block277 block278))) (branch 87 (branch 116 block279 (branch 111 block280 (branch 86 block281 (branch 131 block282 block283)))) (branch 77 (branch 122 block284 (branch 124 block285 block286)) (branch 122 block287 (branch 82 block288 block289))))) (branch 111 (branch 114 block290 (branch 94 block291 (branch 90 (branch 124 block292 block293) (branch 86 (branch 134 block294 block295) block296)))) (branch 97 (branch 114 block297 (branch 122 block298 (branch 86 block299 (branch 82 block300 block301)))) (branch 112 (branch 121 block302 (branch 122 (branch 90 block303 block304) (branch 123 block305 (branch 128 block306 block307)))) (branch 114 (branch 119 block308 (branch 120 block309 (branch 121 block310 block311))) (branch 122 (branch 83 (branch 90 (branch 91 block312 block313) block314) (branch 123 block315 (branch 128 block316 (branch 133 block317 (branch 73 block318 block319))))) (branch 94 (branch 128 block320 (branch 120 block321 block322)) (branch 90 (branch 134 (branch 123 block323 block324) (branch 116 block325 (branch 124 block326 block327))) (branch 86 (branch 134 (branch 82 block328 (branch 92 block329 block330)) (branch 138 block331 block332)) (branch 82 (branch 134 block333 block334) block335)))))))))))) (branch 109 (branch 98 (branch 122 (branch 111 block336 (branch 116 block337 (branch 131 block338 block339))) (branch 97 block340 (branch 82 block341 (branch 77 block342 (branch 72 block343 block344))))) (branch 97 (branch 94 block345 (branch 122 (branch 128 block346 block347) (branch 86 (branch 130 block348 block349) (branch 82 block350 block351)))) (branch 96 (branch 82 block352 (branch 92 block353 block354)) (branch 94 (branch 128 (branch 131 block355 block356) (branch 120 block357 (branch 122 block358 block359))) (branch 90 (branch 122 (branch 79 block360 block361) (branch 130 (branch 123 block362 (branch 83 block363 block364)) (branch 124 block365 block366))) (branch 92 (branch 122 (branch 78 block367 (branch 82 block368 (branch 70 block369 block370))) (branch 130 block371 block372)) (branch 91 (branch 122 (branch 82 block373 block374) (branch 82 (branch 130 block375 block376) block377)) (branch 122 (branch 78 block378 block379) (branch 86 block380 block381))))))))) (branch 99 (branch 98 (branch 122 (branch 96 block382 block383) (branch 87 block384 (branch 82 block385 (branch 77 (branch 86 block386 block387) block388)))) (branch 97 (branch 119 (branch 88 block389 block390) (branch 77 block391 (branch 137 block392 (branch 71 block393 block394)))) (branch 112 (branch 89 block395 (branch 77 block396 (branch 137 block397 (branch 71 (branch 143 block398 block399) block400)))) (branch 96 (branch 122 block401 (branch 130 block402 block403)) (branch 114 (branch 128 block404 (branch 122 block405 block406)) (branch 122 (branch 91 (branch 123 block407 block408) (branch 85 block409 (branch 82 block410 (branch 79 block411 block412)))) (branch 90 (branch 116 block413 (branch 130 block414 (branch 124 block415 block416))) (branch 86 (branch 88 block417 (branch 78 block418 (branch 123 block419 block420))) (branch 82 (branch 130 block421 block422) (branch 130 block423 block424)))))))))) (branch 98 (branch 111 (branch 87 (branch 94 block425 block426) (branch 77 (branch 122 block427 (branch 120 block428 (branch 128 block429 block430))) (branch 122 (branch 89 block431 block432) (branch 82 block433 (branch 72 block434 block435))))) (branch 97 (branch 114 block436 (branch 116 (branch 84 block437 block438) (branch 121 block439 (branch 86 block440 (branch 131 (branch 85 block441 (branch 141 block442 (branch 149 block443 block444))) (branch 76 block445 block446)))))) (branch 87 (branch 116 (branch 88 block447 (branch 82 block448 block449)) (branch 86 block450 (branch 131 (branch 71 block451 (branch 66 block452 block453)) (branch 136 block454 block455)))) (branch 122 (branch 85 (branch 96 block456 (branch 116 block457 (branch 121 block458 (branch 131 block459 block460)))) (branch 89 (branch 96 block461 block462) (branch 83 (branch 76 block463 (branch 82 block464 block465)) (branch 79 block466 block467)))) (branch 82 (branch 120 (branch 137 block468 block469) (branch 116 (branch 96 block470 block471) (branch 124 block472 (branch 130 block473 block474)))) (branch 77 (branch 137 (branch 116 block475 block476) (branch 142 block477 (branch 147 (branch 86 block478 block479) block480))) (branch 72 (branch 137 block481 block482) (branch 137 (branch 67 (branch 85 block483 block484) block485) block486)))))))) (branch 97 (branch 112 (branch 114 block487 (branch 94 block488 (branch 122 block489 block490))) (branch 96 (branch 122 (branch 123 block491 (branch 128 block492 (branch 138 block493 block494))) (branch 94 block495 (branch 130 (branch 86 block496 block497) block498))) (branch 114 (branch 128 block499 (branch 88 block500 (branch 83 (branch 138 block501 (branch 82 block502 block503)) (branch 78 block504 (branch 73 block505 block506))))) (branch 94 (branch 88 block507 (branch 123 block508 (branch 128 block509 (branch 78 block510 block511)))) (branch 122 (branch 78 (branch 121 block512 (branch 81 block513 block514)) (branch 82 block515 (branch 74 block516 (branch 70 block517 block518)))) (branch 86 (branch 130 (branch 138 block519 block520) (branch 134 block521 (branch 138 (branch 120 block522 block523) block524))) (branch 82 (branch 138 (branch 135 block525 (branch 142 block526 block527)) (branch 130 block528 block529)) (branch 130 (branch 74 (branch 91 block530 block531) block532) block533)))))))) (branch 96 (branch 122 (branch 123 (branch 94 block534 block535) (branch 128 (branch 94 block536 block537) (branch 133 (branch 83 block538 (branch 89 block539 block540)) (branch 138 (branch 94 block541 (branch 142 block542 (branch 124 block543 block544))) (branch 143 (branch 83 block545 (branch 78 block546 block547)) (branch 83 (branch 153 block548 block549) block550)))))) (branch 82 (branch 83 (branch 130 (branch 86 block551 (branch 142 block552 block553)) block554) (branch 123 block555 (branch 78 block556 (branch 133 block557 block558)))) (branch 92 (branch 130 (branch 86 block559 block560) block561) (branch 132 (branch 94 block562 block563) (branch 72 (branch 130 block564 block565) (branch 137 block566 block567)))))) (branch 94 (branch 88 (branch 112 block568 (branch 132 block569 (branch 92 block570 block571))) (branch 78 (branch 112 block572 (branch 122 (branch 128 block573 (branch 161 block574 (branch 40 block575 (branch 172 block576 block577)))) (branch 120 block578 (branch 124 (branch 82 block579 block580) block581)))) (branch 123 (branch 89 (branch 68 block582 (branch 58 block583 block584)) (branch 77 (branch 121 block585 (branch 86 block586 block587)) (branch 71 block588 block589))) (branch 128 (branch 68 block590 (branch 63 (branch 131 block591 block592) (branch 58 block593 (branch 121 block594 (branch 131 block595 (branch 91 block596 block597)))))) (branch 133 (branch 68 block598 (branch 63 block599 block600)) (branch 138 (branch 68 block601 (branch 119 block602 (branch 131 block603 (branch 137 block604 block605)))) block606)))))) (branch 92 (branch 114 (branch 88 (branch 128 block607 block608) (branch 128 (branch 112 block609 (branch 76 block610 block611)) (branch 133 (branch 121 block612 block613) (branch 83 (branch 143 block614 (branch 148 block615 block616)) (branch 78 block617 block618))))) (branch 122 (branch 78 (branch 82 block619 (branch 76 block620 block621)) (branch 70 (branch 83 (branch 89 block622 block623) (branch 123 block624 (branch 128 block625 block626))) (branch 82 (branch 123 block627 block628) (branch 90 block629 (branch 74 block630 (branch 91 block631 block632)))))) (branch 130 (branch 90 (branch 73 block633 block634) (branch 86 (branch 120 block635 (branch 132 block636 block637)) (branch 82 block638 (branch 74 block639 (branch 84 block640 (branch 120 block641 block642)))))) (branch 134 (branch 90 (branch 82 block643 (branch 85 block644 block645)) (branch 82 (branch 123 (branch 120 block646 block647) block648) (branch 86 block649 (branch 88 block650 block651)))) (branch 90 (branch 142 block652 (branch 146 block653 block654)) (branch 86 (branch 142 block655 block656) block657)))))) (branch 91 (branch 122 (branch 123 (branch 89 block658 (branch 83 block659 block660)) (branch 83 (branch 82 block661 (branch 90 block662 block663)) (branch 128 block664 (branch 133 (branch 73 block665 (branch 68 block666 block667)) (branch 138 block668 (branch 143 block669 block670)))))) (branch 82 (branch 123 (branch 134 block671 block672) (branch 88 (branch 134 block673 block674) (branch 83 (branch 90 block675 (branch 72 block676 (branch 66 block677 (branch 69 block678 block679)))) (branch 133 (branch 68 block680 block681) (branch 138 block682 block683))))) (branch 112 (branch 114 block684 (branch 90 block685 block686)) (branch 87 (branch 131 block687 block688) (branch 72 (branch 114 block689 (branch 90 block690 block691)) (branch 132 (branch 62 block692 block693) block694)))))) (branch 90 (branch 85 (branch 111 (branch 77 block695 (branch 89 block696 (branch 83 block697 block698))) (branch 116 (branch 122 block699 (branch 112 block700 (branch 132 block701 block702))) (branch 121 (branch 83 block703 block704) (branch 86 block705 (branch 81 block706 (branch 71 (branch 131 block707 (branch 136 block708 block709)) block710)))))) (branch 79 (branch 89 block711 (branch 124 (branch 83 block712 (branch 77 block713 block714)) (branch 82 block715 (branch 61 block716 (branch 138 block717 block718))))) (branch 88 (branch 87 block719 (branch 77 (branch 111 block720 block721) block722)) (branch 82 (branch 83 (branch 111 block723 (branch 116 block724 block725)) (branch 89 block726 (branch 77 block727 block728))) (branch 73 (branch 87 (branch 83 block729 (branch 119 block730 (branch 77 block731 block732))) (branch 77 (branch 71 block733 (branch 78 block734 (branch 134 block735 block736))) (branch 83 block737 block738))) (branch 70 (branch 83 (branch 112 block739 block740) (branch 89 block741 (branch 81 block742 block743))) block744)))))) (branch 114 (branch 128 (branch 88 block745 (branch 76 block746 block747)) (branch 120 block748 (branch 122 block749 block750))) (branch 86 (branch 88 block751 (branch 78 block752 block753)) (branch 122 (branch 78 (branch 85 block754 (branch 76 block755 (branch 82 block756 block757))) (branch 82 block758 (branch 76 block759 block760))) (branch 82 (branch 130 block761 (branch 134 block762 block763)) (branch 78 (branch 134 block764 block765) block766))))))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = true)
    (h117 : c 117 = false) (h105 : c 105 = true) (h127 : c 127 = false)
    (h118 : c 118 = false) (h115 : c 115 = true) : Goal 210 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 210, (0x80300000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 104 ∨ i.val = 105 ∨ i.val = 115 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h104
    · exact h105
    · exact h115
  · intro x hx h
    have bits : ∀ i : Fin 210, (0x80620040000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 118 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h118
    · exact h127

end OMA.APcell115

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightcell115

def c (i : ℕ) : Bool := (0x1122008040188004520008031000402000b4090021a1000200 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = true ∧ c 117 = false ∧
    c 105 = true ∧ c 127 = false ∧ c 118 = false ∧ c 115 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 209 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 209 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 209) (d : Fin 105),
      0 < d.val → a.val + 2*d.val < 209 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 209) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 209 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightcell115

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H3_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h127 h118 h115 noRed noBlue
  obtain ⟨b, a, d, hd, hlt, hall⟩ :=
    OMA.APcell115.forced c h102 h113 h104 h117 h105 h127 h118 h115
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
