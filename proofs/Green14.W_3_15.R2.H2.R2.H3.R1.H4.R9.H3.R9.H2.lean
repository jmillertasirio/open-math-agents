import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 202 positions. The second does so in 194. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair50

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

end OMA.Sharedpair50

open OMA.Sharedpair50

namespace OMA.APpair50a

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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 202 c → Valid 202 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 202)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Clash (0x21002801014000000000000000000000, 0x428556040000000000000000000000) :=
  check 9 10 16 0x553791af708986b8196c738c86d22b1310ae12742064b03086cbca0c0d13939cd26bf023ca23ec94d609d37a4c24f3337933479177292b0339894872a4a6f819344bcde93115434951b4a211e73275c2777ba6c1c32d3681266d39816e6636c94cb8c9540db25254e69b0858e9ca0b71337449e3acb3684b5965b99b8606385190953d8e60b273499b470849c6428a6c81b84e7337ba7c375e60934296c40d332dc4e322271d4644492642ccdc277809a593c92a14a8f818294f247c94950de9d3bccc3184a64a6b81a230f4d87cc947c92b1d0f992a064950d2298c3c9f21127c96d0f89c643e4ea4b49311285898854ab857e970f914b153189984298e8ef92064a0ea394aa3e9e4632721f5121338acdc81c95137c83cc96327346879cec3e64b0309a8990f2fe0614a5f9ad0a6304a4aa52be64a0c61ae26f9429131903a9ee060819469a8f3fce61bc1bdf244a3cc613de68d4b827af992c0c3db2c428f73d85f9e51e23a8f224858982aa148965c653ec709b7c89703eb2cb6e14648d07988897112e12363add3a88c847be51b1d024d1e8d398f63b8dae126c1ee9b24cee0ca46be5191e51e7d9281642dbbe223b9262359759065be51a4dc746584664b0f08988bbcee0ee9b07cc94b68d26eef479f62a1047c873448ee36b85ca474435c21f52681cdd1925e0e12da3c974bc9f0c6709372d3b887cccf727e061f27d1b527253bd4aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x1002801014000004000000000000000, 0x20428556040000000000000000000000) :=
  check 9 8 16 0x3983d9fe749b632932340db199ba6c709374791a4e9d406f449b52647a144987ca3c36a4e321e4e946936a51363bc8ca6ce17c83be231904ee22ef8ca6c8da28074ccd8f193bcc68f074c64eb319c2934285da4c3851ea33bc292774d9e44d83bd1ea326c9399be4498ef4d88f26c8d3bd465dba54b0d0aa28dde4d82ce1e0778fa6c8d51d2428ddf0d3c8bb0ef47c3cc7018cf22cd25de46a8d120c73183baed1a77a3c17719878e693a4c24e1e4a429526f98c83fd2673a3c4997d1a6582061e1028d7cb9c46b2c5361e7ca3c3a85b21ee7478814e9dddea30319dc77b2e1e09d779dc3bb2d469b998a314693051967493c886a8dd28d0791467724e929b0774d888a3d76079a49d2879dc1dd771103b91f4d99b9d46ef8bc540632dbbc0f6e12daecc74786f0b6e1498338e6554d82064a5467097e5147830a8cbf2ed264dd2451881a8cc61852618536810e1518ae638384b6a30aebb498a30f7329dc7bc0c934d96632294778a246a3c850de146594360606d28a946f18cb33b92965a6cf206d5f80de739b99432cf26d4dc0c1de9d598399bcff081994a2709b53647bdc5f9130eb0346b1c8ca3e11e9b0ce2f8f28d385ee2529b266499ee8f8187ba6ce17f83b9cf150e78aa9448e9293a230d77a8df325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x80001002801014000000000000000000000, 0x20428556040000004000000000000000) :=
  check 8 8 15 0x21b0f40c14b333188507342c350346b1c7f8758e8256068895423345869cd1a05b89c45de21e771cb0370aec528408f66187812ba298ce186c9ce61ba5529411e77206321cd128d03ba94da46912e15da4c3bd0a4452a46812a553784297cdd8c93a6723423e858c91aeb11abb38526b312624b1d05b47a963221a891ce5da3dde14a7713a44c3503708224e972a4a731d447ce609386c7c23e4d9b926ff3383cc3493177034794c23a818c8750bea53c824e1f15749851aa30f20e599a8d034783a51a7b1e40f28d2062221e8d49a3c1266d81818d2a4999e1e16679519dcc2254999660da7b49c3c1294ec963a72c0cde9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x4000001002801014000000000000000000000, 0x80020428556040000004000000000000000) :=
  check 9 8 15 0x40881474e19c9641c2774787fbbd032903a8755dbbd1d4794a11ea311d47a3f033dd36790819481e653330ea4fc8e22709291b42fcda7b94613e550852053e49afcb71d0235cf3b1031d9987994a96063dc3c9b47b88e9c2f79b90373a8cc77fc6427c0eabb77a3c9b10a9313649a34aa126bf051a3cea1264796d0b1926c47e06207197b9fe8d8e88fafc33a6c46aec10a8f8cb1c1de8f26d0249831a051aa352844d1e0b66d49aecf71fea370be40ef3aa5c0ee9723ceae109b4092e204c670ce4b202cd2e518b51b3b0b67508d408b6a51fe43d0da2828d1a8152859cee3b393c84a902ef136a54743ab8427c528ca9b409ca799492909f26cf20a33ad4c26cf2ff09728e862467994bde234520608d73c0d159d8ea1947909b4091f0324e52a503aa061e43cf77f849c3c2061e4793f032d88559c743dc49c7529878468da42d1d297fb863261025cea4092aef26c8d07588a5241a2826d26318ea590c74b91e12f492897e790973cca42148d228db190f7063a1a4f338887f9ee8d065ca686ef09b7f8a490a9777ccc27deec78a8754a43a86d4d846cce4f111293cc6606f92a808f4ec0e7739136133a1d3d1f17e4f84d9b53a63c9e067fbe5290ea1266d879f23ddfe18f270db0f3dc0797c9028f1337ca5e9e8796e07198e810a9799be49486d0854fccc46ace36ff11f4d99612acb49c3dc26f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x1002801014000000000000000000000, 0x4080020428556040000004000000000000000) :=
  check 9 8 16 0x972cce4790599e681428ea21428c9f2da054b1923e10a818c859a35fee909b40919469c2166971114b93f191194991ee91d232e331d3850a11d74a7246d14e14a828d1a27d36779e4195e697877a15c28ec654b0d08f25e3a08d89bfc206528ec3e8a04dba4ef0f252136ff74c75034b5114ab74214c643408fa9693198696c9d799ce8984dd2529073d252951966ef7f82325b89a1a4ecbc2ce926ec442cdde8c84aa272f13723ac82aa544da06528eba61f15081afd261e53e07498d8e8f2cd1a1cc878dd94cdc3c91ab34d929435c2e522225c30a548fc45ca08d7f9df498a819d670f10d87a341671f4361e81a6e3a1130d0474894a90a9f2ecb70323a2261b0f7090f0bb8a865c561aef234468493992e9b11a2228d215ca1d4850757ca362a09b72c3c11a77a252b15049c9e1e18dde0cba6c3e4688c368a410633c88f3a8a4ba52a10f93859a5cbb77d25f21669327c4aa6c74a35ca08f24c9594c3c21e9b94bfd0308d7292b116e954428734b895214e9498c6155660da7c95443ceb37196b38c88aaec3a51e5d9d4b34686d0dd87c549d1153fdf27490f59a55371d23213b1f818255361969549c3c474eb036e83e63eff43dca09f42c644a89f4291af90b3319768986b86666f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x41002801204000200000000000000000, 0x428556050000000000000000000000) :=
  check 8 8 15 0x27499afd0f044e370f4a9dc1033ac6cd6e71d24cc8292a1033fe4a4538c75f270819d2eff37422eff338ee6f0a240d2e37abc21e971dc6f978164f9389ba471dca62bc973dafcea9303e9d5ce70a0a1c27caa421ee154abce7328e708ac46360d71b579cea923cde8107fa06899d4818e81df3320c552d4644a87fcce4a8ac743fe4ae17c8e10e1268af21ee13e4cb250e6950359be664cc8cc466e39d0e7508bd0d13579ce4990f1554a344a849c3d03929de0daa1a583bd1a450949dcca509b481436321fe751b419e0657a04464caa17c8754544a55e73a066521a1267d1d4929706d94a85d2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x1002801204000200000000000000000, 0x40428556050000000000000000000000) :=
  check 9 7 16 0x113226af24c23626226b98bc14a983db8519276a94991f1529328626ff113469171df1357889a3f1749877c4c095a1ae51a77c5e0a44c1f54aa139c0e794aa48e94b19384ce97a4dfe4908f06f8f88f1be06a926837aa5ce1157fb9ca11dc1de7f91ce725c7cdd072a85f210326942651ad525c9bd1a28481a6f1f5283797f171f3131c20eb1d3e63e0758c94d7f0307108d9281cd1a958a9ca89aa4e133bfd2623e439c28d22e97a4c08d39bbc878a89789be43788d1254684bc95c2674bd2623542125af85377c551d73bfc3a88ed0d2a4754a28647d3d0d9294124af94a4a7a3e7fb85cb0324ccc172f94757e03eb95023aa4ca110d3fc8ea58c83e4ff44e4a869cea5779030b93aa741dc8ea507b8b9fe1ec7c8f7130f6ff5f9ba93709b44941bd1ae7284a51ba495ce50c6c0ae455cea92f83197d4a4694e660f65f11a5285294e667708f252a57788aa3e5346abca1046cbcee1dcbf1c2878f8949f4a957c96261052a55e8d2747091a8fa945094a2327c8f51a4c52947dc27b1ba37a3e061414697e2fdc325375150a58c9c245d7e14a7d22a7557dac1dd1b2f0473a94a22f190ea37ae51a24a75709ed270f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x1002801204000004000000000000000, 0x428556050000200000000000000000) :=
  check 9 8 16 0x45423aa992892c75114b88923a71206a9519d42e4ca728519d50d1134b83dc4547250a9949122eb94b602cc961e47a8c9d3bb844743de5244d252e63a8ac64114e604524d763a225131152fafe22fd3a812e593d9d424ab9a08b33d94620686d04519ecbae570a4c0eb157787298c1d4765b1950e4441664a146593bb85032bc12922c44e537aa51e1c47382dc9606a93853a174578af38847b95c25b07298e320ff3db95c2bf49a041de89888b91bd1f0b937c4465868549d4548ff4363f13152b98e81d526e11de7900df0343954e19e870a8caf3aaa41c2559e82a5c2493aae64a43443dde8912611777a3e1ab90af879fea9172043c3cb7132e55240c741d5120aa146ef8fd255247ca91bd73118a854c0d0d22a0f3155490d44c445490d44b85ca8d0a33c97211f23823e478ec643db84be089bf4965cc74e11ed7e5b0206570f47d4606d8e91b193c9dc1031551a06e74383f62623323579ce3a6062d0e9464ef73a063ba8c7e959386321dcf24a50d22a86bbd197490d2e3f4e12520da7b708f7434e1454931921a0da77435fae90ee0be5b51ae526a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x80001002801204000000080000000000000, 0x428556050000204000000000000000) :=
  check 8 7 15 0x8f9ce7b12581a1c444e609a1c2fd818b63b92d028f284878829ba894655e1728754839bf50f4cc1848a54c0c0e54166e9295351229025b11154a847747a345c83bbf43f4dae72a439d7e54c447f9fa0eefd3697221eb954c74ea82839a1a375cb19082acd5e39a248283b9551986a1eb90299d498a3f153947ea1e8fc949a43cfd6e847bfd72a9468135528d1c49d024a6d95bf5038e9fe7506d435125cc1410f3338952369121fe715cb95c293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x80001002801204000000000000000000000, 0x428556050000204080000000000000) :=
  check 9 7 17 0x2a4518890b68f2bdde23d53450bf388a323d531d0894e881bf481abca347b8428dfa6e839d53454085f9c4a91523982dbf4a9519d63a172a3051964dd3abf412afd4968a5caa622828dd1123a9cc224b62c85b6ec0c3aa1e9d1039ba4a43d2547a8dc28702da8dfa6e871153454085f9c4a91421426d8c91216ca1519521fe675c9d63a0bf6e9d4089d1692590f6dd3abf41ccb28f972a988a0a930a107f9d66e21f4b929bb1d24ae18c88f0e543a8c1ec732a83d9dc6ea3cb6af4486705b4395e519d411ea326847a4d112bdfa449cd5223c2671f3b8ea389fe930319de1a11e88c350575a1eaf06749aa447e0a735ca343d823f194697267518ff0ee17f1d49606319b421e7f8e6321dc38c7e5219572a3438509b421e77285ce2326d5f9c41ec18ce2ff3395e8d49a9417e7728ca597e8f224a540847c9bc0dfe05ba2c7ce710573a94e177a8c1ba555081ca44a86325b1e4f639952af039ae682709462e470bf4929cb036ea3d1a2348117222ab947ce244902ff0da1429d14aa3879dc9b82a96dc21dd720f65b2c8708a946955ba8f07b728774e972bf1122e42da34e5388235124505b889642225b7387e99d1aa93aabd2653073a8c772068f7e84491f45778a30bf2c8dd81a3caf7080e31f33a8d4a07392e3e4f10539e3eef1052482054a598f319224f6af082c8e26408e610f8e9c3032bd116ea3d1a3f41c3338fbfc2863e0f68e972dd879dc6e84096cdd7e87296dc2112dd2548146a3c206320a538c647294a3ab84b60e25991f191ba1d69533a251aaf039bf51f374514b3113a90239c389dc7b52a0a10252a0a5710557a1e7b70afd2661 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x1002801204000000080000000000000, 0x80000428556050000204000000000000000) :=
  check 9 7 16 0x41440ce24ebe447c5b818eee11058e843c153a8108aae40ef038fb850f3880f71f474b970c15129308fc34fd879fe2050d3e447dc2ef126b98288190354c7dca236b311f7cbbc548a94985494d670f8aa3423b032068eaa4ef47819c7322a3c8182d8ef45319661dc1de7131966f98aa5d1a11ee51ac87838a5dce3b98c11538b9d2eb31cd0e172871c21c2dd2e51a3a44ace2fd25674b74ea3e43e4eafd2340765b29a5e47aa62b0f262445ba0dd8fd5e3a7491f72c0c3a92902a5d3374c4eb1d445fa11a1ccb38faa4fd8a87c91aa908988b85caff49ccc818fd388a94e81c48a9711e733a8a90ea5b1ddc23f4a90778e9c4b907fb94e2e10185fe87bf6527086d03922c75113863225e554c4e1206879c27ba7a88c75523fce7054c7e067b9337fc74e17c88a8e2f707caa666ff111549c30f5c9d5262665311d54c0c7723a389529d4083fdc240a231903a924aa47d193f63a11f82bbcff70be40eaa14995ea908139632204e53c81ef432987581a3c818c659a5c385fe1ddee937c87b94c7ba3cb321d533b0773c83e479268ef0318cb34b84396d526b03c96d1e578319c2552221ff19385f2879527549ae51b25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x1002801204000000000000000000000, 0x80000428556050000204080000000000000) :=
  check 9 7 17 0xef479d477a54e51fe3bdce818711e4753bc81b752e2234514275479ca8d05d235123a41c63a74c0cff17e23ae93761e7fbf42061e0bee723a88bfceb23b137ed14ea111474eafd1128d4a9111117fa3444d7e46b85ca93046c763e4352e3b84651a7111d8c9c246c7d26a50bf2964451d222e16ea3ca5408af9ce514a539dde1343e672e71e5fea307eb85521f2a13b83ca94f6af0af7087ca8e0a0f3110af24952e16ea3d1a0a5509dce10aa1b57e2e45f9dd4a2fc43d5e7b709c43393a0e25f0f92c9521f2b938a26af294b60db194a428cbe47be4a95087e91438a74e11b57e7508a368e51d4e1548ff5fa0411422a631d4e147dfe712a481338ee04518c92750f918cce7157a35261ee43dfb292e4889ce0935d8e973190b3394f61b42d92e7b3ab848e88c90f9496dfa2228f7786ec44af0ea72a4dc2810792e5462327b095519e52e1fa10f70afca13692b2906d8e9c319077388eab949a940713a8e457b85118c8a30af389116e98c4a9d5053ca34c325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x29002801004000000000000000000000, 0x428556250000000000000000000000) :=
  check 9 8 16 0x1458cc942a53f1528a2bc81c94cb24dca146cb1269b063c949b51abe1e50c4f93687a4c51531b28639eca34fabe2a8120621ecb2be321730f07187abd520e303103929731910392aa53e206dd0a327cea13f030a338926af9289365c6424b3b9ca3212a71466529b22a4284f9bceaa940885494b945426cce498a227c428ce935c849cc5533b098a55724cca38c839a7caf26e87a4ca3549d51b1d01d63b19255152a4ba26c4492b0d2a491c5424e4a46428e4715778449ac9328d52754f89311e1cd3e6588f2249f51bbc8a9378eaa4519298a92a13f194a4949f4a9929378ea6d020a99ec550d4944761a1234fe9b258ca2a548c75c944113192292a549d51b11040e47199284968b192e62a869392e443d2610281c94b93ac648d26e3a1269b12628d5e27e9f81c6413f034d8af40d2f14649a07258cc741ee32e52860a34fa04972555e255271594a944bd2357897abc938784da043d842ccd3e4684fcfc9fc3c26ccb3340c640851d6a29f2caa4235261468f24d3eb9888a315e49a4b29051c8e0649451cbcb9125a29472357c65ca28c1d49549ca5ba2548510a9323488844666671de1e3746ea34932551ea308f3a8894a90a12540c64b92a51a088cdceab91c48946442a0487aa495a5526af24e54ca357851cbd338886ea141ee729581a7e3ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x4000009002801004000004000000000000000, 0x20428556250000000000000000000000) :=
  check 8 7 13 0x1192e4235728c84cd3d81c65031d028d5e49c54999270f4091f5281e4daa513381c64146873aaa63b290b949854a3c30a6c93408455ca5121c3aaa424d5eb946c44308a94292623a935185191a770b946a4dfe1d49304dcfe7a3ac652908d35aa4b988b8432d2e57857ca5154d88c9448d0a523547151460de6d4d8ff13f3dc0e33293852625c1df152dabc47b1c196221c5fe10eef25c8d2a62a3fc5748a8d10ea949cef8fa8cea093819443bd027facc3bd0243a8d3af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x4000009002801004000000080000000000000, 0x20428556250000004000000000000000) :=
  check 8 10 14 0x3e606a90d639a347787346a5c1cdc220a7903c9cd527546abc4e814e4681934cb13a7310f91a06af40820a4d818e6709851a9b11a2228d3a9364e82e51b114366627470abc9b44438622384ee4d877a750b3306b3a83ac4505778e22bd372326603da5cd6558c8af4dc0ca20452f829b1d5e509d4639ac9b54a7c0da4ea6e3a5c854b2c07794c74b93882a67b3342849d1999c74da517c84bd3f27029a7cda454ff7cc6414d3e1729f8891911199ae5f20cb99c4455d3f0343e3aa93a849039549fe8c915888cb24e8cc744569a47ae5f2750752157216df3054681529588c7c39a66ff08fd5e0a4ce229f43c1725b1f3058fa560f72b87abdc293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x4000009002801004000000000000000000000, 0x20428556250000004080000000000000) :=
  check 9 10 15 0x8754b1c38831cae43aa5029b0674d9968d03fce6e126d024686ea0487235529f02ba3ca9578508f20f2a93863a1c4ef385f28708f22a3546222a30858e8a30e6af2151a778889cc57a8dc25115e0a18ec8ce651aa53e751521f25b42882bbca91524dbe50e1bb3140a7447df22042061f1d23af94463220495c151923b0f70898a0440c42aa49b40c742571928dfe8eb85ba11d519b42a53e05f38c75467550838a7c0bf336599c2ccb611eb90f92da7ca93a8f6af2327c95240a8d1a930f25c8b91338194228c9365c64ea0ef3a85184ac7d1a4f96cb33cd245151a24c8f13ceb198888abbc1bb1d8ca4c6e888cbdde15e2bd3e2d475368112f4a8931b4818c8a37783dc0c1e5024a9dca124d36a594804d98f65469e50211a939e63a0c781a14a352ce4295de09f36a9413e7998a053729126b982811e51c44b6445264f92e26caf20a5b1052d92e930a382a7e725904da06220af40a6c6ea8c57a4e1f290af5191d49825d4687d25fe05b42a4c27c9e2676532a048d88c644142561f1d4984e4b7054fae5c261 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x9002801004000000000000000000000, 0x4000020428556250000000000000000000000) :=
  check 9 8 17 0x2344b88d57887102e12a48d519d470a14466060e25c98546a5079d16227c90a13b38c74f952c343851225df226ca3408a3528384c244c650d46b948c85cb848d13f193fc889ff453a8386725cc7c708cb4ad031942870a052b3fd2a3fc1fef34dcc4b91e61e69326c8f36903195287923440c49bfd3e1f3192a487a4d967523205f39c7cff4f92e1f29765a142a6061c29f21e7ca6e3e262a97fa5695378172a5386062a5fe95c7d193e830c6495a543c895bce3244813e9379c6449ae50a4aa3406f499464793f458c80ca813086565d141e4c2954d80a243d1473192e4892551b11049b2c9f2750a256931e69d4a826ccb3d3ebe455df21c417271a8bccc2a58690308f26c28ea6934be1f29075384954991a0938ca1495819fe152cb26c4b9360e69f8fc0c23552ff37c75ba05b4f9accb26c448b97c91a11a671118fa7dc2931364451949a1a2a4235ff1108d51b85127d027d1a4dcee2208ca7d36811264da965223424c8d2ba6c8c832c66229f70985cb33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x1002801004040010000000000000000, 0x8428556250000000000000000000000) :=
  check 8 8 15 0xe921efd3aca427d168b895738fd1670f11373851d0cf38fa2df31521e22b17749170502fcd6455493612a7126e2a22aa926c953a5ba21e1bd532504f9d527157e894912bf1bc8abf422e5274a6e0b3106591428dde54854afceaf99282fceae922422c38a8ca93abe62a7d2663ad66659260fa5b5189f1666f07344a4abf938f90929dc74a4a1f33743c3d46598f911239e4a7d9d329098ccceb154f96c24b29818e639d666f7e88b40d3610306b43a2c81becb60e65b39cde9f2cc9b092c0c8539824b03214a6389cceb4f8388ff819ce749d41cdd28545966bf54c74116870fb4faa66210f5193e894a90a0b327d129586865aa52910f27d12957e917829050e62547381a7c8daccde10e1f6a34aca5bae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x1002801004040000000000000000000, 0x8428556250000010000000000000000) :=
  check 9 10 16 0x36952393a4369137492a1bc3ae4a26703285fa731f416e1e7f899c0ce77ea2d5265c744945fba4cb3a847d72a3778255d31f252514dc148688abfe4a0289f4b98accd2577873944a107d8a92a23f133ac05c9ceae5b1438ebae3f0392aa57e1bc12b1d92a0a0fa6542944a14dbe426685415f208545a55520b92d9d5462e48965b841b48aba49532dfa38887a5d52022d7f435c9c4e90da142a374996fd10f4baa63a4552906d12ae93abf43f4254f68ec3c819ccde9b8286725c87afc1157d88b5c96d7e2e5460eaa11bc9703ea5e1ebf939c41d62a998950ff94c95158e87fa8d290a33ac54fafd0dea912508e9452a82c3c414a27337a6df2087a6d2a829661666f3892ef904ac3d46b90459be3a6e8cb428eaa970a4c104da06f4b8e69313143a2d52748369d3292e401ccf6ae5b8187f87181a4cde1cc1e665ccd2e81a4df60f38a8b97f8fb2dccceb2064562638996fd45aa63a1125c9d68b4943a652fd172ef8288b1ce0e2a91ceef0e2a345c54fd17e24c7993324e2a97253033783ce669724f037d9542c845b9c47e072543494bece222c043c0ec27599c95fa02d94ce68507e9cca21037e944d675024e752ac95260a685459c5531d0e63aca34985fa4d163ec0ea8b2dc5505778710ca2068b0b6933ac9413f3a96d171554ae5f212b1b0951fafb81a271d07c94e064150d20a6d45c7c86821d525cc4d1b0da0a71332d527c822eab035cc74ea226197038eaa4f91f30d4287cc0c7cc34dd3f48987386946b94accdc29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x40001002801004202000000000000000000, 0x8428556250040000000000000000000) :=
  check 8 8 14 0x2a44151e1f55efd24a12b170faf9435fa0a68b3e5530f0579f5f24bd177e952f308222d4a152f92951e0eb3713738ccd3e112fd4655efb04fca51d3a88b0e6ff152fb43d02dd0ea8294a3e4773e81c4faf9394a9017686f91ece28cbfc528e61de4e9f7da5c1f5f25483ea3c9799a4a06344ccc549f3250a93e4a21525f27ceb1f415fe1129f3fc409f48fa2de60be6311e579847d10f8ea3e3941d5169582ba43a8e6a98b8f3131578fa890ff3193e1f696528af79be423ce6a97da343e64a224224b70f27cff7e845a1d5227c1fb3774c5d254686707721d168b8c21c52523cfb0f27c1466eff1f213e8b54a320ea9f46c7e66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x48001002801004002000000000000000000, 0x8428556250240000000000000000000) :=
  check 9 8 15 0x11738c14751f23d91697081449d27ca1afd045cae8922cba3a842bedf2a921a1750d748f95c81725b378ea5323d5218437a54b90b937aa5128d01f6977cd5c7e21aaf25cf61ec4bbe632112954343ebe5fabf20a3a9f21f689464f90de0df3b1f6379d5523bae51a414750fa2547c8de75415728d3751611ae506f22e3aa9099955f63ebe5054bb2c0e2f94691d05cc464a173337da342551a3aa2c3a9f28c91a97415960f7170f99da0a97a5c829f2fd4657e16425e4ef902b94e76235272a52f89a2c88c9429505a586714b3dafe4e7ec5c22ea92e63a5288bd16220fa429023f08d428fa2325b25ce33b08b939d5f2fb578c407d28c9e2644e4a958526224091a52a0b2b8b92911b2524a0ea95999bc2666f7c91a153333aa0a9707ca169a3aa0a227052523accce28b65b9c5789d9bc89a5e4e3e552152e70951f4def999895c462e0672a4be5b07b3e87b5fabd0221a5302aaa4a66f04ccdf3b65a5c10d9d94cde4162e92abd1ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x40001002801004002000000000000000000, 0x8008428556250240000000000000000000) :=
  check 9 7 16 0x17c4b5f69f12a468255fa9f3e5e67d9bc8287ebe4fa1ee2e1f3577dafc1d5520b93a94c8fa267dbcd1a39c1e6755ca364e05b7cc4cff3ec0b71f3882e4b675358a57dbce6606f2c9d416ceaa57e86f09f3a8ff3ed5209f3ac9c928d1f23e63293847dcef93ed5204de3e497cc4c4fbec0e31f379f6f346ccc4f9fefd6581f74331c9c2063a3ee4e88a33331054a83a62e899cf2f414eafd5fa2c0f92cbf446bfcf33e90511382bf51607c96cf6bf0e6358a57e8b69f7d9053ec41626226235969f2fca57dd1420b41898bf27ca57d9cefd9382a63afd3e44365e4bd7e075295fa7124e6f0733a94a8b4fbcce7052afe860b2bf0a53091a7121cb37e82ccde8d54bfc4a57e1f2713fc548a91123a954d63bb2d3efb99a5c24a7ca34a9899130b946be5e60817c9728d038cee6ea97d846c3482c4ce71162268b4b97e378bf8b8811528d59bcc8e92945bec7d886a0b173ec255f682a1ab94651a08b9bd1a4a9023abed525ba28bf0597ca3a7d1273a8f98294a8b08d9788d3e4fa0979fc4c89c9d16f339c1ed7e829ce0fa894750520a8eba51a88c5c9491d4452944849e3a752347322c9554bedfaaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x880001002801004002000000000000000000, 0x40008428556250040000000000000000000) :=
  check 7 8 13 0x1373d9bc4699c4760a4ce325047b708133a0a2ce34381afcb3111508223192dc3566eb08ea0a75294be0284ea5f38c745cb963205b8ec0c72c455214c47474c3505a59d61d27b1c5160c28913182a3a52ba52a1cd525f46a8c528e982898c167e1c252c344fe8705a2a0641474852ba60a20b3781a354616c2dc44a5054cde06125a8d04464e929a951186a35d6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x4800001002801004002000000000000000000, 0xc0008428556250040000000000000000000) :=
  check 8 9 15 0x2dc750207b88c3cff70a0a591fe14b3981833c0caf4d82bea665c3dc32903ec0d161ceff143035196622c22cbea346819cdb033ad362fc528bf8e8f7034441cc27d7e379b606738e751c153b93810e8b5fc4dc2f905f8de757c94a10d8ea95050a3458a30de5fc9ceaf938875a2c22c7d9e87d1eceaaf0ff07588a0b0f458e6cb46832cbf45c4c3951654d5e1bc3aa2d970f70ae4899130752a8755cc442150e2a75728ceb1d13765815d0a531bd5ee1878a31313a9469f051a1d0221c16c729f2bceb1d04f8e63a0de9b4389fc754394be6060eaa313e51c0dfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x800001002801004002000000000000000000, 0x40c0008428556250040000000000000000000) :=
  check 9 8 17 0x12b0469ce0a04294eae9f2dc0c49cf921a7c92b0540de6af11154881a52952a43861acb0f9548f94daccce234e11c30d1f2469c2e504d4684d99d2b0510d7ca3a46a0ab357c3c2348a2c90a709021728d3843ba961a2065b074ca51187abc46a8dca7d10d21aa5a0846c3419e1ee58882dbac2350a1d2514a94b0f065c3e32749d41469f9bbce3a08ea22cb33c3cf33fc23a5b4fc0dc211a23426e22b33a412add88a3a7c886ced11475c2cb33c3c434f9a088cafc2257e85112549f2958ec0cde23440d7e10e71519d470a143aa9423511a29c2146b93e4e952c344461e40ce61f31923546e53eccc1d63a0af819c47fa06b932c88b743e606e521aa58c83fe3a75394a53e41035cc74ea749f209f2da6f1d52bcd1a075889ff1d3955207cc0e52e54749502e6065ba1a1f0521a8884ac74f90f9878a575c36761469510d4aae4f97980f70f579468eba44f4a243ce2b982a343cc878e827b112ec752a2530f444b972aa47f83ce7e9f2bcb609557c750d394bf87b86823e470837b2e3254a1c2fe8654837c468ab90b95f8a354bfc2e546e90e716ca64dde61f30f6583fcea713857e8508da0887d0596749fe3857e9509f46a947c91a439725fa827485c8f370b2cbf3a52a0da9f52c340e9879fe851fe758e88d8892d08138a1443d969570b7443511a083ec445cbe67617238a8ccb43852a7d430449c61ecb70b96668b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x1006801004002000000000000000000, 0x840008428556250040000000000000000000) :=
  check 6 8 11 0x950a34a888bfd1303da2d7e659370f72a044751215f170cb87c94898c9d2205257e9d4548da0bea31468106d8e836bec8b4fa24ea0fd87ccd1721e8b1175794687bec1f70f378879fe5d45aa52ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x1002801004022000000000000000000, 0x84000842c556250040000000000000000000) :=
  check 5 8 8 0x1f2710f63e4749ee1e9506d3e92a731f21ccfa5492aaf20aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x1002801004002000000000000000000, 0x84000842c556250060000000000000000000) :=
  check 9 9 17 0x25efb027dc32599854c95f7114143857e65854bfcf94b8ff72892c14fb57c4c2f899b85258991957882b9c72c6450e32fd5fc0c658a995dc2204f9065bee9a8887b92b85ca828952948294a4aa2c7d03ecad9670c94578894a94afb7ec3c3f64a74857cad258790f2a4fd8b8af20a1164fe4a9ea331d0958ebed3f0311e2555e8ca4a23dfa59a071724a7492b3e5fa21d5221c7ea94951f2e570840b84a9254709532507dbe4e23eb95055790559c3cb610392be40be39c0d3e0c26d1f271039a1e2e7daa54675022e326d81a954243c2bdf681a1f25057a963215e45d0c0b68b3aa1e368af52c663a0f7190ba7d21ef907d57a95ca710e515f2512a92c5df67f845a544595f25030a055e1ed16e587b8423b257c845e4e730e127c8613e71238b68b3a94afd5fd2c1970f8c903030ba52b0f0e3258283f666ff0ff81a550503ec94f6133929972f7d9ff191522327d729fa82c3df210fa28da3fdf3190af7d89f819f2a91f23ee4e8793317e6d43c43dfef98c893c0c3e61e8ca06af3fc3fdf6cb54c7420687d4c8a55d2b1cd5243df2103239cc39abc8b5f888a5c998ff4de4b03256fb4f87cc3cff65bf40cb879ff1d7ec14ea0fa36c9426eaf5492508988aa53e1ff191fb0f7c9d41d55215f0326292c3e3a21ef91258e9f2757ea54466067d85055e954962e1c49512b7cb2d2587b95c26f1964648cbfcf944c5185fc66068995f17038abe2e7f8ff99865c664efb3a9332072707d96d5e98aa49f95e40cde5fb852a15e939c4e92661f67151840cb69f2fcda1428b24efb7cc654a25c27c45e06ff3e47b8c9171274fc651da29d4384818e9f68ba5422cfb8e86d3e452df645a7e32a57e9270e31d3f60af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x1002801004000000000000000000000, 0x8428556250042000000000000000000) :=
  check 9 8 16 0x87a541cd8e1ccde0eaa950afc1df058b850c74e71e45c9f4eaa309e1cd7e0b687ca444ccb94b85ca6e84387139acc1c2738babd2a0a981a1e75206e543477c1445b75468115243505398730ea7d395050f31e65b31d0339911414f71757812b313a63a4c60a1054752a613c9cf171ce7d51a34888255d6f38e9ca708cb0e12dc0cbf2a533378bf1113a9035fc644ce26e13bc2067f9d63a2072972aa5169f21e1f45192b1d0a387b9d5212aef8286f3ec88afc458dea94f865946e70735f81e5cea951c5c0c72f9ad2e11154ae4af458226af3f59679aa41e6af54ca5117da7cea13e51c747d88b3aa0a3bd2a116a90f357becfd22f05988fb08b739f6578739848b74bf410ea30f357a2ceaa98e857a3c2a4ba0afa290c7da3f1177a3aa33e96c1cd66549163cc39a555e16654abc8b4f9bc05b379c52a4f826a3c888af8e93e73a2d52bf4089718e25d52cb1e6af0d66592b1d04d4a952b90a38f843d72c73b8a30a32f9525cbccef5783bd2f4909724aa5967d1961ba6388a3a196970cb4ba7de60e6b327c083114752a2cc255facb3fd1154a5cde0973b946152fd65d0428cb365973113eccc1cd66173232224358e7e9cc4aacd5e2bd0544447d531d018f4926c7cafa2a3a6123e47d5e739f5471723a0e651c5c4fc4ac9cae98bcc1cd731d578b909728e761bde6a913e21e5b54c759613e5794663aa4b988bed1b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x1010801014000100000000000000000, 0x42a556040000000000000000000000) :=
  check 9 8 15 0x1966d0ea32d0328cda9f2cc10f8bbec27a8796d4f0349848d4f036588f9bd669508bbfd3e146591b434cda51a7c81bbcea1173bb4cfb1f653841e8ad38ba4c1ccdecb10f07353c0d2640d971d4ab74266ff8d8932ce3a1fea332c7b9173fd7665bbc65a7c3fddeb3048e9303998bb2ce2e7d96632f50858f865c0cb33bcb2166672152a14642d1c2f9de590bf2ccde9508f9bcdb1d4b62e1643fa7c2065b49a8a42843cce3d215969553869a2665a7c2fd3e2072b32d266d08fcada6658e709f81b4ccb1a681a4e7a9584c147791f24e2e3bd4e13e9309336b4d0a1471b0bb779667d3ec4fa9c7793e599bc1debb2ccde53a5dea1e61bd4e5f93ed30f540cde84acc05fccc7a732c8599bcfb36a4d2b0d22640c81a9e5a0ef9daccbb126fb126a745e1a0e72da9d1709353a8c8baecb31260ff2d89a1e27c1ec932d97f139ebee52e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x11010801014000000000000000000000, 0x42a556040000100000000000000000) :=
  check 9 8 17 0x3fd2e779991709f41e661b57e7f09f42a5d26fb1260b67f089cec92974689703fc1cde594aacc20e9b2ce467390941d134f8953ec2cc928d49b2c1f66f16d2622e6f4383ba1c7d87784a5cea45c7d93f8b9fe12b3f9ff49849251abb044d4a5b164fa0cb7f9451a12e529dc8d13bab9fe25c8d5db9c48cff43b2ceaa30599967f49832cc6bb2cd1a3682332d2da06a3037a5c9d2d90ebb028e471340d0ecb3a81f66f23d3e930fb4986f0df034fb2d0a45d0f10aa709381897081a7d264d9965b7d893a1e9306d4dc0c1ee7ab309f81a1ecb37843d9685539048ba1e21e1ecb65fa4ccb7d925539652b1d0a3a8c9b24c28ca20bb37d84ca49a346d9280fefb4fa4c0299953f333f94ecb429133cc878fb36a4c850368ca7f99b2c29d9649879a6cb34b9447981fe7afb3cd260a71bc93999fd96594a84b427e6e9399bec2929b0a74da5e66f308f3e8daa325a2268724a438b69336aed4b0d02fcda93214cba38bb8f8b3246cb2edde06d51c4dce2edee2340db237b9cebb1decb37849a8d1f1139caaa96a1a07752939469fc77a8e4abb8b8166654e8e48e8bb32e4a2ec658e7819bc939e9061201ccb295499470308fc8e0687b2d4f0525a0a781a7d0a3281ccb2a70b2fb09cc160692a6c92acd2a25b490125767f8b96624c49aecb389c951ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x1010801014000000000000000000000, 0x1042a556040000100000000000000000) :=
  check 9 8 17 0x59c6c8bc0dea7283fe369721c1eaff4baeccb07392ea332dfe9f2262265b5194e65837c3d361fe9b1077aa4d667d10723f176984ccdf073fd0f6583689309b49873659bcff070da1bc37b2c933f8f6ff59a564a23c06f91ccd9603f9be669b28ddef513629da608791a6cd3819ea053c8cdf0314ef308fbccfed349893043c1d364fa066f07f919e6a765a561a0e751a3c7fa6c4dacc931a641d667f843d172dbec20e6f3facc23e7f8bb4d26037accff0743c3f86f69a1eff6587dc5c3ec7da7a7b2d8a743c0e3a3dd3d0fe22ed340cde0e70334d4e931decb82a5672590236ef73a8cbb32c5d9174fb745982ecee1963bbfd07599164a52a369228c34d26a5368870bb738b326c59873c6dfe87c94166ff8da1e6fa4a35cb290cb0f6f53083d87bc0deb4944d250295464dd24ee09b5d947497a847aee1aef022d264a21a9328c9b7aaccfa0fb658ee23dea069b2e769f3bd0b0d0495a66521d3e0fb8bd1cf70bb73bbc429de3be2e7dc354a4e9b4721468f26c9324a093819474959843a8c8f87f37a6ddef50a34792e20639cff4baec39cff4b90ea3778d30d332cfe36810e5192d1d46ff4f9d4b31909f3a90a43c06179cad2634e3e126f32d3039e9052a034d372320a4d490ff308d349936cb036a149569946255260a37f9fcd365a7c1ce4507f926972ad251a328da5252ab311fa381dd474732e5e177331764bacc4cd2ea37fbbe4a1254f9664108724d3a249b43a8659d67a42a4a3689b10a36b4c1273d95a06cb30a560a04bbcd3b550ca28c933e8db250cb8784fb4c9392a14878a2a4ccb3f848d97454f4ca4690a3688fc5cf30ff4722e8fc8c16c87974b33f8ee9330a561b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x1010801204400000000000000000000, 0x42a556050000000000000000000000) :=
  check 9 8 18 0x10e47d112bd02146817ea5a1dcaf77a0608724e268b9c41f68ba4c3da5c873884396d0331046c4d26579411460f728cce439c46f98a36064972ca48984da8d132fd024a439d2ea33ddde087389141ee06738a3779b5ea22e872fc87933518935f9861a22c2fe2e7d9c47d97e73a041f6bf3dd264587ba6ce74091a4d1f61f6935f92324dee899843de06899133bca77dca5cb1901bd0e9394844dca1964b2946824d168716c8f849c4e4afd2260b61ce8b439476192c14ea4b41fea349a52fb4ccf7036afcfe0dabf235471747c0fb5fa4c1b63e7794c4c4ae524a64a89bf40f781a2f658c80febf4986f43c5c24c7da5eab130a77d9ee89c6652e5434e24ac2fce226c872fc45cfb44ce253ca6329cb948cc350522e89a3e1367739cf78ca7244c899dcaf94a0b2540be43b840c51b9ca78b8e4369d50e39c494ee7b21c1033d9cee5309f48d4b8fb0ea17efb1bce2f924a1f3255f839ce2618f872984de7749809a413d927130eb050ea3ba1d16b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x1010801204002000000000000000000, 0x42a556050400000000000000000000) :=
  check 9 9 17 0x1ce6d0ff59afcf707f9c5ee4397e3e83fc92a2a1ef746c943f8674381fa592987f3d9c4875f889c941fd0e5fb9cdd4090908fc4cb669a046d2e43ed467b87bd2481aab741cf3d438408da894a546fd81843d0e46d04f704f656e745cde21e5351bf43f89d7b82dc3d460f795a066f43c755222ebf0bf8b8bf45c4c1be2e28cbf7d90f45ae443a26cb04ad16718f9964757e5188b2fe26fd0674b82dc4d097b87fbec5316d461bc204b7133ec7f851bec6f8ba3e1468122e26715f83bb9cff0972ca2d0f257c9d444cda39c7eacc8b1ce6d09bc0c8b45e830d448b90a2f9468f90bf9888b7c823e634344513170f92d97e3e64a09af9256bf34cb22571d39c2bd1a73cf51309408439642fd12811310b7138b851c5d7228e13030cb84a2e2125f116b910973b2e3e1968723e05b9dbf63b1727b098982e4b65322c5fa1c95b9c2fe56f792be4eb05073cae320e72cccd7e44a0a28cbf26665a2c5fbee1a0fb6e9dc1167b44c14f78187fafc1bccb82a24f727566067739bc23a6d92bdc45d123aa8d52f50fb5f9460fb5f9471708fc0d730d3e9520e31702e49ca5271a0c5d7e89bec89bdc12588ccd7e82a26ff2b91f23f0307d89bdc1f68289894c4e4aff01fcbb132d82267f135f947173d88f8fb3de336517428cee494da257170fb22eab1322e7dc64a20fb5f947170fb22eab132eca48b8a37d80db299288f9b517132268bbed7e812a5f2102448e26732c7fa8c07b38be62e147337fafc2e62f057394b21b1f113449f30501dccf13249520af8cc8df6f70fa1cd1e102893e4a97fa8d1ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x1010801204000400000000000000000, 0x42a556050402000000000000000000) :=
  check 9 7 17 0x2e447e06889f623f037eaa4ef08bbbc7b946b3229023ecef077cf612658690d12f86bec57c5cff39c5c9ba1727537916870fd8ba12a354d142bc3dca377865bfcfd59d248a0e751a274940839d467bbbc32dfeb3073a8e52818ca1a2bc067408eae7445467bbbc21dee518a37f87fa8dceb3848cb0cb898cb7fa1cf728c12351b9caf1fa6594818cde7f946973a9c42260d6e7518e24594a7a817c81ee6f3bbe48b5c80fefb21ef7919bc3b8379dd1f3ea2206b28cfa5b1dcea871134581d463498888fc4ca365bfd5325039dde81924818490d0a340888c4e1b17073d1dde39d030944844a5d72125378e7849173d045c4ccbb0845d13a3a4761929d411d3ad862e510654bae4817cc14196fb10e37a9b0339c46d1381a4a8fbfe525448980df2f24d763229a65266519c4ff14644e328192ca5f208b8891398851c5cff929341be06444e77f83bc4d113fe4a23c870899ae567f97492a26652267fa06490ff9299689a0663295487f8e73fdde659f47f8af39e9644c878fc5cfb1fe12e634cc73978ef828fb7b9bd12e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x1010801204000000000000000000000, 0x42a556050402400000000000000000) :=
  check 9 9 16 0x518546572588aa4f90425467795bdccb09d5ca1244841612771464bb2df20a77e96c1d62222d7f25548891968b01ce22892da9dcb1321e0feb34b93a5042a63e2a5eb0d3e47a83bc95f272bdccb14172a0b033783aae465acd0d092c7e1e7bbd42e5ee1464581b94fa19628e06810752230f2da0613a44c75eaa953c8c1d54637491c95058888928c445523891653ccdea4943966691a532d04bd52a72d9171f11e24b5197a3e1d54e23d7e849bb118986e8f92a5fa3f5467507d444b637b94f50a3a3e263783aa8c8b5397225afd8fc16071724a1be568994e0f9899d41bd12849730509b369124ba6651b960627244d04571ec548eabf7a84e94f0528c26e4a3a946f92cd96ff1033a8fa196e520640dca7aaa4081959ff2f32cc681a2d4e1d505091c951f38be42e4fa44b9447cde206fd3e8e2b34b88ec8c2125f1be7b034e872c5c7ca2f253d44962e7a952819033fdca7d1ca1ea752da9d46e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x9010801004002000000000000000000, 0x42a556250000000000000000000000) :=
  check 9 10 19 0xb31e607c9c4b69f819a67508ca7e0627df254a143ce5640cde69a54444ff59952037ce4e31d3fe06f523a26e0623b033fd663fc1ff2b26d3f0334cdedd1f23fc1c5fe4aa3444d3b2d91f41cde9f28e061367f2248d09b3f9f566e507d17e9cb967648c526470f05b4f8e53eafe563e417e9f899077ca3a82cac2fe56ff067a587107b889855e7f8fe25c7f3ec8d660a94693f2b69c94293232fe5627da63fd233e4256493f9528d07115e612a51a5fa55663e448e3f0326cf304951a5f89512ab32bca334c255a6bf2dd1c69c8eae27a2aa9f3a95542cdc16eaa27abf4a45fbe47527b0328aaf37a55e72b8e925024b4738abcb65fcac27c5ba3a3e91b4c9e84ec753995c0e0a1294a8bf02dd1eae0aa2dd5e529f48da72b07fc948d95a46040c768e7fcad2ab3095c76aa07595c75234ac0dbb090d391879c24894a9032069b4ac8195ef354828e0679a5481b94f64ac4a9398291f7fc0c4ccdef37c88ec0c07594c75e66f084bcd0595b4c5b4fa9c1eb254453e42415f0992a1e8d0579d6af1d11d8493a7aaa4535ea13951cee0e84a7e5623c9f09f998da852bc29d1e277394f95e950a38c84e53e579c4a92563af52121468f1464e4e29f2be3add8185497325054a364a23447a8c494f646abe332305fa4a7129e8627c2aa929c6767b29e2687ca5cafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x9010801004000000000000000000000, 0x42a556250002000000000000000000) :=
  check 9 8 18 0x92b955e812069530a6c1defb519a624a9524ab303face4af90952ce1289919ec548394c3034d8e5494dd51847e8b0911f26e66e54143f8a9888409526b3bc9566ff15216719848fa26ca36ebcc77a06729f2092c65f72313612eef246e58c9f2a334cf611a7c9bc1f4f6a334dfe79a940df3320a9d0f6a71f2ff03ea14a78ebcd36246e5212dd23646ddf1107796cfaf50ff7a87b72891c16120813ab754f03518389ac2063bca4d612f0544c241de4a11b031dc12f1f26e52ff729ea7d59a1c226818c825d665f93652c6c88b4d037a8468fe44acdca07996cc23f9a69b37872bfd3b276f52bc25cbf9d8e588c4c8d913444c212f1b4ac5fbd5feb326c26dfe08ca168f1395952d3928bf088afe8eb326c0eb2f95a22d301beaa1366f2355ef347e560b68569a2204f4b6f32a6ab2b466071d092cad66044a16ae81cada70508fca4d64e87facca381a260894292f8fcac1eceb0369b7612099c0dbaf304250a7acbcf3958124e6811fd36d35387a9cc23e3b03035cec84c74dd5788ccbdea0fe97c45de2221443dc452b1d3d606252a52248172a8c3d6221338e946f59587aa226d81b4df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x1010801004c00000000000000000000, 0x842a556250000000000000000000000) :=
  check 7 7 13 0x7ca6c9f116f31e6d30757f93e7389f06b42a2c75498e727da7130fe287031cef345a1c40a5427c4fa0a9b1398b91321e6682a1e2e5fa8b81822e672f08b43a264abf5e613f134149569c7c12aaf445f6255a608b79a1cf9206957e807d4996e261c52b0312a16c4aa4e268cbedcb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x1010801004880000000000000000000, 0x842a556250400000000000000000000) :=
  check 8 8 17 0x49bcc12b332668539de62224099425a872983a8712596e267d84461a871bc165f29579ccd967f023cb7133d4937d8444cae7215e6126fb3fc14c929fa659e8fb93c4cf30759289344439ce25f35828a0419502889cb1310d32bcd0f3365a2c658548ea53085396260ea732160a11e734aa4c0d6e58989e9d50e3792a82a22cb0e58fa231711e8886b2550549b9cb60e627516753946588b409fe1ce819ea1c10a9332cb69506b254b649d160b6e54759713998f9102a9065be68e1662247c1171f969533d438a9049997478f96e2675196075a49652939a54f511608b32e8f1f7c83fcca8b5cc15fb031034287f869fa1f68539ccb11942a1254c464a11740cea4f503091023f8ea0ea5b25a49b2e3e8982889a2efd0f34d8f365c3432df681ce423cb61e6cb39cfe42c2423e8b9bcb649a252ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x1010801004800000000000000000000, 0x842a556250480000000000000000000) :=
  check 9 8 19 0x779d477c8c4be563dc441c4a59d516222752db9ca587294d02888f63f4999293dc45ce1ce531ec172fd3d6670f7f882be48fc8c7b3fd36072cccb28b0e53e891c3c73bbcea5b375470310a0fee7458e639d460e745ccc1cc8b39cca37bf47fa8e06f301f29532cade689888bfce71f212f86995e689ccd160b7133fd4613a5b28c1027322e3ef323eff81b2c394fa1119bbecf31e62531f7e9ce8ec0cea32c32dca42a4b0f21e2a40a98bc7e3a851cee58196c3f447dfaf91f285435161e6659d5521ff0f72a5e2644c0b6f93a9ca40c0c21eb9389120b6fd43c43d2ecb1ced345873b4d031f8280e537a268502cc763e755484796c3a88f8e83a9bdf32b39c0c1cae716c374e729c3e0639d968b438af039ce23ea2c8187bd432dce21e57b9d165482a6530f2d9a61530f4b9d42bce23e87d07d94c3cff087878fa7f95f0332dce4bb954621c15ea343d16f92a439e1e07cc5e52af43df60f91fc7c8f13d4167e1ecf947a1f231ea7ea0a152309467ad2cfb8e9093d87dc75050597e9d5f317051cce1e1ed1ee78196c4759615ef30f6ff43e562bc57bcd0f8b89ec24fd13d8f9ed1107511f231ec8fc5cb67ac7606dd01f32b65a2e678783e62e79bed5e0857c8269d4729ec1d67af98f9ce5b3fcaf0b610459398c2fd07c96cce4788ecce2e7f92973c3e066f22e11f9e96e0640c388399bcea4790309047becb2429e6a98e81971f82a24a94243f51f0373b4d2a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x1010801004040000000000000000000, 0x842a556250800000000000000000000) :=
  check 9 8 17 0x4accc3bc958fa67231f2ff10a47c10d2eaa63e8b4a9baf307d7384094c771f2b92d8e70fa897aa0aa32123d482c25464b84f4b651c641dea32d9ce8112eb945b2c6590311d2dbe4b9519031bb092e411d4bc4d96a9aa865a1d0a172fd02e62e5d079c5cbaa9a09177c9a70d0599c4de408459f65b34c879bd527c87f21ecb1bd731d4a8cb11787a8ce7021f438e9452aa97a823ca2a332ca927afd37410337cace21163f905527c854c3d1d7e83ac25ba9594a0a4144a810305255f25b81905255a69b01fe827106d38c260a0ce6f127379fc828414ba717c86f54a2d2ab3054a14959986b10d87a150507399d52954587fb750584b2e3e93065a1e3a6e87da071d3f54621a8b42812ca6839fe8b2cc5c952930ff458b922640822d27137eaa4ea6b1ce19475172fd8191d06b40a2d9687081848dd5ca8eaa20717024cc27dc0d7220665cae131d040cc2b989a2efd3e45999634cde0a34496ccb3e4d34087ca05270d4a851bed030fb45d2a1baa334e5e8910ea97a85180cb8196d0e39408da1c5f244c43c0d52525fa22f1328c40c25ba751961973328e060f3819972b849f21f71d45dfa45c1472b65c25ba9594844c4cf503aa4d7295082c6d6625606415a61129541444b4cfe2cc435f25ca54d3999bc25566112b3027bfc937e9ee0625e7ea0b1307b7fa55a71702fd5cb64b87ca55055985b0ff81c144f5ba8292e7565c241ad5232e1a3cd0344c3cd72dd054a050efd3a8224a923a8693c878996d0a34dea1f2b9226d31024990d5c912cb82a2e3e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x800001010801004002000000000000000000, 0x842a556250840000000000000000000) :=
  check 9 8 18 0x34c46b2c7d0b34bb9c44bcd030b945841d167ebe59669825de6dd3f606751250de4bb2e0e1f33381b94528718183e4fe6f1020db03729ba8b0e297598395cf2b0e737837be50a282f972a2c1fa8b7ca1a72a5d96871478190f65903081cf4eadd435256983a9fc46823af39996d3f032bc0ba7f2d91a57acc7983f965365cb4c2361e699ce7f81d4e2473f8d34f966cb30817cb635a7c1cdf29b027af94dcccfe136738187ca6d5ef304acb7079987caa47c99e064ac45cb6f340d5eb31033da5612b40e7a592a536d327a3e5ce1f2f31ca7cb9d3e48d6607eb9e9671878a0a132b69b2cde3f416e56f30e5468fd41dce7f823b418bd2e064f50d3f5e6b334c39e1e7f87cbcce7071838f386b4c4adcf0f2ccde0c2711f2184e26f23437acc2cae4fe39c0b99ebccdf3343b2d16950abd2cb64b8394b7173d81faa53594d1645de61ac184b616cfe1b4fd07b2f8fe5b07c9ecbe8d45a54889291f254a364ae559887892be487b95ce8b1cc0fab33f8e60e295494b309592b95168d07b4688b092bf5163ebe4ea0f999a2d0a43dca9765c4c12ab332d0f959573fe0621e590af2da1e95458af12d7ec0cd38b88ec0d1332c57893d060691a4a43d966f22e12aaf0e793c4c8bc0d660e30f65a2df2017d5f4345c0c1a72b378d329643dca869c49521c43e1b2545b2d72039d173d89a56b327a4f4da0b7410b695cf436a6eaf030a0a7b5727a6d12b26eae9581a2ed310f7c9a6cb84c140fe43a5439e4ee54588157899a5c7b07cbf4961fcf68b89873a042ccfa9712b8babde61114f899cee1af33fc20b2b838f679c5da6bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x1010801004002000000000000000000, 0x80000842a556250840000000000000000000) :=
  check 9 10 18 0x83aa454a1c2bcd383895aa4f97d84bacd0e046be4ff3343e27251ba21c7ea4a6eafc464a30310335839945460dd7e9e7174957e9f368af08751c0c5f9177e99692b9c2bd160b6af518735fa7d02025ca379a7e6e051afde6fb2ae79c4ce3551f6051a049f2dd2e2643cfb6584de967144ccb79c649ebf405b5f94c5f93e8ba5a124cc4ee96a37d883a1c4fc4c27e2683a12a33fd97257c9033ec25d3f1332c8b91381a1f31081cf4d6051799968b3ed46fd041e7a6f424d6116433ed0951c95527514644c898a5c4d461175fbeda66d4f845e96a302fcda1d4714fa8e97137c845d03518d35f9b441e06f97ea5aa52461134f9c4750710ff1343eae8d95844d093f9ff33040c1d66af1f6116bf89a2e23612a37c8730ea3e4de4591a5154879cac235a65b2cc55c65bcd17958fb929c44f60651916495131032bd0faa9546d38902f94c41bc3cd133ee6651a072b11e37b4c82a913313f2b81a260af8bbec3795f0344e860a32be570944c28d3e57c0de6898e892d2d3d06d28a2c7d8399bc8b05b95934ea117a59849e9bd1a89027a4d37a35120758195e6f2341e6af21cea8b28aa5fa069c5cba3a91a6107f9ec9f2351d95a2e7105fc46124451622caf798879bd9627e87abca37d9a608d7dabcbf0f341d7ed38ba243987f046c1cfe8b10745d1a6f2e8da21c8ea2c8d28857a343b87dabcde5d1b512a96ea5422dfe879254cc93813ebf29c948b45d474b1162728d0713e87c97c9f45afd464bbfc11acb7384b91a1f5cea392c3e262cc1c66207145c3d17a5a8d3d2228ba540e2ff5181314690f4b51bfc3588d45a7e661fea38bc4e0624ebf272954c5250bfa69964ac3c1bd7e1335f9473b928a365c642fe6613f038ba4e878717fc4df6e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x1010801004000000000000000000000, 0x842a556250842000000000000000000) :=
  check 8 8 15 0x1d52a72b2c204de084c1492cb4bacc0ea6b3b81e66f4ac0cef395960734ab2d5e196870ff89b9484c147382bcfe4bcecde21c2bcd3379fc1fda67b8ba129559a340729725b35aa68e7fa2e46e0a15f1711789a2de61139dccc414932d1133f82dc155f1710584afd66223334148996640dbb093941ca829acde2066f7fcb41fa7581a5e0ea8b89aa5960a96ea1a40d5496889c0e124452f8bc142cdfe1e6ff8ba541052dc6cf33b8f64587996c8b42afda69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x10c0801014000000000000000000000, 0x43a556040000000000000000000000) :=
  check 7 6 12 0x95c9ca29ea24a8d21e2530f77c6e2e3bc408810f244a1ddf1b40d4ea3049c960624b0f4b893035c3cf27ca5ca34684f881c952f3b28ddeb310745d263d422e935fc1d1f9993f9181bd2531c45051264ac5e8606f29693332549492328cf20a637955f3254684154a7f03fc951aa308d0c67992a5ddebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x5080801014000000000000000000000, 0x47a556040000000000000000000000) :=
  check 8 8 12 0x24ce95d94e7f20e29c14e66919267f65a7c1fd3e053c6d0e8116d461338890949d0c41cc684afd771708ba4e1e1466b146cb0bf88a0aeb31821f1199d250945c12f11958499f49d5dc9488851a04792164a21e12cb8cacc224ee18d1e0fa634387fc651514f113c89998c42686754b828e1e5b5987fccc224fe952949d051c6e4a84847e134124aff99a5d761094aaec8da669f099c25124383ea1c813ca8d96ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x401080801014000000000000000000000, 0x447a556040000000000000000000000) :=
  check 7 8 13 0x813cb4d3e4acad4e4e62f450f24b51517681c94a77c88ac5ca711f40828e3e9f8b824e2f2f53b4cbb74a9409751c0d1b3599647c2ec2ed2a49b2ceba1be4fe10392aece91464b97675acd1a1771f04fcf64a49c9ea7dd3036983a626a30a19fc8fa5da651aec598875188123e9f2cca369b2ddf09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x40001080801014000000000000000000000, 0x40447a556040000000000000000000000) :=
  check 9 8 17 0xde7f49b2c4eb4c14a34d4f1179a7cbb041cff1b518528a546a057693874a8cbb41c41ce984a5429e5646e129f69c5c49844cf3a49ac79cad2e32d460fabb32c20f334b9461270f658449547d5dd241268194cae320bb49c3c112849ac621d26f4252a97102a346842a7c254de84a5c838ff41d2b4b865c253f3304fa04ff32e92a369acc043c3c81a0a53130a53a9191413f9650e22e8896c8d13e258449f4872da06131b518224a69372229496d173fa7c970634487d40a8e131b69a560d3529fc224de12b3384a5c3f83e99dfe07d494ce811dc97848234972ec2636a35d8b30539983fc9412a9bc6d1f3fc25a69f04698c753f8893b86103aa2487a49f4b2a365bbc0fb2b3f81d53ea511a3be467d07d7784b91b2735c24a71278994ef351824cde6704ac826f99a129708746a3277a8d66212ef077cccde3ec3c92859a34fa84a8d960a5999668d24c24aa546c5c040a96472532e3213a4bccdde6f0950fe0fe8d5192eef99c2576f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x1080801014000000000000000000000, 0x4040447a556040000000000000000000000) :=
  check 9 9 17 0xbf10a4a4fa52c648d0359fd190ca2325b40a35f20f29f2527ca05237781f4a57f8a1bfe12ef8d8204939398c0fb1940a34a5031c6d4eef81a8c83a260fa8d51843bfc6f1467d8188d09346c3d3b25c4b840ccdde25c7746927032d90f27c49c0c27c7ca5caa51c6449881a0f3b4b9468d35887094c64ce93043c648d0678c91a932ac0c21e1e8382dc65070c30f2aa5e56b301bd669329e1e4a494a4c21d26f93bc7f9f212999bbe1249a7cfe21c8d0409fe654383f9f51a8cbe42127d4e91f0c67f4688fbfc0672da063e7fc250eef51b2c1465943929253174252a049a04958fc25177c849c3c1b4590faa30f2a52050e0dabf424ff498499552f0302aa5cf24e902424309f48720526b306d4e8439e48152be63207f528934ac5c0de87a5c873b8494a9470306f7f90e07724a5caa3e919848f2b30931034b9dc3fc6f4bacc952a840ca73b45d4a1ff5f147230de7f9470384be51a1f2212cb4a9fc0ca3ea04319fca546a8c1d656212752cdfe0ea453e4de1d54a9777aec4b93a28c9712e6f598852346f0854f837cec46aed2e551467d0de4a63611aa32cd962543c8fe274ea975dbbdfe5345192e23432dfe95948cb88bbe121762ccf29724c9514e498932153e5b10a3fc9f499b606d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x3004801014000000000000000000000, 0x4ba556040000000000000000000000) :=
  check 7 8 12 0x1a7111131508988a328aa9c12659a487fa6dd20d34fa25f634c7fb2c448893f9d64bc454e9523a25a8ea551953c0cb31114d8255265997c753f83a92b117589d26c9325a53a55a627c9b1a64dbfe8a09b34dff2d47c8cc0e3b17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x403000801014000000000000000000000, 0x4be556040000000000000000000000) :=
  check 8 9 15 0x11d1366981a69f2fc92614a9f29312a50cd394c4408759994fe1fef73ad3624c4da7da6cb1264483fa6cc71269f9b849c9d9632c63a049f049a7ce63f849b4d1a9530cf4518a34b98e1114bc9c25e4e127277ccf4fe254f946c4c26e2a4552a49c3fa55662558e3fc2fe373d81ba41b4e63e5466392e2568684f5f26531c893a50a7b28c2549f95884995f286b2cfe12f2b1e4e94340a58fc0c20612cb32881c74f2f94d87f049a269a9f13d4fc0c4294d95b1c23b3d74c35a6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x4003000801014000000000000000000000, 0x4004be556040000000000000000000000) :=
  check 9 8 16 0x3a4538a32745fa4cfb154745987d7c83e94f4574a1428e223b8932fca31267d10aa77c842a7dd2a5014b11409fc5f0bec7519961ed1d0a38a9f5661f274a140be20526a33ec54204c73a546a5a8a347c90953891c259603f9f4ee4994f4932e2a4cc06d3fcde667bbe43eba41f3113c92674a9d4a3a48d2124ba9d2a9b0a725e2227c2053ea72359603cacd47111451f29b88a9cfa32e12047e66f93e94e84d2414e79a2b2e2a45c5f9f497c244f83acbe938b9178e859a4cfa032a069a5f84cdc4f817d3e7925cf649a9c4f879539f647612cb4283ae2213e618accc9998e75c5c3587f4d90a498932f84d9b481032a04f9438fea310351b1cfa09f49888cac9b51ccc4dbac16d46c78bcdcfb0444ca791b53e4292e07f889e4974d926a752c6407d102a74d92f19a284db2e12030a6c9f3bc8c930ee1467d425265f0faa709f4d91a49b2e2a17c0c218497b2ceb8497d029302fd162e7d8759572fa0665a046324e129f11f4098e0f28ea12734fa9d0a14ea0a2412745538c2e90cba081fe2a731025f0bf1d31c252a09b4f98e26c5f8b9844d9f48890aa71333085f408933e91709b4fcccf209f918fa8eccc16c7b4f93617d27179b9f60fe9b25c850da9353c6417e3e49851a04fa4a835c0c9353ba54ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x40003000801014000000000000000000000, 0x44004be556040000000000000000000000) :=
  check 9 7 17 0x7f0fe9b25e121093fa6c212933fafdf65b21c213113fa9c52622214751362fa048ca1c9d04d8be65c647f149a79eed32d986122223fc25f61273fc44f713388a1d4e9f042a4c7f8fe9b256a3a483fc4469c7cfb3a54e04d96cfe9384249997cb72b69d2449c9b3f92b3eda6a74f92708fa4cc2539fc274499fc9b309f6d34ac5c4d92608d40d25467b851cad073a62e2325b1369d05fa492a97236126479385fcad277b89d659fc44502a384acc2327d7b824e4f094b94e13e9b12a53a5ccb9992709b2ce9265859a144b97e46a4ccb89c2427ecb4d97e1ee9326d667d13e09ecccb69b4a89f65bec4ce22428873c92ea73f8930f21668d49d192f88d899f424cfefb095a3e7f88a9d46f90124eb493e6127d92a0818484096489a487f4a94f2b0d353bee22059cac7b849f64aa5c8725e7fa8cee1d3173eca702da26924a9d2d312ab34284a85b4290e9f2cd96c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x3000801014000000000000000000000, 0x444004be556040000000000000000000000) :=
  check 9 8 16 0xa721253a247b8659b612b3053c662229d96c704dda6c73e52e1137d8faf9113979fec740d4665869c44446321092da05a65f1023ee32a2c4c207098c9f6205a6cb4f8f90d34f92e27c3fa5df311051a1e330332d4e75084acd260ff7497c44b2ca74f85991740d266391a0d33096c36afc309e53e05f498f2d353c6404fcf4beb384a2e53ba50209f1f653a5cfe469048f84fb2df63e89753c65f28503c8a78c9d3170f30310ec736810b37309f61f4fb29d8e8b86181c648bba5023dc24e6e53c5c3eca720c4c5391f8b9f69b09b94f1f8b9f761016d373331e6e09b2e9e4fa7d87953c65f2a5069a4e1226cd322e7c9fc96996c79480fe93446132b12e93be67a0d32dd540eb4fa6e667b92d4452e0bb2d0be9332da603fa352681996889067a1a69f0d34f8ff4b8fe9b196c77dc2459059a35fe13649cce12e930810a7f3d8409270969cdd4e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x81000a01014000000000000000000000, 0x24ba556040000000000000000000000) :=
  check 9 7 17 0xeb19024e87493ee6f151770509d4db742126f4d8fb0309fe6e8493a9b09b3397e3daed26951258d86d3d80cb373f9ed1b4294624a6d095274de7f0ee2fa8d269f0932342950930a564a8e91d4143d86f14a7d4d90a465094a5272536c0c6584ea148cb2d3e235460fa4e83fa547d9c9649c9e5098fa6608d229dc6d084b2d764f877425369527652075a4a743aa14a293751a53110854f84f9d49d3f844a7d46cb8a82263f171438fc244a54a47e13258287f0ee9f0f67da8c1b481256528a93a81a6dbaef04263e949ee4a4a44a5f66b0d7052287b085224a6cb4f8849d4791ec3da5c8127c8951b1c10a798e84a8fb39085a49e64a222224593e8df494641df3337b7446479888378f65906d289e5192a888a6ca3234fb259d88a9dc196ef8aa324cdba6f1df090793f82ad251a11b094ac965224a9f28c7f24a24a7f42a06496368f895274a31fc2c8796ec7c22479a4c56767b073a2a665192507d929dcfe9b09b378febb8b82ed129c91f8ec5c3ca532523e2546d92c260ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x81800801014000000000000000000000, 0x24ba756040000000000000000000000) :=
  check 8 8 16 0x455967f25e4614182c9432e4a72ca48290506fabc96526d2133381a6c13a7b26cda115659ea4cc43a152910ecb37c6cfe2665307acccde9b1fc438429eb3337874a14ff1b4b823f033d909125919bd969563acc4b80fe75a4c55ea1ec3f92f118999619c3aa5c9b2664cd2e21305232f5267254d9bc7b8184e9ec24af51199da4b0322f1b37a6c414de9759aec12e8f19c9a0bb4699e0603ec7e4a671fd9603f9652e757a96625c10946c94c25389d3b92f1f0dd7da6e4bc442cc9b44e3e5392e24b09829ba72c0c10253c7cf2f53d87b0754bbd44489988cc55298d8ec7b529dcfb0793fb2d3e09b48e367701fcb31b3cbd40794da3653928137238fc94fa53c0c1e68a7a88cc7e121f20f30331e4b1f1fcf53eb2d0ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x100081000801014020000000000000000000, 0x2cba756040000000000000000000000) :=
  check 7 7 12 0x24d7687ca47ba7c87887052a4ca214a6f29d0ef70f2293237b92ea343e4b0305dc766e7a9ba1f41272991c546d23a032a04c277948444ca369f50ef792acc9b93f0cb26e9fc0cda51bde4a1f67743c53b2e2af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x81000801014020000000000000000000, 0x100002cba756040000000000000000000000) :=
  check 9 8 18 0x11b0b2966599c91f7cc94929ea28c4bacd033c9f20fee57bc440f225c795993b33a49232cc7da8df3152228e93a04a924a3aba83258193f525f27481bd2a3e9f32508a926663ed24e959ca428b2b94881a9dd209295204e984c143384e94b03102cb32865994f21468d2061224c5d926cb03f24e660f2f54b8468fd76b3094cde4a14a72924254ce52c96661ef1b19ccb36c0cde0204caa31b64b0307ccde2a164f91e64ab33e87f07f4090336a8d4e870dd07947cccfe11588be4e53d54622e06d7ca9505889268104ecde43964f24991a24b1124d02e507f1cc9330a55762ec5393f3de4af965911111729ba82cac748e57cc7c1ecf22045254a6d43cde0da7b1268f25c126a536a662552e196811b576399be6e20a4a994972661ecda3b9bd3a1468110f4a8da47d2e24d766f0a33b8da7d43c94415d23cbd6063e449c94f53a4093839fca35d83ea8e1e3e50f496672b0999bd2e092a5cf24d3a5ea0a36e95c3c9f46f3b93320ebb49c8c3b88fa5c24e4abb378fa08ea3f575d9bc99a5ca63d83e9dc1e4fa8751c0d675f0fe7aa665381e5ea53728f908b9fd267ac5425622728dd49ca5f6212424def743c8a828e2a84bde4af96587ac752508745cce74a4c32c39a0a6d25d3314ea39290574ca41ca4ad051d4a4ce4b865ca432cde8712ea30f284c164a11772d2df31f1059ca5204aca6924904166e7b2387d4247ca94de6d0774ba8e4af7818499fc8712609549b74793f92e610653b9267a9f4ab88293e0699a1e4ccfe0469263e4d4b9bd6743 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x81000801014000000000000000000000, 0x2cba756040020000000000000000000) :=
  check 9 8 17 0x873c8797c92e0f2f524dcaa304b8e937a14778d81945537a5437a4ca33dacc3dce62526f4988792949a5448d0ea37c87b6381852a82946246a343994439e40c221d8f253e50f4a9bd66cb03f8f7173e42584b478f7033ec0ca8781b1d4649481807d7cca48a43c950563a8d96040ccea3528938ad2424df681819649ca4924cc7f32df3252280fe4149a0725047cae4b0930a55764a4790958e9cae90893a6523a52b2ee6640c35cacbb32d0e829bc43c2271fa2d26522040a297268eee53ca3a12b40d2e557cc941fcc722aa33d892895499fc6f5dc5c0f325455467d598299f60f70307d9da2e959f6934087b3ed8ea30fb7c8f90e6c75190ecb081a8c398829ba494b82f935472b2581be061bd0a3b8d80dec7269cc415ee9304d308faa33d8524fa82d04254de7c86f1f6932565ace868d09f4b887c741b653253d6060f77a9d43ecf31721e1de2a275f6f91033e64a6ea2a07dd1cf721e23254558e8d51852a1c52a4c3dc5fa4e4b030875286f07d2962e8d0f946a4c51c0e4a8aa057610ea311d494da51c0c24caa29c46a1e3af91239d8de289094391d5182aca54ec76583da748d146638a31038eb2dee28a9fc44f90fe18e7d7cc5676236379fcc728c7d09336afc638a32edf3150933f98e28cfaf7438610379fc8a32a040a2a381be41553e4692e7994c940de6d32e3b090a314681ca51f31cf62060fabf1bd272524af55dc5d6719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x11000801014080000000000000000000, 0x824ba556040000000000000000000000) :=
  check 8 7 16 0x55599bc0899652b233d875a1b1365a9c053c8cf65b758ee428474aa8539475a552612363c542463ae27472dc7596fb0da2fce64b818cda730951ecde7f7d825cc71324d0351892c0c12b07998fe6f12a2267b42903095989510aa7415d72703fa75667d99607f53c4c31d9649bee2a96a1a103499b41fd4e0fefb5181fd4e87659d414c11e9d92becaa36828a9dd620653598fb05b7db1c0b65328c0ceb65a163a40c29cda930818983f82dced031c9942dc4df6a352c641bc8196c2dbad2a24af722249bec53bac75b2c4cdf67b9d63ad96953f8439270301edf693378b695010e467b818b675a9c1bd2a0b6a7758fe83b2cda26703099c96063fbeceb32c1cdf691a0665a9cf29b04e6131386933222eb4d88f911958439025b25e13133ed4604090a5b29c8ceb5985668f154350910940a8c7dbad96ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x11000801014002000000000000000000, 0x824ba556040080000000000000000000) :=
  check 9 10 16 0x929bdf66d39afc9704a86d5fbece6519d64b98c4acde21b1107b879bc254b6bb28c204955dafe2e0cb28cfa42c54e50c6435960b6635fa55f620af743c0fb92916123ed2abb12b878f72770f659766f25697117879ee11784a0420b2b8ba557624a810bb2d93a957dafe860811b42762e9da55137dafc97939fc0de0ee395f954da20640d7e733dcb31fca33e80b67f59887afca37d9f62a18c1966f4963a494fab32050a1f621b175f94e6d52c641fd2a1fc8f40887c54a51fcfa14a7d538bb17705053a1c92a532c24f2b167152a86d529f4167273f839954da0819b4f667288731177da4665a0a7f21cb29537a6c32cfe1cc7f8a87d954a21965f23c1772f43d36659bc5d9fc921ca73045e2a49a487f117a19264a3ec7d92f3343c7f89aec1cc1c9fcaa3ec298de551f62a82b2cee0b66f23c114aa1f692955967f08a137093ec5f23ce60aa4506320b2cfe491452a22f154948a9f4e54151d408879bc4ccee8782ac0d0737a5c0bb0f37837c762e117a49548149e123e9fd668d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x11000801014000080000000000000000, 0x824ba556040082000000000000000000) :=
  check 9 8 15 0xb6a332c40d4628d9659c444b847a6e0677a940f28d06b08f2dbde4a9b8187bc957618eef3dd966f1464d88cc4cf78a808d2dc4d47335283596c2347bc0d4aa32fc40d36b303dca332c4536cb929f4077c44b6633e94e1df09759363dc4452a3b8f737a349b5d85da6ca703be6715494fa26d4ea365cbc1028f2d87723f03519de0853cc7cef599030758ea8d9607ba3cb7250651ad2b1de9542acc52833c0e4abb1662669b8198e5db2cde146b3146cb0eb99a9423cb647c3bcee47e06a55183ba6d660ef51c3597253e87bc9421566819d612a5b1dd768d028e0f252551a82a6e1210f81a8c0f67f20aef2869b2d8329fcef42bac095279469b8188fa6c519fdd6cb53c8c729252563e16d4e2232b052b1d1a495057796c2349b8f91e53c0d461467b103338f23fa6d6610a81085b0a32a522677c1426d1a1ecb34291f1133d946a588c35d621b091032364a1b4ee21a634aa948a91f929bd7717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x11000801014000000000000000000000, 0x824ba556040082080000000000000000) :=
  check 9 9 17 0x888ef3312a12a5123e33a0e6d052cdccb339289998ca57281b4a647c960b0326618d0a16c829fd3a4690d4540f303234ef2ac94236072b4b833c0c2552e33a2a77ccc7f11533a0e72a0b0f4dacc45509a49f608f26cce47def3b3ee4abb10f266b340d2a03e9464a1b60b0305b8aa3a4260b0f1fd36cb0445f70f4d88f75976136cb11eeb2ece609746aeccb29e2614a0ef2dc95058486353c4ceb077a5e2212e4dc94ef3bbed4607f4eacccb0cb77820c142cca3190737ba3e9b819bc3ad362756665877acc9b09b8f87777a8e4a7d00fe6389c569244c5d9468d0379b6069b92c242066d3ad361cb2f3bd4665bec81816cff1d10d3fc15d60eb4290596037c0cda415d64d07f8790575b2d36a7919ec223090b60ca77222969437d96d2abb3f94e4788a8a53ba06fb077a9cfa5b047cb4b681a354611eeb28c28df61df095d9dc1f70f1f6a38a9d60f28123577110eb3383e94ea38791f034d90f041e466d8fa660e68114a7d53c0c088a561e7f2d82d9fca1c3c39c0d36b305b4682cca65b14984a4a1dc5b1341b49f0352a0481867999054561e8d4d8811dd0347aecde0444b67f4aa9c1251dce58fa1e6d8190d758fe9b2fc3bd0226e5391f778fe654d83bdf71118e7d40d1aa31053f81f647158798e3bc1de7d4d91a6541546b303a903111dd1e1d6ef4a90d02dbbcfe7594c879de6f46aecf717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x1001000801014000000000000000000000, 0x924ba556040000000000000000000000) :=
  check 9 10 15 0x8518e779668711242a7c3bd76699663bc3a50a44b4ccb4f9bc518a324a8d274855984bb4d8e3d42164ad33ad3f2311242875a1566930b306f13d8f9fd661468777a7472126519972716628b2b4f53ed313eef448eb14e89b4cef095c9e5a77c0c1d69f42a061d681cad273d09ebbd464d84b6269f28c9b24da71f749b424ca38194528b1727cc73f875a7c91c0d174d84fcf49ec7da6196a31d71716651a7c27d96819bc17ceb4fa2ed37783dda69f03d9771388c5c34e5e4fcf40be65914fe2cceb32ddef544834e2663a7cef1458984ac9b2db4cbb77c7c75bd48da5634c9b1d63e236339c88fa4e7b0374a041a693368ea9192303fc950a0ca7f0cb3f85b49a4ad339827cb7111bc8b894c8d3e499fd36610934fa2e08b9fe574319659bbcd3a2827d0f75cac27da64dc0c34e5eef9ea045222f1f1294fc4423f173090a930d337a22075b4e568d4993f3d069bbd139e896b4ccb4f9399190349c941debb32ceba2bd48221eb305fc462e7f024eaf4732d1795b4c3bd0e2fc59a3447e06d349834e3665a226d4fcf48185dcaccb3ae8a1fe5af5449033ac1132d59a3481bbc13f2b759de18f2d8184ae5aeb13f0339b4c49877aec27dded324e8a8e849c4e5b1f0efa2c55d295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x1000801014000000000000000000000, 0x10924ba556040000000000000000000000) :=
  check 9 10 16 0xcb0894a9970305d9967f23e5dbbd121767f26dd2f51a610343aec86b4cf210a932548109b40aec2161a16d02d374a9410337a741bd3a95034e1af79d89f0f72cc8e067918e0c29f86a967212b1d10310e9336a94369e65325089a941a7134963a1d70d21b1d4941766996e26a53cd1e7247c21d664f92b2311f2edde6f11a69a4c7587b2ec51c7ceb23f113f840a7c8f8de9569d5421e5b598ef698a324c9f758953bd395dc343acbb24e2640cdf1d1d60deb312abb28cfe0879ee46b311ebb77bd512146c72cc34cb321c9b9da04235464d96669a4c6f103126eba3bd40d32da7e26759de0ef69a07418fa2a47c3be3e81b4cdea574c5c19421acb378659b52b1d2c8d318e4fb2d11086a6cd38190b1d10aa50a5409cb293c881a8c81b2c7a84f96dd627d967f02167b232d82da1d46ef023e5b779bc256f74aa4c32cfe3c8da9fa2b4d120779d52ea3094a948181a6c12b233d4fe77bac26c2054b0337846d2a3a94a7f2048d8528a581a2f1b2da153e24f0349b4dd2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x1080801204400000000000000000000, 0x43a556050000000000000000000000) :=
  check 9 7 20 0x17e4a984ea43a0b03232ef03cc95024a824cc2951dec20b94ab4c1fd2a46939829fa2344952a439fcbf839ea77a8c0c2955c84a97f2b7ca4e9717075439d212546c3c3a69efd8183c92b171058bbbd0369a2c232f90db033950e4144162e81b4d1643c77c0c74a06d34aa9c4152e06d5fc5d260878ebe64622c2232b45bbda643c3686d49902bf20ae9819bc538819de7d0ef69a068b1fe81a9ca214645d3c48ca37c9df259d8811039ba2c3be0640cef69a9c779f3258288b29c1d305699fa8cc0c25622ef03ba4cde2069553916f93ad1c8888b255f21d2957a8e925e8b3bdfa0f331465ca1729308745be4e53bc3e5ca475fa7ac5e961d421df28c9a674a4c81874c3d2f499dc1fd0e69a041ded3979d281a368b37ccc0feb9498fd414a7698fd0d3839fa8b414b91ea8283da8c5f8fe935ca562e1114a9e48b8a38c8b988bf52503d8ba792e5a70577828e2f433bc127331d6a38b828d7292879538e50e12b3794f430775cc64eb1d02362ea32fc495165194e871c93308b4392a9328ceafd08d2e527057c81fe0e88d051922e4be3288be42551a8d9df0572c7c5184aa8d1a1ff3377845a0453a55a625eef8c882bbdd21497ec5c12afd499460957ea4c40a8e3f330a7958979be3246c8df315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x1080801004400000000000000000000, 0x43a556250000000000000000000000) :=
  check 9 8 15 0xe29f25457be4e903a8c23cd24760791dcad172555e8b087458174f28b72813f3b29917257c8254cae9032a1d028b92a74bbc0baef3cb96363a445be5e6a31d21028b0e295074c5d020f53ac7d0544d16ef5183aa8c46502037bf62e5b28d2a7904ddfa3b3be2ee94fb4c3a62e25c494ea829c48d7c82fe573303abe4e94fa2de613745c5c0fea344e2e7ca7dd6172950e97989551a7da622c22d0e82be420b2b7489f04a97e7f95c5c1133aa7c928b7cbcc05f8ba7c45a55d2d38aa4c04ac3e26713f4b623c4f90eef45809f95c6cfe7b25d031157c91922af9414fe4640be9f3cc5d030874be6681be5fa8b79821e326d09f7e91724b131faf33fa2c476227e8255e6fd44c938b88c9e47113324d4343bf408b2d9fe3b137cc7dd61170544c1fa8296cc2951261053c96d2a40874c5426f4b748f2fd0797ebcd17170793a5fa3a60aef40da6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x1080801204000400000000000000000, 0x43a556050400000000000000000000) :=
  check 9 9 17 0x4390907d1c52eb3519140fa6751a0447d264088b07159c7e0e1df1f7fa060fe51c7c7fa2cf21feef40e129524a4c525a589987965a2e77aa4de22e0e52c2a4f24a93351bbcb37f846d5269cc4ef84c542cd0e51912112a340859c543f86718c873ea8d5221c116cb6996632d5244c7d2afd146037d2636ef47dfee50b91024a8519f5092855315396928c83bcea892e40f2b38aa045182a9bc438ea7d0eb090de84a24a18aaa41668b3c9525c84fe671584a567a1df2504ac5d46459a6fd1461e64a8cb9434d16408fd548ef729bc1df3d8ac265f1125a2a9720819bcf25092a551033fe661271f48c1d63e81a8c87a191f77c2443828709249d52ab99293d082a312e25c87154c64652591832d2e790cb4ba1d66499bc1fc21e3e22e7b95acc1df2f2090e23f2f4a821e3e779059733aca2c146255531f059c952a174a69fc9751bbe67098a822a8b45e568cd640df1592a2e5572be410f3732d521730314628e6e438875c996a93e4ea20498c5d2b087cc4cb9fa56a90938b828e5e7107eccd16cb8fbe62a0938ba2c10981a8c8ab311951a04206533c9424cc28e07391fecb9481c52332d463c98c8720649a2ceaf99283e656752243e4b949c94928fd8ba064ad1740cf24ad1f10398c5d12610758b9663ac8ba8cb348df22049ebe5292ccd392c2446dfe3fa121fe710ff6595f2b499098188bbf4ff40da6152cb59a2d2b1d0411de9520652116953c85986f81c75f20eaf9255721157ca5434e2aef1fb2522447d4611303728894acc425526b98b83e61eeb03ae7e57cf64b030a1c7e2ed314647c0fe5d2497244a548169bbe1305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x1080801004002400000000000000000, 0x43a556250400000000000000000000) :=
  check 9 8 17 0x14725057c0c9f34d464aa2c4a8e916657a549bc160627da66f023d3e27d470334e0a2860e2a3409a627d2a7cc0cb392c2422f313a63a34e0af311d99903849310a1c0e7b0507d22e668bb962609f8b966fd415d222e729f3130104b69f19d46579162bc57a8cf703206d392d2c10537c952e4587ec955e1bc47a7da61bc174be12b0737a2c929ca82a5c1fb174a9ca82841d3e711be4aaf5984ce069508ba7d2afd415e72b0959f9a67287ed1441d0f7ea544ae1ee59989528c1675187a0b4b3e43e60a4a9be4acb089a5d66212b38889549ceb24ea37c8b33e427e2ea33a492851a7e2e2a4b98883f9bc8b7ca55fa08b59a54889337fcac1d7093cd2a44c4f8fd65a267592be44cd6627dd6749a61d5131d669a6e950d3388fe9f51c5e3a2a42470f3fe4b2945dca21e22d464fbe4e513ed34acf332e0b1f06b848633e8f641406324904ea9f45827e9729415ca0c333212970f9899d282a2c22d3e1167f23e9f7ca8c0eaa94a89508b93be6122972b41e2eaf7983e4de54a1410731cce5679a5c1be0a4251748cf60fd4a9d287c5e56af21e1762e12ae982905898a909257a550522efd79a2d66254266f34fcac7489b9fd47176982567e519240fe952eaa41a7294a8975988cca5ca0ea9509520a2ca3548799bc0e26f4a946fd465f3330599ca49948fd7cc959715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x1080801004000400000000000000000, 0x43a556250402000000000000000000) :=
  check 9 9 16 0x75a49053a5130f20bb133a5521e45d4a96d5e8b0fd4266e43888aa5ca4b426f099ec45de08b54d341f652e506b3e87b84821cca318d69f45be626444812a44d255e6a30637782132977a54815181e623492048d86151817612410f33c9d26f2da553ed303ca5cc21bcf3076a3548ee146fd3cc23ef9799a66f4f81de6f4a8a372ca44cd2e1f54689be64a1e6791ca7cc4d05079974923ca1c47ca918e6e3e9112227fbe50ea345b2c3f62e4444ad9621d175994684c752a43c89c45ca0e98ea8c9f09ea5aef51828cf6ef69a370932e0a1330818282a67b118da670977874a62814150711d40bcd234462ea301c6533331871111998a98496d3e0714094c1f44f623098d8f6ef51b4c3591f4b869cc51d37889ca5113e87b1fad30f6af0f643a8e2e051d2cb76728612b323a888953bce51522552e87accde146ef0b6252ef51aa425ca354854cf622b33eb2e2a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x1080801004880000000000000000000, 0x43a556050400400000000000000000) :=
  check 8 9 14 0x15313254e9414043a16331d2888710ea91528f3be6641421e971d7ea2c079889d4fe1038c9d5052a4fd1529304f238e20858ec65052361962efd2a50e8145bcc21d02899e63cc14d0e817c81fe872a65653084a1ca6818d87e8289533d889260eafd22223a7ec7e7af979854926f989ccc223192a4a61d4c71b45b2c2a6064250391854c4c9549821e330305f439e50207f4ac5c8ebcc32cf345a1c7e88ec6443aa42abf67a267192a626758888dbf60a4cc21e3254cf42d9264cc3c845a1e673d8ca1465a5440d139ec950503acce3a5cbf5f2eb036a15d20b66322cf212b45e8afd09592c241165b9e93d1e52a23649c5dd289c7422c7647884c96271111b1293fb2c8213d2cc2479224f588844cad1749c14ea17c3ade665a4c748851fa650f39b9ea792fa2d02d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x10808010040c0000000000000000000, 0x43a556050c00400000000000000000) :=
  check 8 8 15 0xe32577953090e9848658cb4985fa4de6699d2fd44e56424459bc465e628cbf3a5fa89a4e2e227192e430a8ca911343a2c6982f9b632388459c5524aca6071d06b2562a08792bbca9848425d6b322c32dfe0de957ecac0e3294a90b030d38d859a069544cf60e28b1ec7f51c5c3f5e689854c24fd7585496cfd0f32d9173381881c4c47dfae96997c1fa3fc5d4632c3a4eafd1ac7f45952878ea0422c45ba63a07797475388ff134f6129281e67f95c9c92a2efd0b9518a365bbc44849a544b627173bdd2d38f8891a6256d32ce2ee922e28ddf098ac140a332c9e261525b0a93f4b655095818fe3f482a5cb91fd26f30bf09540bf4b6266854baccde758215e71502fc7de675c1444cf60be8f818eb44c7151846502871c5e71d019547133ce4e54c2516f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x1080801004082000000000000000000, 0x43a556050c40400000000000000000) :=
  check 9 8 16 0x22ef322e0519ee070584c9c72aa4092a3cda7b81b4c045b95523fa8e263e43e64f05799fa08b72c4c4c63afd81874925459d50569d2c1138cbcca934cea34d2a22e751338e8e98ba55fa1faaf17e4f445afdfb0334e4a04ad2e3b410479e71d81b4e0b2b01d4e599c4d1682849667134152e4a90569820a12f951b2c495177e87fcac28ce930c5e3a1972b3cc0b6f395b4ce5828fd1fa7fc744ae4e7e9e608b79cada70520a4944ade6659471d424ea7292af92481ca718bbe42252e3cd470502cb2cfe3e546755c892917110e55199669ca45187e9edd63f8fd69c5c1fe266592b69c141cacb358b615313255d61fa82bcccb6997d031f20a054c24e25d15225e1275255f20894bc9c813f56622e284f7270f695a5c16e2ea3054d2cb61f30945d2b3dabc07f89be60a05b519c449df3133aa2de620aa10ea3e6263960a8b0ea3e6263960a970459c4757ca8d960754aa0b2b109798fd74a221171f5192b82c5da715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x1080801004080000000000000000000, 0x43a556050c42400000000000000000) :=
  check 8 8 14 0x50c24439d24ac5c1bc088964eb4943a04760af414ba40c9ce28b041626ef45829814ccb1345be4e21f3094a874964444b2ef2a41531345be43e444dde59459e430a5cea1f28b11b77a2eaf11757812c765911c6b3cd167940a8c45d094a8254c71b2521ff05446122562e7b1e64151177882c462e8b10989954ea0de951dc1bd2a713d502d3077c242a5468b7c877a2c6f3c87c9bc7cc252a465291254a8a34a5098890982bbc3f63a84be4a93ab2c16651c9c3fd2ad34460a3fc4ad96799471d3d41df09699e651c151110951ae4ea11651828e2e7f4ac74e50d384a2e5fc1420b1b51905699d6f5408506128ba5420ad32cdde28d332848b65c4444d160d645a5d962132922efd6989505796e12ef2a5467508babcf65491759899c5c3bd0ea908b89afd462cc25613173d45f146a969a062a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x51080801004000000000000000000000, 0x43a556050480400000000000000000) :=
  check 8 7 14 0x20a51052e3b2981a2a82882c7de6711255f8799d7551035fc6481a67258e9d413a8703e9453aa323ebf2283ea062a0f38fa2b1d2e4a78281471f2897e0eb8fa8cbb2fd171d0bf8fa2a7d29cea3108f977510b337a748a08b82bcd032ec23a8b9491d253035dafc2746728e2e2bcbb3782a48b1d45944e20594e914fa22a20b299292a539c5190eb929f502286bf116a712b5794ef311d53bac45c5f88b4ac7d19103a1a67258eaecea470ea08fccce3151141d73d3ea3a754388f9ff250ff5092e75518870475171f43e666f29d2a21f1d2e60acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x11080801004000000000000000000000, 0x4043a556050480400000000000000000) :=
  check 9 10 16 0x1971d41409d5fca50f2dc0c206a79583bc750565a5c3e85f8ee53c4cf614e47e0a72c4d96a311795832e1299c7d2a45dca8381bd7f0326691c264abb1763a92b65817ef38fa271d2e62e4080e31f3aa0a4a9969e8bf89c75160a189a0a7f83950537cae3ecb2fc4142863f1d2fe2e2fc2fe56751c4de1171de3b1f0778fc9612bba19fc206a39282861305948630ea8b13395902b315e15e7d07f50c2626f38a83d81d5055f9fd164156713142eb08b51bce3f2726607b8b9c4b932c4b8b6a7518bb5f93347cbb1175dae445b2c22c8e10e4922d96a7aa8f308b38a9c8105b04091e66eb5399687428870eb116859e83acf4fa5ca9c23a7565ca41bcff978ff51929253035faee4a0bb3ac94165161165d59899cac2bcea8b799f62a10f2545c2568745cba7d095c5ce242ae5cb19045a12cb2eeaa1d65b13337a12bb4391722cff11665a9d461965121e7585b27a3abad4e874288fcacff02eceb552ec5c2ccdf090e20af37a7a850cb9494671288a305b124cbaa9c4eaa74a816cea8b05b22cbab307f28d164cc7f95a32f3037cbe6612b1795a32bb0e22ec8b4a9460ff090fe9522cba09214649389431d3ab2e2a1665d9966f02ee2f193890ab9205caa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x401080801004000000000000000000000, 0x1043a556050480400000000000000000) :=
  check 8 9 14 0x15ef334c225766581fcbf1f69a2c5cc940b6699d512a7029d171f4ada67585cbf43fbac2871f4c52b4aa4a37b4d77170818a892abd0945c97075cfd1692a128bc9ce219729044cae5274a2e817eacc4088f698255fb0f0fd3cd0206f7ea252b1d0a38e89fc75fa69c94262fd3a90223da6a70de2cca32bcf62fc47a8e4e69c265210331494b945c3fe4a37a2ed342577032524a4a19038b94f3138894cad133f832e831f29d72e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x10001080801004000000000000000000000, 0x41043a556050480400000000000000000) :=
  check 8 8 15 0x1524f5e73f8fa545982ed0f3d28d521132b0fe087cad16b332cdea94ac54938bb8b91959bd44a844bd51f44e4e227291133e9ea898c80cb94d24de9554b94176fd4497210ebb1d669a8ca7119232f599afd13113a487ebd5122ed72958b93d08b53c6513051afc8b2e63229da7250fa116bb5f92afd81822d7687254aacac1168728e7a425770309ed150e4abf447e7a32e46798f395c5414eeb4a9465dbd55275032d16fd2c843c9459bd4a30f565b948507ac5ceafd0539768732dca7a98e32117151d6f504397d160ea36a1d4f1954879a0654a8ceb044a55fa89952b305f1f50e43d462127f4aaecb611554cbca3698a340c72a3f192ec45de60bb075d9fd7e81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x1080801004000000000000000000000, 0x1041043a556050480400000000000000000) :=
  check 9 9 16 0x74c543ebf40d39299649a2845513317e90f095b4e0e4ec552d3f62e951238c9a68482ed0e74d95fa96c0c2572f83a2644e324bc9521ecb28d133ce620f398c5e124e85da1c9508aa252a51cc5faa903fe52891fee97ea2646445a1ca70f3579963accb53a129512a2bde6759967482e4debb7fa272b5484cd0e4cd7ebb28c5794ef30a33fb4d13094bf5125ca12252fd7990975a26146e905dd0e3f0969a543f55e5188b69851c7dd606f5ca1c3fa8c3f95e955da26a98b822d7f19424a911623dd608b8c9b4950a1c3d0e51aa67aa701b696fd34e4a8c92734c15f2b3886f98aa5192e8799fa8b0bf8c9fa6d10e3fd46a902fd47433885b549fa9544ca454892bfd4628d252e57e116892e445aa5094aaee071d0bb8493981848e2ebb3f8bb8c99634c29d2a890fa69b2dfa29c274eaa91d25f87d4253b1715e4a9195face2a1258797f131274657e1c45dc64fa54c0ccb72822d0ebb32ca7043cff45976872887e9852a3cd7eb3053aa50e4a895748cb0e930aedfe89cac758bb23292a8c953a5fa898eb0af799d6b328c5487f2bd2a43946bb44cb6119519fda61d28cc257f1703897e879989c9c4fd9481c65253944928b6eb0ff116bf34cbb8ca1254a74ea079a2d0ea7116bf42845cb6890e3094ac0e3a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x3000801004c00000000000000000000, 0x4ba556050000000000000000000000) :=
  check 8 8 13 0x329e438c0c1fceb3ca1c222f93f8f705f94b1cf29502f9bd3e851114aa0607988ca58e972bc4aa0a1053f9ee3e1d333172fd8184f9e46b21d0a1026503cc34ca4b9ec0f2fd4548e434fd4b98d5e8b095578da2bc4ce322267d7ea2d2e9311124e520eb214f31124d3e111439d27f10a8b8b8eb038a7c813ca14938686f12a9712e7b07490b51279169f8189f2068b0829363e7b9fc0f799934fe6f2143ae063ad0a7912f318329e4714aa5df29b12a7490511620a869ad8e850255fa8297d169397845e3e4d0f78fc0c205363a51637a1426f1f45a06938e84d8fc0be791b516850be17d0a45a4d3ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x3000801004400000000000000000000, 0x4ba556050800000000000000000000) :=
  check 9 8 16 0x7d9163ee2e9508bcb4af4aca4e907da56560a32fe225095e793a62e17f19639ec1d3171d23a62e86a2d5e0af45c5c955185092489c658e8d142444f2117077488715ea3414e20caa11d24a60e8f96c4fd8efb8981be2e7d9e4e94aa7c2fd5e638af27cc77d93303c8e31f99a54fb415361dc2bce2fb5194925406f3ca55368988120a7957894c4d8e5b1136393e44d4251a1d16f91fe1fe69a8c989d2958b85fc64998389b446a56620bf369c6325d8182fe865d06d8b9f611aa34589bafcaf07f3b85b36974e250c65f217f031f281a2c34e62898bf0da819f2a38c9d3172320a389c644b66ed38b852ce3197cbed3e0bf8185f9c5f31908c9c46d3e5461c40c2a38cc5c8bbed7e1038e9252a9f7ea0a3fc44dd6f934d0308d899a674c341d626439464a828cfa615cbf4232b988a0627c21ca38cbe5037e8464c32f3a61b330a3819038c9035c9d24cc99d0c40e869bc65f22fc5188b699d6b92a2f93a61a09f5f9471925438a565f8f6f90a345ae5fb178f8a30de075184b75d459f62fce928e2e9f083a7cb9308af4589f13eb97d83ed3e27dd329146b98ba544582be568b469334fc34256953f8775184a9fcbf0eea38b84ac9c1c57e9712aaf03f974e22da8df607e9acea4904bd1f8c96c7f24a8caf28516f98aa4c3e5365794640d8e26c409f2c78a83e536710f99b9fc61146b986844546c73e44c51a0b95fcae321264651a615184653e4b9848704aa5cd6499bd370304d9acbf13e9308d51936146f93f877499f6a21451371d9bc64498c76993eb930c3666f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x11000801204400000000000000000000, 0x24ba556050000000000000000000000) :=
  check 9 8 18 0xf78ca868102a9dc633ca5c1053fa046610d87cbcc68d14e25dde3f50f21e2d838a552ea7899d6518879dc1ad023ba343f84ae3e7f4aa32a7919ec778a31f65f829ea32350cb695284fe3b857a54794151612a778a38abec8b088a06953c916a74d89285b3ca0403b9c61e794d8fe3bd0382a341372f31a2cde0f28118c91a060812d91626af0e2a30e203fc7d03295191f53a5481a1e89a2cf71725a8b91589a661f7151d43a89a5fa0622147250bf37c64e505198ce29b06725d468997efd8183f51a9b03c9c4c69708b9ee263ca2d42ff04dbecb61f69520a6f22d1a08b9157e7f3685fa54ea045a54fe378ee8d0952d9d5720bf229fd193f4174ee45a341b4b6755081de3e7fa8c3b91f81afc40d7e7b9bc4557e878a312f5f9de322342fe2a83a274317f1994bec12a757d89512b2299ca34694237883cac1dc4752a7f1b63e37d0c518959fcee36c6428c8e47e0689bf57f1738a4c086c4cb6819943b8819266d5f91a711c81c52696d2c1c526818409947751c7e521372306d5f85f9c4cf030552f8d65b18c4cd0f3c9dc3dcbe03b97a5ce25c8ea3ba4cde1d481a267707537a4d16136791fc194921366d18cf25b0f78c837c5dfa4dc0d4e87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x11000801004400000000000000000000, 0x24ba556250000000000000000000000) :=
  check 9 9 20 0x8b4fabc4f849646954d97e1029b04d95ce27711652d3eaf51bec23a949c41d4f6071929d50ea33ebdc2232f319118991909f82bf60627c21e460fd2dc5c1df2392a3a75899edd64a499a541e62b1105307991c7d0e82bac43e2e24b1748e0a7f83dbfc3da1d057bc0d36a704d96cfe1d67da54630f7819bd1a09b43c0c3ecfebf36821c8e3f91a8b3e816d7efb3ac24b033783798c89a2d2f2703e974f78982d9ac8753828cc62fca5a8d3f29206f73ae4a13b4f916fb8ac642fc29cde8f9ad3e27dd6fd3a82fcfe51916750de8d3f4850fe21cfa4a8ba07dc751528e325b06351afcea495c84b97e4693f291d472a4a2fc5b8fc5c2fcda7d09f02dd2e4abf26c8d25ca617e6d3e89524a971faaf2fcde0fa5b0af37a547708ba8d05146754f92a4913eb98f8729bc1542bc929f1dcdf257b84d9b44fae4953943390a6f25d4f030fa45c3aa550553828c95a8c5d1aeb03ba8c9f127a3afc0ef43a08bf28c5f9464b9dc51a7e333b0929fd2a5794351c5e2a43c4b8fe25d7e25e7fd2d474349c13f4b89836c9497b94a5c3d7e43c4f87727d7e46d2d471994bece21361366f7b894c14f733847d7f254b917031198984bc9487816cea633fc557efb3ad4293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x1000801204400000000000000000000, 0x124ba556050000000000000000000000) :=
  check 8 8 17 0x92924b90f5319269b09374972fd23226e224381eda67907936c14948a105094cfe7b69a327ec4d162e41167f5ca4d1f0a73ca6c45572fd01fd72671ecbf49b4d2b17139071498954b90e37943299297243c749ee6d045ce63b1f8c9193dc414c649ca44150224c794aa35364143aa4c971162268b232932e63a20a8b3d9b5a647c82ba420a614592ab90817497f297ec0c28c2562ab9a08a322a794148aa0ab988826cc6a344c88a52fd1722ec1606079979d29703698cfa3f91a9b1133a479a49131e5053a4da8b50812ea3a49e5eaef01c49524cc65240cf24441467f3c9d2f524c74a525704acc652253033ca353647d1744c25b038fa270544428d132e4f3152261366f81ca5dee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x1000801004400000000000000000000, 0x124ba556250000000000000000000000) :=
  check 9 9 16 0xc78992a246954dbec254ca3c8777d88b03aa7cee8889f7ac6c2e622fb7781f5729704d974ee7a9e5caa30a13c9724a8a10a14fc4c444c6444f54093ea34147aa55de28422e264aae51963b4c2362e24afd464235467b13e26ea346a2c829d29b8183fa544aa6c1fa8ea0a5f51a2c2e52a82c0da63ec233257da7c12b4b46851a2c957d9fa1257d86d45a8c1fd367da55a71708d4f916234388f69f06728d1a8b228a134c28c9b2ea731d116296a37e905699369f36827ce2611bc8b4ac0c4a849459f60e946c0d3611789a8c9b13189bee86e594828d2ab912a07b51a5572d31160bf5cd0df64db962a931de226b91e6227a827e66ef20a27cf24bbf60625c1fa8b4bc0d26129979e43d4f29513e21d053a63e4140db23829d27b24c9f94c0d36a707b04fc94db1923425cd624cfa129729eb331022327b24c27a7cda1ed8f2530833c741e4da7b53a6e0627c8282049594c951a8c93703017cf635c951a4db1c26e3a469ea0f646ca5ca21d8e7d5191d13e27c4a63a24d3e9b2e4db2504aa7e81c94f611d9981ee526d2564a614db1da6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x11000801004800000000000000000000, 0x4ba556050400000000000000000000) :=
  check 8 10 15 0xc7799963bdd631c8cbedca1261c42da14799e517333dc659192a49b3ed0ac78ad64116798a893091c0cf29b82843a6c25e5b4d9e49d4a8459e41c50e21d3b190f74987945996a91962b98e1d67ba4ce23987316cf29b42c74438a9081b94e25b45926b90853998e1fe2265b88bec1138896e3a829fa7fc0d160fd496267b0b92d82d9fca939c8c8e9fa1e7193bcfd9e83dc4c42bcd1616c79aa4ef3f4e711758249fb2b03ec9228c74e60e66b3dd725b4983cd193f953150ff43bf41fb031fceb4390331cdf1d12709659d408b3cbccfb8aa0a226e5415960953f8549ad8ecb0954d80b2f3458f71926d0a798e9151054d953031164d9e60f34d9fe2a8521a82b2c0fe9b659be1281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x11000801004040000000000000000000, 0x4ba556050c00000000000000000000) :=
  check 9 9 15 0x1051f623eb9459c41bdde950654790e4584963afd828599bd2b0320a1ee5506d8b828d17275cc14e21fa7b4aa4c548b312afb2a843c648b3ec1bdee1bd66458e733152eb8ea142c8e21451786896ae5de12a930e21e68b5496c4991759812e55899c495799fc12a713b926a38a879c24425e67591f898b9869c442626ef829742d84ba4de60b6ef7585ccb48502dcccbf28ceb8e87596d72937d8710496265f9fb033dcb6930fd2d87e96d2624afd8181fd26b97da8ca61ee3f838974bf254b92d8d6f31334b8593fa06fb3790310a49aa4ef051c95d6818455525b2e9037fa1c3eceb40e8e0a35f8e45f851afc6b8c8eb5494526b9459d407f9ebccb38a88b8281c5e7154288508742c643f54659c941e67f499d651bec40cea1528742a2c818fb10a8b798464b7031fd666f103928146f793c94e23ad52bf8e81ee26a320a92bacfb07192aa41fd6679a06549bc24aa393afe1281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x19000801004000000000000000000000, 0x4ba556050c40000000000000000000) :=
  check 7 9 14 0xe293103498852561af33948e9721b451a34811192d97e23d72750bf388975491a4d84baa48d2e5199189b7fa4e0612729093428ab1d5985b0389442d9d4aa077949c438a3425c5b359d63a9337c944a8ea256932be2a9183fd366b0758f8ff9293626e0a9381894c9cef5982aa752552995c744f64f050a3aba92091d24ff272a62686c55e709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x11000801004000000000000000000000, 0x84ba556050c40000000000000000000) :=
  check 9 11 18 0x9751c4ccb0a195a264b996f326624f137989d9fe79ccd46fb15e146495df235981528d2e68e48c46a8ddf2512392bfd961c424e71152cb9584b9ee2709799130509d44fe328d13325e8e919e6a93fe26cb26c235963b95ea37d94c9985304accddf233fd9612945d0591bbd660ea389e5050819980828d2d936b35790a950f2236566388cccdf60fd9ecce3ecb799bc10eef6583a9e44cc99bed1fa38fb7fb2d460f649d46af2843a85c9945c9d552276a92e84fd5337152fb7fb2e260eb491c416e260de753891aaf284444a5cfe568983c9be3ecb79a2c3957e2271d20a4292a3f495469bc72a2ea2116cb0e545c4ceb0b91fb1340e4a44e13050fd4aa0af39e851aa440ca32d9964094c4ae3a848713581fb338e9725b79835a5d966f1d60d68d0e6a90e6fd898f30fd9383751abce265844d465b12d289ad050bf93965728b3a82342bd0337c64d64a815e81c9495379adfa2268d255ca55044caa710412aa3481928257170f345c4c97bece3551132489bbcd138b996998af17f1332df719103378395197e17f037ec95053a83fa4a712a293bed2b1d03ce0b034d8236270593c265208b51b2c2085fa8d72035a35472732e12424063249051a5f8318d68d659d4e5215171345c24e972fc12f278294c578972567f28e4f13436120591361c657274a9fc4ccd64ae0a97038c260a49c8bbf52aaf378849c423e4138a1212746d2c9789996152a31bd727521516f31134b9164cc2eb2ca12bc32c93bccde953f97e1fea90754b91a84c9c0af93a347f394e2408939247f3a94c8b51bee2a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x401000801004000000000000000000000, 0x104ba556050400000000000000000000) :=
  check 8 10 15 0x206ff95a4c24c1d52a7f938a297c49a5424e8acb6983a5a6938684a84aca63a9381c7d1500eacb3fcae2a206b91125cb2d3a069cae3a9307f34d3a0e28932cb91a70d0b951c0d271f456828b09508d4ac0ca195840d27319392b6987f116c713a27b593a89d24c7f1a616d26889d4444b68d136699293f98e6f4a851a4c7f08b3f816cbe8d49abc9ec44d340cae2a24f0331c11a93284ba0feaf93813d94a563a9327b0369cadef0922a1fd02379260da7903ca2e4e7ba0536758409d6cb24dfa0e27903fa548922d964288912b09499d43c82897d26888794a5090e29b65a05a62243add29b049c7dd244b4cb98688acac758e9458f68502567a75204f2116d31a68184b2d8e1d25120494b1ceb0ff45874bad0940a6c4a63a5cbf43a5099ea621271f7e86363b4e06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x1000801004000400000000000000000, 0x4104ba556050400000000000000000000) :=
  check 9 9 17 0x1671722e28ccb549d4445d60af51996599fc6b3082db2cb337a5454854bed176e9fa119548a97e9ac4648ca62fd22a8ce9374ea20622e7db4e6249224e91d2dd4b445c92fd4a91114186cbd1744c11d5ca2cd61ac5f22546748459ace9549d422f1d74a143f434e8aeb26e2e15eb90c2e937a563e9303b9e6624c6524243cc467a519d21027fa2cb3898969cc59abcff44423ed32d9bd2a0af2869729464e902bcca5b28516a96e9110f21e52b294640b68b89aa5963ec308c7889025b0c2af04accc50becc60826f3ed091472d1492065288c5ca92db4c12b2d84815e612da562eb306f446661ac699bd2a7d92f44d52cb448a0c4c1a7093ed023a8979465b548fd25ed34a854a2c5cbec4a52a5c96138c263a28c09fd7e0f090d6b92dcf6232b02dc24b90927f0fe7eabd2a12afb47c8b5190974c5c4b9092e52a255468985ccf4a344e3f0d0659fe4e06f44a5484ba55eb349c54126699be1a17c4a63244a4c4d886d14852a495499be3a136359a61194466f450d394a552654c749e94b9492788c5612f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x10001000801004000000000000000000000, 0x4104ba556050400400000000000000000) :=
  check 8 9 13 0x2e52a45c9544c7c0d386d1666f704f5967f3c87bc9ca944831cde894ac5429e321762a7e87b8698f34553c64a90fd44a540dd3fcacb3158e84acf42fe929e88b839a6255f71584a0444844d56560c769cf51940d4e40cc77b9130559e88bc7d4647d7e4aa4c206639567a0c7659e6264aa9dfa1a73d0d394a32449729302e633033f67a19639c9d2aa76e9073ec458a983929375f71727a22d461531d1a7092e4b6065a2ea27f29c8ebf50f2b1529e97e27a873f94e49ca9838cb254b97db1e2a75 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x1000801004000010000000000000000, 0x104104ba556050400400000000000000000) :=
  check 9 9 15 0x8b8d33a9ef491172ecc4fb4243de323f9524d83ad245f29c2126195a55a693028cca7f45a2e22444a55137d9ee2a437c9e12af18e0449267795c5c10ea73281274b95d24cb29ceb19a281967595aa41de36950af24ceb1598bf428e2a0fb8a9dc43b2c93047e2e493f9ee518a723f1769a568a45c53d1447e2e950fb2e82e9d5271598b740c25b4998e2327496ccb69847da65496c54c0ce61ba45a8ca708b2db2d0e08b7ec7cf757851bfc4251332e568b87fcac16d465fc5e3e930d365a9c29d0934e56f7a28bf17e2a438afd1324ee98fa7421b1f275d24381cd36699645f3ca9c699360f29b34c7b5384eafc9b34c6f84bdd0a15f0940c14e898f8891e652fd084a4d273a4fd94a6c1d29d424b61d29d4994e12984a4c22f319494f0312b8b94f1f398818749852653ca536d34a92b2121664dc2656638fb9da148982a4b70929c7dcee5659a2e9309b3f94e0de7728d52449d31f1363dc45c4ca33a85d4a822e267f3c8255127bcad1737abe2b1d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x1000801004000000000000000000000, 0x104104ba556050400410000000000000000) :=
  check 9 10 17 0x63c9cd30fb5799649832e13553a5a69546424d160ee9322cfb28ce22132b8994e12e773ec7db1c16cc744abd96a911622ccb3c97e455314a845d134910e95262a11152a4f24ab2dfe455030e244952a3089454bebf0af24a5526fd024dfa958aa268c8951ff1915efd116284937d9fad38bb74898ff40c45455526f795c25a67e8f25c8b929c7f9272912917f1f49884a3e932bdef450e21471f4a4b944c51afd2653c5c47cf73894e1eea732e53038c8b90d34987e9ac429e666a71a605fa4e2f197e9192e6071f1198183cc0d4e89869d1612f704e97274a4e4e3ec7499709275a61f727212d33a62e7e869c24b93a58f152c82e6071908b32dfefd069bfdba89a063fc6ec0c28ce7178fa4c2f840cb6cb44e32849d25ca740873cc0e463790334c6f6586994526a710929d2614e7b3f90929da6f73680e3298bbec0fe6395896cad2f090a338c0c2bcf217eff0af24a4e52fd0498f24194832e2a0df153dc2d85b2487f38a4eab2b4f6121ef0974b4d2a1267121c3ed26b932c22d0a49996a702bce3177da0689849c0d133f6621ff450a3498af8994f1722e53c0e33290a34999653853cadfe172bf81c7c1726f2844b9ad2651bdc1feb945865cc4fb6388b1731f0a33894efb8b8519167132c2bd72539966f065c24a7b0c8c3dcee7487b9bd727d9469395c55531d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x1000820304000000000000000000000, 0x428557040000000000000000000000) :=
  check 9 9 16 0xa3274ef0d08984a5422612a903abbc37aa4ba4392b1112d09196a1ce5378a30fe8725428cfe779524a9d612f90f98f90f21f2b7788911f729de3f9f5a63e4959288fbe40eaf92263eef84c14a8810e779ec95f21fb33778795492a8d01132b154d331a34fe0ea47e0a7f1254b90e6d0fe957c90d0d38ea549708fc3d2623f0912ad33fc15de47c49bbd192460f64b8ff1f46e83092321fda70707f84a32f90976991b26f1f3fc15ca991ca10586a2c929237db96260dae58190307f91b9409ee597becff51813cfae51dc7fa2d3a125364f634dce770d943a2c449257f9cea946843c7420a8d3f95e021d2f3f898eb2536be425dce7fbbc44d0f1f286a0a8797832c843e626699ac8707b22643057fa2c3e4fe20aef06d20b0335c8cf60de7301be8efb36a671301bdf681994da3f87da066d4bc8d0e07b4b8ff230978fa37053e5cee54c87c9dca9043a2e427784cc744cc95f26528c2262623e870ee43c94a97c9de092be4df1339ca3869d444d0f3b93223e2432b47e5b417787f28e2433b8fbbc13b43a0c3c1ec8926642ff45c141328fa1e461fe0a7c85063f0577886c8df620a7b0979f9258fbe626e549b846389507c9551a37a64f631c31d1a137929b5a6991034684c9b48abbc11d33212063bd32909eda6957f90d14d20aef319a699089468b621a6d225a695738e71eef91fe9d036be4c732a640ca6f639054c81ff097cbed2a7f048c95321ee6f25a7b8f748a658e3b818cfe994aa340cb2d7c86d4eb850e1dee71de91274708384db23819097c98e8751843dc3054547d91f378fe4640aa6f1fd1a32c95093bbe47c87da362a86822515a0b4cf72743e9124bcee75c260aef0184ee3f995de03dc7ccf053fc4c9fda646a5526b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x1001820104000000000000000000000, 0x428557240000000000000000000000) :=
  check 9 8 16 0x81a44a927c2670786891779bc3bd3e1270f21a35c4d520871e61a751531546a2c1226f8891a3bc10e7b32c74454f243a356e1a6429f44f817d0ea32ac25556d377869a8d8f1558bfc819034f956015643272a53f2516e4f89327e3a152958a9d62216ea908b4ac4440cc7a28fb22d2afd09f81843c558e2dd531d4684f9f413e614a98f15069aad2a63843b1c794fc9562f31529085baa442849a1562ef8783bd0e972229f2dc28d3e10f3d93c875ba2e06093899ec51c1c4391149a5445827d166d11651c1c51917453aaaa09d4ba1c20f3b4585197d529306d45adcab4289f06f4993f0748c22d0e4693e974accc1ad1a498a30f69312f9888893e0e3da7cea06f459de9308b4b9572f0da1627b77c8d0a41c4de772707badc8c4f849a233b4be7e26669cbe0e4bcb11ee47210ab27cc213e54cbcab24c9795f232ccc52afb8690316e0934b9ad526528c7f96e0b789cc5522631386a1437898ced117d91607b7d9164b96440df68946a55fa44442a4cb7033aacf62c60e0f3499ec8990f0db1155a5c3cd2658c1e429503d87d79c86227e837a54931f49783a7c146754990a2ad2e25c28e0e9f9f687a4cb7458b128c28d2e7d12e25e8b2bca33abed3e21c3da7c10b3b5583daac30ac6466706f3da4d2b0d1e64b9f60de5783a1e41c27f114b9f46d4f88b12145a146d5baa64ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x1000820114200000000000000000000, 0x429557240000000000000000000000) :=
  check 8 7 17 0x1568521a3be2a70b6ce71c26d9ce40cc77f869bfe2a2067fcb4f71fdf21ce910739dcda6da1440cda7f18e18db7151264f842b4dfe34dce215c30730c941269f40cc7829036d82cc14e70854990ef909f829ce793f844b6cf9055a15b70d03f9e50e10e795584fa24850ee4faac756d9f31539c21e794487f7584e9d62a10eab7b8ff043c44ff2f9e683057787cc9424e1a7cc1448e6610b0d415ce215b65b087428f93bc9f82aadc239c07755c55fe22a7512f3fcbf4182bbcc7699f44f81dd124bdd6937798e112c740c474daef7f891a7c8fbbdce1b47f926851158883e89342c74498877fc54ca10f1f0f78ea2b2b55bbdf3090559b47ca1c7d1fcea0da8731cff36d0a1c28707f919b685868e136c3fc0fe7f93e65a3c644650ae196be64a7b8c713743bbc3fe5a214872129f3f90977be44fb6e2afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x1000820114000000000000000000000, 0x429557240200000000000000000000) :=
  check 9 9 16 0x7dc54c6f907b4a87dbe4ef3ce2ab70fa1f6e11fc12387b863a0eb4ac260aef10f8a867779c2db3288e895709b43bd0f2341c226931e64e40c81bbdfe1f66570907739fc4984a9fdce0933e9fd0982bad3e3ac3ce2afb1053fa7c991e43cca64c87d9e65b4a8e7264e10797993282bad3f0d09183f994f73d928264da83a1de609536c75c210f92c8c9982c0c1ce9387821c7b70c75058189975bbc25481bece13db6d6e9d11a39d224e8ff276771bc48e0e41dfe7087db844cbfcf621305759fd2a26448c3515212484fa468eb4c83e98c3acc7094293b057783da748387d995fe133074960a7f09d3f8de1268527439d07379f67f4ac343fd224a9f624a99132ff132e14144260a4c9fe953fc0d6e24c11305378498de618687f99d22951ee20a6f4a9264c922ef55b4c44491c551d1033d8898ab6cda14747cca7b1d689112798c8990de1125b8a8ca26632f906543bfcfec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x9000820104000000000000000000000, 0x429557250000000000000000000000) :=
  check 8 7 15 0x6391b0725c4fd2e57926f912e1d51b0d12e27492a5cc78c84ba251a2069769c749082568a8d4855e4e98e40d2131da7051a61329723412ed38ea55e610d46a5c425120449f54646932425272b4bbbc12f252652a25c8912f2265709265ded3828359126f077379322651210f3bc451a77879c644cbbce549a5c165dea37caac22aef5184aa8c08587a247dc54dea94987dbbd56152890a94483ca8c9309bbee1ea98a9d622156ef8284966244cbcab4c83aa4caf12a18ea957956494fb49c541f71d548fb2655e894688ca641ccea8d045aa4ea1e68b1cd32af0653aa8c3bd46ab20a87810e5f45c6499bbd461d477838c7cbe8b0ea119728eb0f999334864a6f54a4df2db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x40001000820104000000000000000000000, 0x8429557250000000000000000000000) :=
  check 9 9 17 0x63bf413a59394e209544a8ddedb12a43c2768649bbc1a65b4eb9516b71de0f363836de7193f55e5b1f6a3116117337e92377a5c45879a2cd63b8dea94f822d224a952af5b84abec6f1f6a3395560fb12f5bc3d16e5089378fb7586d9c423ef35b8249c489a45b66545aa44149220aef46491116a96d843bec7d55a8c0fa553b9ca0d6551057e9f53e9749be44458e0fb89c75528ca0a28c3ae46fb2464248b3292631cdf1311207d9fcca8b518db1907da464248b4999546ef057a24de1e648e265b1d6933592303fa2d266551aa5f20f977a8c288795198e05b57bec799f71115e23333458af37be5520fb4cdde16d531d4ea7c338378fb04acccdef933c3c4f87f99df21e71f23e2273b7ca230f37a2d5227c3bd2a27d531d4143b916338fb22d52f951a4db609f82c9c3ec42be50d499c47f8877d8fa05f97c2526ef20a24c4a85f51c15de86b4d56045995fea902da2c4a8a9254b6fb4eb6c1e6955785310f9e92f3c85b4aa2c2467944bbc22d3edb54c441169d1094ea55df055b9d47d88718e7598e461ac458fac704137a46af0b6eb27e978984155ef908b889f2a934d6e0af7ca7c5783cdb7413ca545b8af3aaa421d2e7595e0fea906b79a5caf7c8770557c9de9755854abcab6d9f4222f35492a2a58e16e1d7234cd3e27f238cc4c957c82db1c254aeaf6dbed120ea8b1fc75845cee268286f0759faf92a9ad0579a5c4152eab019cd653549a60e6a90759d4f3549ac222753cd529541516b706f0753789bcedf667878879d41461e5f3cc13e7599875879e6f945b6d268d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x800001000820104040000000000000000000, 0x40008429557250000000000000000000000) :=
  check 8 9 13 0x5496c6988b79adc699268784fc352b3be46e707b929233e82069f2d9ed16db0b70fe9f36e4a40c3f9a6e7728d32064b9a6f3086a7d2e69b9e3a991417292a07f4bb9c81bf4ef4f81ed16716d89524c0953d96e0677c2438872944394a2d3839128b5b877b9c72adc729fcd309f38845b4d6e6dc85330516e20e954981b50e970fe10372881c860b414cd2e9f3e81b52e87082cc4b6db3fc3f5058383597da64750d3943961f054ba4c34cea7281c60a1ca71698cb413d8d30b687105879a69583912b7458329d44f824cb7698ca8b36e43051b621c8b5b93e3e9262468707d35b9c87a4c9f4bb9532e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x800001000820104002000000000000000000, 0x40008429557250040000000000000000000) :=
  check 9 9 17 0x3ac9725497b4e1af336c10f91b9dde869316d81ed2a77c34ff69807f2eb9cde51c8c1cf0f37a25522269f3bc9536c36cce6989745aa51b1d11a4246b28cdb22cea4a804fa5e7a8d79ccc45a54458b739d52519d61a02dd170d3592b457e82352e9f254909075b9fea936e4b1116e08572a12e724a4851672a129f4b872a5d0721a6dc9425dde4a93f0922d4625c1f52ee703f8fa5973b943fa5472a428b03aa561b25073a25de7f96f0969c144a872aa61e2a492a7ce54b887b941fa6b4153e970ea4947e9df051d65a1fdcaa33e83fa8ceb25c518973950e25e0a12a54a8c6f3ab9c0c62f8eaa377aacb78483f51a6b1d50528c13f79aa50f32adc0ea194df332455251a96042aa63a72ced0587b6d16f912a242485de6d99c86b95258782273f72921415de5907d07c995fa2364a55394d63960a9f4b84bc142565982c1c1ecfe9525690aa5a6037c95f31323adb11a0ea517c8fd44a547ec8407f9d9be660db486833b2870587b9410f37be47b4850a4347ec4d2143cd63bd132270f828249f44cdf28543a5c48437a55e6395210f392a553383b4d16e101960ae183870a25f239c2ddf273b95224143fcde484fe9507f73bbc1fdce20e8b82b95a62570522687b84f91c20bee782bbc05f22c84f93583e4d66570a2d2e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x800001000820104000000000000000000000, 0x40008429557250042000000000000000000) :=
  check 8 9 15 0xf92da7c739b6116717ca8cc708b519b4468899bc39cb7091036da2279889cccde8b4faa46d9f228d568513e042be52d99a5c87abcde44454c3d1616e559d45596e54be6120deaf4ca544a822a54266955ba2c7d7c84856e85069914de0de514591a9570bf443d2a12b36d1a9525a9f5785596e9569818d56a325c81881c6c909e682079778ff413f5461fa6b28d5e9f3e840d2ee13e4779c2db0f3378514f8a1c0da6b74587c9169f04ac856e4bb4c4b5166d9a61b6909bcd31cd2a10f459bc36d1a13f2d708799bd6e497cabd3228c77a06445469f22c6989734d5648d6e950a35593e44d6ef984c1428d3e132716d873a649686da2c2072d83a66320db99a2c1be123e975529f7c836e06113459be669f0839bd5e09f81cf513485054ba65c2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x1000820104000000000000000000000, 0x840008429557250000000000000000000000) :=
  check 7 9 13 0x8197c81a7c24dde3be12e710e0ef439165b36b6c2122de066534e3a21234dca9327dce10f36995b699021cdb318189f22643adcdb24e1a1073aadcdb0ef45a4d0a0a942c74439214f90a1e71d2150d49a5c89aa8b705b5b93f030449fc9f98a4627d2efb0db4f83ac1c6d5b87f69845a1d2f0d13e4996efd4a897c1c4592349891bed030872dc1d6e20f2f4fc6491907499b60da8b5b9324fc35cae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x1002808105000000000000000000000, 0x428577040000000000000000000000) :=
  check 7 7 12 0xbb10f3ecb6a322a3ec449bdee0ea6f5dc4411d7da262a428ea1d576f908f7c8ea0af7bc743ee2257c551253a7c3e89f09a3e4fa7dabe2a2228f13ef307ca7e06428f3079929f675579cdee06f8e9ba451f445e220d692c5e068f5d833c44af3cc888f9224fa8f0aa0eaf9456264286722e8f818eb45485799ac18e3e0c71516d258888f81aed4e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x1002808104000400000000000000000, 0x428577041000000000000000000000) :=
  check 9 7 16 0x444067869cd320f33e9ce2aaf21c9f042c751e10a8f798871f61f26f429d4990ee8aa2445513191f63ecb69f08f3e88f4c9f63ec9944abce617c429d44cdf32f1437c8456225135bcd16f707d288449f4ee0de550de89266220eb0d0f7288f7258183dc94753c81e66b18df2fb1f2319bd0ab10376225522a919f47989396e2a6f578f208f75c4cf3079c3505759116e94b030be415f2910a58b89ba3e0611eeb3e4a53dde6853588689ec960679d040c70d91a0679c4417cb6082cde0686abcff8f9e405f9bc7e2e8282c915e6853d899c5cfb0677f93e4bd5f1301c62a52a15fe4f84362f153dd2744cfb57bcd16a702965e6750d164c8f925eff4154e20a6f122991ba2462a82a9c3e4ff3763e878de8b8886f01da1ce6414fa8f0889bdee3e50589a3e31a9cb61167318cee1253e9331f43c1179c9ae3ea7075199ee16c24b378ba0aa73ca3e06bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x1002808104000000000000000000000, 0x428577041000400000000000000000) :=
  check 9 9 14 0xea5da8c8a85d99546f907b5385fc0cf95d8f76e87babdca990a711751b94dd4493222a892067caed0ea5022dd70d88a3a0fb57be40c68b27e825fa95118a88b04550a7b4483196c8545a9457882c0d1f3d922995383ed2a5b07b7cc0c8a879a15f68187b08f9ecf28907935a44c6a708617d1f3ca8d63271120fb8aa248aa2292aec22ce222d4e15f1544a7df211f72a241f311378dd07f99607250caaf394f6a70bf0877cc0e4a72aed3225f0d0dd45932f91f65fc543cd1e438f345843c7d0351bdc18d160ff31a2c998f847c76060a7171ed033cd0aa70611e416cfa8ba8d1240c3b9f481a650e4cc87a267745aed4a1bc294f6892148aa4418e1a3ee2a455220f33b8be570f27b2061ecf27d98d0aa32064351528d129f0a21f4a39e4f642899215f2528929dc850852dbce2a0fa53d1c7da2e6f2660de6b428cebf31a3d6319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x1000808114000000000000000000000, 0x42a577040000000000000000000000) :=
  check 9 8 18 0x10a27cf284c0c10aa791bbc1fd3e0fea723c8183cc0e1a10d53c8e7a8ac9c08d3aa9c9991bbcf6eb0256232b39847a646f109879d65b0e6779183c9ec28f2b47e4652a1e0628ddebb095816e2677cad4f23379463ac214fe47ddf2324648ddea33db4c223154fa0a10b232123ec2154aa727c8f91c55053d80f69716d3e8fc0c4253efb0496068b9f6760a54fcb5f7191f6ef5184cc4c224de4cc8c14b1d496071722e223254c87dc54554480f6558886f3bc951548c643ec52852c94aa48c447737881c5d231bcf64144892e52c9414a3d888ee6f06592a650e8d3bd76f907d43884a1e0a72879424f61b2877d86f0f620b2344425c7635c950f0306d52835c4c265f2918877bc0e4a8ac644446ca5e26818f61ed46ef5d90505fcf64a23ee5828fb125378d97d84d4ccee427b097259f612f254144b8fa7dc84853da8da6ff14e2468f46847a360a8a83ca3493c1429e4f15888485b31741d0344427cb628e5b4bc540d72f099a38d652a3d2e2066c9ad3e5398c52853a15112067fa233d13e47b64aa48491c0c3ed4a91a0ed9444f284822252a7cbfa89b4f94263a1f6a586823c973bd462b190d610d3c9ad1e20725075a3e227f9e4d92154e8d3d83ecec485b2fb0fa4bc4ba7cf27da121333e9f73b041cca529f4fb9d9e509319ef195182fc86791dc759f67307fb6503288819f6635f9ac22aff218d620e9bc44855f9ec10d35a165ea702960a6b06b309ec8ab665e4542427b9dc9507266484f6fb7fa8da6f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x1000808104400000000000000000000, 0x42a577050000000000000000000000) :=
  check 9 12 16 0x11388a9c90a224b5bad905f9ac8b8f9197b9f645cfb0f64587b222dd7dbbc8b916fd6ca8c1ee0a9086ebec486767b6c91107b26c543d86ebec7b3f5120f6fb1f52e4ab64f751889226f71123f8d620e7f318893dc7c28e2a1b5ee852265192a1f7114be4210b397e8aec4c3391f3d91144d192ba8cf76e828cfa28d0a450319ae5e3ca266d263218eb6516d323248c3dbbe5e8384a8899f71d44d1cf74542271d455de8c936220458cce48cc95053bc4b896c763efd81877ccd2344c08d3391345d7497a266d8c93340d1377c744c6268191388bf5b2bb14e48e2a06b88a9c11a638b93eeb3dd1607ec0d7e7d22c445f7151193bcfaf7518f72267bc44770de242206bf4c91a633f9461f66345c5c8b8379764651851a0b23819ec12eef97844c6489bbe227e846c942fd12fd81bfc22a4c934da44881c950d394134da991bce244c2872d88bed0311126831afd129922cfe0e267112249bc8b46822622670894cc0c8b7ea1d76f9088b4d461464a9f27d96cd34451608b90c540da8b258de3da15035380ab111e48535a3410e8595a8c24a8510a6b47847a154611d8891a6f45b4dee07936d2d2108b23da7070798c8f622c7b69c44234d6035ced3e9788746d35114582dc1c25e425192a7b12a8d69c543dc52d3342aba8b0f225f4b4cd166d8c809319459151a1fea30a33de223de068f121889fe971317f892c45ee90a2da71d1274be2a0a78ca62450d65388727c9ba9d160d72f699b63a4ac8ca568b3eca788bf5b2f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x1000808104000000000000000000000, 0x42a577050400000000000000000000) :=
  check 7 7 14 0x1ec414f7031053dabc20ad32343689544c448c91aaf45bdc5781ac8b89c7cfb0494d70354bdd4622c45889a2d13152468992381823e266d88a9dd61bc2a4eb112343c8990f27b81916a703ec0d5220e8d03b37abd16f715204bcacd653c9c2a5f6a33f48b888fd111359d31546b65e69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x1050a00104000000000000000000000, 0x42857f040000000000000000000000) :=
  check 9 9 15 0x839fc7da0e7385f3fd26b71ce39c2ec15214e87b07b44c1d5e2148b9fc3f92a7b2061173da560e8b5b94a247170a5a1c0c958bf25ca545c1c5b85b22e0e57052d16b709591c0e822428b40d257f90508b83c847f8b9ec107999856ee749c7c44822e6713529265b8ab04296c7f8fb9e0a29447e0a93116b7819f6a71257f88fd0c45a74898288bbfd7e24c2672573bfc8da330344c45dce1247f4863e89c153241448d2f86c4c25dceff55882b9c8281b4f72f73a5c9310326a2c22dfe25f132d87b818a71fdce49a254abb0a58b85192f130a38bcddfe0739fe994b9b425d0a2dc978d9fe0645c368f612e7724d2a25c7b24ca342bfc0f63ed262adce974c87da5c9528d0b0792825c8bc4c0f6994bc94ee24a8fce526ff08fbfc4eadcab28cee0ee99a4aff45cfb49c1e4205196e7f369269d0fe25c9d9187f2760e07f73a5cab309f6950a597a468ba241bd565b9074994e06f3fa5c36adca78fa161a156e70fe8bc4c0959fd2a1fd0b413793307041d2b41378491fc894ccf40c685529434ae0e177211fe2e1941ff2130a5c892dd322248553c7e0ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x1010a00105000000000000000000000, 0x46857f040000000000000000000000) :=
  check 7 8 13 0x4aa2439d2ad912a0958bc35b2af07544892c5dbabb086bce5e2249789888bcdeea7079c3424a9595c1d1757890bdd76224dd1bb1d1ee8d7d9250f7469947528c852551612f033cc8e8fb88bdca353a4c0d6574587f9ad2620e6f0dd2da2c112952147545ccd3a1d485374216268953841e4a8f24c8b2252d029e5e8f24c8b2a82fe0e8b24cea0d6a722d0a73c35b2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x1010a00104004000000000000000000, 0x46857f041000000000000000000000) :=
  check 9 8 15 0x2c424697bde92579ce1ce932c5b30700deff4bac4d98983fd2eb10f658a4caf0932c5e6d983c841fdfe20e23f073ed6e7f5880ea3fa960ea32bcb16cc5c12155bde261268b2641ed6eb13de071d07fafc2427745adcab1e8b7428449218394a22d1a738f444a152641c8187f8badd3a27481a5c1bd2e44d075b9fc1fe573d0ab107308974ec8503a0a4a07b3fade2f1f588162bf92a4c1128b2d88b51aac112ab45a4b2140def05083ccc4ae0e52c5c528b72bd3214b2199852d262e8911722e7b24d6e9d8f81126f55cad1724c0df13458fe47e068ba95b2fd03fa4c6f2156e0deab45c8b156a510a4851673a2e57adc1ee2e145169d0f38e9ce0e795957073ccde11b071eca545a4e3e20e7f07d9ed3a23ee721449becfeb712536aac4cd0a26677559ce3f9234bc48cef0711b35b9cde7da5d623ec2262eaf22c07b91c9507379f6b10671bc25ccf2f48e26ab057c8dce45dfa22c5b4849d83a4db30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x1010a00104000000000000000000000, 0x46857f041004000000000000000000) :=
  check 9 8 17 0xdeb71050deb70854152eab4487512b83c14bf49c7c3788fa47255587511b0573a2e49aec8889d5b89791851c8e0e09351c95ce2fca38bb640de9724e4a4e9232374111a2352e41d3b1f8280f646c964623f131b2e737a5c3fa8cb742ac40ea99294fe3dc3cc58b9e8a993ed2e13a4c9fc8f5b893047e869382aec1631b4e87f5d95f171215796e25d627b8f70b725e3e7bc860a993b94f0311d32a0a0972fcc2653e93a449071463fd7e7b47488a0edd3a80ff3b9c48b2509a0ff3e91513055588917e750dd3aa0a9d126a702fcdb0792b656e0ab3fd13050ab7b9055dc4428707828ff112b74e91d112ab3fdee770ae4752e3d882c1cff3dd7e934c80f6895594f1f03daad12dd009e6f1f556898f84165eab7b96c8381fcfa6114e7ba24ae3da4c9f8a69b6222de261d419e5e6183b654a41c839fab7052c4dfaa7121798528a1c1ca58294e4108ebf6267f9ad6e3f4a1c148387f3da3a935fc7c1fa82c7d3207f4863f055283dbfd263baec16f132fc5f947077e8988bf83a4e4a07b3fbec51c1c7986b0d63e92f929162624a5f51bf54ad98b8226fd6ca5c3fdee44423f2182bfd769906cc5d4e7b90511a7b23e415137ebfd76a50f38f9fe1312caec7f8a77ec7e0a0a77997cff7ba4c6c91f0f71d89827f177ec7e0ab7818a31073aadc1c442add173ce6681926a701f622895583796c5586b79a9d4a07520a74a7037a16266b2fd6e0bf5b957073cd271f0ab89a06bb11111f4b89fa5c89279468555a2e4fc5fc1d2613a10a9d3d88b97e8544c4c2fe5e49a2f075bb661a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x1080a00114000000000000000000000, 0x43857f040000000000000000000000) :=
  check 9 8 14 0x939585da4d3b0742418c7713aff4b9260955b9b44ea5c0a59ba54da4baec3688ba54935d94e2752ed93fc0c13a7f24aff4b96e0a79ea143bd244c94e84a4e12744d05098fa5ca577a2e294528b6bb0529fd76930778392275aac4949d959de3fc6f84a5d2b0512a1dd260951e493451b52e1d4a509292c9330a54fe1dea30f28d1fc9d0519de8253c1453884a5cab1464b9566d778519f5092dcee85031a5cde959e8bb048c1d7693126ab1224ec48c151392a129709749a2222249aae0e0c6499ae46a30975d84ba4523978752963623655a135b51bbc174a5308448b66f5b8469073faed2618ca512223705359bd094b875a4d56958f81fd2e53c940eb4d0bb2ae8b1192849aecab8b9dc8b94e4bbbc4ed2e4995607f36aeceb8ba55b30d0998991381a2e11b4b9bd1703baac7f4b96e097319fd769983808522a5e36ff45d130ff0ee992e84292277228a32ed3a12ebb2ae9b07928951074a9fc3fa2441cfe0934492f2f53cf48b84ad14912dca314aa7a0c7e1a1bc18e8e972dc93083a4e671705d98e5f230955d855a44a3264958391f0febb46c8daad2f418481132b4ca1253c6c226131307f4c91328c85032d349d8d926969fd2e44c89a36a7265133d0fe2365b538a75184e92c96a132f0997fc6d2e0953f9266f29d4a46c24e2ebb2dca383c7e0ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x1080a00104000000000000000000000, 0x43857f050000000000000000000000) :=
  check 9 8 18 0x3bc3952699109828e54c92d07f8ba554607737c356e0519de1a4cc445189703e9d5467777896c24994ac155620ae50e53d932b728d3a0e92ac44147238ea22750495467ba5a5655c144b841612a33b9059587708497e5e51a5ca555bbc25cd64ac1ed2e122519ecef4305bd2d2ba0c1e0a52b9423b0d2656e1ec45cf645d130507f8ba95469525675aa5271f11e3a4478fe6b4c89711d91a0a46d2e8d0e98da6410a8f4481e60a634baaca57782263e9310523647e0a819acab24d2e44a6411b2dc163ea5728890eb51a4c48a8a1e5d60f20753c97cb72325e3a8d54a9c4961a84a06254f606f549d52502a4df0d3aba62203ad14bb1f0ff03089958912871f4750d3e84bc7e128bbbc0fa22612839763e1fe2ee50fd1fe2e22f3184a560a1ec4b8499d5df110fa3952e4882d9dc849ed2a11783a54893ac15560ea79212952a4152793aa4b1109786895c1e2e8483ac7c4ba9d1777820e6749c5d2b054680fe5988cf425c3aba63a82bbc24cf61fa891ec1ee3b3724cfe95083cb51200ff418dcf64aff0f63f913093587b4a8449244ae3646e3e7f82b953208ea65d23cbbc06d7fcb50d97816cfe53c7e0ae501ff3333a4c4981f927171d48bc163e7f308778473aa4c1d27ec7c7ecdc8e7f4ca554abb10d4793a46491c35034990d147250bb54886c5d46435d275048c5e1a53aac40d1eb7888ef06b1e4e93a90a10aa953c348b849c5e1a12e53a14757787497c9754c74954692512f1d02ad2f2f7f84bba5faef2060df177ea554ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x3000a00105000000000000000000000, 0x4b857f040000000000000000000000) :=
  check 5 7 9 0x3ac8922ae9459260fb908db158e9d415e898a83ad16934a9b21d6a714f153651d375d28d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x3000a00104004000000000000000000, 0x4b857f041000000000000000000000) :=
  check 8 7 14 0x3ba4c4363e0be479840be8d8aa2c8549c7422e3e4241bcea8b2152612f25425ef0536424d5e4582065b4e87dc862a369d63a206089869dcde0df4345c7e0ab71070da309dc41512b7039c151275abe3e9905ba2e3e28c971214b9568b1254bc0dee23e47e3a7b9bc08b97cc31d3a8f6a34981d32f839f7156ca944340be4539afc610ee17e77309f69d4983d97d5610a35c9421a5d3fd567712342a067fc24455b286bed2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x3000a00104000000000000000000000, 0x4b857f041004000000000000000000) :=
  check 9 9 18 0x11a519f6225060b1f0414c2a32363e931258291a41c11e7d2b87537cce22f70154f28d4151206d8e9d53ab7049c940bf113c9254b926ab2de7e10aab099a5ca39189d499848a95791a0e105469e48524d567d8f9110974e922932dd7eb10a78e8a70f747c75323d87ba3c7b94e975285fa642fcd63984cc7c6b3dc9412e4898cd6a72dd6217e3da7482a46af04952e6b13b1d5fa4c9592b49bdc46db2b704ca45ba2430517f0903da4e3e3dc35a4d7e07b48cfc505331f3ddff254b96eb13bc0c21b1f1217fb641131fa092f24c51c7e1b051157482b844a3f418a829c9f416e8f65508f2ba3a6d90823d1d99bdc41e571f86c44ea25ed91338aa3ae914e0917497d270d4681ae3f0d0d9479272114e0db176ea2ae913a4862a3a47dc85bb1d23e47e1a47e07050778f8455d28ec5db253a356e24b3b1d212725037a5d3a49c16431f40c25e3a828ff24e06f74c91f4441ecbea32dc20aa32f84bdd30d4b803795a8cfa3d8d65f24221b11475d282a5e3e93097c351142926818ab0d70d2232112188a1ae94163ea720a47622105979bd26222ab14e16d56518de8512f3588d37a4e1a1218e8da9781bdc2784497c46adc23a6397a9cf213fa6c45d211583cbc4ddfb1d2254607fa4e3af73a6061e409736c44f7150de23e47d1cf6dd1ee819ff1d90b654a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x81000a00114000000000000000000000, 0x24b857f040000000000000000000000) :=
  check 9 9 20 0x11d122b72fc1fc3091d4c9ec859294a971ba23f050235331b3584c9b44cc84f60dd8d9ac416424ea367b8f9ef254b820a91274c27b5b9dc2752e046cde46c6792a0e61558f6972dc993b97641db20ee9d1327d905265767f4984c91a3ecf6b703dc853a6c8fb3f820e61529fd76931052286c9bd228a86c9ed76ab8b88fc5c9908f9fd765b9270507b4b83dadd2648c9306d4c9ec755dc9606951322372325d461329711b3f92e955d8364f63b9d4972155609bc5c4490a753d926a308d9fdb244526bb093379233b824cdf2f9092eab8a847e4248d21275467b11124cbe25c9124c853791f2232122a91a8ceeab09ccbc22b11a4c86828b884cbd2abb82852cec1fdf6a30a38aaadbaef1f611f3fce62e0eeab1261774b83a37173ee4209d3bb749dbec90c5e2a12145e0e1224cc1cee4dd0b2d0fe1469d4292e41c83c5cfb49c56b2212970de849ec1227b4b96f0303ec9a912eca32c8fb0f64b9ba992744c892aed079093a953fa4c4b86b518611bcab4aa1491847e77213d87b5b830a74424f691097358f699498851e54620e991e451a155677a0917049849c85566fa081de7b2d4cc1c2ae4689a2e90bbc424f64c80ee91309ed6e044a44ee1fd2a7b1ad2611b3bc25460499fcc23cd05095dc7e0ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x81000a00184000000000000000000000, 0x24b857f050000000000000000000000) :=
  check 8 7 13 0x1b43762e92890a4dca990444bf45b762e8188b03fa352b17084a54f625b4345c0e0a04ac5e0a7b040ca27b8283b9ad328b4e87ecc44e90572917549ac4887e8ff174a883c5dca7b2ac3883fc1cbf3d90544813a758bafdba8b49c7c13a9323e8888949a2cea121829218e9d442a9449a342744ce3f1d3a87f5288b137459fcfd46a562e3ec24e228b1dc1171749a355210aa572c5409894a7b8ec0e2e11f909531508c9b67e8a9bb1d03cc5d0a8a86e9ad528d07b4762e3f418e6f1d23b0389a5e044c7e231590a9516d9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x81000a00106000000000000000000000, 0x24b857f0d0000000000000000000000) :=
  check 8 7 15 0x41d13050479b65e8e8f71107b5d90544a648992d8f833bdc33a8d2644498c75b2a50990bb97a2e0a132893b88298482a8d1d132124475326f52a2d266ca5428cf6107829144142fa8d21279ee3e2871f0ce454bea349814a4f23f052699d761bb110bb89a348e91d9089c99e260f25f51a95b21fa83c14486831522a4860e1d4775190a9306b8faec46d4ad94ac5c28c6d486224291a0a38a93485052bf5ba27b438ac4417c6f1faa1c5c9a12e09e7b51d0d213f4ef058f845896a9546254de3bd0d230a55184b6874182a5c22d2a0a54bd0d471549848a434145c1166d8e88fc84fd1231382a2b1111f45e0a935d81d643111138e8794aa94374ea1272d8a92a1bc932554b171ba96847d0e3a10b1122a792551a23b211469092b2d22629a9093e2a499fb2f52a2db2ef097a4d4a0972e9f576e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x81000a00104000000000000000000000, 0x24b857f0d2000000000000000000000) :=
  check 9 11 14 0x3ecf6e53bc7d92f2430545a4c047934df2145bdc2231524d2d458242638e9fa8b818445f66324c4bcc61ee3e49a2dded907da15267bafc24cd6365f625b1f11247d1132a4c8eb647945890c1408b432f8fe930898f83da252642c54242892b8457e822c7c854863ad907b4483fc747b499b2958b83d94349a2d1b2224481b49a429fcf612afb49c5425b173d89092d6ea5e637d86ebec144be3fa4c19e5e7b45b65de2431741441e2e891121ec3da250a1128b255271572a8c23a7b07b44a3a222898298dde2068972813642475331f3652a3649287f4ac0c0fe3dc7d152681be5e7d98c956cbbc41606e54b8899bc18cce3960e0613f8db133dc7c3d905226829ee3f030899ee3e908de254a6bbd1108fcccfb88c862a1178ec4c957eb65161337dcbc45e930507d5fb94468677ba2c415161218e984d91fa6c9ecce5f907105328ea8b010523d6e3e8ec8682610f6993fa5526bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x401000a00184000000000000000000000, 0x824b857f040000000000000000000000) :=
  check 8 8 15 0x46c9dd681a2c8982162e6f17e9303ad272183a06899fd2a10a45cf649c1dca20e950429fe36e514e2127b3f8995fc0ceb9eac40fe899f94a145a19fa891fc458f69d2ad2a0b1929dc1ed3a0f69d4a957170894ea2ca7868912466f46c1de8246e4a156638683f9ee2e950893b83fa4c778683fa4e2e127410bf97c5e868b01225f2bcf717a59322651707ba5a2d3a06f8b9ed62e583829d4b1b123247173b92a48e127b11a2943da24fe5fa2e071f01fe873183852c1e4241c2934b46c0ef1f21516559274383c5d094a83d9fc9311b3fac5cb15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x401000a00106000000000000000000000, 0x824b857f0c0000000000000000000000) :=
  check 9 8 16 0x53c246b1518bb1629724ca31271783c7c08f51ced2ef701be925dc1e2a0f73f2942969214a6749977078f824d4a07937a949914a938f892cbd175dc1c0c2974c9250a78f9272b52bde4229c224b624495cbe0e8b9471f3ac445124b828d0a750a3969854af786a2c1bcfd8b8528a537d0437a64294be37c5e0e11a5f1bc17ceaa32152645c45e0e938a81bcc277084c8cb69124c25cc249825cc313379d68558823cef2b45c3d87ec5cee4bc7c4ad21a096209397c85160e6934ca2f075d8589dc58a4c3b90a49912451125b0972964b0d13225ca592c85ee951175da2a10945d0a6f588890a2a4e5e2651ebb13212285089a2a4cdeb183b9444c1bd4b43268ee0fb214fe220969de8e236235b8481ed1642a962e2af410de4ec38c265e9709728cc61472145a2ea54fd234981ed1151d243ca5407b8bc7d160f74942a940ef493ca34758919dc8f5190a095a1d054a09597a2d1a938a86307931a3418d2e398cc24c8f428c67511345dd63c8fd286eb468429d47952a2d4e05f3ba3424d2a0fa7b3b94e75a149183f4984298c2149393c8cde53a4448e3e47d2624608a7d8fa2444a4ceea30774c8539e477889261098fd0ca70a731a4cde9758850643474241171137a94970758492197c5412e5988844d1cee2232f84c4c0ee531ee9a257114b4938ac5c4aea612f53a1a768b81bd4e2f92689049917212f94ea506f49a5e5e22c16c91a097c52a5c773dc7d7623490a64214a33bac4378b14292697058a9e47112944984265a499d51612130a2d4a14f2d0de45a1429cde934bcbdeeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x401000a00104000000000000000000000, 0x824b857f0c2000000000000000000000) :=
  check 8 12 15 0x839dd232b4852a0bb84c4dca77a5c31a9c26606085779bd251ca4843bb953206f86a464b234b87d02135b3e97e5eef395467b0b20a53dc7e063b8214dee5538429fc3bd131547c919472471f779ca7b51c5c1771783848d77250c24c9fc3de76bf81817d227b1fc7d047cde971f515a087f8baec37932044a467d2fcad46538294de8d26489091979f57663044d05179589d9849d3d807b3ec7e77410ff175d9ddde2128b9fc25e1253a468bc7c2448fa6485a087f0ee3faec7b8bc1c4889147d3284877518771173ba247f5d94eef72884a4af745c3f89d2165707117448993d824b1f3393b1705f83984ee10323f1752984993faed2a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x1000a00104000000000000000000000, 0x4824b857f040000000000000000000000) :=
  check 8 10 15 0x55c5db28d24c21522b127e29c4c8993b9fcbf5888f1137ec5c52a9db30303649e0fe933657e551e449becea075a9cf31503c98cca25add44b654a226eb052a25fa92c7c2fcf61127b52853cbd1b151ba1ba6b29c895281fe261fcf27487b44a941bb133fa5eeb83b662e0bf49c1ca50ab10a2154afb45c45e7e47bae668fa9c75a2641ceb42807b90a3e7f13090c4c859f87f8bbacead9868890484f725474ea11e8552b66068b21a3ac3eceb27a9c3ac92c1c9e1d70d41d7ed94588abed0d4743ae5ee94988923645c4f4f30d1d5d644a9c44c22e263add2752268586b6420eeb3ecd98bc551aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x1010800b04000000000000000000000, 0x42877f040000000000000000000000) :=
  check 9 8 15 0x51a9445e4a9309395b9c163253d87b4b849d05120f69321cea22e870c29307b30a254b130ff9088955882c7c8287541513170f6af435320e2970651d4931d03297e1e01fceb3b30c841c4ff17899ed268b15e0a1b9cc69323cde055389433aa4d160de7fb9c3f86f0fd879ed16934c8414fd45c5d2522e1bd0e1bd561131749497529dc3dc3f9d4a60e3250e2449213ad0c389ed169389822e6392a4caf7dbe40ee7545aa439c899bcfb4380de7d9350ea503ba947b8b87b262f989a4ce2548415267b045c4d26971fe1dd2643a94fa0fb7cc4d0524226290c4df27dc5c1dd1e3ecff558975883baaca352cbc8282ae67133b9fe4cdcf1b44b940773ea1d4a20a7320a1ca891d419cea72ac4ee48623134783e63e4d0c6af4c8a514a3dc15114cc2964a1de0a7c8298f72145c4c1ee721ed16ff0f61333930899578dd3e447caa929ed0545c3d26db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x1002800b04000000000000000000000, 0x43877f040000000000000000000000) :=
  check 7 7 14 0x395cea51bb1113a0fa8752c740898a9bc127153ba2c99899d626424c998fa2e06f910d27e6ec446149839a4c879251fe8792f2a9d5268b245f211187a067ca3c4548aa24e64552293589110155274d3e65e3ae2275088c3cf623dd63fc81858c0cdb3d7cc953218c1fe6340ce73e836c35328710daca4d4b191150379b53a45c74ea0b71339c33a2df2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x1000800b04000000000000000000000, 0x43a77f040000000000000000000000) :=
  check 9 8 16 0xdafd04ca5cf61b5031dd0e0fb72a8c4b9dd26047e871d26a64255320aa750554ca5477a1a4c436220a60f71f4ccfc40ce2e5a1c5cfe2066d0c61f66d4388b9dd26710e240cda991460fe51c7c7da4c3f954c628cee898c843c544990396c5c1fd12997ebe423b173a83d87b52a55fa7281272145a660a1178ea9429475c94ef1f12211655116754986f52c54489433ae3e132638888f226892268b3b844bec1cb17519dc911ca2a84be2a92924ea0de5548a2d27191fe20e933fd322230f09f1f4562e1263b87733c944bea3170de25e4d8fa221547149a1e8b89888a65d6fd7caac4983bc5c3d94a934a824d2b177289902434352a226381c5c0cb074a884a44155327da5686937c8871154487511248c5cee1227703fc4cef173ec990877fc0cdaf98cac4093529de4a28c2663f257c845df2937283098c41c7b3aa4c8728c40d461632541d2a4490ea5049c35f212b1e98c3da0e934aa6411f31a660a475058b88720ab120e9302552643c9562a581818d3284c7d17052a4ca606349a1d33037c8829ec20e614aac42560a4162ea572d0cfe14aa324c1dd628e932087929dd4b03024e3a634ca0640c81a654a036a66073d92be422e7149907206f952b9632075c45030f6934aa6424c99c0cee1fc1862ea340d2aa50de04ed44449bd272b8b843887889fe12b0d225272b0fe0a5a8cad1743c0d32f97e952e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x1001800904000000000000000000000, 0x42877f240000000000000000000000) :=
  check 8 8 16 0x46e2e22717113035ba2ca927c0a98da8e1a1129381b9c464ea086a24ea4aa8c8b851a260657a4c75aadce038cfe3a043adc960e8b0435126ec4d16ab07487f3dc850d1332671b86933819ba9f20e20643929034ce1aa945bad6f1104bbfd2655875aadceb107b4588b4a886a4a75077308ea954f81864a1126f86a5442886a252aa3043e3a85909254aa1a1ec115123da1406f869fe45448da9589a2d5624c2ae2227e7b49c842c4f60938ba1cb18392e2c49330a540ea933d83ad1cda1ed464ba7c8b8751b53ea910f4965609327d1655cfe2212a4953e8b0389ed164aa4e2efd0f60da4495439883a23471be667520ea31ed3e58810d16951123d8309bd2a855586145c1ed074592e9f0af8383da570788a2e9549c35f6e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x1000800914000000000000000000000, 0x42977f240000000000000000000000) :=
  check 8 8 13 0x8ab6c1b68f374aaab1fc3ecf63fadc1dd262adce8b87da4db61bb033f83fbec0f7173e4e6db5bb948a83fe4a77215c213e1332f425f27b13284bcdd60993f8154f792a65f33b0a53bbfc425122643da4486b84ee4fbcc4488aa4442b84ff7293efb49a5c798416069f5b8950f30a2759cd0347addb60e63bc948b839c95f2db39c1ba0aa917cc0e4a22a770e67d4fc6425cdd3b92a25df67f0f98187f7dadd269d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x9000800904000000000000000000000, 0x42977f250000000000000000000000) :=
  check 8 8 13 0x85359b6327d79a9472854bfe06035a952ef304e9d516849e6f907d88847c948b7caa4296267d83ea2475888729f48d91b1847d4792b253bb85469f016e329f7c835a8c116ff4f932f9819f607116d3f250ff99cac495f216d3e8b11d4a814b2b51c953e0a34fc4d0772bedc20a3be65616c8ea7430a8d3f1923a2bca37c92110730a8d3ee179a4c464495f24fb851682892be4266f352a22257257cc641b63a24a774f88286d8ea542248a9f9083ecae2253f3b3fdca1e7257cb8546ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x40001000800904000000000000000000000, 0x842977f250000000000000000000000) :=
  check 8 9 15 0x8ba2c27c8b49a74e2db025682db4e9cab709722c72916a34f888a440ee8b88a8d561dc36e3ea95b836a7c6f089a2db6b72bd3a1561caab92a8c2754657bcc1054ec4e4e22caf92b6c6d81e73b95d36321473b09d22cafa6b6c9f9390f5bbed26f90934588b49424e4efb5188b445d613aa307d51aa5e61d70507da4c92f9024df249449c556243114143ee3a82c9d19089a2e4a2268b8cbe424e5949844c16e26933ae4b277ca0a9d07d90f7c9e65b4ea2208922df28896d3ea96d8458857db6c933cc215d66dc141170f6d89f075a26668b88aa56e7507dbe40fafd79a7ce5498828f91ca7c9dc7985120a613ba7cfa0f9969ca632229f3adf6890ff969ca04ad0c92f90717cb95f679a4d46a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x1000800904000000000000000000000, 0x4000842977f250000000000000000000000) :=
  check 9 9 16 0x5bbcc5b81bd0e4596db6739b43ad6e1130312510d97adceedb459ce1f6b73ccdb49a641f2b745854a7ce7295d63e5561c3130e57ca0a911c27c837c750e729032068b4faa444df224271829baaf6d81e5e60eb86aa6227508b7ec1440dca828ea1d516f90f3117113a88dc9cfd8283f52b117caac738611f3033ce2e11d7987e8fee73ce1a7c9dc40df2e51113e632444f97ea7cfaa551821277559ca4593e0ff17395ce1561dcfe319174313d8290922e4b2714a55bf5f2a3039546a57f81dcfaa31173f5464ba7c21e510e239a449545addf30327e476063d8e10fd958f6997c844b85050e13f4aa3f4f67d4f87e9f5462642646f70a555ef31277c92720687be499a1ee1458485baf31257ca8620a5b3dc9c40dba4bc7b45c643d87b879f213311435e6e157b6d2606f43916db28c2dde608b7ea7c09137d05176dadd124bc1422e06878f31034581f4b72522e4edb498eb0fd92849bf60a146933a9f46f1d649c49c0ceb51a0e8b4f8398731dc71828734f819627253950e8b040d3e5110392a1d16db3cd6ef90f9818112ff0ee0ee6519e0af95bc0c928f90f93bc9450df305388828dd41492be4ef131257c8db035bb6d167987ea5c2447f7ca2c12f38a2df2db49a653b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x1012800304000000000000000000000, 0x42877f840000000000000000000000) :=
  check 9 8 18 0x8da2c3c2a68b033e448c8d5484ce8b114c51b87a2602daa46da1cfd3143d2346e060499be6653846a9e07437c9d445e629181ed1b231178fa262223c3bcb68d2648babc1b4df1b0da11b1726647113a889116469dc11f4490e46aacef1b52c344c9110fa8f22c9924e1e7f81f546870993783b9f5568f22cda05537c5c4cc7c1467d3b95e2225549889a4e3f0f0a347d26ff3d8479dd3f03ac85338f91e9301d6431337bfd0d3ddf20ea5b21e8b2640ff43d16612c47fbe4ca15cf955a4c8d52c9421ef937828be51a528fa0a32283bc6e4286d041ee7387a34484def944840e82f90899cdf2991f4529f212623e9322c8f28dee57be64a751211213ec0e822362e15e818a58fd05178da24921032ad4a8b024265929ecea0ee7d52a4c22d56528a58da243a873558de049996431f3da64c229c4591b8f9ec51be423f0f37a240f72145a4c237213d9f2994ec1424c7cc9443a9e2624cb11271f14f398183e63e9d0f62067b578da7ca64b1045bfc5b3d90344cff7ca4cca3e444ac4af1ee991123fc7b1169d226623dc58bfdf293378125479de5f0d3e48dbdcff13f899257fa4d56e50556666f08b8f845c7c8f49c95f244424ccb4511b45a2ea5057a351e0eb1149a2e54c961e1120ab3946d1413a87539164762e45e361166d889d40cf174990e21c8d5390f45a9606dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x1802800304000000000000000000000, 0x43877f840000000000000000000000) :=
  check 9 8 17 0x7ca4c8d11e18445d27211b4f61626d08b29e2289d15121524ea4c24e66558da87a2c2268b55a9df27506d4583fd16752351211b337c9629508999d165395608b9dc3cf93b93310f3b9174aa8dce1d20eb3333bfcf943d26a52661472b8889311651a9dee46ca31333a94a932c5117f8892448d0ee13b2f49ccc21e51a687552833c7c8fa4c37a450f4691f28689cbd1155a2c9586308b89a3422e86ab8f84aca60ea6d55d0e2257a9df31511245d26222eb11f2be82894688da2f371ce49cbc5889da6f458885891139e2e6d11788d169a891172771f88bac4cd26479ee4584ee3ef788be4ea22c8ea832f08ba2c4445e22eb09355896cbd134ca66f94a8af055944ee22d272f0a30de3ea4e5eb1045c7c9329d56f98a825e89519e423e8b45e2623e8951aac1ee6155a4c87819e5e8924d4653b9d4b0d054cce3a1628ecce2e29dee1261b53345a1e75294a77cb74044924ce8d245265580a5449dcf2ab0891e51e1124557a34185152965a4555e933e890d0c1ed1a52c4c2964244e1e1ec8fd0d22934590f1f31f0f957891968af9083d99c24e428b117113a43e51aaf8fd0532063448e77c84696c7c916898fd0c969f245c4ca353844cf624caf1ec8d75ce41ec90c45131f046cae928f887caceb88c562f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0x1002800305000000000000000000000, 0xc3877f840000000000000000000000) :=
  check 8 8 14 0x1fee926c7c0bea72dc0c0fb0f5193181b9c4f64a0a73c95c11f3ca8d4e379171d0a751a06e73ac4416c19d167539ce53787b93a6d0b71509d2d8de753954ef924a08b39c3cf78a88b9172f44889022e3b15379d6739d62216c329ca089339d42262687c54dd12f899fee59987123e04938c85ee1945f7f9d64a6f06f3188aa4417cdd388ff43cdf33288456866f3aa2df29300de878b8fa21f1757945539d5127c81acb71f1bc14d5e47bae4a0af9dcbc2371f44bfc2be1e7b849bfd0f21eaf44c740e64990e8b8f8298df170af3e94f1f44892a3dd71103aa4c872bc893787f927333dc2be5f0f45828c440df4343c7c37abd4ef98a90322e43c9422f0f8ec55ba8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x100001002800304000400000000000000000, 0xc3877f841000000000000000000000) :=
  check 7 6 13 0x21eb12a9ed1522edd9287b294b108b52c74444aadd2448b5d0f22c54a126ff8a845c3c43cde0f3038bac41e64b116ed2413b75c7e221132f057bae3f113a9628a849c3c4ce5e8dc7cb152c348782ae5e9112f89ccd160c71f122af53838a9d4a8882bdef1540c1ce26479cf3327a8abae4af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x1002800304000400000000000000000, 0x100000c3877f841000000000000000000000) :=
  check 9 8 17 0x116932bc9514ef70eb8f845c7ca0abe26f90999e4af8783e54f2309ebe517338fc44919238b848a1e21f178acac5164614f238ac7e230501173d88c3e2a7cb7439c773395e1bca72d83a96c1dd160b2752655f0f06f29cb6793d8ff077878717f8ff7cc547fac54a045cce26f91174791657c0c22e499dcafa6c3dbb25099081a3cce5792b25759127c94a2231729c87a5443ca23ea962a08b4a847e067c99d4b1d07739caf8dc34436822c4756e92a1c54b2507d438635391608b899d4ee07c9d6267bcbca549c549216c126758896239caf4cc3c11781966820879d55e5947c9588bac58a941232cc968224c5922c9588814f238fc44b17b91323e8b7cc5443d419285784990421eeb57964ea55c96227cb740ea92abd321571f43c8dabc448879d7254990f3ad5f17a087b86f29e465b11e48ca7847c8e2e592471f57bae227cc34aa24a770958ec0c254ee1bdce57c345386f2c43aabc5394a3d8df1f898929cdee21c21a872791ea78196c22b170ea6f4794a07791c55250eea53e92a0f695295170f02da9e4a8a88ba3c2c51e7d2bc40d1e1d55ea78692aeb3cd448a91707cb9d0e1f2e753c7e0a7b85b08f9e47782aae261059ba2c1660a7ca3a4745b245ba8726e2d83c96c9ba2d4f1f8183de227396c91082be5ce6311210573c7df205b7cc95ee9337877044c14f7889173dcee5303762f3729c0c20a6f899058b9ee931110752cc14a61d492ac429e228eb76064a9e51e24b11075c96230347414f2314e7b07553a2e89a489922d2a48c155f43 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x1002800304000000000000000000000, 0xc3877f841000400000000000000000) :=
  check 9 8 16 0xa70eb11264728e75283a93325888909d41e5cea58ec0c1ee9322c9992855a9c51847cde45c952652bde2a0b639e3b3f0872644cb94dd4748f1f81843c8c49622498871dc938faac4466612590a4c4ca9d338f9be26f90de48cc20f693868f210e45a9c8f36824dd637c34dd039caaab869e43751e448b63750e6d888494e54554e87097b951545a4a93043cce2a9114e13349a064572a2447d161d67747946146712866d4388f99c3b8a31ccaf3ac93250a1c7e2a99a1e5786f2aa2d26757c848cde44c44126e7a688b7c81d7112aa4d56750937f9ee578739be22222819b415e81c8492758e7369d5f3250de19606e54c84ee1e7c9dc12543a8e1e7fb9c8b12f7b88e9848b8783aa2c92bdd157fa4c0f67ca8c3ea1c99a2cee25ef7115476767cc3c8bbfd274b01ee9338cbe1a878612241467220663459b422e5f0d8e9ca2ac4550e2ad16a72642ad3218d172f7cc7c53875185260309dc9e754587bd3448516f944b754a2241be2a910ff3388ea95153e91548a8c1bdba928155123ec7d03318309f46ea2a913ba4c48c3b9ee4a44c3cc45ba494997ca3d6319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x1050800304000000000000000000000, 0x42a77f840000000000000000000000) :=
  check 9 7 16 0x12597c4c4965e7cbec25f231be26773fc12f37c5c92c8e2612f538a745cc4f97fc7c91882c8c8a22f230a79ebfcf61f6978d9f30300db0d919bd034e94640c1ff239ea8c1b61a829469d3e87fccd0353b9c1f31706f23df23dc4c4862e4ec14ba39c7cbed175182e9847b2424b53d41646146829ece74b9f43dce225d1628a76720ee5d03d974a39188fc4cfb3fd2e7d3e64a9310d0ff999bcfb438439dd161bc1bcee93113538da1ff2144cfb3dcc2973882d844e5e7f9ec45a4c47e0ae74b984fa21c1f49ea329c73851cbc931ecfa0f72f539f65b0f9458fe22c44e5e82be43fb9c93248414c6a71167b1dc9320ae7309bd12a503b9bcfb439211173d8774b98422e7dc350e6d4e824c7f5283fe42498b8da6f09196c9396bed12b12467f86d07b338ff40cdae7438fa4582fa1c8b1167b4992d4941fe5aff0339b47f43c350508697c7f9183d917398feb17c844be433a1c3f912b1318f721d16931f624df20fe5991abcde2321ee37230b13e4feff1033dabc1f258c4cfb90830ac47b0c2633fa4c9186d1623d91b3fc8e1a7ca0a0ff0d46606e74ba647b9334962641424a7b414fa2c513133b87311358a247b9f6899fe7d4981dea38683ea8dff1b465ceab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x1010800305000000000000000000000, 0x46a77f840000000000000000000000) :=
  check 7 8 14 0x3642468f2d9b428d4e2242765efb0a3918f948d3aa72d86c8cce713b230774591386a4af9379d4dd04762edd224e79790e14e871ee0de7344d030a30d4395e893e4ea10e753f421e7add92a340266dd2ac4e7b254691206f44c8421ee737916870b6a3091bec8b8e9cf1111d378fb1f67b9951f05f2e85f439bdf246c94ea93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x1810800304000000000000000000000, 0x46a77f841000000000000000000000) :=
  check 8 7 14 0x11739c8d1173d8b17ca72930af8b9ce498e724e7e47c8b93a9339c45cbdf2750fb46837cbc485b2a294636c441f713498b173cfc4cbe4ea0972ae260df1723eab39e367740c9312f4b626909471152c3423c9d8b82ca434505198c8ba19d526558f90f997c649791b4587ccb443cc27740d120f658985272107189a4251c454add11f2767e39c97c7d0f45d1112fa0c851245d1f024e3f43a0c84f75280a72dc7d0f46855a2ce7448f445a74116a53393a399472f7c82acb71f09933a4c25a932acfa7721e8b147178981472d3e92f432424852e990979cbfc8ea1a88b9e0705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x1010800304000200000000000000000, 0xc6a77f841000000000000000000000) :=
  check 8 8 15 0x11a6b089a5db21216c9c5564c91a23446837a352624db3133dcab251fe3e481bfcaf4c8f63f41fe997ebe4dd11b3fe2f031dc7fa2ed94381ecc20e5f26c9c49d11d909257cbdc484ce11d38bf5257c93a874999443892925f215e9924c2bd3210e87d0d26f9378879ed1a13a870c2379217b93a43a4dba750ab7b9fe13a7b242484f643bfc92bdd261ee7fc85178d846e1e771fa87be424af97ec5e2621cff24c3f5f28d43c265fe10fa1d05269781c144487cc4e3e2ad1710f8bc45ba1173d829a25564f21cee08787c5c21dfa8792eff818329d437a24a181d5f3432363f050495f26790bdc3e4ea3ea1d2612689c8410e31926658ba5efb0c63ec6f898510fb319b47d24d0e234235ff3181bf5b2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x1010800304000000000000000000000, 0xc6a77f841000200000000000000000) :=
  check 9 8 15 0x55c6d46a51bc45e4a9da4c46d4a828a8a8d051b24983d92647d451f9f8d98dac64b230872d84ea2e8f24cde10e43d571b223178283791b4b926610de15c8d2c6760c244aae5f3306d37c5d4a43c21cda3aa3c932345886f4991aa502956323364f621ea32c5262a27d23471364b155a5e4b1304e9ed2625c22252cbc9e3fa8e3645c25d6225d472514628c51c6d628fa5ea591b9c3ed0e4491e4c87da1c58a5c8f24621c58b9d2e99a2858a5c73c440f6ff8fbf54a0a38e96293065498276869382a4612e73c6c39cc30529e87a3efd529f41952644dfa1fb1f44e0a0615299429632b144dbb173bc0c052caccf254984c90d3ad542c64612eb13f9467e8ff99c944fe3f057392f02c67e8b9fc8bbfe4a937d8e747c3da5ca31fe0aa9739d328bbf6062ac55a4c55bdce710f4793a518891ce93274a507152a0a8d29c5c0b12ca34aa24cb14e9ee579bcee22e872641f6a34392e097589fc379fe874cc941ceab3d87b49425a7f92ac52e0deb11f60ee6f3a816c826f3ed63252a2fd43a94daf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x10c0800304000000000000000000000, 0x43a77f840000000000000000000000) :=
  check 7 7 13 0x45c8bbbe56930a90929765e21d17519c428e2e8481bd0f331fea354a249549be444889126878c84250d449750577837d4406d8fc8c93a8a1c0df1ba1a0705254fe9902663f079685192b311bd1f0a38fc14fe41c41d0e51be6320a38dbfd1740c8dc351977a94848296772b86848d2e9992895a46978388b94c2261282cdc48e128196e861131f1418da2f0911f8dc35deb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x1080800305000000000000000000000, 0x47a77f840000000000000000000000) :=
  check 6 7 11 0x4348686784c8c45d09979094a90951a244252a0ef84cbce90979d32337c34eb1107f518999bc8487f22f2b4ccde8725a1de5b84a8cea113094abe48e80a33d539e421d131d3e4ea0898ec252a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x1880800304000000000000000000000, 0x47a77f841000000000000000000000) :=
  check 8 9 13 0xda99234126a3274f61d2993683ba8df2750da2670f748999dd4681a943fd4a3e62e0c2931fd321f293264999471b133266870384a54265094a83aaac4b62ea5519110958ea341ec934aa6444636b116274a96070d088a553213a1ec7f4ca55f20db1d047e2e9325cab3ba8c266671333ba8c7f8b83fa4d329552bf443ca72667a4fc4453f44a9d1731847e7e7d15f0f02e965f21ec7f4aa6496c5d2626448cfc972941644aa6444a9e232b1438494e2553252c760705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x1080800304000000000000000000000, 0xc7a77f841000000000000000000000) :=
  check 9 7 15 0x12ea524c2c646295268d12311797c4448e56b13a88fa8c4ad624be3f1752c6411730a8ce952bf40ff3d4c814a7d266228708792a5c21c99929fd627ea3a0753fa8ce91fb050445053ea12979ea340ff253f45a82a944385346808d439f623254161e29425cc65b3fac4ef0307e9c42450e990554c83fa8d26752c6aa0ca1ec4b9ac1952e8746cf428d263f91a750849030b6554ba44fe3a848a4c10f033f8de9746ac64a4951747c11fa1cb65624e068d0652464a8bbf60a10e99053a249d162998c9d4488275fa6b07ecf5fe37a1d32518990974c9fc9158c94051c7e5e7b2c52e14625d3292865539c44ca06519fc206a71cbf50ea536846cf43fac4244c6464fd13b0f4987ea754614aa32c43f54b3329c5c48886ac5052952e4e882a5c3f53a8711a2a93ab1499bc08728d26245632512705a18439d410348e86494b922b112581c151b093bbe49b90505b3a88ba8c2da4e3ea51262d92e07532a9431a5e062125b8688496e0ab13093210e3d83dc7d26670eb7ca1a7f83dbad262227f2be0609788c951d4348ea0a3ae4af922c243d87b086c1d0e3d9122a98cfe57a651a26681a9415e8d04ec7cee932283f9840c31f3b8fea340d4b171d621c7f8f888a240ce8799be5fe0f97fa1c7f8181fdf27b49a65fa95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x11000800314000000000000000000000, 0x4ba77f840000000000000000000000) :=
  check 9 8 16 0x1ed124c92a5509943a2e6d22e4990e1b533070de04aa1df65b9181950f031dc6f8b89705b3184b98e129129432a5527430750938aa24aa0378fe93969944c85b3f8de449552206f92a74890658b8de913b87d89d4ccf7929ba0ee9d294de871fc3ee2a890fb8a87d8e43ec73113fc6f92a443fe4a3aa64db190994392e3f926848870914395645cff11109379173fa4df61ec47cf69724c2d9fdd61328724c439fe0627b0912324e128bc5423d564b8de1566725c4bbdd1740e872501569389a470945e2a1bc478de8196c41d5637ccc14d267f929548ba1227b098280ca9337bdd09037c8d2e11519499564a913b89299c1cc7f2a8455267fc7d0321a929149215486a0a8aa0e4944c2445612fb20a1562223a9299e06994aa3443c6f3b825cee6f558a52129527452b7428f0943e568ba4305082c24de7d822509276666f3ee2e55c55261bc264f637a5ca31478489d2962e7720a1230d0ce89318993d92a274123054bc24ab45cee939784aa640934aa667f0d0559d5f6dd09128ec60755596e124ac112632ac25d606f55a2f2b7dc5622ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0x1000800314000000000000000000000, 0x104ba77f840000000000000000000000) :=
  check 8 7 15 0x4ba4c0908fccaa54990345e124ca5424e268189340e2ee5052a1c933e892a3f2384892c7e2e247453ac14940e8b231129324c2410e7f81a2239a652a86a340893b9e5562429149852a4c559e4de72848c451340c2447f9fa1e25e067587b1fc3db94eba0a4d3212b1147c222898f84ac44e99587712e25cc64a97c3bc4cf712aeb97a4ca383798e3e1465b8883b9f5264bc075979dcb689899d6ab848a306f9d8a3529dc1d61222689454a522aeb3cc441bcce4883799d4a3da2a2231575a1e938bbbc5287bc8ca59281fe23133643da4c9293384821ccf234cc0d2a728d90999f9d4a509988909266061ed26950970ab97c4c3aa8db244527150994ba2a07b8bc4d091153fa4d2b050975181ee3f0581895095909fc8949b95deff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x11000800306000000000000000000000, 0x4ba77f850000000000000000000000) :=
  check 9 8 17 0x286ef48ceb41c1b50e44d4a1b52a10f136e8870a5879de8b45c0a5369c48d43a9e2a43c87a42ef2460a22b131fe0c6a71ee8b8ac6445626489fe75a3408b9598d121bce67bbbe5e2668b2660e11aa706d89a2c18e0a6f0951ae2a12a8989bfdfa0ea44a54368c66f10e0ea82cad1337844d0e6d5283de326d91a9cb71f11a0ef10efb36944638a821cdb152254a0e636a64fb21d2a03de42ef21cde484876e9b41171f7e8ea14e6b469de7bc5429ce21c50e087369c62a11644ccdbaa50871f6ef8a91d235fa95268752261d5de7b9bc0f78a8ea3746c241de7510ea536a9cb7111154692a0b23a8e236c4d160d697378848714b91e4a88f9cc82a4b0946916460de458873dd1b150a29510f45845bbcda319467588837a5c8711345a254a770de0ea8b4390f5184ba2c77011ce647924593382ac2415e1e8b3ba551a22c0ce7545a1c3ed12488633aa8e32112a3051519dc9909939a54999338984accc48c4e3e11538c4c957f8771bc871c61e8b7e83aa2c44837a24e63b837a2ceb051158493b89bdc8294a23ceaa308b0ea993990925e8b3ba55de93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0x1000800306000000000000000000000, 0x104ba77f850000000000000000000000) :=
  check 9 8 18 0x244f64f13208b439ce1e0a58f9250f8b8f2950296271f43e2e26447cee0be934c9852afd045c854a4467a0f28d1ca46a262a1dc0ee7b0f6972e853c8448c445b079a085b8494a7744d0cc625422d4e752648d398771d4a5079394ef17115a389697623095188d051922450ea9522cbe053518e645914ee4791a891213085f1dd16a511a0772ecbc8d3e9322124537a5d261d43a8a543cee792548f83da350f294ee12f2f43d268b1ca2232b05193cee53c7d122228fd14a352c5c4465e96a3e1852e8a851e92774b414677229ca4aa4c2568a48c4513098981274944e5b1743c1e40ee754987588c249945e272f75bbc52821cfaa57e9b210e8d0897ea33131fa0a6a589b647e91a938b849c9444667173642671d8f9b288888a649390819d1b1328c938bbf52a7284f1bc0ea6d254f61b4de14f1f1bd171122211e758e84f12e7b1bd4ad911b0fb8aa3ca525e223edb2a3084c1452a8cbe0519660a7d394714b91e0e29722a459be262266f25d157da4ddeff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x1000800304000000000000000000000, 0x4ba77f852000000000000000000000) :=
  check 9 9 17 0x8fbf482a264152644db224b1f8181bdb31706c9f47543a4d038c8829848d0898987d43882984898184c9848990a4c0df1189821e3b1381b65fa8b11d22831c7c20e3dc5cfe9340c88b65161058aa4d1122444b65fa95394476661ee265184ab96364151d7487f3f41213a9b63a7ec4d150fb3ca8e221166708d3f9163f5053dcdc4745d1167b8fa5e0604b9863b2f24281c14fd0fa3aba44ba8c1d48911b0520905394fd74a2c234f61d2653ecfe954987b24c31a5c979d31f036ba6668d9bc505f689851d363715089c465afd6cbbc4b4c63b88a897779d72b1514552e2d91f7598c21b154b8779b4fd45c4ca306d3781fd2e6325533233d81dd46950638f8ee8b0fe2427545b74254fe1ed168d008922ccf2199836c86224d318ee6f8b84cc7d111f65393220b238fc0c1fdf64ca541d43a9fc4bd078fa349a8b1dc4c82260e4926632e5033c763e18d2e8a831d0c1c52f11227033f81038ed0d073949b1f09a992067b83dc9b1f4b94e718c825e062d8e453917157e9b50e246455df2f08931889bbc9a115779352e4cd1346c444684aa34977ec0dfe1de670ea44c84264fe37c144481fe6f24a5ce23fa1c097339ca49388fea307f28e2e379dc0894699e2e3f9329501f6478a9fc820494ac5c1fe2b0546932083a1d051def732924ea12f3f4926f44a2d26f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x1001800106000000000000000000000, 0x42877fa40000000000000000000000) :=
  check 9 8 17 0x2943ad1aa742bbc2961e8688d88511e49a3e759fc3443a96264941ce4b213bc3d913226ef46c35d68b02963b135b8acc741d3138eadd191ba4ccea498fb8aa343a5fa5b8a37d80c7335b91b1d11a29e3afd89a962e46c45d4afd2c52a07da2e7551c653e45449829cf7394551a112a721c9352c4c8f831a9d1a23ae921c955284688d8f94b4122a18d4aa789c6c10e8b498790f236a94b153a5c96a3611522aa58fc6d164551b7da8ddeff08da271d1fea55ba320dd49add192325bc441ee3a27f1310ae96e92f3a62a8d1ba88a3a4451a23aff5b87928c8729c897ea962e0fb8aac4a5043d062e8d09ea3622fd4a8971178887958c64fd0d61d48bc45168d4fbcc7e888bf62e28cfd4f844636a7778445467512eb1236122b175846e3a759d4b151c5c4b9d6a786b9c928889ec1161e889ef230c218516a508b3090f4491b08fcbcc244a2d4a46bf52a43c1be671312e16e451461152e36a1415c9208f89904c21b41468f7da1e611250aa545825dee528f6162f71eca579c4c22e7e1465d5293f22cb3114ac9642226a714189a470f77827d0e0ce6122655459272501dcc3133384308d998f6677d8770593dbec895183d9bc2c837a5cc244cbc930892a91a36c4516952661253bcfe46498a7779ce1168912f444ce9704b93d16a71314589506f4a9ed2311199a3e53a5cce49c962606f0df2333914b124c49bbc15e265184bccca7339268b7da161ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x1000800116200000000000000000000, 0x42977fa40000000000000000000000) :=
  check 8 7 14 0x22249c143a844c35ce9f11597892a1515888890eb2f9f48f10947a1526f924a1dc8aa4c912161a7db6c215e603942a2a6d7c9154f889215b61d70d08a454da3a8751b51f42be448e2e45dd68a8eb7c9f6db31c6413f051d48588842b6d053b9ce4448683bbfe2a73c6d050b63b8eb829ce18d0a79a0875c7c938b8e5222ff0ee1f5264f83967b0512697739f288c4c4984998e0aeb8487f86d98d1e43a1428e49cae2a7bc45f6ef0e70ff4f9de7cc14fa061869dcef1fe0c71b7db94868f936ce5878877fccc21cda06d2bc947d3bbdd0ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x1000800106200000000000000000000, 0x42977fa50000000000000000000000) :=
  check 9 9 16 0x6d6e9dd160ef3ba2d091f63a75109919b6077459452a1ff091f43ba2ceaf91b63e5161e72b434f90fadb9389692f117113b9176dd6cf948dde7ec1436c3f52a21a796d8798b9dcc236c30905869f208f0d3be361441fe82974666339cf2773e8771843ccf92d8c2fd0772fbbc6345a947d888a2cb63b9ca2147716c7d917191fe1ddf20f92494d0a7108dd05fe10b1b11f3cb6c6d88842c84951e60a22d0923e771093ba15f2ef3a83e98cdb2541e6fd2da2c3a87d8fa85184c60c68510a7545a3c870ffa082b9e51b1ecf98b9ca21b1b02898e5e8e9e4e53e4fa3e43c8c2fd07b30bbd167752c541c4fd2f8e74140633ba95fa950ea1fe630ee1dcbe7152b6cef3084354adb18c244c64392e1f25f6d81751305184753bcb4fa4441ce9777c1411382a24e21ba82c4dde0c61ddde493abe6120dd438ee75044d22711f43e8e21fa5f44c14952148a0e2853abe4238308befd18cfa428ea1dc5f77a951601ddfe71298f48b394911f417e4e184435168707ca24927717ce225f0511382843a2d2d6dc7418d1e43829a3d0af9779d410a576d87510a711f5f2011ce2db3099cee0fd339de614a83bbbc857283bc927d1d43f4be24277779848545a962a9312e45884a24ee10d8e9d4099c7c713bc35e622b1f10e4483bbfd26716da94388a49c42948e4fcccfa043a14ea499c516f98c807752a227da7891c44a57db6c84be5de21442bec1f2ff1fe9f4b9f423a7d4793e4146ea94ee4a806da951e5b3b95c97429844a93e0ef829ca771b49f3e8429f47106e9cadb289dd16215f68907dc863a21495b6ce54784abedde7f885047c94b27d25419dfe8b7ca4dc2f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x1000800116008000000000000000000, 0x42977fa40200000000000000000000) :=
  check 9 9 16 0x2232b2ec94496223ba7cdd13e44dcae726624af7898e63dc7dc56461bc4a86f7b93e1438a9ede725376221dd26f90e59184ac349f3962675884a1b474440772dc961a495cb133adce1aca708520b1f29e264cdf66f12221a92ccd0a2266f4aa2b110de0a78293455455120fb979bd0a937c98c3cd0a4543ade6739553e224155220aa898a9b4928899157d9d6553181bcc63936a15f3190533c8416132b4a8731238fc140d67b2ac5424a1424d33899e611e7fccdee0a7231233ccb62932324c9208f2d94e2a969561213392a5b234c9dc0e63bc9612957ca344151211342c740c623e2abfe26799dc1137f914de8530c952a21e771b444cde0ce1ccba37984ee73a543788dd1e2644d0f919e62361a98d2a0c71f0c7333ccfb36a161a0ff3b8770ee933fcaa8d044e3e6d37a550521a113379ff330da44cdef792836c75f653a15f24342164a4c90f49c1c4290721ae74c9ee21e48dfe7b9dc43b9c7ba164b1b0c224d213dd0a87896c9487b9c87a4d321ce992154f13044cda857bbedcae11f61ff1b5383edc288c6ceb3188fb841eee53ba6488bec86842be6228fa9e460de8539c2366fa0a12770ff8d9053ae124cc7c435f2f70de3c9ce03794d0af939cda07b2d87937c7ce731a9e260e521512631058484860a8798532469dd26ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x1000800106808000000000000000000, 0x42977fa50200000000000000000000) :=
  check 8 7 14 0x214798613e812667209846d428f2a50794288d8281c50a4f70c344551a44809322c94cf131ac05b8f99e2705488f70e31526437a140d7154b64207142a3e67898f37ba94da24c3f4daa5414126e133853029bfe667ba4ce21c49e8545be40def9429c210af9093a2d092dc4c91bae0a3844987ea1b137c816e3b1370a141ed1637844df24d31a949f87ea2c849165b89c163e44c91887c8cb2123909854b0508527be62a11b0f06121f059192f7db848f94982836c54a5888a589be5eeef14a44dce22aef82873c4df207d414f72d90a87c4dc2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x1000800106008000000000000000000, 0x42977fa50a00000000000000000000) :=
  check 9 10 16 0x1114fa34990f397a42e10d6227433783e86f7c9df13485c28511a3fc6f0de51235f20ef0d0fd8d9bc1e71da1a2dc2950f39094108d8491695087d0626ef2121093ba14def9a187c9bc8b09f909f2999685b079469ccf322679a7c8b3ec14728e53e83ba55167d888bcd050771aceb2abe405586bcd050f335be4ee7d3ed1b150749f62239dc20e789a42a51cee111370c14c24146b0551ae266f26407d2abcc67359ddf24fc1c27c956828487d42499a1a5f133adde097bbc90a1ae1a08215c2670672aa0a1bc671c28742d05f2749ff13042b86823f41bdf3278290529437a150e74bcd1608ebcd16779ca82a9474884c15de8d0ef7584be267d98c0aa513e90f3fd1a77358e52948543be62a9313e099c3632a57981df233cce327828476267993c79bfc929138e9fe950957fa7c23c42c6e3a97a0aef2260e72f3b92f42b95c22229f07d2894a4c89f38be505044499869dde627f25294e5454496231311e0de7d214993b93ef37cc641f5e610a8794c7d7c9321157c96c794f92a8d0379dc85308055184fb257f9dd3e0ee1337f9de2642c9492bcdf21f44be4613f25899dc878f989a15cae13584fc64236224cbcc21323222f393c14416928f915888e5838e508d4ac44ef89828c9c99235e6f911f3084f4287dd15ba48e0a44c899dc7ca15cae144899132e11054c9f6ef234415ca1ca994948890f4865e6b7c8f91caff0df07899210def9799dc3383e60f133ccde1f31377a2d26f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x1000800106000000000000000000000, 0x42977fa40208000000000000000000) :=
  check 8 8 15 0x97b6c1dca2f9414232f9295b67fa0a778950e689c1c4b626a510a13e8294b1b96a25c2f70f76d913829f22dc8d847b6cff99882bbe26a510e10f3fe2667528f6e142a9c14a67428db3fd05384fa2249520a7c90f4bdb6a58a86dbe47cb85051c2ef3fdee93036c8a9523cb77ca0a1f26d99c18c3eb6c82a2d1b1549845449bcc8ac15168d2640ef86c5433a2b0546932db1321268b0ce854562607d45cf60a2343bcfb051de22d1b156dbe54e10d31a1419cc608f4288d8892f4998cfa53c544ccfb31a5408f31a161a07d8f98c8f29c24cfa53a362adb0c62470536c0b67b1e62315478829646349bbd62082bdd269901ccd7272dd263ec3fd268b43d4e09383a2a21437a4e32557bbe412a6f4292607bbe4de85112936d867738a706f4291325ef936d267339cc6074c8e0b0f77ac5ca91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x1010800114200000000000000000000, 0x42877fa42000000000000000000000) :=
  check 8 7 16 0xc29f3ea3c0a54f9d51e3e87d449ac0a54fc94ea2942965a61274fa72872ccd0e45d131b086a15b22146d0c66da9c1b68f4284365b2f72bed12434819ca6dc3c1eedb42a0a225ca8f11b8188da161a1eea7829caef91823e268524a42a0a7d0933e8634490a40db6a725a03bcc643a8c752d428859292143dcafb7c83ba147b8f30be47c6c236873b89797db733869f27d21e1f5f2226754f811f1b79c34f76dc94e521e18d1e12d449d46d4fbed4a5b0309dc6d274890a73edf26da064f93a5b3a82269f36e5a7bbec6152b7440c44c1dcfe3dc34f99286b7da94da3e4e50f63de06435de6107f12f86bbce53187b21cdafb29d0a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x1800800114200000000000000000000, 0x43877fa42000000000000000000000) :=
  check 9 8 16 0x4ba4e570903dc44b624f17919d50f14a0f67d25d3e13ae91113c9eea791c0c3c90914f0327425e12853d8479e41e4fb034f88bc844be129749bac1bb1124e56049c565e4f96c97043c8d0936a9d173d813d32c24f68504be2e539962a25e0a93758294858ea1a2752345d098aa4c2132b45d238ac45f6f91ba829ca08752c74e514e47d2e4494b0581829cff4b14e3e923374eb033d897c54dd07f3b843a9e064f443c55b32322a978d88ac441fe66931218ab65f6ff01d6470d414f9899110859ec8c972943fe128bb9636e713a22229cf2893a8935287d87553d343dc63a6995170c6794281f4c65b39c0f2a773a3c1ee7d44863919333edf20893b98cf2850299dc3ba14f247926a5868912249d21429c7d42d342254e3e9f67504e9ed0a21e7ca747dbdd26652820fa893b91e1dd0a14e7b18c753ae22798a8631d41e622fb1fe22a892462249a9dbadb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x1000800114200000000000000000000, 0xc3877fa42000000000000000000000) :=
  check 9 9 16 0x11f92c4c3a636e703e94e79798225ce5b25d1f0304bc4cce7d84b9ec49becf384873c4ceb3ce3e4947d96d093744886b42a5d1ef90e709173c3449bee5e24c91222103339e66e1dcb624b0d739f44de06a78fb6c03ba94c27d9e52e3e85d1d48a9b42e88aa95053e9f679448424d689195269f079799171eef33ac3ea9475b9d037c8e70296770d97bccee1260dafb52cb49d24ae70fa1ce6d8482e9941f61a8b90e7da94f2f34f82953e6103b9e62a8e9ba8901de5b2743c3b926f71f83b926f71e5e6856d84ccf27d45d0925e8fc6c3751e1f4a73ca130307d86881c943ecb70d8d86d8487d9d4650fb1122a1dd2e6c90e7da94f29f13346e060ee8529e1ae703ea151e08f428ea52c0c0a52dd1d3e8b814b338e9965efb9688a91f2f1ba92c0ceb33be40a5869e5150778aa4421a792fa14fb0fb969d693978435333b8ce7d21b1703c9d51249a9e3e39c4490a3e96d1edb31c6421df614a6d08736b9d0513a274877f881c95ce9f090c14e7a183ed263dd0ce74eb9409d92c8ca6222633594e29cf614a9314a294fa53a1c444c66b085539ee06084a162315758848e52960687015e26871ecda11572a135f31a14438853189d4fa4df6f93287722252a7c0876e94a6d1de060ca871d53eff20a0a7439b452c14eb818186829f1dca78684ec6dcae73c884a7ce529c464878190372bfc24f1b9294e759058190e4251b29dcae70959d67d840d4a9f3194cda050e7b2d819ee394f7958ff8494ceb0da31beca742be52e7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x1001800104600000000000000000000, 0x42877fa52000000000000000000000) :=
  check 8 8 15 0xdd81a2cfb0376068a9e5164fa424a9fc08ecdd1717899372631d81bf44ccc64f9033d84ac548ac8cdd8d875256456969b99421c8e9fb03198f679458a0a5446e22dd7dbbc8f9154a91b23a8a9e4dd4f87923b0303e914c69f4863203e9163a9f061458873cc5c0f35d8ec0dfaf30fe2931b7e888bf52a0794f92b251194963afd8188dbfc1373fc5e36fd77b9c4a85f23c41c929f2544f9e69790a2e097c6d129f2371708d9166198a2e88c0dfae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x1000800104600000000000000000000, 0x42977fa52000000000000000000000) :=
  check 9 8 16 0x739e60c6776d8798b8ef0798bb9c1de958e91b86a0adba0984184ee7290e0ba7736c283036d9f2632d821e3adb394415b679879c363a36c6b16c87739dc1ade66d83f5d6f311b77b6cee36c4b21c6b73a7cf27d13e3f5e618db6031a7c7f818eeff2321212fa15dedb3c81fe96ff03e4bf033191d77b6c3acc6f36ea2c1c4ca24af33bc24b0d8e9e6db08bc0cf645cef7383aa7c24265389ddb72d095359173bdce18c0be77329c421b2f99bbdb667309ca21a9f21a798f37ebe486b6c2d84b984ee1ac20b21308ea1d5f26520a974fcb40c65b7ca0ae53e89f20621b3379c6449de6fd07c9f41f2433f9d49240c20b4377b6cf3309941ad0a0c6ff3e4f344b7516930394fb43a152e3b88dc44770ee8b2467927c4f8e58d8f60f931a15f6977f84fbec8b08692b2b8d916f30e5879f6db0ee12a77396367d83ba548b1174864e7ea7de650424e7798cc20fb492541df1ba0a3b3323b17289dc0c63bc7e9286a15b6794487d0c68b08b8793efb07ea4f1f0ea9f21d16f311622de624e9f23df6db0476d81d53e490476d9e661458484ee3f98407b23b6dde7e8fe8b4a86303fa7ca63e83ecf3439f43ccfa3fa7d16497c99405338a15f2434ee030c4c867d4f9ca9749c54071979d427c81b6e32f33fe3a0896d92677708499c47f0ff0512612b2dc853e4bc9f6db864a070a5cd6f312b7ca1c4bdc2385e67c9dc3289379a227f9c20d6930977ca22829fc7cb864a9f08f3083e63f193bd121de6549b6cfa08fc74a2db0931ae3ef309f08ac3e2693328871038ccdc89c3c3b9e5fe7f08acbc3abe5056dbbc24cdb87882a1edb478889b4449d4f34f81d53f2b0eaf96e9fee14592f37441d139da229f21e0b69f3891d77897c650f70b6df6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x1000800104280000000000000000000, 0x42877fa52400000000000000000000) :=
  check 9 8 18 0x1f71536418cb27107b995263de1a3c9b24e8db1911623e5b44822ca315225266caa43d81ae0686c8d3a44892c3426292946363cc0db2e70f61f715465266e90d73845a670d26673bfc49bedde0fb7bc0c16d16225f69339d52db2121b5121527d112db7b83dde64ac95b21b48a88b6c9e4711161e512225b27b83cc5e2aa90fb05b459e5de0f2890ca9354b6c86877952516c8da3cb9ceb112364449290745a4de6225b609381bcdfa12ee7778049c26567593bccef8a825de7257bc1422ce2077c162a8b0634599420aef329ca7d255260db4596c03ec7e4e9336e83050458fb1336e667db949544905194e70499cf2532907495cb1905b8aa0aef115899150cb053e88296cff12732a4d16fd4e854a242126539492549f40e23f9964a728ef8fa741fd3a5483ce4e54cae120fe930f3329ca973ebdcba15e7b9248b222ef2a44486da2c93084c4cf301cc962afb1b889a4c92b6d1673a74e244c3ce2afb0931269d36ce28b8c9de088c246f1f11629838a2e3e935496c1fc494fe2da2c3e9163fc552622c931167f3bdee12522dee3ec1f71324a2e2a935482d845c1ce73f96449893459ce714e994eaf92321036da2c0fb7c8be5179a4cb673817d266d8937d96d2a20624df65b7284de4a1b5f67512a1b69321c8f9282429d388dae54144165675458479b42068724ceadd225f65b049c4e4a089cedca397da5dee081c75e6435258d9d424a930fb88a2424e1a73c1cea1d4498f6fb4a96c3ddf681a5db2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x1000800104202000000000000000000, 0x42877fa52480000000000000000000) :=
  check 9 9 17 0x54c0c81be5051121c48fbce1a12a5125e067287d06389c7ca77c9ac3e4757787c812e7cc9e0b0929dde3fa2f138f845ceaef255b27b03ac363e0ea7f2bdb2077929fa79a2f1f7ca0aeb04e9edce10e57c543edde57a9c81877bde2a6ec7c15e718aa74b61ec7bc841ef212562a6ebbc631ee538a78aaa4ca0fb1f07bbbd4e2f810e8f96c32a9e3b153ace7549d62218c47d1532bfc8a9ee2d9ceaf045cc5150712fa9e3e22c9b8b663579cf27049d17438a83a8733dc562e127a1a2c50cb67539d4eef828122778f9f423ee5388eaa70ea29c5f2bc2bcea8b15ee70f35794e7d98e4e3dc10a7538a2c40d1e579034ce3e638c90312f3ac54388ea40d4f1f548752150512a8aa0a3aa2c47e0a428ea73a9c4e9118abedde5b08aa2c638f8458eb1f275153ddfe22a5f39c8a845cdce78f98e4e47c1ca513e9233d0c6751ee18ceb158c833a2cfb10a3aa9d5212a7b88b29d52754f4851ce9d04f64f1fa0c143ee9a3ece6829ee14ef70bea9274eb1577994277037b889274928ca510ef4e9d5163bdf62147553b75f2db0ef1f2dd0be850717cb95160ef2f96d2a3947b02896489b948b829f42a5ce0e7a1bbcb67507fa2c45aa4ef28845889375de5b25d0a112e772ccd4e16c24705214b2449234a8f306d91cb2852a5ba2152f1d0ff6d825e4a593e879abcef10add4585b1e68b0a1c14b67fb6d4ef97b83b9ec445de5b0274f72dc75de45a1407557c1e823da55b2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x1000800104200000000000000000000, 0x42877fa52482000000000000000000) :=
  check 8 8 15 0xa246c4cdceff3ec8fc3cf77787fa9c17e068796cf71030b31f53916795488f871538428f31d7bbbc1e4f7538f70f78f9dea79185714e791462aa9889d447d1239c7553890c54f722a4adee91a9ddf05133779524780eb153dce52d9f5121f68f4e87fb9c8523e79822e3e7fc7525396061433291def190632d851479fe1d4e573aa41d62a2871f4cc8f7b9ceef53be417c7d2d83e6067396dca42836d3b0511340d232d9f44e9ce1df1312377c0cb67506d8db7c93a7d2244e916752dccd4e22c459defb11d77885729f3230959f63af30879d4879df231e6898e853a3d0f7cb6c448897da5c1fe8b0fb36c0c9d11644e5a3be065b3a89d29c0b2fb22cea246979d54e5b25d0add7b822e5e7d0433b9521075490786cbcef2d9d49702c9f4752f84f3d8fb4ba15b2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x900280010c000000000000000000000, 0x42877fa42200000000000000000000) :=
  check 8 8 13 0x152513e49287c94fb07da3cfa890f94a809188c54dda194c24466f353a2c4887cb7606478dd012d124946a3ce610d98cbcdd2342460679be51699038512fb266062546ea34469e4e63740eadd224f929c0c8a897c545b374ea44bcd169f072b84994588ec3438c154e384611034154e759287d9247da142351f0d21ae50234b648cad4f0507d9d4e18e9ca1be0b31448a18a94f9de7d87dc9cef8ea0a751e62444897c8988a0a8d8a8454b6379d4e50f34592a9909116d1a0922dcbc48bccdea71c253497c643ab84b649c97a8f2b4ed0323e43257c9191de21e8546c743ce06f904754f218182163b3987b85ba93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x4000100280010c000000000000000000000, 0x842877fa42200000000000000000000) :=
  check 9 9 17 0xf6e525477a7c244f64f81cdcb414eadc488eb4f8399bc3ad129f4e94e1128b116fb21e7db943cdf71d41407b4f9131302a9c53e44bcd0f2d9226f49be405b79beceb4484f9d7114143d87382a756e539132424a889022c9faa96e4ef354bec4582cc747b4293e24ef308fc94fb79a7d0f3ad2f54c443bcf64fc141e67d871909138fc941564a9d2d849e27253cc87a16320a2f33ac47e5e4bd2579a2c4ede688beca712f4ee267984493642879bd5277be526750f22a43cdf2549f42bc5cfb3981d47b2dbcc86bad0f12287a1a3cdd71709dc365e4461e0be17caa54a3e5b0be86a45e602f954823896d0f928f31cc894362e6f07c98cb61130d43c28be4aa18d227d21a4162611c6f79829c4c49d137ca3e8281ee1a552a68af32d80f72fa0c35054888fc361e26f1321f2f113869ec1f28996e3e8ba5ef375a2c1ede62891722c4fe2223b277996e8a4461e48bed263ed134344be9af300598698cfa37847c8d53137c81d6467b0ea937d82262695a468dd260a5b20a17e467c91618c1c5e6f986a440f317869f220b1314d1c68ef345889be4f310d3d9e68b1e6a949bad4e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x100280010c000000000000000000000, 0x4000842877fa42200000000000000000000) :=
  check 9 8 17 0x73c0cf30e7549df110759d5df050e54482dc9cef3e8ef42821517193bc0df132163aa93abe416d16222829ecf93cceae10489bc8c8637c9acfa4483e4de6e9d47d24526088d1606829946f3da642461d72389c95f21cf1d4446ebac91818633cc44b841132dcb5d616dc222492750f9248889d5d648a161a044a4c8b229f40bef975a1422cfa37a460a8d0f3082c3d2a6f1f4e641444523172543a86eaa50387a42145228b5b82de0b13079359f41d711474ea2de0a46e067087cc4de68b4f84a849469d7130494a9f290c1489b9472b753212af91df053848281dd23131c282a4b0f37844c143ba462eb70dd448415127cc3ce6759223941df05908384ef058799419472b84ee4f9bcf6994e844df24924440e6e0f989c35052d90a1643c90b0d22648de7111e6f9759ec09f9e4f65b89905819e63e4dd4881113a9ee1b1323638bcdd68b07c9251a3e83e6327d358206e13285f46903484c6371ba0eb2546bac6f3da654e40d170504df2782bcd2f0e127e0a1e6778ef53c14b60e192c451d87870a3b030e5939c305989ec1171187a06070924ea4a9be1a7283be234114e8d45c29d1b3182a245487b07d2d8e2f38683a94546c350f88932eb20a929e620af30ef3dc4c6b4584bcea82c4d4e04ed055392c9c0a70489c62741abc152593bcd0f3790d2541126fa0c148985b0bea93a9c32546be43864213245c451d8780e325a0a349901ee87458ba1e79b8606274384de1c32153a14e5037c4d53257cb75271f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x1002800184000000000000000000000, 0x42877fa4a200000000000000000000) :=
  check 9 8 18 0xa59996c850a54793e27d1f7cc0c21b0322a206e57ca223bd1a8b538398f28f040dd3333988fc3d030df173db94a758a443790f4593e3e5ba116f909f3a86f46c44858a805b91c9622eb11f0308abac8988847de71540cdd468dd7082065b289c41ad0e857ca2d4ea914e2141f2513796c29a3e1e09944a7c162f32da3dd6384b123f05092a14ce079339be3e8b9ce0829c2434a8e142a4a739bcfb89c3c8a87390aa782962eb0709851e08f7dd1d621231729e3f033d81f33347bac23c43b866627d62415327708937a1420a893790502a48b1337c3cf94393f1f08e9c27cc3e664f91e1134ca1c9f8fc0ce60da6f043c87333ce2a8683dcc6065b01ed224d8f82463e7b27e0616c14f032d9ec206a72dbaceb0510542887a1e060df4313f89a0687a1c22639c9cdef38f93322a82849d3335bccb687c7c7991f92c0ca2f90893acdd206f93b86ed0481879a450f829caf98fa64818329b48521e8912a2250b0d1f287b743e44fc0e62e599872cc443d05989ec87a1a8910540e8612b1d79a1ef921edd8fb85169d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0x1002800104800000000000000000000, 0x42877faca200000000000000000000) :=
  check 9 8 15 0x12711f4f83e98c20a5b289c526f90fb8b88f96c933193e0897c98c8745e32a510a4852611f7cccc4fbec47e0af70a3a9687032db844153219c3cdf24f0f38aa2cef46905085869f279c7c22e0aef4980e28b449eef90933ea64871ee819f2b172a4408fc16268b1f223a753cd17030fa3acf637a664e1054fbac3ecb60b71382816e3e42a1df28b77905043bcc375e7213581d4f6872dc0c0eaef2d847e26376065b4fa2dc29d1164987ba4c16d1675a7e2a0b68b023f3f819ad0e44a7c3382da2e2a3dc8b44a4e3a01453b25394752dc0c1df432da2c0eb034381c4752991e5b45a7c1ca8b3887144822d0e6b1c4f31bd0a079995167104569a7172a24a211f2d8de673ac27c872da2cea937c8444b70308194cb68b0f3818206f93a96d169f040cb6f912d81b746f4281165b44c742d9331e7033de3af93aa4dc209313e8f96c87818937b9167508dc8cbe45a1411f4fc0cb60b60cf238ea23033fcbe0b67d1bc850ce2069996d160a3337b9d5f21e616e230304f9d516f975c948c83cc0c939281ad0f032071945ce11f67f85b1168781c750add10e1228745847dd67b9ac3adf248a2e224440fb99c4427e271f45be4b61e6eb3dc7b8f98988779a2d0a3cc0a64916ca2750f348bdc3cdf2eb49c551aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x1002800104000000000000000000000, 0x42877facaa00000000000000000000) :=
  check 9 9 18 0x10581c7c40df22370370a0af7097ccc3ea94a21ef2570a0a9320624c3b8f749c5503375620459326b8f837a4c9907549a2ceb0f6e740e272501452a5b04acb2752da4c9939e4b0d0510a28b2d9121f4399d6b10512d9d527157c88b1ed2109345a4a1d64275c14378090cfca7257b8e65b3ad2605129a5e14de65b0752d9d69345be40a26b819d61ece645a64e221a46c24e2a8b246f78e9d6751d6b11f63ac47cb68b8abe5057787cb951b03dc6cb70d4148f8396373389843666753952682a2c82bdc1ca6d988729b45b8d9127c9ba26731242dd435e70370a748183e5ca3a96d160aa444ea8b8a8758195f275224dd79a2c11a6f39814cca710a21bde68d08fc45e67d837a3f2f11f99a769fbcdf20b6f3759d517154988185b459446d0928999446549a2ceb8989fa261451e0ea8b8fc9606035bce3e8b3ac32812792954b68b1e6eb3aa4e2af90f93a9cae14e8478737d9ac9283ca3c195f29d234753984ec95170301e6733ac841ce2333379157d87525ef9385113cc7083ccdef9224eb2145a4deea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x1200800184000000000000000000000, 0x42a77fa42200000000000000000000) :=
  check 9 9 18 0x86bcc1ccf326422ca2799ae4a07779a4d2af908b05b09f39c8cea1ac91a1e75929faa98888988b79c942a51a857c839a443e5263c85b077d1cf7034ea2c9f8284f9d49900b69f3ac448b9e6f954a4c1f62145b3ee1a7eaa6223cc7e91b13485f252a2e66a70f31169f24e423cd2a3bc077954f3214595c3cd4e24c3596d167da7d522474914e459174abbc4f82bcf32d77909127174a84a9e40f2af216862152679a2ca7909d60a06b2553e9d444af224116911166b3288b4a879a2ca782a4df2116950e988aa4127235492a24e0aef08b3ca270d08b828849e6930fb35c455222c22e0a4aa4d5ef94694b1508f22aa77c8425df0503196ddf153d92a02273f39c1515215f2634987dbe413e7b4f60b03214e70416128ba147f3ed2a0ca309ec329fd3e934eac411a8b13352962dd4960e435ce39c2bd529329449877c4e1a27dba0fe8d0b1488fe7b15e548e9469629329c5c3d842a4c7b7788d4f952a7081c352520edd9084fc1d0d7483bcf2548d72107f27e0e97ba4b6097d0e431522e0caa924e423cc961e25ae9215131dedd0ef54c551a2070f1e62770f0e931c1e4277c552d0850fe8793e7922642899dedd52a2e22d9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x1200800104000000000000000000000, 0x42a77fac2200000000000000000000) :=
  check 9 8 18 0x930264daf94b848c1526b103e52ea53d8236738fc65621fa8f2351654bcc1b2a53db9c12e8b4494e3f526053aa526d973abc3f849c25de24c25f0949bbd3a2547f132132fd48e067b22c1fb052c4fa3ed169308b8a81d52681bec24cd7199286b7e96c44e1a47c8b08b3aa9c116654e81ae3e5b4687d974a73aa4e4a1d48d11e8b11753916938aaa48981d552939292a1f6930f68b02a9d47f22c7d49a362aaf03d9fe2a12597a2c7d1160e28b4694a3e889a132f82c552622c89a647d9325d117150a2954153a3bc8abec82a6562977c8389529d162d91522a42c63282953034e8b16cc8c12e7d6c94f110a73651f9183f5131f578b1222d90a56c93258c7d2e7b0579d4415212dc54a7448e913d8aa35b22421ad1ad952a2c27f11358fd24622cb6f90612467d8aac53a3e44592a22a8b38892954fa8d3f55e4248ac4ce9092994ea24b2389829d093ac55d31108aa34e60a0c7e268b358baf9548a52c48aa1a0a8c7cd65588844cfd359549d7c94a829d27d044df32f8a9630903896e26414a57484667611af9414a54864f153641948aa35f21854b1f35a2d2e937981139292b1f7ca0a9d2bc4f622d91620435e7132aa131f2c52e29d522555e08cc4e4a4abe5054ea4dce9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x3000800184000200000000000000000, 0x62a77fa42200000000000000000000) :=
  check 8 8 15 0x10d1139b93ef9266dd0869bb4189a2412137c74ea49c2551aff3e43ee261d5d29f49c548e9217c87fa4dba2247fb763e2227506b8b9f28d8aa9c1bb432381d4f2470ee6f448378fb909d4f9024626711d5212092a938aabc479151fb0d378279d50a070bf4cb3305b3a9f2376669f498f90e17f93e23c9f2dcce0624c818f90d69f1ce6e651261c2829f26b4f96c10d3e6666b1b8951ae4e6f8fa7422a5b88810f4128c54899d2dd46913708899940cb079291209f92cfc27e3e83cce2a8d83ca3c8fa7d1b6ec4410e89c1e4ae10de225ba7f874a27118e8369123cc44ff4fa96422a447d2590a7d1b1d227cf232c74222e98a88ac75111118aba5ba8d057c1e4a7eb841be4a21c88a24656e853a1d13074cc4ca3cbfe3a1d40c721359e46f3a53e1bc6b46a962e14b253844694a1fe6d43a431d3a606d9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x3000800104000200000000000000000, 0x62a77fac2200000000000000000000) :=
  check 9 9 18 0x7b3e42153add0dd1d5520ff98bf5b28d0d64cc40e62fd152dd7fa4c18cf936874a0a2698e060c27d1fe7b2350a0d71f035a1642ff4986ec451d23efd13721dfb1b3ec1f69770c84929fa0877ed2cf78e9c3036ca945484ba55b25383e60f2506f7e8b620e5b7b8fd6ca552612e1d4de4f2541bd2a93049916062361a1c5227c86f12707224f924a49a5e42f74cabc038c94d6977b9210a94bc95057f94a23ea90469ac8928bdc1acea829c29d2d81551a8294a449042a87d70a0a4494a4683e67a7d0709f28d9e9548908e617e9ac1f282c4d1a5287307e8e492a50f97ea34d674c540a65f208e11f2709c4892948d35bdc0ca717c88fc54454b66b3a4f74680e649289126b3aaa40b71d3a9fa0e6517c9210d6753f5c29d4984152188c540dd888757cc4c1f290d064f053843a8710e28d2da431520a4c44c8ea0b2b384de0ec829c293249051268d444e102a9c526f92d83b2a4152533ac44708ea9390bdd5e05136c747b895ba5218a91212b88c563aa91116ea3a0e98887fc75118b9654910e74a22a98aa344c606445fa3f5073dc25cd693041cde1ad2e459089dc85ef1192b848a8146566d3c90e818dd7ba42028c54faa71ad1a06b2dc84309f43ea2e6d7080da5b8e84965f3f0c7378ba0679079538d640cda877ea95b29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x3000800104000000000000000000000, 0x62a77fa42200200000000000000000) :=
  check 9 9 20 0xd937a471f23e1b2dd7f8b70301c6069f4ea9c1c27d0f97ec94494da7e8ee998f852c95093ec0a26d35a3f191257fb8562454a5058c8622529c3256c83fd3274892c7d62163097c9b54e9703843e60afd4ea64d93b87ec4416c79888df1f2461fa455f2829bd238f9c29d090a262225dc2d94fabc1058483f52a6f8f9076c8d93f62e20f3316282c54d91fa82a4b2b1b2fb9090906f2dc54fd4cc254df1f7ca7d3a4884251ab74acfb0a73586cc1c1acea46c56560f98a9b2517da7d5223e9d212a90712dd05384ea1b258c94f61f32154a7c23d4e1ba539ac3f533329052c4e1267092da753e73818819ff2b0d610506b378456768194ce2f992a12752d80712dd2e4af90b6b18c8dd7085386506c964de7524a8d959cd529f7b87dc24225c2a9036656533882e9540aa5395bdcde0bb090f7829bd1206f2d9b28d0fa21a2431192c7caa4eb84184ee4483f4aa8d2249d3788ac94455f27091a7e954d907c9217091a6cc94a6f7274fb3b20a0de5511a7cbdc9d9983f62a8d92829511929f2274f78194cfa3e4b108a9bd1a5b84cacd606b308a58a9b3254243e4aa709218a9fa0d7256ca127d090c95620baf9389fa70a74f644cb1226225632704693a5b9fb64456424e963337da7d2e4144c89995c7d150759281132d9c68327384fd3d84496c0637c9c46f2da34b70f984c1446ba62a23a88975b20d9469bc22a12b89955f327384a6276f906f1d5f270a0b2b4680ba53959d4416567ca268d8496dee9f0738a83ece2468df157c86f23a444e192b64ba06f8aa35d20e19294f2b7baa4384b6468124d9259948d05f308d97d96cea42870a14086be4fd39dc32b27cbe5b0f99387eb85b2fb37a555e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x21000800104000000000000000000000, 0x262a77fa42200000000000000000000) :=
  check 9 9 17 0x1ed2ea7121539136eb644bdca10996cbd032069d0af90a27154fbe410781d1cb60a597a1c9f12f1140d4e2224ee262371d41d11818979cd5e9f7b81ad4b1710a0fd3290b3f8883be5e7d2154a873fc4aabc4861a0de711f64a1bc4bcde0da3d966230d3a81d46f90ccc43bf50352a7db2e1046a15257c9ba25ef93fd0372821e872660642be43a93b107868dd779f243429ca0958793f3141c72be606e14e83fa1c11aa93a94a852bc09f999d48d54c462ab71122430f0754aabe2a588a704862aa7458fed908b779334f9ca9709f4bac444516728729fc3be2a469ba72a2e66b77f825d2d9289d9fe97c96264a9441fd321ac6543adc08772a2d4a1ac43aa4855ba9c398329fd6e21c4a9fc49ce6194fe9f4e8e50de7798c44a7d2eb104bac48b2a54e22c972bc15f213592a589161d43aa5439ac5174ec9c4ee26a926657c453e10e8b09d3fac4af0af8ba356f157c820e7f549df03072995f20cb136ea2c1d5ba83a7c9710f3fdf21ff134b88999c8990eb754a9c0f7032d9331ba7f4f8ef3943953a9f4bac411b255490724287b746e911549164ac74e51118e888c752a2231d549cb235782c5ca95c95210979cc744864b114fbdc1eeaf1ed164a854bdcb1254116759092aa525d3e2a48b08b3d91aaf1113a87b4a9629f86854c4c2953e957eb65c293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x1000800104002000000000000000000, 0x2262a77fa42200000000000000000000) :=
  check 9 9 19 0x5896cdd03fc8e3a1ba7f20ee71df055880f73a963192d858c64fe7ec941cc7f329f5f23747e8b6610f941cca7d70a7474816cea1fdef2523e7bc25f270aa4184fe0e129bdd053e83ebe4294f9414fa469123b94c7cc1e561850900b132be64b3b299fc732d8384ca52ccc3ddf258c94589257c94a889fe82cacd64240c3251fd6270a74d91f2708a56c9f4f6970973d87507ec14f71f049e772529bddf213f6c9ad050659ca0a72bdc829ec7bc1dc28b1c207cc9d62e5488e70ff3db8473887c1443e0a23562e13dbbc1cc6b9598d2e4f81d4e66b043d0e752db9c0ea8739cb67b83e48d7ea147535b85520fda3aa44b87bc142431d8b90ed9395fea50e60b643a15fa3aa2210f82995ca065a5a1f1d046bfe2643bf5b247c47e0aff3dd2ee145a9c4b8958387f7b87e9ac3f5327b2a5ce22c2a6227e9aca3882c8c45a55324154e1bb21287058bc7c95888c753253bddc2af070b64893395e23a7509f4e88553b8458858c8d3b0510e47cb184be47082a6232591a0f3b2d905057984cb170952dc2403f94cca9f2553ab12222362ed929cf60ca1452af9087995f220af972a9c8d011e1e9d394910954fd3a75828411de957091a3f60e448ff0b6265c244a5428e4a995fa1fe870509bbf50f495524151b137cc7c21e2223b13709d246b6516b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x1000800104000000000000000000000, 0x2262a77fa42202000000000000000000) :=
  check 9 9 15 0x898829edfe3e511374394fd988a96e872cce1eff4383661ee10f21e4709ed2e7b80da7f438c677c7425c3c9ee26748235c34b43d0efd6cbfd4aa703de331d087a5bf5b214b070e58392125dfe9d12554854bf4b6a70977f9254ec8f888265ca52d1d254460ef77c91b02a60f332da0a415fe9d00f6657fa75fa52a22a72bc4153a46d11578295cb3941d112d8184e5276736b1ca52c6c3e5cb074bbdc3de2241c1d64311869fa45d4ad970a7c8284a9ca434fd83912e10e54f8651cb0f3fd0ef90e57084abf446e627eb84753da0e07f829ec39a1c9f7c8439444fcc4254da46e0a83b84708fe1fd0e4fbe4b71f4e848421cea5b3dc1423a5b07ec84cb1f3db840ca7b8290ef9043ccb137caa443d1f828795288fa1e8bc15f2e553808798d0cea117486262971f4399443e2e7952c7420f0d4964223a7b4683c93f2526e92c4d4a74c442263a1ed072962608ba74a532bf406542a9cf71d43b85b2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x5011820004000000000000000000000, 0x428557140000000000000000000000) :=
  check 9 7 16 0x37a4c50e5eb7246176b19985bcbd170d0de0ee6f558ab49857c841ed4e4993290c352591a5412e8d97a4224695498499b4895baa487824e934f81ecda9387ced2f48e4234c459ec46a5c87aac4a96251a7c12ad34f8af13ed33d8ab06f4fb4ca34bcbc0974aa1c939f843a5e5e57c8e1afb02355e879be461a67f24648e1e6f49824cdf254f8d311a2352695126a35489f0934a9632514658830a7c934aca44b88da1cb72c4fe57c8d6611b4ce8e9f2dc116874b89728d3e09f45cccde69830a2d6f2f0af4c96249a1e16f2f54834cfe4b9bcaf59c8e4211a9324eb146c24d3ea307d9ccd33d93328d3e34d6f2f1a615e9931c8e1b071460ab98c3d1b4a84a9471b2570f5489341c46d2b231230a74ec3ca34aaac22d2f98a4609f37a642253efb8d81fdf6266469304998516b783b4e42ff009730d05273b11d4ca8323908256769309d4d8fe5bc8cab588938972be468da6425d3e245262644ba4c6f91cce1a1bc25a89469571b7fbbc2743fac495a3829ed38ec844ba34266674d8955994eb109d908488eb29275627b1de2c4539768d25e7e53e3628ca7132974ea1e4623a6f09f276821318e9bd324c52353c8414f294dcdeb15b846d129f21c5da52b111b48e629488b8ca340f6992369f90b4dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x41011820004000000000000000000000, 0x4428557140000000000000000000000) :=
  check 9 8 17 0x116445228d2247f90d4989d5b99413e932de0f251f229dfe10b0d49442a4af92cc2152e25cde434f987898a2dfe6b498099c3cde5399d0af9122b355829cc69128422c9d81a1a7506f9981dcdea91529d45837aa54e8508b2281bd1649aa4917ca1a2849159c956f1302cbed1f46e7e4a5114750d0a74f91f23e8ea147545a7b3125d070a18e83794f317fc4e062ac5091148adc1259fa2e2647e06f359824b4745c1cff08598842cc63a94c0c16f1d11675aa822d6e55ccd0a1bc22e7f410bb22caa156b722d244b855215163aa864b137ca1c1a70d3e52610b034448d8af25e8e25d27074f95610b1313f07116f97fa8c44897899038883dc0dfe25c4b9fc772cc2bd2e599c446e62894f87c9c459869a5ce23e5226f224224f9a0bfd5611f81bcc0f665458c23786f7ca4c1bd365793a9f3a8ab3cc435f20de614b9c42bcb2a923e27cf33790f4983fa9dfe0c33d88a251a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x4004001011820004000000000000000000000, 0x44428557140000000000000000000000) :=
  check 9 8 16 0x54ade672f16216e9f9572f25e24cab2de7e244935dac4ef23242223210c6a32553e0de8725eb70b797c452254c10f4466669cbd16b7045cce5e1f5469f54849aa44869687a2c54abc15249ccd163fa3648c4aacd5e6f07348e5e974c89d99c9d9fca311f4be46d33e5630727e0953d9fd265888b2bca30b125526d34f94726669a5c7b097a99a7314865e0da4ba5425d2a69a7c4f834d2e9f1ee7e83c841eea6698d34cd2e13f3334e0f2f8884fd1ca3cbc28d269785dd2d33317c93f2bc21e6621d765195f2f12f5d8feb191bec49847666b71ec5d96e932ae7e13e97ccc558f64fbed2e03d93f27908bb58cec5bc6d662cc4f96f3309f24e66fb7c82a4939fa5424c24e1e9110e7f2ae7eb14bca30fe07f3bac61e5791b5198e46ef04b81172db09650f2f8884bc455612e8749822e96879b448b4cab5b81ee7f2112621d3254c741bd3254cbe620bb43cfc12e872acb79fd1c25e7e2dd531f9182631d2c68f5f0b73f8ab2dd233d898a64a98e8872ac932dd633f0b72aea612f23445325489126562122b7055985224ac8e931f5980b754d868e8b16e16e8b97a3f3304996e65458919265b99576558153618fc8c934bcfdf313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x4001011820004000000000000000000000, 0x4000044428557140000000000000000000000) :=
  check 9 9 18 0x9f24c27df224c9d3d8469271340d2e711134ba0ea910e1a73b49a5413ea34985da4c8722643a5cde28c43e269320eb721d1627c77a4c2430744d2613e4990e715ba2c1a70797843c1d629089da8f3110f98be52f899bd0a22c2750a9f2ac09145cbd0e214b14f9bc12e9f83a1e89827d0a978e90743d137ca4c44df259844ce248be50745adeaa2229f1752314693055c3caa1273b48cce41cb38d891c1da66f10f3bd268b4a82dd526f22c88a7c5189f24d234b88ea2c9159bbc4f897a5c25e5ed327cde14719048c667b1105bc45532f45c1e8b33035aa4de5784faa60655821d76549542dd669d17681a1e8b12b4585dc8e074506f4b845ced1d498a908b8ebe447d0745a06b35b8b70b75492707a2cccca4c411671a2c1c2dcde0e27b4b8459bc8d04f3da469735c4c5d0fe5b93e4eac4ea09343a2caf097a2d1b2bc763e552499bc13f31838f68d2ad2a9916e16f339792a1219fa5e959187b266f91265b835add2354a1422e5e9188d1ed2e2466722df2958987b0b13dadc234de1ed2b2381a9c4993e15e69cec4ec69cbe228b3d81dc8b4c87b41cf943cbc22cb19d9f29312e0d68d3d822cf721498445169743d14ca07b24eb20d33dcbd13888a344c1ae7e34d3e3790f2f4b9f32d03d8977ca4e265184392c6f97cc44f92609f35cbca321d2e27c8710eb18c9f3550993d9334f849a5d0e13e5b1264fa5d47453a8909469f054cc6265193e485629313e14e9fa384fb4c8b37cbc2a69327eab4bce2f9028e36ef319219f9214bca3a2c8d0a19c1a7313da4c27527070dea388d9cc4b84593f4b9c49998c4caf28c4fb4eb254cbc27643d56979c4a998be43da4221c97aac9f4b822e672f83c444bcc64867e1267f28c3aa5e8a57c8d2afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x400001011820004000000000000000000000, 0x4044428557140000000000000000000000) :=
  check 8 7 14 0x1b56690cf404ca2cdab3928132b7459273308ba3933498439268b13f4b92699989d42acb724e6685099adc132b7a5c7d2f4589909345976a10a15b92612e874ccc67f257cc4cef053ade6248c264dab72632154819c8b37822e665507722e66855bc4c25e774c8459dd0a46cc5f20b748d0a4d8fe5d83bd543f9772549ac5df0f0b390877a1c53c8427d1246aa67a8c85093254cf45149d1b4f99ea4258bcc152999e83bd668b0a77c9665093a87aaadcca28d130879be2627d47312c44e91328d17193a82da422748b5196347242f30a78cc8c98837a9c9d2862608b999c50e58add0b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x1011820004000000000000000000000, 0x404044428557140000000000000000000000) :=
  check 9 9 18 0x9709f4b9b67eb315e25c27cc215eb34ccf67e9513e2ac9f4a81b53e5b9655208b3d93e3f8db3f0579ee7eb34cc843f82450e9712e16c97459ee7e16e911668724c21d76670a95b90e0b337aecfe0deb79786f1e68704c952655dade3e8b01fc3fadccb4b16d1621c1332343845a64915b8484bf4b499945b926a15d9561ec17d1612a6791a1c0da5f3290a932ad2f3f7cc4cef1262ac931267b0939fa5c9796251c8dde0979d89354cfc1e649a2e8e09ccf52f2324c8b0f67984ba1d267f9fbe6260f34ba7c9312f1a69f1327b9f879a7c2ac9fa98438f7531164aa7de73f27f2f4bc8421cab24e7e5dbbe22fb0995b89710a4bd2eab24c1850b234a80af37cad33231264bcdab7548952c43d83fa6cab24c24d223f9dd632377c3c3cd321bd262d82c5e67f2bc3aa8c934f879a4c34c6579a5e15432bcd26990f342879a5d3258a7c27c49a64598889895e992c434d3f3f8de9379a56422bc909212472f5792ef314d48682930fe504214752795f2f45926065458fe9921642b708b9983ec44b779849a5c3e93321358851f5469f548a107f438a3589f41a7135b96291044de6979f87d50a6422d4214224d627f2a4fa2426f285320fe45adc9924c8748954898991228b5b9260feb70a0d2d16f34383e9fcd358837a6436ac656132b70499ed161ed5e4bbce42650a94993e06f34cc27f5881e72137a2caf34d32955984984fd1c1f4ca42932939fa5ca314221c3f83fa449979adc9f1e60877d994fe5b93e939f8a904bbccde870fb37a7c4fa4c06f36945221943ba149154ade668b0754f89e92a5d1d43aa5ca14cabdf307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0x3001820014000000000000000000000, 0x438557140000000000000000000000) :=
  check 9 10 16 0x9f03f87f94accf97b83dd667f4bd8f130f97b80da9512ab39fc843d89fc7df20ca9125566f73f84d9f409b3e91cda7f6987909f6983ca9cfe991232ccfe950be05d59994d33fa458f11121093239f69f0b724e96b33f89b27ef923211cfeb37b8284fa7f093a64f29f638141909fd269569c1c3e9194f9a60a14f9667d07d2787d3f93e9b07b4a63ed3466461229b24669821cf2699b536043995ee3ca45667f0d33ea7e2210f330737c9671f0ee9f03c94255369f227c87599fd6f0302cc9332d54fa4c87fa7d193a8285eeb30a159865284b336c0c09b3ecfe06f9928b302ccfe4387f4fc8c4cade4b034e8b30b713f91a7e4b031432107ba9d253f96ef9428ab0fa870fa1a6ff42a7c2154e8d0da0f63fd429f234fe9963c74484539111427d29d3e44424e227d599f67f938a7044643273e94e9f222b30919fd360f3235396ef97587d94f21095a3f113ecfe42a7da61f6ab1f62153e59c9c8c848accfa2329f245f62354f2d12a2354e509113fd3ed363c54468f70439b6061b53e9b23a930d34fbec0db1d3a894d152a99026caa9f3e4f246869c55114aa9cfe0db25254994e8a703fa6e4a4ac0c8881fe229b92be410f030552c9f27f92acd22dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Clash (0x3001820004010000000000000000000, 0x438557150000000000000000000000) :=
  check 9 9 17 0x7d4ecfd2ea94843dd8f290a73c836c852e1273f048abcb3a39bc97093988fb2154891bac1fc8b2aabd6ef90b7908f79482a4de7bc7c4c642b748df30306f3e82ec843acc5524a8638d34a8489747554cc4a1948485ee8195e439bd231213e922144910ea9798aa40a5d4c9f31284aa0de871e522b77cc1c0f3213e448490aa495a993f4514827da64507b4b83c92e3fc853e3681e55e9b25df25992127d52293e9221034aa427b27c0794a9a73f3d8da13ed375837a2caf1fc797c9525506f4b8fe1d6d325c794f9667c825c8a59abc99a7ef74849f549f412e453680a7279948b1354a46c3110a93795618e894867a07b4598e599149f8f9438d616f1f819fe12ef94841ff3f4595eb731ca989d54ca025e233f7c98f13054bdc1fc2bce2a9236baf989cc5033a8a905ba1e7ef90f90ff132a452116f931ca97bc440a12a9fc116659fadd0e24e9f9671121c6f7bc0e4b1d206253070af94a3b135488ec0c8987bc4d118ebe4ea4445bacc12313a0a3aa901ef31229666d8ea83030b70daa989898cfc4d953034463a48be64a008b69cae8a7194c1c11b3d7ca5b134452add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Clash (0x3001820004000000000000000000000, 0x438557150010000000000000000000) :=
  check 9 9 16 0x1191a60936995425cfaa990c94116a93752590a7a1f4929257d925939fe8fc85a71507f92a541ff194584664b07092cfd5295c565e31d0e0617e9a71540d2a1a68b21c8cc0cfd8e83f50e6ed6622751114491d4595e374f24755208b43c74dd3a83fe3a8742808b2dca4f32b1ac8708cbfe5e22d0ec78a87ea2b31053b74978aa0729025a6b63cf513114aa34374fd3786f8ea4227f1d494a9918790ba1749390aa4495521530324a4aabcde2152545b760e3f454c853d08d2aa562225437c7c9288922c8fa4a5d908d6a913d8882367a6f8f926fd8abe44852e495661f71505548c958e0976e9c52a0e24da5cd31a688a7c1a6738a8699bd258e83f50e971fa9588b1cea34c4ba7c7722a09f9fc55f61226b1e49753b1d1a4443f427b15494f3118f846a2afb3f67e12b117ba5c7d915469fac77caac22c3fe3b0327cea1dc6b1164c445a1dfb034692d08f9c51650c7489889a2dba23f038ea145051d242af3794e090abe968b29e27150fe27c1be268b42887215424851323e22e0e8989f29d0b313c87702896c6d2ce3e1165d83cf5111d61547f29e060ff070b33f8df3d45a1c0fe870fe8b2ae7e07f379155f1348c95f2b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Clash (0x11001820084000000000000000000000, 0x2438557140000000000000000000000) :=
  check 9 8 18 0xaa48c4ceb079244a18fbf4088a2d4e87389425880e26d2aaec26c37954a92785da3e492cc3be7e6d4385511f36a1ce28b4cc746e848aac21dfb039980fda090626266dd2630d3c944475368745891c3c58c4c0e67998b742264f206ff45a1c13e7eab53a142440b1489e537332ce1e152910ab87cccaf89933099c369b0f09377bfc1d72f9b92f9491a05067a4132a450f1345843e3e22e275910f8f842d248989a443c90e21e263ad3e54a344a61e21dd6b153c5447666079a1a2c7b5d95e266464bc888a9d2e6223f4b1326f24d228b09127abb4ca67238380ff3fa584caa49137a2c2c52204f458de9143942024cda872a92265284794caec1e41fc8a6f488116a9378f2554cabcab89819ca286a44a706588a640a11e4a73f9182ed0e45994791fc3cabd2f4cc4dd613f43a8426c4fa2caa79053a1cf2508a1142b18ea143b8509767a07f9fa2c05194a2c22cba228de36d4d239ec7d11438afcfc50422e7b290ce878f9be261760de0de632ccce3ccf63f6309e19cfe0793298d4f3f58a4402473f32954dabb438ee3f81531f379951606588922553ca660725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Clash (0x11001820006000000000000000000000, 0x24385571c0000000000000000000000) :=
  check 8 8 15 0x25443e3aa714e1d4979ff136ebec4a89f86a2287849bfe2a31c63c5495539328d14e2c425f2b53c549912a031a34f323539624c9270d87812273868950df2588ccc37a4cff7ba6c5383c9bca78f81d4f2079a0a1626091339152a166792441268559cce766f87863c4c214215229533846c4d8ea728dfefd02462a798798e1ef3b122930794b83cd8d8f231117b98e6f92875039c464a1ee758eb1c914c828d269705791b1c8ac3df6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Clash (0x11001820004000000000000000000000, 0x24385571c2000000000000000000000) :=
  check 9 8 16 0x3eaa44588b7788b4d9e49187f8188b5483fc35de99206469f624b230fb3f8f223517034384761b330fb48c933ad5212f0d77c965e4b4fd2221bb113fe3a4ae1a224989e5032a5fa8b22248e1afb07d54c954675046a8429e068b4382352621cea3ea2d4624a7ec7c4581339e9be631f7e91b0703be8e439994607d77c9477beca791c34f2850a309d9f66efb0fb51bfd23549fa246eb4a44b93345cbc22e8e0c6af25ceb91897599e448cfe1e52e45a1c1e4af7d81d6672b266fb0eb8ecbcff45854a2c7f246970632887717c3edd6634485d3f9e4faa377c541fb074b8b357a0622279112454eaef21a8aa35f640d4e12575c8c0fb86cc646af4ca54446aa13e752149504aa7e5afb868752529692353a54996e828576993ecb30a39b9f645427f1131bec22b1f3ca7f1391a1c3de4a246bb43df6931f6206872654e51bfe860a742c34dd1461464990f3d7d87f99c871e54f154688f9f49107fa8c6d3e9331d0819be661437f9034f9fd32750439fd4e4ca549d853c8dd62edff150bb88a4637899107338fe6f8183fa4ca30379ed232f7b93f254d8bb24c638a33ec8448e1e7f8509d5322ec9392c744283dd26852ee3a23e8724cfa4a83fc74792453209142c8df60caa3146c703ca1e66f712631d0e247113ee76911119da471d92c3427c93958a331e4631c639773337849cac27c93759472f43c1d6519e4c7438c694c8cff3e899a7c3ad3e51c8c31e46ff7dc55deb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Clash (0x1001820004000000000000000000000, 0x12438557140000000000000000000000) :=
  check 9 8 17 0x930af4580a9379a74599a2e1a22ddf2f0195a637a2d531310d2a822e1a6b8e808b89c0ca99fbf434e0e0f30721c89a66eb45875a2ca953c368a23ea98aa3410eef44eaa0f3073ac2a444c8a91ae87595f232cc26707458a78195e48dd671a2994153233ae263c9d61a13f031a6eb083c850d2b8839d68b3be5e2670740cd34f9542ce262066543c7421c8a04589c34ef97a464a6ea644c89908e9b53303081955329f2ccfe41c23a9936c0c4c926ef5d819499879a68981fd0eb31ec21cb669853a1c99328e66d81c94246771ec1ed770392bbc1e53241c379b4b30ee599964a53c3522b10889be564c83d532d34f83ec9947ce71b0889e4ea47532d37783ca54a327c9b1a689877c55f711474a70ddae8a344cd67792322b1353a34485133dce607bc4ce6956ea658e0d31e4f581854c544f9e5de750d63d6064543d9e487779ba8d0a20e28781a9c329134c606549de22dba045b4e7f2f40c20e8b1fc8969c85ea995b89916469a2721050a6463a9eaa6d2322326d429323ac8c255262332981828cb73bc0c29e329f08c9ee0651bbe4611a952dcc783bd43eda61119d956d34f96e1fc90b4cbb24c3d5362467903cd04b31b519265d949699f45d83f8ee795189bca5a6fb77828dea8d1ea4b5f71924651bbc55b4d8f1509d073539453d5327f4a8910369fd0f1d3d51981b7562ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Clash (0x1006820004800000000000000000000, 0x429557140000000000000000000000) :=
  check 9 9 19 0x1faa9049cdcde9704564efd3e51aaf08994879a251a1272f58bdc15f1d4486f2bc2a55f1d4696231caf08d378455468d5793f37051b852e57cbe22fb11a0246328aa4d1b54cfd160913588aa451d49aa5ee0408f28d26ce1458948ea709368b21cae1d4e12c4be23a812c4e10759ea2a8d33d2c08125a1c2523ac6656679bbdd4624a8c88b8fa2a6305499e9608fd2e566722c63469f6a363bfc0994bcdd233942a51a4cb1c395f288a3a588468c670aa4971d44ba64872fcfc4b4da2248121552459ca4ea7c1d495448855494524532af063409c218ce14589689b122678ccdc875193a63bfe7a1194b82a49d33a04972c47f3f09963870a34b625d366f0234753c9ac9b63870a348908d35b1c9b1128b5493a9f998c7152057d4cf275122e58ca4af90ce10a37d355206f79aa4c74090f1d2c5ee1521e6a92651a58d0443881234872bd121e68d549631d10a799ca24a72cc44390b1d2451a22c494e531a349f09598a6552f91320de8d08d244de670b68b548799229957b863f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Clash (0x1006820014000000000000000000000, 0x429557140800000000000000000000) :=
  check 6 6 13 0x4a4494f29b10f40adce103fcee7370a64236062534523294c54e187827e323d536810f91f279399030819d8ea708f747d56ff43cce8d92843d2222491709ddf6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Clash (0x1006820004000000000000000000000, 0x429557150800000000000000000000) :=
  check 9 9 17 0x11aa3090c0d11579ca6f0417293331caa9c4e110aa94f87c84abe553134456e8b088b855e72a640ab3789faadf6459c6864f89f03dd0df6f513e09594bedeb1124e4596f1d3a887a5ca3079c452e152af25cc7a09bc7a87fbd6220afa19663a0df1d2dd52fb46c5423f33889f21297c9c24c9bc4a5f27091d4a64a1f3297d99d520917cc4c3d9297c81231f99c451b0f0455fb297fa3e3f53e048c7df31322afb99870840c963a4c8e53f5f3294561ea9458fd27e4fa5e89bcc7e827dfb110654fb84a99980dea999a7e2afb08e9f25544890c74f922dc24c832be499548166228d1d62b0f4b83852a42d4447d0254c94e50409941351a9133854a3419652f9384be8b061338466528a84a487a1c7e834b45bfc5489f8884ad44e58791d2341125499e86ff27e2afb51a4c3084acc5f60b72cc94fb508e222c2a4b7130a91ec1ed16b79887ea8c932a41edca3aadce60f26122d370f408394b797c3c2065243c40aa64b31244f54c84bc9f3aa043d5039988783dc3c9f7d9169594a2425c9389a1e2147aa0432a7d16a90999d4f596a65c29d098c961e1530f0f554c65fe095449c52726c7914512b92b1e320e2a3097a8cc23793a45a6c3964a45aa61e7da042332f7f8731529b2bc4e9529309d49a567b87a665249c49a3422e320934b946592551a8925224aff43e321468d08d519371963a043ccda0be9342842a2c87cec99bcd1aa98e91d152215258ca2c99087122994b95e057946798ccc5252331d3a88b265130313654519498a923a8d464234eaa31021526f4a6663aa4d16054a567b314cc3df2f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Clash (0x1014820204000000000000000000000, 0x42b557140000000000000000000000) :=
  check 7 8 16 0x3fa4d16a0a127508fc25661947ea4c8d54846c8c2464687020696651d43fa421fd173fa386f12232a2c1bd673b8fa469304a4ca8b40942b77cc94129329ed6e12589946934bc2265e4591d90add52093aa9d5f30f04755287a5eb748e4208797c9410e934bcea043a4cb73fd1c2de132f92c4c5bc3df2fb053a1ca99e9464cd620fb29d0e46d1deb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Clash (0x1014820004000000000000000000000, 0x42b557340000000000000000000000) :=
  check 9 8 18 0x16e8b13e5b90f0913e22c1be5a9f4b89f579d406f45aa56e1a649d164b613134fa144250e0df215593e0b790c1d133fd0309f81c25a6132f30d69f1a645add5e206af2361137c9bd0f34d16b754a544490f495f259844c84c241c7a83fa560f21699211f21fd164fa54212469fc84bfc3fc852a615187dc8421f1392a340f9209fe2690994a312183bd41fd6e21f3f424d37d8424e70f242d3378898f5839fcff20f0f45a55522430744c1fe0e5b93e3f4277257cc1cf399a2c24b1346c3c13e6b9981334593f077ccf422df24fc85e6878991faa94243d93f2110a1326d27c3aa2e4a848ab4966687be6269709f8881ec3d995172101bd1254c86829583a127fb4e3e9301272d89aa50a424116b75493e84a16aa206f321ea94252a152930937da7c997a8849d41265bc8451bfd1605ba260f217dbd41567f9c6561570922c06b4fa048706b28956b77d91721449529594846509819d412149aa49f21d1684a1434c87aa51621f29094a048995a073d2a612958fa74129959f295256252a349aa64648c48cd648c934aaa56e27c14657a548b449222de1e54c8425e7e5782a67b25254a3998b787be5f6057a24819093f117989507ea55530f10f0a945a3652235f2a37f87faa415e5498cde0c6892a5e67fa5445a8c3a9522a457bccff4aa6411295242814ea1c254fe428194feff4e82acf5529f81a9c3d6322cc1953f034c92a1fc3f8911265ba26424cc1c3fa7cff03da464a24532b309f3fcfe166990dea7a2844c84994ac0da60d359a343fe061f6ff21ca77c9d43ed3e81bd546b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Clash (0x3004820004000000000000000000000, 0x43b557140000000000000000000000) :=
  check 9 8 16 0x3c8ac9e6228e9d4444f2699d62471354a3496888d05a6548752555e0f92a9e442c843ac4d164743ed528d0d395c462a8907cbec8d459d63ec7ea843287d8de5522d1aa94b822623214ac7da55a693125254d340a7440818d12950810ab1195a0679699290f28d206f954a9c232817b88d075236563ed3e1ee6f12aa77ca252e06f8394f2b0957ea229f69aac44c0b68b07f0fd8ac4d16932267e8d548255a64454e448539fd3a819090710744c46c7d268b116af29df2b7089c7d5211d4bc4c57c0cd37b83dc878ec0d4e11341e57290f989cc4958d3539ee11398c7c6989354bdcdb1d07ca273f8f91911af92a50315e698499b5531d7b9110f748be40f2d32be7a7b90f035393a659284e9e5130f78ec0c8fa264988d29cf724e3a4755ef93a88b23af729c03f9c6572983853c7606d31231be3a3ac1fcc7035388ec0d137babd2a990a74a83fbec7da7c99053523257bacc1e633034e8fb09116efb90933073fc125959218fa9c993f84966e7f7d93a7fa7c4c88c9b44aa64fe0a2cb4ff254f83c9ac132633692a7f088cb4fe9f53c0da6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Clash (0x1004820004000000000000000000000, 0x243b557140000000000000000000000) :=
  check 9 10 17 0x7dbd44a4feb1162b303d562591e52abb2bc1329545845a4c1e5164265e90aec9983b9428d2a0f54ca75661d49511339a6434d46213433ee228e91b151364692b8e919848b31124b4ea7324532f70205fa734a9eea76382652b1d043d2a93458f51ea93255320fe650fe993d4952354f2904aca5171500d7299fa2d2612a8d6983d49594a053ab35b9193dc1221e4fef58c87f5bacc9f094bd6325ba64fb0a743853cf536468870731fcbe1650e8d5993ea303c9b44aa646f9e91d23a994f80552c9fca3468ab48c941b4f248a6566d358bfc395112a82a6273312a998e894aa6124a48c921072ca667133ecff54a2c0cb0744e52970414084264a655482a612425fe5303a9fe968b8fa8d2640c3fd1611a4084868f4d3c9333d81aa41092093679918204d61233acc5093ccf606c75392d04c9d6231312aa32444cb1c133839b63e7d831c7cfb51a4c7fa9c1ff2589a0e18f093fd3609199a14990ff8e89ecbd232506f89b9632f7559070484e65113394a054f0f0633f8a0c4cff43d1620e89ca43ee0e8983f66f138f9fe8b03f51684932950fb22caae594c3d26132fb01467a7d98c934a929728851264cb94e70f53aa443c84933134aabc02a63b3d458a79198d33247294a89484aa4d17338385081fd1aa92865243c942bc99ca50f4248745a56260934bd0213346ca48b5483fa4d432524a12f40c961290b942bd163b87f2430f3183fa250e48d2f25f132470712f49a670f94a55f6bb5b84b4793f87903cbfcda9b23463539d440dfe1366d7b88d2329310eff48c943a81fd2624d6f1340c7b91f466066f9292a4fc0932aa1d2a92c8c379264752a8d10e09343d134aa4a553f8f2b77daed62f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Clash (0x1010820284000000000000000000000, 0x42d557140000000000000000000000) :=
  check 9 7 16 0x82a9d029d054a864a930a140a6472877a44a14e472c6449aa64a1ce7f45840a6c7fa068722c24dde72a84163033f916d34c886c3cfb3fc26c998688b729532f0f58c94210f81a1a6f2853224d531d04cc6e1a54b9e626d0b121d224d92624a82d443ec99369d49d40886c8469ac42bcfb3bbd410e6d4ca13058184e83797d4e81063489fc89a4d524140de99438fe49bec97b9dcb231ca8183951681284245167788b4094e1df25396731f0f58190f40dde40dcb292c8ef08794a2d1f116a78c83bc8c69c4c5093a48c0c4161e41606ef24623f0581b96127b1fe21e6f7a87523af5548549631d022e82539634790bd40fe309ed4e3691705057d1cff908275174182962d3036c14fea181858a8413b45c84def50de425430577a243ed264d843caa8b4c9624094207345a64a15489925e99bec43e5e999531386889a04a17e858a648b0ee0a184cbd132688b06f849425d2067a10937a1d6291089a85325492616243c243bcfb848a9899bca148954919234bc58c35f648dfe24c9910e9123e67091266be297219ea4658cfc7e8da10e6d4c81b50f1948837a64fd245528b899964a2268b11f84a6c9ea9c123819bd4e892c449a8489a1e0af409bcfe4f51610c43a2cda9982822e5f1f0459bd324994248e12fb4142129929e3e1324594236c7e0a8cc0dcaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Clash (0x1010820204002000000000000000000, 0x42d5571c0000000000000000000000) :=
  check 9 9 19 0x1b50e58a64121a5d1e4af94cd090911c5f2a1036c761a1d5f272a5c928fd59a42729bc59a462ccf90ca10e990438ecca82accde8b08d3792e2a5f2e5a3846aa44b8974c916f94267e7f033be4e52a43e50e9d8879184cbe52f3f92a124350527e9082fa1c1033d32c85f32520a1ca39642f93783a9c4e51cb214bced16054c3505a0994e50de3f8be3e47c8f99092e3e6669f974b19d87d0972fa446d1fe4725425671f0877293f434653949fc8cd30a30779fc4df272a46973fbec4c8777c946548f925e7e1524cc353a0f5909741f289a0c15161094096499212f9484424dea991c3c242f91324b5f32b2ce0a86a661f243563337d83dc347ac3c50512485f224b218f84ca2c9d87c143787cc7c9d8281eb333b9f4612661eb19dbbc1331d8281253297e1ab191813d45ccc91328ea47567093f40ca9995c34918459673384a22e50b37c892be448a4ab386ac4515de24a6d7c8810e54c9b4fd5983fd0656212e569c163e12577a3e4ea57431058493aa32461ea89779057cac61ee701d6268b439464fc1212b97e2651aa40dab19fbbc9589113f9e9b5625192384a3e090cf4df2b0509fdf73f1212667a27b3f7d8ea8b89be41f254cf529898908919646f899950e07e610faa10999e91a6f242488da2432d4fe268499562b39290f07f58a42ef06f43846c9562b32a5ea1ec891324850944bbc1bca11fcda47d130879c837c8533254593a0de7f84ace0aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Clash (0x1010820204000080000000000000000, 0x42d5571c0002000000000000000000) :=
  check 9 8 15 0x81244972c4379114ba65092661633f86a0a84a4af9084a253a458de46836a7e7c8cc1cd126f4c8889b52e4247d51b9408132a661a4b845c642456225ca33ac349f8df257c87c93c165099fccc09e893993a264da1b52f1318c0ee5b27a8dcafb0994086b12984a45f251884cfc244d71f59859cb447df3098283fa4a9907f4b93251c25ca102751332513d9fa5ef9484f5027cbd46225322649728e1218cdee57d82cdea7da0a849ca7f0fb464fe0df337a84dcf5cb4f03fa643fbd56272cfc0cf459e84e836cb5325894f6182c7e072309b1327b32808b3da660a652c48d8181d5171f0eb1309e91b2b3988fc26465182c5223b1166f2346789c95f223e8b2c43f82cc95168d1bc5886f7aa0a25745035ac4ca914841bcdb059e891be41b4ca46917058fa6566ff10904cd467e213458fc35021024cc3412f2f9fc24f9728264db1b12540c8c50c1b687054963e1ae46f9044a663611f3fa6646e53184bcbc3e50d97c8cff5184bc244f61a25c94a46133f03960a653680926b9ea6489213054b858c34236972548c7c47d322132591bfd66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Clash (0x1010820204000000000000000000000, 0x42d5571c0002080000000000000000) :=
  check 9 8 16 0x3d5050d33fb940927769a5c57897729523950543cc6f90abc962682acc24af914ee58989777882c342060b03040c34204cef9928f972c4e467b01671f819ae8a0913593f1228b2a4fd89be41bd523f41bd522a4d67f8992351ace4a1f653a25ea0612ca042ce828982bfc86886be4979290d72834d2e3ac341fe9192be4b335829df24498c44b4cb3828a90ff53be48db943fd124bbbcb351b9c4be1a9089b7c8e509797c34484fe637d96620a4f0da474f923566971fe26474e53e407d1fe8f1d7ac84408da2cd1a4b5f305818929b44bbbd0f1f23e4e51fcb324a82cf41fdca7c89159c7e265143fa1f0548607233d83e516650fb1f2909bcd39ec4c7c90f1137c966909bd16484fe5d065368f60f7215982454e3f9132ccdf3d1d5f26b0459fda6f50f64486d22c2f8fa7b236061094b4fe897782066d3793c113211b4de8b59c15fe24446cc65f1a645a6c1cb097c9de86a5c7f8ff7c82ac8d1b868f9236466470d72837a0499a46f90f945886c8d2ee5979ac0a1449fc6d22d0d13687be4c612f1f6987f8969f63e6d59c15ce9902449b92a1323738f6003b699fe8a6d3d4de3dc8e0624ae706373882b9d46891427b7792507b92a44891259fa1239cff96a6446848c25cea301bccf25264da4951a2467fc95229b7c80de7f28d1a48c948f8fe0fea137c0c1ea2426d82a648d274913d8059379564aa11a6913fbfc1230d3bb9d66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Clash (0x1010820014000000000000000000000, 0x42d557340000000000000000000000) :=
  check 9 8 17 0x21e933b8ea488e77a8819ecab0fe2da7c6d7dc640932ce3a79c36aa126236ff2dcfeb348e0b0908782882a4c3dacc7a87fc15666daace63fa6491846be4538da896d93e29c0ef25be50e5b20e7ca361a049bed12849b421e89d45197d94e84be411996beca7425f30d4280873faccdb2487f0fe677ca347d15646e8e0eee713336a1e461668d1f2ab7fa443f86d9651a4389f8387f2467fa1ca106333a35f275087bbc928481f5569f8388cbecff127097ca164a0b346927492420ab4fc6d0a968da8925a236363bc1fd1ab39cc94f90fea702ccda499c85f1ce6d1ff0929d128692d206a71df097ccf60a13f0720eb308d59c643ee328e90341e428911b5991b818ab8388dacc99c0cfb157072c86dc0d0790ca5eaa3024d367f9f87dcfe32133839fe1206d3fa0b233fc4e9222244e88fc14a14c9b4feb729e0608b070ff06f5596e23eff3fc1cb3210424998f94f0391c745387f9184c9b60e0b72cc1c899081fd4f233fc9b81c1424cfe23e7f2821fe67073794e0f71f0b7488ff0784c352a4343ee4b19050c0cff3fa6436886bed033fe7e2071d4353a429ec1be064b47d206858f90989a253e0849fd2b0305ba56130d03ec1c0b2a1a4bfc09f1dbfc95c247330a54fe03fc7e47090fe1fd6e559cf07044e3e9f9cd5651844d1ae73b84f48e553f8219dd1f1fd6eff48c943fe123fcfa0b736c24594a91a1fc27c6d3ea25464c840ec26d4ec1566d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Clash (0x800001010820004800000000000000000000, 0x42d557350000000000000000000000) :=
  check 9 8 16 0x8724c2150569a7cdb10581a2687b9445881a15a64153a40d0572a0457a6408b4fc0d0f3587e842a7e071d05b9fc9497b96263fdb6a920634ca986846aa42dd5248a1f0d4a8898236270d6995ea936e4a8287f1e6af079a14d682b4c8709d8290f0309181b6c87a060b725899b6a92fc8c4a61e828426269f41482a1a72a54db10f55a043fa653a105819ca99103908b6db579ec13f0343d2a3cc81b6d5e16f030552bd1a5ba540672d9bc8b81b6d5210a9fc4c870aba19522bc9d408b73a8a92bd1a957e890c3c48d0f030db81abc09398bf6961fc0c67da3a7c27473a0ade0689b4e0a28e0a94f96db646c0d0f21f114bc1fdce6da1e0fee70814fc0d0f98c15ca890b7878810949be86db44e06049c25ce81ccc4156f0f4581cae725c4cf31ce44cf324cdb99a2c4681d52b41869137e9cb0f0b78985b96c854a88d08d4296d2d22db60459d53e6b06f5ba55fa2269f0de13e5b2465296b6dcb035485260a0c70581c8c48b6c819036d881b6d1af357be408b89b9dca226f339d5204f89b9c07f25bccd6a94c81ad533f0415f241485394d6712fa2d26558611ce79916a922492a1e08d309661a08942c8c6f7caad2a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Clash (0x10000001010820004800000000000000000000, 0x80000042d557350000000000000000000000) :=
  check 9 8 16 0x10f0309f819b6fb46424d52408a97c9941fc4eadcf3818af28c976d84fe0687cc424d4608b4f95f036da255225e87a8caf040db651a1f554490343e62a97c9d40e2ab4b95e23436d5636c9351a122355e89308811564b8db09f6dc0d0f28a253a3cc87a4cdb2dd527ca547c9b60e73fdf28d5186f043ccd4657be52243c1d56e408ff2bc28e1e5f46c8c6da5c1d5f64a83ed6f33899fef954c9425cf915e1a6b727e7f1d8185195e890894fe6efb8887cbfc3fce709395953314492e153317ca561efd12a26f2106f8895edb7d849cfdfe0a94aadc12f3f98b6c519b628cdb40c64579fe4f92f2181bd4126970819ea269a1028724c152e73f839d029f13edb24d17337c92504bcfd22999a636d472f49c0db7ccccd3978fe0de893e47f4fc4c1129fa98f95b9270b77c92f2597c25f62261cd3a3e49994d3e4de40cbd22ab0ab24e661528d1469389b9c25efb7cade1e1163fa0415216c7fa6a240ca379fd522dbe62688d1c13a953d9f2b707ca447cabe3289844e8e8b2753edb43e06e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Clash (0x200000001010820004800000000000000000000, 0x1080000042d557350000000000000000000000) :=
  check 9 7 17 0x44c275520a3a3aa61a36c22d529f819ce39e1f1d10d69bcc11b0f549466d824e1ea934dea40c24e1e73aa481b6cbf23081c853e21eab144674a84aa34e7518235461468d6d8b6750de16c819bd3e5ba14378554696e95548f304fa76062266f235531d02367ea93a92b117e825f19908a36dbec2232b4ac3c4f8de23454a7c6f6dc0dea2128cbed0f0932ae1e6d822d3f0389c45ca89089cbd0e1171311b0f739b625e73c4c43e1a2de266b040c7606db08b8ea5a1bc24e270d4252d27b1daa9d416f0f8982ddf71328e6224c7da7c75035bee2651cc440db65b94689aa825947557e84c56e49c4ca386a14112b73789e99475868b77e91a950fe4bc9ec25f607da2ccab724cdb89c95524bc4bc9f45c64a304fa2c916dc0ce70379fc8b73a7e55811b2b3fb9cdb1169fa382049e8b97c4c09389b9cb798a330f72be4073904bf1349851a241c50a1c51a084be5124f37aad2a3cc739e645a551328c0def335a641ae7e87a4d52012dfa3e5264c9565f8989981cfc4587997d3212b130bef355cbc435f6889fa25afd8190d25b2f2ac93899bdb697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Clash (0x1010820004800000000000000000000, 0x21080000042d557350000000000000000000000) :=
  check 9 8 14 0x3942bc8b274e52fc65090fe2ad3a1cadb579ec235460928d57be411b0d8c83eaac8d4b85195f25028e26811b7038ca12e5255f2910729cc7f4e836cf72310548cf96dc0c48cf96d92af3579a639c4689097c6f3e8184caaf3db6d2e990a33a8b736e06739fe08d81c3446a5428df725918ff1213288d2d86d93f2524df7131b673a8c6dabc2352a2464fcc4ea2043fe83137e89f72c0df213f73a0723037c76061be26db206395b673a641d67e934baa490952146812069fbe45527e06f2be06496d884cbd46a93a851bec7dc25110f34690e2bdb65b93f034a82ddf3473fc1bc979888d3e418663414ac4c8186f15e54a565690c45fa207230e73f849a548151c4c22d2a44db61ff2b0db89cc523819840fe4fcae267f85ba7cdb10e4fa544fa06069d82828d091be5f191b703414e704fa2df61bc7f12fa6c249f8287d0fea3037aa53f037cc4dca89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Clash (0x800001010820004040000000000000000000, 0x42d557350800000000000000000000) :=
  check 9 8 16 0x24dca5d1ac0b77ea555625d3e72a241b7037291d036b4d3e0e735a7d666d8b30d390a7e830513e1a6e782a52e54488387292d2e69a7d527d06dc0dca7e825e712e93e43c3427f0d409d48520686899cbe0ee58c8728ff10340b4e0a94890c0db69f1de254a18e681c15a6b7448e50e5a0c1cb30b325e264ac742561e7e8fee706b254ae738957e87f728d344816cfe399748159adcdb04097c75898fd394d66da7d528b0a99e8166b748e0673d2c16e49cfc99acdde166b781cf52a073acc2cd033d8ed561a4f444dce5b849b9c204f6b79eca4267079ecbd237280da9377a3689a5d0323b2316e46d0213e891c413f1b9ea04da142b727d1b3face0b0907d5489f9ac2de07133a836cbc1c5165493f1308b879b606b4b9f436e668b1ce5b9b70f08b39d6691aa8da652ae1a1b70f083a2cdb87c3449dde227033be5a43cb0cb61a2cc59c0c2dd668b20eab113126ef27e4e27e069734e7a0d395aac97989b41a689ad8ef598879a72b838972ae6286c860a25f1948424e3224e1281cf44f8b3499530d059a2d034267a41e4305049c660e07f839673d16f2182b4c7381ad053ea7c2fb9e8e1530d4164609e9b60a7b0fee749a5dca99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Clash (0x10000001010820004040000000000000000000, 0x80000042d557350800000000000000000000) :=
  check 8 8 15 0x126a9043c6dbee6297549027513e5b9560895baa51612e559e6897d816d02b325ca9055caeaa5ba2612950b78385596e79bec8b05149aa52afd1074984bc1c6dc0d3e2ac2cc9f28859c1cff40d02890db4faa4fa0d38cbfc2de3a3d9fe484db4fc0c4f90e13ea990c1d1610e6d93f03069bfe3648e0683c8423a815b9264faa5f6f5091912ab24c0dba4a2556499f439c97498935ba2e1e10edb0879ed16b72820712a4b73389a329f8188713e4b8ff1300af21ade06db44cf70f043e7f2f3d89f4bc6427d2ea904bd46816d86b4f956897d849c4c24ce29709f89acc226ab40a2413e5b156913d9662ac146ab27cb68144cf612e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Clash (0x1010820004040000000000000000000, 0x1080000042d557350800000000000000000000) :=
  check 9 9 17 0x27e073141c898498936da5e1a993f41264fbecda0f3499ac43d264cb6d2ea907e96e6da7d128680fb8ec4e628b54a142852e59881c85120f381a5c40e42654c8972ce1225edb0976d9ce7796f0f1020fe655b9e607d3aa5db7034255211979cf4a3484489564093e22d320e6b727d532f04fcbe320ee9321c9f09f45a1e79b6c23b134993e10f3ecbcf36d9d532174242899763a4fa4d52970459752623aa911639a656e6dace1a23b210754088b5b822cca9320445adcd60754fa5cb36daa5fb550b7598b727cab06b4f90e36d565bbec8b16f0944877bed090da44add520b759c740fefb2ccca0fefb1668b1d56ea9868db0db28a7c870a2b720414526a97ea541268b27e1a27e0624c919270d40c4ba7df6739030fb369028739c2549647519485024283ec0db69f20e1b69f7da1eab44869a4c838fd2164212f036da7ce754849c1c10f0d3be5e06f0d6da429712e4853e879666daad32f513220e4661e899de57499073ed0f284d35b90f11987a8cd3265561531321a8cbec2561a55c1d3e17c4d9095b932499fc1f6878cbbc4360621b092661f41918839238490944a1c1f5461f683a8d0e41c0e50a89264eeab2121170d879f62328b2324c9527334e0eb7113425120b68b83a7e5e09f24c2de768b28c992190b0727a10ea322e5e21e47093d5cee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Clash (0x800001010820004002000000000000000000, 0x42d557350840000000000000000000) :=
  check 9 10 18 0x92c847cb6d0911a13388b6e1e7307cc85132e9667f2220959d96f4b839de41ca080ff5383a1e7af944d1173827a82cee0e4720a0913597d6698b9cdb9390d0fb0544d2112990a0ab7129378a0c151338b9c22525988224e33b7cb6e1e8b1316da460514291a44a55130f972b6cde444e58483e5ca6f0e532a64e63e41d4ba06f36a153e599cb130425f2ef212b32130f3791a953f81be67070b7879e67fa544752587b6c4ce0e3e46f39d0f898f910f39cdee54343a85146bf52b63099cf60e01be264d929950f7c913210fe7383f4ca95035c94ca154fd4a8f972c4cef0f98ea227eb9cdeb345aa413f3313e27e66b3396769184cccdce24a1cf333f516f927c2667eb3798f90264cae779c342664a224997783e439caa6d32a65161ce7ca648924423a6d3e532509956672cf50e4447cc1c396770f0fd7c8654fbce4204c9e73d48e4a0db2572cfc0e73f358dea921e5064249d3303aaa51a3da4243cfe1a0a1929b443bf439e3a869fb3343df22770f72a2c428a986a124864a49492c84fd10d389cf3335a7c39e1a7c9fa132871ac46aa41acfa43a441bd3239d0e509527c8ba65928991cf093e5cab3899211ce89c241cb1373a640db277380c2e5434ef48513a0ced170f82a5c204a986825e47077286507b1e60c25983a64a94593f25266e59089584cb952145c1d2542412f091fdca86b9e0a0c25912586932549120c72384b9c44bfc86895aa4869ca8b378e55b8848eb0d3f484a0ae538873039d05167b90c1d2ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Clash (0x1010820004002000000000000000000, 0x80000042d557350840000000000000000000) :=
  check 8 10 16 0x1212420db87a26717c9941e6fb6da26751f6d32544c4b2212977c8ef43d2aa30754f832d361e12ea310f448ef59a5612a903edb6592a851aa4f90fb888f987b6cea1b6fb0fe8b20ed310f378ff41d0f45aa52afd03ab6c44e667ebe4aa16713488254a2255f28124546255a625cd303fbe50799a1f13045c1cefa9a8c037a5d428b3291144d0f3ab6c2360e0ef99a2ca37c88b59a555325099c8c6d89134e7efb888a3242d37f81a72354a5469a8c91845a1e6648df72183bd41fe2208b93c25de0a391c942564e91c25f6095be47cb9e664b873c2497939fc06f6dccd163f8848faf951a7e2627691d044843d9f27f9589999d523580712a87cccd225da6b9d17130fb2268b25df2db09738845be48929a770ee9748a8c2551654ade1ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Clash (0x1010820004000000000000000000000, 0x42d557350842000000000000000000) :=
  check 9 9 15 0x24610f4536c0d09043a7c6d81be47ccbc5068e266459d5f259c4c399562ac4399cde037be4b355d0e1245a5409537a5d1a0b310931c0d2a0e6452cd166f5b8116757cc4c16e261bdb7034253ea902a606b727c81bcd2a9790f20687a2db6af01528b3acf4d62a52a438f948440e271d1164aa042433b3792169adca2c4666fd0b38d92d8188dacd0327c2ad6644cb34fd04fa25b0345896be52110396a366d4c8f93bd0348c7c966e78486d93f0313eb30fd4f87cc0d6e8b00ce6f81be56f0904f9fe0648c97a1881be65a995787ea7c4588b11b3f9fa9f2adff211169085ba2dfe16e8b73acc0c7234c8b087d7ed1c3f8fd45bfd3f030599f41fdce11324c6e066f4f95611609538cc6069f07d3facdfe13e07a7f59d244587f4a8f60fe579bc8b4fc0d6f41073d4e7a91896bfcb748e0695c25a70500d3299173d36b9d3227f1340c734383e9fc1f52e871ecdb082b9c734ba65662469910f4cb6d5e1a69922c39d03359093e6264682127f59b4e0a6f12981a0adb088c2626839b65709e904509a67d458d3578212f9899bc8487cc4cde6b54a053ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Clash (0x9002820004000000000000000000000, 0x43d557140000000000000000000000) :=
  check 9 9 15 0x13b0d2a42465e2ba71448a32441265f97aa49b87857cc4489ee061224b98f3f01cd52934b84bce7633dc3cb312e1231f25cf7034cca4448970de9106f48aa52609197c649b55897b1c22ce24d9eca90de3d5528940831e7e614a48901cd233f8ca5c152932ae7e054a463353048c667e92a4d2f2f1254b848c342be4ef538824d034b98f3f15eb38c857c0d367b4c828e3e79087c94a2a908fa9d16132a75798e7b09905f8cc0c9348a1e29d469707d489465495e25c43d2e612bd32b30a3438c713253957458c829d2e5b28caf7aa251b1108940837a2431c8b8f95e7b5382752e7b4c818e57a054e7b4d859c7c3ea653108fc0cb66383cc7caf51a9d1b051321169708745a4440d2e4593d48a663223457881a452e99548991162875d4cc64454fa4ca34116af40aa5124941231997836a2c99a463f1141422c5366294aa455c6666252a912f2ac65330f498389532b0499474d95a3424632048a1cabacc6666494236a687112998fc445783c902a324e3f05129032cb62294a46320879891a0d6912bcdf538fc0d4ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Clash (0x1002820004000000000000000000000, 0x843d557140000000000000000000000) :=
  check 9 8 17 0x45c3c39e1e9915e599160e6af22d331113e252a93e81f546a94641533328a7d160735091a554cbe42627115e8da7c147a83895333054a7cbafb7c831ca3a4c448cbed1a82c54263059389f51823ea905f24552e77c8994164e8b1258aa5e2613197c9c0e645a44a39793f1903e9529f7cc55f623240a24b325c0918c9bd2e9908b48a565184889ec65166f54936f90974cc149288ca4409ea2e325d48aa5f23ec39e4e8ca4489a4a266459bcfb9daa51a82c54133338880df3b88cccce23446912599bc3e511379cd520faf922705495290f954873a251599c451613b888f92fa2c7d51c7e1e930af3882dca32da673107b5ba46067a93115ea9103053929e4f6b726e1e25281224204e27d82827e672115f05059a44af25cf5aaca425e1ea90af91966b74ca7413e21e3f1199826c8d46e0a7cc7d464b89712f1108d63893a249957c1404f979450211945416e9b3128aa53e4388a9451a132a92352e2644caa49f83eaa48ca45058aa355e116810ab988812ad231911f8891f98a4a8c87d232918aa358ef989855a2418e6f44c4c2452e15e63cfc1ed5e0f6af4bc4e52992349f851cccaf9789f2be2a0515491a9f22a9708aa353ec70995491aaf89be5f60224931f37cc47b07b4b89248a64123194489715e7b1529f94c4412e7d4c9319484a4a33c857a3513318fc141468709b9f86f8895e918c8446329125c0899896d5246a7c94abe2604393d46579524652289a5210ea32bc912a52998cdc46844ca4b69993213343227294895e6f8fbe606a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Clash (0x1080820204000000000000000000000, 0x43f557140000000000000000000000) :=
  check 8 9 13 0x28ccb1f0ef2850220e949749521e5f1105d8a84397e0e0a39490f1f48e12f90fe3e8449434384c142548b8288b26df212629c8b4abe5525087b14e9d2848287f839f28b084975265397c414da83a6d02b703ca2cb7146a928453822e8b1f83cbe224bc4be4b150979562b1f41df211b31889699471f82a3448d0e2265e47c88a4c4463eb31525b837a6cda8c8234c73f3fc8e1a07194d0c94c8c225263596609549c7d1643ccc3e66625e361a695919fe120ff1b07f0d3368fe9728ab33e846cd3a19fcb384c7e0a2228725c91926267194396f2f11634c959172f4ba0a4d86310546acc9343c7c9e933978935496e5f09749895415a6919fe0e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Clash (0x1080820004800000000000000000000, 0x43f557340000000000000000000000) :=
  check 8 8 14 0x25d330911711126088c65163fa1c9999be50504492f2984899c262212e8aa349f07f28d1a890a398a044ba660ad308912e25e976996e998491a22b594bc971153592ed3116a388823e8d205a65f22cb728e0b1b093097112d324e9a9984812594d3533098887f28c8fa344bd1a4f932d38287f048a644ca7c873f840aa44f90e9345ccdf31316e12e54831a45469309548916b77c86b0f948a8c99894ccd16b72ad02157330a994a0a4b83e4f68b40c4c07cca5026b45a4c4b84089149945160fa893e4c6a34691f13d7cc4c4ae261ad26974cd330f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Clash (0x1080820004000000000000000000000, 0x43f557340800000000000000000000) :=
  check 9 9 19 0x28c519a7053e43e84d9e47d7caa4253337cadc3d87cc4c3bca6a392a668d1a61de6721d464b8458469f54684be446cdf0509994516548359f50951a053e2123ea7c44450e130536a5d320a3414bb1108c976268fbe41de699f44ccfa84c44baab0b34b9a61df054a5462cc4fb4cab28cf999a362a8920a0d3414be34d2b43849330a34fc2519918a583fa5ea999be427c971bd165183e6664bd5c4ac9cff098988c8236bb639597c999bc37a5c465320c66703797d1a7ca2cb34890903297cee378893e65e8b1fd5313089c9d194592e6b1de08d3899c7748a8c49e130508b54922b787843d2e459232525f0d10d978979ec24519222ce261ec91b4c89069a568622c9734e4a9ea66132920e20f45089b0c24999aca369845c9e2711087c4cfe2244be32871114a5330f4583fa1f3d44d2e10e8b18d46f903ebe44ba66823e493a5cb302cd2f43389273fc4c2652e20662d384c163e043cb284bbc8288b779461572f415a6890915192aa9889745b8a354825f2b44e329104a4e28b117194891384aa4baf912e092d2e1f2945824b1987ca62607cc4d164ba44d60dea94a845a44445de7d51a0a8d8aa4c05bc8d224d984559f61e087adc9b92c8c55a261228428c814f9267d03fc4cf23bd03098287f05d69c1c2cd17094640feb7488b78789186854a2c7f8487f34c24cff411662ce7b0982c7c8289112324d2e7f848b325c226aa92c242a4ef4b9f42cd169187ca5329d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Clash (0x1000820004000000000000000000000, 0x4bf557140000000000000000000000) :=
  check 9 10 17 0x77a643bd12a31022650943dde69a7413eef34c48dde83a3497c251250c5413220612d32365e0934ba361ea710d04565e225474f95bbcfa53936f709d9e60e1218fc1c548a94ac3d260f68ac3d4e4cc69a2c99c249987f45a3408b97b4e6691a64909218dbbd035d84ea528b043e533181a9c43d162423fa2d764e811b1598a2c43ca385194c7e6303539e4a10819fd3a8a8091a763e579ec9f81cc4ef40c2441d765392384a660ab709ba325d5494212ea9285f607d519673b2120c68d2a4fa4cc8c3e89946a124cd0954c4c9683f9468d3e9520a3469f5092650514654a0647032668488c8fb4748df71544884a5c0e27d46a8c7f0de21323518fe4baa44fc979da0b070a94592e51bed2608146851549268b06f4088522d1a4c632c7013e272f45826241a8c4d8efb11a8c89bc7c208fb1354c0d4e3ec09759c3cfb3ea3413351c4e5e8384be326b25418c2f9f51aa387a4c08146a232f63897a5df6037a05373d1229511b130c748849a5cc746cbe1ea7266122499bc4ad2e63a64aa4c5252671912f53a228c9330f468934dbdd564cd23091d3d0999a1efb08b10721cfefb9989792aa925e9484c65f294151a8b87a4c24d162333d063afc7c0919793c7f9f89ea5e5145ccc4a51610945cf4c649bee1e13f8c81be4b538fa444f831a448b8fa1e1318fa4509252a9465024c9e43c80b6878fcf5224a5024693295098c3e3f0581a9c21e124c845d2d2627a9991899a6c7f22c205364ca1c4a64a23e8b424812667a950abd050907f84a6281284998fc1606099909267f043c6509a7c8d03049ccd093fc1c4392198933839338495f2f7daed6ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Clash (0x43001808004000000000000000000000, 0x428577140000000000000000000000) :=
  check 9 9 18 0x1e49511d9888ba562a8d08ba2cd6f9022e2b3194845c548ca2b294751aff1464a853cf495469f31124a10e6d08b30a562a22c98a4a6d8e92b07fa267f13456220a797a2f4109f4ac451d2568985f4589722c7953a3aff46897c4c4be2e226266f445f2ab01c4aa735581119bc76aa1671d929b4898a0c5d132627537a22f93c82b99407389a2e8f25438b3043a2c37ace631327b114aa6442847b4c8b3684692f4752545d94b389842915460fb4fc544c51a3ed3e5988d1469f8bca5114a83ec86872343e62e88a2c92925459f67f0f9458f6a7232037d2cfe8b28e6e1f28b28e4a1ed4e0599ecfe538df174ad3c0f6a712fa4a4a8b28e2e1166d8ca22470319f47b3f83ea8c45e927ca2cd611797a2c7b53a7cf2036d44f24ac5d1309b9667921e3b314c87ca148b01bcdb1d3e5167f097699172f01fd1655c95f287092c74fe087459fd6655c4d420a796c445253189be512a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Clash (0x40003001808004000000000000000000000, 0x40428577140000000000000000000000) :=
  check 9 8 17 0x24b2b3dc9c07f929c64274b4c0df079695e1c44ac95a67f851c9cd30af07f90b4ce254c94e988a3a75038beca32be4ef90389acfa7d83e6925b1c51945829dd3111294abeda68d12a4b64e45822e4a716992d22c3ee5b2712188b4cea0ea872221232596c9df20e2ff035ccdfed32264a91396bec489a6a703894e9f88a8e17c21c7128e633344c38a9dfe8b46aac44dfe1f713226877c845be56612e4451321254913d81f661909ecab2262cd22519432d01f6892d8de7b90a264a89151abe4e08b51a2749053d2626f9022e525b30a551a12b45a8d2f1132109f4bcdb298c89524a2344c53efb4a9465b1253ed1e4587dd64fa0fe9f4ac844f845cf64d9094e4aa2424a7590a85a6a50b62552e0b68f25c959389746827d0a48861469555608bc1cc23e9fd6612e3e82952a8f27df65b232465f6468fa8729c3ec52c64c61fe7c9f51aa3087254aa29d1aab0be223251227d3fa32b39694914e2952e6d08d8896c9505f3a827d4a6129d2a3ec85a6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Clash (0x400003001808004000000000000000000000, 0x40040428577140000000000000000000000) :=
  check 9 9 15 0x8551a34428ead34644ac95a2e233707ca2d1aa70a934e96246d32a5ee2a5f23e4752a40f645b4cea7c952f788c944b91129e560a94b90e4b5981ef23818977fd6c3fc7fba68aa7069c8e061f33d88c94f622711226ff3e4a2a3424a7bcfe22d345a64223272a810aa744cb3110899d4852cbfcf946842a9c4fdef25232ff69aac3f8971f28d466260fe69c940f34f9283dcf7254fc8e064dc1e67e1f2854f91e1d434d2e6d30c94484b395893be46d9284b9a66d74a640f6970f669c965607b42a7d56a7888a72468725d2134dfeb112188893c84b13dc58bfcfe29d2113253c0da6029e6e63a19ee8b89848687033fc81acc4848ba7e44c4cf77c9fe8b14330843d4489a2e8911345a85f28d0a77ba422842ae669097c8b7fb4e62206889b430828567033dcda14b3d94b45d0df27f08bae88b84451f3b7b9b606d3928ff2145751af734c458ab1ed4e89a2444dee7fa8489889a074b4cdee1566f226971fe3de268b3c8ff0ff4595659bdd4229c4ada69721c3dd0eb3589b632a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Clash (0x3001808004000000000000000000000, 0x440040428577140000000000000000000000) :=
  check 9 9 16 0x51c8c7db4c69890c9c48dee90b4cea4a83fb4c3c9b4a92546983d916d37b952752ac441e4de28e221f55245be4698388459c5226d09fd0ce29504f8f73dd14e228d21699d6224fd2f1132263ca462e25c9188c9df2ab0909ee2e4b9218187daa53183891c0c0db177dc4c4589ea552f3dda659c1e520fe8b13f89c8c1ed5e2cc156732a9bcf22ec9c43aa5f212169c1cb32ac1e4739092a7b9ed4127c282d383855c9df24a82adf3270dad32a6c209f839f28b2467caac7c90e1f32340dee7b3895427e6d899a67c95240cf97ba46229907c91e55a389fbe62681a0e0f24c9233b04fbe53f55956222cc978850f67d4fc8c4793f118c89124e05b47d1df71722f0341c12a5b96a069f80ba8f2ad0e427bc44438854b82a9852a25a6b1032a8633e9e49748accfe0f71703da7ca791c0c358f67d87b51c1c132115223690a90a5cfe0f69925d3f1169ac40afa394e81c5d07444f622ef90917cc45561f63c95ea32427b318f70b1a887912193ac5297d81e5332102da3e4e53ac5f3170992c6a290c1c51e5640dee7dc444adee8981323c97623213dc508a9cfd177c9ef13a1a2c1be2609583843c862279244f6508246221e62e89d0df21ac7b0f695214a10f68758accfe08b2a8727b0a73d9167da7c1ca841167b22847a5f4b206f736a4441d2227e921661e5f74b44c8191395956f736ca489850cf6f736c445392e10e799092d242793dd460794887b439fd66b18c890c9c2527b0953fa7e969080f6953fa7d63171274794e29d6223d1722e7b4fc0c1f52e458369ac7f3dd224bd421f6975884bd164512fad9ec1ad2eb194c1c4f841d033d93e6d7b94608f9f9844b9e49990c45a6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Clash (0x11001808006000000000000000000000, 0x2428577140000000000000000000000) :=
  check 9 7 16 0x14e28d4a8d0a54c8243314da154e29e2a053d0e3aff6e91586a4a2443dc96c35158fc94868889e4f7928929e4f752a642c62a54449622f7428909e4f752a9ddf23099488918883aa2ca78a91122325265ba08aa4aa1429325525c91037a14912964a79938a18a1224a752c750d038d0d4f15468dd1151ff1d3a897c54dd52844b752fa0a2c1baa58ea7a86a640de858e88b8aa9c1bd225093212f889cc14329d2e3f233c89fcbd162af3b28def2577842c5c42a2a53a2c22cea469e422d2e508389d5326f04cc76aa1134129d0b1123a23e8b112999886b262a747d1d45d0a116878abfc4593910f1708aa14ae8b508794c80ae53a1517432649ca3b1744a95fb1324624e8bce5234293f0bf2a962438ef44c714894eff08744942a525a484b15389fc852d77c462a14b210ff3bd0a52c4c12daa9d4e24c9220a377cb54b116e93f017f1739d8d1337c9c48d3e9b2462ec86a46529e48b89bbe4afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Clash (0x11001808004000000000000000000000, 0x2428577142000000000000000000000) :=
  check 9 8 17 0x9290a7d23a20edd1ee3cc96461fa7b7fa6c46812581956227fcec10add494f243c8d360f325215152bc1e50a8d043c95113aaa546fb2060f29f7d88abed13468434f2fb77877c4c3d881a44ff1704b9bc879d877a8c3ca64f7235984363a751f71512224499438f7252268d089c75feef5dac445422b21319137f93b12150c548bb750e7fa1888c9444dbaff77899852e4b1550a1c27e4248c8743cff6e9e49880fb3b3fa1c9f9283f9f5fa24afb29dba0633ea7c4ed23929f68750892a1c43a8447c369fd0e375fe794cc0d361131d1399bbf43f516ff08b8a8f26e8115133b22dfa77a1c49536469ba1f42263e4f9e5fb030ef449621e489bbc9b9284465aff2bc3bdfe3bd0e9127c96a25bafb518a1c7d0f14345bbca306b1fdfa4dc0c50d273f84391f45a8499116a0a25fa494224878e9fc226260f74b43946fd81c5c0fe6311537a24b64388ecc5074944962a28e22ef3d88890f50a1c994dc8d66045cee2681a1c1f7213187dc850f171f69b3bc29d3621e264bdde11a3fd16137214cd6c26e42a70891b6721128746c4e62111899fcef92c7412131c5df614f1f44d1a4d844e5eff77c5424453a349b9181132131d0e2e11a6f0f68b089c5c89becfe8911a9143b7411717032cc50e9904c9550e8989bf576a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Clash (0x1001808014000000000000000000000, 0x12428577140000000000000000000000) :=
  check 6 7 10 0x133232940ef37c4d5644d768712355a06142975d84bcf5a72105dcbdde0fb4bc1c7d445a63ec469deab232bb43c54296062555677851c1d76f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Clash (0x1001808004400000000000000000000, 0x12428577150000000000000000000000) :=
  check 9 10 15 0x1df21255130508a1cb5de46c4c8a09143c4d2add07aa9e426e844642434a88ec8407b87bf696909e446646f781a6c3f47ea1d161ad2e919231218e9ba45dfa790faf781845c841e5368bbd49688d89896a6c89bbe22dd7da8c29e868c84ca6c484f2a73be3a1ee85254a36e87ac841ad2a455de8ca8df6474dd1ba8e8a1c762e7dc64283434384ccbc96c45ba282878ebbc9692d4c48a2332f12a8d88a3a08a46c5c8b43bf626ab0a714e97a07314ad360a388cac90c4dde10f1329c48e5e21e266d8c889bbc91a268d28c3bcda4aa4490a26a18a92d0519f48b30a6ca494f1907912a8ba3547073bdea0cf171470302654e6fb18891bc752355625a8943c4dfabb0f7133313bca304beaa6345c4c8a11977cbc1173197a32f713f88c4cda07f22c794ccc6420ab77cbc22e5e950a344d3423eef2543e9364a8fb94c1d113082addea32260a34b51c1c999df1144c862a2932f292a322e9507b5183dc5c995592911f83a8d2f23e97c4c96a529545d8c22e44c4e324a932457e81e65e1298fa2d468bd241ad2e21450cfe428de8b11242aae262ac50e3289a2dee214144ab35a25464506f488ea0f68b28cab44826557137e8459e42ac8b3798652956e86b25e9d93b4f9334bd566f083c86821155193f412f824341309edde7d24248652a6828e932f12fa5a77298c921254266674aa432906128e8289242a18a8485de750ef36a43290da909e44bcc655a863a8b045ccd2a08983a562a8cbedead3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Clash (0x1001808004000000000000000000000, 0x12428577150400000000000000000000) :=
  check 8 9 15 0x11377a547788b87145c7da71501c5f71544e8622c3da5f153d5de25f13524458aadd116f5698a30f58ab4dfa25eef044c4e7e8abf4e9089a0855699f6dd88845a2f13051c4d16ef26c0dd51a2e3e1de8b7aa26d38e9d44a5fa8e822e26699d443a143a843c750add2265187522271308870d34fa8d1644d4f150e98bbd4b20756eca4fd1138a9fa7a9763747ec5469bd6528b10a8a9eaa7a481131398bf41a6733090f151f63ed123ed4669bd46981a65f989c62a4b81d31345ce63bc3be871545cfd38985ba22c5dc5cd37aca43ee2a112556ec452a8d069c85138e8898a16993755047513131e6aa74bf498a3add3a888a6313226d30236867e9d3293981127369d0428b2939a362688b752a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Clash (0x1006808204000000000000000000000, 0x429577140000000000000000000000) :=
  check 8 7 13 0x3dd0308bbd50e40c44378871bd1624a6f819eef90897281171d329ca6340822d333bc3cf73d48b843a063a29df30352c64222ab44942285f2494a707ca3e263e6066711588a2d0210e45a041ee2e17d168952bf40f723b0347c951540aa411e8939887c75523f4f50a187887a8c43e2e3aa3e071d11d4aa4a45dea72c44c20ce87c7d161eb173dc338449447547c0d4e267111333c9170f0a139bdc23e221ca8f50c4c14e47d45525088f33823d531d3e4f22471d7bc0cde8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Clash (0x1006808004000000000000000000000, 0x429577340000000000000000000000) :=
  check 9 8 16 0xf5469562067fc754aa31ca08ec0ce68d579571707a97d562fc475d30f10f8e89f7ac464e3a4728476725d7ac447fbe411794a72ffa1a96328b0e506345a965288a642bdfa2a839946617a849e2e0f7437dbd428651bfc1ee86fb7aa06523ec7daa42be2e152af378af28ca97d9d28d8e894872a462e75bd457bec519175593f27013f377da2ef53abf40beab2669728c47abcc28d88c544c87cc0d464584c8e57cc3c14af99ca4a0d644ce6071d4551a03ed4a798e91d7cc0c3d64aa1c54990f945823e633308130a8e76294f94281d6527c95d423e43aa655f0f4d806f43c0c43e6647606812364a6b09dc0e3a44bec9954894c3c2263a146ffa1a668b2664ce0603fd36f540ca4c32512f8f845a9512998cbdc27f1107952abe2e7b848aac9910a8b045a062255a6cfd7f8ff2320eb35a04994dc441fe9f5484fa5e7f9ad363fd4af501169b4084da05d6f5889ee045a0499a69571112f4091648bd5fe539984bd364be3281234456224694afd1164fc9fa5f294551f888a18ab4dc44a904725cab1d53646bd666ff045cde2451e4a492a2b337fd0e222a5eafb31820652f715222a7b5790a266634541ed5e4fa6e22fb9184762af7133889ea4751fa59117dbfc22aaf7d80f2e51d6668ac443eca2850fd3abd5fe8d518929eb1d03c9eb4f8ea228d3e4a79fe0af3da363ea51120859ec644292251aa41ed3e31a6d0213e7ba3caf1ea890449551e7f95e634683c9131d08d26cf248912f752d347b911050e3b254684fccd367ebe4f27487b27cf92228d3f512750a5057c74f68d8fc5c14af98ca3e11957a34fd0798fa94f60af32c653688a6606a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Clash (0x1004808004000000000000000000000, 0x42b577140000000000000000000000) :=
  check 9 9 18 0x8b07ea7cf60a32b8f72941c28d3ea0c4d16d307aa55f6a7024b1d91a6e064587a943292268b07b8ea65661033d9254d9840614dc0cf69923a2050a0f31d7a86750a2da6f70ef968958488b9548b116fd02fd0516ef89852cb44c8553ba128b8849d4a5509eb291093a889bf54a7ac45a63d428cf69791a11a5550828d1697b4deb29040a8446a1cf5a1c74469de2132f1eaa369c462a061519325984cc94508a18e985372344c3088f90a6191896c96271911a22c9913622d1a77102f511222d3e5251aa19488b13240c654a24a778eb4dee10b1926c3a91d42ba49511a3d5114abed4eab03f5171351816d168d2a429848ca72503dc94ea994dc0dee7d848e7a7b24207b4d90b3d88a06fb5387fa8c27c4fa2efb90a9c4681fe794ca6e0626566f7024263449e4233213f92f3dd1a489be460466467da24fe4a5363ed17212fc226261232d8182071944c854e598a1459bc4b64223e898197e7b8b90319c2fc4968f1145e267b80fe87470eaf7819bc33a2c50e8efb43aed4a14a8708714afd2362e474475fe8505f31a951684c4c4c843bfd074d9de4b5121164ca352513b92bbe26f7046936ff7b89113388c85f6a70a5388a7458116a58f9ca4946844ddf1d4242232f46b943dd16a54486b0f6358e25388fa2622a54881168d89872a35474308b8fbf4f703ac24fb22e26ef50aed56f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Clash (0x1042808204000000000000000000000, 0x42d577140000000000000000000000) :=
  check 7 8 14 0x132a728ca50a54b9171345c48e22146a503dd0c92c8d33117ba260a55fd0c23d3253cfc22c89558a14c853a94e32f10225e91a4a5588bddf3190f208f39ccd4314ea344852891c4512446325b86886c44a18281564cd7525455f32f04c99d0e53c7c3e50e8b93250a0a8f898990878f8de3d9252651e73082a9d1ea37b92523e0e6f992c4411144cccc60a744c45152c546f5285fe8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Clash (0x1042808014000000000000000000000, 0x42d577340000000000000000000000) :=
  check 8 8 14 0x8aaac39892be62afb0bf3984ccbd570f0a14c8737d8214e6f94f94e4a5490914292550be51155c4c918214d7258985f86f1e68643cbf3d90c6b7d86f24b0f04cc5e4a87bec0aa85222895092e48c4d563d47abec970f988a3f135398c89852be4e93d4c61d23798c969eafb3dc50a222aa6448e1a4ce22225423ed337ac5ce60f98ac9423e26286f98abec994b91711147e267d98cf52154e1ff130f94c9dc9190d45626971238784c93d13979fe7355810b0d74c8c2fa247c90d45d1e87bec10b157b9fe2047908ac7cbe7b8ba9d468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Clash (0x1042808004000000000000000000000, 0x42d577350000000000000000000000) :=
  check 9 8 17 0x2330f3fc879fea52642661e21e990a3a2c5e471111397889c9d19459190e645a8532f90fa1c55e0af2bbedea3d42ae2f278887d1198788127e268b102fb7c88cccd1707b7d9fe3ec3fceeab47cbf7cd0d4a0fb3ebe437830bd62f1146c544c92211299458a551923054c9957c3e5e7d8455ea8192ca44cd3e439569284f984ab10325039a3cc25593e9991c4414b332ac994565e13345a1cab2662292be6321f64cabc2668b7c8919e44cc14c222a8cbe511449cc3ea8d1a27c4453e81414992341eb293c91a829ec4f89cc650591a940f29f232f9236666b4dbdc1c49b15e997b84c9167b045c45024c9569b7f820536048be5024f9331926def110fb8c9363ecff52bd48c9363d54a4c81c67e156917c933117b822e8b409329b7f94e6608fa3281235eb330918891f092c44f54094a3d557334d91aff0ff7abecc60af7ca231923220b1f7c83d9f2ff3ca6c9982266711455fe4548923e4550a57be488c15ee4cc8909bc15d3158ba354615e992948b057cbd4a22c409169f0853c92ea5264e22ac57a232f06f57a3ef931c9c14aaf9489109937abc857cc644488b428630ce8b0673c9125b8f8ff0898f95657be5058aa3626a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Clash (0x11040808004000000000000000000000, 0x42f577140000000000000000000000) :=
  check 8 10 14 0x83a6cfe7d26408d839be7611b25264f6b11ee1cd3312799c1cf758aac25f195593149488a6dfe0a192a340ff84a364ab129410eb17b9bc7b91914392ac54252a6646bb046c5c8b449190fa3de32894f94e052a1cb71729d620de8706f7fa2c9904cced0e7fac566113171118b9164c88b25e4be67118ca1cff17e222a52650e223171118ba124ca1d1a7fac5764bc2450a50949918918889f109266465722e6b31ac497a9c132f725f3345d120f7529e450a644465e5f88b52a257653c64849095888b5d93b3fdee2c4a74283ec544565e7faec496668aac5424fc4e562448892c69a92ccc4fe32f788a35571307b4089b528a30bf44c9aab4482ae328b9472d2bd4e0aba1a0ea52265f89b7f844c4c7fa3556a15d84ee7a99c9489c8c21e899367a45d3b9294e63117509fc50848a149ccb4518e6a192a3562fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Clash (0x81040808004000000000000000000000, 0x1042f577140000000000000000000000) :=
  check 9 8 15 0x8892f1df1169a043d5f6444c23ea3492841646614dbdc235ea08946c4626a70959584aa25ea53942097225472b11a235424bc4ddebb226888116b3a1ca42532b59a2679265ee12988a347abed4e20aa112a45d117a9e44154212183838a1d1af5284f29b264265421331388bbd7614efb116b32ac4cd66899f62cc635d8255f6f54447d51a340ef29a4a4211aa34bc7aca62a2520debb55c4e22ef0f68888b934778b389a431145845d245fa842ad46f503da2cfba1ca49791f8b897a2c46aae67118ab4d12a5094cacf648c928888ce89123929ec3fc1ce6bb0fb1ec97928be53a8c1e4839fc949ee4a558266bb958fd0737812b113dcac246232541d32b30224e65395df610930847e225f4c84263e61266467b5984c9e4286467d9cca30e73329d57434687da1c7b1157d82268e7729c9721ca389aac28cf606f4cc4d56b320a25c264de4bc4e22445ea0b33786f4bc4ca32ad42bb778a11f66b13b8fa2211192cecfb909ec12550bece69f0d63d88aa4a85285f6a31422673f8884bc464a779092642231789a1289247074545e12d91c1c4ce5a266531325242c948a267253bc92a67130734c9464b9dc40a8642ab077214a39d894c44416131f41c4252a44509488774cc94f6253154440df119dbbd330de12311928399dc6f4cc4c3584a9be670755acda6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Clash (0x1040808004000000000000000000000, 0x9042f577140000000000000000000000) :=
  check 7 8 13 0x48c528ef42a2216d111154284bd172b88bbd1769a9c14b1341e5e1ec84a8d150774bc4ddebb02963f17469070a79697e8bc4c86a0e1d30910f53a129789a3412f0929e26ef559070f741d13469de9925611aab899df0959899052a1e2f130a14c852c4e2e84a3489bbd7604ba9d0997aac9f05593e519b62227e3f1702465e6f55a462ae2f0714642425d1595859c2627112155691bbda6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Clash (0x1002808004000000000000000000000, 0x46d577140000000000000000000000) :=
  check 9 9 17 0x75214951568b116ff1134c846c44ea4288ea352b0d08b7fa2210d46d0422dfe75c741173375c44be03cd051d46c5c8b4abd47a88babcf540857857c5d530f09511657a8c8d8ba26fd8e8a1c5d3308d8b917370a32be2e45a5623151033d84a606fd26c215364a512ab3a88198c40cd63dabc12379cce2240dfa0fd9bca60a4cc26e661ed46ff04fca6630301365323c4666eb7a9e44cdea8a87a98d363d5faab40844a5410344cc62e08951c5e1af53f42a47fa563e157133fc9ebcd0a8a8fd22b133cd5e054ccdfe7ea2aa37ac74968f38e854bcc8e85f48c350a1e407979ccc9a57c752a28dea45c93bce2b11103428309ea4d11579946854587b3ac23c555e28c579ec5f3c87a97c9b1d68aa2d230546933266eb44c28345256464cc9188c0c3c92aaf03da630394bf411a918884b8f6632349b818869eceb57c1532a7051c74ca8a9ea14e7504c6530333a044851310fa292b2921f0581a65fa0fb1d0a128c88a9e3a8126552bb2664c91f43d461132dc548bbd54e4551d21e819bc992063ac94c0deaa72a8267118bbd515047cfe1e033bad0a6386a2a40c13388946893ad1f177acdc4ce3b13075a161a7fa06156eb28cff0858ba53037aa9e320f586a3cab1569114ea33ac40cc60ea6b1bd4e4ca5c222974a82162f0f29e2a0734792a5594f11047c5e5b037a95445cd63d51521b193981dcbe17dd6735587a9847d51842a3a3e9230d3fc1131751a06f55399d1ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Clash (0x3000808004000000000000000000000, 0x46f577140000000000000000000000) :=
  check 9 11 17 0x1171325444e321a68b3a83d9168d34d2b1d048e6f0520aaf444f6a70579bd2a458425a67508145c4d42549074442363b0911a69a5513448eb1a624e7b34e0b034543c8793d8eb4588b4862a85539112651d09b96d0e3e91357a2c9581f50315215168d222a905f8a84554288c76124c94ed37ba7c2154e8a8446125f44c9523a23a8b4288b227098a84cc448b4abdc415fe4f87b1ad0aa746841e225f254103498aa3a25b1d4abdc12e4d378235113cc351512f0542a9da6ab07b8481ed1e4b97c9529e2a14659cec998994b93e59baca7318424f73684c94e6d2ad142cdee8504cdd6639bc3429aa18994f158c850c15150a72ac442660a8684fc8cbf88cfc8184ba6496132952fd138894f2d04b0be89c44952d823ea30d8184ae2a8c92c8150c2422b114793e0aa8f308750878aa0a17dd7110829d66f03256124c842a0737539ec4462a222614a888c55420ee9108aa05d6a125612b33f8489f4a725c17d46428ee29d2eab132b314e157114a853c462a5523214e852561a252539f62af723a0ea124ef492051d05f40a84185565182acb661408b34ac44a78a83988a98546539564bd243acc2951113d96675a060b0946891bdc40a844ec9fcae6e3ad4f1145c25c8d9b8a70a7888ee97234ea1119bccc0be9f28e467d222a74283bccd2b0d14620428cfa770ab3e88bbae12a12f809f95d26224ac5c48c3fc5d272f92b092d94f1504f98e462f855a553249c27c958a9d64bcae1249c25e5e91a150353c15a6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Clash (0x1000808004000000000000000000000, 0x246f577140000000000000000000000) :=
  check 9 9 18 0xf21d68516d360b71f02568a7b3c9324b923111020e675234f28577c8c47cf216dfa0b69777c4c10a979188f97e268b8204a633cf5d6d308b40942084a8cf64bcac2652e2221114c9cc9775cbca384c4ddebb095132ef4248bc4e3a7a808591a6d2a89c75ee41482a148ea0a03ad35131d8887ea249742c4cf553825d46075255131d89bbcf5051c7e5650bf576ff22e2467d09f3dc26060993dc8d6645c44e229f25cb375847c5c9f00eb2d53c9cb62129729c8f819ec4c8a10c30991aec40e121ec21cde9503796ceb42a862eb33f88722eb33ac29d0aab10353848cf703519235599c3d87b918518f68ac5d6612f8ac4d562461fc614ad1d112468175c251a14e0104b711539332314791c0d09759ec2453284accbb14210a489f448d2ea79f81f5472b3ae12ab7781dd32b32223bc122b37792a99426467b29c489073d87b518eb53c5c2165606d8ba0448e2e852d853c8e063d897c447b044e8e4b3e8f653a15d69f053bae221d65f25e48e3f134693223448e271f1dd2a091c4e3e47dde8d5190910988a3e614b91711f8b94e84c452244c758f67d09f758f659c5c0673ac8d1775a9d0aab698ef12a095919548d43aac44d0ebb09950895c4440a84ca2568d3bd2a0ab30ccc236672d3dd0ab316614f23246ab12ebb212b377c141ec9582565717969ee8d465665dbd5feb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Clash (0x1011a00804000000000000000000000, 0x42857f140000000000000000000000) :=
  check 8 7 16 0xf545c1c0de8b1167b06f458369bcf7079281166d839bdfb17023e7b4592f0790bfc01bd2a7f83ace2e7fac40ea92c1c7f883bf4252651d4859f858e7e7ed2e0f258b9ed1d4585883dc950d8bbecff099929ea1fb173da1a0ff2558c1d2a930ff1134794b4c8479d492a65eb0712583c3407b48cfe26091a4bf43d87f498993583d9fe272583c5d1610d839bc99044ce7253d48983a2d5226443522132fd45c9445c0b67f8b9ed224c84cbf42a7172287f3dc94f545c1d66b700f7259dc45ee8da2e0ff4be32f545c11719237179f88f3788f4980a11c5173f8ba4cf73d899c35214bc940db258ba1a225464ba55f69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Clash (0x1011800a04000000000000000000000, 0x42877f140000000000000000000000) :=
  check 8 8 17 0xa4a4e571759bf486becff21e0e759cac1270f4c89989be5fa2cc1f2fb97c4e1a6509390a2e093aac4df21271721e071459333189a2ef97e893236e73ec1ee2e3e562116972a50e0f73f22efd49c4e1a7503da4d6654822d568b9b410e8b2acf711242484f69308b548484c28b4ccc4099889ee2e4749f9ed26b386845d326f025e6d9fa646f25e8ba3a1cab22e0f6b11d43a843ac4aa999f8588de553b9660eaa194c7b0f637c5d16937c83dacc8dc35113e5ce12f5590e8b0559ed171122e9387822e632f0de1bd0e4996317126971564980e2439b4a1a2e8e934be261bc47ac4a3a1c284ea22c329233f36a4e2ef97dc941f64c5ff2107da64939f8733dc5d1611f1709fc5cda8754966f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Clash (0x21011800804000000000000000000000, 0x42877f340000000000000000000000) :=
  check 9 8 16 0x444875311e1fc633d8df170c63dbfc21a175233fa38d60429967e9704acfe1b07888f99c84960f3f24a444e66b0f6899fe2e20f3321f177fa1c1bc41e66ff237177a83698c731ee6f1ac1529799c464a9f045be4979284bc94953de22237217fa8c098a435b9fa53173fdea45c1213dc1e2e8c9fef54f9f209788c362645c0909fe273f41c879214346d2167f173da2c3980aa711867e7b03dd2e7f07458f722e7b5190d4ba7ca981dd2e0f73b45cfe26098d1e7e8b2be0e0329ed0745cfca327eaf8bbe64a2649f2c4265627b027cb66d309214c89f1ece307083cfd165786f8b810e7e8b1fd3258be41627b3e64a0b192a1caf4860f0d03dc5c9f3abf43fcf63fe0e0f67f0f68b2be2e86bd52a930399b64a1ec44bf52a099889ec9310f9d84bcc6717fbd6422149128c9d9b422cdb132241165d14798a265e888f6958681169389c95f2ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Clash (0x1011800804000000000000000000000, 0x2042877f340000000000000000000000) :=
  check 9 9 15 0x1eef90f93f85142a2c0e3253f51695095022cbf177abfe6210d73c44ff4489521a1fa8b25447a164b471174a84a693177a90aff83a7c494f590892bf4f54a824a5d99c3e1a146852220da3d9543da461a14144c747b03dc94c30d42a2c24dee0a136bdc9345946f90f604c9ecb19dbde421326f7c81bc859888b495f2457e89125e3da2c4950a4951651e5f3109392be61a9589aac0953387ea55571f0f61ed26af73845a653345c22e71254defd09fa668b7387f5887b9fc999ee37a2c1ecca2652a1ece2af4993f25838263178683d87f4389d9fd63170a9509170c27f141328f68b48932b727e4a0f607f2ed4d0e1224a9fd631712250932b727deb078d8fd1fa86ccc4fd3345a64738e7588e743830a647b8f7a3a45562645587f8da44308da1113bcfd1b489528b5b80fb071ed267f2640f6b78d87d7ba44439ce1f26f1ce6155838c1c770e27b1bd26073839c4a95ba2caa13243c5c0f93f96dee1f52e434f93dc3dcfe438df0745a4ce715246cfe4fc869ce7ca4424d119fa36990489dd32a945adccb251ce10e73a2d3224562087388aa30a2d2622c45aadee22c43a4422d264c90e717c8244f63f8917c88b28e2f2507b9f8a9264ca30890985131186821e2e457ea5626b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Clash (0x11001800884000000000000000000000, 0x43857f140000000000000000000000) :=
  check 8 8 15 0x6f0914ca828b0939284363f2545a1eab045d3a48c9526113a1a641331398a3afd23a474e2368238ee399b4889c522051479e4710772892654c9343a441e4a6368e21c522992a8146523190e930de2a82eca5174eaa47904127a5d948499b62e4fc7f43a444fe6227f432a8379b5220de5d036c74e24d0ee9d8f8219c47749a64cb2545c0c8a90d043cbe831589a062270d4c81dcf69123cab10d59a641227b02a90d228b2768e22d561528723c7f15b9f92102450e439faa68e8b4cc4c21cfe02ea1cff3f4582228e9fe7e8b4cc0e4aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Clash (0x11001800804000000000000000000000, 0x43857f1c0000000000000000000000) :=
  check 9 9 17 0x6f4ac1dfaaf24a50c48a3afd8baec3d84962e71518fe45c4c0b67f2ec0eb2b4ec9e4a4591d12b1727e49e2e4fc9d0cb398e88724f1748943257ec0c2a8a91224ae3a4aa2e1271d41e4afd458938934a849c9626af024d3b253588ba3a88bf517035984aa4a5547486a4a07192c5d077ea4c8383dbf64a548a93f52ab311d444ea4a8444867111737bf64b035d844e87251530d089a3f558e92a25ab347c3fc9e4b1175a6413b2512efb49895029a0e7192a75661d60973a9c64a7d04a9267192a2afb518e704962e932553a0ea7d5191708f94dfe49946889d517037e80d71722241dfa8e9d51703045bee2a0eb3ed2e7d12575a068b3aa8d529f08ba2c87a4d761765183ba2487cc4dd45c749523b1527e2ec8b49c962612b15012b2f8ac7d161d49992c45d6095ac923157d8951329104cb752a8a849a8c9d3de4b130265232588bac3781c53a7324526fb93849c3c0ef2f4983aa4e1e11e9328dfebb1260de934e82553b17519328786ec4497c3d2528c7f9119fa1f1f0ee12add1d67e2561e97a4d1626425e6d37c941de4a4ac5c494da4a99c0959cc5d2623f157f86f24c1ccf647bfe96141a5a5eff87a2d77137eaac45cfb8a9030ab7bace4a2543b89155859bdc3eca2559cd27254e83ad669f24cc61f6870954c88992b0d09592a3a244956ed0e2e2074373aec3e849d224ec949693a958bacc899ee4948ac3e2e25b1749405592c5c4aa667f135d81b62e1ce4b4e9ee2651793c9606454328fa05531d1c3dc5e4f2525a11e63265172a93a957da4cfeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Clash (0x1081800804000000000000000000000, 0x1043857f140000000000000000000000) :=
  check 9 8 15 0x89c342cd2238c95150a32be4e951258c83ae2a8b54a7c09192c9e1aab095aee0e28c41d2610745a4e2e54aedfa119838da4ea4c4c516b716e0fa8b28d3efd81892c0c40e4b0d2a424d76093a267992c35d60714993f253f607451465d838a4a89c651612575a2c4363681a8d3e7d8883ad3f2b13349c5c13f2551892adca989c342a4e211399a243887192a26eb5b90e1d67151976176a11465d91638a2527038e9d445cfe24d112221bd7608b9897c1f6526d499fc2456727166028ca4da9145ade062a41127f2a6aa0bb2f9d6621d698a2c438b745926b38983ad167f0b74585ba2d265d9b64b038e88b041d16a911749a5656bb11d0579ee4a13994c960e9312b1195acc2f824d3a6b5991b4949284fc6e620db2548ca448c4411b2fd6eaa10e7792c751623a256228b41cb31fc445072184dd66531fd164aa4c8e88e99566449bd77037e88bacc9340c40e4e24eeb40d6f2505bbad661dc24cb381add27928eb2361fdd644adca989c74950b39292a49c2de4ab375a362cc2edd659c9493a5606152870b775a0693ace271186a6406b8ba0e6d024d2a7f36aee0621c8b82aa4c3b90e91216322225b5bc0d665582ee33078a8eb22f1904a933515d9fc1270359ade1ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Clash (0x1001800804000000000000000000000, 0x104b857f140000000000000000000000) :=
  check 9 8 15 0x2068f1d63ada69f044c36262428f03da3e424955286c1da60c70f24a1334fb752521e0f211520a992cfe268dc35d61c49f09fa2bac4953f0d3f444c44e661e4a992bae7f1d81a2c20677699d605f4fa141961a8aa4566b1038c0cd345a0e435d60fd59a443ad66a9044cee457e90321e3a113434871d75a0e6ea2cca08e9560669a2444d0d8ebacdd3a8599a73b13b27e0623a71086c4d03228a98e995666ea2cab0915993e103a2a2cb327e4221c40c9f21a2cd35482ccae914761a6ebae4a99094c6d0f0dd46cea87c762e089c74dd8b8fb4f9d63211b94a540bb94cc5113752a9923a027e93298dbd62a46dba236dd4cc5dfa3d41d63b1311d11d3ab748589c5c0f64ce23151eb1d45883bd53207b459373748a9ba9f2a62213edd8e9d44f907126dd45a662ed311b6992908fbd5331d22226498a26758ea2517035b840e2e7dc641771749825e427dc54dd4f84f926dd81b4d62ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Clash (0x1006800804000000000000000000000, 0x42957f140000000000000000000000) :=
  check 9 8 16 0x9f156529c29103e60687378f91f2b73a49f45aa41c4e14cabc15f113790215e75081a08f64fc45171508bc3e3240c2227b87a0643df3194588903db84e26113343c8a5283da2cda9908b3ac552e3e4222e13f62e8921e8ba6422ef388870a24998798412b11449322071714a7aa663249492c3d173d4f970c7c226227ec555e9305b93efd3c84588b54bfc2dd0e459270f4087eabc1fa57ca4ea47c46dfe87ca64b3124440e3e15f179493ef54c872c3c92898c94a093192923274589957826662489c440844d050e4c916a981a1f1f7ca742adca2442661e7aadd3a1e40f26399c3d1340c3982a94a633c9261ea79295211b64a48c644a44a64a267297ac6d197f849c961ee10751fe75bd46d2463203d92659bfe4a2672d24e2677266f570a652eb120621f291ca7ac4632252a57e824dfb0f7080798cc4d6240a3c368395f26d4089d58a4c049a961f29446327e8266b14b832ca5270f70984a99282a4e18fc9424af93865efd058a3caa48836a4ca98e925092a750e495271f7cc0cde07e9d4e5aea4a24b2124429a4caf9fbe41f2e10ea70a4a7b4991313b899dd1124d0f0f0449548a2243ac6432aa63a23f2143c91048cfe86933f41fa4893686877cc0d161e452a3b030f208b87a4d024882ccf257c3c40c0d4a11199a3c4494a932229158c641128b81aa4488f615e446669387a26e102be52450c2915288b43c4490ea505795cb2448f69370bf62ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Clash (0x1014800804000000000000000000000, 0x42b57f140000000000000000000000) :=
  check 9 8 17 0xa501dd17174c842842a55171710aa95b884aa48b109444b645a153ed32ac185e606184888a551621e8b908494da8b425f31351892830a54b38bbcd5e4441ecff170f61ed2a0f7214ad17073fda60997c93e99bcc8b14120ef945c7b1113e4f6b379abc22279c860e4f9fe09f458dc3d87b4a87b45c1cf38bb4e3e93048516ab0448ea9f45a1212a99a2d259095224c495268b425f3135180ff2b84a4c15299294ee7a926ff2ad660484e31392a7d073fda61214a93f071218c849a5c3da45660a338c4df24095325049be52e12657c960e7fa65e6f720e1327b7c84cc4d1b5983dc1cb309284cc94ee8ca4566ff69ac4044bf5268b8b884c94a55995214aab45c8b90912548c5d0e5581dd0e48c94495231752c7c4882c4919f81d67e710712aa44ee4094e4a0205234792cfc10265928eb431ed168483aa2c2464b3b0de22cf71f8ba4df2222871f29308d89357d4e5611140a4ca599c5e1e12901c491ab94cee59902458369dc45a04a32c4919dbe64b13092cadf30900771b48149cee4b137caadeebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Clash (0x3004800804000000000000000000000, 0x43b57f140000000000000000000000) :=
  check 8 8 16 0xfd222a524c24e5288ac494a221ef292c54b211110a58ca4d63030a5048b4c9d5894b19818911e4a507f4880f3039dc652eb15991908cac527032ac46676972bdf21f2b754827452b4e32b10b7408f752824d229758accc3250933a966156f77c893579520eb21093819fa88cac7b20e88adc1e4224f29f99a95a66f0fe103499fc8dadd627c848912935795209388cac7b088a04fe4fadc4f89f49a94889150fe95499114fa06b169c5c25df26995210e973ad663e4b38880b13c9ac7f25a5c9f0f74b90e58ace0607c9ee327ea5c48aa40cab3989229d04ec0d2e1632548b4cee1ee7b0914eacd5e24a7f043c74da16319358819fa771fa65598819b4fd11f81c74a5245f23da5c07b4a9fc918b88e9b458a3a7f274a524606d30614a89159abd2699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Clash (0x1004800804000000000000000000000, 0x243b57f140000000000000000000000) :=
  check 9 9 16 0x3f62e1d244a4c49b95178396210790c55d6d307ac650227c4fc5d321fa95519ca0998ba740f539a053ab31162231509f94a74264888369d5024ca2c6e938b827c1b5169394a05cad35b8394f6d32ac0897eccd4622e7b69a4c5191d699caf75280ab254b9ee45d560f5409cd0306b0ab2b46e4a9759c643d93e1331f092c7cd6933dc9f8183da7c94a5c1234b358f693728772044b9ac910266a66b3bc6c07730c9499489ed66d358bfc132b187887a6455c25ee09383c5c43e2eb1088a2c52bf60eab5d808c96ca992a04a6093328ea712a5169f099245263dca304cc963eb73953a22e4ca749758acc3dd161c4fd2dc0ea710754c912fd07192ade3e8b24a117078cbdd3a02fa2d0938a4c0e29d928fd12a8924d171f23e49bdd46ab112488598ee8710e93928439e49f9fc12689a3c642728957bf62e0733dcab1900a71f49cfcff17588254a5409231f28c4862e48a4c888713de4a8bc645287529512fd55aee260af8b93b7ba4ca324a1fc2452643d0d078baec2a63a24c2a60e7ea2e2e28c95c641172551aa5ee9f01233d4bc963245c09348a5e4b191fd6624424a729fe87175dac606f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Clash (0x20001010800a04002000000000000000000, 0x42d57f140000000000000000000000) :=
  check 9 8 20 0x3edf294c74117214c850e3f177cbf43ed1722df2909b60f616d130d888299173da2c22cf68bb6c36d322874743d1f45a2ef97e9d450c389ed1627f191c43d87b36a65b60a68f73d21c8f36a6421cda3d8f73ba44710de091a3a2f3912221c7b4c9f73f0eef736ac5f21ee994641f5feb1132f90997ea121dc717cd0c0fa57488e22443fcda7b9fa574c9ed661626d07bace568bca4155b647412d2e2f9ed163dc7bd0c1bcda3f5167b9ed669907f1166d08b36a04fd0fe155167ba84720a123e7e7b9b4914c83fd3b369fa99205212467a50c1b6aef79483fa840aa7b4c9b49158be5093283db6c3dc646d87b25d169904c9b5fa0a13694c0bf2136a667e146771b4ff7b9430e27b45be4eb251517e83d8ea0ea4b4ccfcf728e4a7d8b10389b4919f87ba44de1223894dfa7da1af93b87b043929fa6121a7e9f2776d86f25a7b1622567b7fbdc7bbe41853244c342b8f61ff574c8997cbf566a50185325925a916da1a27e915988fbe4489ed161666d2048b2c40ae7b5991f869029905890248d1c10c8736a6448a2e7ef99283f6a3390b37e9468fcb42049894323c7b9ca3e1f31f929b43d8da5991e7f188245f2771fd173f8b8f912d9ca231784c142cdfe0ff9c9b62e1173fe726d7d8408ff368fe53102a3a981fef794c94113059fc5c9fc24f628efb42498a4294c5c0db173eeca295422621ee3e94c5c1b471a5bec8fc25033903fcbf2b3dc4e4da51974e22767107b45c7d0940c95f210e493e42ccde22e2ce4a82ce492be4daa12129988f7da2562e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Clash (0x20001010800a04000000000000000000000, 0x42d57f140002000000000000000000) :=
  check 9 7 15 0x2a50e58b94b310e4488959a94414a54896254b6c1f2e5408116f95587143c946d8fe4248b43c15221f3550892ce2efd0db9e884cf4fd7cc14505f27b9b63ac95320ff1725b052640de877c843acc8136d33255288b9ec7f1b68ba1c14ab33d917439055592d6da4443a5cb71f1321169921d121334cb6d2e45d0d132db0996da5ca913f4383fd225f1c532b39281167b9fc5c2462edb1321131742522b382837a3c25d124095245a1c484a33daadca34c16d130d0185031744b947f9174384cbfc1127f69c5cf6b352c4423d6225c910245f3254b9121ca898ba94f6089548da3da3c23ef992a0a3da443e5623ed22a50ae11e84a3e4b091599ee7f17438f90599f34143c1445cb21ca893e5628f24a9713344a2e1f50e232614ba95b603db94a53e54689072be50228d128f22d56770779290584909729161628f1fca52cc1f5321a6729fd4a7b8b88b0f644acc0eafd92be4122b33da941ed2e47ac5fe4141fe8b38845bfc48a94da04d36d5d03250ff4783693439408fa162fb4cc6f12f999470944b95560973aa64132fdaa94a22dcb332222460a59a3a295fb1701b5026f264b1479664a44bcbe994b83797c369f2ab1ec194f6378478de4d36837934e29945c95b6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Clash (0x21010800a04000000000000000000000, 0x2000042d57f140000000000000000000000) :=
  check 7 8 14 0x45c934c9d51654a244bd0faabe44b62e84b94a5096c5d1d36bd412eff2ac3d66224d13174581552697d55f20a17f8878ba947c87cca494ce62e7fa1293729c40934095c96ac62e55a5e072ca5267128422d267aa644caa66210e49a2c49962e54b83de2257a054a12d25b0d47509a3a4c9ebfc426860daab5094657cbc9f824d635328e5a50a5257c5df325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Clash (0x9010800a04000000000000000000000, 0x2002042d57f140000000000000000000000) :=
  check 6 6 13 0x1ddf29128e4a059c25f28ec960a0091909bcee51be64b059dcac598a3094accf651a4e4a728a3050c948b04d7a962993dace360245327b45c85a6ff1098281dd2651be4e592892b9636ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Clash (0x81010800a04000000000000000000000, 0x2002842d57f140000000000000000000000) :=
  check 9 9 16 0x1ed2624e2e95a2ca90934890951a42f9088cf4f6518a914958c248b28e6622c4652223f214c9eda60f643c841be6648946a18dacc0f71b4c916152b322e2210f3d9f28b23c9712eb35091908f9ed332d0f68b3e526db0485327544a62265522528f947177c91707b28c8b8bcac1429921e4b1b5983dcac98c3d21092c3d169693149636a1445b6fd1258d9a647c9311f44c5d1647c05927cf5223684f459eca307b88b4c4c829499279ec0d691a4a1e3e264b150c6d6626245d127307b4c848c7c48a84978dacc45c9947e5a936dc144ce2e29451b9e36058ccca38da852139c59845a2493296661267d4254711958970f94388745899d5d264d10e26659a1c9752957499c63e099c244ce128ba3f29499c439e62849097ca04b11667c8972ccf99e87b58a864ae50934cd2e1ee2e1ce875484e5262671146e52712c4a97283da6422e9222ce58896333132022ce6911b49b5343887264f62643da449758c6d6608b99cc44cd0ea525c478f69312624499438246531b3dacdb6f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Clash (0x1010800a04000000000000000000000, 0x200a842d57f140000000000000000000000) :=
  check 9 8 15 0x8dc14fd00af4c9ee3f3f829fa2644490e2427b4cc1452bf4c74321a7e94b3304960b312b96211f9fc150d3f4f608157c150d39511449431f43b9ecb152a4c2249921a8eccdfa21e5a3d8874ccb10de362367b08724cb2122874c913059f84888946d4a771029326444526508614c87ea85227b57acc5060a888fd38895bf4888a4c9422e82e559c266620b433f47281025b72abcf693125a18f61163dd455eb308b59893152b38488b0a59c88728e5a45acdfb338b886952728ab4594c7290d1ca86a254aa38db9c20af90409cc54c4656874cd0d97822e0b2b49810f1b8fd4c92897d26668fc342660a86be55610d52a4b5114aaf24b43088a2d0e731117ea4a496529328c458889ea87399471b0f54396222d2640824e6e75126fd435124354b338b9251252ae5e8b091398994b90e24a738d85f050cbcc69907797aac8745ccc8ca2247e0a86822e5331131294f9a8cadfa5451f2c4087ab90cda47d032908b94c6415f1f3d9629992a4db70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Clash (0x1010800814000000000000000000000, 0x42d57f340000000000000000000000) :=
  check 9 8 15 0x878399de274341c849f2424f93bc943fc839be6610944a14f539844a0f2b0f77cc943e489a492a73c26263dc39a4cf57daac45ce60738bc6d1e1fe7d9cd0f55926db039bfd070ee14992bde272930849c4c1ee3eff39e12b326606d83d1cff7c83e60f473fdca2147b4f92503bcfe4af9016e4ef9a3827e733f9d9fee54362604cbfe429f08f94e4a84932f92547d9250fb99c353e0f71de4b3b11392bedf2937982d90d79cec4381adea871ddfe2ec6d661e70d024d0aff0eb2924894c3cff8cc944991b7fa1e0934b62679a36778691b7aa6490a663e61a8e9fe4ce1e214f54a88510d3950a969dc48933509cc1212465b3d219ec194e6318ee4c9ca24e7790893a7e7b214892da4e26fb6da5c3cc898539fadd2224af34b8294899d98c1dc85379ec2161a9720a868829660e8494a22f0542a4d2a2129520e4a43bc24f69114a1fe6f113174942562f098390925284c9420e593fa55f69314241d261427b24c46e120f71b44df6777fa5dca39427f2536c65091ca254294b7133ee1a890939d8186126d264f624c3d926e50ff24cef217da5d3e16e9503fa963e3dc3591b3d9ddfe19c7f9133d9327716d6e9127ca10774fa5d66d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Clash (0x9010800804000000000000000000000, 0x42d57f350000000000000000000000) :=
  check 9 8 18 0x204fa7b0f55483ea8d4ab3022dea9904452545ced327b90b4c102f93d81ee4aaf25d661218c932b303ba5cf64b546f952bcc4263a8282663af323ad31463da3afb1398e88909587898c76267b7d8494fb9d9eda68b9084a4894940ecbeff459ec1471341c8912583890cc44868692ca440a26267b9dbedca2573324a8b23a08ec26568fc95e6af25d6622c1167192abcff09592b7fa7684a8e4a2521751331204a59394592b7fa772572c4c28e120ef3b0b34849183abc4acfaa392bcdf29308149804f9d96d21899667b3e5120e68909dc6c2263659c466624df69295c446324a5f67b037c4e4af948879c7525044c75f6928829844463a8945c8422ea60ee8b10f22676fb3db9422d0949892c25e6f951aac21499a262609ca4e531341df610b11276e51139d92972a4c2224cc864a12192ced26f31fe1848926636b34b8972431354911049a3c8ca964a79cac829051f7117a9113a8fb498444b27b3cc227113fcf6994b9121f6459d553212cda616c165ea528ee4a984851070977abfca5909f2829d42151602d9854a83cac84be64a0fb297282cc85096990913b7c92995c95e611390cec94b95f69307b889ea1213ba2252567250b21ff1b599f6f5309132570710595a94f93a88b3cc94892c4e56729ec9587aca5f679c1c8490979be526811077a83ccd725256fb22cea72aa44284ac25e6216223fc102938990a8b3edca82a25469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Clash (0x1010800804002000000000000000000, 0x842d57f350000000000000000000000) :=
  check 9 8 16 0x3ee5af307fbd4e28b087c75f6f90f989acc13f33125899fe44de67d219213e41ea59232f338cb5f63fc164c27b45b6c1f2954581fdf236a2c186129592a5a5287ccb4952264952a24f177aa2d097d87ccb46d18496a94950c30979a8c7e8a50f952c949583841e4af923a950753d9127ca4a0f6f5495021fa893e52b177d89fc94fd0953e67f0707cc9502244810f992a95663f4614ac5de61fa081a59861f2522c4087b7aa3a1227b2cc897ec5c24b199f8408c2489ec952962e3f440c961efb6dabc23a7ea8d3e8383ccfb4fc440ea594a8957ac1e420ea8b2547dc752d0958383aa2c9592bf62ed301ee4b1145da622eff12b3d857a627125e4b0f6d87cc9d0f1ce212f993a1e8b21e97156294fa39c9f45813e5322c27ce248b9e4a1cf394962f4b7c895be44484fd5df2e745e1287a8e2643c9388914af5116519a6579c43d4da958b83da2ca5a8c9789a13431f23e47fa8c97899ea84ce41137cd1cff9d89fc5deb257db943d873c9c3dc4d1643c44892c3cf643df28b6d9331fe8b21a0779dbe64a0779dbe4b34c86b99bcd2e1bc22d120e537a24e24087f4abe43e492c367e0f99296d660f93890d3f52a9945e5626445d252a94ab33dbcc3e4a63d8494f62660b3f8b892c450d79b6d5e0f69f07ea256e8b16e3dc5c22e865b89124a1c612973db94132959584bb944162f2b4590d13fa591742656e52b8a5adc9c9fa92c5cf70723a0959fcee1a8b8ad9ed2b4fbcda71f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Clash (0x1010800804000000000000000000000, 0x842d57f350002000000000000000000) :=
  check 8 9 14 0x13277073a947b48872c6c1fd1b4aadc81549052362d8d69f21d2e14a6f12a07b8bbf54af357acc4384fa5f3345a2e0b787a2c9f0e646d0e7c93ee554888acc86bcd5edb044e4275458ff4a84ae0e89a2c4b9167712aaf82841cb6509fc4bcf61ede6af5288b0f61119fc4d0745c5c244f60f74341d16244eeb311309583c5d161178292a4d28566fd08b2ce2608b1ec8a9542c356e18c7b0295fa852d8f6f322c0de425525b8d96e3d82d9fa7b2dd17134fb4cab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Clash (0x1040800814000000000000000000000, 0x43d57f140000000000000000000000) :=
  check 9 9 16 0x166892da4c1ad2688aac24a9381b9c40d2659b6c7c90312240e120daa1048d1cab137dbe5264541231308a9e69b257c90f06d89a428792af9096ce52989cbcc6fb6da5c9d1090f792be449df2245ce8bc0c21e1248821d2e4896e264abed26273092a214a6f44a1317095095899f7094eca549890c4d2524b038bbe40bea14486141c8388941e1252c0d2a10f331f26d11736a9526e75d9fc07336c95f20592dbe5f611192cec1cdfe1fe5721e131b5981ee2e819ccb36d8849250db097c96c2068710392a45f2fb0934ed052d87308584c1636b308f3e4e643d66db4eadc296061d2a5085529230728e091499766f449d317040897a16369f45e265bc260a12952a4495236061509e4f69f2ec1dd17448bb1ed2a4264a24b15425f60735d9f7174160e93045676790c23687b454f32992849cedf682a5c3b889a7c9d0f695378144f33b0794892b2992846cf69125c9516e46d2b0584acdfed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Clash (0x1040800804400000000000000000000, 0x43d57f150000000000000000000000) :=
  check 8 8 16 0xb310569adc8db9c1ed5e1cf3359840ce28cbe4e71133f9f54613e7b698af07f99accfb2ac46636898057489ddfe8bd0df6a30854f8f63ed46d38aa243ec1f66138b6c232f934df63ea8d12044becee59889bed176d8225f68bb6d05939c4226fba18af6dc64d3488910a3739b7331f209138b6d5e3f83b8fe710d7035187b69c5e3e0a3739a66dccc12aaf6d947171122bdb60a33ba44977ca0efb8aa4c146ff2acfa7dbdc7d83c85b498f6a38b8f94b417d127cc45ce11273c0cf96d8fb13148626129a19bc28d439ca0f1f81c5c2250e82883ccd031f228d124ad0e2ee73f90d40c2061a1e41f50e2862e55a2622e711f8188107f37a262609383d1d2f0932ad2f44c4df6f98c80e26344a4c3ea5da6bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Clash (0x11040800804000000000000000000000, 0x43d57f150400000000000000000000) :=
  check 9 8 15 0x2bc11317a19178caec0e29157845cf7434654713012317424e25ba189193a32117988fe4a52584d0c224ab195dc0c4253a117989c439d163eaa54627694c9441e3e890895987d519529d276458449547d8ca4e062069d12594840c864e937da7c7b8849157da2489a052624c89bdd224e8fb089a24fa3ed229313a49c5444626f708f22cf206d49955123ed02bb8caac10f0f42422e5b9895b1fe4a13d414ba4d20b290338a243934bb2510f078fa4516043c7d03091258b8175025394a444388784808e2dd34e331494a49091fe0a8b91783845cfe439764b1f48a2d2603fc5d2781a742130f40887893a2f0338a4a5d08bc9cbb1548a4df6b704bd431f2069f1ecab459f64a44be1f190fb8a84564b139091587c9c22afb44a5c4a5f60f68b11592892cf6327d40abc1762a1f7158c839d043ed1239ca48191611f94d24fb93816d137dca4878c974e291498a1a4420b1f98a7c21e4963f2798a04439254c6261f62a2be1ea911f879f613148a2c10f2598c7e06b74e81564a93089a3c23e4a8737aa519121898929b63254a2d76db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Clash (0x1040800804000000000000000000000, 0x1043d57f150400000000000000000000) :=
  check 9 9 16 0xf55587aa2da681827cdb33122d31cd0349adc2a40f67f84a4e26464b75581273199c257609d84a4c16cbb2865bc9527311460bb51d0d268981b9c40e3e1c55e21eaf10343d171f5482245f9798c40e869392f8790f3e9037a9c417cc61cc4be1e8b0f67d3d4e2af2452611639964499b445a24298de0de45cc512a91ea21e8194c7336add3a08ccc4e21ce8954c0d76db047d3e892ec49d16518226531301173381ca4e2b348976937386f1f49708b99a7cab073aac43e2eaf25d124541cf278a881c5c8aa2c7aa3f279488b9174344845e7f292ce327148a4c16d52bb6d84551210981ca5152ad260579c4b645821e0e5f3fa4d76e71331ea1228b83a4da681adc11671948e98a9191c438abc1170f8faa5120e944aa5195db6d0311057a4c4588b11751c4ca1c0d26712ec0899ecb28b06d81c25027f738e70af73a4c4a63e98a2e24436a049f4e89f1312462b17449c5b6698d3129073ca522b345847e2e40e128122e8490394a45a693081ca52222b29049ace827381ff1b2eacc69cbce794a45168b91706d819a6817482cd170384a756f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Clash (0x1000800804000000000800000000000, 0x47d57f140000000000000000000000) :=
  check 9 9 15 0x12b10f40cf321b6c81a8c1eb2f4ba2c41606207057984150252924916dabc79a0ad30d3548ab1feb740873acc8b097499d473bd53203abf636ab16681b9cf307f43d02156fd3ccb74cc16529d16624db63cc1533b12f87c4512db0db54b9e660d382a7ca90eb5b9ce0d34fcad0d79a06120fd59b9cb734c0812cd5ea52dcfe2569f2dda6f31162941fae714a912064e932a55edb8bc5447425e1a9927c4ad3ed379bdc166a504cacd4afd2a5fe46c222f58d91d95a1aa907b95acc888fd8287fc6c49c3511084c6d113fc15322830d4154b037382069325cea43d0352ccc39e8a5282468eff4cd037aa645091b8e857a254a48a0a39c9691b8690d3d4c34110346c36c3c8e295132903dace37054cbf4455161028b4383fe22f54caa5b6bb10513a256f34152715699562ecf30b725de6d30b7759565d91722e22b4949bcd0569a061a1d6b71d69721210a25e568ac25e67ba2ed34f88cbccb71d6042c665709799fe970f57f96e093849fcb7799ce9d0e78caec82b4d660455e7194983bbd53297099879febb2ddb6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Clash (0x800000001000800804000000000004000000000, 0x47d57f140000000000800000000000) :=
  check 8 8 14 0x97549671d082bcd023cd66a51e60fd49a24a5819523f41faaf4991d5da64a559b9c408e7599a6b1117699d621eeb34d6623ed30e7829ea9d3ac415d6499a6b181adc3a94a222f558858a648b102af3187aaec88a644b848965eab12951506158a2a2655e43c4fceb4cbd4a545576638c85d9d44582cdfe6f1128b8e9ea812229954808b87c755282a243adea8a845a0439a25153acb382a756e3d412697126bb99a2f1d22a4e9770515e09794bd5054e9055da65fadb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Clash (0x800000001000800804000000000000000000000, 0x47d57f140000000000804000000000) :=
  check 9 9 16 0x1fabb0b34c8d30a334cea59c354a09769a7d3a16699122a50b3529fc27d2e4354ad349bcc13eb328d3a15eb31fc59c0d26103414da4156699454206060f6fd59a9576e70d38a81670536c0cd320aeb4eadc264c60aa9923e8ac655e2641ce9945966fd099bf50e3d502598f54caa481881a2e0a11d39c5ce78a899a2dd659add3a29452a049114a445297a96675a645292912e43a94194f6b33ad32fd073c56220439f61f1d408f54caa576db0f36983faed4a40c1ecd386bcdd60294b68579b4c9d4f89d09931a5c0754c9652e0eb4792f330977aa65771909975addb61ce55176474ab1909d818f779a2e7f20a4153ab71178a9172660a591152a8f320a9d25cfe4143acfe9d5b9766534d66b10d35b83f532db22ea316e8b206265b648abc79b4c45db669c5526166931033ae0ab727c16f0328cda13282c0d66e70aa207175b9521cf03054c3cd6973ac82acd32db4e84453ef37b859bf45496613143a6494a2282acc2ce1a82a9606e71113f526166ff40cde514a51fe81bd488aa42952639d0efd4cb6d7614b0510945e0ab31e64440633abd5b659a65094b8b308f75bcd3a2cc59a06e708895666db5dc642070584859c0c2ce0a6dbad3ab711707b3ad0252c350379b4d623b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Clash (0x1000800804000000000000000000000, 0x80000000047d57f140000000000800000000000) :=
  check 9 9 15 0xdb1035b8fef534c4f8b7739b62746da85fa22edb2ac39cda817a9d436d7634c36ca93aaecf77a8db2dc3ad6e6d9ec08569a05269f045aa4a33a8a91fcb740b9e2b1102de1e8b4e91b2570936c7e96e69c5e2a157095dc141ceaf34e2e1fa69c5c69a85261fae73fd76a510d73a2e45d667992f07aca60645db69d5b89104fa162e45c5290a9314a9186bcc2cd0384a0e237078bc15a6b102de2a7f7981eabb7fa0aab2dd160a569bcc20b1f698f54153ab70bb7e894bf5265b94ae7049adc2126d49b4e0ab1818f343cff0bb73bf479c5439e1214b41426064562f051ce799fe4a5fa0e72dd031d8a855c6d0f0b7738b758c0e0b3d10373815f1d73a65fa3f9a72b1a64a4bb828b77f9cef5598f707ac1d7659b9c34e3e45e2ab754888a64a523ab11622c53245a062655e630a15d88ba4e0a48457859c5d3b2941487aed32fd16223f0f0b139a3c3d44163e3adea73408489eb034ca2d3ab722222c2ed1e225171d3d502176f54caa5b61e614adb8b8eb0a159bcc3f62edb3d88108b49976b32a4db73c546d8db3fd021d6b72ac5db6e22127175288da2edb0db3ad3ab758bd4528b33ad6e5d840d173f93ab769887adc2cd6f0936c455fa5b9a71748828e2ee71d6b736c8b3f542166eb1034992e45d66d358c16924d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Clash (0x1010a00214000000000000000000000, 0x42857f940000000000000000000000) :=
  check 8 8 15 0x3ed13091365ce89c6c4996e25c8d2449b91873c8e121271709b24c9773c8db3250b78e899a294a22717829456e84bc4c89c340a18fc5e8add08f9bd265b9138b88991b8fd2613053bc0c09733d263e37486c6e0642423e9192c1404cc14af3f92a12f709a6ec0cf61fc1223fc16464154a7b11f829ba13989c1446b74df038b81dd220cf2384c948b842687472963f0573812137c7c9b1b0166928d3789b25c7b508164de8d73c95feb310950884a849d0a19290389a64f603da5e724999444c7fc95034850536884c94fb44d2e99294fe2524da943fd03379ceb303f9846f3d83fe4a899fd2e22625c7f92bfd05599643b8819bc7f39d664bc24226971ee5a2cc59b9e4a99468425427f25c24e128b9f64d07fa84938497c424995992e2650955c4d12e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Clash (0x9010a00204000000000000000000000, 0x42857f950000000000000000000000) :=
  check 7 8 13 0x1331100f6679da664a1ec3da65eaff0264da3d9364a25e89528889ff3b7aaac8f9fe9308146882a04f68881327b235ea8b445fe4847d88fc16128d242369bb1d49c0c40dea23423d1af57f81327dcfdeb114241b63a46c9526a914a4c847d16a5235feb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Clash (0x401010a00204000000000000000000000, 0x842857f950000000000000000000000) :=
  check 8 9 14 0x1ed265913b13242a7047c4cf62871f59c249e8930ab204f71f0ee9724ab30a7819673d12e1fd661feb39ece4b20979ec0c8dace129115e242a5598ff16e2965f1f39d161114996f0339cb3848121819be87311ce166ff88a5e7ec7e2e1ce932420e752cbe3e8b05bc0ce78fc24be23eb7096a3eb781a2c3facc111409bc0fe5b409ed4a1dc369fa9d2956f172068b9ca55c262616e4e8b71705b8bb940b68d8b8755bc0c296560ff318b87f1fa8b0fee52de3ee753a2490823cf6911b447cfe1ce811b4dea58182631f90bfc22c9a27a889b5ceb3928a506f44c0c8183fb9e3ee55384e92252822dfa6f59c5c4951624a6d2456622e7f72c440fd459bc7f0ff598fe7b8b91d5bc0e2699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Clash (0x20001010a00204000000000000000000000, 0x40842857f950000000000000000000000) :=
  check 8 7 15 0x3fc7b0a13dadc365165490304ba2eaafd2a5321b254c34a10d92a4a250a25230a18bb756e750d94b91a488244f7171fe1ff173d92e9901c622d9869feab1224c848c35b21b2913d9bab7459171b29901dcde6d2449947916b754837c243dc5c03f3da44a12c952ff22e485fe9959c940a18b8ff98a42892641fa7f8bb741ecff0d4091f284d913208fc0c6b33d8db250bf407f37c0ca18b96edd4351604d45c5c24b1b3fbfc1121fa89204a18f932670fd448ca8c9fe2e253257f9ed66a504c913175283fc2421b114bd13174684cd420de8b52cbc2ce6628452622894a4993fa35fe2128f14245d127f119086c7cfe898ba94a88444ff178186d50a64f612f99a244ce5f0906f449320cf3350bfd56e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Clash (0x1010a00204000000000000000000000, 0x2040842857f950000000000000000000000) :=
  check 9 9 17 0x22c978fb94548978d91b4b4459cb09136a98f84963e8b6cc341bb293788b5bbec22caa93f92a6f11045d4e3e0fa9992b9dcaff08f539ca26f0d5b85b81fc9a8d59c948fc0c13ab78fb95fe5587511b7e94e990fd4450244c352524a1033d9024593495c9532b309d29d0203fc6dff2529d32e57380a5459363ee50a5376222055e14a6f6c8e57f85b2bd6efb11b7e917232a742414b4b8fa2e1a23e6d5142ad129192f09125559114591b4bbfdcae7979ac28f1b7a8fd8b8205bb17045b762e6c9ed4a47450e8e8fd0447dbb174982262e4cabc475324dd1f296828b9756e11244488a4caf6e836a2db31723a978579d51222e6f4bcaf52888a2ca96eaddf611b72a94ab097cce3e047aa4db3f25cb32964b1108b9ee3f03364a08d906f4ca2c972240b33fa6caf1b5291e5588b236d95b91b1036c83654b39445258fa2c92b9413532b33dbd42ce3e0b326a2d321266d2cd520458f689529331f2222664a937291f4949292588b942648952acc23e91365164c8998dc0dea5d02ce37254c8e5528396671f072a64a92ce67258883da66066c845adc264fe45d4d41089265258f9b27b7a9adff21 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Clash (0x5011800204000000000000000000000, 0x42877f940000000000000000000000) :=
  check 8 7 15 0x40e2f31153232cc818779edfe97246237178183ea2c30c6dfea5044aa6461de8d9be06b709dc3cff459deab03be3a43e4a754981ed16771f43da467fa5d4a22c4ae3a2bc8b3da4ce205baad170f117032931b4488915f1d044a4cffa0a5c2770f3fd16ab4c9748188b7f87fa2cb38da4a0993dce4264898bc6d4a46d6e559ac91a667d8ff052a362e5582ae43337fc6c5588d8b92e86bed1607799853c76470f3ec22e5129e468d54966246b307fa5e728b46e0687123548295fb1748c46c6e062368d7f840d2e8d94aff2addea305f8d91b11b9186f90a52a525c8b91b90a3a4d8187d2645b9ff3f0ff99a5c45e1e5b9fea577846e924c87d77c0d66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Clash (0x4000021011800204000000000000000000000, 0x442877f940000000000000000000000) :=
  check 8 8 14 0xab48c2ae2209332a2c09332a2e27318ba465708f559361566b439172f028526559de7eb11562228b12f91ac61a2adde9722644d0e09337c5cab06f8ba66421626d242508df174bc25e5d45aaddea513f1319fcbd0e1573f832a1d1e0ef299c5174749824d23369541bcdaa55592f1df330a943833c4d273f09fc4d264bd5643cc61a16293037aa50e146a9499d44986543843d1c9345a641fc6f23d324850e27e871de132652867e37c4c1967eb1499b4438ef22690893439bd320c64fd266d24562127130b6b150a962ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Clash (0x4000001011800204000000000000000000000, 0x2442877f940000000000000000000000) :=
  check 9 8 18 0xb30a38d80ca9125c9358cfe4624d161220993e99d6251c8d670d14b122a712e999183d84c99d6257947238bbe428e96968f90b71666f39d62559471b86a22ef09307b4988b9b56e65a58b712d4888b4c9266d5583d84996e3b4b08ea3e8e979bc05f9fa2ce2ab9882dc879fa44930b61b50ea99181be4649ac4ab12655bbc09f114395649a2d2e2440678f994f64ba6445cde32a1c1bc2c6a6653f83d9bdde9359837a3f4b25e4be630d25ea9024cb650a943d9be2eb37e80ee6f3da440de779ca4c47d321667737a1c8ba764ed1790837adcab0ee59bf6ae1dc294da9909ea663e37a1cef0ee93b199c4880ee913da940fe652ad22b70e2142a5369523a8ee1dc25cf63f9b56293298715384781265bd86965523f23438715085892c48d0e3d99d2e14a7b559b5333f08752823e7e99245332a56e1ec1ecfe93077d7c76096992462e548a949ade960fe9350897a1c7b0b350922a50a5c5ca98fadc8ba4cde14a8728e934b843a4c3688748932b708736a95568b7cc4c25e6d5ba2e2271d498a8c4c25c9124e7e26e36b19188705bcce5e4be270d0a53292e16f1ba192689c851645c232b79fc4c49873a4c1ed224cade7e39d2e1271739d4ab177821e232309309fc44b6872a9b5530f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Clash (0x1011800204000000000000000000000, 0x400000442877f940000000000000000000000) :=
  check 9 8 19 0x47d5277cf454889adc931744d8da872c43bd219ece51b81843a2650a2c21e0689a6421e272f7c99446e424842667e8b91b315482de275577811b989de8b909635b00de8b88a4c37adeaa46e631381877a4c24eaa9945c89cbdf27509923a08753aa6470347c29d12fb3be221332313729d12fb266ef9784cc3dc4d2e13345952992260e243955331d4b5f214f23246fb1f6efa2cbcca2648d09745e267b0a3a2d1789828e58d667f134ddf68739c21e662627ca1e266f0a97dc8c4490f04f449be2691adc1167b08744a628d39c96089cbd0f3139cde1168f26c0d689cc4de995bc6c73873a2c5b9272121ca338843897966461472f44aa66e17446d1aa37781ed1b3f08797a5c030cbcf6974584bcbdf75589c44eb0d294436622068759886a5c3e48b2a4de26f317fa647cadc24d2e5b81c5273304bccd16997c9671326221b311b6068b881b9d6604b9151d9992d539c48190309799c4d1659a65f287329461c44760624d521ec932de1b13126a312f7d88724e267388ec4e069701ece28b898931170354a8a86cc425f0f3fd0328eaa093458a926624c9743a2c9998d5422c87a4eab1d89be4ea1f68716e21cde7dc4c4d91747c7f8db31446270308bc7ca37383d8a31ecfe149379ee3f1789acc87881c7d0e5188b116a12644580d75d36a1d32509673189be54afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Clash (0x9012800204000000000000000000000, 0x42977f940000000000000000000000) :=
  check 9 8 15 0x1531111981850c6622e509712d9da3b032ce360ab25e36a31deb388bd41eb1143ce607529c3d2623a49232284897a9196e9b44648da25ea3e5bb2181850e3e3d6424892111af5394e22348ca3ef925a54c75bb03a7a2c1671b9591b0ab888a15991a0813697df33d8f9050af9b8e31f04de8a6d889f3197293112f211194dcf658c8c1ee421863206f389ec8d2c636ff1398dc142473924697284f60b32cd151b117aa644b82d85b46ace3e1434506140c65290a9479420d655cbd326d25ea39182344867e7ca4e5719236b34443e5562940f74f7aa5e3688a8dfe08d5983d1dea33da041ee42518da11a9e9254339091a3ca511e93ab8379de425188fa473d28d42f90757c86525c932844f63ef9444da222a69ecb390a660a13194a3a4151b4b129889424a4fa4c8870e68d54c8c105a6a4ca19580fa77a4984a991a8e1f2507b0b6f98f83dc7e2211a122992f8ea54bd52502655f21444c292c164608d7fbd44b89797892cbe4711518409ec489298fa42f909091e3f05054dff219b8818e85b2443d9028f1bc3dabe463e440c74ff48e3f39046cfdca91c4606a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Clash (0x1812800204000000000000000000000, 0x842977f940000000000000000000000) :=
  check 9 8 17 0x9488b4ce32549134508b889d402dcab334594f13aabe42842be569328e5223a612a711057d4d26899ee7e126999463b07b49943134b81626d49917295291b09ec6449a8447aacdb3f03dca4e2588932c542971138f92e1472926526a51262840ab5796a4cde24d2eb37f8a324251a4c4f6ae16cab25c1171f25a7a6d9f8152659ea4c9fc7e421664ba344b8de930a13795249849bfd2e8b99c4df32504ece51b948b746e3a4cc548f649ca52111b2de671d45a2211945cce2e11347ca48e8389b481196529311e4591aa945e4a0933accc273338f852a452650a2c156939f893126673789311f3792f330a98f9272145c949cc3df2dd23247d172cd122bc1171f7c92e4ccbd453292f14588a2422ceef93a8970b14b82c5273b445669911f23e932c66696be64a22c912349709145be419c974c962931258f8894692eaf52c3426e8947c1134d4692f338d849aa422e368ba24142dd2ccae22eb73dca41265b1ccf614f295151245ca76e81b532489ec9359c7e22024d4b252ce8e8fc64598a1588b38f84b51a59a5c8b99c6c3d8b38fc45fef504850f92a04919f8914b83e92293235660b340c95170b3408da4f4b34896672113a1a2c2ad2657913127218f91f50c9409d90c7d02a77c91304999c8b244af8fa3a89d0c2bc2dcc24595e4e9231fa194689a9c1ee428e8b388c5d1212317048c467b2b43c44df225c16713a89ec4f626f9368459b61f25089399f3210b34fe7a3e65a156f5909218889fd0c9344c1be42b306d90966f992c7d3305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Clash (0x85012800204000000000000000000000, 0x8c2977f940000000000000000000000) :=
  check 7 8 16 0x1629708f2b91a58c64468897ec5c9f84b4e28d12546acd2e55c6c14afd4b96222496ace2e9284395c0714b9562ccdf31a4a720ea972964a8d14655a5ab18d83795c46c185cab31d4b2548b3152a3395128d88ccc1b4b34994a04bc84b3499be8224429e06972242ca84f6559191431b22563290a772846cde7b1128d988394be9321ca7266ab5284cd1b2f84ca1c93929bd671f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Clash (0x81052800204000000000000000000000, 0xcc2977f940000000000000000000000) :=
  check 8 8 14 0x2a5028b1f21ec4be66f9899666f0b3a28f9496668d07b948599be264b897ca64a8f82ce925496415646cce928926c44468a506f4394ef98f8b11ec8d131998da6f8992e2535728e364ce2303099cc62e0f937c0e3e22e8f89846ccc06f44a366636c4c59c7e221668d07b889bcab25c949522644ed3254be48d2c4de102f923556252671ed2f1392a4c22e2604caae6651c6c4593254c4c47e73179689cc5e0a11ab32268906f59c7e2224c8d1ecf90f61f26d0937ccce273d0b3398f636ac64aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Clash (0x81012800204000000000000000000000, 0xcc6977f940000000000000000000000) :=
  check 9 8 17 0x10e8d87b21cde55a64236875994a7ca3452833a9457ccef999a2c22c993d85196443acd1a5588703dcbe7a994bc4423e7b4ccb14c88c9b461598b13e5560f6610f6992c52e1664bac51a25cb31534508b4b9673306f2b92e589b41ed164c8369197ca64264dea99e82662739464c20c236a6563212530f3284692e7b089cf676117134bbe4ea4a5193e47ca6412e6d3dac54a9308f0da972a6268ba1e25c2c6ae9323449899398de8f2a88cd1d1f097a49f254ccc2c4fa3d889cf51e6d06d4792ea39681cd56990a9899468f0f658a5e3612f5346d1312d97846c4e373309399c3d16a101173d89a24ea0a57cc851b1320de87205f23d921132974c4998972ab3390be4ea2673152c4e062cd310b23e53246c944ae1e8b8993e62604ccf48d378994bc4d0f929944b8892a51a2630f06f909219989792c4df2752664ae2e87845d1e26a5498469646d046c5e568d845be626651f244e5a8ba362a4f94e9d41f52e3d916a516623c4be672d89a1e21f313e4a54581d4b349264a98dc9542fd08b234933d8a359896a373d47d222349150824d1a55a041b64aa111b5091353cf67204ec0cde4d1169311a8fc5c486068fa9d12236a12cc286269709781d041432b88a06496262366509d59a066f8f9ec166fd26a353305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Clash (0x241012800204000000000000000000000, 0x88c2977f940000000000000000000000) :=
  check 7 7 13 0x4e9bb4190a2222c46b762e4751711d989ba7c9941bb1b45d1a8e9d46e846a2453aa63aa0a2ef5a79bc1f66e4b890c3423505a0cc489be5172c87acecad92998cdd173e4de11346e826f29c11a6ba0c5dba8f10d296767a846c6d0d2369929e8e0b744c851b046cc6761ee22992528891aa79b88d02dcdf294492d6ebd62eaf05bcce76153331414ce77138ea2e296530f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Clash (0x201012800204000000000000000000000, 0xc8c2977f940000000000000000000000) :=
  check 9 9 18 0x8721e894e857c34f548d0444e7e4361e5487737a2c1134395e4791444e0af92c4ca0f544d04f937a641c50e3d8810f66f47a9c2521bb174a50f37072be5338c8f9116dd29cb18ea0a970e58c8116936ecce3a82a525f9f84b849c85eb2908b6ec5c466762661ed16dd29e3a8bd3cde07b8ba2731252234f98ca26e525211a3dcde2e90bd40e5a0ca66e0cf318b9bc22ee589837a24974a5eab11ea0b71d5391613b218bb751e07b37cc4910919486ea451b1947482825e826f7a82a63a936ec855e23a8b16c932c4233179b88cc5ca72d9ec90a528e88b0af908b72c652f507b4ec14de1199bc5d0514e29cb694c767e890a724cb60e594a43177a890a260aa5011649d94ea6f9989993a755384b52244d334105b48a42a78280bf4137a4c224b6a722d3372be422e8258823517458c8811b453a671907aa348924cde40aa63a06f4589d539d448a95f2dd8fd0c53845e322c422caa58c652250d145888b9ec8d2c6321228b7ca95ba23a90a9c1651a0a5a8a366e2654f171172467e87c4e0a0519ecb3171179892927f1747a671324614f4594a5b1f24614e9bc5cf614b1746a7b197288d11f49a664e9bc4391aa706ec7cde4cd294ba2c14a6d4591aa101ee6eaf2764211b478c81be83298fa444ce4208d43d1e462352d8fa65eb3909147e0a1c44f5ca7ac8d1d1ca5485f44cef413e88f1bc949ec2968e4163f2123e914592314a235ea7282c51e57d1d3d9190d82cdc869cb134c8396533108736824562dd2351e0f7375792937bd62f1b04c9174f8681bd4f190973884cc8c89538224df4f14eaf9bc3427b1908b8ea26cadd3a90d8289f95e9722645c91a7f19949ec13389964a9a8848cdf3344a35cb11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Clash (0x8001012800204000000000000000000000, 0x288c2977f940000000000000000000000) :=
  check 9 7 15 0x4c526fd474dd12b25f317e849c4cdd8e9170f94c6768bbf61a750dd4ac24d33317e8499628911349a661aa51238b89bc6e1a24e270507d3d9ba499135087d2849724d62284408db05043a96471723a0da818294a939c88d07b82a4c49abd114c8dd06f1acaa8d28d1154c94588971baa54963622e9295475295164e83acc47cc4c5288e9d47ca9626fd0f998a3a5191b8cb74296364585193a75294e246c45be6270d9d8186a2550f93aa74294916e89905f38a2c3ba75fa2a64a5328d2623aa29d425cfa1273f8c8934c851c8d53258884bcbc46e268c9d54513212f11498475265f54c942652e4ee6224d1b22d4a1528b7cbf4037a34f92a94c9d49946494a545b7543332320de7525f195095e498459d43aa8493898b111e4b9631b0979fc448b0f65287b23caa328ab153389ed1345a4c295260ea8f11e932aa7e25e3614a7706d3294a9345a842a6460f6590f6812a526af9287ca941d4be22d4b310499c51624d5e1474998c95fa14689089a294a1d53a51a4c14b394452691c5c14aa124e660e67724e3211b9d9dca189a2c2c4814790e2c62e45845a85521b4b1204a91526549c95bb29024cda89266a98883e51d9ca23336ea1a07789d060a10f29264416920b236d4e520579eea7054ca4c888933691a0ca8b043d463a8d6eaa64b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Clash (0x1012800204000000000000000000000, 0x8288c2977f940000000000000000000000) :=
  check 9 11 16 0x24c49b74246b7948488b75091f439f9298d9ec23e7b4ccb25486f122af599ba2a21bd1f29e8a5b44a34244519227b91933267234c632598b106f369227b126a51258f83dc951b57acd324bd1b037cbe664ce3671097cce2257a9d130d09bbd4a1a1892d2cde5187a837d0d2330d142666e929b450e6291a8d1e06f4488988d155e48c474da1431b44a3c16699a5848c6d12afa39232cca12444fe428e815e5b246933f88a2452892a427b9f8489ee4613fa1cdc9fc9566998fc145550d2a93a275ea06f959eb6350d5e1434b0b622d26af528225264c91b410994e893264ce7b09d4093243d3c142594693a142814c837cdd1d44838cad2594abd66116af08b57a4c978b71ed1e5788b23caf25e5798e861ec186968f222af4981ed26439bd67290932228d4bcdf336ebf42672597a3e07b58c95ca08b97ccc37c6c0ab999de5ea522e14f111493ba232f99b95121ec99cbc8891147a4d3212f097c7caa8b9994f550379de5f0d04ec7e6614a93155296671f28516dd13224c55a2c08b50c665e6f9994ee504592e2a5432f99a424f5331568f06d4989e96d1e11e6d4c916a19f8438ab2d843c8cab36cfc2667a24dca22c999fc849d93b45a5e1172f72cce3f257c9170dd8b9d5250a17c92e11a5083da652e27b11284de6ed741bce24e8a17c9bb333a84b9dc3e5564592ea192822d12ab25c1eca64c9166ea852d52cbc24e7a11a1b48b449f26f37448513173a84be924bd3254cc425a6554b74f992a3dfa0777ea5a8da3c245273f01dd2349266371f0fd4081b5433f9c811e5b23e6d40cfcfd7c83abe424ca19fa3e0ab499433f7c9b44bbf53325029cb73f3f6a2224911646f3f51e043a64da445233f8fc5e0b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Clash (0x1010800294000000000000000000000, 0x42b77f940000000000000000000000) :=
  check 8 9 14 0x84c941be46e73ec04490d228f37c4c4662e8489111f8ba127b1228909144a949a22425a8937c1486a9626475132940a59cc4e2f0536c0c0fea13283fa95122941fdf7254150348889a7452a2444cca2124ec5e0a246e71ce6f0b26592a44ee0a6930ca1ec872aa443fcfe43a648189cc4d0d8b82867f1392c1416c7dc9440cca3b9bd0e4da94daf9093448f907ca444b89a068f09d6e83753a613e4ca50a4cee24436a424e848d044e94a48c3cef1312241613033dbbc0f9819bd0e1ec24e3e92be4494fb499b5421178fbe5094e850bfc22eff40d0550892a4d0e6d1fe23f1792be532e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Clash (0x1010800284000080000000000000000, 0x42b77f950000000000000000000000) :=
  check 9 8 15 0x22dbb5323e3ba0a0a96ed4dea7307cc16a22a622869ea1ba8e9f2a94150d8fc8c930fd8ba4a04d9c65f4947e1a1faa529df3331233962e297177c824b334cbe526126f9126e555bfc3746f06f989ba52a2c37aa62e1b4264d61ac6f40c5ca91177e93d1526f2ae4a0ab9ea049182840c152552a2df222e6f2ac37a2ca98882463e6513aab021c7e1e8b0a98e9230a9abcbd0f86892d5d0f21f1f7c9bcee1b4475ba024b5333c7cff43e96657ca2d271324a1f26345d520c6dd11352a467c91b6ecbcee2a43765f1704be5b4591844cbd4b0d8886ec6d0f141a3c8dea1167106e9fe421130d4861f1d21a266ff9288bbfdcaf949bec2129d212a93eca51058493a7da448a2454e1139f94b39226f90f94789d87bec16427c3c2cbee268b07c9c5167281f68b395f26340a9c409133694e1354a08b40c4c717ca64ca2a487c8c48cee890e54c92244a9423f312f87da9c45e0b1344c7422d32409224854a47dca28f312260998994f3da1c7d2382be4df03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Clash (0x401010800284000000000000000000000, 0x42b77f950000080000000000000000) :=
  check 9 8 15 0x1eb1712529e1a4351f7cc8c1cb238fbfce73bc9f87ea25093d850cfe3a1266d29411273269bd1627e911d411e6f3ba2e8903699526998684caaca1092c3e9a7b14e43cee88a124b497c255613b1750a2422d323da95de29c408fe992129107fa5a1e264de55a2c45d024bcfd45a744e8ab4492277022ce6991b491274ca93044c5cda22612113171dd3aa17cc4c5291f7c91b11f458ee47d1b48843cc28b1dd1e22c3ba44af17d3a6f448245027b0f60f73789ce41fa3345889a3e3a1164e934f6475428901de1e4da184ebf63e4e626f98b873a043f8909ca4899426d3a489bd02f904099c19d029698491274de8953823eef36a2c1366d8e889cf5317ca044491611e6d2044e88f26c8b369363a22e87934a7098d6dfb1f09d8bc4df2578a743caf23aef739bc4749205f3f91f5b29444e3b1736a853223a812444f65a8948cf911d089cf522f9a1c7e1303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Clash (0x1010800284000000000000000000000, 0x40042b77f950000080000000000000000) :=
  check 9 9 16 0xe743ea6631ca3e525212dd4d892a6d224483e4deef053879dc84a1ee745ccc1126f2661a54925879fe132e772c8c1dd1e489162132512584bbd1750886cf55efb092c25f2212e58d81fd3253c364648c1234c93b1b73b94a97f8f948cff14f1126eaf7d8395ce4361e15f0f398777dd4c39cde39d560e753b953a374f9494a54d8f944843cde4d08cb9525295f2e745ccc2bc2d8dae72750f40887a1a8f274895482664ae73ed0f7c82bdce7da047da3dcb23979ac10fa1a671b778f57f888ca437622116dd7a98c72917444f994c8c48925889ca3bccdf621b23252f9037a663a3d9127503b95e89869f2a51220a58bd1d2307795f4744c747b37bd60614a1ca52ced1d86ccc0f59dc7e370f07ac8d268dbfc23d523747ca949b3b91d45d0f4987c852a24a96e9cb295788dc5deafb0657d88977857a249d07744c6e1a04ca9672113414a63a11b3ba24f66f7ac0cba23e929eb0f1ff234cc112dd889ea45d1127b1b9188924a52c448b99becd721081bf552464f686899132a92841c53250952551270d09ea2d521170324d3248942fd7c87da1e8b03b927297dbbc1025497e62918816e99423c4ea063a113033bc22606fd3749a0aa8f2a4ee6f04653b1d818da22424df684b75de24d52a13a84c9528b2442051e489dc40877ca42436540be5163081216e95d16815483fbec9922c7ca44ba930dd22e77a648f2682aa3c424f6913b9bc22d32488264daef888ee0dd779c4993e526ab1fa42449c5d5206da69ec1b51edd77840a4c3d8ee91093998812467e84d346e9c5f2a19283590333a9c40881509fc1ee067ca421f27f1edba868559847f3ba240897ea1b1127a441de993e444a22dd40c9a03d90cde3748697556893ba2d4b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Clash (0x1010800234000000000000000000000, 0x42b77f9c0000000000000000000000) :=
  check 9 9 16 0x4241267a97d32f739e468bcfc13b177c80554b94ce5a3a4c24ccea7c5e06739bc05f96c1532137299bc9b833cdc27642dd37c5e062124151d8b9ec9702fa460a1ed4a870f952884a446d8293372a4e2648c45e93053d5cf1f052a8e2e45c8288b99cde4bc4c7288ea426f0f590a667673c0d26ef0da0dea52664cd4b0314a23e284ce3fd160677c5dba212f71478b8911172c9f4999f9177fc4c0da9ea4e3aef82812937a4c24cdeff89ccd0523e4ce2690a6407f49a84993288fa464946c25cb3901230517c849231f3d927237b89101b4ce9947e470d46410e3e99ca391c25057385328c49947474a44267a7b84b51a729bdea518849ca9b0da7b11aa3509cf2b0499bc24cc27f126913d87b87d7389a8d0faa151c8dfe22e8d2644882fa447f1bca114299919ec2354a4c848947233ba1c264de2646f4383d9fd425192eff07d3f8ee4b83b9847c8a4cb5fe729bc7e1093b8fb1f3bc8f9de6fa1836a848ba64ce2347d42499284488fe1f4b64847f3795c184b613b7799c6f3685911a613f994f69389c940fe0fa7f43937134dd37c0e4606ec8cfef51337abbe2e48446912e525b2504c9b484b94de4bc0c07b3ec964611a95c9412536a6cfe0927f46912e537a844841fd1a50ca4f79184ea64890e53fa66a137bd5ff1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Clash (0x1050800214000000000000000000000, 0x42b77f9e0000000000000000000000) :=
  check 9 9 16 0x24c40e9286a1cde4920af901271307f89c95054b965099c8479265b0598984fd271339cff45e4a7f7c849c941133fbee723ecff92a0a59089c94fe0fb9ecb427f4d89c9526f936a8402f942772d996121433d0877da2e6d7ca7445c11b4d9be93294354a04364a8f308127237fc944a676ef3f9467b1de28c0ff2330c343fcfe51c4e4a03de5b2389c9451ca5f6972c84bc9449848898a6956134903d9654647c4bb9cfb8483d9fc871bc248b27789c95f28d0909cd1e3f80932c994ce8700ca8f9096526730be7f7c88710e18cba40d13424aa246e740c93309fd2e08d3f9540e665498494aa972068d284fe5918cf6127250829946f4992550bbc48dce26c1f321929de594990348d1b11b92b9d2e22e898c51b07cc5d3d9cc14115fe89c95427f1178982f9053292f132468b9ff254992321a7fc945f73a1cda990ef82894ccc94a46fb8987acdcef1eb214162e1cf1f1cf1748e1221282884c8e1ae704bc7e12ff10d96bec84a2e869f6ef1f2949463fc50bed1736850aac84c8ca53bc4e5e25b0324296a52f51093ed17a385f9194a772664152d4c95612e7f156a384b9c0ff33c252d9ea863689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Clash (0x1810800214000000000000000000000, 0x46b77f9e0000000000000000000000) :=
  check 9 9 15 0xe78d9d41137fa4ca19f87fa84434ff8db9c2a87f954f637a4d2e3dc550ce7f1132a9ec44d2e519d5f325092a4e7e4fd3223f034b80ce3d3e9334145d1212149a651323f177cc143dd26206ff9f819e830545d290ab9da2e0df21465ff1b448243039da4c1273387a0ae7099cfe36ff4bbd4113479be2e1ed562330345c3dc3dcf63f9551a0ca6f1fd232511787bd526dd12e2366f14aa31ec376727da661eaa5226367f8b8929ea7b105449bd56818a31257c9fc9b21a1eb3346cde3aa5dce3ec7c82a92e493391225e128d07aa45127d0e732851b9d2e4ad0f3ed4a7f4998c46dce3d9fe40c2aa2edd4368a46d4a4f53907d8ea3f0304863ef933c5e0a2447b1fc55a5ca513244cfe519363ea845287fccc8da8cfe48b9c3dcde1bc2d8f790c4cca264242f9298554ccfcfe0a6154ff3f294fa93929b43ec25ceb1328e5e45dba22f0d7a8a3146e70a34491aaba384dc5c21e8fd0c7aa4b1b4bd2ee70978493a13b0589aacde1bc3ecfe51c5c28d038ca0a4cdf2e75287dca5093e41f2678b895be613051292c93345e42f503dcdf034268a2570948448c5e0b3901212c9f4ca509b67e13b2aa349139d2e13b9fc654a1219ca531343dba04937a34509b4484de739f6917cc952677 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Clash (0x1010800214000000000000000000000, 0xc6b77f9e0000000000000000000000) :=
  check 9 8 18 0x10f1ce84c6c5294924652ccd098d8911098dc8c937397c4bc8bc14a5a4a1313055a4e7e51c934b87524424cfa4897e461f72f0e712e4d984ea4686548c8e132501be26758e94a052ce6271782844a4c27255a2c5cfb6e884c15190915291791bd4498891232371fa4c251782824e2e37a251946d237a848bd54a4d22e21c1126f25e8284a4e0a4354b1301271f8b99cf7a28225f72325a244284fe897ac5e36dd3bc0c21b0f3eeaa5290311f436931727a08948a1f438fc260a14b030a581c5c0919ccb62e22ea581bedba25f1f04ccfe1a12f331fca384c8c4b837965224fd264fd2f50bee4a0de871ec1ee930937bc8cbe47c24e3b134362f050a31470d8b9f6a50484cf538f8de22f1f28c12b899567a51a4dfe7d873a1c97073a6cfe39d22121529fd2653048c97899f6652ad261ec7f0939dbfcfb50817d427f1268773a667e2932345c48e2eff07f21e7224e1a908498fe43d1d338cbee5a2268710e93126a37bc94da244439173ee5e919d41f72d36845e5a5512e1f72d48cbdbaa511f436924bc244de91ce62640ca494997a732b0754ec4e130511e4988725c1ed2e4790f23294ea01fd271345dba590ce2274939d2e0ab9dc4dba494683da5c518de8702ae7e531bd42933688711f29a4d231bc95a66e70dd22e49c665afb06f49a5e1be46f748c94eef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Clash (0x1050800206000000000000000000000, 0x42b77f9d0000000000000000000000) :=
  check 8 8 15 0x13cde9d03dcc236a3cf603bcfa5b2c9ed1a52c447d88f09296626ff7c9de93099c45fe41416666ff3bd098db9c425f63e43e526fb42626739133bc3be1a82a1214b332470928cfb899dc7fb9e5e17cef0c66f424849ec84a34235fe7dbd421e663be12e78d88dbbcf708b99a1313089a9cb6909467b14e226a74cca32c825e9f96ca3a8c4cef84a3428e369992b82b9e228913310536bbe5691899cbc7b23626243137b844bfcef053a24e6f77a8528da57036bbcaf053e4494da06d92c4df2f74990513388bfc1b5332f9df1b73a6413d8496d023e42265e7cbecda458236567304097dfe37a2e6609936c940de89204dafb4249d87ca048d14a88a265e0de890f940a2c8d7fccc9e4260a46511036c464a7dc8c16eba11a7c96e4b137b8f91b44682748997c4c44bbd03090ce1f281234e6fb1097f848c8a5f449f546a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Clash (0x1810800206000000000000000000000, 0x46b77f9d0000000000000000000000) :=
  check 8 7 16 0x3764b0913d9283dc450f7ac844961221f253d4a549bdc444ff7a8a5374f93de4a102f984a8c1ee9f9ecb227413a6d9e9ee7b11630a95328492f126f70da24d22048c248ba1c7d1d40cf44993d40a75f213f4267b1d43c29c8b5283994a997cc7c2963e90884cf4fb2f025e5ba4c247a36a5b1144c14739429f9ba43439e4aa33dcdd52844677211fe1dcff39cfaa37ac6c12f44bde3a6e897a3c49a5c28546f9048cb612dd92825c7731cbc3bbdc3e4dd3ba8d4afb23e2128f22dba27e7ca85fe097949c4990933887d1ec714c9b41329749c3c1c49a50846c44dd3e5ee498ba912a828c912ccb448a2c245172527424d0247e1e5192ba38489468925c246233f97c260a1167724c49a64f9117053ec1f32145890ca4f97db746e81dd271f7c84449e4d4c91930aa20a13ec6c1273b38bdc8b94c954b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Clash (0x1010800206000000000000000000000, 0xc6b77f9d0000000000000000000000) :=
  check 9 9 14 0xdd8f93427f0f8f9ee3bc149312603dc7e4a4d4653294943222dd21e3f6267724d12a50937b829e0a8906fa19273b87899d05fef50a5146933090e4e8529471b27449b9c9992f7d946712361554a7dc4d09448295ea49d4d334bc87a8e4965efb030a95128489949c4c123058da1e43d26e745830c8c23e6191c24e7264022e267b929cf492c8e724d330511206f44c4e223b9cea540c347b851c4d2d4241466789bde467384be66e70479166d246260db1342546a17f83ba5c45877468e21166d7ba8473836cf4938989e9b5ee9908996e7a3dd1391889a85fe738871bd26912a853cc4089a0cae871f09fa9c4ca4e3ee721211e9328e4a539090da1b448a667b2529e46f72120a39ec25021166d27542091c25023b8db3f4989303bbf5314093224d172512f9ea4b098fc4e0a11624c11337c949a8b509b41ce7b458519ecfb10e8b36a44368f70438ef1f36c4c89b749a3ec47cdb1313389b752d3f652710fb29c50a2c7206d89a2cf708b89b74495ee87a2705268a1024a34ce45c4c1163d89b74fd94a047d848c4d0f11382cbc2abf51651a254af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Clash (0x1010800204202000000000000000000, 0x42b77f9d2000000000000000000000) :=
  check 8 8 15 0x212a12067cc3ca90fa425f2ef276275f22125f77b740db034b9529188f3be1a1f684985bb1106ea04c2285127c887bed523e53afd08d0e7778ee97388fb5081ddf22fa848d54c944b877cb5120ef204f7a496489be64a3e4590f93a99c9d8b84ad028925c2c902ef09177be52384c140fb3699c374da9d3de0612b4ce52ff45dde1131708d449bafb54bd4448779c4917c8779449710e9136899bbc739f29710f7c9dedd3ba9411b13988ff7c87fcc43fcef38a962e12e8d11317206e72569192eff3be12294970f745ce68f11aef0a54694221e4aff7d8438ff2911e8125c2f9237391aa111739dde3bc6d88a24fae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Clash (0x1010800204002080000000000000000, 0x42b77f9d2200000000000000000000) :=
  check 9 8 18 0x264971fe8b04c9bc7e08b2aca41fb1732a648933acc1fefd3a9ba72aa409b3694a6ec5e1e116651ca45bfcce026e2e6d7da04a94795c1ba369be067d81dd52598b32a4974c8fb1304c4de75416266ec0c81beeae13259836b763f033ee86133130db0304c9b5eaa9478a0aa47a9f481bec264ca13b3950dea82c864610f3893265099829ea92cc41be26b308122cda24a6d54b74898bc748683aa3d0f6e8375025486547cfc12e6738952ff9282ae778f88947c4c0a92449da1c7e8284c0cfb14a72a4b231133b9661fb33879f62a489b94fb3388947c5c368fb488e2054c0ceb3d7e8124b2599c4a972bfcde103a39bc99c3c2967f328599bcfb388fd3ec1fa5f899f64ad13495ca717f952674581feb33892343cfb3693444e3e479f644d257fa473d1ca9d2061ee8f12547b947f899f643e4611f1320b433f5258b844eae2ce3f3d0abc4d039e93ae53f5fe6f1f68186f3de2620b43918ce06792a273d274a57fa5d32f90489526f06531891b95032a4de9901b4ca634c8911c487aa50337d0c560c67106d4daa445e5699acc1ca7c97c2044b2face3e7f82ce22415fb1f1058fbfe5617e068b0811b495bf63e2046d7f87cccd034ac95a66b337892ccd034ba64cee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Clash (0x9010800204002000000000000000000, 0x42b77f9d2200080000000000000000) :=
  check 8 7 15 0x2228e877a5c959bcda1de529ee43030a56e9cb130ea2254a2427b7aa3b0f1117abfc43d1d82812e379b63aef8183dacd0339472a0af991945050cae1e08f36916599ee062ce22f5111a2b96ba9927228b1d23a8fc160689a47090529ba8d8183751b034ace54783767329445de1ba3763b030a2c651ae591bec6e8a512d48c24425f28ec16560977ca3a531ca6f09f9c5f62d9210a98eb741d67aa1be4deef05b7c9ba3683bd32f990a3e261f3210779bc97369221b42452e1dcdef907ca44de4e52eef38872cfc25e72949f2ef2d8396920ca4bbbce54c9ecf990c4e761f2729526f43cb303292e7b4591a04cc85167b7289da2d2b4fdf225d67137f89fc741edea23a5f3e932b3047e8a71948949b6268c93208f2c96d1ae50ff958ee0719f9b4912cd3284be64725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Clash (0x401010800204002000000000000000000, 0x842b77f9d2200080000000000000000) :=
  check 9 8 17 0x7282fc467aff2ae133578891e2127b3e41bcda3fa64899ebbd0f1320b6892ce129090f0f92ce922ccff177ec7c1330d3e492c7d0209159c95ff230fd45899245660811b51f470b63f923111164ad1f7c8329ed66fd8b852502599fc9108fc5cf71184819cf68122c0f717409173911677a9a994244c89dcfcda48845cce84d2d234091745be4408a107ca64598f9fefd0be913dace4b132262631d43c598b27ad05321948b036a3e8f138b8ef44c89a46124acef048cad1a73a470945e224851343c44acc11f4795a1e9ba269947c2cc9d9688f23ef90653dace27177ec0c16e2e3a86703f8ce6d7c9948d458fa092cf656f91ed230f67c994e7065598f68d8491708face7b091173a94a22c92a94757c9b49d508c212e339f22066731bbc484deb309dc7e428b12145966fd0f63bc4de06899df1f3391e4848157822cf6671ccaf12b779846d8883e4ce4595f1f0b3458a523ef933c4dfb170e777877a347b39d0248df21ce3a9662309449041caff037a95325051744a12485090773ac95f2ef9593904ece51ea1c5c16ceb250ef488ff098989d22690a249587c9be3a869213e47ace6829901b51e579ff319ca231711195a2709818888f927e84c744c93f84c45de91cac25709408da1cf2b88a1a91c0c7c8a4cfc1ff2d9cacc77a7ef99287cc9613139e859043dde59a36929086f7c9ce890f98ea43170da1418797c4ec4c13a7595a2eef7c8b312287bbdce9903dc0d3f4492e25b477c9ce91c242cdfe0ea2dd240b67540922f92647cace272512144859396124085162e72a2459469ce4cc463e5d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Clash (0x1010800204002000000000000000000, 0x40842b77f9d2200080000000000000000) :=
  check 9 9 17 0x23e06f539443e5725022deafb4962e88a1e570a9a28196b66ec0d0f257113a812eef81a1e40e72992243be57117ac744f5ca7a8ea09181a22f522ee5948206ef2ce8645bd422dea22dbaa5395127b1178e844a454a4e5ca92be40a145be437aa4818e80728b38902f922e102674593aa97e86f2066d2040aa71458daf912d94a120e2557cb741c51630902474db11025c928b1b5120db170713f83dbfd2e37a2df2fd3a88d0ea0dea17c9b41df29033bec97b2be5093283e4ce971fc6f3a83da35428b01baef36ca422f21b285f0f67f0fefb45be50932a0422c1fa8b3391e811bcca143329bc8f46aa64a0fb1d67e285fa86be47c8a10613d9f26f44a2c7ca521f2fd5088b045e3e670ce8b7e9bd12b35283e5522a53b1d12145902548339dc1be2ea92428b7c838a2dba9684cc74dd204a9889d4166ff9ca12244997c86f1dd52091285166d0779ff333891a2cc8b48be41de8d99a1e1bd22a994859bfd210b37faa42663e1424c8f4a93387f45be50903f9ec7a08fa2e96848f5f21228b42553293284ba2ca908b949531d059424e27b0ca4b8973889fbfca5cee42508b61dc2faa43b8b6389540ff45cf6c6909b63ef93ac9422c3d9b6524c86f19c48a2c0db214c8e2757c83e5327511a89869111253b91644922f96ea942664254894c9444837a2d2594c5c48cff093d89707fcce9242454acc9792ca43d8b32053b88a251a090c5e524267b1f1179891794a428f0ff9587fd353a0b73d2750206f47cf5333905b40837aa48f47d321671f3fc8f11fa5aa653257cb94bb13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Clash (0x1090800204000080000000000000000, 0x42b77f9d2002000000000000000000) :=
  check 9 8 15 0x15723e7f882be61e46cbc222f554845ca78fc15257cd0c52e2e9e848d043f69671222295fa0cf1782d263eb30f524af9a19ca1326d1ff3d25cce08b7cc7c8fb947cc965e21ea7222e50e57c94b175181167cc5dfa1257cc24fda587ca3b094467b1f21292aae42546ff59ccc0de6d22422497a4c34264daa91253682652e6b3f88907144a6666e531887c5c295ca8b9527d51c6c9ba4a0ca812a54e29d254c852a04992a437acc899989920459aa43965e891ca9d8f8195f32524a3fd46e59487ac3c7aa1b1f15272897c3454bd4f9394c6434f93fd666f0b37a886a0489729f40aaa92961a7aa9ca204cc6c53cf52506788a5f1f40c340de4cd2d3d0cf3392be43f83fa5e122367f25cde0a524a04893e833ccc25e3e2f9fe6d0ff9e9fd32e504ba641cb098fcccce1258fc34ff36922b335c8c888a74c8a70fd9ba64ca2470d247372227e8f644a9cea4642667e2532b7fc6ca77284b9fcff1091f4a73fb94a551853c3c8790fa1c5c266370d0a78ea228da12424394fea74ccf60b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Clash (0x81010800204000080000000000000000, 0x4ab77f9d2002000000000000000000) :=
  check 9 7 15 0x4649998a2c84b942467b4c916b310222f13036a649135c8e4a4cc489324ec4dfaf914a133255995214a599c5ca267210895289d91b965e0d7231ee45c4c26cce1171397b942748b89bf5f26f091c94fd8b83dc5c4588b489134908d9ae4aa959825e7b9ae460de8b2a627257c8493e52572a349292512546cac294de4b93313729022432509ec951b2b12e37c4d66394728e5448e50912c85954933255994a8d26c4489828f3d59c6e820da45994f60f69101ac9a594884944acd1a112a5252264f64b88f845c16924d1c45060b1346acc459520978fa64a73d88b22699224a946cc426ca7389224c8a32821ed168bc4c4a61ea73a822e631328d4af97e8a30def94242ae6f89ca4052cce266f22ca77ca04226f99ea6454912424e225c22c9a8da489789c6c1168d2247b89c45cb03081b948b059c84a381a467d9ca97a08ae3d8a5123032641ad2208b2696437a2692b30920a338c6d124cb940df1b445122366f1f48b0b23de532559aa51af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Clash (0x80001010800204000080000000000000000, 0x804ab77f9d2002000000000000000000) :=
  check 9 8 19 0x4942666f8da1291105849ba73212a31239288da46816ea6682c444455214a8b06f0db114749a53aa666f507b2123ea3cb63782cdfa892a42965f334a65a39426452b76aa4bdca0b352932489948d3964af91222965e08b40be448a664b0509d4cc96408539ccde274a96e8264cb5920566fd07f2466b228de25ea95396c1ec7d918de778f88b1ba20b3f3765e08f9fb94f65b1ba6f045a44ee6e94a0f71f1fd6628c47a24a5265ca1ca892cd528d88c4c125a3a45f244c28e8f253f55227f2f12591a3ca33b84bcdb0d24b230de22652a511210f9294a8194b76221ba152dd9fa1f4302367ea9a188b6e9cc8d846aa446c6e532308d94a8deafb07598829df23dc7dfa06f5299c9d08b1ed4afd46dea11d7ac6c8d93a8f09d22cf9a18f71f6e891bd44dc3c4249a3891153a35461bc4e5f2fd06e9471da1837be5fa75077205127c87ea731f6ea941ee3e2a33f88b962626f0f11614681539334314af51377ea8688c4c26ef544cfe3e52347a7f470a52ce6e2cc1f24ea26932d7ec7e0b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Clash (0x1010800204000080000000000000000, 0x800804ab77f9d2002000000000000000000) :=
  check 9 8 15 0x1caa906ea24637c90d21af944c44e4add54becf7047aa4a33e82053a529524b378a37b87bd646f4cc3792945a961e1527290d52c4c4654a54912495ba7cbee5a7720a0eea526252b944b8339bd16a98ab9bceef989c7c9284251ee5436267b8224eb0d7d8728549ca5b44c4cfb43d1a08926626e54b838891449330d13389b954a6ec4427b255490d0a99f8a996c9424693093b84ca9454919264a99fc945456607b3f9adcb098890d0ce25c9f9fc54a44d72504c9ecfe0f67f11159c1486a4ae535c263e24a0fb2f99a127aa3e7711f82be44263e8881ba77a4a3e6b9290d1599fc7deaa987814f050cf2540c7c1be127708d9f87c9bcee8888d0de29d2546c3deaa906b37890c4532e509184890c453212309046c94f54449735a663eb37b84961af9133979131ad0992aa44be4a6ea267707540814e7586a4b4554c440f746a3a92c455206f38a3438c35caf57d836b74e50fb90ca429e0a212f972a0448509a28a7828469bca77aa44425ca8288153a6423b21a384cd067a213059fc6c2a40aaa74de7b0d3de8a6e9ca27b2b82c460723 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Clash (0x1090800204400000000000000000000, 0x42b77f9d2002080000000000000000) :=
  check 7 7 11 0x45a6422d12e5089728ef0d08b72a4a03ba5cafa3c342652ee5919ac46e8e0814dcae3e045e934326c7d6626f1b21e5790f9cc5c27e96cae224de374781c1419d02599ca1cb478c846923177c83bd0259c5c7d0ef409fc3d9dd12a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Clash (0x81010800204400000000000000000000, 0x4ab77f9d2002080000000000000000) :=
  check 8 7 13 0x45d13184121599ed326f1f28d1de45966117409ed33050206726f7c889a9c45c6d12e5072a9c394fd4088b599ec23f054096672a351207bc4cf66f4cc444c5324444c5028d448829248907b38a5c9487b8883da24f926814e8946d1e0a236491b5ee6f72882c7d1323e4b60a4cc7b899bc25df225a6f898892660a51cc5fb030123292491321a0845c0c22d12b33d88b264185327b4b92922428d12e546bd47c8264da7f0f92ba3e37a2c1ec8da2e52b311b4091622566fd06f44b96262363aa641ee2e898280be8b3d9370344c45acdeea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Clash (0x1010800204400000000000000000000, 0x804ab77f9d2002080000000000000000) :=
  check 9 8 16 0x89acce50af4c83babd1225dcb2f20a20a9b44caf72a1a44d6611386a0a811133fb9489acd128d0a189a0621eaf4b61a6e85f2cc4850248a9e0a11f33c4c36922f792be41f3293184b98dde7b8ef3dd1b518e53e472ca4122f90de893bd041fa998fa53258982661a7cd4407733be64a4347c93325599cb1f07d47e1b0f04354e8fd460a51c0c469297c861538929ca811b41431f36922b34cbde467b0a70dd35abe1e22ca77d8458fe9108b1fdba8926c57a647e9ca43cfb6ebe6420f58dc3c496a21ca779fca744a3491a1ef98290f09b77830a24fe8d518395026d1caa71dc7f0814b488b966622281538ef132bc45840916dd7c8102fd444a67f22e2654415f31409ca8904cce6623f63ef982c0c1f29b22cba22c3f94e72a24112a726cce112dd459ca57be64224b51029d03033fa249188fd0cfd81be60a6307ec0df21120ff317cc0e0a05092d166789accde1bc2ccc22270d0aaf946942222e5022e266f88c14444af4686b3798502890af298e51b54240c2ccc26f35a647e9ea72889a84e53f4f5a5872c4c50e270308990accde090c6d238798cb344dbb2920a112dd06f44932fd22c486870581a460224b73f409fc9f8fe1113f4de50a24ceb322c4c916103378b75543502e589c7cf717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Clash (0x1090800204010000000000000000000, 0x42b77f9d2402080000000000000000) :=
  check 8 8 12 0x5097c728e57786d92ccc494da91a6c08b99c95f21ff337792372a5c7281171b7fb966607f72bfd1191845ccc25e66ff097338f7235984b49a7b46ce522246c7b8683f95e6f72cdc1950272a9e061cb1b14e29c7fc95f21f28b72ccc19e8a12f33245f223e9772c8e5e6b14e4d88fb963623f6343c4d94f4304b97e1a1125f72c6cc61bc1ecbf1f495175983fcde9b21e0f68b1fe5646e1a5f23684a2f37088cadca09d37cad3140a9c2246d9582767a818ea1e86bbe0705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Clash (0x81010800204010000000000000000000, 0x4ab77f9d2402080000000000000000) :=
  check 8 8 15 0x1ac08b7c9be26655140917c9ad4e5991607b91be4b34683dc84ef1179181fca67589be41ee423e626b337c94247258b9de04f3d9bd6705039513130fab33d8e54b82267b92bbc82acca9112e546c440ea6f25c08b3abe4de4bc4eaa0f93287c9be264bd5453a6e14f1f46888a34458eaf93792f3d3582271b23e89be4d73d4449ebddca22c8f07ec7cc6970ef4b837cad133584c5fa9d1963e1953d4c4977b9ec4f4e52ca360b0308b0c2b313b050e581916f73d83f4ea449cb211050e53894ef7819ed2e1eeb340c44b94a946bd43a88b276670f64bacc3e4da759282ce73254cc99a251172903112813bcb323625c9e9ee06779666d11f9ba2613d24d851144b960a0737783389759cf627250b39e89712e8b24b2f3691b052e8369ec3daccf905f8fa4a8987b44b95eea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Clash (0x1010800204010000000000000000000, 0x804ab77f9d2402080000000000000000) :=
  check 9 8 15 0x2a4e597cac3ddca59a34908f772a1a59bd4f909d1059ccb4a9ad8812a54f0306d929ea0eaf590836c14637c9661ef3d07f29e3a46bd417d1e539094dc16064d03dcdb1d8182ce267b954969ef057c846bdd2f415caa1091549f20f9409cb3d7d9660e535cf42054f058182065e46b9503087c950248aa5eeaf0a1943057785095e6f10243d5e1caa18d9cdee12e82bbcf93962623ef901cb39a2cf4d603e9bd02a74251f82c0c0eb257c882acc8fb9472a34978881b51e4f2cd43130fa11ef5414da1426d0973695e53c15f209788a06509b5ca48438a34a159bde467b0af879f62be42091c7cfe45a8440e46f9040e6ea13bcfe53a24b3828af0e550a231324640d23579031ca86c451a0ea6d50c1477a060a781c155e2272312589c451a0135027f36c15431f3d824aa17c912579747c9663bc29e071f33848a9cb34e8f9728599844087ec0df29187aa2d669b268b33e43dc7d5f210e5918275031d09d9cb947b8196623f434bc2abf411af98fc949a1166d2247b23cb350c4c1fc9d10326a2e620911f4af409cb233d84ec4ca708d9fd023d516369344088b369caa1081a9d0245abd122264b5431f2bc276624c49d53898a7627037c83f4f7131fa44492bf6271f222ef0f6af59c14df17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Clash (0x1090800204000000000000000000000, 0x42b77f9d2412080000000000000000) :=
  check 8 7 15 0x3bc91c344252e919234cc45e52917cc94459234bb9459809191c34e59798d032ccb2266267294893372cbdf2449ac29d124b8917c848902f914e8912e44c6cc6117175987ca443d8b6891121364d29d031723b0981c140fae53e49e3e62e0fb03424f9495fe152124fa893e5de1ca46dde7b088bd4e58ba121337aa131b77a24fe1ff2509135acc1fe63998f549636ef3952e0ff99bbc3aaa43e4a93aa0b0903fc5df23bcff81b954ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Clash (0x81010800204000000000000000000000, 0x4ab77f9d2412080000000000000000) :=
  check 8 9 14 0x7ea9cb27b2a4414e553a2425e7bc8c2469238c4e4af903bd53259ea0a2361f27b89c94e5237053facc46c41448c4ca377853a8dca593d843cc3052a4267134ec7ee54489110951aa422cb3133dc21245a44b244c144492e0fa7f54b956711045c7e8a2a6263e54620426c53a449a3a9170a726a4672591221bd664bc2412eb3a4888a9ca4c253140a260a053a26ba7f0b388ccc4451305088a9e8af70a994966445124ba8dcb031ca0fe91394b208b488398ea675187b9472b0919fa4637c4cf7257c884a04a93bc398338df133f8f67b8136666718d46e54483f51725117050728b26f928224c6e55182067b0916484a260a7f59a8425e0616446d124cd2ea37788904bc6e52a33dd6606f8d9251112e0ef2cc6d1250a8dca14e892cc0cea7949ee0fb2959a8d52f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Clash (0x1010800204000000000000000000000, 0x804ab77f9d2412080000000000000000) :=
  check 9 9 15 0x14e810a77aaa42bdf62568f899eee50e21c6060899ee712d985ca971ee3de1e899ea236f781b7455e5e11ea11de2612e47c4dee0e6f7089249230907f40922a7829190a1478ff13415033ddcaf911f82825e871f89acc20af77c9ca23e5096c50c151124453a8dde212e54163639428dca92a049290527f25779254244ba8dcb118984961a8128450acc0e25096e26e505b2bd02374f511f84c16060af308fa9128d66166f744c509fc3ea8dca590818788f204a7818a35983fc4ca372a244a5225189182851c4dca09192a04496267bb94b33783fa054ef9919ec7d84955f0f3ec88a9dba4484896416d0248be446ca73fa24b38283f9de0fa6753a24778752254243e06f92cd4639450e4af9047e127dd14badd07f29dca22c40d12e54750d3f5f22768fc95bb132cc0b31e934614091b0c239a3cb32bc3f8b60b71348d032bcc2a7449230537850c151943444d052d946e5039623131f4af308579354210981c143f54e0fe6148c4e3e0d663207131fa729ea48a8e525908fc4e52a88ea28c3f94681285caf9075878479293fb96267a83fa0421ea740931729860a166f51ea6107f29d02e551a24f717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Clash (0x41081800204000000000000000000000, 0x43857f940000000000000000000000) :=
  check 8 8 15 0x41d033bd251dee91314a850ccdd24753c4962e24c44a2ae977a071d12a255de5161a8cc44117074966607577c5d460a93aa2d2a09322a5421e9545a4a8b84b94ca722c8724a4aa8e3f335596ef9083c5d16819f2053be4a98aa06634384cd2e751431520e448893e94ea93e5460f64bca489053c3d0d98be52a8d0ff12e53ccd037c937224319a671458155f26f5990d11b819037ca1a6523681c950e41c87acc5490f94c0c2ce3a224eaef435d213d7cc7c117072f95669a4d110d3369669b4aa6434d160be49447cbe91225673340d0e123250753091255bbc225deb35191b2828eacc09932d746d8ea32ef74847e2e8dcb4559171179696cea3fd0477c442acf6116b343a445064a40cf998a229922e8a8358f7171d5a621f2b45d5613245d2c51c7df288a252aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Clash (0x4001081800204000000000000000000000, 0x4043857f940000000000000000000000) :=
  check 8 9 15 0x4ad162472f0a737ba4749d5534512f5b9df25022d0e519c4a9328978c2710b791ba4468e95488b2356e653bc598c3254c898cbc54a8ce91262dc9921c8d236a354cdc3a5a681bbc4ad239790e51c94eb1d083a2cb7469234c8b79781f64699749239284ca4b232ab1b1de2371d51532e93a822cf34501c4f3233ae8a991d40eaeb2251aa913f8dbbd2b11132247073a898a4c994a91a115439467122aa70a746932955481e5332324d6e77be434cc24383fa5532081bbd2e439d4950759fd2a3acb343c5c0ea951e6a299a28ef1a69545446a644ca062230377825cfe3bd951169c95221671544417cee1d43ac95364691749b4c328acc6e2a24b0359bbcfab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Clash (0x40001081800204000000000000000000000, 0x404043857f940000000000000000000000) :=
  check 8 8 14 0x1532f14eb70b7779e44bd1a4448d5b90e52a2c3e92f2dd16116e9254b19589575a4c14f3f54c8c4ad520873ca6cef528439f562b3069a9421d3669ac47159895a4c074975532b49c4421d52255262a4951fda68d2cc0fed38b89b34d66a545c1c5b8095949660e8b236a74682963e58cbc22c6f13d4696249cce5ed304d92ad3a0847d1a52a2ca399c6ddeff1261339ec3d1788852a9c29e7aa908b29e66b7079a088b97859a543c91d46956a79ec463e2dd23928459e42dc8da684f512a70e28b8fa2f2f4944bd2549caddef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Clash (0x1081800204000000000000000000000, 0x4404043857f940000000000000000000000) :=
  check 9 8 17 0x26c49ca4b112f2c4b638c4407b4994a58a54fe8cc5c1293692a794ca2252962ef08710e931bd36778256829b3bd4a8881bd372b48cef58acc137293884c96329698445264ca5429696133294ab4cb18b89182be573d15e9569a229901e50e9ba5946a5008f299fcce3295848a5c9b69ac56707011669a5527293a834cfb11094a84aa6d08b34cba1a7310b34dca52626e22954c91724c24cea43a6cef34c03a9852b413fa8d1152843c3c13b779fc950de4ca1caa21c3fa4c99194fa0933b90f65489b41e4750ea3cbbc95a287787769a4d229729a488f20b661246220de9b3bd45a4849c5c4667620f198b9942766f248778bd3426e9e0fa7943c44da126889a67f0ea45c32cecfe614aa941bd264b8529bc7d43821cce3ca1e6f4d89722e6f698264ce7d25ddeb358c0c13f2de4677cbd0312340e7e99a5ab188897a3e40c58cfcfe77d0e2e0932ce5681a6481845ccd034cade0ef901b537254c821e4a9b5282ddd275549332cca94662e045a366f74ccdde09ba2cfc958790499bcea1b54ae928e66ef7f821c21cdf254c9b4a912549859a9536a3818978a7439475505b97e3e1164c97e6212398cbd4e77a942473f978ef8b851a6cb781c95f31d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Clash (0x51001800204400000000000000000000, 0x4b857f940000000000000000000000) :=
  check 7 8 13 0x11309531844e3f493bc5c439135591a8b25e0ef17899bc1dcde257179689507743cc445e262dcde1fd0e414599445d2d558ab45889c0cee889b425e0e81832a1e2644cb30249bcda10f4aa0689884ca8798a641dcb645d66a10779de261572d4a9391572d6e83baaca1458a14c83796cea89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Clash (0x11005800204400000000000000000000, 0x404b857f940000000000000000000000) :=
  check 7 8 12 0xa110e91083a55f62068798d4f231f68e87959890c95164ac5c1e54e40e2e20689c5cee285168d0929bc1dcea4687f4abed6240d0f087a9e464bdf6873ca6c8984891311129589223a9131349822e42891131355899d0c24e664ae2259cb459890a4d425883dd2d23258bbbc1e512485160a73c9074498e4622e8921c2e8ab44a2e26b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Clash (0x11001800204400000000000000000000, 0x404bc57f940000000000000000000000) :=
  check 9 9 15 0xfb1664fc4c9171f2c50e49c4c4bc0c23f21899214c44e643139f89524424e7efb81c5c4c92f7d84c8de2664651a1c9381897a4604f989f6654ca1e0e9b12e4bcb1498f20f3215589d93b277212e92f4b9f6930aaab89855a26530f6b328c25e6328ec659cb422cf24bd322267f2268b24d43218bbbc194819bd0e077898819b54e8710740e668b917176268b3c9420de1bcdb2108197cf232825a06319951136a1c41d0399867117359bcab89a2d3222eeb0ef0703b96c6f2a8f3030de15e571bd162c4ee14e791bcab04f3295637a2d0f1348adc445fe266ff3ac97a9d038f822e77430329e50e116874c9421568b44ade261562ccf297a2ca70f290a64b177848e5e6f09b90a841fe9b90a64459325f037c5c999c81e4de459dd1a1169945c978329393792d3244a1d6f13043924da2ad124591a22f21234f2a79891714622ca189c7c81ac40deb181a6c2061dc8b89a1cf2508368630966d32889cc5113ca1d32b70b19fbbe4b1d087ccdde10f1f484127334a93390bbc2f90f2ad6ea3a77134585591a891b48992a7953829e468b9fcab07755a2eef7d8eb12a45c4cef1d61dc8b898eb44dde89045cce3e95c843c845c4d1253d565e48d171161b54e4a8b74492258829d36792c4b790c7c1627fa187f9e536fb04a91721a1966485124896227f214b5f6ef888a722c1de267da44a12468bc7c1218bcfdf6b112f75a6c0ee91079458de58a1e268badc156eb488b70c651927171223caaec62dd170ea8bac4ab07937916a19091759bbe4b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Clash (0x11001800284000000000000000000000, 0x4b857f940400000000000000000000) :=
  check 9 9 17 0x2665f134b4eb01169935cce3e0398de4145a1c50a629989bf4036a9d0e712848a2430f2a71310d3be66117331530d89cbc21e6698a06fd4cc742ac379568b3893250891c1d1712d75a0e8725ab101ed42af8b90e0de6d1c557134882ad26712841ecde0de8b1c5560772dc5c6f43a444986f10e9344ce216c873c8711e5420a6eb41d1340c89a0f3d4897426c1bcee8f3c9260539fc0c81a26791de819bd22b10878188ba2c3991e43aa6261fc87111479b47108f99812e971789a2cf21e440c8f3f9366d50847bac13cdb1355a64aa036c5e26710de3ac898da37a2d0e911ba0fe5322d2622cf245c39a3c795081e62e8994c6f0e243a5a8b489744782dca43b91d49c5d424382dca489a1c1b4aa3cc5d22b1040e3e872c52226c41e462fa1cf223c379079e875a063324d238e87133a1c26c634391e793688f5488f09e1acde47c4cef02ec7cdf0345a64cb25029d0e9ea2c29e2e22e8d18c8729cab45bfe3e9283788f1234b0c66f11321459265d02e9b4a645c1c4e6514589ea2ca7319e411a9b23ca6b177808d9fa9e3f0f9184362eef495d62ac245527e8771e66608754a448f929bc2348754a9c90847c6690cf6664bc1964a5d236522442449328ccd2511a14522499950e0871c4a25555a2e2715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Clash (0x11001800204000000000000000000000, 0x4b857f9c0400000000000000000000) :=
  check 9 8 16 0x4f45c4eaa4748ba22fb17dba969d41e43ed233f09197a4e262649fc4d2188c9425d4e459f6049a1e1e8b45cfb3ac541e54e12f3cc4516123898e2fb29c1cc713c8889cd0e8ba18388aa7dc550d4aa341bd0e05549a64a74a8a1a4c2a92f49922954591d11722e2a0ce8b2651728d2b1f049c3d114a9472b7f893050932759984c9266f929b447d3295093388439c475284da0a72663e714a99c2352a25c49a444f264449229522893092751540eb594463e053999d5fe1be1e4f029cce4b8fa1e0e6677fa54e24544992e750ea46a54498932a92a9143a2e26fd25e898557e8a32827dc4d176e81c626117131e53251d548bb763a1cc0e6558bc4c7512d97a2690c443a9174bc754589151932939291d07fcfe5f13097c46563ec4851625e7353a2e485f711a185065f59899e41e62e0f2917da8e2a25a4592d22cea4684551a8b29cf3590794687f9265f4c95489a452aef11d374ea194126556ebec994a81327989c94838226dda395526fb292123899f73f0a123caa489e64a23c2cd2325255bb17a18252fb8992b153751a06e956a224725819fe6f03ca1c1be4649c0e4a41d2a7fa64126956ea4a03760e4f43a5525919fefb4d8111319d4b34cd540f72f099559d6aa3ec914ac3424c1d557114850f7d8958bb744984ccde672444782ed2522798b8a30534ab2b88aac933fdf7151139f8a5913479665508ad24f2918b91303eca74344e7e434f31155859c7406f509b4ee4c844df73f45cfe5509d956532667e9149c95deb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Clash (0x81001800214000000000000000000000, 0x104b857f940000000000000000000000) :=
  check 6 7 14 0xa50751d269a649324244cea97aa890ccd175281576137a332f45cfb1f7111219989788a366d8a899c55eaef07f77a421f645c3da4c7346c1ce92ac55bbdea95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Clash (0x81001800204000000000000000000000, 0x104b857f950000000000000000000000) :=
  check 9 9 16 0x1118a9ead30899ed1a23b133d5fa1159099da7170f569a2207394a2c4492e88a3489846ca66288a641128d8ac5dfa9502fc6e2a2268dc5428cf6f504a9c5fb110f58b83d91f1346d171d3ecea3d47b0f6a708b3a9229746834d138e92a752424abd532ef1312271d3a88ea65ea071126d344e2a26f3334c44527138e9d41c66289913448d37aa0e9915341ce64c411b118fc55079991522b216981567544bf627171133a8a747cf6448468eb317e8e97ac0d16055c4d162264d9d4db3f11f3aa24474eafd206f511a2344d89b46ccc931565251b134594f15778235131d4444744be0ed33a877c7c44e2e7ac1d1a44a2c22cd6a71077e91d0e68d3a5ea9954adc7e8f609998b4c4c5324987e9bd0f138e841da6791a61be321339cd052d52519475fb1323e37a3652531132877e83dc64b7089a0bf5d30326681821d324d0f2a7989d24dc2232d21c4d6e0f22266f4ccc5a62667dc462a08e9b47931a065ba6c8e84d4c912099268bf413ee0ed3465eb214585d5242243cc0cfa8da667da8c1e666226361326746c897eba4146e9958fb8a84cca5eb211a60d38a9e54924e5e3f411788d85197e8ba458993344c4746afd74855c6c26cfa0c655904f24cc444fe26e922315206f590a2c7d8e97e83dc85ea2271904dc6e422e984e922690869a268b29c9b3c92127e8dba533118e9b5de0a746c5c29d1a8924429e5e3ee22ef044c5e0e948f223420729469e4994d80a49fd260fe937d8f707a0c85a677bd434e2e10e654c831a9d1a518ab1177a9d48d92d8ba267f3083be5e8b1367a9fc8ba3e8d0fe438f691266521568988bf52aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Clash (0x1001800204000000000000000000000, 0x904b857f940000000000000000000000) :=
  check 8 8 14 0x3f440d4e778ef97829d133389c34435120af37c3552992c4244da22c1a68b97a06057389e46f899b441da643aa4aa44c2a84396c6f36c0c1b606ef58c943bc1df3d44aa51b1515d90836a2dba969fa07190c1c439d2a91d6ef8a88fb742273f5491381c951501e67f1341d0392c34aa247250eb224a637c3421b3369834cf70d41e264343da0f133a6068b04961aab89875c94fd81bbc3a526225074582c9130d4651aa9a2811b3f87aa4127252642acf60de55ccd128b89c3421ad389c0c4bce6495d649a0611e8907b38aae26ef8e9d425e45319a61fc21d563786e9046b69bf6262264940eb4144b75a707908588df131a63788b26c999083ca1c36a4563253a4fd8187480c27b44c84b122e870f08937957132421e64a749127ec0ddea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Clash (0x1006800204800000000000000000000, 0x43957f940000000000000000000000) :=
  check 8 7 15 0x57cbcea2a42365ea38ec5414af52bdde11a52bd42254aaf8bbf448895408ea2243f49199a35ea0af4693312a8d3f4b744922f5759f215611a55449221e491044aacda48c7df3431153c87940922a377c441466d8e83a9e49113f92aa4fd7c8f910f1d2447cbf408f32c764a72aa5021ec40c74f91f2fd5280aa793a89c45c5c45e866307c96c633ca1c2a4a63d85521cb6489bc4dd023c8ea7c816df2794382dc9416c43c94f5549031d2444890ef937c7c0892a5ea518ea221119ba262e02893cb6379e424a792d8dea943a3c3c87aa44489e4fd1ecc61fa893a81ee8288cdd238babd1b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Clash (0x1006800204000200000000000000000, 0x43957f940800000000000000000000) :=
  check 9 8 15 0xf5455225901cd5f157eaa411a4d8c8f23082bc771ee434144a9444c579270fa987aa24793d87e82294e1e934083a512408899ed1b77849626af5bc3c089a0ccc2bd1250c6dde0af24c8a892061efd52ca47b8810f28d0da40c6411e65033d14ca8d37aa6064e41267b4091f190529dca1998449d25349bbc57a2eb709e934ca11357add1b46a2aa987c744889106f7aa2526558a188b9b49149bd5de0933d874c74da8911e793a821d267524525395020f530a842665d24e2a8ca729112a0ef7ac55227946c444fc91a183f52eaf09da9642ef14a11a6f9cc7c2ad233f0fda3852c85119fd0425e8e0ea52c867f2512588855cfd42498a512e9311ea1778a196e6f0a5a092246aae3f33899ee07b15e8d2a88f488af52d7c3d91e485ee8988d24c92c846d2463e6f08f3c9fa44a5e0607b499d41ed33288b7579269507b49a961ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Clash (0x80001006800204000000000000000000000, 0x43957f940800200000000000000000) :=
  check 8 9 16 0x50ca41ee428abbc1d6893d8f27503accd1e48848a3cb324dde254454e68f5bac4928a6a254946666292891d6792462a8d0eb92877c562208d84798511929ee52b72a6460938c9ed1b2a41113ca34f715599190589ce920e6755091988a3c97a229399c3d1323a2252623b1f3d889c442455e0791d497334790e1ca8f14592c7caf37d0d1a2bc24cda1bd2540c75110de03cbd68e88a4a554794a8fac632125328999bd0f46c755303055448a99283d4a68907357aa62a057a84f6f508f0abb2a7489499428da065208d99a54468892363657bd40918d965021d48d44c5622123190677785b57a2425a932ccee224ce1268957ca54afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Clash (0x1006800204000000000000000000000, 0x8000043957f940800200000000000000000) :=
  check 9 8 16 0xf23aac447a343a62612f1b9484ac4e22fd012e7958d1652103458ea220fd409625bca41d29347d1b7796f1d08f4696f114a8318953ca8c50a5c112fd94a3a9352c3c11f195889708cc3e77391d63a08f469fa9511ee588c0c3e5fa5b881be5ca21eb30593e542af07ca963e14a7977a8c1f313978f707389be63e1dddeab2a51a081b96621b4658ea047b03c9dcf57796eb12340b28d5883dd62ef1d68d2dcf20aa9496444dfaf91e5427509cbe6267baad1e11d11d32be4da5f1461137c9d4a57e91aa110223d1a2269d1026d77ac41420f79ececca16dca5f40aa526242a5075bd6228d0798e80f6b74787abbcfd499d4a594a8416e9d065879fa98a4e5288849ca40f794a4e1e81c663a40d4a811218891d05994a4c758784f2229723c2063a88c6606b130c948a88fbd622044c551a7cbf62619423622e53d4122f94988d1caf943c7e0644409738d54ea11b2f72be423b2f3a9150a140927292aaf97ebbcf515228446d152611eb1039ba51e75454b33c83a51e758d8499cc5bac4813e53b0f11a152812351e0aa753d43a63f2d274e549c0e661eaa110e02abbcfd49ca479509d4a90f747d0e08736a4c792755204ec4d6e8f03dc4d03a19fa475de9350be409799c662223df244449be54211f81a4c3588f96e067aa1d528d0a19487ba1f2940c2a63e23e8781be6622842a61e7ba068f8ea0421e794b9261153ca5c7b8f989a3c4a4f94ea4dde09d89a1e8f5b830a4c2c8f27ca5c8a9191e4f93dd2e7546ac64a6f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Clash (0x11004800284000000000000000000000, 0x43b57f940000000000000000000000) :=
  check 9 9 18 0xa78f91749a5458898c5c4aa9cf245a9411253a5612126952961e0938fa544588b3b942a58bbbc11e49b9495274a5ac8558932adcb2f1e44d8ee0e2a91fd26958480ff1f8bd2d0f2ad170708f9e54e0f2a752896b952515ea51339292b0983c8c22f1105d54abc45d1e398f6a1117328b12053a4fc1b4ca22e65549631f49879578478fe4f07129ca436c5d434b22f2322e3b8b11e62222ea95783f91e5545d426f212252554249d50aae4a15e3fa249d15610e55c7caf9ec241fb0f2ae3e0fd8fa1ea92ad2611a7f3f50f57a2d2a2ac0fd409fca655c5c0ce3cc447728502579bc4e492a063e888af0df172ad128b52c4c11f3354848d2a7f23e0e8b83f9079998c3f90997c8cee21c84a0411e792aac416e7a234872ac468a2774490205b2a9fd62950484c7334488b8c67958a96222270903fc4cb14683c9dcef2ad1e550794d896a24fea50632787f8ba12e55092945c484a243d2f94a2f13578276264841765243c4d075490258877a2caf8ea1325084ca5524bd0e58b943bd3a156551b51211a2e9fc4c4ee5101df432ea2e524e9c48954839455329fc9d58a5526fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Clash (0x11004800206000000000000000000000, 0x43b57f9c0000000000000000000000) :=
  check 9 8 16 0x8b1169528c246939fa5e04093e7f331bc48a2e2209d3a90e52946812541b4919292a8b8fc4c1132f99946488998df2f49822c919293d42fb099c5e0e22e8914a911175281b63a81929c6271903bc4c99888d7ceeb12a86b48902212892c412e892ac752a0ce8110e7ba4489529192671128449a2294888c25129294258cbc3585b124ee43849a22b1284aa8f72a3447849ccd1613a14a8124cef1f1122254a4ea4a2742750248c963e6f1398f8389d4a509352a84ce0959cc7d3b1708908d408ee295424f244528a59291214b2506f296c7398b9ee3e47a0e8b89bf424d025882c4eb1110951ca449bde4a212770a384a4c24d168b844a454e58c452a0ee49a54f728d4a28c12b219e94612b5197c45177d88b9175947490bed091094092213a81508284ea73888147295087758ce42aa12489cc48bdd272504265e77408246ab0922e224240aa893bbec8b49a544883d97c6f4493b7ba9626ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Clash (0x11004800204000000000000000000000, 0x43b57f9c2000000000000000000000) :=
  check 9 9 18 0x10343cf71ee12589ca4f250a342354e286633fa24910814487bca5132532392891a04878891033fa564679539167b07f4088fc86064883899c3a9e491928a1a44814581ee0687c8d4e1fc4fcfe97c45037da1c44df637877cbc0aa8b948eb13116f7508519dc90912225466311945a1d2293033a1d022bd222269129c9b3c84863e88b941ecde46a2c22d022e91aa10550f697abca65390e0ca8712532c648d3bd1345a449a10e6722c3fa8418d2a409214584dc0d0e793a889a471f0fb96a8609b9c9c525117073b887a34ef579e493046cbcaa1fd2106f408fe9b3ca8652126671e4e5008b37c7e067dc841e50e2730337c4eaa16c1be27033eca18e9fc44e721f689ce63a8d23a40e5b1912f96bbc9085b1bd0f3192602be731f37c860619caf22c9983fcce428ca726f89bf513172264fc2051a4a4f78c89777c4d268188cc0c11a5525a9152846c4dca930728285673946d0c2766719048a9526ef8981269b43bdc136a59989b7ba3f2381c94de12d4a91a7f1254e91a8723c23caa930ef4990e0ca9348d03089a1b952d3fa94244fe4d8396268f0e589925294e5819fcf60e5a1d2d26530929cb1f4ce0687829666e54941e63a139529234392c0d0f469334d881c94488aa246553ca963224b3943c486aa8e93b33779be2e50d2f23c83903253433bcfe3bc81a22969fc96a6cdf170a383850e465b09ca94952aa343f83fc8cf2518da9b8886f11e51a6c7f11d46c5e06870479552a7288e91f474fd17094c4caae5a183792f43ce614b114951d3f9549146847cfc87a232f13a96c5d3624a27653134451777a4df6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Clash (0x1004800204000000000000000000000, 0x1043b57f940000000000000000000000) :=
  check 9 9 16 0x3a63a3c9ea750fe4e6523a86b1dc699fa0df133b95657984750f67944902a503ba254a8e8891e48781455f1343d12a54587ac3d4e1eab123a474ea25f294754a7903c9d63a0ff3352962897da540fd31984d3528698de34cf6a589844cfe752268d3c858d5434c1372f2348279ac875cbe131549445834cd67f19c1bcf6468339dcd6614482365f4912346ca4750ee29ac4f2a54083ed1a794840ce597aac48487591a4f1ecf258845aacfb0cc294d6af44c4c1ecea1e41fcc23ca95120c3092243d9e5020557a96562631158483fbd5621ea84c7c849170f2bd12934ac5c3d6420af879e4894a90f5887ac84e6127212c44854e92a2f0f4bdd60eb25a3cab0a53c83ca9d121dd2a4598c8488ac75094492922562937d81d4e6ab055232a0a951250bf43ca129c8b11e52a5288ea7a95252a523d12fb89bbc9084ecc25b0849848b40aacb103fc250274962162f5149999e519424e930c8c848f22964211e45a05d20f31758b4e0ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Clash (0x1042800284000000000000000000000, 0x43d57f940000000000000000000000) :=
  check 8 7 14 0x22aa92da34b1097c7d4a988790da992be470d0af11aa198823cb237cc51f3c8a54cc1492899a5429502992354e3b91620a9998e36063929ee46e709d3d9f21174693c514a53d5320792f8da470f93c96d4e879f852a6221e47411160e99896cf53d89558ca4528a5468a70a7a2ba445ca7a28a7369e4a13dc1421e4a4594e10f2598be63e1ec2f8513d8da247317c96413182cdcf69191a7c9bc0f717434a27cac51e1dc31916810a18f9ed5f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Clash (0x1042800205000000000000000000000, 0x43d57f9c0000000000000000000000) :=
  check 7 7 15 0x2d9f46f22c2268a930a37b892c8d3108937b9e063dc08f37c8e07450b650843915127d88a040539447d8fc55fe0f54594f150de4394e0879b92b171f4a72d839bd443a9c7d51a241ce873e8ff37ace228d049493034450e0927a9451e087739ef1144d66990933891310e035a1e3e6f8196e4a11e3dd0344d1b57098c0d1f2da1d4e459323fc4662249c4c8c92523e6f89cc6663dc222794390273a9d46f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Clash (0x1042800204000000000000000000000, 0x43d57f9c1000000000000000000000) :=
  check 9 9 17 0x8b112057a4cb72512f928af81a273194a047b822ef58fca4e781a9448425c8a12e6d73bd62239c3d85f73a3e6d81a642269936848c6f40c4e624a425e269952be4578e72249286d539467181a265151f0a331c8e2223e1459f925919b4f6123a28fb3f2bd1b73c0c59891966e74be6611f033dc8fcfc23cf6979cf2312e25d427d01bce6f73d85f1bcab73bd4db114c88bc34f7014f437ba467b81a5e89ca54a21c81038a0687314949912508988a269936a665520689818d4f1597a95f31907cc94a78aa0682824e2a82bdc8fa4b0344ea21f3250de494a77cc548fc168606f4bac4810a188c64508378c2af4b8971113dabd669911286857c356652898d0e0a8c9268a06f4bc943e64a3e54f1f0f212a53d4448e3f454493922319868a1aa3391399b86353a260b170897c9110589562a55be64a8291915e15e9ccc60a8913f82d1d1f8bc4c4b81ed2f3712f4f3787b09a22f3153a24a12c51e464224a22247d82a3cb1a380a792ce6831714f0508953a4af98fc0c2cc8988855a5cb30a1a073b37956f992882a24226230353bdcb62ac2c60688a3c86c54ff0a4c56268ca62f9037c556228aff4650d24629c8710e8f81a3e126538e6558a747c5dea5b8888729aa77ca2443889be65e5889cd045390ef98f9fea506f7c810e798fc45ce21dfeb39988f02999e3e04463e71494a6677f9191e429a251f170479e62a509127d10339ca20ff3d9347fa3f153e4f20fa5118c8707d8fc1410e82c7e62f944a9d468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Clash (0x10c0800204200000000000000000000, 0x43f57f940000000000000000000000) :=
  check 8 8 16 0x3e502931034b9668d1ea1eb1b4b88d599f2b126607152a34930e2778f90e1b47aa4c890f544a3444a94fe4cdde0775295689086c6dde8d24c778f9225624984dd028d529fca71703dbbc7f3392e224a943840bbd56103409ecb31c4970a1829f219c92890633faa43f84d50a52063779fc714490e1fd52450549026744892c6d2e5994d1a20431a2479089408fe3ca3412f1b8f8813fa6c086a04ce371e5123b83b8f31b4b966ef58c240c67740a0a102ef5584264b151df050893392e25d27294683bcee7910577a254a7d1317c87fa1d121fe25e4b29446363bc494fe814444c63692bfe06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Clash (0x10c0800204000008000000000000000, 0x43f57f940200000000000000000000) :=
  check 9 7 15 0xf2f945adc3e54e10791d452e5b84bc94a7425a6246ff41c508a91b5362fd348f9293fcda848426065f3dcdcf29923620e9999826d4a7d2a49ba644cbfe4607fccd238397d2620e812461f42c8fa979288ca5cbe1bc379ff0353a667a87084addf21844a54e3e416cbb2984add0229c21323949f2792a41a71b94a251a11621ad38b9e4895288fa124dc8c48c7b9b94b031128d24c47d4a237034247b94b4d329511f9f89fc7e3627f430a742440adc2261299a1c6cc604bbbcfa9945d2621a4fd2d95a5284c44a1c6c15e894694a9cc5e060a74ba3446e2a8fa9447cef8494e2548b52a24839121074ac5c81c24b68123e0939ebbcfa25b1f41d2b52a65a705052a4c879989b06391a5e1219d1b43433853318634ca24136873781bcf245512538ba966e28429840e9aa14c90e55014e8669974633c93204cb4e0f2b21b1b2228da1286c0c4ca3634dfe83c8c769792846cc64a52643c9469841d23a199526439121079991269a466350c2423f3346ca6123a1a365b883add2350cfd1f318308db2b1258391136a8526992f82368d9ba24f941c9712ef524a0db2325e5241c978494a6121211337699ea994a89326692a1a26ed34ce2a6d0f58b88db4c88a0aa1848444c6554ca248f827e534c9a711456560792667f254ae062067fc94444aa9921aa1c24f58da5c4d88aa262e99a95deb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Clash (0x10c0800204000000040000000000000, 0x43f57f940200008000000000000000) :=
  check 8 8 14 0x89415565b97422d6e2ad1250be45b893126d329c9b13a49936b77f89b129a2cbc7d888b71078c88b5b937317c8ef34c22da62069b2756ea782a044156e698f94d837a6d0e3e54225c8726c464b79184da1d6608b83d6511415a7153ca94252889c4be06f82a231f08749a0a50bfd360879ec950d0559647244c441ff23838ab44be427b458193312a43869cbce3257fca4aa2528714e0b39ec7dde8ba1b053e92905f8887fca53687222957a843881adcef869ea47e0a8c8e4828ef459024a9854a990973c8794c84d9e4b21174d96e9312e792654207cc5d368121c821bc3be2e93254872243bd129290e992a89321c1f24ac7d3677c5d4ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Clash (0x2000000010c0800204000000000000000000000, 0x43f57f940200008040000000000000) :=
  check 9 7 16 0x41c4c94a5b8b70a58aa22d383a4a11b15295de8b1bc7fa12a49151333d1534983840adcd39282fc25de930ab4e94a0b738cbd16294ab4483fda65b9114965e8b13aa74c9ac20e8d1094688d3185f69aacee08152a644be2a1564f52a345285294cd318cf9468a54c9bd4e25f191155293259bbc294a2b725e22aa5264b37788d20ea5265a6294515b93d167902f98e1205f3cadcd3539661f28903bc55128d09d2fa041251a2525f4094a6102965a513383899d0299498d3024cb794954e2992744be223e56e24d1a4caa42cc59a665211a712cd257c817e2a795292516950ff1ea99292893187959814a7d1bca73c91141d3359052d2622126a57ca132f8c82565f1107fa5e513191159a34810b39b8e25392a9954a1c0a6ab16611ab383b4cef2dcee14a8d1092ac632fa048490941d6e274de11309779dd260893199d0eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Clash (0x10c0800204000000000000000000000, 0x20000000043f57f940200008040000000000000) :=
  check 9 8 16 0x8aa054a9b24c0b34dc554a559267d0870ef7fa0652254937c83d4de9b0f28724d632504aa047d49840abc1bcf24a4fab3295360a57fa6c52a531907facd36466527911b9b92aa943a64264d38d81bd1329296068a9f2a723e4342832509559c353252abd1f839fe25281083c7d3699828459179494a88a5488a2f0504b9668d378a540ac6060958394a812842554a598f6990718394a2953250a2c1f47113d579ac3da553224a9701664a974692a77589542560e59aa5a640c205a7050932548ba36520875496e5f4c86997d6323030d05321269b08b3c932d382823e776991b0926426cee46984439e5630701dcf329469050de790de8b24c952524a481a6d199293d83a1d321294da3437a1c11f469bd36235327958acc1a6998f84c9841e53643ac61a8ca949345058c5df20a746c7c4b94eef828f914e8ba548bc1483844c15de4baac496228bac4c60faef41c77c9424a4a9755e8f9df1749824e3e7d4956612a1028797c4421cdef912a1366f09594c2502b70957a8799296e08792cbcb788855cc6599bdf28d09b4088ca1cfa8ba94308932ccde067318678f9bd360de9b5bac646053aad4a0e292c44a54993a28b1f0793dc1c1567b88c251b2f08bd0e5229d4a95053a952a14aa745d1a2531f41c77c5d0940852a9c435de53c5d1305040a967213745294f2448a508977c5e0a13649c8c8984ac5a605390e7925d1a13a4a9ed6e0ee9721d6210e9308749a04a50b788c14bf3f026e6f0d08da8c95626f08d4452a0a73c91284c460a4a43b87959a7b2558bbe065b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Clash (0x81040800284000000000000000000000, 0x4bf57f940000000000000000000000) :=
  check 9 7 16 0xfe73098a34a5a088712b1718df3331258b8c72303da368211b84a560a52b4c8f82c64a74d7d070e940cdc4bca28d25e1327383aae66264b109952c7c55899909630769c4448c4a4e93dc15024c8929331f7c847a0495265624144163ea548c45e0a4094a0952fa0482a94fe7b048e731f9ebe422f254790e4e86d3bd3252ac4f249429653051257c8f63f94ab14684ccf44251798c1413a7b9294ab169c0c94873548490953d9fd62045c7e429969956f522a83845cc5f220f175891f818253253a56282984206e98f8b192a0e999187f20e992042aac5f6204b1123589ed1a1cc1cc5f83a4a14c8b9882f98441cbe9991a127da055605f94a043d64225e6d92a6417d0305109409329503f954c21fdf64c83d8fe9584ac5a69308f22a99a05f25283f9853224a26c45e4a537c94a810294a67f2b8557ca64f210788a4699295d24e42963e990469fcf7098289b24a931ec3f89b23d023e5261347cc94ef3dc5c48d1584c1440c919cd1e498da0a66d036a4e465f3fa6562a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Clash (0x1040800284000000000000000000000, 0x804bf57f940000000000000000000000) :=
  check 9 10 17 0x875891a4ec97c24b77305f978e9255324684c97e12ab0909628f4bc9e090c5cc25b5788b93c3c91f5294245d320e92fa8562469fe67230ab97a42589214ca2e2949909e1093caad1e49cbc1328f22e5ee907f4ca2eb1999171628d23c2052645d1a6125e484e29991b4c7a852bd642ef1297784cc8e1a41c36c344d8509b4fe3787b47c8e4a2468121c079839553252d044a523425027b0c20959bc8d024c8dab174c0c1dc4451f3c94ad30a5246699e4b14ac5c2952a998383090d408459750d3ca942748f53a2e0874ea9cda22e8f2e8955283fa2c45a943cc5c1e5173f89d37a9c22e8f274952d88bcc4e93fa470940909509ec15f3106184a8423d4e8ba122544c482a7424fe793d894cc429e92792854a4ca3407986a96822733f48e128bac6070504ca1c8b2388b5588fd2447a2d17264e60ff3123f094992526709036ac4aa3f94a999180df2584a624591f53a468126414f1f48e6241c2a4ba29d331f4a6127905b48e2e48c84ca64a0a798c7c16d03092667a950fe252a505d3fc263e91c14848990959ec263e8b883a2e8f954081299fe3e9fa670992ac606123a7c552f08754c1d170a58ca428aa2e4c52f919dc1b45496277478fe930e21094cc94713c84550796c9562a116248d254c5093f892a470712584ac51747c0c174e24847f8b88ac852f0949dc712da564681abdf6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Clash (0x81040800214000000000000000000000, 0x4bf57f9c0000000000000000000000) :=
  check 9 8 16 0x378fef91f228c48dea499fd0392a5c25c93378f64d21228cf68123e1eb332269988a0e12729049ca49930c440f7138182cca526509543c93243a52f592acc3e6063d5f61255992e7f1ccc221cb307f3dc0c224e659bd5329512e204929fcc244515378f514a7ca8452a4c2966e6f8b91712e1e567098291b11f030798dacc4ea4d0e2cc485f2284da469331ea8724d67250b346a5532424889050995990236c4543370a58ba0a45d3388a127d8339860e4d0873c843955f24687f1bc81a1d2e22e8f21c6f408499748736911223030fe3786f8a8998395422a8d378fe1bc873cbd567250b33f90e19d1a4ba56be9b089338972ccde0deb328cf62942ce4a4c847cfd564bc4d1b888265127f26c8f03fc966e972cc8482652e67929ec1d2a54ded224a8d1447b599be06252994cc2ce060f2a312f0312e37ace532511b51c45ea14b173ed2501ee3f0982c0c103098aa8c496761254d9bc974cacd422ac26d1a528da6f08d338be7d9568124205536c951789a06519ec266221292aacc74a94de295f611b292130507ac0cb2994b9fd26ef09d3784951a6f4d81e6826f4252e14a24b214b9e41fdde167338983fa5cb34264a8d2041662615489c1c164aa972cd0992a6423536558929e4894252e4d8880da7b1e4895994a6f0de3d92524a7b1bc8936a5c2663e89a2e265098d8a4a6f3b8884c9ed2307b9ba5c94ace4a7f818059c6cae613fccc1119ba6c272a5899ed253fc5c9713390a120f69703dc5e2677873929fe22990be2125f3daad4214a26e062fce51123e8ba124ce5e1031f40e22ef25efb045cce6d25d213f89940cf7250fe1333312efb9f87f247258bc1d26d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Clash (0x1040800214000000000000000000000, 0x804bf57f9c0000000000000000000000) :=
  check 9 8 16 0x930a59592681bbd1b0934aa6421b390a1469074da640d386c4c4c8de87469de1bc8fc4434e23551132dc348289a2844e764368f39069bbcc63d82727f40c4c3fbbcde8952c5c284f647e2e11f509949907b50a05261e41264d3ba2491acd1a25e2ce3f2345cab6984b9667f34c8f84ac7d3774c8d17818226865b34ca3139226529782067f2b47c4bcbcbe4da4c444a32f89712ea30f28989aac8fc5ddf090994a9177d8993ed0905296e3e81c5c8494a938984ee6684a460df558bc4e22247093ec84a467da5e0e2266f1322642068f2d9ee265283d9952b1708aa266545d42256a125d3202f995422cd2a4cd1d178484b9426d52a4e8608fc26930313388a2a21c8290549a460df2f438999dd5709a4c4d073ec2ac932cc45e3e25d1e3796c254f61bd667f4ccaa0ab88d0c0ee8f5596643d249793255a8451c1cfb40e132546892c0d071ee83a4c41c50a6526125a799c1b64af73ecdf23090c1c41e5afb4a91f92c5d36f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Clash (0x1040800206000000000000000000000, 0x4bf57f9d0000000000000000000000) :=
  check 9 9 18 0x4c5125b0a191c26a313044a944493f0c349889462240ee5ba8c4493284a3a1c262683cbc12b172660e0a344d4407a30c46a21ed430989a3c0b72f8882268a7713f88cbe2e25e445d2117113c9334145e0ed302dc448ac8686052ca4f24cd0425ea384c54506429fa122125b94851c262b11222143118ac5e564bd2d22296a94285d288911111a3a7b45222a397a530989bbc4790e044bd5f69521cf712992894a2e2313a291122689226a5998930f5299e4446264aa2444a85462572f23446a5e949179088ba2a8f1cc6f50c4c46a2a12e8d1f5ea0bf11295124088f50a8c20a84cfe5e468a525d4645d2f7d84c9159297c6f25ca313252bec39a36269377829642792421ed332508b90c1c24a6d3c91245d254a4f64c892a3c9746c4c4f5022230711f253be5e20e5f3bc4be12892660a090cc4c2812652a9312e22c7b5288f4688d44925252954cbd43d91226444a362244c4c8f26752a85a6ff0f244ca798844cde79133459f6891121b52688a64aa252990fb8aa527b9e49082f954f251a24815287d9dc29dee8ba4614f570a184a2e53cbc103299294e84a3e265b3fc3fe62233153c93214e79023e2249c4e9b0944846502671e54b33126255123c9420b66b0b679478a1224957fa8d1af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Clash (0x1040800204000000000000000000000, 0x4bf57f9d2000000000000000000000) :=
  check 9 9 19 0x82a84094c4cfe51cee2222a490faa37a9e44a9070899fd43118f859c448137a2474820e6330a528abd4f21329313274a84ae082a867249041e2af52484b94d467946a6c455055089591689132973ed262648913244c840c72d4bd12a0c542928d3cca63644c37a3e7f0a71fca51512f8d88b9be2640a24968b39087b44824e5f5594a6622227211424852b28b1f44c448983d9be0606d37a65272974bbc1054a6724940828417d3ba0bd5059092109dbd6428bc4490c14fe6107d22dea1ed431522645e22137330958dbedea45ca4f20a131cbc1de639792f4aa0a931ec378829bd1a088ceca18fc5cf67f448255172d09549c141c49ca864282a27110a13da2444e060e24ac7d26505eb294cb4c0f2a78b92e226a709736a6451c5cf61f65b2847b9bd260de8fce408fa1c8ba250526492369bc979cc4c4bc1c08a9e52a638b840cb71725d238f91722f0500e3298fc0e2e49c4cdf433f889d0c47e5f311f63fe93150899be769482726f3fc4c8fa8e2e06f2dc5ca782a047ba0aa103b9675d89a0644c2d8204ff1337cc62e07fc4cdf317d81fcc6339172dc7c45c63248af415026f53a251a246f740c949314160717051c7e0602d8df5181cc41e4a17fc7cfb07f9e52a40ce3298bce43fe567bc441fea11e5164cc1d361332328c4ee26819468fc5c26446ccd1728d1206f8994e897d8a77bcbc204f7268978a799c4cf7205131109991844916774392f2bd2628481a2c44a663e132714dc1e32f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Clash (0x41002800204000000000000000000000, 0x47d57f940000000000000000000000) :=
  check 8 9 14 0x2561e538e714e9598873cce2a89133156a78d83d642ab0ee934584e89d75ccd422241cf3199a2a8724d531d087d14ea4a84accd66077cbcef3329c254ef9994ee78a895454454fa459943aa84454fa53916ab05ba74739268b87822e62e72aca17fd2c14ee7284ea59822e66e714eaf8a9be3a8123a049a2c45cc4b394c3c4e839dff312ce531d46d0210344cde8153c14436360da975082acbea30813babd1239d030be4aa0a0fa3b97d5689049d2e528a9569125282a85160e75595e892454ea51194365e12b133bceb21e89abc4ce2627a7b8194a25deaff05992b0d87895102a58db9e8224c282897a8e78c94b033bc2bdde39cf598c6c08a2bd675ba2823d26989852a52c3e522cca52562824ea4ca139c40e83312ce530f0fa52c4e0a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Clash (0x1002800284000000000000000000000, 0x4047d57f940000000000000000000000) :=
  check 8 9 14 0x891120ee40c14f210f3dc14b14e82751e6d10391c344e8e71529d444b187c56666f052bbe1a8291d06f5491f0a6770a6e78aa1b334161e10f8fc145584168251879dc27e4fe1f0543682af8982be230d0954491347d4a113310eea587c16068b08f11fa0c44b11f8eb2955e14a8b7389521ea512981b9e0a20aeb1171f058c7cdf037aa64474558b6630c6e7a1a660919fb9c0994ecbc917391e8fc350591847e1b1189823cf23d50537d044461a04c4beeb9f9e46f05b2fc7e0a7b39e06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Clash (0x1002800204000000000000000000000, 0x4047d57f9c0000000000000000000000) :=
  check 9 9 16 0x1170f0e752c549911f589fe4cc94a3eff3ad32f5103889238e88725d4a1d70d0a394bfd037a8475128710d8ea2a810eb869298a90d7aac44761e86a966621e9303ac7e3a8aa0426649c7515878937fa06a545829b0388a47450e78fa94eb25223e949edfe86a224cc913ac75c356248c8fc4449bfd3373bd533370588b18e94b0f9993313025e1a55146871ea518ff43556890ab44a04ea0eb3d90348dcf1104b9ee0623f45739d42068f3d83191b91c44ff73bd5323fc4be1ae72bc246eb86bd50352a9c408972cd621e446d622cd03333794a25c8f102af1e40f2898f962a53e837a04286668fc4c3da4d1612a93051a8666539d424c8b3d86d3a96647d2a81047a8493998933eac428d1249889458e753a95fe0a3499cf3302c53a9347e671d4462a22497099a751589a36b108b5592e22d26a52822771f4bd4a1331f1471b58b9c39cea1e43ba4c4583e94f1f3c88f9e556a54483acf5330ea4a9335294f1f275020fa9d46d631d0a0d163e8d8ab25ea72652b1186897252a51bc7b21e08b8fc3495a288fc34955583cc7c44e1e8b52a242528f28c933e91f11f89c3d168121e2a70f94a1a1173f2963e3ac7911f87a96829906d13f2298e862754652896bac5b89a9e0aef1464cc39d4ea37fa261fe8b4986f22c3e91675097cf6671516622c51b9ca124ceaff4088a9bc8b023e797aa8d03538fa459d422b2d9981be2a5d45a4c14f3f22e8a0f21bd17338aa0622099c8cb388b9d32a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Clash (0x1880800204000000000000000000000, 0x47f57f940000000000000000000000) :=
  check 9 9 16 0x2571d45484899ca51d5984a5fa84cce2a810fd0a0d6e671d4487ea852e11f1470f4263b338a9d41fa9692b47da67d47512048a263ed384c144b89782a2a12e8794d1618ca310d474c69545636112fd42413b158ea0446e131112e16c245128ac244ba9e3f0569aac22e2a04a98d128b1098aa4c255120fd31c7e2a818e896c4421f2953a130581adc5982ccdf1d434da21ab340887c750923afd3d84bbf509084cfe36226664b84bccd263f5a71d3a9030699ec9b31c744088b559a68910f8ea1ab34a81127f1ec9729d0c36a4c9fc749112927a1b65a94c450d3e89584c0c23a97226561fa369f4918fb4e0a99095a09118184aa24274ca4aa5e360a3879f499897aac758dc262a1124b9bc069c467a6d3ea6409197a263f0982ac42ce66036a651651ccd1b7f88107540933449331d7e91d23a958d38fd04a782809b22e7611640cecff410dea78fb4c9d9118cc0e1a0a78fb4c69cac0eb1d7ecce2aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Clash (0x201080800204000000000000000000000, 0xc7f57f940000000000000000000000) :=
  check 8 10 16 0x4640a79fd440f27f549d68b231231264a9fe8a123a2c3c7f2555243d6f4123253e46538698fe0b3379e43fa6647514ae82a507d426461bc425027f9b85b87f8494b5134d2ab115226f2d07f36c8d3229e5504ccfe5a4fc9ba641026d1ecb74ca9e47453a84c83fa6647452452a29c4d81b4f244963512dc7d9fc8d1b04dd3ea32b52c4425421e57d6c95a2c365621aaf254ff8d88904cabe1b1b5284aa24255128102cca723c3e8a26d2a9994bf4256364a56e4381fa8b4994a5f14a954490d43c3fc6d31098ade1f29408b3294529f49558895a942831b4a5fa3f97c296362de1b3712ba2a8252a553203ea649196c447fc6d0f5385ba5427f373f9a71b4c61305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Clash (0x1080800204000000000000000000000, 0x200c7f57f940000000000000000000000) :=
  check 9 10 16 0xfd69aac44512162f583a4c156a54152620aab10541e3ea569a2c7a8416528706d1e47f8fbd536252156f598a0eff11d988610c2ab44a4ca57e89698429636fd4747e8a53f92957c15a699053c3e2a29c8b34cea25497bfe560f5999d4123078a9ea8b045a466629c8b3aade220db3310f424c647d372334c54cf26987f0fe369d622f51077e88ea225f275ea48c91bfcfd9b91d1eb114acad32a9057bf48faa50f498970755487f21efd2a532934aa6e1094c89558d44fd0b18494ea38d841c61848a54c821e1e3fa65094da54051d14fab1264849fc26d4aa740c642131d3a83d50f371223fa1e9326c275ea3aa9c3fa5532a913a4d89509b37ac61247c49cdc1b5263c8fe954c84a9367512aa5102254f53183c98c6f2a61e4883c98cfe9953ade462131b10913a4b9d56252c8c22c9e24c9da2cfe57cdc2a5265792e25c4084ea063f053d4a53e88294b2b0f58289155848aad0552c7d162471f055c7d2648ac6125f24623f410eb235891516e2260a1b4a0a249152c7d169520a20636117051124a923235b937122ab4149b9eb1b09b4ac8d4aa769c3412aa92e899a125f21c3d90eff152af4084da04a12241ee1e8393669a2d4a0f54d9a66f086c642463287919a709589092670f26cd3043aa4be69843aa4d34abd50504997c9554a330d1fa3f61e88a0a69824cf70f116a92f8a90fd3dbfd059b821c5f36cfcaf3f4549faff14186a0a25293204a5415fb0f4acad32b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Clash (0x81000800204000000000000000000000, 0x4ff57f940000000000000000000000) :=
  check 9 8 14 0xa124c24d2a9b031ccd164fc8b46e222669949849cad13081a28db3350bbc132b340e522571144c29e2289ca414737a094f1f77c141ee065985992a0a2958e9e4a14dbd40ea9499494a6606489121d44a4892aa649128d264a425267779f459a6423a8144a528b50bf40ea08f97ce6934c9026104d0a744bd4ea52853a044c4c2992952b217e84bd270547414a4ba4cfaa30a551c6c26447d16a58e849c8424c9251c14fda0c4ddeab00509568a6d8ea65660b3a0c14426064ba553609751a2628e224d2cc8984aa76669308dace661d5324e86d27502a106f338369f4914c84aa4c47d124bc0cb384c15deb102472d8ea644752a09932c76268b499427a8102934c822667113c9431d3d552050a263e49c749485894b1d99850bf69652c39c7d57137782654b412845284aa24a53c8295026509bc7e8a4a61ea728448e3f093d82564644a6563053d606b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Clash (0x401000800204000000000000000000000, 0x804ff57f940000000000000000000000) :=
  check 9 10 18 0xd304ec3e77031268793ab31a619d26ef0936989b34e0624dde7d081b4d2a206d35993f34c2744ea46069377a6422aeb918eb4d9a6224973ac09bd14fe95a882565b1f69c8e0644c87c8c87a6cd3598eb25cd323e3ac69c56561124bb4e5e9377c2424d322127708fcbe83076984fe3f13869130b679030a4d12224754b87952b4c44c34d028f1bd127592e1e41e4eb899468f294294f2973b825f1f69a5a892c5267d2264a92622479528294ee49d165e8b094c3d3f9591169843d4b1124e8299044bf45b698224b71f08997c4626a72262224452d448b14fc489469d8ad1e565144ea5c8aa7f47147130914b9151ee8ed38f828b15a1c7c40a8422b432dc449328a11f40d151124d1224d2e444a3d15159f9231308f08f88a5a891ec912d926d309da3812a89a8d162296a2aeb97c25deab11f14a7702767e52cee3e8b899d60934ac8c88c4d3204896d114ac8d135390d21aa50f544899116a53ca543086194869cc5092963e8111308b7aa7f1f449142051e4e824e1f294b4528a54093b1f4583acf34728e506631f445238481b51e1fc2fa3cea529e44e91e48cbe5284ec3cde81539ec34d024e87aa55323ac51e6f2344c226471f84ac60615e3bd0c23a89132eb22a9a5354a0918acb43ad42103151233f1113b9268abad5637cbe1313051dd70924622514912833f26ea5948a39ec378a7424f62650958a2426e7b2c652a58fc0ddeb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Clash (0x1000800204000000000000000000000, 0x4804ff57f940000000000000000000000) :=
  check 7 11 15 0x10744c29e2a116ab7aa541428912f53c54993ae1e89a0e1d6849d5ea10728c5414f233abd642a908ac3dd6ef40c8f933224913b95e1627515ea5818a52430377849ccc558ab24e6669c4cef099d14ea0df3352c0d161139192a3f2bc819de528a5579bc5292a0ea55499eaab4c82a4266c27926cab9fbac25421d2aab9f86f779a71306f4c816e83453a84dcfcef52c0d4f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Clash (0x1001800024000000000000000000000, 0x42857fb40000000000000000000000) :=
  check 7 10 11 0x10310a1ee4a91089bf4dd45837a3e8b9293e9907f459322ae2e09fc4d1725838990793f9632527cfd81a9410a9f22628a2cab5282964a86a15621170740d32e713a133258389d26445c4ca964a7aa2c869ea3d63e4fc0e421fc07f8dc1e4a9158823a9945ccc152154de8fa65164343dac523250de162913f91706f4c835cfd128fa2c917ea9626e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Clash (0x1001800005000000000000000000000, 0x42857fb60000000000000000000000) :=
  check 8 8 13 0x44875c752605583c54f52271d3a486a0e3ad07898758ec3ae5e733582accd1774c4516750de0a775c3422f0737516ff3ccd623ca710d88a068b9070e683b75fe8b8982273388c341e73f88c54f574a340af75ba6228181cc3aa2e421167135c45039288ea2eff6e88b1ba1c6426b235ea9902dc960e7f837c6c3d6368924c4960e8b90892bcc458997a84bd328f24c39a2e4b073584c90d2432535a3ca092f44a2e26e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Clash (0x1001800004000000000000000000000, 0x42857fb61000000000000000000000) :=
  check 9 10 18 0x58a449d12248c99c1e228e889a3dce6f091899624fdc317089076991ce8f08f1fe4249562939d89d13a52c5c58a6439e4a8f0793186352837a4562a78d81e4ea8f24c23e269eb9c276261d3297ea4b173d842922123119291f8b9ec7e91d1e6b19287ea4a7f8b9130e725474f54cc6cef0303d9ba8f11f2aa6447e4a0ca790a21ae5a1fc8f75a25baa50514793249849471288279c6872f7ab860e14add454a083f93c54e2270a826b92847c44a56ec1de6266991d489a9407183a4cea0f31d9854b1514a11d294ea4ccbe6e09383a5ee147483a64e2f57f87591411aa5455bae90a5a481fcd6296823dc8414ae135cbc7089793cd61c27b3fc4e4a1215291494a344c9133a4449ec8d52c45bb0709b9baf33c91908a9ba9408d309124552b744be0e41c14b073093325229074eb862674bf42962a8ca3a2528ea95ba0a53da3b159093110a8fa948e89f9ad4a838a4cfe668fbf447d1a4c88d10a3d8fe469154add89bfe2e1d713024b3f90c4d1e44c89bad0746c4435921099a44ba3591f2f8383f89d3d9c425e9d42a2626e1868949078bbf4264da52c74e711a4ccf50d14a41ca58893b869fe2943fe7683b85ea45e3b21086cfc83b9d17929c22643fe62e1445fa24a990f33f0754e9ec328ff909214c8f2a58ec4c4861a7aba6068b0dd22e6e117152963e1d7279288ea64232751d9123c888c5470bd47938a2dfe1251d6e91e4b146e22f308fc564223e6e9ed62ff8b82c50aa74948b045a348dc44f229c9358b9ce18692314a7b12c29ca28b045a9d1a4ccf44dca77a845c449992852c962e22d272121a7aba41fc9d9291b9194a3dac6069f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Clash (0x1010800014000000000000000000000, 0x42957fb40000000000000000000000) :=
  check 8 8 16 0xdafb035c35ce50a242260a2253e08d9f6a1929b5ca6ea6424e2e53882984a72d85b20ee737822eb38ea0b0305f30a4e7224c14f1d9ec0cfb41c3ed26dd9483fe363dc8c0b63d90606b384835b9d120838ee7b0339c375f6931ad329513e07d9fd4b2d72a3a14f0d13ea58c8395264ac8c4a9430784814b418f9bc1ee3e83c5c1f6474f8536269f08a9537c34a744a14284fe429f620a7f3953294a741ee2e11f16e36770ff3b8b67b598739fc3da25091093d83d92b414263f031ce0893dc7e2e1ec3d9b6124cace0a20a772cc3ed1240e1253a5442841df67f3b9273303b9673b424b622e4a9bd250db093dc7e1a20a86b9c2d932214529665b264ff1b14afb083c95173ecb224e9324f03207291072ce931f849edca91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Clash (0x1010800004800000000000000000000, 0x42957fb50000000000000000000000) :=
  check 7 8 14 0x1262162e4e8869649945c40a149d4a842a95ca10b13375526b07ea162613e73c0c222414fc7e0a0ea4f1fd2a207211fb134144aa4418dea7390a10b1333905484953aa254a23efd6ea2c445e608999916850fd8fb9c8fbce1a72aac819217a90a49886a1486c44898f54aca54a22c22e2249c5dbafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Clash (0x1010800004040000000000000000000, 0x42957fb50800000000000000000000) :=
  check 8 9 17 0x1ba8b116850934c82ad1313429ac25f07869668b849c1cb3224dd908264fe6b0e7599128b2ae275522e0ab3b8d6458693e6e9ce0ee49c34dd54a544982e8d7078c8526330786b940f70d20683b94f52e885095489dc1452a9f0f590acc0ef0d3f52b3329212fa4a4521a0850d6681c14fd4352a4284ac34255ff210514a90341e43417aa2c22c9f8983dc34fd4a83f9ac4f9663b92a7b06f398733b90a8b82c5d1215e6b2548690735a422dc5c374d610d3796d2a8984ab75133d6428b54822e067122f1311b5992620a395ce7106d82c4d161eb215597441d520b3829c6420933aa0b4b8b86d2cdca6b4cc7c7d8ea555ba7e8041d165d81d0512107458f641dba9ba25f7217a854bfd1940dca22e772421ee061cf07459217dbd4fd0896e9ea242f5375168eaa52b29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Clash (0x1010800004000000000000000000000, 0x42957fb50840000000000000000000) :=
  check 9 10 15 0x94c5d2122e11685529530d4f450bf44888b52875484a56e88b20620e7145850d16714cc85ea5d03d643076e83d6428b2cd32559172268b2cd4a6b05065257c860e41e06057d2e13170505e68b9de0f216e839d673309d9de43177e8358f6852bc27d0a2ccaba081ad0b4b8b9526f07b2ce9655c247a9ce4293b339528ba2e1a9509120e770fe9f2ce1a908529671b8192f09590d0c1de42ff27c21b3b3793ee725a296421cf0d97859a45212434383d051608b3b8774a95f210af8dc0d3225a9188dd049f81ace1227cb30fe6b0a5204732689f2550a579ec83852e0e989365e292912544a9dc853d93e8b8bc14425ca0dd45c1cf545c0a1c1cdaf53887f27c54abdbafb908810dafb0f67dc2441d093084fa250941df6af0dd8487ea24424e27b39dfe8b0897d8e745aa52a1ce7fb950d08b83822dea894945f376820fe8b3d8a9127839fe8b1ecd72104fa162e1cf2527e7b0ff0745848686711024f9070ce7b27d1717449038481172144d051d39d33050579ad022bd125582bcd655d2e125484a5ba3dc241edfe1ee0e799fa73a2473aa51615e6b0dd8e8e573a2cab4ca563e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Clash (0x1004800004000000000000000000000, 0x43957fb40000000000000000000000) :=
  check 9 9 17 0x93bac9491224d5e0b6a73c92997bec295d209f3ac54f21267509f759157da3ef523ea544a2c12675214284f274c56b244ceb848b108d53889589fc855289329452c4caa83ca362a52ba51622c58a2aeb0a596852c840aa52d4cfeb144e520f2b18abed3f17045e2aeb3facc45845ccc2062ae94989958b94255264e87a83d4e66b4992b294c884a044aa348b07a92a8194a743f83ca364a1dd32b1598990fb94c541427b27e528ec7c14a50d0e52889fa47c1fe3e50ca53b130711138f82ac7cfb44e52891029d3b87ea34133438fc7411a8b338f60fb40d2cfe26672116ab8382363f4b7eca526950995987b4f88dccd3a04c9ccee6b2840f31540852ca51b599ec930934f92a4e815653378abecfeb18b81e51a951f62220fb97aa6528107354a64d6252812652a930255268b8ef3112af51ea9994a7446932284774e9262367d9dc930a58d8a17d9271709394a22993fac5caff0994a88d13a998389f11594bf51d2c411f4595e521267f58c1c24d123c8934094a0f33b1268b0f29287952bed3f1190929284af14e4e844c46824563a1112da2c8abac8abed3f2107ea36820af3cc54a78e91f107a493a8f9dca715222d1a3f87f4fa4c8d83fa4df6af94a5414aab4549f459d623e4512a8d2960ee912624c18d4a8aa845662a2254b1147cfe1dc3184cbed262d9fd2a05b3f93a0ff418abeceb4fac62ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Clash (0x1040800004000000000000000000000, 0x43d57fb40000000000000000000000) :=
  check 9 10 16 0x22c1572f9981fd164cd6dd2930734cac448d26049c8e4a052c5e6e7f74ced1b58c0c849438f93203dcc6831f2653a0e945cc422e3e252794fa954e2771148d1714f0d0b31670945cf60f652d05098dc7d6222ee91229908ba488122e91749329d08ba487f1262052b1774c54095599ee961fc778d80e98f9be967b46e2e4cac60f053ec12af54444163f094088d0b3469027709f82c44a1142a53c81529546845c1d334109a48e1225533050fb9282faa4d621331828a92652b290f53ec254e30940845cbc9554c55263ec1271540c9a40e6e388614acc43ee5e4abd425f1f9491f8bc144843b9e5054892124b297aa653a1671b24c24e128b9326b0f2122679b92a254919670545e127b0958b895849330722a26566222993584ca527f129264ee3face3647c45ca679424212b3165224a8613b90949ca4f72510a213154a4f6117839fc9d24526fb58bfc4a52a4260a2130520e24b294690552a548b3c9422128d11699099579166b057a049940e529512222b1f849074ca070549845bfc8384a5171f48c141c4559e50548a653a099416966b14b4fa2c0559e62aa54461a08d98ca5112661214a84c7e0b1b09898e364594b035384688fa44b625447e1a8196cfe12b0d0853cc94994fcec529074c94e13a9310aa7a59ac2963e4249b8b695244c64c83fe5216e129527499358a51bd09079429328498d3e4150d21a21a9527e131520aa553c6d62e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Clash (0x1000800004000000000000000000000, 0x47d57fb40000000000000000000000) :=
  check 9 9 18 0x45d5e0ea8153845e767f58c342c61a4c91f133a4c551345844e428b2cd0d55c1c53c0c22e424ce2e1095982354b0d8b9fd6201525b2c962750b140a96670d3d54eeb0b1426269188ac1d139f8276261eb0745c7c1232d445d6a7869230913bc4c49e26eb02452b2fa5a461222ae6257d8c3dac4a725a10258c74913d92d919121233f98a76271f25a15f31a1849c2496c1cb17594f158b94103fa2491c5c1fc9144c24f62951745c7c4fd1745a9c265179d8a52264b63f17123a3a4e8fc24f6b181c1424f218891108b09f8fa4ea788c8509162102ab3ae2229281156952a44eac60f178aa061171148d1f8284b62eb111d4e9238491509175ac62e5f11622e3e1d71758cdc2052645d6205b9d9566f22e3e2c62a95023cd6758fe2222cab1169f23d26a786bcc4e94e22c1bc8b409074ca744153ab15985287f4e9131f11214c3f9054ec4c1d53a52852a24913fa563e8b23a58c240a58aa04d61172f899e618c8e9e49d27e3f87f52a042953e105969fe2679a2c5b116ab8fa9e1a41446482ca4a545a9c2dac606e7 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1000800004000000000000000000000, 0x428556040000000000000000000000) :=
  (branch 96 (branch 109 (branch 88 (branch 125 block0 (branch 62 block1 (branch 139 block2 (branch 146 block3 block4)))) (branch 93 (branch 69 (branch 126 block5 block6) (branch 62 block7 (branch 139 (branch 55 block8 block9) (branch 55 block10 block11)))) (branch 123 (branch 125 block12 (branch 146 (branch 62 block13 (branch 55 block14 block15)) block16)) (branch 78 (branch 64 block17 block18) (branch 73 (branch 138 (branch 81 block19 (branch 135 block20 block21)) (branch 143 (branch 139 block22 (branch 146 block23 block24)) (branch 110 block25 (branch 77 block26 block27)))) block28))))) (branch 112 (branch 88 (branch 68 block29 (branch 124 block30 block31)) (branch 93 (branch 82 block32 (branch 73 block33 (branch 70 block34 block35))) (branch 123 (branch 73 block36 block37) (branch 83 (branch 82 block38 (branch 79 block39 block40)) (branch 78 block41 (branch 73 (branch 143 block42 block43) block44)))))) (branch 88 (branch 115 (branch 114 block45 (branch 122 block46 (branch 130 block47 (branch 138 block48 block49)))) (branch 121 (branch 110 block50 (branch 130 block51 (branch 134 block52 (branch 138 block53 block54)))) (branch 127 (branch 105 block55 (branch 119 block56 (branch 77 (branch 140 block57 block58) block59))) (branch 124 (branch 79 block60 (branch 73 block61 (branch 67 block62 block63))) (branch 132 block64 block65))))) (branch 115 (branch 82 (branch 93 block66 block67) (branch 70 (branch 93 block68 (branch 73 block69 block70)) (branch 79 (branch 83 block71 (branch 78 block72 (branch 73 block73 block74))) (branch 124 (branch 126 block75 block76) (branch 130 block77 (branch 136 block78 block79)))))) (branch 82 (branch 121 (branch 83 block80 block81) (branch 124 (branch 93 block82 block83) (branch 93 block84 block85))) (branch 124 (branch 83 block86 (branch 78 block87 (branch 123 block88 block89))) (branch 130 block90 (branch 70 block91 (branch 136 block92 (branch 64 block93 block94)))))))))) (branch 92 (branch 101 (branch 93 block95 (branch 108 block96 (branch 88 (branch 81 block97 block98) (branch 123 block99 (branch 138 block100 (branch 143 (branch 78 block101 (branch 73 block102 block103)) block104)))))) (branch 99 (branch 109 (branch 84 block105 (branch 70 block106 block107)) (branch 88 block108 (branch 82 block109 block110))) (branch 105 (branch 112 (branch 114 block111 (branch 84 block112 (branch 74 block113 block114))) (branch 115 (branch 88 block115 block116) (branch 121 (branch 84 block117 (branch 74 block118 block119)) (branch 127 (branch 88 block120 (branch 91 block121 (branch 85 block122 block123))) (branch 130 (branch 91 block124 (branch 85 block125 block126)) block127))))) (branch 95 (branch 93 (branch 112 block128 (branch 109 block129 block130)) (branch 108 block131 (branch 88 block132 (branch 123 block133 (branch 138 block134 block135))))) (branch 93 (branch 109 (branch 112 block136 (branch 119 block137 (branch 84 block138 (branch 70 (branch 140 block139 block140) block141)))) (branch 112 (branch 114 block142 (branch 84 block143 (branch 119 block144 (branch 69 block145 block146)))) (branch 115 (branch 114 block147 (branch 84 block148 (branch 119 block149 block150))) (branch 88 (branch 124 block151 block152) (branch 85 (branch 124 block153 block154) block155))))) (branch 85 (branch 108 block156 (branch 81 (branch 88 block157 block158) (branch 75 (branch 88 block159 (branch 83 block160 block161)) block162))) (branch 81 (branch 88 (branch 112 block163 (branch 119 block164 block165)) (branch 82 (branch 108 block166 block167) (branch 79 block168 (branch 73 block169 block170)))) (branch 109 (branch 87 (branch 123 block171 (branch 138 block172 block173)) (branch 91 block174 (branch 83 block175 block176))) (branch 117 (branch 91 block177 block178) (branch 121 (branch 69 (branch 91 block179 block180) block181) (branch 125 block182 (branch 73 block183 block184)))))))))))) (branch 101 (branch 108 (branch 112 (branch 122 block185 (branch 126 block186 (branch 134 (branch 146 block187 block188) (branch 142 block189 block190)))) (branch 121 (branch 88 block191 (branch 76 block192 block193)) (branch 124 (branch 91 block194 (branch 85 block195 block196)) block197))) (branch 110 (branch 109 (branch 83 block198 (branch 88 block199 block200)) (branch 112 (branch 93 block201 block202) (branch 121 block203 block204))) (branch 112 (branch 93 (branch 91 block205 (branch 73 block206 (branch 67 block207 block208))) (branch 88 block209 (branch 83 (branch 143 block210 (branch 148 block211 (branch 153 block212 block213))) (branch 78 (branch 143 block214 (branch 148 block215 block216)) (branch 73 (branch 143 block217 block218) block219))))) (branch 109 (branch 123 block220 block221) (branch 115 (branch 93 block222 (branch 83 block223 block224)) block225))))) (branch 99 (branch 108 (branch 121 (branch 126 block226 (branch 138 block227 (branch 142 block228 block229))) (branch 124 (branch 85 block230 block231) (branch 88 block232 (branch 82 block233 block234)))) (branch 110 (branch 109 (branch 93 block235 block236) block237) (branch 114 (branch 109 (branch 93 block238 (branch 88 block239 block240)) (branch 124 block241 (branch 127 block242 block243))) (branch 109 block244 (branch 121 block245 block246))))) (branch 95 (branch 108 (branch 112 (branch 105 block247 (branch 93 block248 (branch 125 block249 block250))) (branch 124 (branch 91 block251 block252) (branch 115 block253 block254))) (branch 110 (branch 109 block255 (branch 112 block256 (branch 121 block257 block258))) (branch 112 (branch 93 (branch 137 (branch 73 block259 block260) (branch 125 block261 (branch 123 block262 (branch 127 block263 block264)))) (branch 88 block265 (branch 123 block266 (branch 73 block267 block268)))) (branch 114 (branch 88 block269 (branch 82 block270 (branch 124 block271 block272))) (branch 47 block273 (branch 155 (branch 38 block274 block275) block276)))))) (branch 93 (branch 112 (branch 105 (branch 88 block277 (branch 123 block278 (branch 130 block279 (branch 137 block280 block281)))) (branch 108 (branch 122 block282 (branch 146 (branch 125 block283 block284) block285)) (branch 109 (branch 123 block286 (branch 119 block287 (branch 127 (branch 122 block288 (branch 114 block289 block290)) (branch 129 (branch 126 block291 block292) (branch 135 block293 block294))))) (branch 91 (branch 88 block295 (branch 67 block296 (branch 130 block297 block298))) (branch 88 (branch 89 block299 (branch 114 block300 (branch 119 block301 block302))) (branch 85 (branch 114 block303 (branch 119 block304 block305)) (branch 73 (branch 81 block306 (branch 67 block307 (branch 123 block308 (branch 130 block309 block310)))) (branch 67 (branch 115 block311 (branch 127 block312 (branch 139 block313 block314))) (branch 82 (branch 115 block315 (branch 127 block316 block317)) (branch 76 (branch 115 block318 (branch 127 block319 block320)) (branch 115 block321 (branch 127 block322 block323)))))))))))) (branch 108 (branch 115 (branch 126 block324 (branch 134 block325 (branch 138 block326 block327))) (branch 124 (branch 82 (branch 126 block328 (branch 110 block329 block330)) (branch 91 block331 block332)) (branch 127 (branch 88 block333 block334) block335))) (branch 110 (branch 109 (branch 83 block336 (branch 69 block337 (branch 139 block338 block339))) (branch 124 (branch 91 block340 (branch 85 block341 block342)) block343)) (branch 114 (branch 109 (branch 91 block344 (branch 84 block345 block346)) (branch 115 (branch 81 block347 (branch 63 block348 (branch 54 block349 (branch 153 block350 block351)))) (branch 91 (branch 127 block352 block353) (branch 88 (branch 127 block354 block355) (branch 85 block356 block357))))) (branch 109 (branch 126 block358 (branch 91 block359 block360)) (branch 115 (branch 119 block361 (branch 129 block362 block363)) (branch 127 block364 (branch 130 block365 block366)))))))) (branch 108 (branch 89 block367 (branch 84 block368 block369)) (branch 112 (branch 88 block370 (branch 83 block371 (branch 78 block372 block373))) (branch 110 block374 (branch 114 block375 block376))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = false) (h98 : c 98 = false)
    (h90 : c 90 = false) (h86 : c 86 = true) (h97 : c 97 = false)
    (h100 : c 100 = false) : Goal 202 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x1000800004000000000000000000000 : Nat).testBit i.val = true →
        i.val = 86 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h86
    · exact h107
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x428556040000000000000000000000 : Nat).testBit i.val = true →
        i.val = 90 ∨ i.val = 97 ∨ i.val = 98 ∨ i.val = 100 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 106 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h90
    · exact h97
    · exact h98
    · exact h100
    · exact h102
    · exact h104
    · exact h106
    · exact h111
    · exact h113
    · exact h118

end OMA.APpair50a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair50a

def c (i : ℕ) : Bool := (0x4000a0142000500c0023000a0100448600850100190004a000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = false ∧
    c 98 = false ∧ c 90 = false ∧ c 86 = true ∧ c 97 = false ∧
    c 100 = false ∧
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

end Tightpair50a

namespace OMA.APpair50b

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 194 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 194 c j (z.red, z.blue) := by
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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 194 c → Valid 194 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 194)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
  intro c hn hs
  have hN : 194 ≤ 218 := by decide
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
    have hvm : ValidM 194 c g j
        (Nat.land (unpack height code s).red (tiles g (low 194)),
         Nat.land (unpack height code s).blue (tiles g (low 194))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact closed_false hN hj' hj (advance_sound hN hj' hn rounds _ hvm).1 h

lemma branch (p : Nat) {r b : Nat}
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Clash (0x1000c83000200000000000000000000, 0x428144200000000000000000000000) :=
  check 9 9 17 0x2948d1261e4a581c040d26552bd43c881888e58081e4ff3307f3ca043281e4fe8c9954a4ebbdea9b00fd40bbdea654c93aa701a51ae5498ef03be564334ad4f988893ad491bbc22c924ca349d818492044a5ca48ddea5053a049291a53b961e930939496a0b2b53a85b4e88f08d4ba049eb949a0875a93246b9426a8da3a6611a5b11a9387a2cbe09a814a42056a631328d92846d2c93a2c5a8b5478794c90e1851a22d3b2b77c0e320ba5293608d9dc3d267fb94ef043ad5ca0b68b21cc648dde05d248692f90e8b065465352db951b0380899c6417cb63ca2c99099a06324644ee031d7e834a749770c0c4ca4a1644c9963288888a94f2ef7a9f40db0f0ce5b7aa221365b4441fe66f54040be7f405ea88c3d1613b8893b80a36f74f91907fc76331111625c8d95819c9b2b7f9ee9354929094cd4fb110a795916236029309b1366908b54a4e62ff10149a22f77288b21e6725c4585499e1e5f063234fa8483396dc209f2a48b9ed1c9d83cb851654c3c2773da39ff492fc648b84bd263223af745c2f9e49770bd40c67d21e8b27e3208bc266a6d035cd6129f46a4f0181827e47054643a93e09980c8d338c84b4fe538752051e3cd2e2ef50757a93e047a0646459fe7d0204cf4b91bd4919233c91ae18cc0c4f4f59b83d4d6f79193d27b2316e071177a244381952e7b1e4ba10f95a1cfa09b43a74044606473da243da1c2266a8d95895a1d366377840cae650f9439f48d81125d1f4f7358797c8f04acf7353382e9f46981a344790e9b03e99c87a581f4bb150678a91eff998113353ec6606ef45887a073d12e44440e7a779a5190879b8bf1d2e9e48d1193bcb61fe5b468339e45b4b9314750e05392e5e19dfe7ccac0bf2b8ea3303499d552a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x1000c83000000000000000000000000, 0x428144200200000000000000000000) :=
  check 9 9 17 0x20c4d9c4498ee7d0ef45822cef1740cda1167d26dcb011de3bd1687a06f50eea121e28416cfae53ed2e10f8b87abf501779a40eea1468ca11546924fd3ec64959de799ac779117aa320f521c5cef3e877509e5172f004eced0693839c4a19487711a9703bc753ea1818a111597a6dde0833b84a4ef1b4d89b49a070172bdc798e5878f301b61f2b44b949f3be0a2370f43a9c0fd2ea041753e0feef888ee794d81fcee49bdc870a5174ef1910ea738819e571d206043c6e065b94c1c1e6530f00b66f3ca14812684fbec25d1d7da5619c83a2c7f709344dd163f97c7ba06ef2ec443386545849c252e41c4ad270f359070b70f43884a3a7726c1dcde878fb46a4def3102acf49d4090f0be77cf4819de8d35825e568d02dcf4bb113c80b70f40cef8897440a7437a350f19448670898781c632751ddf69726c16e0e13a7187a2c1fe8189e975f6971fe8390712f2f99a2c6e11d428ff49c0c27d0a11d4f8df332ea2cb608d97e7a5d03a974c6458e2970de38a4e1e7904ae67073bd164b825c8b95ccc0ea5f8c907929de5b8184ea5c6709d29c6c8188197e765388ecfe365b10a468ba838e28b87a1c13cc62252e8186312581a4c9f7d888a0f334dbdd42a91037e821e068f80822e06779ac3b9028744887040c6477a250e10992c151f034e8103118ca028b528708754950238a027d113050e13b90144bdc888829dd117b9fe2242364af741606e54b80b33b3edee77214234d61ad1643a3d3e0b66307d224b7191017ba5c8f20a24b0546606253052328738a2c2c88c9d48502c97632718ea7c3e93a4bc40d3b0545bbd42b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x1200c81000100000000000000000000, 0x428146200000000000000000000000) :=
  check 9 7 16 0xb5779f29f1f22a44e9dc837da6c27413a5f3a8eea97d8fa930f9578af5283baa5261197d9c53e8b09f4983bd4a8b979032231712d77adcb245c4b62e4cc643ecf62e91949adc7d7c802ec45f68c9352607749975173d038a4e06878499c424e073d7dc7552791de47df25482572549aa61e16a831ec0479bc8b99cad529308e9df253dade068707ca2efb04ecf5257d9de8b9eb035b83e51aaf418f329422e63879f22a60679abd162a45b8faf93d45b897aa48d9585bcf5f30f0f3a38f611da3bed6f0349a5446892adc8d08d57a2e0608b2ec9c9b2353e22c40d6e5391420c29d072398a4a5977849adc45ca48b9e52a0779a64b177cc1413a7f3d91a24b0543c82a342761e82c5d2a0759282dd1a7f8bc3d520c68905a912752364613644ce4f58bc15de0494f7278298c7a9255b91a9508745a4aa90998f8234fa4c99c96a0e462d60a08745cb622ef8180459a622ef464b73292a0ef464f65bc5cbb2d0a90414a9864a24c5d459328d07f8b8879a5164aa74256ef1762e87a322330f4987f24a6126c75889f5f2a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x5200c81000000000000000000000000, 0x428146200100000000000000000000) :=
  check 9 8 18 0x1e54a930f2a31055794e710af28e7a0daa74496214f2382a6c0e6b74d84dabcf253814e7391c260a044c4509212af4d91e7d09196c834da75621124c9b44ca128c9f408f9bd4632fd1367927443d3a03ecbea3194d53b7e84f0faaf4da0d461741e4c6af0e6b709b5396f0502250319265fa8483f49a891f4a773a1e136a5225053c844d44829fc4c94a9b41a8d160637d87b7e85195efd3cd243783f4ce735387ec447ea05460459bd3663222a35ba24147357e9f6994ac5c2332f23ea722e2213aa308199ac6124bc7d84a9e48928e3a25449a9c45a8cdb1109328e4f051361372396882a9d3b0995822cf220d5f2f08953c140892ecd48cbed0596852bee3a0fb8ca0c954eac41e51e4441edce792652a105459327f1321029922e5e57bf506a38ba7c45823d0f1d0f29549810261266328358840a4c2c4f69f26404199cc6599a9177e93295578810be8909d408f65893e8309a97d129291e4a85f254f2631061332d46452902791499a84cd2e5a838bbf546414b1071829175196289022eaf459bcb228c8bac512955bc0c1069f9991f5196e041a95364fcbc449329502dc991fa266a14a4c9034b14a4c88f40cde3210252c64f24b45466a08f97a04a58cd2d06a38b8b110612a448f241d2e3ea32de062dc4e5020959e9349d44a9c16f2f44c5e0a0de4596214641c7c195464e52a42c8d4e4d11712b82946a74494a6d1233f8225033d2554e12a79162835194a7d10620d4e5b897c5d2751bf622ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x1200c81000004000000000000000000, 0x4428146200100000000000000000000) :=
  check 8 8 13 0x96be458c442a606888224f637c5c499460f7174d9f48ba9dfb1f052cb43e94afd8b82a65efd88bec24d525b844606a32bcfa137114cc40e66a9081aa4a388bbd161f2fd22287aa41be0a0df0f54cac828919bc8788bbd4e46c13a9340e530f445f73d16e29c3cd164d96e25253a2c999aaa4378b73bbbdfa127351f72b45c28e2f1d87809b2693b2b44a9c44c5e0b3115e5186d3294a2bc9f0934da95060e730c8c9303ec8e1e24e06af21e81a951a038abe067d0935390357881abd07392c8256a346c3c28ddf0326d3204ea6cef1711151835a35270f14a8ec0d521467d0777796e57c5c0e6a72bca93790711415f325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x1200c81000000100000000000000000, 0x4428146200104000000000000000000) :=
  check 9 8 15 0x11f40a8cb109b7d89d3f54e9f116021cbe938e9be067e81d5fa8728d4e0499e62345049c3e071d7daa4458fa5a84eadca32a65216aa381851ad60a03e9e5f62156e9b01bc5d91a6df645aa4b512310254ac49a7e82dbf50ea708fa9d06328439e4fa3f48f9627d5aa8e22ef0a72dc8182873c244165a475ce4ea2d461362d54653bf4246a7274a396c15de0834ec1445dcea34f839cca8b2129311a1ddfa849ac0defd8da1e87053b9dfa09326c251aa354cc40f6871de9b24d6e1069f538329368b212931fa04d96e7aef1c5f6849ac1dd6e4d8fb498554762279256252fd4454e84a1d520fae71fa2133573a2281091a0e1288a7c195fa878fd53a12a9045e964d8fbbc2d5fa4e8474251743cbe11d424da459029d4184a5119e88b9a9f5df035180832ecb61288a7c848fb889cea93bc0da834f816b3d3ebbc8351c0d6319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x1200c81000000000000000000000000, 0x4428146200104100000000000000000) :=
  check 9 8 17 0x22c7395e116a53c96211797a9417502b50811b5f61b56ab12d82056a5b43a7c2129f11a7eabe2e236067c9de0a57388b57c5cef9b90ea30792c5521cc4cad47e9e4a507ead606872c53e294779092964621d0703041bf62e162a542606e751a3c3e4e61defd529464c9620ef52952fd4263e102102ef5896e3f54a5b88846903093f422efd9baa55e9b10214ae743884a648151823d524d099969526d58a9c136b784881a94a913e52a350e13e2045bbe55e8d094ad6067394e9d8284da94af1261266f4daa4077bf63eb54f9173e55e2a44f83cbed529339d1e0a527692fb47caf046bf55e8b4dcbc54884a6c9f3b94e20684a7dce040e3b2b37aa526878c9c45a94a538f940cb543881039d164090eb53188e4e93246c0d090ea47d1746a224ebe54609d588a68757eabd1139d46810da1e55e4e96a588871621ed3a8108758a4a1028b21d6a631028d51c0c137238888ba9c40a8ca5147111ddfa2532b47c2d51e4693b2381bbc0838ba6c3ca655e1031709339a649d51be6327d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x13000c81000000000000000000000000, 0x628146200000000000000000000000) :=
  check 7 8 13 0x26e666f103999041337ea8e067d133152a381a0a117330939f546a70a9999471f17efb8aa845194e021e669b7eaa49d2fce208728e5a266539472d3a93328cba10e8b4ed647da664cd36419554240c2049b8aa569b845c550640d32a304c9e69eaf10e2bca151a9cfb19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x203000c81000000000000000000000000, 0x10628146200000000000000000000000) :=
  check 9 8 17 0x1029922c20d02b541cb10294da6f969337e8af13aa39ea542d44156a8b1160fa8b46952a38d8224959398c3ca5271266a98e85fa4c5a9eca32a63e0a92da4c8b83a8404bcb546b184822d2f33112b550858abc2050e458408d68b46a8c205464994215e5fa8ca5284c62bc7e88940a8cb546934fa045ad5429f2bc318b54582d4b66d22d092651250a8c4ae668496abf2f849ccc22d4222d3e08999aa5268709f52afce21466d0ca5f9f49f163091022853e5fad42d89ec1d3e499ac28cda408509548d3e828d3a8127d32204071529b53a5b102a325caf02867a2957e5b83a7d6b3b03ea8caf0af4f902b59d9ec294f20fa9d0813e82d9954a8d51a2d071912a063439b546037c6d2aaf28423a14a8d8ccee9e93a8d161b417e458ec64a7845a555e4f88951bf48d4c81b632b10589f4da0c66b9aa4ea38480c6872366aa30464bb1d5092323a7114214b3b8ec648d13b8ea3efd41a7c3e8234fa974395e08d8d9fb194752751a2d6b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x3000c81000000000000000000000000, 0x210628146200000000000000000000000) :=
  check 9 8 15 0x1e52e51a6c8d1331d04cbde5245c1c29c45a6c8d518db0501cea39884dcc52b1b7e839d1a4ea8c4bd5e738b5274bf38820e66a344c6612284bf21215f195aa0c5a9ac4ca6c10f338c838975428b83844a8ca12bc1cf1d44848ce29b091a24b645a8d1b090fd5794699116a7146212f725d0a1c55e132a3214f75f94e1331d50ad6021dc932bc24d16fb13601b6325f49c25463894e890af83a542e87da5d264d95e0f2fb415161192ec744163a8b5aa86569f045cae5a24c2bd167dcbce21168708b7395e655384b8938484d975172f08eccd26f729c46dfe12eff5382dcb48d84a8c3fc4ec2502126a70a3589270925a53bee57194487da944c8264a53b9cf2945812e57cfd1653ca49d9acc411651cae5a23efd28e6224c8b23e978ebfc4c8994d9f645c1d2a1ef2b07b9750e9b0a395838a1e2a2563a46e320e31583a2c21d16089339d546a723a115499372d3c88b4abed42a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x21000c81000020000000000000000000, 0x2628146200000000000000000000000) :=
  check 8 8 15 0x852024aac4fd10a2152aef036ac51242837ac52aa91074f83e8718c9e4b17785894c5f880ac4e691c5c91827d133d254995494201f66f3d8893b2358bbe367f0e641827cbb192844065ea53c825f1741a94a74a89f5f810a9536877cb4957e98cbf11122495549ce3607120cca9f2dc232ef5b93e508389431922552790b78da3a1eaa588a5447afe668b236058c6cc7330529626399bd622266a77c888a541426322e368c9024452aa508911281222959e93ab17781c49ba265e5d0fd38826c452aa501767b114483fc452a4eac4a154a5c275621264554a5896d3e0254e7331fe7b112741429d3fc542860e4ce3a4e838c94db2b548a505889d509fe471503fcf51201a4ff2392ac4fa50c45def7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x21000c81000000000000000000000000, 0x2628146200020000000000000000000) :=
  check 9 8 20 0x22632b10e15a85a93b2358a047ea541dd4a225623dc1f5eeb527444ac5022952aef3e41073cd2e061ef2f4b8a63f848c196b2849ea5293b3f0db172d811e5b25cec47c751706d8ca95c3030f7368f73f92e4ebbd620f742a2250bbc0a536ac632059589ee5b80943035aa7c87888bbd62a703d54a9529ca101dcf24acf542f987818c772da843d542952c606b7050ccc41c451b778a15491d0a599a0c732253e1de835b82163639d4c87a0c385120898da5c992056b033589f07f4fa847d04450a9f4482f98d42a9029934854488152adcf20961131d444e1818ee750a1958379dcf20cb031dd52a512e1cdea22e731f2973d94252a9c318214ca635493a4750f3f4225fa9d819062a41e52583c0c773d54ab74a89706311d2ec3cf6710953d9fc5083fd42632762e2044f9328891740c6427e224cbf606b50f58b9290b58ec5d0f1295a9177a91d449a606b75fa2c07970a95ee5392907970a94a74583da2c4bd2e45a94a74f84249a38a5c1343b89bcf52e8797542449e424b0f4554244bdc13b3d878ee950795094e224a706f94a2295338358f2890670de3b9a45f2ea840cf11223079993b4461e9545808b424bb2f268e253a244dc87cbc712ea852e23a890384df0792a3a9510f9290f8aa3aa17bcad520a72a6325f9c45b8549fe221fc9d87a542555217f150fb1908d1a553334580a73d2e9e4bf4b8254dea92fc2a64394a2ab707d3c88b13a3e9c57f1987a85f20e31d0e13e9b4469c2f70474f2673887e9c2617aa5408d2f96d128c816e7a8e934710e24ebdd421258ecac893f406d95c963a7108f8ea752aa923219d4280845aa52a4eadc92a3a1f2554ae32474083a7ce32936c644049594a3afd5281de1e9d5bafe0693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x201000c81000300000000000000000000, 0x22628146200000000000000000000000) :=
  check 8 7 14 0x25c468fb2545c2364a0f689112873e8449f56a07b328bb2d10643a74b2ef07b264879685bc5c993a8b71193a9131d5a834c9421cd2994684ca243a912ef0ff21cb68d1354490e4998cfae507920cc21de7526426493259f48d95a360ef2293a7d3d47aa64f6950ea1d62ea90fa4650e34826994952367d05d82a6a5f3d8949f41127d33c451b39c2fa648f02dcb47d30a1dde21d521941950e691ca12924cd4c2499f51a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x201000c81000204000000000000000000, 0x22628146200100000000000000000000) :=
  check 7 9 12 0x14b25088b84f25f94a8b20225c797783cbbdc25f9f43e85f9f63e12e5fc74a512e5f9f64a45045a250624ab75fa740ea8b1f424cb745afc652c88ecac3189598ce1499f51708ea955e49a2cf223b2b0835b896994f71721e5b9c22dd068b44814a659ac5c41c7402699479339ae46ef07ea0e3ae12fd32f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x201000c81000200100000000000000000, 0x22628146200104000000000000000000) :=
  check 9 9 17 0x10511ee123447aa445a4e8e89922dc2469525f1054093e54c7c48c91ad5112228b34822e4f2900b28b9596cf64390248e9f113e88dc448d85bc6cf241a2c9970bbc2dc8b047d52ff96ac61212d84a2e5b7088108f2d88b5f98ce11028d3e87d1268b2fc235c25fc241c86d4696eb50e51172d62263234fa8493d0da8d70d24be0db1d09f4eb84b52dc08e6d2e9024eca5b862e20612234469b4815a96c0818fad4b66b04ea653e5a8e1409ec2f84095c4c97dc25ba2d0613595a3e2474d0f6fd93818d1e811ed167d26a11a4bd3cfa05f269e4a396d161064d39d32e177c642d88f499325b8267178c9fa5b0c6972dd0243c709e4810817e8a4c5d0f7096d1626b17116ff2dc10e6d7f9e424cff7e8459b47d1ef357096cbe1b427c6d8bbf48108ca049f30826a05322671926a40c5d1d45b8445d163dadd0609996bfc9991f4ce464588b7fc650577bd4919234c9235a84c9a42d4b67d7288b93221e364b07d5891a16319848632128d3bd6a5b058cd52784884a34755a9326b368252fda396c9abd4174319b435a366a93c2411b092f90e0db357aa653e26b1746d27041d1e3a9a87d01d4b33b4d68f1d2d84cc5d277abf48dbbc2fcea195ea5aadd1701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x201000c81000200000000000000000000, 0x22628146200104100000000000000000) :=
  check 9 8 16 0x27d1a5a9843690309022cf25b368fd40a943f5321954a0b75aac42d5faa5036984ca4594a34a34b62643691a5296e6543c042062e1d481091bbc26a063284a74c20ef3a93a590757e87b4ea053229429632e116e0a599c65c30f3bc0ba57a5840935c28296f1745bd4234b53087fa472520e120c24596a6d116a90469847254cd4b1528ef03f4cb1936a947902766d3096cca8d808ef2043f5021171d34a943bd0e2951627c6d22e8b41a75ea8f04d5fa9904cbf506a58088306d3ca9427dfa990b75293a810809ac653fd325ba2deabf0b143880ac44d274bf4c843ad4937287ca74b10d6134e71ed3a5a963250e73da0d0213580a648713349e32817e849cd43083a964692051643ad439e322964a46e022332347ac4c60814e91e59073c953a589a414b2339e4a3d602990ff3a87f9d473a053a0be9d5285b5892325ce74cc640da92ac50e21c73a047b4e84d07a92cda409ac41a75324716a2d429f1195a3673ac50e48c5b16a8b4798dde24c19d029d1d4b114f9a8b258cf42d45b22c594793445d4a14a8b21c615a9325f0da0f26d14a812d8971029d2648727843b94813da0c2767a09d9acae6606d5889b4d275321842966a492c41625b479656aef1321326d8e83be564ca7632f57084a6128b3948102d4b749458757290e409a4990f77f92645902f926a424c60939a9fa614082483d30cd5171926a0d23c96dca10e5d24c4ec652d9a47945c051a7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x201000c81000000000000000000000000, 0x22628146200200000000000000000000) :=
  check 9 9 17 0x3bdc27d40446cf295079449422750e24b11274296570f3bcfd4aaa40d27d8d91a47829a34809c438a850e103252260ab5016cf2899e90e23a79508284f26552a0a0ca8f4141c50ea15aa7c1526b9e8ba0baa18282367254d0c5d3852a1f432917475ea1c2752648bbd480a960e95415fa12550c147d5aabc1fae14487752a02578893d60a438fd1077c9ea87224839de385fa87aa43d60a252e13d5faaf026c1e92809eaa54aadc0c25b4650e0ba9f43ce211d44a029713ea11023fd1d8ca022053e2029f50845d026904092c7d1de6b090fa4753e3790319224a14e9c44c84b9d49f2663210e9980bf56a103091292056a879a4f9103190818ca2483a544e51987bd56ebf09d2d84f94d2e133379747d02752f332e9c5160833ba0ef7284bf0bf3ba5c4782aa84ce27c774bcac1c2994a90617e534b9ac5f879508709f41f4f27b87ebfd7ef50bf8c8d3253687924a18430c657e3c9c43ca853e5b08cb850e21d420e188cacf543c670f24cc1d2a8b528439ee6f026cf4b60979e9e51684a241c4b625c4bbdc8d9284b90743ccd16a106b3788ecad0f4951695548464b6a10204b6bf3883e60a675092a54c940f54796d3b090878474b2874a8e2bf4e9128b5b882c944967a7d11627a7d2360e1c4e111d37a2dea07c9ea593792554cf445a36569507b3e88ebd52a82bf55e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x1000c81000000000000000000000000, 0x222628146200000000000000000000000) :=
  check 9 8 16 0x1427d3193a46c3c508a1469114d9c2ff045b9d123f52a95a7c2054e05b459746d1ce424daa723512116e74a845a354214f3d1131111653a8414e44cb5118c825e5a929352a12e751e542ff3de56a9046a541ecd2234fa8b50811b0973a24a104ea5542284957fa1273afe6217f0f0bf3482fcf68b2654254bfe4a2630f1365bafc13646a2dfea12be03170b78085bca63e2262216a919d4b704498e631d1353185f92cfe7d2465ba354217e89026cfb1f26a5421c5b4d8bf5b84d93e3f010449ec9a1ed2a0a953cc5253a81fcea8acc63a10144a6c7f3e87d1019ca2c994951aa17f9010895a90e469323e892c743e9328d7fa85117b898935262a99e829e2f31448112633ea9e330f73b941f56a9281ed124b90243cf472a844f512b588829d125b14e43853c64892d87d254b14bc7c4b63311087458fa21d4e21d6a1fe461747d4b8539ec27a1c2762e4c9fe96a17f84c8992054e8894a0874094b2f053a2e5ee70815ac44ff3ec640b545c45293485b05b2c9d48709b4b96a810a745b9d1f3e84f6228f9f63216a2de529a840a643a96ea797c7c2d48b9a88fcbd3540b9e628909929c97988b79483c9f6221748107d45897539333d73a55fa16a53c65150a77ea4b2922a92bfc09944cc49b04da2dca6946894a464b174ff1257fa2e97b94953ea8602ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x1004c80060000000000000000000000, 0x428145200000000000000000000000) :=
  check 9 8 16 0x879e6a745a0402bd173532ca51d879de80842abc23b1b3ccde40a2e069904188b34c0d3a1c2a72329f2750214b0f3cccb09b035488b09d949eca503b9c47f459a422cfe38c0c2148b9392920ce25d3bca950c841c41424f9bb2cf37f84c854a15fa50bcc2849914245aa4deff8d838a85190d6a901ece2a194a228b10a1c542c314a10a671fe8b548214cea520423f357e87f9a55240cf532132711fc3fcfe1352945aa5431b87881102a5088a2c7f34a84386563d99618501399350718da1e4d09fc74e30145a6413d50c6cfe2843fe4a9593516a981a1c22af37ea0209f799fe5b1161fefd4ec0c3fd0e4eb2e320ff8c9c32b08c9cd3a80c0e1210a7b1f481a05422566b0329ac3ccd645a9d0a81087cacf342a061fe8150a1d5215efd0a12be362a5970f054c7c9a50bfc65884a14cb549c32b23a11932a95fa0d685204875490913a5786b2950236c65c30311b7f843c6c43a2e06ef4ca8c5283f8849fd0aa3079c06069f05196c8b7f9e65250904edfe7996ca352c66069d408fd14a0d2718f83dc6cef0f2141a4236694ebfd0138a2c42a8c2741a50992a3280a3a8b38946236a57ec0d32bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x1004c80041000000000000000000000, 0x428145220000000000000000000000) :=
  check 8 8 14 0x7300d31529a5ca750a1c2151e08187a5d42f70a74291b043a5e56f710eff41d42f309f9e84c9349f47913030959deff2d8ef42884a2481084a061e7fa154e087449fc174c64861e7fa05422148fbf5191122054242bfde614a4ce132546440a2c40a842c63a0be6b1fd4a0d72b7b87784796e32a545822dfe8184a2606a31ee2c4f783848dee589ddf60ee1de0e84bdc1153be46f742bed1eab090a852e359034784b90431c2546424208732066d19612a33dcfd44887a07350269a4e2f7091c0cd68f28d32122731224bd2efb28c11247ccca384a0ef755805544a2c8f35cd4838359cc3fc1cfd4591f215b8ff0949246739c3c8e895c65fe3de06a32ac3fc48ccf0f53a449914607f7b9f6658aa324751981a3d62cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x1004c80040080000000000000000000, 0x428145221000000000000000000000) :=
  check 8 8 15 0x1627d57c1c1de1f522598aa0e38a1215e714cbdc4d53248884c441c57e4188547a04ea1c4244812c8424e2812657f178081c502bf0878c932e14e84ec8c708a54ec6449623090853f506991322943aa3d3a06b52a0d5eb151c0c25e52133034ea120812c9321292dc1d1d50cd48ea13037b848a5d5623c143033da0e4ca1c8e838c1d155084cc7606f745bec243194084fe02975f8912650a22c29506b11c4995781c4b7351ee1223e8baf721e6a409ec4c83eca62a1c47f83a2d42284b10479ed224083da3c8b1c4810813da864e47dfa59038cee023e82da0d3a5f88f5895f190459c4af2866a245029981bcc2fe222fd0a4e8851dc9d0a38888b12b388d6bf23c7781c648b8a31278bafce181c250208bafc6b818fe4596481844607275fc252217e8510e22e6b09d38a2d7f034c84ca1c445f681932970fa38a2d42c3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x1804c80040000000000000000000000, 0x428145221080000000000000000000) :=
  check 8 7 15 0x479d4284d321142870479d63af7047c0c4be7f114552e5b91140c5088da9ca13493287044c0e3af745bec2c5fe1fa818890a21443ac54e4c83fe3efd4749e85b135a8a048722c2166ea57ec45120751f4819591d44bfd4212e810b2a12643f51f3e88152a3a8912b908754aca514a998ebdc8c85297c8f91811eb18c9125b7fa7408f709d6324753250893c451b13252c75128b81a8c23c95a4646099399ac14a296226344a8dfa091224d72f25e0eeb14be369722c42bddf6ab06b3f893c851643822c6b90a3c274a6878181171d50a22ff25623ca105b8ea228945c0d46c3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x1004c80040000000000000000000000, 0xc28145221080000000000000000000) :=
  check 9 8 17 0x23d7ec30a740840a8c2861ec315e20248a0e7b20542f312950883a84de41d025bb2cb208ac46865b929838a1ca5eecb1c249cbf3862212750ca60ec32760af509c6562532783a3207165c65faf33481152ecce0e09e205333b4457ec33ee2e8b087449621c2c311d7b97e8f4c8b10ff5f919588385ef1d7da0c04b4ccd57e909c2c304793544c75ee90b2d2e474475ee4ea228707fc24fe9938424e634488ea24997b88ca0d254eac5461ef1d058c65fe0ff194c82c87f4eac41fc719aa64fd5780717bcd5331d4852ecb17e4fd0e0992266a875094a1c269111232ff8da56bf4bb0cee1432106350ac41217ec66762c5f68311f4866a1c632bf1ee225420c24e9a434a328488c955e6873dd2ecb21213aa11dc47c641e65b9d8195333513d889ff198dafd2e05fcd5129708da666a0b71b8cbcc11f199ab850ec3088a245f90f193e831a24971fcbf5288c9f5c2112a5484e17b8471fca5232e14e82d9333fc6492c44ff04ec8e32e184a8d0211f210977ba250913abf14a4b823c814bafd13190ea1d54652841abd221f41ec812cc046950808f8cd0d7e7ba5ca5087b0ca52b97e2227517e812963280a8d1263034a5e3250846602992568ca42974388ec04266368ea129721247532af7b83a91140a2420632465097fa741a49192a121a6321bc8ca25018e8770409d49da1c95197fa657e710bf5182057e9d28c51a84b20755797e91284d22329d294444818ca8d120d6af30c8702694b1944942a3048c6cde425024044f8eafd327f0d2069295e72121c52a8e3210e9d10190abcbf48888afc1027d8ca8d12232a321c272698bafd32fd08f4c834c75422bca1142a3268475ee43a4297047c6502a32bcea142873dc8c932a34eb851703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x1000c80040140000000000000000000, 0x42c145200000000000000000000000) :=
  check 9 8 18 0x25683c0ce21f446c61c1dee18691909c4f61c28b092c14e27b1fd665b83aa8c17e6f38a2c4583ea8cf65faccb1081cf4aa19d4615e831eca3588711e6b30cea3040ca67119cfa37a2d7e818c8e441882bbc1ee911c8ba13183acc4a633035f9c51628d6e0a377a0d62105729fc0e72de3646525659fee53fa8cc311e02fa8ceb47c65de3ba0cea40c659670522a0bac32ce0e08328ddeeb2ce0b310aa0b787c849590f659470598ce446c3fce2c33ecf35f8ba5886751865c3c419742bd96b1081b0cb338afe7f19409645b82330f2097ea31c2c30717983fbcd5e5b84851979a0a9723e5890eb76589293f8ca5ce1618472327f21ce751c0d021234b986cb081c65960b6f73fc1f5ff1940a8c777788cc3cff16e929c28c9de8107096e8c93d0e10325464ff030813d887c8d034b90e1fc8740d6e23281103209fd46cb72827c0c53bcc81b9428e067db847f0bf3f8a37090328dde033bfc9a3fcff1920651bbe42206ff72a1c0f38c954e1298fa1964f538535f83bcb31914d468106f2c894a2e7f92982c84f7040c3c9e04f26c84df0708393cb2253198182064a3d09e414de4d3fe42bf3888c94682c0c8ba05c20df0521c207217fc65dec34581e8771bcbb2108dd265681b84a3071839fc3fce277838c1cba20f2720ee13be0a3fc26917257053fe42715fb0c0f6478c83b91725389de20e7f1c208ae13d85741d165d828458cf191fe82b84464b27f39d460ce1646f38a2ca3046606712d916829fd7e81599a420aef618598fea33dcb73d8419dd0e1033da2c1fcf6b32dc28d6e5908c9ed464587f59b94d206741a0661cfc32cef7fa06a3186bf1237783f9a67a4ac77baccb98c150289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x1000c80040100004000000000000000, 0x42c145200040000000000000000000) :=
  check 9 9 20 0x8cb0c0ba6330c38471948e182947033da2c162a331916ef01c6072738652116bf4f6329f1033d8939c45f881accbae10715f8ba9f1eea54592713e45c21e4ac328c28c9f9ec0d1608b83a1ca359b849208b79a8cb10f34593e4388759cf63230c52a2c22e32ef07f438f623abf52acd12310a38080636193d7e05792e39388e1519ec38a1e068b00a69738bdc721077bbed06018d7e3929ccc83a0c14c3ecf70708d94c6338afc7243c0c09795c6d077bbcd1620c8b0c6bf1249721d869f2ce520714fa2c0bf032cd16a3061accfb02e9c606319869f45afcb108b4f80e2f34f81c4f69781a2c11703948de8eb0d0e05f819ed46599263225c10340562a329cc6ef081a8c27afcf68b17eb344cd445859a8c25c8b92afdc2778ef80841e23051461472b7797e0bf33a8d672508b0825facdc33d021d6671105208eeefa4c540caa377ac4d220c4f820659c94a735033ace6a7145afc25cce458a731a8c879fe27c33a2d7e0bf38a2c3886722d7e51acc28dfeef8a822df6818f3599868714ea380924117179b845cf5660c327a2d7e146ff10f458ff51ace2a0b6830ef43a8d62698c880a2c9e8cb2ce0a28cc3147032ce02630a75197e051bce370122e0659c6419d0e5392e458246b33390e4b16c22349404ce4598d46ef44a0412e7b958897b8694388c8d243cf4895f8672320ff9e935c28b0d244a1c7520a8c919808ea464ef44a04458e13d840a24465c2319d4b622c691d47f0d240a250f0351806995b85164486908dbfd16e1519eca51112683fdc219e3639225168193ebf0672a94a38837cf461348a544a1d6610eef0a38e8b383a1e20e7f3bd1d88893cacef41e0a691ee1de8734880bbcea116633bc404c6a340a2596e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x400001000c80040100000000400000000000, 0x42c145200040004000000000000000) :=
  check 7 11 13 0x8b16632e2a58c84106b79e8759dc438f6b310370a2cd3390af25e060b2203212fc867b4580a51c9951659c064e22cb3708835bca4087599848b4a4d21968f15e830a332a2c28d16439266a0b333a0c0714fbed039498628c30e5e7180a2cb319061b2d0a2dc40d4624b0359881acce287948619668528c9713e8b21c46c8b3ed0a146f7958599866f9b8b765cf62a0fb7ba7c8190f40cfb61a1ceaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x400001000c80040100000000000000000000, 0x42c145200040004000400000000000) :=
  check 9 8 18 0x20c7b9dc7b0fb32d063d9467f024b037ba0a166a94850e5f9bc43ade521661d6832ccee8c9142dd0e3f90611981a1d66e53096269106618831eea330dde07fa1cff1b5983fa643fcf66945952116599fc5b90e589dcaa890cb0f3589467b2a52e1fc3d851c0cf7a38495ee5fc0cdf2903fa8c40dee5f946599483be066f1ed330145858c84e50aa2cc8b28dde994383fa8cc318610f2fa027b518a330d035fa2c3f87f3bd465facc37aa512650eb418e161841adc9730c224c6a377848d0661a653e07f51a651972843b0c6585b94d0e44a8d52750bf02fa2d465f9ecb744841a7c21cb1259460392266a6545bbce14c8449466508761887519d552850b74183dd0eef0ef43acc8b90859cc5ca0af2ccf40e598a1cc22fe7a589a6723acc30819f665994278c35f9c470861afce24b3d90e1fd4a8b22a0e2e18187f52a7e52116871fc5f9c4b103fcd27b459060d28b5f93e0fb3fa3d625908b20ccb0ef3aa8e06e58c881b0cb30714fa2c8f10a3aa8c0a7459c65210f40cbea33aa1d5217f1713d9087f0ca3a97d4658c0c5186509e5f9c51617e7159c047d859b2c2aa2e0220d621967f23c3ddf6830ca1ee5fc04e28b032a8c9f1b88b4785f9c422d7eb328d860652fa8cb1579ec733519630dee32d621ca7f20d472307d98735196e510e5197eb3878710e2cb14641bbcfb0619ac943086172830cd5465f96319818c3051bbcca13581afc8738a2c28cc248481afce2b38092c0ee32bdc87459060c28710ebf59a9430ca37783fcf501459ca09e93d968b106a359bfd323d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x1000c80040100000000000000000000, 0x40000042c145200040004000000000000000) :=
  check 9 8 18 0x264aa1866f09932dff1922220ef779843a8d967f3486f0479326f3295437821dff21222638c9210f6a321cbf3f9a443830ca3229ec8734932e18184155e7b07b0ff34a1c988d2893183fcfe6938434a1d161ec0b3238c912751947096e0ff238c9a606a3041a8c878c83da5c82a2c872dcd21fd3510f1944b2dca07fbed0334a2cb7037a252e0819bca6691d50e42b0c0e55b91b7f9a50e22443e5e14f1b7fa22873a90aa354810aa9384de8b07f448112a3414bf459fcd211b459a5c27b07f4481fd1233915527092106745845c1e227fb840ce6f8d811b94c1c926f3fd16a934a1c1febf21caa99598810398cb0c0e52263058a5caf4188525d863fc11e5b5898c46562b7119419542c83aa8e32e1057a0caa1fe835b82aa5d62694087b0696190255083abca33d8811a60a051924f72b025cd3493dca6220d2872063241b85170304590661cd4753181d4aa206f357a0c4bb0c8b8ca7c22d0e0af709ec4188d97c81a0a7f9647f8b24d026afe0ec370a2c484aa236a310341c868b70a1cd21a457a8c670ee20cd25518c1168783a0628c92a2c832bb850242acc1a4814b83fc7fcae361ff1f8181dc6cea872140637b9ff1b40c763aa05460ff2ba2c1a61e1ff1b51a062040de4d839fe819a516875983ba7ca30b608abdcfb1d90d02378ee9707bc550243c92bed0797a7611b3edc28124440e56206438d9f66988a1c3fcde037cddee3b32815cd3152f91110e087484b3889be0e329a485268ee8b6181032196d02971028f01fef7349226f205868b65aa4bb3d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x101000c80040000100000000000000000, 0x42c145200100000000000000000000) :=
  check 9 8 16 0x28cc305b5182154a6b7d8bf619ce8b07bc74da4689abdc40a1d860eec306d3f51d9aa2c815f85fa0c8b528439b4439627bbec1031b3edee23a6d5fb0c0df1b3b91d1358e9b4817bb2c3e91d7b91d5fa2d2e0cb31ac484a343f4fa52935849ee8101aca2a51f5fa8b1ee8d8319f5028751c0c7b88ea069706b4ba2ca77d85b1311f67a8e8da8508ec6c40a2cb70351858c8c07d42c1646f728c8b1464c42c9f4589ee7791852cbdfa12f238ec6ce75592306323ca58ec0d860da459acf7081c74d67bb0c4690e7b91b37a0a2068d9ae4623f3f23cfd40a5cb123610661c75ee39aac8f807d58c8cc63f5033d8d88f9054764f2322c474c67ec6cb61ce631b50ea365bbc081c6cdec3091bbcdecb0ef4b865a5deeab2c45160621c7565a8c9a204778239de5b819cea31ceab0f74b94a25c3bcbea321e06c312e21ea329cc6146ab1bc14d2e817783be360ea972ae4651146812d828ddf1f43b2cfa4140f791cd5194a4b70339c13e46ab23646dee04bc8d172da8cf781b0c3dd023b8972465b5593243d4e1048d923779238196c8751b2d1ae50e60aafd4c80decb39c6c4d63a469fa9ec0c65a9c39cce3fa950e1ca7323a32e4e7791aa78282ac0d1b0778190a73a2c207357ea957e0fd8d9ec235de3be3607b294c6677996c3f9fa22d4a4ca141498bd2cce1cce5468c623efd12746c25e645b9c0fe7d9e845e6a8d4761207b269cc424e63e94a8d1b5ca1f4a545c0c81a367f823efd0e791bbcce439f5024c839cf5050e6414fe4394ee546b2d46b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x101000c80040010000000000000000000, 0x42c145200100100000000000000000) :=
  check 9 9 16 0xfd23420ccb30e6252bbc11f213a93126285155fa10ecb46a2c2366728c9aa62857e8145166b28d1ab31b42067f0f755bbe3a30d1a1164f89f40e3232ddf1d10a8d1e6465467d986fd41879b9c8e848a2e4265c0c2acee65bdc8eac51e4f47d9e66180d7353f9172181c744587f28c0ee9190a2e06fd5f8551b41ec8b298ef1d046c8d1b98a3a23a9ebbc40d1b30902fd909ac0cb39bbc8d29836c7632a323a2071d8c91b40c857eafd66590359b63a23b035f9030af4f80da5565a1e071d8c8242832aa2c23d966d06b47881a0df640d8651841a2c39a5ca3040e426b3696243a3d971d77843a1e9728c8c897908855190f0330c39c45c0cd68f0fb4f83bb0ca30de9087723a979aa2e0679afdfa6520601be9e6565a2c32e062acc3779ddee59845b2c116733bacd0e04d60643458fe775f85997e55023e427b9566acb1dc3dcbf618b32fdce3dc0f70346d668708daccc3218febf3b822e428c9ac23e0661bdc258b37fa1d971d3689a13f0330c474a5819e6b3045c0d0626b07599ac1dd0612173c1c45a3a529dd668708dace3e236c32cc11f351bcee8b81afdfa39ccb24416645934cb9a881c25ca870af4fa0672bdd1a71 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x101000c80040000000000000000000000, 0x42c145200110100000000000000000) :=
  check 9 11 17 0x28c51abc40e3ecb13e5192373882946b31470357843a5c21a8d973d1865990e469dc1f5161ce8b32caf4683ddde410b330e62fd061bdc7f2bc822aa3439e0a7b9f53e0855991e0b38d9ad1b3d14e478f359bf43f636619961968da7a4146cc457a063bd9616c2ccce45b9c236fd2356672a06af9e8ca7d519640b3034f9964b86196c0f3238c71f2d89f57a8c4b8870638da8e0613ea340d5f3d3e827e7a6b15e0b25b031acde681abcfa6594aa34680c67551986ef02bcfaa3819f7170af52890c7caf59865a1c117393ea8ca5025cfaa393a433b81bcdfb190f38c845c0c32d039a99416e0618d5f19518f711e23dee59a7ca715e14eaf8c9662bd03049578b7193ea8d1b090594f823d56594299615e2be061753e2fc579568b05fc0cf34595661a7ce3290659e66b40816e8b90c0c2067b94b2d5e5f80e2bf819e68b08b81b0d3e597e82bd164fc1c41c7741c244187120ee55793e11b55c154e5946830d3f2f13e40d1708b4fbbcd68141423411a8b7babe0602bdee71838e45d4f8559862bc9f81cf5cb2913d5583bd0a73aacc38290f25249637031076593d77916ab103458af5587761a7dee5922e3ecf326a0719abce4e91c0dee72c24fa911032c88cbcc40d1ea332c974084fc0d2242810347996ef8c9d49a164da02bd3e598c9d45187dcd47f4fa163a28c658196874098c7f51c0c81887798f311943c0d4655a7c559962369f51881a8cab8cbbcfab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x100001000c80840000100000000000000000, 0x10042c145200100000000000000000000) :=
  check 7 7 13 0x4dc4ebec222a33e93a27a4e9a5cac33cc44586116c34e94a1d445adca55188b1fe1f54a3a96ea3264be1326d0554c9029d3f422d3ac3294e207140a74274da72a8c0ee4f4c8815196e4ba2d070309598d464587703ce76692d84a4968dc0d0f3b84c903031a5169d3f4e208b81bf46d02a93e060e22767152c0cc32d87745a7506b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x100001000c80040000100000000000000000, 0x10042c145a00100000000000000000000) :=
  check 9 8 18 0x4b95303206ef1de7d11b77887aad66081b2cab2954a34116e56588321ec35283cd968f5488d88d72952735587132c65b9408d9abadf6ef4bcbc2058604749e7720596b730d3a528798f365bf47d4b899a069706d4b94e1fa9793a9741bac1cc39adc814e84ce6b2f4bb2c27606c37782751f0341c2052e4eb0dca222b711126a9d030136530346a228eb0d521de658833bc23492cb398ce99196a729566870b745937275fa7f87fa0d660cea5728a9052aa4b394c3cef3cc77a96ff09d8ba3605ba8cbc52bad3377bf63e2ccef0ff599df1d2923bdd6fd3962253434a751b222a906923646a394a88b94444ea3494b5b94a8b016d167b9e96e528469b42da2e520b6590b6459b44f64652b94d21166d394849ca8d152fd24648dca45a7447dca24e7b45cf6925f09a0fe6d05b3486952bf51648c40a346d475ca10e4cc742349926c24a54ea0c7ea6a24f233fe7a1029aa7b23475ca10e349025b23a2de6aeb4e893c452b256ff45bbe060136630f31c6c8b4243fd09368ff46cac3f453a349987acc4e92946932275028ea22e506d11634a748da5820662ff445faef09e9d46d348c30817e8da694581a6473d475ca476121294cc750910f3f90e2047f459a53b0365a8c75816f1b519b423a9736a0c42546cb81852a8c23a9755906fb19625cb751c0dde0ab32e7f45039a3d964b897559544254610391a8cf32dd966d15665844546a72acef12b4fd4ecb36c7552b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x100000001000c80040000100000000000000000, 0x10010042c145200100000000000000000000) :=
  check 9 8 17 0x196f74b86598d4614e8759cd4b70539973528887378875baa4196f754c1c8f877a9d661471f23e1de971dea391b2dcb051ce1967f5996e0e753c14fb3ddde23f352dccb146ff3ec22d0a146ff2ad96f754c7414e8732c2ad963fc43cff8f90f73887aad9663040b9c9652a2e36a39a83ae0b1d25e25cb739897bad0e018d6eaba08545025b9963f2f3fc0b643d2dfecb032cd4544ca53cbd021526552956e751c6dde0539ce3e8710a7fa8c0fea538afc21d4e3fc8da054655b2d66fd14e828ab25c65a1c29cff31902a3186758971023fc815199cf765c15de14f090735187ba0a779194aab082a5d09294eec30ab7b9460a395c3c4b9bc51a060a83b2dca3bc7b9deab0ab7b92ec339c1faff43e3675839aaceb73a8c12f0f2a9ca43dee7d9fa05b7f902fd0399fe40cd4e531c3d46cb5487f0ff0f0ef548cb3fa1c43d57050e542482bfe3e1adce3f5053fd96a359a34116c32adca0bf3f91b0f3fd665b9de7e88b11782bacbf1177581a51ae57baac1170f5faccee07fbbe36a31deeb2462365b5f81cc7b7fa348dbbd46b38f847546ff07f9a4b240c1412791bbe0a1ec81105408f67f0919de528d87a0ee507f919fe4083fbf43f85739a349951acd969d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x1000c80040000100000000000000000, 0x10010010042c145200100000000000000000000) :=
  check 9 10 19 0xcb30cab3e93b3523e0e68d2744e94e519f66ab32dc1dc618e6598b3918735ba34aa48aa40e6ab4680f75599659a348b9a95491548fa4ec1c21d523f96e2645b92eb12a8a30b38fc9cb73487f23ea32c4fa1ee970cb51acc047cd5966b21caaa94682ccbf839fc196f73ba345f946b74ec0c28e06146690f7919628f8a322ca734d25de9a858cfc3a81cd1ecb0754baad6255548a303398d46b3091bdc7ba8ca70f7559dc55a2cb3a488dc0cf79a832dee972c47ba8d02ef3ec4428cfa4e865a5ca346832d2e4ea063e0c332c9a41d565393b277281032b65a9c7f0a740956204f6524fe9d07355829cfb1f40d460eecb28c7f29d3a8d59814681d24813ecac0814bb2e0651c7d2705594f3fa28d225ca37b83dd46692c8164b181a8c32d2e51aadca102972cc9392b7b8b30cecb72a8c1cd0a25cee3dceb28cc659aacfa32c939d6ab29ca3127519d65399c49d4655bdd1a206b310339946eb30c0a66928e92ab11f34902cb4ec8ddf0514613531a9d66206a329cab045aad4e588f723645c0cff51965de29cab1039a956631fc21d2e21c753fd4655bbdca16ecb20c2fdf68b02cc14aab3394116f74c96e1ce4f438cb196a37f8739bcb70b7819ce5910e39d56e582bbd3a54c7416ebf4e82dd0e5f85bafd17297d809d82b2d2e16e9d51a063e045c0cd6915482acfb1b1524eb2c0834c93a53cd443a04aa1493da8cab0814e81c99d46cb10e21f3551a9cfb1f5985182dd3b0528d9675c0c7d829d0f1f7594681c44223034b82162273559664444452ecb29c88acd0e10a6911f39cff288cb14e8b4091a14f1f216227d51c6ddefd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x100001000c80040000004000000000000000, 0x10042c145200100100000000000000000) :=
  check 9 8 18 0x13eab22c4fb0c26a9f25e0688a1c88afc81853956ef28c48e06b39e845a8d3a1662cc3fc0d16a329cb22069710ea32acda10361956972741d497252870879eacc84a760688a8dca69045bedde3eceb30d3e06961a2c1d6af45a9c3f5d61e68b818ee1faeb2cd5e9f35830d2e7527440c40dd6833cc81b0d2e5b2cc619dc206c34e8eb13a8b3cc1c606c34b966694381e73d9290703072a5d86a52cc3b8f34b8529acfb819169f1660b261a2c97348ee1542cc83529c6069d5f80d72f4d636ef3cc529062cdfe7e88dbfd0f07fc6ddefd8f9a47f85380b6759e994a797bbceb2cdfa70c441ad3e16cea5f90e1a45f8872d9d5168487ec5d3a12e47cf49d11e1d5ca8485b4ea0c0c71b1ae7a308754593aef70c0c2066b4f897c5c41c0dfa3950331814e8b348ce391851aaf51a0415e9d7582055e9d23c12536c6d0e1c204f34a94fe6d4e95ea381847aac43821d4a47a7606a3778fb00d6f318c954675909075758f69d41c0c3ac7b4084ebacf307b4ec0d06af1dd3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x1000c80040000004000000000000000, 0x10010042c145200100100000000000000000) :=
  check 9 11 18 0x59b9c08b4f91e752ce0a579ee15ef72063b99673bbd3a236e71decb0c623cea5793b03455468107740c3b90330cab77a760a0ee4550357cf44f986558e247a75ee910ab3edde819033bcab4883dd4641c0cab1dcaf4f8770e751a7c1dd965590351bbd3ab11162ccbf5194a08b9ebbd2e20eb3041a5ca39ebbe2a0a68b116c32cc14d166190e14c8751966ef4e814a65bbd4655a756222c7da9c4f5f661a0a9702fdcaf788a8dc2690ab25ca37787fa8ca7598a372804181a5cb38293f3d19611ecb39d0f11659c0e7aa309734afc0cb87a072b518ee1468d82851966e15f98465966206a30b391c15de9d4083089d1234fc0c759e681b9cb30507db853ebf488a302053acb5789d51c0c6589d51956ef04ea8e06559f63b95e9f03bd467f2053a6958ce42bcb20e2af0839755e8d2ad162bc2481ad8645c0d111ddee30d7f354f82bd5665c3c43c4e93ef72fe6b03235ca0659467f14655a7e6a59588a528c2fce2222c33b9ce9f13348d8606961c451d87b9427d7eb370ca417f3f166e72bd3a12ecb28cf30a359c54829d440de66596651a764e059abe5715468af0814b9161c43da755ef72fc2bd1607babd17032ae4e10357a223bbdc22cab7ba766a9f13e2755665b952206d3fa7421cc6a30f72bd56518a32ae4e206833fa7d621dce728c09f8db9d46e50bf8394673acdc309 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x100001000c80040000000100000000000000, 0x10042c145200100104000000000000000) :=
  check 9 8 17 0x773ab2d16a908b1d69730dde3ac8b54bf48d06193e2e0e17d9ddde729356591e9d046d32ef6595e0539d5968b2641de9965a3e3a2230f2bceb186ef7e9ac7094a32e2a0b357c5413eaf419167511e8a81fec3659a5163aaa461a063fd6608b41934af35a65fa11f40de661a0c7f8f37eb2c3ba060ff929a4af1dc83295662469ac1d033fd9699186117070a1ced070359956e110f59986658b225e8b9ff55348c30ab2cc7261cd459c55c25d4ec845293214ab70b3549328d91729818996581d67732cc294840d66771cacb36a6475859c3c4ad6703948eaa98e8819b4135099aa64e5469031164d11530dde59a066589f29cea8107da2d4e4556661aa5fa87059b854a05945b0cf320e1171b7f9e6b309daccfb22e2e7fc0d3a07faccc345a7411b4ec3d66619dc1dd671f25208b36ca63a4a44cd166f294ff7e840b0cb323a424be099c1e2e4f2a921349fe8b4ec0d32bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x1000c80040000000100000000000000, 0x10010042c145200100104000000000000000) :=
  check 9 10 17 0x1ddf69f528873dc30d0e0ff2aa2def030a5268c247c3b8529de6a77c0ce743acc1099a9ff0345802599613299ac0d860e74399c204ff819ce8b59afd320873b81ddee75c455681a3c14a7743acd526d05998439d6661b9423e0657bdc7fa6abf1ce4a46b818529dd660a53ba07295f9b53211f1111e14c40d6677439037bca47554c742bc619d5c2455221deab2942ae0aa71c2b33485395e8b3947713e72966e1948971ce257514550270a7c81b941c2531dcab82ace121e68f0ee09a8b37a5e7fa1c3960e20e0657bdd328d0f73ba0e06197516bf3ac8387b828e722f03257055faccd25284fc0ef3f8195ef79aa0cb302de0a73c0d163fd862572708b739ff3559afe12156a705d47c1c771160b78185d61a2d7e3b9a44f841c0e0a72841c0c61b95ee13ec3072adc9f818d28b5fca4758b706f9aafd160bb270ba5fcd53e1fec372c252241c7707f9a4a58193583acc3960e116970ee102554ba0cc38195ef7024f2137836c740fe53258849bc9a5517c919a903034583f91e0ff134973545c0d8626a831fe2123b92c3fc9e2f9543fe4269819ce8b59afd329d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x1000c80040000000000000000000000, 0x10042c145200100104100000000000000) :=
  check 8 9 15 0x25cd270cf51d77857c753e0819b63a8352ac44c4e13a8833485ba0d0332cb308b599a5461163f9653e21228cb1658e51536829506f312ecb03aa0ccb4b9744586722a57a2d4a2bc40caf1ca953e6b0754b91e32d4e5993e8702bd0659cede6097a0ca7a8bae2e65852a2e061671b06953c442951703116cb77a8dfa8107530c1defd51a9d2e102a311d34acc7706194e6b28ceacb458a51fa8aa04b147aa410697778e10619dccb9abbc32ca37f9c3214588f548b310e4a567030813590e51962cb368591de7739422d461dd0f030b121e068f2bc43c308833991677c0d0e12972917032bd46b30e53be5e4d42b2611ae06e51b50e0ef43906b35181b50f032a562cb8e845c0c458873b946102eb8f825e421a5468b81a0caf10620cee5193757acdfa99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x1000ca0018000000000000000000000, 0x428145240000000000000000000000) :=
  check 9 8 17 0x7a9666a633ea4441a743ea840df353183a9bc7d6e96e03fc95063ebd41fe4add4e813f23d04916e9fc10a4d275ea1fc912329d6eb8532770913a4749c27729cc606f83a453602460edd494b26f10a6ea9c2160e3fa664211d41adc7f0919a8839253d522835b8f58e83d5223f98dba244d26f048a0c2760e4a5ea7f2c9f4484ee3d40df1d7ab74fe9981a540fb1b55850a141dd3226c2acf52e98cfa91014cca5d948949f509319fc0c6914dcad21918206122533b3ecd5060c70510247dd24a5eb0975831c9c1edd62da6c4053321798464ea830958e93a610720591e4c63da464e05d92964509e4fe7d10227446646837aa0226a9120c3aa4a7f3ec24e107b2a8245ba3c9dca170849dba5091c1d46b6e943233fa66069f09ac2453a05364c8730854c93af702dcae12f30f33f9029b29dd20319dd226f09b0f29d3ba64a76e84863a0651dcc6399764a6ec3c38642958428e13f915210fedd91c1c0ee4d9e8916e8194fe0ca63489764b0303bb74e60ee3fc8e0e798730fedd81a6442a9d2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x1000c80018000000000000000000000, 0x428165240000000000000000000000) :=
  check 9 8 18 0x74994fa5b94e495361357ba44465ce7f4f8103191fcd69f07f0f53e8650c23c9f4fe295c26b1ed3e5b9ca8309d3e9254ac7b72a8606a304ca85ca4747d49c4947737932a93852a7a81a506a104d925063e826c9398c867d48a7ca90d64d6523487d4d932242489bc4cb749d70805d3aa4486399bc39a65529583824b0731cac39a6410792a124bcd4c620e7d07d31cad214da7c1074da564a80b9426437533074aaa5ee10aa140402ac1e6a8098c91a6d227d1baa902eaa4474e1309527723a1232d8ba141749f19c8385d4dba5227d31899034c1d5210b07709372123a41c77549c30f1f4e6958daac1fc80a9c7d4d8509ec264922da6c41cba4e9bb214f87f14241a8c730ee4b9067b8184cc1c1032574c24a754bcc1097aa4441523318914184f12283285469b3e81fc9b50a8c37a0d3a28c13aa38ba8484819cfaa12129d8ca0e06091c25ea5f133191fc17e32a103ccf2633ea6c2467f7a87f8c93609d8cba4214759693af5848424c2f51237a9fc3ca6c1471784847c8ea33cc9d1ee07193ea0d3e00ff1d8c9949d84a6d523a419ce941c5c1d3358b9fca92dc16f058b94e4ca6d2aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x1004c80011000000000000000000000, 0x428145248000000000000000000000) :=
  check 8 8 17 0x43902f708d8ff2d7fa64a70658a837a248b9fc878d879c6c3cd224ec552e0814b90e53048c5ce6438a723a949ff154b8993fcb4d204896c9d149cc7f87fbcc631be3697246f73bbec048c6dfea78f88f81a8c3b8264eef712d7b84aa444c9de36738389513a777daac14e878f91b4c92a09b4092a14a6f3fc6d0f132a37f87905296ca60793bc6cfe9d28c3fa544aa6606b3083a6cda06323a6c1a567034084d4909fe661cdfe123153fdee9b016e671981a3c0b73f923078d88f8184a4e63f96f071670399a54de2cc1dd564d53707051cdd3647966ff13a13b194794659c0d320655192f39a442d91d129248cf35398474da6751a248793f04b9fc6ce6598892048f51bfcf353894c3c29d223dd1f150ee448091319949526636735396e4f91e3dc1152a4eadc9f3fcd42d82760e7f4fc0df6cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x1100c80011000000000000000000000, 0x42c145248000000000000000000000) :=
  check 9 9 17 0x48d4f09046e1f1d53a148b91d84c4406d1967e12f233bc94e7848e74c94e04e94e5b8fc25d69b1fe23a26f1d759944ac75c44858ea5a4d849de3cd1e1cf094d9324243bd0e849225b072a249a970ef22e892da140734d87fcd4ef4496c225de40a5e36799b54ea303949a4aa249d879de2744a93a85445ee1d443e3a20e6f48a548e90f444de84a263645c47cbf0975aac1de0e2da2241c2550a10a3bc8c29c9a6f7fc6ce612b073bc84bcc2129d2d90941ca608ea95ff1112a8537c6cfe14e89053a263a950a78aa224f4a709b9bd120e6991be7b1b8ea147712a53b9e1e14eff08b94e6d4488112b84a24cb1110929d1243b9c29cb61de7f32a1546b309113337c44997b8224b6a72ac12ab337cae1e23cb30236738ea15664d91e9905996e3687a9dfe48c1e6894f844bccff478318319ccda8953836902449cc9191d8fbad365b0893f81025d92bccff23aeb47849de623b238ca3e5b4d9943b91e17512ab12d9188ec6c8f7f89b7b91d1024663b2375cd432873a8c9ac65120ee814e932b30ca4d5121fef79683dcee5191e851d67b89b37a263a0ee4d91e5b4ecae12cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x1000c80011004000000000000000000, 0x52c145248000000000000000000000) :=
  check 9 8 16 0x1110915583facc4792b59c0c18dee05f48c6ce607326d233365a0621c7f0feb74cd67073789753841d6e4394f1b45c9702fc6e0eab7dcb4558559672d07355966e137832cfee108baacd32d7da742448e9230f5581ae067f22443d038ea156620e7f23b0f09147967036589b07f4db2c0cf2383a22ab08ec3cce1570f40c8da1f073981ce0ecb26cfeb39984d8e6cb01361e6f43acc4741de3659c1cceab4c88d92b46d671f10a8eb2c1cd96ff53821d4f1140c0fe6f8d821c9b114752e75a6c4752d3189d09132c451e0ca7353b2c87842c3d3aab7dcf425d4e07f3bc6c1ccdef708788a363ba5df621e41c9b3680daa58dc0cfe6f5980ba633f8e6fb1fe9b2cc36a9c20673478819cc1cdee9b2dcb3032c6cc64b5664d9fcba0e6a70ff8da6cb3369bd960ce1072c9a4164decb39813620974e66f36a444b887bece6919dd5725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x1000c80011000000000000000000000, 0x52c145248004000000000000000000) :=
  check 9 9 17 0xa70ea4f54625b090db253ec475f6ef121378246e729cfe1277b2cfe9b0da3cc39dd679c243bd02fb4da5c99222102972664b642f33ad36818a512d81c5c45d033cc24a75182dc8a6925b0902a8fefb29e7a8147439a65968f081a163a70865c0c59bfc396067fc742163b119988f21eab3ac7fa6cb32e91d0257339b9549188a6c878918890a77aac1d63ad032ec451e031bac798888da451d819753e55b2df610a3999447536155d61671b1961971d8da8dfe28b1111b27ecb39946599cb1d879354e197093eca713655821e735393665659d442484b2c3ca8e5a19c18d4e5b92e4d9cca31e63a444879e6a745c25d362570332d47090f33fcfb4d9561031bc2546212eb3cc75a8c06f95c25d687946cb53c74ea28d4a4d1f626e9b03cc0e12a32cc26cde146ff4be12cb968425d659cdc819037dbbc40df61d66316f0328d2f3ce12cb8e97443d038b828e36e73cd0327e9aa0640de6cb8482acde4d32c25ca37fa9cfb1f629de6818b71472f65c265a1d69b1465f3ec14d3659946ef1034f94614cca558637d8decb087acc84bae3e7d839bacb38889b1cc9f18c4acae31994759bd96a78e9b63289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x3000c80030200000000000000000000, 0x428145249000000000000000000000) :=
  check 6 8 11 0x196128521280a2414e4cc9e02959250898486b4c9b45d8187d1cf0931c6414a65818329126d276122841ba9d8cc0c4490a6b3e9fc1427f07f92d0e79275093e87910eff425329b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x1000c80030200000000000000000000, 0x2428145249000000000000000000000) :=
  check 9 9 17 0x1ed3a6ea221427d07d1b54e8914221335888f682a1cc70f26c266ff43cef2582dcef338fa4fa7439a14709de3e8e1398c68902bbfdc215c212f523c3ca75b83ec14a777a0cb64643d51222442a647d3c9caef1de1323e9e477b960206d4490a6352e12e722e404f5848809fcb74494e4cc3cd609d73c24404404db09739095ba24791f4286660f2f5285de7f4dc8c29d126e83ea1c85508444d2878c84299488c64893f9092326ea4a61224508a142912a75b8812247f16e8503ea6cfea124a8086e94f194056f0f0654656e1f5365b7f87d14e2de3a8ba142e826cba3122e813ea841fd421f5332dbfd1177c6c133354187d256893183e8c7353f84e9f50921c9da470f03c95e471b026632831eb232f90e09d3fc8e36e17f884a7413b2399a0c8721e06d848fa892164663112e17382e8da8107f7fa7421e3e938448449a60a6727c20a893c93b2791817e4741246ff446367d4cc1b4f246dfe4ea65decb0876e90207930a0c892e84264a6509980a24dd3685099c3d65273a0c7b4e87d0f21a5429d084a250620e02929ba2026ea043ea0d3e6b050c94c27b092a1327239068783d4cb090a13093a690849acd24953e7d91b2cfe1ea8eb2c508878d9ca142694ec9420d3a1b51224a6b1067b4f90e24a6b09f9189d418f2cb3f9f41f4d623e4b3d8651ba791061e4d67d4f8cb46cff43a65de16c7902da74799d8f6830593e8419966d1f6328913a232670874648a790d29d3ea841e443a67193e80f26d95c74418368c4f3194cb741e5122254a119438f48e8b2793e93207922f19264c28313e3f9f53af570850a0c1fd42119309950e41c940f54ea042865a33a0cb613a673dc5c3d50a4ec256f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x1000c80010280000000000000000000, 0x428145269000000000000000000000) :=
  check 9 9 17 0x9d84bacf30da3c83dbd53b0303693a590f24c9ae0602772d22c0e2f1902965a452662e91bd5d60973504ba39471ea6e92e4703659fc1ec474f6994ce060c227532f53a5d613279043c0dea9d65bbc0ea4eccc3ab751729606e10ba24465aacea5290a10a07981996f53a4c31d0797aa75de709ba8f07acb4ba17c406368194c9136820dce6d03cbd5192e8ab02466a6574b2c2ae0240d96533698c3d5012e8cb04b41c6465c04da7f386126e83a90b1d080c0e526d4ca241cf09759e60329e6026e9aceb13a7b20e06079c25052fa151111175a031732c1e6020d6796e90a424199e597031ea3adce202651e435b7607192361eaeb0db0312584b9c1eaeb2fa02850f584909819cecb328f76e8425d63f236e7214cb55cd4c624b1b0f584bacf7012384d3d3b41bd5d71706b0f5359e4858088ca743d4f26b21445c8bc667642bad066e893a46f50da4ec9597033f846636e70797a93a428f565879035cecf31932dbb037083c90af502fa15ef1b0429e6224644464e79275eaeb24a214229ac7f21cca3d895c8dee4187b4e8225d6631fc831acf30324e09d91a56e93d48909622893c45ea7982824f3d91c6cf504b449e60621487087449e4f580b2dde7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x1040c80010200000000000000000000, 0x428145269080000000000000000000) :=
  check 7 7 13 0x3dc26542e10997bbbc1094b90e533481d50e4093a53265d202dbfdde0ea5b4dba54e23aa709ebfd360a79ea15df0111d778633bc133358e99426d4e9736ba5123fc4156ea73844c84962e4d29dff2d24a1e5321d48553c743f85ba047f26e2e9d50c6c03fc5d124794c9980813a591a64a530798ea654303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x1800c80010200000000000000000000, 0x468145269080000000000000000000) :=
  check 9 9 18 0x7aa1c04b3cccd0e21d4ea110643a64891115383c9328322606dd0539363a2848912526606f71e5ba750f58b974349321d65f238fe07f97d324d8f4338f6918d81365b2ae3692c4421cb6374c23f923032224450e4c887309561571548b2dee0f743a6c21dea10ecb3f97cf27d0cb478b743832d1e751fc1d27530a0e4a05bbd5d7058b887245323a4558479d4ab91c1416cd2928ea43c0c1371b2d89cba52565bfcfa9d03a9bb250439e6061764a1d5baa130875c762e07a65538cb0ab1e68aeb0454f32b49dd632c284ce1d3158bbae470546c09122a7991c9d9621c65942429741274499c7f6593642c8ca58dc043090124a49602a115626c55c551d74c46364dc93c4421d258acac16dd292a0255c6d96f704acb673a1c7a4884499c73a1e3605b4790a690c2489642850a897b82ca242574f8894a871fcf3033e98c2260a32c52a0c3ad062031b3ad1317298dd196f74643fd0e9d3082ae026937419c8726c74738ff43a6d3218c404dd819ce992748324439d2252c944de22738929ae06222e975873ba52518d967f0b620dd26e9013fc37636959338cc0ceb32c660f273c6ceb52a1c24b010e92da15118d9117582260299495965f3e87d0851f4891ec878fa229187b214894b8ff48e0273c6d4e6d06ec0d062744063e275969b23c1229d419864a0ff509069d8b88cbd40592d98dd29124a32d420a175c1473c0c8e9d2242569d24acb3ac8e1fe7b96c406367bb2ceb4da1c24a31bd4ce32dee8f3e87d0419427d33c14284fa0d71f0faa10f6977fc6d4e81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x1000c80010200000000000000000000, 0xc68145269080000000000000000000) :=
  check 8 7 17 0x44b9c44adc7f0fa8892573a6c16e4d9a53a26cfaa103ea74275cf09446325344da0ca110550a75d21094da4e8c9f415187a0ca126e323f96e9d7abac2dcca13a616e80313591d331918c0653ccec7398e32233353fca570a1c2969e32832a1e023741ce658da1ceb1ac8303ca9476125278e5066e9d69d8c9fcfa22e5b4249705b968f21ae12830a6cb26445cc63f87921cfa4cc0432c6b318e14cb751239c611b421cfb0907b419e422e797a813d06e73e87b19c7950a7410a9729836c251245d422122132b47a325b19489284184b284849657113acf38ca1cfa3c98c32dba203094481a62e9d509fc2027aa125b41804d8c9a53b1750add0303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x1000c80030040000000000000000000, 0x428145249200000000000000000000) :=
  check 9 10 15 0x3843860e770fa838957096e779ec4d8958381c30799aad9632c1298fc94fa07b349bd2a9b384b704a9edc21dd6e5f81f64b1f1dcb74dbfe3673032ce6993e87d0da67212cb3d81cf2533a04424994189d98502cb0e73e80b6ff92a2e77409563212547c6ec6d3b2d816e4a61659dc50a14955bc3c3747aa14ee2549904a4de7d4c9b41f5324ac3cf610936a1e7b07d778849b5c2cb4188787965a0450adce1212384fa831bc254de20cfa20c948f26f106999086e94319125509294aadc7d879ecce0de6d0134aa6f3e9ecb704ca0c4cb76321ec837096ecb3987b0dd3b87b50814cb2dd2847d2ac641f4f6ef065c65093b8379ed42b7065addea77a1409f99985093be323e83d63e61284339f5c2832dc0c16dd20196e93d67e552da04b20ee555091917e08133a8633031078a9fe1dcbf6e92a16cbf41dd31b0375ff334d83bcb6e905b7fa86361ea92a365b3747b8194e2e0bf40840b2c5f20dd241848690d2b712a7b1036e80fcd259375421652b1b0285bb333bca60ef2ca84958da6cde1256e8dd37c0c818673491937a848d840cde53164f246c24b3b9fbfcf3232a51c2673496c1de5b0d2a11be36374ef0dea129a6c8506741a123c8d20a120e0e4942990707819de5705336a7e461e50907a96c7e697fb2cfa7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x1000c80010040000000000000000000, 0x428145269200000000000000000000) :=
  check 9 8 17 0xfe7d1d2952dc81917508fa094bed6f034a8a10fa9f255e67b09727e064a8384f67707970a84dd03f9dd42ef25416e06464464db0345dc240c6ea5dde1dc850164a64cc0cee42c1cf33fa7df60ef7a9d2812540f6fb7a8fa232f33f83fc64e90429842ba6606f577a7dd68306e94d42398e70e982a3241a84378fe0fa0deb726d24e60e93a95d06f57581d27b8bbac2de2e0de5d0244df1b39c5cb734bed2a11591c5c8ba3211ef725c3da0cee0fe590812e83f90c7b9dd1f23075964ba8350bedde72a6c3acde073c5e36738381de37177d833cadc207abacf72a9f48311b3eb84954f883a541ddd250a6dca20c3e820e468b9f5d64bc1420dee2849575beddeab03e9fc465f684b84b6246464c20ff237d925849dc0553f90f2529a856e01d4fb03479fc9b2667d8eb4d827c0d6e6920ae94a83fcfe20a837bc94419230eb91a6e0a559fe7d26424683758ee4a848e32a15b956fb1fe184494fa4cbd491418494fa5b3b8834a8919dc1a50e3da84955bc0dde1ec368dd708fa83254246ef929f60fba3c64ef41859478833edba5b07b12f7da12837a8fa4a87d96c2467d266067da0ddeeb01257acfca65b819033e92a1b43a4a65d0b23a453368f24b26426b0712cda7d419fd3ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x1000c80010008000000000000000000, 0x428145249240000000000000000000) :=
  check 9 8 19 0x1fd192333308599889404db090f588889848dd3d4a13f8f670bdc3693f3d61224b11475237ba1e07b309dc8108eccc94a5b3f43cc66d8c87b9b4f501a4919dc44464daa53748a3f0892e885174a54f8a53694c8f3f81e429a24db1904c994952166a21cf736c741b4f30f70c0c2ea3a12f9fc4529455ba8c8489744be22dd4744749a13b3494dba449b4f2095889b4dd2220f74f81c75eeef14e102a12553e3fc0fe5d92a042064aa12560646406d99d1c3c919929327f9d8f70341bcc1427b4085d0f247512309b5061bc11f31bd65a1fd070311181beca74a82228dcd5f6952127a8f33f82e9843a90336c240a17da125d1b606798ca0d3e1e4475f6a1254a7123539320474da4d8c942fb264f28377bac4141b60a1ff2d90bcd4e1eb1d2662664346c870f56ea44539b4c7117d90520aa7036cce32277230f72da0cee00b6eb31a267a9292b2388841846e0249318f31d13331906dd50bedde72a6c226367581be031b08942a22fb318488f5479d485202445f64754e890a62163648490a163a3ecba7704eca648c05126d9183ddf70104450a637dbbd3e21e246ef43ce780a252524a48891a151177a1ee9728398ef10f709a4ef251dee9095a24c670899a247ab861e4447ba3723779bceb0673193f7781124d8798cef8d87375a9c08a7a84521ef54498ce19a91177bed2aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x1000c80010000000000000000000000, 0x428145249248000000000000000000) :=
  check 8 10 17 0x254cf1b20e3a64af796846d37010e74da54daab0558ab3e98e2281911081b2c9e7d29d3e105739f4113354289f2de0682cb45b91b013f293298d96418b743c45f6538fb3d4a8849945900f65bbecb3498ba069522227df687837d2445d6f0302f9ce2e30844cd6129f9697426e1232d2a8184fe2252491b2e128198c48e0a88c9c29c7e12b84c8d969b4f83ac140634dc8c839fc45de7d7a853adc1d4fa539069b06f4d842c1496bd62e9510593848d1e3e9761245cfe32c39a9c990f55383d66a6565c25369f1060eb113ebbdd2eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x1000c82001140000000000000000000, 0x428145250000000000000000000000) :=
  check 8 8 17 0xff4d9e4de9719c8b043a6c8b83a3a81bdc0d2977d84f63a8cc0cf211b4bbec08537ccd1545c1c23349496af034396c21e0e0ceef0388d31b2d81be36690de9b2ebfc8704c4de4d2040ff37cccbe11b7f9f26f269a4349c4ba09a8165c1d164ac19c962d91611b2e96c1e64d2ea2c8d9e536ff4b841cf27f96c83a2c16d024582984b339972b3ca5c1a64a77a1e0646c1171b37a6c930f24be7627f2579a4715045cee4b0301c5026f4d92655826c9e6f45c1def2110a0f27ba15561f67900be6591e6a811d4ba32cf267498389740a7251eecb1c4ce3dcde811ee89071379e52e1a43dd0225956711bc4081964d2fcbcf98386599d125d4589599c9724a494ce818674bbec3ed2e9308dc84f941c9e06792904206369d94c8929e7e24a6741e065b06f24c8133a561a44099e3283a2d0f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x1000c82001100400000000000000000, 0x428145250040000000000000000000) :=
  check 7 8 14 0x33c3c0ef072da2c2d889245f64d41c25d2691267878631078d837ca63277875929225b8180b66f99a07070bb0f45a1c2ae0e03bc5c26a5b2463725465fe5545ba40a66726a0df3587922fb438775592610f0708a964de49a441ff2532e7a83c3d16f705f49917127033dcf30b648d962f8d248bfc1198196c8b1ba04ce087cbcf3349750ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x400001000c82001100000000400000000000, 0x428145250040400000000000000000) :=
  check 8 7 16 0x7fa1e1bcbe7913e1bd968504cdd27ba7a6f21d1640c4b667193a451937a2cf4f219c26cf277a1c2d8f71ef0f3bd5627b033fd0f459bd0a4d0879bd161eefb022e1f354394622e6e28cf77783dd566f65cc4485eee94287bba4fb3bcf31502398e6e1ee879bc3ba7c9b28d0a21e8196c81a1ea3438485ee8787d9966f4b8dc466067796c4accb9686781a1e7b8f2a3499d41de6a3c83aa8c21546ff1032da1e3dd96fb1ee0df3316d164bba4ef04992425c673aa8dfe3dc45a161f311c82146722ccb98c3c17e56659df0370840cf211622dee87cd5033793411b22cd503458439e5465f1eecb0f774bbe2289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x40000001000c82001100000000400000000000, 0x400000428145250040400000000000000000) :=
  check 9 8 16 0x4da0e7919c9a3b83fe228ba0e793a5128b077888777fa069704dc4483a4c897b8ff40d2e09bc45ee6f20e384ca44874bfcf73ce6e11183a067f9bcab599e517331234288b0fb4b907459ee870ab1d28b37a162a1117b9bc222e937a5c659664399d12490cb5590e41c4c60e41d19384f20779a4ae7932855385133345807788cbe7efb1168dbfcf94b844a7c2263283a2c33a0e93112878196c17d1617c818aa9724c839a4f209f29b2d0a095c450320e49636ff3ccde8b10e1117baad03065c1e628b37a1425d36838ff2328187fa2cab26e0f3d349e49a2065b1fe9705b26d0a3909b4b93e5592640cb6793ac841368525e2a45812ee9959174d87bb2c878382d9564da0e77c8483936f71c91cea031c6cea222f737b2d129103be2281934d22228904dbfe7a3fc26dfe819345f8c919779a410f0395b84f20f9709231503cd126725c9b2166222522ff2567088948c0ceaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x1000c82001100000000400000000000, 0x40400000428145250040400000000000000000) :=
  check 9 8 17 0x48c444ce568c834a0434a2c918dbfc7f8a325c918881d52f1b8c917030f240c40a5c932d922fb0116a395be61e12e45954e18a8449bc3edc221e70cad1212efb4d9e62246c2571b43a8c0de79958798da5c0f95195c6f32a2c222a39593345bfc43843cf240c45154bbec18e3624448bed2e5193645bdc77370205ff1b0b645c1e421075581a643070b71b37a2ca309b3c8b69719e2208b83c843ed0720f0328cf31106f429048188725e223fe2a126339e488a368b21e421e4458ceff21cf7519a4819ee51916e1a4820a1c43bdc06988c3d0ea30793490f3790e8b03a86f3cd145a0fb4da1c8b34a5e6e4d08721e932acce0637dc3d2112390a7c937b83fc8ca2b07379573311b11199a37073795681c841193c8de693288dcdd1283c3d1603ac6e1e7ba1c932140f269879568b5197c09b2113326c44d209b1c9652224c3dd03999220ee7e12e2511187a06a3269a50e27e693b8f91f69326c3de0ee11233fc81bdc8e913a816c9b3a8c63b82d9dc5f188825506728df21ee8719c81a5c41c9a8b28c8648443a5c8b1165b1eea34d9a409b99c45ee0ca8b3de0ee140c947b843cd24499c32a45164642a8ce9308ac6cf723912913a82462a751f290867559bd0a126f719c9722c225164f888bed2e5b26a1a51619d2e42c3c349034b88933a8d021fe91c1c81845bfdf31915649c447b92e45899be44b94c5f8c84bcfc819ef330894592f0f1124596e2224c298e64255026719485f2087cac726513622571bd1622c6f2323785390c0cf73ed2e22c67499a4458fb12b45c0ca388b84f2cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x1000c82001100000000000000000000, 0x428145250040400000400000000000) :=
  check 9 8 17 0x22c15d161c267499e41be1e0b69724c8b51a041969326dee3fd2e06f659e433a1e1e25c4bbfcf941c27853be50f0f10f032d80f32b91c3c4ac9b3de42ff0679586725dfe70c0d467507499c19cf27488893cf918deeab3785b0b633c3c19df64dbdd0e22287222790de1ef113fdd21bc813c90e5545845c3c45bfd0344546851ee05f34a8cf21961dd3e3921d0a0872d99c24e0e1dcff24d22f706721c918182fa4c9b7fa8cea1d213724bdd17330be12ea3499e440d2613d2e1e433a1c932d92308724cd270c0c22f3144881d2d26ff519d47490722283bdd568186306513365c1c9e2363e60f33484f26f4593620e2d9bc384b711438439d4ab51a149b2d12e04b5d2491c49b3345838a2c894f88b08b7fba4a302192cce4f9e47749831a8c25cf274819e470308ccb49aff51a2410329934b6871f621e061f6878784d996377b84acce2d8f2ff12e3c8cf033dd46933a8f728c3783edee8722c9f2f8ca22d9653cf40a32f9de7945a240a70f2d86593dee21d467503b8e53e43827d965394c4d9464b13651bfcea3d0cb4d84d91657558f7236792227bba474a9c7d84526321262ef7baacde1c416c8b8aa066f051bde7b11439350b1d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x1100c82001000000000000000000000, 0x428145250100000000000000000000) :=
  check 9 8 17 0x116495362356629222e573f03fa35671b3b91529c53a34448a39594e45c750a12f2ea3a06f9bcae668b2324c67e0da8ecfe569707f13f8a976b20658aa7e6a40c9d9709090a4c909228da5c46aae5e3cc14b2f48cbb253bc528f2932142ad0a378f23a8489d46f36b2d3648c1468b42cdc48d267990a9b1258e81fe6e651bc10327448ee970ba1fc1d51637cce4a9b79b2e12474242934b956143379569722e367711665956026a2e366f08e9348b8da5cab099a4c814b8ca55b2e6a13452c75ca0de117379dcb53d4744f4d655c8dde890e211d91bbd0a52842c8455877c86468d848c8597151c421e7a892e89086f65a9277c5438a24da9b88bdc1cd560ab8895c6f458ab16c45ce645c6c234d645bdcbe2226d38877090974eef7089369c53608d26c6c13384a14812694a4cd1a8b29a7159c1c07137c6e221fc16e365f11d42a22ef51826f33378b63f9464d06737bbc1de5d3794b11458ef050c9b2d8ea2c116ef12f1199cad2602362f2d2d926a30c625e221cc6f42c6d4e05b538929351a00a52e9de924d17c2fa14b68d3fc6c95838c1e6617c46a945281cd0a4d296422d8fe6f8da2d6608b1fcb675146ef29c4c9265289728ceb1d11124e4a0792dc75de1c63608996ccc448e31b05b3a9dc8545824cdf21126717b846e9277122408811d64a5b1c52e5d08d9dcfe3c90a0ee353a8a724cef449b5361661dc8d9588ea25ee8b08d3f8ef9183c99e561df234d9ee53a8c28c9145a4648d3659822e4255424f208b26e333d01e53659974a39ea04b606d44a9c2d8fe48a2c48921458b63fa6cde24433a8c7f146a704296ce64d42266b2d1e48b494feb346c6d96ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x100001000c82001000100000000000000000, 0x528145250100000000000000000000) :=
  check 8 7 16 0x1963ba5c0b69f458cb1ca714b902339952b21e0cb81b9440dca7f19c1961e0b65181a2e7a32c2565f499570f0ef498fe5986f65c0d1a6b0499162d9d432d6626cb65d9689327613e4597529819c63a0e6cb4acff468671cc7f4e8f944488c3c1df033ed118e99448e068d92e1166f3fa1eff9e8658e26507149a230f2745b979e4424b63391b3cd1a11b379025b4e82da5c7d84698d032d9263b8634d93424cce134b65f0fe71ab84692449a5e564449353a1c1cc814988785b8191d21217c97a3a7b2d7f944813a8116067f52822d96f91f3033bd11079a2bfc0f33abfe620be779ac794454a3cc8b9fe65c0e132d12688884994ab2f9037780b70343c33bfcea3f9451165c74ba236ff12b879fe9307520473294872d82c9ac5b294be77c0c7285f95841819de0ef969034b7fb2d1aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x1000c82001000100000000000000000, 0x100000528145250100000000000000000000) :=
  check 9 11 15 0x19625a5b0b6794983cb2d3f03122f70245f72381865954917f851cac1bc1bcbe8732cb70794c6c1ac91958154d606b2acd43ca4c6f65a068d276530f0939b996146ef049995467bb2dfe13a4b0eaa311b4bbec214ff5191627df65f0973a89f7db2c16d3e0d65b4987f2991622c3ca4c87338f76584596422cf25d09a3c9d413e7991a1546ef81c741de793dd2628cef3dd0a4382366f43d1685022cfee132bdc2ad0aa321c9a43c16d2efb28c0ff4bbec8b043a8e571d28822ca395c0cf707f4dbedc24d10f45903519c206f22a2e0e7d97c1e546879221e44fc0cf709796c9199a064ae1e8b838ab0914f92655cd46f7db2c4ae7e091969fc8b28dee10b3b51c2dc7422d232b12d5193e59c8e06ef2ec448784b90f49a34cb84846c251708b16645b2e7a1cacb46c3cd611d2ec3d1b1dd0e1cb1b4251d2443f88ecb4de21e8b3bc9155a1411b07919238480678e995173b87a4c11b078d848a5e120734b9573f0ba175ca7c82e99d2e4ea2e1ecb7b822cb6658296e59696c4acbe5392e9332e3a8bbfc3e52345e5a1ee9346c242966e53833a2ca74991a0ab42c7422e3a5d2568d65c3d4731 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x1000c82001000000000000000000000, 0x528145250100100000000000000000) :=
  check 9 9 16 0x469165b0fd09a1de77204973aa2cb69b022d36ef1030f9d9f611624c8b77837a349965ace061de8b12b499030f979ac459324992e0b6cb06965bf465a5c79827a5d938fc5377816dfa7fbbd1b3cd967f4d833bbc349024cb2c1328b2f89b033cecfe9322dde1fe690433fcfe45a4c9965cf566790d265879a5d023c8294ff968ef88cdc1feef3a902cb3f825cd22570f0ceef499d47e8fd4991a2570f65a054ea3049bdc870993b83fbdd264393411b3f9dc937b90f2936843d2688cbd031fe88bde3a09308b81883bfd26b32ec8449bdd3a04b9d4ba10f3a9751624d11252b33c826cde7543c7449824f453c813d2e379a517652e89322c498f21a5314592f216594e02962249a6ccb329e4879488d9dc930cea732ceafd1fa10f2da5c4ba2d964987ea6c43cfe7f89b22c87a5d02cb0977e92614b0308b37a4d6610f2da0422dfe4bbf5965d9083fd66930820ff4cd3612cb3ca763271 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x1000c82820040000000000000000000, 0x428145251000000000000000000000) :=
  check 8 7 15 0x142f92d8da7e84c8a124ce32999a2c214e622419e767105d27838ca4dea145c6c17c691cc09b3493d42449327ec1c4489b3f50a119414b2710714097c16ce24d9bd431b45bfc414fd3fbcc7a8fd04caadfaf54182991983ced2619c284cf19126fd033a04d20ba7f9a48119d42499c5161193d4a73b01a513319dc6c46c6740a2cff0f11b4090f119408f209f3cc6525504e33b49852c641f23938889089338679d9e62af298d8a5279c44cd3538a36dd8c82f9ba797a96cfe464409fcfd0a12e83fa24de0e24492d324099c3e833c951913ce27ec1d1703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x1000c82020040000000000000000000, 0x428145a51000000000000000000000) :=
  check 9 8 19 0x40c81b7446606839c432d5610f55a2d037aa641c4f62066f428d2042ce4726f0f5779ec40cf6389966945a840ae692d81fcd3253f445a0c41d039ab863240c41a04597a81f2678c8e30f0ce19d2642c0c418464f9929c60e20c81bbdea135839fe6f4da2d425d10f9580693fc9df265bbd1b04fa24b67e84496c7b3f8670a1949ed237788928597030a124ce207d5099d0665c3e3209333cacef0389fc7b818d219c2d8f703499030cf0f65c649b6e847632465ba65c3c0936e9de5b33877a24f648d97037a8f9039d260e375fb1b0e607b77c748d09f448fa196891f5c22245946c641df1d46527332d81ec8224cfa65c65fb03034be5ba09334be54228596082dd3d5fa0f6dd3d51b0f04994cb6027c7b2096ddf030e18cb2d123841fe5f81c6c1031b819ec349269b040904becb6e84dc75ea7f9e814afd2d9fc40dc2cb24c7f8204ff3b32c214b6378204409eca59d96c16646cb3f93e5f8193b0ff659fe1e4dbd4348cb499067a91d3887aa327b77936a1026df2ef3fa3645448d967f1c4a53d61e126e1246ef0e13d84cd965f1c4fe07fa69c527190ef386463d8409ee2ef581b76427901fcfb037a849bbc8d0ff658f67f1214ad970f3c8ef07fc0e3a7f033cad970f1960ef65c9cfe3961f310919fe060fecb29e1ef54483bd27031f2103939de6f348a1c1c8da6ce28b07d49832e0e7cc9d2b3884a4e240cde5946c3d4305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x1000c82000040000000000000000000, 0x428145271000000000000000000000) :=
  check 9 7 17 0x3d419e562dc0c4ae068909f22cfafd020633038d80e4d289205167f0dd3c87fb9423dfe8b3491707d27a2d029b1190e2f34b9265182a96c4ee1e8392113f29c652781a4c8c83e96ce2465e697206a303ce325b4ba0e51a6df28b8f94dc2066f1f5f3250be2043e4d23ec94ce1351f191194092b232ff1a420b4327bde4212192c0d071f2ff464b61f25d0ceff24219c2c97e32233357ca0483a4e1e092974ff278ce6909ac6dee7c92911e94cd6066f489c43fc233338b899c5cf92dc1c9e22e7c89297522710faa32369723cd24387f85b3dc91838ff47c84de9b45a8427d7e2fcd204792f035f9b532072a4d3e7913625c2dc0c9f5fa063226cef01b4e2bf819de99028e06e53c90309b28cd28127c935fc64fa0671fd267117c1fd36ef081a4ce23f8be3dcfb41a7c3f44b8935f91e713be0620d169913e05b5fa5c8b17ea33e887afc22c9e991e5060ff170973887d51c64794da05ea0793f9469b1f408c96ce29781936bf09951a2c206bf38812e83909c45f3ca7dba206bf0cea321e3d4ef7b877b75468b1ee22e0e28c7f1e4bf81a7d12a509b7c88da84f532e1e77832d12e527cef828e50a17cc3d0e19c33a842d8e150be432d12e51ba224dd4284d8f68d16dea19c872047b50bbd46a7083b765a32c2843d4fa4d91250c16467dbdca377843d9725077a1428dde87b2cb2897285d117879eef52145f91907bc8666997a922830853d5c27d0a37c9de21e5d2948b90577cb4d210677974a342882947177aa24224bf8b9f211aa32fc4497e5d9d9217a90506938c843e64a244e2bf83899c9c43d079abe51b7b80ba7b829472b77a851612e8905b25ca3448bf28dba850bf9984484ce129938cd483b84ef7bbd44bb2d3eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x1000c82000600000000000000000000, 0x428145251040000000000000000000) :=
  check 9 8 17 0x8506321e22f497e8ab77bd4be8b08522cc63f84598c11d266b22a7c8b83fa4dde12981994538091722efd07f49bbdea6d22a22b0f8c82da3602e50b616d1a348232612da3446b952e4fa04094bf5ea929b6060ce1e4d6559b5de20719405ca992320ce6b3291a4b9ca2220d2ef7aa066545832ba4dd48a3c0e934bbc1a4ca35a2cfe0f232a2ce54c872bdc6ea143a62a6ec447e88d1e62e22f3348dde7bbd5029b1291fa997a8329e60204dbddd279728214c617dfa794f90345c8aba43ccfe45d370121e40cc6222e54d9f40d67946e06dd40afc40c6b95936558236f796bfc8e8f708d97dee7d749df1140d017288f1de670e5349ea8d0cedd4080ab9abd61e5f23c2ae6ae521e49e027a84adbb0f16e330303d61e5f404ca030995bb191e501819ca7f0fe1ee5b72a6c81a22035d2dea49bfc4b63303444ca1fcf255bbd16127011de46e02f73cc3d51a5f89699491bd48d7794d0729acb67ba351d8087f17e4ecd6791358ea228b6ec0d3e89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x1000c82000400000000000000000000, 0x428145251240000000000000000000) :=
  check 8 8 15 0x8c887a07193c9f42e915404fa3dc26c448540ba49904199e1e20687a5f193c88dbfc3ec04ef7b88dc044cdfe144ab3ec45d28911b3b97e3bd121ee6d14e8d74a442649a2651e3744d4d8419751d3743a51e3d5066309a0f31d7b8429344649a3bbcc8f7fa6d422524c88b9387fcb632a11321fc3f9b6027a9012529398c3b9c542f70993888ebedea0ff35809110999a9192d9273b1324a6332b132123251bb013f87904b3c9fe3227f19405fb1b3b816de66d2321e663959191253b9fc718db7502bf81838c641bb2150c04143291118dba66af7119092f70a146472bf9abec404ba6e846cef013ecf57b91b0a13bbec42902464e25b5fc0d3e11d8892623a7181c6426cd23c838bdd1a1e44691b4dbdd033ec04445018da3a13626e37117bba5ca97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x1000c82000000000000000000000000, 0x428145251440000000000000000000) :=
  check 9 8 19 0x3fc39a4ccb2564d85922516ab070c64ca1970f1d2858e9011fee92acda0e965cd4ff46acc3a5ca116710fa3e5f6793a438872c04fa40480b94f944bdd565fa5c1c30f729de03cbd4d6ef4f8468dae50be8b27c4053eef4486710f6e895a4c3861ecb40be43841ad1a8cb2c8587b941fef53a62e404102f57fcac7b338ff72bbd4e256dd24a0f5259ae024981267935c05fb032120d6e11fd264286b045e026d359fe06811019d8ff4d81fd270f3fdf2136ff1d2850e187bd62e10f45dea43d2745e02fd226068b06b8181e48b80c0dfa70a7d7ea306e98e42040bddd2879341d4e2203192e8fa04c9366a42cf40e30f232f32a9f50208193a325b080cd6321ee7d3899c6323d1703031c3e7a0b6633a8466067fcf41c422af79d9f67f9e7252a96c156570f244ba08cc0d0f9d9e624a817d96c913ebe47d838cd6060893b98c8d91b818e32720216de60b73f46df638c64ba0459c63270924fa9f5f87b1fe751127d01e72d479124dcac0f29717c9b959ecba0f2893eafc32e1eab008e673e8ea3dcacc6132790174eb2b31a3d56ef07b7781de4b18cfa11d1b2b21ecb33833a363609b349c25d1037b89b2792e339f57e8107d1e4be808f5469c20faf97b85f7787d00859a9f6225f496570f3dc08f32c9cd3030269f4652149e9b02e9e43ea142872b3ec961ee15fa2d46a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x3000c80800040000000000000000000, 0x428147250000000000000000000000) :=
  check 7 8 15 0x970464b6814b890923258192a71040c0c95929f67f1258a883c95ee9b099016cfa4c9c4899dc641f4b6dd81825d327113319095a664a77048c94b67da7d264da9409f2dcccc24c83e8991f637033e4fe3e536a314a40884a04fe4f84ca0d25112a50699284c93e4f36827d0244cd4b67108c9de36fd0fa103259d8a114b198d9fe0626c1fc9b3ea949f26546b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x21000c80800040000000000000000000, 0x2428147250000000000000000000000) :=
  check 8 9 15 0x5d8c9c5331fc1f319878533fc0c43e06123033fa1c7c8929a413b2dc94e206987ce52a910692330f45c9a21e8b9a51d4aa2606b727c01e502a18dc5ca69b1cc264fa12f293890f23cee1e53e21e8b07f87a3203fca5170f8ec0c22e4a25c8cc0c9488b0a6971de330f38813b8a9c61e5341c8f3f936f95084a4ee7f22c4a4fe08192a85193d43fa561f035ba4c08513610a797e922958dc5cf939839a7dee1f2a12241f2939d9ea1ea49a64da0e66924d22711ea085449ce2e49bf47cadd16ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x201000c80800040000000000000000000, 0x22428147250000000000000000000000) :=
  check 9 9 19 0x1191c5327f0714bcac14d2e102533fa84b7125388fa1e53e061369c56e40807d7c94e4a815096c1f5324f87d45c7c9ce1ce6750c94dd40845e3e611f44c8996e93f1b255fa14325254232458b93281081509320a192b9e331b3f91b04094e4a30a84f508d99cc2955ba8c26436a0cb71251f6325b99c1325bc64cea3132112991f4ce205464f9272b3f4964644253e890fa20e51c5e32812dc204a1ab887be60e0697c9856e930838c89303754b197f8697ca064a20e8302a9c4a6349ea7f0533f8eea528c1c5069f21e07a965025094cfeb78b9191267f1c4fb3b1421e4424ce49946818c9120f293079499bc7d38cacb6052c66765b08c96ce24492a9f0737e88499d6ea309dc1e2e494dd5282260f170a18ba0e6f5b9fe36b303fa2532489022323e4ce448de05b739f26717ce21bc6e9c4890375f2591d9a45f3fa043881de4a713d4dd369461bb190da23a8b964aa6ebd5fa99598930479a64b1912540833936330f24445e664661e25c3fca70f0de910972990748bdd267102ca44de20a7128d2611792a327105f338e22326741ca334be5027f508939347c81fcbb190ba7fc94d219ce67107c81a6927c8ccb649974279cc253052e8e6f538813d1b9c9a4174692cbd5074aa443481464f34a06324aa256e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x1000c80800040000000000000000000, 0x222428147250000000000000000000000) :=
  check 9 8 15 0x1321c5ce50a2d0f13610fa19c4fd02866b0f389fb17395164f94c4885bcb4e78b87e9bc7384da460f174a8910e9428ee739c53e07d73a6cb7729cc495ce0d2a1224fe03f9a502a137426874b9ca13f8be7e96f174583c9fc414fe812ac7f8ff45842a2c5f8badd2a22d3e21e8904b5081a61e82a85092550243d4a7f0f73f85094c7d0693fa2d0252a6c3fd2ab772a8c2648124b193387114307498930712f8409c41c502a133c3ce70e70e74099c045d0237a49a6666f388e74dc1d1626d462045b1172e9dc7313b8b83a62f3b529095b9fc3b8695b90209a5f50a2c4ed163f44ed16448e6719a8892654a0e2892548b5baac448399f43f4e24aa263e0de7f06f44adc990733886f4d9165baacd206f45936ab1fd422144496eab0d2254714289b50a2c749315092a929253a54a224952856e7f8b810a7340a5438ba5250879c5164d9273fa860b071199d85ba6ce609b5b9cd462843a50a5082aa84de7106e9a4e21bafd96a649b0349468793d12b745bfe36b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x1000c80800600000000000000000000, 0x428147250040000000000000000000) :=
  check 8 7 13 0x1ba853c87d4498c99044c3cc670bfc26e02384fa04c9e642671ce7f4a845cfee946501255ca24af74f840901448fd4c9ac23e9904c95d3681132890894d9015ba14d6ff59c6c3183f985fa8083ebf5014f8dd0897ea4a7d07fc6d360d71b7ea6566f311f4492545e4e0794ab75250e58c83597cf21ba9f395127d9583cc5c7d25a0be7d0beb318c9f3c9ac2663280c6dfa132f50953ca5c811ea202e51e62e9284049a6d4c9ac255320da599f4dd8c8991331d3f4dd80c6cfe1e4245065b1253fc6d6f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x1000c80800200000000000000000000, 0x428147250440000000000000000000) :=
  check 9 9 17 0x4dbfc3e892a029b59887c8517092c5e7609595a2e7b15c8b4dbfcd20e13f66b0f07ecc5c2202950dd35acc8b4dbfd0a3f5cf1b1ce03493cf6ff11b8084490a4f7f91b23709092a124d27bfcf6b34d93e3f9f226c17c8f1b2369f02fa1636b33e5faf303d52b269126b258be044a04cf2b2368484d225ba6b3e824d0af50f52463edd20c044cd63edd404da670f56ea0205f3e92d664993e7911f3c8dd9a8b37fc6c6e83492c938081b62e7f8e47f9266b7aa2dfa0572f9b41bb1908ec84d70112e23b3b45cd6f5369013d52a4b12e930404dd849acda4a9ea813fc0c22e7b31917222e11329b7f822ae1279f41111d25f3d9fcca20494925081929f4d2125879ecbee102f9ecca7f8ba2c45e1e88902099559f4790ff4c9ec34a2c87834c94fb17708615ba54408879fc9b8b817c70a54fe429ec26cd28145888a2c0ff92935c24d9ec0d244b849e751154167a20b3d4953674a32813e96ee507b3f8615b8fa08b3d9747d22eb701ca693e93c573da6dfeb38d881067409f49284099c1cb254996cfa414224fa814598c0b31b259353d53245893a2d26409fc1fc8192880c6e2eb78182ce3325119409360ce7b5992a7d04ac0cfe0aeb34da65e6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x1000c80800000000000000000000000, 0x428147250240000000000000000000) :=
  check 9 9 16 0x4faac998444d241cdf3370809321cfb3370c1c49c3c07b3e92ae183a221f43db849b7fc6d660ff1b43d19044cccc648893113073fa332d09395a331d10e49895c460e1fc388fe69030c9e8a488fef99286105f29a4c710899aa049f46e327d81a2c28606a504d4aa3fc943e5025b298086499744d8c8c3254042e8852049a8092a6304d1749f02e994a6938e91b19c12652185f24a5ea0614f93cff8c94cfa71458388c20fb0f7c94c8881ee6a5d4fa1e12fa29744ac3df263102444811f24ccd4e22369f21c1853e409f6330305b31a6c389111119f83b9761e53459020fe3882d976328acfd0f04bcb73f22b0f1ed163b9f5f207b3ea3a71029ccd032e8249c4fb193853e937d81157bcadf22053f2509f8dbec8083ea33252650207d388fe8cc94fb7c807b9a96cba3ec949fbed3e93115409f69b79835a7c494fa20533030f79283e8ef3f1e4f77d831bec7da442027bbccd63fa6412c6b9281b4fe4b1ad321013cc3cf77d9dc3b87d9dd423ccf29f819ca930797da6d4a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x1100ca0081000000000000000000000, 0x428147a50000000000000000000000) :=
  check 7 8 14 0x1120c63b90cda8f2440ee7f2da74931020ab23469422241dd0248cfe9d84844b754e24a29cc63b85d2748d39cbc5982e9c4891d4cb1d45888c94474ba6e93a8b12a4ea9e422121cd4e2328aa353d275172f050a74fe0953199439ccc134bab345839a2c3baaca149c7484c8dcb0f3bc2267e2453b1252443764a8e9ce86276430f45a12ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x1000ca0081000000000000000000000, 0x528147a50000000000000000000000) :=
  check 9 8 16 0x21e77049c64e24791309050a4d0975bec08f9e8fb8e9963244a2c083b74de8550840a9d3a1c44ea4a5389d83b75160a175a4c50923479bc38806f99ca4e3076ea2cbb210538eb4795f232cc1670f33a4c43c87b94ef236b3484d257a2c3bd1e17516718c846bec8b10f46df63f5173d44839a2d2324c2cd16ff091c951a44a5e2468d24d4e22c81216427cc3c236461f28b87bedba6b11a1fae1103879543ae227ebbd1621e88d1446dde1fc8b81b85f610334a3c59847cf49085747bf4b33495e8b09189397c253a71045bfe8a84a5e898c842c3c81a3c7f075a4c7f40df24782ea3cab24e5a2530324d3afb508b303fe328fcfe1e83c248c9197ca42055999c44651290be60e21f1946dfe8b266fb6e9e4087079184852323122485238da3eaf0751fd5e03fc966b3d486470f0484feaf87bacc6096850469fb078da667f5984b6461223fc6d5e11b2359c1cef025b074847e7f1dcc7254ce060c70f0652473741cc60898d98e1e9990f7c9fc10f8d8f27f3181c4cb1127526eb046e0f3d3fc0df609a6f0ef3c93c4961e8dbfc235267713b13337acc6327c1c4cd259e81bd1b252c8e26507d98cfe3b840e4a20e893fcf4ba1fc8d98c7da1f037e82cca4750638388dca4949133d81974112638da228788891b83d1d0f222ef81bf4de9106e9961e8388d9bc8d18c48c9606af458ff037a24c60d649cf412cde8959c3c374ca469221117c995f68b11649bad4e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x1000c800a1000000000000000000000, 0x428167a50000000000000000000000) :=
  check 8 8 16 0xa10de714940e250d24df27839fc1ba7929c29e7a838eee9a5c3c4250aa302965a6f3f89ea9d1723e3a4102679ea9d274b4ee1e0856e8a74a9130f3fd466b0e24f525109468e244ba49587aac12a50c5cfe438215126b1130951a7a156731121132d2543ca84ff0702ad2b4198844aac7716e3e256221174291a5b254871fd430f37852b74252dd32a32243192330f7f83896cab8381252b073765a6911209293d3b2121ce208745e630f6e9dc3fe7a083aad3a694a81de2f0f0772dbfdba850694a899bf6331145819e3e919198884a9bc8750c3c22d0e4a85b43ca122546ff53c6c928a50f23291b1928c1be2e41cfe49946a12d8a32249521c2524a54b4183841cfe95464a143a12142792d9be3621c0ef3cca4ca4ec6477899bbe7a3bd46890d20f25714a0d33d709be0e448348fd3790f3d77a551703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x1200c80081000000000000000000000, 0x428167a70000000000000000000000) :=
  check 9 7 17 0x1273f0812ea2c096938e8d2790fb0ef0940cba438077a4df67932c751503ed2645c54ba9d8c9c409da4c8cee88ba41952614665045a8cca938c8244e65b21e9374a9c087399be062068b246a788888a147711d77c0c274ee42aac3c8a745a4df608b55cbc87055cbcc622d17425468508b146ab0ee8d87a4e6227a7921c8ba8c444e21e53a439dc08b32a12793990951c0c538a745a12938c823612930474e253cfe1f1174a2436822994f24e88d5387e994214d6a75187e82be4b0f3f4c66f11b448894991e3bbed561226f2ad0f092abc930ef90c0cba24d0346a22035abc8524cbb0f0699ec0d118e857c6d1140dfa65087975f692903055974970f499dc28c9398a2e8893a1f73d3a63a3f54a48a251695090c0d0f2e9d20559fc3d4e25411d43e064d2567a779e48d10f3b9157783c92b1d4a51981a75f60898ec5c8da9d46494263238b9bca324c13b2737a2e46be40ee9d23a9e9e65e4f4774abed56a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x1000c80081000000000000000000000, 0x628167a70000000000000000000000) :=
  check 9 9 18 0x46423aef328529940ef999fae1268ef3d449e4870ee175223f40594394afd274dee103855f1b9e9940ae6994803fd1e926f948eafd709129183847666332666f121244ca3bc95de9522225e8945c428d2950958ec3cc61c41a4ca0a7156e9e4214f28921ca701ff1b779a49ec447f3281f26526c441bcf94491e8531a56662520778dee12690b3d448e2790ca13a77122228e2652e8237297ec1c1fe3a10e21cfe48d1e373d7084f4963b9bc65245129581bec10f252d83b9de95458870ca83a548f14e1f31141d2a8b14e234a10b65098c2853a773381dcce953f8a707133a5487458a112f94888cf4dd0859e9bb2f319193b99c0ee9d509fc4667a6ea228b7cc3c7783899d1204f4ca5b478ce4d3bd4209d5099c8b16d0e02093b3da09e4a103c91d3fcf52522877459952b037da4c2226509132a8428662898b8850852425734a22651de0ca4f42a251610e2531f214ca46d2c374965b04498e3e2326588825a3e750d231a1d430f0811d8854590e10add39820542679186510e46b7421c8d77c64b60813389131a861eff5381fe2e459df1908b929de9504096d1b8ba8606a309104898cde955783a4e2730e98b8930de3bba4a392a841219eabcde95879de1e445e1ea3003957c1d225d1e4096770fd3c9230757a54c6399126f107429de43c77a242bd23074a8ee8b8d824e1f2f07731a6649a541dc934483be7a893c843d126304e9de1e934aa2df6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x1000ca0080040000000000000000000, 0x428147a51000000000000000000000) :=
  check 8 8 16 0x75a4c75a9c2561e41cb649a2c142878c827e9196d027710e82a864a20af50299fdfe798492a1033d08d449428704a5434b87a55f60914791a1279096ce2f52249545c0c4a83f6528ec660649850bac246817a9430392816d0e3dc0c49820632a1224f20f689438934abadf61eb033a47a9d28d45bbc09384c641027374a9c0fee99294ea12567e244236327125516116951221228d45a12e93b8204bb2f0ee791169509193e4aa1839de2542331d414c2a181b948c89196dd26e8879ec409fd421d28d0e98ca4d0314212340c3dd24ac94c2207190f581a1f0512387ba6120e9204e70f5381c4dd7096c953a40eee50818cbfcef74a3516b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x1200c80080040000000000000000000, 0x428167a51000000000000000000000) :=
  check 9 8 15 0x7182bd50f3a40a7234d83ba6c1bdd20b65d1bd36f529ce60530a69b0f6a77a95e8d04d3f94e3d89b82a854608f979c4891120ab96c244d94ef539ba50514e44a8d17170399de3216c379cc82a2dea087399021031751c648b0e612939902175166f8290951bd5124944a5f68724b05123298797da4c465258b882c952623292c5d468150c0c24caf4d84da460a3c8147058ba1f3107da1c53a8cd31944845e4a7dc0cab10f7da4c12581974d20f2534d90e10390c947da1d051e5260ce3dcc4464d2a7495468150be424677829f681824cf2fb40e320a37ec5d03006f2cc96532382829d46fd8ba45ea48c206467724dd21564d9165308b9e5fa0f5539d323829cc46d4e2141b48b205faf58ba8c21ce6519170344848df69b01e6af337da0a930678b94ea315649849cbdf637a2e770874d8539a49b21d4649a0542ef0ab26dfa15e6f0e91e4deab9183a60a613ed2620419d228b07b87a9c0f6ab44882a85ea4dc5d460948ce69929bc14287ca63a1297ed25258bbec23a7b7da4c3d62ea3034975ea3b90f4151744a2e0695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x1000c80080040000000000000000000, 0x628167a51000000000000000000000) :=
  check 9 8 17 0x1097481cc9a5914271379fc1e5ba395d224b071dd1710aa75082964a6ea05eb0f3bc908e94981a44951522a0471748f3173f9473b0205d23cd24374897fa8ce69b0715981be42955783390c9312641c774aa4ae50e22843a4e28d3b8a14987921292a4c953383d60a893a4e6b3879deab03da8441d16953bc9b21844a2cdd394e622ea103da854e951428914212a9b2262e14ea172bfc10a816e88b48d1214e5b26d4229c348a78fa540cea73d91655a25faef51847c29cb6ff43e43190839bcd24f50726cf2950e14a884a1546484136fd77c5c8cc24f2dd0ef9e8692ac9b4a839c7e0a0a73dc7c8551a2405b839fcf24960a225462424ac3c1130f3da8cc20792dc1c94849646e51131734c3cde095348953dc3c8781124d338b70f414f6a353a85671b04a9e51e16c4867621c773092b25508424da4a87b46a247783a984811ee4a464125349ee32813d4958ba85460879dd42670f29308107f24e96798c81cd4682a05ea2429305582c94a30794091a0718c9e4fe7f8f551c5d425b04ac1e2e46525112a330925082c94b6a12249537c6c1e4e641d2a07f82a25ea2550528c4a4d23d60a90946a19287f0fea107f3883ca047f50c841fdea92c141a5ea17cfe95024a8122a863217deaa38b892c1444a8e127b5984787782c9413b3496ce205d2da460a1468159bd443c917aa2422e7b1298bbd4ef3483f65b170da1df337e9a51210f94c950724a1a489279dc0d3292c91e44bd5229545c0c4a80dd339dc98a55270f7c9de05b3890f3324c26c9399a551608ba36fd43c23e9241cf594a44d27c80d24f8dd1c11b279a5fa08a4f489dd129506d3c8774f43b902875083fc7423b0f339dcf541c8b4aa4e06fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x1000c80080400000000000000000000, 0x428147a51040000000000000000000) :=
  check 8 8 14 0x1013ca54e90ee1170755881bd47a83f4ca69206f594a5434a06891120a1224c66f22dde22c116ef31bd4a14aaadd6910464bb210de106f541e52809013c9c2950f53f522eb458a1083c5cf24583c9dc234f248c1e460e98b9dc8b75a5556af05999d021de9540d250b68d86e91a8192accc2065134b7030f29b09b2350211ae93cacc7f9d60fd3c984ca4a4e97a936951018d82adeafd7588da35028191d2447e9e41fc9a1ea6b468f2559852a20c469ac3490b1b26d66898b83c8690b6795995e65032c04dd408f29b03be33113290a3c956890f20818c9941350248bd5060d2f54a83cc6440bd50107799c923c90a8344c0c7a8749e52a0d23d4ff372ac7ac0c9b956ef44bad16a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x1000c80080000000000000000000000, 0x428147a51440000000000000000000) :=
  check 9 9 17 0x74aac81b2c3ed260f265126777c8a71f6790fb3b9ea873a5de3ec0ea777d9ec7aaad2a0794d9bc6122a8bbec3787b1297a9f26111782a066f25efb31bbc3e42acd26f218c2952e81dd26ef46bac3bc419de46c660605b77966ff8d9561030309b40acc87a06e5046cf68d1d43a98dde3bc2468799dd68d9fc7aa0d2a1ec8d99440e368d25483599864a04296d660ef44936ff8d818d124dbbc26d224483d974c61ed2af93d5d6059a24f71f1071904a4c25d59bd6072d089808791de80a25664d8949952a3a41861e4a5ea95759ca4640612da0cba0f2185125d1ea80a14f6b30f530a56071d040c0dca5986720c3d4fe41a541fe36b330a362e20c2533d4a88d7288ba3a254d27b08d94a1d660811ecce9503a98e7a32b9416cf6b37f816cf64399421cb63da34232449d4ce3dbfd1177c6c11a7b8ba360f933a3502102671f27787c994f58b9ed2aeb53a8c3090706f7489583b2dca7c90510618448a0d2a82b2c0ca7f309063da8e0623241d2a41e36ab232184f68d9eb0307aa46064091a0749dd1d31a555610af94d8850f21d2631ea8d3fa548151bae2eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x1100c80021000000000000000000000, 0x428147ad0000000000000000000000) :=
  check 9 9 19 0x4c91aa39188509b4990a21636659fc46cfe8b23a13a93234b61164dc549d32c26a6f22d1b1b3fabc1164d29d0a22c9b73a8de7090ee22d5e51942255ce1433d22aa54262207294f3d429bcaf08b44a949283bc950940a3a47409d2e9de4a8eabd4b1702150e8b8e94e8ba12529cb118d844c742ae2b1729c728394bf1d4c9ba1321ad1b26642852248d53cf439e2e11b0972cc4888ab24d1b3bc944961213a85084a15ba770a5928dd84a4cce10267265472b9182129d929327708192849b761251cac1dc7f9287984932e501026b1be7a8553c840379367a4b48d0a135164e844a8499255560ba29caa8b09591a66448a13f82a855379424d45b95271d13246902266460e69924c6f22e421173b50656e712a11972a56670ca8b499031165c3c99846924b20b28d26c9d8482362af345850a1406f50cce4608537a128d274a18d9fc731097984086f46c6e2eaf04e91b159881cd1a4ec561206b4693b1552a2c9a0fe1fd264394a1cd326d1332648b049a6cab91c2519a682665b2850255c5c45bce2a9d3882668d9bc55a2e5a890af116ab96a752b0714e02f9e6468532d3243843c448532cde125a0c6c46b2c37a4c65a9c0dd3ba14a78d8275322654f3f659ce1e28488a9432e1e8dc2409d49943074d99602d8d64d2265a849968d0cb2151a7326c41d0a50a1c8e898c750a4ea96366f3f809a4a9748937c1c1fe12f343c469320ee5504297e433b0933b8932fcae1ecb03c9567a4e8cb4682933f3b9748552888a941375b9596c8e87321c552694a4ec842850e529fcde2333b23b11276cb87c6d16197090449b612459fc36a9c2570f42a1c236cb458216366b22d4e8d10a0be8545a949690f4767a236879ac7365a6546ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x1000c80021014000000000000000000, 0x528147ad0000000000000000000000) :=
  check 8 9 15 0x13646850ca28c8b8ebfcf941c216362368b2153615f1b94bf4083934b26f1a5165186539a341363681810332e4283cb50f379351640c949a4e11163999443a5257c1d1b2521e28c1e4cb0343e3a45c4adf30f94b7402c9cccb37a471b24665a36a37f8730a73488b37b2c9302ad266742812c9a85164de4a4f2252dd1e4379168d34cac24c6b3c85192ccb1ad0a0d26f458e66587832d166f0671cd46378670d6854990f0efa79971d0571bcb2692427eb85166581815f1b40c16642e132c9a0b2e17e9bc0ce398fd135165937a1c19c9a7ea147915e3fc21e691b8e17e9bd160d25739a360f3d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x1000c80021004000000000000000000, 0x528147ad0010000000000000000000) :=
  check 9 8 21 0x2241319499489359fc21f23a0aac1b4134da7ea1f1b0fd9891d262fd999ba34a4c2850a2751b088cac968587aacce21e43cce872364b492c6e0e1ca4d023691906833d26a145049a4c50a8987aace610ea140c0cf3d496830723641c1c4891fa9606429ac24a0e5328fc4e9760e77cccf349a369b0591d81646583ccd264950f39b2cfe136711031fb07038c6e0e6b5282ec1d36659fc7321443c329fc7e43c1961e24a65839fd968d579bc87877c4437bfe360d33f41c46dfe8d0ce9381824e067ea0e677083f8de8d658516430345ca50f237a344960651c748785187f8dbfc8ec3c8dbf662236242a581a232d4764a650a54465a7ea6d070929761e1fe06f359a64a5d15e99b860e2ac2ec1d113f443887a85111fa8537bfe36494ef06750842d04df0721e386368d0379c26b838ce0de5977a4e061cc7f1bc0cf0f37a4d973d2691b0738dc3c0a370bbe83030474df4739c8d81a2246c46b2cdd87cac0e17ec6c277318dc3cba5183bccf033cccb4981fa5d87cc503529948ba229b28a14b1b156732865a709962770f40c03737c3e5681a4c8d8a132cb4ab2e851533379744d4e649057994ba659fd1a11acb10e32c98994bae1206a57ec1e5241c003fc5b21268e25d1bcce0e87cad03349bc7f09dc6ce7879fa03e517998dd0f378e32b83aad3a4c41bce6ab26c8183f9360e8890f8e89340dfaa544a2c0de6e837b2d126787810a6ec3e56799951603fd0add39c6cf3438a322d1aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x1000c80021200000000000000000000, 0x528147ad0004000000000000000000) :=
  check 8 8 15 0x5d3fa2c1165d3f4a78aa0414afd45a6422cae1fe79a2c129459a4a5928bf030ff45b2cfe2054e8d0672126d2d8739fb31328a74386b2327f1de67033c3c9a1033fc6dde8b52846c9a6594ca746a240cb459a42368195d165d2167a01e61e5326cba8b29d0e0cb3f94c14c4dd0f7f9fc39cae3fa04d28b46a841949b1fe32c0de2a6535a9d0a14e6519c3fa6d1622c539b41e516a112b46c9b848959b54e8543806581a049a8b52847c8d84963e57359193fc8e067fc2410943cf93cc828535a9c1318797432cf23f8caff2f90352a2d1a14e810a695a1c15ce609a6b408794590f030a74087fa34e645b2c3587f9ac9a10f2392c46dde73538959b47343a1532dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x1000c80021000080000000000000000, 0x528147ad0204000000000000000000) :=
  check 8 8 15 0x819740f26d12b49607298e88dccc9929c1e68b2e94b157ec642064b26cde53a242e867087934ce0e1299fd1b1b26cde5380866f839a41a48eca6567f8f38ac8483829a0f2b49c3c2482224f839bc1765683c3c9a53a147f10f2e8070ca6664f83907878fe4d378ee8d45a8421f2b4583bbcc28452a64a794c3d0902852529d1b352061e116284853f9bc22cef0f7fcf4295e64a61f218d92b09a0ff3fa3452c86366f23695c247091b39a6414e9e7080df2143e7a491fc9a7ea2e06dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x1000001000c80021000000000000000000000, 0x528147ad0204080000000000000000) :=
  check 8 7 18 0xaf40852bf517150819282ec55161b54e932641fc2ea4ca7264da0dea52ac8d92b4087f498934588a90726dfe7ca4cde559753a29c22d96fd0de1bd165583494b250a53f9bc3f834c952639d568b2e8379fcf29d8c9c4020f15269a4ba8b1bca79e92503d348ce8b04d94cd27929d3a45c3c89d0e292c6c24f1195c1cba8b5584ac1df0334a74f26f024a9d8789d4097c197333489d8c8659a4ca02768e3728f25268e2659a60e6f040cbe69929dcba8b29d26a108fa4e068789b13626d3a8aa04ab8b8ab0fe22f1b3c9569d057bf4fe9b1fa11f95cf49d81a1e933782061e93538455e68bbf40d63ca4d968d94b0f09e9952b24a7787970a4c77a949a4ec0d16dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x1000c80021000000000000000000000, 0x1000000528147ad0204080000000000000000) :=
  check 9 8 15 0x29c8b0de3f815607250decb3f51622d4e8d0399170f46a648d82ea051646a241363fa2c3481549a5b3f51653a341cdfa997f9f229c23e659564a8d2142be361033565a2c2bc32b2d164990242a661e23a850aa0879dca6551fe4a8d032dff25469028b0fd458879fa8b469024750a9981b7449894975161972920532136a52641fc7e93a6f9984ec0d0f3ce1293388a51de8b9bc126712ea2d0904137a12cb4488e833a4c892e8134ce6926c2ae1e3fc5d3a6f1260aa6f428107999bd272d43cba8b5087f0774693612333cac48d2933b2c339f30349c2496a3a3f487a4c32a96521970f3ce2a8b10f07194c64d6087c7cce930fd2ba2cca0db032530f10987c7c8790f94865c3cfd4ec64ee4da65ba2142ae1f1b1f2ef07094d1acb1264db741552624c4da053a46d0aa11261dc1118da0e8526aaccb4488786f449c32b41c81840c0d1b0d3079992b0ab2f9273387974175023790acb50824e528ec3c3be3a8cc0c499192328d8d9191fb1b40d0f65bfdba8b126409961968b08d1946f0311981bf4476670f6ea667a79 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x8001100c80020040000000000000000000, 0x428147ad1000000000000000000000) :=
  check 9 8 14 0x24c03d96deb054094a05d458f72573cac0e740c1656cb14622ef5929ba15f294ee360ff41a643ca4c424a77fa05964543fd0250c947fb74285ff1b022e532b49881265fecb2ac647388e9dd964ac2425d34a3aa1142cb458771178acac4cb2d5e0cf071ce39c6f0e72fabcf64ec44b9d172b08aa0ae795b2e4e49457c5d3b3fc3fe4b1b39c1fe40a9e7e909ca256ff84b2e327113141e4e48c2333b2bcb6a5116495175095e7b8d89dbfc9f850bfd1684a04e51097291693659fc2127f91832d16771fdfe46cab22e2e038b74cb3b9074996ca30494d25d38a2e5641c838713d871459472b46c29e467fa0a92b2cda1fe82c6c0fe539291653b2c1bcf624a6f424ee07b37c155e20a0d4ba5f459472b082c6cf63d51624b2b93a33174086f2648b4940ee8b49b2d1b107849968a8cb2864b2324aff0a75095e0d28b65c15ca8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x1100c80020040000000000000000000, 0x8000428147ad1000000000000000000000) :=
  check 9 8 16 0x4d89b5199723040abe36204929b4658cb409fe4e24a65abc8b1166d1254b51aa395bcc8a829d4628d36559972377a36142409fc2055e8dc24112e72864e8b0cb2c8af197274088aa2cda12a22d1b2751cade7050a1a4a32126509c4954d8284de5d13695458426474909b91a564e4ec26e76810693fa841028b8a88ba2c0ff178acecee09b2d86f3fc5445c150a0999fcde0ba5b459a455509c48288b4d8fe958d8284b671254266521fc0de71a896c958bc6c26642f357c1c2128d26e4622436a343da665a50c484f6ef26d0a659070b63c94249892a947937a6c246cb40840955420b6a50892d9ec77844a34a1296461029b23446902ef2d94e2e26c29a347b32e120ef449372d040954b620536a137c6cfe11a6d1ec424f6772428ebcc418b60b67b3f94ecb0814d91746ccc9f93b8c834b75de1967f40834a84508e25d32d1a2254a0909dce224299968dc7f102266909c43be427b34a3aa137c6d1622c41b2c7b06e9ee36399060b226a64692943d9e4be0f71b53a34205169b0a1999961029b8d9fd46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x1000c80020240000000000000000000, 0x528147ad1000000000000000000000) :=
  check 9 8 20 0x1b51af52540ef41c0d3e4684da34ef232779862e0cb4f966120f58ba7d2a08ca7e067f8593e51b09295ba19c9b034c64a27f0cb418fe9f3e9e42d85b4d9060da7b03dbbcce5b03d86d4f8fe060e12d99c9f7395e838c82999c9f22c117829a5c27d15e9b0539a49a1fcb28d087984b28487e96416cce579c27d0ae8b81839e323bcfa459650965a0c43cb209ba494e2e2570f849e5ea22ef52061f59653bbc7c9173cb847f26d2a1cc32e360fa6781a1e47c87a06ff7ec64790f5496062065714ee11fc9b7fc2421656232e11c27d81936f96ea04418810ef339e40ce7b81a0e320e13e97cef32c708484be4d1165981817ddf033fd0f65a0c1b4b28d7a88cbcc4ae1265a36ff15e6583c89a5f0f6af469fb0f07b4685799ccb21e8b2982f8fa579e43e906a58c88d3bc48cf2e1046c3cbe16506ff7ac0dba99022e06ef43e7a4ec81a2c9b07099d02cb8c8cb09a8b1237099cef07d22c102f5819fe84b849a40dde38447c731b539e67b0cea50ef8ba7cb60ef2292b170fea507796c5d3d9969f3c819cc30306d538ce8107f8186d848233032596c7b04b81b2cc29f26411f65a2e5729d027313e1df0345932a54181cd064f9847f0e63f8817a89f41c2432ce6990f6a746a24779e64642fa2c611f60611623244c0c1ce8b20e06e1339f48505f819866a117465c3033cc9b25881c64ef04d708be8b184ba40c22cd23c9fca711781a36e126dfe08b2e9ec3cabca71fc2d881b9c70a9d160f71715cfe6901d92c7b8b94e0f71722cfe1f432e47053e5de1df05045cf60a39c73a2d178cc0dc26740853815c5f1c9ff350bef9309ec206e72b85f3f9a51aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x1000c80020044000000000000000000, 0x528147ad1200000000000000000000) :=
  check 8 8 16 0xfd83c0caf026a07334587fb7411b90a2e560cf1722e135166d819bcf6116ef0f607195c851707559a48d86f389de1bcfe29c711fd961bd364850f087cad4e1c2733d81ee4b214d9bcd207d818e1398fe7b2bc3fa6c81a564db74837ca0422dea2bce224c6f3f806e6f458fa3dc1c22deaef0ab45a06e1348af08b99a1f07206e13bc7f7ca841faf50e17ac1c7eb2d26399564f8e10e140bf43d9fc6e984f58b89303f50a50c6c3f49610722bf4e627c0c8e7b2ac7f0933f95e9b3787f03992ce21fc9365a7c26ce687aacfa790674193e03daac812b9cc678b83fa6c398205c2733d60626cfe0e6fd1fe1e7b0698da1eab378879ec43cf646d0f559cd4e1031c4defd1fc41cf536a1e7eaad1689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x401000c80020040000000000000000000, 0x528147ad1204000000000000000000) :=
  check 8 9 14 0x4da2cb6693e64a710a793890c5c3f9f60621e7d29c25665ce64f090599282365659459750240c48c45cbf039088d8789b43c7f2c9bc879273f937090933fa1e7d3cbd41f24d70a1e43c8fbf49b1037ea1ecb3bc7f3e839dc24d96c384cb8d907073bd1639c8dbf47e91b0f3bd4e1e6659fcfd1e665a2c0f6a79585591b2b65c3e62083c9e568b40c6583dc751732d23819fc29d02196813f82ae2e84934cb29d1b0f7aa242055e1032529e4e2053677824cce429bc81196206f94a64e713bc9b45845a049307ccc686929c43d869164b65789396cf98b86f1ed4e3fc11b1b964d2949f25d32d168d8787c83cd366f348164a68d27c941eb2320f1b2d8794d9251eb033dc5c1ede61fe931ee061ec9e65a2cfea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x1000c80020040000000000000000000, 0x400528147ad1204000000000000000000) :=
  check 9 10 17 0x7b08c9fcde206dd4594e7112b3fcaa1bd163b906528690de7ea2c40dfa838c8a7116ab21e81a0c558cb3f5160ef65c0c8b41965ea99069389de3d4206f90deff32d166992811655378d30f55a841368b348697c81a64a1a5165b20c236ff08b73c0cf99aa2ae18c84cd168b9bcab0832c8d2817a83896caf03b9c4f61dd2642984338ab4195e4d90a6f0ee1cf19559022530f08cc94d26f10fa19f245421e8d8dcd3258c9dce206f349eb19779368b5097443dca7c89b37883d1cef8b83f9b4e523b0f848a5252e51ccaf3e5320414f8ef3796c70b2c878a39ec6f2960677c5c394e2418729c4ee879970944877a94578e552936379562bc7f499c42bce2419de993e8232e5879f20e1338fe9381ccc0cf19878ef11940838c0d07379ecff175090908396c1c476470f3bc3e840a3440bf4e1268369025b1ec99419231eddf031038c87f84884b9e1ecb7a80cb8cc3d266714d8c91921e831fd4a4f88ca04f61eca5204c3170f34f83fc3c1de6722bf54a7d0814b4f59191f7c92b3d51987c2449865c6506578e20ce1024b87c6440c96fd3ba65ba09b4991a5920443e367ca24225563f93624cab26d4333037bbca62153e236779cd0f559f4046c3cbe356e870c64fa999e8419cc276f50cb7aa7d061ea9f285270304d9a5420fd9da047b2acef7a89b454206367b6e841a841c27b41bd4810e13b8a3c0cf652b74c3170932bcfe2069308b9ed025f43dea206f904dc6cf68ac5dba26c0b70334a4cab00f64da4a326ea04d2374ef7ac5d426f20e15f4d70893528658cf0303d97dc2af7aa664279 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x3000c80028100000000000000000000, 0x428147ad1040000000000000000000) :=
  check 7 7 13 0x4aa651912b0129ce902064b017496d0504d974dd458e925409b409a67a3097422e06dd92842c150153c849389b3c92a0f9469bc32a54137013794ae99282aa341bd4a409e41bc814694a53e0ee914a95459fc1ce9b3e91653839d368b06316d367d4086905b17c9224a7b308fe7d0818187c9762a1272dc15038da2c4653580a0aa746840cf68d26d32a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x1000c80028100000000000000000000, 0x2428147ad1040000000000000000000) :=
  check 9 7 16 0xa731cf40f68b2e88b3c9464a9f42625d4589522d4a3a4954cb74519051352fa8c6f45917081249747aba42f9021f4baa33da3429d0a4a9065183ca943d5468d2dc8c29d2a22c45894974f72b1253a63a6e9dce20de3da2c3e9bb173f8409f6324a403e97493299aa8ce913f9ea521d2819288553c144ad468289ca05d31746c6c3f8949851a408711ed3222c831ec409fc3284cc8d4674a0a40a364a0954090a6f22c749ec12a63378e93da468d53b2c2e91a0e182d162e0bb21929320e1234de8b4a830a0c7713f2b1c220c8d8b96c1e4fa4681e4de812349a204fe9b91870a2c48cfe9a9c317094c14fa08b3494ae9469c40fe949a60b2520a0e9469fe2e90c0421e3f9bd16958d846cff0525420e420c2834a8ff250f21f482b847f3d90f21e951fd1a8b0709e4f61f279254e1235169965c1c14b4162e3864b454860e1323a51a539ec9283a51a5d3da2e1e14e8127c8307d264f20f27d51a6e46e72520aa8b2063214a40975c2116e10fa9f29422a642ea04920818cc5e1e20c164f6379028b3f91f4ac7ac5c7aa2c1167b389174951b0f1163d83da2dea7f8288308ea65c241d1a8b11b0f03d54a46ca4ca7f4a81fcca7b0713c92a9900f33d93955163d852994429ecfe4d08b204832a8e25d07b428fe4a895a947f45b764207970a2c850ba3ea041e5c29907d08192b2d173f82f9f42b8be991ea13cfa5d204f610107d29c645fa38e43482f924fa7a974195ce8145a354703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x1000c80028000000000000000000000, 0x428147ad1140000000000000000000) :=
  check 9 9 18 0xde4d1c2fd0a77aa148787cbf4de2c89b3f4207194042323193c3c80bf4aa6f3e81f4ab0f26ce11ba47e0673bf4ca3f427a7e9564ef514e197074748ec0cfd7a996426b08cc0dba7aa024083ec65f21f426bd43ec0440606dd24871234f93d5192061e081a06024d1026509b8ca027d9e87ec0407ec7cbf0332dea65909e4137019086ea4c73252cb23a8511b32cb28d87ba411ce1234708134f26b4d91b2332e0e1bb2b1168d23ae1818919cc7983c8793e9ac8b83a6d032480851e67a6b1be0e80a6c3cd360797ab86071d90865a2c809f52b11d32b7432c46c9a8b378e691a361e4f487845934df071453860e6e86510737a2deb0306f8da021171b47d36f37ea548c845e03234d84d9f44da15ba0817e9344d9f47a837606f57086b4da54f204d79a6c12b0f81931206859a83da7d02fd328f303d966026ec0c0c3393d8cb057658f70339cd412a9b39c8d1aa3046c3dba80822cfef51c445e520ff2d8191780b748a408376329310a811a446e2e22f1907f30b7501459e44063a1ea657ea664208d3f4928120e809ea20e7f08dca60e6b4acfa1073f9c26e89dc1c65819ac808cb1b4ae2e1fcf541c2fa351679079bf5022561ba7e99c7ec1cd6794983d5013cbf516994a819495468630692da34fa810429ad2b7a881bd4654ad2a40c4f8634a9ac5b3e8374bf1b020e531749dea95a32428656ec0c8ca02f3459e42049606ebf52a791f485358951ea6e9944ab8516995184a5ba22c8146c3c22d1b0710222b171028b8382664b29203176ea3b1b23626a8d83bcdd2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x1000c80020300000000000000000000, 0x428147ad9040000000000000000000) :=
  check 9 9 18 0x21e044975eae10f54a90a7f8187f2067f8429363a950853fa26360ef2ea242fa14c31712a4181cb8470a546120226b03779c272a24ce4d9f401669ee793c0d173381f5ff1b1ce09a692248c92a49dde6e9f4ce2fc0dc20be653f9e68b0394fa19d2a638780fa898798c7fbbe361fe6379a9c1fc09a3c9ce1ce694d974ae1e4fe8b1c2a79e81157095cba8b29c956e8458e5150f673a24455de44881cf51573b846308b3d891bbcce328c6a73ea0425a32cc71911b348ceef308f51cee126d1611c659fc23665bfcfe40832dfe7f308bb252062071126eff43cfe46cf33bd368b0813fe3277a9cca206195368b1fca742810335879e72b053c3cf71b3bc8db2c19e06739fee108b879de65843e068da2ccb7f9fc46dfe1131b799ce9b3ea1c40e3a48c236673ea2465a36ff3d4f902691c833fcf64581ee3a6507ace4f67d3391208e739947d43c0dde1065f21c03dcd63a39226066708b11d33c0c79959ea9570813343cddfe654da64184ba1fc24a7b7c984418f69929dfe0ff3ea1c17e2e1fe873e85f3fd3220440c3d051351b85f87bfd4e7b10f3185f1a4633e8f6309fe36087934be7b0571fe871fcb27c8269037395d026908710f7f8ba5f3d817cf6f52522e9f4ca0a73ea5414c832b8fe81349240ba5f3da1405f3dbfd0e3e8d21013e68e3910f439765215c87a1dce6145882c0ce72062066573cd40ca7f3e9324dc8c1c27b958459fc891f4ca0893e9328720c7f21e8aa2cd207a7d02dc6cf6a731bfdca8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x1000c80020600000000000000000000, 0x428147ad9140000000000000000000) :=
  check 9 8 17 0x1fe495e64ac6e8fa953387fc842233332a024a9842352a11542a35d31711a046c0d3e3f8c8d27d8d88720687bd420257468fa693743f69e46839c72673e82d985bb1906e9fc8d2688d8aa02e945a041ea87328856e8631fd2a40c4ed0695840a3483214d620ccaf510a2151ae926c3d5fa8e846bd4c2958b83fb75190837e90e4adc27792c3396c4687f348b6429ac34831c6c7f43a6cfa0dd819943d51a709ce9520215c4b7aa321f495469de08d3e96dc25f03ec0dea203037387d42a1c404f5818f315cd27f459e495a062da367786b07e914d679184184d64182da0c2d9acf29f03c9ae5a1d2651e6367f0ef3c830b9cd62d99e2e1ce9f2364d8d27384d9e5eaef134216363f4f210b1b0fe339e62e72c04fa46c16cf21e5c30339c25a7ac0d0f248c27e99c7a9033d52a7782b9350615cf27f45a2410669879ce07d43a14e70793289ac7dba4a9121cf19808359e4670ca215066ea2deb037e836891d2e066712733a2c8711624703404ce43c6dde3fc3e8797a8796ec0dc2116ff044bf4ca3ca1d3699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x1000c80020200000000000000000000, 0x428147ad9540000000000000000000) :=
  check 9 10 18 0x40e3a7b07b7a996dd2248102f9e6063499648c81739b41f63622f0f1318d88980bccdd429ea738067ac9966add2241ff1d328ff6ec64738818c9130101179dd3d272392cff9685f25442a0cdd4581ae3a465024b08541bfcf2f581bf407d4199c2f93e79808fd47cff8d91f03ea7cf3232471b236ff3e59612d6e99411295268da738837f9a4214b208b4294dba4a821c8b65c643c89add32842cf50122d131d0670729963e8d9ec41b2c722033d067329ce418f319358429941b4cb19405127d06b4285f4190e3d84b08396c8c20e3e7b3387fa0d1623e22e3a47dfe4b20411fa097cd7233cbd606ef2063bc3d49a3d44d3cc0dba4488c86d7a9ce6593e3903d8e6061e5ea65a0c893e841bfcfd10209a79185ea44c0d2ae11099187b1ea205ce6d329ba2041357ea024d1a66ef3090935e6ff39d0e9b1de79880a324720c1ca7d17cd6395969f818cb117429ac8d91b32e068ba1e730d64050a7a87d0834f8bf09065224f6e522e06658e66a2061cb014d9cc72a0c4283d69717495ce196792121374b7294ee746cf3808369cc7906d8c89a24e95c244a9e5ea5f0f219495398793ea7e061e61e6b9180953c9a4d64dc8c39a0c4293b46c254f28b04d95a367b87845bd50646ce6232837091b0d20fd0a268f20ae797a9ae462470346d0f1e5965f02fc6d0a43cf641a9c32e3e8c839b2ce54183ccae1e8da1dfe8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x1000c80020000000000000000000000, 0x428147ad9240000000000000000000) :=
  check 9 8 16 0x1263850e90921749944da54022666959ea3303424e91b8196938c9d26503cc64e9329c61f1d0ca0cb193c92911d21f2932c6438c050e10394c752a4743bdff2d32dd26d061065984cb1910f38c050e10743cde61207014a90f25aff74a34445d22241129b88a560e11a5d878297193c9f48903ca6c8d34a5443e3a46ba636083cce320df19449e48391280a5606a503e87d4a91a3cccdc244521475fe1f61e0a53fa248d12a11a939bce182a6b073bc14b21278f274829492388953d934384922672d405d24aa0a8d3788987bfe3621f2b0c224c9a5283dc663a1c2829fc70a94fa7912588846b9ce18ca3609a30d3ce13fa1e8711b469de0f64d708e11c3073fa1e9581840d0f7c9fc22b3346e0e81b84232f92a837954439fe060f70377cb40f64f2561e10e4d818464e30f73c744460a1c23fc450e1273cc3c873bd267d023705249bd0e74a1e7386f4aa3596a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x1000c80001000000000000000000000, 0x428147af0000000000000000000000) :=
  check 9 9 17 0x1d44acba43dd21fd428d2221d28d6e81649a6301dc9a6387aac4d8e13f60e0fd22c1cce3f4e2754a8811d28d1023aa6c1fcea2e8e946a843b87ca441fc9191b851102ec0d0748cb440cff1d3a89b98d1a95929bc0f3968ab4e9e63209f91cbcf76e84741dc791c62a5d0959dcb69d79a7c6f2add3090242f995c1ceb26e0fe8d06f2ec45ee21471026975426e935059929d52a654661f4331890c1c3a49a8653a8ee951c6870f3984687938c644651add10227b113c9ee46a841c4ba43c971bc718886f46a56060e225d2a5d074954ba1fd424aa3474815cf2a11d41c47f1d4b69b2ea7c495190e92da36566f0ba7ea05e68b0849e434c841e60e9b04f4e9c63248d03109429033f848cee4b1be1e790917994387a123e51d81bddba0e225d3a4dbcc1021de3b4339c3dd20e926a8d376867309b13d909dc7f9191a2632d0fedd79c1c0ca484de4d9e92b4963a4687143c7f6ec0d2a99038a2d2a254428754ad0ce608d31a564609587c8dd612afd425e6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x1000c80000100000000000000000000, 0x428147af1000000000000000000000) :=
  check 9 11 17 0x22af71058fa3422af34888ac7dd69b12b7c8ab74888bdd46e5206415d67486351a047b8319472b82851cae061069183a541f23cc0e8a02ebcd36634889198c8375820cc679254e93fa7c469393ea323cc2a8eb3a8c2831fc384ea26cfa91146106612e895bdcde8d0f74688d26cfa817c841d068d1d40a37c98c7f9e93a0f99aa0e0e7d081a0d1a1c2ab489bd2a08ca0e5e8eba41bcf94ac1c10226e2263a190f4ad46f71f28e84ea0d2a2468d0c68151c0dca0fe6520a750f641820d2a3d3f85d4698408b298292a202f3749f27d4fc941d31d097389f622091389c243184ba3a441e071109b218c25d4f9021470509137c0d010f772879a7dd2519f3150e9729f2256060ae5d205470f468318df2b1070711b04860b2b37d0cc641d060838aa3546f703fcd53e0eb95c55f2f30f9308971bcf24a94649e0e09ea04f2654848d8c851c760303a78414fa13c5f2e98c7f11174a0a194939367d2ea7c6f10f3e85195c0ae697c96cba3f8f90b6f73a430a54de8d01463d349967a41cfa394f9468e928d053ce028192a2c11d79a368b909ca14c20516a3878792547ca421bd2af38384d0dd4f82067a4d37516790fe0fa813d812f272ac848d1fd16f706e9c487b865683a541e47f20516a381a6404aa34813791663a18630dd319d41c24b9588d31a0409a5740a2d461468b08b46be5d6081909f305405e6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x1000c80000000000000000000000000, 0x428147af1100000000000000000000) :=
  check 9 9 17 0x3da447923410941c8dea20af53ea04146ab0e94ba04fa10f39a054e9508ca04e93084187f5196420e46793a4fa146810830f27d819fce101e632205d32b79906416067184a7c43e12204fa105409f4a74a87d0ba1f4a728d030f425d2e50f20389966ae9799460a34d9f4dd7c9ca23af346c0973e9ba46ba66a9f3960209508197840cbd2a7bb968673202125709ad2b2303fbd52a72a5645a8e1e1362527d27ae5484d63c89b0dd7093627cfe434ac8c1bcca2332106f6ebe4f20379f64af97b88d1167f07f37a6d2af38386500caf59093448b75c23f9ac1eae13293a4688d385196e9e46e91b46bdc4e89d242f5404dd3c845c744e87f8ebd48da4edd7b8d67128c13e979388d2469f3e4f21c440a448d1dc359fdee03c9ad3e7f519f441c0ee7926b84659e91a38887be428e571d6e87924650cde4fdba7f2468d14610add10a6f8e91ae17aa560699 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1000c80000000000000000000000000, 0x428144200000000000000000000000) :=
  (branch 96 (branch 97 (branch 81 block0 block1) (branch 117 (branch 80 block2 (branch 122 block3 (branch 74 block4 (branch 68 block5 block6)))) (branch 121 (branch 124 block7 (branch 129 block8 block9)) (branch 125 (branch 77 block10 block11) (branch 129 (branch 81 (branch 80 block12 (branch 74 block13 (branch 68 block14 block15))) block16) block17))))) (branch 90 (branch 110 (branch 89 block18 (branch 84 block19 (branch 79 block20 (branch 119 block21 block22)))) (branch 80 (branch 78 block23 (branch 62 block24 (branch 142 (branch 46 block25 block26) block27))) (branch 128 (branch 68 block28 (branch 76 block29 block30)) (branch 68 (branch 140 (branch 95 block31 block32) (branch 152 block33 block34)) (branch 62 (branch 140 block35 block36) (branch 56 (branch 140 block37 block38) block39)))))) (branch 88 (branch 87 (branch 101 block40 block41) (branch 84 (branch 110 block42 (branch 116 block43 (branch 74 block44 block45))) (branch 81 (branch 89 (branch 121 block46 block47) (branch 79 block48 (branch 114 block49 (branch 119 block50 block51)))) (branch 78 (branch 89 block52 block53) (branch 75 block54 block55))))) (branch 97 (branch 84 (branch 80 (branch 78 block56 (branch 70 block57 (branch 46 (branch 142 block58 (branch 150 block59 block60)) block61))) (branch 116 block62 (branch 68 (branch 140 block63 block64) block65))) (branch 78 (branch 89 (branch 95 block66 block67) block68) (branch 82 (branch 81 block69 block70) block71))) (branch 95 (branch 78 (branch 121 block72 (branch 125 block73 (branch 129 block74 block75))) (branch 81 (branch 82 block76 block77) block78)) (branch 91 (branch 84 (branch 101 (branch 116 block79 block80) (branch 89 block81 (branch 117 block82 block83))) (branch 78 (branch 101 block84 (branch 117 block85 block86)) (branch 82 block87 block88))) (branch 89 (branch 84 (branch 116 block89 (branch 74 (branch 76 block90 block91) (branch 81 block92 (branch 67 block93 (branch 144 block94 block95))))) (branch 78 (branch 116 (branch 135 block96 block97) (branch 81 block98 (branch 74 block99 (branch 130 block100 block101)))) (branch 87 (branch 80 (branch 121 block102 block103) block104) (branch 81 (branch 80 block105 (branch 82 block106 block107)) block108)))) (branch 84 block109 (branch 80 block110 block111)))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = true) (h93 : c 93 = false)
    (h98 : c 98 = false) (h103 : c 103 = true) : Goal 194 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 194, (0x1000c80000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 103 ∨ i.val = 106 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h103
    · exact h106
    · exact h107
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 194, (0x428144200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h98
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h118

end OMA.APpair50b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair50b

def c (i : ℕ) : Bool := (0x801028100404201081000c80820040010b00204058002000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = true ∧
    c 93 = false ∧ c 98 = false ∧ c 103 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 193 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 193 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 193) (d : Fin 97),
      0 < d.val → a.val + 2*d.val < 193 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 193) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 193 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair50b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9.H2 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h97 h100 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair50a.forced c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h97 h100
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair50b.forced c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
