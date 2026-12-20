import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H4_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 199 positions. The second does so in 195. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair47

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

end OMA.Sharedpair47

open OMA.Sharedpair47

namespace OMA.APpair47a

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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 199 c → Valid 199 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 199)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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

-- Both color masks often have many trailing zero bits in common.
-- Restore their full indices before verifying a block.
abbrev Offset (off r b : Nat) : Prop :=
  Clash (Nat.shiftLeft r off, Nat.shiftLeft b off)

lemma branch (p : Nat) {r b : Nat}
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Offset 85 0x8c58800 0x18140a1041 :=
  check 8 7 19 0x434116ff82a74f509922e1a82845ea65d093a660e819170d7aa542062e8ea1a08781c34206ff3ee0a891f53a41487a0695c3486bec22a5da687309787946810e64b946819c48b040ea6571ec9fb3a5e7dcc50586a7af54aa9c51abc27a8b82851c552a928fa779fa0fb459468f0ef968da3e9faff7aa941254b95f0d3d4ff26c873b81cd4e29df70d093d162e22ea728dfe0f6a745cfb86a4af54a851c0d2542c45ca738bd42560657bed3e09539c6c3fa7c21c953992121c9586a5ddead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Offset 85 0x100c58800 0x181c0a1041 :=
  check 7 7 15 0x81c0426b233be128889d136f93dd038eab41df2588a124ea3a08381a2c955190957ad422d467d89504fc662ea326d092848b4e90a047a2e430145d031361f68f4fa06a10b137a06939f695528205464ec6525125518e2954056b0507d458a37c8da778f91274aa8cb52c49b3982ea543be127d1b407145d3546b54087da7cf93bc5188ca8d2720c9327e0a779f27dc5d1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Offset 85 0xc58800 0x191c0a1041 :=
  check 9 8 20 0x4ea5c7fbe45a8408b55190f19819f3053f44e92a1cc0ee7399a544ea8d6225d5e095999dc0979ac24873ecee0e66f4aa4caf28d5a031a0e4e8f103388ca7f91a08319c93274aa8c4e91a349323e80f70938ca50b4087b21c812343b9f52a975ac3457887c5cf9459fa7b94614e51a545784dabe1683be503398710835894e12585a1e4babca77c9fa819f4a30a782887a9cfa2ea5482887a9ca38b822cda3ea9e06b54081632b4a93f272941fb1745becf74788aa5448d370f1174a826d5b2d7ca327e902a33dc11633a584e60a89294b10a545a8c918ca167ec0dfe0f740c9d0b10f21e85abcff1fd36b11278b81e65b2345d322064b9170f0939190581a2f273fc4b851cfdfe9b3ed4e10393a9c11f0b93a06733e47f58a540935198df221ef713397a5c8707f5890e7fa6cee10ea32bd0325d3e09b25e666f10f4da069a90ea73ed2aad0954bcb191a3a82897048e5ea73894649d03828ca818c84bd6295047d25394aa5caf85ad61af5091c9cfe7b803d3e906728f26d2a818f740c9b7a88d9f446e0281c44ff45c3de167fa068bbd54a5093349495085c35ea928ea14133ccd2a3b9cc21e4a4a9fa9d01e52a3e9be3612758c8c953f84ea1c791cc954ba6c2c4874e8a1a4688c6d093f87b08584a752e9f5683fc35110f57ba0d331160958bcbc4ac2c7f234e67ba6420d62439ee7fa747b916a520249d0386823d073f3dd0388881c840e7337aa2246a544461af785a5d6aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Offset 85 0x100c58020 0x18140a1841 :=
  check 8 8 14 0xe3053d449e0a235ea2127a9c5324e94b170f54c96254e027d841a9473254b188bbc11b157d92f06fa982dcfcf746e271d45602a90f7898810449ce862551a8ca2c46a7606111819ee8b5484ac9c1ee838ea3c81275de971197aa121ea8c95c8f7693a4683b633053d48d45846a0c0d6837a845c651a4ea04ad8190305462f274d60a8193a810f5454e28d4a845c0c25d1f0154a8c14b191c49e08982a12a34093aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Offset 85 0x200c58020 0x19140a1841 :=
  check 9 8 17 0x234112a7578479c4839fe8951c6484a4ef51ee08d899c52e5793a9088f0aea4e53abd3a4781fc9ef74b9644c9945847321d464787b8d3614b9c5030d13d2e820632fb14e51bfd1202049f4b8ca8d4346c0c721449eafb8b88da2b3511af745cff069908a33dce21ea9729d1b45cff23ca340c661a8b0869fd324383fbec2092ef71a4ff9091a49c20a699e893c1cff869ee42a8c8f25c10d93c1cf75194e4bbd50229c20a813f91ea3053cc63699891bfd074154693c5c9705799856becf79a851cc47f29d1f93c34e295022cd546112a708938a8caf8289584261a8746e32a32660e46c3dc4d074344383d5024720d0aa3084d2e6a997bacc458196367d91a93c344761b093fce61132121cf72553a07f569c52120456823b3327a2c7386a6566097a05ea568e73306993838cc52123a8712c734be6610f334851d91c352eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Offset 85 0x400c58020 0x1b140a1841 :=
  check 8 8 14 0x1629d3dc9529442e1a88842c6c8ea22f749d4a630255624c9fc6745e4e085a5562f5428c2830954391a10d359948908bc26667da2c1c5ea88a54774c84452b1b08ec6cca3ba648ca3552730959384acce164387d15585bd509408a1c046f1ef112352b3d42052a9087aa0def0b47843ab53a40c97bdc87090a56af0b445230ad90a020831f49b3385a224844ac9c20d0e408d2359333f9187bc2d214442567f23466064f86a5c484de7b8fa409033dc20616f510b98a2290819cd31140d0e21c7f40c352a2031b09dc46368b20cf55284fe3a40d0b7bc3442e067346c84840cde338d8e6409ea45c9e9eb1d86a2d32b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Offset 85 0xc58020 0x1f140a1841 :=
  check 9 10 19 0x12e8b12a3e92e08d89a3ca380aa52b4240a99a95e2280acc9d0fe23280a8e0615aa323c7d046e266f4792f01548ad46426e5788c6d2959c744292e102a32760614b1b2056607d4090eb328c9d12995cf5112c4fb4ac1420459a648b5792a10288a6487234c20fe9507d4eabc23e5641832a048d4aa8c40885a0d32b39383ea0c41a641168717cb32c4e25692a3f8b304ac44cb2741d333fc7f23506a38183bab48115a4c902226812b55e12aad43815a7d3d9b48193840ccd038c9c4348778ea223d9fc4766280a342667740e2240c2d2e1f442df61bd163f98c2663a1378dc750b3191b130d28e8889f48d204a623b118981c63b4d446069704851132a64814592ab304a9fc8d23840a3c8b071588ae88a363491a7f9b8752048d4ba8d530d14331a46103073fd46129389cc39a9c8d1fea323c1cd4e11538a352751a544c8146812e93e320e3151cd1a8b8b857a340e67946a548b02be169913246a5c8b21cee5394642c0e69728cb2219c52b3118448e1e84a160f73fa5c3dcb2a329c999392303dea73325d179494e11aa325ca791a0b2704265e71539ee3dd4719b0a0415e8d07146a128ca8d0201ce4f0f539ee671fd2ab186845ca50b12a7ba0a1f48d25652810459ee8d94a3a82a3285c3425c734aa0a8491d4a52308ba2d03052c632a7020cfeff458e6119458e68d42487388c2809620d241254712c4939630d116464d24ba0239a3502a38184ac2d05098c2d324592b2912f0554cc2cf30d0898c83c9cc86c2d3220e7307b3ec2c41d0b2e9fd0f4a881a534d3dc14e95196c30d51a0566f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Offset 85 0x200c58010 0x18140a1861 :=
  check 8 7 18 0xe691122fd4350504cc6e127e9f24aa52868671cc95214a74082148f452b50d13f84c8d1b43a8c7e87e995224cabc0c62844561a952249170a327e9fc8545e36061919d4853f4102e14aca40834a95b33455c30d0817e92a0818b9d41ce2e9570a321234a932e186c6d464347c942811cc7e9f444ab55f0704e52b0d28519095378af173f51608b3995a9527c27cd61423343c2456bf636ef07589a0e7ea7217d0a4187aa055e498436567f10a073214e247438fea35692b040cadbb1b3d44292209194994e313077c6cfe45c348341d2a20e7f2bc46d0e3da26087329d47b8c9de4f08c9c4ad329844391b4850277a3a3da154213786a2648cd415e668dbbd32f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Offset 85 0xc58010 0x1a140a1861 :=
  check 9 8 19 0x1175195e36891f48b40c21d3e11789a254654926ad10e07f4a9fa53a2e1e85845d2a488f643a0289c0caf28c29cc621caf89a17373982a4c2a3045c5c8299c3c1e4fda7a2e45e2680c0d02045a55523f9fb0f2bd0b86be48088b13245aa48742c7f11b83843e567f45c152a1171922440d170504a667199fbf5015284c5323f94a51c441fd2643a0e4cc241dca31cc879988710a9384bf48183baa526071889f5094d41dd26a94c92b0d568329029111d3e4ca93434a111d8584a9270595885bf4f9a0a1a2bc8324e667d0854990e2bd2212b829f23ea16812b5430902064190c150d3f840d028dc151d3e54241418652fd4754a48886a4d0f06552a1b1d2041948149be5528b0195532986a120879de570985a65baf70279bc7920c73458fe1fc888709a52f3e5115484a4de7b1a60639a2cca11d80aa5fa13788a2c8512508ebde6f1932a2e8081b63244a2e8ea028b2449f8dbf54a0fd43c6c730cea91e48184fbf4e13e4fa4aa1a21443a84a924c9592826a874864b1b49cf710a9f24e127f56bbc255de147174148bac4f91ee0604b4f2f793a2e99099418de3fa56160a7488b1254ff271272e9faa306b48abc8b1224a932f7031a54ba24e859fa7ba443f616af3e8254e72709985a12f745c14eb1489324a88b93e859f291254aa244953fc0dbb45408990264e69113eb13848a2c4359ee819624fa1691408b27d0439327951830bf4e1465152651658808b7b915223cbf51532a941f53251926ad07f28d17839ee0f73f9f46f264ad858494fa5393245a2f4d0fead81a56521ee99020d3253c9d46091d653245a2ea3708fe58a543dd4645d2a3853249ab61af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Offset 85 0xc58008 0x18140a1871 :=
  check 9 8 16 0xfaa90fb479468cc1405b899dc065549ddf64e4faaf28d3a1bc1dce6fb4ad2b0d2b4274207098d93a7f5693626c1b4fa952344daa449d0603ed5cfe452553e48d369d86bbc11751be50300b69d77a1519849f29f569191422a52a81bec137095187da14874fa064aab62a2742153e40d3aa13e48b87f275f63791713d3fbed3e4da560aeb021b5318cca738d823e6a63091398fa40aa4ad53813b052a6468ba2a88c0d3e0ea8d1153fa7c032c34ef1546922a95787f14aa909d3babca30655489d578a95184bcef0b4d4065949dd3aaf7dc35037b82570331936a727c8f3dc7ba067f03ea55ee12b0f4d93e81826e5a73092995223fd2a4fc0d4ea9054c34ca3a8839fca926cad9283fcb70353a8c41c3ea35525394614e8d13387a6ca986abdf2dd0f77d8399dceb374810713e9d6954d80ef3ec9c41d273ec0e527c95c814f8630833e8de7ba548103bc638ba2a8ea3dd681a7d0a5381f4c67781f2732e90a7d1be169524a07387d35f23adde9b0ff87819d2a73031995ba3e91a813fe06a703ec0c7f2190a2d8fb47a7d2241d030e20ff8ca0b036ea1a41d030e247c5c1ae06a746a0415b292b90247a7d461f4938859c53612731a44a3026d463d9994e7dc351a813744241ce1e08199c950d859d69b3e87328ca707386a051af9085a6e1a1369390d029f2955ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Offset 85 0xc58004 0x18140a1879 :=
  check 9 8 19 0x790fa3c9c23aa5c04bb84f2f53de66769f68d0794684cc7385ab480a347f7b9c20fb56b849b235137682663b45e5e710879cd3397b847d7aa6411376bdcfb6e899908264e6fb414fd70a7428429d3a80bf5c242c35a64890f241d4639a35ea0f53e83f64a7328c834e932552840eaa350a327a94e488d2e11ea3f4f5518f28d76849cf77a9367d0a3708f776848e0e87ccd1729cf77a9f68d094a0cfa8493211a831cca726c4d9f5da70a761a811190184cb1982a22f7404fb3854a039a34fd3c8d682bd408d6e9ea993987ea44a541beca304860aa58c8e2469f68abae2e374f73d41cc0f30f29c9799bd501979460ea71185017ba361a8b085c55173c81de26976e9fa7694612e6d2355a131979c426a7199a1edd3f4ed01fb093b94e9726ca338a22ad8690b04da847f3abb4fd08fcd5da45d0d7aa3502f90436472f7a82b49992924358359f4837aa0a8129456886a0491385da9d8384551a7703ec6e724866682a2a469fa7094c082cd5123e9ba4f4e91a52a0df61ea9923411b15919f71b0fb46845d468d425ea82a044660a7da75d69f050a349189a0e2021cd1a48cbc6f2949f22c52c849d2022851a48c4df61215691b0d15afd405c20ad8abecf97582066a7711186a02fd10d4b8754c9422851aad080a64972028d2466add018cbb293ba95eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Offset 79 0x31600001 0x60502861f40 :=
  check 8 8 16 0x84bbcf541c99a8c42881a1dfa21c18d0e3c92a7f2a5de5188704292a6315932fb425070714aa8dda10b2303b67e7f1b4a931bedd6242fb0852568284a56ef38448d0a18df688952eb2960e18b8fe957688575a8caf1b0fb2462327098df6ed24c2471b31926ef3e4f540cfe09599bd499bbc9340d2e07f9883f9c48d769f27e8f30751c34212971321ee12a5a327dc0d4348c93779ba0aa4a9fc1fdf63da1a498f24292e51c85da7e90307b14efd3ed0d81a1c9524c7ea8dc29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Offset 79 0x31600000 0x60502861f41 :=
  check 9 9 19 0x9503bdee879b84550e711bd2a7321206588a42509f3374adde07375bbd07438ee1d6fb3dc3ae2aed21c7d9ee0fb7ccde1e839cc2a8e60f7959de473ecf6878f77c91b0d4a9fc1f27f3ad2a1298e9bc3b99c445fafb3e4997b8d61357ec3c3783e52a6f3b88e9dd323f80fe6534c45f646bde1a04bcef133ae1e6b0f987a4e75a54256527c88ed5490a226f08d94a42979bafb11386a64caf739aa47b8eb109368ee8c90a3b542f73f4e177828652f75483de422a5c2fb073778fe70bb52a9d0f587887a14ff7c88d9e405b8ea1612eb053919267f778995482369d7695c6f0385330d7784cb85ea10d498e707484ef769f27f1daeb4aa6c1c2ff40d2a10d4c903469fe4a926e154a9c3d4f21e53226d1a3a92a43899811a9b3bcbe1e43bd410e3accc66ef9181193b9533395bdcef498929ec1dcea468fa5492af7095389c2ed898ef03e9c5ea4a8ea88bdcfd818979ee81bd5452a49529c0939fc3cee425da54a060a9259dc957bcc4255de7bc840d24f7e8928ea8193dde08777cbdea53b849222b373d40f52c8ecde7687b7b9d69510d898a77c9d67baa43d61a4a9f2759ee772260e137a546d435ea11a772a5d66e8a91ec957b9f3030757b8869bd2a0ea7910337a54a9a083de2343092ca4b24ac0ceb3dbbce6132e10ea03ea86166d7b9d69290b030ea1d5ee75aa476a54212991a4932290a4a81ee7521cb3095082649f2121c95709faef4ea5c43422aa74266eff9f82163f0945dd683a063ac0e28d33bd4f90891e48204da36530722aff3dc8abe4971353f873469362a8f30d3884da347f2148927446bfd1325dc2ed046dfe819c51aa74a8f71ee8d1c40533ab85fa75a072504690afd709f31729d52a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Offset 64 0x189002020001 0x302816208200000 :=
  check 8 8 17 0x24419d42af2fc7f04dc8e661c3258da127e841e57497b90628443aa515244731862657054c4d427aa1af9086aa4e24891250b9c39e02026e470742517269fb537a942083a1ce3251fc21e2638a4a7aa849f76a142533d25229dc23fc0dea7b809baea660ef50a791935819f283936e746cf786811e3633c1cf93d4226f721a92c6c8e7309b5f8f53f8d650a15da9502861325938e27e952071a5c6c38be4a9425da1257ca0b4546e0612b27cd63dcbc22d524a8f61c43fa8480a568a3b476c14fd489631b7b84d88ac24a780cbc17e71184632a5f280933133f40558c8e265a2a12048c650d32d14997ec0dcedd2024a92373a4a12995c1c2568a1edc303405ea27707040ce32b8291654bdc24f1397832c948b2a60683b9e1a257054648910d38a264492af745cf539c12b299d8f68688aa551395870a55138dc1ddab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Offset 64 0x189002000001 0x302816208220000 :=
  check 9 8 18 0x17a955ac14142dd2f612ef2121426d6e92a92bb45e843d2b0d5aa120955ac0dce7c82f47a9b2549f1cc46e32236734aad40f749954ea5a942a97689f26c4d81ae4b2b7aa1aaf103338737690d10d8dbb4f73f8f295105578af7382fcfe9b2449576af47690d399ce819ee10d7a9da553f820caa38abc730957a9da7f4fad4f61360849ee570f26cfe33a6685bd41ec24b2b3fa6ca9284674261eed0959595293a2685a42f7045ea295285db1b42c1c2bc16e367b3e83dd0a879063cc2dea07b848f2458cf0b29d1b3dd136e8122678d9f40f9819ad267b8fa0f939ccb453dd224d90edd09b21c8ba292285549120895787b739dea703be32ed8da6cf72457afd0ee21e7727d033590606b239dc2d60e832a6161eb0f1fa549237b8e73bce13d457436066b076a14b52a9c20fa91819ec40dea7084292dee1fb03418de3dc1ad0b033dc2c2a5de1092ba1a6ec8cbf438de8587ec3c42bb4dd08523bbce13dc6cce1366b07b239369501ed1b848d5ba03ac6dba6b4d9c29110d77885905ea769c206b779eb0d3b43d4ef8691b76a025e9552a10d5ebbc7b3843dbb46b38ad443880a15ba3eaa4e60a92fc3ce707bc356a3dd7a6e86ebdce13d4a9215fb0b0715a873afdba5e873a1dfa7b9c30310d8580df0b86ad40cb2942e12dd779c2122573dc7b76c6d160895ac042170d5ea02f73841ce163d832c9ce11b4895a936f5035c1e4a0fa9b2a61a5a887a6dea50bb55e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Offset 64 0x400000189002400000 0x302816208200001 :=
  check 8 7 16 0x44c84ab1b4ad0b40cb12560ed92cad7e9190e9310e2430f769f27a8424f224a7d42562399da43c6dde9b0858738bc6d03779ea7b846dee8a9c521385da9508dbb4d615d0e0717b9de818e673a1c9b4c87ca166f01ce3699779f27b838c3c77c6c9b3ddda874a84861e6b10335a1c7712a7f0fef749aa440dee7a9ce77885bd4f73b48588593e417788dbbddb211da46dde236871edee7111b2388da1c9f779cf114a825616f5152ed039c6d0eef13e1531b4390f3dbdd32b50e212388cbd214d83db8470bb41c30b2fbd52107b9391b7e844ce67517c7b85952f74c804920b9e26f941d113f4f538521226f749abc48e4a2072526c26e4673842537232471b38bb479152237097687b7b8f27aad50e46d2b44c16a7b3a9cd1207b7b9eab53e4e107b9c66a20e73709ce54bb52aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Offset 64 0x400000189002000000 0x302816208600001 :=
  check 9 11 18 0x22c10b7bafc6f39c1266f256e7909ef0345a54af26a4d53e24f132170373ad44a887a556a58a1216b03739c2082a56365a9ee7f25e7b87bcad1b4aaa5da236ed0e176a5442d0649cf74aad4b13dc1c4f936539de07b996c27154bf429dce7b83dc6675549121da7384591b7ba0276a0e7143aa4f505a222659a883c65397692705738c0d13738e67aa256a3d4e71123f93654bb4388e77085fbdce7549368b202888e740cf738841903739eab59391b4d81165744cd49b709ec7a841cfe71225da0797ba02389eb275aa7d2aa308dbde6a0769ee7295375de7a9c2739fa039c6c834abbc4457e222bf5e9ba399faf7404e73d6160e770c451b2fcf71cebd3f47e97e7bb74f58181360ee126ce708dbdcca445fa76936dd26e071899ed2b46e4e76846ddb074d81e5eb0739c83c0d1b70a55460a325ee13abb426e020658e9c5ee76b744d921769fa2430b444fd223354050f7baf55e1ee44cea369ce71045bdc7d39ccadd0e197835c6d031950b26c0cb2f8d8999be168b778439165742dee22c45845afe071143d0728dce953f55211d81bdc1120f26f42606959edce1067b7ba37271218195e4bdea09b93c875d49d037bc2c0958da1c3a8e28b7b815d2a51a2c8773aa43de160bd8d99d0e4f848d0f1b42c833982a65f372421526f8d8a97b9eb0b39c10f3b29a370345bbd6a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Offset 64 0x20000040189002000000 0x400302816208200001 :=
  check 8 7 16 0xad264a195d444dc641ed0a10ea32655a0b6a38c80734cab56a872447d70c4c1d5ba5096a03b3f8ce8744d5a242992b49b0736e9ac9f0c63da1d0aef0e201ecff3d3690f0f5093e4d80913dcfcaf4b51c1470808531cd5224cd44e12a412341385527d928054d052f2b9d6269111348af40a997a267119d2244bbe321fc08792cd61e9b2249944ce11414490ea356bf43d8086339aa1c244b6579ee960214ca4f1ce8e879b82863a850a989834aa6428eab41fc854aa3a4594248b75198784850b2b4660a04cab66b130e213738ab5194f9164cbbdfaf7087a5672928c242848c94ad7e80fae135aa5052f454c4cf7044a8c7b2b8de12538ce482a15314541bcaea90ad54b84fe95959050215463f9ad525ec940a382cf43f87f708de50c9531a983862a48946429fc734fa562f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Offset 64 0x20000000189002000000 0x400342816208200001 :=
  check 9 8 18 0x16ccf2528c45e1689a07010999284a60e7f4395e978a95fa2622e8921d46ad0399d5464f90e50905404579054a912439424f95a20a853f4a92b4e7490a182a332b0a5809c24660a405bb033e90108595c144052a52af44284ae06a382a5285b740eaa928e9252a6afd4593103dd3d5ead40447602bd04294b4154b74708a4abd5a10abd8089ac2dbafd4c91902664f238095a88840547414ad532d13598832ab5c21334180c741ed0e0855ec052b525034a94a40d194048551c156af70196066f4a94e2450929d7a23b0101e63b011f4e69f254496023e9014a922448ca043c067a4a9fd36bd2941952a4d81ace69b849eedd42880a2c9b21415e022031d4b50b224e67b836cb44f51280c7516b513d07b99d0eb51e47d2462224a7309199d0eb580af48182233db09426d04450e651f49b42af6127bb753226c5a82656b494963ae1027e6f2f398fe0df13818990cab57bc443e84391d0a05ecdcfe871e53e1cd320b192a428ea4e494fa428e65e9fd37095683eaa40a9439fd364cab4116dd1f4ad30a944657a912827b85ebdd2f29d252a60289c7422602091428ce3993f3d35815a734f94f450ad3f916a53cc5c43821ccea5548439ec9f428f21227b27c9b22c21517379782664e6f24626116a527cad080a166e997bc45faef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Offset 57 0xc480100000001 0x1020018140b10410000080 :=
  check 9 9 18 0x56d2cd6f73bc1f3253f5460af7ebb491bdce73bd2f3583be229524499084be5ba76a8c3b532af07ebb5464a932f73dc4c425467e8a307942546298cf17084c94f7a5c8cd6202f73bcf53f4e705196dee245de0952664a6573c4cf63bc7388bafdfaa9244a71177e92a88a425e9ee991ed170304ac0c90bbce15a9ee05ec9606b53746ebdc4a8254f32f3e8244f32f6ebd5321069101ee7d4c93ef539c8a7ca14a903ea7d2212f7a9ee89914a94cb74bd7e87e89b588f24482c64e631e52af5088a5606ef2121ed324492af756c2c15b09445050ad84a8dee05eabd2780b9d363f47c9cea389a6645892be4f73bc5e827d22dd4050a44bf4445ce375ee70832bdce17ea648983fa6c37a55f27782255e99255eead85cdc10f929aca3a584ce0e84946ed3d536778123055195a83bb49ca2283bdce78989103d56a56a8e2e779ee02b54655a5c951141e46879ac52dee245de5a83dd324ac9dea73a1e7b0b54c97a738f68b818ef3dc495ea73c1c13ef548bf40f6f53bcfa081964fef53dd2aad088bdce75e8f76e96a8e86ebddfa0f73e9ba5a8f2451b4957aa661729 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Offset 57 0xc480100000000 0x1020018140b10410000081 :=
  check 9 8 16 0x955fbdcef20a465de7e81ee9928cab4d14152bf5ea5fc0d23045bbe1276822d32f539ce17e8af424fd2547f56882c4c0953f9c25d1c248bf5ea73c0d4697d2c28e0e77a6c083d0cba3ed351d2660641dda083a54995ac0dce08b82a8cad44d0311376a3a82c1def2b1073f5ea1fa77a5e99458ad099a974945e5e82bd4e75782fcf592a640995f9f5eafd8189505ac14e30707b7abf43dab42f6227e8a96e9424c4dd2b4a122cfd07d2f9169140dea997bc2c2169b6e88b778bd7ba0a21642d52dd224bd464a57e889abc1ba8b85bf4ef06ecae1285898c7622375faf74c893092c2df277885c45ee7e9fc3b53626c42656f739cfd49abd5a0dd1ae26f908584a22899faf75185ebbcf74145ea0a7083fa54917689b2843dcf55a9da953dc1c4756a2f5ee6e888a2dde1ee8b2d4af495da3bc8e9bb0b49c57c1d037a9529912a265ba5a893cf4dd7a9ce28441d2a99245daa3092a127f0f65185aa8d0e49b9e0609957c4442e0f1d10b84b74957b8e11135796a5192a136958ac1cef0839fd264c92a2656a51bdddaad0e1928a5c5dea14a8b07bcd516996e846696870a356b9ce10bf4c89928c5d3854af581bf65265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Offset 85 0x100c48800 0x18140b1051 :=
  check 9 7 20 0x81c0417e9f7d89310eef05fc6ce24e81c57e43cd50b429de9f8492a095519d4930733d8733a9de3bd2a4f8859ac9542a3c136873b8fb4a9460fb2a9a4954fa75f21b49284da3c38c653d47c05fa16d31b9aa3285a072584a7c8980fa639ba151e24a849fc9b4ebe63aad08ca2e127b90957a02779251254292aad039c763228c4751a4e91e2c9f6429cd0356c2408dcb5de953981cea66d232ef28c8d1dd1e81c053eb5089be41179b97e6b0921c9540cfb568fb116043a14c6578dc043bdf612a737c8439f41239a9950b1ce4a853be12ad4d93a5a84da5410a3c93526e53114a830c24793ec712555a809cc137253be127b9f6125919cc48e4a969f69b226031b12a9d4f897bec2464f4d846a6c9356c2413323359ee899258dc05393e55ebd027abc9d5e96a0b55194a58cacfb01b53eb17d916519fc0851cd3ebd2c49d3e5f69b4a8116bf3fcf427c8b26e7aa508b42a069d50827822ce69f4890a5aaf426842a2d3aa10378f57a5a80715ad64913994a9f22c8f0b59e936a32fcae1f3371465aa744d93ebd41a564a0a381a848127cb1081d3d161b436a7d1d40d42a508110289518849b53e52ad63223c116bf5093651a542428f528715aa7c51be40ae954f845a9413f2bc950a24a855291257c6d3649af6030515e0de95214bf22c6d2d4af9e8212b177d7426d42f93e8951174aad44aa8cbf095589f448d3e25e9f28e2ead14612a9b22ea32fdf2459df3740ce606f9ea5426ea325695264ba44ad40737cc25360f9319069124cf72655e5a9f502095c651d82856afc8385a7c4a86b2c47d8cbbc0fab10952fe4aad85a3a809f651be44285896ce64a86d4184fa95261354660a7ccdc8351c5d1ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Offset 78 0x8062400101 0xc0a058c2880 :=
  check 7 9 14 0x4f4242854fac4a14650309acc53e24c4d926ef50c94077c5ca258cbd0a0653990a4daa42bcd226eef2a4a644c57a4c7b26d037da1321089aa5265797e4d946a192be4b513692a26049becfe7c937214a84ae2e7f4fa321417dc84255f69b3dc1434143850c3dee4aa4d52ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Offset 78 0x8062400100 0xc0a058c2881 :=
  check 9 8 20 0x4250e7f2bc2550a212bd5790f2f1624a90e126af21e5e05343a144f6464992a7f03fc257aaf92a6cbf092c5df284a8c12584a649319d2e5f8850f29b044ad622848933ba5dde097859f68abd404cc0cef38d464a8ac44b14a838d4477bdcfb1038b84bcbc9548cf717e16f53b51522e1352fcc4ef88890c2d0348e4b090977a884bbd153ee421ed154a9e53e1134cbecef2171d4d490bb5521254b92a4d82fce3254d60604ccbce2a97d84bc4cfb7bc4422f25455f6ed07d4b8974c91a3c90b095e895077c24bd38a420f776be4fb548fe9302993c953bcfe428f29b08498c957c909779523dc3b4eaf9255253bc0ea7f26c8d1d8c677c257a97054c5df27ba12a39b9cc09c94caeaf254f607bbbd19889da24b2323519484ef214bf84821622bd1258bc54486322a3214d5158b9eeed7d9cd3e48c1314a9624fcd62a24a9f10ebd45412539c861e95769defb03c9cd0a26b15087248e23ca1421642589de734f8359fc7d2348724a853bd7b094d89ac5495a1476bdd471b093049cae2a8b9fdf67b8b58591a109319ccf742c1ccf27da6c21c953191ab5046c24c6a34f81ee4a5aa5c9b24c254fe42bec8d846d3e5b1cd0a4b825e42889cc9f9296b09026e5f3350d2518c9585926f577925021c96227384da4a8bc6ca124d3f76bec2371376bdd522c4a1444f74247910e28d4258a14951b4495ce7d9de54817f2796c951785a3a121429464bc940735fa8c9731952ed3de2612e859df25214a32c61353031c552e549ee7da2e77884a14b11fc792a5361ee852543b67e7baa5260a98ba125351cddf28f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Offset 81 0x100c480001 0x18140b18530 :=
  check 8 8 17 0x1124d9068108aa86127c845df24fcbdea8d0809fd1246880a253ea508982a74212a14e811a8f8b93e4da05ea52ac4a9071033a85024f92a9d8291d12380a349510946be425420a85234ba811cd09a6a3b037a812192a92949432b4ac14f54243d612039c8ce2908c69582a7ca9011e714acd51d45423d421ce814a93b2589a128fa72f976afc829ea12992962811168d47606092a048271020b252ed351d81bd53e4e8850ed38a04e723411784c6501389ee959ea9f12e0e232c752546e02a9478116ed40a23051030344849607113b41da81318e234c142062e12594c7d0581a2af509f2366a81c052ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Offset 81 0x100c480000 0x18140b18531 :=
  check 9 8 20 0x39a4636fb03e84b9f52a80d0d03398113134895c6557af4233034b84a9cd3eb507d2556a05fa2e4a710989e53e952257a02471d7795301244b19e816a5ed0e46734a8e2508bc89043c04ef1acae1f44591d90a5e0ae591c48b43c04ed5493a4a83fc8c7d815e0b25388494a9123e98c0b3012549e734fa6c04f9cd629522e0a0fb4d917011f425666105444e2fb3dc45c050939a7d7abf8da148a84ad2a8c93a9f204f9829ea03b4fe4322cf6952149d1214293a9b09582c6c03fc6df695829eab1027e7d8cbed1576aa57e116631eea9202282f546616898224625492b452c622ef0fa0549c4f51f5f68b16cc61ac8746cb10631c4823ba5446612829f7173d43d4b67dbbce6216ef45c45d0b77bd49d0959a9de10e7d8cc45069f5aa3c2a602116a127d251f4a97682053e49cbdea474425163da2626d52ed2757e2125d02a4e72f44d1e81c040f785a3ddef503d4e72f77a24438185067780877a0dea1de3be032d3b52b097c5ce641bd52a9f2bd6a0fb8d820c732ba7d2b354741dd3e5493609b4acef97bed0308b54afe53253dc09b48a7c7fb09df0905aa54214fa3292b25484897da12ed07bc8d092fc8b16b1d4b66e0faa916a5495e123579ac87254a54d97f3792a2216a9f0a95fa43250af4484be46874853689819536a95f96b1d8dc057a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Offset 81 0x100040c480001 0x19140b10510 :=
  check 8 9 16 0xc32541a3608d35a04831cc7953b74a5045a554a0894e94b19405fac10891944ed1b45a561a4650143444a1a9d7e8425224e96c4f925265026b2540d69101ae333f91a4f0940952054a047f1d905331b12249492cee1a3f40eb19419fb254e81c47f209d4992048c9fa4684ec64a92128d474fd338812648d3fcfe368b6eafc4991a3d90e233153752525422a9520a1292a3a658d81fd3f2511b388d63c8f6a78680929fe2e694f94e454eab408dcd4e290a05018684051a089a4a130d4093b350236365386aa4e15388b11b46a4b154049d01ecfe652264e2355206592a04894449f2366b0d4a88aa54227358aa2270c6c70a740f6959a829d0e46c6d5293c355ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Offset 81 0x100000c480001 0x19540b10510 :=
  check 9 8 19 0x509841032532a9c9d1fe2754e92ab49f93a516127f83f5fe4093f1f4851d44516bf041ad63208b44b060a56814e4599d2a4e95ac12a61a2743fd0d549828d93a53ab5fa80b84225015a9625f841e125ad55494641ff115aaa4f9569422129d08345a123285491a8b4aafcb108d548718492aad24e0f71d046c1e7684ca582549160898ecd5451a4b18883063a832b4952a51b044c766a4fc44ffaa88711b54ab4838cad61a01a4fe9d9ca368ea2c8cb04a52c413a898c826a8b8da24c127c9586ad60a28411d465fe8d27c9d459321094ec8cf983898bfd1d17c1531d80a6636bf212ad6ebdc22e92d6cd63d89a9943988b9cd6a10735d6d5a52a7c07b2b9c56a070c1c8b2bad51a45cb556a5652182b507b399169f093ad4e27083853323414b522d829586853cac8683dad4a75688aad45a9328bb85825fa543851a8ea1a1f2869424a8be8d046ce63e8ba3a948befd5f84a94a5d434fd2fd828b7f841a34019cd691539964add434119a5cfe4a3c91616319538f74aa7241e1a057349c40927983a54a746912b512742846523256ea1a42438a2d1abf22a4e61a058a9ce3194e50920b0d5a8eac13f502f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Offset 81 0x10000000c480001 0x1019140b10510 :=
  check 9 9 17 0xc30d0ed5f9120fd53a348910973ab61a7f9ec6e90720e8d5f94e57883a3cff4355a60cac112fd202b52fdc220e7ea0a5b109839fe82afca7083c252149e32b576893b9c2263608d97d856a5fa4aed3fcfd0fd4e9dae1868112e786a74fd093a265e929fa0e2a102a9ee5e8d5fbb42351e389421069122441cf68d18c715fb75f28112e10d8bb9df2839ee0e7939043fcf9a5a2a868f9739ee0f72f4b9c43dd2ee17692b0445ef2786a643fdc27b89abe447a2a42c1d2f9584964ef912797c35293dcff04964e81959ee94c1cf6ed5f84ddee993e4435fe7ca9d056091525a86b9c4461a15b114b90af707b979ee1ee4739e3622e811ec8d83bb56a95048afcad92841e0256ad50d01ce66435264b9d48da148729d5afd7093b0a756be50d46dce41c46a550d095235f211e5b83afcfd0254ce8f435f2257293fd158382151ee11c4737e8469ac87015cea46d05197e96ce78dab5da46c3851a47ab4a50ce9917e4edfaa1a36ed2c411d31c6e6e2352a20e8d21d1b56ad5eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Offset 81 0xc480001 0x101019140b10510 :=
  check 9 9 17 0x2152523d5a44a028695e10aad4055240a0b1708bafe0a40420b078ba56955a9fa56822f0141d6b153f552ff070c951522a82ad52a027e4a7fa59ba4d91ead549020b556a7d250e1a5870cf5315aa5403853e5b92a149523d5aa98b82255f27384951c28cab470aa4dd8684ae42e145412a7f468e23594e4388ac6646a926222c2355aa953890c8c8d454a947d2b4aad5feed1da113055a9825897e03fabd1250c8411b0d30afd16246ad137868406430542ad48b10d4cafd2a4344050d2d880a1a5b9390ab522ced08b529da4689d6090a89082a033d435075aa543f51e21a5b7684de570d385111ed6aad10d3089d4ca824aa0abf4f886a2210d98a652ab511e0ff91d4c9f7682366f0d384ff4456aad2841ba73469024784adba4f9ac954c886bf42363a7fb7516bf54bdc4554e435ba4e9275a95a26a0874690a4938ab53e12540d44496a2952a4376330d8384ec35251d4ed112c105fc34852262e8b11213b0d1c4854957e5794a0d68f1e47b1c40e32593a2b0d56a7c22d1a428439c48508d8b9da7556aa5fae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Offset 77 0x10000c4800001 0x19140b105110 :=
  check 9 11 17 0x3044e84353b21569825fa5423cd64a8455ba8f5897ea9053a4a4a84caa4856ed4c9e10aed038b755a9539d053197ebd03f4e2bf2557a86810792d4c9e4352aad7081f4d6a9254790fa24a71489324294e4aaf5da9f12f4a840a9c2651e40aa4911d48504954f016093242a557a214434c6428b2792a41c29d769529556bbc21b073b9025f8bf5e85693a872c55210ea9204bd2fd2609d3bbe4498774ea5415a9d6eac409338a555abd2fc4c8274ee951ad1b29d5a09d76a157e58aa4e70f1ba162e74f877b04454ed4850d4f92a12a991a4255321d50e34bbc8aa7d52ad2fe46027642a92780deef19aa52aad0ff6eac4bf39806f4eaa5435681dce256b756273027e593d83853a60d4e0e4ca555a5fa4e1e7f076c84f9298c607380bf49d0434fa42a3e4a7e92aed54840aa49122446d7e43b9c6e85f9cd524ea2244873c6cdd4fa1414aa9216a60858da7e0a998e7086bb64a7d1d4652249d4057e8f13e21e876e9ce4192a995e820d3a8107acadc277a94a12fcbd60a2c24af90399f5630d7a90d08d86a7c3eaa5ba22b055e8869532f2f5fa107418e68da041da7a91a8183be446e0e7ea7c25efd49446d12dd3e60a35af4f62a40ab0d3e9520734f873549fb2f22c931d5ba126dd484fd39c22dce03ecbe8b09405116e9cd7a6b0202493e9cc9386a42794c8163234082128158c950d7c916f56081c5520e30d0e6bd1dcf92a4fa0fabd27c73498f66b1ba0e26e9cd3e299e55aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Offset 77 0xc4800001 0x119140b105110 :=
  check 8 10 18 0x21e6324e99842c9e2283af4a1012d39c1e4b273d831c9c318914bccc9f47a1eb10fe10a791fc6b254e60399aceb094943aac4954bab42b499bf505404bf86a56e104cbfe4631916056ac4959ac9c0994090cfa46abcbf4f825d2a0974a8fac15891733096c8d3210739d26663056282abcbf8681fcfab10fe0999c4fa815797f072144b84781ecc6734355e3fa1eb1284fa42b040c1969f5093c8734a87f023cc64fb064e879cc23e4a84a5d62ad7cbd408b4ac957a5f845afdfa56962e711e03ac3666b103ea12f52c81d53a3ca13335892aad04a9cd5a5e94a4790d0de1e55a4694ab12f49599b05114b8c11395892aad2f413e91a6684cbd7a2670d374264a986a555a7322e36ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Offset 73 0x10000c48004001 0x19140b1051110 :=
  check 8 7 15 0x39a24e2bd08386a424485ebdd1a13e83708fe21a791197baf491389530707d4087ac551a4494a4e97a0813ec3422deebd27c9d29ce617a6b54bf44e5da1ea7d274f71e521398c214a5f45810f889cdba869fa713b57a37552990459f4e645cf97aa0a07382a257a52b0408b9cd7add389520fd76af45e95270c349f1175e9524f9ccd62230d11b35256750c25491a6081f8ece688af42563b3f8bd03dcd6530d389096e8d652a7deead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Offset 73 0x10000c48000001 0x19140b1055110 :=
  check 9 7 20 0x46a047bbb5154160e7f22c8f27419d525293a2541ee27113f48720e86a22dd3e6060e6dd0897ea9c9d294992a516046622bf388fa733750d2249d2544c89f428f24893aa50104a519ca4ca429ba76aa5eebd0774a9124287ba3d420f28b40c1cc0e68981c350570a54bd53817b053d4957ba3d4ac108aa540e12a99e52a92143686b117949fd2a3b97a1eaf9848ce37426b2907797c4d072abb5527330422b3f4a9f221c10e5396c92671fd5212a5fbd5830d070c34ee075299ba42a7e7c9423ba1d52152ed0a986b84c13e52a9d878222839552a213075fb9d2104a9dcce3faa4e113211145ce1a0aa48d3393e848fe3d81c6a2f53bc3f5dea9949ccc1038642674a8955f844dc288a427399d520a39cd2ae160c343d8929fb130e134bbc773e441df2919fadd4380f6ef90a6260c352a1fd7e9d8184a8ed4461b3927c4e61a4797e6104ab764286a6e12147cddde7302233b3da0f294852b869bb0308613f373d5113f42433323bbce61fb1141d1347a141cdfa8182aca51986b0421f297e9ba070ca5fa6509f88a1e909ba89af4e61fb1346410a697ec451e13b38954754c44a8398ca750de95889a48d27e1aa903bd2a9a9830d3f6527090d02c93e4139c8451214243137793ee1284042bbca333338e62426970942a976a75eead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Offset 73 0xc48000001 0x119140b1051110 :=
  check 8 9 16 0xb645bd49d02fce69f09d8ea1b072a5ee09d86ced2b039a7cf65295242c444461a80a323dbf5debd12a21a09f82a470d4abd4e73f4bd5393a5094ac11150b6bf21dce77a42475ee12ae7444ef494fd5484693e7ca0e3f1077a982226bd7b8ce7c9ac226ef4a84266b6b384dd475ee7e9f27b3981da429510773afc8493295bdc0848ecf643bbc84b9e265f83bd7b3b4652b7ba5c23a87255de255ce35825e5688ccdeea9070a55ea0bd89ccd2b424957bb061a12ee105f44e3a6ebdc951f20fea98393e3e837842be552368fa872fc0b26f99bde765b03fb9d7e7792a20f1d37523265ef2b099060cd4db1d3e49f375ee4a9ed3aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Offset 69 0x10000c480000001 0x19140b10511110 :=
  check 9 9 19 0x20af536a3c82a849d082bd471a19ee070c6cf79ea1b010f7859c2f512f3c9ee20c73359c49d4790d082c6e4a7aa140ba53428c6398f64ea3cfab504cb768620a7b8d4174d6b52149e952dd4781c4e654a141db1b494728f3e8404c68ca1a4ea06f720ce73747144af420a5d708242734f9527094a5d414950a9739c3111ec52840aa4891f4a5254ef31838bb4414fa4e8f29f39c6d1e254224e64a81b4b576c6c1cf2b8dc55113883e5ba1f4653763688975528f0838c838a02874bd1973bf57a10d81c1497bf4ff01c4d7255e897af48340dfae73e42e89d1174fa5f0d5a92a528464c2a57ebbc308204bb39184c64e87941833a04e6257053d44ae0a1cd2a3ec3606e160a9c1c2b53983ddea9f1eebd455052447baa4112bd399edfa0e12b9843f65e2f5ee909c27313929a85321158b9f27908bad4e72f414456163f91a2672f7eb9c529177aa4a449fa8691ae160abc1257ea44e646a020d285479da4c842a3d113ea1a4493a41410a634a93a8f40c23d3e2530f76a069907fa547d7ab05424444941a5ee7093a95868276333345495768454e31b1f4454e3255ea3c40421643999ce952761a9285376a6424a3ac657a42823ddb253e8ca3861a06342b84f740e024ebf552bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Offset 69 0x10000c480000000 0x19140b10511111 :=
  check 8 9 15 0x6e9fe0e428711de9d5e870c44f51c3075a83d5c2b52f44e858ad61a8a9fa829ea5b10d7a9de3bc955e919589cd83032064341fe0a7a87a9fe1b070958690d7ab05622067b085c34fa24657274fe2d91f0701c49e8123c9d82827d35114061ac12156af7044bf57a5a89d09d8caf4b113afd22407b4e9948977c351541413eb5408da529faf560a9c27e1a3e46e88d3d4dd3861a7ca7cbd24413b214554b4f88ad0d7a7c9ee0e039a748d338899ee9d86a0409d9aca5ee8294a9f08976af5fa2f40f97a97a4f40a4410d7a9cc3d4e22a9c2812356a5ea7ca129582af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Offset 73 0xc48000000 0x119140b1051111 :=
  check 8 9 16 0x94bdc36a547ba7c0fa4a975c2a72240e78d9f53e8504fc45064aa6440412e7d8890a9f375ee0898da7ca70434e2809950efd73af43841df21338faff5289d202112ef386427a8838294c9521a13b494a9ed6a10d7aad49d2f482a84894f8495395ac14a5bf5352541b484a0244af4a52766a03ea74a592a02877eb9c7a88ca74a52d48da32e74450e8684ceab0d90873ad50d4abbc03da056a3ed34ba8e9fa868087bd505a6974f6ff03ec3cf70d39d2a25422633052d51d39cfd4eb854ec100e68512319405fa71225ce6ea1a4c93a04a8e58240bd49d5091108dc057a6ea641bb318d82ac4532e73e42764a237192370d2149d73bf552bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Offset 85 0x10008c50800 0x18140a9041 :=
  check 9 7 18 0xaf0af7c839abcca952ecef27c1cdf27792143d132e52a970855c8ca10347a156215e9724a932c49f12fa2a34469264f89f5894e855681bcf2af04c962a79e845cde7320cb148d5e651172190611a730e6af20c9f589dcb913e08340962610588de3b99a367327c8d57a070707b8190f49887a06654b95e4f824ce6712c51aad4ac3422d72237194e8579b49d4a8a52544654abb09d5c96227a952955e5dc6e2e255f212aaf0b122eaf22d2a4fc6e1a29c27e36951234692114f234ec640a54f92a9d9cae50d81c1415e8d828529e5729295a2368795e3795a5cca42bce62bd06498df254aa26113569952527410639a055e5388d11a9729caf5693e9586825627310ad9e846ab422d1e87a9422f3d3da9c9f4aca50581bf41ed3a13a8525d4a5d95e13b194153e56840abc24d3b0f15f054a83f4f26121415aff275270f00b141d2e7a95909fa8795aaf14abb8b8328fa97121498e68b18c4592e39a469527c13f2f4b92aad21eb108b9bd234aabc2c4eebb86822d4e2c55b2d08f5892a2c60e8bc9505057c5d2a3fd5b217c82553a045a754a40d4e43174cd054341ad4e4bc8e06f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Offset 75 0x2314200001 0x460502a410400 :=
  check 8 9 15 0x9a92572cb45dbe408199cee2615a65204af50ca572841b94295169d04cc8e5e9092682c35ea102f507b9a8dead040cbe662541f4eead2ee2682c35f30f027e5f337a889cb420d4a9195a39976f5415ca9083d5028691aaf09f96ab5f30b15a226b9274814344c65223572868f953a540a9d3d173d8fc15fa41456c651548c25546568414f6812554e4fc35ea1128ccf42554e528fa8f081538652b63291ca41f54e5d95b0d72c0c2670d5697252a222b48aa942b642bb85946046c355a52cccf5090a950d274f599c2c172a53d6668493a7285ca94bb39517038c8095929ea655293a5cc2c396524e9730311a04acccca87569325cc3646ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Offset 75 0x2314200000 0x460502a410401 :=
  check 9 8 19 0x7d06526d4e57c352d086c0d4ee5026df2952954e5c95efd2664989b1314aa9cbb484b17f923040cbd0a2629924c7b3e52aa72ec3e536b186bd45194a146e52c481a95de0b18694aef11704099c714ea1a8ea8cbb45962308df037a84590b5793a952e50d08b4e8859955e5da1af51394abe5030af0af4a90af540e1a5293ab187a0c21b030b191abc9b4a8951ea3fd0d4ac0caf53976499720b17f91ef5394fd2e49352852cb4fd1462370d3f53d4a90a5887ea7ca324d4b170a3728af2e52a1eb2d40d2b5052f3954a8b090bd61a102f5528518fd8195e7acf493a1e81c352aa73c821f1791916f5394f90f58793e1177c86f409ca32a54a53f4b94255e1f272a6d770b0a58c84e94dea4a9721419abd42e53f1f4e50f458de84a1b0341c1421d4615b4b28e3223303081a55465c9770d2b5fe2ec56c0ca306791828e330372c541371551828dca5696237ccc2edca51c5e330d779f27e826cbb86bfc2be1a26c932555af90ad72a1a15a9310d8aabcb94aa068bbf61e15e95224b90a3409034a8295ca51c0e323e4bb3961a1024aa94af27d73170718188b9c61a4f52a09f81c7c102bb52bfd0d5ca2e0a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Offset 85 0x20c50820 0x181c0a9041 :=
  check 9 8 17 0x7d37a34990569a47543622085a0e6eef4c99449e0242dde0e2951f4254f68d2642360b0d3be067304a9fe7a021ce283348f61a10b2991cfa46a04509121318e9d481434e211d89a0af74051b1ccfe1c44065a750f586a0440a94ad8c826a712548982bad07102f704ae527146e324a95a8092b86c0d1a11940c0d0d11b80c5c26b037ba0246e1b1177a8c3e9191199491988a8281476060953d9e41561a4aa04a12260a7a840d163ec6c813d49752a9c23632235122352a529420a346c4d0b2641c60b0d80821e85a5489a6a3a990faa57a87d063418fe06f31c351a9511344a028692a99075264ca2167b03899652832350297284a37babc3d9015088ebdd134144dcc64b9169aa8c8c8a0a33034163aa13a83695cef3dc7b42c9721a7d3d50212a7320481a021f5024aa8d1a1d639cdc1ea7385a267f40c10b9a9b50d3290d41a06a0bbc4aa353208c98e5a3e91a3bc04418414eb2b4050b464c67790ea106f09bc75ef0b31a2e80bd54a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Offset 80 0x418a10001 0x30381520c20 :=
  check 8 7 14 0x2eddf0b06f11722c5aaf1551a43c14990ad9a8a3468ea4c899ab4def9087518519d49f82826e0abb021ce28b1ca8c9f46891c05030758ea02a327ca74c81768d1e4de9b21c283033ae0a83a2ca704654e5b819ee5d8749f48521d3640446c0d073bd165752c6c1b53e4392606d2a8e277aecea08bbe50196aed3212abb46837821cc3197bc750106d08ebdc9a6f45e329692e25d330b04f52a4298c9b268a708540e2e633dc9b36840cce759366f46c154a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Offset 80 0x418a10000 0x30381520c21 :=
  check 9 8 19 0xde814da941171b52812a5752c0c9b24c99948fd40e221fb29204f57ca9c1b422d47114751214681040e66f73ad1e2b9bc1037ebd62e8fa0283a2d4a0f245a049489526c26cc72722c6140a1aaf87a0c8588102ed070ba9926e9528af0eb40d06a3021b0b419fa811d55e51a548511e1068f27c9374885ba52aa58b8950205d68344abc852ec1e5fa23e028c80839cc5d0f31bacfd74a06a54584a94aeb11d4492b032bc85202908814d8e207b2ac3d2a3683196420a5413efd74a049b529127953c1413683c35313a486c0440935204e220512478819950d4049b474e924c8145c644088e98c811a4e20e93294c5f4049f4491e4a88ec650d24c813a49545c154611f170774f8eb479eee911e1267928c8b749f40fa614d8458634d8f25195c9f1ac6f1de3628d0247a554a46495455050a3388fa4a93637ba4f9037bdc8b4da5e899460aa9508b82a3248a2b2928dd2809940def728d360de9528c8b8293273089309165181d6f7379171909f348e6518aa7ea4e52c15d28103de1e919d73326517948a3bde3a3ac5152a85a2651c5e0b0d5790d14f8ac0d073ac1ee5b4da2e12b29434f757c3c0df29a5a2651a6a15e4f9744d4c6a34362e7bc655a8d1034595a9281fcef279f5321f2ad1113e9d4951bc77a65052348b29c4c8995391a2268d2655e1f2872544aa34a756ca40ef279f53215a539467d2562229e0b0d3283e9641c52aa7042cea379ef534a8ee4c916af21642dde7a9ee819f2ad398950fd89a9c9f28c1faa54584d9eaa53e8c28310d328fa9904ad05060fa86bd4fd1cd058586f1f4997b8950f6a726626af4091313640d1637932a508138a9d1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Offset 85 0x80c50800 0x183c0a9041 :=
  check 9 8 17 0xaf29cab0d08104fc5deab12984aabc9d12a2747aa551786ac61e830435164f9a63a10f869fa951f49d40a5c04dbbd2b2308b4eae426cfab1464af8683fddf191f517226b943c0958bc3d1994a3a9aabdfa8d2840835dbbe167f89723a12e9f5cc04ff13ef59183fdfa7ac5c9f3acf711a04bcccde45a368108351c5dfa7fbbe321fef50a1a6d17211fa12afd1ea81418ee8da021157ea2c815388b10aff404f53ac9d49c5e1ea5025ca7258591a2949d2348b1421370f25caf3acde0bb36a94b921eaf45a5656020cdeeb47a949d24cb903495d1a52a8c236a346abc23656274fd23636052abc854693a53d0c08d49d2e86fd8788ca949d0b9499468d75a2c8d820cc6a51c49d1272e6568c94a8d75a7c8983cbd54e5c93e0aa52994f55187aa9c11a9375916a53683bbaca349c49d4a51bd4894182365a8a9fa65041c9d1a7ea1e8107ed0d2b319471b092bf5020eb9b98c3f626730ee8346ae55e958b8eb025d733940893ae4b14ec9410b41abc9f28c794a828c9a534e822d3b39069759fe8ea8c12b6140a3e37a6aaf2c51b1707975846d36919bc974a93a89a9e1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Offset 85 0x100c50820 0x18bc0a9041 :=
  check 9 7 18 0x3d451858cd4a3318e210f9ccf48b46c1445851a2e120a3408411549d4acf44452a45ae471284468a3448b24e94a5c8102a739d4ca345c660a029d3b5140c14528529b452a748f40c65eb1713a09c9c68a5cc1509215028e820c14653dd624c81237aa9ce241ac4a301b6267aa47055383d4af053dc7d033a74e2b11a5468193812338c14b15382cc14f5424416a2b15195e5ca0632274950834aabc8b01a60a714092aa346c34828829d49aac481284e220a9d06d82a264e90ea5204b18c83ba74992950146a4e2248d4345053a46a1a8310d38912871f42c5068f0ae41a2c0f593a6a81234ae955181ee1f3948c11ea52c4aa1053dc34893d4a52c50245c6409d869ea4a9ee0a087c4e521b60b0d3d502092a313586a0a951b5627153c0c1ea734c94a12741a065788820df71746420612f55891a40407d27a1d624c91b0d2961624f86c5c4b68a27a7d8692a47c4546ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Offset 85 0x100c50800 0x18bc0a9061 :=
  check 9 8 17 0x143010a78894a3e5423c91aad09b5195e5c97604dac5332929c53be51787811a7719511a8abc32ac4b929df602153efb43c9958972830b1328f75ca34a74e8b104fbbd2a4e926fb027e072345e667c896be5f68d56c344982c646993e61a52822e8122ca6a3206a508bbe55e5d94a8e84c9174aac61a136a54ec3d0623c9d08f13e9d2b632a1ac443e8686be4997dbd43ee1a40824d3f27539365d81bd032b40cf91fc3e4fe9a9361177a9bcfb58cb427b175c8de4594653890abca329d277a974155623a83ed633d49636479b406f2e4aa8192841a8caf8b89b1033887c9e536811754e7d80e69b538c63f9bc7abed2758c352a1bc4586f47902f5404b909b985421026727c8f8b8499e54f27036a2cb14762e036994a14790f532e6061025cd3445a0d1d0319b51e5ca853f190539169f1be5607953a542850a8ea2e429b52829632a704fd2e2e27cfe388505464da04772988540d168305d45903439263a8daa14e850c0c28c36a847720caf29857c4d720ca53254106955796251ce496be61a0b14794703058a8c932be8a528de5ca0426aa344942529729f8cc5c273178c92a80857c5e1a2850a5c853e2f1943d0d818e68b041a555e589420b197ce63213f2381847a849f2c5f2106af27cb186bed1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Offset 85 0x400c50820 0x19bc0a9041 :=
  check 8 10 17 0x3ba74283034587a9e50b21c21b353288242cd63f8c246a54e67ba6440d160ee7d26681bd5017ba9410af57b83d506594e8fe1417a86588bdc8683ea0e227a9fe7f4a932b101dd4a4ac55724e90209546933358682330d40cd444a641337bcddea90a02a585893c8c1033734840c3616831cc42e1b0388a5c09d40a1e060979550246cd41f6069393204938a1e2a32ac61a08147ac446c041a4635891b0d2662e1153ea948d086a3cb23ea128aac47aa0286a65fe09598cb5252b446e127b89986cbc3ea1a4c902449a44089198cfa4cac622a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Offset 85 0x400c50800 0x19bc0a9061 :=
  check 9 8 21 0x1d427f357aac41eab127d015197610b81a3c2c52240aecde17681bf51545a943f81f55b494cc3fe0699a4e09f99ab62b0d51936237033fc7fa06b90b137ab4147179a962163171bcb956c350105288151ccca5bfe8208b5193a56994136a32e48b1545c26c8a22d721dd5a8ba950d94bf6328d099c351a4540e7099bab5013f50d7c94a133272b62243412b1546925435f2ad3d44a4ca5c88f275ea90a94528834aa5ebb85807bd14cb337ea341bd1aad3d51114604d91666811eeb927c3bab48b7e881bf62297a027a8531ef032048385a96320206670d4aa8c9d09585821e670b5c8125accde670b7aa02a520613eb9254a7c0d118a93a0a394a361a7aab6469710625c835da3617323809237f88b2328d1f606028d0f3732be42ed4a5189b11a3aa8cc60f2614fc555a4ea84949212541069547c45173fd162172d4f48d11a85a3c1f4d645ae52e25446cd246c0d374cd172069989585a229708c9950394a2e833fd7622a1752ab1234469cc532841d5f22423d91a85994b90ea5291a958aa229705cc0c9714e2a58a7d5a4e848e067b88d1952ab12e458899be5114b8a3c0c7f4fab61a092a0d76a527c2542552ead2751a5d87b9147b9f425deeb927cad1372b91a0ce8b5d88d4b93e9552ca427c9756825516255773d3dc81a5c9f52c45fafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Offset 85 0x2000c50820 0x1dbc0a9041 :=
  check 8 7 15 0x41d02a318d0b1ec1ee2055f0b43cc6b107f08157bee0a20b197fa0e040abe46b10e2275627f903054ac8493889579063fd4647927025a3939ac61693abd0f29d2a040d2ce305264a545c5c3ee1691824e81859232a30b57a54a7464a35888b465238e95324648ca345cf7408f727095bdcaf48d2740c6412f194e5030b82c340e69d5889cc14b15195a4b814e8151c8c8f4750f25c0f68f399464b94a1cc282492ba8c8f25d03059384e8224daa7434972750243c1436902a510f40ac63204ed052ab107bbfcb6a526440a5e1703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Offset 85 0x2000c50800 0x1dbc0a9061 :=
  check 9 8 18 0x1338ba94f92428124c93856a6d62095d46669b7cc340bb4cc8d361334149a061037e93690a94f92c54eff027d033581827d179fc0d0b26d6227c0a5c5d46fd48ea685c0d213dd4a03f516bb52963173e47c87c8f46122d5e49a041029b2668ba55630d09b52a761e8312d4340da6381a9c42d2383a2e879eeaf4a9265d8952322556240881a3e16631169b52827e4ea72ec24f175188b9d50d48ca327c8b5782072786a054e95087a2ca740cca06d90a6c5d7fa94f24e847ac40bb85be65a8683de168f10d45e16af378af45a5445840cca6d4088b47a9429606135408e303519264d90345a750705086abe161214093eaf29e0a5682068f31d4c48516ff2b49d3dc87c2c08f4595e5da2a954662efd5289d1198bc0cff42d3311e22f0b121869fc2470d3fa0d2abb10221f0b1fc2ee170d4aabca700e2538ca750647a1a4355e3fa7d6227cad0bb2b68615a57906952649327e42929fc07fa3d2ab15d93e0e699045e5a6f399065da1a8aa549f57c2ca77cbec2960a106af2950249923106a52b53a04accd36498fef9475052661a06f4ac15ee15af910d569fd19295f62b44088e9ed4e4f976569f271819fa21aaf0e61032b57a0640d4a4ea5429502568a54ea7e1697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Offset 85 0xc50800 0x3dbc0a9041 :=
  check 9 9 19 0x2c5f68d046ae61e829f69d26446824cde8d2c61e12711235f6ad0994782366b0f445054652eb503eccd5e5881f5628325d3a429720712984d4e25ca17291731189a0a1f67b11f0b4191a972321964e0fe692352ea32656a810415f6774e8216a119cde08d36c65f7054054a2328d03892d627716442ceaa120423a6d8c8829b61640453cae5891a8ec64a0a330b2da94995a83ac6413a758c8d24cad4b92943ee1a82a345c90d4648d052a750686c156a814b80e30d8cad421a715a91a44a5652c1547031fa24c12e499de1a8e80ca7b86a5e127fc3d2556be442c2e6069ea6a56ad50f88889c945695e58ccc126ad2be66f93fc42e6e42cfa33893abc9728d1a0af95cdd624cad4444fa49849ab4af2c46546846ab41f6a6af23e16fb86846844502af24c9d7d9f30d7e8142af958ec9305ca04b1869fa10b52c0c932e4fd37c942964a275722c4af8688d81bec1039eca5112aa8a9085798ca341c8386821a6357a0420d5e8d5cad60a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Offset 85 0xc50180 0x18140a9841 :=
  check 9 8 19 0x206a52b4931033d8de4993324c8ebf442e2a7ec654a9724210b013fd038aa841952a3c8be37881c450b4b846a552658818d22b12342561688a5c935684452646962ad868814448d7ebec2cc8f9789508f5492f11408459ac2071d35aa4ad1e495468445f60638aa142ce5a8ec46027fa2c4cd032064297a5d4ab501fe458ba2d42588236857daa4af7e91710f819268b2a41034592632498fa96a2242bbc8b810eff468fb03485163b9670502250f0345df68788b1167dc0c85acd3582bf54a01a4df1354a4c21e6b5494a8d0879ddfa14b213ec9377a5d5ae10b1819f6095469623c8fb0310181a5c9311145df680bbca952881a35090a52360684a5c16246c8d2a54886a352657877a948d4bbed5a07981a944bc2561a8d54a3c13d02206064a90377a5d6a23423506a52bc5a826c641f56b03485420b146a0d4a49a045a845d428896b2d939f64b95e102af2c4fe058cd62f392d51a9582bac82825cef0d09712d3e916a1959667ec152a042cfb0595a54079859fb05404de45acc7fbbca952ba40f67f5090288896a849775a3624c469fc7b1de0e02d48d9acb543057f83f51a7dabc3ecba514b52360a464da27816b094198cf2a1038ad446d1a5aa330541d422227925efb3f446dfa8c9c30552a2cad246223272860a839f6056c94cafb7e81cdf682abc105b0914ce838daa146a562e11189a048d11afb0fa223053ed2aaf1134b843ad4972352aad8683cc6417c97978654a8d6fb12e12f2f1264692e957dab44cd4a4bad405f3aa4e5e0ea40cad1b7484552a937f849c5c1952b1525f197da85de081839deb50b506743927078c9c277a94af2440f73f505174bcea5a8e10f67f2d4af828930f6954751b04ccce9389c660e77a8566ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Offset 85 0x120c50120 0x18140a98c1 :=
  check 8 6 16 0x23a8751821ce27793d2e41c244a832a8c99255052949781851c75197aa1329077c25014c8888ef4c90f09415010894393246c4d46549cc12b119291a9e812f2f8cbb47d266121daa11f4972548d8286d1f4ef25c71444a9264414fa8d80a042050e2047b464ed414872552e5695212f5321c7b2a5320e69544ca306f98c8d053b44192e4aa050146c3412a834c851a05113b632076cd6132f09936c740da99a592e7b38903102a3254a10838ba3a997791d0df03405521ea809742a4e66f041a8c92813b51a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Offset 85 0x20c50120 0x19140a98c1 :=
  check 9 7 17 0x8d8ca3e2f350408fa973dc443f83ea05424694652a5f051324444be0b1337502132b308d8cc15178dc1c468479f4890dd9aa1a3f91a82a052e0dd9aa05421b42368b2d4353221c469ba8152c2c2661a26e2352b414061652bd4099c64e2815192f4c825ea338a1c26a4f38a655a0f62051e4b9c43d9fd428884a94249175118288d9114c91aad24e8ca84a525411b5191a324748d51c360eed07d4595a4b9424790211a85d650e11af54a825cea4c9027f1ea8ea3417cfa3a8fe94aa5461019a9ac1c5021127a9254a0e27a975328695a870997aa229515215b094766a86a8e46102a54a51d2b4a123a4690256844a94819ea8c11a8f8b95a2b6221113aa3e3b138c8a928c44d525094701494236a325d0d3ac74868712270d21d2e2471b4354656c441e67a4494280a2289851c450140a95ba14646a250d25c86c454122240a544654a2326d408eaa182c0c0464f2ed40a84475124b91e047ccd1b8cbb47d40a8cad079509127a95a51840a8e56146a1224ad8da661226aa50a34694a4cd05190a597c460213223d474111f112548181839a3c9707f4c9032109b9fc834c91a958580de992366f1d2042cc9e8ca36819471104867a654c95a4b846a8c978cbb61aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Offset 85 0x100c50120 0x18340a98c1 :=
  check 8 7 16 0x47a84a58cbb411aa34489595423cdb191ed43050714b8870f697234b11173891e4b8715883ec151aa340c3415a874c84c9427b47846a94973b841a8ca10a34491950c14990e21191c50f2351c349740c0c19d020ca8758819deab12650304ae0a81a22572aa8c2c66e418f68f25e4e40c3ed021da554c8fb588f70d03dbb61a7da1ef538881c540ed989c55b0d0ef05224b11178187186a1e8287321a872068f58bd51a95080a3e5e1b562529375183ca8c992b451c652d23a1028f5195a4cc24fb8b84aa0428e5e58a3a8f11958c3622ef12a08d8ec4e0258827eb18990c8d7d81624b2dcfe06163370812b91f0140d46a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Offset 85 0x200c50120 0x19340a98c1 :=
  check 8 8 17 0x106a3052a0c8f49d072b88a3da848d26421c22f2f1ece29902bc8dfe109839c65e46a8d0256c3420c329eafb41e1a06e9ea82a0e2f195281327f20a375304108190a94c64c8e2fb41d424ba2c50895c1e4e4ac10ead98bfcf550c4d6420cb432b4f51a532409424bbece21c441caa810868e6ffa9a0e9944c1cc8e7b3f83d6567fa1b310a325cd28690e71041c1caa8146a54254a13f84be6aa315a994661209540cad0d1a47b4b445e669690986a371983acc12ead23647a8423d4618c8ca0cb309720c8aa350a04478654ad4256a6612084c5d1b2b8599ae3a46a64ad25c1028d5192e97c661a039a54ff5304ac5d2196a0c0951999c5f1fe56a37f86912132a644cab4a522e08f979e6328aa84045cf4e7214c9425691a1331b4861a8aa55f6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Offset 85 0xc50120 0x1b340a98c1 :=
  check 9 7 18 0x694aab50e8691711099c2e1a45a060e30150885a3c8b11f2954a0421654a0602a5022e7d8aa06a94792945c20e7f94a46a94d50b135819033f90647c4407f21cfb07196a29a9530d4a94ab108d4b91d414a52122354a569dca3818909c40718ec84ba43a64485fe2065146a951621c1fe567f9233fd0b40e821fe671ec7922ce28d11781a1e1fc91c0d0f45c7123e4e7f825317a5a1a6146823c8642cc6169908d39886bed03828a3c8486c0c962570727f0307da3e7e96c5c0999ce9a94cb62e3fa070b2e83398c8d06786a068708195e5241a7686a1e7f9187107d418e68d12d86a070b7fac52a0694ac1412b29988156629585a6442d0e4ca9566f50a1848399ff0940d1b2a50d23c975187daa497056bfd1b4491ea38881f622972a4a128c4bd464b885bed193fca388c350211e6b037c74d6a92b4408ff7aa2a951e426b1d809ea8690213f47c0d1b7f92ea3468a30a37f9f73d10b9b8208b535968d2951c410b4a9cd033fab41763a928449ac7928d664095b090e61672d37a967d832aa48922c90c0c7920d1e121399472d7f9030108385822e031740d0b47841c5d1d28dfef5121424ca267173fd0b7aa2212a7f568a3217119681952a979cd214ccad425037dc353242c226228e911474b34be0219d463bc6c1f4d651a04f50a1378a0cb5034650b022cae5db1c8506090a26566751bfd4a212236fb4a91a6307d509324a8957da33031ea0ff3f19c3b8ce690672b9f52a23aff5093283088aa4a125454c648dbee060fe33833bd4fa88a54a141a3c476124661a23a8d20dfe889320fa86bfc8488cc5e1a7fa04388fa11b9ba061aa947a8d62ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Offset 85 0x2c50108 0x18140a98e1 :=
  check 9 7 15 0x4088132d1447a1a750469cd5e409664784699caf41a5423e8e07741a6ca12461e23c8381826e574f859bc479224b60e06f54a44a106f54a3e0603ba6ca12ad8c20f0d4d94247cb4ad85c942a86709699d070b4a9225695e12a7727e9692a8f2cd5317041e529b28c8f7c9271f30b43d0312996a7e41d5e42d1e3dc5c08f23529a49762e81a0a7d4a80e7171f61687a54a528d66f52262369b86a1e1432559ba407941a054a7c8416370307940a0d4257a1a47830c2c8d04532881954e24188d9847346a168705d117399c4913282a9cc83469428f21a1dc7a89ac5d0d2e8c28d3983991d0635abc21ef5968329cc835790e40a360e67711b4b6a3078680aa5d94cb4af435f24351b1438dc15113e483819fd2a0cb150174ef153e4628d10b3984a4f932974c625a5410f3eca5238a9f21dc0651fa35212ea6a732952a48abc1de168ba060733bca449607178a81cd1a77099c4caa48995177ca3d52fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Offset 85 0xc50108 0x18160a98e1 :=
  check 9 8 17 0x8340bac083578ce817587dbadf2a126c206ef21cafac81f67f3bdd6411dd0726d0609b879f6eb469d20fa830ca8d09b9067afb26c0fb2b26e4ae982a5408c9b607157f81952a50c54232a1408834a9464dc15d6040dfe83508509e5f651c55de019e16838cbbc24a879bd67052a5d2a504dc361e08786922f940df622f3703ed0e8d4a936849470d474a1759fe1bd1700cb0b319467fcdcfe2126328d363da848d8454bb254891b4a91a86826613294460629beddead1233b9662cc4c90b0c23e9323fc352a4894a25a7f7fc3d060fa21a8551acc9b3e48f03098ca51cc858b84295c8f3fce93ea560a0ad4891e770af3f850df30b041e42732e9fe5a3889bc2c18e5a579fc99184858680732ec35172465a0ba731955e31c2c1f90d1f42170d189748f96877579fd06957d9de0fb2ec5c0de9b23ca3998758b91731bbc0cb0326cef948738691e77042e1b23418e63fc1865a7321e0ca674189ac14e6af1ec8f8b83095c73063919c48f414fa206871067f2bc10639cb4ae3fa070f4c84ca0c419fc175352b61a7302651ef939a0631887cd5233fcfe550ca04f2943d07454e652a46af7da551af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Offset 85 0x40000c50102 0x18140a98e9 :=
  check 7 7 12 0x40d327f0f20a66f4c9124881f3574abb4f51e50e243172264a9fc7ca1d0711744df2779bd26fb070cf5f61361fd47197787f1cc9b0fb338f27128c1f715389faed3bd2a042c4ca386b849554a340f6939082a51b153e54612628dde63769c2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Offset 85 0x2000000c50102 0x418140a98e9 :=
  check 8 8 18 0x255d6993e43b499093a55ea7e919769d68e98662147031172652a72bd409b4ad460eed1de1dae551c64184734aa2649c3ce212381b942ebe4fd3b4ef70a347a8e1145093b519222a33a9ca4a876cc51a1464abd4fd3e4ef0933bc24e5084c8dd677bb4e221ef944448dd677bb4f20f581a5a579de728e53e4ef379b5320a34689585bd41da95468f24cbac3c91a7a92b0f0ed469464990f192483bd1a7c93272923769c47291976c8442dfa769de12677394e210391b9532e132a5c2be269781e55f593d53107ccd5da8703b53133a1ce28d4a84d51a952a41d4f54d4da4692a7f0e17c8399952a874c842d2a0ee711fcfd42e2699a06751137c9de85a642bcee4aa352e12a99008271a99967ea8932ed2a5113844b83692e549c62607789a5e714392af90a99889a9c52a70a3526fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Offset 85 0xc50102 0x20418140a98e9 :=
  check 9 7 19 0x95264f2fb084a8ca5438ed0eea53ec874ab744ca8419d0e4d9520f24a9fc9b30844d0e9526c3e4f585b94ef38872aa4a57094208bc8d2a7cc1d468d12a0fe9321c76942e5024ddb192c81fd463c9d459a650b38542ef84a1e046b96271942c8bb74e143dfa1263f90eed22a57aa517090b8612242ed8a9fa8bbbdf6152fd0fb4990e969fa46be4b31fa03ea8cb32d1e5212552e42c2666f091e51940d42046a17153f54a971092ea2a90a4c997dbbc3e89508bc4e33030a38cbf51a4ca127cb94077a4e6ea184917839f2227154cc1e52e49bbc24e26127177ea7e2462a90a55f6ed0950fd54bed1a52822b439087183a55da12b21069729da8ea6a717cb76526501c33d81a166f8c844ca38cb94ef768a344c4c823632e545e0eed0634d9668190351bbd4210f1342c5294688c0c8c92983a2eed6ea1e12a3b532318792546b469fc8886d046d4646dd81a1df71b1ea3d4fd1deed41c93057bd62f0f3e51a09aabd1af50719095e3f8af468f2ed44409389bf52170aa41dd0e0712098d264c88a994794a952f908d4a808533a562e9ba32849952f1bd26ef7d913117498de8d06f1271743d1a8ebd40ba8d0ce938b90e0af9ac549554bec1746915f177d89159a0eed07ac852a0933495272a34a2212870877d92176a54a926c0ca51a8a127a8f68b9ca9338be5ba73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Offset 84 0x18a0201 0x30281531d6 :=
  check 9 8 17 0x7cbbc236e142bf422d02282951f41bd164a8ee57bf50b329fea50a5809ca22ce52bcfa0ff52a4c7f4491e07d4583ea2dc27c9d73d39513037b96328f3583099c1c30d729f49915c8f518759cb314aa34476064d81f6033d409268380fb23464ce3f91ea32bd1a7ca8415e8d2048f8ba824594610b46a54203358bc4ca37e88b28c8b88f4a91d519168d11d519164aa9606026c9132bf4df0b03ec6ce522e821ca9b7ea95d2242932448f22c42e1b29214456620da55809220a18ac4e5208b4a4813bcf513081c5c668f358127417e9852a8d0255034592689c5d0b7e90290a95f615e7728427efb89a3c9122c116513b86f3ed1e489ac2e88f50a54a30c206f99c4c87c1c20f21a2bece24687d88b388da92966429741f63b2ea54a386823845a561e379473308bd2d0f308df1308bc4cca08b32974ee83912174451fd0d2352afb398999bc27f1399a428b8309952afb47a4c72819e66fb43d2644922054e028b32c84e527823d1a61049b969687c5c07f36a669323c919fbec041a2bed0f329428b2e89109130a3cb309a16669245073291a8b3586151a05f2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Offset 82 0x200006280801 0xc0a054c75c :=
  check 8 8 16 0x2a6e13f43f63280a8c2450604195e0a7e9eb175049970c0c236577d8de8c9fa232fb0509bd36ed38642439d20798c91a7ea0b2d08cbec1366f8cbb467a98fb43dc3213a5060e12e9faf5046c15daa13a4871f5264ac8ca0a831e4415068d3f4143158c83d51f3e9fb4145c45d427aa360ae181a2c26e0a1069b3ed353f440d2d3f6828d245ea1233384b543518b9ea8d26d2121dda950893c9460817ecf5210fd45c0d0b0a5bb48b7eba4a34182431976a2a8311d90a2a9340d42050cdec683126143538ba7e8dbb5f6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Offset 64 0x18a020040001 0x830281531d700000 :=
  check 9 9 16 0x13946c0d210579367a5092a4d815e4e633e851a24a14049546bac26d2e21e6f59916e908798cde22f2508d44bec9743c02348b3d35c5df70170840d1633a0c22e8333a8c22d06e908da2c979ebeddefd1030835091a4d837a8637019180f2a181a033d01073b35c04a19ca35113a425dd24491afd8c846c2d0313d81a02749010671c936e923503859d67d119286068b037a0ca322c7d4484e6330350849e168328c8b8092b1782b9422e8d94a4a0e53ca8632093a0ca377a266525ce57e815d463ba55193a4b3284871238da4e2471b72c1c90846a55192862e09b4a9433d235caeb828e1090a85164a8e115efd4fca13ad071708ba54a1465064ba668dbbdf6ed08745831c86161066b2551a2a68b082a2e2e88c0c977e821cde0ce6f7ea0245acc957484bc9c8bc1cfb76825cfb0b02366774d04fa1e62e51a2645c048988b8ba528881bd366344d331d22263e83a0e16fd08982845cd60289882a2c7944c9728e325048bc04234923c8aa308fb0511742cce20d165192efda2a22089459bca38dc0dcadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Offset 64 0x2000000018a020040000 0x830281531d700001 :=
  check 8 7 17 0x72a364667464e920e81b74ef0a177a0a9b08d4a9071db05464e9081d04fadd265ca1e42326120b7566872bc1670f7e9da778142459e90e59b94ef81808970bf4dd41467034cc19d423c91a08a90d048d3790e637da2c2cd164d820f418092a74b947492aed07d70becef43cf21fa2068b7784d9472322d0572c0413705729f677a551a0fd3ba2c40d0e45a54a326cb3063439034583ec2d334db94082c2cc2e54d966206e53ecfd3a4952cd16690959d2e5a7a2e41dda7d9e5ba10581b9411adda09177092a83a2afb43ce91197da06ef01be1701729da3a5de9b5095c82812afd22c5d1657a423ec11943c15017dc0d212cdc2024aa12b98e2e8cbec08b2b839f690a54414fd89acdda1fa3b5223c942b34850174881a843190394a6a70a2e97bec99a6cb328dde65 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Offset 64 0x18a020040000 0x2000830281531d700001 :=
  check 9 9 16 0x12a8b395ea4d8a612a8b21c9b1057eb95ba709f46f12a08d4aa0ae54d9661f4b30ef599366f03d52a7d308d68d4594607a8c5da9512aa316c9b1412482ca550533a1e74a2d06690fb41a64384ba4c877bb5d259887a2d0b6e91a099a0bd4ed3a4e110b829bae53bcfa3747a888bb4991f4dd20a0c6b1dc8b2352a79074bbc7788d3bdda74a5442dde768ed74932794182668383bb477a32829c26ebed0f3a516a1057a186b469fa4d837643353f5f6748769170542c284ae41c5c1daeb829f7214a8116a174c1443d066ebf5661d2831bc1dae928e32fd04595e2e50a16fb77870a5c8d1747921c485ea1c3531c3217d9fa3f44f5217da0af5819d28b2161d2771e503022946fd489c285a0e320c70b50848bf4792850b455217dbbc022c8afd48c65064860a708791c277a2c91508ed3d4fd6eacc0ba77188e93b4f23d5320677e9dc8d1e4c20769fa43348c6831e48742d221deed50a565265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Offset 82 0x16280800 0xc0a054c75d :=
  check 8 8 17 0x2cc45913769d295022cfa957681fd2aaf415f28d020f2372a1441d2aed3ecfe4d8ed050e2f057da2c9b28c1374182946e546c6c848fb126893b4da4592a4da3c2360211a8b07f4592a44c85091172366a90a4b038282372ba0895d054584c141f4858291b017281564a0ff0b8490609b4ad1fa0c2dca4592b0574819caa8324c42eb2a28578ba1e532521740fe414a99c5f1c68a13c4cec70b234932991efb08295545858494dae527828a8590c2cf2469bc020c86068bd0cda4d91a87a2c4ae4a2267f0f6791748f4291208595c2d074dc25f2109939c408584ace26839f27f4d48d26dda81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Offset 82 0x6280800 0xc0b054c75d :=
  check 9 11 19 0x7d7d90657d4c8a8b28c0a89b4ab3d8b841c8df703096c5caa57916f908b9750225efb45df2eb081268ba3d8fa1f6654680c2753e9172b74a5411ee19ba32204205c29a9228d8205d2938c9d41ecfe8559874a0426dd2979465982c99426e6aa2946819584d98cb328e36750e93190659a15de75827b6184b844664e84bad2146c03dbac828dcacfe46a540af9aa32451ecfe205c2b322e0a0a9cad1eef7c88d9fd2705192b5146c5c12b84a37513faccf9839134151926a468479c48d4a95e8c9c20e27d2540af8dcf60a4aa35074651717032d0e2a19426a819f9fc57a362683be44c69e4591e8d8256634f8a8798cbbdf627ae11ed214648d08cc5d064991a8b22e9a82362f518d80f731209fc71909228aa540cefb9a93683a12f91d2119a59e4953a506047cb632e9485154982365a63484950ff1b20d46ef7fbb426c973a8386269726ca30ef3b4de998491a0de8d212e93b48582895025607233bce92b9fc6f07f5183ec15d23ca6c77883cb51651885cdca310b9ba063795cfe99103459da1da634aa2612333954ed26d468d8d87d1d607f89cf5da74a17092422366d80a12147013ace93e813725a2c1ddb232342730370853468ea04da8ce309769d3193e40827f18c9b41d0a041b86a73d46cda0a6a34683ae7a490eb9e8ae93e0339031d061675936e93e82131348d1b3f936838fa70cf42349319485db054088304bceb1320dda8e933091014990674946899db2d40c25a79709da0f2ed1d30b40cea5191b1926e0812a9b41b4de8d1d62e206124a919458042904af37708f71326c8d76c151ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Offset 85 0x8c50080 0x18140a9941 :=
  check 9 8 18 0x45a854b1506f318a528420d163ba750d23607050085276832b82a54a94340854acae0a8aa428ba2e1e932b40daa52c4ad8c843c0c428369e6168891646607150ad2149599c352e08b36935439624ac5542ef006d4b95e654ac85171214993ea988840d3eb14845890a20c2224f5793a429e454a35034ac1c11a9544e1e12a8d5790e4f93512142bbc9f494a92aa46a6657a552ead86813e6f2109f4685d4352aaf08b5293a4a82350d39a549d5780c2a54598d3f1b08bcd53a4692a28f234b822e2e9d1f48d4fc0e0afb008d9f99666a98983c824d5281ab49d2952f1345c8b2bc42d0245926528930ad9dc350342cff45d1a9587846e92b309f2923392a5984ad24659aa2e3f03013e838fc0c8f46d3a09f41c0d074592687837c6d0f57c5e0a10f4ea4d1b2b406f409cd2aaf44c09e735788d07a46a5caf56c344588d5292a2b45683da561e86ca5054bc0c3f89d2950b2352e47885a9432a352aa914a0ad4ba949d43827a760a20b0704093e0e7925cad4a91a9f7dbf40ee4aa3ce65984152695082a470d49c1cef1de285665692a08da998d3f1b3f814b1783a7c932cc9d16624dfea11420a5958cd668693f051260c317528499e4834f942fb4589984aab61afb2460a7cbd0e3c89586ccd117da2aef4b846c5cb31153cc6411b3924f0d8dc1422e2e4e8262792346f39c6c0cf338391b0d4a886a2e834fbed5eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Offset 85 0x80c50080 0x181c0a9941 :=
  check 8 7 16 0x2c475c050b3b4ff0914051a13aef44dda23a06d8abbc75c954180a949d424255deed91a5c0b146bdc7b9fe9d2a61a0934baa4b315246c554a22e2741cd02955792f292cc42d664ba95fb0f01ee8759a149f049bfe6e8b04bc8c8b80c554a12b3facc8d8654592e4ebbc25a959580eb2b8ebbe12f7126ff76a840a13f98e262852e45845516194fe47a851120526075c4cde4598d5e037a050aeb1cc4ea4c0529428d1e6870f49a368b041a2d1a0de7724a8328420e1693942b107a1025512562509168d4a93aaf8b811b2b4aac44e88b041c5e6a859dd2a76abc938690d4ad1702c4ee9531abd09049cfa7f4a8e25287d2bc8b24c8346bad3e13b0945c830a14e93e5292b1b10b50832a052aaf22c0de45cacfd4a8859fa855283d9263fa12a1212b122ca54ec3d6705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Offset 85 0x100c50080 0x189c0a9941 :=
  check 9 8 17 0xa9499221524fbed03424a54bc441de9780a5206d4bbbc9503795d521eea94b95e8bc962246ad41033da5cd24982b9ac9546a1208f3a92b110973592a8d5a96207d7791a9723cb511187a328b2c4116a913591c0cd60f285045cbd2f1177a2690c041169f368a98989f09f90bbc8b234f212e46994ad4a962fb52c5412f235a913255034051a1e45781ef2ba88e52eb510f4a825ce2f744c952bd6a7da365211b3d0fb4f92a4695e9d2b56209f969f69713e13b3dbec7d4bab4464389ed2e47ad6230d20616a7115e8d2952e49846881a848d4356a3c8fe8f08cc356a46a5c934081032b98d4a4b9340d27149a6a3a94a9d1f47f15e4ba068d45841abcfb22ca52d44e8a1102b51e51e4bc9c3ecf657857bed62499167f15e4b822d5f2b5086558a352a093a0e4a7f25c79112fb45c4d516a50819fc718ca4e3e849c8f191c48b1fd060837dc647d2127d9c48b4ba744e857cad0125cfa2067f25c9d12640a25f60818195c8325d168d4fc144984ba94a4a849d8285a95b192742949d8c884a2d269a84ec655f0508d5794a49857a352a09397c648d2bd16fb8b8a102ea84ea56c6412f194690623445a4c8348e2efb046a5c7f22c754093a20c46abca11e5272762e0a39fc972dc8c1de460813bc8d2e4593a9395c153e0e24f20a7ba3495011ab57b9c6629d04aa34934bab44687d9fc8d4a93aaf0f246895ce52746c8cc460a84a7e1aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Offset 85 0x200c50080 0x199c0a9941 :=
  check 9 9 17 0x1277ba84c7133fc1fe0e0ff137ba467fa4c7ba5c0737dc6d1e0fb7ea3c8d0933191aa1275054581e51a3aa041751a89a84ad039bedfa1fa8146a4e952755f17222205f608b34a5e81235ee0f78c81c6327dbdd164acc53a2347b88d4aa5d5a0ee8d041e0a9192f271fd027d93946a549d57c3441646a59238d90608a94a798cccd1624b19255053f446e0a46c355e08ca866a63063438633c90607d27a2a6382a2c126711ad1a4e92a12b33869fa9708291b2329886a2e46a542866a8bc1506af7da7c08928cc4911ece607bd0cc6b52354a03698632f721c953fd4215a7b94b19099a3288a95164644452aad295eefb12f254255f67fc551602c9d6125292a617ba852614295031beeb31b52c9987d98cf2359268b4f83dd09a0a3a4fa2c1bd093c84b6332f438ad10d4091a8ead5ee532541c53a0e2872556a081a9c6511455f6730436672f7dc8c4ae1288a1a1f6a535895c65114550d3c821b2f99bed0e0a145d5511164812227da95ee934bbbc09f9d53a52ccdee057bf52a529bcf78287f0fe2755e8a8fb1322c3f87f57c148d811336d24eaaf46e3307049a7632494fe529de4642763a7f2bc910573f92277a1ca5278126911fceb193bcc2f75087f027a1e1aef41c7b0a20597ba0e8993ce22bcf69d022e96714383fabe0a46c8d95e3fc660e08e9fce27509fd2ce22e9de877ba84117070879f91688bdcef8ca956ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Offset 85 0x400c50080 0x1b9c0a9941 :=
  check 9 8 17 0x10d3fa7c0e69337847cd638c0c152f799a5693459631908aca6321530d4a90a0f746a2d094e84462a869fa6901e4df0b8aa068ea1a8d4255a0f780a172d40c4adee446068b1bd330613c8214fb23809161171981c5488830a4c11af7998618ea229da2e32fd52a5c11719049bfd0345845cad0b1552a84498484f24a9248719c8523d160d69f1b42166b29c851952c45a552e588129819e4fe9f2964a80d2799094d4a88a5cb15684fac52903da5c9f889155891aad8689f045a7452e2a9f24c812a4954684ac54f70ce4b9ee8152ca427d4a0da9723c8924d2a236697bc45fafb103198de1cc40cd67baa49546a221117b9174322b034cd4a4088b069818a639c442566a8112397881a2d0e2e92a7b821e2a6d1039fc747342c8b3de0240a3449e4681821ccb230a68191688c74f7808404d7234cc22d0b0342e2aa54b82071519cf734a5409bc45eea9458979ee87509d44452a81023b238d99e0285a06404236f754a2a81c451745a9566b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Offset 85 0xc50080 0x1f9c0a9941 :=
  check 9 10 18 0x6f08d87a4c42df6042d0f254ac44a55a96209325cd29d0fb589022d64e16a812949d85a560a8ec84227011f52e09fbee4a93568a0c444064208988c862699a948d02673734c951d06d40c8622975a834845cc4914051a9324a14a93878204caa52562210132a4c458faa58ea5dfa57a56a925210efb1194ba8256a16b5889620a945a948d274233015293a54888a94692352eb58e883040cf56a46a843e842e4a5b4656a45a94fb038c650b5a9427d92a3991a41a4e9d0a1a9481858818c91a45853d0349476567da5e0b031f610581ad47d3ec8b4e842cde1bd1ab53ed5223b31116854244452aad12a1171d46aa526058d1cee9d22c1f67d409218281533383bed0588820df6998c646c1d2b58a555e232b54150b12aad045c753a932a44ae16034a164fa6a5f290a99ea33115a90a81097cad6a42a0a80a352f0d1fa1269d29452a2d093f60a2c47ea94205fa10afd52c3c294ca40d1684927054191907f4984a9d4b121d0b204fa528812951684c154210319c4438a6245a7410382d1d06a11038882324293cba3fc150950a1c1fc87c3441e1a3ea1e43c152a1033ec15428120622d5293890cb48740d1d88885a241124ec9e428c902830678ca1c8b82a956ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Offset 85 0x400c50030 0x18140a99c1 :=
  check 9 8 18 0x26e711ee22a673de360e73740e1a6922424239328e60e6711e423a658d91f868e66922622a328408dd666e69869ea06384c6c42c354612f8dc2542ed09bc45ee040e371d1da1c83508435da50a0685bdc794e8ad08ad550e459128ca1a6510a449cc284fe4595a9d056bde6e8186348e3611d91a068786c441069d0672dc6e120e28722c832161aed519d41f43ea54a388a125093a25ea308532a547b8819952a51c461a7a80fe658d9ef0d09586a7421e96a104bdeb19868429ea5091c5b20e12a376a044750e48d3a03b6666529cdc8189aa750d859da8ea0dee0259e64e85a0d1b399030e610733869ea80a224460623b3340d1b7b95c0814461a659ba967aa1c23b099b91d23b013b5111cd0940e367a9bd161070d2748b2120ca898d8e640a4a073a0c6e027a830cdc2235d328e32340e1a8751a64908275eb0b11311284ed405ee217152144449e8dbdd03438889f40579dc04df1b4dc9d4588da6ef7091c6cf52f9030340546a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Offset 85 0x200c50030 0x1c140a99c1 :=
  check 8 9 15 0x9d34cfc0ff419f8a32be5e4c8f73511550897c6d465781c4e6812b47b4ec641c4e64087f135a3a5f194aca14341fe7a85456360fe892851557c142b55e3592a438434ea9495c15e9286a1d463d812636890878d9028b9168aa84112af2367f89a0a9d4340e30daa8fe252711caa12250e1ca89528184ca44d29389433346d02a38cc1c4087f21c7b508af15e83224550812b8f67f4e93209d34c84a5226275298c8474eaad3fa8499089ca50e3aa1a50d324fd13116991ec834e9c413309a981fd0ea129499948ad07fa1c4d0541c9fa260e46941c1c4bea13dc64a54ed2c9e0d23da8288c4c44872a1d4a0ba38a1c7b20d4256a2319434c208789a0aa1434950519a50e10ea1255028e9c4212811ed423a9fd0af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Offset 85 0x2000c50030 0x1e140a99c1 :=
  check 8 7 15 0x89256430520e86a2e818819cc7b19c590819eca3b0a4a9d829128110343ce691a3a7b825b0740e528ba3a5751883d2d0f48d5e9912b7b98c2249d3488b03d9e60a9d1294e90e869baa310d829ba1032cca53af740a1e12b40a2e9d4a50352c64416460329a6425d4e8de4a9030738387b81a329d434dd03dc94ba878256565d51820e7b4aa47294ec15027f02eb752340c1cc832be4e81c150f4090506ea54e6819037b8819ef2948c7943e0a814e81ba834a9cc50523978deaf21c40e82252dd40bdd0f4c8af081a1c837b95f29019e0a8141a754b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Offset 85 0xc50030 0x3e140a99c1 :=
  check 9 8 18 0x376169929ca3050a1c898295253822e830752851a24dd22d331b0a382a170d04ac151d2e9528591112b0b4c8519f4ad0829ee22952a40e71156a3a9929652082c6696a30a93b8a0d1cde8e8ae8b1418ca4f23082a84fe4cc2e362169528ca90a988a0285a661a0e250c1428626232869fe0a459d438a64a54ec0c07d41974142572ea56520e34b424909124650d3880e25f279747d50c153a40c494d30543413d41c9e5d2b90aa108cc0cd29a90a0e28582a8d0e10f868cc46c67111378d89aa1e1a21b0382854cdd0320c20e3b0d8890aa309ba1ccaa1040cfee550a6286892a847182a74ea4c5212850104adbb0d474e5176528891124f0d10d8ea12dd3286e9ec43e1a729bb3550d3a7106ea1a6522507418206dd3892c4349f113b8309bb2912d32a0f0d2250e1ed5f0b11d3b80ba69199dd3717d164aaa53208b54c450b20c6e8464f305509328881527d92c44cb2905b06335a8c6542d124289aa8d0e20a0ce8911da59dc7d405523345c6c233214191245a754a29b0b0506073d32854cfcfb114044666a116a949d1940e522372f42c7b256230d09d3f94609993c34c222d524341530d4c9dd191ec871034e9427f85a02dd0895290b12a54c5b4ea16869fc24b2b2848e44906a303d2395e2d9ee4e1c4438fe9505f36a84a54281fe831907d4e946458f69292b2b4351b2940a1949fc8f0b81c1502f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Offset 85 0x20c50024 0x18140a99d1 :=
  check 9 8 18 0x4692f1342c46a644e60a889460e31746a7a813743d90585a1e42d324594e469470d02551a8ccdd274362e2425d8e899a3414a8391c9e0e4a448cd6992748d0379851a4940e74197ca50f40a5616f51273f8c64b90949d114360a247391028d28410d4ad4ce64194a5093a3fc9c2061a0fe691ec8d174ad4ec660eed08ea24952648d898999dd060ee9d050cad1663020507334e9164a9326e9c413a7b8990680a0b4b278aec2c18d068d020686859ee2629a64a5464a13082565b4e9331318c102468ee26234c67f0ca10b3189e950c6a1225020ed83a0a85a9aa1d4d3a8393840843d03293884e9eca50ee1a54a92a06168301f6c32923a3dc44e21119b90c9d8591b134b946f7044d5b0914305444f520501434e20d29d224a10834e912869d44ea940ee9d28e5e28c284c651a2c83278c21ee831ed2e818c841bdcf540421a40a8c892560a7ace408189a9cf63d5066104a9c4de76889bdd054353a40a5d1aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Offset 74 0x628012001 0xc1a054ce8800 :=
  check 9 8 16 0x13526b0d08b9dce64444b48cfe41ac40da659295a24a8118c21f4330a4e2854645cae0a6e83b98c1032924a2246a0c0813591e4ea3030a6420e4eb1a2a624bcb42230b28c8d25d0213a831dd627d86bdc0b186a060a07d2b89786a22812c4e2051cad03050813b9470d46bac5460e24727869271ee99c352b8588787190a2f430f75190631a572710f95a2e93c2e0a22ea30de7306f56c341235196652399c48586328c738b8a098c93a1f1782830a0c631cc3aec237c150f86a051a48c07330a36530d43c11b0fa1c5c10f37c5ce70b4c83bc2c11586c2cc220af748c12540976570b3f9d65398d3307f3293a18c468c6812762e43c8586746924652747f86a0c1073fca5f687840bec1033394a4f0b43e1a43c26729a8a352718c09a3999a1f0b8b9cd62f5123839ee8b83acaf051a4f53184d64ea318c733f88920e731ea7f4c87aa2b0d26e4a5ea8394e3dc39c1c1065924bd47786a051aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Offset 74 0x628012000 0xc1a054ce8801 :=
  check 8 8 20 0x754192c8d242ed48c1c4833a87146a5c0de7b89a463992e25c7346a640b14689d2351319106a14947d8281b4e63d9469923293a160fa55121a1a4e8c9c562a0a0a3ca74a518c4153a4a44661687a0e83414771f4a758818dd705518f280a35ea252106691ed131907344a3463285da06b38c4c07d8393d063f8ee9d07d4187d9ee268ca5c8d0fe41a8c6301ad3313274f6518978c9620d2591f47725d1a31bac0e67720d3a4c91aed0589c47d29d4628c1ecee46bb4b1414a70b1469c47d4e8216837bca4ed2352e0a3939c532f586a0452814b057dd0d1941dea053cbd03191edda14a409daa126482a3a6ea5dee26443d328294a46a2a51bd4102a77da6651881468c6ed03b63305424fb27bae2e07d94a047ba340ed8c9cdf675a9c1ef35388fe9911776876c5499205d67ba8e1a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Offset 83 0x83140081 0x60502a6754 :=
  check 8 7 18 0x889ee4e7328d1b2124447b234892864e11a5f8dc145183dcb6224691f040a249739c9ca312f234c71b82c0420a7344e364b80798ca2e2f337ac3c15c405127b2951d2860a7a81e4a127a1c274b20aea33287b50a04445da0a18ec154a044a8cae80d4c7b3d502558c88cc14ed47c2a9ea28c732ba04446261278c9cc4665644a924ba1e50c4e0a809ea7b388a35482748113995c34954060b13047632712060a80a8d1aeb0796e95a4a95287813a8750945194450d828465eb29119436a70544411f192a4de11994dac634361e5195c3e81e4958795ce6252794592e7b4084e67a8ec648908f49c572da1e6325c9d528f50ad3c83d5d671518a19c62652c642531989847d2d4645a1e4a95b170389eb5346e623ea1b1d04e8e68a07145c6502a0c151b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Offset 83 0x3140081 0x60d02a6754 :=
  check 9 8 19 0x414aac412a738790f4fe068da0414b1140a24ad14580821a6539a3d62a912358a0a529470e6b1475232943c90f39838c8d464152e8181892c85010e212b82c0ca37f87fc0d4a2ea2cb1116082a2ce30d7da1e2668b49d2328e2e4ac49657054a45060a948ca449ba58c5d0181a06321ff0f116267238794623a58cfdff0d24645547170815191e4b93a0de6d28cb18c9170346bd4215f649c713d4e612344cf44267e39a4f193d546036becce43c6c9728cff8694311b9090d46902a31cc22b21a188a913398d80e31922636811ece6fb4582867b2745486c6c22e7322e361cd463d91aff3d4089409cc8b8d8f64b82b62a7146bed2aed0509eca582a22868d223b014696213a430425db1989849483131e53a429cc8f1ac8d04f8c80e29d8cd44a18281cd3a4796319495ea46a8c1cd3a0558296632588438d61ea450738b95d47531ec21dea3ea0a19ca347ac4e20b13794c2527d7aa0aa325d1b0d09d87a462a687073a98f69d051cfd0e478f61cc7b4e9546b8c858c650f48c9d04eca632f5232232f54ea1b0538847a8d1b03408810817da6e87a027328c2263a509028687dc5e0a51c0c1a48b92b4d42ea751d819027b8288cc34814150e71042c35462048287128d028ea630d1f5013d6068d4590504366b532b9cc8f040c0cae7b044e7b1782a06b110d0ce45d0d39a046fa9898cd5432b4444ca4495b033d4f621a6510d39a06f54ad62710ae162f581a261623725cf602bc35ea670d26b1f54645a352a0693ec4444ca334a030d0618691611d8996e024092a8d03e9ac4791afb28e1a8aac552eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Offset 81 0x20c500201 0x18140a99d54 :=
  check 9 8 20 0x1525122421aef3de326e812381a74b30d3766271081a3c7d20c9738877c250344c632a64aa103ea2602508a19f42860627a6a9d224e3050ef86a026e91e20cf24747d09edd25d12049458ca7123a3ea25531103f9069d278e6063989cd124792eed1da076ab5d7090ad38943034066a839011da1cd1250bad071124e943038c850c0d0d20691a6f1104e87186c7e66ed778890f20ad8da1aef464d3110fa509130515a44a127b942ed31820711779f42760aa145a1c222dd434e25082a4b62090c75479da0ef398b676d7d2e4e81bb193bced439c4591ba89284464e220aed449036e876c14f740cdd50d143f84bbbd4238a1a20a9d2964bbb5178c9bb090dd8cbd48a0449547176d542034338844d14a5c25013d632eb1fcf7094a766a88a02237116e9ea8683ca753d4051150488b74a18cc0c4491ea92b9030e30d2747d08cc34e23ebd4954243e8ef86a331104e9c4898c8ff051de3be1a2242371338913073bcf7424738c92eed34a044760688a0210976a8440e3a88b749d9a883bb4f73d42371d6e93a94892c8c46e3add4066b033f83b5127ac250325a91c35012842850e2fa2c21a4591a2276a04957781fc8186a02252f7405ba7154a6410395b7512129445ba76a047908f20819e72ed40d0208f88902413193a898c840c0406944a748f989024662280c0dde2044751198a0219d02892649706e9ad12474fa8f54a94092894366211982a3b1f022e33039491982a3a5d095ca6628690e4bc8c02b4bf2998c6606828e7352324660a7ba1aed3883b5058f9a445e0e81a0a890d2119299a4e20ff074a8fb0d1298c92b86a0ef54083e92496c6c113458ca0e3e9317a8e317112408fa439164b8e305436028d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Offset 81 0x400c500281 0x18340a99d54 :=
  check 8 8 17 0x2067d1c440e4a0eb1d8ca3c99040cba3ea3c858ec242468723e3611d479747d84846c64a17fc5488911474592a51e3f87d205119e9fe067040a749e4c90a8a91a71b088d3e94c3f8790827d4846720d0e4c93a659180ea414e96426b1d2ca228d9fe8f03c91f312f8d223c8d31821e127540952718cc3440cba434ff4690311d8aa3290bfd2f45d0d4781f61b2307986a14a52343ae2e81a1a8f31832c3519086c653752d1e4ec5c546428cbfd02f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Offset 81 0x400c500201 0x18340a99dd4 :=
  check 9 9 19 0x2127aa64a51122330d03999e330925d0252bb41e4c61fe8925c8746c8f20c04d9898d125095aed3a8874c8909942a6228f3d48a9da90a028888741bfd4a054cc6220caa57aa324a9424d2b412120c2636082630638da46989ea87294837f845bd4446868904199c7919612a14092aed22d04454f23e8f705138c34892748f1cdda1d67346c25e470d23c1ccbe4792eed3a828612ed097919db0d3d5174050207d4bbdc23c67012754a0e2274ed435028717ca9255332f0ff4592a07da0bfd1b2049d5282b61325206ff46c1026591c362222412f8c9c5024cc24832b4954542368720e4210719225024c92aff0274e2819987fa04ad20c75919330d769a448cfe4492e1429d2148492386a5e7e09d968cc13aa184c6501478ad0339cc6632a25370899b8e28f16cc613731a3c4f1fd161233f92c3fcce8904455a7d868e69722d521f43e8e244a42849a4a100a13fc8dff35215099f9eeed21a2154238a2d0e0668b4c91110e20323449171b0878088899c8744844c452140506ff2069d1522a52e9b9068f52c7415a0b2f5478e71d274818181131b8e98c1655a98c54952044552a40bd5fe0d31908dc666a7fa473101a4e319b0a061a10b414d4894b50d1c40672c926468ba0c3fd16990893d51e0f58ac8dfe45838964854f63686c76028d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Offset 81 0x100c500201 0x1c340a99d54 :=
  check 8 8 18 0xa5c64113359589d11ea123433a124ea263305093d44e244858c9d2349506a48979ce12f51198493a07194a748d2c4928469263317425ea0714e91e4491a571e47d2848725e0b0301cd3a4391c3390f2325ce24789d1ea3298c7d09595d3a49d1e4384399c4f1cc8f8c9c5620ce834dd2b23c7d48c9746c3405299652634385295c235030d3de6e40446a331711b033dd068b1ea0559a9eb293b61a88812795914ce47d7c13b25434aa07323c9dea5720e0a3d5031da869c5321daad224435da9180ae6994964733b4e2434164af053b502f546a544591d057589164c92e0ad98cde3a46a230d7ba2a20440a3c9922ca12247d23602a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Offset 81 0xc500201 0x1d340a99d54 :=
  check 9 9 19 0x86a664e9506eca505a892913b94c35054ae4e52a044363211b151330d4ac46502529328a90b21458117a0cb4c28d2052aff1172d83fc9e464b85889d4260a6ea83270794e9bb1904498d1e4e92e8d2482bc9c8f1fc414fa2e9ba918feb19285064e491254ec1421a6e95cf29906b478fe52d15415231fcf28d4a841a345f1fc630e20aa4695c7f4088d5290f1945c0c20e3211e652748d20e4e1c495c152f49cdd2350a0e23fca5052352e02ec64b2388faf5424a110d8cc44dd0a1a0e32468c63fbfc0a52dc6e323f91a9aabe4b90603ca0d3a3ed064f0581823663414b641cd441a34388a12b821c8f3191b351422951e2f90f192d8236665717d063fc0d1603eb76a61bb07435eb29086cde4b1103499c4ac967f1f48e1fd2e41c142066b93896c44813750d3fa64a4840dfe9a9661a89a352a0869d5164699c4351a529021028d338132b125c350112b113f91c8f031c4d1e35916254711f4892b62210a6504cc74968889592c5718dfe7f22c1253192d6240a228f86cdc0ca812361a11b0d374998e90d21a8123c40cfaa5266229754bdc0a18298c8d9e9ea83847c244a44ea2465286670708495d124694247bfcf58c8132652a9ba830652dcbc691fc8d093ca41564ef748d173fcae4b84e9249734818d2b45cae4723c28a5d23978429a4f5469c61a0812949e25e7186ccd1b45417c8738a347f05095e960639aa15152d8f5046cb62e14b191fe433b41bfc374e246bdd1608299c8a46c48e4f0720cf72b954435ee21b2783bd482819e1b073de4e4b9a44340f5939fe570745c24721434feff2ba6446c8bbfd133dd0d988247318fa0a693d50d38a6a06995a2f073fcf740a352aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Offset 75 0x100314008001 0x60502a675540 :=
  check 9 8 19 0x1a5da8e974a508cc761a8591e0d2ed4094af72544353246a2a5289d1358693a9921c1f64a86a0421cfaa585810d4093e4269034a049d848818695a8e91af7011a39869028b3895a87295da5322285875c051142d0215a990eb729028725449d323e9d64a90e8a91a6b86890bec05990cfd2727c34954ec8d431098583ed15ca4591a7a87d24e54dee90c741ee5ba2c2d1e23b23102873dcfb08d2068a5b22d3a06988a1690c647282231d36cfce54392a46a432386c0c8c88ebb45d1a50e13f7293d321eb21528329a4429d4185ea0612593c8b3290e99868752651e26af707a9746520a64ed2953a10152c8c4454aed254f500fa3992a1b37889110cf0d224f5425da6904ea949e0f599a4252c94e54350e4452a13b1943413af55291e86c95ef0b40a0c21e661ac87758de087a2d060608fc0686eb40e220ad0e287206124a88ccbdf67accdda4842653a872041bd1a9508725683034461673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Offset 75 0x8314008001 0x70502a675540 :=
  check 9 8 18 0x2332f4444665e3dc9d4b11a233112864f0521a47c1f4f64694b271de0a2647d88a5f0125e1431329502125399075347a1a11a957ac2c38842ce72f48446c8c957ac3c416a620e1e95a3e4388106d409daa18987323a13529c8e1288a032f03b6628ccbe6a4460286c4c832541ecfa208d2438de84a6a27443a041a53a409d48b2851d8cc14e209d7ac3d0d25513034d44e20d26f86a02408fa4ac151a4450d54bac08192cd4585324694a90ca4989431d135464f6ed03b632814749e26e86c7406f9bc349f0b1dcca1330d2048f3dc46260ed4461a80cec2233b38a04a53ac8e8949c47b40a1a3f83dca51d4ec3c8f071278ee0864f1dd02077408e3291344ca953a47c2d06f722215a714c9524a823271828ea5d2a4406168ea348ea2299082d1e8211fa395a4cd04c208b2ea6a56a1e7b3887b26623293988c9fc28b197bc2c950fb1144c144ba38a3246ca505408424827526473127399ec415060badd4c9021024ac94a13d9fc3763a858809f54a40aa4475ea80a0a8ca351e07f3e9125694420a8d39a163e8d291932712328581de4b0b7ba264aa0a810f60da7b1c4ea0f638cd502a14e812b0f40a3234a63291531d024f134a47240d84e30542d010956e8f78c952918f785c461b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Offset 75 0x314008001 0x70d02a675540 :=
  check 9 8 19 0x41410f19769ba10e733dbec6ea3a0ed8ca04d24650e3dbdc24e235d7053dcf608394c4442e4a24b0b829baf70fb204f782bd43de4e0f7899ec813fbb6429503dca66a1de1624f234ad33011b3340d465282bec13b2740a623bc2dea097a04e3092548d0a99fd2f90a6a10e97c641cd2a8d99bedda1dc11f43cd6b2081939cc276a7238286926a9d4051147509899c44ae0a4cd1625a6122d2a40a35d61c40830b2da04ad1f49911a08d9a899235da888fa7145812734ca6a6714bc7d07a90c9f0b23502532544d6521ee223ba3a54c691ac872544a9ecfe135959dc954744a5023ecef118591b1307b40888c74459a47d21c7b01a65245a987d3da04e2264fe3d47708127c449949616837bc348690b04ec665281264103434650b94890c363a10f4acba7b42c1ed160d3294e91287a060a71023d3b053688e9b50b4c8de4a90b21692a124cca50f0a24953a36a1a87c15027f2942551e40882c651605d38903054ea35ea050ca5029d11f8c8870479ee57054651621a95474102733d8d3054e9c42550538a82809020db0521d3a8d7589d284252f541942814044650224e8c9a47d7a8263357d9ee221ec4e849409423ac9d3521c8f829ba2334d8e9c424a873d88a348830834ea64ee5087b4a850ca51112a7b1a5027f099c65ea5060a89a3a8d099c3642889314851109938a229491e46ccc82a822128fa7caca53b81425d3dc148d4a850c64a2a1299a4f25145a1a9af51094668add24a88c35030b7bc0c227298684d6270d4c94a11d80cbd03255d614a8126e29626908a68193226e7d40c450122223b014654a4091a8f0694c8e240810b9d9f6528147495a34a61f44c66a3e8d30b1d4444d71d23626133291014ca231d08195c2c8d81c35eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Offset 75 0x44000314008000 0x60502a675541 :=
  check 7 9 13 0xf726b054a452c5d153bc9491782a220f7949c4f545d327b03dbae1a2327b455ea232f58b88182a028d06509d8cbd5094547f9f8a94648cbd5097b82a4e6dd09d8cbd62e2a43be2a951c5190f7548ee8c892cfddf0d09ac6d2a52b76221353b98c92bd4eb44e0ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Offset 75 0x40040314008000 0x460502a675541 :=
  check 7 8 13 0x1cd1a2896208c9c60a7b2c4ef50835a3424ac5524644fe3a58aa48d08cca44660a88a272722ebe635296c2c5de050c14f74f18e5689871254505caa93d4475424685495ca12354a588f3198b9bc2960a142b14092a1031908d40962a5254c6274a1254f683 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Offset 75 0x40000314008000 0x464502a675541 :=
  check 9 9 20 0x4c9ec4063a0a1528f6558c90154a2c0da8121e0a5882332b3da1646c14388fa6ea32b14e91910b464c6771b4812748d1259391a11a5f8ca17055296c0b142d1cc60daa5204b18c83754a6b125828a50a1a4a3286c16aea79ff2b4ce1608e9631ba3a566354881125828509b4818c8286570537616a52d895a941ba998e9c40c6a512a03190dd4054a40aa5166f080a2e3a82a1a0998ec050d12186a02dd3288b040c9e0aa12c50110b3690b4091a58a9632830833fa16041ca4870b435ee01fc87213892a449ec3ba341fe713990b2da32029721a19c50b19906731067f4aac53a0a0d1ebe3308d1fd2a15d168ea0c6f1256e86ea54e64e8da3fc2d321255898c58a74106ff8588d2670b49c9d2dbdc375028b52bd411a58c6e2a1eaff042e4b1524af542562222f7529f41fea92962a8d01bea699294d60c68322d1b16dee256a12947d2a5631da083bac51d1064556240a848d8ff47516a522252a16909fe58aa632ef0a902253b3546a223a84e99489aa46d2547b11d6ec453273294284f62025d445320a98ea0b4b52a2c6605d4ec1411354c5e6a94a0a8144422481358da11a6111130bdd051aca12a6822046d1f51195a94b61524087c4ae3aa0833468c6a542c7b2826e888a545d549cc3ca0a8c831c154a4a82967a6b54a2c204b6368f60da631318e9ea8ca0250a225b5292a4c9520dd8e9c4a50809554b1904cd063aef1112069a38aa516f73787111940a3aa1234434dd4a877ccd16468f699018e82812d91745a9506e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Offset 65 0xc5002000001 0x1018140a99d550400 :=
  check 8 9 15 0x3fbb52a45c84eb08b7b9d6e5075c9cc6116993f82c61a7da03173dced474ff77cf4375da588f71de8b4c833962ef22d4a10b39916990ef889593de1a7fac52a6511a1c493ac5de1c4da458b124a3b502e510b3b5ee758474c70958bbc8b5088d0ceef18c23502369ca808c6eb22a8b52c6411a4986875c360a77849e1a42bde16398999deeb8b9fe24eb121c1df0b435053fd62953948b4e81d6731fcfb8687bbbe167fa543bce68b4c8eb082c5ce51ea168126440a2d4af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Offset 65 0xc5002000000 0x1018140a99d550401 :=
  check 9 10 19 0xef03ca04548a977ac496eb42c102ef50bdc205de08576a232f7da123bc2828cc44de9b9f6a97ba2c255da163177783bdfe577d9520e22b14a8512d86aa4a084d42880d0552294a97dc6d3f7b810b2b7bd5c233059c90b170a58dbedd69380aef7b1cac2c64220ab12363685becfe2143ec44a148190a2e75a94950fb94875c04fb52aa5160296168511988aa4ff7b83dd1141562953fca13f8f70a92ba94a125517371de415ee7a8ed0854090e3756245c6c20a5f42a32f7509d610e1da857b91575bbc0f790c14ae8b52858bac8b0a588a02f754bee866307296dda7d82661a7dbb414254c9cb68ea16e53f83fa6418d624c858986227691a95052c74b61d44461646a9495264c21da7b42d112664ee50378ce3a1de16468159943e846e8e9bc756240a16256b12051142cce6f2347f09bc2ccafb31aa5ee1128d1ec1058ba848d2da04234de9502dc7602a90f60b12d92c21b3f1e9428a9ece2077809627b92d52431055096284880a3449c823da85ca86810b355890c8d4a82963b012c50d032c356246bed526375c4c196360cb0d07d9ec148d758eb49c93c5d217a9fe0ba3b52a45d16711e444a1c3ba34751ea21686bd50521cff4aac53a10b43c04f5174ed1ec0eb3ee5f533590eef07d84e8cdde85994ff8d9d67713506f8d9f6ef198f68b1da11b32c350b1ddde75877bacdd0b132a7b0d1579791aed7d83ae4e7dc3493c2cff7aa55320fa5d2541be1642df67f87110b889ca3fa546b778957591a9903fe2b1b22e435178d8aaeb7dac55273 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Offset 85 0x82c50008 0x18140a99e1 :=
  check 8 7 17 0x11757a54a32cc1bd2a59c6d1510d92820e2eb323c9f4e89d04ec94feb326e368ac2c48c4eace4a2555f0f29c29e2e0e68f06f39a9c7d265175482470d3fa5425522a78782647d8ea1a52aa546ff08101f52b4794abc8f28c3b88107340a746d2bca34d46f4753725092ca55e3f826cfe7d4a9469986824a6f8ec4c328ee7326421a7746abc07337c2d0f99a867fa6c4de26265fea3548952444354642d3a5295248c941072585a3a9a95248a6566f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Offset 85 0x2002c50008 0x18940a99e1 :=
  check 8 8 18 0x1cc0a592c2d154652222e9916d3a24a08b93e4a63234ff1cd4e91274465212747d918a993b251f60aa340c0c538ff102a720e1e26cfe09b999cd5e24b073fd46f9115486067c890d053623c81045cdf31819f224e8798d4e5d0e6206635390ead4880e6717da3d3a2430545c20df645527839f3290415f6838df299089aa352718e2e730717da755e95102103275195e266fb24220e168bc9d3a4789fa8c911e4a708351a3c12356c94b61d471419463f92345df6083858ff253e90b1c5329d81a7c08339a532704d4e74548bde165182ea447f08ca9d223f93e4aa049981a1e04ccb725818e67ba04019d4a83244730b1fe4a7d2b408e7725a464fa653ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Offset 85 0x8002c50008 0x38940a99e1 :=
  check 9 9 17 0x21737969cc04d6866356932739ba9c832cc29ea624b45859fe46c0c0fab326616047cdce70b0e70f3fd3646bdc264ee04ac3d3292903434ad36254205424abdd0f5993e7f1020e68d998c64c84fcce0e086a6cc2811133f886a052b4da0f2521a997b94e226b31359291a53a040ff2532a3e067fa8c2561e09537ce46189a2e5183e8634a9061c51b3918413527bdd07998c651a6e1a0fa6d044ea6fb3f83ee26394689e31a2e9529c0997bc351119a1e9b28ce6af0533b847627333fd0b11f033e826d025502bdf6772aa366a1334dcdd0d00a32aa4482810a383a6caf2648e4784891e55379f64a11a47c74435fe838234ce47cce2690a8c7f0a7468265ee81c74fb4782644cc3d4e3b93641488ff350f78e8474faf74d8fe26e7d0f73ec74fb4782054e3f90481a3c44d0720a8cb348c94ca22e22f3f899f70309132bdc216f710b379ff0f484e631a6c26667398339ce0646a9c0fb0f53acc21a6b8994e4da660ef350fa6f041c772ec4c728d39abd2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Offset 85 0x2c50008 0xb8940a99e1 :=
  check 9 9 16 0x4c90d2a4c62742749132a543fd178aaa4e71b01f6925b54846d2a7f8880c67fa3c6d1782c0c22a4448f81cd4c60fb0308f94a2e819cc40d1e4cc3552a7082c348f098c36468ba76069f26a46898cd53a1173b9cc194e6379060ee7348c83869fc8689ac5d0739a352a1054ea0c13b3991a0e7f4f86f01de6a8bca4e691a5494845cbb2939a349f094a64ca8a81f65291c551a0e277274554e7074ac3552af030c2cff47826c9123e6626d4a6f28c06f85a04914d840a94914793b2554840d4642d3a2952241c9566023e3aa9378fa4e99428e3a7506f5483b9f46f4d820e766f4d55e59a543b840a1d4644c2ccfaa90409f5670b4e8af2740f6734e87351a4e814741f546478e637aa5372508304dc9652af23cee4a4083399dc970b5984e91c041949f51d9291a6554854a6c2bc6f949fe479cd0320cb34aa642a4c68190b252a9275353b82764a6520e9557bee1a25f0b28d2b15efb0733b87d4da5621a7d06f39bed5e9501f53a778da4e40814b4193c952b51c0c5182aa053a0caa325421725408ee528fe9d3eace0af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Offset 78 0x10000062800401 0xc0b054cf080 :=
  check 8 8 18 0x4095566a10751fd3ef5041c9e16e9003c96502a31dec24f94b037a828d42b301a64e8122abcff43c9f74814d0633a8c9f7591f17042d0af591902206038a7e4f0345dea709ee530471c62ee941849c8cbad464d9ee81041903359288328c7f749c2b350c2475821b0ba4a15ea071579464fbd443e16e93ac43e2e7b9d70d045e1e398a57bc2c72389c2b314a08138a7b274a406740d0e17257aa3e86c0d0619c0cf0340accaf15eeb040abe2ee93fce126d427d0195c31b3981f68f1b45ca5494f58181cdee8b9d67a9943ea0cff4a87acd41d7173ea0441a555e08f1c4b70301e49f177a845e6ae15792375a0d3efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Offset 78 0x10000062800400 0xc0b054cf081 :=
  check 9 9 19 0x21f0b3ad5ef910d3f9029f23c27e4627c49d29389d292a0506a3021a81939c2795189aa3d232053e850e13681ec9e7310f968dab33783dd0681a363d1069f7d87aacc0b3219ee4d8f4672b8f542cf947a0c3dd66a13e85546ce13dc1177ac0ce93e4e60c67d7b9d60f53eb854e07f87a370d1b47d599bc23cfa8b83d6066f48cff339d612586a3dee8311b4f9667b91ea14281fce670c947115d7a9ee75843ce2f508631bae460ab3514eeb3ed0b898076f73f925859363f3a51738513399bc1d3253f9c27593ea10709b4619b80db2537c2c6903793e6efb3a4e6031c5e164d9f5020e93de4b0b3ac759ea70bee1a8357a5411f0b1b47d384de4f8f214e810e975a7cf706774acd42102830ff709367d5187587d4fa041bcee3e9424f836995069557a94236fb20c7abfd2a408e92061eef931906a14350a3c90306f29a062aa054e4d8286067c85464e91c0c23e36e9284f9038bd430a94552bbad078b8339f49b53a05460e229ca37a8a728c8317d0f748e683942106491ea28dd6a73ee1a7ba0408130893413187a98c204e69cbee1a48c43ceee9384eb0eb338da830a0c9e160fa773d50f749f6709ce2e951135383ec927318ca744d2a519420c651a26eb1ccf740be55e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Offset 85 0x2000c50008 0x2018160a99e1 :=
  check 9 8 21 0x4e9dc8129440a9c0af276bb233fcee0e66f204ff7ca6c03e9324b3bc2c7f4eacc45d464891e40819e4aa3117067928e23ac0d0d21cf73a4ff51a04af1dc5182964b171d60657a7d3a11d4e8fe4f21a4e9dc6303ec5d023e40e715859c3174a891a043862e9586840c5d3aaf0fe06792a3a0f25f175330b1fd3ab387a0c22eff019e67498ac348b98c9927546206a722e0ce7d86a8c7f408ee4a81de170d45ceb5788bc340e693bacf7869fe0d47181a0475815a619996481518fe4ebbe3226420522a70831cd2a095999cdf29584aa9c48e2a9394f334aceb2661aaf2761e8d0276530d7b8811f24a61a2362e95465d60954e886a544092a911e41c25b3ba767f291154abe41952a11975cfd22468f22553b178183280cb0f379cdc2952341cd02318478e66309fcd4c646a050f81a454e08f4283894519038a333f41e529192c872947d1d53a09d94903510ad94be5233cc0c434c62747f8190a4343883ac8cfe3ea748123d06eb4f8399f4386469d244a508b85d4694a8348d22399174ea0401c64685a2e9d27d751541a7c42cc28a80ff293849d2e9dc4a61670a2e6f11594896a2b298684a6874b8ba34e6102731944694a40a1a3f9249d0fe09a391fce63849f9fc4f244ca40850e2e3b9cc7f11c814693a5d41a555efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Offset 85 0xc50008 0x2038160a99e1 :=
  check 9 8 21 0x7d4ca6d033acfe266f73a4eb57853aa4266f70831cdc275be52387abd1a0f975a067b8630f738834bae7a4693273549032231b495214b4f73f870aa54e0d33d094a34e641b84f757994216f72653d398319ccfe1ee73468de0369ccca46906e15793e77054cde40ccd1b10b99a0c46d522173345d1b39b855f077d875214e12cc05f27ccdde759d204dbdcea7111d99a46e98483ebdceb45cff3861e4ca0c3bd465780e6f73babca34ca341f60610a1f6065b04c995c2733b81d6733489ac0dc23e99552070d44e641a42654a9fe13570a470303ac660654bad3e0a998a1207d8591502f748c1fd522a49591b855efb4ec3457828d52ff10f5494259bdca774853c0ca928c24aa18191a11b1951bbcfb119286522351940cef2a43a87d5490a8f7dbac91ba62aa507ca6cb386800753ebfe928cc8cb31503a9f4e12cc34f73e5dea329c772551a22b03085868feeb29421ae14a846bad223c93ea77d84253aef084bae6e21337043cde1211d3e98e2a65274ff77a8c0fb759c2491f60fa63778a670a067f8da7c518085c966ef932a1d1b7b93a4548ac240df1932c0cf93dc48cfaa30718a8438df3732a1484a75de4cacd42ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Offset 78 0x162800101 0xc0a054cf480 :=
  check 6 8 11 0x85acdee72881a1c7112972966f77aa6446dfe7d834c4e424d92283884c1d3e28a26a75092cd6967b24c857bc4d66ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Offset 78 0x2000162800100 0xc0a054cf481 :=
  check 7 8 14 0x9fc4d2d7da2ef90738b8132f93f90a46cc5f69542409132cd5f22871376a3284bdc21e933f895084c3d26f77c821e937ba65529b048bb52a08598a22f9049a166248a561e1229502a4a33d4693243be606a7081a9ced9f88dcac46a9d2a47552a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Offset 78 0x162800100 0x20c0a054cf481 :=
  check 9 8 22 0x53a343d6168996604f43acdee879fc1da877c83ccce0e3b42a4c28d1fc877ba8c3dc3e5527f1e4b34c93e10f30a6414727529e47f27d2a09f3c8ee54cc4395ee7d952610957d9ea7b9f2519c42a5f27ba851aaf117468af7684994b21057c551aa97d84666a8ec2c12643a3b1359bb5ee048acd0e2a526f7024c9159c4d0942ca97b9f67f29c3f626a30713a91a43a4248913518990489fe26a916526977c812e57c8622fb1159584b95f217d825c9328ea646c4deeed3f407f76a5493265eeb306146932a911909785a34f77e932e5034a564209384b94ed4753538be6526510b4c94652a2214e51a3428caea57e81ad528d295110fd54a42af7d84da342bcdea528cfb2651d7b84a5472b06353bec28e26f711909119bde26b376c6c1ef033952e1c62e49a3a05d3bc2c4b846abc938b966f547532132f77684cbd48b829e1f1757a664bbed0b3dc0fd8bbed1a4caa44c89904c9233589bb5ee7eacc45e6a09185bd53288b9403961353a58ea37a824a9da971317ea8c1324f448fe4b91aaf89885848d2e2688a5c1fca94c91aaf7d88d122972ccaf29c2172f2547f475132bece2be2e59a6425a6d7da2e8493225c6f4883d65e912154e938783b643134250b025626928ecde4ca442555e4f1093b50e2bd3287acdeef99b90f2bc54e268abb4f5030a35f683c5cfd15e1e4694a8ee1dc1dc7af51546505d4b95e26aaf4c828cab13769fa8ba54e2f9159858977a8266961327b579271311384a6653c3d177c87aa648d1ed257bb940ed89a8d0e12af74cacc1f6717c8574ee969caf94c83e4fb98c3c30abc9728cf746aa6524a51729cb30fb45d1a4ccd51d0af7d9fa3ac441f6af8b8f759bb63673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Offset 80 0x18a00041 0x302c1533d20 :=
  check 9 8 20 0x7f4c90e51953252951513e59923518b327d5e3c94aed132050e97133f90af72bdda70812f75a1ddb092350b729527d845526fb216f728c4b87f21d467b88aa4c632cdda1269770933097781da7f215ee8707ba1d0a548fe9b044c8a3a904fe93044d0e8e9f62a0ba9aa1c9384a2ea3051aa4b61f50e378a64c8da0899bc827f1f48749a5df23b410e933fa063c8871ec1fdee43a4d2e0fef95184adf2a340cc6ef03fb85de08acd49e81a1c937c93215f37233073bcf90933f8fa3dbdddab308e915f23dc454faa32bd1aa994994759ee1da1de41dda453fa1d665795246417612ef12384bb4eb3dc232e5819ee76a35460a5729c2850a97dbac9b0c6af0f20f26314cb37691a70829bb5033ec14d0a2c91281a426316c792650e7f4f810959a1d213fbbc59bdca31ee10e7f12331a8dca1f683c8c534f95e28c7f12384838c1d46339ee8726566ed2b81da9110a67091c0dc21df0941dda7f43acc08ac661283bb50343883c54ed46a8c7b8f70a3839eeed384997281fcea4cc24f777a6ccb1b1097b9da77a06103848153238e9d48703e99c871fe928d8a8085a4c551b4667f2376bbcf738546ff0935984528cb31f487465de03ec8d0f0908785849a8c8784bbcff3edc226c46612933fc2be260e14bc4cef41d0e21d26e5020ea3849ee8c93cfe0af48bdc7f3d87f49acdda9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Offset 75 0x314000809 0x60582a67a420 :=
  check 8 7 15 0x4264a495ee429fa485de1df37435ea0e27d3a94f1d07b2081d4e2771319aaa4476263c90e7b93eeb0425f66538a4a96bbe1a58423b4381a167708ec0d0990bbc10327c8434a1ca69f7a890bdd033d40ee7184a1621287c85ea81c8dca990934f8232e5499a41de87978f6798684abee2606543c340d2871ee32e528a12090bbc9e691e49326c1d5ee03abdcd2931edde1ee93728eb4fc649503abbe320b24a9a424cd29f86bece2ed0394e6713d81c6069f1dc851da7b10f729521f709395193d50b77a065d90824ceafb3f40f70d7dc0c126693283e9d5faa90a78c899769fa49b96260898193249cfd133f4132ef91829c8e0685b940d2fb819da3aa7d0e07ad0d0d148cafb29c06520becf64f9c4892a52ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Offset 57 0x2000000c500020040001 0x18160a99e90a00000 :=
  check 8 7 15 0x24ea727898a97cb84f5089ccd09234764cbdc47df2eb0f907d859c299234ca770f93866626b3385a4eef00ba933bbdd1f087768ea46843995c2ef99821cde653d61653837a34871c30929d2181c64255ea7b899bdd093f4e53862602e99527333b81bdcb29474eb81c3c0cae18981fcf7133d48d3843f8ea30a422bdc253d4d2a08d94a221539995e3b709951529ceb5480a994c4dee3c9c34743e0638444cd63ca640ce84cccba0d271264a9235ee93093a3c54ee216f7070cd4f94a4ca8accc1270924288bdccb2f1eddefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Offset 50 0x1000000628001002000001 0xc0b054cf4850000080 :=
  check 8 8 16 0x132ef39652093349dc95768499a494bed097c8265df2343d0901266994bde1ef946413cee4abb41ed2a1d72351d5c11a95396528cbf6a27110a25f1d395320a2c8e5e3da3aef3acf7049ccdde8cbeddb2110b99932548a3779fa7c83bc2c7b09949bbcfd0aacedee85be4fa1cb03043c0c25642ed264e59f8f285bbe460d2f7394ef11d77bb6323ac7f42cfd2a50310b8989949a063487b4a8991264c9a503548daf7049bdc791b532ef7dc4411a532e92a43806921cbd219f90e4abec1ca87264a64abbd0f9184fcf6612349ac3d090f69da7e4ca3af91caed12f278ee264264d677111909fa951333a932a99f89daa49512a7b1de1efb8981a50f230439a64235bed0f0fb23552369537c9da13f359a47d3bc4d261239092aef3944ca670f04aa1c8d94a420a946cf49591bee06e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Offset 50 0x1000000628001002000000 0xc0b054cf4850000081 :=
  check 9 9 18 0x3ed2af93a9e4a908d549da7a9ca1329f3b47726cf25107b28836bbc7f0413fa16794c92a54c843eced3a9ca53809e7d189d49f5483691444e5a751e440c6f91b953311057a35ea24a752663a7284dc8c1d5ef19768e507b27cf24abb51d908ef1da951193d885c8d324fb9428dde1372d7583ee067b7b9d6226113240c39616991d5097a839532797583d51a4cccdde0e589c249b03ecfe5e3d5218abbdda12f99a4eef40ceb39509027a1cea72bdd212be321f2f52547507524df30940ce5135369524a5ca998793307cc54d64684a90cf71308d94a227b887030eb3d8ed2362a2669f40c8d3e5ea5307545666899ee937d9c42364620672a1e7b89813cb2ef51a421368d27d2a0e551c0cef08729bed0f0fb819ec8e9f2206fb464f6464ea4f93ce2009e7729cfe66fb42d0f08d7d9df230fb031f20ea4f3b9037291b134c840d32e500a32dcbd1327cb4fa49936752548d081b94faa754b840ee4fbb412b3533876a8e3253a1e7d95e8d1e43c8697a876c64ea4a83b6567727ca746d44e212afb2650f40ca347407d944ee99949198ebdc46846c4e3aeb0957b844c66499dc9587844ce2772550b2a5f651be408d7abde328980f78ccccd27727caf7dbb6621eb1d2320933bcbdde4653e4abb6421266d10377a8c5d07d0d6991bc8727e5a1fc439d4778c90a4f29dc249 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Offset 57 0xc500020040001 0x20018160a99e90a00000 :=
  check 9 8 20 0x1de5d3843bdf676a3488844e16f772a6409192bdcfd88885b85112bdf6950e17e881c4437a3493385de4447eb84992bdf675aa47b81c2917da1e3b1c2132fb42d0f44cca8a8937a8eb090fd89bdcaf04d9e47610e4695e3b7d9da53a55f21117d9f285cb4af0f93a91a06f7cbf5224cbdceb54844df27aa648728c3f616769f353728910f748c2cfd4551d02cd0def11234e1070c750b999d719021dc3091231124c993f64a7689342e2a90beddf3710b3de5a8790f819da222f7484791bced0fb76a2237848c2cfe870917ba228484265f337da4dde0f57d97444e6aed091899de84889b961e2e9da818ed3d435be5f699070be6267d9de2129904a712348790f72a32779f6917ba4cee09b378ecef0f777a0687beced03bccef93b4e17da1c3883ee06779bced30a352a1ee771338891343df29107dc95ee3dc47e1ef9494ef72a6442dde04abbc8afd454ce578657b8309f49972a355329 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Offset 57 0xc500020040000 0x20018160a99e90a00001 :=
  check 9 10 15 0x1f43f52238a4c3e4d63dd4643a544fc44e3af901d4872d8992afd7080d29328cea488fa90c444463a4464af97baa42a6263b43b51a1f48d21d33132987bc44f951b943dcb62426f21c08d9fc54ed7dc8ca611a5b0f9444b28748d460349fe12a34bca51bcfd1097691d889f2f7084a6471438fe299b40ff117b946a949bbc3edee7e88ac4c24e664cbed2d7c888bdc3ee06fd454a30af7dbb52a226f911afb42d031f40914cc464a24a937ebdd52222fd4247908d24c5421c7952a2a51c640f77da4cfa033ccd2691438f72503ee12932e87dc0c1c63288a4dee3c9dc146a530a06769f69503ea8c953dd1a22afb3f426622f749aa5de226f93bd0b3dc206871ec46218539da8d518fd43c929daf749d7c4ac494b3038783c9f513424f9439041db137b9faaf08738843dee9340d0b1acee468859dc1267787be48d54a65cb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Offset 75 0x4000314000800 0x60582a67a421 :=
  check 9 9 18 0x7c886cbdeea9274266a22644ab84ef4e92204ccbe1aa9244fd048c953aed7b886d5c1c52a1094c91c71215def7439cc3dd2213b0f5490a0a970c3df23d99c15241898f94a81b66ef92547cbbc777581dcef399531107b4a9deed7b9fc0f93fa5412a7f2a476338c6e11de1e0ed3fa541de22a91da1532986a1288bbdee6f0122f732ccceb33835be475aa48510d549def7398e120ef744ceb3fa343b422b1b3f94a7cbacc64a4a5444f93d6061e410d3c98d0a35926eb095309267f46a7c031c850e732352a23448a549d024ccb0d4dc86a74912352a24293037a661a7e9cc6316d52e18787c9cc9d21a1ed3a7a9224682265b46c35527c93ee1818245f3350ed43511329329527c4ec6424d3e8d0914c90a10a6b4693ea975a9c10d2a51a4493e4e9dca62641fce1328f29505346a7c04696c66771fcca45c42cfe2551b0d70aa646a1808d9ca661a7721a3f4f2328ea9501961a99234ee08d869ddd65393a7caa62603d62e7c9bd12238fe950e17c8f21bc21a65aab847106f859e47f4a821ae14a9947f3e55299054974ee0ed37a6b315047e88b9be1a7ca1ee14a9ee8d1ece6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Offset 75 0x314000800 0x460582a67a421 :=
  check 9 9 19 0x379cd234cc7f839a45ca8692a992943e61a13a99295ea7e8136734ca447b275caa71ea0859cd32f53dd2a10b7a9cd297cabc0ea6f4a93a1eb0b1ec6f4c94ab31030fe1498da8e060b20e317338be3fa8c9b7fc55de1fc8dc0dca1398bca4778a4c541c62a9551bfdda75826d5f0b45cef02a7412c9f4ed2068a8ae3f9c29551bfdea0f5759ca0a372a15da4c81472794bd4eb0eb93a5e89bb4c3310f243849d2af55784a62eef3acf54c4ff081cd5eaa71157789b4a9154fbb5467112a2a54e1da955790e4d8ff1feed4cc153037f9daa751b861a0ed57c343dd2622b0d194871fcff093c35da75a367ea066351bbc1ee731fceb08d9cdee9b206a721d223aced129898e6f75793940c819cc071244b329386067aa9c137078da1a75bb546e5076c1ceb578d643886c5c8d88f9c4e1869faed5194e9f040e62e53bcff8b81272b7bccca73ac475de72d04c20729cdee75a4c7f049b962ea329d22a98c8e507b9dce60f733995ca75a4495032b852a35872c5d33398737b9d6a903fcf2770737bb95229b1fe226215f275a0686965ca4a810d7e9fe65899ac34a5421b030ae6b24e264ab94214d6eb54a9c7f03bc35ea1c2a929d157c92221af53c9fa073389dc0e73398aa4917b8385fa7c9ea6323e11799b84de9a9ee734aabe1e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Offset 78 0x62800805 0xc0a054cf580 :=
  check 8 8 20 0x77b851d3b43dced83a323c8425db07464e5578be8307bc14fa84815e122bca383d2c23353a5bdcef215da7f07f0e28b4247d0859761e57ba4e182884c640753ec0c964594f05084c9e0a53b85ca7783860eaf0839c416e1208b19224652548589a0e7f2be9641bdcef769ec15421e6795a3297906929470903dcae067d08c9ee068b2be0a1093f94645c15d2709de0f6af28c7f02d9ecfe77a15da8101fe1f057483ec74125939147b958fa2fc14ed7b9de93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Offset 78 0x62800804 0xc0a054cf581 :=
  check 9 8 20 0x85be40ef7ba1d1657bb4a9045c15ee1f426b137ba1654b75157ca0e7781fe57133bd07769c2951ee81a0a42cf757a94175d27b88b10545926f7384ef42d4a1227f0f7518f7829163dd131c5f270a1c21dee709de85a65ca0f924c8799a2c3fabc063429164f4395e49893038a1c93b094174a3b13414853fbddda4f477a4a4c9c2104910489fe26f71ed073852aed0ef3dce94151648a9652651161165d749c213545c1419c8b8abbc8288522e3ae952826b2522d0e22d4b0501fe16878287f254a522caee96e80cae182a32859ba8727c4d50e9915c1bb090fae143807f929950e42c752d3747d27cea4b53323074a1cfe19c818214eb3741e167f4660a5391601f60665439fdc20e98ea2d0b4c9526f06343840dde5707981a02e14593e48a95ca23f534bc097a8ce932c64ea3e90aef45c54c9e42a5f05028e82751b50527e3208cb95165793c7f45c19e33157090b07116065458c64293c6728d0e10a753f9def776c6c2bd2a458859b5d27c9c228c3fabd1929410ef91217bc15173bd07a293707bcde6b1347d2345d070caef8494a857687f0fe51a148b10f28d0aa902bcae421fe2650d0b8bc0c43c25709858f67f45c9f29c8b28e0ae9046d0a7f20bb407d82a8e4e0f9518fe85d16064140352894cfe2fa0233c24105a1904feed2949922d0a22c7d54bddba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Offset 80 0x58a00200 0x30281533d61 :=
  check 9 9 19 0x19d2aa73dd0b22dea07d7ebdc496161f429a8ce91e48b255ee085d25eefd495ea7394a041fd26092a7cd30324c2124b2329342cd2f7396427e8751270922c69028a4d163a849c8612f745ce27481e6076122c2830b0e6a722c823fa1525092cad4120c484e6819070b464fd848a0904a33e81ee065b20d16f7216424fe41892a2f0b8d94e4583f4833d4a50b4961e51ba50305051c0dca748f510d389eaa081c652839a9221dc7107141cd49100e5eb494d50d20a04e6f785a640ccea1033720b19848206372b1213d946498d31311b44ec295c34868750e6812446924c8589a367f4241353fc4e963989489aa462697d2c833d80db0534ce51322c914980f52f906527340c65ee8bbb448820dd27ac3c0813ea8cc6f740c9f93876c14f540c21e5227305185030cb1d45840a1c932829120caf22ddaf78c8092c16368142a4ee93d4102f54ea37030814889921e9d42a0601966a72bd5329d20467418245324f1f50ef727e16122e942c21e617ba17290c203c8ce962b4595e42a1642d231b27c42d229d0ee21407792a15d27bc2cce2d8ae5393e818889847d27d4645a05faa50429171d07342c053210345946429231b2754a0af4ca2f1342c85842cee45c5d4afd7489099405592a4c9d94a04244ee087ca4ca774590a3ea9487839a148b103a08fae58e8204cb591f4694c44aea31d42e1a80a65ee08509594a2c7f8784761e8b494917b9940e6512e84aabd0f40cde9a926117a08e28b2147d029cbb4539a44ca9908b2d90f24a9106b879fa8b2645864a45bdc9989989a3e81a8cca0a386d154114645a1e7bc852542a05f2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Offset 80 0x18a00200 0x302c1533d61 :=
  check 9 9 18 0xa70e9728204e657c252d7a92699007b20a060687bd4a607ac3d1b859fa817487f1ee933e89f0717ba4d232047d0fe1641ca150228bd410f39c2cfd49c7f010f3bd062e73858fe5340ba6122a673087a05d27a9c20e2e50aee1819ec9f53c143a61a72a3a40c1ef5339a05161024fccc0732bccce244c1c4ce2ee9484084914e6811d29399bddda3a410b39bf503949ea81023a71244eee57ba060205ee5fa0a6b0b7aa661e0853e9e4ed0f7769c4044b948b1f43606839ea76b852122c465ee909c274a1221a7d384e99391643c49dd27b841dee7a8e4fb0b3b4e60339edea7d3f48b81a060a831291164e90a45e16e97e81333185a32777a837a2c1ea993ba75ca028c82fd459e4ed047666ef7ea168b876c44e10451a5160d64f76a1649a465265216028d172981a4eef3a4f77e88fa8c4fabdda810e97e823af73bc9e8bbf4474e119c0c8145832c1c09efd99bdcf576a169d040a2dfa42c40826e6557c5e168ebf501749ca7a88ea2c3eb941cb0b47472f50e54c916245fa40ba53b0f418810819a4aa8b08b34912af116103459daf7216e93d4e1328f71fa0af0370a2d3a0e1519ee7d1bc21ef53a4ed3dc7aaf22d02831fa3f5168090122d19224a70fa9d7284ec2c630854ea05017a8274ce850fd4a93e4ea16af28c8b74844889c5d03045a56364ea25fa8ccf501093c1d034ebd5c27982a94a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Offset 78 0x62800041 0xc0a054cfd80 :=
  check 6 7 10 0x879ba22ea5475d24a9c2fd07d3a8811cadd4c94a46bdc0fa9926a8123446b861a046cd4e6f77e92afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Offset 78 0x1062800001 0xc0a054cfdc0 :=
  check 8 9 16 0x7b9d4e113e14b337ba4275bb424ea57492a7bc3c4f8eb1c2ed114e9448ea3e884893c25d2869147689b7492a7d465030514e769327a8224a23304099d124d94e70874c5ca738a8e720389b4ed226267b27c9b074c3e2e7ba0e4e102e9435073d441512ed26a9928ce68d1363f9060ea4f09eed43ce13d8769b4f74681467d29e0ae93dc3849b27883c964eed40a8429d1a21af73a53210989bf4a13de0a0917ec5ca71f54add14e0a739d0dfa84a460734ca1253974957a81327397bd505082942813e932e94861614c233094348d2e838c648cbb47d82c8d1f758415022870b4c8a6769cc10527a04fa76a0dee132468cc1c51a5287d408ee5b03ea04991f8993b9cc42cee4c94e2051a5082ec14810817ba64a7389ee2697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Offset 78 0x62800001 0xc1a054cfdc0 :=
  check 9 10 16 0x4141f70b4d482991d48d0fb4b87da5cea0732ebece91e51a4d41e48d97bd4e93dceb4c9c4418f63c91ae10e248c41646a11e5463b81ed4e43c7da9dea391d28d398fd20ae93ac1c49a2770f74946759f41c2f53d9428c8a3469d2ed4188287dbd54e3b932709cc385f61f6ed1f5053acf608bc9cfb051e4e1466168303a506ed938a3539f639a3446666769f63d829ce27b42c8d8981f67a4dd4c414fa4c9dce63a41ee4f3e9db051e51941a5e1a811461d6a35090507ea0e2e91bedc21fa790f2e125c91285da29c3edc2749da3f54e4d9cc1f75342c3ee16538d287c34e69703b49e6782a8420afd04f8bbb4e93dea64d87db84fd26e1a0e190a2efb3a422f057a9ee7d85a0d02951236e8dd769c27e91a415d6859f614c16e46dd1e4ee3d8434fb053f4e10486465345dea08ccce2e81385db070a0c5e0aeb017e2f4b1e8814a8ba3c8814140f32120632ed09cc866e3b62e4ab849efb41826486f53a41c506eb089918ee82891c14414e285c841db199092b3f1ea272e190a4a91a173741bed2e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Offset 78 0x62800010 0xc0a054cfd81 :=
  check 9 9 18 0xa90613b8630f76ea8ca71dcf2379429507aa8cb2318eb4f95214cee8d03a4a6dd0e9469f4a7254a1998c651890bdd1743cfb3c8de8b0185ef058c9c208da9bac454c6f53b4fb21efd06ed4e0e759f7298b92e0c68b28c18c83939c27d917210a335828dd6633f4fb45a1603f6830f1f91a85c544f41c5c3ad153194603b5baf741cf53cc9c76b850b90879099219dc454c68b0e17d9ba49cd20e61646a0ca38bca52a122fd3ed1112b3e91697063459113e84a91a458cc63264ef29549940f2a1319c232946a5850cc651a34e13f4fb8b8386466b1da10587d0d168383095cee631276e87d469c27ea8d2a049318eb51c143082995cfa4486314cee8d03b4f249319f6a14f83f4ee651f6749ee08ec5dd289c3cfb385fa8d09298dee809f6918a60faf73ed16dd54c6c1527d4b8ee3b5424a89f1177d9aca991a860a172a5c11d4e6b89829c309bc6582a5406189a9cde8d2a4a114e50a2cc60d682bec4f88b36813ee17da5ceb76c843783d61ee9469c21d6709ac21efd70a5406f9bc3dfa82ba67220b0b9383f5169f18ce11bceb1149f1703d47e8ca35d211a4a9bc48e0a509f48cbb6723a450a027490f7a9f45060eed939164044650583a7cf707a9f68299a330b2783d61687d048cbb4e122d2ee5418fd1074fbb40838cbb60e405ea7b9fa45a340b717394ce033c5d1a7d418f211a6145c154681 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Offset 78 0x62800000 0xc0a054cfd91 :=
  check 9 8 19 0x27cf91f2ed02e9468b7c82ebed3e8d08b28e560f28b4c8de4fa540a375c14fb4688a855749f67b9c28d0632362eed4a87b9db251c4146eb84a2685a640df19051a2c72e93b60a226613b5ee8d7299420f153ed1a3ac22a537da0eed4f8f701bcea6395895d0dd603762e6328e568d74c14993843860e899eeed3ed2b1b0318de4f075a9c833ec9e5d0859049e4b9f48d4a803cd2e0ee14649e4688d93c5c11a3da592ef9485da11983a0d0f424e910b7ca33394042330741482226ed265ee74a0253c9c3780eb9bc249a83085cde728ca46709bc9944ca736857616f91d21d3274194691a263884060e719c84dce4e99ec14fa06336c25452547d10583a4a8ca6c18ea6e17693c20b0b1c6264d8216f9849b40e25b4d9f5067092a9772a044c66a86a0222b1d4d5d270842e0ee104cdc30b1a4ee990e139a26459d6349bc7d839be4fb7b9d691a5c838175f67348dc28d21a06f449167370845cdc7db852e07cc3d17224de73469d2fd2852a02026b3ea6626919941f626811d208b9bc45ee8081dd32f73f4f929e260813b9f5193a495859cc928929f502709d24aa84475fa7c81de66809425310d3e942630fa80912737b83e61f3108fbf4e6e148ca14a84761f1742c3988c9cc22d4244c766e86bdd0174a35ca21af9050c4e5286886a2b317da0e7e9221cc107a2ca4c2f9434fd4a83f9163b94c0fd8dd04de2e98c116779a8ba4352a737b84d61b17050cd4e589a1af743dd28d1514c48d7d87104590e6689a547f1f48d1413291a3ec75ee1138ba466511339b94f7808f71533fc4d17045ccd2b0d11a3684acc4ba37896737ca65baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Offset 85 0xc40b08 0x18140b9041 :=
  check 8 9 16 0x3fcfa84a3c771ec20e167fa1a9b099c0cde24a65849fe9703ec2511246520cb09479028d88f08141883479fe911e4478188de8f56902978a842905091f40faad40c83429328f12599a369b07fcc66684a2a28a5e9786bec1df3107f429f43ecca9b86821d1a9b56a0a26c26d320ae9b7d861828ce8320a2646126cfb1f61a8d4abac24a9756b944140fb193acca7292a24a8182a6c8f418185064d92b25216ef087c34c277bfc0774da1e3b3289a479131237fab47720cea107053bd0b094bba41032510ead1cd2226424b0574a0446ab52e0a440cfa7d8e68d25c41ba420e6194be410691929d3052652ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Offset 85 0x20c40908 0x18140b9241 :=
  check 7 8 14 0x1368395a70c347cb9c20e4e4683861aff444eb4d95abf021b0b81c8cf93bcc22b43aa54a373881a5c9b095868da4d9ea0c703569857f252060e756a1d4a2b43fcdabf415361d2a5125819377fa1a77ab48f4b9bc070c35463b9f2ad4687f3848d47a0a07acb57f271950b41486a628d3bd2b17097708ff073859de3f91ae74a9ea99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Offset 85 0xc40908 0x18340b9241 :=
  check 9 9 18 0x40dd6811dce104b536fb70c3407f879049b4183ee6265468479f411a837c8ca3ea643fbec9b5f897748237173fceb3292e88cc4469f5de1070d048c8d112048d9ebec216fb1864a46b9ce982a54041b853532c3423d367d1d4ee1fe7f09a8f1dcaf1368587f42e0e91c344960a45e1a1370d4c8fa083c8e16a8c348f7da0c10d879ff33968abc348f3fdf697022f2383d14e60ff2d1f51e0734dcb5fe1359998485936fb09b1fd063d90a991f61abf4a9def5070ca6060e18ac0cfa4d9d27a83ed1a01e51b29299fe408cf1939c853e9eb157788dbec81820cfe8d1f5f6ef3fc03fbad1a4dcf5f705083995fef53a52aa5089a3c9b7d843e929b23dea070a3dea052a1e4a65739dcff3ae06048beccb25037a1c79234ca244ee36b9c42444ceafb215c283a0646a3c9281e48d216667598d1387889a357e384215c2972349b7d9470d3fdf210d379465298c9481bd1b3386875244206759a9dd1e889fe97236084994fa634d87cca52e242f944444df284a2277478194c6911229b029643293fcca970fa488f2099954a6f945d1146cee8f8a81ff132b9f509031a15c29723446cde11b3791e654548abfe669b86bec0ca7f48837a452e1fc978ab9dde0737aafc8d07f91f331fe3991ebf7a9d6469de739847c846cc6ef8a9fe39a1a7a8770e68d1fd360ff2bbbc3d4febf0e68d4780a5a1ca62a86994f50ea8f3fc6b4bbed2aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Offset 85 0xc40904 0x18140b9049 :=
  check 9 8 18 0x9ab9c4490f5cc151507ec6506a510f15a2060afb020536fb82bad1a7ac340837d841a85cf05468205ce749ea6507dbd66e73a1694a84107419951b7383e9fb437ac5d4a8b086c060a1f68995c11b2f388f30d569eaf908598e8617407996c2df2fb48c3ca64934dce60fb41be41272742cf2998681730530a040cb2b459ea7ea95d22648ba4b0f1ea0453f99e1a97beca11f286824d1a3f9150b20e2e1268d10d469269b7dc15d614a08352c2df680c54f925a1742030b468ea7308d95a4c40616838b84062e8d29493458650818ba3411d1a9320df70502366a65399267d80ce81839f48b1cd3541839c1df2fd73a542170d8384366729042cca8b5292afd495094061e04da04ad224954361e89bf51d4b90b0435070b1aa6c9302e99616a51e425e161029726e1237a1a8da240f2a545a560a21a84c0425283849f224b512549b86c3c08374a05014d94a48820d36814050d44824cf241c5d2b05024d2b05404415264ac350946820643254050d11a40a5493026e83468de6591a22489261272f40c1536fb75839bed013a4971163e80df3732a2d4a46922830fd4c92e890634892ead2021053cc6c8125c6531841d1705404fd3ec42e0a7d9fa8141923123469fafb1fa829d240a030b1253ee0a4d5fb1b39a55cebd09b408ea3e94a1268908121a958b94a20e9b295168382809b4aa5f3780c8c1be1a1d71940536528272618bc052b054687ea64f91322542f66f0120a4aa26fd3d49932820d17053e5030b4b81be02990458e51b055089517a42dfa06f509073725e0a8399441d2a1073a91a9585a467306b7e849a260a7c8839f4994aa05cee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Offset 85 0xc40b02 0x18140b904d :=
  check 8 8 18 0x99ba4f9047c54f22473708791a130d759fa06f47c6493729f28d226466067c9fe21b0f42c9191d037c3cc6fd4d5131f49b99842cca8c9d4858492aff7493344c74a26ff21621a794bc9599a86434ff89994434f20eb114d4ff8992a8f0e9859fa84a227f888a3cff89c650377a5c1ccd203a9a62a469cc1ff3346c34f20b2754a81cd1a4298ca54d886a5513294ff042cf31594913849fa4b5254a50d7ca224102eca6b25284ad35ff334b90d10d91a229b75bec18d221173fa542125d778fb4aa5cca12a6348c0cafd37a0e84a1e36e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Offset 85 0x20c40902 0x18140b924d :=
  check 8 8 16 0x23c4ab9c25cf244824cbf311f52541cd24aafd1907abfd424a8d208734995ce089a3cf6533fc87093819ce6f2557ef924a24a7b3f4f9329262827d7f91e0fa9746c93738930499f489444f643c4c8bbe4f509743a2e37805f31cce6269504f93d50d49bfd7ee10092fd3ea1c9503a536ef85a06a18d82174991d047481e4c7414b83fc84e94d926a17fa9417f0d465134991e0637fc55194350b40c1c526509f2bf3bcde2072305193cbf8abfc931dc232fd2b83bd47157fa26a543424dce2fe0618dfe1038c93c7777a27290637f9ce77a3281a26e13e850bbd03070c4d7e77bf42abe47fcc50711e1415fccd13295fa85a0f19028cc7333e8ff3bdc24ac362e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Offset 85 0xc40902 0x18340b924d :=
  check 9 9 18 0x2fe128d03591a978989a91b1346d7e4cdea08589a35f6e13a42e5ce5f82fdfef5384e7498495eabf3ece147899846c34a57da33134848708cafd1ef505fa351e4994252bac5c811a5b35ae52e50926122935fb9cef0300de8781b9e4a839f649812f2f84a2f0f11abf0e2fb8685fc3443d0e24df65197e8bbd5fe26c22eff7aa84226e140d1e86896a3c1bdc2938b9d6bf09132b9c1432547838afd132852648936fb3682352e651fc2fd0e46b849308d7d884b848d45cf51bd033f57e3c90e8f0bf9a889a3444d1afb4b4bf709eb0d3bbe444d1e328f21724f8c83298d421fb4328dce28407c9e62a593f477385f68f0a30fa7b3ec6f08accd2b96a327d98dfe0fa7b1bd1e3ba5cea0e931a844cd429b39ca301d33731c2e2a7e8a3484fb44d113f40bb3328e42633a5fe0b27906f8a9f519214775c9ce975290d07cc367a529e4fd0fa07fccd0346c6f358483fe13337c846dff1939cf97e87fc661aa314a0fb86a5cba07ccf62a633c9dd1aef03fa95fa3bc1df3573bf4f94682e51afd3e47fbd57e1d41dc28ccae77e8977aa947781fcaae77ea34e930811ef53fbe4172e75f8968ca377c8c23c9d40ff39936291c43fd370d779fa499d68d019e17154452e18d3625dce499d60f29b7aa95f695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Offset 82 0x6204c01 0xc0a05c8278 :=
  check 8 8 13 0x7ea0a4f1258788d11b0525c46bec46bf5c28b046885984fe3b906eb829fa1f43ecfd2360a9348dce95041bed1a9288ba34465f692c144952e12afb419020879964b594150e3ebf5ce2341068146c148988b829297d9ce98bf5c3030c644df6378a68c810a7d31a850307934bed163a42565a2666340d1a8b22614d1385a2280a067d10b2352a90a26fb4b84aa2c44cfe4a8ee8d39c81a3289888a55137da5dfaef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Offset 82 0x200006204801 0xc0a05c8678 :=
  check 8 7 16 0x1130fe23e671bc6b4b916ef1ca5e9f701091b9546f503faf4ef4bba4266f526a0210ba4a5d7a1f40e93ec8e8280916971d3057281d2534bccc0fe7d4ba8dde9b026deb414165a5e823bbc42cfe24d36519def5394f2045cb5ea729d2146f526cfa7dd04899d27a9170b4b899c5440646e54151a95023b212f98d0726d0b4051608b9a87d3f98c9aa4d034a821f1d90a2dd21217a98d03778234de63089a3495a89df1753c99031c8d133f81eb2340c774126513859de97096c850546cc681a2c0be6d1f4953f833a551a9308d9bc0da6f22c77213bcf28280fb1d37c8dd246a6dcaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Offset 64 0x188120040001 0x8302817219e00000 :=
  check 7 7 16 0xe70a377a34758e18191690c14bd3f42f4fd779d69b1de14670bbdce75877a5c23f3d4585ebed36899acfd083a0dca759ce5ea1c11ae539e061de9720dfa75a8e327d091379070fd7288fc150f20b19485255e9df0b45a4617b0b41c0fd94a0d7b0f045a0c6f5ec15234d83be16831fae748d0f3eba43ec795e91a07d9ec55de7e840d4641c5412532a8ec281bf505738739f5ca0977ed05d295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Offset 64 0x188120040000 0x8302817219e00001 :=
  check 9 8 19 0xce45a0c22cf2227157d9fa43a0e81c643c8458396168b5ea42779a41fae58c9f49141ba4414fb3f94620f0f3ecef3949b4184dbf4e54151a9501f5171926c1dd2a90a26fb40ddea11438b815e1e6325b0b509fa3e9360fd41c5dce7483f5ce3ec1f6fd4587dbf4ff1748dea7491b4309721c8b829fb2f0eb829fa7aa8d2a13d1f5f74138501050e5a9585bd4e94bca31463a49528dce9aa5efd7784952f014649b1f610f051253fa0d2f80bac4b4fa0ff4314c4a9167dc1422d2a8cbf506e71013ea0a42c45c1513485254652340506e95e84acbd36881a42952f5f6a0bacfd01e5169092a96c2c0a146a5686fb8a8287374abec40cd7197ebbc8c8837ea0a09722e0a879a4951f4795eba6526520a1f67917a8183cb851651932e70de8d3e83ec66319fc39e0e4da0a8d4a8ef0f21de4126cde3e9ca8b08b255d27d9de899fd420e546c04217150fd24b95038c822f498abbdf65ea1e74881c641de798ca2c9923525739f4123838ccfe51839d0583b94ef1dd1a951d244dde09945e030b39cef44dca11b03202e93ec218c6ef014e87371be16839ce20a6f81b951609980b9474bbcfb4da84ae3f410f0348505459465e885c0c51c14bd0fb81bf52ae7095829ce508fae911a4d503459461f7334d88bbed0342ce728d2a26d7a08ccbd1322a6efb10345946e77ebbccb1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Offset 82 0x6204800 0xc0a05c8279 :=
  check 9 8 20 0x7b1729eb9cf93a4fb2e839cfefb184f93a4ea26c4aa3c848834aae4254fe20641a2cf94892612b173ed72e746822cda9906f3681f2934ca0a6d4aa3c7d04cc2d16478e23f9367785fa64fa117351260bf2e9ed168b9f6f91f410f499b66a77a652aff7a845c0444e6a99075a6d1b05080c5c9ca2c9b8290540d0146891c05034cc6c4989686d8ea0a07181afd053792a3114cea0da951e5320809b513184aabf2551a8f0da09b499b4957c844e2f1d01b5d29399a2e82cd47d24212f2374a264ac2cef3a827c4c24e42899de7920649a5532117829541267f2aa549b2021b46f49845c74fa22c1b48ba4c7449be50540536bf46bfdcaa11197082328939cf926ddefd08cc5d353e5ce1d61851283c5cf9829de814682fc8123e327a8499148f50c5c2243d63aa127a6408986afce607340c65011a408380cdcca0d30138afc8f10540935399c23491e890caa129841c040d3013851d919ce890652aa85328d0633a840a5c0fd978f6598c8fe4dafc7988877b9cff0f61edfebf3d5c21ea1ff1377a027ea064f1de103257e8fe80b9d32252812530326ceb3bce10206c3515fa468c9d67789197eff3ad360ff8b93e3a17eff1232fdfe9b40dc30d4051a048e93417f92680a341371d7f8ca99509f5ca123050494ea49afc81235fae73bca117e25b071ee0af521a1f2733fd7e5091e0829ccc677bd439df282bf4ea041c95d6779541948925dcefd40877c34155313e5cefd26d1a610e55f9ce1ce222e55f9063d408ea1297fd24266ff729df0d17e41dcefd4051a7a9f44d602137014a5ca0faff0ff2365a3eb954208133ccc7f40c7592380a22819037788fc6d1141d037eb95ce125a2be52340c7d05d32bf429b233e61a0fafd7f8f6f55fa652aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Offset 85 0x100c40c20 0x18140b9141 :=
  check 9 8 20 0x11651c1492858c740734ed2c39ae503252153184820d026d0929ed029493b19097c66168da46b92560a08d38c9c11a7193a168f039a54ba368eab980823d0a51c241728892b4348cc624a4092a7151c16569f13e0f720ac52a4495a02548ea49335340a22a323c19d06b14742231f4d48f4c90211e812560a0e6b11a48331a7e4e1051da8c079418fc8f1eca32aa7c18d3eb18c827cc75304f4c89b93c19c85a6a22b12752a2224096d2347d2713d3e83026672834cc728b8584fae44ac14ad4741ccc2368615684f8e57244cd4589055190e039ab9cc20c9ea346d3e3bc8c4488b4e9620bef74152a6f109415464f83b9cc8f5c9620ce831ec4d60aa34aa051b0d08d4e8468ea9d08892562951dd1e0414da7192a1a7aa043aa34872548c886ac475938e246a3d3e3d447c3411a85c349e991253880f539d5e9e8f8fe1a1026d2342ae812347f0d5c84ecab19474632350b49d1e9f048e329392b578285309f2a9cd02039d5e32989c50d589320b91c9b49f2051a9d41882ae49d1c4f501950f0b4c8409c4414e28d4e94c0e3054453e4093202e4da86c95331cd3e168f4582361a4f23c4351a951054a8f21328312b91a35194461a45846a0a959c4ad254754e8234e25692b3512d1e9f09ac9612213193d49549420ce24492a45a760a88812a8d94a6a92c8c94a33054461a8151c0c0654790d3d9ee7a89b93146c35113d506b14a887509162b4204b19391b0d086c8e230126a204b186a7a508254aa8d2848f80c144a84a9261a4081c506468fce645888b9c58cfc444e72747c0d3e0e28d13740906468818988d95c8f2048b286724d42067a4051a86c4c9f4b48ec6ce70503aa3c954f89e9750286823b29204e319414a6c350146c0cf53dd46e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Offset 85 0x100c40c00 0x18140b9161 :=
  check 9 8 18 0x3ec24725408ba4688d3e51627c7b3e449df2919ee7f0aa174fe1fcfa3c8ca3da341064f328fe9b4ca8c217377b849e068323c9b37847a0c9b1ecfa3e424ef940d0b48d1a23cfe830da9b4c839a340ac7b398da9b7dac408991c266a06584a1c9f0814692a3fa0c1cd2a7ca6d62207091f325264234e69f1949522d469d1f23e4436068b5188b09b849f651916f9509720e3193a51b10339ae4a10e6fb103519728b4f8a128c42cba46883519365ca2c2267b50886a3d6207348cf536fb4a839c244da54e94344a823647094f826a758194d06b928441844c0c22a7e124aa8c234469cc9f5c9462e40969f2064a4a9c4419728d81a2d3b050f940d1607f4aa2d323a93e3d847c0d0d049e1a551fd3204dc35331f40df222e0a9504fc247d4092a459320415f3272aa049f22c1068127e4a26b1d3e516849c6069d5187c8464e28306f399069b1fd3a47a0442d063881d309389cd3a9f020e064f9ce664c9f64da1e2074f21efb7c847cb49d1f50d858276872182a5562f51f22027ca6d1a3a841536f722d018d822e0a819bc754782470d41a227a90e3d50d4f92201be53377bc35373358844ce6408204e3137c9ea3e48d47511819f408d86d763e4088104a907298f9ce8ea346323e068b51b9410d40e6a46916121fc6303ebe4c672ac4872351e3a40e335469624790a88c24f923246bed3e2840e6f9318ee36a3c95088c65f684a7cf607d3aa3d0d1ec524fae5011a458ecd5253d6129f25546ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Offset 81 0x100c408201 0x18140b95410 :=
  check 9 8 17 0x56a24811053d83dc3502952c4a50a8a260a888415123e91e4cd4e1a04ec35113d4ae81040c8e1a994a8102597aa0283091a0a8323ce63c8f69512aad4f873a04888571ed3739d1140a54c7271ea80881a745d404e58282530391c35011037aa5658883058bd6a28148c8986a5280c164e04a607094ec94954044f8254ae8495e3dd4c57a7d0210384a050558c34ad9a9c442497bd4894e91e0f52ea1c2250e1eb4953858bd50541a748f8181654f054a48f1f44ad4e4d5063e9ec2073ba6a529aa0a84ac61a08138c5c38c0c834582ca1a29b0d4093a3a82760a8108ec0dea848812761ab14a4e283047c24eaad4f857623010819e94a86c1423d4a3a882c347d40a23033ddcb1920226b0108c9c66aad4f9024a825492890389250245c65018282b53e712545684a9064f4fc8c24671819128ba269b92a7b84d492951c4b182a061a26a7108158c349511982a6a44c0423b29204452963256a022475f86c0cf772a34275ea11b3580a2605540cd44ca3469008141cfcce8194e4fa6ac49f8683d4e70914d4684193ca75893f0d8b893bdc73424266471b11f41841831c8cfa8723c9958c3622ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Offset 81 0x100c408001 0x18140b95610 :=
  check 9 10 17 0x113193ab94086c8c8b278b84dbe54e52a5448c1d64681475622c44081d6468127d62f54e8409f51d72858bbce50b1779ca7d27c8089f81a2d4a074a25cb1709b408ea6104349e7f8ba2d0929c1d31708725c0c224f67c84b154e24da9d024593e9d82a0c04fa249b4ec247d26406b4da6a81cc5323ea561a5284a606989d24dc34f7035d35330172823e1280a7c9d081cd51d848fa45c3491810e83949f51723e067ba02e58c8184c737246163234093e831192e8435275b20d3e13586d44e9465028909ace512155d252a7a95044cd62e38841ba4408818ca069ea253e7cc241518babc434c29b9b90341a2e0a8d024e6f257c89904e90f372e92647be5ea07f32a2c8f1069d1d413a7b5387b4195e15f1746a560a20b2307525a3d1b72a848188dc2410e3aa3c3aa564a4fbe55a143090898b8849c53e3291650c6501022d06658c93ea50a744942041c0d4e710e29f033cfce28b8ca740c31709d92a2ca73290144a560a09aa351d8cc5ca720a11a9929c7d3991f0101168d80cde3e29d1d2648d45c53ab626f90fa4688c91b1747845d1b194c4954f4b194c0dcae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Offset 77 0x100c4080001 0x18140b954110 :=
  check 9 8 19 0x2b44054a56b949522d0d1ea21a937ca2294a3aa7129869ee84a224f82467d19bd5620f540c2c6527501528205cb430e540be51d0b17b8f95e94b290e95e9167ca4e9d05ec8ca655d623d95f0d87a0c09aa266274af6127281cd3211b7b9955ebd2960227a749cc84ab4af17a23674c9dde4aac61a10207d91bbd5a57c34a54044ce520ef3ca94af27e1645a02e58c9f211d3e5ef41435010937c85895b355e93b0987a340e72342cc21068b24d1a2f4908e911d91926418fe6f2157a4fc941d33940495318f2215068b5281bd02950818d8246a325918a6498435126510f3da049141af479232748204c73920d16236e9466128d578bd11a5ec256209540922589132702048927d4d2b2c57a4ac8c93081428a52546f14e4610b0d4984fc9d2310d7ca54e67909f429021cd7a3693a9fa1a49844cdd21395294361e2869f0694294a408e9588734f93abd91a0d4f051113d888d7442824cd6f948e128787c9de41032a54c239ca48188c957a011a9539c6e7a90af446d2ab117a0ff391cd2a3291f2913e3d92646d5e0ca45485620b1329a49556929091d55624f9cc8b0f6855ec442155a5e849cad294a895a556292be61a435192944e61a106b12bc932149d87a4a56be5ea4ad2308d9cd0249a544acf69d0409275746e1a7c846a1b233e4934aabc2761a1032318c1cc7b199bc43646832352a4fac42226546d2a09ca547a479024590a6d27642a5053d46468d8274e723215114a827a04852449f01e99482489064f94a9592811aaf9194a6503d9950b1b80827e8b23495293dc27e228da4a8586af60afb020a4f46b94ca39427526f95683960b27085bd5de6506385818d3e729060a80872c15d243a3d4aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Offset 73 0x100c40800001 0x18140b9541110 :=
  check 9 9 19 0x9950a3d0d414bd1ce73042a75722e55e5282f54e81274b90bd274f621495275f25292507aa3cc31748d3f054182064aa74af5c8955294f051122526d5394ae5044d1f2529df28897252ab5cf351ea254e52f40f53d9e4672a9f281539725684357a3d5069f1bc17ae93d5064a9724fa941ed2a4894a0e687a14892541ece6bd294f211d529ea8f2f50608f728da852443ca548108939af4e25ca9e0a10637a548093e8183fa55724ea940d68f7c9caad738990829ce55368e74a9ea3193ea50757ca06ad0f77ca74207172eae5432710507d48a048f029d068940abca17281067581903458206513d91e2eb9d3f054e840c44e06a11ce3a7d9d55a14e088964a19c955ca094a860a749ea411ad3e6d1fc93a069d09d2429f22e0ab952c641cd2a4484ecd42069d3b8116122b4f90245c15721ca891f495074a5656728bd394228425d25f254c30544a04095a58f40818c8f65e9f22e0ab9579010e9254774787da549f22d7305074c4d424aa02e552884a07350ce953e4e509aaf503849ca246e911325646bd1ec17caa8990b1d869f2731138ca6e7392a7da3c1d31784ae55a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Offset 73 0x100c40804000 0x18140b9541111 :=
  check 8 9 18 0x44532bd03d4fb394898c2f48153846dce572e52208973c2ca14c88120ae52d50d2f49946c4c9f2365c8531058d9ea5ad0c29a36e716c6f31882a1f373ec0e29539ce92191b330a55088d4a9ea409726330a2c8b9174a96a2c422e0a9529dca0ba951bca518c7f2357a12ab516220ab14a94ee50459f7054a94ebd9482f54e891f4b12342263b194829629ca34bd33a561a0918bc64f52249f0b53b9ed4307aa44899b8ce3d442d2a58ad47d29e1b39041522658c89f7a97a8691253853a44898982d5eb0b1c519234890e2a705ac14fb4a94e48ce4ce0b29f3d93c1130b3d47d4a85aa7cf6614084499c3ecba4087dc34205224f92b1746c1442e0a88a128f827cba4692b054262e07b4f9124aa0419d2a8d86ad57283 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Offset 73 0x500c40800400 0x18140b9545111 :=
  check 8 8 15 0x48ac5ea4a5ca814447aa02a5020df28f7aa843e50a111909ec1e4aa892652a5888f081a4b0d8882564b137c9ed5a5281e61a8dc45174a49282b4ab0d88c0c08544c34f224a7b46e260de89404f92b47c842c4d173d932654a9cc274ca2270d44a0258a0d7afb22629a8dd4c25637015e858c35014180798dc357a731ea11eb144e1a84a0e2e0878da1b131e440a54b9048e36bd4a90243a7c8f07d9cc86c0ca59e92a8b2c423e872b93e588449a49f86a0e22b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Offset 56 0x2018810008000001 0x3828172a8a2220000 :=
  check 9 7 18 0x13f231749505893f4382a1a7a902fb08da7d3a4744660a9f2c48172892a3b43040a764a44c14e527d7ae70892560a232449ea1b4276525782d4c82b9d020e732a5486869829f680a257a20a1030d7aa556205ea169e413d4435628f274812b53eb51121cef90b51e52a4497250a3247c1423c812560a7c9ce7dc5e264f81130589ad444b9c8f3ec1f71ba1a4e9f3989aa1c2d562950b54a94244810d32ca486954e9725d02f53a95219bc276524140f53a432c4589cd6a328de81819ec2e60a7c93a40884cd51999854d6b3704ec660a7ca02e7090c1686739f2fb398275f34317a90b9cfb4648c82d5f71940a3aa384f90410509929124a922e79ac16068b0919f69f429164082ec0c24e4b03dcfe06939752382a7c6f07a90c732ea053a09d1ea8ca7cba45c143d93e11e9f1ee0a81040c6448e1a40bd53eb15a85a9751d0a128be43d53eb10f54f8f6739f23ea05ca1cc9d01560a9d9a9d27ca02531054e8d24393586a6272a026524611737809d208b4e8e75920535829f672a257a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Offset 56 0x2018810008000000 0x3828172a8a2220001 :=
  check 9 8 16 0x2050d4ac0d132244087aa052a4788511b5ea548f3c91220440a548f0a61ea9d05895dea95819bd13224f70506d8983948b0544cb18191e1731143488c0423d62f517213e794782fa048f1ed2a12a8144c14e6b52842f6424e9ca394bd27e021238693b0f2d5ea0f54e9ec448e94ea1a52a04224f65292250b9474af417b01274820ba85275ea9f82a0c3950e0b543a249d40813a894f8da5d044a746d2e9d23c8e6812c4f6528509ecb103d64b054e8675284e9ed6a810409ee0a07b81d0d6a2466d52a7c112815a9223e9422054ae5418b50830827b4ec14b109d8ea941753a0b147ad474a74f60f692a470512582bd40f68f5a94a5c93b0307b4e96b0d41a042d60a589020829650247ad4e73994a102f52e489050c14da2e502b5043a3cda909024ea95069f22203eca67a812960686821a8940ad51d066a5244a1829eae52a91719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Offset 65 0x100c4080000001 0x18140b954551100 :=
  check 8 9 19 0x20a9d07f4e92af5091d0e0a88ae4a123c40e0aa507b2daf43ee1a11e45d2a3ac15ea8c822617055c9420f70d1cd7a469844684ec754a20a9d5e90a729ea4142e4d674a951e8b21a11a73a54892757a509ea99105ab9054e90524682ac61a96810d269c4e63f5e89505898e0a7ba03271111f93a8b91e52bbe7a22207181c35622e4414f24e9630328410d3cae6064093c20481ac48d3882760b034348d5c9ceae3f13a04e9d66b053dd7250a027290239d0c2e51a43875588b98883dd7282c348d1c4872c50205b319b4812349d21cb152a3c7b8c95704357b05ab90e7316c1352ec14b67b9ecee1194269a5d4b50502c49a4bac9028f0ef398710e6b1294992047b81a744c87dd35235882c49f274652382c35eab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Offset 65 0x100c4080000000 0x18140b954551101 :=
  check 9 8 20 0xb9a1ad42556a488fe888f242bec3ed5a5e84a9dcad5ab9c5b086ab4852f5f62e5420ad2da740b69d82ae4e5205ce07ac161a4ea54ad08cac48742cb616dce56a3c2564a086a3c95276be2f82ae56b0311e5c8214f289082bed4a8f041686b527ae4c60beb92841f6b55c9ce509ec7385cbbd6a50814afb5acfce706b5a9c47982a3c8d81a2c0b993c34f54662e17b0502231b4aaf4b986bbd197d81178c945723ed2a429cb0520abd738fb2642566a091a6a458cc248b3ee0ab923c1df0945c712e66a21b171730947646435f67cab51a4042c61a05f8cac48d21c7738cd4f53ec42c442c4722ea0a024c8e3679494e74057a4341238698d7a40963053ec48d7a11b3caf62272bbd012367a042c6e46215f673af48f3b8216e597c8cfb7aa5438835cd51a4e8f24a89aa54818889996d2311a9586825f1985cd48cc5c7746c9e9278c8ee8b8f67dc0d2382ae440d0e8691e0ee87254b923e2240c4766a819df092470d254fb46ab56a73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Offset 81 0x100040c408001 0x19140b91410 :=
  check 9 8 19 0x1fb190fd465ca8294a5ac953d4841f64a0faa50833e91a52b95098ca428b01f52afd2d41c2e53e893205194687cc552545d3b5696ec22b495294a9856c951d93ad45329c0e2fd2d64a8aa3b3b359211de7094a7d04a99cea2d93e52bf51d45a3c2c2e53e87d2856a14d72a4a2d0e18bbf4117317e96a92cd52a0254f7257ca227782d6267b2c5ca65568fd226952843f4fa1fb314953d4a96a650fd3e9424aafc27cb6388fa3dab696056a0eb546a3270c5415a2d83a6a8cbf51d13146892c555a9ea3a7e8ad23632e59dca4106813e96a27c08c99e76813e93efd47505040c966a709deb529cb62327d0b529e0a890929c60a195fa709de950ad1c64a8ca7cf61431d09ec5e0a23a597ea13193bc4a423309258d305474f93887d0ea4990220d3e71255fb2545a7417ead8a844ad4ad8e93208d9ac541c48d3856b1d26429c8b2bbf5099f89fc542b63ae154543044d0ce18ea2ae58ba4e17f3504ea54712fd1d2bc14ad26ae5295150814a93a3e932568ad52852cf4bf4149993832a74a52b49547499056c74ea34932bf8bbf64a0a772a2b4926413b2582c9e2607d529632515a7291a529c34927e0a1458e33f4ea2a29dca5295e320a57e8fb25284891354790ead15a0fab508f9aab4a14a5238a856d053529dfa70823d623ec55293848d2d4fd72d242634b7ea2258a129977815ab570c745054a27a95465c31512a16a892863a8ca4ae51c22554aa3902103298b825652810954fa94bf92bf60f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Offset 81 0x100000c40c001 0x19540b91410 :=
  check 8 7 15 0xfa95495024fa3a88d549584fc953a4ac1446847c950d1e4734fab44151a1192ec147d23446ea684c350208186964ad2543c98c257054e842503058ca624aa02569c4404ad35a353eb5047a7cf993820d3a86c9d027f89d22ef9474e227441503192d9fa0b59da7c7d264fd358c64d40faf97fa3a5a90204b3ac7423b3f47e869ac141354fcfe0a50be53a710e20eaff435324993efd45bd43a9424080b5989d5ff1d0499f51695a3af9023d42758e95b35414e211d3a911409f4474ea1f50286ad4ad8c83ed2c8b2543e55a9f1194492a8888cc4636829d5fa4d4466827d4cc435191c469475011d81151238cd4d6b50ff3e92a49902329424f89ac6c476562866282bfc8138a2d1ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Offset 81 0x100000c408201 0x19540b95410 :=
  check 8 9 17 0x2053a468813ec64ad08cc24fa24a7182919234b1144469f509869c207d40c950d4a89d9c5010e28ca028f246829c295246ad4fbdc3fd6208f4ec84ff8284ea1b230494f6834ac9740a4705474a59389d0faa51234eac50d08f3fcfa8693a0e25d2760a52a063207d8ca4291974529028f04c8f64b4593e09582cfd028e96252a741ecfa103154ad1748d215381ee76812652a5895aff70bd40b198c752941696023e5675509131d2b66a1058f9630d4c53526b012b51a23a7521a3ea0411b2ca3cc6a5444ad056ca4e24490210e71252409f494ab51b414898fa363207323c47a94813e91b1912b82a542367123632ad11d479fef570b942b5ca04aa7d026b069b4810d58a06924ca1e7e7ba4f1b4ae4615ae511958c36220204fb5f8c9434b46cad15ae507d9590e4c9624e814f15484d34b4595af5435feef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Offset 81 0x100000c408001 0x19540b95610 :=
  check 9 8 18 0xad0589c5024fbd44cb942b5ea86a3a58902e10e50a53ebd501a5a1a4a95a0f57fd352544656ef0e54ca84425ee8a80811dd354a7d0998dc35de404273497fa524a61a8da027d095c7e1a8090e9972a342362a023613355694a929069f7b9fa29c07191cfc8f3eac4a50a74e8fae103ac5d3a9f0810713a8fa2eb853a0e40754e95e9ee152a2c2950297285ea07d3d93e45a7427516a54440d67d3f483528296527fcac0fa757f9ec9f56a1a9728441858a048b3ea022533356a121ff094cc8b869297ea35de2040817ea2ea6a543489023cb2e11d4a5204fa0e6932054e972840e3294591e8d89aa041c516294fa56ca51b8f9c28d72c649589f20d3a5292a2042133d40a248b43441822a34a722d1286a74435168ba54a570825dfe5d14f0d0baa547408ba3ce24b244a5458f622d429d7a853119509121c33d4352a2a7194a50d41a2c40a9dcb05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Offset 81 0x10000020c408001 0x1019140b91410 :=
  check 9 7 17 0x7ba842368724ce2ad2040e6bf4884f05fc669673449021fa65065398e93bcf6891397fa851a5286502b93d221cd263fafca11232d8a5afd1939cf68d5683fd5a46840a365627ce47329c5c23af78c9fa7f9427c9ce0e173be4ef3fcbf8a87cb9cbf39897bf4f73e4040d55c34b7cb9c1edee1225b4ac7b7cafc83474a192896bfd0d0b32b27e7b39c17eff2f9022055e16d1f4b123464bf9d85fbfc3f4f940a5283a59ce4f11d3e4932bc48c9e8d11d7ea027f9ee96738b9f486a0208fc344465a652049e7d09a9949e893dd2e0ff9a9f24f508495c2f91fd1b3bdce9901032f7e9fe451ed2e509f21c2f97384b9f3050f9709dee72852a0f6e12c499b9d1956a9c254925091b778979cf2d25a2e92a8dc1499434044cd49f4b3991e8da34a5808476373f070a1e968893c0f82361a7d29c89204a12d9554064608d8e9ec8f2057f39021cbf2d93e9652cbf8d9cdfe7b80e68d1ee730102360351384ad28672ff3bc11e8d1ee020b19d904a14747b0e19dc45437fcfc119949ee864796246a3a869fe2327b474b188bdd2eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Offset 81 0x10000000c408001 0x1019340b91410 :=
  check 9 7 17 0x1c30508f9591a23dce50ab449410944a74f6e7829fe11420e4e9d29424a9d8291afd74853c15f23a420e0a2257e53a747d0b188a3646ad4fd86a0412efd5283fc968f1ecf948c08f7cd2cb63db9d5a86915039d5b093fcea8f20c892750d5a94207fc651afd1fa11f095084ae5b093fcfd4352e455ce91ab44461a12f09444f795873c548cbfcf74450d8dad4c608da9682fd434e704464a7d236124e9fe4491186ad502ef07cb9e6a0b58bb9cf7434fe0bf56a1af93ddc27e90514224f051f51546ba416a8d86bdc2348b932bf70942f90285d2779ee45a081c27d92a2e4cafdf24b959051eeb511a435ee7e8ea4cafce701425a91cfe4515e82099a0b857e3bdce4b8d89712b4b9f43e502a72641dea58a95ae7111779ee3dd0146a0ab535829dd27cc1446895c154e3295a9720c9922a14b4ec5e0a80b9c86a0a7e8e105970bf4e73e87f917435fae13dd32bf08bc05ce1030d7bad4f695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Offset 81 0x40c408001 0x101019140b91410 :=
  check 8 8 15 0x27e963b9a85d043924c647cd5111662aad15a1f4ad444812862ab5052c762f070b54a92d0bf92a3224a8b83a751d908951274e96a839c296a3a52c944dd024f893a053a1d54a53840a748d41d2ae98b85ac7ca72544b6828bc1d1d72c144251222d3a4952a52814cea8f56852ab41032929459386922067a950e152847ab53e08f529f50205770cd4812952b2512a2544f92a8d9a823e2a8b2b422cca955281f54a8f11a8909acec8a3ea4a44a54a740ba62e12b11294948849d51a08cd04fa569448d5294f490ea09f8bdbca73994a23e7d2b48ba3ca78accc448444e71f294814aa65de14a409f4204f6991ac0f6999d95aa70fa4c92a46912132573d89295a7d12532a9d0e262652049f2fc408ca894593c1118c9f4993a825503290813e92ae147535929cdcafd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Offset 81 0xc408001 0x101019540b91410 :=
  check 9 9 18 0x12a73a3d05058bafc11b1728a52ad49b8289524a125a59ce2e45a0abf465fae51ca23b433f62e868a98a52048b2262f0512a4261a1367d72c8d1a22ee522d4208d1fb1727916e50234e64f8ba129f1178294172a1a815fba411afd0954e91a40a3a7ea6a95c14ad8ba420fd98a54ad465c21d31d45d1505374896c051653c140fb1d3a9324d85249f2d1c43ac04203438bc14071458fb4b9cc551aa124670846a3c5b21ce1a582c4e27092a46cc51f0e3011fce6b5048ab5c22a93617c1c27b2fa2d172d51a408475d2509d44589e2ba34ad1ec5095ab5388fd2927b15c20e4f458f62b8e68296a8d2052a80afdcaff02fe4eb58290d142086c9e0a8898d6a399373721a0ff05958e6bf48d2a047a6cfa8d07fcacfabf4141367d4697e732d5ca091cce6a8d1fa07547a740f4e6951ec919291a1ad3272afc4d51a5689b97f3586856cd50d08d2050d1e4d6204993dafd2393ad53ef70fd09ba5bfc5d204fa22aff8481fb29b596d374d666026cc6ada4c541369972c040fb158b8879989f4cc34f79192907d468a4c8c3da65caff3dd01275421a4444eaad2949d43470a2286a7c444fa53ac44551a14f235884d51a40c56127ba0270d249183ec8d6245e121425b7f9ef3321a13f0113598c348d384ff4a94245a656aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Offset 77 0x10400c4080001 0x19140b914110 :=
  check 8 9 15 0x9509fc94fab12049f8a90a50812386a652a4e81147b32a557a92a9c234f209120af52a3eab4e71b09d408237154a93e70ccd4a50a2c2555a1ed0621a12528ac52129c8c13a52ac4a63da0e7e0c6ad1238aa941030d97a548f08f5692a528bd0ff3b8e23ca46ad2562a05ec55fe91944812561ab199a5c446462367707d88c8d624e91e3d8e64f85655b3313f1146501097cdd29206228cc8d7a2222227342d7aad04ace49799ac50186823d4a5ea373320dfaf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Offset 77 0x10000c4080001 0x1d140b914110 :=
  check 9 9 18 0x58a5424a63a19264e8a590a022c408f50cacdaa511b9ea328d4fc14fd25213e938281f502831cc18656934a81cd2a8d5697e041a76526513b054449f01bd7f29446620998e7551eca5113ea0a9558c3410cee3d8c64791142a1a04ac856277398919dc614347b0953b9cd5e163230af49c15113f50d08f319ccde2920aa9586a132948c46501ae92f3990b054688094d492bc524c6730a57e8434fa6942c811bc7318c1cd3a48ac64a0e631d0d2b3307d29831cbd023993aa1a0224a4a9050109292a6595a02af82c8d2ebd0a147885abc25d022730f7fa628aa9410261859fe096cdc870b4ba2ab107fcb54a58c152a1ee810b18a9029527413a8b41d4a24639d5d62ff00a54fcddef5d36852a2cf74ec164221415190cfd4f05091abd0220d050ff38a0a814e93e29d5a246bf0bf90c154d1f52ab18684cd4e8b1335395a25b374541be66ad10da39029d3fd629713a26649cbd4e12a9325d5a25e5b10d4ba5440a74ad3fd630f0e62c50249883a5e7315c06baccf49a3ea052a12a9327d5aaf7cbd42be560734ce124aa5caf41c937c93e13a52c65253e4237257b85fc6e427ca560a082a049d7b832c949d87a541fe8b21497528a54e95a1269d0ada293a7fc1c2c53a57c14bf4ac84379022c60e828811629d1b4852b4ff9081627d96bfc3fc9390a74af2061ef97a9fa13208b1cca249a050af51029d27c13331a052e39926950833f891a0b1b39838a743d87f1ed7e954bac448e5e03f994e32512ea748d6290899a5c734a93ead093828499c55a04f9ce0e934aabe1ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Offset 65 0xc4080001001 0x119140b914110000 :=
  check 8 9 18 0xe72704ba05ca3dd321fae9404e13d49f458e513e8b2f4ef048dd243bbcf599a5c03290d2f5310540b952174a02709eb0f2982f4fee93d4e51caf783a94bf02f5d24a9cb05074a54bd829f2729fe4e1ea7c9fe1e7781ea7340a741edde4e9ca7c92abd2952e05f9bd2a52c9409d29c65def54741ee1e4ba0a4c9eae50f58c89d829330d7bac410586c1d2a20e952247b28418e0e8d72a12040c960ae93e57a41421ee92c505a9810d7b96333319fb071ed1ae5082bf50d236ae125a9c160e9537843dea4d3f47eba479091a361a4950f2f4f9408f6633e83a57a81234266e574892a05294360a50c1d16af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Offset 57 0xc408000100001 0x119140b91411000100 :=
  check 8 8 14 0x3e52a2043e65a95395626f1053892a3bce93de460f75ebfc6f07fb94bd27cef8d8ef27def235687baf49538425b2337b94f9588e93dc3a6120de491c4814dd1705080c1dcb2357a341de95968e9266953dcf91ad1a0c28d1ec631ac46a557a12a81102bd1025e9ec0fd020fd1a3d98c0951c98c4e8b578205eb334152303e53a53408409ec8f5e92af70998edd2095929d26f72d4c3d55a495ca408653957a0f5968fc7b4a98d6297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Offset 57 0xc408000100000 0x119140b91411000101 :=
  check 9 9 18 0x48426ea13fb94bd384132a57297a194ff2052e3e44e57a72a95170f046c65ca82a1e4c80d24192a5d7a5f8bf2353ef711627c778f747a95422c57e578ef05eac4a54090e3496d2e21c234bf2051e3797a77bdc1ea7496d42878f55f97a8b06f5883ec654a03ea94f5779ef192fd0203a6331577a95163a41de818c94a969943a61e695ea5ca7330232e53090b1b4dd4a5f82957b254248f4348b3fc17a58c9e4a45b94e13bd2e22c3950d469ea7c9bc7b090cac12a61749eb278284e656e90faf53f51b87a6e815792b2f424502af2fcf9052a85ee2f40a54a9857a812b4654bc947f8395ea7f9d20bd40a5e4b0f5293e0819cba4f527ce557a2e861623f46c74af4bf0b18783ec6c8f1bd421eab15fbdc0ef8ca34749de4f8f2a123c955297e8b1f20e58cba424632f73e51a3e542af046bbd4a11970bbd5a7e858a543bcf24686f8cab4852fe1a5e8255c274ab4bd3bcbf7f811ab130a540a6f758af4851dea54082354a7a95b192fca147a5e66630295eb41495ca1caa12fc10c764a93ee9026602a55090974937779c25fc6c0fe560a1c55ff41495ca5ec3cfe0bf21cac07f50c960a4955a7aa7c295eaef0de236a1234fa4c8f53a5620ef3796d5a92b944faf5ee1fc3fa94b12347fa1c6b0329fe86848295d2bd2548717a8695a2050d3e93aef9790c6f0a54081dead8697a7bcbca129666102e9848de630ad0c640ac4793a456bdd0d1f5de10d3fcb2ad294817283a5df334141f55aa1a1ef74057a5094d2e27c2560a8e831a5d0746d7a24b0772bdc39502869324f94256bd55f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Offset 73 0x10000c40800001 0x19140b9141110 :=
  check 9 8 17 0xb981c44071569cc8f27ca527632bd00c2ad37a064fa352a0ad27ea27f2f6230d03ca5622469324b856c650d4949703ca561a4b94b115ebf413e7f2e8465729f2554a86897084afc834fae4a54e82057319084a0e4695c0c95095abcdf0d469fa0738ca1a1125b4692e9f10239886a34fd4a92eaf5ec142760a4b91e09790a74ff5695e12aad2bc2760a0798bbfc9d27d4a579022742761ead27df3433f8908974e91e81a9632106a713aa52fdfaf50b98c92a3f95e84840d5b198a89d0a520a5c22eb92253e459f208ba365a38a2b4b4a94aaf13a2e44257252a76321732946c0e0a11545cfc14a95414ce538f22b53a399020f2952fc8d46494c1573037eb9c41e0a17e734a84101a6434b82a7c954e822cf210d33a2d0a4fbd44360607ac5ce7033c9ce82916955383f62e8ca1b053dc11af78281bdf246cce1a7e8abcdd1710d909eaa091b073dce695579252062551a7388ca349d4fae440d2a40c1e60e9f23572fd0957f93a2068f4fbd54a17f253d44b86d8994e5cc0c4ccaf2fe4a20eff23c9d21ebf7abe4f712e2e55e3981ee42977b8999ccb914390a5d7e9f02e9047a3f5ce13a717c84ebf499a1e4e91281bd68210a7f242f75f838c0c6111737bf4f946a555ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Offset 73 0xc40800001 0x119140b9141110 :=
  check 9 9 18 0xb946d2d5b094040468e4b94963b094455a4ad4a23c2270946ab49d2957b1908d4e8f912b9ac2413e8daac3495016d3a717ca1a88a332556afc08f8485cc26463dc6543a582fe4a9f05296d1e7f92a3da850d027ca69d2964a46ae65705022e867d7f81b4eb1d048cfce2f94e886c14810da10545bfd4295019e470d878255026723d2b25e0b2712afd4654e1197bbfc257257b90ea104f96d3a869febf09d9092a05b4e9c4635fbe55a0b29d0a19092a828d225dfaff52bd44785b11d46a0a7ca5647bfd4212b29045a352a08b8292a8d5091eff5284ba0511294a103e9ed063c92a12b29868959c513434f508ebd4951ed0d3cbf5ff0f04acc68f4a4fd9e820d3e3d9b51d284a58c9fe4741c63a852561b0553835c3c256f794c650d0234e749948a094f497fa5c3ddfea104961b2734897469131ea95bfc1f4a246a3d077cafd5ae50464fa44b9495408264e6e52544ca94a108d4281862637cacce3dab51e11d89a327e93e4392aad2953a45c23b1321cbf3b92aad2740ee9d848a6958c253c144f853a948d2547d3589f2b446a548129cf6fd5cb9c22d1a1f41194bbfe0a8b27cf739c954e84ba048b04b8fc8f1ee3287b943d5024ac27d0d2069af582a465c9ce850435170f3c83f6627373a554e10f4abfd0527ce727412e7d7f93a23d3ef509546846a2ca78289522ee7415fab9528869dc95095869f2e53f45b27c246ffa48879ecee1ad3e31a5c0a772c4d2b2d843c753a1177e9dc955cb9d5ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Offset 69 0x10000c408000001 0x19140b91411110 :=
  check 9 8 20 0x11704f92ab52fe9a4ea1b0b09f13a2048bc0d3eb525e86040c0cf64fa9c20c0be6d38c0c7325d02b51d6328587310290a1a3fad55f0504abfc9da180f2734a9030b5794ef93f422f375793a479fe3fc27e07055049d8c84f985037e9332bc57c5e16a5090c2e668ba0608ba352aaf29ca511a41d5e53a0c29e3252c0e0a10595a3420f17578bf12584a2b2199c2d035a882a249d010332944c7054547d53a046f29420d4a0e2815792a4fc2c4a8832555e4e93e8d5e8203634bce6af274a504ecf52e20a952954f03106207055395e207050af29e0b194c47938882c65128090302b39abc46e06a52752abd2fdfae71fa0b9949a447b9c8d3fc1069599a430b0256524e994bafd4954a86829aa52ec846b026a24b990a5f11234955a846d421fa795c91ea527412185c554a2e622b54f810d329752b1108588a7c4193d4bc895a9fa8112d88833ca48f39cff080c467a6312c958a85d0319748a792329720c9d7ea954eef07fc860a20e451069d4f92a04851e5981a0c09d95a4305818c2b9041c153a4a84abf4f5819de9752881a1421b11818e610d818e7113c82ccf4f53fd2e952740d69099519414837a84652ef512e41c153a3ca0497841a053a9f1023c9064a82e49594c0dfa10b2145c633fc8f25c09d9dc6517a9c0deaa55384fae421a8d419321eb210df0d3f411b051be367a894d8dfb1739a5420e0a7aa955e5f81e54e1f54a4e91a4f97f190bf8ba425292e778bf48622b90959e82e4e642a7c99254da12aa73e92f2517e5393a418859285f9ed2a0af26cb51940c11a718ca7495495730508f4fa1e7f84bc9f2d8b8990a72ea049523c972948525aff1335392a4193e9d90882c652145c2426d479214ea7c9781bd56ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Offset 69 0x10000c408040000 0x19140b91411111 :=
  check 8 9 15 0x1057a8839c50225a6d5ca2a3dad43d5052e8ea5282e5ef0545616173050daf5295c2950fd46840a353e27f05010329399bec6fd4a840c6409536c964305092a54e6fd7083f4ba3781fe5a752c5153f4e695087c2d19a689f90a7a4f5fa817ac5c085bdd0540a5c1ef1940a229f5a91a7081f616810949f60eb14149f096c16167ebd46703b46a4258a2e8793ee14ac348784b4e6952850d82a2a2043988a883c5c1fcbb3796a1a3c9cc92a061608190cf50d70a55eaf907e9bcb14a8fd4b94a1629f08ac2cfda7a548929ce607ed252b072253d1154894e4bc6502bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Offset 69 0x10000c408000000 0x19140b91451111 :=
  check 9 8 22 0x86bd56a429ce5e9214149904667f057aad41ea4b14ce23d86d70ac53a13a9541479184b55c807947bbd7a7091b3d3f4f52949d2e4528ef3856a5ec842533f739c291c1424a418c82896aef8688bc65ea52ac4b6058cce8ee12d507454f939cef48c2873377af4095258fe2e1ea29264485c2b54360e4f39c0c0eb194e84668e9d8694324212390d0d3b0542ce17a888c3448d3a7e91a86c15725087ac0d4a0f585a52391ed0148d074441055c93b4348eba111a1c64e141e06469038693c10d2792c69296ba429fd6af701f2f59ca0515214a53397a22409f134e839a3c84a74892957b191295e93afd0fd5296a214b52953e7cb8417a5ac951e7e93a1555eca5233850117a0b6bd2d4b1479227e83dc353b3d32888ad42c4b54793abd38413a592ba96320b52a8d270c3512ef12107d8bac42469d9fa8e5894b058c819e1e8127d1770bd606a7094a231981a162d4246712953e9d027d6a5894b3f8cc0e0a7e89f13e3da3227c2269b0b49502b504ac4662848d228ac61a10d58c6413f234e9238682c6471981c1403fcdcba40d0d62f91ee09bcb52b15495f252c2cfd7a9050e2172a5275fb03109589124888ad5e1622a95464a77eaf4f91fdce0f52ead42953a9f0b19189d7a8fa2949f29dfb03040c85ea928faf901ed3a815393e48444cee9d255630d7083d812a5d4e9046958c34fd088c066e23dce9484796481256164f9622226939c9d44dfaa516229aa521ab1386464348109586ac49f8880b32d8cb8501444b107da7c54f707bac499a6c3616b52064f9ce7ca46232a5434a73c83e51ea742c85ad47b8993a13a9f2948123cf91ed2a0274ef2520a55091a4859f291a224ac349158af5de97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Offset 73 0xc40c00000 0x119140b9141111 :=
  check 7 8 15 0x4e8274bf2b4691e4fc14132857f93e3e93af511b3fca24d4555319cbfc9f46b9427427c81a1c14e227411f5392c14ff28647a8299858a11059294271255012024aa3423e3a20b1b4448118c5392a5680c2dce0a70f0812991e7123a8d135204e27aa7ca172ad4b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Offset 73 0xc40800400 0x119140b9541111 :=
  check 9 8 16 0x27d4b05509b51d4344093a3e441a7c871ee0a7114a12e7b27c1067140ad47fa960b191025292afd0878791746e3221ea123b194360a4a81292ec64f2bd11b23c818ca1b05254f93880a598d2e528ea227921c465025292a113317fa1b0f094cf63f057eb943965213a8325c4bbfd4a888695041a4b641c456aef09f4e819642f5454b927d4a0f69d3941f682a54752e43833a943d53a5287a9ed2a9721c089434ba852969a1eaa57ea3a3e9e61e05ca967b1f4ad1d03fd3a8e92a7b20a5c09a814e847d17a9bd54a5ca0e0a27421cfa0e29d82c652b255310ff3e8ba4fbbd1d021cf33d0f2439f5058c9114a9fee5052a3c7d476a60faa52045d21d1d23c954e87b0b687a745d25dfef55ab842f4a58c845ce2bd2d4a100ae3b32cc4ef4acf6951f6521f24163270a56779027b4e84657b214048890279274a523245431c64e1959fb051113d94a95478989744aaf4912044ace592942989c44e8226126d5e8fa52c642964a8c84094b252243ec64ca052a56b3313cbf47e85acf6229493a4a843c647d2554a90bbe36e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Offset 73 0xc40800000 0x119140b9541511 :=
  check 8 9 17 0x23e418284d60b1f2350d7e9dee14eae44a87aa0482bfdca1fe5d08d9ea166723dde019d2b3132bf4e53d40fab93fe2a72c648f119a091a7ac15c2082d3e168f20439632e1235cea5034a75c2388c67787d5c87d2e48d39c464e17a852c65de205ce5ec8411a709df593e88d0a1cce2aef5ca1c3d506509c25cc14a60f57f9c48d0e2a107ab869295264b93d8e53bd0b05ec067652b9ce123a294754e972869025ec1418d7a9547ad408da357250a949d77808338d2cf2bd28487729ea0385069d7aa94bd908419355cb8450847a0c714a63286b94f982820a6d8da8420e9d04ecd60a3ca3d01388710f28f27512bd73840c14368e113f38c14994ebd4ef43501073c854a7a902388485eae140475444812f50d3c82063295a1a71052a0e16f582a3c18c85b9c52bbe360f552c14ef478e2a1085a350d8aae56a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Offset 85 0x4000c40610 0x18140b9841 :=
  check 9 8 18 0x1ecbe714442b5621027b768fa9522446d0b4082c65240881749fb25040c1e56ed388ed0e624a573085776a0475254f69b0f61ed36216773f49b4f90b445322163f937110fb053b61a1da7f092c6e16237113da642663a93107319263d8769a47b46cfe9b328ed07d8d8f67ea7c0a29f18e463da6ce61ec1ece61ed0b46cfe9b0553da64b140a1421a7b21492348e21fc713f4933c81ee168510d85c1c2abf4ca11b279a4814d84da2417cf2339369537446e1e376068388eba50d7e936212484711850974a1b3511b74a1a9bc461665010a55a29ba5f85a05328b0c641d16092c9e0a7690b0740417c7da2c44f61ec318e2854f87b08d8f7353b86e995164f9c423a7188845a049bc452186c2d32b51322227d85a1212b35444ad3089981813585c95fa614151140c42e4a998d851099a164a80a3245c440f68b495058dbf4494fe1f5093d9faad3984d9f44aa14dd22c374ce9940a4411d85c14e2085c949e69205160ed9cc1444dda8ea0b19013ec29b3f93e5896a33922236859a48124d0345c941db253fa1a4a8ce216712549345a160e09138a2d0924ced2250d7e813ce2449dc44881994b538a2c9f4c8424ca04cc8c9320c750a3a9ca92891c3d0976c840738c94e4a24b197693245a0426f0d8592b06592c2e124cac5d29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Offset 85 0xc40610 0x58140b9841 :=
  check 9 7 17 0x37a54913fab49922d031375687b0e29d24dfa80848be51b08d9ee227ea6cb12369d87810b2380a6c92882c6dfa9d8393e10e1c5268dab407139a147d8da525aa7c8b12505ac74f922e6258923073888d9bc0e71d92a32a0a2dfa9d81b9426d164a40554abe4fead26507464fd04a6568183a6e39a1a7e9329b1327ea761eed009d9ac95077eccd1649c10f232061a3e8e280c2c0de9d8cc1c27e1aad21612a4c9c50b9291283a328095a22e1a041cdf25389128b27c994353afd81b9c07b95c3cfe10980a248483dc361e858531bc839863639a040df338d843985028b0398fe5522d021170b095bb5ba92a670f41e1a0e72307b849170547421cff0b10980c1cfd8da15360be6e906650fd1070739c11b8ba5e9b89f357ea230b32876955254d40bf0185a15028b4c90f06906d34a0420612b187c14fd08d9fc932c87ec5c9911d8da2d053b4e241c1c43cee16305029a160a813f9327e83f4e240975170b4e93ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Offset 85 0x100c40600 0x18140b9851 :=
  check 9 8 20 0x40ad4488fb08384ae52e12efb0634b8e241ad52ab101373d4aa4a7312b829f6b920e869f16a2a440472711d48d4f8fe27cf63587107139a7c475ee80aa495458919242470125472848fa73086bee46858435f723809cea94d84cdf6a90e29f2c43c8f75896a9a9369516254a0489839a7c9b4a84dc8e031b11648e1693883067319ee398fe95589362369b0f2733dc8b1ed3e27f0348c3ed3645c04b144d530d20a107094b81d481a0ccd52b988a14222878980e24343c4d6a4f810a4bbde1646ccc206227684094e1a80aa49f21a0379968a71404859288084b90f0b06586902a992a86535a9124a93e33c0d16212b54a4812742753e711fc08b38ad4b194825c770b09a24e5547e16b52c43e9fe1b114184195c41a2c9107ca547d3fac419481081889da7d46e4a07dcce4a658690d1948180aa53699037a2dee82842a0c132831c49e95a6c1234fd1a85c25060e26f4da74132657b8544ca4d9cc7b066879323fa0e12975880c7234d9070d09197c8326cfa732642e6123e9323991a97085c25069d08d5c8176a71b47ce641a2d3e08d3b94ca0a7c86892a0535476160e58dd0d1d88a2c9183ec96168883b86a6c42d16132651330d919025c82e51d27e47252348b39c0552e90236129111aa912c8a7684ddda92c9c58bed090a67f04558a34194ee46818df33772aa52e1ef2708dbee22769c43b4f23ba5c21c85a0aa48d4f8769f6950fb88a448d0be9f2e43ecc603ee625da998c3de4a4c9f684c4e1a0ed3fc2492c2d7246a5cf6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Offset 77 0xc4060001 0x19140b985100 :=
  check 8 8 17 0x23c74a1b110ea9148c2228f063388fa6eccc8d7b9f2739068b23604cc06a24343c552741fa53a1818dfe7e9c44360edd4966680a2dd27c8444e99d9323a8d28b12e631fcff038a64863fc27ce23e8d225d0253458e9116530af0725c8883fd0a928bd164ba3cc73313326535495d288c8deea9047b9cfe4b848e4e959fc308a69774810247cccc6a904094e4a84a5c992447f0a9928409fc972750927d2b74933237bac40e2851c82247147bb51b4582064a8f0734ee32119399024f879c499027ce2738db9d01549620e67123c2368f1ece649a44024e0b6138923254051e1ed238d81cd2a80d1e1a850973d84bc947d2447147932b104d51b99a46718ca1a0d3332661630d4451e91a36399f4fd46408f95bb4d28888c9cc494f962719292380aa5eefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Offset 73 0xc40600001 0x19140b9851010 :=
  check 8 7 16 0x216130711e08b6eae41c53a39a144250a8f7b9fa23c50dfa0abd0dfa8b4e91e7111edd4048972a7c991fe109919ad134742e4e20917cc9499434fe6e91b3b07142883c748f184fe468b948cadee0b67f0d6730d695bfd0723dcaad07356809d9f9c5fa3da0e9f4581733f5698c9d2652e23448bf52504296ce2092a3e6a851ecb9888ed081ae4e28ca2c8f83807392ae48f274e242ccdfa9f26427ce246892ca5114881729194a2289bf45ca35214bab5eefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Offset 69 0x10000c406000001 0x19140b98510110 :=
  check 8 9 16 0x414e248d1c47842c2c714053208f99c447b2648d4bad44cdfa8491a9a89d858274b929d0c8f08da39cc8dc0e0a2e48f1cc214fa1cc853888f5cccc464925c91f0388a7c8582d6432983a3600d2653894e4b297ea021724526407599ae47d298c70b07d868711ac73478755ca369f88aa42670708b9c4e6fd25c854e9320fd5c91e891f4185151996a3c84666b33399c53e09d8c9c47d45c813dd0d11e13f0d09f389123ea3e667cc4418e1e96a2a4788f10a892e413ba9c66c2889c6670700eb3392c64e244572a0bf49954bb44790b4c80a67d4793a44ccc18e4a025a3e8e9890a718d9cc09a9b5fb1b41ce204ecd4e24487d1e3e933034f88aa3c103159989dc5607072650108697d121038ac64e222f0380bf552e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Offset 69 0xc406000001 0x119140b98510110 :=
  check 9 10 19 0xff0630c68f235ee1ce0df1d23b07729c53a0dd38c748d22286c2d5f41d4305d85b9d32b51057b872a24b97e9320dd83be51508bb9d293dc6347c64131739ee48a3c9d92c2c1178ca74e2808464e6714050d4a5ce82bf4ba0850aabf5ca829ee9d2664a8c9c501374119414667118e4a448892320832da74751ae4a809c463375ca04e9ca5ac9652710e289375ce8f2e66a4942164942899a163747932f73f410a734a4e205b2ac6420f6b99a3653d438b9c4fd47b96229f032c951d479fe11194c94dd2e48102031daac6e1a0b9aa98c811bc9f88a1408e9566b1988a1a23b1141e0223a7fc6cf96e9721030d444f91f29d051aaa966e8de8546442d113ea3ab592a3c11da5a3c8180a1a101a6c34f96ea65ee7e847837a648186a428eb74714651710d405ba8a82251edd4344551f193790d1158ca42dd40503072361be328689aa3e02fd73892be5014651b4751123280887c749f39cf9087ca66248a3b2513194a228ec650138bf44f87ecd64a73a227f8fa9e90223717446022aa73c6dba851f21cc27e228da0e8bc64e20738ea527c827cd74b8ba0e71222489027d9281f2692464a989ce8ca6a3fc5e021c4389231720422f1999a3b070389be3a8c922809031b6ea3dcaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Offset 69 0xc406000000 0x19140b98510111 :=
  check 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Offset 85 0xc40580 0x18140b9a41 :=
  check 9 8 17 0x7175a042061a81886a05da439ba70c4425aeb06707f8d9cc88a0dce47c15154a9bab1040e367f7391e7590308142b9c47b856a0c29512624d1a31821351b19fc3fa3c7114b2784f3d91e5aa2e2f07769d2a1054cf646926e17e9da058ce62a92a22eb08d0299c4fe48a4ceee781886ac41627f7dc44174691d5f621d6a1630310e162873fa1646becb58688bc45fae70319267f958f24790e8b839d0e7f7d9fe7e91aed4aab47088148896c452a4487dc6c1c2768cccefd1fa6e8ed10afd70ab51a1f60e66f7ea1406340c1ce2ed3740e675769fae940d160553ebb47590b7da020ed3ee5e6e94ce18982233f92bae06b51157ea023f507769d611589b84eb398d6819ba8d47822dfe27efb4790d042a361afb5681bd1a85115fae10953750a25a95234e17e80c6fb88a548d3855ae7075569bae91131fa74bfe6a2540639f99d1aad4448f7da0e07399a3c8d22ce986bb50ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Offset 85 0xc40480 0x18140b9b41 :=
  check 9 8 20 0x1115a88d08d2056aa9254972750a10b92c151910b828869d6229f1520a67d4350b4f90b6ea051e0713ea748511d6ec1d1107d4263a8892aad498fd0e29d2140fb2b3fab4a173c0c10347ad4fd25652086a15524792a4fad4fd88921090a860e8da1420616073a39d53a4aa3cfd82885027e370746c1423443a148f54bf4284978c917267113e80f6734f92e54a3e5a46845cfa46a0f431ce0ab570803dd3f3331cace3070e604acbc8d4399d524d422a8d31c5cf741d3e3dbf45349d8b89f284b531a1a88892cadee3982d552810c60e7253a96a839029f99a3dda047a55db0740c242f73880eae73fa3d2a9d20e7e90522e81bf51a47882bf4ed0714164a7ea3c974e92a9f07bb850a222e71ec3db848f234f73f92904ecbdda70a5d3ead49bec0254cf1386ad52e09782a550d1f642d43418e6b54f9352870525420a835888110d3da5c835ac450a10d085c352e38a06509532939d6a8114220686a5c117034092a50a1a9f5a88310b818de39a2c028c64ab3581a4e9f4ec140ea634f8a989895a7e0a274a986a2aed03fa56260a95a94d1635827d630d4544853a0912ecd53e46c14e71b043642fb42d33589520419f5169f76885c350310d4092a3c93539822d024a9547d1c50b81a7c436163b4814f8dea95ac451e12e45a7c2c61a9d2a5d21da7523486a0621a9558a22970e225d627b881ad43eaa471426221117bc35091e49d1c48d76a7c7680f32147c44e72352a12e88bed3e859ed5aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Offset 81 0x100c404201 0x18140b9ac10 :=
  check 9 7 18 0x8d42cd51945407b4c91247c9caa0b211335829da91a335307624b354460276a12e73190624f053b5012031b46a0404d6233f8ea3cea2f91a1428f08d39c9e8b1191c67e8fa0a20b1934a4e1c44ec9d4373c9418e1a388fa84c450303069888690ae712860a7aa0225e739047b20688a027a9da0f6739261a0822ac94ed9a98c275ea0e73ed24853d60a88a02769c5021eb034353241420a559cc0d0102364982a0672809ce91c352f46a544941cd0b1b388233498d92a7149e0a12b1b20415e37053b523425ee8f91d073469c523808204fa274ed2b51b474e28892f09111206320fb6108f3e8424d64740c64e207da49c5272352a4ec16567a88525420e0a73a0291a3a04a914c240cd62220b2b48cc7272221f502349ea7695b1923611f41ce50228a028d8691d11d4793586a0223281435314051739082a3a559387a985018c820a818ca6b6102060b194d6c29d2b51d404e325023c812acd67e4587d2b632848429f48b4251d2b4e31181a7c1da7b2051223b031ef113b41da953d93f05040c0e4a569da262ed13a8146e1282a03353883ea5ced4350122ca1222446067ba1a8da0275079888ed237054441f49d4191647c0cf53dce280a7c415034e905769ee7aa1a3e84153e7d434ed114f52750680a063211256cc423a94ce60607356a328e9eb2f848a8c4d2346e0a7b9c421271224ae7ac04425ea8687a9c4594341661a80a54ae3e90d47d013d5068146b9415a8e9c64a081a69561a08f31a7c5f4581167592c744365281234ad04ad34ba3e95a86c45ca2344551a2064a9c8e33546d1108da246528471444ea05f32a2d324791b46c760276846a3c2371d92c041013a9324b8ec34ed12594889c6c8f2066a23b1b48dca86c45eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Offset 81 0x100020c404201 0x19140b9ac10 :=
  check 8 8 18 0xdd02469d92cd4ff38a1a6ea333122618d1e3e9124ba844654286c150108f9291d8c9fe80a1a232790e2896ec440dd3cc449d406321d5051198d8e647c44e20ea88a2c8f54a7c2560a928494e2dd8884464a712250112b88b766a41d110794ea1a445ba573d47d0e2a08fa889a4445ba3e888a2c88b749d38a7e32445010739f6c30d11492b75528109ca24ad9887315aff425350a1ca4d239856cd5ff3141ce24d60255444c347d255013d41c47d8ca1a80a2d028d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Offset 81 0x100000c404201 0x19340b9ac10 :=
  check 9 8 19 0x23e4a8147505019503553fe1a91840d051d047cd48592a1a9f88cec2641054792a71b0a429f2a50d25207d4fd260a6ea1a8192923839ff2b0714ea224950d37502088cd63a75478be1c4375027f50d3208ea0a714e905478829c4a940c9438a628ca1b114f91a8b1324282b9c502468376464d4a5521c4204b28d2b47d4f830a344351a4caa482acc15e0a869ba46a04fe1052e9ba8108182a351d20a8e895c1511389115491a9f478712768d23a8f1358ea5211a40d260a4151da79ba839fc1c60a88a3a134414924e9c48f0e23e9ac86a0a8897eae83a7d171b02ea2e0a9d87f04ed54e28b1399dc9ca593b1910613f2545c15021ba9f03493f294e89a8b2ec408474e29d375165d9fc3f813b4127e76849770791a2e8ec9d3224f0723c1237bcee0e8104abfe721058cce47f40a028b10d919febb46bd4414e61769510305474fe3181128f274e28b09d0631aeae8aa3ce29f109318237093892b254e9110ff2544d1b86888c3513405ba819a821a9935acc2126b92a1a1499a904991fe368284952a5092d76810952a82064a86c6c75478791116ea0499358c69f938889fc205124292a6e886a6481374fe111869ba8147c6c88880c347d408711f53e6e9328b54844e1a8acc5074142ee1a2ee0a9a916814051ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Offset 81 0xc405201 0x1019140b9ac10 :=
  check 8 9 17 0x1173fa3270a367b04f45ce68d11972a2e265662b62220440a84692360aed082c4d029183951a95434b37a842632711941fdbb0d08f469023d811b2db0d45158b8236572786a548691e2128f0cb0d40b944690a6e92a4c9112061aa907b4a90a214953f93286899255528cacddb0721a1198bc1c86848e1a553d4711a51a9508d8ca1a23b3d4644ac360ea976880c6d114642351e3e95a76aa5c20ea8920c8f1da8121a0ce8f4092aa9080a052e47a363ab841237ac74e289a1a4dd02828ad3d5c20aa7aa0e0209598cac4ed0222e89398ea3491d388fa7ad4486a02a983838cc438c04958da35caff03761b2f918a90a125647173950d8388d24a8105740949468fa34a0e953860a072ce66e73093c461a9910d20935849521ca8d70a0602e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Offset 81 0xc404301 0x1019140b9bc10 :=
  check 8 7 15 0x88a36709ec08584a049d9f886cfe22a1bb413ee18d86b102e127c7f7a81c34535d2d3304cd029d2d8813dc4d294348b04aa062a72a1a96952038c2502a12a4ad2569699caddb0720204464edd40a1a70c04d61013996c3b48e1030543499939c27b89916e704fc95020e1b5c9417c93c34e5b59071141e26999161021ba814a6124e854ca61a1028582c942655242a4e7093a21aed12b054a493b84a940c1e564a409d3fa0476358814c838a053e222952229938486a0a6ea04f72708182a2286a3a4c93e851114751642842c94dd4088509ad4cce8b4caa636f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Offset 81 0xc404201 0x1019140b9bd10 :=
  check 9 8 19 0x4f4234be8b1bc5c235012faa408d39916378ba4295a542360a0f65d081a2a35c212a7b23c80a3480833a052a3e942e104792ae13384091a378b9cc8b0e208d47b86028892a6eaa5fee52920fe8b27c4f62e72a060e0384af5940c5c4d6b29f22d09475279284aa04612140f69540a351149e1ae72a626a8d2645f4a93508d1f51f052b5014347b4f840a230d23a11d2c9561a2230d4166a9f9391603eb852b2b07b234be8b11d458404f31d2b5c246a7d0a729191ca8ca53071024c91b014342661a70847c75197fcac4d51a408811f51e42a7c434ff1384d68311475291ca8091a6ea3a8cbfd0733846c74e1444993f91e21a7d092409ac1c27d1c4925f0d68f4fa2d52f71ce425051ec426c290a246507b83a4e3fa84ff76a4a8091b4443765eed08ba367b93b9e1a0617bc6c631fce7093cbc6976888d05ee8091b739064b0f70d2ed46cdd4050d338fe73a641ef2b39ced1da348a82664f0146dce21b0541c83c9d21768888ed409c27fa3721081889fe469db0d7b9ed2a11b154041034b2db9c4ae0eed21a10d34c96564689523c204fe47cae36f754839a3c8325c1c2ffa5a02222977b9ce0cea98d92c236a91cca14487fa852e4e96c8d895bb51b978425db1925454c352534820f01a596d1b73a040e339082c1d1d1fea695c6c768d038446a06729a9ba88a1b010e133bfced1e870c041f51a449424082b642e14760ea1bfc768ed40cfc9e08d7f87091aff3b60e8493c4ac6c631fce67b8889a4a11cc0d24f9cbfc7d04ad03293864a3fe22f74b9edcb13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Offset 81 0xc405220 0x18140b9ac11 :=
  check 8 7 16 0x70bed0346aa444dda1da7346a548909f92e462a49581a269901c5da953d870bb53244acc435d6729da395c24843fdc210d3fe46898edda758e781aa41530d739c20719499ddab34c8394e2f54352103ed524190890bec90bfce541cb338bb4485f6839fe81a1b114aa1c3adca8187691a612661a038bb4ce951da1edc23d50d46942e57fa5c1553208d3cbac23626ed224a1374e13b82ebb450b841f4a6358893ba35ca07e8d21c42cf23d9da3b4fe46a652a1137fb84eb1f6ed41d03072cd46f819fe7d841e82517687dbb5c28d1137d8899fc6f769d681a65528f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Offset 81 0xc405200 0x18140b9ac31 :=
  check 9 9 18 0x86bace742cff3b485872bfc1d67d41a0626a1a5c116ff54905029c0d16a9037903033f8f6a1235ce6e84050e86902e73fced04098c46d0e459cc7b0809cd0e3da1ab373833ac5d62a5da7fa5445871375027fa5e22850f620b0b739ea06938ca5da11b394e273103234dd38a1c3fa0c106e57f9ed621153fce27d886acdda87102465da94a3a6e876a04731caff43881c4443666ed3fcfb42a2c8d5480beed40a14216e759a0672a2c252b373894c4dda7a9ecff50c1c1bb11a190d7fa4e40dd67d90b0bb03485053940e5a1974ff8ba07077a8e1081a2cfa75075819f670ac41c5d680a06589ba8108b10338b950d3e9124a80ff72904ba9537562071819fe70b9438bacfb3b503112352e1da103073adca53095769c225f010ed408f658c1d2572c4c426160718e9d5ca7d9ea1748eb94fb3ad6303508ff0899b602e13aced41d0310b376661dadd125709bb0b8988c85d435ca6e95e068101f4a7033fdca7d8405ff4112aed839d68d088c342631d6ec0dca03ec36073f395d670ac5528f142023e6afb96aa6028e9661c28b2a49508642c85c351d59c0424f3d2e8da2231b8e854a1c892548b86c0dce0ab010712e8446163d9ce5586a0440e2208899d031ee030b86a548d10d4a8e22541963b01103439030d47aa5d60f64cd16095a2ce30959a8444425e6789a3c7f22df644c4320cff2cca952423666939670d83a55da1f72904ad36530b49ce11033ed161f7172070b4aa3c48cf22064b090d0e2e11b23819fe8321c7b4a899c5d0d40d162470b59c1dea99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Offset 81 0xc404300 0x18140b9bc11 :=
  check 9 9 17 0x1db2b46c1c32789c050b086cd64e49e1645a36f711b7ba7c20440a849f82a3a21a8108146cf6950631c4929f88886c0c42d16819029510b81a7dce1169527dda7aa142055207f40c153a4a852c9e834f823a88a2d5303738a1098c0cea9d2a47323695c1413ef78db85117288108750a330f27c2a50220d3e50bddda20480b9c86bb4116e73b50e9505b22d02a10f73b4e29f428f5040c9e0a8882ec1486c44f5858fef707f948e686bb4e711b728409fc4f22dee739dae101c6365b42dee9f0ed3dcca0e12ebde36252f73d4ed40a84f7070893b90e07343a55ca1034f9a4a1275ea03fb84694352a449ec9d12a9f7b8438869ed2a449523993b0f05b4e90d3d8854f952f776ab427c4361683a2e0613b0313a2760626250ccc810ab0345c2dea12b839c409d279c60e8b769c28d84086e9044b1027185885a1552709dc33a0e055308e32512992a1b113848185a0c14b85ca4ae032c95074449640a3634c2c96b8485339ec2764a88a364087aa1b2544413b4392c0d1b20616429c2236dd254475294461a389c2652168154a2dee99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Offset 81 0x100c404200 0x18140b9bd11 :=
  check 9 7 18 0x86a1d0b22608192a32f71cd09405ca021d62951d4c71386a5c3ece612e711f485c35069f12e08b81a12734fa1610339a028b54861204890399e53e4bc9c1626541a2699a470b032c0d16a9868a9021bdd0154a2c5483ec3495398f69f8da1440c81a85012e838cd426b6138849e5663509753e868206e58ea02711caa1434ea5483ea5c434c6819355493e50a2c213038584a5052d9c4954347d49d3e8340850c4c284a929a2c6b08d72858c152a4590d135a1c15094fa0221afb549ce362172d10385c353d1c422c8186885a048540c951cc1d4cab11ecc622c1f4f6e54aced38a5c3c8929cc10d2ac64868322cfa4081632740cc6731ec792052a0fa8b0959a9ca73022eaf0392a623d9ca83404e29f1ca21b0346d627681ace2809741c6668145aa6228f04461646c362613b0909d85813e6271155ea4aa0303080a0419caa951de170d04ac0e4a8e9da27c8f83dc9e819552a1ed3e3bc2e1b11235065488102161b0b2192510288c3552469eb33101111404730d8591a8311da1a02435527389d13a94bd501434e7080cd6aaa0a3e16054c063a4aa3c811ce4049554c362246c0d169907abb51a0e5288e28d2a52e8880e2778ec0c8eaa4953941c5ca54bb4435f681c450e2544c60686c74fb07184a2a869eaed22a43493b960676a13114f876c4c13285c3622951137b847c2511769ce7ab941db0da99093ed1139a7cf6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Offset 81 0xc404200 0x19140b9bd11 :=
  check 9 10 21 0x102e5889ea73a3a1eb294e92a0e7112231d375525083a8814f89dc35524aa0b110204724694d3e43511475524ac6c40bd4408812370b18d0d41d3e4684363b1b1318d90286c448d375524ab9d0a073cae4a7a9c445ce210173aa479374e5889ea5d1ca1c41ca71a1a17114d53e09ab9e4b054e9127522e18c929baa9285ee1744061a3e9baa973820cb6298e4548e26b4fa051e42d11042e4b4b84888a3e031d4342170d92a02839fedd107949298e91d4a490a04fe7f8a0a744a4da4e9ba811bc0813292e96206828f8591af5021c1c8f1dd5226613a4147c952b45d1b85b9d323dc08d2a6a735738284a63ea7c952a5c21da70ccc435033dc5f3fcc670a163e83e92a86ccd0343aa41530d3ea7c7b88a1410a6d408204db2107521a875490d4f91a4aa166607143aa446ce29f1ece60f529a121ee9f889c607070859c52e0c66d3b41ee6385a5c0c6f785871405cea94081f47392a5cf6215152a41c2a93e942368ea4298c1c47d709da0c7338a8f67308a9c60a4089ab9e23034fa3c1db0f7aa225481db53549a4e73850b088c964210b1b709ea868869da69549dc5f04ec94e228470bd5113b642548859961a5399854c34434d31109588b9c8d04fa0652f581a65f68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Offset 85 0xc40508 0x18140b9ae1 :=
  check 9 8 19 0x1cf1b044df21528f7da070d8883e99c436220aa7f399661f50705083c8d3611b033e5068da647173a540ba654a81750b032921fe169988bbed0581a551e04b6170d4c942b328e7f87fc5487be5032a81cd66479fe7d43424f2381a64ce041c2cff8ba3c09f0d45e46065859364f4181ee1b0b26d669996a560e085a5d0b0d74bd407ac252546d36549c60e4a89706386a54f5008d8ace6067f8da850a40c153077fa070d20ef512596a3a113299551aa1025c9cfe1753721d523887f9cd1a954787307f9bd0aa108ea227511d4190e47bfe669b25c759ff09495d2e512a050ce7174a84a5ea611f5367183840a5d17043a363aa9085a04c20539fc4c10261a1c0d5283936222431cc1549192a5aa98bbe43a885899a525d8ba829583bd51e23c21b0b2981ca6386a5647cce0e9b25dd2dd04d4cb134790b7a9ce0918ab9c973740214b650c966a468de8f7a8235427f739dcff8181bd0e9112570a5c9924a0369952ee1898e70d0737d843612e18982464add81a3cff7c848e0ef539c2070d7390d3fc7310799a4a8f7a984236062067f21c71235ea738f699088a3e1a10d818c64b154456361d64b86a1dce10d3fa170750c973fc22e733f9fe85a3deafb4a811b038d881c5d2a7f0299960620729123329c30d206ff84a5c1fcf270899a0e7c9551a1e48d0793fc0cee0733f9748d3fd2a8f728749947a82bbd4e740ce994a6e8da4422f0740d0b7a9ca73a54195f27a8212e7949941d3511c8f570c351b43a6566ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Offset 85 0xc40418 0x18140b9be1 :=
  check 9 8 18 0x674e92501bd0b49037a046f174a4fe9d8d808585a06129d26e1e73885a0c23b178da1f052641fcea42ab420e4e137239991b04ed4693234bd1120e12e583ba485839b960e07b3983dc5d2a0df0b4e9427f5693244444e12275323eab50787be41fc9b264679384c9ac9b87841a742b49d7483ea7440c950d83833a761e7f85bd41066707f37932ad4e8033dbc33a0c9a9493e9d85a640ba913583fc2c3e6160bb293f93e39c95074ea1aad7a85481f616994ec3407d92c2e1add41486812c5b929ba774eab4737388ec6c1fcde9d4443fc2533091c94274de91a84958d8d685049636853888d9a484a7487284950919a53a4a9bcfead72c0c136917484452b0d4284fa155a0ad8d90211d72c6d0b2053e54a141755a06938c151d4350a409d205d27a1426e5f2ea0e428ea7f27e169d0b60814e9c420616e9444fe9b22211174cb426e230d729ea1dc409229b6e8f50e69504a62719444ae39a449f569864a01ee571b92c1c8510b0d08dc7485a160a9d086c2d0af503e4f688a17254893e16c4b4eab4dd3e885a144d819e16f574a751103d9cd3e42c434727f12d074e90b0ae7f1cc949ed22ad41612024a7d1c94d3a06e92d1b9290a7d548e27095a489dc8681e4734304f2f99d3a48a0c3d50a7b26d32f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Offset 85 0xc40408 0x18140b9bf1 :=
  check 9 8 20 0x8dbed2a0829c5f71b395094f9ea037c15f6954644152a868fa9f081ccc46d3386bed2b113d51e07d40c34a90445528f37811a8693a3b4b8854fc8e12e574881a5c091cdcc6e54352e4889e47a070909d23df21034ebd4236879a91e469ee4ec352afb1f41e63221a957d8c23e842c247d3ec9d38a7d5a13e85011f5382a563610d7ca555afb1bd0926410d7d98d5a09fc44fe10e7f4c8de3e92f0d4552a46d1172c4cf6031a142068f4c9fe1a82a54039a353a812661a0851029d2449f91a3f091bdcae941bac10d748f64c93d2b46cfe10d278b695a04990de20d323893a9523c6327c4a8f90fe9910d3f8c6e946c194868f6eaa5ee018dee6192a3c094c3502617bba474a748d255094b838be4a94341524d869f24fa3d112640f79cc14f9454a90a19fce67b838869fd32957d83ea54266e52347327e368f01955241a561a9902761283869522a44191b829ea888e28a9bc246831c4da13f918ed2b4e92247c25ca4cba5d69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Offset 85 0xc40512 0x18140b9ae9 :=
  check 8 8 16 0x53097b866a3f887858a6999cafd28c3e6123b52a034904ce95438254cf0b45d1324620ef53a4793e61689a1ca94c80fe8776a549103d914e1769093f50341cfe24af9488da930f90c2ed389d2103438f6e73a5fa54a64cb291321379aa641eca1a648928e6a8bb84dd395fa81c6c1edda749ea07d3abf4f94483db84f94887cc5c07cc1cce72a1e52ed4a9cc17cea0ce754482a5da7f1e4769ed2a4387507d8cbb4fd0fd89b8470a252649c1bec71346c89be485a22e73a4f53b41e5ea74873cc5fa908da2555215333c4c6f444e7226f92a4ed3d5c2870de3d87eb845536a4d330d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Offset 84 0x1880a05 0x30281735f2 :=
  check 8 7 17 0x9639a369507698dc20e17e9da7dc4cfa1bb034887dc6c236e189b94eb39a3476889bf4fb8da0607ec4e5a751d6951ac8d86a64308384de3bc4cdd0e1428ee69298fa07e985fee50c2ed3acf91dc0ed72924f9899f6e1398e10ed07ec2ced92b8626999f49540c1852a7f3a5328f0c27688b9cc7f428fa1cc39886bf5c2509f5121cc44dfa7c8384e645729cf17044e1aff709ce7d374eb072c1c0eb35339caff3e4eba08fd70942ed46a8c07399b95fa7c870bfd229293344c0774f72c0ce9478690777e8c6e11c4fa0e686c948d45411a498db9c042a44e6fd9aa427ca1a0778dbf53f3e50d898c6e13fdf60ee554fce522686b8420edd94a1a7f91a9527e0348ce7f131cdf6839fe8f76875c943ee1a839fe550ed21a5406721a3d0d9fc4d3306b0d68f75c0d3287 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Offset 84 0x41880a04 0x30281735f3 :=
  check 9 7 16 0x38a54109449ccd2117899cc573d5c27c92a3ac22f43389fa95285daa301ddf27f9da65899d69707f39895be51106f7cc5cff13f2dbb4285f27f9b410cfa509dc9589a3c7682aa06697e9f20ed1f4d31370870c8d031c27d113329feed1b52e041cc66999bf52a87044ba60e7f903262ff41cd22aa651b484a3c9528484a2eff41df22332f1fca4be41a51efd4341fb3332b9c0f727868e30728445dfaff768fd0939edfa212771b4a17cc4d233d4446568b852cd23789a464b82125f999a4c60f947c5d0d36bfdc2930215266929825cb2429a5da3e8730492ca3c7b0652292a11edd0e6957aa4c973084c5fe759cc147179987e99509819ea1037ace424c92fd7fca439844e5f2941e1237be444e529b81dce7137c82134539c4dfa83913031a14d241cfd518f64b90f317fbb4e21464912d8ba5e3bbf484be424dfae73d44ae12899da7aa1a0a38ba373347c4b62e24c93133e5faff7083fcdd073e4931dc20719999f2384f984c4c31833bfc65518ee499f5428d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Offset 84 0x1880a04 0x30681735f3 :=
  check 9 10 17 0x3ac951e0e1929d52661234891334b8973d8de4391a4982167d3a985f611afb7581333abedc26176c4c23c2851e7fbd4fd374e71c63a48494bf421e721234947a1af54c828493739d6651113a91b0d01bcd31d1ba8d7a842e22752345d75a3cef030109859ece250a5c384fe93328e61ea691cd1a1ea798684d5db2b09724ce2fb40dfe1426701c253a99d54248a3c7f848b754b454f540d1f170ff4ba0639839ca5263a81612a9d54248c95133ad1efb43442d1e1228f047c94ca509fe33b86263fc85a3cfd1fe060a147bd50d3f41964a3f5fe48443c4cff47b85269936881a4444dda7da06971cc10f21c4d1740cfb32a4c1cd130d1d60509b4ea48c95f66e87a9341754248c95111bc2367edd3f60607f848f36f0384ea7f9090f3f2350b109859da439f642dd72f45e268f3bbe4436220e255245f24683f61a1e5d66e9d494823cd30308f1ce6211f2d7e81cdfa85a074183c5dea75a34c20434fe752b8d247881c3486a1c83a4c6973c44858fe3883d66b294450b23cff439351fd26f910b86847927170593193539cc5ea1f28724ce28d7d82067f42e228f081c2d1e23cfe468f70d03f61a5f1fd26e710b3c86d43886c8cfe0fe61498e2468f6f54c87d9c5073e50d264fd043bee520ca7f2361a47cfc11e69888435eb3141cfd44499309fe0ff34994dd3895424ef9899ce889fa1327f1ec878384c9fcfd2351e41cfd7f839e4e61485118699c1c62a7a820e7ac364e6323c733a83d50d989851a4c9e5da95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Offset 85 0xc40412 0x18140b9be9 :=
  check 9 11 18 0x214b69307b94e1695a267f28c1e54644c3e62684a22f742d221fa85952914c93e43805499e16774c9262da448183c9ed2a4881c32b8396c1da5f309ed267f1daa332ca40d609e5b448fe4f9d5464a922244028976532548bdd0f3f4ed122253097b9fa0fd44d15daa33d9cc4f80c34137a2e0859bcea7f07d43a648954824f41338e64be231342d2204266a913d92b135193ee17e81bd330b0266831d3ac1d11748548734fccc7b09aa45c28ec940ca777ea2206e9ad22651d5523c93e997bc6ca9840e0e7534838636751da891e52a0fe9307f42cd3114d40ca933fbb50a4c80e1338fe3b439bced092a1c65254ce7ba65521ac1db2b89a247f0a9259c29507ec4e221f3093b4e744876a24794a9ec23673429110e6613b52a9f51c3407128be4693f40e30334a14912d887892bdcf51ea729faf90f728626ed8396cfe24c92bdce93d4254e2449faf903bcadeeed42d3e24c07f85cc64af70fd8bba40fb253f4b6125509fe16f50299fe2e8592a1263fc0c73378050d04b72581a4cfaf91070a13f9fa852d8960b67f548e6ed3a842d223e9527724d329d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Offset 81 0xc404021 0x18140b9bf90 :=
  check 9 10 19 0x10926e86c9d394543b61a739ba7f9ec23cff35c0c23cfa08973c35da8481ce13374351aeb01c4e62b93e961257eb86361c2fd41c70c4cf911b88bae120f97e8b4730858d90939b84fa0225fa38bfd2925e964f12f849eeeb768ff03fcfa698ba12e139c20e7d1cc7b25e96f9133769f2633dc12b2dccd07348959f47107194c5cdd03ea3e7e8ba0e7f98df3034980fdb093e967b0857ec6c0e67135c0c1ff338d94c20f2b7c886a4e0609ac0ce2509c23b1ec262fd9482297d220f6ff50895bfdc24f8d812ef931cbc8da44e9285d70904f2f8e602845a4f8dbfc93194f6999d67d10738815c73a593cf623d0d75bb51ae511b3d91a49849636fd11b86a35c27a8236670d3f40d23f51a3b8db9c8688d7eb84f5309d60dd149d4651e4434c63883fc349d1c4960c25f09d389fd267086ec1d1a7fcac7b8f73c9c234888be61a072cc5357ea434b7f9ec3e4ea262f9184f52361a4e8e2eb76a54435da081bfc651cc97130e6eb1c46b3e830c5ced4a83b4b67b9cca11ad0a0e17fc6d033e4e711b3ace60ff8d9cc491adc2509f475895c4e1a7fbb51201cc8a739c26723e36818ec07e97e36454dcd7170feed1f43e682115daeb46aa411a458ea5214b51dc24b0309d4851e47d478f6e77e8444c28f03ec1d1e3d92a86c95ee07a9f64a1093e8f28f88831a3c737c92c0e293174dd8e84794df230839e4a6ea3e225b234869410933e87146b951b3dce66e8468ea4d479ae0608ec8e068681c52e429ce227d0f99a823b1b389cc8f4351b0913584a2a22327478714e8611554aa4b271eea94648d86bb5d69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Offset 81 0xc404020 0x18140b9bf91 :=
  check 9 9 17 0xfe951b410d88a54435f688be4c68c89d548fa970424c737769f206b388c28e97421af5339ee07189be4e597bb52e48a342149d548e21221a622e508f3bbe5038490d1528da1b1140c2a72597a1e86be5f61f24d224394e29523c72aa44a91e4e9ddda870e20fa46c8c5d8e88fc0df2308389a4308f2424e297047974753e87bc950d7daa62211a971098a9c4a9091c4461abc34548e29d09d2a4d23c8c246a3dda9f076b952e0ed38a5d3e468235ca4fa1e367c80ed34c952e12eed4a91a4cd4c1327f4a8fb0f776a167cc941f663a3c452f13869130496165d3b6a61daa144489264235277ba5c7924626f924a54d097c91a1433fc4c07af98998c7776b9406d4ca167f1ce26319229527d1e7b08f12a9d12af71f2e53f844c8f7e8fe83be47527c092a7d3a86c75ea21f271fdf28884fc3421e7f4ebe5cb3b2d81227f4ca129d09d4784960f0d0968f1c4284fa4ca745b3f922e70ff6e88cca61a1253491b09464dd25e3a03fca48f2666a93c944d53add7cbdc23d0a073c9652839a4fe7f92e2127f46850ccb291428f41c41e1289a1e9d7cb965611ae5046be483b94f739a44394e2973589907b4c8d2971cc9d03da5c869990e4ec4c1ea7f3f4e74c82764a9923492a268487f88a46f709d47b9cef030275ea71368c61dc1428f9faa27f0284ff2536a75138187f93af53b413af59a9c32521a1fdda8aa07134bbe40712dbde4a0e2ed3e53a1fb0d3843f53a399a4a10f64ad3a714ba7c4787bbb47bb847110738a74e60ed7bc1c8f0e17ba34e70f740c821ee7b3e4e67381eb0f83be53a71073c0e0e1ce7ac0d1e993fa55f693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Offset 84 0x5880a01 0x30281735d6 :=
  check 7 7 18 0x47b94114da81be44360eed3a41cea381872a2c04fce5b0994a72589921065b08e2488de45c96068f02ac0d1e48a8df23e90a042c353647a2e7c917077688b13386bb5d28110e0874ce625d1bd163e824701476831b202e721aed3f50a0a6d060683c5d1d22610383b962ef922eed4783f666e7019cfa811848523c9583bb51b395468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Offset 84 0x41880a01 0x302c1735d6 :=
  check 9 7 16 0x6f2ba3c86bfced3a4505d27fa1a739161192794247a6c8b76c1c06f2b9567a09299602e13a61a20ea176a14081839fe9b388ba2066938481478349bc7d0769c27d1ea6c5107fba4a28b4280e28b198fa690f445be423cc238bb52a8704d98d0248dfe21aff41c2324d39a4a59c6c30a2303073c362276a541fe8b196629292a769f2717e822d130d4943fe3aa14281171b8ed050d0919c5360fb1113328a231d43516ff3add220e7f0ff50a1a74a149522426d4212439a547f26c7f9c433a06221fe89709f441d027fa1a3e90d4abb546750fa0e749255010fb0345a262541cd2a3eccd0107fa54c280c0d13438195fae120422f1b41cfe1ff41385170106f8da850a1fa6f2021fa8092626509f2083c5e028c9423e8be067594c87030c4c4d385018b92a3b9d67347843489c04a19b94c9483abf5c21fe675092a7d086a04fa50bb5468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Offset 84 0x1880a01 0x306c1735d6 :=
  check 9 7 16 0x3e8ff254ca3c8d07f4c8faa307d5182b9fc88c0c1d5164dacc13707444fe3ea8d32e707398a0286832c047d4c822ca3350ff22d019aa1a997488f0379461a1330d4062e32c6c224a232a028b70821b2d2e840e3686cc4eb11019653312e859c348b40e22993e52a0899b9354a923314043284399d2a1cd03808fa48a2cf901be37018b845c54651f422e6642d17899bc0fb499986789bfe1ae146bf411983a04fd264e211540840d261b071360e2674590eff74881508e1091c352b23e0e2048ea3c9b7fba471014c8220e634596745384a326d02a1428a146896a6c8b2648511e06345a85029691b2b08b408e647a331707359917899d2fd1174090a4c82269919903252351efb050ba63a8c9fa8abfc41c51a34e7408265f63d4662242843e5efb70c34fa0fb9482ec4c734790a8728c0fe8f3fc6d1d47d96a6471434a103f6934130a352aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Offset 84 0x1880821 0x30281737d6 :=
  check 9 10 18 0x1a445b9c95be449df2e1045bdce622c7d10d81b9c21b0b7bbe48d91b458e607d1ec6d46e14a9d2fd01fce209b38c751637cc5417ea4250a7446c1d2398da6e3a13a712850a0fd489c27f1dcc226c11b74a6ce183a067f3787ca74274ee4dbf40e7194349526e2224a73435c238942a33e8434e9329343860e23b11385ee54c476a6f71bd077ec6ce71f228af97e90a51a1a8d899c351b88c0d16e503a60e9b9184be268910f91a6c95869162843dcfe459c420e7f1dd4290a1ae94e9faed1d212b02dcae4a9b2248b08b3ea84e30708cbdcaaa29cee907b99c6b1ee9b1fcea1550a45a8dda21a11340ccb257c9ce809da42a8c122245170b43dee80ba5ba81236455da116e707548b940711f4ea8b7290d0e11da171b091889037c91b70a2d2a673b5fa1cc05188c6d164893650b94dd20443e0eed428838143078ec6ceae537486bb5d2870242f728a2cca408fa14606588c0d0b45b9c0ea6545936f74a88680de4145c2c9b245d240dce6540446d0e21d36019dee37c2cca8dcc5014440df1b32b8516950e901c66a6585838d25d27ca2e629d7e835a1c96a2c1f4ce35916a33f44b4fa7490a4a916f776813b037c9d28d87e9949d4289521b0346c854399c32891c2d0a4e8fa408406469a9da4f4dbdc0819ee4b32a04ce0813e91d42922f7359cea30fd739d28e9da0c234c352a08dc7616237312061a81bdc2460696be4e71452091b061258d6428df0b9887c97522fd3283e4de6509abdcca71214ed092944be814ea2dba99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Offset 81 0x100c404009 0x18140b9bfb0 :=
  check 7 7 13 0x45c4529494f90469d5160752b9f23d234fe3ea6420839a150d204ea7c892881c954238c7448d11819ee86a7c8d204fa0818a88d80a1b1f092c761a88bdc738634f8be47c0d16e524a102752648d89a3e4448186842a049909594c442573944a4a4ac35eeed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Offset 81 0x100000c404009 0x19140b9bfb0 :=
  check 8 6 15 0x11129ee704ca2e758d846e6280a1a6523d16fd24a040bfd174d46809b1b91c04ff4c81033545a343f636997383fe3e8b1220c31347c55107459f5213dd03252543e82274532c95023fa65f2dd11e06b8dc75114292e1019ea04fd4742026b8d8ff44922408fe7504535a34958b88dc44a13fd0d3e48886e9ccd686a7c9988ca1b618894206b92c1df241dba81234fa1fe86c442831d8d9fcf907cc94a13ea1a80873995ba1f2dd3f8a10dd3e90a3498c4b47a041ad0a0dd3ebfc5d1ba813383e914fe8d0a223686a16229aa527c9ba468891c4dd2347d40a7d16e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Offset 81 0xc404009 0x1019140b9bfb0 :=
  check 9 8 19 0x3dc0ae6b8b9161ce5b4f83dcca6b0ca8b39c7f4c899b9c0928ed2341308fa45b84a98851fdc221a8b215ce3ea652a1233521a7323c7f08bbfcea6b095435013a4ca708e13a5fe8b46bf421b357b9ce21af73fcfd1ee7d0e77e886c75ee80833cadfe8b4689abfd0d3f422dfae70ff7ea3a80a1af74cb7448dc2215ee4447e8405c285234a673c1cff8b846c74436227086b4f91afd10d958a492d3ef70a18ea223750223e3f468d2ff3e821ae732bf5010e14a9d2808baff0ca1fae94c5fe86a0283a3e8c9ce67088bdcfd8e9c27f0dd7fa1a80a0e73a0432840b851d3a4e7838384bb1d205354a5ee0e13e8cc6b0fa5f04abf4ea268d66e90267285fe8d0757e91a3e9d21c29a9d48d0389448d29a15ee9f45b94396720a09bb4540a1af99f890c35ee0967325c3f5fe86bb48509dc95f244411f3f92be50d41dca41c3e52e4790b3b76a028118cb646892be426672f704b409320c32503ece5ee99235f2dd088bfc1f2819292d07234fae5099224dd40a528891e06ea04fa4b1d5ee469fe07f4a8ec8f83bb65604d682469d5254a90afd026496dd95bdc408494ea5b3e91ae539e3713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Offset 77 0xc4040081 0x18140b9bfb10 :=
  check 8 8 17 0x3de669907d265ee3f847cd46545899132e139d2a7cbf4102f73a61a7ca7441dee0fd7ba1e83d0df21f3254cc9381961a7cc95ee8d9ce8f086bdd0132922e9215021d32705399a2d0f3e4205161028b1be6642a564a92591bdd32dd048d329523e1a23c99c44730ea4ca549d7e81430745a1499027e5733478e64e9f206383a1543250f71e907479074e8e64fa2a7c813e7d99a3cfd8c82049d95c1d427f9c4429329576bec1029d10e06580c8e36993a48f8691d08b86c447d22210d88a05ee80a368f11d46c1f622817bba5ca12b0d12f7da1a4944ce567d3e50d8893a8f0aac94fa4aa65daeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Offset 77 0xc4040080 0x18140b9bfb11 :=
  check 9 9 19 0x255f71b0fa76a7c27c8ec6d11868611f46f0de8d728e5274444fa38a7c6f235da8f04464b2310223a7d4f91a3791e99bddcae9026652f701d4cae142d2917c874c91e958684aa1b3312a8d1f410f98d0d332466b0b08d9d52b1104acfe2204ac6d3333cc50146932e70993288ba3c92a031b4450b010f53a3934a2468de85a230d42813245999940a0a1d1b26cd48d339cc8f4ab85fa1153894325464232713a888a553250827e32fd435070409f49a8f264a73321a0ea811255088d869fe85839fa27c28942852551e6321a10b0f3de0e0e14acd471465fa1c51e737683ed1e1218ebde36475d21331b4aa027ca2231c348881d30fa9c7408f8c9f51d43667117b9f2e5043666fb2889f13e0a31142a2afb3e49d2551e25532ed7581f71b42932047bad3265928252e73ad32650e78da352b0d21a2368d1018691e998e88ea149923a23486a64de40c1dce0d22e9029f014e1681a286f2053a9908f92a022648f37832c84378cb2540c1df27fb744c43794b40a2f25475f20fa7388a3652445dcf1d4950d40481022662389426f8e9030710d494a2a08ca3ec450a0475ba50d664b174cd1b4d41a50b1109a18cfa7ca0222ef96ea051ee504abfe3e11e7d09938a829d9289504a6a6877dc351d119a0a74466524663a479329a84a52b31466233342c08d94c1d2a6e847cd6028cc5c12b114c91a9488d44488a667e1f72983a3a048d252afb8bc6dce4444963a85374952741ff1f6ebe423271406220dd3e9c5f24ba7c8e88d9c438be49192a1a8ca0211999d150d46e227504d63699a1edd98a323e847e6a99b747d4893a86a02203414750a8d72bf6068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Offset 80 0x418808003 0x30281735d70 :=
  check 9 8 20 0xe27d0aee107d389da25422f2b8da267d3b5c24dbfc0f74e9371d384fe3ad1e122450bb479131d2469d8b89b0e24dbfc2067f259d64da74fa1c27bc4cbb296429d64da741c34b2ee26ff769d41dabb3a807b8997e86710769ee26e125ce97f845c0c1164b388faf91e475254ed4ea4c08b31cd41092bc6e6a83a6d0a12b3d44c4dbe42567a1093d93d2545493899335db84973e8213358999c1f60a0fb05459269a9c41ea719c804133c95094ac76458e335416067590a7f042636713fa6d3a0849c5764b90a99c4ceb010626477cc94ff07ba59198a9ee42842c2505495195dc1dda810819fe361d24d3d4f6083994fe478ea535d9454dc9d1ec3fc91c04713e576899c24ec1c328e20bb7099c4ae6a7b23dfe202670713da6d031b26a26f2375a0ee984811782a064f24c6c1c420a952499d760424ce4f24c6c6518d133dbfc9320e12a38aecce0cf1346c653d926813e83da049d1fc6517ce901c25f3d9349e0a197cf739338ca4ebfcf71fe0f938a028111d3e5053890a40bfc49a767213b1d105474b31b215ef031f28ebad161f48a811d38d44faff5d90a4793a2fc1dda8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Offset 80 0x418808001 0x30281735d72 :=
  check 8 8 18 0x23482895c143fe567ba3e80a360670a2c2131d414a69b08b7fa261b445a347581aec7b81ec7237a024e9460ab30309fc135028b8186f014d366d408de4e91681be489bb5d67090306d40836c0d133f8e24dbe51d0dae13b5761027f20613f03409c28b10540a6c11b01898814148d81aee368f093be449df28f2341269d2051a286127434e93e479c5f28b819250757bc14474e2e107696cfe0b70310f93be5053b52626d0a33a756607f84bb43e91a769ec39e0a48d1a10146d05031b12648c934dbfc1b5264a9167f9da1013694ced42502080a4e2e849551a8f5dc1c27491c248b3de3a212630a4c8c6338a029b095a04c68b82907080c1e364ec14f759811e49cd4de2026d40bfceb046dfe75379028391607b83a051b3fcfa36c1576e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Offset 80 0x4018808001 0x30681735d70 :=
  check 9 8 21 0x46bac9b2cc3ae127ca2e215f64b91e8b09b4291a0813a9c48d7c88ba1e713849b7daec5d8205ea9511f8abe5d68b8e705d9f4ceb3047aee2e03ec25033f59a4e75c143e8ea22b294a85dc9d154248d409664ebe626a310f5d8bb09594a430f385133285dbec08b499edf67b8af0f0974984a99d76599c3134089b03dbde268ba0a4ca5449ceb8280e33f93a423fc4d1522c9b255f24282168b137ba040ff270feb33ac9b3a875c140ce7d7c90a82c4d029d5181ee75275f282838be57713027e4f2144e0a8a81fe864ec4df2eb1ee26d2e4993a429150634fa147f25cf7385192751612a4b26ce15dbed1f250857b91511543e527f93a8b057a58454f770a04ff3d91aa3020a7b8ad0c8d949febb4a808584a0696a3042d46120f594cb5153fd2a0818ad0c8d4a4ff24d16bb8b88494193c4c11f4396a124ae4ebb7c826caebb22ca303da8cca99a1e0653f9ec995da54212a38a9ee4583d891bdd3645d150a045c56874508584a6c95465768100594d9fd26379c48ba589b1fc6f42a7567071fe21e7f21c8b0bb87a0e7b8829ef45091cde6b093d50a814a426d0a1fc1c53685408de49a7566e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Offset 80 0x40018808001 0x34681735d70 :=
  check 9 8 17 0x204aa9f0409b53e9b0dabb02172d3aaecc24582165d3aaec7b22c81385f6950f907f3b92b03499169d12e10b4291a709264b9948f45822df25348dd62028f0e2bb08b40a1404fcdca69b408384ca8b08b9486547aec7b2cd2a6d474206934b812a7f26caf295d90a7d92a6404098e4ab39189920425e6e9292a8093a24a4ca064ef975a2e3e445a042ecfa024e96ff999c4851fc8145a3422d1a428fa1f502990475f2712e84aa74633a87d4c80fa8b1fea6452740b67d3ae7e849164ebe5032581a8c132952cd7604ad0e0a6d275f628c11a4f3291e0a3a1a64931ecff0fb7f91e8d4a966bb8b84ebecb3011e934ad0df6599febb28df228c535028b2ec5188f5d8812748f45be43e93a2a6758e84a4e29d04ed052640a55f2919fc23d25498813e5464c941475772711d45c286fb94a628aa3a711f6954051609138ca5015da360707047a15ee10f8ea15d6499465da2e42c08591c94a63791649a7566e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Offset 80 0x18808001 0x74681735d70 :=
  check 8 9 19 0x2053e5345881a1576758f61268b11b5dc5c22e167d976f9838eb7483dc4cbb3ac031cdc77092b820f1346c9e249ed033e93675a04038b849eff040ba49ee78d88cc6d1d236e73e4eb81a2d4608b2ce165d384bb0bb8180de7b898c6eb22ce10e13fa4e4a46a3c049cadeefb45809e8b3d90a40bdd6673842d168d9ed7707011b3d9748d739fe458b9d6038c6ceb2e9ec46ceb2fa348f4580ebb0c6d1a493842ecc61ce4f19ceb3da04f93ea8d2a045966532792693bdc037bde071b4584d90b10b33a2d0940bdd6685039df703499168f04090a7f19d66459264680fa818dc9509234932540765f4991a8b8181c503250fe04b33c247d4091a40c81a34854591f1b2cc9b44dce2068d03f8cf03a4a05d6a301c4fe815181bcfe4989b429d48784d859ce8159ba53b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Offset 76 0x188082001 0x30281735d710 :=
  check 8 8 17 0x40e4240bd4212a3126f725820f433293d1622684bdd0322e89a1287be5ba71252253417a9f245dba44a1a23a8b08545ba49f3746f8da26fd2722723f4182399c0768333b9c05d48935294193e40bd424487a0dea3793e939ce0913bbd4e71bcce86bf6068d81ba859883d40a42489dc07998bd4f90ea07192cc66a7cbf4914868607eb7473350dd92a432333a0dee0859bbdce7032bde4a1d5d286874cc50a81bf41ef3538809af93f64a8d9c60642b743e4ca4283acd50d0206fd41cd50d214a2653a4dd9880fd4199c663bcd5221bb0340bd5170b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Offset 76 0x188082000 0x30281735d711 :=
  check 9 10 19 0x7f22c4dc3d642ed41482e9081a2cfe15d364aa8c0fee93f4858b936791192c820f238cc0c236fd3de4a45a068ccc5ca9087e9f40b67f2148326e4a24a7ec2d16f7019d163ec960642b9c92ba60a226e539c44e4a8ba8c0fe45d2e1624b0b20e8b81936fd7c8518464b6831bca322e0f4b1164da14fd769c40a34dc14fa20aa33f412a672e81c5f25d46d4683c0ce91cd1691045cadee037c4e07254243de4a459cef9415ca04adee9b3fc94954648b7680e595c0e4e89c74ed07b9c4fe9b22d0a0de3e9da1cf0510f729baf945936717e81ea6976bdc504fe2dc9c1c5360e29b76a0a45a15d2930733e92b76839c6d0b7e846dcb030389ccd2f739cfd0f7858b649c14ed42838c6c256ed424e2f742dd2123051d4f914c7d3b52b51a7c12795c95ee07391a6c1d5051cc648b255da0e210b2fc6d168487bc2dea73c1426ce24a9eaed4281f64b130959488dca489a06f96e810b2b3892b2505b339f48302599e068b82bdc22e1a0419c64add7ca0e82936e70494e6531f5360f93e916551fe06f5226959ee41ce6428fe0857b82bc1d05434e7234d916ed5186ec948790f8d91604996e4f2b50d23071459370b4287b050496323d9588539d071ee83a1e388df234dbb5d281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Offset 80 0x2018808000 0x30281735f71 :=
  check 7 9 16 0xe938c25030829c49b938e681a54990712f8414ba710e299466068b0fe0e79283ea0e0a8c841656749548d8699c26e1a4a9ea829fe4e4281c4e93f91a1b12c83254e6458f90678c9f47f03eb9e92418ae4c9c49581a0476838a151601c92e06829c45f235061068d0f53a6b67108138a0a749227d119388fa4a9f286bb4e69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Offset 80 0x2000018808000 0x32281735f71 :=
  check 9 10 19 0x1c44a4f938a04505028c88c9c4204a67f3fdca73c5c0b27f72883c74f9374e20e58c8716ea1a472528324d027d1256ea1a06e93dea714fa641f4e207123cfd26049c64e2534253e1256ebe50d052dca7d3764a8291283c6408c9f5eb293e676714096c20e7d12538a65024f92501058cc948a472328296d022f91e3f93e7d03e4e2816ea65ee2040e281339f2478f909538a4d053f882a04b67d235cb2b13e04fc669305434fa469321f43ea7d0922e09299ce3053ea048d265ce09f2064a530e2495023484d4e31946c2413f412584965319409f5cb1b0674183aa0cdd82a3a34892a7c495216ebe51d12645d257c8dd82b9404cc949649d2cca23dba09f486b72582bd446c45e9ee73e50992a3e09332aaa40c95ca1f227e0b25555ea4848fbe4ff39d1b6ecd413527ca41ef2594b94dd2361048dca5cae73fd020e772a4cff8e8a4a3b2b1179cb94dd22ee73d60b1938820ef5394e78e8d26e9f2711417a9ba9904b3482fcac1f32594b94464a62fa0ef53742cb9ce293092be4e2813f824dba5100ff7ace523194751f338ca8323a20e4f19c813e5ea82847deb3941ce708dc64f59a9f26727d2220ef5414932f9c51a236dd225193fc23a994a5ea2c92a6e9f244cc4475ea739321197aa34752651d414ba0cb1d3e439cdd3d49e9f1ea992366a3d429a7c50cbe299fd2604693e96f5374f9013d071da5a333146dfe710e2117469ba7119445d1a328718ca0a0e239739741ca8d388fa348eaff2791e12a5d11f7a9ba991fe1bb1f3fd063aa34ce49a45fa8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Offset 80 0x18808000 0x2032281735f71 :=
  check 9 10 18 0x86c1c26482a1a81278132fd2349e47c5dfe8b0717e87ec5e0a9f21a0fe01d9cd2a7f1c50246c5d090389f5092348f244e69f26a8c91a41d0a8b8289a9d4990749c5164a91e3e9329f435fae7092a061a11a5f4581f64a45c1414e6afd234994fbdc7e87ec5c8b74a1a3e83a62e731c60a1ee213193a60a71039c9e71245160a6711f4e6fd4f873212828e6839c4212e7829ee459fc3de4a3e86ebfd169b408e905f3990b0906ebfd07414e23281fee9388ca7393c9f42a2d1ae50ff7b895c344249e20f2b938e6dd7c8f7127a5899c5e0e9796c12783b75f28c89299cfa44a5f2b7686ea1a7d20e0ff2709393c1c854be56ed3f52a095259fcdd4647d2441233e92c9e429c40853f9fa512c845cfa84964ed388e648a4c212768ee568d0ed33839bb5053e83e687254250509dc1d05769ef193891b468495f33f3dc953fa05cb13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Offset 85 0xc40320 0x18140b9c41 :=
  check 9 9 16 0x3b4408fa97103328ee414fe1f5de3bd660e73ea2d5208982b9cef3b54a0449261a589029707fa2483779d676a9440820c86b175881769fe598105029720c7d033a5c868dac5de9588a149481030585acd03235ce0e7949c487769fe252435ce72a027f9da8b5486e9db1b3fd4b0722206b8da146707dc6ccb0d06b958cf111ddde0812c496e528219d2a2e885c3503454e5425621d42131385a041dd2a3aac622ef234ed4b890c1c45ce6b1099a064a83c350100de3b131984321688c4d031ad024688ac2c3ecef0d40ca288cc2d178aa3a42d1d86c6c8c8ee23b1350c773ec4562ef2222e843cc5fe0449acde43b7410f3d408e288c660610b4391a7340c83a2297c4e02e5043cbce210efb0fb40c1dbaed54a3c44dd647888bbd0339d21728212b177c94131298e73742dde8f1da77acc3ed62438b1779da8381167344e5efb102ef479ce216e73bd667186911226eb41c41caa10b84c94ca52b940e7379e8e285a06137549de6b174871352a9c51172a3c10b7394ce277ace02039c450e7108d8ea362071b4be1ae70e60da734792e4196606b9aa5a3111b9ac2412efb18a130d89bbc21e42424a5073a9502479fc2ce5eef1c48d80b95122168326e26f3d47819e4a4141966ef21642e0659a0e08988c0c67235d61cc104e68f40cb308116311209128339ddf0d0e608dcf4ca73479664b45541842e4b0d08197a228775846a16871fc8b73a0f0104866286895cd63688bece20979951f0d778fe0219c47fa1ca50d83bb52a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Offset 85 0xc40310 0x18140b9c61 :=
  check 9 11 22 0x86c9c81464a503f4f6ed3952608b83a16e95296224a839941fa553da04730225324a94afd41cca2529308985a64a540876955094761ae987a0c10aa5409070fd3d94b134350610aa526dca3f441a0440a6c852c4102ed41a54080c6e1f41474573790f0929be1f1b0449e467a0a030b45826cd30f44ddaa574c14106ed1f48b4a95e212ed3bc20df2778ef4d9270d1115281950e9b7692a0fe9526ddf1b42824626ed1114a9221be0649816d231384bbc85838bb52a49be55a0ed5292b05424ad07f07f34a3a851c53608176c152a123408cb055296256c3c4040ee5182a0511428e2589014a846e0a8b5295b0b0516670d4a80b1869fcdf1b214204ff0b4d94aef74b7403b4f65b5695e5239885ab410b83824b352599c857ea1cc23d843c3d0d45c7348cef2bdda20f0b047c96674386708f99c9676a4a87388ba3d912fd1a516650f6459e48283999c2aa4489434af22c817e822dfb0b43d051168908b85c1dd2834a8f93b51539422d2afd10d838919950e85022e16574095e5886f1da45a544ad1692a02812c4e20dd86985071c48b0ca8742ba48590b3f42c4fa4aca4ca1627d2148786922ad4d8e915afd41408742c0519225fa137053bd0141d0b0a63f61680a0e8b74a054a1f484ab5073a4950e996bb50b052c2dde0a70b45dfa06730a1cb104dcadda2ea4658a5476843d071d9c50b43936ad1f41da713f60e85ba652650a2be43a5fa77c250f99a02032bf6d65d859cc10e6f8084dc05d22129b3bdda2170125465252116651461677a0ee97e8f2810958083a6466f41c5721d367e9de0b177c9507092a146f9dbf47981893ba43a60281c8c1fae9a28fa8185c3532e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Offset 85 0x2c40302 0x18140b9c71 :=
  check 9 7 16 0x1133c91a99a54a907da1c8d318a63fa6c058a5c9b29c2c9377a26879212bc79091a6c9397c25f621c7910746826df695769ca255d261033a4c9b7d824e4ae5255f2839c425a954946f7ca3274ac6526502c4a70b77889a45da11a49256061f69112783a547b2355e14a490494a93588a4252952fb424e900632bd0d2a712a5f683bb50e2470913385bbc3a5ce4ce0e77bb49982a65776a128891cc61624942646fb4dc6c44d224d84498416e2691234790e9308749fe230b7790f25e0aaed49952469631342df20f94448a951358da441f28d4aabc22721455da84821caf19ea2711850994a229ba4c25f09444d612976c3d15444486228ac6d2a37846d1a48cd5213e5629b7d9cc23251378b188a1285888c2517021d0b3937a120a67f2a46f92c0c8b9114961243848aa48d37a171341df27492903cac4e99bc2d0325c8183e5225b8991323b03589d26f089b94f20889be2a929752309778998779762691111246268bbe422f132dc1dda152069989d41a553218a842c850b7c9441093abbcf3110793e4957790e2831524af9549369108b9cd1a4b9360e735859220779e4aa7503bcd4aa92a4495888496273342d11485037cac5f68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Offset 85 0x40c40302 0x18160b9c71 :=
  check 8 7 18 0x5894d1b351749925422a91394953cbb46f10b7e9f6848a62470942c4be12b12553610e991e50b2a49b1323d91a4aa0661081a650e3f91a40c634a9c40c27d92a5e12e3fa074721df28c9d2b194994077ba53651a088d26d233b4e281891c2495494e95880b13fa649ba194c0fa42a6ca24392a4698cae0ed3f52a7f09abb52a4ca0626562870a91c4b131843c2421e4a3892afb42cb13a6469b32c6c4290e3e92a1631b8488d0ef42c829709795c724ba6df60e94292a9b0c2971fdda04a50efbaca5e71076cbcaa4ba4a12efb3b52a24a132871dd072be36849d6fb0997da0eed32cc4e92162643ba6c25b5792a5df675ac64604c9c50e4ba4a9513212591a650e06720c952e83ac6070d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Offset 85 0xc40302 0x18560b9c71 :=
  check 9 8 18 0x10d0ff5283fc1d3284ba4f91134888ca44a54390a4a9211132ba44244c695264533fbb446cfe46c8489b94c5b3ea3d624d926091a1caf24e6f09435d67e80e69b58bfd03071898f243c65ca7ca3404c9c4ce95174ca3783899411a61244c6b14d82da45110ba398957ca3284846e82698a912869e4652340827d429531339ba1686c55033cac51e02be6f2f19e13233e5110573e64b0d75823663428e6951f40453b9f242a545d38a4c9909b208930c6852641cc9e6738a1c26cfd138ee4a9de8f12a49932af015f238dcf4d64292612648abc09177a2e868dc822ea227ca3e263e48da44a526d1324c8f439bc0654cd0ce24cc2231546ce686922ef4795e7976bec44dfa0df331fdda5887f1f4a51e61603cc8e5f093f50b14412397bae124bdf6b13181fdd26121c8d49891b94ef12576a067d852a55de8987ec3dd26121248dca979d2b19486b1da95454ef24a990749df2d424ea4c8f21052a469841f72d424797588d1e5deb103a4f345455252549b90877a347958924217313087b769f23c90b749fa77825f097dbbc246eb84ba5626586887a333944c1f2993b672e544425513888fb58bbc24cce4744aa6d353be662130f859620cf0b4d4b110b33c247d264ed4664689ba5fe0222ef979630ba19d2531fa14128bf5d242c1ee162dc442da169177c4c08928bf6267fa061dafd0f31140c91043607513790384ac5df1913606f8890b3c8ba5303cccca614e12b12442c6530377bed1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Offset 85 0xc40308 0x18140b9c73 :=
  check 9 9 17 0xdd4ba0c18d06953943bc77a5c7dc6d2a54a1422e21a877d9c52a4889106531a064690695739ca4942be2a246af86a22fb086c6d157db9ce53fd3707011a53194dea94450724a065549372545cde83be4328469dd360e69b488772669b2352e3c821a5b9fa5b2546c8b839a346f8da162065583c5552fb6e88aaa432a5c88820e22954662a05d4b90b3f12f0946c919293d11b42a228a91aa926c1964a971e61afb0777d842e664b408f94882447d1a96c3ee1a7c995524d90b7283ecab3344d034749b8d8204a63ba5c9b88b75de8f020dcef932811f2f328f48501f24130c9446cde5790e9b32b9ceb86836c94850ca152652128586b9ceb3e823dde21aeb41bec75a344190b057995f67340c7f0653386783a0e1ae74aa6407d40c2c6f779411cc77842cfb0d83a0c654a8eb1258da161b5de83b9c16382b9e364ae0e85b7415f0742cff999d6830fe46e1a8880af30c35ba72cce0e758de7f9c410b77ccdba8f4d87f98486a55092150b49446e1221723868e6e74c89e936832260774a9366123c539284da048f84c141ba0c281254998599e66759ca24a65106479d4e52648584bbc14c99858fe1327f4792a23d3677bfd2ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Offset 85 0xc40304 0x18140b9c7b :=
  check 9 7 17 0x8340c4d0f08cbb5026ea4497054cbe1a8889524df28088aa051b4347f20dce72809598e0a7d73a44e53e4f7070205f69533811a718c92f1342d0126dca082c6d0d298e68926c1cd124086511a4d9cce29573bf403fbb52a798790b11aeb3e4ed3f52e4d8a9101434ca9b1e48d25c40815d02398fa654d952ed7d82026b3992f2f2469b06b869fa1bdca2e87f52902891e44d876c5d0d21b1b42d253f448d1a45a6ce69573a6420e8932822e169b295023982565276926869030742440822e16814d8fd42d2a07e974d240912859954a3da0e1e20c4ac8e891069b046cf27d45809e45cdca74144a5240a9418cfa216811258599d0645a560a0294a683255fb3302266e65205fb133ac2425d32822d0663408f64cc2c9b4b846e230540406f52c15124052a849524bc4c117214a814d16a520a9526ced8d88eaa5052561b076e90520b294250d0959587eccd0286c1c1528ba0845a9499449360ed54a6c195164da54c60e21c536fd1f50504cbf4ca6ea54e71b4043f5074047d4a936549320974a88b4d98c26536829124a9cc1f60e1f52e4493645a0d021028352c2dcee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Offset 84 0x1880601 0x30281738fe :=
  check 9 9 17 0x86ca50142cf94b4264e66b013240906c32546e1a7ec4d1e4dbbc08947c4dde439d611b3ea149b228fd0fd46e2690a3c8b21d013acd211377a3c4ce1a2151280c45f26f10e3953207e9bc813ee327c9326b4790a75a34098bf5033e5011bd128b2e8404fa850319c4a54490afd1369943837a1c80a2c91814b537eccc1d4811bdfa734590e8901fe86571bca6132571fc7ebb4871bce203b6a6fda0c6dde1fa650654c8fb0d80a6dd2e711648839cde8b295120fb80a1cef4d839526892443590e9b1161279e9ac4da1d218d8811f7211f4f986a160e102694c4910f9488ee40c4c19502458df2122e2270d77a0676845666697dc6c0fb017283e6265b76a42819164b434c849140df70711a2044364afb404f941c25efb3e4ba86bb626040c962e6f202fb09149e4af93be066b085c0cf9728206f942c9507235f641c9fbed1b76a1d1e0214de57769ce43525136a585bbc2474585852c6e3a141529268ea2e427683e9174f3b61b0709b73a36052d06371d3952d434813e84094b0b45c05d2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Offset 84 0x1880600 0x30281738ff :=
  check 9 9 19 0x4144191b739f677a243b52e08bd3cb32946c4c6528dbbdf61068173a541ce7f4480c661449fc8b10e9b6e818c8edd0f2021e6131a6e0a8991c459e5ba778de7d2b8ef1df1141cfd3b5fe12f2509196c9720b7502850ed8782672145c1dba7ea0a1128b1e44b8fd03fbf462891f5162a8f2530515bb21839fa82ca4ca0194c6dd3ea2c04731a663f95dba328de9b022ca27f6e8de7e90e908416267f0628b1f4ca890889f5127682b9f50e1bb073b495459e6360ceed26620dda7ec3c21e7d8e8254932134a5d05405fe087a25ba2a9fa3c88fbf4ff04d2250f37479319392bc2d068b0491c93908b2098cef39d06971fc39d16394de279ba39cfe4cc2170f18a0a7e9ce36a2ceb3952e9b12a216634387eb9d1606e9ce53779f52e18c494727d1197f9de83bb46f0ff9084163e92bf5214cc1f67299c64dd85a2c894199c05345a5e4a3b505405ba77a1502e905f8883fbb52a222eb3f4ff1fa83842caa8b328ed3f5fe05f85a2d02e941832a04ff053859de7eba449419602e94447f858ff779da7d4b837c448b896ca62211741a549b44dfa7fa36ef22209b439066522c794452aed7d90b08385bf420caa45c0411665449034a9234dc6c41dda12b257e9ca08b4d92a41d4c26d12e5112fd80a05ce99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Offset 85 0xc40230 0x18140b9d41 :=
  check 9 9 17 0x415130343d292369f081d152af71314a93e8cbb40cf0d438f63f8fa10d858f74588a021ba815290b03c9c4b71b4f87ba549f034bdd2a53c6ca576835886bde163ea5485a7ca5019cca2b43881528379cc6b21d4e16c1334a8ae7a299cc7f4fc6dde73a14496161c4a59054350a33c2d0e1034b2230f3d9162054a05782a02711ec2dc353e0674aa045d04964f61829c53a1fc2273138a429d295ca4a49d01ed030557c2dce0813d844e373138a540165ef6127a72714ec64a576c1c1027b7b9ca4448dc041ee1a1ee0245b9c22d2aed11d23b112064a24f378688d95e02226ed24f0d40c8ec05baf7388112a5426370102569f0341e4ae704762290a364e902719282166f112061a06797a04611c51b13740c35baf785885c34404194d68591888a4b0b46dee81a1c9f13e21b0b81a66042c8cce8709199d0e4a8d679225138d9cdde99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Offset 85 0x82c40210 0x18140b9d61 :=
  check 9 8 18 0x426169f26c2230d77a16991bca704ca1c6f77820a6495409722b488885904811edde991329b398b71b12b4a9314c95a8494e499da032a64e61cd02309dd370f1254d84fbb61a80a1252830a54184ee9b11ba0a64ca07191a7c9544c79202993989b1361a61a92a12ed29421d3602f9468b094c94b0b40972f71174a93644dde8088103bdda8ba16573295a9512784891c2ced42442d02888de76962529452d77a6e36444b1256257054ac5c2171b4dc242549b3dbb61e2c41850a0d26140a6ca50e640a1a5cc2407b308e681215361c53e4a94a10aa50a532a5626ed7b9fc0a53fc16860d3054051d4da3226b0d4650f0b62324dca61e80c6dee7381cca242a043dcca3ca54205361c481329ce42a223c906991217ba025c82e9ee5542a96168b21e1330906194c34a57b84a9fc3b53256a6d1903fbb52a4353252a02f78d8ad071829da41a02952029989972af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Offset 85 0x2c40210 0x18940b9d61 :=
  check 9 8 18 0x40c57be446c4e6570f829f2ed037a54a78d9090de9524ca743606ef10f4d87d22c23b2582872c05054864620b25409169b1361368b82a4a8ea02a57b80329a643437ba541ec638290e5292307b288c63ec14318f70d7ba6dda5388ea9485844e626586a5410e7d3fa6dde2949b091809cc6512f85a262272786a06f909b8784ad364ac3ca545e3686bb4b92260cb0d0fe9b29ca58d85392b3d08ea4d4eb943606ef88a147c83b9cdca40cf909ac6e1e86bdce7458e5256f9089cd63a46e027cbdd5e0879de5f1b0424cb1ba5c0c58b9c21f3788916f90494e624a5140c251b4291609291d0285869f2f785857be4e512f7cc2c15f0191a16e72c421b3f42843656652555e52923091a06a30921f0d0a4c250a45a6a729f29494b0b92845b952b244af04d4590b0d0a0d2647018dbdd3608894e071b01ae471b4450b20e06651ee06b43c8c6f8d841295026726c3de4681840bde163d80ca6b20902870206a67984a4686a9e364d9cc0ce8726e364441f4824dc2503399f29177a64858859c5092c5ee1ee9927c9b57843bdc12b114951324df27691302530fa8a6d133896290c95ee7f12112192c249509392c4deeaf40cca09bcbe12f70769adf23b491bdd0f3e5220f6714cc4c0fe4cd2788cddf209b29c95092648484f94d364392a48933237bc2c4285d4892a4cc0ce62449909189bb43384ac5cfe439321da9126e12212912549981bbc0ff199293224295264296329110a104af146424c91948c3dda8ebde36ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Offset 85 0x40c40210 0x18160b9d61 :=
  check 9 7 18 0x9b80ba4044a060a9d0f94ea64913dc4d333f413ae9264ce3f422a7444a64f64f9370b1321ec91a6ca73f49944c7386842d2ae93f5721254c9fa4d95b291fab948826e57050714dc1cfd0429c4b12049642d064c8de132839db2b3d99c3a4f607740bf6164da46734ec3c10b98bf5074a8fa56856a0f2503ec950924a7ca705452133a7e849952b92a0e99868438439852a82bf57208cd14e6fd41c4aa0281043985fab92b5220b1418f665044e767b8cc1c1ed2209592a1a7b37843ce67b53a164cbf53b03007183c14ef0f4da320f214b0719c794a841e82811029d2553513a40a95d2fd12b40892a748126c897ec3d0185838a04952944ec1c1294c9950e4e843ccb3141c9d4a91280898c952986a32fd81a2c4061620a813b46f4d821721a5a2672a1f05404e2226495f284c9c0df0141e469b42d321231926c1ca993d93e48be50b56844d048110538c1c14e5b44a0e8c95a4ca5624e9d0a782a027118cf71321a254a580a1292822d030f49e0b0b7492704ea948a254a54581e4e684a04a54cba5faaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Offset 85 0xc40210 0x18560b9d61 :=
  check 9 8 17 0x42e5af9465092330d0b98ea32869f288a1285bf4088c6e62a707c9bc7b98a751209d49bf511296324c82647d489cc7f1955ae50998ea2252e328481fe77234ae4e247434650947488888cde3a84c2dee26e5b1ec52ae4732628492940a3a04ed063b312054b1b05ccc48152a130b7eba444e0e13157c1dda7781267153b94445ca7684ebbced3dc4c877e82962e379fc205260817ea127b4e94aaf22c1caa545c2dd241c0854e96cf613b579ec8583933134448b10a4953249845a9c4061699398f683822e067cc1c5382071d389ed073e62685bf4b14eb9409d83c9cb6052ae4b7070af4ea1a4ec7eabc85769ed2989916173250674595e262652748152bf51985ba61e8308724c9f4283da5493295030fd52a15163f61244c1ee0e11f3dbf626918d30f09cc653614b252e5fa204839fa952bca71fa408e29d3d9353f50b1b21e2bc15e7b87bf51189916833ddda2748d8a7819ee0ed8d9c51320e0e1da5395f133dc06f539c53a8894a48c0dfb192140a5a0c6cdf017285cc9c24c9526c2e60e36a74af93c3c8b06741e1f230a58ba1a4e9622a34b4e5361c4817e84e8957ed04ed1fa939169b45d1983c6c0a74496e1e4a8089409ce4e389ec2328139c6d074e84a93a7b0f64b53a4994b0f2823d962928855283960e8c8ed3b1b3f87b03d9c47a9d0e2952949357c4c2e64e08b5ca949f254718da4642412a5cd050993caca722c0e3513f840d050929dfb1b87849a147f2bc1ecfe1029d24d5e5290b1707b4ec24085a8a26360379c512af204853d8d6a789814c9b09040a1516a527c951c6167921e0929c55e83a1f4b29620440a755e7b8991615f170476870f5292a8b85a0dd305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Offset 85 0x100c40202 0x18140b9d51 :=
  check 9 8 19 0x21ce27322aaf0721f2953dc912e526132511850914e848f7578e648a6c0749850b3784a0609581c54f73a57286a4e468d01da6938c6ce61ee7b3e526031c6e42ed0c30912598a427cc3439a1a7cc4536042c34d2319329b10d3ba4d5222243552930435527d918a63d84364725445269b5780ea73778222ef91a1e8b9f2769cd4e852bcf2077a6e3657848cd51584c8c0874da14af91c3449be51afb0853494a439621ca84a1c853182a65f2b18cef498899de92c443bd2588c2c12585924993284be2313222ef494eb090ee7784f9fcef888e915f77c45212c49985858c46068a8968f33113325089978a63cc4c8d29e1323046c24ed919367789b8893254bec1099ac2cf93ec3a5ee0912c4b635a347f84c8c4846b1d6127d8652e82a5330f425db531d84565afb42c1222b1d9124dc24c63e414197c8e167cc5485c251d77cdce61623b1628d42ca929cef10b3c91a4c8fa58858a347f11a7d0fe77899123f099a89234684ddef2d8594e29f1177952530c63c91a0fb3191a613b52a53842e47117799c03f9526589c966219e4277857c8d2d27e229303bcea731b88d214ef254c67ba6c44dde1ef258594e1cc937ca121db214c4f92c61e1359598cef44c8d7d9ee1a24b0d089cd65f091f4e90793e8c29682c687417d94e4c61a749ee4d515496132315244922588f24aa1f110533f9f693952ed065848fa4a9092130b879da042cd4db117d91a7b1f61124286b46cbc7f84a1a0859ac250d748449cc6b1dc7b1fca927c7d152af8882a48a91194a5225da935ca5c13584c4d5e254132ed57898c952f138693e0a781cc412e4b89c2442492a5c9529e26ed5c818647091f612f989acb1246131b3e49e90e5880e2872bdf7594f4b191c3536e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Offset 85 0x200180c40200 0x18140b9d53 :=
  check 9 7 18 0xff2719a9412358a0d1b298f610939a4693ac53a4590a9b1238585c974fe21488c5c8b38845a2e7146842e53251ed0945cb92748b41a7c9e9260f31727c8b0349cd0a4ea3a8938849d3a4584eca61e834d91746c22e5f22e6a8da1e8ea141065742a6c8905320d029d46a9c4d51a06f8da1e8b0e22547146a6cc608144a34205129d89814d1ab926c8904ae1e67469847949817e8e534949d1744253a539ec38c2c24cc2186522c53a4089ed0d0b5ca1b0f0b19aa160b9469124fcd50b274f633c5d06af052c9e4a58824a815cc4e12449160833ed0c9d2c48e8835894c212655c9ecfe0c24083ea4c6f22d01435724aabc15e7b5cac48927c227372752329a9d1a106af08357c249d14ca50ba4094a7d029913434be7287a128ea2cb18582754a4249d53c8c29d1a4094a4ec3c216a54093a850b18893a21eb129d2720c9d409ed3697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Offset 85 0x180c40200 0x2018140b9d53 :=
  check 9 8 15 0x394a2734c90a772244ea9c12999a061a29c9d8483bd4e8514ea980a4c0b6a7248ea329022c453c24f742d3a9b0b9058996664cc35ee1ec16263a293b0908d32c05293963a3bc2553e8983ea54ef94bdd012269596299c342553e53962b98884d8678e972949f4990774f936528cf2504dac53a0cab112aa7494cf0d0474e6535494a5889912f4dc951d8592512992932ef48492ae53388bdc1ca469f552538394faa926c6729d02077a9cd32d8689aa952d0a577a9ca95cc0410699214891069d2e53e01b51b3532ae56253820dcab14dc26469717257872a9c25ccab11848146841abcb92252585824a814bd4c919630d46d3626c11b0d42a9ca508372c2d11086a6d4e529ca548117255295e812e61688a5e022bc23ae52549b57894abcb92749b435268d0b1398f623aaf2c495468529f4b922616077929f46f0ee9318c892648b5487348d0d4da5def0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Offset 76 0x20188040001 0x3128173aa600 :=
  check 9 8 17 0x11a652d42d4e2ed47416a7126dda951f42d66a0e51de8939a5c779529312d474ca46a6e6f01042ad480877ad48d39d2a773991644822671308fe1fd1689254a95783bdf673c4c7382a64673c34ed1de89255f6849cc8d539011530d3dcb121c2be1aed4a40caa986a024a916529bc246af2161a0af2153f231bca780a34162a99195184a16e74dc6c5a84d4e277bee3646c0ca854d95e77bec081d1482734fad52a15eb58081deb129c725499485077ac5134182c637230953ba0c7b4f95e45ad45a81633132a9c9f0b13290a970834fad5de15e7b3e4b14d842ac49f2d552fb86c445a843ad5de4e8fe0873b9c53e49813b1386846ce6fb5499429e834e8f635952439c54e12b428a7548e241bec5395ee70f739881529265395e0f780995523da5cfa093579c49f42c7f07f4fa0c0e6ef1c47b4fad52a202a5086c848652c93578e64594a10d88c8488a1af754923043656657b92aaf1cc9122ca537885116952448741bec7683fa1e46a19061fc8520c8b4ab9d3725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Offset 76 0x20188040000 0x3128173aa601 :=
  check 9 8 19 0x89a9cf2952442564e89a1657962b907ba6cfa29d2a3c8a78da0242438a9caf3b501255730f0818484ac341170395ae473093ae4c69720d3e1c54e122b910612541ae5220df17499164f8f2710b9489267f57887c9493c350146d37050951095c92ab14b82c9e410320c166a368b93c90ea7041a9cc24f926107438aabcb13889f256978475388aae483255629777849abc2be869720d36fb081102951f52e07d81c34734f9120738288741512117031cc894a9624f9c54eb5045a247d31a460795aa54fb39c10b90a54f20e2955aa022d9dce646821f2b469df1315208d82d0ca68b01da6932bec9f2c5270e745a2e4fa1e44a4f053888b039cca58cf61a3897280912fb54820341249177dcf5de735380ef39c8ced348f6a70319c50e359de7b871286a71ce028d01c64aa739891a9cd618c8b10d0e1ed2ae74d83bcf20ce711123cbbd4e19552fb2621f5168483bdf67922d05424a953ad47d824afb3da9c3dad52a81039bbdf61014a9cc8b5a80ab9cdde499e8e287bed050b57791672c054e0f6a74dc6c02fa0cf29f2c4e62c52e549264d8b1162a724c9b02566b2b3da369188348ce64d8ae9f82853ac40e6715a9062aa7c5880f7137ccc489c6d034952353807391d14f33d2c5033dd3eef13e3da369b0939f9161cd3e58aa5f70d06f0dea97d906828f60ef22a4d0b3dc8b040c927b848de7bac52e4fc046cb6659ac4df6ef1c4a953ae62285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Offset 77 0x14000c4020001 0x19140b9d5100 :=
  check 9 8 21 0xe2852a48b07145abc10a8727a0257a345790a116af2a48f27dda80b740af32ca49d3d90a082a92c51e970f6236a54288da528c90c23ddadd5484fa14a91526523516040a960a8ca228f2152e63027e228f01626f9a98cef478a7254866e4441626f47aa485082cd5fa80a1a888b131866909dc82a7c9abbe3685880a645898c7b16228b25216ad1ee228c83dabdda80c841c9025895a80a344455a318f69715e26b1b82a1680b76867310208154a1a6527c6f7e9ba048aa4a58cbf4dd12e01ccde45994d23ec9535155530d478a50e6af4340fd929961aa9245320fa43994dd23c8d2c4911cc12e3658922839bca556897c344be1aad15a929224abf4dd10d4264a434dd568717ea3c548a91528f2164a8c8555530d838544cb25255fa811faa585813335949fa86abc85102458ea3190a528a549492ac51ea912a2648f24562569bc087978ee859955a2b40eb2d92ac51e97888909a4568e6af274a518c15269278ef398c66f27c9284a65f512461e908484d2a927e1add03e94d5a125a3c651e9776ccc2424f578ed375522740eedd80a0a4fc6d094449742837612af46d113bc4054a39a1407377c9622769016eaa532085aa4fa4690a4384a4fa4291a534b9946ea22768de212dd4f82665e4fc4519779cd5b2301ed3f2f3981cdba9f21d0a5293a129329024ecbc051979dc860ab0d6ea3c871bc9f54850d0d309521bd3221a54ca55b2b1cd5e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Offset 77 0x10000c4020001 0x59140b9d5100 :=
  check 9 9 17 0x1ed0aa714e2b52a829bc7727c0e2a9214c63b8ed07147ac46b234954fb9c242712b953538ee22b3549422b3531aa63b932b14882432f359dca718c6f03ec551eb154b74918a9a3c5b48ca75493e0f68505948ab49927c8d4abbc152ad438569335327429d0a953992210a872c41dca74283883091d22ad4a83e552990889852aad1c562736ec3c0f938aa4de5390a12b0f4193e09541bf44282153e512346f254e64c94b1b2a5ce08190aa41cd4e4fa1a2250d27e0e20a511943fce6a7236368514a09faa4c75335a668f00e6ed54c6d094cd0f9e92a996ea2c106b18790f7e845a9523424ef20c20d4efd4281cd526b0274cb0d9987c9d5152a491096c951599c45ba73ac51e10f20ca50d23c21a694a823dde771cd623e90f3306321e668888f6e9ce21b23077c8e1a0c6dd7f8f6479042550a11eef3b8fa43ccc873f058c367e11548a229577821dff0f1ce7fa5236c55210b13a86d4894b116ecb44cd23329fe47922398fa77849646e758c255a97041c1c9e4f81ce5a951ac436420c30f41d114352a652a5320e66b04c6426530a54932449f56854c350545408b409ce0afd2541fb431ce0a7b246246714041bd164fa54e654a642327d35ab5ce237050a924edb0d3e515011b88ac6872b29a1a3993e419ec1093e9cc93928739cca90773995291cbcca1cc1ccfa46c34f958824e966121e25b2988a4644501434e78d9cd2a9903aa4c7335818526919951b1218a877889cc914aab5baaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Offset 77 0x40c4020001 0x119140b9d5100 :=
  check 7 8 16 0x54c7338c6c0b18d9fcad25e86488e6612742148f3f4e64ba1e5795b0901c53e738da1e579068b12e0e2fd374ef405d225c298c2548fae941d6224ae94043fa2c24a633e9ed092655e81027d0f1b298534b8b645a941331b77a0e0998d9fd0f25cef425d323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Offset 77 0x2c4020001 0x119540b9d5100 :=
  check 9 10 18 0x8b52c6c99444838246229941d62ff087a54e63fa424b823e673743430a5d624582871187ac54b41dfef9058ab499123549cd094ce3608fa5c95094452eef092a963610191a7ce63fc08177d54638d93e47a1e21e6323dfe735483960e479f499405090a1a56997fc3c205525883fd0f28a652502654b25a58a5548e6ef2b50991a871b3f8b1052c9cfae51cb094b816e0e8108f8d8b64ba1eff0a97f8a98d9327292e80899bfe1e099204a97fcce9e14c4cca241a1443ca6a944a949f45ba41627f409fe0e94ba05164f842a9410f3ed8c860c2e94bc945494a8b3fcc609745ba4254fe48a64ad0549f45322d09749328114f8cbfce609987aa414d6254a5c91034ba52e46474a5d5281054c351d74a36ff21e2a48147874a148b31a96662c423a7192a12e90a58e9024fa129911992a1290ab45693291038c95d28c8fa052c9636e94caa41df45a081531b74d063a46e0a9087d84a1646f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Offset 77 0xc4020001 0x119560b9d5100 :=
  check 8 8 17 0x1192030521cb102aa2d5e0a5429fc9d081848fa45a0eaf828395fe7f07fa15161324f3f90e3ba947b07b1dd02af87ba4ef0915682da14632c49d7b87e95a74c249904052299132e92b53e5893b2307ba455a4ebfc813983dce305458fd0e61cd5a38916319fa408f6f7109828879ed02e93e55e8d07b9f4954050d3be221f50a3bc84ac4fd414267198881a55265274466668b4241a4a5549f64af747909494fd07b2981ccf743888539194a0b14694c4be13232947b95848a3c7b48ceef71334a884ccd623e888c8c99a472f294296668f1edeeef56821aef21a1212f92ac5ee7294c395097f8529f5de4aab4040cad625323e4a4bc39502889f43dd630977c640a68b529628495e294298f6f722e52102a5040bf54a8b424b14e884c74e522dff0f13a06929c3d029391e0419f61e92a028157821e813dc245358c15d297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Offset 73 0x14000c40200001 0x19140b9d51010 :=
  check 8 8 16 0x2949f0dd9793ea90a906554c35014265e3da645c91e26e3b5728cccd525785c91ea5048471478cccaa997850d16713d88523c95112972bca92e53f11105468e2869da08fa0a340f2b9234e24293a8b4f919094c14c271579325290d038a4a651baa51993e46a3c207113764a96a1a4f91ab954c1c10a714f829622652355214b01434af1ec9f14aed41512202a50459965e44abc854a838923290858889294a67215522a55e4793b2f15257a340738c9e4e28892e9f5cbf403348a3525848399c46107732aa490a5cdd23411a555ca6a52a465201732554b7465a8a32710653886ecbc9f54c84429255c9ba9176849552ef1dcaf0a93b82d9b44c9cd45434b977a5c4b86f097a1bbd0339877a14978691e7b17254a7e22ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Offset 73 0x10000c40200001 0x59140b9d51010 :=
  check 9 9 16 0x44c2d9ed2f539524cc442e42332920a9ca597897a16264c93afd11544d0d209fe88932ad12f86a1211953cbdfa46425e91949f313033914b28756ccc09d4792f134f49594884c4c95569fa1724502ac34732e50a12f13569ec0794796c739ea7e23031153888aae4852049d7e93254812a677ea94112fd41ce29f2645caa66602e4f67145c4421a7142a32ad274a504aca54e4894a4e843ab47925424a718ca74a55cbf420ef9439164e97289aa61e43c4cd32ef18ca90548ee77cce7e0f92c8fa328a733438d6ad0818c8875693e4e822e3244cbc779ec9f2b572fd4b8879cd1502465e472ea42ad0466a72f44d172a8244f6b92b62a0ce5693f3f4bbf435844cde752455a4caa55eed1527c89aabca5039c3caf53aa50904254e9777840df28690ea71c47744d53254c8116b93d91e0879cd72869ecf927d5e71109428b91729f2648f29606ef888111484e2b95794b430155f28f2e6063e438ae4771ad162e55ea983810e85398b6710899ce5e195f28aaa48d2120f928aa51e8881ed0b1145d730304fccd0388a1e8a85cc442e622488f7134542e5228740dde494654555246a5c254e25484a622469f27111aa939835c5444aa48d5cabd5add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Offset 73 0xc40200001 0x119140b9d51010 :=
  check 8 8 17 0x1fe1325173012028d1018e8915683fe4288ab52f1909f88c1427c47676992b48701ce3b119e9ee5c8f75691a674b829cf71123aad15a23aad23e224e825d4f3b2b49d494ff7ea131304bab4f6f78cbbcf91254b824511949fe9756a0227c8f1eca71fa29e264e95a122ad2a49d7ba34102a73d95a978c8a7021d5a53a5e4a3ca232902dc4c8b7e95aff2761e041a9cf60719cd2c8b7ec660ae502067a6b5394a3bc358389ac878eaa5051fcf91ed1e232a7434b92942157210a99204256ff8e9e45d0f69521d4e0a75ccf53eef88846a141ca6f2daa51111d8cae4814360e2321adcb4b1ed1d3bc3f83968a51549ee8f15219cf7959220f954b94f735bfc42626425213fc617bae55add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Offset 69 0x10000c402000001 0x19140b9d510110 :=
  check 9 9 20 0x40b9d374be4a8f2648301b5ef0b4787ba2406ec2c865d3287bcbd128f1ec695a98c090975da85c951106ec350b92886c2e2237bdd033e4e747aa48d011f1932b9c4a84651e815ca02f7528465ce5d052c2d1e0ce815c93280bdc8754bf4388a5c64e6224b94b84c6371941d6a0b947c1488a253d46488883d2d213cccc974184ec1c1058cc6e0e7d3f410b1b3f4c65494a4153a41a24107319c6a629912039c95072ec847d999064d42266b1b2a454c1c82bf6068f738a909fa22338190a399c407347c64f254818d1e429c42b823ce32581a6684c456a469f481817d0a632a471868fa8494a3f53a2b91e8901cdfb0540d113c839954fd1d4ed47ae5ee026aa67a8f035a44894785ccfc8f013e868b9ed7286c0ce21128f85c442e642959ee94827c46160ed7ba3c7d2e4a55491b076ea7c2e446e8edd3e4c68c8096e79ac6c8301cf3325c84871ae36a92350a12e1adba769728105d8da249501b4ca3c9ce368a889021a51abc6e0b032151525517405ce71041a5d1b9f8e6028a5d32c86068aa0418d121035781a2b1b295cf190f96e81ba69259cc10d97d5dce4f98e36888398e35340cd6a94780f7174bce2889cc8a83dc5ce67916c2251982a0c9712599a1a086994e71b44a3211792a0286a3240994153318da328981906e77ea9c85837ae552488445ef3b12ca60895ca7d0613e73254a917211a953985c99552f77e825d729f17225efd1c54e4b91a733d8809cc11465399c48580fd9ad0c6f7b9ba2b2028887b9bdfb1b3b4e6952a532af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Offset 69 0x10000c402000000 0x19140b9d510111 :=
  check 8 9 17 0x71839fa9d2d441d0a1de8523479464fd41d1e5c87111982bf5074e96c23dde05338b76220a69d7e9cc216220e7197e8e71ceef45c2129d77a644782c64a8f2247304fe768f58ad5de7cc448882329d9fc15cefd81a9c8c842562e74fced0a773a7f19318489ad130f989a9c9d086ca67e4ea128cac4b5778e71da04ec4ec233cce1a3ea0209d32c36060e69f44c9d2d4b184bbd321ec0cab1478ce4a4b93fd131ec8f85b7407b96c4d4e11f155894a11e7b032a66764ed1e42ac49f81bbe2214a6521a9507b5393f110895393a08f8c9954a04552d4c4e9ec8927d7248bb414b15ac84ac5525464103298cc160685b9dfa9708aa45ba22eb91729f27458a341154853edd5ca1a4093a7183848c5c122b91cc8a4ea5481012e5d48ae49d159ec9f0893788bcfd190b98ba167325d1582b9dfaaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Offset 73 0xc40200000 0x119140b9d51011 :=
  check 9 10 16 0x16a81a784056b21255ce8f1ef113e409fc64dd92bdd1e1ee650897b8f7115a98c11988a1a809ba8ebdcf939d1ea9234101464cae752952fd014590c1d52859742160e794151e4442e48f9294add0714051e88ad48d0b98d84666a715a81c64a8f6e91a5b0892e622977b9fa073276967b83f54a83478f64bc64274222792a63280a0e8f38907075389528f3ead43dc2a62e8ec1d0542d1147b75ca41c27a8294e367d3f4838718d883c84834ea242d82964a83c641c602b507192b741554a4c9ae42243193c9fa21a8cc6c14f20cd4e3253760a8f73a7c54881021d52dd4283da3c79235012dc6c0f68bc660b1104494a409e423b1f94c163292a02fd728810859a852e2f35829c4a525410f25299129581c66a40c351a07186a1d5201064b053888148440c253b8cd5d1721aa92551f1b11e1ce3694a1e09fc5ec30513532a54a59291206543d661a46e325482564b0d80bf5cea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Offset 85 0x80c40180 0x18140b9e41 :=
  check 9 9 19 0x2a425d6212f112c4fa929164a5fa508137939fe5a0b13f9263d8af85a84793ecacb30913aa2cfd82a544983b902931fd138481849122902879c42931d83a1e3da0a7f226ef5989589350a1b073fd5210293096cad1b44e12a10e222a8b5091e43aa4fa0f28120e8782462705073bf6930741acc972a43be261663dc4d1b39e0a879520f63192610f959ed667f2a60ea14abb403fc3ce742a85663f41ce9724e3a7ebbc12550c7602216e77e88ec6c793f60ab337806333c1656950850fd4b926e78ea2aef3e842dff1d41cfd04749b3959c14a93bd1601fe0f2b49accef024dce4b942959582860f051fae7599de6776a941fd2a163150fd76a543fcd2ef4b80f2ed4ac1cfd099a4c87839faa9088a952e4883accd2658bbdcead01e4a67f5295e07e9f52eaf86905048cfe932440ee5d95881848de45a160aa12c4fd019d0e429bc87bb4932168b82815516817ea9566038a2ccb0b045bf5023ea941271529656ed5489325c0a594ccd02fd03ba4c40849d3cea2ebb485508888a0c4d26751749156c24142529fc973ea425981cceaad2a44754a972ce660c6a1131287212051129a950d08d94d4a508f686acc734581d55b1184c2ddedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Offset 85 0xc40182 0x18940b9e41 :=
  check 9 8 17 0x49835a5c9370bf410e932d662889c24bbb403867a7d52b9cdd2d50e07b75ad4dd478435c288b9cff37421e221fafb708ba384e75296267088ac5f6739e52e089a34798aa1a11e971e622eb03c9fd4a469c243926016cfe6392a448d4348883199d094664aa1a5d62e73bc0c2d62258a2a08d8bce5254bc162634b96b117d9031033dad40ea46962637d858bee064996b0d088c0d4a46bf5ce046e62fb3f9fa6124421a633f9e421e6a939fa9710eb5235da9508f1fe0d29576ad4245dadd095769fa86a068e8ea70b9d0e0339c6263a95e2e87e9a5c26f3ac22a91055454e257beddadd0677d8fd2227ea1a83bed0343b9c95498769cc769f68f1742260ea677da1e5aa0eeda0a1c930237136ebee2a057b75f7357e843c54557692691010b338d95efb3fe1a07f21df6b52370d475da09332bece74b4af7eb849546aa40de636e9f646c23b1b31ac51a374216928d0637d8455f66340dbab1488484c665076994c6e7234b54a8b11118984ac541cd2aed3c821a798a92a9a9656254810d3cc55627090a592551afb0ba7683cc44610f26d1dcea468379f63cc54750de7758952dd086a132f768484df1d444da3b8769e51a5492ab547876aa50d14a8888abb552dd08d8687dc45ce0a588bec90c24a96e974484ca95498ed444a52d51d4340ca52a4cba3da125ac841751a7089cc5446c34fd7d8384b64f5aa223b45d444a5214b56e81f4cea53681faa5a893c933bc4c21b2f4688d428ca034bee43153b41fcfa7d9db11529e40c67f19c775291a950a56ea1a0ff33ce4de39e12031a94f3433fd110439fa123ca230d10b4462add7dac52eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Offset 85 0x20000c40180 0x18940b9e43 :=
  check 8 9 17 0x4460a7b076955028290520a7d1848bbb506e7105041626913dbb502709ba0552ea361a08348bb566020e0efb40c5c0fb22a0c8d49845e6afb46c63445050cab340b9d2aaf024ccae142821e3685738195172923c856e92a032ca4cefb0769cf3b3390a8107d99dcf011177d83ed166b21d0a47b849146aa425ee17d843bedce44c1be27053742550646813940bb6a70545a5e49bec4b52a495f69da36e78b80dee14460b1325a106958ba4a8ea228cb9cdd599174148f94f7db842362e3e81f63a8d9f7594451943822e65accd52a233113860ae7818375170309724cbb2f08d3f9116ea322347d2052e59c4c8982299489445f60ee9325cb373a55de1f6e10873bb9c739c28d085a2c4d5130370c1445c4bbbcb3888c240b750aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Offset 85 0xc40180 0x218940b9e43 :=
  check 9 9 21 0x1664643facd2245bb476840c0c2061aeb384ff22ced5aa5cb104198cee015e0ab595a06e7599de58a5408d40c16865485354246ad4b10538a814d1a8b1de0aa54750d7081f6a122ce18aa942362a0fe755082a6833d0404df3d52d163fa27154854a8692ab523a52b75de12b0d424058a848d299de06398c64ac142d61a2960a849f6877381e41f56305739f6779524ba542167b7384090e8b54873a547722c22e06e13ed0d3bc4ac759de7741482438674a916814bad43ae1e058bbcdb551e5f6202818fae78e822e56fb404eb040cd68b779d715043c6c798184106d20a5c790fa8b77c756a01fe56e73bc0c8b2ce0a21621d022cc0cb3216fb116117430932f912fb2ce429389322c9781bbdbaa588a1422e2170d54a05119490358845c144851681a949314aa942854b748d434af2c408dc1502dd509665a816b2d46e1646c15114352a7b29420d62102dd05aa04fe59c1542498819627f21c43acc9352811b0333a371d3755285738106755991a49c4c7909389886ad4dd43aa41dd1a31913113969ce8d84ac6e8645a85198ba1a102952260da7508dd0e961d61e40a54fe13b3a96b138ca84e7599eddb070255d67d8884a9ed0b4248340c0ba71759c32522d0246825dd6953756242c81b8442e0a3683bc75de11d77a071b70a0eb504291a5a8ba811b4ef7db740e1979d47b08383ad48d4088124c7b20e8d4a81fe6f38c4ddeed5085081ad02439c250c6c9546bb40bb2144ca64391206f469adde0fa46a2afb22f0776b74206ff709073edda3b4404e1928577697440dc276a1c6b40823a5d77835a04e1769fe8192b1b46ad5528f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Offset 76 0x188024401 0x3028173d8200 :=
  check 9 8 21 0x88b9ce13d48f01426f3c8ec3ee22733f83f9543f9cc889e50d47bbc1ce46818ff41cef40e26026eeb389ce268f9c281c24223139cbfcf543507438ef090a8672ff1952e2225d05f70a1642e22ff3ad0343411f0b43a2e3ca0e81bd4dae511b7da168387fbb4ef89812e1a3b8188dc4441e5af508b95d112a91aed0bae53983990511039905ea769ca36881b94ed889fc8d0f53fdda046bad2f9abecff42cf5869ce09190e16468e63b72821a6a3b819c50e0a5c85de485ea768cc0ff86a230b234e7370e61852144616438ae46bed1e951da11d7791d235da738ee1a3ec255ca70c0dfe0beff26a951ac4dd231be264ab94e607186bb411a738ee1afb044626e5219f670bfc888349c5da709d67310d729d673c0d0e3843ecce40d133091a7f1b408d35bec6f898fb81a1c222e57f9d67687fcdc7fbec6f8b861088c9616469741db2116a55de7347aa41bdce42c95385ea20e717690d10d36952e5046dc273899ce073a4a1a7183bb425616f5439deb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Offset 76 0x188024400 0x3028173d8201 :=
  check 9 8 19 0xff4bc0c3f8256770b7f91240dd673c4406d3ea5ca1729ea4294659b843f9194792e11ee5508e21a410723954ae08b9565286c1cff3f8d23c88bc1cf52cceb3992e714abb43fd0a1cc0be731fe36a9164212ef41ce6b31d608d9fe332f9cc4977a254607d3bc3428cfe1117dc4ca3164898683b7fbbd2e1f670c0c25ea184814741a4c2519485c212130912978f31d444da14ceeef479d4043662e751c0cff3d4978e80859a642dd4aa1a54bec47828cd2a942d037f9cee50e50a97da3e8a40e1a34bae2210a7f0ca11997a0f093fc46612635181ce471310d948a234a2273c1d663b8398f594834b7636fb3fc4d48a7ac3486acce54a9c47923c83810b3346ea27108dc64e289a0eff23d467d838bfd1122203bc6ce66990a6a73bed0d4aaa5da0ff38b942e90312198a227abfce73888dc250359a8c8f1da217137da06728e511388bfced51aa5c28708dbfd0b7791d0b2a9769ca1ca877a83b4f28f0797aa1a44b945190d759fe72aa6621e4476560a38caa4ef3951d7fbb43fd4621e7f23c3fd463591f0750c973b52af51d6226ff40dca7a8396525511e9b9fe51bb476845e46a323c5d3b50d40e0e9cbd4974acc4c20f58698c1db35869cd0301ae1a3b439de34a5c3986710d339cc974a88dc24436064d5ff291317fa1a09493d0e671a4eb84bb5caa33888f03b6131b0b2ff5191eef22611b76c250307176a12ff518c247b943fe268d83be37038ea5a72aa5c28d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Offset 81 0xc401301 0x18140b9ec30 :=
  check 8 7 16 0x99070d2c927b2940af238dc1c20a5d2b9051412b8bf238d888c761b0320e10343943293f8c68c9c286bd470a322663688840a860a1234a95c87043c8ce20952bc8d02528d211b40a54a11d4a521e867f0869c50f19021b2f8ca1c85284e24aaa60eed21a0a94aca50d8382a532730678aa04869028941e02828374e2810839552a7b0849f502329ba204204e23aaa61a8781b9c10a63359060a176a4a6ea051b099a9a3a3a9cf0d3d4a5404ce109429d434a04feef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Offset 74 0x620090081 0xc0a05cf69800 :=
  check 9 8 18 0x237034040e66993c150d3fc7f03fc1e220f56e93173c1cff25ce23fd073d542ed041c167a1ee1a3e82bc0505739da83824e671ae46eb09ac05039e8d644b9c97394ff3186ec04436221ca971ae06e70e57383ec4602eb08bca48fa1bb4ff38837646571232abb488886c9511819da8288dd460ee73f84bc54834044b8e73f8c63586941c4439e1a34bb48f77a040930d9890d0ff3b65681a1b07415ea39412733c1e46a5bd4e70e6ed4d4e241c1f6067fc54349037388975c14e5107828837680ae4982c6d07739d677c3502112e73ace51f5070ffa0bd47180a3488821a659ac8e02042c9e1b03222408208b61a46c05ce3fc969ce46c040559a9ce5a0858dc45ce328bf0d778819fe809525d234102e77795246a530d7288d11a0e28d94c1d014dd0d3bc06777c7d2143672ff7a87f00ff218dcc646419de89a1aff44402d73a5b17948236a32386c1c45d0d83bd5da99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Offset 74 0x620090480 0xc0a05cf69801 :=
  check 8 7 17 0x3fa95de73c6c1df0d7f83fe825b39d1d8089bc65013f9d68d091a051b41e0243446e1a83b9ce1039c96498da2286a5270a26e58182960246b95fe8726e21a4f8887346833bfc655290211186a1dd66e83ae6f0141c4688d819d68091140a0f0d738329c439e1a8e8fb11077c74928d06b98a943763280873c36228172a243b50a0856e9fd02a107f9f5c2759da6e912227011daef3ac404ba6e86ec1dda7095d0221aef07fc75123eb94e107fc6d1372a3a10253709d7013b51a1076e888cddfe7591ae51112d84662e818688cc34714ac8cc44e546dfeef385628f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Offset 74 0x10620090080 0xc0a05cf69c01 :=
  check 9 10 17 0xff088c34e143841dff51385014651a710e14390723af5425314050d3851a0e1439d410d91c1ce28d5883fe0e32a3a48e1a769c40e1929c4ba83a1af54ca0c1d5de43901468236733140511415fe06ec34ff25c74ca11aff097a230108d9cbfe6a6ea131310d4687fc348d4c8ea98a23331de132ef8891aeb39a241da711947d1d5fea1080a24fe25dc20e27d285253750d224ea3fc41d4286a0c1fe711fcae10d7fc8505384ea6ea3d622254a058c1deaff4341ea83a0aff434ce3f9f4892021ea809f4e146dfe9a9628f4696414b191eae1444e71d901434f5468ff508a50a523a34dd1d425cea65046bbd4327a36329fe734498c8689c8b7011c60e2028cb850e1de70b9d2e206dd1940fb097583da5c87819da21e0e7f9c4444ff4bbbc80841632693e9dae11014347d29848ce30d404829f60e8d41829cdc5b0ea710ca1bb033b4eb3fce23fdc2571fc81838bbe1a3bdbab11f40832499cfa8d4783be2282c7c43622829f4248e2778838689cc1e028d14a81a0e0ef7398c711ec7f88b75121cee120e1d46518c8341c7184a0aed1019ab754281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Offset 74 0x620090080 0xc1a05cf69c01 :=
  check 8 8 17 0x40e728dc6410382cf4baa11015091222488c050941e1a1ba873848d26a41d116ea0a89202203356e8faa181b9c08f8ca0c57828163193ea1c8f11992c24792360624e894648f20c406a64d5ce58a127108ca0a5541a361aeb069083849fe8f3884c9c48f20d421179796c0ae8d83a228386bb424a7d849fe1158ba3c1072d9cbfcf54351a2362727d7fc5412e6b0d284dd3d5622031b3fd4a2c446dfe86a3425d627fa840e65f2370d9783ace65f888ce1cc25ca6ff4689bbfc65374f552a24c621b331ba892851311792a1a769ba889d68314244888a261a80b9c39c73b76a21ceed509fc4181f623034ad13384ed3fc0fa4b8990e7e1ce891f421b3989a66ff404ce113708e73b542319132f089a2c44ff84a5c21a418880399996ccf097680e18c99e2a7d3b51a0eb8cc34258e220e1a84c444661a50a36ff58a3d02ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Offset 74 0x620090005 0xc0a05cf61880 :=
  check 9 9 18 0x589cdf6e7023e262d98bbc1cdf6459664092b75820df73777c942225510388b9e7a222e73fd353ae5b010e6445062a70b11b85acd339b96213d478cc46cfe9793d4791a7312188a0d037d833c2c4a4ae85a3c87044c2cef419f7117587f01cc45de10f112047f152b17d9d61540b1ab99c9e2aa3687919cc918448b48521ca988a5283963031de2070b3bd312a62294a0eb373c345989ec1cef7f8102e72ec0c47c1e2246823f3777a074d3fc1de8b23c82206e73bc8348d02308e2448db1111a107a6d14e20e687328dab18692d089c1e5a067169061b1180b9411a4f5ce738da26091c84e73107f3d91b133bdfe10ea93bc7f20c07fa2d53218da221fe8577cf491cac90a1a3fe36121979ce737790665235f622605b318b96621952a4ca44c4fe1ce7154a4f0d83bb407f7dd0e0680a1e778949b48f01c6534d72a025d858729cd03484b107695d061cb23399fc1033fca50d9190d76c9cff020e465794a1a7f821b6791b951739a341cab141859b9494c352b918b39167320d2b7fc2e0ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Offset 74 0x620090004 0xc0a05cf61881 :=
  check 9 8 19 0x10d77a1725085c3501838a6710195c30b40503217072e9fe86bd408739c94e220f0b3b4ef111858f6839c61a81081cf60270a1a888e210d80c2c22f3792bbce107392bd4ed90a2c4adde7da068383ed02459548e9374865e85a4aef2c4205ca589f675aa4116417f9d67786b21c77a2c21a26398caa91b5f6839c61a3ec1139fcb5f643aa48140c4be9eeb088c0c839e88dcb50d0f21e45d4590206b8db851d54cf4caef41c4bd0b096cbe368ba0685b854132a1a46b96024050b40c81c1c206ef35845e96794860e8b7aa3c103037388dbbdca70a12032a1e1693b9c08754cbd2144ce2ed097a366511181b9d1696a26ef86850636ef23a869c60205d83cf406592a0d0f0b3bce17aacc1cce23f90241c42e0eff39dca1672f0fb99a070d3fdde7a885a040534bc351d4247320c9eef2cc4082052f2f25a3fc7fc2cef86c449e47b96260599bdde8b1ca2cc8eb94eb3d64e45a6a22cb31bcfb2044860659b9ddf0d0e71f88a25839e1aef404713ae3a409ea6d080a3cda8d35847bac1cdce813d420e7340cfe10197a0e4f85891c051d3d51ae5036a1b01858446030b739eab343a2408d9e4b12b9fc8f819da0918b4feff0b181a1680810790d545b1340dfe3fd2e1da5f479b5ca1ce70974ef03cc067a4952e3d91ee51c220f133f92e77906ed408ef0769c4ca7f90207ad0cbe710e7819eaef2ec841f671384a60eda19c253070b9e3b038d9ea779060577a9ca418f74306d729cf0b839e5161ca7a9e41db2983a0c41e0276852b9ced1018dbbe42037c7636ef41c0de6d8db94f27aa2d66a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Offset 71 0x3100480001 0x60502e7b0c420 :=
  check 9 8 17 0x869071033e9c41f506818e6409fc556ebec8593340e361f71b8683ba56fb20d373762246bbd050388ccfe0e30d08d436a285c1d1b7f832c34ff44477779d6e5020cbb177d84b6b29495972a56779748740e1682842e2e7307346a0c11afb8ba4295a0672d1c25afb8ba56ff83bd43883b90c83045c7482713a92a0ff293840fa5340c832ea1a1ca434a9bb0b40885840e165d4abd481040b7606e53843783bc34713a8e54a9ba2548cb750d40bbd621c41f4c23890545906369d4950411ee5e3f9c214c834043ee1a6ec4d0307121a5616810e538816e1a71408779dc106ef3ad032e9052ab188a5c8282330b4262641bbd030ef053a92a042e0a552ebac70bbce5212dd40810681a54ba6ebd43791d23add81a26e53841ea81a123bd34ba206e50e585bd5baef5887f9f6530205da7b1d4b10e11c466ff1ddca7d8979d4b1475df13089c567a081a0c9d0511382a3ae11c519728375628ed5d13778651c26eac5f7038d8b121607f41a069558bd44a83ece317408eaed079414ea0e2ed408255fe3320c8158b960ea10ff7283bc1cfb7682067d2ec05c20ed5094c1cb013bcb67dc4c998a096cdd8195c0e177c9472c04fb1077da02dd40cba08689b94fb3ad0f0b4083b4aa3327703103729de859da530ff729f612a49779da7304abfe82255db07469294d48d87d8ba6a85a0f151078682727741e3add81b941c67e2a9ca4abace1113869c21bb15474e5436163950d464fb81823337859f65307dcfdfe86c4c06ec74ab573848537c0e361253e92a7da1b130fb4aa328e88ec64fb3e9cb0388bbd62a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Offset 71 0x3100480000 0x60502e7b0c421 :=
  check 9 9 19 0x106775891240c0c1030595912e73fceb3b4739d6395fe3741ca6ea1a4f89a0a7d2547740a5c103057687d9953d262073a8bee1a0ee57829fc17cc63e9fe89bbd621c27d3b40ff90bec8203bbecc639b9cff58a548923552077708152e140caf01458fe599f482a24dd3b54a20aed113408ae040b9e0a6ec0ca659876a052a06314cdae73fc39cee0ee57204c689bbd627f10b739037082a5ce70974dd082376128aa0aed4090b0ff959123ba06ef12f77a0676b854a8b5084090eb3384ed22420a893a90e5883eb84b1225fe40a5c54844b9c2260690bbd16708fe599da12177905021527d226897fa9421ae7598414e6e7434ed3ec7743886b9ced071218c6971e5027f80e67f2a67a95a071b054a1c86eb3fc204c68188999d2e0cf0d41bbd629588a1434886c45ca40821a8182c2dce1cf290e221e713d9fdda10d3fc6c550733881ce1afb0e685175154b4fe828cee7042c8cfe073389fc7b8b825b2385a1d27234831ee1a95a06f5090bd64681848dea468ec7740d0e7390b22695bfd0346c813db956208539b9c4446938bb411143bec88b94ff38ac4484ea768d64a888b944be228eb9cff0b386a326ebb50e25412aed9da16e73ed0a8b23552103739f411a8345bfcb32054a1096e889c25da8108141ac46e8a4c55097682a62eed39c1cf0345c96549667f49d0b8d9ea4184a9fca97fa1420d62252b340dce7f8e707d82a0412b969fe26ff7284ac4cb346483769ed4307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Offset 85 0x10002c40108 0x18140b9ee1 :=
  check 8 8 17 0x7d41a840e65594a1a46c87a37294bd0e11748cf99488d86a227357a5408148cca95102f944652273634cc1dceaaf46e1a9b0ca44c235f2a12449b1f2730219d542889df033b81fccb251078aa4a82a847d08da4a8892f3329a6d020949f442d22f932c951b1de9fa2e3bd3f45cca81845e5a65235038391308d398aa488fb178dc555207f948e7154149982b90c7305539a3482a85118d9dcf5045e5a8d975113990646e07074aa3c1b6368888ba3c11724956869692d83ca4098cdcbb1740c713f90e4dc6c121a8a1f2923c441073f954874b48f94a6e4bbd52a50c03ca5cc7439fca41fcaa3ca3c1179c9566b1b0486268f2549b2ba071177824a6585a1e9b24a9712f4b82e98cfe1433f8fd0739a5448840caa8d1ea7910337a44753b8972452d03fcb4ca734aa3df2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Offset 62 0x1620084000001 0x8c0a05cf70800000 :=
  check 7 9 14 0x1424a899a34111a7a3719918155031992a1c7f51c0c04b51e94a465d8ba069583946f508e11586a061370d10b8cc0e4aa9254f54788cc751b4444565223a88cde3611f1d81a270d3d546ef08133846d029b8691508150a5426e4651840a6c1513398d064da54a999c360e11594ccd2539c4a840c651e3b9360951b99e2a0de8f18c7f8dc2ddee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Offset 62 0x1620084000000 0x8c0a05cf70800001 :=
  check 9 9 18 0x919cd2a41abc485ea9b444252f5838419d440d07077ca36475de8f00f25b97a370d77a0e0a12e9541c51a40906654442231d86902489d5f27aa8c119479364ba3b0b7782551f0b43c48653077aa22ad0a7cd6321dc1d51f1d4a481868a2c3443622e52a60ee903a4c64129502083b9cef4095c416360e9369d48185a0e7f4d820d46509d41525b1548332942811dd1e07b32ab4a508334826ddee93694640d4a814b840a5c1117ca6ce248c1c245de08132be4f511b86bbd3610d73c0c48936f93d56650a8c1364bccc1d5370d285dee9152054be6074f3bd0d408e21eaef25c40c86770aa813aa3c048acce70b12f0343dea7382371932c2d030f63a840e7e973b9ca8f77ab4c325122127328a107ab964ef94147785c951b054be41a55250b964a88c0c8d1390a986ccd138d848c2cf53e50d11524476339d64a41bbd1e21c2171b8ab94047ca62b252e88e889662442733346cee33a3e06ef03bce52ca3cb385a1ef50e5478999c4752464a87a22f956811e51a9c9c4091b4d90eb343413354c751e2671b4d80a6814d92e14c834792333040c353647c6e16ef749bc4a84195ea103e4e67f1dd0b1ece295294918383d4ee9111b779ca7a8e67c8779ea613e52212339bd50339d153e52a7f5689c854c764a89a22829bc8314b54824506549860e8895a072c9caa48c951137be44955a8381ca6f81c94ee08597507074abd4056cdcba5385837c2e2641a2286bbd1f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Offset 85 0x20c40108 0x18160b9ee1 :=
  check 9 8 18 0x9b849335142d1d038a66a30383a370d08ba665a84804f85a5533494261a2172d7fbd42661a09b52c55fe758436068393c773ae1226207385cb5fe84849d33494261b077aab42b420dea4aa3e1688a1a28dfe898435d26521a1d265436124abac2166556a2240819e4b0951c0d131320834c937577494684bfe469702ccdee18da5e4bdd67a91e40856ba42371d7492f1433fc6d5a4c91e41bbc08531ba63a46bd6168982171529946ad4741464f8eba5fe22e4cc8385a2683a3d1b08328e2e0f28f22651a346d25d5a0da9b748999b49511783a0c9ca8d32ff9681d2eb51c2483a128121224a4c9fca304d4291b09456071b056a65093d50725842dd2674b846cdead4d89b3d422e7f2146da8a1707418f51074690709046a0c7f96a648151bfe46a110342841bad1b42dd214a0a541a6e53428de4aa840caa33995f0d8b8eb09b46a7b1b123859fe0a185c74ff23c7742902e984c1426c1d71741936083a0e47033ae12a32a41672581a3675841d1a8310eb32a4e2998690d13186a1440d0e2070d46a220f9929751120683c348d41a652a10392c6c8da647128c28d0213683c2533266368d5081fe4a4396709092c2410f0992c0cca10981a2e657ca232904da3499216121426f45c0ef4c91a98924fe45d463bc249581a231b41c12951c240cb0b234e143a660608b9fd464a9331b2cc849330377c355ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Offset 85 0xc4011a 0x18360b9ee1 :=
  check 6 7 12 0x46c194ff0b3e5de839ea3d43a4ca7b4c86f065848dee93e4f542a8441df277809123916064dc241bd0ef907d4382e9f5224292b153281c27d81841e46654c92a8710b438fa9b1de1ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Offset 85 0xc4010a 0x18360b9ef1 :=
  check 9 8 21 0x13532c4c09e7592a5c7170936fb091c1d3647a327dbd426a997580cb1b4392f151c30d73809792c651ef508dcd4ca24b1b1c4978a92586b9cee7fc0c3d6160a12447709083a1c7f25ce2f57da1e031a1cca48c250745c494cb154b5ce4a4214a6398a17abed1e2670b09ac252e4d8df0f042666634b93608784d4d33214999291e12f424cae189bec1f69b21ceb2148ba8cc6e7869fef903fc54e925cc60ba9726c6f849ea479fe10b319467d0c21092d994ee3c9468f01bd1e4d8c70b11b3ebfe2a7083c9bc998de9b1fca33fe1a7aa3408f8e99c7985819e6b1d3861a889fe7a81d51e67929d610347a1b353fe12978c91b02e98cca91264194424ca7d31a6c1230994a5c174ea488fa70a3605732cfc9712e53223033ba3c2368618e369b8a67f815ca67d2453605294cf32942489bfd2e2440fa65299fc488fa7903cbe517234a61219fbe62648a2281840c973f42d1394a120a125cd6367747c543c81f4c22d9948d1e43e612708fe0ea5345503494fa774780a64b89a673f40c7904ceaa4b92c252e24b0946c1f4de9a91e3c9ff334dc35f61337dc64142853f8a34d92e048a6c8531d4c974ccef094442171b26a9732846e12631f4f9518ae4dc543850981837c6d0b4d8234b27f1094b91b03519330d73bbc46c214868f26dde08d9fc82ef8688aca477c34ff7c90d1038aa1afb1840633fc351542ca57da1c13191c35157d9329b7381d6a5318e67f1d673a2e7dc3408f7c9cdf687a0601861b2d4ca2f2307f8e67f21c7723d032aa1afb83bd51a08d819eb0d23cff04121846a3dea739d67f886bacf53fc8f96bed2e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Offset 85 0xc40108 0x18360b9ee3 :=
  check 9 9 18 0x3ea8d0739c1f5464dc3447820e06a3739fe7584da8df2a112546dde039c5cfefb054a14af7d8c285c1ce904c4cf0b43a65ce13383ba4047d4482eb88a0efb19c083c2df72d4c83e8ca8510785a4e778ca9933b9caf4188f3a4ef09ebbd1efb4b83ecc6048ccb1b7d9cd03048ce72d7da07074cb9c8f3ad1a25c0813fc5cce3ea4e85821a7f7d99636e712e8f1ec1b43f9f65686ba60a9505d328e68783ea85667788cbbd46050bed0a7704ca8497858194ba7f2850503fcb62f0b7d9de954789b28447848d36711ec914690a771175193250accff1360ff85a3e5a818579c45d2648586885842e1afb4c8f72d19caf3fd06023cab290e6af2ebed050af99e060e6af14585a661a8bc8c04cbee5b0d45d0539906ff468418fe991c43d8fe6507f41a068f08d41bfd429583885a5c82847cb47d3fd42026e5a9730ccc9986a542661a10f30a0d2ab374bd4073c0c40dc2ef3fc70c14b3476367f20c97509ea4944460611a812a5ce465de7f9f4e103ea0d66f55181cf1541a364dc2c236a1378e712733833c96366f829ea83acc952a40fea14a88126c50bfca3779f5d2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Offset 71 0xb100408001 0x60502e7ba4000 :=
  check 8 7 18 0x912e8f3131cc551a4f540c225f2769429307324ca39b8d20dea17c8288c2733d5da7510950a340d311144f64290e508a1468c2e50236749d616929eaef8e81ee06e524a1f6551a4ea49bbce98884996c40d0e3c83c9ca5d21cfd899bc1a6227a94248bedf26d025e532ecce1611a4997449a1d171adf621733424469acfd1e49fa1e2611a7322248511285f274c4d077281d4a646c4c535f6931cc0694bc4cea49ba47977834c451d0877e91af928423aef42cba3c90f211218e9f61ec753ec938884fe72fb1bd253f50745df313819dc25cea039a4d138bbf50342c97468262757ea340fe77cdcf3113e4917d80ce8d9d4c23ca2afb41cf910e9176a5444c89bed0740df20eefb41dda0a1369ca328d2429464aa0ef90fb3e50a50bb5261743e4ba43bec21df683bb40b685bbcfba08fd729841157d8de772ea851aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Offset 71 0x3100408001 0x60582e7ba4000 :=
  check 9 8 20 0xf50f5308ea3d5c2a30769e4a68190e5192611789c0ced3bdc2e50769e4b677039a4cff8b88a9ca83d05da3e8dea9072cbc49df23bbacff04cc4686133433cbbce9298385fe8d07f88a54e5518e513386bf5093ac21ae1474fd4446d394b63a9327f8496127b5051d266422be6f3fd113940a6e192a663a9b43c9dc9585bbe260769d5d31340c0faff46a8c2266f46a2276b941cae9349c26d11a2273f81877c4dd2858f2778ca5c146e184846985ea8a81750996c4c7937849cddda0cea31e5ca0e97aa6411970c4c793a4de0e97fa4d32ef41c2665e4ccf2f940cda24af924c76ba4793b837be4ed0299bcba8d3a552a10e1508fe868e63792e11242be432943214984699c75093349fc73244ba21aed088c24eb153c888bacf5026cd321444a10264ca50d4e5ae192892b851589be44ccd212550be51125cea12f709d44aceb254549102ac95f2a12e80d3118a9d4f2ef369030a11f2931cd031a4ba12639d5d0f251e4328f243a168a9171177eb8606093909fc870489430992b850b7cc4c2851a06936c85263b4f2ef3b8429a50d1257ea1ae110aed089508d232974216418983f626e1089c5c96be50b708485270d3f5de731b46b32a643be2a769c23b40e745199f2e1184d68d089944ee11aed089c0cde85495c275a1d524a449642f93f49104cc85de3f922ed033c344449a73778fe1cc484e6a5bbc7f4c9e430a5c1d4e635a352afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Offset 71 0x100003100408000 0x60502e7ba4001 :=
  check 9 8 19 0x136953e426c854542952a48932ef2a6360e289ce426446d228726c9376aa446e264cd264dbbcde0634a912439327f01d4e6ef379ea43a6cf2fb1f613651965de04c99deb393bcf93f52a7289b072c8dda77a8cf50fb13935aa5da265ca3ea1c3a923519260fd46c66a31e5de728077a948a7f28c9b94bb40733fc2e468ba1e519faf54a986820e2fb099c1cc20e2734ca2e9a826e6661455da7ea541db07af946e52a6620e2ed09389946ef1461ac4dcc639a1c35a8c9376aa522076a8deb39085bd672e5434fd1ca7ea1aa970a3443dc28c8f21da10b9099df6519c5134b41d65afd445f242c19dd3330eb1301373331984ea7c92289a8c242e93a9f265085d062690849cad134846d7484e5da630fd3ec0d1351c644cd260454933f9c99e263cbedde033bf476f53a40a5234c6f59cbec08738a36724d9de7ebb47b4a8265f32b44c033c2e82a538466769332372a5c265ca77877a64a53952e4287dbbd26769360ef4c9123ac6c0fea572a6cf925cf207b46c541df218bb94e103d965de549cb1b12372c1e2625c0fe3ea34f91ee72ef07b7084de2e7f070c8cce839f49b469f2e503bc7715468246331b395da709f2a951833ccc426561267599a366344c46e32ed089c8c899263da664284b941de9b0378ee5a932142471b42926ed3aaa5d2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Offset 71 0x8000103100408000 0x1060502e7ba4001 :=
  check 8 7 19 0x5d2366a7e9524c894932fb1498c88d77952ed11595be65e1de991d4ed3e52a4a41964af91f47c9de91bb546166ed23446dda46a15252640fd9abed1a1264dd65032cd3210b59769f29510946883c8d1b769f2a3a89c44c81e51a213234b95e63394a92cc59a647b0f93ee6a939788d3e40de932cce2ed076d15669943846c252524ef9011b09279c5ca59bb54604d9841c55e9340df68d3e40872bcd5f683a4e1ca7141d1a3cbb43b4f64392610b3f9e4934d9527e91a994acc43b4fb9191b519d642c76c8d1b3ec9543a061fafb4ac91ba4b3254a340d26152fb26d0b25c3bdd24392a9312b03074a1e1681acd320754abed0709b95a164aacc8d9d6a32bc440e53f8ed320b338a6c0da637da5c7b978265670b091b9693033e4246714d92e4493249a06fb438819f41de8d8da064f1ed46e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Offset 71 0x8000003100408000 0x1061502e7ba4001 :=
  check 9 10 19 0x242ed07c9bcea3e5da4aa6c768b33a4485ea9593a6275a643b49911372849dea3d5db233ad2a61988a309530bd47280a2a372d452f1de0e8dbb4eb1de0ef425caed5192719084cbdda7aa260af30bd4733b52b0f38876c6c81c8d133f4428899bdfa10989bf5f2819eb0f70a348e8819df3f4241de85d5dc2759d24acb481844606a33a5de85c64ea226e52552343d1a223033b4f523424b3faaa5e1de122895e212ed3f4f548d033ad1b0f0ed3be5e126ef3ad1151c64e21dae53d43be3a7c8ef3e5da751de76a34f20e1919df1340c2066b1c4931d4af9a8fa728394a253379b5320f3093d50312f3c9c21c5132bc95184991e51b0f0769eb493b9c225e71484e177c64922643e61eed3941335970876927338ca6eef072a65d60f69924dde769f325046bbd0b949f242c43cee72c4d0370bf42124c9ee42e932a5c0e2f93f87a9fcf20ed3acca951f536429120863193c6b25511032975c30b04a9c511384c615e7189912f940d2e0214c665929c402672570cbce2637ca5c0f9a8bb43e5da75a5ce2952a50e44444c953880827132cfe5e8395e54bb4e1109779523844bd31208aa70a12579c5112262612f389526741d0e4c52af9498444faef3d4f902172137bbe5a21cca819eae11f23e4ea24ccaa907c91cce09b759c50e0e69b1fcf2954c83b62626af53b52a54cc443857c4c873b89b77820e6749bd4ed076c551b3f6b2899d7314a9c44383aa1d2f2bd527c9de2472d0ee549949389b851afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Offset 57 0xc401020000001 0x20418140b9ee90004000 :=
  check 9 8 17 0x222b304cc1df2ed3acf507aa562e098899839c4e146e12ed0256530ba0a12f5455ca0fea344c28dde839d6a90937790b7aa0e7e8de11b349c4a9145297688dc24f570b96327c803bcd636fd769d6a9084c1ddaf93d61e8d057cdc42c6c997681da994da16af3c80feaf49932ed0e279262083a4e82617a9d68aa362e22e10e9926c93234af7ea42e113249936057c6682552443f5c248c5c9546bb55222e932422352a92bd44888710e93264a938849ccd1543e2604c9c4aa651e4af2452aed7c854a641234346e268d046cc66f3c8769948d4aa6c109979964a8a86f041a299ceb2347f89812533cce52654aa6e9377bec448778b376c6d223e41670f89bb52a236fb3e443d66909f23e411b329c642fb2a5074abb46f43936212ef07dc3d2a0d2fb77c4415efb41e52089c8495a895efb5483bc4c12999c4ea2fb3d5deed01952a4154887a5412aed424ca3d9df1314b438ba4a95efb38be526026e5f379081a6431b88bed073f4f50a651834a543f8de9b22636ef042cfe9b255de185da7aaccf93a8499a5173947c82eabc937d9de3ecf976aa47907f778ef02a9cb29a0bd40f53fc5d26fd4a8769f7410de49bf50f54984262af7a9da023a4cce3bccdde26b5d3f5f224c1dd271341d1b42d23729c43ecef54a127ca451add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Offset 50 0x80000000620081000000001 0x1020c0a05cf74800200080 :=
  check 8 8 14 0xed089c0dca0e30f089c660ee5768a377a3428d1a23ab3395d27089ac3c8cb9517089a347b72a5707768a509b52932e93845d0e13f85d44d1a3d9330911b0377a843f5174252946a3a52837a6c45e6a37a3485244122e98582565261245faa5778485df451178ac1ddadd071125a8c5dda0a592a8dfa85828d1a70bf4995488ca8c46a84992868cc1c4392a0e28bbb54621dc2fd7283a4c67f03b5428d245464dc241227f74812aed209fc8d24546fd385de06d4ca1c952844751a52875234a53f90ea381b9c1de0dd4898d2a50a9489844dba6b2bd527792a8d3f8244c72b132a90e131bbd362149a8a5739329491370c0d0efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Offset 50 0x80000000620081000000000 0x1020c0a05cf74800200081 :=
  check 9 9 16 0x132a9a0b8444cfeef0a507f4abb5f68e9ca790a5518ee4c86d0717d932a90e13e932e54383ea6c9902a5fb034c93631a1cde4a898c0c0df3152932e5254713cb9c263154a9361d42429554966ed439121464d98c28d0a44b9487037bbd3643acc0ea7f26c8723a554add0224c689bbc1dee985a06899ce76b942249b1130343cde839dab33f903039e07093fb94ed2bcb34ca841da635484ae6e7d1fa95174793f8112517daa495394385524abb5094387d9dc6f21d36232e70a4975ce8ca6a6e936ef0fe45d521fdca43c1c0fa83c8dca4548ea0f0921dcf0351a3444c48d4ae52a542425ba7384d54223250a347b265cee510f94894c3d527396608da8b9cdd0e751aa4772ce2e12b2308d51a26a1071b6a86e772c1dda11372a2eed3840ed74cd5520c6871179da4aa326c95728dee72cc22f35468b352a221849513651a347b21dcadd7e818c29e6190a6caf2468744e22dd234121319e48d3f808531d0c8edd4da2643bb4fd7d86f11a1d2a11e4c61c2235f73f1bcfd8984a9da474243a616a11bd667f06f39dd24aa6dde57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Offset 50 0x4000000000620081000000001 0x81020c0a05cf74800200080 :=
  check 9 9 20 0x5492ae72946e828d43153f51a1fadd25ca13ed212554aef2641bc99438f624afb0a18e81bcaa874c8a2e70a234b7526f904cc1d6609933c2ddee9095c5428e5709146fd3a5de8f824cb6f983809936bbdd25301fd36ef529f24a9321d29973ace164cc3b83f8ee83c5c3e68683c552a937dd3c1f62a076a55cf1742df211972b9e060f949c5c2554a49c5503464877d8819ec45df20a5d0ddb157da1e81a553d28439df21357cb9e0652a8e4a24c1a642f904ba3851c0c50e7af94ad1549b9ca5039e571549cddaca1e09595b9d663edf2ed839030f985a0e81903729f687072984ed3ee620ce4c9ca8f95ee70c2dd07f8ba62fb38a060ef7da94e748a541254bbbced8c819ce28d21c06938a4cfe3d8fa4890f03739baa37e84c984376161e60eb30284faa526616ef395d24709254854a64a23c80fe493495241909250774991a4c92a54bece52127295e3c89abe49521281b9662e7098b9535255f24695e3c824df6ef3e49576b74e212577c544264af93a43ca128783cbedde5995e4abb5220717c8929ec6f3b5de74a5c212ed1bce9778e251966528fa48a4ca90a3848ce5295e8d265425d15220e8d739ca74892c55130938790f59a4f07424e576c8c7d9033e4ed3ee263b50e1094bb94873b50f294fb97873c2484be40ce8712f43c250b7ca328b952fb3b50f92812ee5859f68740dfae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Offset 50 0x620081000000001 0x4081020c0a05cf74800200080 :=
  check 7 9 14 0x254749418aa94993851d04b90e8d0a14bbb65e74821e2673cbd6609376ba41d69724cc659cbc24a7498e3aa377c2450d4a12f959264395f25018e871545c561270f97a272176825ee192c2428695a0824e87217691a84c55de24d52fb0fe51824e26e14c424d1a4c9d270abd520a38b90ee759876955094748bbedde12b0b08773a65130978cbb442dce89b85cafd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Offset 50 0x620081000000000 0x81020c0a05cf74800200081 :=
  check 8 9 15 0x7ab85091137c966ed076ace56e71e46f0519e5da9507d509ba0ed839ea3cacd2272842d66519fc147336e87ab75da0c67f7d9e52aa50254f2fb48cfe4d8a925409585accf64db952573844cfef907acb4f6b350a64265f63b507424f93ec9949485b949573883a5448d132cce234bb5091e4a56ea1c26d2a7281e55f2f29895030a55eb230fe4a93643a9425f33438f2709ca919de10f919fc48d0e714abb4c6043aa60e849caed1ba3b542728a2489c2f9048cd6722e9c2ef89842626f93d4fd1238b83d5f2dd7694a84c1d468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Offset 82 0x16200805 0xc0a05cf758 :=
  check 8 8 19 0x2cc0fe6530a548708928a0221e5e89c6c42d0e2167f39c8b448ee59a041fa9b989da908404ed23a6cae0c6870ed8dacd028506f3f824616fd405163e84863a892cc95244771cf0743c054ca689cd512512cc95a093348bf47d23a5061687a2659c06360fb0107eccca659a1ee73bc3283f5365321c85404de0de9b3e941059b9d0f299942ccce6f45c2d0276ba439c1126799bf507309d280811aef7e995071cf010919cf19468e743a04fa07d23c6c8148ddaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Offset 82 0x16200804 0xc0a05cf759 :=
  check 9 9 19 0x11ee58dc0c254ba0de85255fa11337a149540d1e51be45180a2e98dc360e0ee4360e9526c3ba3df6ed0714787da5402ed16529544ce2045ca52a89ccd03245fa225466500bafba2c8533394ca4880cb214a9374542807122d150f43666952449b7e895519cc0ba65214b621c1fae52ec4cde4a81c4da429425d01a4cf21284bb077da3df20774a97421a95839467311d154ba155d234874a0e514292a8f76a4c0874dbee52768457e848bf448bb5d203496c513a4ba3790e5547821d1e50beca3028e66e52dbf47d83ba6c8723c28d36a183bb4fa12581b94fb072c4e8a48946fd11650423d16917eba424a5d092917152ebed1e51835a3c9326c46dde73a8dfb29242116b37e9361cb611167dc1cfd2440d361929210fb2ec9513819fa6b478136532dc94fd39546f93288b822e8a5d26c7390c1cfd05b4d94605d328df6147847974a3509232507d9751e4d90e459470d2263be2a0baa10a12ea3e4a0bb2b83823dde17542458df257c9d20838f4e204dc85ce7c9446f20d14246e973a4a9781472b99d15f25586bb50a81016840d04fa1a434c047d4a99dfa40c2561686bbced0948ce2a1ac73185da50a02fb1038ba1611d72c5df21178996dda1298bc54f94352f7dc1c3e4ba4392a08099495249cc5340c8124df6073979749540d1321e3606fa098412b17a0c048122698be5cafd47824dde08e7399df273244a108181850c0cfd77a020fd40a026721dce7d1137c84561a7d254a12965461b1b83bb5468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Offset 80 0x18802011 0x302c173dd60 :=
  check 7 9 14 0x12520a048d2cc9b2540677cbed0a46a3c7380fb193fd2dfea30519050a0e29b46491214ea4aba41765645cf97f81f68f2ea55260faa3214954688dc8c39d0b153e52923474936519f50307076a14820eaed2352a1d41f2653a902478204ce53469ff1709b7f83fcce494684063e8d409f41c285408475fe40a33073e4ea46bb54609bc2c4d9263890aff8e9d5d2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Offset 80 0x18802010 0x302c173dd61 :=
  check 9 9 18 0x4d9014865e9946d0704062e4da553211386c95314d49370bf40459f48a6708b9ad1324cce4db85faa504b62f134a446e263b91245840cfa44d054ae17e821cea710814792222936439f5da6f0e13290e092e180845cd665049902538b880a1cdee53eceb3b6322268121c72c042027f7786b44c8770bec39602409c28f0e53f90e1c2e5809229908dbbdfa011476ed919fa7799d02091b94fda0a3b193ac998092270a8cfa23a1019ac6438501919f546e50a38e81034d8c99d4a3a822f010ea52a371333bedc27c95e72bf5121faed434eb394264021e9a737fc1d32e53ee46779f27ea1f014aa3443874ccd663b912038cecfea321c6f09b4c902e98d8892cc59a1c6f08dbbe3a40ba5161019797420676a303a9cc7d518ba57a251a41c8d8fd3e91aa308a88751a4242932753885196cfa46c34435de11183c34fd388b221aef42823b494aceb073bd662470d3f426dfa6f3eba5da454225d24c937010246168b74946fd3ec264ef74888c64fa0a312b83ba4934145c282ef7483fbbd468190efd44c6c116e928e7a464653e91a101598b34499c9906744a02a3032ccca626a77ccd6651932e97e843a8c22ab3839dee976a054a08532a2c3f6663f52657a0e89264839f27ea02b31da16c8d031c6e66891123eacc166513a9c49b7e837acc9b42811b9e9366f869f532871da1328759847636869d48d11a529fd01448409943bdc280a344051a7f0e1469da119248ed028da1cfaa372822e1a48886c1c98a1afd499f6f91d2091749743fa8dfaa51217da460937ca068b2160e8d9d28087cc050d7294a067428e3314040712e9272943d1b98a0252a2dfa991320e707194a507f9ba8c937e9230cea326a52bf50780a352ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Offset 82 0x200006200801 0xc0a05cf75c :=
  check 9 8 15 0x77c4c2241027d22c4dde7a90f190837291a0ed9eb952a8cc14116e53bcb21defb4d841517070e583a6dea106e109195e0ae540cef3e8384f21fae1379de33a2ce544903105709ca77a068b0fe9b121458829fc3ca6c8d22dcb0750a147687ac0dfa88872bd4395fa409f52e1214da5422d36f538501445f60e53f9c25326c255ea113256a27f08b41a270b72c1d4299070b94fa3090224707768ed206ef0206539ec5dca7a88cc8ddb0526506081c54fa449da7eb84247073081fe568dd2c9b769fa95236ef09cc04fa7692a4083ec060a7eb951a10344dfa80bbc09b91c04fa76b947a87ebd501444ef3e87aa573976a552ea308ccad424da6641a160a1a689b82cac46d428788dc853682bb4fd4a91d0067b2a0e264dc85da8da3b19778809f43ea6481099c8cda09b9ec8d1346e027a93303e98e82999264d899a0c934cc8cef8ea84051cacfa9b4d4fda0c15cae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Offset 64 0x188020060001 0x83028173dd700000 :=
  check 8 8 16 0x1f62aeb0469f5cb0141c4dbb4e90fd8b83f4ce873e907769de07699dde83394206fd72881ca4ed779c27d4b8f20ef384cf1507f4480e141c0c920838bcedfa7799cfae50e5839deed46c6409ba35128094e2e5992a74881a5c1018399dca8d26ce121cfa2cc44d1a4b9f47eba489a0e1672941889d252e8d8f29576c144d9660ca7f20e2e4c881b849b41c40dc3051198189b80a0ee53e820e0283c5c40e2e83c549bc151a232eb1254a9064d967073bdda39472a1c928466a71f41d062252a7488ca25de6725c45ea62027d25489164ce0b71772c0c7482652a7f21d1270c6dfae703be36677392311b94a06fd445074164a72846ddefd40d01445051fa46d3646b9cfa10791c15dadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Offset 64 0x188020040001 0x83028173dd720000 :=
  check 9 8 18 0x1f71306537a1c8b41c04234d64388b0831c8ca72a1dce0b341a2c9740e0a0fb40dcf390634392e898419ad1ae53be327d08d7782350717829c211a6b414877d9030879ea0cb308343c04ef73a244b844cfae543a0a35849e0b0b1ac874bc20a8b29a068991a37c6d1259b7444dda1063ed3c896e8469fc3762e06ed8e2f4f94a4a8321c977d81f5075346dce9504cd0673c1dba369da1f41e63245a2290b7408973c6d163fa264bbf50177815d366d0829f616971fc8914202f9f46d85ce5064b8f28b728fd085c3cfe3743761677c6ce737a6c7702a8fe5f879de7e8495fa80c2d073bdce8b598ef0829bd0eb3394728e7459dea106305fa0c1523728282e58cc2dde7d10608fa2d063792b0b44d258291909ac9527859deb346dcefd12e0c68321c41acc973788284a4728321e1689b9442e52ef46cfa1cf1b1cf074450141411944bbcfd99889418fa0ef948c5670b45b7439cfe2330739c73bf56622c9777a42ed33ba439dca77872c04ef74812e53a7a2cef48dba22c48e7a217053b492bf5073bdd2e71e440e9e7ea0a7683bba44dbb50391b75661c31b06f368fb6e9da3b5c2598e73b60f0501372390b763679073c9cde1014da2c6f1fcda10b45c05056e905769dee950a141cf01298144a173a47013e903022e031732833a0c7f25c8b7790efb394e9010380d0512511967a4041f64b0308f9f692b343888a0d2a236ef74b9dfa1428b26c136a1838ef07e996964da54384ef3c92aa17d95c242ef8b92a2229b83a1e254e97eb9dda99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Offset 64 0x20000000188020040000 0x83028173dd700001 :=
  check 9 9 17 0xc27d03ecc68d83a543ed2a1cee54395e1bd1659a24105319bc414e53c88598cb337a2c9b4488b0a206b319bc7945a2445a6c26dde08f417ea0a76acdba174454ba79374ed1f48190b598c66f0e1369fc9b50a1407e94516e7448769fc9b4aa4a089c0cff1d091b9cfeed26ce150a641db1159899bbc9573885acc3fa6c951ca0a68b26dde7ea0a4aa25ba26c243338eb74b345423add39d17073b40fae52ce83053c86320ee53bc20add3b682b301bab337c14a69b01be534f225ba8e88ec3e0e0b387a17391760a739da8b50ba40c2952cdda2328d07d8aa3a8c9ba92b9e0606e985ce953b40b3289c3413e9dae582a8c079299b5320f26d082ba4f246932e543810add749a434a342830b8085d749c2794595e0104d2856e9ce510e999bbc0439848edd429464cb953608b37ba4a314604dd3ca79e6168b21c91749dadd59883a8c768ed1da8b2bcb34c80c2ed3fc1d0126503518ee791ce1e5468d4a839dca7f07db850b8288bc1606998c61157797498b84ed374f24da2c10780a064b23a8b26dca1074a9ca7f3bc9b76a6459876c8418e1683b9489bbc48accfe26410536acca67f1dcef06ec8dca854d826ee5a0a4b43255330c6ef3b426f0b3be3a09ba7c2dba76acce745ba5425708b21cfa103a7bece74a839d2b033bcb3448515bb07404318a1769fa95133738511169b1dc7d254916e822666e77ea2680bbc11d3ca2c95245ba474dd2460a216dd7ea0e0979b60aa1245dab3748255cf032cc21d2a598f29b2bc0baa139dd21ce95384e926cb37e8fd385da8b4c87391afd4049b083bb60a20aed6e9320ea3c99c76883bb4fd234dd309127f245ce95076c15036eacd4665 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Offset 64 0x188020040000 0x200083028173dd700001 :=
  check 9 9 20 0x394c27d2cc468616ea0a88a544581de5385a0e8b26d062544ae0e7794f03799c83175df3352cfd43e168b6e833b9405d77c2dba82a1e8b254f208345c15221070743c116f585a1e22c8383a5420a5d1054592a6d3761676841a2e0e48acc0ceb350d1641bbd42e90fd4aa0607ea4516f507f7687ed0506957d8ef020d2a81c1ce93f966045a56566d4b61677bd43edde4da1e45bb542990594183a63283375661076e91a107829fc8d3c9227ebb52545c994aa8c404fa12f829ceb3050c54dd85bbd214051643c2261680bbc1de8b859fab329826ca6790ef42dea42dd2979f60d7177e9da8b07521c839284dbedda08b20e03177ea543a485b9dfab34c845e0a7e985133a4990fd73acc23afd8c9ba73bbd46166871de8ba06954650512a1dea1089ccdf650a5523485da758a108b90a2e59c1d033bc25b177dbf5ea9904bbf5032c936106839faed1e5172652a1fa41dda77a0c89b7566a308383a1e3741427f95bb4993d4fd4a87692f87c14286424d90707374fd1325080ef3322d0f509b4dd95a430b5981668b50819cdf33455218e85151721145bb0b77ba65265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Offset 82 0x16200800 0xc0a05cf75d :=
  check 9 9 18 0x2cdd28b3bcf908b7c8e941d0f4d5273bdda950ed7c916255468d09136810b2e9250b0373859c9d0b4d5ca4a807728bbe4236a150707d82a540e731cad2a8b849d2b2b83a12599217795dda147033bc5d4d4919351bdce13741122b3255d3053ec2267f4284dc25660e98ac14713bcfb4abb4ea03b517438ba068992372822e56ed48ce52b93707084bbced248339f5caa346c6c8180c695b29fdf62e9ce11359a2e7790495175da4681292a93e268324c0f933ca5269526c8b095a28f9255da11b8bc15211e4107438b8fa957381f68b053e495729ec174ed1e62e4aa0603dd3e434349d33425137c8545f672c148bbb5038da160e05d7ca141cf058184dca5de8089290aef0ef429264191246c4d03103a2c1df309041dca8d4960a9484ae5309778455df294b9f41047d89a3677846cbc1369797bbce78484968af983bb5460da6f05b62a55458999068b3ea424aca4890a34ac1c45c050924e46c2ac942565585a2c9b48c26d0b2a82a9050b095991b083a0a6a8da8691a2b0b44dcb050e251566909de2cc8a8519674f42bbc7d84bb5d2810950f577bb51d414ba289070ef2a974106613ecba954990a17479092be5153bcba22dd2379542e946819d2729de28c5d7ca14081d0e0e377da55021f279076c1c6a953a49b0a38e8f5828929b4811bc777c826e16ef415d231083bd5f2084be481929549546e167684abb51d0772abe4e274833a4c3e642f5779742a8a3175022c8ee0ef1d3e5de893a8839b441606425f27a97422efb49a54ef09530902a305b51a6d1a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Offset 71 0x83100400001 0x60582e7bae800 :=
  check 7 9 16 0x105768a2e120a933a43fdd23c9da05583c5e0a7ca04113969be36769f27aa0e136ff41c3bcdf377492e990793a4ae5184d8b5091dae11560a85a1403dcadde3f8f936cb43be5aed4ca544c92524a7aa665a8ca0a05f4c8269eb3374a0a929b63a8481d26f36c7414cda993e4a341509449da20c1330b77a367c9fe82c4c9340c40a8dc275041c1e2e84814d0267214755192a4c80af1b84a8d368d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Offset 71 0x83100400000 0x60582e7bae801 :=
  check 9 9 17 0x972460fae9829de7aa8c8988e9b4ed4593651a648d04b1bcfa082e926aa342806f81d260a3ca15c211382a140e73f8e247a1a33077683b8415c241768da7f125769d2951077483fa8dda379de9b23a09b919fd463e8f644810537accfe1bd0944c75d2653a80ed3da54fa4da27071da071769f4ce0653e8e4ed3f8f6a31bd1a09197e3b2d00cb213a4df0b59a26ef39c91870c8d464aa270327a05736acd1345cde384849fcb31bc42cfe9b91c0441cef44e12ed4cc6c15482919c28092a3b42030b3e844e0a8c93d1a769ed231e42028582a424aa2681c6e0e49411370c8ce79e8970ce953ec04f9484485f210b3d84bb5320638ba128506729819e9b0110183a6d191c6128d264029c5e32494688dc0c3be5e91a070970846e330782880a06e14152e7d0418c877b9d238d873c6e0a04dc948d91a0b454660e7cbb5461019a9b509026e0299368fb234647583dbad2346d1304e63283a08892aa0e154c64dc2cfa36c15d28123a044c5cf541481339551a4a80ef249163a992047b09922882cacf6e103d63b1f414ce8d3e89b26a70a030544c8d022e665396a64384f63b41368d20602e1919dea38d8166572d07d4ca0a8ec8c255320833a9fc48d13a899c63415464742665a952a305040647512490220cfea33ea341067f9189998d0126483519269b0839981f506991ec813c84cc8c7b4aa270b8383390a2372d48cfb410fa19d265192b47d3733095cd51b41c9b919df0906d80a128123a147358d8205367d4761289c1427b093ea6a9084ad1426e470144cf596844a8d1320e831ec41e1677a6e7a9f44ac4dc8d26899b48b8ea65d2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Offset 82 0x1006200800 0xc1b05cf75d :=
  check 9 10 18 0x127218ba1e71226ef3849b0957d91377a1e46936f9025e6a4da04ea136812cd0a46c241153a8fb1948d020e733a0566226952cce782877b9df2a30eb7383bcbb214b4e17d849a54384ae814a4b38780a67f3bce140bee261f282a54709177c9de81518255d7050ef8bbe48b10211695040c4c93328eeef2e91370bed1f2508f9b94608570c146328e4a3889bcf525031c950b0507b2ec85161133f9ec3fa8c8f23495891cc64282811e0b2b4c66a46bfc1fd1325916468c6fb4a8429471307b0a3929fc9b42c156626659cc51328c3854626d1a3ec6426546478a38cbfc484c689825e5d3aa3246c4d1e4cbeddf1b03ee2a3d9ce7ad0ce20a34c8c65f24e20b1b518c67f9ec7723c8110f949fe933f91a2267b2471b42428e36e7474415024a9132555e48a344a811f2b4a4aefb8a80db3d94a0a958dd0c99a13198b842646a34145d0e7918ba10f3f9ec992052b29014b82d0c8e7b2050f3f807b4a94725a59fe2e4da331b59851a6d13098c5e6687d0c94c9df30726e878e221f070f649c1443dfe94a2a93bd41cf2983a0a7f89924cfe7d0ff4b91e3f894c1c7f3d4e711b9abfc8f3da447fc852a03da46371339c338fe8103dd44fe739368523626b1b4a52b465373f8949ec42a6e1e73c1426d022a31b4a6568cc1cf559846e6e8ca0407f23cd63647841d4c4bd26319472b141a7c6d13409d41171b23e6e8512b8e804dcd63a6d95a9e329d448626959680af099591d96852e5b2b46e6a758cbfddee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Offset 82 0x6200800 0xd1b05cf75d :=
  check 8 10 18 0x1034788573c6cf90f90106559ccf5ff1707d81b9ceb26d02a3117195468591a7d88108d12194c2d0f46cf7070469962e08d40cf4faa37381162a9748192840a8c9722c931fcfb2b74a544c9d20fb0507d9190345966042dd2552e99c611e5063d946994a899146207231652b0746824e6e9512d4a8faa31253e8414f65d045c2e5a990635794649a352b07094cb52a59ba4ca0fa6309199cfa2071f4ca0a953e42362e08fd051a82cb44b51b174852a2670b28df307085a65054aba5fe03b9760a51c94106f983a34993a48b08330925174ef1c4e93a8f62167119c1d25533a0c41d268183fbe53542df66d4c83b9070746a551ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Offset 85 0xc40032 0x18140b9f41 :=
  check 9 8 17 0x7a9ce42490bd4e74e9ecef10b246f74387bc2c436471b77a0673838bbcf74ea7ca90e74281cdca869ed1b1033d952f706991bbd0e0e5399ee1cd52870e7868e610f39c0c672065490af7439a52a05b86bdc8588aa1d03434858d9eeef39d3f11088a8e1a21b03146890a184a74a921421b03214a943913117b82850e8690b254bca3153439094353e44843c25422470d4ec6c48d0e03ca14e71b4353e5491311779d420f1d3a8f62e8de46c48cfaf70f74f8dee538851bbc11383c74eaf73d5420e711236399c481824c0c2bbde36a3042caef7948a303fc661651a12ef41c28e0654bde367aa850e246f706f8d9237ba0e073819ee871ee22e5041cde9d2068727ca334bd52ae10f72da360fea342821a5713ce289913399de57a8d121fc0e71b2ba2442a8410732b86266e83961e52d4707087d0c9ef73883dcca3a97d421fc0f728cac9e3b9c4a144a741ee878cb2b46d151cce23488dc1cf770a54f60e675084c1d4620f4b7b8e67105f11b399ce71185467ba143bce611b839c4f6578838cc52e0e779c4593fa54a14f854872c1d473b3dc7f27ca11cc1edee8387b5087b51c4c4360e48c7f1edee1de731fc454ae41ce6714f841d524299c227158490a54a0e7f5088ac3472c1ca13dca59ed1351c6d0eed096088bdd5f2740c216f544682734f8de09d259dc06157bdcef0b49cef449030d221657368ee38aa479037bbe360ae86c6c86a3687bdce75499c0517ac2ca938606769de0d7410e583a1eed08933bbe367313d0e13ae706137bd4f7087878879cc9d04eca64ee78195e44423a84d2c9e9d15dee7112a12a6f7a88798424b0f94abc43d5e9d434577b9cf0b04abb4e6579ce7a9ee0e589c0ced01c63a8993e96f74eb84f699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Offset 81 0x100000000c400301 0x18140b9f430 :=
  check 9 7 17 0x4660a7b2462467d7092d529322e8f70720a1433504e9c60b192948b0458ce3aa902569e8b1984648f3f3db86962225295c389c211257528ea8b2749f2d88c9c23754a7f06ed0632233571cd0754839d05c287254224ae3f93e8c9ac5b91c0c0e14c95e47a5850c660a86854c35194a4a114b72c4c52d0548ce5a185754845e2b31415c29583bb44152a18d123ca063f90a2f88ca2427cf6318631ed126ec9c8b1ba1ed3e2f913030c6852d81c47f22a322b93e6b21c8b2a41fd024e90ee109f0fe85358466228ea1c88a3a6b54a4e2d98e6e10ea946489214465da6ea02812751d04cc06921013f9ad0a26a6ea1c2050a4492a6b5493a2a441d3a7f15c5b21d2781d042a60e8ca4e06ba0d5d4741e066591bdc01ba6b4093243d4e124722c4094b01a583483ea050d4f9ac8717c10aa52049f3590e639b815289199d440a7c5f29cb62071d21a4053e0e29f3f8c633a044fa648a94b80834a3b3f818dd7ba1c10d44a04ce0e223b014350a4e9cd3e5396c7690a8e87f86a2a53817c8b4147475266068083e9da86a04954f9ae46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Offset 81 0x100000c400301 0x1000018140b9f430 :=
  check 9 8 14 0x70b9cef23a449ea4c8fa6ec2407f919ad3e2a4e14c90e11132a0e71384f6e5070bd47f3d888a0af71e53e2a5ce095c8d3ef708b52a0ae73d4fa1ce996ea042860a889c2728e17a8e514270bd4e741c2860a729c21027f385eb3d2e84ca8438b94a514af53dce18e8529fca9070a553e730834f89f20ee1465ea41d2573a04fb2901073f88bde0a6e9ca2227b1257b9de08b77b7622429d422dde7b9ea994163a41c1eb053da56f73743ab94ef4f9254142050e82a2d09079424f609e6b1ed3f27088a3a874593eef038a04991947541d16a973c3447516040cd4e30d3bcdd1cdce1c48911970a7c69264a54a50d7284c9040d33f82a5281294ef0d2e17a882d6c17cb68b20d234ac5086923329295024cbd40a13d9fc8b8e932e50132573d9c4cae711d45bbe4a2472b102106a548cfe4cbd40713cc64a58eb94e711607d3a94b19285ca7392a1294094a5727dea3db860e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Offset 81 0xc400301 0x1001018140b9f430 :=
  check 9 8 18 0x4a420a5d49c794348e951c23853a40a9409da5a84e222e9d4a5152a52a86bb4374c2548869c4952a47f8391602baa6430d4148e885849c28c815cd63fc9e0b259bbdc9d841a75291cc874adc23f814a832ba74a927c5066672a1a54ced2b1fdda80854c1c4367701738851fca97b9de4850d095a04a59eb848c9ea4a9ca86bb50121a08938a051d294991547312ae180a0ee708082649f2f474a78693f27adbbc111578ff3741cca24b11375013d4384a983cad0540bdcd7230389ccf6057c9d2a86a0485294871c30727224f0d38a828894231a241c33da58889332786a0e070a567b1500aa67449ee4f0d3748740c05ce1520cf09408ca4ecfd3327e99a1b11012cce43cee662a44395e8ca04143093fa7697077684442664e09973c9d1d88a7253c36b66b77886c4420425c1c9d91cac1da81889c294a329593a839edef13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Offset 76 0x80188006001 0x3028173e8620 :=
  check 7 7 15 0x13a3f10d9299c5484350a54c2c97c064621a893d412f6ec2e1a19636677ba068727c2069f9383964b0d8580f33d1ca5406ed06ab2333a1c898d9cc21a9bd3e4a1070d4ddee1baf73d42989dc95cf0d8187308980a127681d553411966e3995c84a027682b9ac651ce6e8719c8e8256ae6954a7212aa980a120cae1476063989511d434dda7aa487225031cc79859be368b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Offset 76 0x188006001 0x3828173e8620 :=
  check 9 8 18 0x11b1412867a89c0c672bc278449cd0d80b9c4a4f641a4a86bdc8e841e1a6b91a52101418f70720e7381bd488844e23252850104d696738db750d2760607b44c9c1ba73274f61cc44ce6449ee4f0322dce11172d349d3742a31d9288e93b25849ba80a1a8882469d84a026ec950d446073507b86841e967b4e8ca08135a7d5e33c9dee043c6e1a731138da1e88c1c13b0f958989863683a2240a1af7769c429f254350e069929ba8d913114a86d37425edd3b9131b06f93a7281c360211d83abd0f13a8684861b4f43a5295886b952a09594a3b254040854a926b30d3748b88c0dce08ed2e530343c40e5240a549d04ecb51d3c893ca4814ac1d0d0254f7273990f4583d91686934a104364649399169543d0157cbdea12ae508dcd623312049d10394a6e103949b490a750f102a18481b4e32912988a425099449275cb25032d064a50840d24526a250c9612dd11d3766240d4207ba09453a09490dbb2f0dd9493b2540bd44084290c894390645888a4e479681c4194e3259892c216a2816ec35ef0b06ed050e2371d12b114584452a38a1a8721a6ea2ca58082229545c3485a0e40c04dd7388b069358869c516957686ec35010ce810813380db2992c441a69e83c36161da80d2c95434814dc2966f0b04760286d4cd6678da1c2171b6ea0242e1a21e6e4090d08dcd61a8591b88994a53b486a050187a2deea9057a046522c67054cde221531176a55ee8191d0678d902f709eed39d4211d939cc8b40c44e7ae54b4f712396822cf7368bb3d72a3b1b8093a0f2819741ce7a284da819da8111622c4c4f245a428383a75eae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Offset 76 0x80000188006000 0x3028173e8621 :=
  check 9 9 18 0x27dc30303850e4fd2e0682c6c0df1d8992a9d43443e22475421093fc8ca3a12e14153a44911086c44869508ba3a46a14250e10b70a843fa549d0fe24b274e94305109939530d40886ca40b98ed2e8ee14443f827616a593e468da2240c153ef720a082a54e68107382a7d5e9992b14b4592aa909f948954ea0240972e181b9c256f75c9ce8c89da0d2b46c8b434226698ca053a15c8690d8da1c8b4a85ca0c152f75ca049511d72916875080e51dc8e96f70b622f4b4a4f73fa471b4fbb442dea0e25d7b9ce07d389a4b98880ff2b82c9d03206e710f3fbdd021cf31131389020ca815c8e67f768e70f5949018d9bcf712973c441ce7d399ee3fa04b9022e2f151ce36ed7082bcfa7ac34b91cced0e1398732e4fe7ba5440dea0ba712e4b6419ce1dc495ee80972869eb0b1fd1b3b55e814f8f70255eb0337b847bbb4af0e137882d1dee1c28776c6c1ee832b8717683dd06573b4af7092a448fe810e18195e29604f4a9fe570f094a27614662b1b76ae5420a18cd1c2071d8ca4e858baf70858fe9540bd4e709593886c9e168785c88185abdce49c12a8193c6ca5c2d0f20def050838c88dbde0a949ce04e63b13255cb030829752a908f2f53783e92a509cf0540b848da1e0b91435cc4c9f0f2bd1b13138942953f8f714b879297ba5a8dc4e320e6b9285190899c49528696f72bdc2ed4e9ec216b988850846e027f2a54ab98ea1a04d4f9c4a12940fe5d4a94252a043f875205420b67f22d4ab982895821a9540bdc738591705295ea2e41014392b0345aa50b7389f28487102204f61d53e0f6815094a7f03dd16718691250a3a52aa5da85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Offset 76 0x188006000 0x803028173e8621 :=
  check 9 11 19 0x738e770a330346ced21a1c5ce465da89081b9ced9580be4f81b9ced3ddc22168b0e2e51fc1fe4ef7384ed328459a40ce8186b9ce5172ed44a5440e1a39827a7370a16958ef032bdce7688cc2d1b7ba7c6e9218e83ac761a08287086d1692812243e8859d5721b502a102d98c929f090ae65640a02a582886a7c952841a53e5491250c7407f85a1d725080a943cf4a722e3ab9809baa5778870652050ea127c0fea13682561f5186c14a912b6e8870f611d879ed42529532189a0a0fe4dd3f51102a986bdc1baa127e121bc0a9979a50e95039a566e9f2261aef768496170f0d20a99ecbc9e8ca691ed0e12c6b1ed0244a541a48d88954a4e46e1645c75055c902a508dc161a1c5029f08b95843e167322e02848426164d50b459cc0f70b4f9165389554c342561654ae606e70953f902022553378dbde1a989baed05ca94fe5384350e954749f85a7645825616459cc255024393e7bc341cea54394e2d916b98186f06d05ccf66e37a4641204a7102349da6543a54890d247d0e53823b3d209bd16a510e10e7111591a54e63e9029f8dbbe2285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Offset 78 0x162000901 0xc0a05cfb080 :=
  check 8 7 16 0x22e81a153543c93298051a84eb3325a14911de93849134cc9b10a792bc9310334a54def9216206f53a4f98b90301ee272792be4e50eaf53a4de07b7c9ea6f4a922b103e4e32b498e6858f706d9a8def539ce93e404539c2cf99889348bf40e562498e6ef048be509728395f3133dd5e399c4f69912a2573f2562d90a932451b12950922909ec99090d4cea16d2605091696399fc9924495214f7137b84d6530f125518a399a5e26b2f878135a3c9696879ed2b7bc4df21d3133d4910e9879ee9b045a29eaef46612ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Offset 78 0x162000900 0xc0a05cfb081 :=
  check 9 8 17 0x89a1c3c87ba127e9c50ea314b3d93e4d8eeaf42c3de460f69589837a542a64af7859fc10a5b498de43829c2c1f252bf61689c3cef0a585a3a7c91d8482963ae950ddaf73f91310991a3a11d958d64d984a949bdcfd5787cc4c89a1243962f73bd461134cbdc09b3da64957b9faaf21c3d8919ee7143a8d0b07c820bb5ee2e90e7129526518fd0def9444f70617bbb52a1f32b01c64b0f95962f73bc4269652c2d367f949941db4b0ea769224393309465ee77a222442450e58833a1caf4c9ac1bd2a519221225b265ee7e9ee262a4123177aa3a72ac60606f7eaa40fe5d488deb1093a4532037a54fe6521c990874ca449f7c9de162912549f08748a65ef370f645d2a4383dd0e995493e3cca6167312558885c25325281c50e395225782a66230ba4de44e2299048ba4fe4c95e5190e8190aa57e810aa1246a27f26dda11d54a1c8523a8890a3a9cc5094a4a9622944dac4914764a037a5563154762e7f0475467588942489321d41d2453fa6c4cc8aa32649176c240e6911fca388a520958b9fc672646f21c8552bf45092a548a516291284854764a1231184848d22874cc0dde122b14a426d6214a0fea548984a12a48585a4672c951d0a974854832a9523357ea6411d19a1c999a8d6778f626a912da4223b479b854ca42544aa1c993887b488ea50cd40fe7b21d360fe54904af4a9432187bb5ef1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Offset 85 0x1000082c40010 0x18140b9f63 :=
  check 9 9 19 0x20c7b23a7443cd64e826562912948ca9ea943840a7491464773dc6c2c44962e8120d3a488a9037995320f25326d0d40a75fa808022a164b414745f4caa4b113208e5f49495409620b1929ecde9d8d8b1092a06521632582a74a94061e732020f695285ca5c895c153a26b0520a9b4ace592806fa7c154ba0a629d8b84084ad03414e93e4d92305446121434f404a7a6c950a99bcd40a129c15019ba32e5484215422154a5892aef0274e66fa4a6a06f4da949d434917e88506f94a749106f589522154a409229b285df2503da15420dab14a82c66f4f5040a7059b8de814e81428529cdc4e92a6f1dd4b52c5c26c2166f0511742a05424dd2745d3a88c2636052cc5fa9b0df2b484e5050c960a8e9622742060a8552ca94054b1708ecde0a88c261e7f048aa5021ca7124aa9435325c81e6524f45c92aa54a4d8276528109d379ce849068e9429904197c563391d4286f20552a526dde077cd5325d04caa4ae8114f3bd5242a947b1054085752a222a454a942160aa1274a6152518c815d32a902bbbd3554a949d32cdc051a0cc4612e481a4a1a09d39d060a0714e94a50c144eaa66e8082a4e7414a477085a0a929ac15018b84da84a50195331d52902a9275de6f8d813a8194bf44953a1022ed650950c1426e4a9492582a02a54751187a2c102a94d9064284dac4204853fa8458aa41428158a74194195523a9229b589720b15c9d54261928a18494a274a12a4508a1339224e97209d339948154850ae49d2050aa545826e828108552a2c7312f9b9028d93691032a951639c742466afd4250d017e8273428815284c636869dc236771994a40a2ccaa90e2077194f7251d5625490a212839192221a75495021032552a7532f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Offset 85 0x82c40010 0x10018140b9f63 :=
  check 9 9 21 0x4544bea22722b27b3f95e9d0769fcf645a72b909d458de50dda58a6d090814e95e4882153a4a9227b8b87b84c9e0b0f0b976a3a5883fac4990a990c742a642a8bb66e1dab92761214b514cc9902e6864dc95294365e8ca12ed87bdc4c843a6c2a50a3a94b015189926610eb121495275469b4edde82886a6c21b2735a561da84a7529434b14dc1486c061e02a4c2b926c9d2664a09d90a536376c3c286a309465ef2312b0a5a8892d8d1d8b818e867b769fca782a1227447686102a18490d76a7258c15014da325485ca04a50496129d4094b057e840ca51d058c8e1e7ec954129487939528a98ea6a86a2d0108ec8e4a0a9296832380a1a9a872a95fa990a89533d4de4292a868c84865ea9545194753586bb5ee1524e4484f671091a168a92a3281264038a74aa574090e4292aa92e5da9aa2221c1d50ea31ec9527445d3a4a9367f58c341d63a8888ba74a176c249a893cd48b2154a07b4ea0404f3cd2e6240a9652fd77c6c1358ba564e48946425ee768237413789d84923051212453a52bb4fe4c9520fe51c9d3346ced048d153b0909994921204612448576962f77783da0429503057e87e8a12755e879ec4d542528de4ea1e4c86f7e83b696f73f5531b3b846e8e7b24c2555e489462367b22e950ce0ceb13fa74a32bca52464f052a40952ba84b924dda12aa1264af244a59a824e3a991fc810b99187f1ad0f8d94251bb55293bde5608da1ccb25049cad1b7baa40a948bddda7ea2e49a947e828f173f8e641c9ce54fcaf28c48819e823d4092709829ee0909a491928a35292641bdc12b3fc6cafa58e70576a763313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Offset 81 0x100002c400101 0x18940b9f630 :=
  check 8 7 18 0x48dca9908fb94f93dce792ac40657aac632549de0555891719425ce227431eeb1244992a5f2232e77ea0a8100f7275094a5b82823a7d80d052591858c44035a662292a3b4152a2a508939ac4664a3ea1c9958c8dde7e82a66a52d2c52a3a3d96305163110a9294fa58853e3aef4053284c8dcb1b04c4ca72c74e74c8409f40cf1b1ecca1533b1ecfa8711b1edee7387b0878d8f66514dde9958c341ea819a83e9fd4a294993dd3e778529fc733bc1de7f1cc678ca1a7d39477a65622568dc9420caa3f9f4388fe52a2c10252d0495ac49f1ee4af53f4143413d89aa471b3a8915294e58b960a0718cc14a52641c60a5893252852a440fa7b82a6a53a04b18cc9408152a2c7b29e324cbf5ce133130813e9320919a995cf25132fd47df29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Offset 81 0x2c400101 0x1018940b9f630 :=
  check 9 8 19 0x13e852448b2041f325408ea4fa3a26c7f5889d49e1210d3ece40fe9d2c4a52064e42c960b370655281fd3b3910b092a656264928ed4e922439330904892540a74ae8e8ed5283f9cd6243c153723040c140e6572be0a4d9fa9d07d82ac48b136489da45a94852d8175630d23a274a52c50d204fa45c166e26b25054a64a5a0c06471b03aa753609ad4e5e8143602e709910e24a7f394995892a9b2761a7b84c5320e67b0979ec82810f6997682148e32a648154a220cb1103ec550e152874dc8c5b275630d02d9cd3a1334b48475136a1455da8ea230907b3987d5492a09540a6a4dd2d3201850e991fcca40d2d4a21622fd8dbbc768451f4ea46c1ce733d9c4914c8910e57ca655211b76bdd0539d4a1ee7ca1c49df2739527d0309530d778ef1eca97ca65620657c8494b273215029d07ba94fe77843be51b54bb47c852ca4102674e9ec870f71b77839a147c83295cd639a048754a667a09d849fd2f2a42666e2a409d84a04b12648f279289988a5ef90869ae6e0a994d464a8dbde5607e92cfa769eea511b7bac41ef25529628287ba95da84a4409fd2e36ed82876c6d2b48dee7ea763313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Offset 76 0x588002101 0x3128173ec620 :=
  check 8 9 17 0x26c396021024ea4ca742c870e5898ca7326df30f1ce1f4957c9daaf09d768215db0f4de1a0652ba6ce521d0f296168ea4680bdc226738e9624e903010e539d99e0645c35de09332ca4b107d95832c0d2b8ea5e08b9b994872148185c35ee0a8a948e8e922f77687ba9637a4f1306f93822cca5d27448a05ef0b07d7291643820616f74ec0df32502624d85cdd0f86a4652840d346f44c194fab177858c3485852d063b03042d4b418ebdc9101ce067bd06470172951095ca626979de5461a8ebdddb1b092d0421c1034ba0a2d2f1cdde4d48107798a94e57bca5018da0640c0732be5f3d899ac8b26df2738339bc46d2a4c44c61ef732a2c2942963725435ee8187bcc61e37a26739dc22d2a43a3608b32cc44c54b1b045994ae40cdd0d7ba6e16fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Offset 76 0x588002001 0x3128173ec720 :=
  check 9 10 19 0x3e64a7aabc1ef0b8186f4595e0aef776c6c03dd0f25218f680c2c8b26d0a810f714b7ea221299abf51132c2d3940d164295e1cafd081bbe221caf743d037ea449b1017b83cc2c09b85cd553a5bdc6f7ea060f78eb940f329a590a7bbf5de8b3b4af8d84a5eb0b3b5010ef818c21fa4b4290667111819ee10e7b985368b40a944dc9b328394447ca229b46ce6b1073c360612b84c4c3d8fab122df210d9acac9396222677194af3d887cd5172501ee5286a733576c6dee0e61cdf32f0de1252791c0de5f3d8ee418fa737a86f07d4d49af54343eb9e068dac51304292c9e1589a93c85204f64f840ca52310f25a46849f279398818d848d34073589966a3abd50d03299cf64593e06598c34f93881074daea0759067238faf53e5624b045a466aa52064af78580b132d864b1307aa0cce0f29f04d4a5ea8489152903257bc2c066a585a2c2266f3d84c4de979ee12769ee3b5171b7789ebe50b06f3d873a04f9428e24886f10a811c4913991b57824df331819e4127319e839a04a58d849e1a7acc4e51ea1ea4b0f53989f311dcca3683b9cce21ccf548cd40259174b7a93e6aa500eaf544ce642d04828185bddfa9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Offset 76 0x588002000 0x3128173ec621 :=
  check 9 9 18 0x2063bd361df174a9227f1e4a704acfaaf40e0a11b45687057680eb094f94f0346ddeb9039c76060e209d93a165150923030a124a949b828b928402da2d029194c7d4e9414747b039249727d22c26d16858f68150c142168b9088b42d1d4952182a02a57b8a12e413b0b90a94817781ee1a87a128292a4d9a41433d9fc7ba6c0f72186a12ef20a040827f3d8829140f789c84827b1bd3a09b82904087cacf67f26c830940a3aa113625e9b90834a6e0a8e9dea5091c84d28e90f12f87c84ef087c84d30d475eea97684f606ef3b44d8859171b77a0273a0452827a5b49c0d1b22c39e0645a95deb92562285024a8fd3e0684a3689849c65253a9c43dcea12545c0d269182872c241ee653da264f936137828fb254c41f48b21616f72549b3a9c41c5161253ec0d26917c810939c2c8b94bdc07b3e9ce920fe8524f1f85a2681c143d8410f709828ea29c1ee268dc250d3d50a79067379061540aa478b87a954de7b1c4e65381bcfe538ec3bcf52466a7c9ec718180a7209ee7a4dc150a9540821dce670f732832bdd367392729274850e20e65d1bd0a3e8214ca3b9231349820a149b1949d24502f954877a1409f2e9f48b29d3548a230510b94839e0645bbd4e07f819b53e815c8f7126b927441422d02e7a284eb9d73034a4095a09bdde50626829ee8788bc3e5f1b082c0dce3d487a1c7720c4c5ee7aa2e52202e58d8414ff273dc8b245034ec2c4be22859ee8281fdde7391c81a7c8b216f74083dd52510739060a814e842dcf111ce7ba04615ca154afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Offset 85 0x100040c40010 0x18160b9f61 :=
  check 9 9 21 0x2029910a03299e668b4abf4a307172ac428445845c54faa32654a28c1527d254ce116339f535195195190aa57ea04ad152010737a4d16657eaa52a50841cd67721d0b126a91ec26b3b4250e4aa8d5b290e5858254cee588a0e3854628c19d324851653842a640674ccae227ea5253a2cca58a544452a215464996212343c2c11132cad2a8b28d32117113849953b95521094fac49347442d32a900e2b125ced09439124aa8d5b0d092a161a0a777c454a03da050548a541029521d0b88883089279e54a82a15fab901f61ab1858f6458449193e94e7b22c0fb19419164c912e52941c60a4d49aa9c7d4a4854093e4c9630d1de0573d88b4c9627105899dcaef3287500712dcfe6a551a47da7a4e84c14b18c94b25518476324c96295806f91d3cfa45cec4ccad29425c30d058c3552058c8c8b9dc3448d468491689c75c20e1518f73b22ca58ca4ae58382a50b429224c9dc19cb693086a6509a38ba4a81f3274c9c4a120ee11c2951e4de09192c4cb6132790917c894c75c284c4d0d339ec2c4fa12228942453da8d5a099294819ecec0cae13e4819ea3a7b42c154ee8e972538fa08b38a4cb92945d48a829e90213f04f3e8ca4497327b59ee33050674192653886c9d1706538903253d88ba4a65505052448345a5449c529026727e7623223281232a533cecfa4c94e24a8146410681339f41c64a86a653501e4ba81264e19fa9cf60953a891294ca57082c65299fa3a05d32c962e838206c248c9494c34894742cc66766745a8dfa9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Offset 85 0x40c40014 0x1018160b9f61 :=
  check 8 10 16 0x2e62e4581275c9ecab174e837c9d4ae913a25e4a8f3174555a72be48288b4949526461455360994ec8533204a5435157081952b0d29515394b954c1c0ad51a6d199782648151a6ca90992b5369520cb98384cc34a580c8c20a9d082cad2620f192a54ae907ca7676a31f209d7ccad26ad2d80df0593a5519202a31c49901e64f0d7cab5073588cbb4112204fa37c9e0a41c29d1210289465d243e0f05389da9d048a750d1320f32786935494a14e9c5f2768c6ad3dc4cfd21a434a58a8136e94ac34a580890a5a9d254a51020a137a127b049d07172284da24951c4de50a053a0ce6f52ba60a06737a04a52b421a70a62a9294de990504cf270f69b41e4b050815c84ca4443d2539a053a1ed5a19c449bd2520e8b2b49f52ba5fb0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Offset 85 0x40c40010 0x1018160b9f65 :=
  check 9 10 19 0x2c5ca4ea6c3a41c41c62f05386d6729de9d3dc4d333f420b51044ce5258b9369d425d2729322544c82564a869d265244f64093e1bd3644a74a97ec2c24c17d270d56856ca4a726ce9404fd5494a2a42a50aa51ecfd5c81da4997e5ef912b8293654ba42050a3a6469d92614ae90e94990252972ed1f5528cc1cfd4e856a4c872650b3f4132ad3baa4023a454a6ba9850ca5528103b526ad3282dcad530d12b4a94a4ad527eae420e77958e9093839f32b3f4b61d9090813bbf46f264ad8580b72b4264e5541d0b3f4f69d339013e50541c83aa4fd0854e92a58a6c2e41027792a760a0814aae4e503bc149b92892a65091bdd29d7ec2ce70f10f74821aa94cc3d257c852a74309bd0d076a2ae9a4a1a1ca8699c3b53a3b61a6f2852aa93860e09d7282062a4ea95d2ef24a013273a4c1cdea94a93a252991158ba95254753574bf414a0859593652d653a8ec15d203a602531bd4a81023e6782d849b92a75fa88c3e168b04555b252653613e6b0ad98a1a9b466121192a5da86cec6b02053a7376886bb4a53950e9b3860e0faa5436021db3303b50295224ce1da56cd440aa50ef943501041512734e9525694a1024ebe4ce5396c2c6127693220aa505784ab4999394e6b0ef769ca0ed2bbe55a0539db432bb950909929d092bb84ef4e8ad870cf4897c9d211922a0c38512494e98495e0a9d088c34820712ba74226123ec35f2ad939ee26a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Offset 80 0x18801201 0x30ac173ec20 :=
  check 8 8 17 0x13a8b1f6868ea4f0522aef0fe0589fca72522c3e9162761691a160a02ecbe1e13c49a7505245ee5b070c16571b049cacfa8b232038a75151d693133f84e9fd5e459c20416967f95d0c1593fd2e56e1466367b76c1c07f969bc8b03fc3ca653812a7f3dcac07f3dcacde8494f1341e4e08bac4fe6f14d09859169d82829e4e7799c41616838859b4162858dc74de7f3dc878879b6167b90a77a2d4a1352969d22e86712bc43cea21e4f27e0a0a1c3cf695c4d2322c0f74b22b17a1c6e0e253134750f4251b7b9fc236f789a2aef08e9d62a23675255ee77aa5dae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Offset 78 0x62000905 0xc2b05cff080 :=
  check 8 7 17 0x28c025bb4f5279d285c8c9b3e4ee51a1420ee14963a24a537a83d4fa84c76467483d4e92d93689c74e13782f805c625b3ed2c2da14af26c3a60e4ad1b7b95ea9769fc3a4fe3e857c2cf706f729eb0f40df228d133dc0e551c0e6a2e8a37a9ee3ec65c203aa8dc30911b08393d2217cfe57c4e96f73d43f8e22e95e4d82f9d412239729c45d2249e04f899fd0b0f769ec2a5da0de7699cba091c9e3a75748f912fa587cc95073f8f63b9f40ff379281fc8327226f93a9c309226114fe3b82ca6d52ed7ba4c3b8de02599e16729dc7b428425ee7a9df233e43bdea7b9d47b03ebd5361ec1f6570f46cef2788e96ce51ed0a1253d4faef3e4e5819bcfeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Offset 78 0x4062000805 0xc2b05cff180 :=
  check 8 7 18 0x4dbbc465df0928c533dc0ce6f8e81fc9b91c1e127bac41066f494ea12b07465170df0f1257ba1f0b58bd415ea710b27a2d171bcf60fe6f28c4980f66d95a4ce53f9065192a24c7f26cdf273a80ea8391c251713619e1e1367f20e4e8b9bd6240839092a124dd248a75053c9e8a0827f3d9ea8481c9ec19cf67f26c2fa2e1681394146719383da046f3f90f1ec898de7f85ac50b051de20e573f88a4883fc3d072128ca4a90c4caf46cf60baf51d5023dc176b27ac3d09092c149587a0f1b3bc1c4fe41632849de44c4c244209fcef07b3fa8c8a752785b212ef1c49b125090a3a4189c3cf726cfe779ed0a4989b08b26e1e932048ec1d52ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Offset 78 0x62000805 0xc6b05cff180 :=
  check 9 8 20 0x103494743da2c7d1093f8848df1d3a83797d62e510f7ba0aed0466468da163ac948b205ee0f73e49f13414951098e81d6630f7ca4c20c96b17285d01f27f2d9f6264f25409e9b7ba264aaa5da44c41bd4f74244dbe420dea7bc143f936829ea7c952ed09510b45bde0a3d4f9425da81038bde1642d0607d7b9eb0b3fac50a44c22e1e928233252e9025b43e3685906f7119819261138ec0dc2113849fc7122df2858708379fd2a4dd0437c2d1b44e0ae528a948f743d2a03ea4b057cc9cf73951722e1681bd446e324d8e23f821e9526e86929c32b464095d2ea27f125a5c661e708262e55063270d2dee57c4c9e08ec3c827f42bb4f707026def05386120728e5073d6467f29826c667f20c3392c708be3f884bdcf582937233e807d27c1cefa590a83082c6c9ba590a7f19dda1ca7d040d4e84b9632e13e4384b642527899ee8d848848a2dca3912c3fbd47d071225168494e7a8fae181c1489809596caeaa8cc1c0824493e360419c4892549e571fe0e779f313a59ee26d0aed3d903067239061ed0a45895916551ee0657bdc212579194e7783ac9492be41f5062d9ed0781bd407b8dc960e7c83da9d0aed40917084a064a429063d88199c7f214faf7084c8cfe418f6e53bc12381a04851ee4a7790603ac9502671fc853ebd562a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Offset 64 0x188002010001 0x30ac173fc204000 :=
  check 8 8 17 0x3dc106673e94ea3214e910b7b8839fcf72bc8b13645e0e4fa1677885a2c27d0b2994e45a14af829b5d23e932a5025e4b33c8c7b51822e1628ddf4d18d0a1198aba41eea5859164da1503368858954cabc49e568ba2a77811f918e4aa6710eb13e47b384a781a8cfaf50755782bcfa3f9eb073e5465284ae930546441d4a0ceaf978389fd3e3dba405b77c6cfa20e0a4a9ea11b4acfa70c160e7ca8e2a242f708b26c7f256a64cc3c43ca39a83dc3ca33fc4cef03fc4d4619c0b74522a6c9f7ba1f231417ba2e43e429aa2a26c2962f071b60a77802a66723c3cf7133f904a327c3bc8a3da1ee984c6d0a1c2f7048cfea34d86708b959c5133e8da749f242c1d52ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Offset 64 0x20000040188002010000 0x30ac173fc204001 :=
  check 9 8 20 0x4cdca7d2541dc568541c16e264a810a7f95915ee77a0aa5264116ef4c8a5a8c7ba1e8b439532f01167172a27072646d3e8104ff4b3bd2a21c41d0e209fcef4295e7b048e86638287d0a592c15174542554a3e90f073f83dc1d5e9f0fe0309d46d9acfd2f8c9321358c8748eb353952144d5a368fa7f22c9977a4607f748f73f47c4bdd31582800ea5b9a9ec878ca44a9a5a6f137b827ae182d2c8eaa47145491a0a54c5c4552a07b9dc4e321253d895458414e27b22d474b708464eaa32b552e58395c22d323d90e07f3acd46d74889d0e0e0f70f1133a94a3dc6487a6cef7b814735749ca579d47d09a9150e3a89b5195e48ab43855e51a640875195caf89c14122e93a8af3d94a729321fc8709a9fc7a729ee1e77a0af7147a89c21862e8c8385328b2b47b04d93caea372c1e960a343922753a41754697c1452e868cc1e2a03f98def0f4551341c8b10977a646f04ac1cfe4d81d26d0c687898f74a8be7f26e1e779ed0a65 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Offset 64 0x20000000188002010000 0x34ac173fc204001 :=
  check 9 9 20 0x9b9f50f48c15f272e962e91361f60a0fa9b1369977820f17494da9a94f0521624a8b94cfe4393206d9b8de339330b26cef4581de7f9aa2e57c2d0f11705485073290b1d749c2a50217498ca467d929324742731992c2d03040d0f25214ff0920609f043d26db0b3fd2d2f44d4a84822e6f1f6967f07d91c0d0958c55de22e84c2c89c1c7783fbbd1243932216997b810f3785bbc994250732c75d2ad080bdd0740dc207b3e9c3411d4b129e0a29c04cc3e4a99916f740ccb1d08aac616ad9a83e826d46569f50970a1c4241d2533f8c23c84d94d4687224858ea5a3e9d4384f72982b606779d3253f898c9509053439950a4aac413649278405367d2548551a664613d82c0c414f66504d90f1d3aaa426cca10a7b0e92b9d60a0f70110743c0d15255052a5c2077a1612e940c9506777a06ad589fc42d0a0aa4d9b5321326d70a2cde0db050fa50606839d27bab49904cbdcef919238a8fa81885a2c859f60a85019e3a6d459227b8749b5320f73e9fd5a8195d4ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Offset 64 0x188002010000 0x2000030ac173fc204001 :=
  check 9 9 17 0x832169901ecc2f783bb448e0e41dd207bc2cbb07041d170b96a64a3384b17a8f71eea3264af22c1c35d27a2b072a5da9508b7aa0e81822e730b41ced41424ef585a0a838fe20e8b0feed7b93c0ef8cc2d160ed89c14f557c55d2a5079859de89891bb4e91e4f55181fdeaa50f69927c9b5783d4ed4dc8c04f58c8d36439323dc251d4643b4769ec8748933132a40ef96a94c2439530b7bab43bc85bdd1372825f0f45cad13768899dee551885bbc217433f94677be4af13610b253b43a87f49cac998481f258cd64a7f2bc992961689bdd5a07f95c4c0fe5b89c14294294fe49bb4e528e5691bdcef08b5281bd623a9fc4ca2caf08b4c8a6a58e87b9fd5b0b7490b24aa341c3e5463bd32ed1077b96212d2e9ec06f45c2e5a993a5ea0f7389c28b244af28c879467b76a5422dea77a060839bd16578ee3f93c2560e77885cdcef8e87f2bc8b76c55d2a520622707041cfeb12661242df23da33257b87ca8cf740c438f7424fe26d467c953257788ba944dabca30b183c54917483dd4a9128d092bc991ee083a4ebaf73f89b57932519847ca125794b1576ab65265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Offset 65 0x200000c4001000001 0x18560b9f6108000 :=
  check 9 9 16 0x38c753a5293e74a2f0704fbb47d4ea8ca72c413d93ba4ce3b5460e17aac60e6b0e512387bb4f945e0e0ae7104d2ba041a5daa51d2b129d4610774a5453a8c3b4ceb90677483f502ed5190a839caa53583b49e42a7408133a253a5c8eee941c8a8245cafd125425223788138ba4f94eabc3f507053c7dfa83b942048ae906522507a590aed4ea8cf7131ca529c23843d81f6827b22e324a85be4e29e3e3e9ec8b475c29d047e2e539ed3a45ae5257e845bdce53d41f5ea72ac408970914969294e0818c9f489424f51257a9ca7ca9cf60ce810e53d4e1a0a95169d51c0c0e69d7c9ca10af5037a15ea9d2e4e5294fa01be4ef53d9ca9d2955e45821646b11234f8ea3d8579ed029d2942e4e28b7b82442828193a6ef95247792bdce1092b84f733a94408579edc2b97e884a74a5040c5d3a5ca0e19c204cea52e4204f639a0e9d37c9c2e52a07ac96868b52824a817a9bd094dd430f592a528b4ec3dd30b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Offset 60 0x400001880020000001 0x30ac173ec2100020 :=
  check 8 9 18 0x7181b94256f78494e8b936038a9d231f606e58da8c09570be485394f648c38a4cfa12157bd62f07004525be6268db84913d851837c4c37c7d2f3d9264db84f74a824d22a08eae58cbf41bcf61ea9526e4e5391b07b2331384bf40af338f7414662e25e671ed2784c2c84a6ce643c43cf67314e04f61e4d97d2612fd28c9b4281ed02fd07b1e9fd0b1460879148e73409270913ea7488e2e9027ce27d7b88504dc26468ba06a329dea72a22b10409ed2a216fd0932c4fa45a15ee44c2170d8b90b459fa95053975229d74ae44449112ae12e6367ba160fd5ca028b13ae5429ea3d40e181b94fd8c9077a92a809f40952bc0c858d8ca809ea40a2d462e4253493f90afd27442a4e0fe9d8589521481274df1721e4d87ea15158d90723aa0cdd2f0897e8da8ec3caf85a2c1ae260677e93a42c4e3645a9dd2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Offset 60 0x400001880020000000 0x30ac173ec2100021 :=
  check 9 9 17 0xe523611b36ba4e53d4f6388fa0fa86c9c1a4f586ba50321ae542a54039a2e367b20e0f70711783c6cfe405162055ee94a81f55e932561173db86360156967b70c6d1619d5e9576ae41131b709ca5c91b40d1609b93d44e522a1db13404e5448ed4a858c95014dc6c95885c5636a59fa4da2c2052a05d35a167f44916af7482c67ae903f616e943a0422e1658ae4ed42a9411f85a4f03728a4b8470c4d0b435250951534284d9fd2b272bce145c8b9580b1399edf202c4faf9399ed2a57c9e16f5089d461e09f0d227192e44e4f6e18dbb60e038c961e7b09a9c64b1b12920693a3694c64e2e52e50b01cc8e7b89847d273dc4e061037c9ec22f1347cf6891039a9c52a46c254e7174d572e17e939236057c6e1a4a9ed2342ce59ca6e690579b9d48d91b0953dcae4e0a63d9fc958593612c8b0552690f4aa4a7b14ce622e4d1177e883c9d2a7b1a47108b388839ed2a3bc2d0a8105f89845e967b16cfe4d819caa389ec9b21228f2795a1a728475ca92a1a838ee161a41946f0b2962e7f8d80e69593a04710b63d8339ee4e3d52b85a2e7f1dc4b4f69b87ac5d29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Offset 65 0xc4001000001 0x2018560b9f6108000 :=
  check 9 9 21 0x81ca414b3dabe26b93940af89a04b99d832a2c6f29cfd41c24516579ee1171540a4e67748f5040ba626fd09f409f452e0e7e9eeed1fa23a5d0fd48bd4811eae1394f794a2d46a52260df3b22dc29194a0709c5ca869f48b7b848c4249e7b7b95f137681bce20729edef4b76903134a4a522dfa076c1e965b02bd077694b4b29c672d812527bde96ed204f658c4c8b10d1caa54747599a42849621ea1224f528ea8b7bc2dd20409d626ed1ca22e075204b6424f6571fe26a9d2ddb0707d8e841d53474ef1c47527d2ddafd434f522c11d7e9ec8b7782049658cec7b09d99d02a74244a43fa94e12ba3a3aa2dea07d3ac8c5d22c7e87ea4516a529dcb033dd469d036b952221a850f53fa167bba4994a822d32f703fa164f7b833c2dfae940cf541c0fd489acce45a06815290b216fd4347e8339bc7ea2ca752ba48e84a9fc917487eabcf638916ed5c83890b7b99409af785bd4ed0ed3fa321c48cbb4f5256767b9624c824b1338c744ee32ed434f53d8e545c1c112993da7604f8390a869ed3b7c83dcec38a14737682663a79019e667d1bc9529e7612b4129c7116cf6e58191607b4cbd440a54f91354c8ea52852d864a40821516a50e512da1cd68284a6699205eaf785bf407176c748129cb12d833a64a707b93cafa590aed4a5273d9160ce1dc674c8f6e50e54c94aa09024488ed0e2e92bf44c83ca65027280e66f26d245f1fca558922f585ba53b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Offset 65 0xc4001000000 0x2018560b9f6108001 :=
  check 8 9 17 0x1118493252ab4b908da6d3a56c3442e124c8f95697222275204994a94afd03dbf52a1271d26429c85a147540926fd4e81bd3b1d0ea4aa64265ef115685ca2c22d731d2644cbdd0b40442827483318ea521dcad26cb91438aa3b1740616fd52ba43f54a23a993e44cac61a3a42f8653d95e7c8379ed5a0b097d0252d05d24ac2c8e8073408f749a0a6481a949585bf50712a23b037e9231bd5a22f1d749fc7e86f569d24a8fa42a6d3af5043a6c7d888de4a8859cc6b1ec9b4c84dc340f9849fd3610e4d99532ad588445fa4d94e8552826cff07162ad46ce924c950e258ccc1c5267d0e93a841cf66f24df220ef558c2452a9c2b4f603ec75ea74d05fa53840d264b1ec7338a653ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Offset 85 0x100c40082 0x18140b9f51 :=
  check 8 7 16 0x21a5d3a66a7692a549151ee455f69558a5c7688aaa51a213350feb10797d8fb1112f7d9eeed4b8434a3350f21f6694a92e3e8eb1111e46847c5c954450d7dbb56a9f0435ce972be6a27c975881154aa5c254971e4da9f2bdf7430953bd2e57c4c2544aad4b14f9091153c925849b4b54bc0e222544b8412bdf673a7dda7b0fe0693fabd521fdda529de0a932c940f69f7da0677a1a694248503ea7df63b9eea51ee0719acbcf72953e07399bed52ed4b82bd3e548fb4aa5f1103acbd524f92aed738af9ac74c34f7294e708aa45524fa12ed2551a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Offset 85 0x100c40080 0x18140b9f53 :=
  check 9 10 20 0x4b8971fe0a9f053c5e329392a4648350d3e0975393f191fc957da12ed08190382a2d4e40c8b05327a0442e1a81a552e03ccad0b49ebe36c0c4d52a408d6774fad41168d5a94a0e2812360a20aa51ee3bc8b52822e1a819eca5206ef1c56a970fb77845bbd055a952a788a1410b80873c4e1a207094344f9ac9520d1994ad5020834b90aa10952e8254fa390389ecba86a9d023a84ad642065b4191686a053eb5038a5e060e2974582ea5c83126a12452a1072124402ccd60649d84ba348a2489c53e9d8291722efb42c85c04f712a4f90a4e825e169d458fe09d73c0c9f49c154a25313012aa149cae2e4d6267b91309d49aa48b27c06f4ecad52f78ca1afb09140916116a12745b4f92e86c15da1e41daa95a8b5738b6630795a816b358ccbd0d3bd173ddf616b0943411b35abc64773edce730ef89933458d61353b4911f60a9f3bca91bcb139a9e361f6b127c7783fac5217d84ba548112e8b27e0aa512e097409f54e1071949c5b4f83dd164992afb54bb45287bd350d859ce21695204f61ec52a2c097389ecba3c9ce35a04ef2a54e2667ba2c254da3c8368f277cf47d45c0c415f63c92a1014a904a91ddce7303ccf6320719ac162e9da664aa4e859ee834fad6228f029dde90c8e0213e12ea991a1e7704aa5c8d58a761a116a7040a4ca71de6a89abc24d16a527429e97041cf502a712eb12751b0d13a08d3ed7e563b8899ed2e8696245c11b179aa4c8b57a5422f353b84b9f4f647820cfe5d5283f9e497083589c53a15e9312b84a2e8d9dc8f46a7e0ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Offset 73 0x10000c40082001 0x19140b9f51000 :=
  check 8 8 17 0x21d4a70890c344be1a8a91a7ec4d0999a5c8aa1a2230d374e7386267ec0c1fa85436ca4851152bdc384a5067469129090a097c4c8a8abb4a543a13334b86911186a2b133f6066312d424ba3f4424e27eb755e4e82eabc267113894a97276420ea9d040ca65b6e9fc6b1847307d5295e977ba7c739ba122731d5da12e4891a3abb4d64442232535b84dd9082351f0325e0fd429a4e77090411a5d39e060769166a929752f331ba122468ed1776abe2613f6e9c30f086c4dcf0302765e339deed22a5d0e06f25c4bc352d349de7e95e4fc440df2525cd246b84dd089b743fcad0d1d49f9291aed7baa44e8e11c2a921c8533870d04309c3033dcfe152750feed454fd578888a0cad1770c3c3b4c21fae1444610caa9348fef72220ed17769ee7e87eb9dc234abcde26657cdd1a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Offset 73 0x10000c40080001 0x19140b9f53000 :=
  check 9 8 17 0x714f92a54c0c4653e226ed5492a86bdc15f159fa1e20a1f53e71204ef29dba4a87baa4831e4dd47884c84116dd779c2a5254a942c448184161a8d57846a0add3b420b216ea1a0798bbb4243433cb747d3dabc8504a642869c5ee43a7470a951611eed1eea5214738214f30d415c29d2bd2a0e14e9c4951da8c91a7082eb76664aabc8f09d4360a21a92cadda818495da828f50d235036e8dd2351ef74f84a846a55c2889bb0d45421e1e13b2b256953748d295ee57a2eed54c1c2252e4283851a3d9ce8c994898181c30d2e9ee8d57844d2420a679fa950720aaf274445ee70c348882366b1782843ca5c303458e70e18ba2c79040ccb2944dc29d11739a2aaf4a894bdc44cca9740c8525410b3f97894a232f3b52e44e06a70236669799c7f2150339e628b894c0d153dc9788a95de1de7925c4b8819ee0a3c9ee48912dd23c2070510382c648941cf738a344b8ed7b9c21198192e709ee0a3ca741ee0e952953e057c5e6a8d274a521422d4a3290a7795e6b0dd428853749d52a1c88813a694299489295c222a8d295da6ec4c19443a946933822d0a657091e768e146a5476844a95252561e06552ca632428978884ac461a0cb1944d1177bdd52fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Offset 73 0xc40080001 0x119140b9f51000 :=
  check 8 10 14 0x5295b11045a74255168d474ad99889067548f71321d4e8b812a9d3dc5e0afd0611198eb76964188b8888ca9408b4f9c4a92163a52b760e04bb851a929531d4450d1318c91a42952dd56bdc1ee7d9c9137e8439eead088974f75688ec4dfb194b88ac74a542444e6afd22612f2b44e121ec8521d1691823a6b91a14910909a45d2b4a520a5d4f116e942ef0a75493e27ca98382054e8514a4b8fa14c8f53bf411a674b922ad35838a74a50852a54a4ac44295ba86c1c2352e20f1d435251ac9d8992aad95838a743bc95a7dbb1113e0fe9f2349d6e92b0712a09f3ec14954e81e52e8127d4efd109092a5cba778993e4aab4f6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Offset 69 0x10000c400800001 0x19140b9f510010 :=
  check 9 10 19 0x21ae13b40dd3e92a45438873dc9546aa408d99a1d523860631906a50235073f0636ec0d2f82a9c4156a4e82872181c45056e8869e443822a53a1cad254650d829531b7681cd1b050a986a0aa58236530d81ad41fd022052182b744e6562d55221a8d284a9318f239906ed7b886bdc435ee46ad40f3114f91add57905076a1cfa4eaa41ee9746abc4190308776917709951a4ea9c43881c14f720b0711941a0e4bbb4e13e8ed0a234c153a0ef3750f1504a502dd29a368cc14e13dd1a9f7e9c4455da0a176ad4dd4f93a0dd57c44ef4b825cb5769ba9f076ad48d0dd82a431ba1a9c95284c63b42430f5a8da3ea9c9525c878871e54e46d3efd41c13eed1b50d25d6a3e9fa0fd3ec15216e91aaf39853825d3b3570902fd444b509abf50224a0f2752046d908af9d60a9f10e45e0aa788b76067b0e199a060dae13d871375024186ea0c7d52877a95fa0ca7340d0d1038281ee0711778fd4690e54b745a83d9cc83435037eb854e850435ef0b5a9fa6e8f21c2951e4b53d818d5290a063f5de6e9a420af737642959df0b52840dc27904139a746d1f4434ed5a8fa6ea0413b2140dc27e9126e9dea5538206a52056a41c84819076e9fa709da7916a2d4dd3188cbb5060eb35464fd41c5a876ad4e630b863615d959f48da752143408935cd4718bb760705040e8e9d4182a60f416e9424ac13ae182c0c612a54a149a3c1482c9507375110e13e86b40a22a95abdd3e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Offset 69 0x10000c400800000 0x19140b9f510011 :=
  check 8 8 16 0xe707b5a94b1138439d4afd112112dd88a525894aa741c40dfa4781bb3f31c0c0e152a3e0609aad4e3036e9da44c4424add38606fd4ba0e12eb511550c1c1ec82a34898bbf55e81043606e142c89a7844a75fa92841ea6450369bd128d1a55e9502755e1259f93e076182881c16327b8416326ea224f448162e14e96a13ab12d5bb0320a12586ca5ba4684461a7d3756a319da7ebdc38445505a1b749d909fa13a6e9761aaf83838470c1c9e9f9ce8892f0308ad8e2e225fa1fa5f1da70d2e0eaf3d82d5c33b083b84fd0f9cd3f39c1c44b60e8ca22b51c83b61b4739bdd1e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Offset 73 0xc40080000 0x119140b9f51001 :=
  check 8 10 17 0x3ec150d047d3a872947943666032a350f61224a5538032cd4f6972369e9d2946711a234f63890aa782bf51b41c0798ed1d115a9ba232a541c36a8479020a712dd1dc23a8494da3ad2d4a40a2214b0b20a8cc44384bf0741ad420d192045b2450792b751e37442e0a80a94829050e152a3d6a4fc452ef7023af74fa3d6a08d2dbfdba052c752e12e81474e11d51e38ad411e5b3c90e10e3ccf5215394a27cb505a93e4243a0447a952edd8880f74b5384fa94814cd2f2944447d1b9a810a5b9ea9e224fb75faef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Offset 81 0x500c400201 0x18140b9fd10 :=
  check 9 7 18 0x819c827e4a81275ea8ac0c0e541a366e04f9f54a46d06370144c09f40c6e6a0818a9f56246c34237151952513c4f8a75891b234b5198683591e3708f589024ccdd1508acde924cc6cad20e131702265e569534546cea46d3204bcacc6a15889ba2c1d65aa12b4b127ce52a4ba868425ee87080a34fa5395a7320c9d44d034368e2740e26597a2442682ad20c86897c64e2569128d086a2d129911b86ac66a16792c0c9282ca34652649f8dc0513043cfc112a99fa9cad8dc36460a93e9949d046cde0289a068f20d4b1d0712b63a4b5154f901119319528908984ab5231f4ea2329f504b1425014085893e8b92d13254112389d4a9a290258a5d1e11940a1c732549f25a8e91d7b94e409ca58c8d098d80773f278ca056aa50f1f214ea22533232328da7c10e8132820994fa0fa834754e07943cfc0fb3f43951538f32327d1b8cac61b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Offset 81 0x100c400209 0x1c140b9fd10 :=
  check 8 8 17 0x12908773839d4e872149f8896292c348f23223c9884aca4a7889030d73a2c26a818ca624761a58a524a9421d481434999295a23256d152943444e1a4a95ae748e22e507d5288946a2a4ca1a4f821a891c5023acd41f62aa5265ce08f254ae5d0989d5cf0d1f49988839cfa32d1425cca27f1146c7340c8b449427510a8d087448224d73725ce747a94998ec04ed11b8ca465690e2571b76892c748144d1b8082567f2946c3e902449164b91ee5888058d1e365692e3b374461af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Offset 70 0x806200100801 0xe0a05cfe8c000 :=
  check 8 7 19 0x4751f033dc1031f7685462e89047b94e20458b9ca5940c6440bd48b2c40698bbb4e258820ccf2745d192c44a8b23ea260af4a9071749d1242962492328b40c360a09f43cd42330589a464491e86b94f5808831297aa0a814c4b140423281419ce80a2c414e298a022027147a5286838c6501246f540962e581ce4026b098ca24ae714089a840c5deb054a9ee4ac9aab422ef582a549d23d3e8080fa5938c143d5021c4206967aa2476ab47d3984c4e2732052e58c24f703d4ae814492a47c05cb2f040513058684360a8095d2a7282560a6b4f8e508aa062e72c249540414cae2568923c72c744aabcc7059b8040c14af2753a1242c344255a9f202e59182155a44cd40a744a048b25429abd1d86c15cf1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Offset 70 0x400000806200100800 0xe0a05cfe8c001 :=
  check 9 9 19 0x20d3a08f97ac47b2bcfa13d428889cbb49d4451305137041c9d3a47c960a76bd413553d4d0e4796222305494693e850c16123c87b12938a9c871f4692853b03011351829da479ca464b8538ed4195f39106972751b3d83ec444551e6311b4392e13f82a0683889c49d58c3444401c5ea5d40c15099bc5c9e4440a0d3e2f3f2b94e2f88f38a3e8381a2c082c3672809da811d5111e49d04164a88a04792e9da13f81c453b3d4ed1e61a9480922ac0e7e811d53a7141841ac42c8b14ea37234042748ea54441c41e4e2b11d6230d0416974923a46446024b90520729455112944393a554180e70d3d69ab113a13a7b12c404f5279ac7aa0c8b9fc143582bcd645cae0a8892e419ee86ca48f38a04fa1db0d46c9d4448f56a7c225da528434867d13b86a24798894240488c344954e41a742be027d2842860a8d9eeed4083e97489a03253b4ad08b4082ea0602509eb39101448f22128927c7d409cc5087d4094a80a528690d8895b032a88122240a24ad2848f052935123e95a50cdc0ca409f440a850e103393b50d46cad44513230ea5091e529029731809d97c2503436471d09d458224d351286469ac1447e1a09e4347cfa3c8f756c4440cfa0af2e9f6224e8579f415cb30d82a6a8108934a361354091e8dcbe127bbb4e2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Offset 70 0x806200100800 0x40000e0a05cfe8c001 :=
  check 9 7 19 0x58842c25ce82a049f12f40c0407b95cbce7081904ae2233d73c3482bb502952b4115ce9b9015284e60288935ca5692a27288b9c7b12aed40a241ea838283ece441672f5404794460605782a4647d4c4491ee7264838683b513110ce07bcee1a92a03353d51f2b94220682a236541a04819ea80891d4ce786a652a040a0cb30d10241a2258a027d1117b888cae0a80a5424a8182a3a4ca1a7691e80962f50889e47b4aab53e40c5725c06580b9d05479130d112348ed50a0203991e1b530ce2b9a42235f239ec8f4bc4452586a06e740a541232f9e4f74284298420b0d95c45014a8ad47a7cc72700b26791a051b02750276d252a92a7c8b82a2247447622e722c53e4a7ac1515818f523a1631173c0ced40409d8ea86564488180c15ca10d92a7d1d2c511092b9e067b840a5e5680886a049d2c4ca8f10e0f64253a73c944dd23a984394caf73c350258a9c4960a8a8194aa20a061a20a81a053a415da95007b97b95db0940d1198a023b445dce8121c99039e2e81398c2429171b075205cf1186a240858da1b1d3a823687a8c25daad9a841bd424b0539c9d9fc0cf7404033ce52523c1523a984b99c9d46d620809566a8925c8f73c3415c76bd60a3b5ce4b87aa068080e6ed274ae472849782d4d2f089c061a4ea0a76b9d020ce891eaed1753295091c06ae8a9da04452a478692f059588ba1b052651d3b51f2c5ea3dd0356a7e4e71 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Offset 81 0x100100020c400201 0x19140b9fd10 :=
  check 9 8 20 0x275c2a12b495205010fa56c4494a23190f7a4c141fe712c9524f91a5280712a9d4764fd5cbe08f388ca4b15cff4381346e4b3983852a5f09d2b4be9f3fcf60509c6ae871c21b95d1614e3b071258ca8727c1cd1a3c8fa0dd1f4933f409ac13a819aa0a15b352051a084cfd025741e320439249517cfd172b5c27b23d2c8286b11d549c27fa1ca727c8fa78416268ccd414f05a4a827fce52909ab76271da386ea24a70a72ba2c88919a39fe8727e760898eb753d2b492c5d1f06ec447b3e91a4fa522ba0e80c6453dfeef08b2f93e2349f2c48147b846e0234aa52aa4d68902a4d73b18d1aa72749f0fa4494211f3c92458a854e1a41d53aa11f5023fc3aa84ad08e9d6827d29d524fa1c4088127c2054280b84f20812a6966eac48d27ce23586eac4929f4a50ae8127cc68f9f810e7fa2e629dd3c8ea6b475152b7b96c04ac1cad1da34992f8274fa732553e08ed2cb125b85353bc20b1984952204a944884b8511569625094c20e8caa696319ba13a8150886a35094455a3b4384aa74ff070a74fa165424c91229eef7f94c4693a11a594a820632779c29d21c99508e12128d568ecfe132893844a8a0c1d57469125f12a56912329fc107409c4fa4aa7cd7230a12263a0a79cc15118995a9284751edd03fa76128ea840a3099894240a0a889ba8911aad9aa1a14244cc447663110a758a3a88c355215b1115b137089aa35112c44a95a9f0ea0892498ce24ea3c224ad22865224ad3893a7f11a0a122a04ad1949d474fe15a46942490d2589948912543482810dd8ea1a53aa50f3f77851e8298a4605938a85c31d4260ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Offset 81 0x500020c400201 0x1000019140b9fd10 :=
  check 7 9 14 0x3746ec44f540451622050d1e829d515118ea027f12384a1a08f58bd50d8ea028d14a11a813e9ba5691e5081c4a1a3a748f2350d2963a21b3b88c645064688827cfb014450214a88962332046b47858c8c739631186aa40569c49f4b91a22588f60873e9431940511408476973144488cad1e22f2301f50ea1a3c7416e96227174094a91c640285034b27c5e664ae47091ed3ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Offset 81 0x100020c400201 0x1004019140b9fd10 :=
  check 9 8 22 0x8bca41ec8d70c645283fdc2831fcb13490e515293fd0d44c8ea1a8ca1c5f08ca75024f9328690d589fe7f388225fe8701a53a4f4391a7d25c8f2042749209e832048f17d1a08d41c64ad4f96271105448479c53e2028911d8f9c4973844051256aa51a2247d409627308d438f54351934827502572346904f8ba7c46919435029738cecb60faff038cecb681018cb68d3e820a7d2ca6a8d21ab138a3c162a14360a7aa327f9582963a5d48c1034b4492a384103193be9670a0c992b4954f94e0e29f29470a052b18d1e4902653e4f504e69591747a1a5f113465024661b3b3591f0ff50c75174c52b2c5011014751335434ad1017a9129895a868893d50258a34416268eb8426a8d38420a393849e9d3891250a1a0714e91a492847d43503193d829513174a42266277a820e2ff6e83fe6250d0ce17ac750507096c838ba0a9a82e94b174acdd47827ce2e123481294694ec64416c27fa3e6ea030d45ce411e751f413f8c93d3aa18e84d6c27150480a54a14c89d135a5a4671434ef13b41813e473f3f9cea129ca911d779521431d27ca93766a8f58828562ef4d44d6031710958a02a0b9c1768654ca51940c942a4ef92a028c87b56a3a2b4dd474e707d8ba32465ba52a3a8b4ad1e1cf25464464f64fab6522b44ee264cc3aa5c5b95825c9f2b77b75057f84ee329f12577b9c4084767e6b77b745494e6eac61b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Offset 81 0x100400c400201 0x19340b9fd10 :=
  check 9 8 17 0x1eaff027e4725589c29d1e5090425cf25a59c28e839e031d1628e847994a73c93e7bc36226b045647254e68a23a8f4ea221eb3908e9d52e47c44889e4205bb09275ff2b023e67157390d8e827b4b99b8422ae1504d2053ccdc3154651af54d4dd4351d7f8266819aa3ae7928dd08986c751549410f2529e1ae711f2b88a2c4340fab16ea1a5b8889ad2c529622c6228aa12dd7f8205ba86c44115ba92a02a549c5084567e7d4393e3583747d1da1d4eb1386464550d22a23e1a50ac4a5162408d24393e12b3144d276ea2b11385ce2b410f15404faa529d3509d3e84550d9f9f50e4f8d60a298c76872352753ac404186a04710a786a24a19a892a9c8f13d478fb0d285095895a52b9ce1a484b1ce8b1cc6b17ca927c80873b749f889fe70a55321cc2a49aa267fcfd5b3dd0e2f91e4f96c0a145a1cb123ca92db741ad3e5486b3f90e0ad1c97d4153c2b6829f28458a9e4e7f82354e6b13d1d8588ed52879fc8c21c962227d23c3ea948d265273867a27b2744d120699eb84a142443c451356b9e3b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Offset 81 0x100040c400201 0x1d340b9fd10 :=
  check 9 8 18 0x22503352ac34e10e1839e4056964e23a9fc8786a7515107809ba9288f4f95225c8f10e21a9d47a7ca99da225b13e1054ac9d0227c811024fc9e22469c29c84fc9ca71fc205c252a47073c89ac35072247d234dd13d939c227b274788f56a7e126b24a0fa813291256815d033527c8d8682652a409c3111ba8ea1b073c826a6592a04285c307224ad848e110d56a0e9f09ac35124360e70a053a7b01f60a8393b135082ccd407d31a867b054550792909445ba4689ed1c71071a4a9c0a3c24e35729e92894441ccae2af4947c9d071f61a374082634789d3f9bb3d1c3070709cc7f9e831a3c7f869ba3e92c22692839c26b08186a0a70a340fedd88a6418c8d9e942708e183840c34e141511284fe0819acf4652b4a1539ed2a13d9ac341630d4151d939c27d07f2091a70932102e183a541c63a4c51a4c5c288ab53e0ad8994e3e83aa8426a3b4393e3fab5c26ec7452d5a4a9ba8b9c20e67f8984094a3b83c543986ed247129d020ad989d49f2363a11591d24374651c66a8f07da4a9d07589320ea6529cb1266230d54c6c86880c8421cc6a7082a751d92846d1e814161a989ba4a91a7106e93b2540a84102388f653c6e1a80a266a4c45092b153740dd9ccd62a8ec042054e47912476228380a7318e361408eb35486370d54847636a111147c040fa50cee8e1028f4a51b255112962b07415c28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Offset 81 0x100000c400201 0x1d740b9fd10 :=
  check 9 8 19 0x4e42352b310a69c63608d388fa590e31b42517194440958d95d119590608d1a8fa710f68329c106711f6728da2e33052b426b09919190b18ca867d1138cca4081419f6828f88a3610750a4a44a02479074111b80a320a583a0c9748d1146cfa13b2356a7c11311038a2527809c25095b238da527faa63a46d1186856e7f0d0b69392786a4610d409c451502a3a429aa47498cc6c1035b318d62471b29827e473549e5625c42502a109d9584ae9f4940a367d20e332582843aa49f0998dc05090b1868295068f8395a12191aa6371d01f5025b8dbfdbaf72328fa1a1430523282b84a54a53a03dca6967bd0c49e2e49c7b1fd3a7ba130548cdd1092c9050f6f71550908f7b8aa84ac4fa6e82576f82cfd294ec664a4043dc5c468fe49e47291218b841a3646e18382429d92974ff07b0f69d1e6962476147cf79384a4f7250a095c8e4bc9c8382a044a4ba6e9fe86a640813dd0e5204994a0682809ee07bc9e0e6b91a0a8d22e052e527b90ce53a3c9ee8a81ee6b94a344e894a36468123e0ee14a88495f40a1b273840952ea740838cca6d610727829ba81929c28395a7b05296d1e86a460e28f415233853a4a42466b4088cca51eb14864b2b03de8683949230f7919ac971ec03cc1e4f233592e3da541ef232c9626ea328b8f2833850205b4095492bdc793751e56840d0458b851d0b13fc8c384f22332345d1d384e28302c63325388f28396c07d20caa4713d027b4eced3e03b3f92c3fa9421ce250bfc8f040c153e24a991a4ff04ca74ffa5a94fe2047146a0c106814851d284717fa0a1ec20c27d067da693a5749d82a0440a94dd4764b1909d7f808340ccd217fa534b8aa0a29a81274a50a6c54b2ff416328e802c9767b218ba3b4b83b8516f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Offset 81 0x10000400c400201 0x1019140b9fd10 :=
  check 8 8 19 0x226422831537632ff0dd08d44a3c7323a04c9024f4491e23d62265da53c9d1d97c34f70f7a29ce6e8264cb3f040a2482e7474b129d3d3de1b11ad9ac040d04b68f3765e23dee9ca22163211393380ec9e754bc45fe4ecac0fa099a5a05da88c24f7238ff088c34ff1e8299f4894381631584cbcff2351e810874cdfea9162374089a0cfd0e0fa872156234bfd5212f23a1c76837666ff58a3d024b03aa34ce050c56133f19c4fd4e8cbfcf74388928476a04438e68d05d3e91a43a2242902b14798cb6115a4c9c89254a713593c449947413d88904993291d53a2b2f0375033397843c7d0aa58a098c23cca812c411335409c258d241ccd69993c25cf1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Offset 81 0x10000000c400201 0x101d140b9fd10 :=
  check 9 9 21 0x127084a9c8f3882131983a0b61485120af3dc2439e6657c1d427fbb5254040fab192a36424242896ec6c97c4483768057cbd13354e6028281099ac065e88a24f692c9c9aa4e1c431a248549c7d82c6dcf0d1078a82be368129257a2507013d409335b24c9e1b01485ce11146e7b0507f0e18da4e7b2348119c8e91c1c11b07446a2a19c293c5c2232782c3521768374aa70bb412390bb4d2994050d21a8d06ec364e0c6691f52e959edee950fa4a94280a0e95813d17a596dce08f99c5c1338b96e0e12ba093f2252b6ea323491a5b8dbfd0d76888c34ff21a13f9d996228391e469ac1ba9792cac12e5647443622113354352b8e98d3b9bc6deea9050ce69607ba19c249286362329752d1b041d6c2351e40a5e7ea5a37050a2c2421c4c63270c2505476969d27a36123a5c253346ce64cd1b54c1dda07098c971b020a733849e53ce48fa5a5e04f39ce48111f07434d60868f693058da3408135b8421d1a54a2423dc30750e96e7083c1696057ce4fb054d44155e83a3511375024461a105a591e367b80850c5c4051a5290234a24374b608146cd5133b2b45692986a0b2b1060b1869ba5b1fc0ea4b3fa5e571127608d3996c4b2768723e963fc1d432722b52e418080a34b65093c95205129592e7095b3904151a415c3392792a908485c28ea0d0f07a59ec04766b3fa58c63d0a5cc4b18ea2280aa4b71b7f88d08ed46529a9c247870a0c8f58c94474b1328f656a33112220893a9326523c8d359fe01a4e2634bc96560866b23a23a8f2246b234c69d90f378daa5eee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Offset 81 0x40c400201 0x101019140b9fd10 :=
  check 9 9 19 0x22517174840e244cd4ad1fcdd42856a7cdd93c34e547c2567a988152ad3892b514f53186886aa5cb070accd5114087d588d23a823d624392c8149cad3b4952a4ca8a82351e29d129ea053102066a8f23471298fab12b6921313acd429cd246c8c9f8892b4ea4fc441166547854a1c7522d124f81d6228556bb63a081359940e66735a25322b4204762248128471258fa27b1d204aa2c49f204b68f13e469624c8376928f225027f1259e82c9e51e3b54e063479d47f2349921ca7449cc13199bb4ca92a1aa4a3a3e8869f4dd4767a0eaa14448d56c54205ba208e2076a05bb3d539422651227c21a814749f25a3c23b0d479ac8b29e2e444fa8584bbc07140a9e1a3e9427281f4a72cc3424f0d3950270a54a145e7a3948fa6a1cd4e2a281117399eca72152a72c348b448869c525142e50a89fd022535346a540fe81184714aa4a9f22c2564227b254850252b860f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Offset 81 0x400c400201 0x101019540b9fd10 :=
  check 9 9 17 0x12d2468549c23d5a98c7410a6927d2a99087329024444c66a23e231947411d889951597b74b61940a932a3d02b1234892b407d54d64971d09522d0a0fe47c75523193e938e60d285042a0482b108f548c71d32c466e1127503599d2a992c41a50e40962850998e962a9026e8d1a90b495895a76c540d72f409da2929899d1a88851666aca3a8723562a791c340b68d224d607d3193e2349f2c5025b4dd1e4c8102ed45c8f4b0638ea225893e3ecdcfe14972b8422502ed2341034b76a2e8891a0eda0ab50d224dd8ec9c9939881056d254214d70cbe3210f2f6e96c22c47a04872096246d2c9f02b51b498ba5e8e935888162a1a4c5d2f44503378a847562632049f0634794e4496c1bb119b88f18ca7224b68b2227d162293155691298a3a8684acad8ad25332651d9bc5d0b0908f528ea25ae113747a9475204195030d29d15978214faa5444384a5a0cb5154353e10b2311ea51ca08d2e94b3d464fa408e250b869222c11196a1b31258d64693d70a54a14c827e5b21553112940e1a79529f294fa32847a95114494337038a34b2284890bea91647f29c8d14a9f42c8e3b010399d51e07d589da34a1d52528549fd164a8508fa37442a848f225da88d0411245a0a04205ba4eac4143214c6828a840c25bb332624c5422a6021013cd3d2b96814e5d43cf52b6ec74b602da3499295524a99c1baa12b5528700fa389050ea91d9024c9124a9fc4f63a40a42809334762a37446c549ec0521465520ad2594c9922495284fe22b434f4e54052103756315484692093280a04101a19f4824f5194755a1a47153aa50f3f0b18a88d80c5e46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Offset 81 0xc400201 0x10101d540b9fd10 :=
  check 9 9 18 0x46c6407d4096d5317039c667a46a5b050a947a465084fc950548c7b3e84e68b4b46b840a9d04ae47c75295490508582d2d2a2b5312242867aa920410b059ea62958b8464b69192a12b51829c4073449c4b6919234aa05318684655a9f2843852a8c91247a12731420d2718ca5a4aa1aa972bb401c643352da151603fc85332308d9ea63073751f4ad2a12b908675095b3d2552301c50ead0b68922cae2091e5094b190719a894d15028e852e828952932dd548256a941cbea110513d82a060e09ecfe9696a471554c04ad0792f82f257072b51a046c1e7a9895a4c8ee4695465c2142e109570840687178395a4490e9ac8c22e592f94e26a592051e438439f4ad255c34b038c04ad4c62e318a5cc66a246ad04146f4b4a8fa84c1c12b07468919e67a9693301709cc202879f91613d448fa38c75110a51d481a0a2246c0440962dd2d898b7414ae19ec04ed91aa5caff1378c8e10e195cdd2a1ac1c32b3e8ea8f21c2327921c812b51e5b0cd3e1da47995051ec103058682060b2b9b8f691a5403ec74972b82a028890d10220a8ccace28095a8f2d8f691a7e4e2565b0349acae2f91e3da5411e23ce25b2566a469c28b28211d92c148ec04ad12b2b66a88a4e46c366e07f4ac86469f429ca23b2b0952190a6b21c2426907d1c51eb126496224204c6e54348b8091d08f5893f0d12db095a58b952108c9f4ad869ca6988cdc29ae5468375fead4047d4384a90b072247d2947f3587fa846b44414b21809fe89254c62aead4fc8d52f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Offset 81 0x100c400220 0x18140b9fd11 :=
  check 8 8 18 0x21b11455098593a4189bbca90549ae262ea64950394ee511c4d6849de0e5769c52a8d072a349a36a3a3a93a769124c95281a1c54834a548f889daa70a93488dc550d288c238a5e4780f3032fcc44565e6125423b2f84843c65ca3c92a7146850616f50ef3ed2b0d40c25e4f38c25320617da133108fd151b9788bc65f67aa1a71505da24b2f12397c24ed4f4951de97a2efb40c3eca92e8ea4ca3c4f6129788ba9df71b091a9df677a070d88a7c2584e9c52a23d0d28443a74958187113585a644c889c0e1a47c4408d4ccbe12ed7288f047c44bae5474ed11340c8d38a554e18c4353231a2246b955e04abb61b53084d2e3a88c0c2d9f6438ed034a568711318476074b42c5b4444bdda8ba06fb389cd3e7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Offset 76 0x20188004001 0x3028173fa620 :=
  check 8 8 16 0x1098ea4689942ef085a3e8691a260e27b50b941017b9ea3594d16101859741de772a4cb133981ef0b1a61a43a3a1ee43c2c69475ca7110d9193a459021eb3713598c348f40616ef418409c423d06ef50c948e8949c5ca7788fbbc44e470b4761a5887bc2ca910b778899cd5281c041cdce712c51e11341c348e8395071339c6b22cf7869da7144c445083d4812764a7b81a4624a868b17a8ee7125a0e61a729da21ae53b897c8cfb435ea953984b52b110734ac34ed27425ce25092a468f67712d4a89d778e21df0b425eef541a7c4e811a7786a244349d44b96264f819481434873321a9723516af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Offset 71 0x403100080001 0x60502e7f4c420 :=
  check 9 8 17 0xa1819167b0719a93a50a7c03d4f673a9e068b82acd53f613884ec9c93884c0ce24292a9f464975097431840e0b0b418f63e8e611938cd413a719a943051cd3e7506d8c90b8092a39c41a54873de1a12e5d1ac9f2540a97ba165d99a068b18c12a3985821cab195387abdd3d2553e8394841a270d29e85a4f0303dc0cae4aa1a73840cfa7a9ec8338a9c738739c50b459f62331742d0d49d069f82a041f53e4b90b0f74bbbc810632da7d420739967a85881c14fa4110b2e9eea90859b60a77885a5c5512f4bbbcba4094ea145a941e4b616ca18a1428711f5528b31858c342565e2a62e77bec20a954367ae739820a5b9fc4c296668b1163ed3e439ce37a2e22e7110538a7c6f2a4877681c60a951ce7da7c86a2ea9589de7353c6c23a891f5de12f38a2dca3b81168932c2c1c60ae786843666f7415032328340840a2d4a4a84aa043e9c4633d877c340e28386a0424e6342e1a95a0677a54a9588105a19eefb39d16630812d89396dce1de7907b38c151658c0c1ece226b174bd337d822a769c492c2d0da7904a91ddce7308ac14e22833b778c6858790416068742c86061858e562319f42c4e6711ee32834f861224b12041e516204b13dc0c13e5b8288158c9c951ce0873c9b4194ba95224f603ec64bb052552b4f812f132e9ece743487255020fb0d0399e61a40a7ce521a95589c41e4879e8e64a840cf4954fa260fb0d0fa9f39562ef02025d73a1c10f0d7dac4e640aa54f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Offset 71 0x403100080000 0x60502e7f4c421 :=
  check 8 8 15 0x7b995ca0e28b101466162327338b94fa5880ed72a0669949942c506814a834a0444e1639441a048b388e67d065388739a6169a8729c50b58a561a970ed4a881a2c25cca44a04b18c807d72c0d2e81021cda7382a2c20a8b39a5615c869948981a54e2a701ccf319388829cc1b60a58c0cfa2072b4a90309541a051b3ba7c254e25488ec047d2553e07b4a975024481defb41bdc1d66a77a2c8101de16793deae0e6633d9de45a7ca904099ce64f91622d520f27327c8b778f6a7868e70509dc926348c2025d050cf31591a545e0769e52a82a4a255f62d9cf153b9cc11177cf5f680a0a0889e492ef2a4e74f912088aa4ef4391a4accc21c9f9a91177880a1c95549cd163da9e3685 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Offset 69 0x10000c400200081 0x19140b9fd11000 :=
  check 8 8 15 0x142710f58783b50e71234e12a4ef9994c0f52ec851e7303490e7194810ea184ccc7320cf58583d6168f285c3250224d2ef259521070d226166e9ce438f7110f53764a1c27ac9428725388d242bdca604ea05ea6ea967693c2434327bde0e1c34310d95a0e7110370a16f537412b38ca4e181bdd1e10a6d1c42ba0c8f25c1fdea6e9ce779c30350a7c3852e10b90a227090c9f46d0d226661ce710717aa226ea6a7684c5db1b3d53570a54e6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Offset 69 0x10000c400200001 0x19140b9fd11080 :=
  check 9 9 18 0x38bb4813854e632bc29a5c4f86ed0c112e79aa331b53a1a4340cae137686a725d5e730714a8384da712053e11240cd4e14654f0320a0a582c95c286817e5663057829057694a0db053b5c25350821ae71ce6a8109fa9bb47b2948d5384be1a49042e1a7199a068739ca51ece120439a0a2b82b9a61a6e9c221a5341a7c255da12ae754821e364b2369f39d2f778f63fdc2a788a14046c35ee7199a368291b39a2e3dc15def11234e18194a1db1b01c9c6528129407f38a065270c0d4208ba04e1909da4f1fd050236530d4849ef70e1399da829ee8541899a04222829c4e6040bde1a8b93d1537506509da9f254a557c1c0f5399c60a0e78190670c14ea212e73749fb85290f538a32859c30520a20b4320cf5858f681bdd0241406377a84ba415ee7ac2ce740c6b5281c666811d410d4088141995ee4ac2c0e321254ba09599cd4e12960639b9c254da7b8887ac1519039974798dbb415e223e942e107795ca92e87684f64333738f65d1acc64188bbd5113bc0509767a6ec866a0d66377a2ee73860681232778319ad058d9c2889120ae639781addf0373a954e1525d03762321a1885829c23598c3d4e28ca0c2a67e0a5509bb2541d193d4ed90829dba86a33113cccc3850a8a9523581c33982a8485038bb4baa93188c9e41e4fae13b425eed3be32839c4e71b0096712a4bb213bd020a98ab9cdd3d54a3c885095c35ce710e277b747d889c21031729438b9d1101d4e27d0a536a849d8d94e7ab860b03075408769c4c60ad06888216393e98c6b548f64147080412ecace270d1ca52060a80c6c3d6530707d36a0f1181bdd3e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Offset 69 0x10000c400200000 0x19140b9fd11001 :=
  check 9 9 18 0x2953eb19f96e32f53bc16261214e11ca06f71fc384fa1ef1985840dea95374e14343ddc24e9ba8692a40bbd629721607f86ca50b07b9961680bbce13b9ea2470d40cef384386128bcf4a18f6819dc0b138c5d0ba19c2f54fa641a4b19e9ba058d3e169ab747b0439ee6a34840a649d9ec7d4dc8f85a32f7868a1b741f4e28c89543519588d270bde061325319c2661a40c2d0323c24a98a328f2667e2328f50dee84ac5de0e1819da879128106358812e6358a3e0644bbd4e2169757824679819ccf70d63981da6eca4e36129a64a70f740c92071465ee7094c95374af409ec3bce13de068f4fc44058c5d212948d7aa23434645282667a79274b18b8fae1818274e2479ba42d7410b33889022da0a76a5b0d07fa1a3243622919c3037b885c543988d04a5ee71278e6813b61a9d0f540a221ee8148e1a7083d473631217ac562e1c3213b490a74f71ef0d3da7ca52555f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Offset 81 0xc400200 0x119140b9fd11 :=
  check 9 9 19 0x1caa107ba0ca63d9ce7121aef2a41053e9ed0b3890b728414e27b2a42a6771d07ad14821eb29528868e47d294a9a7c2dee4f406ed0e42a5a2c2dde25663414409328687d82c2c0a580ced2b90bbc9573a3c294812981c4a66ea0d321027d12ae11dc0409b5ca708bcfa328ee7118c993d91920ae5374276dd9092aef27a8e820e870b8c91982a1af7077cae424aa0ae747c441ce9639c2028121a126ec44f610d73a1c571cd053d4f73850a2528ebdcf51073c877c461a85072c1ce213a4d7aa220e281275ba86a65061b403cc75ee851c4b641c0fb3d29a1c1c64b057385b2bc6c1b69a0e7374a67ac9532232e53d4e70993c9ee7ab860e81508a69ea990e7779c281106153191bb11384f546dde1019a94b254751b44442ca6dd10d38a02839ba529ace173c841c3317283867a417386e9c4256e73d6aee1838374b73d0dd90b9ce5889e429f1b8c84a4e31b44517050cae4b0b385ce22e837ac144acae388d6384711acef4042960a94a8f198d94783895a334b1479a88ea847170a1a85a331b0e3110406965170c1cb61eaef07a9c496358af0b4fc42cfa38c441119db84bf0741bdd1e9f10d8c92a9a838a0495738194f25d1f51d708549017084361298a3a7121a4a91a88aa636e709f9d92e73839cd69dcf54b8dbbcf5428276e790cd41adce94a951d1171f5025291773c1495014b1982b94b603d9c64a8686ec8503352a4a573c6ce10fa435ca6e88112ba3a7dde4a8434e30548420636ef202e12a49573c451ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Offset 81 0x100c400001 0x18140b9ff10 :=
  check 9 9 18 0x11757826e7d979071700ceaf279f4558ba863214e579c409b579c42bce2f99c9f61a041c24928cc5dd28109f848fa10946c8dd20fa50c5cf9215030464e2793e9069f829329d22245440d064689d2053f053e807d41a062f0574a9409b84cdd4221b1121b0973848e1a7ba131d3e40f30d53a5c012e4b8e9961247cdd2331a85de0e2730849c61a8d93ae74fab48187cc140af46a049f2860a77c5c970a18f81f5433777a460579c51b173bc4394b4693a4292ea148d0225d3f092665e2344fd0607d33c54852751b2314f0509d3884254e57414834ed1a08d27c65428ac5c4d4247193e90a3f94b17265069f74bd408388c3427b2341942e98295a7c9ea0a541c14f59a8f57795208a7504898ce686ab43181ea83279033723b0d275d28da349a936102654ac9b46c1411a6b1238ac6d1127c8f2750d56b9c11ae9918ef8d91e4e848d1af503bc9f414693ae946d02a18483be230d10d46ba49d07184a6c8da84a94c90d08da1d5ae71ce9b204a11f208f7ca12e756a0a05f9ac15d27aa1a08da6dcf0d284f540a34ef2a54ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Offset 81 0x100040c400001 0x19140b9ff10 :=
  check 9 9 18 0x102dd00e28f33b75024d5cb252742330704ec664a8720c8f6e94a11edd2b50d08338a753e549f40e2e58aa2e90a0a2b407d54a3dbb194c43954f0d9d8ad13a395ba11f1556bbc02299d3b194d50d23dba5285693b3f4f9cb3b92a225b01c2752350653c35ca52a320c28f06586a6424a8127e7e3c9f421b3f7791a8ca9dba046c36a270b949f063538c28f569ac40827d3b198291a0ef92a761a4c952081488d51100cb6533c650d4150325265ba29441cb20aa6540816d032741cc2dd2741ca5332c25170ef27d4a4e89d8695220f2549dba7d4786b0ef86b947d143408e63c9325491e3bca93e8394f2359648146b754e22e8494e92c143be2add1174684e92e1282b9542086c9d1e4890f2510ea7053cd5094392210ea72447d4269263077c55092490d0759a8fa52c951e9f048e2b25298234c66741e12222871ac8553b955b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Offset 81 0x100000c400001 0x19540b9ff10 :=
  check 9 9 19 0x1ca837a9ef0746ca700c73f439f4678d8a48e23599c873bdcaad00d6993ab94a54183fe56ef04294e4ae556a5c06330c555a13a0fa81275df257a846892c25174e95b453fc992128a93221307709df1b72a841070d2b5ee46c0fb258aa941ff398a9c28e894cac7b3fd0d4b94212f25237233851d444c64e93ead778012231a6cfd034b474a53dcfa0e25b07b4f819c6b65295028e9f5094e847ab51d4b82cca427687a68129919073f9d94d3a8147543257ac647c8408236a1a4a04a58ca1a419f44247d50907257b852934071aea0d025291e7d01ed06813ea75ea04298c9646d243861a9ea9d1772c14222814195a11140ced1e1f28104b38a0cad23ca904ea05432b1ca00b2519fbbe46ad439028291f1b11e08132a3ca17ca360ce8123c2b6471b77846e3aef1de4151e812b4a97b9864a04963681a29ff2347424a9f8ec3416d02919070502833f9da052b3dc5289fc65434ad0247c164a8e9fef52222b28f2744184ec1d1323e4e12b9f95552814464af9024503454364a03f90f3f8ad3c4fcce4e94f43c646b8d8196370d23e3a2831b01c6471ba7a6715434f57f88727c8f4352588bbcfa1117f9ac3aa8410d4e92ce277a563da7c3e64aa94c8319ac7b092d14ff33a223c95af910d3d6b6a5a561520d73f8aa3a86ce495c44f57f8456225247b7f91e5b040c95225081e47d1dcfd0f2326636ef08192a361331d2568dc45de3fc7ca04995482366348c44f956821e72ff4749c82dd3e3a82c6d0d20c8146b954edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Offset 81 0x10000000c400001 0x1019140b9ff10 :=
  check 9 9 18 0x8f73ab424f253e95a47b740fa41c754a08f4bc94237158cbfcf9434928a786b9d5a1d32b46c23cc28dc94495f223715295fe4e9f50d6e87d0e10479864e9990ae784a467cab42987c9950d3e94256b74c6ef15a46d424193a15a713bd2b275ba095a850d9ca3408d9c96c8a831ec732448f8b8e7029a8656329d25692e8d3bd4e24650a6e6ea0b2b46c2354286821636e748d5b091ec0798dab5ce82942a731932e50e78688dc349d41d1928420d3a46a0e9594207d4ec9e1ae9829ee27e3bd4e99a4a7ba130d21207341c5d1a4ba4a53ba410b0929d1a0e2853e4e74148d3bd3aa1728912362da3c4551e4e9063992e048bbd1e65154c252c941d3059392b083cbe4f25444194b68f21df211574a333344448dee7ca2b25779f5ba8101ff1d3eba4e13dd1a929ce29c53b9d237289701d25b40bbcca529ce8c9ee839848e886a57457f832c34234c72b7b8464beff4ad0d779ce13999a0f4509932922839ef257c9f5baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Offset 81 0xc400001 0x101019140b9ff10 :=
  check 9 9 19 0x1f542ff46c141f51b0d22a12b0bf1d4b4fa2328d53932ff435baa90234b67d82826e1a7f91edd54bdce11178ea1a84a0a070c255a4d93253a3453870c245310aa747507829364c90941d1791a841235093e3a102a908154a34ad53b75fe21b257bb949f15226e2a4c9ca8b94e14e05d29cc7498a8ca7290aad2761a07556bfc0534767d8aab6470d8c9ee05d568ac92dcb37115132e520646ff3dd420329f6229294e23315075a4a349d2642a50e4c91a9b10e26d1a4c853d37253ea9e470d11547894a969ca665b0a194a8315444fa0a93e8f23d96d4e4c8e5052d95d2a90a93ec644d81fe929490f4f504fa10e409254f1591bfdbaef054c5e1a0679a82b3494784796d3e1d8aab450811a492ec548556936e5042ab4b6478ca3e8e52762e136e51f40ba6332ab612026d1b095693b3548c46c5c3951a22a8723c7d56a9e9209b72aa49f4cc35de24a50cf49d07d8b9ba0fadd53c344e892c5cfa9f1095094e6eb960ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Offset 77 0x100c4000001 0x18140b9ff110 :=
  check 8 8 16 0x25e870520df653a54284398fb549de9d8d841637195291a7aa3c0279ccdf1b1edf64191a1429f7a87386d5092a46c6dca99008f8ec6616ef5282a646ef20443dee958691111b1330d3ddde8884ea84a4a363f9c49fa0e132312b43532237234450b84c3dca10653c8d0f04cc364685a540faaf41a7c868286aa83046d36127125446a6646247092649529e1ee57a80f695398af53c3429d069f4242769212f2b84848c9c814351b53a46e582ba41097ca5cca4e84abe61a1cc73a743968604acb5f6f93bce53188abeca739a5c7f9a873077c6e2afb1ca12b338691e77a5ce788823dde72a5d4a21a8dbeca72449d2641f6e7286369f0509fd320874bba42366b1b84b940f2978693a12e9d9780b3157d9327f2748d8dbbe46ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Offset 77 0x10000c4000001 0x19140b9ff110 :=
  check 9 10 18 0x37407791c34a98da74f527c204958683a9bb0d548f2f70399952a0e6953e4812a53a4352b12ba1c3ca927c949399087386952f76e9fc0e6953e60a102f927c7348dea5481292199642952a42a53af96e82050639895232740da8340827a048d25515399f407521a54ca4eaa61aaf0f7868a1be52b0e71b0ee4fabdba08693d2a0275eaf9386a64f4461e4f9cc0734ac14f5276864187f86bdc40839b753e3ba8695abe0e7b1ba0195baa92193b331fdee22a86848be62333096c94ca3dc8886f869ef33319d4779116e942a53d410d3a90e669d2352e13a3e9337ca427724aa927c444ca13388994ff266f93dcee07c9be4a6508d98ccb155493edd39a3c1c3551e9ce20e27dce709cd2357841dee398da709947f548234e6f920c86a7c1f50611a7348d0d57a55ea04790e530d0777c81ee653ba548f1fef9548f27307bd664a1ef0d3e51146cfa21a7c9b49f3a846ce691c3446ce641c44f54a9fc1f30794839a7c4fa56951d46588a361bc20f1199a3673a5e4f9cd3548c3288391c654aaa61aaf6ea6403798c50dbaff96a528a9cdf2375de0434fa47ccca6f70777c87cb7441d226f4a9cd3a3dc25b350432cbbe2a6ea4208cbbc9faec94dd7bc8d0f0f61537cb7446ea66f4a8dd3b93e733f87b06e90e661ec3b9ccda09ac961b5344421a399aa230f10d1c8f28aa223a8de7a8e609188b751f3331be40f5375fe3f4349d998753f869438d63d80f7296e90c4b6670d1b4c6111998da7721e631ece6950494a315222f791822a879c94c46491c34a32f21a091294a2433b8de298f28f99bbd2ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Offset 76 0x188000003 0x23228173fe220 :=
  check 8 8 15 0x6f3291e1bc4bcee479949554b748d2848301de1e9393edd7c8194ee8d1b41b4652783f234eedd23c9f7283dcff329dc1f2913292a6f27d52739cc8d83e61e7d7a812791c6cda47a8483254e77283fcc2a139d0d23d271cd5a152ef0957c9de7bc3412b0f278c2728e58d952ff23c09554ba5ee7f837bdcff869ce1ea7d1d46d2547fbddf20da4f222929d30f0ee4fbdd1b729cdba7f08d3981eb0739a35ca869ceaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Offset 76 0x188000002 0x23228173fe221 :=
  check 9 10 19 0x8d95f0d3dc21af53de4609537bdc9f6eccc374fe8d872c8c732a448cfe3786f48d52dd465ee7382754241c14e5102e74655f25021ef74bc95ca24af96e9de0f5a9b952b03bd3dee7f9ea7d15304ebe6a64fb74e60f54e9caaf41c960e849ec1f493b96a60816ea466f1233749eef7b840818cde4f1cdeedd5481f61a9f2a4e51cb1b4acef21a72849cda9f3bca96ebdcfe0375ee3b40c340ca87234814e824b2f99b75ee8abbd0900c7437bb764a84b952e09f8dc8c7307a9bd3a1bd2e25ef58c8f50f737b94a98780eef7549bc25e617b93a976eccc1b47d4a88e9b50d72824e9f29bdd0f46c8dbbc728409b4757ba0a39a5c3dd023f8fa39a1aa96e825d027f20c4a952779f477087c8d332792e548a66f4ec947782361e918edcb0938809793c164b0d0234df413980654098687256ea0a20a7384b949f3bc13d221ba14330b75ca4ac94ef4b892a12e54355e833dba404096c771be664dd523c93add414a11fdee07b8f752984651bcc64ec950910d4e8e923aef2054a07732a0475077994a54094c6f25a2946514c0c36777952e97b98dbb334b86108d31be4a927c1eb254b9d273b940c2979986f7b82352e6f728889f4ee3fc3e4ca4e9bd521f53edd39a3c4e81de46917b81bdea125319077ba22879bdbaf906f0653789a8d23d220d27703d9b4951a465488f26f6eb950d27ce624af701be4a617b872c947d4549b81b62aa13e9baef4263693c8c06f7c9b49f929ccfe3fc21af596a5423c777b8c6ef0374f72b7b81b5bb35445f210f337794a3bc11e77778f63692a86bdc7330c943683865b333bcc603c98c7e47be493831c9d1e299ee87b94e63da466f08f31838667254d51f49cf7969fe88a1e23333778929cdca91c252ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Offset 77 0x100c4000000 0x18140b9ff111 :=
  check 9 11 18 0x33bd45480ea6382ba49972a06042e5b11869eb334aa3c4e8264ca8a8ed0324454e5e01e62a651fcdc8aa3df6637c844e1e6309191ba48d40d110e93fa65ca08d86cb423e229193a97bed2aad1198d89d569321058ca75ce4a821a793892a1098a9c46b254fead4ba7c4b808742c34ca7104850b1b32aa52a06538a1425ce23e5529508e9be0ae93d5ca04d636fb429c5192455aa702760639ab5f611e635089f08da561afb43ca1082c6d028d5383d51a4e8298ca86a3491275cae93e49f4455e3d48287bc34414e2a74ac44538849d442e124ca84a77293e7792ae909527e5a43c4b54ef940d0b3ec0db195384ac826d7dc461a3ec1f72b849eeef29c3ddf695394994784d4ca729b436bec0fe4b36a653aad4b9ec73832a64ef4b93e2454a3e87da0a850ca11f2d7da5d2a57845cfee507f82a7c8f25ca73bc13aef4b95e0979384eabe2f053bcf742d237294c123278c7093bdca5292a0958bc150909bc261e4750d82b955e6515e1094f9d42469f8bc153a11e9f09d25e3aef52c643389d094a1a4ec2cfa5291b175791e4b81ae2eaf4a848a34434952061e4eabc8f10b31a5dca132972bc7f2747d1238ba131929c8484ea05238b94f054fbd5d283 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Offset 77 0xc4000000 0x19140b9ff111 :=
  check 8 10 16 0x10b86b740716e9df314261a2870342dea9d0ee25c1d6629d6e90a4a929090cd606848f63de169d385ea9f29c0ef48a9cb60e25b4e83ebd41cce28594a9d7b8fe1dea50753194a0f5a1994a540b749d10b7aa552e8f2bc7b8f71033d9ee9683fbdcef47a5e1a8a95e077a552e4fa3d4a07981a1e7fa5c9104b4ea774b94e4aa64778810a7318296433f7792a38a16654b93e8f6ec4412970a740909e4e29d27bd525454dd094bd4f20259449f0d151a3bd53a529fe061237aa752d1eadd29450ce17ac0c94885274f585a3282c35ee022af52ea46733e8ea40a7c07391c853e102f5415f2059409f51786a7422af5409ba328102f57c93f4b3750d4e9ed5f07 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1880000000000000000000000000, 0x3028142082000000000000000000000) :=
  (branch 100 (branch 101 (branch 96 (branch 112 block0 (branch 117 block1 block2)) (branch 90 (branch 117 block3 (branch 118 block4 (branch 119 block5 block6))) (branch 89 (branch 118 block7 block8) (branch 88 block9 (branch 87 block10 (branch 79 block11 block12)))))) (branch 89 (branch 64 (branch 81 block13 block14) (branch 134 (branch 86 block15 block16) (branch 141 (branch 118 block17 block18) (branch 57 block19 block20)))) (branch 117 (branch 96 block21 (branch 86 (branch 78 block22 block23) (branch 81 block24 block25))) (branch 81 (branch 129 (branch 115 block26 block27) (branch 137 block28 block29)) (branch 77 (branch 125 block30 block31) (branch 73 (branch 125 (branch 87 block32 block33) block34) (branch 125 (branch 69 block35 block36) block37))))))) (branch 101 (branch 96 (branch 112 (branch 125 block38 (branch 75 block39 block40)) (branch 114 (branch 90 block41 (branch 80 block42 block43)) (branch 116 block44 (branch 117 (branch 90 block45 block46) (branch 119 (branch 90 block47 block48) (branch 122 (branch 90 block49 block50) block51)))))) (branch 93 (branch 92 block52 (branch 90 (branch 114 (branch 117 block53 block54) (branch 117 block55 (branch 118 block56 block57))) (branch 88 (branch 110 block58 block59) (branch 86 (branch 127 block60 (branch 134 block61 block62)) (branch 84 block63 (branch 82 (branch 127 block64 (branch 64 block65 (branch 141 block66 block67))) (branch 110 block68 block69))))))) (branch 92 (branch 112 block70 (branch 116 block71 (branch 117 block72 (branch 118 block73 (branch 119 block74 block75))))) (branch 90 (branch 89 (branch 119 block76 (branch 118 block77 (branch 122 block78 block79))) (branch 87 (branch 114 block80 (branch 74 block81 block82)) (branch 83 (branch 114 block83 block84) (branch 81 (branch 114 block85 (branch 119 (branch 88 block86 block87) (branch 117 block88 block89))) (branch 75 (branch 119 block90 (branch 114 block91 block92)) (branch 129 (branch 125 block93 (branch 117 block94 block95)) (branch 65 block96 block97))))))) (branch 88 (branch 110 (branch 116 block98 (branch 122 block99 (branch 124 block100 block101))) (branch 130 (branch 78 block102 block103) (branch 122 block104 block105))) (branch 86 (branch 110 (branch 78 block106 (branch 127 block107 block108)) (branch 80 block109 (branch 75 (branch 78 block110 (branch 134 (branch 57 block111 (branch 50 block112 block113)) (branch 57 block114 block115))) (branch 125 block116 block117)))) (branch 89 (branch 80 (branch 78 block118 block119) (branch 110 block120 block121)) (branch 78 (branch 84 block122 (branch 114 block123 block124)) (branch 82 block125 block126))))))))) (branch 96 (branch 93 (branch 88 (branch 94 block127 (branch 114 block128 block129)) (branch 87 block130 (branch 86 (branch 94 block131 (branch 114 block132 block133)) (branch 82 (branch 92 block134 (branch 127 block135 (branch 64 block136 block137))) block138)))) (branch 117 (branch 95 (branch 90 block139 block140) (branch 81 (branch 90 block141 block142) (branch 77 block143 (branch 73 block144 (branch 87 block145 (branch 83 (branch 119 block146 (branch 56 block147 block148)) (branch 65 block149 block150))))))) (branch 81 (branch 129 (branch 115 block151 (branch 95 block152 (branch 90 block153 block154))) (branch 137 (branch 114 block155 block156) (branch 115 block157 block158))) (branch 77 (branch 125 (branch 119 block159 block160) (branch 65 block161 (branch 57 block162 block163))) (branch 73 (branch 125 block164 block165) (branch 125 (branch 69 block166 (branch 87 block167 block168)) (branch 95 block169 (branch 83 block170 block171)))))))) (branch 95 (branch 94 (branch 89 (branch 123 block172 block173) (branch 117 block174 (branch 77 block175 (branch 73 block176 (branch 69 (branch 125 block177 block178) block179))))) (branch 92 (branch 93 block180 block181) (branch 90 (branch 81 (branch 117 block182 (branch 129 (branch 114 block183 block184) (branch 93 block185 (branch 89 block186 block187)))) (branch 93 (branch 86 block188 block189) (branch 89 block190 (branch 117 block191 block192)))) (branch 88 (branch 93 block193 (branch 89 block194 block195)) (branch 86 (branch 93 (branch 89 block196 (branch 84 block197 (branch 114 block198 block199))) (branch 89 block200 (branch 81 block201 block202))) (branch 84 (branch 93 (branch 110 block203 (branch 114 block204 block205)) (branch 89 block206 (branch 81 (branch 117 block207 (branch 129 block208 block209)) (branch 77 block210 block211)))) (branch 80 (branch 114 (branch 81 block212 block213) (branch 118 block214 (branch 122 block215 block216))) (branch 89 (branch 76 block217 block218) (branch 117 block219 (branch 129 block220 block221)))))))))) (branch 94 (branch 93 (branch 90 block222 (branch 89 block223 (branch 86 (branch 110 block224 (branch 115 block225 block226)) (branch 88 block227 (branch 87 block228 (branch 84 block229 block230)))))) (branch 89 (branch 90 block231 (branch 110 (branch 116 block232 block233) (branch 115 block234 block235))) (branch 117 (branch 86 block236 (branch 116 (branch 130 block237 block238) (branch 76 block239 block240))) (branch 77 (branch 125 (branch 123 block241 block242) (branch 115 block243 (branch 110 block244 block245))) (branch 73 (branch 125 (branch 123 block246 block247) block248) (branch 125 (branch 69 block249 block250) block251)))))) (branch 93 (branch 92 (branch 116 block252 (branch 86 block253 (branch 126 block254 block255))) (branch 90 (branch 86 (branch 76 block256 block257) (branch 81 (branch 89 block258 (branch 74 block259 (branch 84 block260 (branch 114 block261 block262)))) (branch 76 (branch 74 block263 block264) (branch 71 block265 block266)))) (branch 88 (branch 110 (branch 125 block267 (branch 62 block268 block269)) (branch 114 block270 (branch 86 (branch 89 block271 block272) block273))) (branch 86 (branch 71 (branch 110 block274 block275) (branch 127 block276 (branch 134 (branch 115 block277 block278) (branch 57 block279 (branch 141 (branch 50 block280 block281) (branch 50 (branch 148 block282 block283) block284)))))) (branch 84 (branch 110 (branch 82 block285 block286) (branch 80 block287 block288)) (branch 82 (branch 127 block289 (branch 64 (branch 81 block290 block291) (branch 141 block292 block293))) (branch 110 block294 (branch 114 (branch 71 block295 block296) (branch 118 block297 block298))))))))) (branch 89 (branch 90 (branch 86 block299 (branch 81 (branch 141 block300 (branch 129 block301 block302)) (branch 76 (branch 119 block303 block304) (branch 131 block305 block306)))) (branch 110 (branch 86 (branch 78 block307 block308) (branch 116 (branch 133 block309 block310) (branch 81 (branch 129 block311 block312) (branch 76 (branch 84 block313 block314) block315)))) (branch 115 (branch 129 block316 (branch 87 block317 block318)) (branch 80 (branch 92 block319 (branch 78 (branch 86 block320 (branch 116 block321 block322)) (branch 64 block323 (branch 141 (branch 118 block324 block325) block326)))) (branch 130 (branch 65 block327 (branch 60 block328 block329)) (branch 65 block330 block331)))))) (branch 92 (branch 117 (branch 86 block332 block333) (branch 73 (branch 125 (branch 86 block334 block335) block336) (branch 125 (branch 69 block337 block338) block339))) (branch 90 (branch 81 (branch 117 (branch 119 block340 (branch 84 block341 (branch 70 block342 (branch 140 block343 block344)))) (branch 129 (branch 114 (branch 141 block345 (branch 131 block346 block347)) (branch 119 block348 (branch 115 block349 block350))) (branch 137 (branch 119 block351 block352) (branch 115 block353 (branch 119 block354 block355))))) (branch 117 (branch 86 block356 (branch 76 block357 (branch 71 block358 block359))) (branch 125 (branch 69 (branch 76 block360 block361) block362) block363))) (branch 81 (branch 117 block364 (branch 129 (branch 115 block365 block366) (branch 137 block367 block368))) (branch 77 (branch 117 block369 (branch 125 block370 (branch 76 block371 block372))) (branch 117 block373 block374))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = false) (h91 : c 91 = false) (h103 : c 103 = true) : Goal 199 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x1880000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 103 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h103
    · exact h107
    · exact h108
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x3028142082000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h85
    · exact h91
    · exact h97
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121

end OMA.APpair47a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair47a

def c (i : ℕ) : Bool := (0x104820200440022900040188002010005a00801090c000820 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = false ∧ c 91 = false ∧ c 103 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 198 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 198 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 198) (d : Fin 99),
      0 < d.val → a.val + 2*d.val < 198 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 198) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 198 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair47a

namespace OMA.APpair47b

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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 195 c → Valid 195 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 195)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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

-- Both color masks often have many trailing zero bits in common.
-- Restore their full indices before verifying a block.
abbrev Offset (off r b : Nat) : Prop :=
  Clash (Nat.shiftLeft r off, Nat.shiftLeft b off)

lemma branch (p : Nat) {r b : Nat}
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Offset 85 0x2000c05808 0x58140a0001 :=
  check 9 8 17 0xe1478a508e11e167fa4a53823e6e538edc2389f5261262873b7c94e7118c25420e6f23d0a4aa4e768d88fc6c41d26854eb85070f095a9d1e23d4a3a8909270d4b47f4a870a4c858255c2388ed0a2362b476068f0e13d8feb34e88ea14f201861ae14293b0f02153b3587c6d07051461fc41a74850fa811153fa9452c141174ed0c4ea0c793fbe42953a39a1a12d1c9cc9d378f30b47bec1c31f87852c972d0329e65a43ace167f81d481a9c7723dc31d05f3183298d665388c905c25d05b879f642c23c82e111e713fc763fc829fe3f9f719032a3cc638c2c97a0e85b84a20e2a72cd270d4280fb3ac2c7b1fc626309d98e1e7d8fe7fa9c77528379c44d4529fe5aff0a1a94ba4789a4b50586c2c1ec9dc361ee14a87b0fefb41c7d812e5b0b3f8524970b1edc28f0ff3f83f92e161038fc15c29521620dc23facd3a9721e43c39c2d191fd2610b229f27d08c9749a97428ea5183f9f426a5c850269d4623ea32a7a3d4a21b053fc286fb8ba0a7f01cd1e59cb4ea8690d7dc2d2ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Offset 85 0x2000c05810 0x58140a0009 :=
  check 8 7 14 0x5390ea125c6e853a149d8e853cbd9319093045a1e2ec9509024abf43750e2841f4dd9ca15921928525410b2b33a4d1f46e0a10d42d25f29b043ceaa18e905042b265e9318c814d820d3b2104ed2f1546d054ab25c307085275022849d82847cf69513b1d325fa04ba1e3ac941443830a1d922149d7c86ea141e4ce9347c9582c3d362743d80de7ba78ec9345d2b0514e126890758fa5c731e52ac970c0c4281e5127d415926e8e506f459e48725e21d363f90f82a152e05d3cbe4c90632fa141e50e24c3a8f24292e0a0c70564b75421ba8112e0978192d0a3a8ff054e86f070bf47943cea37a5c9b24c525ba613952b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Offset 82 0x101000602c001 0x2c0a05000c8 :=
  check 8 8 16 0x13750a2e765392f0f045d3ea129cda4bc0c2371f2e93b1901748e4b458f223a36a1425a8798cba970184eb37254ba36a4c958934b90a43cc28b508474c26d06336a149d09e1851642a7d1f0b12b3e61611b4e92eff538ee1f697216791852a7f024cf63790b0341c10a9d2cce449a169f9280f67a5d047cf69724c8b2e8d632cb47911f81a36969b52a08d9b4f920a1424c95a792b2570f4651b42a3f030fe4b91e42bed4ed309596813e5b0b2564be4206d4acb53522e36ff0539b4f30fa591f07b7fa1e458ff2b11d3cc2cfb4b869c7485823d1633215426d1a60d27f1ecca9d9c8185166d0a250a146b25424e3a369e53e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Offset 82 0x20001000602c001 0x102c0a05000c8 :=
  check 7 10 13 0x40526470fd49a54206937ea9c3f8575194e0fe95214f2fb07c98487a4cf23ed1e206795380f32d1c92c0bb15249fd2ac908b9580f24a91cc242a2c22a9f9792a9323e1609591cf2368fa9304d6024a91cc28b23dfa217373ec6d087c04c28aa2ca723cc6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Offset 82 0x1000602c001 0x20102c0a05000c8 :=
  check 9 8 16 0x499f442a9c4bc42c6d433188aced1b69c849294e1372f9d84dcf4a7699ac215164b82ea2c935084bc9536031a6cfa47174a1539e404bd2501afcbd92878a124b0f0851e676c94d824d2e1ad365091f2b12f45896cbd464986b479427518da70704da8d2e18c3f4ba791ae1e04dd2dfa796486307550827cc73d5393679023e9e3ba48be5383cd5d1b4fa1f2169c0c1a69322ca212e75509360d68b05b1bcba9709f64a3c3083ccec856492e9b2020c26d458fa42813e4b92d74f2a197847d2c378f2e5115699921426f4982da843f8b649018cb542287153f9165d4b87f1265d4f91b4544b86998516310d69f479d52b0b0a71b4fa508930973ca6cfd29ce534e5e46c46c927f126d30f24ba6d2a0f6950694d949699f67d1e54606baf9f48da9c102478c9a60d39c9ac4f4d9491496492e9b3f4ee72cbc4053614f419c8fb83c84a234c29d2e699434d04d94e7da0842c6d0334e3b21032666973ed36a33183f65e51a5c25ca212128e3a97268a32fb4cc90851e52e49a84324124b697239264f885a5c4592f4bc3dfa03dbee969712ec93f91b0a32792f2d12f4ce831504b9265b2169a54eaff051994c92847909f6490351a42508f23f4d92514390c3c057a09f49b23ca190a3b0369a1620e7db244b51ed304fc960e20f1d879e40f29b40d2e0f29b50811e7b9dc0cff41da61e44792ed350c7f7dc840ff459f5a624a7d4da8cc61a6970fb3f94212e3d09d7da3c3ed2e49a85a72108ebfc1adf68f69a8ceaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Offset 82 0x1000602c000 0x2c0a05000c9 :=
  check 9 9 18 0x3ec266c9236404e2699d5fedd025dfe47b75020be97709f4127076988724c839f6d326df20174e305126ff9a893126ff699fa756ea84236dd7f9351a625c3584b6035d5262a8db4cea8bbfd92047cbb4d436068d8dc8f1fe7da6c1adf6038cb6568d9d60ed38289708abf4ea49b4c20a9f26844a7e1ac912e27d930370a548283a97da65093620aff23df61ec49902415f6255fed3374a19c81acfad32848f069a04ea82bfc415fe40bec9e20add0fd3aa86069d01ed3b4b6e879255920d3a79346981ad373b464a28ba74890a13eb263a069a167b3b7c810669868694e92a649c42364b1ba934292a3da6c1069d9c88da3c9b47c9a91b4a91e7c9bc4d89f91f3995a4a9342b4e0a12f2f0449743e9e505a68479126f08f82a4c8106f97ccc24d36d38e87109d96c6b378f72f24e1a850f611e6b6989db4c9790825e7695a148312e7b82a74082a16564b394393781e4866b0d6810fd35a4d1e3247925cf695708470a3254b6c91a64d8d34e8d33e9121368528c6b6e87d64c7413b3587826e7685275a651992f9038a3d3a0f2c94a86906ea4ca31910f49a6c0de6b95827b3b2d9be361ae3e049c74cf3b47e1ed342c144d88f69a1e648a6a0408f9cbe63a86c15214283ca3c1f86b47a3ed3051cae76c909e9ee3e90c15174a89ea5c3593d3786b4093ed328d3ae1818dd254ac89f69a324da068b86f4e9424a81da2e9564c140fb214d9a620b2507140c85174e942f97d8081c64a31d4b83dc5c13679429471d6e9f6810a33ee72f904d9e4a34488d9fd2ac927e46c3ca6d9212e9508d944979c9fd3a508909441ae1a4a8da7109527e367f08f95cd29b42c15fea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Offset 85 0x2000c09820 0x58140a4001 :=
  check 9 8 17 0x1074ca8c970fb3f884a65a64dc1409951c16368aa1e45936e10fa96c2c04cd0cff4d98885a64974165a4d8faff11611ba1946fb41c4ca044b63685a0aff4a8474ff414e71b1fe7da8d0b04acde16d347a7c44846dfe8ac75093ed461fc36a3ccb1dc891153f90a237054be16a51192ea8d162144b51f0b0fb9eb8439820a3cfe85ac40fb8a9fc41532e12ea5aa34a841ccc41e56459f6a30455c2799ea0a1ff051068b21cfb1c2a3478215f64f41cd0685a19fc8ab852d42d2b1b4fc5c21c43a2d361054da2c438f61ed6e34d16a34493e23705085a2cca4f9129b11206d196733720d164fadd3258844adc34d1e9f25c23e32b103fe723d38996a34080fe8f27e369992c25e5a13e63265fe1324b85a0a9b20e1c60a7d88a98d057fa16d34ac348b81ce62828ec21c9f4cb4d2a2368712343b4d0b2dc22e7398a7ca536812ad32de4685c9426d0f193e8a327c294a32f93f1b051add12102890fa9b1b49f3883ea6d0b65bfe3a13f0b10b4acc509032a6d324150b4a8ec22d365102dd62774d821f234dd352a7d86c0c25cfa09587d4d0205f45b841fcf243a6c4bd0521c5f398fe9f02050a7f87a0685a563620a97044a660a25c8b4ac2c1034c9ac9a1947d4aa6e1ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Offset 82 0x1000604c001 0x2c0a0520108 :=
  check 8 7 16 0x3ca548322c3f88b8accb459066d045c0eba369f425f0b08536a84cb20c8a86d3e9fc475424dc0d161b48a8a72171528cfe41c5c69937034a881c8c1fd2a7e94253c5d0b042a6c831fc9e40da7054fc6c1b60a28436c2c8584193cff174a88bc142370585b4ca34f899a6c0c29734e6f0b3ec41e769c99669865cac1d4c610b9c98c7f34cdb2d13669c760a0625f29c42e6ecb58836a2c971fd2b0f7ca3c46c9e1472d4da162324dcb420a8b379471b4cd3e28c32dfa4660a23d4650a2c46c9e952c62e28c255164fc2c15126857659427722e3a9b20a2366f4ab4c958cb51bf60645c0773ad2e5a950951154ab4d1726e5aa308b9de5a8eac5f2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Offset 82 0x1001604c000 0x2c0a0520109 :=
  check 8 9 14 0x82c3c25cfeff026c9f3f3f882bfc814bac4a123626f237d82874b98c6d23415fea3087080a3c8982a2d320f24392a815381fd1ea726a85846df74342cfe9558c5c07f91a0b2b5194e9f13646c0db354ca050e2366d828454f29b4a89fcd51927c22e3624e324c9370501c4eb19449fa50882c6d154abfd1d518119919954649a04972163fd2e9558c0c2552e05d4292a970b74c82550b233fc3d0281850c7d3329c4753621c214cb0545d2a7f082a2d3250a5e5892b0b048d368729e7e8f84da64a1829624ac0e36b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Offset 82 0x1000604c000 0x2c0b0520109 :=
  check 9 9 18 0x11d7ea64890972e811b7e9765f0d21d034ca04f914e1ad325083fa9c1acda3fa64a143adc869014d9266582dcbb0f21d4e077439b42730d8799c979cc3861a974c88750acc2ddf21cc7f4988f0ff3bc0d1b1fc0ff0da4a4ab320536b11124181f6730f11b3fe3b034d86d08f8787323d0ef950869a848d81ccdb1b50936057509cc46d42ff2ec153e32c1fe717ca5d6210e21d3649c3c26d0210e9b11f8793e58adc7f9e92f082adc9a9f1fc918874d932818ec6d4559a142370770a4646c52e368ab862e22f1b1438d923358c60ead37ca2eff9688bbfc46d1f7fcb40818ba57458a898c5e3622afb4ac8b25697195fe7f00ae5f7dc6d159e85f81b841fe0a70840845ccd237fc55077cb4cba41412e63265021c65a9b045ce6388ff1b278f61fc1e9c489039c5cba991ec22a2d2ca4e62e108f49849be5057d863415fed38682261a699b51511e04b8ba0b1b32c8f278205373d8a9fc1c2634784b0c69b102e186a5c20b1b699c248d058688db4c1bcfa7911b4f9cea610524caf0d51c0c11739cb6560634b92c1acf6a326536ff09f8b8fa08ad667a4d0993f9f4934d88b9fc4365691c0dc20f31b4341fe1ee1049d362a84a0a1f64af969bed4e1265b07d9c5354794e42e067323608f7da171743410b5127c3cfa2e9fc42e6e105a19d5fe0bb3d10b3981fdfe413a8e32d7ca061cc7f1074da16811752d1c61a975884b9f443ea6810214ff5387907969c20874d810b4336994ff0f9ea171b09c9fc978783787b3fc3d030de974d93b049a644ba5c0d17708cb0be31a5c8b85c356695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Offset 74 0x1000600c80001 0x2c0a056000800 :=
  check 9 8 17 0x256ff1b4dd20cf61fea73f9273521ed342c3fd2e24c9723e161fe5d3743ecca4b9fd46751fe05d96bfd0d4b8f221f2b48d0311ed33ec7953821e3d96a3c1270b34cba0a6d3ce30f025e0f2b3ac2c23cead396bfd42f9042a6d4e1fe48c18c8eff53a6d0b3c80e72b32c6c8f11ef9699060925f0ff539b44582364b239b487a4c832f89347c2c2428d9cc7b47b4c8187b032cb535a0a128f8b881cd496cc4d37fbf5429914628e2e818da43c264da0f25712506485f67f0613f9cb0b1019e885a847f03fc5ea2809a665124da0cb170f250a164d869caccb0f47e5b058d89b0fa3ee161f418e36a74d9e441c7ea4c7b2f94ea11339a90f7ea164da5c4852611b7dc84fe1e47f1f52e3db4dfea507585846e865d3f87f4d90d024cc31718e5b0b1fc42e368685f4291e0174af2d8bc6c8f0cb0d414ff0f032c5d053e48fa1a1a11f1725b0d85848e0f0d46d36fb4183fa3c0cf279d6ae83a0a4dbfc0ba6321e0e478f70d4b838cd420e36479fc24c8791f371071b3fbed0341c9b91e8da47050fe292613963621c45e8620e367f3992e0e68740c9347c2dbab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Offset 74 0x1000600c80000 0x2c0a056000801 :=
  check 9 9 17 0x22e20afb42ac4890439f53211e34c34a6c891750b05085698f29953847b740ff2ea9d0a0eab7479264dc140a77fc84fa995089b06f5386f4dc6c9304d4d83ca6cb753926474c267bfd4a47c7da8ca5014a6d91c74fa42a6c26d0a44c341d546069b763a7550870a1426c62dd58a3cef03019499a661e7dac61a7f841e1a9711ea13b89b1051a4fb1ad1e4c9fea70b72ea84da0da791fc0f30190a84a752be46e88342830a0d320819bcba6326c11f0f379a6f9032974c64d9a69906f31936dd1f54206d50c141432582c5c0512b8f3534184846d4d4653fa0e2e85817487a6e431d45d428c83c91c0ba578783f95c658ba0c878879b5368ca168ba860b1b026b4e427484b9a72104d90c14e94d826e0a7499c20b351f4c63a616485a65f08dc85368ca17013f542ff52a2c5288691eb127a16323868e147c0c04c93d46752963a2c6163a42959e9b22646ff4b88f09ba5ceab16e8e10797fa2e7ea643f8264fa79709fe7ca8c4181f62a85a6dfea521a07f3197532529260e23f9c2752151e1fea54dac5f6e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Offset 85 0x2000d01840 0x58140ac101 :=
  check 8 8 17 0x4ee3a82ce45290e4c854d3a51cbdc21cc8f82c1c23ce2ff1055a86b53853c7412197a2d2383b85054ec3409d82a428ba189d264274768f0993190a40a9c0a19ed4e732113b059584b63a28e4f90a2c242e14e93241422d3a4292582a426b479472b2860e1014cc8c18c993ea8dfe13a24b2b82a3c7d28616f9099448a525e8f22496cac23d0a44c34f982847a95d213242d433509d8dc8410a898dc14a37fa7c4791613aa787875265fe92a0e132539f445a94ba3fc38a7499085a7cbe4e80ee364588549cfe4a8f13a23d0d11f2da7d0a44a9e0a11f0b08f3ba842da9c93029cda5b9e8f647a748b4380a13a9b51e40a9452c15d303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Offset 85 0x102000c01840 0x58141ac101 :=
  check 9 10 18 0x95a3c89046e6e5b4fa1e47a9c4d885cdd1ea5023d0e6d2ccca1668b23cb222c33b85125888facc8923cb125a747f88e9ff2128d323fc18dfea321df243c47be47fa644dce65d0738d91e870ff8b89f09ecfd1f9aa3a90c6c18d3eff2e847839c6d4e5105f399d401dca3252bcfc8f8d9237f93c29c4f9ce360a795ce5fe5d36c150a23c08dc5ce68f289123ac1411b3d8de851d48982acd3a07f93d367d0ff82a3c43d1e7f829e3aff2e803bc949f3f47caf1b0a78e86d3389eff82a154aa101633d40a744ea84f64f84b0709ecae3fe170f47887c151d2c44750b87a3c21b052c4e24cbfc485c221e0a8ea75360589ed029d0475ff051748742a847487f9456227e6342870c7d3f43a6cb61b41b6168f03868e43478fa225029d085a3cda09e6d4ca84174a213782c2d1e40a7ce60e12bc3c9f3fc388209b53a0909b6364ec954a709324dd130517426eff0439b9fe8f52ba4871320e28f709fe1c60a2750e1fea574a6d160994d9125709921a87224ee0e2ff40844c149945d171f27d46b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Offset 85 0x2000c01840 0x1058141ac101 :=
  check 9 8 16 0x9b5a90541cec5abfc13f2d8e9c211f59a149d27d17829ba10e41b940e58fa0dba10efd5093ab31422860a9f8582c5caa7274a101de0a4ca15429f7f8b304f4fc1472966b109d2656282bfcfe1364ea1c405fe2650e70ad48308f9bd3e1ba6513c9f8b85aa649f2761a2d427b1f95a9e9d9bc2154a4c93e8383813a71a5ad5ff0545c6c46e4220b0d09e8b26c9f5a94211b4cb943ba8420b4b4dcfe2af1f918e5374409165b48e36b57fa8c4187fbe5424087fc8c1629341b9414e9386942b32050a21c1ba931e8f907b53a84dd42acc814e830c2c5b1ec8506b5ac344d886c8d0612b7f93a6d50be44350a58842a642154e4dbfdba5296ae502da0e1a20aa137420aa13754e3592685a153ab3338328b611e7b5ac5c42d06f907c9ae7a0dd41a64a7295620936eac62a1ac4cb74b142b94409055382c49f3d036c149edd4eaccfe0c2202f947a948086b42a74032904af05429152148587ca160a8f2054a4da0c42a0a10a9084292ceb054e92611b59a1c8084eaccdb054cb748681f51f21708d216412cfae123d054e834a24831948f0814793c8286b4482260a8ec3536854c8174af3b0858dc14ff0fe1fd060db0547c5ce552ad5170f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Offset 85 0x2008c01820 0x58140ac141 :=
  check 9 8 18 0x13225c3ec0cfb43d36e52069504f963074a9661069928c1170b9987b519a6952e86992e8328c25cd385a0a1465f81a566e7301a49a833c88b5181bd17034548ea14484d21039fc8d0e519627d4d81347f2ea2c9f10327c9a9b10617d1691acd3227f15414929433d9b4414764f9cc1be0a9191707f4d8e6992c439a7df608f8369bcf230d660a3b48c989154fc5e073d04f69691c5606878fe05d37accb1399f52b1b10b599033ea3a0e2834f821a1c973ed464c81fe2efb41c46e0683a1f151035992e7d4aa044a881c84954f9622163a03ed2b1b39890c0da645a7c993685f242728b14152a40d3204f9cdca799693421695589f4961a69f082c6e0f2112e27c972c616e51a6137269e495105289b53e5892e0f29b25cfb03378a313e6d26e10d467d40a3c1bcda236879c406f8d8ec9f38c14814a81027d20c8fa999e4f023c96712049e33d2e9509540bec0fb49a0895408879a68b8ea0a91c1e420a1c3c9e51d2c23e3646d3e08f58c6d334a902738b89746c0de8b90a368292b0759834d0e51a0408dd2e3b3f40a2c4d07d438269bc8745a6c0e3211ca0a0d66f265160de712653e8f23a41d1b9087b82acc2567b0df211ca6211e711740e51f214156240a56069d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Offset 85 0x2000c01828 0x581c0ac141 :=
  check 8 7 14 0x7fc647fa8c991fe82a6c2951e3fd2e4381bea68f43486c145044928932ff4dc0c0b267318fe19d3a19f0b04be170d31a3c7f4b81217d9fe84d0ce31740c45dfe23633d1e4e9f4cb81c6546810fb4787b18c82c84dd4b86b1ec434485ba817d83dc5c997fa0a8f10f91820a75fe6ea1a973f90320a40d9e630618684b1ba81264fe21e632641be66cf1850581a3c4dcc611f373fe1e25b4b868ff43606978589d2068720c7f21e0e29d1852e81c1443d032ba0e1fd32ff4da540cf51bfd0f4784759f0f4b8a311d4bc3c3d88bbed0d47a36ff3f887a5c1ff0f4ba365261a92a54678654c8611c48bc35254a94a8f8591b051d4d1f03434504ca09e792951e2561b0b11da0bfd36e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Offset 82 0x1000600c101 0x2c0e0560a48 :=
  check 8 9 16 0x1fc3fe32a31e4698698fe634199e65827a0c18ea69b34e0a26c1a53a47820c9e9d69c14cf83882c6423e5647532151288ce59404a182a6c132a3a5b4dfe095d46970f46c0813fc3ccba588ec3d0b19040b3e1e748831d28f43e364ec2e2e8b1374d8429b485b4ca3479024e856e0afb0a18e8d311b459a69b2860aff90823a858dc2c3c9fca38ba7c08b8bd04fa54e3a82809f36ba4c6a113742818e6e6d74a3e1621e4f28c45a751b1e474c2c28cae0d66d26f0b47836a2d3b0520a27cf274946233211213e9e4414dae928d96ff4d8485fe8297c7fa7c10545a74ff37a6c54cd62366d859fe11b749b4992747b82a3da7030a5c3e3a11b3e95c3a4fa30a3c813f80c72f459f48f3a6163a4a30519f63a8f047546639ba02ff26536e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Offset 76 0x400180304001 0xb03815829240 :=
  check 8 8 16 0x8ece41ba8f25a54e513b231123752a810732162e4848da7d1782bec47e0a87898c6e2e4f8a0a55caff07306b3391e8b25e5e1e4396365d2050e02392e6284a1b0308f31a2c1cdca8b847cace5879fd2a0feff137394e60fe957f9025d0874b8496b33781b7409a8b25c9f97a069da087f0a136a3cb308a36a1a728e51431b274ba08fa598502878e84e89d11f1b8bd65230a6cdce64786d4ec0d0d82c2c206dd8e823cf31b43440e3686c2c12b0f40e3705258a304f85a0b0d1964608545c3d03042c851622e06375ca79010b4d879166d3fa064fa549b86772a064a84b49a6ec8cfb3ba8dfe9b12f1028f22d2a07da7d2a7323c9d82a3a1170704da85171d13a405fe838ff4f839cb48f4ac16420974d095a088f8db749d06d01763e7723e9a9548662ff080a7e364093a7fc747f88fbfd2a4493a47c1606d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Offset 76 0x400180304000 0xb03815829241 :=
  check 9 9 16 0x3fc0ff97b966e5d2160e27d2261a8724206b3ecec85acca212f9fa2e2e1a73f0cba9a250e9d0ff69a320d32ba3ce285a7c08f90a1ce223e4f23c8fc360621ad34647f32c4dce265c5dfea306d48606598909cc4d86d4851f034f8ff23c5661621a6f6987f59a7c1fe572c886c8c38bfc794f90e9b4289b08da2c8f8584793d366d508cf07396a7c7b0a12788f4f8de439b53a10f0b34c28cfe4f843a849f85a326995c042ba636b34f94615c91c640db3781a2f0b509a603fa8cf6fb25a4de0659a570b1f681b4d2a73067c65164b896a832b090c6d3ed34a996ff0484f6a132c9f4584f1cd0334cda07fa8c973d9c422cde43c2c1012c9bd1610b389fd3e43b4d2a9d2e81cd069f09a9b0ff4596618cd321a9b3fc714f92e85022cb396935033981bcff2ba2cb34d81a6777fc350351a244487fc841a721434e23fa241c5fe069c85fe4f1a7031b49a9b4589b06f4da2c7b10d659fd664fa74d305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Offset 85 0x2000c01810 0x58140ac161 :=
  check 9 10 20 0x1bb4f339bc092d065a6eb9535978be378fe25f493e50225a829361a1054d934e110526c243852afd4e897cb41e562dd1f41f6460c6b1265ba8129e48d199793f0d070c8c70a54961c32f1bc9b58a76669704c562616e886a0c7281965e494950edd4c882c7c2fc5d424e88c81a93e0a85254613953e0b130b742163e309ca9b037a160a9f274fe2841bd0a4e8f3053940ff1d4d6964d60add45c6c7089dc340de734a93ee126e362361bd368b3f5421370504ea7d0d85843a7c9b1214ea1ae191ccd2f0727a01174f37b867a3b4aa3a0f30b1370546542217052c4246874d9fb3f45c42e0b1f6e84f95449a54384fa216328292a978681364a4b46c1170b92c7c9f865c14b17088e7e89fb2c9b41cfd86a5c0759292e0a7ca841ed2a0970b589329e810a9b9f92e0add4ec0c42837a6d160858eb74fe036c15ba4a9ca4f050c2c4aac66a6108785822edd4a9fd620b13f9173d1b437a6a2ea140fe5d2c52a4d932dd829940f295043a64b1a4a32dd3088b26c7f42a063629c1da544c8932650a7281631b2e9fcfd2052a831321f333105659fc40a6d0a10ab109b268c6f93f52a978681d5627f0cb3fa5c992849b0374824b913351b67a1a440cdadd2c5370523a5883aa0c06749ac4752d99624dba8520a973f84983f9b5ba4a8f705205373f42ca186f2050a0cb829f33d4b85d25c7f10595a067c9bc3f92e811631b858254b19da5c112458fe6fa590a4bc15364d042d2e5d9792a8bbf53b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Offset 74 0x1000600c04001 0x2c0a0560b8800 :=
  check 9 8 15 0x42c85a3ca70539263b42c3c19647a161a23d3a4d89d49c0c7f051e367370881098c6dfe9d3fa1621ae1538869fd3607d4d9fc29d0a14e5d274ff0f05396c2428f9ba0e8d9cc23c931ca75c30337bec08f70a1c8b9fc9b02962e8f48cfefb8d810a932fa74275264349d27a2e318184414ea9d2792d0d07d30a4ca5479fe1e831361174793e061cb0b07fc5cca909068f29c8da3e23e2e919fe498454de8f24ce585c0ce613185a2b170995391eff41521123829fe22e834789acc4c226f170fb8bbfd218ac3cfedd10242c2074139887cd4cb373fcba41c3860efb3a44ae1f05869090e2f904db3dfe206cf23cfb859c341038be43fcf703ac885c25f621ae107fcaceafb4f48710e40cff3d8fe41a1acf879941d47b87a0619e7137a4608f3a8f70f05161249165f290c8e867fc153a08f81a571547c2073590a3f0507b87a062167f8a90f82936ff6e88f4344351e20aff3b9ca7d9c4276763da4686829686f9435237d8fb11567a0b433a5fe7f0f941867c3cff3d8fe4386f20a7cc3437bfcc20de0df0782c34ff38a6c1363f23df2067c950d31be4424c72b999ca05da1be52b1437ca74ff0968f87c2e5a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Offset 74 0x1000600c04000 0x2c0a0560b8801 :=
  check 9 9 17 0x1bd3683081b854e4d946fb08ec342570f3ee1a8f4ba140f32d4b87f0fe831bc0cb2d3aa5d05010b0537c3cce51b2d1ea5039b86360415073f7d9fe974280ff3c9367d7da8c1c30d7d9fe3fd4a4da5df2294385264c8f94d88f528ea42bec14a4d47a5c11ea33a92e1fe8f1fe9325e3220a991218e9f536dd819dc14e8514a10e4f4e8f230a0e1e1c4081c2c7719194c667c343fa9c1371d7c9fea51f219f0d40d369d4b87f071a4a5c931f2a51d414e9b519f425e1a8b9f29d7d843e32a710e3fa740ff47a8cea4e8519f44991e24a8f65c5c0faa325ceaff8c83fcb71d4d812d2e8f274cb12e4ea6e17036ea04126854793608f8aa94236a727a150649410b3fa3c9b96bfd03102031cde3b0b4ace1478276a770c3485a3cff2050a09b8ea044dcc64da3d4b0f4b87f085a0e6e7fa5c99047b854e23c485c30d204ff4b9268504ba3e160814b93536a57d89b020d2f0b45e82811c423e164da644b8972370307dc6d4687a2a4cbfc3188798c714bc2d17479d5bae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Offset 83 0x408003006001 0x160502b05e4 :=
  check 9 8 19 0x69a641e66e7fa9411ea52154208bc6e0a8906543a0a996e84cbfc10e9d37c1443df2fb1fe43c87a748926495bfe0add4d8475fe7911b43b74fb7e843a744387347c6c1e6364ea9423d124ec92a4c236419a9a491843cd5258da3ee94250a23d4a1bc2362ba9a1c0e71ba8a3cfb4ec148792514b214751e06b3ee0a8f1f4a14ebe5a66d13623c43a15c21c27910d70bec1b62e7f8ff7eb75321fe793a54ae501368526d4c9e38448cca6b174a313d4294a797d8990e14c936a33a43893674a14136e97fa940ce5327a752e065438997fcd4448858c843d0a4f25d371d6e91b1ba6b023d331b6e9e48710f191c41e6920fb3b9090e4dbe4264ce05f359374b42828cf53ae13a5a6811f220434d031d3fc22e639a9a7056e8a101c61a51829d31921ae10dd43a6c1031b8e91b26c81439c274811f3b298732dc6cfb26c9382b4d0a0e969a040479b63705204f969a154a09e8523c890cb40a0add04167b1d298214a33d2d9057db4d3a9f0309cc9982a1e0ec16cf6a136a1a1fea12244de2e87a64816e81ed424b94613a7b7c97481388632643d86d4c92705123415965193af94d80e6816ecd4a508b96d4a4c91703d91ce6996ebfdfa1129d46c24d1e9929410e9d1f86b09f368733ebec9d47be5a63f40e73723c9d37c1486886b3e4609d87d5e428bbec0f6cf4e87923c3ca066e86a5c4349d1f89cc840c73b9ba1b2b47b4dc295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Offset 83 0x48003006001 0x4160502b05e4 :=
  check 8 7 14 0x19e1e8dbfc040c968aa3a0a1afd34c0f22367f25d2a4fa6dfe0f24f92afd8b9a6a503fd46994d823d3252cac24d1211e934c94b2f69837890a1a514292b5126c23d0d276362548510aa51be5ed34fc142761e2472109790a14fd09fc845d979fa9d86882a753e0a331cbc2430d1ccba4792640a644861a2430d1f61e8ba15ca0df0512e12f69cadfa90c3413b579087d3f440a750d978409962f0f4ab8410b219f8950ff4acb43fd2f2145e1e20421a653da547902052f0d4a93aa30529ae72032ce4fe6b27e21a7f1965690a54f70f4d82552f0545c1029d4b48590c3dc212b25012a8f31a94932067b154342164a09da94932067b378aa0a0df3986cac214da4081333d9c9c28f4a8f208f3e93b3990c3da6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Offset 83 0x8003006001 0x4560502b05e4 :=
  check 9 9 16 0xa115732e7a257051accb34d1ea51055280fe8f82a94a110650a76722644c869a6c938290f0d0d665a3d0a6d13621c196974d87169944890555a73397c663a12e8904db4e5e90a1446428b4c6f979fa9d708a526a8c83c9ecfe43b74838b84db4c329e427536871611c52e0e339698f3217ca044c84cc6c818e8817c88f205c21c212699869033b23c214ff1b418a5cd48d83fa25031d6e895a041152eb865f0d23d2ee5142236a54d8e24e9fa1e5c26e81849a529941ee2e3791e7903da066a2660add3f826e5610d3dcec1ee1b2b26cc61ec6594d8693b2b4cd9ef9038c341ee1a1fd3a5d9a93607f9b9954b050658687b4e91e1358699502e14b82732b32c6c1e5328f2740de49976568508293231a1b2b47be419482c3410a6f25a765e06137902328c72b47b85a6951ca137054a840c75054667e1ba509f49d1422860a6ea554609972cbd050953c90a265056e9fc0fd4c975027c882cbca526c09b9cbe505679ca7b4aa5e1e2140e928c34994b9ba8127e375027c9325284567e97374679330f4da564621e375472b1ac4b92b8791709787a65bafd0ce10f4cb95ba0de9518d2e9b9993e3741ce2e26aa11fa0989ce972b9ab75322854a25a6ecac87a6d5182a54232850de7f2760a9f09b2d826e96996eb9636ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Offset 82 0x21000600c001 0x2c0a0560bca :=
  check 9 8 18 0x214be5d32c8d9963da54378fe6586f0f67f42ccb4aa4c030cae967f4aa027c84552a7c93d039183f4c26f65a6c9583fa548f89f254fe9b23e360db3506d275164992a9b8189509f2547a43c65c0c8b27cda9b3cc1420a954d91e8c84ac2c3fa3d1919e0ca951e4fe33a6e1e45c951157ca6d1904c92a7d3f9154d9e546fb0fe2172f28c7f3a4813e5ca90a328184647a269fa630e57d9fd0142d1e0498596c7b10b728fd8aa569098c858e52d9460f2e53ecf67f4a8cf202033c8e3a43909e447607054bc8f95172a027ca8ce90f60fe6f3086118cf27c9031cacf3e872c3dfa954da5c0cf4d8180ea8531a7d2e0f92b8ac40e160de794d8ed160ae8b25c2369f40e6a908fb1908b7ca568190374c2c979d2fd2f818e42f9082c6d368c8f985a2e020da8b2669740c25df245a6a8188198d9f0b095a5e3e8d89720630a2c7b87bf52aa109a1e5461f6a341482a6c2140bf35979d4ba3ca853e17c4589c9ad1e1398e9453650c844dc16062641398199c8f9b84bc1d157dc841171d9ba468388abec8b4787d4da8df20fe40c6d0b08b2781fc973ed05f60ea41d2e49049bee0e7d51c8420a6f3691e3c9352650530c0c4e50b41c25e0e87a2a7510b3f9429996be52ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Offset 78 0x1000600c0011 0x22c0a0560bca0 :=
  check 7 8 17 0x494184dc1d0f6993c062d33f51e1a68f1bd370320640d363e4d651a0421e81ce53600fa9b2888d9fe2e7c93e430f2162431b01fccf3ad2e2f0b4649b27887c2d0b0541875019f0587c849e9b464fd40d2e20a13641c160e4f25c23c4fe430583890a0a4f87be421f1d90821f3935a3e0a85c0da68b03f9a6fb908909fc3e616d3828fd116104289d46d1bc85a0e0a51b4d1e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Offset 71 0x8003006000801 0x1160502b05e5080 :=
  check 9 8 14 0x34d2a3d96c8420b21838136a19ec861ef933c22a81518214c63fc3cfb4180859d98e1e8b50c5c8c88cb952e3f822a8b41a541972d4ab94f98787ec943ebe5a70b0f94aa0a03598e1f053780f99ca2cc6117392147cbecff0f41d0626c2029b369fa4ac0c0834a98cda14f4ac5dfa8b5089cc1c43cd70327c4e61e90806b28c767e87c96070501399dc164b1d81821607250499f67281c850583820b1d9ea428308b9ca069587be5a7531a61fc26656d332df20fe4d99c971363fa2e0a7289cb4c3f9a68b25ccb4a8136a1319b422d4228d360953690b3d1f5a6f945e0622ea34140d64d7ca6c1f67a4e49cc861e4b47d031d04faa31ae2ad37d8d3008b9cd64c2f987a07050634b8fe050c3e72631067f0c2d336852cfe83097959f2d31bcfa950285a66d8181431745ccd9e0853e98dcae985cdc0394fe838789f6993e425184b4ff0f07d9fd060c68b50a54e928e2e206d3087bf5428b1fce5026afd819b5a68cba616037a6d194594627da65708309f41c5d161a6309b6070b0da45c36a0d2a429fe0b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Offset 71 0x8003006000800 0x1160502b05e5081 :=
  check 9 8 16 0x15787a073d4b87f518831fc7936be41fcf209b65a733d1364e485a84cb20e5a8fc161e0613ca0b0f8b83e5a64d99c4db2ca381a2c19703459063f88b1064ba6c7921ed345c3e61e7f9e865c2c98c5c1398aa5df68f87f06d309968b20caba8665936974561e51a2ef996a542544e516838787f7d883a0c1331d269069b27c956994610f4b9171d1b40f99e935f61b4f240d469b0fb51a5412ee94594628c33d469720d3610b40d164a97da67d9ba0411c1257e93e2e95214cb0851393fc863a4a81e4fe4f8ba0e1e0578ec3c43e2efd4649684a984858791f81c2d4215c25a8ec5cbf0b4649c89cc3c309b52a3b9fe0a03949f213fc3d030e972c2c9510f8e84b4cb2b4a91f81c15361370312a7e936fb20ed35188bcb5230853fbed1934c042cd5431d74c2c3f88b9fd065091f41d36065a6e073d7488523e8369c147e90b69a324aa053f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Offset 82 0x1000600c000 0x2c0a0560bcb :=
  check 9 9 17 0x13f1b23c9312386827e46f910d4fc152a970274ea958292d48df2265367ea8423d124c81272f2f91e8b4e83aa748f4344792640a46e10be07549cad1e4bbe52ad313e01ce3f2b4a91608f25d2a75699372182b7448dc24dc4c88cc348f709f27d04fc8e6e86a552e20b1b4f47c9f51d33c8f01d4be47cfd2a9d3f5420f2811371b0574a91b0ae23c57909c4ea12623d3a758c9324dc15bb0309b4c92307ea66567d1ec9b21a1333199e1ed2b3acb5f208fcae5a7541c9b82a552e26412d459c686f90e29d09acb4174be47a74e211f484ea67a2e717c932505fa95508091a6e02993b91640be50d08f3a85b4f9024ca74329210973ac1e0a4853226608b999749f3aa471543463265f2956980732ccd4c63896c79236a103bc751212b1b20719033c0c9f25cb71d454ea81046cea71045a24933ac649b81c1446dfa2467709ac8d053b994a14d8fe11f3f9fb2b4b9a6996ebfc02049f4ba2d05fa23686a6cd37f8485121ba8924ccb4ea7c176421ff3f23d261432b9947925cfe13a4bdfe86c852546da64d87907f6ea6c7fb4d0d28532958284f850cfd2695049a867e47a74ff03fe5a4253a40d0d0d4a9153c848dfe5d4352e7f0fe1031541d03284fa2053a9b0ff5090286883a0413e932062b37242ff082a4c8195c352a08f83c850d4eb4df213e890734c9f4242819e92646dfa82a544081fc9f0d3e8732052a47a5c9d08186849a7d3a1269d23c814ab4dc2fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Offset 85 0x102000c03040 0x58140a0801 :=
  check 9 9 21 0x9197ca726426e637c9328e97448cba879febb12927a7417d3a23c94a749f8e8ff04fc8cbe45c74894c823cbe5d08f21e8b3887140a749b27dc2b508d4588d4c94e5a808b4fc3592479368926eb570847ea27c9b447ad47350804ea4e528d2da570d48c0f73d94a8461385190719188986c3c2170f434378ff2301febe9d25c84da0e33f42d160fb213849b2841f32195a16919c45f136a74fcde7213e09e7b23c39a7c8b4e9c409f3fb8512c911205d469c5214e822e7e6d4f936b52944856a13aa70bb9ba3c8926cda4fa86360ff4fa248d0c94f91a4d92152a2c91a74449214e936b565c144163e3f880c8dca40424e46714f93708dc74e224c1ee365d82a327ea027750877099234e2264ee46d3e5f08d5d84697c8b8f8e57f8fe7b08b4c91a895a8175134d07cbfd0a498fe449dc4488ba24fe279f28b0732f90a7c857448ee9f64a8c368409b5161cc1c4da8b4f81fe365f22d460c64f2367f0ee7ca8c87838994817ca2d321cc1025f4dcb639a7c46a6c24ceea35081c4da9f042c9e6d1cd3e51a3423d3e0be9f40c7448ce250c140ff1b2fa0e4d916995a822ce3052040fe1fc9b3693e45c6d1a4ccc41fe368593f2304da865208b38a660af9040a4e761164f4c880a6df28bc1d3abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Offset 85 0x2000c03040 0x1058140a0801 :=
  check 9 10 16 0x26cef0d3942d61a3953a013285468ecbb2f4f9427314a0bf4f93a6d224a5989ca80a2c235ca7c9234c90d3e60abb08ac5d7e658b50714f96c86afd4624286cb44589ca361a8bc1421a734fc8c09942d55238ea0a2162e86afe3620aa122c1467786ad48f5dc1c9181428598afd052325fa0a91c852b16a106399860a7f4f848e3ab516a2d53e091a7ce7294eafdca0b7494041ed1a1fd6ae527c10b234f9ca7c9432b0c94282b97d075fa461ec4291abf48c9972c6d4603da8d6ae55dbfc454a13384393d3a27e875a811299a69aca53f890c8c8908d3fa2aa726c4485ac1e3a70a761a21429e421927f82cac7f8bb5290a09b9750b215097e414a11fe7341d3a6d01c50e53a850a5f81ce47410679fa853a817c88507c9860a892048d065c756a12182ad4bf3861a414650869c4cb35a0ac92d5120fecb11ebf7ca64358bf7c8e10cb9784156a7186c1cf942ce62fd0a9d10110190a3cc20ca612051a101828c506a54584bcbf36a3420d0a2425d21df25aa64202ffa088107390b84da7ca75cb0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Offset 85 0x2000c13000 0x58140a0841 :=
  check 9 8 18 0xa8c14c921e0ce1bcf3033f88c9e52e810fb51823a5d70a5d0236b94204fe9f0879f4f212645d217dbe41fe1a47a5c8d7289e9e41461ac91ca0939f9747923e1e4860697408c94fa64123469c60a11d4c93dca1ec3ee07230f61e4fe8d0919761e09b86cfc9fa1efb13f3ca1f0370a5d0206d8d9fd3e9d13e0339e502a723c9f4160603cc860a1319f9e593032420f2612069d01866e819ae7a670c21ad068f8b8185926b1e5f211b011f248636242809bd1e6124e0b0f45841517370f93ca044851641606858ee0eb0f42d32649028f27c1170542e064fa752e1e4262c97fa249b25c8f0677f91e23c1f64223d92ff3bbe4262c99fa5e47a2c23cfa0617f91e896492e9f51a9407f4dc3cfb41887c752e07ca05161028b0814999c6f99a460c28b90c3c3982650265539064fbec23a811030d48e1e7f9f6126295170f97a06c935807f9d60e93949f271246436063944367efb41c9f7ca5c3092308b81c352d3f446e3a1f65f4993307206f920e9738845c6cff80b2546a909746812ec9278f67fcc448e0e7fc853203fa66368710f8ea169740810ac94cc5d21414236819086f8284ea062f07458811ec4690f8ea0a415928b01762f3d2650545a7494890a748b82a5c186421057f992249dc8b404f29b1120ff3f97c3fa5c894c845cbec945a8e06047c0d3b291035191644a641332f4b8da44c2c10b2ea061e81822d1a6b484874e93604ea0642a0c3d034c9471d7289712e45a6441d023783eb25078b9ac4281c5fe46d0a5f22c974ca8d52b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Offset 85 0x22000c03000 0x58140b0841 :=
  check 8 8 14 0x20203cc76625f81a1a9915d1b60606d8aa2c28e524e445ca4e280c0d924ca8425c7921d0204299e2e8127d4221afb11d81a5c1fe97a0a02e527d32a701fea34bb9532bb0a3146fb1037fa2ebf3891722e8720d42050c6d0efb4081c5fe9710a1465f25ce2bf0bf7f845e0f2d94a32a140412e50c3d0e818e88e842e8e5f09d42bfd7f313ec2050e7f9f6032c3617315fa5d3209f49c1c4b89f22e529cafc8710f8aa0e8184561e83c5d0e81236237158ba164bc041165f51824d465fca5193a907428daa164aa410f8d93b1745894c0d2b10213a817d86164c5c2528b649a72f3589d08d9034b4ca2c404da40840517492053210f98bfd299ec0cf21417f91e6110364c0546a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Offset 85 0x482000c03000 0x258140b0841 :=
  check 7 7 13 0x11ba387fc8c4dc6e6297c7414b1b4e89cc6d3e97c144c8274b3412a546416362a5771704fc8e3a05aa753e54c8d46246c91522ab539dc757f03176242ff0a31ec47d1781a2ea67fafd422431d528409fe7111d40916bf07d7fa8d5221e22e0a51a944d854cee1e5188eced3981afd3af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Offset 56 0x8040018060000000001 0x14b0281610820000000 :=
  check 9 7 16 0x2061034c92d3a4291a10a81a75268b0b212eff4c90a575051172120af94ea7c8d86992df28b94610391be5174b5f608145c74ff274415171703ee8b1794a422044eeaa8b12d1b8ec0c22d46049a767321698194d37da4c1026daaa2e06f9ada84474e67f88ea84435f2fb4b546bb064beda6475164f8205a68b040a2e3a7d9f29707ca4d1d6993e6b90843df69707aa107dc6eb2c90c99f87dcbce6050c85f2fb40b4d0e12e1f532349f24f27c1a71d069cfcca96c34be93142021b3f3acb527297d890c6d0d3e5a6ff10e214878e840cea5f1f687869fec9518818ff4b90e45ca448502484fa4582052e458b53af92062052e43b251d026653233e91664a8d7ea90a3648428fb54a8c8b2ee2e1cc8b2044f92e87c14265524f8bb7f88d1f6a91dd9245a8e1a1929f47c5f26413e578eafe06086bfd1a22e54cbd923ee0b294e412f0d8289d09797a7cbf28d1a548970fb43aa5935110d87894c0d175fa042369f40e52e11322653e5484bbfc3ed3ae110f8da571d40c86da10299132a902067e779090e17e5b54870c8606972ec434be4359207343b249954a8c1a67725c9097ce1a38d3414de40812e8f210a996c5c102998ec0d7e8b082a2c2788d64a8e1a21c81a2c97424e61ac46a2c974081f7214765270a041cd2e819468d0998ea2e70a0a8b4ea7eb6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Offset 56 0x8040018060000000000 0x14b0281610820000001 :=
  check 9 8 16 0x20645ad43fcc248502a52fc13ee13256a102bf242f9325528506120682116b52a43c97e5a835aa4bb3e882a5c7fad4793b90642485c29909f2fc13b174ca0b2313aa59084fb244fafdc2a307fa8c30be6824cc5a8ff69a1e5fc6c4290e4985295c69a4ceefb12e46d4a7f9525aaee4211f1d12efb06b47b4c08b32a66c244aa490a1a0a987d46362fd218187dc0c8b8b890a5cbf34dfeb540845cccfb09f2c882a2ca38b87dc84a381ad5c205d40a2c46c46afcf934d034592620a8b5da841058d96c6f34c9d20516a50f91024760690afd4217ee120686a5c848738d840afd169f5a87fa841a687508d65fa041f721438d6f90878db25528508b4288da2c972e91a22c81a5d4a096970275026b278fb4ba369f04857e8199a3681a0a8b5a894903648cb6106b8e88b5f92e3ec855210d4ba2ca95da6447cbf0b582c3413e6b2ee462fd26730bf4596a9d90821c5c0eaa9234f9949947c9525d9cc3da75422fc819f2734349d70a8eb65f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Offset 81 0x2000c030001 0x4258140b08410 :=
  check 9 10 17 0x29cc911ee104ba7e770513d328bf0a7a9c7453c651e14a4a57e5aa471d20b194e827a99a5cc42d4e30586cfc4f846b949f91864a2c90a949748e0a07292e564da5c9d2428aafcc97ccdc948142c929697298e89493b2308b4c93a50afcc97cc7c16d4e2ba463f87f15d165d89f04fced6ae14166e0bf1da148b0a92493a47864c546326505459fc54a9e2e8f82473f2f9233fad4a73d838b942471d98942b5324a944822e43054644c5014593ec952c6c35a5625d3e069cb4e27b077a5afca772936132bf324143214b96a64cac185013e9129b54921242b5465232fc24285234132774291abf23cbe2345b3254a44a7c11a4c9c5015a9a602151a5f989c5214057ee5048ceb1d1233f8fa992f936202c9528a544aa636ff21a08d8a99409f38c0e0b0d119708246bf38c14a53853e9d9f8484c6f921aa909098df210391be5527f039c550d7c92b829c29f9b80935fcfe4238a64890937f8b52fd3a0e29369a7c2530d7f94a64aa421a719f92144812f3f949c5fe91894c641328d2ec35c2e59781fd3244974525c2909f4224b58288570c34a508d7f827652999082262e7b03fafc9e17f5b3d913234d5c2e504295cbe52a7c03ebfd3264943232f91252aa636fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Offset 81 0x100002000c030000 0x4258140b08411 :=
  check 9 9 17 0x22e6511753827cbf1736821cbf234ea841cd3e45826dff31368f609f43c5d4e8d2ec13191a7d4210ea134c1311e94646bf22552038c356a43c38a7d4f3103da2c9f9aa851a14e8714e7b45443d0e21e4240e2a29cf6a140c7406d2ec5d164d89b9cc408da714f843a7d6a0a1918db0f0734f850a1c712063a268fabf54b2440c5f9f69f5a813187a2d7f173ed032ed424eb8408b82a430308122c22d3e409c48ba0701368f6bf5081b4f28d21d053fcc9082c241fd1a79224da9d11611542c5c5f82fd174b8e9c30340a848189b087649c331368d31a68706d409c2bf8aa7d6a0d342974bb0da409e47b21c0f2e546881c14ff368f69d13e4dcd327e0687a854e0a185a2c10f2ec5d426993b210909fe06202c913d9ba1e80906a145c154a8f0214ca8b242bb5086485fc76068ba2cff27d6a5383fe42215930f2d445821b3f459966a10b1d649febf5490d2069f026c361e207295faa43fce21e429cf2d313638ad4bf8e8819de0b2109f2fe0672977010739088710a815a976a110505d428f2a72a4e61dc6488ba0d7e7faa41e502a73f82d50ea95d97e46116bf102a72741fd164087743840bed7eb53d8206428728441516bb44805f819e53a81081509063c9761773140420a5d20506475424ec861e11e25276068b05141aa54a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Offset 81 0x2000c030000 0x1004258140b08411 :=
  check 8 9 14 0x39a24a5042e46875ab942f8217313599d927d97ea90c95282a4d6c91530b24c64a241d5923c9524ea961e8b0fa117355f9922620ba8b72d2d6a5094a14f0d0a929cb5286432b4cc5490d999cb0b7f81de5a72870b944860ab52fca99fc350942df60967d9747dad49d0a549a6685a2c4ae9a4fdc28e896c2d6ae51162740e29d9ac05318592653aa61e97090afd3e7281fe7b224e2e527d6a5282429b28c740faa54dbfcfb10298c2d52d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Offset 84 0x4001812801 0xb028145002 :=
  check 9 8 16 0x13f038a5e0e7da8c85adc09f8bc6c972784fc6dfe81821e3a7fc0c0fb92cfe368584ce524f86b8413f078d845a5dfe399c5fa20e4b5fe1065999c9740d848d883acd363b9060832fc6cfe2052ee14c85b083c6ce69f04399c7fb0846cff0f70a64476061c32559a2d6e7d23622d42085cce528da5f0d709fe08b329ff010369fd0f248ca4592ee14c82063e6b28440ce626a7335830994fe5f25d461cc83067858399ad4620c7328c14665819067f8d97c40873509b48b5ba343b53602597e367f08d2fa2d074c8459f6771fc285da8da1a7541c1c27f1d4be8d51a54455164d8fe518494fd8ba3b0341d0f3987316c1f68750932670ed59a2ca3408454aaa322c4590b22d6e7ec0dfe14315041e467093e4a7d28c1361e83843a84b1204195024d8b9ff3d10613562408a350a340a159d56a2989c2059a6cff0f01fcca5f9c93e918e3039f96209f839675120e27c9b2369251b849b1d20e22f07455c250bf63685 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Offset 84 0x4001812800 0xb028145003 :=
  check 9 9 18 0x8b0e61fe819b5169f0e28092609b3dd261a0a0d7e3b0700d6639dc760edd45cb7818184ca24ce246c2069aff6ec0d0d1ed162627140439c0d0d103135819ccd649a1a5f0ff20606dd25d3ea301fe7b1b42847be48ba341ce362368a8ee1ae1091a061a9b10d469f23e536ff03c9ed02253234161270840cf4075a4965c240c349f23636fb083a4c7f46a1a1033941c794b9f223f391fe82c6dbb0351a543ed1b22c2548142c1e2e11b4ab8481869ba08d4366a8397c9b3f48d88dcd5023b93e46e3a829fe7eb74978182127f40885081a5885a364f3fd0187a7edd45c5c46c341b4fa1c51651a0e2348ea04514c50b035b81ad026705f409013852a45c16e4132903808c31b08d91e1643d6e816ea2c0c70b385029759a6407d95d3e409671739a7e09539a1c03abf66a4ac9636b38790b125598b616e5d4092a8703b96cae2181fa532bc6ce69f0634fa46598ce9b81810f1b23e2f3302cd0a993291e8a9f30b03f62e85a14958dc0c46e0607ec0e36858a8f6215667c984207297ea4d1608540acc83be4ff099409fe116fd41d0a4ac0d2e2347093b3ed1b2fa548b20e03d3b686714abe446846a548b1074aa4cbe2552e7cc0d46a112a10b6e8f6958d9f211a8111b035b81fcca81047c5d02040c6c7b92add0b41d66a11038381f4b38ba067f42e3695428950f93d848d2a7b0634abe5034da1659c1d2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Offset 85 0x2000c09040 0x58140a2c01 :=
  check 9 9 20 0x599128b1dc46d66a10265165996b0b8d813337436570b69a7ca71fa22e8d084c5cfe338b5027ced1e42c5d1621566990204fab34591a4994ea916a1668504c51e9fc5d6a469668b4c94e23433a4c73080bf5668b54cbe1e26441822e2a837f846a9e1e85aa5a66b11e040cfe36a93e5a601ccd6b52148b4c94281022502b54c91a53c344dbe447e364d88bb7516868feb3085508239f4da7c9160fa8107d3f94f1b59aa61e22c0ee3645966a9061204ca3e9c21f552077409747d50a143f91622d3653942285528d0449fd9634d52071869dd36b505b5491620426c7e2f99422d66a90496371d1f67e2371d385faa14283fb2c0e30d3ba6ca95a84588b4d94e71152a146d2e068709f6e832e1e8b8090a08d9fcfb0341dc222e9aa7c42e6e375670f06d7fa369287d438246ff3b97d37184bb0350870c0c1b6064590370a029908b2b91e06b36a027191a0e9f5ac1403f9ff174194e5f548204e6b35091e4d8375028f038b750293023cb38e9950223e8723d42852d41668549aa61e1669311aa92842cd26236102772e839be4fb251c5428526c11a5b4dad606b102fa84b61175096c9f8d88daa4813e5a629c8693e891ecf941cdd066fd0a7549f24f814f17a59368114ea93e49f8ac8c2061a54b4c2d8a75493e459371b7f83fe7e8da845081c5374b48dfe09ba595c7f8dc7405f2a96d42fd014f0d919ec8ba25020fe1d4735097d5245a3422cee2061a2691a0f6774dad606a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Offset 85 0x2000c19020 0x58140a2c41 :=
  check 8 7 16 0x10b03f92f294d94611e6d23532829c425e52319328101ee1e7f21ac406147a254611aa321cb14a887c648d45c5c28e322644b89787a367fa548b4d84ba16991da46e1646a548b98887a5c9942d02102a3087a6c869558c3443c7f3fe7e12aa33ca0220a9708d2f94a44a02a38ca160fe5704c93e7e84c341631d9fbfc3fd4643a0a8b07b3e91a0fa7f58a55370327a216970694b8da714a8a5052c3cff33a067d1dc95065289fd620993f90a4d10212e7f81880a64811c5ff1d0459a52a12e7f22ce230897409630d23546a9082a54fe416068ba0e4c83bcbd0543e1640c81a2c22cd24ca5552b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Offset 85 0x2000c19000 0x58140a2c61 :=
  check 9 9 18 0x4bb840fe6d8193edd0ff3c89740c3fe2e3f8ff6e92ea3408814fa343e825705259c41ee1ae12061e12340b750d2341b4e27d8190522ae107d3f8de87c0d2e1fc23df24488f468fe70bec3751a1bb1b435154dbfd46951058592925ae14b9160f9879fd0b0978587ccf4fe812061033f4b8f245932e14aacc0dd51c0c112635192f1942c859368192e5198859c3c1fefd26cf222a792c9f28b252479fe3f44683c9ddfa9f10a137297ec0cb27ca8c9730808f7ed2e2e8a9670f40c237177fa0647a8c9780a9408598d1ef92ce1e81827af94796610eb38d9cc59c0d2a06f6ea54b301d5ba817c826b37a690d91a2a96be427b2d24c7a469ec1d67e3191edd4a82a30542e369559c3c212a7234b31ba599f52a01d67eff3bb743e8194933f6e8f6954dc0cfe4543fc0d1741c45dfe8387fa148781a1a77040d0938be50a468234fe439ff036ea0546b111613333c5c1025f46a9c932ce1e07d45870a354e59c3e5e8187f9b425c45a4c6386a5a529252526414f031fc861fc3fa4cda4581d49f0d4b9c42365240d0f86846e2a6d1f6721671b43c979286d4283f9b4b34cb852a0ff4fc741fe7783a04204eee10405fe5f3fa3404fe2e49869dcd23fc3e5fe3f9034bc34e21330d7091a95061404ee4a90aa5518319fc6f1f410d389f5f229c3e61e859fd669529412af912b0d2961e9307fc6d0f338a6c0d0f7c83e4fe434a821f253e9266723b0352a6c0657f92338c750a46a8d62a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Offset 81 0x12000c090001 0x58140b2c410 :=
  check 8 8 17 0x22e5d22f1540c3fb741a68f4f810d1f17638dd7c9848a83fcd7073e4e142824b15769d40e19fc1cbe8d3fd4203fe1b318a90c0938ac366224d428191a46c7f7097d2a52aa4234f208d839ba818d8f98481fe06dd3b48d4d881b74ed23446b1d42b121a24b074781c50a5f2953e0ed3895c1ee62409fc07f709cc859e88946c5d0d4a9360fe95295523fd172a41fed34aa046104340952b18a84561b238491b0954d9530d03db852a4da3606b50f9588ff11540e9289374194fea92362531b7fa2e7eb1d1a40d090798ab4ca911746892c0c2f8f654c6e6271086be4dd35822637173fa5e0f969c55094784dc55fe810ed699ba24c2732b249ec8146952a13852aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Offset 81 0x42000c090001 0x158140b2c410 :=
  check 8 7 17 0x8904cce6867f09563b4c469a67e87ec0d3608d4db1d1740c11e468ee926ebf4b209b83cb5f26107f8d844a6d8e7cc0441d1b38865123839c50a1330152818f0717ce29ba142fa349750896869458b6771fc59046e5aed318137073bcb44cc4dc1cd33bc348b3a932711238d94b639f30105b3aa852aa912b46d027c820e8d38b1d03374f950881953234343e5ba490f96e91a714dac43d818c66714084c8b4d34581c6672b46cd3479030713faa48b4053645c116693b8fea908b86b4c81a1a2067b2648d94883bb48da891727c25e1a8b98c23e5f91a6503989c42251a7683db4e1a81048cbb3d8dc052ab513218c0fe9731c0d1707ed04c2388712c61a0cc9740b1c0ca5f3faa51a081869528d5444b61a82a2a9b06b1ed3654cbc2b89b2d88d54c6d2aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Offset 81 0x2000c090001 0x558140b2c410 :=
  check 9 9 17 0x3ccac47869a3c9b3758e7c9844a882a6d8e7cc04429ba25d1e12e8f08e4bb1d1a22a8d0a54bbe536b11a60d386a3d02424102e126dda11e6b46ca51b11b2f91f1707b23499389028bc352a0389ad1a0f31546dc2954fad44352617d011a6c7046c34bf3b358f90c7969c44be2ae195a3610225c936382fc5e365b5083e666d325c40a1a20646968709a58f2f129204ee3192e25d0f1f4d93ea9056502dd0eea5214434eeb511b8e91b6e93646a8412ee15aa540cedd25d0243a9c1c4ca868e104cb861aa92952a3f43aa35422341ec8d9a95270a554e5f9f846ca50d12f073f44d9fa409e483c2440a1a94a2e7ea2d1b1160973894f1d54a4614a5ac74dd9282a51b1d295fa8dd2c2d5361234d93e0e53a36b10c79a8113356ea1a578dc163e16a8b14a6e99c9312a4754a7c92e86aa40a95aca440b75364ac940aea54582a4a58ba468d434dd4a8955384a865529126ecfd1f4dc6c07b40a354e52bf4fe07f2bc6c10939ad51a869ba952a53f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Offset 81 0x22000c090000 0x58140b2c411 :=
  check 8 9 14 0x205ba142ff3851ac726410d96c2ce14ba3645887a368525c216dd42b1d42b311e08f80c6d164b9fe11785c04ae8da23e028ca858ea50854588488163a354e06d32a2c80b1d2952814e7da490f8099d5250433aa4a718e1854a54cacd37f854c1dc207140c3c45acc21f17479fe18430a028b6390aa508abfe1e1c4856390f09333b1e02063a6c8b29cce7d0c74da15c2a9979ac1b4fa1fe7111e9f02066b7f9b4e2c706e8b51e3da0231a04e14688112f0138566059a669227f294543d90a5f2c984166998ba0640d0b63c054a7907d3f83d9fd1a5082050b411f50125ce10973e821f534090c43d17173750aa15987db1c8109b8d84d96733879f64f083c5c9e539c4204ce3f92e991078d90708b4b9f47729dc250a3431e72103498b841e3663cfd1525ea170a155287 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Offset 81 0x402000c090000 0x258140b2c411 :=
  check 9 9 18 0x12a930a17c93e850d34788fbfdf24fa06970616984ab4d2e40c30a5d360d34acc4a140411a415a65d25616974788a98442e0a69a850ac700de829b47370a558e45c25526c725c338612858e4093e9b42acc4d89b08e9dd36d34c84cacc1f61a1bda61d434dc2851dd8e9b27e5e136670be3b5f60812790d364f92e7d043c9e2a99c46c86d325cfa99081a6e3a09f3849a9b1f42480be571ec74ed92a84718da150e16c086b1e5a5b859d46912f1bc769321c13c13e5ac72180f4b6754ba069b0e66988190d3643d26fb08b9c34d3b50e598932cd8e7fa144b51b2cce60e3293fda6994aaa42cca933842aa5a60e14f9664dc6cd33c90d0fb8db842368699d669b34c0e12b935323eaa50e21ee10de47b4c70a461c28590c9b2252e48cff23d0b699dc34e7e8790f3fd364fbec0d3479ad324f9364b89b25d128d097709366989712ee134d1e0a921c6c1b55247b4d3242cf52a4344252b2b50c1fe9b9f89b86ccc15259d4d0212a9b04ca1cd6a986c3c07347cad2a3ec3ed0e42a6d52d39780e121a652a1f72b4f9cc21a9b4ab4c9709b11ee1404b34ac3e0ab51661fe9b2355208ba350b4351e952cc43aa4e61668512643536a90b54aa1a24d52599ce1e136b512a59936a98193f09b8ec0cb30734a821d526125536a78254e209a46cfd0f2493f40a6cf70d0953d82a50d949c666ff084a3652234456169692b334250f8681de163d9c452a6df28f4b9294b4436aa0de8f03e54a6347a5e5a0752565a8f8aa370b07b4a94a2067b29438a152601c6924d96c2c1edfe85a552e8d039a15264baa58eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Offset 76 0x400181200001 0x84b02816588220 :=
  check 9 8 16 0x2cc86886b85295994a54a5c2a66ad310b12ea929e1a959a6ff3ec45c42d2a8f3fd160e69553a1a10b458e106d70a168b47c5c9b11747836b851685a1a4d9a6955a87d06d3ea9c8b046a2c932fa541370d339a639a1c9754880aa45a848d024acfd530d59c3c11ea53741c2b32a65e82a5c384a195b4e1614a950a53eaa45a9521168719d66708dd9ba04216a54585a9ec45a952a8f87895091a9ce6949020d3b0c8d527d09b438509f4b594a0b1d10b5994add81c94083479fd2a2842866a10182c749508f2849edd85c5c9b09b50836c149585c0d162340e6478ba550509511d3e92a469e505819f6d35381426387cd426cce4fc2c19e1e435c223a6e9e505256168b5982152b310893988142c5c33acc21a659882067fa5c76030b13e09f4a9374d47606d304f4f7054a84c51e6d20d238ba16091d3662958188ec0c9f59b856a214234fa4197c3ecfa6d09a1860653acc419310ca6d38829cfe45c5d0334d0b8088d0fa04f473319a98cda8726c22e06b370a55531b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Offset 76 0x400181200000 0x84b02816588221 :=
  check 9 9 18 0x22c6ea6c833ccc442d1609ba89653582a84206954d8699b4a520a8310e9b0be1a65f408416074d70a553eb500714fc0e3a513eced4d82071d91944476069e91a7d97d42368385da5f1da0b34d3edc238a1c8326d2aa902d5f65b2f8f681838a046331d4246ac404a9966a630b12850ea92940a127a1e4a6e92a9b9982566a82962ed8f8205528722e0fb4958a54a53f8153234169b69184152512c461438f282c76061baa1204614bced26ab125616b3050a945896a1fd4a0a59a9fc7134ce19ba5656079709a6950d634e0a8ba940ed3dcace2b16383ea2c9f26cd325c9686ec3d430503b9743ba5c7f96a548a94a2162eb51ba087cb52e3fcad2a0779680972d9b98c9b99a5df223aa52120518a9fd4a5082965a634ed2e5d1f20bb2d4a8ea3e9cd8eb1858dd22a3d91722a3dac4fe52a5422af93c931528e15a942d31094552a14285528879ecf94541199f9762a7f1e48558b1df61fc3787120440cd4d33fa549f08d18cd3369050e2204fe3c9a6957da2ac7036a858e458184fe027c760250d2c50a161642c834fa2c69845c0450ce49f858fe7db1e0a06385a2c7f4aa944154a21717434fb20a20dfe8b12a0e1a3cadf67fb4d3eb50539fcb58a9ba0a798a165f1ecdd0fb7683d94b437f8fa2630b8680c7312f9cc125ba2fc2c0dda4c54623190a0e63d9aaa2fb8b9fd2a0537da947b076bed2a53c549a9024aa147963ac6368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Offset 85 0x2000c01460 0x58140aa801 :=
  check 9 9 18 0x40c54dd2744091e4e9fc98a2a1531558c343b4d245502d31c2454d68f93a0549c65a6b47d4611746aa49d1173868e9f22e45d524fa8c3850542932152713849a08f8dc72734ea2e364142529d40c3409943c752328e3645a16a969c1c45839c8e52478132dd94a2e2e45c45d1a48cdd40ca4274a994ac5ca26c8091d72a2f1b51841e5282c6c7b22c2062a90c3409f2b93b2940845c7c7b46b95a6ff14b35a161b48588593dbb17065369070d4586b06b909ca8b4d91704c93c86c14ed839ba8b0718e88bb7562e54e94220436a0c871f434cd6102713f90699107384a28b285530f00fe999fc74ff8d8b603ba649d3f93f0b0eca326e460ca991161169d23d324d91b050458ee3e3fa044c823e52992763a2764f82a84039c6ce29d1851a11b8584790dfe71085a3da6a1038a2c8f7f826cae1fc57289c42ba8438a750d85ca413f25a2c8f21c3fc9d45c7c45a6ce21368550c75333103fc2c564dc8cda085a7e52571fc8b28c98a0240a3428952b18a8398812651658d6c0818ba2eb610cadb4d238da761024ca744f9169b8fc760f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Offset 85 0x2080c01420 0x58140aa841 :=
  check 7 6 14 0x8dc5c86891c5d3e8d2cc2cdda5888b418e29b058c35daa934c46d528c826d2f41048e4a6d4da84b182c0c8d822d1b1b8b92e091ccd2e1158d9da671fd52b1869a6236a123c0e28f98a3423e9a86a64455524792eb181c2c4784cc5d0d838ed25a2530b26e664f9170d3952e04cc1d164dccd462c448e52e5485058d84a5330b2a485937232c41171f72a5e06ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Offset 81 0x2000c014201 0x58940aa8410 :=
  check 8 8 15 0x86835c8e0a5f374475058cb3c1218c9c4d22a53204eb3e531940c9404c9fe2ea92fc6c0fe954080fea9234bf232053225c40d3e0fe9527e4250c8e0a2531924611b2ba541f48d9fa04f7177084e8971ec9597c851576bec33d0248cf6031cc4be6eccd03086ccd1aa1b3d160729c4d2973747b4d9f64cd2311548e4240c341ed1a40b94fb9788e854cc5328a97c1a6e540b75051ee36ff0967d936435173d88dd0d3e0738da14809c28d548d3033a2d36548798e93a9905495e3717030c14994ac35fe0c30d7691d1f7173b494a3a0e703388cf4aa028d03b4e235949328eaa408b99bfe4286b4c9288dc8e2e0d67d90b850307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Offset 81 0x402000c014200 0x58940aa8411 :=
  check 8 8 17 0x2a5db294348127426c8d2a50b948409f48d7088f768e12522651a70c5c2161670ace822824353638a64ed01c652ff4caa5159689492985c5dbb3302a5da70d1e2a2e854bb4e17d8ed10b4cacc4dc842c502216992c5fe1028f76c366697216216531328304cbfe4237a7e9b54905054a150642d36991ed6628410ae11c62e86a541851e3edc238a7cb322e45c4aa2e871c29f428ce59aa4e60ff54a1699217053840e2858291a80890a15c24d1fe081909c4e69d45c6c12ae140819eed46d461a4340da9922dc28108b86bb55213aed06b42aa5670f04f9ace611e6f4d826652810b12050a4cc7553030993fc9a2047fa648f4153a5081f4e30538408b7f9349e9ca652a1054aa6e1a2641ad1a9b23c8fa2c0d68723cba818191d045a048d8ea1423a9b1ad2943906859fe1fe4d45a6552d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Offset 81 0x2000c014200 0x4058940aa8411 :=
  check 9 9 15 0xee5103896da639a7cae81121918f659826e7e5150c14102a14382a5065f1ed2ab1152918a97da1622a8d045c3d031d8bb841027f08199b952187822eb1879a69527c12f0f45dc2e57d93f25c12e7d1b65281067a5d0219e9525c9d8593637ac4d381845a7c9d26c0e6714e8fe1bdc3310fb3f870b4d361c317509ec3fc40a2c3d9fe2e0d340a7ca10953fac607150103173fa549b58b76368f0810c69b5490b26d6647886c2ce11fe43e16469c240a1443c8159aa516434a921aff15286becb32930b4b813f237f9f64ec85a62748110590bed1711707b47a54a92ceb29182a68f279fc4baa454acd2140c3c23b293286ea2c791fd3a40821d3a94a6e3fc2c1b65227d3ad32982c6924a845e935903c8d75945a7cba0374d68b8bb3c9740c2c1169f36b4d1f0392881026d2616b301c24d36a15364190b59aa4434a99fa1611e831ec41a1441aa62e42e067f05d59a427f88bb848d26d0a04b989dc7f2ce063fc40acd528b0874d8214a67726d3e07721e42a90ff10b2e9fe8f1fca623b233fd370336847c2c15cff98a023fc75ba3db4e3699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Offset 84 0x4001802241 0xb028155802 :=
  check 8 9 15 0x1dcd2ed0be1da8720c774dac40693e9dae11c53612343c84a14a88ca3422aed2fa5562142ed2940be874a94ab183a142471d83858c1c90a94e12691a20c8d9fc8502c61b0b26a1d360234c31b949b491886a0dfe85c1d2a99010f238db84be19491c6d4a14a7f08dcfe52ed385f617c23652a50952fbb60e0be692640c27d26e6e80a944ad173f929918997dc6c26e5246a2f077fa8c06d7f9c420cdaa5a685141ca5132ff5884aac4a12942fc1c20d3626d4a4a962ff76ba44a421dc27f97d464583fd1721234614054a368b10b126846d62ff2f91a991b48b099748379256280a950640407f30cc50151a4235a95120ff41bb542b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Offset 84 0x4041802240 0xb028155803 :=
  check 8 8 15 0x25c0cf929752a37ac48d12a0ba8f4b847a1c2c4ba95679238d94a990dd4d94ab714a25ca558ba425532519d21620ba954cc9426536b73a4ca1c25f0e985c7c254be25440532519ba9b3f95c26536449624a9ba658d828e628d12ab133e1a33c4ba348691a991ec26e9733e160db1b70974d3097589c26f0e14cadd1f0304aac64a8b847a5c23dc2909b40b194a43438bc6d3209770c8ca551bec11f4359e4ca346938a0214b21404b10a558c2c368951253252b4e3608391a6423a832ea9414a8d3ea8c48d1ab15b85bc854142c46e6290a940f70d9482de530d4cac5d2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Offset 74 0x1000600890001 0x2c1a055600c00 :=
  check 9 7 16 0x46cff4d9a6692840ff4d9c47b8380feff67ce47b41c20aff83a5d468d11a08f83a362e8588f19f0b26c11b4d95cfe2f9b447a341f7438b8449fe17472581426d41e9b4311b0479c6626d13147b3e9b0b050cfcdb052e869827c2e060713d913438ba1c26e523d88bbed0b399fd0d10f3f9038594646a1acf919070da9b1d211ee981a1b0b2020863dc851ed37fa6419e7f2e8a39fc20697262cf2e90f0b4a5054783fcf66e9fc02b9fe467b8bd0c479036ec2c9b8d847c5c3981f6432ea3e2e10e4325e1b0b10d678154e6cf478ee0ba7b4ba343fce29b8384bc2c4165aff083a6dfe46e170d20e4352e3dc0dd2b11055893620b1b07b8dbfd4633c7fa6c11e619496267a350b83847c1c8da16ff7489f8919fc91a6c374fe8f879466989b34dff1b136e990822a14a3041e1e9b439460fb83a363b469c417e36455d23dac61aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Offset 74 0x1000600890000 0x2c1a055600c01 :=
  check 9 9 18 0xed58a341be16e905b9b51a82841c774904799e0e8da35629b07dbb4b758a8c70843c5c748871258ea0a7fb4ca3b844490eb7404868f4c94a05f5b838880c75a61c56e431ed3205f219742fc149eaddc28f25d4208f92b4c479ac089378ff1b47a0e792dc1a68f8d91b41e463788f0df1b1556e8716e1e60a7f9a6e94d8384fa9720e1f5460b12a9f56e9b234246495181465f3dadd424491a0a3529fc6f4dc6c1ed6216e8d0519f56e38ac53644c340dd37c6e8e1b56e838dd067b7562829bcb734d4224b3f41d2e51a3cef0316e05ba949b42882a6ca14c95e361ba9b23a990894cadd2547811e6d94a6447c14cf83838adc74c6cd3074a85da3a4b752ca410a9b1fe365bc1423cf27484f5065d1b56e4741e6830769a64cf7f820e732e9fecf06d828fe89067c2c1b4f22ec6eb27fa0e06b369445d41d6e8f11b7088797482c2c0da8f3cb85327fa8411b418ca44c2d327f88d83883994203058dbfd6ea58b846c1c0b741d1a873a4e29b0ff90883c5c476432b46d055ba1699869073a4829d20572199f0b1d210cda32adc42e1236b4d1e990e92dcb22dcd390a0219474cc4dd4850144a947f882cde361324f838891d23fda699479c20fa38c84384d2388de870a537ba56e9b0d34c81c27b8294a6f2663612f0b11b85a523da94232ff23c15d283a86068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Offset 85 0x102000c11020 0x58140aad01 :=
  check 9 8 17 0xe539a649d07933ce54c93a0cf58c3487c74fe8f1234759e82a5c12e714a835a3c7f40a8c23d1a1fd462781fcb691cfd620ae12a9d434fe47d7c8691f0f82851c74949c4112633a54a82c840718e9de52b10162e9289fe466e94a0ee5b24858a561f5f7fa6c22d461466152852bfe0a5892941490c94b1023c826345966a508d9196240811663478be6b4cd4a08d2f9c48f67a8e2e0a58b845a350f410cf08d67c5d33a0a8d2180c64081929fdca23536478103253fb953a26d2526e8f4c99e4a411edd4c93a46a043c83749e794247f4ccc52a09d599460a0ff289dcb308d94a4ae542414f92a669a294479367946cc5d2274950dd4c90911b98b744eb3d2a52a3c265fe3fa4a213154aa6d630b051a2c974092a43485cc4146ff8691b2925d320a39497c22d46ff42d4a045c35673d086a5c5f3f891a6481295fea38e8379f423671289fc2154aa358aa4247213f87f43a0a5883fe467f22cee21e8b08d289fd120717490e829b41171774a0a8947847c8490c144cb9416271278b13f8e644839a250e8112923e4282a2d3a0e2265627f54815cfa5b04ebfe1e8f11d2747d2788f0864a6428cbfdd212144d060a8b52872c3cff4fc918469ddfe9f96c4ae424fdd243a2d36b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Offset 85 0x2000c11020 0x1058140aad01 :=
  check 9 11 18 0x42652950de4093ab3076ba6a30d16608ea062ea526d1e0de8720c22f153752a72a3ce62744de2a919670d09540b94ff1b2560a554c5ced26e665b886a34a913612d59cbe1654ccd054b854882c2d666f8d82151640d449fa6c07d94a965aa951c1c3a55233c0ff3790aa4859588f20a0aeb73984e54b0510699428b7106992948d8ba2c908375624ca6cfe2da2e0e29b1fc8d45a544a52a4ac234fe992941f4389fc9994a6d1758aa636052cb6569184a8dc8382c65aa98b96d238d95c12195a266e03ba65525f919ba7f232121a5cad1608d96cad234ab3d46ff0e63f84a9cc1bb214a9fd1e8c9ca548919fc8c897c65da82a170d2a4e54b88bc6421d2e4648d8ba040ed40c84fe25d1a95046a969627b942f8655290204697e527f7faa546fb1fe22e2e1743ca749b72886c840fa6b45aa47283fcff3f2888b8ba7422e5e215524ba349b8e816f098bd2404f2e9ff172a5164356611f0b2a41177d93d1e4d9c52b3110d2a62e8588693e129ca0416f1726d16030a25fe7f33d2a33c9748dca59d0416f3d35816e4f869ae62a08152833fcf4b72367126ccf226431d4c820d6e6b2cc13a479ae2e8e99f2110b1329d205ca97008f5bc86766b9b84793c42a34085409328f35adc11a8135aa62e23433e57212a5fe8b52846c5d2111729686cf19e11ba8c352b3895126e42950fe1233f9a4992953a86ace0a0ae90a8f20d4b1722e20a7f3d885c5dba4fd3695040a95062940cb25529f412ce27f4daa5630f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Offset 85 0x102000c01060 0x58140bad01 :=
  check 9 10 19 0x21cbe8d0ff94849023f3f91b94b645a050e8280b717928e27b58a7413ae14a523278275c26d82838a35d29f0e1178236568dc7c259fcbe01c5ca5fabc7cf6a3061469164e82a5165724a9d186422a6024944ea8d021d2ff0f69d21562a50a53b8a5908e20812a4a70b1ed0e01b4e74d98a4286a642628b7fa95d2102ff0ff4582f9ecef1f02031b8ba9505149023b9fd4689046dc3053a421e36252e98591731368a0ba52121d121631d45e0e112991c30521c41dc212d3244a2ce52c53a0d38e9742bc150b071859071b4714ca0ae94f843da71d3fc9d1a61dd322c9740774ca425118683051160c67f0ca6d4cba424b0f27ac54a8f0b14782c9dd0a438e111eb121d0226446d0982a4258a14870c60b687709fe4ca067a11e7b0a596d02478f7293fc82840a1c5d28eb605b9f93f5b388589468192a031b08da7d023d8809524343b4e3a0df0504148695c6d0934d0a9f3a494a3a21e4f82885a647b1a6a574a3c8936813d0e4f9473f0b14385539882c7d471b07f9ed4a70b4cfa20a8f2521172ec956202fc74b73d43843c7cff51a053aa1086d26468790b848268e26d132e9294b17281c60a349f4a523487162e54e811b379feb113c6a773943b8529dd628d21413a6d3789e872d83e8e3211c241ce24ca1c24a99288e2e9225161163d8449c5fe57038ca4ee14a778284595c777fc7d469b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Offset 85 0x2000c01060 0x1058140bad01 :=
  check 9 9 16 0x22441ac5050a545a3d2f22a9f042a2c46aa49d2648143854c55630d0732a50e2969911ea548c9b2a56280b940a3154f884a7dd28288108d98aa49f4161a27410940a028f4c93add3a41bb4197a95cad309b07196ba48741676136285524096c9f51810ea98f9054f87c3706f43852a14732649f82a2c1531f2f93ea38d81c3474e93d1f0709f65e8f9132b08d82a52415470d10d97890a84a30813ea3441a94998e8204faa32648322dc2a969c1c1ba4fa590a11ee5232045cfe971d8b814b4b4191f1d4cc84808711069926ca590885123398fe0be571fca541c852b4fc14218fe0dd4ca0c9b7282651746a0d52b18d8215364587c0a94492e6e7f0be6e88b9bd2c0774db95174ae3f2320a26dba2f83eb949f2a4a145cb691c6d4614257052c149928c18e3ea98d84151252ce5163dc844153a1174b5193f0d11e475291069990946e542da6ff08685852c2d06284633991e14a6b0c24fd1b52a3cfe21c47906992c61a08935a3cff035c1cfa6e87b47870a3ce69d1054491b0e2e14160e99042a043fd0a998e81ae76dd76844a3c9d82a94448893751e318d20d6894289e0e1479ccdd4e8dd1ba9d3fc1256e9ad028f0409ae6e47c548910242c6b479fe8552c5c3b4a223e35a14e21c44ece307225314e889027a16771d3fc47ce3054cc35161622c51e38a02dd48c3581c67e4f1cdc26e811d2ecc5c2589c499216dd47a7409281278c210b6ea024f0dd908d6859626147906a507d3591b30a1609938b75169b728295126b090a02a5384fa8b2c41079ecee1a9b9a685840a956283284142ed205123693245a1d530f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Offset 85 0x2080c01020 0x58140bad41 :=
  check 9 9 18 0x52a468d2a44ada69f88ba1a8d0ae8fa6c38b4e370511b4a846e0a9520b0d46823e668dcac546370d4d8439cc8dc351554bb40a147a94b14a6322c4a507d58c6d075490d2360a3589fe461631b5281f652571630d8fa6c2863e1c4a12c4fa8b94b1911947ca5a0b4e0b0314b39a1a252a53b50d3786d0509b47d8ba94ed4351e212b3092ac68a94a1ae513207333cdd292528f9588d0de4792ab122e1b334b8a510a2cd3e3f962730b116212b094b93f37ab86d1f6523f43413325a68973949f9b81426d8fd348d94a1a530e50c63fac50522d2e528264a550cdcda05894a51a6d04fa225152948aa5c52ca51a86a3e0620e9911539a5247a2c4dd298aa7c1fc2553246a7c8b398ca26250a95052352947c0c29682e513f0d69883c140a54794607311840a547937033951a0549450f2341e1ab1284136a925562ed8dc2c26ea92140a986a174d485da1531742d4a2a4284ce47953370859047126912834cccd16246950a958c3425f0d95c850b01851b292c61ae51520a976c84235cab186a0a8c89597e473f054a652942d238384c8a89351b2909b2a6be9487146962ed86ccd2e11a4c962529fc1432da6890c367e95025d36a1d2e5a2a44d8f646a54ff2312e3b94a2c486aa44492e76a0e9595899132a92351608b94c1c25dda4ca5537335182424d3089b528fa2a34b262e54ad1b2912d8b826d474b7289b54ac44a82c4ff3d8bc14105a5a54a99589f14ba8ca4a990bb6360f6970a945a249f02251b41286da295525f085a948da096211b31485121175728d4205d45c643951a4c94258c2d1f3726c11699a68478fb4d50a4246472a1b294c5627104492e8da0845a64e2909425489b046ca61a9758a5606ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Offset 81 0x402000c010201 0x58940bad410 :=
  check 8 7 17 0x8fa54246dd4aa64cf19e37415dbb1d2c503211f691c5c246cf19e71404ce19f1744a060949accfa48ed01479434590d21aff2944a4e645a042a33f7da3d3e0f30325c1693246e3e22d9eff08ab3e56ed1294b8d67d91e814aa34265fe23e0676846bfca5458434e2ed07d93c863d8049279dcd23dca52eff4aa6c19e7319e9d46d2a0858da2a9576813b2981a42cf13e11f3d8189f92811e5d8ba533d27642fb40b841ac47c149e8a9297f9c208f40b844a53213934a760a47847a05c3214a891846c8d2a45c151d07da3e528186b4c8f9a694894c7ce12f88d4f810da622b297d93c3ee4a808e29f0385f64327a84894081024f27cfb3ec5c9b2654a4ac436664b67e4f08d7087150a1a4497c9f7684aa6c528718bc6d434ac9909b99c8c4a815cee9b4ca1ad33edfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Offset 81 0x12000c010201 0x4058940bad410 :=
  check 9 7 18 0x48e430325201ac873f9da547186a3245646ed0ed2469d23cd301c53a6997e7e9f90827e469d4660686c14454095449c5370d465232b84a6a23dc3519455233744ae1a90863265523b9297297cfeff04fa745290317044aa5da91c3509ad890c142553a8683b65a493b872a34813851e84d2c45e4207b3891a40d249e204c2205526e8dd32854c5ce1275333f047b96320a92fbb61a84b4cd72f103206814565207f3da04e52a562274811028f52852a3c0f6a12ea545292e9f828e513f0503ea067f1770c94294a8a24a11da953742962e76870b942262ea9264a12565e5f1c29fad8ed0a54793f0507b70c5d2300ed31a0b4338cad2a08939d0c40b4c9972a2eff2b870c0c1ed2a72a065484a9edc33f27c12b312f8f60f65f9187b225020854798c891ed4b1713620a10b4376936570a92fa652a264810992c4e6e56ebfcff1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Offset 81 0x2000c010201 0x4158940bad410 :=
  check 9 9 18 0x23c286525f116464a925d022ea46713741c5ca4e82763f238cb3c23433d3e9dafc144a63a8c82327d67a048f4587d038d4cfb1d7283e8b423ae52567e7b08f90a3291b3d3ae120a45d022754a4048bac505509050e64e9cb2309f35847ac49d67a048096240a94fa09d82c8c1e562a54d822d4a7d0a12c65291c75532508f828829fd1f52858a95238c8449fc14a8902fa9497373fc5d2948d1954811b15a5a0b5948c2b817e46953f9edc31b0a619ee54b84aa04ee11e5721a8cb3d230cf94ccc395528cc0c15261284be0469f6530d4666e829210894c9da8299f0d4a9ba4b958405cb231cb0334c0e25f4a9a67f01fd2a50cad2ecf3d88d07734a55013743951a548cf19f19416560204c67f8ccae0737052ca5526787d0aea92353381a865b072d0cae133214363e23a994346399b4d161fc25c9295375031cb010d223a76a5cc60d27f8286ea2d32711baa14d82a4ee1528940490c550d4582567ea9094a5d2b0d4dccc408486574b34cf60a1b4cbf4b4ad161eca50635492a974dc7e5e0813f91a2d414219ba52a0a8b0fe224dd1baa52ba6c8f88b2a4224e26e92a10ca5548a54d9dc9f2b88b94d4a5528acb6665b11a1058b80f699234bf172a52a6ed0c0b1294ae333ba6cff23081264ee4f8a52664ca549494a4caa642474205bb2908d2f94aa972b4e36ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Offset 81 0x402000d010200 0x58940bad411 :=
  check 8 8 15 0x3849d3ec20542202a102667b0191a55c303434216a12663a2544aa646770aa40ae3b0809e6367b29417e566b06b95c841f7474e942e18180f6a11c53ae12048d0849ccba4087dbfd0590a06994aa3c469392160a2468711ea52342867a0f26f91b8448d3211e50cf5c27781838a3406134c85fe4850e21a7b37c141c53a4cb852a294242ff3b906991bc871234cb85529b04ec7c50a633f4e50f81a2a2a65e0e329266424bc4ac361621a0e3212565204dd049d27c85333342dfe13a7123c990bea902fa031d9ec0c1b68e09941a748f2a503217081c32b4e9bc13a47d4c9ea53fe0a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Offset 81 0x402000c010200 0x58941bad411 :=
  check 9 9 18 0x2a65a5b0957091a4d8909bd1e1c246cbc45ce19ea0d3226c4ace2ed2340e70b979170a994c8506999682652a712429b6eccc384a921a3e22c2556246a0a52a3e9b132a995a8611a5489d709ff5b1da8a9c3477d821d32b30469c65295023e5b2986ac44a89b08d38a544d854a1a9b4ace2b194854ac5214cbfc2c6565983fe5a95246b154bb41069da0a52e199a5c07947bed23409361fe830837da468754854a15664341c3214a9531f45c2166f11785c14dd1c4e1070cf68efb4aa3c47d52829c2b32a228efb7089954a16257052a42a64323aba7ce60a94c94b291531d3b4419214da16dd2162168f0ff8f8de9ca0ce614a5f27c90bfc8689f7091a6f1361a4e24691770a0d0b0545c6c46d3613a8170a3a13ae106b82bb46783599e5d01a6729d82bb5c246a2c9b25c2469b8284ba052370c852a13a8b23c25e0a67a549911f8284392a8b76a469b8689999c829db0d275661164bd3d86cec1168143c6c2650237b8426c8920c8b86a5a09b86a1c95454b142bb5530f13e4792e48e020714ca027325d2a12b4792e7358901051404d606b4794642a512eb126536132fb08b87c755216640a749b10e2465d80a841e4a1399164092e8f12e202b325c9b919f69914d91a2e247390cf91a2e7123e5213b1712380a2ea11e481039c5df68f067c8ce619f2380916999ea2a9522e9484e9c4a7c5df68784aebe6f166cf26d0f91c843ed3208f3c93d363e9422655243c0f68f38a74cf13a22e4333d1e7307b4e952974aac5c303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Offset 76 0x20000400180204001 0x80b128175a8220 :=
  check 9 8 18 0x17485acc0dd85a3d020b185936dd225ca08785c3d6621687216b3435059c9844bd6643536469c2850202b3879f75743aa48b87fccd1e419023fd3e4144c656952242c51ee546966094a55ca81b7412a6140a0282acc8f0e587a3e5882ecc51e6513e1628f72bfe1610e952c55208798cda9510b98a3c8327c0632e8fe164facdc27310340842dba8124673073919ed2a3fc399dc474f9061e49fa626e82c51b2b7fa543ee72e51010818ba54e50714a8eeb16e91252c2c4ae62a3902204f6e1478395ba7925470a1610ba3c950f25a460c30f23ab17f94a5701ecdb033c9628f4d9fc295ca0a147994e6429525993e1035712a8f41426cfe47b849f8180be7139d0c1fe070b2a40dd729cc85a1a4285952837f848662e14750b3fc3fe66194ff858409edc2469cc0959992dc238446c2d3333870a84b326d0e85010aff386625f4aaa61e8b21620418ce6953f836aa440952e58787f8fe7907f8190f43b9487aa4202497f90f438fe954d8484e66d3740838ebfcc23984a6c271405ba4494ae50dd50a021bb3d7f9c20dc08738a4a6e90e3a3860b3f4dc6ebfcae040c768e79174953fcfe1ba9521d0585c0d1e26c50bfd0b20a285fe8587111e7fa6c23cf2a125606549b53ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Offset 76 0x400180204001 0x20080b128175a8220 :=
  check 9 10 17 0x868fb42d024ea1c70a1637442dba52985ca86a728f032a15529b1c206b8bcde1610295225f60b185b748482c65b0b6ea551e3d9cc52c23d9e5994b174050d112ff9988e91d67a12710ff998d682a6c294d6a906b478a140b8423ce280844c5ce513139a3c8733e6e395ff0b87a2c067a3ce2e527cb3a1872c3dc2548872660dd319170f72a568f2469490295a1a87acca185a5c1ff213951641494c2c112e59b93b0f4384a9337f9f72142c1ee1e84a164494a2830b475bae54784b52a50c2c0e28f254a1369baff4fb4ca09c212a47b4c9795867b84848b3438195067758a5c6eb4dca0ef0b414396169094ad37da2e11695394a908354a94067c5d17312e9ba4b9067303995cba1f610b0b3851717508cf4a95259a04386a627f050a595c5d1607dc5e625d2052a4b812b2098d62585ba9f9743681c65e5d4b9ba8172a3c4851627e9734c8b72812e171734c6eb951e06b9799d669d8786d14a8f48c8eaa40cf39c8d0e3f93a0b3a29cc8eca49d1f840c24790fe9b2743950e3c99e87acca614206ed2cbae558a0a6792a4b10e4aa0450a951f0b0a59484f9751e050ca52a6d3748f2961611e712952182b4e0725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Offset 71 0x8003004080001 0x10162502eb504420 :=
  check 9 10 18 0x54c1c34d4a94b0503fa054a8ac5c41642d34cc26d6234dc28bb94828084cb4c69799ac505384d34a812c4154a8b1cd425893b372562e09d58b740fa954084d9dc0834ad366f0f58a5cd372c2c6e84094a7f0953966f0b58842cba95205c2163053850f42c05d4ad356210b21a0485ac5c2e54b827e0a5d295a6fb06d50a426984fda6710cf85a85212e84de164bca5021f5170de9b1ca2849d07298c761ad9e8aa54ba25c678714ba54773784bcdc4bb751d1f5030b5881027f25d620fab14d90c8286d859368b274d352c0c03761670c3d4285454fb8b8dd08185936a50874e94b39728ee1ff33037c2c867dc547d9ec1fee540e16dd0e1388e142d2a2c84aac5ba9d1621b5c28c9211ba40e16b1414858438ab847b4aa8499a16708254f28d28440e6e8cb84fb8aa7ce6254999cc22ee1464a5509368526620b218c8379e536ff07fcacae119a39bdc24dc0c8a820606a127cf22841b542a582870a852b0b4589bb84769177f9c205d8bbee2a5f040d362e065a591b17414ed385f6819ec8a931859fe949dadd1033da6c375620f679414da1c2769c40f67398a0645dbab14a9169d103829ca4087706e9962e72a0562a53f89d07b708384ba7f9e662449ba0793dc7404046e5d2ba04873cb854207937b848d4d83fcdb2152c0c4cd1a0989e5c2949fe6d4e91d52b943edda468ff06efb071438bb3136826e0679053819f6878a8509754a9f0f60f67170a0a439ba12b8a90c39616385f66d4f843e56ed06d21a16e150a55a71b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Offset 71 0x8003004080000 0x10162502eb504421 :=
  check 8 9 17 0x48df72114d368bee102f98cfe39876b84f6b10e12e839c3c2f86997e3a589bb033b50201f62b037090c7b374d34a817d0243ddb234547d54a848d1da20b038581bc970f0de1be0a8cc0dc21214392a6308ec3e2e37895d34ed4a906e12b91204097cf2632354a0fb150ed70a5489295528b01ee1e7f76887043c3e3a76c2d420df0b1fd4a28407f90a561eed29552b30529dcf23f91d2161c3033f882ace1f230f647c919670f1fe1aed43a6c204e64562e059d45da46a1d0586869c145486997d424da94909a682b8434e0a23b317091a73048543238e9c24aa060620a7095c95a2a7308ad1dda2960ad314a0ba529b60a919da1c2769b4e6409fdf6484909e4950953f91a4d90669869d6e465444da847952c15fe9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Offset 81 0x2000c110081 0x58140aa8210 :=
  check 7 9 14 0x14b033ebe4115a1be43594ea93e80ae779197d0710d8495281be50a152935293a14b0303fcfe773e9da52be4f2fb033a3c1f61a1c632cf819f683806186c8cd65f0ce7f2361f47dc543fc6dfea754a341fd3611b8e9fe654790e13b1923411e7da9c748cbfd023fd0719e24b1d4793211f3741cff4dc0df2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Offset 81 0x2000c110080 0x58140aa8211 :=
  check 9 9 18 0x14a4094e8508cbfd072cd06a93744a92f5989529df68c88723cb34e84aa9cb3549cc20d1e08f8ba4c03d9962e67a34cea740837b8419f3586885c1421af9a8a36e11eccf37906734a82dd328329c931e56607349c5c8326c3751e95039b3e2e01e64a473990a83858935bacd3a2540de1026b3397d1a4c92aa72cc9b0075328d65b99a169d24d6608d858fc5724d6e37832a140c6573ea6c14a6510b529fe49ade2e31a34b30ae0929954b1749824e2e85a948159a74ce8354c3c19e8729cb74c8496a259a367d047b3c7b31886a366f70bed2a5288f07b87a9c994688badc8733c6e833dc2fb47936950e13cacd3a27efb54c0c1ba9d5988cd1e1a06f94b744e92927f2346aa5fe1024ac34a97d853a3437420d6e99318754d926f90de29c4ca0c67a343a9322652653b767e3e490b747b2352b4786ec140bb2d32be4e1073afa9ccf31a542749e958c60319954e8d20cbe13f4d9f4957caa40cf054281ccdf0507d4292d4151b1cd0654c34814a846e3a5d21682a4c126aadd067d2e4640926794eace1e10b59a749926c0e3294a88f26c67a74f30507d4a93221a952751e24a7d08699486952654efb03a4b72308532a9d5211d40a9c8f144f6094a3e7e952759e8d090a55022048aa54a7328de4683aa6c993c921494b34e808c9c4aa754d9dc3cacca2038bfcea9b23419eb340a74ce11e95274256ff23cee9b29cb313792a46959670b3eb76067f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Offset 85 0x2000c01148 0x58140ba821 :=
  check 7 7 12 0x215432b083a352651823d4285295f226c1fd264da3448e36498853891ea1819dc7f83fd071b528f62949b6eb944654a29422ea533bfd0703fa34a53b852a35ff19022b4d18a34a27c8249954a49c3d06a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Offset 81 0x2000c010481 0x58140ba9210 :=
  check 7 8 14 0x3fc1fe3b033d94a2d0339f5fe3fa0f1711f0d6ff3db9407f81ca5151a87fcb515748e946d4ea9029cf7038b8748e95294e7d54c6505046d234db95fedd0539edfe115a1bfdf247c22ea740bfc9189d8f9fef941e06a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Offset 81 0x2000c010480 0x58140ba9211 :=
  check 9 9 18 0x2fcee106611dd667282862e7b20dfe850265fe8329d1a0234ee994190f0b5faa411f86a0e0a1ec3d87785acd425383fe2e7b01db751ee523eb34e811742bfc3385fc5c992f9947d41a349d549cc21abf549ca48c0e6996eb942fc1cb2932a0d1aa93b820dcadd2fc992a62e1355f9ca9d5989480678b99552831f49991a34478479cca7455cadd415fe7f13208da95ba8f1c414a47c5dbaa7435021178594add09931a0c528654690e4ca9cbf72840a4d662841ed7e1fd4e5287ca1ca71cc8f50a0406b52a9c9e388994197ee50a75080fa7341a64204ca1cd063b45d0df211f4452054ea18d819e76830176366741a661ab34287114b8db7433a6c1bb1b3f936bf0e60e2dd3e57e4d91a5905b1ca9b1cdba0359fc87a587139936dd41d7e4291750a041350a1263b5f82169b3ec1499035afcfe49942851ce4a2324124a414fe4f1cc996eacd3a2940cf4991a9c2d91a1fe5b7287f053a4e1a5296d079d852c5e160136168533acd071fc0ff2328a340ca7f338dea58da0c11b3fa16831aca20d685a0c7c9fd320b32d8d73f0d6874eafd530f10a04dc3c7f92a748729d663b80aae940a9c538194f6a7408ee850295cb1b4da740ca7f5394aa94689bcac23f1b23c761f31d389dc46c43cca5d928e21ed4e47a044fcca3b82dc7d4e87acc47c6f91a1e8386707383a34e29b88fa1408fbe653233ea6d0f24d669d5083e532599f48d028c55424987d0778da641f50ea159a0e8510b4287f46aa41fe364d88f1298ea0428aa5057c84d08db94fe039cf4b6859fcfa269420b6339f4814dc956611e4f83a757f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Offset 85 0x2080c01008 0x58140ba861 :=
  check 9 8 18 0x8e839c8e1a5283797e8720d667282fa3410e59c8c9abf54823d071914a45d67050775490259afce53fc6c948b38482cd0aed2542fe9e09b98d7e3b20d0223552215665299c59c26669707d216328288aa132b20d2a43552435cabb1760c746936ed4b8b302faa51aa32ec1670b9997694a5e4612abb28c4bb1cb312a48d765196663c6e0a21ab311a21667419664daa404da361b0b99a5d7f071360833b99c26ccea92552e5d91d50833cef0d5f98e0713aa5ca300e64d919f54614e8d4b976a9046a5e66c72662857654805dd64eb0795c7ca90719490795808d9fca66a7b41ca991c352e959683fc8c24652c14fe509769503f83fa654e41c8d1a45d7ea91420839f9ee0ac78d87f28c4d92a23441867a0e7e7517cbb067cfca3afc364685a5c4d8774bafdcaff14654849a5440a9cfe37898a9c9b14e39546429ec0927f94a95fe08f52953371ec9b0a51ee2ea78c85999d1f038a34a547967190394eb35072a365211a953a9330d4f646ff4b812a9785d348f8bb859367f9f426a853894e41d8e4aa354211b91945072cc46d1aa91523f8429dc46aa62a4dc103374cc8726cce8d47d2e59c2c5484ce168d09b8fb952eff5f826b493b87f598934ac34a50935f9422952a639f414a4ba147fa48534aa7f4a829e8f9569a7b63a360b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Offset 84 0x804001802011 0xb1281750c2 :=
  check 8 9 16 0x3b4ee952747fa64c728c132ff06b4c97c875187faed068192a099419670b2167f8a551a069b4bc8c4e87d1da9d195064a818e9d386623b63617d768342838666672ec4ea4c17d0e8d25d330f06f3e8329dc7d21c1da7796a06974a89b04f4192a974e832a541dd76834290f00e65f228eb2d2150646aec9fa5d034c82662e7f88a8d51a7d25d46fb0252353e99d361029d4b92a4381c3233389199d174ea1e4ac6c0fa674e91a874280d69d1661670b8da0c1671b968ca9b9199c21b0b4ea5d32bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Offset 84 0x804011802010 0xb1281750c3 :=
  check 8 10 16 0x1037d847a5ca187a143e5424a50d12381bed054b838a3c42a5c81a8546770a1478de0819951efb414bf0285f70f479542670d4387d97d0f47c6ce60fb50a3c9b21e4c41f6871c9bca1429063880cf98a526528606fb25698a1b0f479cd3a3b41153290e1a1f64347cfc47e1e20a699084a6475981a752e95041a5d032553ab30254831da16761071d2542551a50cad1e4b87909d4aa5c1071d9da569084ba34b22352a933da3609342c7410b413781db413989542a4e1f2b1db1b42e0ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Offset 84 0x804001802010 0xb1381750c3 :=
  check 9 8 20 0x275f6a13742050a0e6dd28494bec91a15461ba485f6811dd2e1233bd15295dbe44e8ed1338da751e4383b9f7094b8ed024e52f945caadd043d1ef92f99e3d90aa10ba975da5425d4676821576f9878571172eaedf6c704eafc2657f0d45d0a37442acc17e85338879693b0d08693cc6071949ddfe132ff9180ff398ece27718c13d1f254adbaf94b84550a97011e653b9c5ba09747b74a596be4142ff12b7da3c872a88710633d0e9925c1c42ea84dd20df6284132ffa3a863fd426ebec51e2e833985d4ba3e5a43636955d82ee5aa102ecef2d38a5c8a86f0774aa8406f1d6569539bec9d02ebe54a1752a8693a9796a368f2cd8f0b03fe524d0ed339c52e8d85da84a524c978188f11b7da8c49835bed461f687a3d2f0d049c3cbfaf835a3c9731a5211efb2fcdd8b81ae46a367c0d02065958bb3f10d99a1e8f1c5034244c894b751e23c1ed0e1f6cf3749347c5c21e7ba8c34e6105249ed091c52ebb4a8a325412b26c2cbba4812e163d9da494aa5c024cbb5f9eced1b17d1e1265dced064bc8e8974a8fa22a5da3c4ea0c9728cec4b98ddb0f1760e3499581c6568f12a972ee1612e9347c20e3a96aec12e9314abb216932b8788f90d5dd463705081a74952a210252c5d0547a8cd64b80958ba1b2b96a3e1610a8325c3b46a4ba3d76fb63a34087be4f66f19c8727a46478f940c435033b8f9243034551efb48d46038ccd03468710ff9f93a8d1d5030d06313f9491e75205ba25b293fd4a1ba714ebe4769ba9697e918ed8493a013cbf86d1d059fa064304b6564986a4681c7cf6952cd2e14b290ea4692e21d4633846c34dd40c1261a7c88d76a5d1e770cf328ed3fd2e0aecf4ca55769b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Offset 81 0x100002000c010081 0x4058940ba8610 :=
  check 8 8 16 0x9b3fc8d1f08d3fa3e47a9411a4dcfc7fa5a460eb352948f82b7417d1a50811f437292dba3d831e32a1414a526c3b894a6dcadd2a4b602d469ba811032ee6ae501d97cfaa991bfc728819ca7f18f190bb72a6cf23847f1ba8f1c49b1babb063639ca05d7fb1c813d8e56ea9d1a3942a66a14e7b3750e4e818cbf3145453bfced479941bb0331e6aa12083b61a650529962e76a04dd08a9951e04f2ecea4e90a651e5fe70b94c713a2758e819baa12b81f4caa93947904d9dcca3c9ec1cdcadd28532fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Offset 76 0x20000400180201001 0x80b1281750c220 :=
  check 8 7 15 0x21c4b51a42d761c26520cbf42a5443885419fe4e83fd7683235f604b3f9fe835faa40fe2161a729de162fc83033a0d7e9d0a720cce5d8e63fa355221c5db9409e831ccfe0fa83285769500fa4f43c3cff41842d06870ff539fc7346813e1e3ba2e7fa0d7ea92fc8c8182069d3893c651ddca11e8d1065f94285055469fd2a7b04dcc6163ec1062b1ee2e3ea3426e0694afd2a136752542349539ca5ca07f9cd1f294eb7417e8591843afd063b9360833bc14dd398a113a08372a14e70b01950a670855387d85a2f2341aa49b878a1085c8ccebf37606b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Offset 76 0x20000400180201000 0x80b1281750c221 :=
  check 9 9 21 0x5f399341fcbe42c8b97cff1d5529d0b63fa547b12a19c7fa948aa840769949263415233fcbe9541aec1527d4e88282ee1a630ed3f9c27b32bec07dc161ae13da2abf4a83ec9440e2a8120605732b84f62fa542fb1d428714a07f8ba3487465021c4878ed8a84d5281be1f0d3948ba04f68d6387b1da21a653fbeca14a88705b3f90e8d20d52a7041a5431d060ed9ac94e6a131801763a3f27a0cbf2da740f6bf8b84d4c63d8e46f82a54fe1da8307541a748729ca55487f0ca0b67f4aafca18183b4c2951020ff0f48d052fd06378e69d077408399dc176631d0879ccc6ed2766a6392aa185acc076a84c63790695398bf10b818859cd2aa129e2a234235020c68d7299d4a10b8199c2665f9894a5f8399c49b6e93c3d8a13ec99b747b39a553a1f63ed365fb7410a52995f629d1a0fb53c5dba5fa040854e97e625282629d20cbb1726d1513a4dbfca57d89d5f826caf0f040a9e6a4ec5c2949e253157da1e81bfc061528d48d26e930b6eb940287318b97463209cc572f85d5283b4e75140cf60e2576e83b6868b9240638b926623fc2485f39c5c7d6e8611254a039926968a97cf7494687f92c4d4ba3191a1158b974857f9da70bed0520a0922e8f62e11a32c5e2aa520a0ca3902fcd4365d2962e72b7506384909ec26b0f42e2e82b757e953f85089b6ea0a20add7dc0c6eb948b81fdff3142cbe0a49fd1a50c3cf623420cbb0b4141491492aa3477859f638c5e6a733b48580ca5d418f71740e6a769fdba955d84e88576a2e85c3412b0f28616e104ac5cfe0c2792554e262fb416065d9ec10b173f84aa154253c5411d9098d421192e94e4d2051a037c2c968d4e88c90442e3205f31c5ced7da3a8d3fa958e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Offset 81 0x2000002000c010081 0x1004058940ba8610 :=
  check 8 7 15 0x14a7731c23e120ba8f474c7529ca97047c64ba094b3e328131cf93e81298cb3c7b9fa3e8123c9b4ea841414ec65021367708f358f64da063a4660a2048f09953b94a511e9d11e20b239fa6df2dd2a4117409f4e53849d94825cc6f9394394a991ca49d0ed4383b632852eb1ce12f88caa4e54265e1baa708baa4ca7d0a5329156eca440a74fe063cc62e5f3b44a4fe276128284eb962ef909d81a94dd09d49826df27d214ee1bb03408f9639e40c670a14ba7693aa114a0e23f975f2709da97a5d1efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Offset 76 0x400000400180201001 0x20080b1281750c220 :=
  check 8 8 15 0x1ca08f72cb4ee37412f2f9e48323a75295980cf41995ba7717ea907cd14ca0799792d3a42ace6697039a852a23dca54aec9684e93e16013b432ecfdf2e51de1208bb3d2a54cdc4b5f20cf2e9fc7ca84654aa3d76fb053a5dca19e419cd2a3e9ba1ba0c70b4b9d43d8bf3fa551e25c42d2e6ea3c4b86703125a5c4ba4d233c8aab300ca939897d0619d7e13566059cc4970b4baa53b0f06ea1c7f3183f92e5d11d4bb751e9481f66547b953a0fa8f12abb4d86ecdc0fb374292e166976e9cc4a8cf3e92e8e87739418cea976ea3c6e839a5d669d8584ea5c1c82ccfa6732afd5303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Offset 76 0x400020400180201000 0x20080b1281750c221 :=
  check 8 8 17 0x31d3a45c3aaedba7f0a125ca5275ba8ec2c0815292a971e49a136791fca52fcfa032a04ea9b1f432a941dd36bb0672fd021370b414e513631cdcea2054a976e89531c216dd2598e529fd1926d3a310635092e6e867a745db746eafc31a862e24c4eafc18e6e7da8472b75f22767f0973cb1c9d0dd294fe4ec5e3204ddcb0f318fe5da5c063258ee679f28529471a68c74ea840973b8ed0a3e8cf4eafc395760e5319d52e52b76165d0dd8e8dd4984a90a630a13d8a17ca3a5d0b23e4cf1377cc152a50a740e29d728eedd9a8499ec97374cf8c84aa842be5d2589d82be4cf12a4e8fe9712e26e7f1c5ca31b761673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Offset 76 0x400000400180201000 0x200a0b1281750c221 :=
  check 9 9 18 0x1362ed8f1d14211539a844166e974a88ab85ca1c44bbb5050793db858f2b08514a9512a07f27a749b6eb961e01da659990cc64e92c771421de5a3c9ba4e86301dccf32924c72d137968f2dd2749b99be413677968534dd2ecbc0f341a68254c65d709bb3742420c9b424ea9d87b952e1d4850ee0ee930e27526dbae503b9cd4212b96974ed4ba1e955d870c14213152e842be53a52a842963a1953a4a812a7f3952f43e564314c1cb433a90a632e80965d3fa54e6013e5a757292a5d12aed70a5d8f0b01c53b312f8f60958a93a857283cb7409d8b97d060859b974e1274ca9507b2e9356ea2a1bb37276161edc2e53f89ac250f0739bc2c1ce0b213840ef0b26ce1a389b1352ec25053867ef90dd3b825a419bd361e4e80f3099fcdc9d7ca522164ac3dc2e54b885b741c25d50a148aa2e26f0b425173a90ae51438ba1e050c5e171505d0573fa0e2e82942cf04b3fa5e6e94a55762741d52e14e529fcfa42c85a5d3a310833f8a5428f25d809d8bd2cfe5dd0df2025cf73b5367f19135a6c3dda2144253af910aa527697859747c87b454f95392e10f76cd43b62a3d92e7f0ed8a821e5b15379421fd2f0b4a9cd8efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Offset 85 0x2000c01008 0x21004058940ba861 :=
  check 7 9 14 0x29c4eacc05f539ad1a4d966a9050a9d2a42d664988d5491e731c28580ffa4afe5a849351a388a3bec18e1f0b33c08d7db861e7fa9dca021b0b3fe5a879951abf548a9024e52dd0256312392cbe9d3c90e42c2d669713616dba50896c7c25d5272a65059198e08538952972846eb965608d4b94aa910a14b17408a554c844b829d1a5d708126719f97c086a16625f9fa9e2ee5425f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Offset 84 0x4001802881 0xb028155052 :=
  check 9 9 17 0x3f369ac1666b33a644e84e9cc5b359a68da1c469254e90108d408ca4e9ae7604f8b92c40acc51386367c9fc4edc226a6b242215031d13aed599f28b0436ab1513a4344089d769c26b45c3e76102a31477ca3a8fa2da6247290854f8b34588b5193a09ed568e8540842a2ca34c8284bf4746c744761e9188ba849f28c8b42b86370708d5188fa3410280934fd3a91b1d0775191699041a2ca3a5a0e8ca47298d822a85235466b246234236531548dca4ca431b10a21e9d7ca3e83a2da6ff040a1c0caf9474813f4fe9d28c5990d2743fa063b3b2d82850e430ca26e4b469464c9fc48d3eff01cd428727c43a648d28c81ad851966772b81c62e752049948cff1d8d8134a3290998ec1c1024d948774ca020ca992063ab305241c41ca24c9947d4ebe51703042a650643847cef3145498c5cb33f851038c5e5b07075429024eacd162648aa1c1f24d4e87ca751b8b86b599fc4b41c6869d7c87d04b98a029d59a2e1e102a12349d0ee9f2cc74832cc5012051a101469953a599fc265f23e8650cf0f2b71f4056646a2e0613e9909d8d850a760686a3443c3ba7ca7231fe10d98943295251a3e9db1541c2050e4ca4a09f4ca2c874ebe5a70b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Offset 81 0x2000c014009 0x58140aa8690 :=
  check 8 8 15 0x2648d074a3662264285d28d91c5c032a04fa8c91b3f94a5c264810ca50c94faf91da0486367f918d63912f868e6e125eed2f821bb47f4b839871409f4ed435f2fb025652613a8868a1429d40c30d32a644590135a34236522148d359f72307ea54ed3a808ba5cce52614051b152f88f9dc05f349ae6e4a9427d205f240c10e66752040cf033ea6cfb4bbfc435f225c9b3a870925324f86b1cd0a0d370a026b46d1a38412ea192869be491a84e27d1011aa35023e40fb2196a471b12991891a561a7ca6c3e4d6fb7f886c542862afb48c2473b26e1a96ccddb07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Offset 76 0x400180280101 0xb0281550d220 :=
  check 9 9 15 0xfd9881fcbe770d31de920ff33a6cb31dc7f9028b909363a03f9a6426b20c134d6369f281013cfe4b4187c92d162ab2934d1d409c53a5122e20f1d3e47c92eff08dbfd072b9f671908b302ccae4f91c6c9734dc209b36c6c4a4927c830c1cf97fa2c22c837fb4d2a07f25e527d034d0e459ac8326c053109720e464587ca2c832587c92da60971aa0c3e4968b3edfe714ecb4206061670b0e213b31428fb1b1077cb4d060838d8ff04d8db850a670839f8e13e8ea4ab4d360fd9a90426a042060ee1083be6022144c61ee11861a0ff9a97d0720e59b85017ea5417d0608697dfe852882725f25cc50738869206f941e029d4588326ee104d5664b85810b2590662831c5163ea752e65042c2fa2d1734d3a831dc973284dcea9704a6165f45a1e69a0c085995068b1fcbe953083f62f1b2746511609ccb616654b8977ecd602045996625f045c2e1a970754ba363f90e69c8dc28d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Offset 76 0x400180280100 0xb0281550d221 :=
  check 9 8 18 0x10b01f4c31b90bfcaa845a8426e3681bed3a810da1217f902d343d033e845a0434d0645902751fe3793e10b50a6c9f40bed3af9045cb492c3e7eed4740ff3ea8422e621fe7d509cb1d3a887cd46f41c284de23697cc66b0b14910f85a0ca198bfd1a025e927d22cea4692c969f66f70841cde096cd6168ca5d077fa2e04397dcb3141e3a7538bf44f9420eaa1194da1431759822e2e814c51a1033fc9b2126271071a98ee7fa843287f97c6d50a344387f4d8e60ef498a85b039c8ca2235429f1fc8b2f8524d326a6c4da8465234da09d26942a3cf47759a063a04dd064dc8c9b0d01fc874dcfcda03a99d363990f3391c3c51c7f8689b91a62fb7083fd365906f92a8471034ca29b1949a9289d508e209ba493443e4aa19ea042369d4189f40839a2d428d023b5128a04a187bb4768879a68ecfd214088accc196767da470f12a2670b4584ac8d3641b4e1a11d879f73f10e0a287205364593e0de834693636e18388b01069d7f8e53894413e6f8d9fe4da86620116593abfca33146c74a59f63f8391966a20e20efb8dc34e537b85fa850a121b0b3fd0a0832f92e65033a5e167fa0413f232fa851a072bf6369f92e51091c1ca32112e4d8e20e67fc6d0aa1069c2c1b5427119cfa2840715093f558dc1d0d3fc8b42a04215fe85869c1d021a69f50a363a086c648d99841c35a650a040a18ad566696c1c12199a16869d48d4bbfddae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Offset 81 0x2000d010009 0x58140aac290 :=
  check 8 9 17 0xa523604cc851baa90d025b91a06363cbc4ca6d4a21b337c95504396e4b98f553e9432f255c24f12b63a1a21b2b7ca3605ba165691c351b31dc25f09bc36728391b04ba065e839270d7081273b9c93f3f042cd4a59fc6c8d92186cbddafb08d809424994a1941a4ee952365213e469f49502547a5f1dcd6fb22cc60fb769f2233214d8ee3b17c2366ea140426e7d12e95308f9809024923a7c826c55014088da34ed255434d05f50a1411b90c1c3ee0f0d4a84997c9b25e3a242fb26df213697224465131b3e4b7769c4ea09b52a0e3892a6525d32ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Offset 81 0x2000d010008 0x58140aac291 :=
  check 9 8 17 0xd721097cce1a4e82f810d36498f4ee45cb49d7fa541fe7d3ac7440822c9e7503a9adf69d21e420438f5f72d026cca2d8693a6909307da7bfe5a2672d43e1a0be934e9d52af90a107750a3421e514d84fc0d4285a063a08191c3d1542c8aa85da097934a29b1da22aed2fa85c202fa850ee14a826dc32f1425244ea84714085f1bd0f7c826a6c3e93aa17091a870d2136499944ea85c2952960e8523614e5125c694e8da3a94a07f9c53a830438e9f220ef9389c27d9682160e830fa21ee1184ca28a6c0ff3ec1d3677097c3e3a7ca9cd620426843cd64d4ea9c7720c7106d1c9027d09726a350e00f932bfd364d0e6879691b070ca0d68d43926539b4a54aa644f88da9d023b8bb1c3073fd161f2242f9385120e19bc352613242a1a4693d4f2b08f9f470a4e57070a6d4c3a9214185e279328b24c77a5bfc3a8529f5170b3580da7d9793c8b08b978274da7d27a362ec0a1aa93e3b1b9fc1c14f1b2d8935d8bb37c0c4e94223485a840de5b42a9ca20d69d13a35a9c83234da18c70aec6b42c7144c3d0eb704da945567f1b06f4992ec74360e0a140bb41db1597831c7408d9a9ce9b038f82863a8d264ed11d728469f483284858aa053f3711d3b50e0873ac8c40a942254240a149923ae540d3f1b041d0681b0c3616e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Offset 80 0x40018020011 0xb0283558520 :=
  check 9 10 18 0x31ceb2d4741d5f69d053c8cda12340c3e3a08b8793e7dcfdda43c8798ef983a142060e2061e5dadc40846df64f3e81297d9d5021077d9d53a17d1b2f097409c5fa103709f429e1e859257090f768ed8a944386629198e2061f73f4ec8d0221f3f7697c0be7529e3a14f0f76acc040c0e3a70c3e4a388275f3033b50f7dc1c598379d4810c759c663a8b814e6f2fcc51570bf50a4ec45d3b0b03ba15020a79897d073e53a1129d20617030e11c211f9b94f3f464bf032d8184930b40c75274ce071169da85070c8ca244a744190344a34e71b5ba1c6384ebfd2e5d90e0bb949fe45cb49d7c8f90e6fb1ddda2164317dfa022e7e878d9f2ed13a03b62b1b3f4724317d0e4194ee142a541ff233682f91b85c641172d9fbfcfd4684662eff41cfd09fc8e3653916850acc6e5a0ce972ec892ddfe7ea1610739c8c91aed1931d0a75083839074f94e41d160a796bfd8e8d8e821e4659c6c206672b11b96c1c9f80832f9d66b198d89fc7519083c76b28c9c51b2de5a11b4492e630bb26cce1769b27e365b9d642ff76ba49f88ea34f95b93f4ad1b7698e0bebb26c8146e4616ef925c08d91c5d1d3288d11d5dc8d198d8b713f3e9fa8d9d48e9168d8f97e061940fb17218439f54e8114e3b60e8ca372f20e126f9234ca3e58e45d0746e5e5f7d84991418e6718c5553845be50a81025ce3293b8246772a97e3a12e957e87e97c1366799a5c8f817e669738a031d12338be4fa113190f94d9262473324d2e71046d1f2fcb60e8aa55da75005b2aa4ceb2322c8506396caa3388f96e367d9ccbe0e94997d0107d98cbe809cc7d20418d02a744a35fea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Offset 75 0x800300400201 0x160506ab0a420 :=
  check 9 10 18 0x1f2fb1f29d0960a29d7d9fe4581f6e1869f40e17d9f65e1fefb22e0e9d96a6402665f23708e140d54fa43c48e0e4361ee14eb2c9781db3f86becfa3687da0497a1f1d2340fa9d879f649966e113612d94c2cfa369c5fa274086cb61723279f48b235328704796a1a9193a10f868754e9bc13a6907745a164d9f64e9d65aff7c842d8efb185da216ff7e8379c4073228fcde06f869c4eaf923420c7e9d421efd729bcca0e7393f51ae12959695063bb481c8e0e2066f4bc8eb950d0611c47d2966e86821e666723ae540c66161318ea1b33081cc52128881caca526ceb230a581c64091cc4eae58e88c88b4be42639d481769c42c2909f4a791916997fba42564db1d4a04a9d64ac77685f0e686cb64623a0a73fb2dc33f046b862a86a3ae5027d02cb9f823672818698f198183bcb52303ac7e46e504cd1f839d40339c4eb07909f48d969268c820532469f4953f54e1d481119909027d25a46a54236324665e7ea9c972b013ce290919409f6523180ee95948c6692468152832cfc0953bc8cc78f88098c4acfa6720221a71485014a9de663f4ff2d4dc1fdd27ec64ea9b7f886cd42a30d486728ca0e49ca40ea952965a1fc53bfc32a049f21c86a65073ebe44b4e20e225e751f64319024b4b9fc650315a4818f2538cb60eed046a060e2243b5239f8992054e7d04b46a7eca4fa44a349586b85f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Offset 70 0x10006008004001 0x2c0a0d56148420 :=
  check 9 8 16 0x13340c16ea726912874bc29a67818a58dba47f842e9f1b0fecb10e19d125292aa32488310e1b52a41c6d2d4c826c6ce52364cd1b7fa0f1d7498405f53b2e0614b17144ed475d21ac1accea520e8929d4681027606cb35a5e4a82066b9ea5e5f1b40bb36c6d2d3969a954c85d89f819cb4d4d432e3603fa94be95729179aa3aff51c0443840cbe872ed3205f35a9d9622b1b03f94e7d65a365f0bf0751b845b80e661a5adc85439960a740d34fd202205015299632d131d2a28083ec054e23a45e034d4c512ff5180c77fc7662510830ff35a96c20c70b76a3a8174c6413b010ceff7e90a2041068b40c5c9d08ba69317fcaced06198a028ba0f235b8102a7268cb0d053a069a4293a405fb1710222e5b539263f82062e28932a781bfd9652ccb08099d6e930fa4285ba047d3388163a9e5e06f7e99cb710d5b96410b238691b16cbea704d4c9f430a0239a250e236ff1fe46e4639c0446e46e1073439764b51b809c26d41c225c2cb4ac3c0b33d2468701fd4f2929546728677ea7219417c9aa732c36a55326198822aa733bf440cce398fecb035a7cff31ca73e8ed44a8d02037b2c9981cf4216463691276a1c539234ca549785949a367688d8d67d24e0e48ca744a8dc2fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Offset 70 0x10006008004000 0x2c0a0d56148421 :=
  check 9 9 20 0x8186a7dda14b1f5da66e90295da858d846d122465142bb47d1fa27eed8da95d2ff00a528bb4ff45d163f94e4d9c2858d859c6c47c854e94414a9b47e3692cb53220433a9499274264fa4e9fd960818ba942760e8504062efd3384753a40cecbb83a642663a409da20467404bb91adc2661a0819a90a8b07ea754a1330d204bf332de2e5444cc34857c9fe08186a4c2cd4a28a749991b2c25b3d6590713a7f89e8bb2e4721358750274e570a3a67aca7a3abf42365f2ce460e6814ea64728bb3eadd0e0da0d31b32b84ed14d98852bfe427c90b1357eb84f9294ff0fd309f2bb1ccca990c2908319fc8b7094a4cb2d2b0f049b85fa1f443e4aa71dd3204cbe61ea76589ba6c40a9e5e081a4e0e7104dcb49d388a765be425abb498fd53a64a50fd4994e126a7658539cd32e14a84c52b290ee262932fa648903fcb662a50107869c4ea951327d949124b47d52bfc262ff8387fa04fa8a81fe752652b2d86be54618eff12619e0663be424e1e63bb431e5225e9b7094afd0954393e538950654aa4c9f8382751b2f84f9f60ee1295fa8503961ef94a9034f926cb3780da9f8da74c70f94ca9c41d32bb05d9f62e8593a385fa132bb31ced13a08533a657687c860e659ac2ecfa233290fa4eb84757e82ecbe7d4ca1c46cca13620ef9296432d3853265a5506fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Offset 80 0x400180a0005 0xb0281550530 :=
  check 8 8 17 0xc28b234a721640d26409e44ed360be23f214f9765998c8d29cd32e840c2cff09f4da168bc74f20be2167515c794f9666305f458de3ba342173927a6e0a234d320a1e5364bda72501d52ed33c90f82a422370505b4f9e536dd83869a9cdd46422c929d461374b2797ea1422e1e07525c3e2e22a368ec36c05073761621f1d41d17040e367dcd4d3319764206d3a8ee42c2c9329c24a6d9aa2e809ba2154f1b012e7592cb6170782842cde6d0ee37a2d2a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Offset 80 0x40018022005 0xb02815d0530 :=
  check 8 9 17 0x4e440cbe791d47d034e166d25606e9136b701b60a3cbe495091a6c8b9292a1d2d32dcbf0345cfb9f84dc0c8b3784ca2c9b6784f4da99005f9fce4db035ba0f0504dc8e0ae90d3839fa08397d166d29d329532ca434d3620b1f378be2dc4d9bcfb3b82ea644160e9b464ed21f1742c8582250b05474df034589910b4ca2ca7082c3d16538f27b4ac6c2354e10a7b5b85b9373d749fa0d34197469841b4c20cdab790c1df205d41c14790909766a4da6408d82a150680a170721619f218ca0a4dba4fd45845b3c3e418d1669bf67a469ec368fb85843d172b7e8fd5399e69a652aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Offset 75 0x8003004000a1 0x160502ba4a600 :=
  check 8 8 15 0x1a6103859e5f32506381ba47e883a65f2126e92543a5372333e072925e0950cf0325a6b0b7483dbf429cda7ea6423f0327e167699e53ba652810d383807690e172b92a0e7e98c12f7d98e16d34a83ba54036cde2a9569936fb0610dd3aa55a64da0b0743df20de5d13f2e9d46129c0dae985b4c9b09b369fa475a72981a3c69890be4265167d84a984937cb4d0b8381a66d819e53514e34d1e957e8a19e46709f23a4c47e06a726dd2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Offset 75 0x8003004000a0 0x160502ba4a601 :=
  check 9 7 17 0x4d93c3fe0ef92545f27c0deb323d212dd0214e7b029dfeb7338f2f90ed3084dc8d02b3878b727ca710f4da3c4dbfc1ba9b3b91e20aa72ccb73785b93e4dd6cdd29e471b0205d2ff3c88fc942dd02b307f9bcdaa7091b74ee9b040adc8d2f94e2ba7e365b0de20a20add4d8ec234dea77f8b708d3da9d0208dcd4ba6305d318469b63644937050469b66e82ba51e6781824a5d36a3c9b3fc83be411d1d9d51e2373d3c8368289b51e40c2dd29f69a140c281c2cbe3388bc54378ce8bc0dd20cf3eba4698d3818de7b074b3c30c1e664160669a6413d03749031a612ad38197c6f3d81d31d36c2cfd41cd34c9965211785c3c3c89ca64fd07931a149610b9cc1495308634497c12cbe3f4853083a642632cc9b449bc07ec2cbe5d74840cda3b97d321e40b46d2fa646730881ba4994499406ea666b0f40cc60be2161e4fc5ce97e8087b763a859093e4f20ee94d874a7c10a5f87882a153f1704d93c6f2ce3e4fc0e16578d84da14990ae22e67a7d0a1033188e5f4c9e40859bc5cb334e160ce7d1b48d34e06e94084f51263026e0b2145cae8320add0954681069b8dc14d342c1c8b84a6069318d2a1e50a33bf419cba6e94b4be160f2dd1b5364bda62040ef1b3087781a552f7ea6499a3682842e3283279210632b97c11b8b9766a3691b90a0d0a4a8954dc1ed1a7ea4c8981ba5fe08dba4ba8523a7720446cde4193311795c949c86136a2e2665d42c6e1e0cf92d7445c860be5d4aa026d474dd818214be80906678c25d0857fbb6320db171bd2b0ba1ba61378da4199f050de20ecf36a544290615cda76ba6166321642e2e7f81330f7fcacdd0319ee1e41c5d2a74bf405187a14652049e40dd29b06d2e90774831a546e9ec8530842dd25f44b4d1e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Offset 64 0x400180200060001 0xb02815505310000 :=
  check 9 8 15 0x22e8d10a116cf3e4c723c974d91b5b9fadd04db1cf98e88d11d4da36dd2551ed30cb33a0232d9e1012793e7d22433d1e4fb2e2e2242692ae941d1b32c224ce3fb3d1d91819e678c9f32931d2e1fc136659291a83848cfe4795e3623e6363c741173531812f3f27c1d36f96ec0c396820fe490673ea02b732e2e1966767865bf40cf039c99663048cb34981b3e3212a8d12a1d4f28199e1d5ca9b0cf1da03194b835cac9b0974d92983ccc31e32fd07f08f1de52e5a590a044a6caf4b63c6c4ad353a9320fb1d33d96237351f5fa7cc0dba08b3aa7c234fa44b1cf91e42248f45815d1e3b4dcdc46425cea9b2258e7c899a364dc75cadd11a6e9157e831e97153a8c61fc9f23e364ca55a6ff04852aeda18ce0797e8fd46a562e0fe1fd2a18596fd1f414cfe8d069c1dbaf920e8abb51e22a7f24234e2a97a0eed0c74a88a9ad1b174f876c64dd1ba1e4dd3b91e4ba6c1ba8923cae09583c851935b4c8d06e92b43484678d9fdfefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Offset 64 0x410180200040001 0xb02815505330000 :=
  check 7 7 14 0x40c16f035392a7f20608d81a67418582da3411b034ce830b1ed2110324a6dfe97047c5e06117236ff3f4794193c8540d163f88ab942153eff0fd20c0d2f190fd03ca0cda2551a8c8fae504abf6560973ecde0607d9ca073725440c40e6e4aa5c8b94a3dcb41859dad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Offset 64 0x400180200040001 0xb12815505330000 :=
  check 9 9 19 0x26c33d361dacb8ca2c21420f2991b2c8f4d8fe32e3297083948269fc0fa514598f0729d1e15c45a3ca75b87d2743e93a514cb4c39453936858d845a3c9b29d6e0a78ec6c14eb78ba74973e59645c136858ec6c45cc6cb818cf4a4f91297cb4c0c27d23d1669ade0edd065a760604ebf49e8b042a2c42b2e9a0c28b2149d7e853a747f22c4e916cb8191d12b8bbf58e8d8784299c23dfa7f03f4fe67a087ea353b030ce13a8d8384ea35fac77d892adc45d1e4d93efd26465823e6b174a5fa8b1961faff080cd62e7cc3c9e0f6fd32c9981a742de4a1235ba071d659fa856e823cc722e071d4a494be426e3e87bf49592304cc7696e57fa0eb769823472a9d3a47966670754794ed31361fa8f1374791aff43c8969a2c19d4e1fa42a75ba0dd478f645c1ca769b1e5e27411965c3d168311e1196596e32cb77c9da7292516024a7d8badc9b27c3cc740c7f4e891adc7f26d0add21e274145328b8392b0dd45c1c4e916ff5bb4e426b04e92e63a9cb32381ad8e37a6cb30c7878dd0dd94a9c837f82fa7443d16b320e2efd3d8a70d3538a74d92f230699653659a7d0a1011fea7879a641bf402791e82fd5388559a743f52e699942ccf98589707fa6ca78db96520617e9373d80b753226c7d89f26dba46c0c6720608e4699d4e4193e4da740b38bbf61e46824235358ea185364f40c852cdba8b10f8c8a746a161f30f41d0b4da5d9679029e2ec73d93208e7dc5c34d1a6e8dd049a4a347fb4dfa92a3c3c9290404c31b34c8efd23dba993f88d252d309287bf40f70742e5267b2c4551a2170f0ff87bf4dd32c8621efd72842d1a6e92412b31ce616fd69a3d2e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Offset 64 0x10400180200040000 0xb02815505310001 :=
  check 9 9 19 0x10f859e4db2524aa307cc2d0345adc1170f908264cb4594f1712a0954c9fe2e4f967053c807987936994593d1521e1170f8b9cabb4183f67b17042e06794ca54a30993f881a651659c742a70f4590b8b967056e86d09936c14dd07ea65163f9469509546c0ccb1b20a0638d98485b94f9878950958db760604de5af9879843f8d60cb178a81749f0f4ca0c0c60a03e4cb0f3f4626927837b2d1b3f495194998187d0276b72ec3e0b2139415d2a829944163220b1b5ba164d92a7e9bcc2dd458728f96ec0d4608b65c1490c1c09997c3dcb0b1f272a064a947374ba3c1ba99458b304d532dd8b845c5c997284cc15664f3e61e5189b16ef92cc26cd21bab71fd662ddf30f1124d60a4c9f30b9c808b7ca64fda5c2c1e5ca7cc3d2e10b7e9fcf911213e893c827d131751a344ca5c09f99cf5fa26df285b76069d009581c94f7177e8479471b82851c0d0f414255fa92c2d2e46c20b0b40ca23793a25c416729b83a3c4f6060958da2e8f85bf4136f981a3682a8dbac711b51a0e5b84b4d70746c31d2ea3348b20fe46a8cf20e53fa3cc706e912c74d891c6c254f244b949f46a8ccb0b75d86ea8cb77284ba8d8e4f8d69a1ba6b1cacf24263c1408d5196e3f146c727e9a0fe6b10b9a88db75cb4d318e567845c8451b1e0a6913a3951a2666b28ccf6e85bc860a899c845895415218da3c3766a1127925cfe2371708da3e9a67b951aa304d62f0fa184553e8d5193acb2427286308bc163685a2c9d8783951b23518225068b39576b72e84593cbb1370513a2364f2430545828934790f2953e57672a0c0fe5b985161970f11d4d8fe5ba8df22367f085a56368b28dcadd1160773eb96163fa5d32ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Offset 48 0x1000004001802000400000001 0x10b028155053100010000 :=
  check 9 8 17 0x37672a311d37c0d170d34989f976dd34d164a9323cc1c04d9351265a2e0a136e50fe95089839363f82256e3f937054741a56eed87a2dba26c1fd4695395a613e196b7465165d8ff051323b632790952148b31881a8cfe20f3f1054592b0f4d843e0a8ea2cb35bb7428d3e72b4caf1b03fa8d2e0ed3cc6c22ddacb25e32236cb14627c1dcfacb29d0a7908b42824a550351a5c994d96e22c3c897bed1b4f9f2a32dc4585f5187f4c96e8907951845935329b025cba7d22c127052f89b4b9247951a55a6ff1ca05d8db94fe1058cc0c03e9fe364fa187f8291b76c3d160da5d1ac951076e83ebed3e46cfb0c67f1ad2aa30ff72876adc1129997bfd030fa224d62ea0b0745945a646440ccb5ba324d887b2c55cd6b741c9b6e90305d95c1cff69a2cde0a37da1e81cd47d9fc40d967f83ebe5469b14608b99cbcfb7f8255f3430f94da57333ee0e81b4d2e8f20a14e9b3c882c6443e729b6e87f07f82bed1743d1e07d1dd244b846e3b0f4bd054286b47b749512e25d3644835a2d1ed3838890ed3c9bb1910a1397f90c7f9e52e4bc8f6ea6c06baf9f47b9c825cfa3cd244165e8da54897f87d1d43ee828ebfc1f63d9f9fef9049a55ba23e2ecacfa8d91f0583b4d46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Offset 48 0x100000004001802000400000001 0x100010b028155053100010000 :=
  check 9 8 15 0x45a243951253bfc9708d8783fdca3b69887bfd2e34d168f2cc045c3dbaf9395fe3746ec3d157e83e5ff0f0b76ea2d9683845d1f0f0ff69a2c1fea742cdd7eb1e5e6b14e65822cb381d2c3f63ae58d8f9328dd0fd65a368b0a77eb94f904fa9dfa838a1a6cfd65cf48d8fd72cbdfe0d36ec74ed16607b4b9054e6ebf507639e405f25a34653f86f4587dc2c22cc6d38392b31c69a1f0310b94a063abfc8ab3dfa2243f4fe47b4c4d636698859ff4b0ee6523cd345b7426dfe1ff4f819660fd9eca5ba794c821efd6e91a4ba2d9695032a364611f1d698652548f31c32e329708f32e3a7cb760607f1e52b2322cc70630954dbe49f96a068ca5c7e8670b68b4d91e4980cb394d9971d7c9390eb1b4652963818f294d499a5a471b4ab743f899c75f212b2963b4dfe1fc2549242a352d0abcd6363ca5a6985f1d4d34f8a4a34dd63bfc3fe7225494c6d1963bb48bbe5f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Offset 48 0x4001802000400000001 0x10100010b028155053100010000 :=
  check 9 9 16 0xa308d87a0651adc0b27cc147987b2c11b03519151e50b65a5434dfa0fb2d8286ea652a14b7ea5447df2dd34d46067a8d970304da8e72375320fb05146dd45be41fc920eb177e833d46fd125962168b2ec7926d32952cccb29065c55ca22e2e0d346b94f910708937b4e7a8b1fcd626e1292ca2d9703081b4d169f117819a64ba0e26f2b4b61ef9828930a9c5e1e8d37481b4c3f8fd0cb3f65b0f454de8b10b9484e6530b7e996974a8f903b99d2f0345c40e2a25a9512a8d8bbed468f0be146dd7e83f5464d965965b83f61e79374235965b88d375fa590469654608d32c64b7658d30fa43d963d9e4dd1baa37ec0d16040da68b82adccb099d0cfa6991e65a8cfd047c0d0a1a6b720a8523d164b83c9168d3ec9734d46594f80bb34cd72d838b765cf44e62a0dd4d9a72d83a2e65a8df21038b8214be7d21ea73cbf422e1e9492e3c84ba3d332f72869a2c1ada642d2e25cd345bf411dba698d33ca6406576be62a82a2e22c79099cae3e8aa6cd3839177ea8c40dba8291a27c67a6cfd51b2d2aff0d34567a82847c1423e0ad342cbe40dba10569a2d2a21e7fb9423d1a0831743d19475ca6b0429f50b476925994e11d429f4b31f687a9dca7909785a06957e80c71d9ca0a8cbfc46c0d1711d6ea2a0fb7fc55a682c1c3ec8d2c8ff69821976590d68f2f92907935c5d2a6ebf546c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Offset 40 0x100000400180200040000000001 0x10b02815505310001000100 :=
  check 8 8 18 0x136cf3fc18e8f76b4c1668b26c8f76a2e7298e45e061771783b743764a699da275963b422da6ff41c1cad39ca756e6b027c827f26e360c796a727f26d1e116ed07d8186e99f4b45a6d9669c1419eed8c9a6e913e1dc8e9ba9f4d91934ced74820dfe81a2c9d25c1da853a5fe4ea6d96790769ba798287f9dc376865d3f86399c4fa9d3627cc783876c64117058db74829dad347847b744b5fe7299e8b0379e5169b65843e2e8f46c9d1a620cdd459766b08db751659a06103379fe6ec6cee69c156e34dd289032dfe7d4d847d170f25a1fcfab726d064b88d823e371d3fcfb493a41b53613a47d4e0a00832eaee7b4183cccb740dfe8b11b11d8da0c897fb95a699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Offset 40 0x100000400180200040000000000 0x10b02815505310001000101 :=
  check 9 8 18 0x51a6cb71e89d3b5a6591a6e9076c943b5a6a3b08ba04b9d5fed34acb4041d0ec28f3f88fa5cbb09d94a3c18f071fcff3e883c7d2aa3699970509d31da613c22e36819fc3ee0e41e0ad326d1e04aa6cae8b2759608b76c6cf92741771745c1d6edd0bb5b863aed464a8a31960cf8396546dd0a33f84908b83b74835b83ebfc8f4d5a7059c9d2890e53e9125392a2249529e0a1d27d2361a65d4589a9363f96eff5d93b2d03eb4d1f27a6a5b91208b7fcb47d5dc150641440e4a749fc3a6821164d82b4d2e99015d2abb8d825576126064e9ff1b519d237420e975187d4c84974996ff0e5659469d12e1f6ff51b1d362ec92a549b22412b057d84dbfcfb1fd2ea310305d99c764abfc36a74fa99206e9699e425b05206dd4594610592a3c82a64e931d2e176ed22ea313a4b827cb3a0a74ed22cdd3cb2c1ba834592e1daff31cdd44811e833ed74dd041bfd1651976ed3498e320ed418fa5b1bc46d16729034ba3c1fefb47a8c11b41bfe32e904abee3608da0e32ff749e40ef053746ea8c8f8d9d28912a43c47e1e4292d9ac6ce9418fb43d034ba64fe0459de3b1b1da045a24ae778282bc144151672bfc1165d34a3e1e831da1dab322d3a2760e7c845a7512dd5b81f6c74b906459f446c96950a76393e36881a2cde22d06275ca12f2d1f3150639fe72ed7da3c13aed7d9fe07f1d5f6838f51e12983cb52aa3076a74fa1ad061068b1b49d3951eb73a47f9254a863cec3b64a95519037494e7905bc3dda0ff8aa8cb746c8f3186e924ea177072de0a74a241f697479fe8384b83cc6d06ff72883a3c4e89d23e0e41dfe8340c794584909e8f4aa65a641 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Offset 48 0x100000004001802000400000000 0x100010b028155053100010001 :=
  check 9 8 17 0x1bb1733c3fd16728fd7d84d61efd22eb76e869a3c639a69d22e5e6b1da7e83fc0ce54b847c2da6e901dcfe3fd2efb0f93fb4ccb47a8c374c611f0b4b98e5d94607fb2dba8b12d4783ac2ccf24a5dfa36818d168f0bb4b94622aa325c6d37652206ff46c8f319eda69510349829d3ae54b849a54728e5599060dd948c6a70479ea06957fbf4f613ab30339d4cf5994efd27c1cb1b53b4d0a394465fea72cdd23ecdd094b75fefd0ff8aa0ed351818e9add09772a74ed0e94292f0b1198189585851b744a917037f9cafd659e4839962147f02ee372da690a797d8cb214b73a4839965b9d2ff0fe9d41814e3674c2cf9096975fe4798e09339768f26369a2428c799e83c906f925c6523cee10a8308541b74bb12e3c9bb0319616e658d33cbfe7a3754647be5160674e9e44a51625f0b2dd3add5985d11b8ba0c46e169a9fa0ca8f6983293d036ea2c176fb23a8c69853b4cfb8196642c1de16126ff7e997036e976794aa6422c46b95125984488bb74959a62ddcaff4a516251fc29da66d036c0ce57fa0e8ba742ce1e112d3458394d28f63cbcd618e9b2cc459664f8c72cc9b13e1369d598ee44cbd3d2c83fd3e44b4c8d09d1a62e93eff41bf5ca85053c0cb3a4a6427cb3a49ca1bb29081c3e92ff3b5164b84ba7c7ea16b322e819fae54eb2cf2394394fe14e7f81bfc65103395fe97206042a35966920cb23c96672c6406d46a3e0672b4dd251 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Offset 48 0x4001802000400000000 0x10100010b028155053100010001 :=
  check 8 9 18 0x3fbfc232ff65a2c9d2060ff45c0c9765a7c3c9761fc1fd1e4da2c9d81a64c711d818970dd20cba8b13ab34c881a5c4b821b2d1632d3e196b34e9f44ea24c73c8c4478754e98e5d99616613a9b2348581b2d078287ec5c69826a3d2e5d847a5c8d34d17032cdd20d34fa142e90a7480ba6f828cb6ec0c40da6854551e32a2cb3065c64ba10ab308ece5970382a74c74486732c32dfa8c874a2c1370523516cb8182bc0d153f4d34fbfc20dfa40d961370f59a7405f069c2e4b2f7ea0b4942b1cf2590494593a08f45a1f2f1fcbb5b90f0fa9d658d304bc2cfd8ca3c4bbfdd20fb2d1036e829da67d4e8fe5d9ac8592969ba53225b0b08ea14fa094a744cbfe927d31cbe12e42bfc16699a5a7506fd11742d0f4eb2c42da62070b7fba4f2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Offset 78 0x1000600a0005 0x2c0a055414d0 :=
  check 9 8 18 0xcf0933eadc096d34989484f9892e678ed1e75094891c2d6e8399d363987111b9b91b80cc50733d1e8d0d32881d616d32161cd26378754dc0c1d5367dc1d1e09b3e8e2515bbe41cd0e1f6735182fa1c4d849c2c9b91adc5b91b05b8f92669a6e3b0733c474e25b838a4d9ea325e0612969a4c3792e9b42c049cfdf72101cd27253ee067fcd4d338936a3027e5592cf4b60de43c0d36b77ca041be363fdda28c1c6530740846ce70720ea320e41e7e7ea148f8b8a30d38384a4e2cf51a04fd02fb3d46039ca6625f45d017e8810a0bf4bb1d33e0e8d23e0621737040b4d0b38c1c81826e067140a8df28b085a052e1297cce51740d2625dfa204ed4293f33c818699c46f92a1ef9085c1df2ed07d9cc3e4e6d32199e4b9d51e20e33ce2699d43e4732f99e1033a97cf99a9177e9a69351a543e907136753b422e164da050a048e066f3e903250752043a9025f40606931cd6eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Offset 66 0x1000600a0004001 0x2c0a055414d1000 :=
  check 9 7 15 0x47b3c23e62d325c3681b4af316999e4bbec0d33a97c95416369987eb4d2eff23626d323e90276821f2538bb4994a883c147511d838fa76a2c7fa5d3f2104ac1d0e5b81b4e25b3f423d1a5b9fa7510d3e0e61ccfd4aa1c8f878cf1ec1cdc20f6fd3853240a554608db862b0b0678e4ca47cd44787310f70c6c8f11e67c2c8623cc25d020e99a09851d99a0aff2051717042d2e75255020de40954b71842de7e16e6d4d5320fd1c94cb726c773ac9485a5636b304fc1cb326b2104f9b4459288f38cc63604f9c5fb0b28c0ce7198c6c9b7f81ccbe5725cb322e42cea389fe679b48d891c6e4a38869d4c486769aa171b3ac750222c22c45d1e7f9b4cf9a9844f89f479463ece67546836c2c1fb0b05736c74ba9a821cbeb327ca35bc6c26cda2371d1b4fb26cea4aa04cf0fd4584dadce99b8a34a99eff4c81372547a373523609b8d93cae8fadc7da165b82b9b53651c8c264ca7fa5c216438dacc1171792b3e0b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Offset 66 0x1000600a0004000 0x2c0a055414d1001 :=
  check 9 8 19 0x216f90474db034c9c21ff077c9f47e831a7d323d80b4f66d3f51e9507cb4cbe8d84849240845e674334ce681d6c7f9029b38849c5dfa27f1710349a05213b5d21faff07b8a833e967111b839ec9fa64c241c7b49c5c3689482171b9497dff317ea2a11b9f9b5d283869c752667c0d1a11b81a349681da6196994737ca4281c1c1c31b34d212ce0e7f99e7b0f92e9c233cf68f07c9664324e1e083a3dfa43279fe0f938cb442cbe6d19e8d059d2e2efd308a69c48d2370b046cda599966a7fbf4d324e06994aa2c8593f83885acdd23a490882c0dd21c2814c9fb25103206d33f5d21f30b385325f2061268127df6308f97f849a049f4c8102671ac0dd27e9c4fa1a68b42c21cca409fefb03eceaf9699c27b03dca4eafd21e0fb69c2d0f0d32ec0cea2041f6d3a3a16f940e0e7ea3d2a9709b838ff0714c83862b0745c5c08b4997cee0ce972dd0267c0c2069b319166989339845cddfe19e9b2dc930978f8d34999e7140be4fa11e9319e2367b126818aa2c0492ccc4be838933e81cd270740c0d1a0e67d0829c68611b39a2b3d235c27ec5c116d34ee8670be434dda3e87e85b22e6622d265f33e2e1378ab4df2ff03f4ef1732827ef91ee8671384fd2b8385f27e8f717077478194c29c9c4e1236533f0ff2f8eed349bec08dbfce255a6849c1cff46c3fce2cf4684a52611b98d2dfe5f7ec0d2aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Offset 80 0x400180a2001 0xb0281558534 :=
  check 8 9 15 0x10f82905709058da14fd3a412add20ee928e0a70a4c0e2ff4da16709fa041616f92ed342427987907236e126e0b1d1d2fd4281f4973889722e8f1fea33a5fa36ca52a26c3e47240e424d884a1f0b8284d4722ec2c9b456368f01551f359284dc15f6a32424a946146f9414ba1054da168f49c1c2970b4abf5ba750a74281766a859368f6e849a3c23e1edd83824e0e6d024e0e5539a363b846d066d083c262e829cdba8f4a8ff14e8911d47a3e7db75468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Offset 74 0x1000600880041 0x2c0a057614d00 :=
  check 9 10 17 0x2371782c0d0f24a2532d08f2eb760e12b8dbfc94a3707769c41fe4583847c3ddad33f487834df66d42c11f176ea5a91a1e10f2e8fda685c1c4799ea37c841e5241dfe0da8f3fcba710216878fcdb2547b4dda931263b906083c3cbe6510732a5ce234c1dccf4b994571ccf60ba770f983a2e6790345ccf25aff9a9c47fbf5460ed219ba7c9cce907697e4a790ed6e890bee0e74813cbe21bed460fb7c974ff4b9c40dd1cd2e2e81bf4499037f84bbed03042cbb4d209b4791ba3ecba25b2b1dd267fc1df24dc484e70f1f30b01767f2187a167fc6ce976b4d1e7504587dc2c24a557cb4ce641c1d1e2467c94642cd40f947c94e645c2cbe08f459c483678a708b67867a4d1e22ea710f8da2c7d839bee3674a3e6a7102370f1597d0745882bec679077d9c51f0b04f21e41dfe12b21c1df27347b4cda1038597ca734cfa21ea5cc4e902161e5f14d879ee5669a0eff03ec870747c5dfa9911622cca3987b7e83fdfb1b0997fa8d4e0ea216d33b825b2b1fc3cd33d9b41ff358d91b3da0e26aff0aa36b747b07dc6d096ea2afd1067dc1e2e7328d1e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Offset 74 0x1000600880040 0x2c0a057614d01 :=
  check 8 8 15 0x1a670a6411f1b6e810e3a26cf27d4cc8426e5226d1e1fe9b1bc29dfe11afb9f846975ba8f8d87b24c9b0ff1954e0bf3f4793685136478479754e8d5bc1409b9e9f4a202fbfe472916e4dc14d30be8523d323aba40a34997cfa0809ed6e7d02f9be0a16f2351a141a71f3ea6c8d8d825e0a234e138a1411b909d63a11b3f82b751e7709b136e9495da839320769bc578d98c19e6a19d36ff41c7142833a64132ff3389947c6c1cd1b073f62e0f70502fa24cf3848d9ee0a0ff33cdd1b4ca1411e6f8db746ea36068b023d370751a421bc0ba678283a8ba7096e69c94ee45a3c16f2183946ff4281266d9f99f0728c1d65223f0743d6e519cc0fb69936752dd1742c793b869c0d0b4141a67985936752166982eb4d2676c1c175a6b736a3dbaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Offset 80 0x40018020801 0xb028155a534 :=
  check 9 9 18 0xdd839cc29c2654eb38d9f27f91f0f0f93fe7a3e4fa4781329f8dd548f8ec0c29c8f8783ac2d230753983ac6dfed34f8a71ba11d7ea9e1f1b59848d3eff02654f2b7c829e3a10649769031b5991f0f07b7c9328e91d3e51f039097442c1d62f074aca709ec960eb33980cf2b36cdc448979cd3f53ace1e46c1d64a4786f0e675114be0f9329454e6d05399e7e7d00918ecdb252b94f3f8d81d61e6d4784dc8c7b7f93c1cd3e47c3dbfd370e68f089ada173911e2ccde9189f9bc6cbe02fcfc6f3d8734fc6c42df28f9281ee366d4fc9f23d4e5d81c1414f0f8da1642c23e1687b4df206185809e6587cd4814846f1dce71b59847a6c0d39fd6d258d89b478ea7705b9e869c6e3a4f5fa069c6c871d3f4ea8129c0a78293e7e8fa1eb381a1c4784151e732e9c2175a623c45cbaf9047cdc13d1e4dc94a21257ca3c892e81c5367d17489258ea4a4195261ed4e4da1723474174f64d91f1b46c160614f0f1173984f653070bf0343cf643d3634c19e2f3f40cbb2102dc5e1e6989b017c832310f378fb072d85b4dcf60685a1d02081539270f029cbb3f87a0694c8404b42a9c9b24e1e24c23e853d81ecba5f49c949fa1ea781c15669d09329dfe256d3047cee7d2765a1267d2149d29e461eda6ff7c813af9428f65707b2b97c9303da763a10e9d7c8850e68d83a96d23429dcbf1f01ec5b4297cee5383e93b37015e52a7919ec8940bfe06a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Offset 80 0x40018020201 0xb028155ad34 :=
  check 8 10 16 0x4158e07376ccd0e3d92f8c98c6ea4682a6ca70439cc97428375171b4da6409d339cc99842636735398e850a9c250a9940829d273b46c29e3663a1c54d3a63a372f8ebf443c39bb4814384663e778292a06143c3c8327e2e12f2f08d93a678785f22edd3c90e81254e17e80c2872561e828838bc6c0c2fd87821efd3097ccf4a840c3d1f33dba8b0fd9a9f20f9a5b765287a5d324bc8ca5c8b4a48dc5d2b74c2c8584fc2c4db763a8c84d4ef0b26e0a1f2dd05f27d0b1b4a497091c6d0a9b3853246c31e1f1d4a42163210a996ea1c6e82370b45902dd4ca5295385fa29b0b26cfd74c0c87819d369d384f64c9050874098e4ea6cfd4287ca142b8339ed3a63a6c4cb84fd1488dc5c8db84c73f50f418e11fa0ce9b206e14e9ec9980819f2d9998f0b00bb0337a74f6e143d2b07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Offset 80 0x40018020001 0xb028155af34 :=
  check 9 9 17 0x25715374236367b07b3c9cc8711a375fa9d0fd0997ec6c8f8b8409c3174e92e6989926ee11c4829c29d0ed47a5c46ce649932d395a54414de414031cbe6a5d2551a40c6ce14782025d36cd440c74102952f92ee17eb1cf90028cf721a59c66a953e49f918243059ca8c0f70f4c8a3255176393e12a7b18e9721edd40bf65612187a468528c7e898a466ecd4993983d96d23375469523282a7c1b4e2135829b5d211a6f20c1068d36c150a51b1e36ff10a19ee1464fa12e67c8d374090f02759ea340c6411ef94cb4e4a0994ac3ca3464455a6e1475fa13e991baff067468c68cc143787f9bd024ca4604f299bc4ca8c87468204f28f698ee362320ba6f21d1b0510e4abf410b352e86d112c746ba41fe954990ea32d87d0e23a5fa469b447894bf463384f223246bfdd204e9c646ff045e4a478cb3d468110909d519c48d9a851c5c51a6529235fa246a370a54f703036a362e10e9f485da0ed3891a9f02ea34dac72560a1094a8ce970813684bc3dda1753a7109742c64214950959ba1cba498484952ec551976b4c3b52ae110a09536c5d1a4d40bac72166a4aa360a6982166a7311569a7ddb1b4789f07ca561ee106ecd64a9702551f097cb4d321a67d0e17c9ba0e192be4dd4392e0f71b7fa5e03862e432ba148d47a04424f63b4ff45d021270545c498ff3d95c993884cc8d1746d1a047a4df28dc55a670a5412eff8c8e26991b46b1d4612a7b374c728c1474b278e64fca5192063398e51a342554699042c5cf64bb85fafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Offset 80 0x4001a020800 0xb0281550535 :=
  check 9 9 15 0x1ec46c8cbf2240d68195be447847bb5ba09b430991c6728f2fdf2126f90f9908e182a5f2b3984167289070cae0af921cbf42a2c0d67d3d9f2095a3dc3313745fbe4e60f6e13e4bf42b944083e5ca8709f4cc149a7e88b013e5e6b72b743950ef94784ca7c46d3f051ac873e51208598c34dd1372032543e5af95fc2c134fa44882834ce4fa3591e4f1055f91247838b8505959cc1467170a3a08d82cb6170d458479c438847c764220b2b8797e73039ca57e958fa4ae1e85a049586f3749e374e60949c57e47d0e4242854d3270a432b24cbf87a2df307013e3a713a87e9aca34c851a2e0a090d2d17050f94851636902994492104f3d84c63b2f35a16e52169f4144c876cbce2809ba828979ad0532a2d1e072a8cd63993c23e621030d374f985a7c4360e0e73743df21cb1f43d196ea2d7eff08da7d4e3e9f292a0e0a28b27d192e8494da45cfc53a340e71b484da08b32cfdf29909939846e7e4b4f91689828495f2e5042ca6e524a047b2640f65372a3c2da9c40a250e4844a4a28d12143d1685be4484da13c3fa3d16991398e9328103f9b61642e469fa0e2633f03b8d9b447d17078e82364b9f9b60a39442e524c91e6541d057c9c57f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Offset 80 0x40018020800 0xb0283550535 :=
  check 9 9 18 0x22c11f0f9ca0ef91ec3860e05d42a2c2eace1e08b70cf60689123729161ca8f1b4a709f53a64893b6622643963681a7c8b808132739ab948b076c1c11e73368f6e5879ac2e923398ce1373f27883a6d160cb9191239c0c8b4fc1429dca4fa8ce2073659c4a7091c5c5141e1e6b0f60e20cf03539ec8183f9ee2e8991a8d028d276415fe026d02e585a1c11f0b8bc14ed3fcb38d80af3b45bb4f9039a05018b90b06d3894e40532e507340ace5e9089dc85da1673908195a651742df26b046d02a723e2e45826ea7237c9da871320909462e959f24b4f40e71780a648d4587d59c161e46c4ad3e081949331b72bfd46dd12587872c8cb3137083a2ccb25b2be606085d2c17cca59c0ceb2908fc5e4a41cdd0dd7eca51a42c08b92d94cb037c9da5198903047c0d079ca4a6ebe46ebb64241c85822e8b26e4a4d045c966e8f81946f980847c2c27e938280ff91c2cce9b24c7346c0c11b39c5cda34925039a36361373181bfe522524f09306b479366d98a363a1370343df2e510590890905ba729177c88ba34693988bc1ce542842cce8d24c87c1c49445cfe931bca234a0ef981a2c4148d395170414a24f83a2e3637422e37073e54613f4996ca31cc4ddf29fa0e8b2165381a7ce20967f01f3053892cfe479270310b276a346c9e9f126b30b3858209d43e4fe8f194296dd8ba4245df271278434ca909050a0da51404870f93fa3c3f847d213fc97397ca0e7181a2d32045a363a1ba8b8586ea2c9b4a5ff1b1296e8376531b83a8c396465982964f8ba42dd216b39a9212828cacc6d8e885937237cc3c8e822d1b1d83a46859fe7c83fdca9328c0717c946b68b42cfa0a31b60f1d3fc1bc7128be53601f64af9289290939dc1e833d59c0d02bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Offset 80 0x40018020200 0xb0281550d35 :=
  check 9 10 17 0x1be067913f46ccf90b848c84d9e426d0285afe3a07f6ec3dda82891ccc12f233c8695f85b4092a9b83a141ba51858499644983da170f2fc215069320cc43dc063a22e107a89e63a4ac3c12a02399cd73d81c5d0b9a92e42b750270bf421e9792839b74087a4643dcb414ac965f3ca5e5e21e08592d2487c049683d060a19e671f210d1c9940cb0d1c906621064b8088dc0d028b00c4f34b40c96144ca83a5d7e09ac065f0b0e62052e67a3a0e68109797c2c0e52f94481a5c74f30f0a0c0cd612e798599edd11608320c7447d2e10d1b6969743c9610f418ea8b27d9f0b988374da8b24c8380afdfa08383c6d0308b8384365f4b40ce585a5dc29910b1211236793cff0f1233fa162471b70c0e0a20f0500fe7585a42798283999d024cc3d060809a60a7f3f448dc30707f829210959f84a96cfe4cc8d0570c0c0e587a64f21cdc21027092d2a12f80c3e0b0b4b8296fd39c5c33cd23ac1499019e661ed2afd8b8919fe0a4cc0c4b81cd9e813b52a21f0182c2dbacb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Offset 80 0x240018020008 0xb0281550f35 :=
  check 9 8 17 0x1031704f96e7eed07f448dd6392a05f4fa24e30512e0769b6427369a3204bc85a6ed3e4f205d9acfc9ab3c69be431c18e7b1a67f0590a1eed38838ca43c84fa0c4d58e819ece2699356ec14414e23c84bce6d34f807b38ce67f0563bb6368f0817091a08170b952e6993e12f051038b9fc82b4e4a013d1a713688d20d3e40cd6369902ebe5323e407b819e62e7f4bc22e8d9f9f26ebfd02082cb66a7138482b4c22e719a936349c27b07f3c9ba814a885095389ec8d2362251a8f2044684a9ec8123636ff63a8c12b0d81828e6a8d09f9484a6067b46906067949e48367833a5e3d92b3507f39ca4856ea062e069a7c952fcc48112acf25c26b3195c3c10a8d4083d9e426b0f39a549f67c5dc2fd0710e2992366a12ee1235ca05959f0328c7f20ca48c80e72967a464181946e13b440cfe51a340879aa53177e8fe76b741e652394aaa332126479709da974083b4e27b1a4fd0505bb177e8fe810409ce2e09ac5ce6cf226063f9461033e9a45d2052ee14a8851ba54e2e9f9c246870a0a51137829c3172dc0d3ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Offset 80 0x40018020008 0x2b0281550f35 :=
  check 9 9 17 0x1fa4f21442a348307965a372308cb84f246b3c6581619991cd6737e91add11a07f8ba35fa1fc7081351b2f2ea5d96439330d038bf41fb014866a9927846cd42347933b3c1fa73658f64cb75021c432d32cf25c0f297469b4484f2419a64ba063a256cf0872f93252c9b67a56fd12ecb0853c8794852e698398674b91acb3f59e8170b941ee2e1c4cb06ea3da64d89b659a60a047c84d325c6dda11ed325c0cf34c852e40b2dc2953e40814697cf609b90bb5ba44869c142e8829c4d39c84b3750b1b3851e12e811bb170813d92a1e4954b9a6e17eb1c19e7107b67a3a8120a6eb1d1a0d6d3095829c427cd69e99e69063c14f2a307b4b8f904d51e27359b49f69a664a102102996ecd40813ca140f25336a65a71d09b3693e31d4623c2da7cc718ea338c163628c4a433e6b0f4051a0da9908799cd64a8f2816ec5c1a66d3880d70136b4d3251827cf24bcfd031d0953d84bb949598825d2a7b678254bb3f43c8f23e9769b85fa04ad862ee10710f6e1918db050f2439358282259ea31e5021c4891127f4fa340469c66b05474da1a43db852a04acfe46e143c2431970a46cf40a5c4d6320a49ae1efd0892d8f28d2662e48e0add65c0c48c82b1ce54692a3742db1ce520427d1a99979170816ea546d27c414d633d464c5ba4ac0d961318ca34dd0812361e6ec5c234ba9924207134d452a07f44d45014f84850b3f63c163601b58e7928ea267a349927c9512e32d9e11b030f299266cf8781966b8b8133a4c5d1f9e9ae06679464bcd412b1b25ce7296ea05faff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Offset 80 0x40018020000 0xb0281550f3d :=
  check 9 9 17 0x12b033f9d43f90d769a411d7e9a66b45a64214494fe69a549f3a9071165f05f69a545904abedda413483fa2d332107e90cea3f91a07e9ad3e8d0d383be4f20d33a8fd4f9ad33010cf328cf469293e4dd1bb1b047d2e6afd1177cbec3751e46bfcea091c0e527507e9ae2e4a5ba8e99e8d0d2f92c88d93c24da6f945c85090cccbe45c26e4307094c75ca90b3cdd3e49e0cf9c9a4931d50aff0fd2651a32a3222e4dd2c4de73057ca0e2644cc144cbe5ba1058ecfc544ca4d60b2541c25317476966ebf4464ba23c27a34993f66a498ed9f034582364383845e96656786792cbe8b19e8f1cc19e5d81a0e7f9a619f2545c39a06697c87fa0e6976a4c7c819f17328b68b3ec7f2783f9056791e4dc94dd41cfd819d52a46446e061ac9f1734ced07ec0e521acea23532ff027c16068b9fe8dc8c0b675264eda19fa2668b15c9308ec0cb28d0fb8bbf4bf07049bee7e3ec1d64b039a8ff69be422df22644cbe48d81835c7dfedd017cfe060ed9993c27f399ac0d16cf4f9c427c9a40c76a34e28089509b839e5f20754d92107981a6cd383be44a5ca7ca064cbfdba08d459c446a6c1370799bfc4a422e94c966b193748d3fcf93892a83c0d9e81 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x4001802000000000000000000000000, 0xb028140002000000000000000000000) :=
  (branch 96 (branch 99 (branch 88 block0 (branch 89 block1 (branch 82 (branch 130 block2 (branch 139 block3 block4)) block5))) (branch 100 (branch 90 block6 (branch 82 block7 (branch 110 block8 block9))) (branch 93 (branch 74 block10 block11) (branch 91 (branch 105 block12 (branch 129 block13 block14)) (branch 90 (branch 112 block15 (branch 88 block16 (branch 82 block17 (branch 76 block18 block19)))) (branch 89 block20 (branch 88 (branch 74 block21 block22) (branch 83 (branch 129 block23 (branch 125 block24 block25)) (branch 82 (branch 127 block26 (branch 78 block27 (branch 71 block28 block29))) block30))))))))) (branch 98 (branch 91 (branch 129 block31 block32) (branch 101 block33 (branch 126 block34 (branch 131 (branch 128 block35 (branch 56 block36 block37)) (branch 81 block38 (branch 141 block39 block40)))))) (branch 100 (branch 95 (branch 84 block41 block42) (branch 91 block43 (branch 101 (branch 90 block44 block45) (branch 81 (branch 125 block46 (branch 127 block47 block48)) (branch 126 block49 (branch 131 block50 (branch 76 block51 block52))))))) (branch 90 (branch 95 (branch 91 block53 (branch 116 block54 (branch 81 block55 (branch 131 block56 block57)))) (branch 93 (branch 84 block58 (branch 114 block59 (branch 74 block60 block61))) (branch 101 (branch 129 block62 block63) (branch 91 (branch 129 block64 block65) (branch 116 block66 (branch 81 (branch 131 block67 (branch 125 block68 block69)) (branch 131 (branch 105 block70 block71) (branch 76 (branch 141 block72 block73) (branch 71 block74 block75))))))))) (branch 88 (branch 101 (branch 81 block76 block77) (branch 91 (branch 93 block78 (branch 81 block79 block80)) (branch 116 block81 (branch 131 (branch 84 block82 (branch 112 block83 block84)) (branch 141 (branch 81 block85 (branch 76 block86 block87)) (branch 146 (branch 81 block88 (branch 76 block89 (branch 129 block90 block91))) block92)))))) (branch 84 (branch 95 (branch 91 block93 (branch 81 block94 (branch 76 block95 block96))) (branch 105 (branch 81 block97 block98) (branch 80 block99 (branch 75 block100 (branch 70 block101 block102))))) (branch 82 (branch 80 (branch 99 block103 (branch 93 block104 (branch 75 block105 block106))) (branch 64 (branch 81 block107 (branch 116 block108 block109)) (branch 128 block110 (branch 48 (branch 144 block111 (branch 152 block112 block113)) (branch 144 (branch 40 block114 block115) (branch 152 block116 block117)))))) (branch 80 (branch 95 (branch 78 block118 (branch 66 block119 block120)) (branch 93 (branch 99 block121 (branch 74 block122 block123)) (branch 91 block124 (branch 89 block125 block126)))) (branch 91 (branch 105 block127 block128) (branch 89 block129 (branch 83 (branch 125 block130 block131) block132)))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = true) (h123 : c 123 = false) (h122 : c 122 = true) : Goal 195 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x4001802000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 97 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 122 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h97
    · exact h107
    · exact h108
    · exact h122
  · intro x hx h
    have bits : ∀ i : Fin 195, (0xb028140002000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h85
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121
    · exact h123

end OMA.APpair47b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair47b

def c (i : ℕ) : Bool := (0x8001000c500288004001803030004068004600190208001 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = true ∧ c 123 = false ∧ c 122 = true ∧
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

end Tightpair47b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H4_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair47a.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair47b.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
