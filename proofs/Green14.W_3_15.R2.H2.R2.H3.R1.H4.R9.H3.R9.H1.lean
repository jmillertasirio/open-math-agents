import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 198 positions. The second does so in 195. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair49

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

end OMA.Sharedpair49

open OMA.Sharedpair49

namespace OMA.APpair49a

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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 198 c → Valid 198 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 198)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Clash (0x1810834000000000000000000000000, 0x12428542000000000000000000000000) :=
  check 8 7 15 0x13308f9f60a4ac0c4f89f1034bc14ff43cfa27c46c350f01033db3cc3219cc151610d4fc85f69d103023ce73d8da3e87c24123909ee0687bec1766649a062e66223f033d905253034488f0bb0d0959ac0d0567a2d3ab721a1fd3e1168703dc35f68489098481a0a8945adc40e0a9f4e8919cf0d08b86c850908db9e1a4be128740c24e7681a47054bab4484ad8780d6499b4cf43e7e51c224be1125f67c6c94c3df6734e867819e6d4e95b0944636879cc86a0a87c8c934baac435037da0a0c71b40c409124ec153e21a25e1282a74b95583ed2247c8c4891648df68489124721416067b13e5693d7da256eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x1880834000000000000000000000000, 0x12438542000000000000000000000000) :=
  check 8 8 13 0x33e66fd43443cfd99a7448e1e07344ccc9345adc116b74e93e0a2c7da70d0de08b3ab4e1a7e9e41b62224e1a874bab486825491929013ec8d3eb106d87a1a6784363ed30999e67a90c3d2e2c488b3c19e7f58a7c09f90c6dfa1bc758787ed0622973e886b4c99887cccea6984363ed343cde4f92697090cce3624e1a80b3d16a919e24639cc4918e6cf54839a1d3a12347a74ad5b814c7328c3c3f4a64ec9528a048d088a2480cbcd675040c85fa808950954091b2386b3c06b2b4b7239f839c344ed02fd8da1d2eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x81800834000000000000000000000000, 0x124b8542000000000000000000000000) :=
  check 7 7 14 0x20c58a3ca9019e7d58aa49d918b12a506152830b12a653234f9fcab0cf044b3d0eb72b53a5485b92f3599e9d559cc1fab94e9255496215b092d56f0306f5487d12344c149292382892c14f69d21447aa45692991ac53e44410a9d35827d131b444a9a09f44451f3d8414d65b91c941b55247d1b4ac2556d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x401800834000000000000000000000000, 0x924b8542000000000000000000000000) :=
  check 9 8 15 0xad91a7c48cfe1a64f8f72143d569d056c8cf62241ee23234fabc3d9034f89f578246d34f9fc7b56843cd72312f959cc13b97bde42d355a5c3e818523218ce3c9f55a0fa9713e07d4f9fe46b10eb0fe49a3e973eab5a60f67d1233ea7c0614b9f53ead578959cc40a5c254fd34b4c13e8123cab34abc1d6813badcad09594d2e5352369a1e06b40a8eeb093a467b40aac47d2e91a7d5e21e3fc8c978f63f47f4fa5c57926eb569f53b2507d8180b67e9852e7b1fa9f24d3a3ac448ee5cc0d6e07d44a7c3d834d129f3acfa9d12608fb4cf6499f65e0fd3ec953e975682634781a7d5e8b1562543dcda87aac81add3a57881a7c1a72b3684f4fad326f034fab4af03db4e3e49e5e0d38fd5c1b41f4daad2e5a72f95a1eab4b843d3ab77583fa7c26a7f939035b9569d2c59f0903d48991ac55e7b867a467d20675adc19f27399eeab4a95a1ee870479163993caeb7044c9ce620434a255e679eeab4e8434de3a9facf09a7eaac106f743875a4e7d11e458e68110648dd6876781cd9f2755cbd2eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x10001800834000000000000000000000000, 0x4924b8542000000000000000000000000) :=
  check 9 7 15 0x5897da72f7da4c56adc0fa774a81ef2f2c67a955a92669aac4f95607f49ac449ab4ab6981169f3ec8418d1e4693eb13dd5e7b043a7d5a5581fdf69f0589fd3ead2e4ab69835962b7103276fb908699f5629f5782352ab712aab2b56a890874f827d63256981f5a69f488fb08f69aac40cd658a7d521129f10d3da44a089f7dc8427d5246890aac8d2a44855648a7cfab15782c522af2541626357aac875ac8c4841097b9ce5ead2e4f648d264bd230db1b0e6f708d91a5e20c97a2d2321a958d897a0deeb5438819ac0d6b9494ad3e92a1532f2561251172874f93d3dc69cec2d5ee5492a7524c6c92a871a63dc54d04fa92945848359cd235acbc8488fcbd213dd5a1ee734a9ec1acfa1213eab48921da64aa7d5697126818212b9369f43ea55560f755833ac61a9527a868fa0a26d087369f50d97a5d6a037bde867d9cc25d6a7dc8c123214fc0c10d4aa2d099fa4d52cf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x1800834000000000000000000000000, 0x104924b8542000000000000000000000000) :=
  check 8 7 16 0xef091f60ee9545c0c13afd4ba12ab27cb103ecb41027d4b91e4593efd8d8999bc9f24a932c6120fb90a7e06a90695495a5885aa744e86b0d6af5aa3c935b88f24c97254b10494c68f579521e52e7d021562631ad1e2b52eb55589f13a1631b10e9796283298b13bc94f50b18784f89f5495e55d3e5a19f1b07f4fac64a12d4f9571b7a9f42ac874b93a21f4f1de4a7aad6027d82359e951621f642af08d4e8c613afb3d92a162af41adc1377dabca93584bae52a9283ec9415b1f92b4c7d895c94faaf58a7e0613e4eae4ad1014e96215e910ee4f95e9d2a40f2a94bcbc4991a15e7548ac4a64a92f0ab4b9e446984b156c9449d3e2c411a534eccc40d3a9f3f841a74911224e9ec9f57bec11b5893a7f4790e5581c5ea56cfc255022550e0b98d9ac872751acf1024aaad2e09d559ac20556b157ad61b23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x1080834001000000000000000000000, 0x12c28542000000000000000000000000) :=
  check 9 8 17 0x3aa5c24e1a7eb3cf30f026cfd9ecacf2eb21a2771f11f138a848a4e0e27b077584563f0d12990923074bb4c1ce1e26b0f077839fa569d72912a7512b4a92b879facf498589fd134f8d321e43d2a2530f8999f2b03c923293b92b214bccc808da0c70f44dd64059e0ead31fc0b194cacf58783f9ccd3838485fb294d602eb10f3c839c3d2a41d0f58b3d361b4237338388dc1d9eb116280b4d134f82672f90a1f0720e89a1f3b0399e5d611196c1d1399ca44ab3c1744ce0e8fbf6428999e8108f93383a26809a65390a7c0e6126227ecf4ba4441ccce26da7074a9d52e7d1212e8f224e260ad89a7c87a2729113879a688a36638a90f0714f8de5d254878433783ec853e15b1349ca4218435a71f2270f37926754b847e262b5270f1213e93a89c048a8830638fa049390bf5d613f1b090c36367343c1d49d0fafd4b93f330fd3883bc352a9367a2c75886c4d1646ceb2367598c8b33d0219e672563ace66787ac8c87baccf31c6d6243c339172119e9512b478fa45c4c06f45cae26399d408f1f66639bf6420e30d89a052e04b99c12f113e9d67a7e9740ff219fe460fe738383ea3dd6b14dad43fe5a0eb3d3d61a1e55a0f28f25a4ea220792c6374d8682c4c68f274be7f023cf23ad361a0c68f24cbed39184a9d48884ed36367f0a639926254933a8889cc23e9b1b1267931c3c44e0223c24e9a3a9e449922b12561ad33687ec3cd313e10d38a3c8b898933c8489b5634d0fd488e22752a3c963298a83cc3c8987987ca42267e93e523ca04878713ca4c8689326c733c83ecf434e570d4a9d52e4cc91a669710248cf24a962136810d2b139848c85fb1b10220499a2c9d07337a5c12f9594d1639a4cf2116399d4434e6934a87d2049558c3d9ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x81000834001000000000000000000000, 0x12ca8542000000000000000000000000) :=
  check 9 8 18 0x6b25af70d28f25407d3cc6cd29b246236735890f0b19e93a09192d4e36735383f9a41fc879ce4ab1058c6ce6a74db3c1257da04d60f7409f4ee21ecf41c0cf7da4a7348e1e7734d2a41839b3c1631b33ad4d34d8879accf3dc33e4a899f41626799e3644deeb547aac31906107295886d0c641beda69f14e3f856c3d09518899bc1ee774a8f747aac7f0479a4c60c69123c952c4e6a727c4f51e0fe7553823d57315aa8cda27c0b59195cfe4fa8e0e08f7b8fe6304dc24b13f91b3dd1ea367cac18e1e22af7488a0c4d1e4193602ed062a8f6986333c494e69199e9d0368fa579e9fa67a3c1be0e67a6d02518236d3839366723c1f53a5f0fd3c90a40b3c136833984d9bc8f69836ad5472f5585396a1bd233d06d1e49153a0f2d11e4d837a549b559f562018cfa53c8c3ea0ca33fc6c23e6d3ea2a7db4d3f211224e90929d3e0ad84a8cb109b254ea58a9c15aa3848b153a7e462129f03498d224a8634fa9cb53684aad4256b1969fa16295cb52a4ea9d9f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x10001000834001000000000000000000000, 0x92ca8542000000000000000000000000) :=
  check 9 7 15 0x23d4613f359d52e45828d2f412c44b8a356cbc2aa13238787305897e5ed31fc14658cccff230d228dfa56c55f60673a8fe910914b92a2573b87825e5f33699bc0ad9dcfe6643d461472f69bec27e6b1472d146ad97c260e930699f6464b81f64258c8c2527d2464289a5e062367f06348926d3093868fa488a346d0336c8c699217e9622e95b157d8a306f35946910af488da7f04a6668190cfe18c4842c4ca5f31a455e05d1f94d2e7d83a7c27b090a32c61efb3687d97c43cd32fa8c6f3a80d26d4fbed060f77a9bd09109349b51e20e4252e772121f67741cd26d0973a883bdcdf2d041dee777d92e13f839ee7723d6b0d4a88f0734a93e6d26c1bdee87891abd364fc1c242af83a1e7b83babcea1d46988da1eb5959742bceb2d9788494135ccc41cbb1334d3e973eaac25642256067b8122751f67a6b25a868338e30f07355c1cfa951fa2460ea3091968fb3ea1af7a091b21b2301ae1f3f9e90786a069509ec3e56434fd81a8c11e45c6e1a8abdcd20e6999f50921f2b07d3982ea2c957d9ef3f20f2d051bdd170d0f74b8730ee399f4fb4a91eab1f68790f51a4e5e126fb049a2df72f40c7d87f489172104ace28b81a8d3e0fe1cc9e9761e7d21e1ccfa0e6f7107338e67d5589b53a54a327c212539d65a12b3aa9c9f36839c3c32a9c20e6381abc81a7c20f035799cfa9123d62cf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x2000001000834001000000000000000000000, 0x10092ca8542000000000000000000000000) :=
  check 9 8 17 0x1d41dd2e1fd47073ac25e1a568770f2971fd3b0f10d51848a5d1f0779aa8c3a9274a92d0eb0d2b546589fe0e0953bd2c86ac4ad09d97a5c5692f1d61aa38784ae4a9d0d395ab5d70904267e6d10a9d2f8436123c9dd460da4e95a51914086498690ab13fbec87831a3c2fbec12b289a4f23ac3d4669a9c2128f24e561627711384a3c07784a4ca621484a3d6aa31094d87d47abc5aa124acfa1dc1e477518fa6b13a35a4e5e97878255470f084a8d265f10f4ae8221e5f1dd2b97a5c3591f4d8774babe0e024e1a79979dc3babdf6ab04eabcfe1566b4b851c24254ff074984250aa30959fd469b0a74e93681084a161eab2b88a8af1fcb586cf424dd695109958952129323e1aa334886824cd30d3ccf42d61b2106b4b9269505a9fc49893539e61aa30794d86912a933f83e9e52157884cb41fd264ac3547070793e93a2761280bac86a424abee8214c4d87d5590227526771f60813ea44ab3b8494a6774b8434dabc0f30d84a56079879ac938391ea3146212774b9094d84bc3d0203bc54db094050f49bae5e0fa0ca7d3b89ebed0f53a44ab0a7212851e47f35a8c1f6028f02061aa71f4c65184094c0fe5d579f60e26a7d75a6d62cf040a9e1a0ad519a64bcad0d84835a048525277091518a34292e10a630d6b13fc240c71b0cf42a4ab19aa421ac1ac5d90ca5134b92918c3188548ac433c219fd632b44c091318833da0c855e7d8393305698d0a0fe67c348510aad84a8c10b250daa7288fa494a70da7d3180fe812ec9442848abe4a7d29d9eb181833d630d2744d63609167c6e4224b0946c436061a49124a7d8db3d627f1061570d8490a56a8c7a84ecd5021f5222429d3f8409742c4a67f1226b67abdf69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x1000834001000000000000000000000, 0x2010092ca8542000000000000000000000000) :=
  check 7 9 13 0x49526999474126651892a75272f00fb334dc94e624546b13f48d851c7e128a84953a93162a38792147dfaeb2128a89f9f458c3e4a3883cc6c246372143dfafb0ab24d2a518a34f84d1221cd33929f4a35883e8954993e7f10958abc13e5d3fa8e5615e999bc9113d8da66fb90c1c254ae1fb21409463ec3f4e2a32747d4f8a69f4244fa96a7ca32556303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x2010008b4000000000000000000000000, 0x12c28542001000000000000000000000) :=
  check 9 8 17 0x86836cfcf641ad4112810b98382e9dd6a9295e42102b54960a4a9050ef09254414ee0d26d4aad4fb3d87dca41ee52950ca0ee5b3d9030545a744a8959187f4851f07f288fb2508fcb64afd82a7c4087ea04f21ec730f6065a5c7dfa879028b8287b22c3dcad2a1cc1ec34a7487a060a88a2c912c48d03dcad1639a556aa71210ee4ac14f613b2127f234441253b9853a4a83fcac7ec7cfb054f875244494a68107d0fd8fa052b0fd459b60a11f369052a7b2568d53894c84f70892868b20e3e86c1425440a2c9d909ee038a2e3e22d3a3b902533d47ba8e8fcae0a7b02ca4b294352a8d5aa5c3686d349234ad2a25a869ac8fbfc95a5409138cacf594a2d1a21488a2c0a73fcc7234a6364e9168d5a93e1231142420e122569153cb50d414429129f58a8c1bcf27e91a49408e85318f67d21e8d589ee414829ecf72352e1232ec84f70f7054e8a70839f6fd9086729241e4a7aa448958ca413b0d90810a6346a4563230112fd22ad52e16a539cc449254b9ed3b054090d0f54883ed12fd9091f43d47290f74894e225471123e12d519fa751bc691ed124094e1027b2240f67d3f502a728d6b05458912244d636fb275250654e91a08394a351644a8c3ecba1fe1a0fb91a22929fc1026b18e4a913eac423eb93e8fd1fa14cfa8b448fd06190a520f67d7ec94a3034c94ff094ec153eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x201000834080000000000000000000000, 0x12c285c2001000000000000000000000) :=
  check 8 9 14 0x3ba6c26d029d09b40a9c26db2579d42529d7d83da750d5a94e29c53a74af4fc841293fbeca74e8494fe9d18c24a7b4eca56a951f60a79f93d1f08d10d3ba567e849fd6a092cb61a469dc40a6c3ecba86a7d5eb1056bed3e15e7b27d2215aa727e264352a1f70d23446caf4684d92b3f2be1ab558c4413190ab4959283cab49b2554e1e5b22632514f13136952c4f55abfc22d5e2b44490d7dabca790a264a87da0e918244da34ce4854acd47944c1f6539e43ecba9591c353ae10b54d92a1318496a7f07f75a2c890895a9168129d3a2d45aa6c891369517232829cda795691201de53235aa055e12b2524b2344dfe2d44966f310af30c8e3e9d3d90910d4a912b55881b4fe4094e4584ac245ca2c6112393a9cf644a742b5022053a44abd3f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x281000834000000000000000000000000, 0x12c285c2081000000000000000000000) :=
  check 8 7 15 0x1fd029d929ec2444b4fa569fe4644ac458848505929dc7f3d912b5212929fa3f84ec9442c4c47cfa84c15a66c848e4a7ec157224b2958a7c568ad047e932d5c95a51918829b4369054f89f568969b563238491211a6d0f58d93b230773a91a4ea256aa304eab50227c13a9f289fca3918912349f0209c546222d94895a4f92a5a98c1a418e5a8d2554675038c8d2a1fa812b53b053688d254828ad24325408814f92a7ea741ee9d40891937254aad4f6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x201000834000000000000000000000000, 0x92c285c2081000000000000000000000) :=
  check 9 9 16 0x1095896a7f07f92813b0936c155a21b090954e8869547d274b98fc15215aa5c11a12b2582a5c5f8f882a74b5234b11c224a9d2b60a909628103691a97274824da54fea709d7d89d5a8a3a5c8926e0a0ae551099691a425255ca45620fea709241d3a41d0186c84244fa469251253ea6c9096a3fa9cc6b101853aeb928289fd4e0e32903ec96529d2256b0540abc20e41e261ed62af25cfa2241f5224955a53c8410794abcb93594e51c4ca212144cdc44cfd0715e83c4cc63ec08b7ecae9f2129c4b91625d725794f131f62254657ac68e07f3da7427642b92bc22516a313a212a357913569eb2911a0fafb4364228e2711090a75115c94e57a260446568996a2c86bed474770857ac493a269d1720da8128d5a2044a8db0915a8b0fe36a9d134ecc447c2b4c74f0d35695e7d45a2447dfa23f214e88947d133f57207f84a4b2d04866e6b9284864b378f9f55a9700932b47ca635ab414e56b94b9123f44b9f42567d4b87d3f512b90e1097299f656989eaad45822c1fd02ad98a74d353d1e0a214912bc124fa2754e56ca46993a07f92a75729510a212634a65a1224498d7207f31a148d0ee910ad429062529d28c249389d2448d22652fb57a8c8487f6993507d35cb55e0fb2529ca687d48abe7e0ba56b4c911f42e8929fc913eabe520db091f44b6120fa569464a8522486a4a3ea44212ad42912a3212868429fc3f92242c94faaf31ac4092b14a889519b20fe7d5782755a579f41f56209d3f9f55b091b24943fab53aa794c16469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x4001000834000080000000000000000000, 0x212c28542001000000000000000000000) :=
  check 8 7 16 0x1ed6e8b037ae52e4e9465783691eb9414af45905040c8d2245b4d4e84cf4247094a8a35888d5786d222912121c28b4e91a8f0de955c81173d36a2ad353cac82884915459c5461a67b0da0ab331b5c282a2c3886f25ae130a352e4088b103254255e10f0929c0f68b3093340b85054eab40779fa5e66579462747ea5c1fcc6a312e0915798e4608d3098d472d13a2b52e2754693928282912b546631465795a4eb8613070ad8d849cfd3a0fe13c7f4398c3fa75135190707b4091a3f835995223f2ac46b3c2748d9fc055e10e8b0518da8c087539b43bac67ed30ab33c76af888930ad4ec1c7b33c1269d3d8b967a2caf28dc2fb16e226ad29d1624c2364b131072564ab94b8516831f09192ac41fd3a0fe634a81b52a489fd6213b1522b130694e9232343a9da6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x1000001000834000080000000000000000000, 0x4212c28542001000000000000000000000) :=
  check 8 9 17 0x1655a0cb4129d22055a5e8e7d0a6ced2e459473344bf40ee973e90a1a71f246b72e5134e834e369d23eb71112671b4bae5fae74142471b5687d4e84b6233317c246433ea5492a741c2611266692813b4191a4a4308699c4c1acaa8293a933eab4224da2e8ab4a83f55643ccc21c4c933e93ab94b9133f44a90a4ec954644c28f138885597c1265217e826b1fe467d08555891215461f6272557c1c0a7918a0c8c836c9467f8d8911fa445624891f569f43e843aad3a48c95a6ff044c6d5a1c21c3075b95b330ee9346c834e89fb840593ec455ad94593d0919ebfd2f06d44a2c15a897092248ce15ca754621c4489ecfcfa97ac41ed1622d3b44ab44883ec44fe0f69d13a449fd5aff6981fcfb350d7134049fa4f1506b144fd245122c49fc4c7f162830fed33ec4483b8410b152e87ec449d41b3d5efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x1000834000080000000000000000000, 0x1004212c28542001000000000000000000000) :=
  check 9 10 17 0x9584a0ab71f42549d3590e1092da76460e29fccd7249a5c236913e8244d69d13b09031994fe46c318d667ac52f489f646af03bca53a02e4e3579198c496529d84a8c2553a0955b9729d0849b636252ab4ea8c9e9151232f4e81aca691215621fc8d91b35a750151abe4604eca60f1b495c21a691146225a6930368891ed22b1699f46995e51a3622fb1620d34ea9c8fac60205343a5e0ee709d8a8999269788815a8551a4ca79186d27ead0de910b92ad2e5195e45a25fa1fa1f5169d15e459462547e9f52f250ad368954b8d32bc9d28e524be2b098285cccd2313324e2205343ccc93237055c82551399c455691a5cd904893a772564a13a9504a98e46b92c412e713f90a43ab4cf84a8c0cf489f5620c705067c944a463929fcfa84ac6460fb25898429dc9189d2b50a48c2546af8383f894c8d1b1561b50e3b94b3fc1e12a37f81b5a68725489806f2dcce27073f52e69ab4133899250a67d43c1d2eb92c5cf2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x4001000834000004000000000000000000, 0x212c28542001080000000000000000000) :=
  check 9 7 17 0x5acbe6305174e104b922a708bafad67f110b53192657467a46b582c3c9899e2ac28cb599b3e22f70898756999e494449d538670971cd9f1b2756ae71468482ec4d2324d6e266970e14ebed095587da4d622349ca0413a8734889a1d627391a6d5a9044b8a3a5c1450e3da9c939789734cde22c48d2eb528c4246f978a334e46a71461752eab2c51e0a3979625108f4e94e246a722ccf51a4e1e07b5395731146cf7b81cd0e3199eb521e19f1b5a8734b891a5e5125da6a773887867c15164554658ae425cde99825e4709879eeab037a5d0e09747d1d560971fe4651879ee274898e69773ad4832b24e097147235596f092c4266b74ea2c28e0a1569728e46b58789722c97841b3cab99ad420ca333d6b057b85aaac212ab51a7f2345470855c456acf7d9dc28e4a0fe51946462ad2e22c1d5463993a45a9d9e2dc4b867c6ce6319260eb23091964ea9769a9c25c7f918e6b573a6c24ae75893323ed35596e0ab4bcbc7f10f5596e43ccc0b16992e752de8292c7c43c794b93a1fd6ee184833923519a693049c8cfeb70e16787751aacb17d8ab092934e74b8ff231ce67a0a7306955a8d6b07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x4001000834000000200000000000000000, 0x212c28542001084000000000000000000) :=
  check 8 7 15 0x8d69a1c69ab4b92d4b70c6226875381c50ea7569ec0aa3dd150e1cc0de8fd14b2870de933a83da1dee17c126ad3a820ad50f1346a5ccf05ca3d3a5795a0814e95ea70b757a4eb59886c96b2f24d2e113569732f16ab716a4eb3e1e34c4c54e4ba1c5c851a756acf7bc140f623d6e51d353a07b97a349d5386d1ec29d029d28c3646c9ee5e1ec8d49a5d5a27446ab41a4dab74bc07953a8d1a2e45d4eb3e1e14e4fc89cbd3a579ec0bb214eb3df6e11132e8d319e7921c8fa4444d0e679a69d53870c4c46c1b6371f1bc47cea70c3e26970f20eb1f0bea789b4d5a0a743c6c0a7679ad158d9cc10f1b5393a2042791e7523e874bc4d6ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x4001000834000000000000000000000000, 0x212c28542001084200000000000000000) :=
  check 9 10 17 0x25c03a90cd73f4bad42d4cf9588a99f2b055a5ca397ccdc2162937384eaacb1079569220433ca4d3a578b12450130c942b41e526ab9795e0eab913aab5188f24c9158c245693619e752ad2e5895e234b180946b591c3c578e7698a30e14baaccf0ab4b9a66f9984991ab1093588b748d5e910872acf22ad266786c9e60a9d0754d8e7568699ec5ca1d3a246af15eb128c874898415a934b9a634d5e6f928b71332ea744bab4558559e4b10fe56a8d2612d579ecc22bd9e156970aba5c3ccf99c8e1225c6796e439567304eadcfe11ae72ad2e57c8c43a8d6b0720e1468725e6649d2f051c1d0e4bccd6a678ad0ab51a760af709d5b9622c48489321cf32f5183da449d57834d5a932345187b5796a5ba46220875195ead06b0f2b71bd5e910ce48d6e4982adb32748d5e56a75c2fb047cf67e1212469b3d2b5a611a630975593d194ad3dad5015784baac0eeab2dd3a4bc94af0c62accf4b95ea71212c56e33d5e558ab4bad61e2b410e7f4e92f252bcb583818d22a724c1dd6e5395a9d0b74893aaf7d84dac433e0e5690713695c3c26cb6af34a747b891a3d5e6c92e19e5bcc434e5ef71393693995a4a1b55b134ea9c15f2b5390f20c257394954e10f2be7b3156c4d3a25f313d4f747ad60a097d253aab2dc123075795656c9410f358ee0ff0721e775bd341573f90ab53a07941a4420d232e95a9d57bec33e660ab4bcbe46087ab4e69d29a9789891bd4ad15a1ee46af7da9dc207f69ab4b111b33ce6049c3e568d84dc9646794b92f12f89cc43aa5c0fead244ea43c8da6a70569453a19e9d0da1d487919fd4e47839a1c4e67b134bad5ce81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x1000001000834000004000000000000000000, 0x4212c28542001080000000000000000000) :=
  check 9 9 15 0xfb1059ca9cb72d42d672b108b448b58297421442bed565b96212ee71fe20f230e6e74ba041cd9e21cab4bae4b15a9160b95a9c2ab29c25d4e5a9ec173115ab9c3fda65aac4db3d069c8c7b246205ce9753839bdc2572f39a470f25e22679a0889c94f7070a0bfd05838da25625f2b7bc152ed35583ae0a24e0e1fe9b48b4c8558873cd422e227b0fb3fc8c3dd0e12387cbd5644cf6205ce9707b919132227373828ac47b21d361ff1348c829fe7355c1d6a7d0d320e82a26222f712f88a47073ea5ca35596e01267f3ec1e4ad358888c141edb2ff53cb425f2583a2612f4187844e0f257f887b8446cce1dd46ff0e1879eecf7d88b10545a1cfb0f216516495f6935c80772bc8cfe3d90c7fc4c1fe0e3ba4c67893126e133e1e82a2d6e2464d433cceab8787bcae0b3919e19f0f28dfe7d851c3e0b2553844d0f9188107d91c1e6a2248182ce439c7b8a9025c83d944810f6b94560a5d0b24782a6cf8d9cd130eea31edfe10f073fc8aa0f1373c956a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x1000834000004000000000000000000, 0x1004212c28542001080000000000000000000) :=
  check 9 9 17 0x19f2575c14ff1258481fccf92bae0a970973ea1c10f92c14e739811f0511f0f929f4d29325a3682ca743fa2d26a30a0c3cf74b907699050f66d4b43684bbde0ad3043cff3b90b3d2ea8c3d86d3c8510f27b4b90e9d848399dccf10791b4c43e4688a0a41cf70839cc8667c3e5e24f073dcf6973eaac8487d4d86f1253fb9c216121bc39cde1ce853e9fe0e932ada6b125e1bc932acda3dcff3d80db0f919d44151e20b1527a46c8e1e93093369292524a5168d98d1a2341e61e637fb3d4623c919570522af739da6123899ec3d92f8286f1ce1e1b2d37baac37b3c1168f3e8e6e74b825f133d84165f131030f5599f390f6157053fce610f231167b146cf34c953aa71ce0d3351b339828519ce772147f1ee2acff848fe7b07b1cd2e82a0421d3643cf728c51b3d56690849eccf21d2e0d28521c731073fe12415ee7755ae48d8ff848e61fd0946d366790f55ac43982c5570f39e2291873c5446d5625c2baacb121e1225c2ad2f0910f1b5cc44ba1134b94651067a2d4e21f093dd56690ab8d9d6b1829b67a058a6e1e8383da5c4bc6c8b8888709787aac83bfe125d01ce1f1b22d099490719f0f88cd43ae4606f4b9d6e7246ab06f55916cf87867c3dfe39d2321c43e469b1cc25cde7f99eab83c945592e43ceb84825c8625d4f3d8983f916cf136eb3190710787aacff39c14fa1fe5b1121cc7f25dce0e6ff4387f0fea325d9f1b07f29dce8b3dd1a073948a308f899ee0b39081948e78a93b43c50e5e7f9cd1328e0a5d0812ae46518eb10f40b9cff102ab398758a367974d24241fce7073fc2125d479ff133dc953ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x1000834000000000000000000000000, 0x4212c28542001084000000000000000000) :=
  check 8 7 15 0x1cd4e15e7d5696a2b5d705384fb0f64445681ed4e9d0faad2d60af73ae5e87044c45fa21f054e92f5391307da086f7da241edf6e108175c155a9307b15e897e8da56892cbc578479cc87a4d3aeb8282e92f3695a23f4324d1344c3c43d3afb70adc5386f0fd75a6ca31117da4485578915c83da04106f74b9466d09153bf56a22afb09348c3c2049387b8423d6a46c50cf6b928dd687c153acf1132262060329226e14e846dfa89a1e9d53825e233309da5d02489131b08799c0453c3c22b2918ca787c4d6ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x1000a14005000000000000000000000, 0x12428562000000000000000000000000) :=
  check 8 7 14 0x22d4e22d464dc5c0d67d040cf23ec84d66f4b84b9f41dd1e092cbe668fc852e6f4dbfc4260e7d8a7919238b80f5424b275888af8bc1c2be2eeb97845cbf09092c8e12eb3ed46930ea117374d823c8b86a9c0a7869d51697898839eb291172ec5426d2e45c341bca74d93a45a045385b3ad36459d4f249b9c3e845c34fb6c95e45418cfaff1161fe973e8da21b1b409764246c3eca68da149710a22273214b68f22297a2e260fb289cdee02fc5cc68524c8f1dd469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x1800a14004000000000000000000000, 0x12428562001000000000000000000000) :=
  check 9 9 17 0x930889b516712142760a42a041f50ab10f61f60a4165e2c47d91e8b1fe228d82a96c2c622fb07d58c6c7b162850fb2a8fa82a748686cc5cba7b91782a2e9a8901f60a86a764e05b449747b0b61f6363dac4fe7bc8c0588c4a6634487b0fb32ac5261b31145ce70f6378613e8ba8945a9416d3a05b4793b2322c9336845d1a7f0889b4d94f81b61b1373a2c9352a9c6c84354e84bd477478f7125425629f429260796ca9497bac9f07ba7cf605d90842a7e27414482ea26893dd4b110529d66d05793a4e5e3d53e084a3e8e7ba3e5b3dc15160ee05f2dc1516539b249d64225fe869ee550777f9ee1bc11f3dc8517199dc3acb293829f53aab0f64991145d3e21a3db9c633c814a8d226229f10d9294ee745e260ce29d029302947d4793b25919ec0f69392a2e84a7e0aaf03fc94a78188f9b249957250b155a9e1a2128f9ee0ff25919ec1ecde53a4c0fa5d28a124ac909632522d0931a7c3663e05d448c2528fb4190892a131f045b665ea727e2629dee0a7369d48558aae22052c8e4a369253b95e7b07d9d83f4fb251b4a705f3689f9d65919a2e5e274f6225629304263e7724e86294309dd093d836c256203ca9d09369d6f50da0e6332c9629397aac3f8a523e47d5e3f897bf5267d92855a5e7d84a7e0a4cc234ba3cc944f92120725424c658c6c364fa44e4a84892a124d364fe8f9ec243419d9258da0a84890a5a6f03ec84f642a472506da1c263eab7f9111170d0f624a7b22e1a819e499a3e4cd258da564951f3d84963f0d45c4c2568dca4496770d31ac5ce97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x1000a14004080000000000000000000, 0x12c28562001000000000000000000000) :=
  check 9 9 16 0x4b4157334b852d1ca37ec447e8579f6130506d58857c5458a9546fb22a1c4858489725ea782bdc89b9c8983e845a247d99a4b1311614a9b22cfa44d12fb88a0a17c0f6973ec94a3013a7d4497e3e28df6d97fc84234af92844a2c15689999b4af0f622d12550f6495464955e45a9408b979c67e0e28998d1244c36ac4a30a32f52bec518897d94e4581bc25e5a8b999c556f78884be56f78288f96c22ce246c9445a9c6d10236ac5cf0d1256c83ba748abee42112852bc156534298c4490d10a892994a73a2e2608b97c4e0a030a6cfaa5224408da85588429164997c2f9dc7f11145926429b408b899fa5310d8abee8a0716cbfc8b43662890434fb31a34e20589966e0ae9338becfea551c5c7d85f919257f89b2048922e2e09dc44ff3ec94ba51c1ed0aff424a704290ca792b9c4285b3eca64951f3f517178982764a8492757112494a74e96c47d4a9b07116cfe448fa0fe7326d5f1b22c47cfa1fa3f53a7d2964a111369c6127b828a708b53c14869f7113fdee1ec73c6c52a9d2522e1ee4a84a1492a5d6303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x1000a14004000000000000000000000, 0x12c28562001080000000000000000000) :=
  check 9 8 17 0x7d90755a74930fb9ba6ca70ee3f8eb4d94e2bc9d2c5270501f4deaf1073ba3eab4e8214d6af29d2639c1fcafa4bad074dbf445dce0739e6630745cfb9295e06191a2f0739cbe20a972bc10922aac7b8395ea3388a71ef051135594e4550757c5c0ff174d92646c2629197cd68f24c45e2a9b5393ae740c3447cf736626146937d849bae0a03edb27b3acbc5384b913456c94a044d15b3337baac1464bd4eab7bc1426c799792f0364cf4592c7c294eaa789b9e1a12f73a941f6673191301e5faa527cbdcea70a72f85319c44b654a27e98b665e17d1f1b249cbdd6ab03bbae3e5287ea4c14ad95591a1272f126fd75c7cbe14afb0710e2fd424fb235d652a4cfea38ba2c46e1212d91891bd53182a2709274f6589ce10735847dff213d91a7386f06f39cf24295563251053da5658c24ee037c960a93458ff082a76423ed027b22c1bcee45b9c25c9a06f7f8ce9741c7b9290d40ac53608f99d16294df170b18fa4c45cde4580de3fcad2e6d58a26e753846c5c29e46263058b91373a055f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x1000a14000200000000000000000000, 0x12428562004000000000000000000000) :=
  check 9 8 16 0x44c4443896ae42826196a74141a79d65ab192812f1f23d7257a461323044c4556f73ec11f55abc498af55ae60e4544d60b0758c5c1eeab24d12157133ed4a0f755a241566d5ca961a29c21b2f4392f0b944a3d56f7126eb82852a1c5387755c7c4554e365560b932bed262ac22556eb2963e5f11a22a449a452834a7526eb5c9fe2e8b12d041cee75a092d24b0d3498e2e22c4b60f233fcf624b0d22cfb0eb11242cbcbe1e4ff174980ff2b31c5d4e07135a247909d8380d74b48e5b077fa1a7721a36c2486897a3dee75877082a263e5f8ba2d56950d21117b9b5167f87113b7ec7c3491f12d7e91f88a62693684cd16fd42c4e2e0778b9152a0fd30a1c8f8fd0538b8fd459a4851ee26892553a0a5959127104ea262e84a0c294896c852a4e5e0a67f0852fa4c46d3a0be931fc8344c54235260e32910638c54fea58bbed5e1b43ecda910fb8b85311b0d2fb299b54a8310521a1a60b1106d31aae26015cd317a69b53d12146e230d7da25629f01a65a8f034a151eab839d64f883847c1e572d1740ab47ccc55c7e0f0d84895c4d4e3dd073ec295f64594f0d1072d9368f04ae132f83a4d1f095a1c368369a50a8f298a545aac25e124581954a8b7b887106a57da7e22111214933682acbf079690708783b646cc561b2f0e20ab2fc1e5a0ab2fc1e1b1f053429161f6a51f66d418ee9f8b85893f3d083cb48a7dc5dfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x1000a14000000800000000000000000, 0x12428562004200000000000000000000) :=
  check 9 8 16 0x92c8cf6770f61bd2a77b9c1073ea55ce45a94212b9779024341364a6f1252d8697f8369a60a7d4a806d88c4d3e83cac1fa889f5123fe4a3ae12ef428810ff0424da7b96c1cee6ca541de22254f73e83654a6b2164a2548584bbd2e0a57792b89c94286893790a0ba3ea2482a26a520a9092125ea51b6560dab922626577790d4842961b3344def1145aac8492144c918919e9059580913ad3b053dc8cef252230977abc12b97a550e22c86b651155817cdb112228b2ad3e0a555a2dee12b4fa941572d89bf424cab25cda03ecad169f24c97895cd516ab52c448084fcacab82843c3410e919e8878094af52be3621c9f02da7d221fc6b5290cab88c8dde097bd4d69709595895bbe2280c8c09f929172b86c4c7a92f0914bbf5137792a02e4da8d295df4d1234e9228786c6dcea70439565386a124f62610ea724229cf577c05098d816e4a872bc2165a24a77849ea0694a9ee1dd0f2d086af3d4faab8383c83bb660f212370912e3d4855586d4f849643073b9f5fe12eff07aa1e1aa712a26e4286a5626ca518c873ec1dce14f23504428fa20e779f46d5587122e1a1bc8486d77a4c1a50aab35cbc3fd2227c838136979dbfe4a5d3ec840b709429220ef97aacde1df230711dc6d55c1ca53e83d5ce4d1b54e87043a444b9f4854267a25b230de0e74b9bd4b0d9584acde970909bcba84aae0f130de295160867d29422cd23d54a25f073d4fb331df0955bde22a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x41000a14000000000000000000000000, 0x12428562004200800000000000000000) :=
  check 8 9 15 0x27c24e5e8b369c47d83be367d98c9326e2e39c2462e24cdaef0833fa7ce2a527444d161bc1d4de9709f89a0a7592f11f89a7e2e8b3880da13345cbe2e4f89a7c3589f8bbbd0a1ea7122e89088bd4e297226779134494e8b5281f53e1f40d3058f9ddde86c941128b0299a5129f09f4062a818ba153aab1058b83e94ee704e652eb339154e90544c5d02414a704ba964aab049a269a0ee910ce93275d71704ec6c95a37213e94e8bb9dde224e70215567d8f68988c4c8b890c444bce31744845e26715297446d121fc895284fe4b0344cf7054fabc2ae0e09d9dcf65294e972be0611f81c144bd2624c49a962ea702261b11898759c4a52162eab4587b0f6e741473a9420b1749abc25e3e15e45a4e2e42aac21c24e5e97388931264b9c4e752a9ddeb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x1000a14000000000000000000000000, 0x52428562004200800000000000000000) :=
  check 9 9 16 0xef0ff8184fc46bfe4b0312611a3ac95093bbbd2e0434d29b529fc0c3351ee3fe4a1ee637dc84733ea1a36a453eb1109212b11eaa57793e0fa891ea3bd12a545aac4960610d4891a2467a0b14891b233bc943ec2444bedde3ec1ea441750644a947d87aa5d4a1f721081c864b05488929f626cc32122677a45627d4fabc24c0de6b4990e75cbcff08fcacdee754831c5c7390549a041bd2e06cc365e6b49aa55e0811b51252c341b4ee1bc7d498869152e95111369d61aca0a5f2b4352e1e44461a6f4984b9f4378fb2d4352aa955814b2d829cf250775894a24a770929360a4953b1f559f4fb010596c7c58abe46739de4a12eb10b12ae3e95849f70d0954e8424fe2131f4bc8d62025a4d48ac4ef2339d5f033dc1c21d2a24a84bbc81255620a63ea1d363fc3e9741b4e22466d3ea1c4550129848bfd099e845d06539683d92b23224a91033fd1796a126d3eac53e3ac27e4b034241069f3f9d71704bc9606e757809f2c4a6ef91c042760292827ca72506d4393e7d77952ff425562c43ad5e275571508758884c7c438ee0d32d494df1755a5412a2e61323588031c5cef3558a455f0307d738969b325439260de49c5c26cfa8bb9d5e4bc58abc3bbfc6f0de1bc77126b18f87757c5d56a983821c1b4f6977788bc4c0ba5b77bdd3eab09195673bbcd609f4696626af13526a36a5cee03d98d2249abc1728d9a8da977781ee4a03d994c655a266a7d17414d29c5c46e2efb448ef06f8ba252220c55c5c8d91b112ef20e6afb3ea126d4fac4918588d66f4980932ae4b0735cbc1f5b2874d91605d31a2646cfb23089aac830b18d957173e8de46cab84821e5e8dcf5f66d4faa62285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x1280814000000000000000000000000, 0x12428762000000000000000000000000) :=
  check 8 7 16 0x9356a6c0ad496470f3f4834da2623c3cbf489ab45691e7d49abcb50496268f106fd5787ea447eabc43e0243e269d5b8ad1260449c42fab5272f7ea26af8ba2c4d84ea2d6e2fc45ade02162bf1255f8635bc842c57e7d2d51783a54215360e27d274488794687b4ec955e13a123250893da2d1757c84bf7e822e26af2c4bf5689310f9097e11a9b2b42fe529d4084da752b2504ec05330959dc9642496268b0b187a26b55bc0c44c4aa6c07d2b98d368f8781f51e730875a8fa2430124d1e9b8384988324d5f2f21c20e9194afc08b409745a916874d849c54488fb215784e9bc33e5e21e368b5fa144d9332d62a1378dcac2fc1e4220c938ba3dfa12f4dc3c4991324d165ac555aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x401a00814000000000000000000000000, 0x124a8762000000000000000000000000) :=
  check 8 7 15 0x24633d6aab05aaac07d48cf4256612b9de7e7b91a2eaf10312d4ec5d7244d1711eb555851e067b067a9c5d1357bf405997c95262467b07921c7b3ea127700e713929f5092ca4d3a1f509246f55a8206a6930810430869d25c933e94b2392a127b57ab41214960689a2cab091929fa934e8449dc8109344902226fd48a2d5e40c1ea8f25557235a87a891bd5564892ab50b591884923252b5269d97824b13498ee15b2524b0933e069d212212ab8989e93a912b646af3d842526912d562b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x401200814000000000000000000000000, 0x12ca8762000000000000000000000000) :=
  check 9 8 18 0x77019d229d49adcb520e2268f1a56aab106126ad19ea61137ea0c275b25699e8aa4e5eaf0b52bd1e56ac4678579730f519fa15f1b80816e9b51abc2ad467e96eb920c4bc275b2a38d83665e9d5bc069e146b72ac5596e0fa595699e930f60f6a509151b3cad2dd5e08f55a95b31b0a35b99e2dcad49901578b76cc3e4a15693236af04999d568d936ad15e3f87eabd9e112af0719c9faad49856c95133d55624aab12587a5a933d4d9079244892966e8787922556af2ba8c44e4a24c26cab9299c8f7e855a94448b952cb45a9b45a9569d02962b494e66e2be2620cab92bf546692dc4d8af4786c95e898995a2564555aaf2ac4953a5685357a26b749814b25559dccf14a244be9685f67a4c225565a82fa4d5af5055ab4ea3891209336cc4f532d442b663150f24853a96b65472f8ba2c55848afcab2d4f608b9a526b91221f5626c93abf2d40da8b6c92eab47844d2541e5aab00b29d49cad7255c2425e932765a0ee6c9ed7e09d879dcd9125274ee89c5d568b0d933e5e27556b55184ec8c45e462742761e2ae2e8b424b5519dc224b945a121ed3a935ba544942964b175797e09d57c5d9e0af4892b2508b57a94b112d848af929ec4952b3f8112759bcb55e58a4c1ec4256294cac8496af59c887abcbf17e9592b3d463f4b121e1955e425629307f5192e4941f536815781b68f09499ed5a1233b8a35f8912753725026e7f2d488914ec2424a9d4587aa249551857c8d36b504d95b3f24626e6eaf33e4a4c4274ad9fc951384839a749b2266f08191a26af33d6a7b04acb4ad89ac56f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x80001200814080000000000000000000000, 0x4124a8762000000000000000000000000) :=
  check 9 8 17 0x14648c0c2072128c9553d074e819e269356c9496bd41f69d26eaf15f1345819f2123a749c912af498891dc224fe48972494f557a2d46fd08b5189b0a33b845a8c9548a764a848112cf51837a6c93112a32bc7f48c0d099684dccc19e915189177a272d055a2d4689c95fa6901e536912d5fa0794dabd5a12587c8c7da0e928af89aac26c56bed139286791dfa83a4d3a15a1fafb48e26af03ca4d5e5aaadde5189b2b49d0ad24e4a2bc93122ef7e81dd3a578af56a4df72124a1566924c2cabdfb1310f2e84d877488f206527cdcab44abc3d66ecf7e8364ca349fc3fb3d3aa345d041a456abcd989896895839b3335593607aab51648b644d95a7d8909dc8510f7d99e0ce77489078aa0442a544a8d63edde8b23a741ad9e17c569adf61137ea2435ab516af4992d0850d26b9b956fd07936c3c9d25a24c1dc937d9adfaaf035bd5fa225561127a99e1ecf0778a887c553a0d70796a55472f2068995a1253b89294cf28392589a7422c813cabd2609357a05034d92a33c7f1361f66b92819e1e931ac0ca673d61ecf38a268b12d35883c552620e7f33e069551a341de6d205264a80858aa4d1a815796a07f5ca2546b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x80001200814001200000000000000000000, 0x4124a8762080000000000000000000000) :=
  check 8 8 14 0xf269294ef2510e55c1cd940c7a9f63d6120875a96234c54479e44d5eb0983883a1410f2f3885ac3e9af58d9b40bf317a847c7f8ad048a9078f9b21165acc44dc55ea5743897bd410f979c48e8b49ab441e2a3ec20f3b8a9a49142843cbc4a65f157a8499fd2f04749906450933f9218f99e0504ff2552d251f08ef594833ce24191c3494a5d8a94cf224cab51ccf127adcec67c0c97c7c558794990b2104995677a4a0646deb290ab3b92621cab24e5e0ab389743d556b534c5516fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x80001200814000200000000000000000000, 0x4124a8762081000000000000000000000) :=
  check 9 7 18 0x8d2263e6712d4291a7f089ac6727ea4c106b18fb3c2464a7e8496469126d4a15b0f1fd2677056a4ca59c8ab7a852ab456c3cab9280beaf9b98c0569c4bf37579729315e33dea89aadfa25689ce487bd44d89d13b0324caf0c2ad87c94a799e5585a85f4994b370ea3caad5efd2b85a974438879dd5649a740f2a59281c55e87c95f608b39849eaad07aa14c61c52621d6a558252897aaad9e16a48cdc2464acf015d2244cdd9ea50714887a9c55a2947544a4c92a267aaad5efda088722aa5115426366d048ce60684cb455852c3d03929729d0754982265a754880f2453591f3720d4a11f37226935c8875a92d047a948b253ecf547c19f27a0c5556fd3483b936691fa898455eb0f3c84dcde3ead15a10afd0ee9d1fa2147e90a711fb151966e87ab4be07da14d6fd1120652f914e23aab55e930fd42852c3c1266b7a835ca5124d8a541bf55ecf03ca94ba08dabdf689a25fa2240d3312f9dd3a0879de929690b5b3641c4be9347d5a0f5429741a5120851a4cfa4a2636fd08f3a8ee44cfd8fab49e0af87cc4fd06d849131f1123f4e222506f58aaae5e21e0fb2997d267120c18ce2272714961e4a506cf1363587a9c50e4dc1adea7117c8367ad4a501254997cc671ae89ba372d10f7a8f58dc540938197e8b252cab51a8b0d21a65a22c21f2b92a0e9d4988fa573945525206cf5a8690499c65f1508f83cb44250797a755695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x80001200814000000000000000000000000, 0x4124a8762080200000000000000000000) :=
  check 9 9 14 0x8f9dd3a4852f23d52fd043a2c955a87da743d50e49c1c4986324d9e22c8fc950efd092c3c93a4a3d5207f43a048b10eb511e23d264545abf423cc649cdc8fc950ea956a6c4953626c41bf507a0847a2e2626d620a944e5e2e444c4d164dbf4de48c4d83d5032f41a06fd678549e4113929128d2750307272448b922422a6b44a1516549390cefb3bd0710245a244788122e7222d12799082a4de7121448512fb27297912b989bf42c9257d840c951a19c41d3a41d5245d044e90a1f7131c45f458d954cbcd6ad49abc2a536969093ec57a0d3a1eb091272547889a3c931369d06f4ea544a86f4295e899261eb3347aa60e1132111f4188f90a268b2040ee812e821c77309128b0d28142a7420dea4d847a048b4388989ad421d134584391d2612fa09a5130fb4d90626cfb210873489320e5f154285ad24f52530744d1ea97e893024cbe8fc9483a631540a74438811b28f89ad41c6660ae530a5454a72f4981265fa0a74d989a2d5aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x1200814000000000000000000000000, 0x804124a8762000000000000000000000000) :=
  check 9 9 15 0x11b09bc55f68091f4855246c4963eab778bf07b459f72181bf4112236fd57c85160da933f55208343d5e8b494bf2c4274af8f8893d51a58ad606a310f0fd4ea4c48abdf646dde4ccfb116929f64951a58c3d0981adc13a96c2447cf6b55182762a8dbee42125a59ecb10b126e2c63e47d5e6333e120f546c256a0d6af2531f056c3cee9333e4aa316a425ea809217d826d0221e9b4ad2c1294e9de1ea392ade06162af0f580aac16af5496022272b09392aae1e8f121818275032549892b640fa9d2d4d992c3d2d3d556ad2061b23589127aaf49c3d0392824e269d40c11b35a74ab40892c4d263babdf60d943a7487a02ab5aaddde1019f87f8787d424fb2759e9b0ef4e814c9e870809f4aecf27536ab1562d60213b35848ab13d0f2349deaf4ea4c3bd3a43cfb0119e4bc67a4caf4ec264a8f08187f7d9e5092e8710f54f65efb2023ee3684ad4daa308aad43646629c961e4bc8fc96120fb3c847cae8584cad461eb0904ec3d094388121210a3acaca66b57842c25472549ab55323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x21000814001200000000000000000000, 0x12628762000000000000000000000000) :=
  check 9 7 15 0x13f210f209f3329d0e498a710992ac4fe12263207094fc3410d8d8f27bcbd0e49ab48d9110a7438ee49cbc49a7e1a5f0a73f9fe0ef0917c3b85f4990642aac56885848f20852693e367ba1e5e1118d8f33d077439270d5887ac243d5ef111119e848c461a1066b3dc7f15b297ac6d3e6d0792449a0f23897d564987f093369fb1111b8694f43c87a4cab7ec5cff3480b311369ff3d24b0d5890907fa2e949b5ea1170d2b5b31b0be164da4890956c442446b063349fe2e1271745bf53f151257f81c523110ead943911215562468b9fd2612a17e9595cf4fd1b2237258ba229a9174461b413488690992cccf71fa21e7b9c50e45c3bc452aab11145cbe9397884c4442cad210be24cfe3d62e88c356205a9de22f71ac930ad42c943583f5b2513f849c348aab61221b117b9c53f0708dc54e217c7f021c9f38d25eb1b10f2ae4a163254bc9f9d92549a3613e717ac5c2367f2fcf7a081b50f1b22c9397843c6d620da87282f722d3f118692f12f43d169312b97a1eab27c3c8e21374108b3fa4c5faacd208b2fa4c879787f20c35a2c934fc5dfaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x21010814000280000000000000000000, 0x12628762001000000000000000000000) :=
  check 8 7 12 0x489b4458929650aad0831dcda42a7490a1a13b354f426b1731c36360939a9b48d2b4858887aa6b1b44c16e933691b110bf0d28b3691a26a514ec369a890e20852fc853a0496674788cac24ad98b9fe7ac6c4468ef73187a9c44467a952243887157a3415f2538ab424cda4aa76530707111738abd1a0db297a93a3d5110ad36a2c9d1072b4920f72f30abe1a222b93dc40cf58d8389855f0d15e2e4c236a766aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0xa1000814000280000000000000000000, 0x12638762001000000000000000000000) :=
  check 6 8 11 0x4948b8203338ac8483c5cee125959a50a485b29d14a4a97284a4a10b3d9086c8d994a4b153d62f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x80021000814000280000000000000000000, 0x92638762001000000000000000000000) :=
  check 9 8 16 0x48a14a50b723a242b4b944a0e52a1c14a538a86d0dab92dca544a0c3d55a368309c45317d124882d5fa469a4912b50a15a4f4383f4d289112b12d4a54195c368f5235064884348d27cd48aa1ab10917e94ad940c11a4f5b8bef5449ac3f50a1730315af52146936841ac52710d88ae4d90715b96241bd512036c55627ec44f53654a7f11b4690a5f87f122fd444489377a90b1b3695a07156bd41b4c70d0bf8682b9a50a2e95a126bf1fc572b4ab2e4db4d024cda42d356e21441aacbf2e6363d4559a491126b97e95b15448359253f9843f60622526b952a2c1fd1217e951ad261fa6d12a890d693a4424e96a53b8a392517f0152d34a3c1c2d8773590a05f489dc85498929a4b93f4a53fc543f93914b251394569afda395b279d8911072f8fd449a4a56c8910bf4e52329294b94044a60e52c942fd224960e5c89cae54afd81a741071b107254e95a0e2931acbe12142bf4194fe42a7442ab4364ee3d5263597e2a10a9306b9a9fe0e0d92f9dc48e1a22a5d4e9135685922c275071541dfa6b05b0654597c57388fd0e2ad35a4c3583f5ea5315ce21ac530ba469faf54190d274fd5c9fd12112d92b44e8f5418fd226418be5b0ad1f89d2f985126b22c2d886ab47e91a91389169315a225b2080994d7238d8a0a572546d0705392a0f15a588a99444a3415cd232a766a0c30d589fd4aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x21000814000280000000000000000000, 0x80092638762001000000000000000000000) :=
  check 9 8 18 0x9531cf50b1b42493404948f5848f7425075a838c6c202f7418fd5e8d0a4c6e2a84892c241266d5ba465215f074554a9d0f783a132b27a2273d7ba2a21489ab49157883a26912e40831fca2af9aa953b211077a815a93289b3274e85691b591ea2348713a7b5a89d2548955922d98d927048c6c7e2b52680a9444aad5f0d093c6e9a9d9250514e886914f74055f3515e4352528ac54a5241269da6c1d372128d95af513a46963259487acdd4753c2448d36a4a41d258695b090b59abdcc703055cf4ad368ad8182fcd21a556489728929406d9a90a8949c0d16234918852346d1fa214da46a4422562a52e68e6304acad03a38a597ca42957256a1cab1353681a52a489b67a10a8917291295fa2e45ca44ab2d4952961a56944a78952249194889a24954bd56bf8d93748c3f50d5295a4581a4b251449ac0ab28a265e91c6c93014afd2347e1955b3749894bf421642ad28c0d5e10a4bd1a568ec2262612a489ec2c4c643a94770d40c41d155a889254852464281832a249141c9aa961a51056cee428dafdef11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x21000814000204000000000000000000, 0x12628762001080000000000000000000) :=
  check 8 9 15 0x17e7b38a5f350bf3fc7f3d8424ef0745556222ff2fc4460f2f3682cb84448896c8ee42aac22a673badc7f846e224117e913d9b6433d03fc6e2a4488906cc6e2b177fa060893fc0cf610997cac9b3fc1fe57155384d91283cec2261f1112583913035ba343660e244364bae190a120932b9b4690b228870c24d2859a85bbfc7f17c7b17e207175b917558f64edff07928122777fc843488da4b495586949c5e2a9d14a8a84be1eab21e2fe2a17f1583ade76225152fc8ac1d262445fc1d156c8369fc45a371311217d562ad7e4da9455a5e8b8ab7bc1e221ec9312f2faac44e2225f174593a3cadc25f1155a2e4997ea50f649a2221e5f558929e4213253fa4c9ac0d115b83ca4c92b65115fc1dc213a0891dcbeab29db28881de125f49cbc09ac249d366070746d113d8a3c1d2612651e070746d115b9fe470d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x21000814000200000000000000000000, 0x12628762001084000000000000000000) :=
  check 9 9 15 0x58c25264e9fc24a934882fa1c932dcf25283650f0124d3b2f0389ed224186ca0e02af266978ab20e1568352cbdee17e7b2ad5f11125878911a487294496930f4e86b08935adcad5784989113a57922fd44d6d010559ad3aa59785f16e499fc4962a52a030f0f21126b5babd631703ccbd6e06b3649a7b5783dcbc2e887174bf074e8439c55a18c790ce710b72acf2834484d9e455abd2f06155a754ae1046e6a8d15a14a6b468694e9ec0b27b56a4c5a8694485cc8d3a20ca746888c3562b73f8589e45895a932748b8e2899722760eb78797e15ab10489ad01274ad579ec14a7f589175fa4c4e912123329fcbe4d95e48c435c29d2d4434fd2f906893483c9fcaf588f6b73bc0c245ee3dc5fc6e1a15eb78182bc34c3e764365e9325e24cbf7e843cce5fbf6060c67f24cbf86adc498f65fa5e2fe1aab448244f73b2de2a172870697e8869ad5e56a4c6c95a2be1aab5282155e5faac93adc2bc5693a5d1b61b2f07b9483de233d9081b57e0da4e99d6e49d361a890b92be5e2e456abc2b51b0f49836cd417cf23095e44c3556a57093515a46e1a127290c649c85fb4109e3b8fd35827bf40698dbf49ef50f52f8775795d562270d2b4fd49cbc3b8755797e174fe1d5265c857aac1b56e9397810aaf328da56a4c274be1d47757aacae21e6d28e237491b622fd052d1b2ac6d7ed6e5f0d34d34156fd8784492b7eaad5e10d5b90e9113b439561727f2fd269d2b47e8631fa931a56e2bc2766a693d4b955a26821066924c46dea5f2bd1b1511b5590e24aad4042252643ae446d562e5263597e1e15a630655ca4c364f28d3f880cbc17d12fd234ad05717d12364eeab57a962e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x21000814080000000000000000000000, 0x12628762000200000000000000000000) :=
  check 9 10 15 0x2670f04ab3c7787aac7f21e267137090f404ef067bbe53333b8e142a2c05697f3b40c562e4343b8774ab3cef3390f1dc256662b5c30d0ee9f08d3c97e19e4ed7e772561f173f8ad2fc9f1099484e6432987b3c7b45a4c1fd3e34844cd5c21fb2945c435253ba5412b258bafd9e0533f9de7702f9fe0e952b51301fe4b1767afd2620ee120f0f48cbf4dc0c224fe33c81bd54e1093dac495055919fd3e08d8ac3c3b81dca3231ed3f034d83ba041ed363ba555640c44e4e97b844d92a484692272f8ba244f89f8bc541de77998779dc435253ba56064cc20d123ba55563d5032554ecf45ad443456b8458c8c569134a61e485fa894993a11a77ac43be46ab080c8d07818d64199e9b3b822b1786830a359eb10779ee46ab0589ae2e1741623b96c6f8bb3d06106892432341e069b04e9adc210d58c8ce181858c8dde224429154e9ac23536359e417c7f86912b18ba4d0245c49893709567b15a1d4691069b8b8711ec978ef43517879ac429e526890798188d08d2ea0d0d4d9561c4879ac7f49b3d160fd358fe890185026b91a6c2c5120b57a974fd05c97c7f2aa24d646a0c2f8714484e944f60f6ad0f69d224d658a4d3eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x21000814004000000000000000000000, 0x12628762080200000000000000000000) :=
  check 9 9 17 0xa914a226e13db640d63ca94c71710d528a770881a962eaf0874eafc368486367d07b9ccf652a1db25795212131c6c1c60689a25150a781a26a58b886c6c86c4c3dca7364e621626819ec778858997e891256ca95c29f0e145a061c28b1ccd62266d5f9170f652bbc1258bcbd169f1214f8713f9074e9152242a913709ed16bf6c92f0e723454818399acda8aa0e9f5486714a3da2c206553d94a9f07b03ab64f64864e597787b0a65b4f9532306cc351221a9f52c5c1653a4291207a9c65e894583d48a75548918fd13a2ac84813e94421a5505397a2ce2891ed3e6b1152262e2247b21ae145d16bf57a4c9090e4862a12157a7cf65894a3f51522aa92682a65eaf40c1ff21219631503fa1c9354a0615e8122206b399f56a24d5e9f2a4a3071238183850242abcb54f9ec4593ea59288124c58c0c54abc2a6465893e46c5410391abd027b09f45a954e9b0484ef8d9ee734f88a9b41cd3e7b0bf49a240ef9298642a50859f85fa4d1224a6324d1352c5c8684353e713d8934488952b85161de8b0459eeef27e4240a1440877b84e6455169304f944892a845c4c112ef36c35c2d94e9151ec77870a1a6d6ca749b21a2162236414d0b1b3982cb6485226436227b45a7d6aab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x61000814000000000000000000000000, 0x12628762084200000000000000000000) :=
  check 9 8 16 0xee8b11b1369f3dabc43d164d93e0679fc5402c9acef2f4f4cf0f4984fd266757aa4ef0f55395e4f84faa57f030869ad5221c5283cc54d2a94d814b2f49b6497bd452a6d4e0ee9d097bd636a911b97a1e0ef21678de8b5585487912f48a059e83041a6d5240aac90821a448940a0644d529357897bd43fa7c14a6f04fca5eacf97abc454cfa18bf094c0d7ecf5487aa1c97b3d4e11357a244957e57b3d154fa2c3693e1171512f3cb3c45a7d522443ca241166b86aa48127c27c8144c4c44afd5e9312627c5f877679eaa924c25e9344b651619e8b2269f0549e46b9797e9357aace22ad07054abc8b2fd26cf1360891f53a8b558ab26c12135a2d12935795c21d36089a253a8b5589289340cbcbf5789b24c22d7e4db3c2029b43c55526913619e835a9265f9560bf8dd1c930a990881aa57ecf45890a264f57a7d0b1712f27cda0f71352852a2642a2d565f806748b3c7b45a9c448f69b0909f440cfa9b3d822e5e5d44c48c850a9f5a819d4e930f541a7c24c874892b3482ea153f1507f4f9560f5236bf4388745aac9b33a9409f39cdd36097c3cd73f49929077a150f1b06548c8424e7e21b4799a372f13340cce06343cfc94c0ce2bf45b3d5221acf27c2a4ce3da4c295165493e678458a54fa0c1c5126787b4f8cf54a4cd72f0ab3b89326d5224c4d926570fa9f428819de770ba8b0fa1126b4192626f2981a7cf7211561ad3e779170a58b9561ed268b02a964f624d0a9f44c4c112931ecab458a554afd5f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x21000814000000040000000000000000, 0x52628762084200000000000000000000) :=
  check 9 8 16 0x3dc909157bad43e87d57ac4893d6462bcb115e6515e893d62e2d5c29f09d9a8af06793e424397e9f8ba2c45d9e2425d4f88aa1c7b125256463da7c8d5a97e045a762a6927c24aff091a1e4a9d3493ecf54a6c1f48ba2cf52c4f71121c28b3dcdad922e0e7213eabd3e041aa4e69f2bc3bc9f399216c89b0b14a8419b53e7354bfe7a0e633d52690ff39a7c8b12522cfa70c84708549cc8b67c3c24725349c2d94eaac090c0d0f4a9025fb3d3a4f96245c8d24a9f13aa95782ea7d030364fb214fad4bf0d206343b3cfa1b32f4eaa410cd213d2067b219f4735aa55361237b8589f4e61272143d3a9527c45cce3fc7fac49f39aa44e8879a4b1549234fabd57070e13683bcba694a884c0c06d349eab1a69c31b2360ca699e8ee7abdc3e91533ce28b0894583d9fc6cc94834f8839f43fa7c7b4aa6c07d7b9444d9a4894a89b0927d0fa38a2c484952e8faf74faad6a0f755c1c5584fccd035f9ee58b3c0ce7d55936459264cc0cf3ea550e9b24c35839c1dee20e674d9261f516ab34833e1eab24d622668b02c4daab398fe07d39a6c5f3bd9f1b19e19e7d55846d566d41bdd3f3d5488b067ac4fe1df3d5a88990a7c2ad1626d3ea909377844a4d160892bd34cf0ef9e8227538dcf6426797422644d6a535592141bdc40d2633d562069333cab9a87b13d32a4c92aae42b14f855c1c246699e962cf549f489841a7dee58a355f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x21000814000000000000000000000000, 0x52628762084200040000000000000000) :=
  check 8 10 14 0xa70235c252cbc9f5388690d8d9ee1dcda950daa555a2c910cf2551603fcf50d8da553622c448d91a636225ee1366786a555642422d230d1b426ce63d5ee1a5167d4fad40a52ecbd0626cf781810d91a26262252358a4c772adde2fc24e1b2f10d97b8490a26ab0ba7bb3d1613d5582aaacb928a24106a51d816cca89294899630349c344188996303498489ac5886b44e06931f9ee1254d9ac1232181a4cf728818512419ac44d124d56af7558f740cb12d59e7d4fabc21e43e1a81b3d5201cd530d2065e6b2fd5e086c44869527c930877a87d4a90d499cc0673490c734aad42a5264fabd56070a55729d07d4f8364ff2307f4fc0d2a09f7a9ccf755ad42ae1a2ac1275ba68e292b8410d91c84b149c0d02081a04d67d09b39833ce6815aaac48696051489f562934fabcf707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x20001800814002000000000000000000000, 0x32628762000000000000000000000000) :=
  check 9 8 19 0xaf09757ac41ff1b4b9ee95025cb6579f40a68b34a9c1b2a74bbfd3afd04f8589ad2f1b7f86d15e7b0fa1f4535c9624aa5e2285036ad5ee06f4ab64a9459231ec2d50230952b15786f12a7b0f6d92bc57ac52e2a448e22f70f68b1622d42a61f2591a62af040a9cde5895e429ee9729a3c0499ae470f4e888a9c2553a7b458b5087c96469d57adc35846cfa952c41b60a8d9354e06b4b9f4a5579b2092a5cd6ff06d1ece65781b4952d67a96c252f1142896bfc53884c6c294da3ea9d2e4255f110184c67b2a55e4581f4ba8b5285283d962632a4ba6b1f52f2547820aa74e9ec364f6a52bc2d50a21e6f8285cc6c8da9dfe977ecac3f5161ee7d0853ea3d0d08535926fd4b81fa7b4f890cb490bf42dcb30d45c455e08f8684fa15faaf8b8af12e8515e229ee2bc8558a3c20b434584e9146957add6a8911e27f0d3dc3894a44b85174589303ec961e7bc8c8b0409f64a8481f4c25b365167b2253a4bc27ce67bc8c8b12f4e9ee895a88788b868a50aa4351648cea4e8829ed233e96c7910f3f69290a144e8f243d16d99281b622858480eb3da18fb410bf2f0858da7d6b1f096c262291bdc4946f294f60b2369ee2248c47dee3de46829ecb12d8209c49d14a796ca9c5386f8283e96489116870ead92168220a492126d21c4164e8b9788958a4d2ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x20001000814003000000000000000000000, 0x32e28762000000000000000000000000) :=
  check 8 8 18 0x4945a90a0fa8f28c4fa14d990bfc3de4608f579f5094bc444b5fe888889fa6d4550a0f29701ccae5129891888c6cf75a9450e52926127092d52e459c49551805b35c3e4a0533cc94b521b0951c8c7e887c24b521d467b9b4446124265e1e562970fd388af3e9163f4de88a5ea547cac42423d5e4ba7a7d92a5a10b1b04fa1636b57f89dc952d10992a5a8f04fd5e4a87a12af04b9f65aff13e25e4f9c52e0d69724c8f5784fc2547119592d03ea163651bfc528853ec46423f49993f2d11190abe2f07057cacde1465d848fa1469523d4a12b5293e7d7f852a3c0da9f4184ccd3072951ea322e2ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x20001000814002080000000000000000000, 0x32e28762001000000000000000000000) :=
  check 9 9 16 0xf70a745bf446c8da2cda3d8298f68b4492303dc6dc28ba2e3ead0254fa90bfe4a2673b7ba2e2b414dfa8945a143e8145fe0a67b88c6d0a08f90bfc215c3070ad86c45ee47d111113da1482a2e1ee221b50aad45ad40734acacfa5891205ac7e1a7107b966427d56837a2481036c449d4a9ec2126d1561a4441562282c35160a68b1ed3a1bc9686b10da694e2294ccd12ad2d8256127e95a3ec44ff10791bdc236f722d6a41d2a0a64f21cb1569132142a5c1b512848185162d43687b86a2e8b38ab42742e63eb53da54485fe21b1f888f747c384f636afd1613a6b4c41fa8ba2a626d8ba24b62220da8b86ccc0612bd460a9982232b829b4fd45c5c36a54b52c4257094a87fccc358359174d7ec5d129d34870c442c93a4ac94f71c28b04acb4ad9185d88c243f4e23dc6d1855a4aad4458989c31b22d6b21036ab646099a2cd2fd44a0f1742a8c0f67e9f6221469d868812141ee854b882c4435bf4f73d9f656016a59179ece67d044642b52c4fa8502c4fb253d8e21172e9c49d1053d9f56a818389081fa55184f7213ea1b1120e10b2f41dfa10a8310a71083d2d3a6b51c5d12af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x20001000814002004000000000000000000, 0x32e28762001080000000000000000000) :=
  check 8 7 17 0x96a5c1b40db099ea5a6ca5e22237115a9ec9d03dc95fe3843fe5a731fe972d60e116b50ba588b1968fa9788a142226d45841dee45cf56a4446320a25e6d2d62309214968b942ac52e8f1112e93a1112b9b47b8429751223cdabf2751607f9ec35a3cba4ecf56aa31118397e16236c441feb93da14386361165d88b6488a8c1fea36c80b2b97f9ed0a08fb84a27b2c622b59e810b1b0fb077f847ac47b88a5c5fa8e5a2473907f9c27ba0a1410a7da0c953b2106d5f94a4485f91252823cd74b839142566d82a2c41c8a45907928bf41c8982a754717034ad4b79c858ad4a707b4594e5aa5d238884594e972d40da8b6c8889bcb14ba3c5a849c251ea3958b512f11797a1e8b22247e2eb52fa8c2626f5a8931c28ba2d11045c5cd2b551add120695b8f68b03662ae1445168ba8d7f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x20001000814002000000000000000000000, 0x32e28762001084000000000000000000) :=
  check 9 9 16 0x1628f5ac1493bf43654e44853b8531569fa0895b95a9d23c4490547b656a3f52e17f2509323d1317020b3d35add3a2c51eb557c3408f3ea24ae05a9f67b413d842d040fa7b44ad5fa0364f73d8d87b88bdd25708364b27b0364f74524cb2970972a9c406d97a8c4b9beb612ead15eb70af34a8d2623f3f5f96a890a34495a53a9447e1e29452ab4bf519b224c56a74d953857a3c53a74ad2256b0501ece2ad224b62244ee3ead24d3a0f6ad0bf3492688a24a55181c5115ba242932538912ad6cb861a081499b2ad13f27f2f56847cac34a569d5f9b44986ca74af5b91e5041d46d2cc44b90ad2cd3531518ad15e4357225f2729aaf34a8cb78285fd0413cde0695193d7e47ccc28d7e97c9c0ae85a082ba164eaf034a153a49c0bf99a1692369a54625a93a428557d342bd0a56827a156e214b947cfdfa8901b5fad94787e9d41e4be47d5e895187924c18512d956a962e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x200001800814002000000000000000000000, 0x20032628762000000000000000000000000) :=
  check 9 9 17 0x29e625b1ec2950e21e2e0693cbf59e8b067bf4f61facf10aff3c81ee7a7e94a90c7d0e0db110859e9eaff58a5c0b542c45ee0f742b8413e855a8f653c452e11733d2a2dd1729db28b11eaf0ad70888c263e538254868fcf5fe444852c59e97a198c16a95224979e85792e7d7b82556b3f0ad29e7b26a5e5e5b8b50af3da7c2be129d25c4253a4256a4bcbdc2212e10f609f29a15524488522c892556b11678b51ea971a4a725a42b3c9f0539ed3a4b8854a90f437f9cc2bd3a1b47fad49d98834a2d4a06d479173fd6b3115e3dd16a57a8d93f427d0a5ba2c2dd2ab544a0c4b95e8684f51eaf8784ec04b76c95a23c08987a3c9d3593eaf8b827d0a569ccf707b9ecb61edea0f72c92a7b27d0a970971ee44a3e82484f73dabcfa0f67306d6cab4254f624e7b2c6220ad3d9b50f7aa5d4e1fe9f12ef52247a897878cf7fcf425e1e7f80a997d053b7b89f5c9c33d88825e820fb3d5898d5e0d6972bc4f622f7405ea8f040abd1e15e734e92ab70d97f8f78892f7aa4a86ab56b23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x200009000814002000000000000000000000, 0x20032e28762000000000000000000000000) :=
  check 8 9 15 0x15b110a35c90623e03051115390a1ed3a6c94613a4d03dbfd119e98d6a1470544516029d1f2d7fccd0508b429cc08f34cb4d98287f9456aa395a542d6621128b82a222227d29dea2d4214fa9583816a71255471514e12e98cce5aff09d5181c51ea35a94f0595880972214fb33044a8e0a88a2c4ea9c01f506539dbfe7a83851cad01275078295ab590a7c031a550a38cd60e031a3e572d7fa0212ef5888f54590740421642ff3d47ac456aa914e12ea92556a067319ec2e5125284fa9d5a67ccc8305fa24952d4d2528a53d9eaa34580d26d364f7530a55c92a5f8569c495294f6a309f3da9c23d061167b4ac1c51e9f51ad60b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x200081000814002000000000000000000000, 0x2003ae28762000000000000000000000000) :=
  check 9 8 16 0x33ad41fa339a4d9a0a74b1111538a74e9b2519252226c83db6511214c73d2756a2744451e42842cf44456a7b31a5c07d4bc44f61b2bf429cc83847cf49d5aa8e560854e9b26700f3252dcb48a5aa8c5a84299d3a05f35a746d519a4b18ba540816c8d27b083cae4a854e8a714ef52543db6409b28c1d0a88c856a0953896c1ec7d218808e33329a152e20e4bc94b916a83a5a95089214c22544ab644c64a855ac840a6894387a9b5060892794e8e21c1125327a3c224bf98823cd2857aa0e661ea8302824f22cb6628382b49e457aa24d71751a7c0697ea5a8f20c27d061fa19e5a6913e588b135bd51ea38b86302ec5c4d98e661faa54199c26dfa4f818e0e9f429cc25e719593e973e89501f4694acf67e8b9171cd0e27a41cfd3e8525c058c5ccf33218c641a3c494719984da14e60fb2543906fd0834f833c1c41a6647bd62e12e9595a8d6aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x200001000814002000000000000000000000, 0x200bae28762000000000000000000000000) :=
  check 9 9 16 0x2c426d6e56a74af2023d60ab506d5a80894396cd3493653a1372357c5c14aada999e2dc8f053b66a6ad31844b64853981e4be8915ea50dacf519531358fa56a31024e94a678895fb861a07ec054ad910acf0d915b05a998c8085294db24057e5accc7a8ad274be2151105fadbd45f8f51a434ae51f3315d120bead0be8902995cea8f5282be1a95a259ea38ba2c4c50d6c92e031b3c4bc26571122e25e4633ce69d42822d0a8f90c0d2cf3193644a46b55b91f23e42917214694486d5286d2744ea150d67a2c22cd28890a0429acaecf10a8f95ad5469514a45cfa45d3622c9738814d0f232220f27d0ae950e6bf458bf0959ad5e57063578e67d4db3d0a45c978bf4bcb18bccc4b83493cd62b84b9ac9510a3eac4c7234781fb177aa3c950f507ac8e1a7e84d52a1ce207e9a4d6cf21d0a1e42025791a151e5305f3492b7a8849ac7ea1d0a4a84ace2f50da8547ad42554a17e750699ea559e8b51aa448ce1929055a87aa3c91abe2e045d0a699996c0f67d429cc95a5c13a1e41e4d28f2fe5b1722a8c33e2e0cee14163e42ad52a2b491a14415ea91ad4095429eb337085c98486bd490a16469710a0e281162494b9829f4853982426b3dca44298e46af13a112692e41a51242a3c4ec1410b259d95ee130857b84579eb2384811242cce5a693d4af8b8690d2873d4af23c21d1e7ea156aa34f838a049523c26d5e7a81470d9294c08539c3c67abe6a7d318972428510aa30b53890a8f4fc8c4784accd9e7a892c855e0536799c5f819ce2694793e09f38a141a4f242a3ca72d07ec062af551c5d5307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x1000814002200000000000000000000, 0x220032628762000000000000000000000000) :=
  check 9 8 16 0x2747916a15a712e5018495f2f101578294a68723e973c93a49c942828f9693a23e96926791269d9295e0b1478b1172892755f4b8b92505f30ab42fa761223e9d15e8f5ac1c4cc19e479e6832d83a1e20e890d23c9dc834e83c93925b078ba746d09387c361211e1a62e6d20241d119ebdd09434224d2419b20f6369a4ee9d5aa542750e26b0925a4e9dd2a44825a9784ab4892541726144a122432d45c56c250b332bcc621419e458b81a4da892b4c32d2d42d52a56c251e41c4ec8483c5dfe1019ac1d1106d4a95a4ec2490851404da107444a33d4a8715693ab57ba7c4990a8f81267586cb447896d061a7983907023ca612a752146f4b83cb44361e1ac3fccf2c65a869ea3712b33839e62e7b824c7ac1ce222f07083299d65a6d11e3d65e0da9321c2ea3c9583c36120d3071078fc24438f54783d51e6d4f89591f8a9ea6d4f4ee0712690b354f60e88bdd6aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x100081400a000000000000000000000, 0x220032628762000200000000000000000000) :=
  check 8 9 13 0x14b010691f56281042cbcd610d35926533c909588faa916a07d54cf44acd23eac61e8082d4fa86a1eb12960aef04f50a5305d4d92e7d8781dd3e4497427d124b9f40b2971217ba7cfa7b05ac84fa2d50a16a893b81a4a741548852d5210eb0d2a42d8b53b90a549f5628f77c440f72596a2e2d42c56b1740814e572f25e9312607195c3cd2852c43c90a5890f8483190c298c6f73ea2e8f5481cd6a7d2241632b48527948c67b0b1484c6854fc1c4493a274838934e8d31740890a24414ba86ad44162e9310d4150f92821a6b4167e735aa75deb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x1000814002000000000000000000000, 0x220032628762008200000000000000000000) :=
  check 9 9 15 0x5f0b7499eacf1095a93a9f10a29c4153ab556bbc2dcd224c17d0277ab41e502498932b833e2e9b14eef10e49a54d2b74e8950fa8487d07d439a60e85007d429a4a7253c836a4cf584a3d520fa24c1b2532bbbd5a202d924c0d28153bbd6e9d044b6480834c35b2b74e9360879ea152ab51260fa554241f4f284c1c9d42aa4e70f15a27c43dde39ab53a07aa3c869f01f52b3d27643dea14e6d044d04867d9ea3c25e6d4788f4fab5df1110a27b2b4788283ea166a7aa428f4fc1d6a13eef3d413d7aad5de8f096a54e60cf39a5439a7c4ea5b092d50a21c7a90a7d47c1d52f70fa9681f65aff54a1a2152d77847ac458aa454bdc9f1ec1ef2f3e8f50b129bdd6a0fa432142a4bab14782961b2529ea710d53c9c4f52a4f4f553bdcf6ef888294793bcbc4243cac4b53ba3c7b09d87843cc6778683dc447712f2188fa5a39d05ef2b3e886835a1447bde56431dd6a950f57b83d61f2b97a1a12b888ef2f0f5408f53cac51ea91720849b66a719490a12142a1b3331a7e0e0b197944931620e2633096b0724224b3f7f838cfdee86a7c1e4b15383e9ec294f62da9c77829267f81267553c344854e5ac164e1d44fad43d8ea4bd6b057b88294c8f3dc1e54eb187bbd5a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x201000814000280200000000000000000, 0x32628762002000000000000000000000) :=
  check 8 7 16 0x10d569c45ab842349d4188497e6b11a24a3956a4ce31708d38917489130bf9d92317113568bf48a2e5ac16720fe4adc2712e4918d9b43857206d38a4d5a7b0ad2e4c60ad31d3e0a44c13a5b5690b1b06d8697289c45c210536a72b73f42b6265cc45260ca4298c4351347cd298c157e20b2d02be8efd3485f9a53a17e56c9cda414fd48d3482815a63adcb5298d9faf547c2fc850694e84291cdab7a685f9b4850ad389232d10af58dcc62e890469ac6d224c609d3f4d2b9047dfa895c83d3495a36cb41a5fa92a4e0a173392b5111115c9b4837082fae4328a67f07ea26262b64a1b49d2345b9a9ac0fd44994695c952838ba942a45a9527e9c496a26961fa38517468d610132bf50d549c4892d852974fd02794e728d22e2b9294693ab541847cda7e9c50d23e86a0c0b67136a441ace2a906d2f86541a757ecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x201000814040280000000000000000000, 0x32628762002000200000000000000000) :=
  check 8 8 14 0xe21297a865869b506a90959b4fe3da547a841cd4da19f25445fa1ff313d55a85131948cf1ff1792a02869170b329435017aa344952a67846cc7233847aa1acf23635c5c42a4a20f1724a83b3ce30146892a148d56c240e323106ff7aa1a3860e82841d2a4695258c351388bdc1ea83222fd11b8ba2270ab50a0832f92d1aaf0d241c839a4f63851a091c960e6b1944a8ba569b4494b2cf0b93285c994d24a9ecfe12594c8cfd0e167985069d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x201000814000280000000000000000000, 0x32628762042000200000000000000000) :=
  check 9 8 17 0x2b54b0711b1113b83907709fe2fc4b60e2b50733e1b3b88bdc86886b860e7ea7403f94696a583a3e091a7cee2223e712460a14b330bf4b94b3b7f89d97d070915fa94cf4e841e4667cac499226b5788d03fa94d667846b3c6b1fe0f2306941923051725697e10a46cc4914b86b52bfe362148d2b42033b9183da949182c6c236224148367a0e19e8d0ad4291a6302361b2d488fea591abc1de460eea58299e9d30c943f5061b4854999e1648394cfe20c4c5127f48dfe19e831067f4e829a4c4e912831fd5e1fa831fa17e8352c4c7705fa0c775299f2541c1fa83ccccf24c3e227337f9233b099cecee2953b41a74b6098ae4da892340bf2593b5c8be6d449524a91a310114be4f448fe263393f57214a41d124893d7e9d0a53f848c9d279149112261448890ca9d41abcd60c216d1242d6c53044ab5fe7f02257e4b09e2da94ae1ea3d512ff3fa0c9285fa741953aa54192a13b350719a9fb0715a57bd5124682025cc8d3a7f07a9fce2892987aa248d1129d15a4eabcc26b8dc5c7f894c7c94c96462fc5fc959e48d178387104a9b49731a1415b293892a7f0254fe9792bfc38b3c2561a4e870c1d2336896a0b111398f9ee3dc9339c8c92bfd2e2fd9e5b95856c1415b3131a5220b3795c8c46b3d171054b4cf95c440953194646254ad4b99e46c9415297254fe468868da9122e8d308254ef1744e9625b114a41265213a46d454b9292b2311acf95c1cd60bf7ac5c36a1a7a95a2f84195cb620a7ac5c2355b2935c8c1fc8d929ea0854e93146cd62e435c3070912b4da42a1a469c29721a4e91acf8d85bae4868da952141266d38ab432922145725b95a48cc267a74f709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x201000814010200000000000000000000, 0x32628762002080000000000000000000) :=
  check 8 8 14 0x1eecf2dc15aa5202cf3396e4041232d67c1cd6048b3e5b078dc5c1ec48a02cf3fcd60ff172dcff5c95b090cf86889a24d210d35a36120894ba0deeb5048c3c7f3fe4623e87c8c82bfd2e4ac80a34790ca18c4e4f26b95a459ea71075b83fa4cb701365aaf3d96e619287fa4489089244c66b24c0529364a5196a6e2e0db1f0ff35a0b252b51109ac8d5e1267f36893494b98695b070434f7238f9fe97848ff07b42a1a44abd095a9dc488fe11f299dc3ca9d261252bc8dfe1e42030996a149101ae5a7548a9d9ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x201000814000200400000000000000000, 0x32628762012080000000000000000000) :=
  check 8 8 15 0x44c7f8fe19ef547d072d83fd067f33e3717094b3e0e1174a63ef541c24424f6113295b9ee4ad074059e2364ec8e1a1173f9ff4d20e0cf38ce501919298bc243fcc6f77aad45b887cad1b1ec879ae462226b00be6b9b98cff1b8b80f72ba681acc74d98c6c0319ace3310f7a6a532d47e36f5445fe1099588fc25eb234a43dadc12eff95a021a61b1b67a9c3683f8d653cdc42a6b0f0ad9c9c29305ba9c833fa1e6d8b829d27113d83cab54a46c43ce24e52553cac8fbd41e54e38827a0c494e2b70879ae72a746ca6328b57ac5c22ea7969eae167a2c4b51201371f919d4f70784916116631c27b23645d16cf08f9ec69919257f81ee372d4941ae466967cac48dfe031c94f2ff4ba6d4e4248dc5d1111f8d916b712b8d9eecf0cf4b839b3d1734894b3d1684c9419f1b91c356a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x201000814000200002000000000000000, 0x32628762012080400000000000000000) :=
  check 8 8 17 0xff20a52a740b93589182cb50191abc3a807bc1e46af9a82be0e5bc8e1a4d4886924420b3949646614e8852755a10733ce241a443f9feb90399d6461d5fead369050754163e0754165a4d174ff2313182bfc91886c8d3604d9d6971f83add2b0907f9cd2e0d25b9fd3a5c8e111136b3c11f209fe4620b237f811c826d67cac0f32509d359fe4624b232469d7fa6d2aa71fe1fce6106f72b509428174a27f4e8850ad7fbdc1a5129d11f4182895a8522646af3b867c1c1a59e9192584c3441c9b2e83b9752533cd21a5129d4aad45687557813a7f5c94f470a5224ad9babe0a70824e6e709ea7f0899b8b52460a70abd6e29caf257470a7498b729e0a57c7c5a832a754e4496d9e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x201000814000200000010000000000000, 0x32628762012080402000000000000000) :=
  check 9 7 16 0xaf4892a5f2248d8fe445166d045a24a996a4afd23e4d8952449a254da26c89245faa5053aa63609b54cc40f29507726c9aa928c96464482162e244892165a88c6cda2d5fa13626c1b57e54bf62f2d4442a5372552bfc5387aa9c45a244592b53a54214913591614d4ea996815333889c25aa2c2226d45a561a092ad50aa922417f25549125a844cb60a86854cce228b7e85492b1725a3d5258ba2c46cce106af45c7d4acf09d9190f0d6cf3f552152390be4c57e3396c2761e2957e579ae2e1fc86b3c67afcaf8485f0cf359ea95aa4955384ac3445d7e9d048c5d7e6d0852f888c5c44e2efd5791108fce65a1b3137ec5d7e89044ae60a11f7ea262ea5023ebf29e5b3911f9cbf62e1fa8929419522a7084c9d172fafe0a2670d4ae22cf45a4c17f318b96a0cf49a9c3fdea45d7e832d81124f3fc5c7fad47fa9e3620e913b844a372d20e2fe364dc2446e1a1dd3ab529d2a0f55fc5c43c6cafe6609d969137ed35118b87120c89c3c86abdc2891ea8684969612b253d5015f93c7a92d3f512678b92588b3d16b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x201000814000200000000000000000000, 0x32628762012080402010000000000000) :=
  check 9 9 17 0x9122c2f8ee89023f173697d1212598c6d2e494122a79695a25b314b9b31b31bfc2460e2d4a9254d63d43f52244abce145b3c46c3b856a24953f87f8fc5cc617e7f152579ac20c8957a2d9ea50224bebf2bc7f8b8790be3d57f170a967a9d092bcd62744a844cbf1ec1529569c49c9b41fab92f83597d5e0be915f88bab662890ca2b43ba262ea506ba59394950d878415fa5f5fb3d16930b598844c5d2a0c6912d49d17e44a563609196c5c15f0d888319fc86abdc2891fa24d22106fd5784ecc50d70b3d16b712d17e6d8d898c6e4644830a6d4a2a45486d53a44892542370d8883d522a72d60a8b12a1948790f44abd16a56790708982a2d1129c2bcd60da7953c8d260513b90f36c8c48b3c0ff7aa9d224e91220f0929d2b1b0b53b8879de0e44a6c43d2216b053851214e41d6d1b1ea44906244af82a6b1f04e9054e44c3d9e8b5b82bd225f20e8d9b49b0bf8396afd03d6472d0539b5ea14c4aa9e5b318d829e5b234dbfc29d2a12a09184cd60f2304ac965b1705aa1489244af91898c5d7f1b358a72442464aaf45b3c678c2112cf0915497e2a4a71b1851f1529b8b90f2bc045dfb0f4497d2557b3d16a5014cf24ec5ca78795e194044cd6657eabe2e8922e4491f11f7ec5cf2a51b516930895a94e2d4a74a85a9dc43cef07225362242549d9492257b3d1145adea657 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x201000814000020000000000000000000, 0x32628762002200000000000000000000) :=
  check 9 9 17 0x3ebfd4aa90af2a62e041afd52a57f9a45784062e792fd52e7046bfc46c262208388cec26b2183c8ce704fc46421fa918281f6229f21a12d489847d83c8d632520e2453f09578e70550feff364e74ba549f538e720eaf0e130a742bcff8893b050af04d57c1e46b10406426557853c94e6484b1435229f12386842492212b192a1b230e6e73860e955a9ec1e4a62fc3fa4c45e4a1cd7e9f0fae783873c3c1753e0fa9f45841d3f119282895d071123f4ba9f8bc841030773926bf5780bb254f9f427e2e41dce7fbf44266a952356a8514a15f072940ff17839bca7738af3d84d09d7fc941f64a8104c62f073fe4a1ed4e52a7e421fa9d07d4ead4af07f9181bc7f7fa472503fbfe4aa74ea040c27d3d8af46ca70b27b5a94a9f8280c679738f72501e5fea5929bd0958ab40f2a74884850539a053a0b14147586a4416cee955a8888ad9293a611230910ab55791708d5aac4bf22e234e74082be2e9f39e422344350246840c348d48abd620e74ea057f250738e75fa053a5a846abd63011ce1172189d1a522775aa560e0de0df0d82a44378415fe4f4092a9d16211ab148a42414b1378a6af09f4155e4ac244aa9c24677488852e8434ee9182841522469dd62434488d29d4aad4f627c27d5f170e79888ba7e0a1ce9d5fa2c82ad409f39d170d5f85d1057e91b175796a8311722cde1170d2729d5aa5512b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x201000814000002000000000000000000, 0x32628762002220000000000000000000) :=
  check 9 9 17 0x1213eabc39d529512e2255eb115ebf035a429f5c846c945c81acb9489f50d958959f6129f07148912033489f50d82a2d5e12ae7044dceef33e569707d90abd4e7b12d0e786b3d525f8cf123132fd5e06b67aa4b12fc163091f4bf95858aa4d6af4281227d4eccf4fae41ad2212948c4c48cfab14fabc12ab915eb13853e67c24f7071ce22ea96793e39d250a933c5d5e2bca71075484499d5e53c5c29e96152cf2be2ee73c825d4e5495f2b04e60e33d4cb9294888a68b5794f178981de4a9d11f9287119f253da7c4089119e1acd28945a564f92b037cad225288fcdc6f44a2cf6af027cda7148a56a78280be895793e715fbf486891a2e838f7535788bc9445a9d3e1254096c3da2c83aa48692b7390949622971fa045c95dee74b873a2d52a722213f113d88153a128b8a504baa4e23a94c3f6227b45abc8ba1e0e69d22c73a221252b838f6974f814b250a532bf62f5311622f214f8f673c455e6b8988b03fcc51640abc9d23e778715793a7b036c26563d83f9ed5e0a61ec35bf47f3ec95094ea7e0a037c950942a7c8d2256214a5341c225163fc5cb108b96d0a1033141d3a06b3ecec8b4ba7c1b4b645c3e87f8bc1d3a45883a055ee75fab45684fc14cf4e95e2b42b4b69d034a753eaf2c4f61fc9108d3382057e4aa7cb69d2be2e2b49512a3b95a20a58a7d5e7b8494e0f55397e9121a13f175fa42ad032c4d5a122651dd7e4aa7410957c44e189857a44122ef3ba744eab4798292a7b1214f82b8654fc142e60a73a2e7957a243b8695f92a089299e55e53b3d16b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x201000814080000000000000000000000, 0x32628762002222000000000000000000) :=
  check 8 9 15 0x38ab57e9f1293ca0aa70ad8292ab5029e0a9f328ee4a8651dc9539d7e9d0795397e3d55a0408c71739c82a75a92d25432b8529029cb72748c153b312265694e14f210b529d5b137392a16b2129c1b30d56c4c1a66a957083687e9dd5e9116aa72542e4615392a1845c8fd495de1b52a913ba742053a4f95ead829ec1727b22e7596889c5dfa4142e8329fc913f60a4841569afd246261eb056cc5c368de47ce217506bf4f92a07794bbd0d0fd348bf4a4fd2e4242557e923134f92b1709586a2e89a5ae116a2d4f61726cc5d3f054ea242e4ee0449ee0a8bc7cf57e91a06d7ac154e4a8244ef378ba7707b77a241552234a1a92896ca51743512950ca44892cfd431231f3b94e1726524a494fd8f9dcf705095047cba693bc962e82afd3acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x201000814000000000000000000000000, 0x32628762082222000000000000000000) :=
  check 9 8 16 0x2d66acf15e0ba5fc853f1712d54895c956ae700e255929a5521eea91f48d57896a24484fab52a492afd3e44c25b4795849e4a53cae26af21a12f055383792f05434f757b3c2e489578244c6af2d439e4b1329c89bdccf01b56b2b6c925066912d55f053ea7cf7110af4494a041c5d5e89414a517220a8babd120892d60a5f9c52e52c6c1131768e633e832ae4b529c44844a957253cb42571f579b2539f60a7b4f87b07b5a88da5c1224bd1cfa7b2955e53c8444afdce111539ce2d4a92e50a08948abc9f2e4a73dc849c89f25c8dabe9e0f6973b83da7c1ec774bad4a50693393e13a5a96cf6a7040d0e4a4f86f07d5aa5cf6af8f80a6713488fa74f6a727ddf0511f4f88d9a4e70d6406369f8ba22bf67bf4528a557a0a5f852abcde11357a951a014e2ea53aabca90631edde2523da1f2545c25c7b92ad55f13092a053abf7382532518e26e7053c94be15f134491352c5c7a8909ef2d88b850504b94b4f3188498e267b97e49449652bf18dce08893e432d70829e5b310279c4d6bf8b87d2fc3ea24a507e9c49e3ea5c3f49e0653f9854a5a8612d52eaf82c6c1c2614e95e137579b26309b98d5e4a5cf133dc7ab841e8c3053e9ed3ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x20001000814001200000000000000000000, 0x232628762002000000000000000000000) :=
  check 8 7 15 0x21a5396c7b94f2b01a4f242a3e5615a8f12b97c361225e6b1624250f47cad4e9321a0855692596cae1221b093dd6a9f05ac367614f1b0a79194a8f959160a722cbf0d4ac29d099194a8f4997e01b4e7074790a43c250d08720cd210b3d84ad432a2d3f11047e62752c63606998a472d3665602b6631b42a7cb10f79d9b32b5abfc25a8b93892ab527918364ce24d164fbf4438439165b47cac4180db2d2da0d3ebf5280bf989a65a6315c9325a9f25a23d26319094f9ae0f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x20001000814000280000000000000000000, 0x232628762003000000000000000000000) :=
  check 9 8 17 0x107969faff04e91b2d2bce6428ff0e2a545442a5e921ec4891a6b2148f11146d237fa0b493092b2505ca2499a962282a2c2b64615a46c9456b8456a4b05498870b924c1d2526f053865a04ea4cf64291b23578850955c9b48d085234b24b50536ab6230920a7b81a4f695236222127bc8c4a895849fb110979b62a56b850a246852355eb505d3f622083a14925bbfc7b9079694a569fb1106b1b493216228b99a4a14492a74af07b568da9e9fa855ac844389d11aaf2b56a13aad2d64a03de8a23522971125f962a599984225265f8ad43a2c3485ca5e3e58ad622034c953a56ad60a02d8d31b276666124e2748d2fcd224a88d1d268b425c30d0479b4832b82fab4d624b238f9252471f2b68f87ea260a8384e4fda8a250735cb4d21fa8941c2d50ead22d0a036c169a4b5fa890533886d45a950749853622ff29611e4b2d97f070939c8a0c44ad4c4534d29d0279a56e56a2d122b49da751122d4b0d28e2228b1ad6e5c88f1acad8381126196a235109e9d22d4afd99856c941c46d2d8bf03f369514496d272b15a24c855f89ccb4da51cad4c40b311a6c14fd448569b54a8b938850435125294d261fb1f0fd4ea25065b10532842a0c714494a8b04ea950625b0d107a8cac534b28b034c16724160f4b449ad5f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x20001000814000200000000000000000000, 0x232628762003080000000000000000000) :=
  check 9 8 15 0x5fa4d23412d51215e9352bf424e1ee105f964ea0bf99a4c2d55e8f97eb74490e21c2255e56a4d4a15f372fc43e6252a1c9597e0ad97cc54e930652fcf644ade0a0d94397f2f28e93093878364ba895faddc30d0869c5260ad869c64e0216a69393afc8f36834a3c08527bf4d2bf25e1313897c214be2d9a40d6fd3290a5757893c1417d22fd06d08557a4efd434be695fa4c2784f57827abcbf0835792d4cd7efd34add1205f8fab48f06b23cea4683595d2641abd4b170216124254e22d7f3d2765e20a9d04ecbe0a2751670afc3d83a91b094781ad1b2387a9d2611a9723692a22a77f85bb8446dfe5b92624a88bfc9395a9c0850e18d9649d9e912ff3dad6422243656a8488b5386ca5e561b234ad5132f0d945afc2251607b2fa2d7e4e51108d4790943e5f2b53a4c49a728884e61e9301171f339a622b544849a2d7eb786888a5e6d2945a81ae5e45c35055ba24968ff5b8b75ac1c838a541c4722484c343ca748a0695b83697d273145afe2e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x1000814001200000000000000000000, 0x20232628762002000000000000000000000) :=
  check 9 9 15 0x14a7f042ac6468f0b5429221acda4950d3d56210d7ad4d212c54b0f07bad52e52892a3c436130f3dc1d8c606d9aa15113d61eb513d7b9ea56a1aa79188506933a3c710f53f83899d1eb512542836a032f7a88694c80bd4ad26c7aa9e463f4434a6f552c3e2e8710d0d986c94a62128f3d56a07a9c51e4293c7f8b8a52028a9ea21a6988ad5ee9f014c9ba0c5e1a4f4fd8f92516b3d3f50a2420a7848d26395cf4fd8889284b61b259194c24afd2284f9fd0a0f28f0ea1a50a48c949596c5c8b827d1f233f50a8fad60e12abf098cd50a19622b57bb3c928f5035c1cbf4a81c51e6b20d4a0f28f5883d4b66d4fcb42828f5287f13b7aa0d3efd2b62e09a16cda9126c8304dbd62f230f595a5c09a7348d224bb3c91867cac1b5eb0f2b843cc6cf0754dc5cd287044405b4d9d52325679ea4d9688891143b3c97454dab15381a4da25dea7ea9d2503a98c9f10b2598c84989310837ec94d22b5b288856cc44783f9b50656a7cb17ac5d6aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x1000814000280000000000000000000, 0x20232628762003000000000000000000000) :=
  check 9 9 18 0x1a49111ae107186c8c1c54a3850a46b3c2e61a16d0e21a717099e04396ccf969b30d023cb6715293a12167a9523050855691ae19298457857a7457c36462bdc3090852583694d1e224d625426aa5244c27121c234e22e50e679a45f8369a49130a140d643ccc47afcb738858cce02f512a2550a08956c34953890ed92781c48b2d05396a14256ad38bd41ad6e52b64fe09d2fa2485038a94a6198d60e21c4d64b919fd5f170978fa462467f6c95e21c48cfe5c91e9d0d2950e14d51e7ea14a24c60221c2bcf5aa9fa7f23e2eb50a55c89705c96d2e5fcb64a1054ac7e12083b64854467a954956a02e50e4194a4496c859998420c41a563e255b20ad92cc4e142ad6420da44a0c95234870575f9c44ac440b129c062a2766214d072fe4a2e423c8399afc2748d298835fc942d88f5fcac4e9722c91a3692b079685fa962269040506615b8a622b2356809e8f2d9a45f5f8404ca83ced6a8508f2b45f9197e2d416f498aa672310abf3885aa3485808163498aa1458a24a50fe1fd6a4494a1ad7e6d41bd483a027a8ad11a17d12529226b129918598aa6271a4883cb64222ab54ab662eff02963eff90a6a17f3588a0233d3b868295728733cbf11222572579ea0ca34ae54b051ea958479b482ab57ee145820e231f11f0701ae5f157087aa3e0b2b0e147833cbb3d4a95a23d3b210f54b99e1ea8f82c356af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x1000814000200000000000000000000, 0x20232628762003080000000000000000000) :=
  check 9 10 14 0x5694e1fca75784d54ef536a3423d6a8908d7a8911e48d578d2a51ea2e492a1456a020c6a72b4daf58b87aab54a8705fcbe2e1faf51c20693898dea57c352111734ae512b70b5429224e94a578349254693a7ea1453c4414b254a51a8289b7ea02af8b81c452c045fb8676691c226284cbc4694b018babe1acf15e14d7a95f0d8286cc151107fa681ecfe2965e87d360b0d43857c151113a2d62216a52c155f0d67bdc4b8949c33d09720ad95a97f07295fe1ec468889ac637f8f6a703d9a63e42ad59e0e142adc7b09896d117f848cb6ff5b80dacf20bfcf6a7041cb2e12e67a4e91208598cf49d5bad6421055abdc87907829c288adc222f71e57e20a694456a53b3e1a21488ad4a7091a9e5a12b969b4444d98aad51a4ebfc22c675a848d4eff9690d8890acf2020cf46bfe2a17f3321e914561a2fca709d34c1e5a08b4e9a50a88ade2e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x1000814000000000000000000000000, 0x232628762002200000000000000000000) :=
  check 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x10108a5000000000000000000000000, 0x12428552000000000000000000000000) :=
  check 8 8 15 0x1066d0d23952e7d0572d9068b036a3dde8724c08f11f039696cda9f0891e4ea4353e9504191e6d7784251e6d045c0d1e710479b606834f9269d0959188f26c11e637793e6992826e4a1e60e44a06e509b94a54fa10f4dca5191e43382f8fee54361e9345a3487896c0d0d3c93e43887a6c40c34a30fa869e52a20687c14a32553aa7087c349f97841a8c28e065d448fb0f30d27d2a0869e52a829bc5192b2506f319198693e1749572c1c51c0c0f31986bed1aaf07d3b8613ed2a10f3511a93458fb020e1e6f3ed1a9540d5e04350f332598482849c153a46a2c20e5e88bed3eb906f3c884a2423c8d3a8f2448455258dbfc113353fcb7093ebbd465389b434af0fb57a252a2bca3044a8e12839f605b4490735819b41ea6942c353eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x10108a4008000000000000000000000, 0x12428553000000000000000000000000) :=
  check 9 8 14 0x3742c5ba4141bd4edd1e41fe4a11a6353c8c14f2346956a395a5420ca333c340204ef254693b2f2e84da342364a9488d459a4894a827612ab08b2ea3546e504089b25642ab0ab869cb09a984ec241ba5137a548105137a12e5919162848693b0904ec6e129f2541e51a8b51c1c9787b1029129c5881065d55cd4b74e883039c1d12ab1bc44ac5ba952229f9082e52a58cd42052e206432f25a1032197a1e83097274ee106792e52b2386bec908ba5c9465092a0a35092a5d10f37a352d9484368f2b46e0a0a39e974908a31ee22dd2342b850c14f6414a33753e46cb69e1ba8921458a0aa125c13edd44962a3091a232b969ba38a44244ee106a34fa7612122b121f214b424448ac495a98245624d83c6c1226ea7e7e46e4227f1b4ac442562210279254fe58822e36814452227445cf60e2c61f2912a0a26b4096e2551a1076e9ac289069558c8df611aa31114891a8b2c41bb113a91a21e4137a5486847c7b909cd3a105319e49546a054f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x10108a4000200000000000000000000, 0x12428553008000000000000000000000) :=
  check 8 7 12 0x49c3482a5e07931a4d1a0f2754da541ea933e93a46b9412946c3e56ff069488691e52a21eff46c0c1e6560f267839fe0f241ce24e99cfa13a89234112639a9f53e11aa10da86c24236561e5ea4492e7d142274274a289848790c6892744699c31a7cfb0772861044c6c18e828f7f82f9e43ca24952760a7d09f11263478215113ea249d8dc25deab1053e848ce42da161243447a5219e0a8a88520e1b2504a64a597f83cc8e0a7d1259583ecd50d8d8671fc8720ca1224db097781f512ab08586818cda42a1b3584bbc0429b4b735848fa8dc0d3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x10108a4000000000000000000000000, 0x12428553008200000000000000000000) :=
  check 9 8 16 0x12f2551a508794bc35a35230f09508d38a465288c0c0f30f4d846c8b36c1c2127936a84a748adcab12f3ea1a0f30d4684ac8d331253e89586c3dce12b0d7d84aa04911214a9ec09140916799e87a9e60a8d81882a0486a0aef27ce503bbeca78688dbedde7921e283053ec44637097793e89097c8d0f2183e91a7920a88a24e6955588b0daef08d8793d27b0d4a84a9f41ee22fb77aac2561a08729ccc937d83e9ac9507d4aa431108f9f69f0581a7d729712386891c35197d839a461cd2a828f281879fe12e810429cc7b409e40e28187a430513e3da560648412b07999de03ccbdf684c341e60ee50f21fe6d7dbbe367314e1e64282824e566712b82a1a792252a2125d097c650291926909e43e94e9572c3c46e0a48dde848212793b8e30d27c957d8fb0f284c3448e1253b961e975583f926790f50ba89464ca8b024e667784891a9c49a2e1e0951a4fe41d1697ccc49c3df70d12f48e1216d1608cc267e7922c53c840f2815386945cbe1ee500b6772250e2255709398829f66545bbc0817d9fc15d4e7322ea611e2554e793487f836c7e0b090b6a73ecf7035b881a7cb7126415de819034153e7d2060ff035b82266b214a92112b0320c934fbec4f816ce3050b636a1c9c8e29f9a808d87cace3052552620b031074383d9c60a655ba2d729d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x10808a4011000000000000000000000, 0x12438552000000000000000000000000) :=
  check 6 7 11 0x86a3c0ba9f26e361cc8abae02888730e69b879f407f8dc8e1a21e08988cf43bc1c1a50b0d39a5556b512a4783ea6c42922738788c9cc26e3e1833591c0423c9b91c35d6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x810008a4011000000000000000000000, 0x124b8552000000000000000000000000) :=
  check 8 8 13 0x10912537a6c8903e9dcef479fc4d68626b43559250fa9b7b85a8b68f057a9a9c0695a9dd2aab8d9cc48c919be4a2228da4a5b1fc2464b2d08511194bbc21657252d9f61220446d2a731252d9f448e4add5a848c648c929379ba1234295c349f46f4796c43c6f9282156b3d3752a8c86e9a51e7353c0c4452242844914ba224da17c3ca6c424ca55884994ab208f28f05d4467a9282ecf525479a432911448fe4d956753e84960695a144288893447e125b3a9ba9107d9589e9a6068f5383f9f43e9ba89073428779952b3ea3d6aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x100010008a4011000000000000000000000, 0x924b8552000000000000000000000000) :=
  check 9 7 16 0x7baacb592a048901ee534d94f25408518e60738c96c6581a9d224496a6d0550aa9f3ec9b40843cd26f07355ad52a156fb095a3e062074551c251214e14f0f4da04539569510f0de2dc0c7353936195469121e048becb7034f8de0b70f5596a12b8d92b81c25468936cf41472b848de5790904da444891f21999bdee8d8af0de9513e57a45f61f689044c24a7318ea910518eb0944829c92631d5226504d4795e6f81cb45589196d362adee24418cfe9f29cab7da3e47c26677929cc8fa8c2acee4dbdc4f8a327c4faae67071435794e4fbee6a0672bd099e98c0b6674488d98d36a309b3f90f5786319d470795808f9b9573d8d847c6deea348dde13f330518eb2db0851a3c910d27543e7a45033a9c7f229121cd1e6f0a323e9ab512b06731a8d222132b1a43bc951e5b819f429cd22046f29d365183f9a51e2666f0d2b529d2b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x20000010008a4011000000000000000000000, 0x100924b8552000000000000000000000000) :=
  check 9 8 19 0x10918d4e0949f6126f212538fa634d8348de6e9ac7d0553c8fa4081bcb580934dd10a7d3b85abbd094480ef0986a14891e46a0a78ccf41f6372542455cde0ca8553c34d28f0349ad0210b0d848910651b9dc897d8650ca8553a7e065b040c356a43424a692d9f4109259747d92ad6060a63eca4630faef042994fa21a5b84c0c16d828484296c0fa652e98e3606b18c8a1a4b66524606fb4f80ba8129a43074d9fc18cfa26b2b8485acf47d8189bbbc4ad0b0918c0408de432d9050ab5868269ac7d20210b098682dc347d81a3c9553831cac10f9f9f4a79ac0446e6b090c13794f0d4dbac1fc249dc1be5a0ee696e8fa6b0969d54e1bc329f50a634883bbeca707741cd66f12137aad2a42410a653f9f492a13031214490a0fa6b48865084914ca5316cfefb4f84968a21a811e54e3ea12630813788106f2ae4b2b3ea1290c1c95915809358490929e1aeb4dabc96817e373510932c0cfa0c6b5079758691d606a73bd070329d54e1d4653ea44183293e896c1e12893583ea9d3608dad69a7d10f0792ec1cfa07d32cd6128921e3ca369b3f8630fb010795396b0d21aef21a16d4e10d539a4f2448fe4256a0852d8c71b3ec0d1ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x10008a4011000000000000000000000, 0x20100924b8552000000000000000000000000) :=
  check 8 7 15 0x44922fb24881a249560cb42ad024496a23c1556a4d9f68110f0fb57c0cde5aa543ac41e6aa340e12899e974405078d86328e1e40c8d8a34d8a340d13093ed0f0fb848519160e81899a6ca387cd47da0e21287cad364f91f152e881040c0ca377a3c999469b10f4890743c87c0c41d0331a455e2670f4d91e6f14647ad42bd0f31859398af0e70f4d93e47946ab9287340c878651e4baa329c4d4eb84a028f2120baa387a0e9b609f45a84cca33ec9415502a74d92a2bc57a7c55840c944ce565d3e8de90a6c2365d44a8e0e22a95495f6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x10008a5010000000000000000000000, 0x12438552001000000000000000000000) :=
  check 8 8 14 0x1231053c841e66918ec0db4991bad029b28c1edd61040b7092d4c68929d470305b1233ca1cfa8681ef15237091358dc450e7d0652d4fa46a3c26a5256a2dc44fa03f9945b889f612893184d4fa871e40959a47d88ad41f6230931a24daef11a0469cd6a41c0d5e4d94e25620c1ce0e7d4355f3903acc72b37a6cb20b581abd129504061a691d4892d844a12650419a50a409120832d888638296cda0da86c244b4c2e70832470d9293384bbc8a831996361098dc8c8386becfe0869fe0f2320d035781b5de8323c83a25469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x10008a4050000000000000000000000, 0x12438553001000000000000000000000) :=
  check 9 8 17 0xc219caf3b96440a3c23dd6578e6a728c3087b3ea220a2092831ecb28d1f4080c6c92634683a9ac6f18dba3ec8c09335485bb113b82a9742328f20cb62248336adc41abd422368d035c8e7e1ac9e39a361ac164de8d434a157a054e14f9198c3fd0a3f90709106f751c0c0919eb7483a070d88a0a0c66702bcab3d39c0c919483d82099d56578ff2b0374e729578f61cd2155c1cb210f5798c43cc618d5e7baac870889b67a08b114a54e828959234adba3ecf43ec155f03073a0a7a24a888919155e5b90e77a4857bed030af75a0e81c16730d348fb13590a0ab70af94a342bc39c1cfb94840cd2af2de22dd44a5420aeb4a8225d68720c818daa15b87da0d562241fdee3fcce8d097c0469225038d84250e7d28489235238293d1ee46d1e26b1b3dd127d4362263069428834690e0fe85444a18491f033cf63681c4523449b546ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x10008a4018000000000000000000000, 0x12438553041000000000000000000000) :=
  check 9 8 16 0x3eceeab1233784e49a1a64a6f12387a9d0284a6ca3212234de5b88498c7da34378839adf6dd1f6461ec1564a2466b7db7483888318471f72941a341ea831ecb27d11a27e7b7da841f4d60f5319bd1a5090aa740c0c1fd3620a8d07f2e60e7b9d66f0b948869879ee759f41248d4da9cc6112fb0855ccb41dc91122897d94edd9083eca724ce487883759a44ad233acde1cdf6b98685ca44418692e60a888833e841cb248914df2513d8787383848c1c2467edd27e8391840a450f14394c8622fb06f398d6a781a54485560848fa432132746cfe48a43291ba8691b8488d9fcfa63918890632c89121244994ab9a9f546174850ff05048914cb111ba09e4541c9486896a24a11f491229eb0981848512375223e9ac42512488fb1b06ec85120ca8914f44c6cfe5308ac8cfe1030d21ab9214f5376428301ecbb3f3f92201033d32a44d63d94241cfe22050a24ca7f0533f87d48848cfdba6b27e8391c0df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x10008a4010000000000000000000000, 0x12438553049000000000000000000000) :=
  check 8 9 16 0xea1e50323358e703091a9e1e08f37cb44b4df29819ce95035a149120e4a0f2891847f24483107449224584888a24319fcfa10935a1491873848ce3c87319dfe915390d04194cd2203239ca532514f3d602496064e5258283d51e690b6898885d4440cb3541512237293fd254699c22a5d3fd2546a227f20a0b71b889fe928a2872c83499c85106874cd25369f40f3294490a05d3cca446c4796d23113e850c949583ecd53d8dbfc3382acd68921cfb1136a1b0977896a244a48996821e67291238dc24ca215561127f46d0908996a12872ae567d09cc8e4a20c32a25293e88f13d919f636044cb4924506d4490a5b086a3c7d3d64682a528384c0c4ce1a0cb053e847c942ae027d446361112ecf44489ac6c8daad0320e22949f50d84bbd3ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x4018008a4000000000000000000000000, 0x12438552010000000000000000000000) :=
  check 8 8 15 0x9281ce869194348d127d4252f273dc17d1a4a8f712f2347d1224c2ea227d0daa12761292a8c125424ce7b48e06b701272b2c9f64e12747e06919f53e459422469705bc0c73469268b13e13f27819d7094eae4176122128f50844607094f84a427d06694694c4f846a850e23c87094c7d1a4f97427d131134a2c1066d3a8224da755093e0a12ecac1760634a7cff4ec2546c1089758b946823606895b8081959b4c68f20c8b50875c24b92120fa8f23efd449d4e712323cfd9c893a06fd4487373a0408f818e73940895c0c9194c6b1cd121d67323f0309560c8c1cd039aa2d728d4b81fa894e891a24732e52e84c9cf755823cda750694e9093a92a1239c9a51ac11fa3ac889f4fd4c4ea103319f49d098bfe3efd34881bfc1a5832346a2546b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x6010008a4040000000000000000000000, 0x12c38552010000000000000000000000) :=
  check 8 11 13 0x7ea2427b298f90d3f47ea24a798a04f51095194207324a5494a743e87d2ca9c8f4080f52c9fc8b40a74a75b95c22c44516895194e07327a549d0d60db0f459424ea9d02691092253a5c88b578a111695204af53886d1c7ba3d2e11ec10892d8509752e8b1122529729cb28125644a564e2bc2056e9d29c5082e89d95ca5025ca5c1cd2e0c1aba5e569508b4e92a898f9ec0a74593a419c86913945a9cc64787d12b4aabc8b29c34a74f594815e9715e9598ca40ba8b519a5821ea8f0734aabc3b92a408758fb2347a5c48dea3052aa34487313a3fabc8b2461c45d0ba8d9ee5b958f61ec734a93d0b211439388f73545a5d728d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x6010008a4000000000000000000000000, 0x12c38552050000000000000000000000) :=
  check 9 9 16 0x4781a54241c25126d116951310acc7d292e9a5164aa341a5161a45d4692a4481a51647c47cbe5d419129d84a7c2351611e7722c09b0f45a353a4243f92d7e9f48d22c2f8288fb35929169d091a74b62469d849fa3f516c14fae43d8469dd724083691f3d9761220492a3516b712e0f2f527e468d811240cf5fa9f2563e09586946908909bdef2b13595a530f0519e4fa508519fb3d1fb29348fd0ba409f52d4481951b355cc7c2426f3de567aa360574693e41a8c0ba379d49f205125cbf63f4f4580f67d4b84ac8a7d4aa044084146a8425695275020f64097422d028d1029d509a41753a4a88b1fa9f4b89d50845c3c8f974b72751ab992891bac3ad423e92e8b048e5665123444faa34482ea253a50a7e12af16e0718f9b4b71bd1a0f6468fd579bc7e834cad46ff2dd2a0f27b0379e4828d21e75822e1e79469faaf0da2563acb2452352e3487e9cc082978fa567b3d4f29d408115021fb1f3d9e412aff3d9161ed029d608204f623d4613e8f22d826d1fe0eba9a2c0ce978f9ed025ba741a43fcd26d51820a2c5196445902694ea3542a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x4010008a4000000000000000000000000, 0x212c38552010000000000000000000000) :=
  check 9 8 18 0x106b744abc94ad403d9cd2e9d538551d6fd57883bf429dfa14f534e96425cda3d53a895aa04b911a43d4e4d85c97445982a701fe775c8e31b172f733aad6a1fc2d556f73ac75816a81348409e51b494e61f435783f98c156b53b80d2611e55e6346c3cff16a0fa812342e64a7f5782364a6310ea74dbae460693eae422d421d6879e54ec1498304f2a722c7d0349e4c153a4cb51393e96aab1822625a9255e4488b08b50a9c891c4b53487114e933ea354613aa709d5aa24948b74489d0a14391b7ea22b55c974538eb5796e24b1b5a84d9cc95a0eb5494894ea064295048e36c15c92b11609334a2e56c151892ae44d51a1567d44a8c226520fa4909cd8cc72b92a432357825d272b73a7c1ce952c8a0916539a443c26e4aeb34a555e049aacd3250ab34a9d3a10f57a548f03dd1aab3180eeab8d9cca7739649591a11a6b558739ad4e695a81d640abcb5468a324d3a6960857cac3480814d98ca3a0a355e5ba2c9d1464c4f59189d738499468d1393067a11a34ce4c14da55d6a73c857a5455857c1d3e1a48d20e9f4e875c8c9301fcde635793b074ac9408d39c6ceb20d5e1d61c41661eeb499068d4ea2c24639d0f55cd46f3b8236719aa3446a2d3a25c1155669123928af379828d4aad5730d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x100010008a4000000010000000000000000, 0x412438552010000000000000000000000) :=
  check 9 8 15 0x2444652281a9cab0e7508286067b39c26e1e73a06594a824dce5d3dc4f8fb0a794b9ce6919129555a5c3987326d2ec1050d039ea85160899ec84508c127e7b037d848a7c12591c3e561069f81a54f7394fa09294e63909646986812a1ec9f41cde42fb0955384f52b29485f7037eabc4365e0972be5f0d206fd4a8e50e790bf4dd018d0395cf4fd4a9ca499480919fa4f037b9ec87091d661aa1cbe3215ea109135a9cab021e6795b74fd4354e21e731fa869c4f75581f6573d20f0d57a54d23dc21dce972ac4b9f4951214b8694abf45592edd44ad427c4d93e43dce48cf4da14e8b14e9f26e1a0c6917e899a7efb2bc9aa560973e917254dc3c26d160da717dc34136fd7394313efb49422e7ab5a2825d16126e75096b3d1f70d2ac84ba05a9a6068b0d28f244930af9180fa65a7c8c48cd6069f08b4f86d488df2111b7da1e22c6986cbcd60fa57133819335596a2d5ca690aa16a65349fe24447936693684896a99d041173f998e72f40cfb3d12f2a837a6c3fa2cb534c35eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x100010008a4000000000400000000000000, 0x412438552010000010000000000000000) :=
  check 9 8 18 0x77b040b58da069777881b047eabd3e8907b81881abd3e91116126fd348fd2471b24d0fa08910d225a65459722455f0325c934faa449872a255e608735c84bbbd6a0e69b0e6970638792e9ba2c9300e2fb32d15170d548b912e1f63ea5c3ead5de5785ab75ca890b577843d5e53b75ca91072a444fdf69743e4643526a935cbc5a81b512ef22d2e27c27d225ca2c979984596a53122738da1c44919819ca8683ea442465ae54355e5c85a92e895584b95f2d5080ca8b1ce86818feaf1ca8d87d22cd29b12d97a1a091a0844cfe663339a069754bdc394d21b484b944d448ccb034f829e32dd72abd224b45396a6ea12e540d422821b6127bbbce5087a2c83818f740d0972abc09f9ec260612e32d041f46d9ec25de7288195c96881abcfa7e99440d5e8345b041a4da6e8fa2373d11b49cd2fd425de212dd72ad5120ef34c943bd03849090d3033bcdb3d1ee425de72a072d01ea2ca734c348693d1de0ca891649125c9e22d2d091969126525ce5229f4499170da088d9de4f25e5e05336cf4136e54596b0d348b424e8b13334c6606025ccb41a193f2700cb379ed049f3e825e6f415ac6ddefd54a8c28c7e8e56ea44d26084f52d45abcb72ac24696c0d5e55bed12146571fe7dcdc711167d94e1de6f29cfb968e213337d0483bec4da9e1b451425591669036a5ca1968d273877d04e77ea440e7075793626d2e389567d5485061e3fcf4a1156491429112621f2b5793ec1116878fe045a09bd5e55aa57295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x100010008a4000000000000000000000000, 0x412438552010000010400000000000000) :=
  check 9 10 15 0x21c05955a5dde0229967a4925eaf4fae440d6a4f95e0fa7da5c3e8959f53e37abc0e6e74bc7b5590e3bd217ead572950e527d0e49881c247d06d84b05721de93266e707dceca69f08dbbce5978e512b77c253ea35583965e3daac1f64622d0910991906a34860612390a0c1467e91c0c7d7da7d5e8900f66d5ca5c8b172b5909462d43d8831ecaf5ca55031034b88357a7e7a12a0ab214fabc84ad5baa108b1de1e778ef8683fa542a83ba54899e9fa8b739f61124f0255f70d3b9123ecbc4a81c4e69523d6ae75583e9f7230fd8d845a24cb030fa09efb4b95e1167186cbc0e255459720af3fae4557dc8405f7785f81a261208b83884a2c89779949287f495de973ea8d3ea901167f8dbbd460feaf2d572022cff03578306073d3f5469f16a13ec12ac1567d93bd423f498da06fd51bbc3e84fa2d09519ba5ab9512051bf606af2d451bbc246af6eb95220ab72a06a306d4fcf43950edd50891156a30837e9463750d5b83e9f67155abc5795640cef21cb9368ab3e877ae4897e9ca2ae1a21ea72bc83b950d40dbab54a8284bb2f043e7a86a2cde50a541fc8b83884995de87a8c22c40d226b9e832a2c7f1167d51a7c3586f4a93e4d82da6cfa1ee519f46f47aad5269 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x100000010008a4000000400000000000000000, 0x10412438552010000000000000000000000) :=
  check 9 10 15 0xfa538fea303acfeaf2d4c649833b043fc933ca9c1a512b503f94e79318ce7d51c3c1827f1e48b5796a1827f19c0938798d828b089338feb551c1c038a2d82a303f9f48b51abc116c1518518fe7d22d5f2b83841abca77da7c45840a454e4f84f52221e6f7dabc2dc4b95e48a067a7aa9cf2037cf4f2a703798e56049304c72b929f622d4eaf039a5c9a831cad5ec1248d20e6af44ad52a059a5a9caf07d60a4a5a97417d223f9061ea3912b87a3e715396a19418cbe339c47d60cd4928404e234a2d829f1fe1fd425a83ccad82448112736095eb522ca738a55470323607d9ec944963e8b81a2a11b319f5fe25c23c166368f9e4faa33ed561fe81a756eef0b58f808b32b05465bc6dde14e45adcab12e116835794e2aca72bd6e1169d0f2a749cbc398fe4b8b73c9120e6af29ce260a549189107f9d9f49192653a565603e9a5262ecac4ad1f3e8895ac8c49cbcc623635a9c1a6628db04792564ad829345a8e1e16e40916a724a2bc8b95912102a72dc3b912b538a541f64a2320fa6795a2d2560823e71a3a1e915381a4e32b0fa98a24f55aa8e06e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x10008a4000000400000000000000000, 0x10010412438552010000000000000000000000) :=
  check 9 9 16 0x1e40c6a34aabc349730f3ac4a87f304af28cd22ac4bdf6af12e57853a5caf42a04c128c1464138982953c89f12e871e41e55e4ba55730d060a8c950fe4b94679a48af0fe5784fb0546690a35596e7983b9425d3e172b52ac3d4f2a38081dd723ca5ceb0f2a386bbc079306372d5196a16a11f3c8b27d2d62a0e2790894ab0444ad636a377bfc27c40d4ea15190213a8110351a444392a14e915198c4a8af10353a8d4215e9f40c53a8d23392c9820db2f10e39546a114e2bdca8194691146083519256ac18c8182a381cb4147035a8f57dc651210d779dc4fabceb0ef1822366d8188acf5deb54b803694e7f25819f6974f9ac3053e09f29bbd2e8702be1b373f8176066b4ba5572112a32d44656a112c151847a8c955396f030298e69d2ae362368951bbdfe0729f556973045cad48b10d101779cb235a80e70d5ac6d5621e81539ac22d4e25c3ea7d728716a4484fb041ce1ab55ca55cf35 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x100000010008a4000000010000000000000000, 0x10412438552010000400000000000000000) :=
  check 9 9 19 0x1250eb5496b0141c0ca979984ba2c734984e92f250975496e8b0694e82aa0d2eb572c3c10341d1613e897dabcab29c2086348aa412eaf818972a4e745ad5fa4bc1f68b46d530743dba20ea9055cf4dd0f645adca92a8b74885bc1deafb073819227ea9c48e1e2241c4aa570fb449fe7b81ad53a21e2260683abc9d1039589b2670743d03508b621e83a07453f499904caa909f07b81916b74e84fc0c9ea8441e069d5784f4aa4507f8384ec1e0649a7d52fb206206b77a91640cf54b95650880a1e818e6970dd2aa3d52b52ec841f70357840dca7d3f413e657e90327cfaaf489820faaf1ba43dca0f6fd81a9d6a00d3034f9273d92849a066545881a3d6a5d081994b54592240d3e7d10f46c9f9f8a710c21a7c6f8189190bf422e0e0ca8b23e3625e9387b75526b0a1024cd2a126d528b2e841abcb711f1bca757c0cef1034793629c8b4981a516116fb81c6424d165d9ea42a97e84851608b29cd29b25c93879fe142fb4ccba027afb87a4c9b049a9e1e8b34cfdfaa96e81ed06af2841faab8dbbc7eaa40e6e5879fe7e83f4ae730ce7b81a9d3a7913a1de9d5b9ca60812e53bf517215a93e870559cd3a247215a857becb729c3ed56ef7e80d32591d052f0fe5798c19d82930913ed3a6ec846e841a46af3e839ccc93538731dc1567334a748912edd1f56ae5878af16a03790e467d2d55e49cac21eab11b39abdf62bc892dd6b218389d27a09f8fa0e48cf52b3e81ce373f2a639c1df6af0eb484f625c3acf69d27e7a7ea9c12e731ee3e1ccd212e7b1c4fa11f57cf423e731ecaa34a25077e8224ae349cc2dcd27b4ead60695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x10008a4000000010000000000000000, 0x10010412438552010000400000000000000000) :=
  check 8 8 16 0x6b53c0c1ca21d3a5324c915b9fc20d2a4050390a5c0fa832a606af12a908246724d83a0286d045a89b23d5243486a36fb0a93e8a95a93f41c3d2e1226b26c10d7dcfd6a3e9d68310d5a8fa6357cbc12ab726847bad8217c81a3c36a9c9d5a86b2429b09ea75484d0953e94e635795c1f5ca40d5e6084a9f425d1b1f49340d520fa8357bee7e5391e9f0fb44a322554e2558202756e53c8633032556a15c3e92325036c3cce11eb529e3629d3b2110347956f754bfc06b53c65ca2252a1319e93b215484aad40b50a149ccd165d90aa60e0b545c84439f60229c2cad4952a61ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x10008a4000000000000000000000000, 0x10412438552010000410000000000000000) :=
  check 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x401200885000000000000000000000000, 0x12428572000000000000000000000000) :=
  check 9 8 19 0x16ae705f9ed4252a8c49846ce64a11a8b5ac3c234de1e54e5ac8c04698d5f37494a74d844bd42353644abd061315b9752606f4694aa10f552a6c578af4085cabe4a4b489425ea830ee14a1051b3992a6e44850cbdea272a52249d1395095e4eae433a9e56930a72966e14e7949849cb449c953150846c3c424ca4d93144cdd5e049cdc8384cbdeaa3458295472d4e40b728cf28d9ccc525044a0d5e24a9ccad3149ae52b1702364b27034a8d1a14649a3447846cd64d28d16369a54a58cb414a6f26e2e8d96226c49841a8d4a5aa2c419268134abc14f2752bd672025526af2c4a39cc5c1266951846d172ece55e8b14620d5eb5448a708d929258b9254a893a4a6945892a2e459dc955294e9312b4681bd268d20d2a53abd730d0a30f69d2e82e56e9d2125ca2d1a0895ba744ea9d0228cb727aa7051ca56b0f06f46c5d2a08f91a8c24e1ea722c2e51b09958418835a8529426d2754e58c8c4ad3d9c9124ec3c4c4f7177a80a7499b5421232d9b54a102af28d1a690699e853a8481095a2cd29d0822bca395a361f29091926693685b9273f4e891a8c13520a756e22d5f3f46c245b811a5334a4d3a5295e14a8316b0f458af24d2ab99284e8692c5468905f9a64a0a551a34b114f3d958a32fcb50a57a8dea707152a342954eb193ce4274a53b8b70699ca949d4596a0a59c9a54eb986c0c3d44a4892e51a4a4f7034e94a50a2e0e68720c8b106a5254163234793a45bd491a8416f0992858ce4b993a5623c4ea0c952c647035388714e9d04698e8e89252a50a39a4a54188f0eaa74964684c0c45c11b1744ce4d294a4a9882267298c5e12a114210e58c8d6a45a121744d65e75112b72c4a58bbd546ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x401200884080000000000000000000000, 0x12428573000000000000000000000000) :=
  check 8 9 16 0x14ea124caf1260494b35b97a4d4314950e5ea0bd4af8787eabc778da2c06f4aa6d1a1e43ca747a912af0b94ea542e53a579122464a11a55cbdea8b498489129323444a54a1149424ab97bd52551c5c969ea1728d11b3ca6d5e24679092a1e8d3bae44aabd2622422636af3d4b151c34244b21ea7324cb108758a8d4e2744e502468a32751258bd4a15a82354208ba3a353a97a4633a4c2125f245123282465e89508489420e27544cbdeaa38bbbc7a81e502a71dd3a44892848c961f3f1220f28153c9d1648c2d5123cc3d460489430992a4f3f0a3d366292c5d433d83d673234240a353c8c37c5d099ccc416b279cc35430a184a5227a8b045abd2223c29a4c7b21e8b4e9dd73254684356a579ec77a8d6303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x401200884000000000000000000000000, 0x12428573080000000000000000000000) :=
  check 9 9 19 0x24640c55b9d6a949246910348d4e0f70339d6a9124613b173488d94846c0e12a112e0a68d09d91a5e0655852897819424145811b233b94273a5c910a21422897425717379a5269d4aae414b2d058a84e74b8e739a56861371709d2d4ef0d91c6c1cf2712ab904dabcd25a841936af9c841abc57a6c136695794e52ce52216a4e9a411e6f3ba557317928a714a083579dc4192339073a74af4994ab98bc96064542755603bcb490cdd3ab92ad271740ddefd02c54f0d42448c935396a84bd67208d49a8452afcb59284bdeaa12241e542af12d3f5127507ea455e44a94136af29e722bd4a0a5879a42955f1b44c3424448a4c3688324d1a3da854e7a82ba950926c4d8ca912d40e51a34a841c4ea17d26529fa8913508d2fa4ca54566e95c3c46a0d5e25ea113a8914a2726944c342861213a7120d12f5495571725622448a34a5419174ac4ad1aa72d424d4325878895fc0d162343f4ea45a449287a9a4da4e87ace51aa106922e91bd51a5288f08b9384c4bf1748d0997bd45062e849169344823cd3172730913184849c5d16f550aac2360624a7527542b51122d5ea3ea1206d919a47d42672b177822d179587d4dabc15e8d24e467ea9c1e4ea0d2bf52a449283c9d43c8d2a70d2b5958043459a6567b1d57ea11262370d4ad5e1035f9a4930a5948d2af45827496695aa252aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x1200884010000000000000000000000, 0x412428572000000000000000000000000) :=
  check 9 10 16 0x4f5f6a943486b9d4e730950aea93995e14e534baac5492d8081ce42984c72310942ad40b555c8d0a1cdcea986a3c53a124b48fc24b59192108396c662e1eb0111a4d67240cf5284ba40ca136c240d3034550d3c82261a50a163723042c6e2a236891131f869eb177788bc6d010439a4da3ea1b1f080a13153c90d21b0f2ac809090939ae6e43ad42ae8729a9e1b238da150354a8c1ea9b8b8369cd17819de1f6a11f62470d2362e9b08d7da555e284050abe3303434f68122e953bd6a039a454e44c64226464254208586c5dea81bbd46b70895194e087d35eb1911e0f67d53c0c1ea8f538790a524bd437a3c3ed5e53add1b4d841a9c464f2246b75791f9ca369b8bc3502091c351ea720248e1a4250d8181e6470d425eaa37789ec3d01041c7e7a96c0c0837dc5d0196a1a590b516e57c0e5223723869f6894a8a711f034050908f5390f21e48e02af4d9467d021d46a73ee1e3ec1cd4f038c851c7d0384cf42151e19429e36af4d843a9d4608f34a8caf8bc3552c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x1280884000400000000000000000000, 0x412428572010000000000000000000000) :=
  check 7 7 14 0x48e1a1722057e4aa0c8b81c9481812a6f40c5d5e4bd7e22eb94985fc34955591611753a042035990c0c4352e43506ab22e45d528192a93389191171b2370d049aa4ba4ac5c127198bc0d1efd12a0814eafe0653854a552f45895c0c23e32a910395a5526c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x1200884000400000000000000000000, 0x4124a8572010000000000000000000000) :=
  check 9 8 15 0x15e79224404ee579eab723c405ea578f5202831ea494891b0a380add1f3c912fd046a4c2be4aa38792d03396e793b88fcbd5efd90a548d897a2c45c9492c05467d92f29b0112f2fca392c3d8205fc04d31f3ec7d91f4d84dcbd5647d7f1b11b47ce32128dfaa90ab9782ae868b3b88b11b3b845a9deafd8a87ea9d250a95591f51c6e02ef0952667d94f21464bf7e8879df215b90f24a2a4ee9546434afd824643050646c7c12f0f95887b04a95fc95470305cbbd2e12f49c955229c54c961a8183b88955c350303ca548986abc915b84ac0d0d037c3cfb54847a560686a4c0499be4b0f07d92c055286a6d82106c108d60bbc9508f55aa423ec1778809a55249457a36067d51c8c12b0392849c84951721de93102ab3ca744bc952250649abc0d72f5786f12f41abc3483b9e5069d5580fea92be4245067779532f499c412a690ab9792a9340d5248a3dfa2041023b94cf2ab40c256460a7233babc911ea0de6b5783be424abf66601bd22777da56068b5b8f5041a2e32fd25e1270322e5a0419dd3657cbc97a4dfa869e411aaf318ee1de0625e46cad26418234f27724d36956088d08d4792623506c10c12dcf2448304b722bd46095644a3e2ac55a0cda697ebbc3044365679208c14d881a1b353f5129509b4686b26cf24484a4d2c10ef94a244986b5796e2b9e5fa08930633371364a9e43c9828d8781a5124b08d248869949b13b96bd4d2c14183d5065708695e1e08f77d05fa8955a2c0ab8aa2c458fe47bf50f348329c460a3d261fa6581aa54717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x1200884000000400000000000000000, 0x412428572010400000000000000000000) :=
  check 9 7 17 0xaf4083ca056e26caf60cf4a316e0f2a72ac3ca8e021571b156b70f2a33061aef02bd1640adcc1434f20b7969ea5905596e593c9830d09b05594d2b26e72798681fcf260a4d1b1569b9eab784a2d4717060a04b99e9463044252210480c2582a381860c0486a2429cd6b977826e4a81040b061a89081ad51e43582b94a815ec1418c102fadd0284abcab2e5265d092a1ab73067209386844a0c9360abd729527214e45c66064643bd6f2f46e121242373720d5e81c258205ba4e12ef25512a38b85cc342d51b40824ab54ac3503275728f022e935ca555ec173cd42764a42556206815a8126af97cdcab46c24aa74995f0f024e72a7494b5089579431787a542d5122d4a7426568084bc7dea22c36a62a192c0c7a91f044bd4a1274ba1ea9749cbd2508950c6e1203494cf5249173906b92916910ca7aa12a153bbd460fb13a57a2d272f0fb49a548492226d2a7aa8c9e849abd2a09d53c64f521e8b255470314e127170e61e527094ea0628452d37978898dc250351bbd6e16a3ed26af16aa30b5928a12bd464be1207b4acb5f7170874e91f02ea2e3e2dd430951bbc2041c51644906955793a0ef969069e88310f959c66a8b071ac88934895cd5254f6126d22e2d5129551c0d8329 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x1200884000000000000000000000000, 0x412428572010400400000000000000000) :=
  check 9 8 17 0x57a6cae43455c6d2f4786d09555ad481844a561aaf21a40e321c5129d5b8206125527d92c3d1902d637319ec358248c2a6068f1033d8fb97adcc121a1272b10d6087b5ba6cb227512958b8a917e09b5397e5aa1d530d11992a3c4a8a75489ea5445afe067ab05ce23617ee745e07250127039ebec5092ab52e87ac5c22e0649a9c2862eb53681166949c5c0f71590a2e3bd211eb2f0958bc9526fb08b29ce61f69322cd224a951e4f7034eadc29d264962e092cf4c69b10e978f2932fd5224c22897a4e1ea93bd177d824d520933e9ad4f3d0b59e873cf55e9527416a5ba2d3a4792abf81b0415f1b2ddf65389b0b748a9c4eaac2dd22af4580af97a6c9329d831913613653b067a26c8ccce5f1b01cf1f4595653c6d0138c85521eaa70ee29deb150b73b9568fc6dde0f55ba6c54aac1ce9126e5e4aabc13b2f8c81e5569d2d5eb33048c854e1f4f508f97ad556073c84ce13725978f50f29d2249b3dd8d5e830834e865549825b9560b744abc47aa64222c48936af2dca73585ba9caf0349dd6e41a74a93c8670ceaf304b729d2a938b8af29c22e9d5b82dd26911ed4e1f73d549e414e7b8fa543d873a3d521128b3d4fb5784e9ed4f2181bf65281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x21000885000020000000000000000000, 0x12628572000000000000000000000000) :=
  check 9 8 15 0x25e58c4417e7ba94b1368af46c94a7057924ee09799c44af0de1bc8d57a4e6e4ea5413b2f268935397e0bf409a52f0348ba6b9ea5e5fa7e221167727cf709d3b93e7f25d4a2fc1fd4a7d0953b8811755e88c54204454ff234bd5e29c539f45d256233d0693f92e31cb562126a74944086b2fcd22125d4fc442767d276528887b9a62a0febf2565aa502da945784a9fd0f948529fe23153e829abc770fe1fcfa11b99cdcbb119e8454b6af07d3fbfc91a664bc465ab195aa44e888a5ab19180f2639792aa54448d0319e65e18d7e8112f31c6d16126792fc548a54a8a524d7e589fc4087e83ca05eb2f102bf3187941a2e1e1fa8311a23502549e43f50243d1a70a543c88305d549067d3fac55f1710f348792556e8489303ca0d172f0febf3dd4a1093992f96c6c55c97c6cee4b5ea970b7112a9204b620265254feaf07f8782e9fc1030f41bd55f1758854a0420d1624d5e4bcbc0a526ccd52f70a52a454c949f99afc25d061fd124084d29d52b112e0fd97a049f5796e5894a1626f54a562229c266b72bc9a2668b418529ad4f2f048e128d1e4eeb104cd16b729692bf04ba9cb70838b926af9b82373f5796f37275123ca55c30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x21000885000002000000000000000000, 0x12628572000020000000000000000000) :=
  check 8 8 14 0x12b0fd8b87722e1a54a52a50fd54a2e10a27d129786c4440d4e0b66908586a041ee6e83a7d5e0839a484a7cb7115489722252aa410a978894b0d979ac40837a34358eea99483599c83a2c770fd388eea903bc5d161fa869ac7754cbd4a2e486896c5d1681abca5709e4113175783cabca7038cac379e48957a34a9948a103fa865615e6f44cdc818888783bcbd16818a911a37ca55e0e2492e4cf2b0549be52a0a720f2675c82532b999fd03206af38c1d4a07b236572527421eaf448f220e9d5cc35c29520613e0ba694592b11509c245c08b074a9fc9f1033ba5d4abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x21000885000000000000000000000000, 0x12628572000022000000000000000000) :=
  check 9 11 17 0x88825653033dad4a50a613f43e5291cf4ba04ce2b4d25975de044cbcc625e7791bd4449193c92ae1081254ba730ee445024aa961ab10465eab122242bbd2e0a5509e42054ab181a9c4a82562ea529ca1879de0a5509e49581adc2d5421eab14b8b107b295629786858a9448d620f55aac60697408b50ea22f2946962894aabc2961a14a295625ac8c8684450244c35624accd2e1627b0b591cbc14a5d9787a87b86ad5631757825e5f332229194aef7b891ad4af0a725a65224b67aac49510d88886ad4434ca0752064688cfce625d4a5b16a86bd56253020563199482dca52d15e58cee2215eb18b9ee069f12a284464ca83096c0d6e57886a9c2055e53a0e5e7910681a554a5f91543c069539ae7a029c3c12c9eb51bd3a6904ec94d29f5fc0c4188da7c81aa4d63cabc40d3e4a8790de9557881a556e8d1de578833583fabc1de2e29e06b746c3bd1743c861b54257cbcf20bb2b41c57aa49c9e52aa59490311b3aa9cb725c54881aa6129f09baa4ef20c41a7c54abcbb2f04baa4892e4833a8fd12ea91075bae54a9511b5092d3f55227c32a5618d022253ea9254b7286660ee751072fa7cb728606bf8890d08352adc4babc11ab54f94e04f9b4204a541c3e1b53979ac8683bceeb710686abd4a45d0f052ae65f0d539e44e8af15eb992a2215e891e42bc8a4eae61a951174fafdc28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x21000884080000000000000000000000, 0x12628573000000000000000000000000) :=
  check 9 9 18 0xf323869fc4cd561214ab844be4217e710f24a99c2fcd2469fe2e8149c3c484bf8b877276ef0673ba7610a8796b86662fc1dd0e4ab848d49a2c08937ca421e7194afd0252812238ca4f63922e295de892e40e32944a55c21ec0f24a9fcf648ca420477254f223290cec4a4799092b173db848d49c0c4a80d2673ba54a78781b54f098181dcc60693ba548d87a05560f50bf38c0e528106999894c8606e10e19991a0d2e14aaac09534bf622468853d43590f1140887c44f512b0370a9d16b508d5580ab2ecbcaaa526d0624255052976421748d58c5e0626c4693683123a9a4d1b1620ee9b242a1136509e46b01e4ee5b5081de1e5b2528083b96e4a7aa2a9146a1ab14190f0f61ed3a70c840fd36791ad271709ea45623c806744974f72149c0d022343a88952c841bb410e12ecbe421132f089379ac0d2dd52922798ba0c838375c2798b91a3f88908d299e46b87a4c294ba4843889387ca446dc2528a57e91b173cc0d161dc7907935891274df170793bc6c43090a6d02ab246091529c2450219a47922a062e4a46e9e4b190822e22dd3f4296470d07f6e82ac85297ea1e8691a0bea514afd48c5d120d21026f9bc5c0ba779789158c85368325222e2270891d4c8b868dd28a892349b454234fd0d69ba0a2b0f8ba4c8b8fd0fd44c5d221fa910fd4491b1710d70894ad437a44d246c1d1649c0d2aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x10061000884000000000000000000000000, 0x12628573080000000000000000000000) :=
  check 9 8 16 0x1d44aa065e3da9c237214a83d4c68544aac254f61ba554f88b0d69f21c9552ae446c4a67e8dc0d121021ac55a2c9f49c5e5e27c07b35a050629e7b81a4481849936552950225c930f6912951601d69f172a9ec214dda7c0c934fa24b990855a04b92370d0349dcce4fa0c4d819d4b41449729313e49c0d2aaf035a44955790d3bc486067b4b840d02dd2153e0f6910485ea42cbd025ca5cbf046dde87254d21ac870d2851ed02a70694883d9a4b96e90a9f45885086bd65e90a048913d2ea5556b501ccea4d978254c67553a063484acfc134953a8d33340d7e1942c9ac690d644a1c95498206424ad04695585f8fa489d40c6972bcea194af4097f2f12a4a5335f94e69099afd212c85cc8481afe3697a7c21a652e933226424852f4392a9306f3b8732428b5f9124faace217e55a2c2acbf4598c9310324e5a24c719789ea4c9b4392a27e35a368b26d7e6909090e5f9ce362ac17e7129cd3334595e2fe0649a7d0aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x61000884000000000000000000000000, 0x10012628573080000000000000000000000) :=
  check 9 9 14 0x22c1ba5d0794e9dc6522526a91160d68b7a832aa526a702748b212562e01961f3d22d4e0615212a438bcfc1224a914b30349abc0aa454a9ea24cf504341abe2e1dc3ba748b0d69354aac40d3e09f9dc855e539032067aa7c27e06a90b57aa9c27d060f55a9524510739a069f90abd1627425cca1064222d0ea929c95498f5236dd0af83883ccdea4fc845792677a55567104ac0d3a2369d5588bcfd1b053c5e424ac0d6a143419173f04ec667f0305d5a93a139488f5224bf1741822e871749822e0e7ad0d3d4ee0721579ec24d5e0a71ca751612b0f15e932fc8b819de0953b95eab1079086e9ac8a254d20ee2463244cfd2141e5e935490313eaf1074f89fa5caf20e9f819de12f87cfd03484486070754a4c57849abd0f25d5277aace224c8daac8b03ba54d21942526ba5c3d2681aa41e43ca04374ee95418890894aa5ea949abc4f84fafd2655834c0d2f236ab2fc9f5483b897a7cd63ca0c1ac81a7e422252a93579c62ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x10021000884000000040000000000000000, 0x52628573080000000000000000000000) :=
  check 9 9 15 0x7155a54a12fc2adc2b904aafd42375562843be5e90b84955c9ec08b2e870b7428974c68955a7c435ea96903848449b5220ba955c8254ef24ce4f54240db4377ae556b10a108986a5d064d840d425d4092f206f72070f0812acae2e4a13dc85160f54184997c2acaa834490208370a24916ec848190691bdc48506b14f8225069f0dd9793e9312655824cab9c9a5ba3e9c4b10934f9621232b93e58cfe1a9684fa25bb214aabc1dd5e255031ea84922b11d52e3d484a846903fbdcaf348f584ac53e2e4539d48114e69172172973dcc6254e61425ca5ca7819ec4357e286121b4dd17e8134a7d161ba3bd623da5c06986cbce25ca544a839a5486bdcd28487b95e6915f0958a7d56b517e10ea14d88b55886a0421d429b08b38aacc62bd261bc21cbe4a8e2bf29c2fd163e8399ad4e4aa6c16b0d38936ab1071572f3589fa2c53c3d0e071839bd2a93348b502fc6f3b298389a47d1d4c7332420391d4a73b5fc0c3dc0fe652e9ce7a968205ef2303e974752a83494d03339294e9b01f47129a2e66579211c4e6ab242934f81dc1cd12952ac8562a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x21000884000000040000000000000000, 0x10052628573080000000000000000000000) :=
  check 8 8 16 0x21a412462f392461425340c914faa407743e1a77916793dd56539175787babc21b2f9ca12ab2e48b9aa341cd3e0349130d2a646909cd6a0909de772983c9dc89424c7234b8243012a4ee0fa9f254e72357ac42067b235720bf84cd42866b255a88bd0c4b62f03578235164093e4aabd36058bbe13351de4d82c4fb353fd6a5f92357c952d10925a8b97840c8425a8b97ccc1dc9558c8d2e123909cd5f0d55b8421a4d5793a2bc24e1a9f2755210f979eeab0b955ad409f55c8e363dc399e502af468112a94a93e7310d172952a49f91abd6210f97c3446d1321242b90814f92127d0955ad49109d9a9024a8459024e9ecb127e4213e954bcb116290a5e7986abdc307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x21000884000000000000000000000000, 0x52628573080000040000000000000000) :=
  check 9 9 16 0x2698c921ba134e6495597e810499757ea124427cfa3692a06d50cbd21255c2b900931b4dc8446ceeef3dcc6007e499098d369527ce612a9b24496a1af72e5094185c9233b81ac4040c564209521cae7a8ba18970a143844cf52a5fa2c25d3e4a82e6424d459ce367b8102652867b3750c90a5e55bdd0627e3dc84ac4b69f08cbdc952c67e97081285ee173211f53e4a94e8b81ad416b21508226428b09b9ba7ce60485425da689b45e1a811452d66a0819e93e4211255112dd1ba1dcf55aac62e9f41822cba8127d260815a9233f116224a10ee5551250b762e94c8405d4093f3f45d6a90ac40815aa449728516f781abc4a606436225082a5ef030a990ca56a5c8690978d3291cd024380fa4e93e6607d9aa0607294fad48186927e2214281ca53aa95f88d11a46d3e259cc2a502222f73486f4683ead5294fc0d5e03fa06526927c4fae42754a40a223493e2843290f1137516045a565690ca61e2526913a9f81aa44a61e2942a4cb2f08b81a7e422a41be1a09181a7ca96ec84d64bc8d3c82a4df1123425669abb852912babc8d2aaf49813e46ca6668b12170bdc4a89512a90c35c30f08b27c8da1f29408935290f3dc0e7417bc3622a90f53982a623210e6954585cb85237bad41bb214587727c254de4fc844fad64616b0d27c2052a4fc84e60e6950a922e5e3852b0f49abd5609ac8526e10f539aac1298bc0d3e3dd56b524225f0d027643298da7ce605b4491a5d1e4384469e62e8b0489ae2e9f49815332c5d3f211e40b96ea456a50817d2689011794a24be4940a84ba234205424a4176532149b84f20ba6ecd42d52250c45ee8b81abcf707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x201000884011200000000000000000000, 0x32628572000000000000000000000000) :=
  check 9 7 16 0x444fa4b94c08f929fdeeb507d488246c1349e4974787f084c45de8903c916125a8792d4fa8f25cac3bc97538434d2851f51e2567d25c95a3c898882227d33a241a4fa399128f6096c0a73cca51e0b5a3a3c3be1223d6aff258449fc5729c29cf25a83c9f43ead50925a3e4621a8f0dd44ad525073488f2a74b8948b56ea240ae85398734ba9c29d222465329d0a21b0929cf213d3c974a5123539a4fa8f2dc6c07526a9c7d488ff01d66b4f91c243fd4e47b950a0fa916e8855a81fea73aa447f4b8ff11ea745c20317538dd4493e2527fa9d224796c10d53c9d0a488914f8794849494e295bb5716a8494f274787d0ca69214b53fc8c06d9ec96120ff489d54e0eb095aa5e364252508e4d60292c5c07996c5d092d51e4890b23838434f28f252891f5821130945c42922a708f42912488913e83aa14348ea915396c488ea44a5c46e127291234ad6226b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x201000884010280000000000000000000, 0x32628572001000000000000000000000) :=
  check 7 8 13 0x16d1e830529852e043646694296d1e0694654a9494d0725072a3c892d872a3c4446d96a948c9ea309ac7b41c5c888489126b11f94a0cda30485023e4a7535a372386c24418399ad1e10d84a3c6542ad410992c8d0a2d4fe398229941863684ad51e465067a836994b5032916327aa0cd615e91214833d4f67d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x201040884010200000000000000000000, 0x32628572001080000000000000000000) :=
  check 8 6 13 0x2571134d25290f594912224f5419292363d51a47c048329c5c19d1224b2b86877a252b1de359060d72b92914f54688911b44ca4496570d1ea23c892ea34c6214890d22352e5b96c4a64a12535a0f3546a1a4536c2420c8f4b9254243aa3c7aa0d4213924725848b26b2bc39a3d1a3d44362291bbc88b7512b50f60e691042ce482849eb1722ee19a821e92a46521ea918b96c8fa2e7b5b86d12b2c9d436a128508498cda6ea46220dd3aa5c8d0e63ca444249a236523c9b5fea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x201000884010200000000000000000000, 0x32668572001080000000000000000000) :=
  check 9 8 16 0x7935a348911235a0c0ff92a347935912111449ad070910a4688d215421a460a950614a6b14a8308094a7f91c6e2e2148d07f4b90aa1224838494c468165231b1254690b094b813c9a7b1fd4212226a5c7f4194a6103c8833d8b67fa44ce429f44a51a428209c297509123e8429ac7d22446906449142850a0f6835b8949aca14b9125b84825723319fc4250644a5dee0b739a3582b527a4960a07d1e5224698e562444b98c2125b48a34849170af0991a5225dff2510992884a447d95c44c1358849ac84a347d12135827c8c1ae46750638fa32b72da440b684a34822343c9d522978d82dc24196128d0fa83095bfc82973da9c868469226b20e4a46c3fd1a5b24a7b11b469fcfa25c910b73c81ed6e7fca4244d7238da354e0893aa5c48cff8d9fc835a823d4e448fac107d2e8b7829ec0919ac96129098208d1f613253060a708f73064653ca725c479121128f3eb042aeb52167b0988cac5b88d5391e21b0905d08946cd61253ca4a510a1d54e869095ac452e07928a5c7d1fe471b3188d22444a0d23046ce52e306466b0653082dadd113fd4e7b089889237b91f0f7828469ac7d94c944285396cb5091226ae972167b1184835a25832b035c24a79492906b8496b35375fe06b84888a24fa670915b8858887b7fa9cb60ca7f9fe4627aa73849a83a90a6b2267a86c241fe949ac8984884a14752256a4b03c9d54e44a44a54bc6cdaef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x201010884000200400000000000000000, 0x32628572010000000000000000000000) :=
  check 7 7 14 0x83cae12e52540f6a11c6961fe1e13d0621e714987952a2c4ac8bb947b20a95117a5895c14f587a2d26a7022e0b3941cb2036c8e0ee584817c834592b29119aeb9484c14f51197295e84813cd6e52560e8dc8c3fbfcd2b51ca22f2d414d222f2d415128684a9f420b4f41e368b06982ad5174669609d36cf5233fc3bc7195c1495c3612c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x601000884000200400000000000000000, 0x32638572010000000000000000000000) :=
  check 8 7 15 0x12b8da5421f2b3d69292849c3ce24a9064941c672391a420c925d50a2c09384cae4a1ea5f1d52536821ef59ccd443cf59ca4d162741952259049a2c6d9ca37091252d88d94cf53692a06d49ce516695089309393a4695c2422e3e1a448cadfe86a471b3ca9c3d62e275de7f92ab50da1426d425ea32853cf4898d92a2125f0f5489b489112953d853087ce5ea32a4516b7050e5729298658b898ca4790f2a512b36939869a51644838ca4868da6906d34a256a095c6c5bc96ba4f420ce2af9aa2c9585138912117459c483224ba0299a6567149a7c13d4fca63e95891a3c714aca1929b612c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x201000884000200400000000000000000, 0x432638572010000000000000000000000) :=
  check 9 9 17 0x10946c938ef4ea12a72bc20c6d2d87796c93c6d4e57a841098d9456a5ba244c47d8c8394480d7253885b809ee8f035d2c5b3dc93479cc25611cc646d1e7120cb624a7103dce3251c9ccd69f84b040a3ce5164da5a361ec4651ba5a2d5e46441ce241a2c6d5b84e4be7b14b9ca2c92c6c2da360f70709c9ec9319263097292ab70833d852e734746d0f45abd4208b9888b3ec64297199c91b22e0f096088cb947aa334b1313d6127120c9544c5c8d891c6d424256a212e5112952128c9356e4648d82fc64ef494db0960bfc4f81a4e2c19281e52ac13e9250f28cb05fe45817d228b045a0d2244adc1950796a32032a2d063ec666ac18ba9412a3b958893d818e567d25441e8e09e7b43c7aa0cbaa107d20e7238a1e4fa45160b224e133d4043fd2306b3697c8b9e87fcadcb1b27a1b5357a86d21e8b123879ff2b1ff199289722c929ca0c72b3893945cd41252d9acdb233fe36911160934896c77a2e567a85912a0b2939c9249d3d90636a854e1eb1700f65b2fcd5233fe36e51fe955a829d220e241c7dde591394954e5a9b41c4b216d4e5ac6c950239b4e52554e5a9ec4e54e3881c6365904f389ea41ce5228b5b872c5cb521e46e0f250ff126953bcfa40492c3d17465161b42be56e5405254656b4b10620d6a3e92a294831f483c5e5a237317293d92c7c52e2e5648397c8ba0eaf0412ea84a54596a14b2b46c41e363dc5c0f72b41d2a7d12b38895b94fab50953d8654186520e5647223f2b499c53e3e8711f56a8b2487d0af50d1798ad53344cd424d3e20e714581c673252291b1ac8912628f2b0b7073894241a2c237073990646c24eb7073bd01494a5a8f2b38a7e6a4d44d60f014ac52e572505b8d8a14596b3d36c258329 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x201000884000280000000000000000000, 0x32628572010000400000000000000000) :=
  check 9 10 18 0x2125f11684b7484a0c84b0410d9aa2e8a2573d8484997c853eafd124341ccb7091123f89735885458e27d5487290a22d226510a425de434e245836a3c10977a3ca68505d38a2cb6a90194b68b25b0944b040fa8554ad4256854589596c7e2125d1f43eaa4b5244d621a5f25636bf34832c8c86a0c41e2e106691f5160fd3096cdd0dd2d8d28b4892abf096c24fd44b04b5093244d6245162d4434fd3596c2c90abf34aa4eb111161ec3d91671116834492a2131b2569309595c44495119a8ea458d21ac0da5f1acd28b49a457e5a931038a2c2ea0c8da568f848849cc28e4b24ce28b1ecd29d1d429f473491f498499a57e4e62e16424e523a8bf349b434a76128960c140b675309160d60d7393f507171ba0fd1ec5d068b2661fa831f46b02f9ae0f1b1069d8bafd121ac1945b8b86b3aa3c0715fc966a830693688c9b4ca1b4329a49d3d5068b608c10e27f23c1124b9188f0e289244b60e2892457f1708d9951e3f92e25cd67d04a5fb17a58809d4b66ea2d52a511613a7121b114183e93b290fa4ab9505084cf4db11082cae128b80fa8f82a532b4c6367a8dd04ea3e1205b28a747d94cd60e0d27d07d9cb7622715a8ef08b778ae1de8b45c93479b4464da8325c8ba541c445a0cda86a94b51074582363936a2c734784251e6d0464be8f368e335449070213079a8e4e230a3c7b2556a0f63697c08f9ac64c23d4e245d124b0e2a541a7582e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x201000884000200002000000000000000, 0x32628572010080400000000000000000) :=
  check 9 8 15 0x41b95120be8b3749ec24af5a9172d42d656779f49ec25822570949449d164aad4ef1821830929d421ca952156a4711b4582fa842fa2582126a15b8a15396c276e53bcb24aa0cd20af2d4d3473bc17d122844adde8960885538912856e5b060bbcb23692a831095a83e9650960a5ceb111065383061245093539a5423e8f54881094bcac94bd496a15a80449a65aa127583091f424d42a7778691127f2dcaf04499cca3bc13cbaaf29d42284692256b4b05f5083499c23e898d97d825b85093a695396d1614e792849104e9a54e0d2a15acac13a695aa2e894ac141ea838b83484f2ea22a14585b20e285ea223193d65a0839b5424a9148b4ec5c52e0e20e4e224839dea18dc256e1165f07d8dbbc17d167920c20c11267a784b8ba2cb69d1168ba558204a672889348ba2285969276ea842dd172da748b94b9592e95538970a18ca0f0912e50bdc41cfe9d3048b88c9f52e0d26d20d3ae5034a84fe5794e3e80e3172fa84b729c539f4b68b0a18391134a556ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x201000884000200000010000000000000, 0x32628572010080402000000000000000) :=
  check 9 9 16 0x125083849522a57e14e9122444b041f4cea92dcb429e32fd0549165a122a709ec8d4e4f56aef2fd0d8d84662f2d4f417e9114ccc86a8e7783f50d32a24a925c9c12abf96c6d176511214e5ac8cd69585fa448f2d44b6125aa24da0bf8b8fa4529d2a08357a24b5041abd122256a4b0bf4892b4b5131145c14449424a8e21172d53838a2c855a81b47d2da2582e108b14e45a44918d677886c8d4ea91dea108910d458d6a92f91e43d4e5b2fe2214e6d2552b0a1338489955e3f832a44a153854e2e24b5306d9ca464e5f5fa2e0a2540da5f0fa9d23cb6c12842688b508fa4292aa770a4c20f33494224855aa131b0830e2bf48886a0cef1c5128b8887fc5c3d506b5091215ca24d425390d08bbd6966d4196c285225a90a4a9131b0f54ea1a0f54e96c85539124a8425ca9d20e9513aa75a93b21b0f4441b5224a99c7f41a2dc2b712a1828f0e2952321fe4aa98b82d89323d826d0bf4aaa5053e844c6498c3cf5494ef2722745b839824b52913b5ba03197e88ca525b92841addeb1707a9b58305458890e2952569320c20cb67a82dce48927416d1783bf5253d6521eac182a2e3ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x201000884000200000000000000000000, 0x32628572010080402010000000000000) :=
  check 8 9 14 0xc12fcaf4492a24448c24898d8578bf4896a39458579828907957894a4e5f5f94e48a2d2705048c24895796a12e892d5821427f0715a9223c8c68b5bb8425cfa0f27f8b9190934b907250675495f17374d60f241d2c0934497c83328f3290f2e145a94254a99389121a892a64624e6b20d1614f48c66360919e54e912d4a111b8b92b53a541e52a445225aa2e0a1171b142b529c3691622d2a5396ac170850e3711092a45092263612a3cb0457a249145c1441e36214832556a5385aa5448a0c2461ea745b856e1226d2a42448f5f8579e41b636bf4a88923c4792a445132d05b8d8d6fd54c5c20d121178f9ba7904461e5f57a24135018baa4ca0ca6b1e483274dd1b5220af7ea25013043284ac7d5e793741d5823c91283a9a2d4a57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x201000884000002000000000000000000, 0x32628572000200000000000000000000) :=
  check 9 11 16 0x9508d3f87f4a8b60a65b4fc149092aa929cbf053548a77385794f2b1529f90895abc8b0d645b9c9f4a97e08496cd69f39c29dce95478284ba2565d0baa129c9182ae427d221cf2545e422241032b3ea460aaf254f711045a74e20f26d5281c642a50fa45b8572295290955288b889a445c8b2d845d094796c8b35a7c0a53c96e660e22752a5d1e49092b1745b9d52212e11c213edd1ce8b8ba4b2124a9513e84845e22e7385093588d0384d74b8bb9d0f45a141128b708234f28b379250e190c5dce7b57c1c0a73c9ec25d1653c849557820a2c339ac53916795484b5525ca333f0a786c8439d52952fe22012e7727cf72507b2da2d3a53ae429d2e1731f1bc4c4ca69089379ece745abe0a22f212541729f4e81e4df4b5496c13e5b8b8bf4b94e244a719d5e6b0b9909ce4aa2d4afd023516a73c92a1c2213054696c2e60a1721de0b4b8b814cdb05849ec4085c9940b27748833a447f5ca360a4a8815fa2d3a089409ec0e28d828469c47f3ca2c9557adc92a124443a9161b6124ba7d52222fd57841a0413f25464e79fa460fae795c44e15383f53d54a0419d4e3786b548ee0ee5d45a943787ab948153a7a57b84f21ec358f66f06b579f41783699e56a70379b4f620ea538511738172771bd4a57cad1a8b4a81b54a6915e2342726f3fd1aa595ca42ae9f95ae41eab72d95f170773d846846cf48913b2b2da7d7257c243f55e529422bc4e64b0f469257386d0b99cc3c2961ee727e5615e27572fd1b4f68b11616c8b0f6952e4819e8509b414a5b36a7d0f08b3686d87b9e5613e3d9a412b9c9b4d2a57aa9e0a116692228289f4b90545a8420c7d34838a7438c5d3e3c89f4ba957ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x601000884000000000000000000000000, 0x32628572000202000000000000000000) :=
  check 9 9 16 0x284b990a9c4a44fa8509244b99e834a7ca70a72e4a613e539f5cf3d958892561ab50509bc97928a10815a9729709f5a9225094ee795abc738752054e5286914ab92fc07f709eca55c97f1b4e88883d5c2712e52e7b2041ed2e14e5fa06522fd12e70f6102709b5423e922222e117ea1848755ca7d6a8f14a5c847a944ba047b13e23d4a4bae4bf4e8a71ce39d4e4e9128117e9f046d2e81738814f9728f03e94e364454e4492a0ba814b9ed6a2042261e419a45339c112811d4e74bc6c1bd222e52e172978d9ed5efd0f54883a9dcb916a48a555e1c289112812e53a0fd37abc950b570824512e1204de5c823f0938922e1204b69d3d838a442954e1dc949ea590da2cc25220ca7f1c4066593b8ca915ca74254f25c861194b548abd1ab702e6368d4354a538a709229cd2a53682bcd252ce44ea1ab908d5796e5cc5c409290b729672792e4ae2047aa94d273a9e1e2244c52a40abc9f0814ea9c9689598a4a4f89f94a9413e9d294d24aae5fa4ac2133d95c444f5024ac7c2d823652539c4b995c6c4a5ce1c25cc6d1a09524974590e2b93d8690e28d20495578950f535a0475538236122ca743da9d6e3b2524486907146a555e131949ec752e41c6525ca352e13a812e47509d408f66953d0c5c8772266208d3bae64a7ac5c089349ce9d40840a3d3e5bafd6ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0x201010884000000000000000000000000, 0x432628572000202000000000000000000) :=
  check 8 9 15 0x11757c841f66ab51354b87b92a7b1d42326b368fa9f5a94a8f0255cea727ca54b84653ef70959587b9426d2551e2ecf427e7a4ab756a1bb212370d10d1bc97909ed5f111ee232dd274b908f7b9f56a284950b54a9ee8d27c44917508484aadd1117ba84de45dce7b0f75092a8557c1c5388d11a9f29d6a5784b62ea72bcf229c72a1b0f1b45cad52ac105d578539724495c1be0e26a712e62e7b089389de5d4e81352286abc45d82a73c84855f3d09e9a65241d6a9d444444de41c352ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x201000884000000000000000000000000, 0x432638572000202000000000000000000) :=
  check 9 9 17 0x890b78ca9ca92bc05d54a3c7b46e9641a7c0b554923254788cad4a983a36bf1825ca340fd2ec65396088c912b723c2ea7e4214e2bcee83d652aa514e0a92ea3c152af9e93b079098210a9f0893693aa13042d50a0be8513a7183982a95f841d6a6b4689502f9de9d548a94aa3c7e9594ab054ae7048ad47ea9d1e06d1f56aa708dad4ba36a7d8216eaf15ea11fa9eaa4f24f41cf174056a4f55f07037bd45b4e95eb704f92e554494e2a5de8083dabce72de0e106a725c9f2bdeafd9086d06d1f4a69f065a6aa48f8de0e6b57a80e4a6b54f9ce9d041cfaa97382d9ac299f46d4fa3c17c349b53e13f311f4448e2694e8117a6994ba3eb9421f334acb69d54b0409e5338add7e2540d29f3581f56a9557b04a714e04f60abd2a4eadd1a1fac114e0d69f47844a756f211525783f4f24f2456e12ea92347960a554b29054b055e08586848b764b3f12f1b53887a9d1b408c1205ce1ba81034a04b6a90779a5fac14f845d5e4fa2429c9f5aae43f55e12e895aa045ba941528f46d4e25c8dabc44a95ce1fa75054a056a8f2953e6b13e22e89041a153e27a929ba492d4f6a15794a10d95b9c8b85aa3ca11c4aa52a7d525d9082dcdeaf29c0915b9bca12d55e539a45094e7b14e20eaf29cea1528f3054ae74a8a10694286f0dea1142973dabc1274b907255790d2e4ef081a68e27d5a89754a7dee39c1c4ee0e25533842974216930d1f50210d8dbf4c141c2f85f3e88f868e28173aa4b70c12e83ea142046b2e8d28f0892e902102696097c3ea567e9c55207d9a9096ec1c2571b5486e9a502850869a50a40b040dd83974ca488ea8f5aa7d7f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x200001800884002200000000000000000000, 0x232628572000000000000000000000000) :=
  check 8 7 15 0x54a7c1626b4681acf2972ddc28513986c4423eff10b0922d1a0697fa35c288813e5d3e917115488510a8f13e4451e7d58cf4214794b82fc4421ae14fa14e212f34a2c34885549629f08d2d90a973e8a52a41a4ea3ec443c8695481753e5b58a151e532843c88d08bac66a8506346a844291e0b131916851629ea3c973e9bb118482151a52a223d8889ad62977fcac70847c5dfe7e8b112eff8f87fc5c94bf4e112d7f9fb1f3489ec248bc3486827d3a2de1b3584b850a1432f823d633584c5c8b5089f0853192e27af74f87554d0427a96a1a69296828b038c34d23f4fa52c5c3a8fd3fc1b4c6b734ad42c6561cc1f53e58a14a91ba548fa4a69e12f2b8f87d7f96e7a72c262289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x200009000884002200000000000000000000, 0x232e28572000000000000000000000000) :=
  check 7 7 12 0xaf20e3c9122256a16a898698c528af2260a4552516aaf709432b0e15088f5881a51a4eb84893e84ac456ae5023d4a69444fa2144ac456aa91c23852a2144a91ae12a64a25470b94455c285112af444fa111729a447ac423d62a95aa7c2a44a8e2692961a254a50af4aa2419cd2a1828479c419d42578579c53f2b11241d0a5292d57a232112a0679d9f4953491219d4288b95c28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x200001000884002200000000000000000000, 0x23ae28572000000000000000000000000) :=
  check 9 9 20 0x2343ca1424a69709f488a24a10212b15a9acae214444e65f448979f4894baa42bcd610ae11e439afc5f88697e2e893083967a8bd0422267549c32b3e81a4d61f5532b034ca51a88a256a9508687d529c25f4491f2857e888a51c288c8414335445c2e51115fc5e8617ee141447e0a45d1a214af70cd44863f1102be03173ea94a61d469444548415113849a53509125701a56aa9888349c542670795092aaf95a2c578b124a2c50a57c352125a3e942e5318690751f51e44ac4af4f845a942c55e9f1121a52a255424f822d1a952c55f2b02f9e54b219484a9e44a91254a2aa5033aa51eb10459e51a8511622c1a54a8f54822cf24fa3423516a5054a95164793a449a4b12f811e8b5290aa99280a93ea948a694acb4213590670119ecba5f45ca51a0d32d58a840f2695283da84890ba0492e9ed420d2895297d163388d4f962af8b8a50d28914a14a5f44c7c3e83494a5f44abc101ac9a62ea10891169d0bf95c7cd20c68b06935c5c22d4a8957892822d3b598b9a5429508f9a40927d2fabc9544a7e0a07d2dd16e512a22444a3d3e1165723c9f9da148aa0a05b9b66b2548c9572a840ba5f44834ad42fa2d2a10b0d2248d4fabdc3070509a4792242950596a52445c27d1ec44ad6560479165a7e87ecb512889a48511e274f64a46946a862e11211e633ea942228f3e96a19c52a3cb52162e6908b97d12428791078b9f48547ac5520852851a20e8522423612a170a22630e14289a9bb4984a2212546cb4254d3113e96b2b0254f32d21484a851a044a851a5f23d6288c5dcaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x200001000884002000000200000000000000, 0x232628572000200000000000000000000) :=
  check 9 8 15 0x8b82c3490a7c20a70ca64286ad413ebf94aa4a1845afd521521c29f82cd4709024ec856ae705cc14950b982ad53e16a952742750245a7e4211a4a99ca986abc448485025ca5453ac52e39d5e2541129586b9d6a09099d164fc7ce71160fab12e440ad53eaf839de7b038b9e5e3c827c958395642152e74949d77814e44a052a5ca5c3bc6b409121de5d4aad43fe6623ee71218f869779c5161218f9de5d0712ea556aa9889290a1a0653072e52582bf42c85fb9d52109869de7294c8b1721deb935ad51a05cc852ab5090a567a243337eaa417e890957eaa4b94596b0d11227c1034190a2d095494e0a92ecbc2a4d25ca55215abbe2227c7d1252029f3eaa4a7394848083352ecf480a7d5213953a7c34a548986a42b558834a54890e53c90f848950ae89425169d21e4953e4b516af13e243074aad5c28508b5781127735a0a8d5a8449dc22dc28283cc8d0583c341dcf2e50a794879468b50f30970bbd3ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x2200001000884002000000000000000000000, 0x232628572000200000200000000000000) :=
  check 8 8 15 0xf74e9525b21a84a2e5a88296d212d53eaf053548779e41632529aa4152634fad5ee097c3d1a2c5524f9dc54858ae4792a52a07987c351a22e54c3d214d909484b54f98d5e0ef7098c7787740a7c1deb9358773c8b91e5ee1094dc34e53bcc68d12572a424061a40479224b977ac52e851021df113e8ef12154a14225ca90836ae5de5b5a858a14234c677089729520a95ac8492b94eef70b19283c902535382a48929ac52f031a357244a1458c456aef4ba3c26c16b0d87a555eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x200001000884002000000002000000000000, 0x2000232628572000200000200000000000000) :=
  check 9 7 16 0xe10ce45aa41852a4088d4f85f45837517213dabc2428b26d524a8972556a49426d2aaf0898fad60a20a9712eaf22d4afd0b521eaf5882556a1732583a1f351258384bae46986ac5ce12b21045c36429705912ab99089f8492d45abc2561eb570a142d4854589b22c385173b93622d1783a555eb70fa0fd3ea5440ac51e10573a3c0dd9e9a45e2142e60ae7478ff162a92e42c458aa45f3d3ba556a1c2851c2a14448788bc1dfaa941447877c44e14a8b782ad51644411311295faef4141c4452352a23e0aff1fa8288f3f54e03bae51f050814a9de82bf56ae74b89b2842de1e02e9ee0ea12e6428b22e1119e9fb0f4296e45c1e56e2fa2c9b83a544584ac44b142873975faa957d0c28495338953dd1e1a56e02ebf52a1f4174fa950409260eb14799c10aff3ebdc9482431f73c44a57e82545333c450a25e812943ebdd1e8b548072bfd6e692c40d2fd2c622a91fab94a854b9c8888173a54b14799c8c84467b0f4aa428b02c4ee95234ce4453e21b1147bdd6a25f0f12188b9c172b18682d4ee957f91173a3c8685cc45ee7f8fd73a152f33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x200001000884002000000000000000000000, 0x2000232628572000200000202000000000000) :=
  check 8 9 14 0x3f4e2814e9dc2053a22e5aca45ab9d1ea910f9084790aff5883f56ae7548fd05ac44a57ec8416a8f215feb177a5c10b1790962af1c20af94a2f071fa384a53cd04174af839fa889ee4203dc855e5ac1e0a43c215029d1fa0d31187aa57e8b0162e7215025c839d63170a5a08411f48158cad5267479362560b142cf52a6707d338444e733cad1ea927d2e1ce5f22e1a60f4304f94e851ee73a3cb72b4587b9dc152e7286420a1949ce813857e8b12110f54c451643414b1f73c852e1e41e552970695fa2ccefd08d27c3dd1a9d3b8b11ce9f4b8738f746cd40b954c3cd21217ec7dcf1121a39e421a49f7b97ee145a141ef1150843622f704099dca4fac56a16b2916ae709d9ce8183a2c22e1af7548162b988bdce74ba3ca733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x1000884002200000000000000000000, 0x200232628572000000000000000000000000) :=
  check 9 10 17 0x20c7525623caf839e43c835c1d5e86a0a34a243dc34b85171e656038a3e57390a51ff058ba1a7983883c3441d11234d717449840a5579ac23caf83c5cf27d03495e6b95813b17829a41cd5e8d44ad4374fa848374a73305fabc24c60d26e97c3d51a889bb094784b51b094447d7b90106d2fa241f65a4050a7aa3c1014298cfa4192b10a7d2246947bdd629f10f0f5979a4f70849ba6383a7c8ba12a1888878b70c6854a6126b25411f07a09f40c7073fc83b74839aa24848853aa851a0852bcd26b046ad692f510d84a244441435b31c24be5a80c68d3e90a69928b54ac1c274953492b24a84c1c9746bfc50834a15253ea6620d6af770842c1c23e0ef70469ac4fa3caf83a1f171074961a24b0f085284af31c1d1b0911e106f54690d41ca2b748344ad562e5086cbc8487d7ba7c4bc9f839ee849d47284251f3327c478fa42909389ae0e7b9a62223c3c8894987147c5c34897c1cf7479121ac5b4b9f54a10f35a146ea240299760e693c9120b67d1a46b42a3d62a90838b823cfaf58084fcac274d250a242256a3e91ef58283d603151eb1108982844c36227ac5c70ad64e22a0d2899ec4414aa98a942808b108f34aa62325058c962a494549133d88ad5eeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x1000884002000000000000000000000, 0x200232628572000200000000000000000000) :=
  check 9 8 17 0x770778693e730e6f72423c92a1cdeea9090ca4e6135eeb521e2d449c5d0207340a744265e3ca4d5207d49cac8bc841530d3781bc872b4364b0f03e90e52b54a82360a09520a4aad66a8139ca41ee494698d3eaf02c5ea972d64e153211219ea5454cbc9089772a2e3e952b187854b941f5caf5121a0854a7c2e52a4f89f54cf56aef7b8409e424e22a90de222a92d4319bc3e8b15496a778793e730771cdca4f89f5a82c52a6f27c39622589cd52f710f318309ddc20549f49d95a1b0f2d4d2242634f84ec248b9e4b50b54fbdd1a0e5809dc31a7cb92548b96b21072c2602f558abe0e85083ac50a1b4779626f0e27d426220a984972162a92e60e8509f5c85c8fa5341d5221490aa67b112125c85ca7e0e1155cbbce58896d6a152b1255051054a840ac552058cfd53253d622f70e53b90a2a5ee1732d172152b5434bab188bbd2e8f1ca1cc24a4f3794e20b31494f58ba04909293cb94950e54e912b58784151b0116a13b214162e8121a113215a89d2362e9504ea553d34942e5049c5d0f40837697210df0f2d52a21412b41a5a1e5aa04a172c1d5eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x10001800884000000000000000000000000, 0x232628572002000000000000000000000) :=
  check 9 9 18 0x9f2dd124392f08534adc34a7d6a50807f34b051250994f623e8924429c8727aa4b7036a248b338a90ca912154e1eec12d4a71524f5ff2b43853a44855b9a4425421168921d820d2a1539ec8b8479a5522a56a9f10e21495a1d4e21a8547833c241b4d2b54486d0ea910f6890a929a1c45cc68f3eac4b7730b13f93e112b1112295526512a021c9f3d2d9d4a554bf6820f67d13e34aa4b71221f5121a41a682a50911a5fa4794a9f54994dd285162dc27d5258a252b21a1225287527cfafd0ea12c7f4fa2d52652862e162549948913e2a5124783d9125f23cfa1a409e853042f9b4fab105892d1e3aaa4cb3d28444b76123742256e43cbc0c68b3f912022c82c1319f4a12250e22c8906b449164398d6e692120967d11669549829f0a93e912054a14d6439a48f86836aa42f9f612b15acdc194d223d52195120754790e695388703fa24873192a54885224ca21d4e695a829552652c427e4e0ca69224214d32f9ead5ef230b24481fa5b3ad049f548a9089368225623a9b5523e98242cf4dd84884a849105b3eaa4085849ec913687b6ea1ab1538e105496e3e7510a9f0fe4390a44ac56a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x1800884000000000000000000000000, 0x10232628572002000000000000000000000) :=
  check 9 10 17 0x1e49487b48cf2ff4354e1499487d44bfd0d60a340959e51a0fb2944bfd82e12a41e444b052907991a520524b7293eb946d60bfc22ccab746846836ca5fe5bb05c21944e92945832d2d1ec105f4583ea3c3f62e8b32aa54a690a5968897e86d112b70224ba5b9e9ca2256eb1848394d21f4a7948c13da3423489338c143ac44a45396a60d04306125a94f4b4687d16a84a249107d29e967b112224ce875896ca50549d54e11a5d2d4b11ee5614e60a341ed4eb12da5dff1f16e458203232da9d220b70d42410d2da26133521ab707d80849cb65386c8c46816c979ac24893682da473d54bfd6211aff08f46c2447817e6a8bc25130d07fc5535376127bad421b0922d12b770a141ff2b2241168a8db09405820319c4b63dbfd0153ca51a45c4eadd294d489212425121a56aff3ddc20e17bc548aa4a708e16ebfc4a52e17c9585f36bfcb70a4c5e6a8946c2562a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x9000884000000000000000000000000, 0x232e28572002000000000000000000000) :=
  check 8 8 14 0x111222a52344b60e07f52912c12c61a9f1c215e8d1a52a54850abc20f2358b950d10aa931857cd4b11234896252c142c4bf294da46b853f25079829c2246af2fd1103dafc3dabe0a42cad3e12b42ac5115480ff3dcac42a7d7ee113f11729f470a222bd1a1ba0da4ec65c2a10589a61b1172821e1a6901f4c685258d2b15482c646af10595a222c61a6911a1ca7d88c643e8869a622a94fad49a827d7e5a8c6479a40ea653490e09f9b9a57ea92961a0d2a1027cfb2b121434ba88a6d359b83ca361eaf112224d28886950afe0a222e5069286922355e8894b0f13587a0a888e52770714305444f610548cb483a15114fafdc28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0x81000884000000000000000000000000, 0x23ae28572002000000000000000000000) :=
  check 9 9 18 0xa13aafd2520aa7112b5142889c2529113e80fb413a99c445c27b5f81ec8d4bd3d4e0bf3490a12e5fca5427b5acac494fda089b70820f233c9165a2fe2216ee1428949143da74384f634a35431706904b98e3e4f42d67a17e9596d065675888479ac3f9132d44447c26cc61834b95a2e5f96e822fc2da3c3c97e23cb69b349f54a08f96c85279f442a9cb504bcb54f2113d021e82c196a6a7d25cdda496a9280ce7d2d4965b43c9753cac05b92a033b444fa05b53cad2596c5d62a902d50e690bf4496a7b17e112756ec7e220fa8912d8b869224fa10950a448ba248b92995a0e7d3dafc8704967b0950a22b5050c961227434a556ab770841ce250937090a604493e5a5b043cb49e693e942c1038ca63e428b74890950a9c928898fad51a1c225c4951aa12161210ea15a84392ea12154f53047d1a445253695349848dd5a8142b533d2c2d4ea3da5d0f53cac10b0716d2596896a9c94c052546c5d62e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x801000884000000000000000000000000, 0x2bae28572002000000000000000000000) :=
  check 9 10 17 0x16a5b0bf9288b4f95ea52c405b469c4a19a85acd52a6e80c1a9cd51a958797f2b06ec3d4b210af8696a0fb2d214a15492514a5896a69043a428f58a145881c51b0911ab51f6521f54a4b61a90abd3e0a0cb4fac12d43484051a85848a15aac5cb2301252dc8d3596898a133525542c10b5729161368b2565a212e550adc4ee6a5b838a4ab703d97d2335a58634fa4608a9e6834b4aabd1a4550d21b3926c13725a5aa406dacb0516448791d47d0be9f5485492b2309f1828f3692a0fa5b22d534b03eaa4b69b34cb417cf2448d21e48921a690c28d2d88d05f3ca2c6b097234a87512ac10d648cbe4aa253eaf529012d42267616e7b5090ae5136a9054cb45aabc853593621a791132d25aa1215cb2358c5c4e823e2ec1244892d80bf478b9a57e112912943c9130d8f8036ce57e7b349231750880ce4890a52ec850d21b0f57852a445b9e4b5052a257e6903dce62e0d2bf4596aa108b3a88b91741528695096a1e431a6cb50692785f87a2d1aaf4a87522e52b0417e8b2d6531f12595a4611ec12c4898b85fa2cb514b0d8f9a49a88d4a47d48892cac95434d25886b22e7125512af4fc1417e8b2568e2bb25465ca86827d7f352d42ddca0b738b949d8b83dafcb74593f3b428bf16a2d43da748d8ba5426a7b212b12d45aadcda0715a9ec9521d3a46b95421053c96b210598a8469c45f86a4b1710d3c88b9156e3754a21ab734886a2cb514a91c5d1a9509d449222251a5aa7d5ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0x1000884000000000000000000000000, 0xabae28572002000000000000000000000) :=
  check 9 10 16 0x38ad470891889d4244ea24a851baaf70adc4d8dd57a94709099a82864aaf304212c14a55e0e52950cd51a1c285112af5ba224447e829b04fa4ad12af52c5c0e2af6089b07944abd4a0898fa960a15e7510a2fd12b7234a570c3426e461baaf285c23f4dd116898892b0b5349c3054341164dabd8244cd445d5e50c8d1a4444ec144e9bae1034afdc282c344161a468539ac8b4d9421fd112857f175b88b0dd44c444483e99d7e6922e3e91607e9acf31744abd4a9507d050cae121f45d34cf40fb1f0954496b2b4867a753f6221170d12145a4b1f14d9ac454a1f49a8a724a869ae4685294053cacfa5a98e7b1110d8bcec08991c350a0449f4b59b94f2b88c2562a908badc1430991cd480817516b72d4c18fca51a112b522e9109b5ba462e90b09588a0c35190254d29b5b962851194e91aa17081a4da70d344bcea58b7622e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x1050824080000000000000000000000, 0x124285d2000000000000000000000000) :=
  check 8 7 15 0x3cc3d37151ed07090c9cf624e0e4bd1110e13665838f7194a502ad2e441c81a7d5a0d30740d0912340e0f0d4a942af0937da0610e931f681a04a156aec8ca664f89f3694e1f67b41c9987f7dc8d5a02793475838f70d0e745903919b47d88cbed2536a1297a8487a9cf21f69188b46e0ead29d0e109929b484837c1d5e116691e5094d94f0d4aa44978569ce0e81839c873340c1a42e4d70f8a82e46999a4e0e6545842c3c204f303539352530305d86a6b234542ae5e948a1a672f8abbc0e687055944e72f24c9f99a0610a690879accd1f91c1e1240c0799092a5124e933fa5e7783dc84951ac7f57c8c13e7f28814ca27f91857a560607722e4e879fc9f49c1df69d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x1010824280000000000000000000000, 0x124685d2000000000000000000000000) :=
  check 7 9 12 0x8987a6ca7048c3cfb36912ad02e9c49132a7411637b9cf20ca232513ca054e1f6795781bafb3bc25194e845a4c9d07b3b8fb43a4414f2348857bece78ca055b0d0a77f91f26e461169d2b4a70794095e420daa12748f29e2682845c242b42fa7502a73dc0c1350d3c83dcbc2260a93568454f3093ec17512368f68b4e84ec24fb11584a4a7d9e484c1542ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x1010824080000000000000000000000, 0x124685d2200000000000000000000000) :=
  check 9 8 17 0x10f40c46c7f26a95097ccc934ac3d1327e1a0ab0ab979fe6d0ab97c54e71b77896bfd3525a4352a82c8c91a6b0781c2443c86b74ce1e43cb7424e0e6ea46246793bc3422690ccca612add49a7cfe02da04ae3484ac1d3e7f091a43377784fc9c13f27a6827eb73d83ca41e643233f9ee06fb0793f84db761e41407f949ed239ea0a429e60607b3c9fc9b13608f1fe733d3dc0d2a06932c4cdd105254b7034fa9c0953493e6d41e66414173053fa427b41e0610d8c9a4910911a5270723e1267f348c27b1b44860e1de87368839f7213bd033dae4228d226cba8932844c848ca130d6ea2c4f826d2256c344861eef92a0615a4d9430f13f033789f21a20a214f27b26d3a4153f0343d4e089cbe1a9104161b0f27d27072060e2652453a1267112f83a455a24d3e6d032c362677844d3a2455b2944505819ec0af051069f368691753a2455a8945b646e8569bb4345a4648e1a1bb2308fc8e1292c348b8393e37420e22283448f2dd2752a4fc846e81fcf21e53a77058c9e0e9591c35f60b191a448798415b0f46d123da2c09594c7d15a1c2420d121071b91bedde05d8da1e56a250724627d2a24737588256531f4890748c918634a93e43562911054f9ecff0903c9632993a222a7212c479162205424f92a0f34d4e95b294483fc9d1b8387f16249cfe830790f29d9083ba45627b91bee06af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x101082c010000000000000000000000, 0x124285d2080000000000000000000000) :=
  check 9 7 16 0xef21a41a7c4361e0f28d2160eab03ca4e0a12705245de0d68501e5427f9195693838a31569320ea1036a148755c4c5185d0778c9b48749c8dfe13f0d43d07051ae51928c8c10aa320cab36841c651aff30c94172857f883a544490a20f213c883c5582932e887a274908f2e9e45781dcf25d4993eb986883abc247073fcf641d82934683cbbd0708cbd6770f0c18190d83a7c1e46d43495878891e43ca4c9583aae662a315049c8e0aef086a3c8308d2e47995a4e4612a49c8d570f06d21d2612149c64b98a93e20a43a4d82ff0b94a9224353e4686d2543c922774343ca0a86a3412a552e91ab949c1e4a6f107243034f87908942bfc1be470711b0f5584f8c17f90c305077f9074f9ad4620b07087a0f213ca2a5d10f41e424b62a851ea83a1e3c887a4c949298abfd464ab06822561bcab8a9eb0f13f0307aced2622a37d34854f8f50bf212531555c1e6628e11396c8e0a147233061e25b05306728393f09348c3d07949643be0a2ac9308d55921499de1e1b521839e424e1e20c20e2aa32349524dfe0f290a4ca383ae64a7d023ceb238684351e51c8c44bfc8a83ca8d122470f4aaac2565220f0d1b6464553d7fa4cba4d43ec1c3d887cae0a83c8e7224c4d556ef44ca192b49bfc043aadff434cd1397c5423eab7f824e275d4141f52651bfe568cc8c24c24e566f12aab9e86b86c1e4a0fa870879f4de9303fcca37a248336a1a9f0af9181f60f253fd0f3790612f9e9b5129560c2482a120f26f23e939188521a93608479224291a0429465795944c149c8c3c90aab87834b0430843cb68f60837a3437a3cf723818256132b2c20f682a349124e4a42c8c428853e88c9651b1507942884a54933eb05fea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x1010824010000000000000000000000, 0x124285da080000000000000000000000) :=
  check 9 9 16 0xb9429844252610b0f55c1c09f234385d49922fb10936c0c2530f042c6e6a49c2556439fe0fa9310f3e8869ae12ab0939b824a594192c1f52535aae36ff8a80ad879f4fb2faacff1292f91e21b33438c607d4491a479ad571b04994e4a2365d4941de4a7ac3d0324b053e855cf421e365cc35037d9e646ef2267f88ccd40da3ed1e6b1b24cff7d87d2b6121730d42446c55c265eef2122372511b92a26ab3ebfe2a1213ea248695a225093ea160e20e7d1fe3fcfa40d0d7dcb5ba9f04b4d70d23522234dd4350305183a121bb438790981974854a835a440de6b48c0c21afb48bbcf60fb2f9e41f68d83a1486892c860e0ee4490b217da541ee0a8684492a8697612212891edf6ef55821242cd512fb084a14753d8848de6383c34518a37da06dd4fabc4686f07949bee3284815a6f3695e9b29ca303ec25364254653bfe06041cfb259ccac24e1f0d1033ea7a2469ac950f24e1b09018e566f4d926894a8ff08d3683c9fd0923d0e31a8caf77820e133512d44bfc4b4ea86a1442814cdf3344c8306f4aa4cff36837cd4ff6e88910795a1a6f3fc93569fc838ef41a06af07fc4cda41d090892d9f6ff3aa8d3ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x101082c002000000000000000000000, 0x124285d2090000000000000000000000) :=
  check 9 10 17 0xa22f93f070937f8579760e87849c3c27dca3cc1e666f0790ba42c55fe3941e683211261ca852e897b9547158784d974850e542872a14ba395471512f1367928cbb29839f43c895a4dde2232b7f89f0874dbfcef43c1bb338388777a5e5e3fc93126ef43c25eef969266d20e779f546123229f40cc934b9465d12d369c42c897cf4da72c4627090e21125f25d0d8788aa5c1e65e7310d3ca8e0e20a9b1ac3fcce12f0f3fd362f9e64a04be0e7fc4d05249cc1eb2d3891245417c928972a8c12377a5e0a1ca510e592a0a972261e1292e9cca31472320a93838937f9e4fa41441646979e40f627e7b9198c933cbfc0c7233c817cf240cf52f1353a3410e69308929e5094b9ba0dd39848ec6573794f2f06f369469f9593d44840839a34f3391a48904565e4f90e6689941499bc9484fce64a4a4d20d24692c93097ccc86499bcf27d0dd9181f64645928e309838369a4499233e9e492c344449aa232b36a1a92c25de05462adda08da6f1259492934883c15253c9f425269364e63ca26a7087256dd8887d92c25fe21271135849a420a598384bc14f212e14e973c9148197828c87074546d349f426e9224651cbd1320e124ec84c1cce0f21c4d26f0f2a749c341cd2e24679928a30f2973e897539128d87a543fd0620e57429021b52622a5d12a72926394f30721e8386ea14811cc791b65e113969b53f253787922a146897f879839744a92324d0617444cb711449b425a6d4492a0de499b60e12f959a4499b4a37fb76120dd7f9cc8543d4ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x101082400a000000000000000000000, 0x124285da090000000000000000000000) :=
  check 8 7 13 0xce7710d92820a8995a76129512a21a17d1a571ae4a2561de469d84b944f895908e58490910d4850f31a548121e90846a1e634a86335b964609f30a1446a1a95044a7ce535c25470711f087c8cc30546a1a50823677255125d43487946a9a0a9d84bbc03da249d90bbc4481ed13214e86751942e50de398a3839061de8344a54862429d28c9f03cc34ee4f9de8d2424843ba8dca4fa245190f4451211321435ba952b83751297040c349f6c8919dc9f12f399064fa06429d1120c27741ce643d06950dd4286e9dd2a25ee5246ef2229f44a8cd6fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x1010824002200000000000000000000, 0x124285da098000000000000000000000) :=
  check 9 8 16 0x4e84e9c4691e5f72f0499e53a56c3c2347d83a2a1f4937f820b094e8933ec3c49bfcee2126d23425f0f219f51e0ff9ec9408f2892e453c8770677fc1c795c9f49a9237f86ea751b97bee4212f84a3c13ceefb41c21291986560a09de47090f2b9839270f86a5424b0d1f46ec2496495098888d24292a1a8898443a220e29d2266a86c2451e66105a3c6e421c438a748890a892e66a7d8388ca1a8384bc2507938392332f41e37351124a88990a1a06d2b5132f8dc45f62141131b319f441df692841e367d90a574707da747d1123e98c8f8d83ed1283c6e426b7fa7c2e422b1b35c247d9783b90f3304ac24d24482766a6944c970c6b9444fa9f838ad28424d423ca345065625d074465e2742255a868774ecbc868854e9a6470913a24725455722249596cf5274d203ca24ba452b43ba765e0c65f23c97469f61e1473b90e0ee891e52e21c9193c1e6468ca0e779987721335077448f297095224ee1125f31c8e372f12e25283a24979a8772433b4a49749c3c20e7d5c88ca0f3544a7df6e509372814e466b3c9233652a5694212f8ac6c0a79dd259193e6b8d9230be27c3b93f3d35a4b1b8abfc50428f2f44c564e092899583cc940f27797c9e470508f958e511e359e4504be479a41e5268d91c3cfa21e2226d1f65e8f03ecbe6a6b24c4984f844cf4e54365f5b8da1e9711e0bf11448445124ecf4d604a9136397cf5fe49c561226b2701f66b0935809f67979adff1b05d2222ec6c8d35a5c2f8a784f5fe8924e7753c97978ff469ae372343df6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x1010824002000000000000000000000, 0x124285da098200000000000000000000) :=
  check 9 9 16 0x1defb29c19e4a1fe677dc6c1dc136694ac54254d246a5e6d86824e42572349577c3c3960e4fe2641872c1e760be7d738837f87dcbc4bdf63654e811093663e3b94e7da5426a7397e42266fb04f7d9de5ee525e25f0d7dbbc4bdf673817e5efb40835bec3ecbc26b079990784c7c42656ff4a820e81228d3350fae708ac2626102897dcbdca05d9793f7f9b435835bfd12fb77c6ce62544cca67726c044bee5ee5278e777897bed0939cff1027d1ce3ea4cee0ff4ac554e730810eefb9d9ce1ce34cd50510d99a2682c1c3cc552a09390a273b4d4204fa89b9dca6787a748f82765e37ccd2383a260dd83cbd131bdf6113838794d8ee7d0a79184da9cfb40a761e06f43cd61728d11a4e9e6667394c4688d7d9ce879cc8791a7d9ce9324a1b2717d84d9e54e21410ad91e4eefb1b21e50a38a9d3a810811e483c8c7b218424cf071bd0f399ce4249fc4626958680519a9ad12408444fa89234173213e93a8729c1c088c865a891f4d64087d1ad0efb1258d93a0d73b7d81098dd24b2ad2e61b134f81e54e1266d84c4c4365e4a891c3497c1d139082f9ac933693efb39c2b61a24689a125f838234bf3f09090e4689cbdf64f9cf2708f73a264f892b9d07017ea73f0e72f22bec9f90827e0e89c9417c9f35bed0936c6c7393b22ae748e424681acee7305cd4492c54d723978456472f39c3ed1a9315aa789c3dca21e0f30515b2510556913098f836c2423e6d84cbc2064ae78d86b08890eb72f7d9cc7d8fa204435f63e9ae5e378fb1f727414f60fb4121a0da7d939218dcbc4e9ec368b68d9b287a3487c7ca7230414f30f3e8879f51a059a0c151173a4dde97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x1010824100080000000000000000000, 0x124285d2092000000000000000000000) :=
  check 9 7 16 0x609d422d8e51c840df2f7db947d848460947111c8ea8b24251a2628dfe10e97182a31bc8b1c87fa8c8b3abee5a6d009737c1e4a889467a41c28e5efb0de093639465183c9436849c1cde7db061a9522a0de7d9171336a84107869fd8257841d1386ccc126971b62612b0760b1caf37821a953fb04898958192697106af7d836c4c8322a83844c927110e6d1036c9ad2e1071f1ac89b1d83110c14346b89851c38b058f133be0a9345a3421a9783a0610396b0471038cce0e1826509e711a6073520a1c4658991328e0e934584e5cb1910f0d07f89a4251a4c3bd46ff07b1ac7f32814719a6cb4da3488192721434e3357da7410e51469061c42367f9ae767f4e824e722424972a226520d1622a89bfc24b15225fe819fc8b0934ac1d8e46d4647c49493133bc0cb052563e898ef88c0c8190390a4a10f5151c09324cb4d643994206519b66a8988bec222879f92a4994625f05395214441bdca63927258983f9219994c9373c1d2e7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x1010824008080000000000000000000, 0x124285d2192000000000000000000000) :=
  check 7 7 15 0x4244a892c7e0a109a99ae3683011ba9cb52f2751240ca49535bed0708b4269622cb61172b425de4bc1ae0edd035a4677117da8c4151a44494a2321113050854191aa3969050852561a244a34ecd428dba4155a4ac461209d8da444d5226e95a40c442055a4eca426b0794c844852935a55f703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x1010824000080000000000000000000, 0x124285d219a000000000000000000000) :=
  check 9 9 18 0xfb08fa38873a8425de7d9d5072d25c9309603f8da519ac261a097073fc7521afb6ea543fdf62064b4191e20c20e227f9847fbec8b0a6435f663a4cd244488bec9344a344550da39351c46908d38a4d160d2933bcff7d9030511c5073524c1acb6ff84a743049d899ce7f9051ba60bec8689d3da2a25a6560c4d16102dd09d3d9fcc10a13d8696e9828b08f4e90a142469ba5f13ac1458ff470fe0692d9ed3a489ba60bfe0624422d1a0653e88ccfd1aff435098a886a158313096a16622849504b67b113fcd626d2a91215ba255830363a9c0d65b4e844c444088988c4c84c14ff608651422360649b64444e799873ccd0e829263950d0c71b266e71fe409943ed128d89b04fe01ec8b29409125b2268184c627273d87d1251332fc66263ea04a124e0e027cccde88cb49344b943d86f449261f493839de81b64043a04d684d666620a872327db950d1ca20f2b7396c8d89a061032d9ac464b239d1311234819be5a20a8d49b05160226431135cbc1b3119f88990bece73bc1f71144844666379c460c261a23325089428defb0fe97c25cb131211f61fdcb13a380a2892367a329ac4a68e9b8969fe1299c4e2228e7d0db0982c0c0df21998e506f38c85f67383ed13211ca86a1228321449826b89877cee0a934b8388ea8b04ae067dcb4b2892147281f4ff8d9ca7183913088cae8e0fe7d7fc6c7db951224a458ea493ed828d1f61f606304890a0c4d127d2584250e7122472a067d08717ce2448ea4f888e5212484fb1310d99becef49a5d46ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x1010824000002000000000000000000, 0x124285d2092080000000000000000000) :=
  check 9 9 16 0x729f4f30f084b752aff1161f645b752a4e95c6911611987a2e1a25407134a2e763ec3c8f72825c33a2e770f3fd8e8d1de242ef7d90f246fb424ee21e779fefb40847e267d97c1de42415cf0f10982bbd16022a59959b51a8b4247db9484a1e123929b497828879fe3751b254cd0989b1d4208d7db9484823d1a7d87891c247d7fb1c496560fb2b7fbbd46bb1de3ec734a890c3c43c1d050d93da5c1fe2610f60c360a8d458c7034c1c97639de729bc2332d72bec3bcbe08d63c143da54799da2d42123879dc33a54c7048e1ee53ea5c8b10a43d1612a7f3fca17d95c1f4fe779157f87d0fa9531ca26093d10f17d169d509a546b912e17512224ae44cf60df0712390a0b0f0a33fa1efb0c11f6bb29a0425cc146a0a0be971bc306830f0a348983191133d8a348b6676465ce8b868d90bb1b30d9d9fe7b11621ae74ba1c36822e43415da124ec14063918fb2d22d1aa37784687f89bec113331dea346c4412f197da228784b9767b10f4592e3fa362628246c3cd61828d0ae2527d048924be8b46c3d473b046b04ba129a0c8421e6b2cc4c874b87dcfd1f5d8a11de304fe05f38964fa8d51c8c494609fc94a5c256712769a4ce228b898c10fa9721abb09786807a7f88cce0e8b43b9dcaad0c1399054b82351f28e1a5f10d2fb9d1607b86a144588b87b0406ea361f23958092a34ae799190f6ecadfea34a846582fb12e2428992b1530489a5e1ee77284bc1482b0418e3f231463c8713e80712895e567946c3c488349f40e2790f26391a34a2246790fa46a54f61193ca15821259ec650912b60a22951ac609225088c9e51aa36ebfd8ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x1010824000000080000000000000000, 0x124285d2092082000000000000000000) :=
  check 9 8 19 0x29c22d72848913654e23546084a5cda5184cd2e37a5a716ca2d5b0d025d2245982ad2c8f20c1a49654e1169d5c84fd2ead4544493abb84b9409ebb0b93ea3244a5d46c706b21a4355b334b83949f4b25d47070ad4b8975d94608b5ca5c44d3a20d2e6e94ebb0bb3ba8e1a51c8dab4a120e4ba8c2326d44d3a0fa9751aeca772bec9980fb9a9cd3a9731c3ee66a35c810b0999a5d5aef0569ad4e0a348ab423f3f4b8146714bab49d5dc25ca4a882a12a363856a5c2672f0ad234b93ea12999fdcaa38382b52e518811460ba5f4e95b2f5dc341fd3a0214fe359667e5356899a44892843f8c6b95184ce129d0791fcb28484495b093ea8d76e57d82553a0929667e7f1f73356a5c3e83c8c75c95b0d9988d07d28b0450ae4fea377c8c0fb48c172793e85cd3df71b3fa8dde0fa1f58284844c248d05f449727d5da8ca163bfc1073ea752e22c21b2377892c350724b1372a5d5a4cd4e0ad72c442468c98d5a4545693b23539730d3fd76e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x1010824000000000000000000000000, 0x124285d2092082080000000000000000) :=
  check 9 8 16 0x103394305761767709189b952ead2e405dbed0f40c3426c534b9bb033c913087b74b67963a9c29e1e01c4f295a0c1d2d868609129572818d4f0f638489e44a84da046eb1cf296a9e06af0c72bce60d956a5cc704e9b4c782aedde1cc86abca77d88b1ca3954e5ca5c1b2ad29e1abb8987f048b955a9731c25c4b8d9024904de9740c0c2326f26e9ec73ca9c14e81868092813ca9e06bb1258381254f0341c7dbbc3f89b9be0677b1cf218eef08163a9e0aaf919ec1f41bb0f3ca9d465c89b28c1ed3a12335b64fe4146c9ed115d86ea8d2aa78184154256aec246893f83ecd622b1b3f98d8202cc466e4b63663060becc67f23d76a377841a843c84497cfa1f576a322610a712465a1ac2fc4c632548a87d6ea8cce09b28c8c1258c9049b9191f0713660a8cc8e067b04dc8e5216448e4a42a0632dd3ca9d8eff11624b055089d5c826cba35aec20aef22ca608b898ba5972a5d5a0bb04daed0f91a26794092b0d0638788a92f0f89b954ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x1050804280000000000000000000000, 0x124285f2000000000000000000000000) :=
  check 7 7 14 0xa7121458b5849460717fca503408fb4248f08b9996a7d9ac0c25abfcba870ee26d0ea33481bca74097c819f624c819996c738e77f9267dc8449a8c8b917819fe40df66d3ca744253a21d2640c10e93236e77fa0729091b9cd643c6502ad08bbfcfb9688a8f65b4e903232fb36826c9a11934c5c3d9feb53ecda8308a94dfe779f69351a84c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x1810804280000000000000000000000, 0x124685f2000000000000000000000000) :=
  check 9 7 17 0x3cc7c07952a0cee29ca36ccbc30516538285132f08997b74a308b4eb062f0906ca0d4a3754e4e88351c3c1ad0225ea1245062b5260a136c551751bfc0f6a50e73da4443d4a579568b31891274879230906d47ad45593373a2ce6011cee8945a9484a8422d4a6b11748877508459ba77529e50625f090695abd40ef172288352a447f8509ec77304610c130a0e2e0ab6ea2277286128951c6c2455e29d094e81755e02ea269a88a2d4ae71ec39c7952a9cb590909048c7e122131f539ec2948990b9e0a4841dd1309122a72d5470309d459564852618c889ac43486aac8a7751897a85211038da1e90a742865e21e889b4d2a3a688322c9128c28e2e0e32d949e415f2128d35228518f30d25aa197a254a0abcbd06a1034cccd63ca2c28d3a9312615ea528ca122a22222968ab84a8c9d07588a2ea197855cbcd2896e92f25a690f2a52bca725e51a7582fb0a77f8937d8a586a0a09336a75ba29c51a444786e9acc114e8123c6d349269d9e817cf25d126dd0d26d1b2a506d212a334896a2db206d7d9166949aac10f4592d7dd3432b04d29d12d8b8dd84820e5296b75f6a1448b5126489642451649b64126593692229c8b6c9ec55837a3db24988f2130550a240f68940892b648945a955b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x201010804280000000000000000000000, 0x12c685f2000000000000000000000000) :=
  check 8 8 16 0x4490950a0ca707715e539e5221169d2b5121127f22c1fd128323247e1a7952c84205124b43ecdaa5418891173287f41a94a730517130f58b89d5a848c3ceea30b509b408f26d146c14e92226c831fea728c20d463cbed4a15efb22d090af7d8fb29d3a1169d2456a07987a9c3cbed4b2107f7d8ff53887a9d17130b53ba8ea65709d4088b3eca1369820b536a8422cba60a7423c23c9ea1244da53cb626284891f65ac3c4443d6371713ab57fa1e6d519a4278445126f57891829065188ca944b60a89a841bd1ead0711e64289a0a9d36848c161220a910419de0aa128c1a4ee9d5a94e08956c145093aa7077489055094e0d33d4153ab540888c4d1f23e4709da1a2622f438f9bd167b060cce328691621e832333310d528794ea9e425a84b4a743d170d2d60ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x1010804280000000000000000000000, 0x212c685f2000000000000000000000000) :=
  check 9 10 16 0x57a0e0a11f11252bd525376a74387c6c9d9bb130374ff1b8889315e49b74a587883106af08357a1ea597bec418794d9267d892cbd1544d055092f25efb3fc7fc5444cba60c153a2526d1427b0592262691c155a09b92a33532672f09394a4a0f289ca5424851b88bedba0dda5c647a8b5569ba3749b41a671b0892b65a0913694a49ab4d982c4c24d5e4e820d12455281b4f32d21e9d608294f34b15e49a532144dbafb45c5c51820e672f08344820d135b4552252a8e2e10717298304c69b13a0c128d6e5e82c8cde25e6f7383ca1c1e55e43887a1d4a910af91a743fa1ea303c946918da1e5708ca949d438579e48728c2bcf2a5488ab0795195e5593add1c41e54a17d468344cbdf60d98b8d9538a790d4c2933345c8a45d5e24a916c94f2f0ad226224952629db3130274d6494f2a791b9c14b113fa1e2949d57848e7b191e4ae20c9b2ac369231109141936af97bed020833bc5c97933052974ee838b890a24a515e1123c9fd4a8373c6c0af8dc469e8780653c9fe5b538b8a5041cb666770a52eabe5efb1112770f1fd261268925e2246d558dead6cc4d170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x1010805200000000000000000000000, 0x124285f2080000000000000000000000) :=
  check 9 8 16 0x2221bd36539cead20a25f354550587a7429d5a44d3a8b28c26c97a7445d12141a4c5e46a33ba3e0a788a06270d1ce226791fe0d2ff5c9ea7d29d464d84da042267d4b88b5382d9f546591174792e8956b941ee0605f23dfe4ac8bbed7e697287db94105299761e8b5787d1f63ec2272b92bfc7b3eb9482abd723ec7d08f1f4b6a34141a60a519dc414878b9f681097878da8b4e87d0fa17f1343ce244a2c4157e3ec8186916016682bf8ba26fb1135fbfdca570bf7283fc5c3e83fafe2ee50da8b8988b96ca3819ec43d0e2260a0fa117335fc45ca81b9d5a9304191e8911eb911347bbc3790982a1e7b91743dde0e26f21c93869dc20a6f4d8e20de6b1fefb1371744a04499ce0a72b0deb93687390e6924c1c526b987a2d3a2470d39503088a2b4372a0621f2f4162e9b10245a4d5e39421e3fa2d27130e57bc650d41420b033bc3dd2e713b84921c12e7189a4d17091f60ba9340872a5ce21138b9ec89bfc415ce9777a255a26c8f046e127f88825e5e36c45033d949099c965a88c241a4a6224fe479b5feef1297f89324aff4450326e2e20610f493486944bfc778871fcef349126324cfa04dd24d244bfc44dfe9340df6e551a3423e889cf1943856a1d7e8283ba34f210615b1943c3cfb44d0510f8290f43ae4041b9cfe6d8286d2367f7da1e7945897a2e2469345df71906d2692f25e8fa1c47d1a933bae61a08d498f66d15b0d14e08336c65eaf701373936c5c8b3c88b5cc1417d264d91a1270f3ba8e0611328df7170a381bfc22c57c14f58b9037388f9dcaf949e441513468415ce774b9132263cc5d0345ae5dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0x1050804204000000000000000000000, 0x124285f3080000000000000000000000) :=
  check 8 10 15 0x7b212a30f60f7237a92373a5c1465aa9c3fd4f093d88996ca321cb51132d9465ace5290b53d9fe3fd4643c252e8d11f07b89a470d92a0649492c4cbf88848e2efb0ef51c0e7216536bec45e431107f8bc0c3fe4a24a7b3ecda0fe7b45c4e521ec3fcf6bf21ca348e12931f681a222bc3684d93b1b7382fcdb2549bfc46c0e5223c8985aa9d1a479267b2361ae067bcc47ba063ee4a24e27238ca043fc7b388ff3ed095f845c6424af7899fe88a0509558579651aa11460a38ba1311899ce1fe9d11189c24e72f88f2043fd7ee74981ff338db9d092120fb8ca047b508b649c4c39e2286a261432f7d92f2851184bbd560de84c441bd098896c49284146499574999a3225f0d8496421b3324a04126ff5192e7111e4b8426930d4b529899117b822ef594a1a4951bbd1a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x1810804204000000000000000000000, 0x124685f3080000000000000000000000) :=
  check 9 9 16 0xaf3f8534892f84cfc1165d97946d915e828379dd1e22e7b1116cbfd46891b213351bd496a22d97f84ce5e5d73a5c449033d82d8fa45a121b4de7b046a2ce29722246902368fb86a243ee527fa228483fe7e7b1297fa5e4a0d992ced1786976261ec29a8b9289784a8491091a0a120da48c5e228982819d1a3da240da7d9ba5d46930ee1dd264e889cbd1e11e6d27422e36d9050c168622c46b648f426273f3d92f1ec3d6228292f0a32cc46127708d87a2249a3c0ee632e9ee1f5471b25e25ad924e8203da8cbe5984c4c364a12291afb4481b30d1f7212e9ee1dc3bc6d46498369ec8d11a93086cbd162fb66267112624cfa368de1fed9444937da3673a252eab0a3498935091628c6d489020da2048b50c4ca31fef5249110ffa4855a8dea45049a2cf6978519dcf522c9355c84810819ee220c651c5c93469057391324ca355c3512222879fe0f6ab44a0649c841f6a1245fe0ab30942fb92c4c1572d4492e488ab3ba8db2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x1010804204000000000000000000000, 0x12c685f3080000000000000000000000) :=
  check 9 9 17 0xe78c87da6ce749cfd1b1267b1f613649244af948af8ca9419cf616a7b0f7234c4234e73fa967225689d25130503d92e59088a5df6d943889ced2643c9787b1ea49a5cb21b412588bee5e971edb2710594649a810f6222713ba2644d0f6c9268955913244bf22731082a84fe3797e9305fc442460a93284d94c6267b09f9ee22891ce10e8dc9444c144be4a10e8d53becc61130521d2622437bee26a58ba2c0d9919270f48837a1c29512ab24c3664ae72f8730f63ed572124c37a1c44a1210f2f48df68ba8ce22260f71329d2e8d049c3d2e3d9ce15e978487397c2ac8d1be267b018d0f2f7d8198f687276ab24e26976c9c4a5049afd0e2fc22ebf49c4cf610f3324d4a911131ce933797e1ce89cb49355a25161cea70c31b2bc44d1a499ec97917739f609e9ae22fb02450e46cfe46e753c640e2772bc8a4692324dce2bc93235f608f2ac5b30c449389a25030d116223130fea309144a7284c162e225ce04bbfe42630718b844c5d16284d932905409ec0db398bb9d4a04bc260a1edee910de710de2460a7b836626714b8f7414d952a2c89057a46362d4913d90552823cc31344a051b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x101080c200200000000000000000000, 0x124285f3084000000000000000000000) :=
  check 8 8 16 0x92c8dee771a4465fed901bb0991bdcee175b221b17426228922e07784c5484c8d064b8445bb0930a44374971e4e245497375424484349a9108925cba6ea86121de5f9ecfa9307d43891c3cef3b9b21136ec26220da831e44be2a6ec2542ab10f23e4624aff8a840ce2970a19791f2307350a06dd223151fe1df1548e2250b941c4f61c5fe49a4444891226220f739818dd50916120796c975091c48484dc5e0a7a9bb3949409b82c264640c5264b096ec44c21eaab24c8cb747b03ccb4a209789a0a8cbfdb32f0f20b69749c94fa444779ec0e58acb65e24725445033d8494f23898c919ed2eff53a34559fe3750d3c83ba5c0ff9595ce2930f721cef3b9b26192821c933cc3c126792d895cb622ff0f61ed124d926bf8b82348724cf25cc3cbf05cbfe5a21e774b9364687f9ed266cc947b8ab8783d90eff6ccbcfaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x1050804200200000000000000000000, 0x124285fb084000000000000000000000) :=
  check 8 7 17 0x69289127f084c543fa266e7dbbc44827c25420a129e07173f844c4428b11449117ac5dde7b25646e2a888389e41297ac6e2a223299294cfb02c9c49b94ad4da40d11212a1098c5e36f53d859109819e52e071948ef84c6cfb1f48ba131144bfc225092d6220888ee7d8acbdee0ef2f0f53fa5f237d834a341c4d2890b5a6a2b110838b8fa22a7d4693a0e2695a85396a8d1f622f57fa1c25d152e5fe1a477c54b92262e818a112b7f92b77a349d848285ff23225f60da693bc971159292e3dae49d03ca5cb28d3ea4c23dfe08f3c9426d4691b4442865e12f257f844c44a177a3446cee9d84812e797f96446c92213130ff8da5e89bbe22892744962a4551324631a564bc95feb93e810eff3e86d469a56a0a13b90f2f0f52fbfc1268d3ca5c3fe9a25d1a0d27713a46a845d97a25f6ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x1010804200200000000000000000000, 0x124685fb084000000000000000000000) :=
  check 9 8 15 0x22b170244b98d916667ac8c212bf44aac3885cc6e2e92a94931253c90f02749f234184e985bb2f4383ca744be5a5fa255649bec1fc7b8b82d4e32320c2d52f117f81ecff170f58b9192e6224dbfd4a294274d27d21efb0a5879f609d849f6a1348f67749c0c11195913159b9f63d48911b88c3cfb3f94e112a1256a73649706b7a83d62a672e94e25b1588c5cf64444bc6c2d04496d2f090795383e9e5121e4893652e44d2546e2a590f58a9174488925c1e52e6329827513313096a6d7f8f536438887a24d93fa341dcfa6c83c9124199c778b9ec20e2e3e87d1253f9117da34911b27aa5cc6ff528368f24e9a4424e247a340cf3d348339c51afb04688d52cacfe4491e3b84462a7f1de2e4541e54b2b1132f8fe3ed2f117f9f52644488c250f0fa44a4c2127d4485cad4da8f0849dd3a44487c25124690d425114b8b527b1109d9a83eb762250c250d97884a249d0a192a3c5aa5dff1b049a224bc25125091a5a82d67b2536c4c49834c6c348889a452b64a18dcbd122748d90d4465e8924cee46c212774496a5291b2f4bbed56ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x1010804200000000000000000000000, 0x124285f3084200000000000000000000) :=
  check 9 8 17 0x31c4160672a34225164097e1722450644c14729def746abc5c88b0e57b92414cc25918e22c247399e90339632f72496a810818290ed906b164ce206b545ae51aa7036cb62e7291622e121741a62e6d828e55f88108940a5b0522e46dee42484a446d82c0c4b5258991729d09829eeef0897fa12247257bb951aa11057785f0e53e98e975a91229c366268b2bc232f72491344b94225fec723610d389765e2bd09829ee0d92ca9d0989bbd1a11a7322c1dd166d08d7b94e8497ee550aac3dd2e1034bc84f77783bdee6340d1618f2918ed9091b9e1a63ae64a24c8722c898525128182a34bf022e432944913226ef31db2045a3482509b4555ccb491822d22e725b1331d121167f08397a266d31d730d22625b138198edd8b882cac468495c9428b0e23dd1a45b1c1ae52206f744e32465b28153a943d82056aef559ee0ff50a34e6115509b43fd427b4981366d46c14205270d12d07d5cbde2a86a128bb94213054690e05c9b5424da35eec791818e8d96a9c4587b5a83c96a1b656ef126e546aac7f8936381ca6d3da4c408394d26f31cb936a36561ca6d117394da8d2ae320da7fb94c75fa862609137502a7089bbcc70829a4da6ec5c72c254257a4c224f616af79183d8a72d5de459bc72c2626ab1365085ca84ab3ddde0ab24e12ef050c24b5829ef033b8818f7509bc12ef737a9cab26caf40891cbc1be46f70da4b91228613137281ed2eb503de471537a844b87ba04b93da26a763a3622206b50da9d45c4162e84a841427b7789b4087ba8484ad5caff03fdeae54ea1c040ad642831b23661a50c4d163b84551683106ff1fe84c4dca43c368d93d56a50a0c2d50211ab57f942116896ea131377aae368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x21050805000200000000000000000000, 0x124285f2200000000000000000000000) :=
  check 8 8 17 0x17426d5e26e467b24a1134493c1371ba49a65aff12d4493615f170ff0d097778fe24a81c5d5f233d8569dcf50f24691746cf72d7fac425a5b2c51208d92cecf5044e365b2fd124a48946cb5fe9f22617e4fc9427cb71905fcccfe2e53f0d05ccae1a038ce4ff5727aaf4cc9f92c1c1732b86a530f9d840d5f07918112ad57d2c92c3c4b6725c8af0bf89ce525949c496a32f58b85f95b1308d8784acb67d5cc945694311a11b4d4fcce26021a24d34d87ca5fe93045cea8324d622533d17e41d723cc352ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x821050804000200000000000000000000, 0x124285f3200000000000000000000000) :=
  check 8 7 15 0x7f2fe42791a41267f1033dabe4709097c8cff2dcf20f558c8c9344891a5e5f9e445e4649a261a0b727caba3cd424cb7579ff234be128c97c057c8d26ad2767210aad2751228a8986840e37354bc1feadab87f8189357c8e1271018d26bfa38b19183da4c56ac48d7f8f70f73dafc9f0fe14b34adc93126ad5f93f199d826a448d10d4896a6b1ee212714993ead57c945785f93f3b348f207d3c91293112af90891a24b71a61a2dc27aa18dbfc40d6e558b757c8e1295024cff233feae2755e1f43ea4c7f93e1267f3fcf33b284af9284fc0c085438f6499366a3ca76320852be76ab45c870893d8af5590f230819fd0f9d8ab57adc254f24ae1e2072345d5e4fa4e1ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x21050804000208000000000000000000, 0x8124285f3200000000000000000000000) :=
  check 8 8 13 0x3b975620b12b68e852850f2f232162774b63615b298188dafc84ac4b90489131b5f91b5c9f66a9f03ccbd120ba7958887cec53492ab4732f42810fad97e5e5d7aaac207479da4c90897ca61e8489e89e98e6b094a41ecfe1e4895582e64a6d4f92d4951b4d8dbfc7a8a13de5e0ee892e5564985caac49bfc7f09ba1e3681bbcf642416a7d2cab41ac932ca44792240be7f98cef3caad1a4241dd038d9eeef1fc2b4fe7ba1c0f2772165e3dddeab24c1e43fca63649bfd6323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x21050804000200000000000000000000, 0x8124285f3200008000000000000000000) :=
  check 9 7 18 0x14325048d0cee7aa5f292e5ff1b05fced2f2e8932844fafcad7fc4c0f242c6e5e0bf488d23c9732f5b9270d0ef558f60e2772bd26113485563d9748bcd65e26a4b47aca5218bac42b6524a65a17f0945e6a9f12d948216134704ad1cee5f9765eab8d824e531343c2161a2530f7fa6b2f044e529f4342fe1aaba382fe92772932d284f500da5955d24ee20deb297fc6e9a8911207a9fcc6695a88ba06571fcf7578890852c9128d10aa1071494fa1192d9f50a27542b908cbd4d2908a21a5425cad50e3fcef14246ab477abd261064f5ea96ca40f53fd3e36630af26a1a1e415e4927a24ba568225df1b40c26cae35abc0f5429431b3dcbe630a1778d67b9dc6e22f250daa11ea57a356a7b2664cdfe819037788d57a4c7787f8f2569dc832265a7a9425c85ca142e4be7793442a343bd12ad2988d2856a87588142f79591b4cc9e0852261a1e6135712b1b142f70953493cee51c7a8f5868a184ccc2b6637a942848953bc6cbf2f092cce124cc948694bcb1999dc878dbfc25e77359257bbbc978777b9deaf5588ca4c819de8308c9b522439724e9144252a43ad4429224a82bc9a913b8274a6770778dbbcf52bcbf4101e5224a90a77a382452d3b90b0d10a50c666609d42c653d4b421c91229dc2467a41bd63657cbc2e4f2125269dd224283c90a48c35171064390a252ff7ac6cbe106911e4a1079489423f9065326c20d42b536ac4a884ec5d5e77841bd42849f3d0eeef3fc7f8d83fcdc49bbd1b819ed6f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x21814804000200000000000000000000, 0x124685f2200000000000000000000000) :=
  check 9 9 16 0x2348710a3d887469b446d563da2c319473fcb69f0ab4289f8184a556849c6227d05babd0344612274f295055cb6368788704ac6c863f9ec2ca3622a103ca35825796a2bd620af92ac522234b12454e1e43ca74b511ab105984a22a716e27c1ee22b7609269520cf48784451a4ea1a712461243484bfcb74bcf24bc42c450f5c8444c6ff2dc7baac57a0688a7c4284f9fe22819f43fd3e5b8f755a0e9e11ac12bcb520657ac41d562910c14f8b15b956839e94c0912e65a0f6589fd42ff8d8a7236a13044bd4214e919ece497ca421e5e2bd3eb988a1e0c14fc4425a7188aac24aa12e92588cbc2863688bfe132b1422856e2453e2456213d9782de5f4f7fc6d0f9484465ea12442aeff8da1e2461ab12462149188a1f39058c6d0f508fb292c90d21e81a1ab13c887a8f3946c183034fc4446cf64fbfc7b84ab053e24f471acf7558b50f29509518e665f21d6f2f849dc2ae1a0f74faad0a44d420a1589ec40c4b606af2e4f723246529235090a57aac28556142ab96a1242bfe360ee7b0da2bd3e52926b920c10c4386b3b95f1b3d8af0d71b4693eab8880ff1b8895e435627b2127fa2257a7d8224212d91c36660a51e4a214b1130cbc0a599cbe920f2459ebfe36879dc2392f444822f9334fa143d8ee44d094447b2f90ea122294929879098d835c6e46af085869fe84a2287a4d6e89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x21810805000200000000000000000000, 0x1246c5f2200000000000000000000000) :=
  check 7 8 14 0x3f9a6368993384bfc425ff1140c1dcf21e51aa52c422409af746e5f0988a06579170869de9281a53233fd6210d4ac93112bc77529ec20e1244e0615e81ca54a1b48691295112ad12a12a35cad1a0f6752355b098881338da24b62668498d1b2d445fe9f07752896ca43ba94832d5160539ecb73d2bc2be12774a8af15f0d4b4b90d60ee5d1b4d22466b57a0d12b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x21810804000600000000000000000000, 0x1246c5f3200000000000000000000000) :=
  check 7 8 13 0x2acef1b0af41a7457a562355a4908d57896a5d5a9115eb11178da5e15e4b4ef1b4be1a0ef2d949e42925d558949dd3a091abe3615e492756f499682de37111e52d04eaae5e588f27724c1ed1a55abe1a8909781893044c6cf6ab88ae44449d2e81ae2f2f09f5781dcd6ff5595b1b1561f5722b5224491b119683c9572d1f412f2130ab64ad9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x21810804000208000000000000000000, 0x1246c5f3200400000000000000000000) :=
  check 7 9 13 0x42942b11ee870f76c90aab1429690a2c414e5184a152d25ad986cd42b4216369f3d8424e20e2858dd6c56cf6f75590f1106cbdd5a0ef4904196ca11de37035882b6272722303498224d72d0f30d07911a8508597c44d71b12f88892c4c7b6c8eef755858973330f6172637bc451343c8c96810a8d27c9331d3666127374be2291a121334fae4b1266049a7a25565a9627705c9ec9f2c6a2850ad43a8636ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x21810804000200000000000000000000, 0x1246c5f3200408000000000000000000) :=
  check 9 7 18 0x11a6b2ec3408d9ae1b2f3dcba4ae22ab24c0f33d4e90a5084ec6ceeb703ccf6262144191a6b2b45091a7f8dbfc25f0d5889aac457886cd563173d82368f1149821a918896d3e2271146c4b438cd61221ad910d4d612772e89697d2127cf788cbd5609d8dcf49692d97c344e84997e5aa105ccb65e2220d32d429423bcbe3687aad6e27aff07b81c4c5bc3c1566d0ab5c95a16e5598d1309d5bca692ff8dcb440e7a055d24ee4284fcf5b31b7fc8422d2625ab9235fe4b496a348da569f55827e52969a56f1116e8d818db23b8ce5d10ab797c369a8907f8d9ee49d260779690b1b06b8dabd6e3dc3fe365ba24952bd560ff1b1115a972f724e81a4c24af7898ff8da22ab1115780ba89256833d8da2681adcd246c4894e56bdc05d2fa761a04b5fe896ca222235b3b9ae36439eeab0f24f418cd250a24778dade5e0939ec4d0d15a03fd124acbcbe579ad5612a25a694491c77096a24d205ccb69e89428ee0ee892755e6b5bc6c88849d7d6e8dc0c05950ab6220ad4f65f1155a06f73d80d66921ad931c6c29e5a792bc06d35c6d565687b98d4e24d5e2d0a7288adaac7f2d6360f6a714ed940cf20ad88a9c56a1cab7b8445ee539241ed4e931ee49aad5e5912b2c8da2667bd264a6c85594cad86a151a10d93821c2acc6892e61a92a1445e52224852461a929de367bd241378bc6c35adcab24e1aaf16e048ce67a7b0919eade420852269ab786c0d6323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0x21010804000680000000000000000000, 0x12c685f2200000000000000000000000) :=
  check 9 7 18 0xd92326c973173dd0d05fcb4f50365ef3b92c1d0395a260af4695b250fa2fcb911b44a52235b245172c1a4860ca4b936cb62e14f8d9ea7109d41a2456b646c90346d2b2265ab99084b55e49868b4366364bc15ad97fc6e421ac15e6b3dc6d3924c1c55e49972c18b94706d8ca433b46c5247b8dc5e064bc3667657c8408d2b5832949a320ad949255e5c88cae4ad6cc5e4a46c4669b030715c9129310646abe1b4b1194881c5126ca750d57857ca40579456e3d968714ea25064b87103d9b50d48c6cf71110e2778d87d7ba257e1114652e7d081c450d4652e419b425cda0d67d12e2d9b62245c95d1e071b0a3c34b68b0358f636cb4932da74d95ccd41193a9ad2243835cb4ad4481823d3acb47d0a63b9b506077569d4107032481ecb72d5c9b52eb1083a22af13a4455f293887d588af15eb70af90c1c4b55f11448818493a849cccfa534ac24a24418933ea2c41e06f711224c419265b38a7572dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Clash (0x21010805000280000000000000000000, 0x12c685f2200400000000000000000000) :=
  check 8 8 15 0x2333b1199da4c4b64a069469125ccb48cbd636ff1124a82d4eaad2541a4d64492a8d8484accdbb1112a0d2933fd1a4449c95e932355a1dc83088a24831c851cc71b7f95cb70ff469fc5f91a578fe11a7193a4e5a0b78dcb5197ac5c106449b6520e29d1298da241b53a44a0c97969ba2128992b3d25a44cb98ca0f3b1eb1749884a54891264588b5aa756e0b695112ad0754a91b4695b091093688bc4d5a20d1b2d03a9652a4486d96b76230301b572449652a5691a4ac49e928c834a75733b056c4e9717498bf0af849075c8832fd12951172da269d2c56f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Clash (0x21014804000280000000000000000000, 0x12c685f3200400000000000000000000) :=
  check 7 8 13 0x4be430708d4595f1144c5782566b3388a2620e9d25643290f757a5a2be1a81c240ea6b889269105790d92a0e593a889a0e593eac4424ff5595e4240c72f4292657c356e48490ca60e4845ba2d0940c1ec6b9da5697abe228912541814729cb62283c0c4ae5a933dcfa21a83a26711b53a25e83c845b9270d0ea0fa6336851cb6754586b57c4512b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Clash (0x21010804000280000000000000000000, 0x12c6c5f3200400000000000000000000) :=
  check 9 9 18 0x35c6cf7489626d097bde32090ad5ef3b889fe499f41172924c3eb64e2ad12f8ca1a8d82acd71b7f9260e2930e2b55ba7406b93c5d0d9a82fe2f2d04ed261296a1a0c70997818d2796d262f358d822e1a57a0d1310a3d82162741868da036ca62f2d5f93b1b5b9262e49aa5a44d2d8697f1b10d4d65a84855cd4ad0af4188d55c36372f2dc1732d8189bbd420cb32d21b358dc5c6c855c6caf8687bafcb93e95a7b0d91138d9f4f75fa1a5ba462240c7b89d86a421066d1b2b91f41ef2d36632ab2fc2fe1b2f8dcd44b6320dab94a44a4e24a57e365733503bca65a275b242c8636ff24c157472f86d41834aac0dab9559f50d9a8899f41a4da3eaacaf05138ab50b111061a418d168dafcda4eade9a89049c96122152d8d8214a2ab2e62224b09042c26931b02fae4bf8d92655c44fa10b1b02255a559724f8dc461a09194c25130e20dab10da3eae66a48c6c3a8895c9225ac46062262257256c0d272260be5911a56b64892e49188bde7605f9f6361f5ee4b6124ce1b3525a0919ecd4ad0ab4497248c363616a569edef119790927a1572918e8f1b09e8f53ad3c1dcf53687aca56b338dc85fe971b20d6695a91240e124a9252767acd497c45ee214909c436642954e87f9c4b12255a04456a7d4593b3315f1b0b793a5e57a372145c1ed6a2d56f0307d5f80d65f459a56a579120d303034a2e0657ad53a2bc4adfe48456a4cb74595e590fa2ad3a57a37357a9c436413b5a9f51735998d98dc945b8af8884f4b640cfb092bc348ab212b538a766a13588c24af92a5652151928a39f66a46c450d2564ac0c222895f9565c96e4988d818fe8b05b8979aa1b47819b215af57fc6c1c4a25f87aaacfa089244fb3540e2246bdcc707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Clash (0x21010804000204000000000000000000, 0x12c685f2200080000000000000000000) :=
  check 9 7 15 0x4db04a716a6083aa2444b66227b00e32983cad6a6e982ff1033c9726c91a1ba792e4d97f88907983912b9364f6a521a5083c909468f72b0793893b0d6090d21a95b0422573178794e07f3eae4dd087a22dd95b05fe12586d0416cd26e886b746ca2d1b2b07311b0395c8c22469364839e61a11283c351b175781f4d243cae57c1c3db0441cc11fcfa710879e64a41cc13ec5c225161b3253cc8412ba3a2e1edb3072823db04b70d5fa4c3dc7babe120b992c3d115287ba5f3511199bfc508a106924c8e7d38afc5a834cd53a46abe0e0a17fc6c9ac441dd4246dfe2532f2355f096e893088c1cb2273071dcbf929f441d129d07fc94f244a233d15e25f1111130abc8524d12dd90818d2e46d091e4ee25cdd2249e52822643110ced908b42666772fcbc10b079a94a41d270f12f8391a339126e94a4450749abc25f214260ebf86aac2943d894c1cd2285731792a060753c83f95e5d44c867a113213044850991857c0c57c24a1224b983cd53a252af10f9d95e790672e838c1d5e4989a9de224284e9dc853da25ba24e8d82fd131b88d1ca74ec13a518d85fd1e0e539a42fe4a0c1848a5449233750b4903c9fe2eaf8d91710f5ccec1e62e91abe0f410499e4fe41d2746d175f9ec8391b3b90a1a42255653916851dc9e2230709d34a2420e2211284c6cee4529cbe223071093bb057e13644a0cab14a449826e95c87a469e844aac9e6b57cbe1ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Clash (0x21010804000200200000000000000000, 0x12c685f2200084000000000000000000) :=
  check 9 8 16 0x296830f1ec93856c3d07a0a22222bf222af3d911056bd61e1e55ea5374445ee939ee76ab2222bd4a83894c3d07a09071ba83c9d1b3dadc20eb95a8112f583a1e8d9b33508956c455629a4465a4ea242269a4ec1d6e0224bb0f41adc7b1198d883106892e4ad8788957aad4b2f079282bf2344683c91a6957892c1d275f893a566b1728cc1cad87ced264cd2743c41d7f4724e49d5e8785fc3caf4ce0f3b5592721e5f9ac2257f4746c214a5a3c446090743e8224b0749cf73b5b83894e8d0a746a1c8d89d8391244d7e0e31b8889d52aac089969825757867112528d6af4184e9ec215728915ea55583da44895fade5f0d013ab9839ec304d23051b0f0691ecf214d1aaf9d8449a44ecf27b0449a66a7ac3c20f3b3c96a8dabd6f0312d888910279a50a36cb45d1720d6af1fd070d2756e3640eeb717eb70f03badcf2469fc0c277224f62247949abd4a09a93cf65bcbc14ad93d4a13d8f55b8434f2b92b48d49886b64f58d894bd6067f03fcec07d2d9ea5f34a4e96bf1251ad1b5b91a4946b3643dab456a3446c0d26af8381ecaf110be3f83babc7f3da9415a3894e6717cb64687a9e4fe2948d11aad3d55e06d16cf6ad5fa4c4992f868da10d3cd047b5296a21a5b4eadd8317 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Clash (0x21010804000200000000000000000000, 0x12c685f2200084200000000000000000) :=
  check 8 8 16 0xd28927582244ad5fa4c3883c8d323174934e883374419bb1124c5690a6317e25e57d0646499e512ab09215f413c86e9e53a4950707957a1e5fc6c5f8f206d91a0c798dcbd220afa09e424cd23c9ba44a7487a660f25fd1e5e9129adc1831915edd97a824d84e974558f2710e21753a3ca0c3c84eadcaf3892d88b7512a50419d48525c21489558f6609744195610b4725c7907b2ac9b1b2fc8c0be798d982a50890f6831e4beb79783ca4c5283754a893cadcfe22f1b42443a942947944897c6c7948adc938788b96c44aaca50912149a1ac44906453cadd5eb10c146962172b116246a94f608d35b041ba7d2b5627f25c5f49824ce27b0d22253a3c96260c3d6e15e7b1220896e907233dac46e8691bab1878be9309d5a8834494a0da3b58893c352110d60ac49d878f60852bc6c7f57adcef03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Clash (0x21010805000002000000000000000000, 0x124285f2200200000000000000000000) :=
  check 9 8 16 0x71579625cc943fe530f0ea10f2dc95624e95f090b946c4417f298c9fe4ce220b13fccc9fabd2783a7c2b44aa7cb12de4a07f3dafca70bf568569b65a4e9eb274588107b0f68156afc9f0234f2dd2da54408408b2ad5f9624f907252dd4a9fd5e204445ba9508192afcb187c5c1ee4a2545696222d5f2744d4944899a1e838c8af12583a569544d720b14d9fc3c82dc1cb74aabe46136b12fc4aae404aae4ff4b57c1e2e2fc9f092c4d3e4a97e8b0b729c44a567a16e9f236260ad45a7d7f330bf2469527e7e52abe230d22e254254b6b12b4de5b8f52330d8788ca534b2c55e102ad2bc298569b4f653a665bc4c8885bcf50d2d95e95036c650d2d95e12b3d94a2eb14fc0c83840c955a0ff42a9cf2116ad0ff3d93ea78988909b2c97325123448f227d730d08d5794e714a83ca5422632878892561a10b2d8babc9f0b22530f2b840c65131273f92557c5cff3d893a2c42a5d3ead5f89c9ff3b48c57c5c4a91a3cc942d8891273dafca7898b787ca4f51062fd2a4689596c9715f231ed0745d123cc3562e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Clash (0x21010805000000000000000000000000, 0x124285f2200202000000000000000000) :=
  check 9 9 16 0x87a7502a514a21b174a84083bcea773956297234f6af058c240feb157a252ab7103538fe222af10394ad42367f44adc2056a5b82d68f038c8b744c4c2e4e65796b2f359110778488d88bbc8cb95ee1845b95e894a90310a1fd1225a22653033dd172d9b49796e1124aadc6d3f94b0d20616e2e9288ba261add58a7c2bd4a03d96cf24a8379e49557a962e0ad2cc445ad1c2d623074ec2b55e3696b2f08ba965a428969ae0651c96c0d338889996a859780d73d81d1c428da5acbe3629c88902529fcf7130f51ad024cc1ee2639a14f556afd3e42481c34dd0979ac959984361e96994b58990f0ef9ea56069d12f99a1e0ef96a1a6513ab589877a1e853c92aa7036cb4f2899138181b4f289cb5de4a80ef338ccbc1732d8c9e51386a941a4af97933779ca07f35cb51709e852665ac0e2610ae51130d5fa7d6e8b12524903394955a839cbc03d913458cb950391bdd5e12a819bc4452d8ba0729206f752825caf46c8ca5025cf6839bcaf3b92d8bc0c45d5e8184bd5e5915e8986a542361a8388d22496a07298b89712d94c6d0f7fb956243c40a0c6ea9c14f174be1e12f31c6c1acde134955fccd1622f2357c3410799afd162670d4a61e21a952c55ee5266162e54361e12ab557c0d6e1ea6b0ad1eab13dcfe0855fa5f2529d17332bc578869acbf888af053c46670d97825637337f9cc294fe57845cff1b2bd627ba0c6e96a538af15f3b05b36add2a21295225627bc0d3e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Clash (0x21010804080000000000000000000000, 0x124285f3200200000000000000000000) :=
  check 9 9 17 0x1429b7fc6c2c61a94c0c1fd42162569fd264dc8c81858c342fe12ad3f9034dc1c04fa4e4f3b8688ba5424d2aab0bf48a7c126714967248a12ad83a2c15a673d9210ef94a42dd8793e1423c9192b5024fc0c27a7925606939ff23079254e2dd172121389b4773c90e0f671142b91e52a4fc1cfe12b2f077869ca8bc3c254ae25521878f7034d82272f869cb1b5589310d939df13094c864f0303be6a86974d2242b93bd0a4b429b0d42c4cf5242898349769b0337889a1e43ddf4355a249983fca43d8879a48937a549f8188710e4a9fc9f49c1c465220f677449035ca9487846e5a6b2566642813999cedde8b9a62621a690ef89a7c44cd30f49b75169d088a2721459297283f9275693a9f8185092a7f9190f088afe662744a61e9527e068b2ae0e0671fceea12129f21e9b2ac4f93a2150212a89c5c29e4a8dbbcd28b6ead484a1e46c83907728b104ea54819096b298b84ac5cb58d9ac09d35a05ca3b91b7786f4aaae462448b8ba1c4f24352a8904ac34ad4893f070f21e52aa501ed624acdcae83a6e0620437a94a10dd34852c3488a1e42b75124da54246e52944d9125ca56ba12186ced1777ac40de2ea24814588dae52a4345288ba2d122db74b54f9ac1dd221e52a12a3c9623d175120b186a242e8453c9228b1129503aac65a9f52845d128b0f2505129527dba7f41877a249d1120ae3da25165c810689276527b408ad0833da04ef024995128b08b569ba2e53a9f35c84246892982689b4e9ed022e49082e4af3b86a249090f44b75167907b41886c0d0f77832a44854fac440d364351248424ab92d8f30d10f34a760e1119ecdd1743c486ae89243076ea5526af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Clash (0x21010804006000000000000000000000, 0x124285f3280200000000000000000000) :=
  check 8 8 15 0x4a44ce4b0711950896a85de49a240e7217b827dee6d778449ce1a13f2b06344e225084bd1b118d9137b9ec2fd3e49a241126f308284f66d225dea545b6443d1345828485728f553a063221a713961208b368f6716c890a2cf721a72919509b3131099692d4292d5081be273d12339c35b2ef44a744448887ac6ce613a6d45a7ce211b23779ca2229f3bce51074f9caf540ad44280f65d97c44931bce244842913111bc1ea929c66689bfd3e07b2e9c40e246cbca71edb244a2cb11b21cc633890989a7e1a24c4251a3689344ac5ca08991bdc24a7189a223dcb18492d43512850b129a4c1167b9081ee7f2186a1e0459c482a724e2643846a4b2311a0a73b0e3113dc4d0f7bb65de97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Clash (0x21010804004000000000000000000000, 0x124285f3282200000000000000000000) :=
  check 9 9 18 0x3dc1b27346abcbf06b52837c0d5e5fc5c1fcf604539c1c7b0f6a103dc84e2975fa1c3e90d1b281c6c32c44e25082fd421250ab54083eb64a10815a8b5439ee102735f9c60e143130a1898f7819bc399090daa15a8388ea736cc44539ee3de0616c5091792ad4e589a04f63bc429b23de061298196421a53998c681b6509888de711de8186f1ca850d9439c472a14b84365e4be22223038b97e71102204bf8da23134486d0539acc681b65132bd4a9f045922ef6c87f9ac0f6594690ab122d2e2044a50996a1a4954244a5c398329b438c1ca5458938869cb474fe267f86d3da0e714b9ac899ca0ca531139d9ecff36a0e48486c650942912b14f82c4b70f0593d9fc4488c8466727b93cee0e87a2c4f818d3f0722420e7144e7644c38c85254341dc766d8b9ed16d906cc851622645cec849293fe2644ac5ca21b0724a466262333b3d92114258c960f3f3fc49677274fa5d7e1232527c8929c394e21de894587b40891214890f68105729a2c93871838f69f35c8420e7b3887b4088923288a1a41c122539f9fe2e7b45afd5e9307b9627b8191b0f6b5102af4f81fe9748ac48172813b2940bd421cf658b94a526815f237293f071631715e246b58b8af72ca414b17458204f6af4f883ced1708d7bc8dca58c642bd3e12eb12bdcb0901f60e3dc447ba94a14f92643b664a126af07babd02589ec2c5ca9708b6ca954e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Clash (0x21010804000000040000000000000000, 0x124285f3284200000000000000000000) :=
  check 9 9 18 0x979dc3dd5e21aaf08c9354492e5a51c7f869fe9758a7c0f6a15f813534a1c973e91ab51134b8f617c7b9ece6bf4fa2c13eff45e4a3dc7ba7d5e0dd4a9a4d924a8d0f70ff4acfcda9f5aa6c1ee4bbbc4bc3cc61b30d1b26b0d94f9624bcce7e254589ee1624accd2e9f0736cafe8e040ccccf0d39421b3fa988cd350d2e913435027b096b9445c368e0bad909f999069d106af9aa2425af79084aa7c4089f4a9730d9981ad628989a5c4368e40b765e4843661a72cbc6cbbc4352a3950d9792177a5cf7097869de7babe4624a950f644890cd5b26e89527cf53756a7324a18d3e1632544dca2272d4852577a5dfeab17212add55845829bbc954855681ae491284f640c8ca4c3687707129bdddeab1161eeef55ae51a11211af731890a1a8989aad3e0953e849c0c22c959f9ec22d1a9786a9c0f736a266a3bc9f2fc25f339f99c14f3f3d8bf44a2c246899ee7e4fa5e1aab6c8ef09745aac495b21216c9c409ef7369a4fa9f2463be1240a325c8697aa344d853bbc9555834a2c44e4b094fb756a2ac9f022d127b4993f2154420cab4492e1364495c90aac97a7dba9525a8692abf25a24aef46bdd5f111423dd5e3dc8b83dcd2531ccfab50f55a899ad4e6bf18d3e07f4f844a7d2eb122e91827d17a0a54de08da2c5c9f43d1617e5892b0d3742e52a9da8abd2627c7284aa75264853eaf1174586cc94dd4f91ab54d82765e9724c4842e5ff255a887c253a11321425ba9516a21271374485ee634b89fad4e657a7c4bd161cd3e0f27121295878379ed0f0874aac41625399a7d2e1ac90c8c469629357c34276421270f4cc874864a08990c349ca129d4a9212427d2bc58891c852b0d5cb955707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Clash (0x821010804000000000000000000000000, 0x124285f3284200040000000000000000) :=
  check 9 8 16 0x50a1c818364fb3310d6ca1c7f1033ebdd721ba6912192b64025ea64f9a9f652485117bc0c735a8d90d995a84364f51ce667d5fa7c045d16d94f9b43ea94e55f8245ba4ec843661a4e90d424dd4f88696d0f204d946a54bf57a4c9793a49843cd3350dd88ad41bb2939926af0b588844b755f214a81ad5e8884aabc57bd6367306390a22f70f55a87aad5161ff110897fbd52f334f889424998b9888797a9269707924e42af86aac1cc48607175782e6067f06cad450afcdda9bdd3e27493836cfd274bac41b44962ed94583964a6d4b84fa5d6252afc135224491a081a249d91c844e9e448afd021bc37afc2e4893c8895f91b17458a51216ea4490a74274e2485bb0314a44ac53eaf4983690958b94d913b72ad44350248d177293eaf081a5d621ef2340d6a4ea5450a060d2951ee9f5a93a22f0306590a7d5edd4d84abdc12a3f88a5c12f112fe7e57850a229f2fc7293eaf7b9cc17ef52beb61cd2a46c275ea9ec851972d0c1429d399113d52e1e47b8f795b947757c8d567b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Clash (0x21010804000000000000000000000000, 0x8124285f3284200040000000000000000) :=
  check 8 8 15 0x52a6c4380c32d3ea949512a7ba354e5f84d65e6344c12b3d4367e1139ecfca597c6c44d4a4491af755a2c9109f4354a22c24db27d26edd5c8f709ec4d26ef22c4da554e12aa73dc7ba7c22d4af506d4692a77172528da46840a948d7bb655697081558a11161ae3681846e3335484d97b9f53e2ac236692850e9540c509021b26b29c4249e4b9170304592f539a91b48606f73ea7e7a12aa726d034681a52aab11745a13036ead420522225561570d37449a44812d53e3743588d2950245c349f9780ef409173d49a2444a9424d221239fa4cab4492d13e9352c3422d260d7034f83aa7d225a89f032a7cd64588b27e528952b764214a9f40c13d8dbbd565d1020b32377a35ee116ab10d8ba4d7eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Clash (0x2000101080c002000000000000000000000, 0x324285f2200000000000000000000000) :=
  check 9 7 15 0x6cc344588cc8e4a5a9b4bf25c4f85fa7d2f86a5a8908908b4fc366692b74848276795295c7fa35260ae499b445a35421128b1fe3fd1a930da45a862a2842947fa34fa37a4d158285fca42266646917111098888b4552a5291a931254089345a85ba0973ecec7bc641132b0d28d9d88ccfdff15036a24a1998a1468fae5045a34e2464d2508a0c551948512dd42c1c349b2434f22233d7b82fd266c9e41fe8541cd6b1162175063750e1ee5742a846c8d9434f2035cad1946a14d97b9864a0797fa34892c422a83a34a236962449a48a8f79684fc1d0f08996a42ff9983cac64a8512e3961e83892a5dfe5fa4cfa14a0ae6d2248749c3c142dd1b25f29489a3bbc0daa12248a17cd2bf03dcb72b388fa10b1144a7d1648c13f2d3684fb752a20e690896e95383a7c225baef46c4448e92112977797e930839ba8d224923c92f1112bc1c9336a8612a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Clash (0x20001050804002000000000000000000000, 0x324285fa200000000000000000000000) :=
  check 9 7 16 0x1be768b0f79dad49714e848954b88d5ac4427e6603dc857ef73bd0f458a4c3486c265e113337f8a10534d2bf27e66891129788805d73afc9f44a4a8b21227d428d1f439cf2254a20e66f4491584a760e851ce14273c3e5e41c8988844c44b1053a34f2589128502e60e859294ee74b83fd025cb9d6a8f094c3dce39c9336888bdcf61339da233983841d025f266849b54241c4a52650c3cf704f9786f2153e49ccc1bd4288c25121ce43c27e0e73ccca73de32814242865e4f8851f51628612894e849c3c88927090a74691221e44a1612b14b89f06b948b2e75aab42e65a1b48f498479266d5095a1b441cdaa10932c9e41cc923cac51a0da23cf250a34ad06d95a0eb10da4bae50a222f704fbfd0b1524210b159da23070f2047a4ca25b0932c9e51a4295a087368f6839a48524d73253e807b9f53f479d9a42253e09f44cce5e850a3cbe0e7ba8441c4ce0f0f9da4c05f34cce0e05f2c9a51311458a4c348aa7411f47ab87d87c8c2fe2a5691211a6d058cae930f91a4c83892a362a21e5721e9391a8441d1a0daa156c46120459b47b107359165f1ee838fa9f9d9a56aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Clash (0x20001810804002000000000000000000000, 0x324685fa200000000000000000000000) :=
  check 9 9 16 0x2543dc46a9d02972e41bd2a1bab91eed939d6a1b2375725896ce74ba3c6c91506ca9d3a7b16add45adc4697224a6b348919a6220be8b1eeb56c92522d0907d2f8f24ba3425e12b149a8c06f52a3c7b4592313edd454365ee22c3664af736a3d6a4e892bdc930fa429154a884a4c48e4a5aa352f3694a8f1116e8ff1bb11359ee9f51cac27c1ef2d4550aa33e83651e51c6c8286cd065a43d26b7445162144450a9704b4d6852865e1a4a15b92604fcae7a4f65b5b08716c939eb7622a384a241b47b9292f0ba5b9ec96a1a8907b9864aa5458d925a948de890d93da9c284da22d1b4bd13094e8f708d879257bc8d6a03ea25161f613470849165f46a4c163254386cc950988bdd4647c22ce68d0f792a1428e8248dee24d118489188d499cf4982821f23a49648dca509042a364648e7288a12f70aec8deed99282aa9c8d9239285553c7c22e4a53b6509869c410929c950ab1020a5b8f926593e824e830d415167b827e225b2152f84a252ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Clash (0x20001010804002000000000000000000000, 0x32c685fa200000000000000000000000) :=
  check 9 8 16 0x27e1ee6d4790a46a2c212a110ae70de4550a9383a7493a3622b1b42842c3c2161e870b9889be0e1ceb92140825d36b651eb50d9358a124e1e14b05494a5a3707375fe1f41b5265088d27b110daa183c248547823cd28b20e1ec6d92a233d2222151124e4a1a60a24e2a529f4849152131124d12dd5fa8c8a87bcece78388920ee72155a06b838f71139c0b2717395a1ff2542c6c24b3b42bdc2b4853e91e10ea73dcf6445ba8b5a87fa349d224495ee01b4fb4d8dcb5fe6913b8a9ba276dd0f79dc568e46c1131b96ccc2671b969baf77fa144282360a96c25124cc4951a93c260e1b423612892e4956ec45469f050d125fade2a0b53dc4423d2e4e97ee78384b8294f6d92151e5197f2524a1ed1e878a35fc6c5283796427e715694ad9224f7117b828d734136447e3683ad4366473905cad4f673c44214998894e96ae783c542fe7216ae71261ed6a44447b9d2f3d5c84bcf5b32511183842a230744b752a1252d52e4953345947110974963645b9c0f6972d55a5189295a8142844a147b112ad24aa32d622f70429f6361ef192e56a39c3dcb67b23244a1492ab52e4b45aa1546ff4fc8417f1b0615fc94a74a8890712f8f644ab45f8979c55a3d9732515a17e852dcad3685fcecf644c6c9784bd13331ec9595aa79fc451608b97cac10b2f6c89f22d12ad056a9d022541ece2ad25e8945add3a1098da3c84916146228905d9d90a1ec88a340de8597933889c5b2848889272d4481118d9cf493896409d379466645a12894fab52e08544cbc88a5ebf0ce3657f2502dd125fcbd0b09089428b9928858492588a7c4453e112d9215115f92617227e67119382fd6f3b87815c8934a22592560695bcb5123da14a597a2d470d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Clash (0x200001010804042000000000000000000000, 0x200324285f2200000000000000000000000) :=
  check 9 7 17 0x579ce2ddeb0743c2b4ba43caf519645685d4eb645b95a1ee6d25e5e0af2ec1cf607d2ca5c9d73a046e842a1c7b3eae49e8af27a22d5f2939e0e4d8262677fcf5b239c9288524ae7839f450c1dd1e3d9ceff3dd112ecf5720ff42a1c39c429096ebfd0f3395e3fce74798c1a4af94a1207fc1cd24082e9a50f1f3d85c9f50a73107879b2215113651e01cd1b25a3c1cdd57a8e569512e11e7b8282e6b2a38a9210e70573856a5c4863e959cc8309d0f598a3321ac83b9ee56a37fa0e038a148f3698c109429b49d998f656a5caf07a9c60e0da711dcb92b50e589cc2e62a0d97bcc41c5b3211b32b7f89d2bc8d3fc42a3e0ea3288419ed071ee05f29a1e6641a2c1feb14295a16285162f5040c14953890ae7839cc10e853d4e25680d6e738c1cad39a5c88834cae2a5c92e3dc90a5d153d52b7f8770e2853d60ea33ea7c4f9fe8885f07fcf64a22e0e955b8174b73684698e470f27c444f594bfc8cc1d4624a95b9c7ac6412a4e91e4b9748794bfc266e71ea243357397c959cc1c20dea8cc450223c4a51e84a34a358848d470f39c23dce51c1c3fce7928e783a5572e51235c8455ea6912f8aae4d9888e704acd5ce50d167b9b4a32b656e723957211a4a9cdb20349de822b5b2512e5ef23091c84e712142947392c88fcd5729787808d8ac7c9528ce6d923e13f115191eb97f897c54dd02bdba634aadc3ba8c12b418aa6a710974295e10a9751ac612ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Clash (0x200001010804002000200000000000000000, 0x200324285f2240000000000000000000000) :=
  check 9 8 18 0x282ad3940414e34fa9c7e425cc1c87bbc39d2e25e8739c979cebf27d0a1ca5f17e2f9b441e4271568e743c83afd6e2e48d2429d2fc6e8e54697e17e714f843a5c5fc95ce8505fc365e21ee57388925deead29ccc4491f13f071ba4f91ef712ae79090f39e1a7782e65b2121e1418fc1e4277d0d5e4cc3bd125cc844296e7920e20eb74461e7791e9513e2666727d0a47bddca0f705073c861e2de0b253dc4f90f5696f336c98c13ef50fae70be39d3e9d2fc39d7eaf044abcf517e6da99ee0e12aa13bc2253a5f9a413b21839ec778e29f04aa261e7bc44224bf87a2a3d90977cbc47e426c86c9b64a1b27113a9599b9d0a3d486c2428502893bc444e297017e66f54090f1131150b9487a22d95690f25eef5b9cc5f867254bf368446423ccb4692fc5d448f76e81b440c565ee5374a510f2f9ee3be2a2046d52b651e14ad93942fdb257b9c0ee795292aef5ba0c1766a25f3513ab73690505bbd6b62bc840775fcbcba8884ad7f2f348aee5435120fa1f51294973214354a4ac5f89ac3cbe4f82fd6c9593f3338bd4af05fc849f4355f471333e82e4ce5386843c9f3e97f3372cee0e0d92926ccb61a3e8889f6132f77823ce28908f3382dd1c7b5f8224c6479c43eae53f2b017e57d3d132b3d60a989ba0899abd60e888891b441abd4b2111203c90e2b2f2251e106690fab94f8792843d93e895fb94968acbd5111732d8abbdeea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Clash (0x201001010804002000000000000000000000, 0x200324285f2240000200000000000000000) :=
  check 8 8 16 0x5196335099cbe93232fc2c4a35782755ea3389bb0710e1ff1f0879a66a8539847a1e26b0f39c1d5e0174dd2291b475797f070a16ebfd4619c42a5c0693bd24a2a32bcbf0a347a1e0712de832319cbf57a3f0786a54162979a95e0e263038a7652af518959c4216669704ea15119aa8dfe9f044a161e838419e434a554243c5264a854452e2b72f246ff17e3e8929f52a41a150724624b232fcb72560e11a4cd63254adfea144546e5097cd44a4da97adc2250a142ad36bfce623c58856c7cc6399dca1a152e27a2c61e6ed4d5e1ec9713a1c6222f9432f0b1031cd4fa893b93d27b1525edd8884d51353579ad46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Clash (0x200001010804002000000000000000000000, 0x210324285f2240000200000000000000000) :=
  check 9 9 18 0xcf0d27c4a93e43c1dd06e510d3c9129527d0a0737fa1ee55b90d0813b93e8956a743fe0e04ecd60e7125aad4f82e562850e221e6742c1e1a9709194b49878ff1119ec851517e0d28587c352a172ff0224859acee0e26a8921446a54b97f98d3ea30b9869ee2943dc925ca34810a5388b92351e56890a3cad589dc13f07388f647a66e717210f72c8dee1e5190e5479feb958a152e14a5fc3c869234694aef25a9f5786910a52ae4d90694690a9a856a148d7fa7c918234ada4c8e1e86846cec852fe0e2c47b9333de466911b2906d58942b97fb9411ea52348535bbd4612387c3409f829de7bab4e24a96239c246ad77c3c39dca4fc1e720ad72a430743cff8c9230cf0739c4351e95039cf2b14792d42b949f5ca5c11e8d31a422353e2470f7789521e6909533ae4d986abc91825d6279215726c88d123a49a4469e43b95e0ee51868dab93652a4542e4c70708d8c972ff4f8ad10aff4550d364f777a8cc3250f61c53e728ef0f2950e69f429190f77793e895683dc7ce70e67704ab9c73bfcf7929ea1235c94c733bb942425cc1ce21dd5a04a4d6e738c1cad39a7c878ff92895042d6dff2143c4290f495ee7f94e46494e6ef4b81e4ef2512f5c88acd50a7f8ff88cac3b92b8a9ea3d62224a770714966a8513538bd60e042c1cc73308583c9424b4d3ba0e42c8410a7b2269b2b7fa7c44841bd519247258a897445350ee4d5eb2387823646691418aae404e9dcd323a4bd52b7f9354940ba42a4b157fa1e5f93f3b26af583b940a53b92f4f97a4a0594b93e7109727c8635a244f52d3d93d3d48797bde224a5113d42b6225ef41a49eb238784b97d2b20c9792f05cc550b4f3b8319dcf54f84a93e3bd3d2e6b7fbbd467d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Clash (0x1810804002000000000000000000000, 0x2200324285f2200000000000000000000000) :=
  check 8 9 18 0x21a82a1e970f787a1a8296aaf01dc93053fe5e1472981a55e4b5ee8d294a1828772bc95a4c1627d95bde1e7fd2486b664a021e56f79284e9de0b4902761e9e9ae727ba2af53656aa3092cfd2e5181f4da592242265a25af792a8c9d04ba34b2b5829410b582ce449858a15ee0f729a5e3e3ddb32587ab40a727696856c8d95a850d24d9043c3cd26cad54621a13a515ac3d0557adc3d64e8790f10f35a5c875183dcf69715e28a7b7ba34a10f7519a4235472901ed2e6d569024352ad9928733dc3655a20b3f05b3ebdcf603d964d64acfc408ad2c93d6c972f746a5c2552e434f742b1d4e2dc3d50a4aa8c97056946f731e7a6ecbc2e60a10ab928cd97b8850e24aa8d5e72a356b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Clash (0x101080c002000000000000000000000, 0x220032c285f2200000000000000000000000) :=
  check 8 9 15 0x8d23220c8cad4a746a5e0e325082c252529d1b1f3dbdc12e7d8f94221f2549925095929f51a21b1f2843c8434f31f284e69524e1225425420a794aa350d39c7c37a4d5e0e6950611f4e68d7b94f12a4bdef113fc224494e6954141cd1a4252af71f825612731e4bf1f0b54d88498d1aaf3d8950b192844c352ae52b68fabc4951a449424a84ac85256ebdc5348d928469c4954961a7942c1c0952361293579330f250c948ca4a12a7721d43091424692a1124ab7418489254e641a3612af7b883c342841dd6261a4c94224c68882be4a869851b09094a4c2c5267b9de5620b079d9f61e04bc265f2512e1cb3b3b943070389a4ee0fa971de4a9311984a664264a257512843b919429432543bddfea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Clash (0x1050804002000000000000000000000, 0x220032c285fa200000000000000000000000) :=
  check 9 8 15 0x1f48d03bac49b4b84550a5d2540ef094a9628d5792f88a3c4265e085929eab14b96aad1292130d3d4954e84093a5d2550d57adc126855c8439a4794695a15b97d240a2530d61acdb2b46842a855b25044d24a249c361226b2f44495847cad1a1268f5c95b250f244bd4fa07792cad1124b0910e41895274ef291eab124ab95aa8c17e5e1e5091eab58783b9ac9308d429624451e4bc4955a5c91eb1a8c3d2e4cc3e817d26516224ac24c609297e827d1eb333cc3c1f458d1c4965693ab8234fa93213113d61e8f5184ec2447ad43188498d1e21a4e9dd460e647cae974708f8782564e4d3b8c66b16213a95378319a4b184a4d5f0702d662b74e8b1172969ac08592ac61ead4ba0e18c26307a08a4bd4ad979627711a969074942161e7725cfa26725849ac1e51a41d6208f5cc942b64a83a34fa12b070775895b2584a4d46ff02e61f2183a2a43d1921e7fa8e664543dc1d0f444446925c91196abcad0439a51a5897210b1596843a34469e421c8f34ae4faa39288cc442bd7288a3c3e9250fb075ca3288962a32b56af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Clash (0x1010804002000000000000000000000, 0x220032c685fa200000000000000000000000) :=
  check 8 9 15 0x13f99a5c52612a30af37adc1628f4b8935254657c9414e9d2bd6e56a0443ce61125c95409392ae61e1c66679087c9563094b84288f24e4a791262c51f0951816309a3d5d5e0894e8f33340c1c10924d5e8f03c9acfa15c894e92616b2f20a499f41b6128d4781e51e3b95c6b24d5ea39583ba5c069849dc8930a8c5195eb786810992c3d472b7f842ae44251aaf16a4143769250c244e86d294fb0f0d997bfc2125acbcda2e4369a4853e91a8f21e2364aaf95a8d117b8850859aa748488f5abdc114693e894cd53a13b929e44ee4af708d4464b09479fea306f9281c479a39447ba74dd848399c48f06b23cb928a8d6aaf10f428b5888374b2b557c849983cc3c8f5193a5787308f216823da5c1275743e82af3787923e87a5c23d0aa30712f823e56692c526af84c360e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Clash (0x201010804080200000000000000000000, 0x324285f2202000000000000000000000) :=
  check 8 8 15 0x11260a0c4465a6093a2329d4b53e5b1fe9b03d5067f8d8f2049bfcb7353d5821eb1b1ca7b041bd636ff07b3f926af0f53893146cff1ecc141a7e5a3941dd263f9a40bea13f9ec214d93b9269f4ec5c1de6d3494a3d87b127073053e12972a1b0f03ac345d4494aaf3bc579de7b3c82b8693f869579de22e854fa2415c9f44b042b93ea515e9141a2c8c83dc355e7f8919eca5a7c8689550abe0e11b77a2c7793e952c40da712bd120da9f1ed2a8360c24136959193703ca566291bfc91bbcf626c9ea541ed169d60a9c2bc1ecb13b916851c41ed420d2771ec7f4acf4ba12a41c7b4f9067780d331418959ebfcff1b083508694ab9427cf68b0f60f6594a916c136883c2429dfe7b12313ed93886d27c77349fc1fcf60fe7b3889f0f58793e6960a2d3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Clash (0x201010804040280000000000000000000, 0x324285f2282000000000000000000000) :=
  check 8 8 16 0x949b5829d129839f43888cc1d16e507d8cb74828275ea9595f219da2e0b94b8f598ced2945e3606b3d9b420cb9368c29d13d84a328d60841cfb191098388d6096329044e6717839829884651a4ab05092c652e507d8cb7415b319c80db1b9ec4c8bcc422e7b2b60c168e4b022dba3d9f6329587b9199da2e7b05ccc47d36a32978d84a97251172243292e423e1246e531738a74dd04b9c6128c91b3dd1e27413a6923a56712c497949f60e0b94a9b423ca245c45d1f193090709528c24b9388d29d60cd41a4fa5684a895468fa691299a9c49aae60e0fa4251a3d884b955a711eeb94b808d9aca24192b3d4695b096082bd099c9c4b96ec443d86972a12106f70949a4b9368f61192e6ae5b7bcc41724b3f83eae5ee978d9ba12b3ba54274ee095c24b92da74e23aa3c4a5ca84a3582ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Clash (0x201010804000280000000000000000000, 0x324285f22c2000000000000000000000) :=
  check 9 8 17 0x9dbdc9d89d96d3b073fd11089958838c90d0419724e96eaf199d9fe254892344351a41b1e22c114a1233b8ca0a1bb198384487fced2b5c8f72d8887ab642e54a8306d5c8f63594a978d8dd25c375731113a4bc1c445ba7fcac4b88ccd5721bab988a0e589ae667d0934785f1ea8287ac6e5a6d4492a0f64f4e90702f8e68e25a247b2948f24d5a5887b162242b998c6d1104eae4da3e84b573318da22a50f6c14188d9ca8920e4494a71236af0ff46e5a4c60ac146c5c20e361ec3a91b2b6ea0e13372a340fa6b46e221ed267fa5c214fa045cb6453691747d6e221ca7d24e0e8956886a14ad10a1b4852b6369712707588368c29d21a8d0971066d24d120dd479cc94a5a7120c20e7a86c6d1a492541072d35a3608b915125b56849c34dd4a845d12479267b96c3691930a0d3a08f25d1c444c26b3fc11127d1e7a86a2e7fc6d1a5f0114d289254b6036cb513116e82fa4c1ee5a9756846cdb3d4b429a4c96bfd1a7560c243e9261b5828895e20e8893141d2671119a38850da8f1d4a588842c452611f11295078ba242226d9a9ba445261318d9ba839c53a0db3941c374eb1152ae41b82e4da9d21a8d91927852c6c225de5cc46572d12989a3207589ab4b91b4a52765693a386d07127a74a51133683962639388eaad8bb04b6212dd11704f839c4bead0779a4d625a8bc24690694268e9338b051a3743dd0a89222a507d8c84ea246d05b24a963621aa504fa3b7622b906915e750e28d3d65a05a113473692c8d4e94a8bb05068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Clash (0x201010804000200000000000000000000, 0x324285f2282080000000000000000000) :=
  check 9 9 17 0x7122492e513645ad426e46af09b2bb042be4691222a70d611e5b2b85f2bc7f1129b15ec746a9491a3612d8cce43cc6d4a13d1b29d8215a5cc8e0eb11821119b841bdc9b63abcad848ef1de0c6ef579b3115383dd822cabc7f3656a12e6b528142595a9b446e9eef11b9b831ce54e20c852356aaf588568ad2e92341e222e5620d93cc8d4a7f0f50c73ca95119695a29c29e5a7ab1c4d82ca84893f90653b951aaf8b9ec395422132b6e92e2528cc8c1ea7f254d26ccc4970d94bc456a48c97109539ec46e5a0f671948978487ac5d0944b955a10995cb446e2e446122d509829b4dd04bc4d093ea228b909829bac7254948358c64dcb4fa08f24ca56ae560860a346e8c1468d9304b93d9f446d720714795c7b11b96a3583175288494e971de2526d5a83b9f54a0ad3ecf42d4ae2d5caf516aef3de4626ab56ec6c1367d369ca6391e109448774796c4491a9b06e9dd1f1b2b8891ac9712ea7063bd63282bdcf6c158bfc20aff368479b58e21e5f1fcaf1117f9b4779d8791137fb041fe597284a92eff608fe8d0f5879de4b4feb10f56085b588f620e8c9eae531d1b173e84bbfcef12e2243bce25972a344792e233239ca0eb103eb1c952d8898339258f2b2551a46488cadfec1091b74ae58812b3788a0e2243fa54c791a34b1958f6af8488d083c5c45d42adaf9ec224d2ef304959295688997c7724452a36660c134cc4f52462f0f0911ba609e5172b8f6212dd10d84b047b04161271609223dab49546abd161ec97042a2c9598823646af3d8234f2ef4b83e88ca34f218e8d42c8dbb3911a56857a12215ba8d9591611aaf26eff3dc443d8232af2c87fa1e5b3eb1d621fe7b568791ba7b4ab054e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Clash (0x201010804080020000000000000000000, 0x324285f2202200000000000000000000) :=
  check 8 7 16 0x2d45a9ec27e2e2456b3708b52a9c39d0222e815796a5d09b9bc8b36a0e6091f13a48b952109d72c24275caa73d88f12340916a7739e42d49e0da892d58247c8fa446d3042453a57c2408f5092339365ea8fad4a73d846ca786a2cb57382b55f17122b516a60a9c834fc1441d8239c3051673ad420b1f84877111279a56a489166d9e888a441be47090912b9ce8b03cc8d82a78688901bcee5d3682d4864f839126923e1a56a539ec2d60ee74ea543d62e8394e849391239bc255e254918b66f13396c5c3688696c6d4ac24434f24aa9d82039a3cbb3d037c8cda83a842465b41e7a952456ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Clash (0x201010804000020000000000000000000, 0x324285f2282200000000000000000000) :=
  check 9 7 17 0x12a9f0954fad40da9f5a816af54349b230ff84a5c2d632dd0ff84a2ee527d6252a3c12a814b98e27c3652695234f74289f06ea9d26953dc3751a8f27a9094e7b9ed5e0e5489ec8f0a1478a125420c9e4a9f4f60424f73d489ac956ea7d6b1110910d3ca34e75781be46b511b91abc72a1a8f5884b96ab12742755e854a884a4c42a7c8ba2290ad4a515e09f47c656ab16ec1c2bd262d5ce7b8479097fbdc9346891c247f8ff849ce97588284913da4c232b57a884abe0a72a3494a12b12681bcda9314ae707b72a346c81b56aa13d94a9f0f61bc72bfd2eb19b8e527ca514a3da043fd2eb153ab40793db1e2e1ec3fcf687a554e569294643c9053dc793691907fa9e46790fa97639ed4a41445e0a869e40e57fbdc92ad22e10591c258eaf0236e51f4838ca13237b8319a60a4aad51a43c2b48fb94a604d374b67747a0e0db09047e5249468fab529cf623e2126d39a1e6f23ca72bd272304b5ca673784f0e556a0a6f3687aab61e578f53756b1723211f1b26a1b65b1f37487c64b615a4260a6f0849f4dd9aa54a1b966e2665a9ddeaff588ad2d4a708d34a1244c141071b5a8ad374a7445fef708b96c8bb74da1bd4a5a95ab1089308449b62e5396a84a553ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Clash (0x201010804000802000000000000000000, 0x324285f2202220000000000000000000) :=
  check 8 6 15 0x6ea55130a56386e9ad5e8f15e36497898529560a31d2a11640a5caf22682a4244d0d6c996b631c63abc42bfc2551657b9e567b08b4b8af82839d2e52a2c3da049f1b222cd989a0a395022048b48c44d60f69758ab45686ca7cef39d1648adc2049f3d8232e72fa2c20a712155a5894a9f256951622c4b7256e74a85691142d1ce74fd5cb6222ff10d1f4f21fe8fcad2a0b75892a854f96c19dfe4f9ac1ce4fc4cb64b8f24aa2e6607d3c8e74a96c408e789a0a5892a6b0956e9057396e8b87827c3e8f2b1a3cf48513d3493eb9113095429fe9f2d827ce73d08f9ec8cff58cac4aca608586ac51e88829696677f93e6b0956e8951e440962af1bc8f918dd464f58b91910588cacf57f9ed8ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Clash (0x201010804000002000000000000000000, 0x324285f2202a20000000000000000000) :=
  check 9 9 15 0x8f09d3e884a5d6245c1c1b6121ec36a8489458814ea1a0369ed2f098287304e9c4de44c7b84a5c4488925ce21c47292e38c4e0e8b3586b0a13dc2562ad12a1ad623fc7b25456ac62e2228bc4c3a85b36c141b492b18485b4ac2b67b070da7b17256c142264cd7252cfcb63682573d89ab60e6b45b0413e7d1ea3d62e2468f84ac60e03c9bd1a25a79414958ba947a82161a879fe839acde2327a9ee2e095224df2b047904de1b5124984ac582c705d4484fc84e24a84860e6b569820ad35a7cc720e1bb074f860b758e7b15a242dd2b60e0dd90c4423582839bac7394f66f0b9095469bce7839051053d9bce72355a60a2e2e20a892148d18e9509f35ab4274dd9e83fa46714a9630709539b0612af1620af969e42da7c60ac676079509b43c9629109f938508f26d15a813947a9cb073fa742c53eaf304f62c44fa7458b0458823e955896d82578b10839fcda4fa744eb044fabca67b848488b93d53b0541c82ab43fa543d9120da9d45e2615a5c9ec89829945c85c95ce74492a609e516b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Clash (0x201010804080000000000000000000000, 0x324285f2202222000000000000000000) :=
  check 8 8 16 0x1ce710e78383653a569c4b98b9ec5789f5681de52739bd3a890ef29d5a868232b99ace53aa51de1c41173f91e3b9ece2d90de894e8ef1ce365068ba254a5d048b655a0de5aca4948695a8ded924223c8994b9d3a4f88ba765a0de9d46c27e671186c4c38a1a11b1ecb51210ac153839d832d529e44089d2e5824495e1bc48844d1f2ca456aad1125ca3e22ed93bc77ae4b622e89424de0776c9c4915aa740772dc6e7e8ba9493a3e16a6ccfd1f8ba9cf611344a749092d86a26a515a4ead44b6269fa9dce0dad9304b50716c9723d9829d2268d98284cb420e3698a2260c5d3f0507986889304294c11dc355e538246127b20e69048c1c7b34982048ca66a82d0d126f1073883b9ec1767a72c1cd260ad53a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Clash (0x201010804000000000000000000000000, 0x324285f2282222000000000000000000) :=
  check 9 8 17 0xae5691aa514a14b13889827b1073d87b569822367b182950c198a3f0546abc29626828394827b2320f7056ca96224b5056089e89756c150730460a5490a0a1125d1130d47844a2f494355a46582a557b9c5283dced3a295068b9420713da74257351c9355c9420b641cece745c1966a71409b56a07d9aad50a3dc4ce267bad4a705cc343753d5ac4c9e53829cb9a7c346d0e76c9f517828464fab529dee7b0419b47d6c82867b3f0e73d9f42331735b756a8f8885ca748c912528a55cb7442442666e55ac4c1ce7b2149e0f73d8987ba3c856e813e6b29364425bb1309784bdce244423e6b21222f75c94a7d8387b294242714488952c6c226260f73d9fd215794a0d6654ec7b9ed1b4bc4420e88a05055a8394b872c450a27a972d4e5040ad4b244c15ce22261252f56c9f4888b51022bd12295b3077a823e3223e220a593e3284cce0ee5899311031b2951182c5d5a11ab910246ad4af1cf2d14a5c82233b968a78ba0e539982053a4251a165cf3d08188b7407119502ad235cb175ac4c5c8710e28d204989eb175ac15829f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Clash (0x2000101080c000200000000000000000000, 0x2324285f2202000000000000000000000) :=
  check 9 8 15 0x9f2344684aa34832fdfe17e692153e61060bfd1a528839a53e26e9f2fd267d1820ef929834743896c5d3e5389f0c15f93f1708bc1d1e879fe7d1193fd82a74984fbdcc108d2c64a21e83a3c96afcff499f44490725aff60841d274b5fc5e765b05b528961425729d1a07d0fac14692ca73988496c4a90abf17e4ed17234b67ba3d3e1257bc8ca507ba14a252a3c89112a10853c8919ff252d8dd50ae4918962d9eec14380ea5b60a7c495fe8793e2d86d07552a7d8227c8ba3c83a85625302c4a6794783fc96b14397e047a557f0706d44b0487a347792345d1e7fac4b67d010925a79468795896e4725288162ff43cfa4a96d82a749cac2c4a59781132d394d27d49495a9c2d9116ca94304d24950742ac5fe03054e84d1c58c5cb687a3cef09295c83ac6563e82c4fac15392eff4988d21a3e91a691ba1064a91261075469130960c443688bd2cb64b87fae4fa934f9ac47850cbd0e1ba570d2224aec114eef4997e0889b4755296c445128325a1073a96d261726d5282d9a4092d1d072dcad267120d1ac104286ea1623470d20479dc1d1131a4d12107375265348afd3e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Clash (0x20001050804000200000000000000000000, 0x2324285fa202000000000000000000000) :=
  check 9 8 16 0x25aef1fc5a888a9c12ead84c6e5e7ba2e1ef2b22e919eead779ec03fa5e93252c9123e8a5c5c3f83f98cd23c9127d6081ed5a591e54e1a56aff0ba46c42542b53bd1729cf60ea4695b2d0b992a8407bc8c9725c94a62856a6d7fac4256f79182b69b1b022666696095a7d45ca77f88bae40e3232cab456a2c7d08d979157fa9d0a0852ca3411b2b92a448ba128922c49612234d2b529c16d5a45d1246b062211541e128792c83c440ff3383c5c2b6125aa2f230b98d9114962e1727b538b95abfd42871177f845a3424516bf2e4b5112b105fad6522fe4a17f251f65aff3483eafc368faad083a34e24b856c25624b03eafcd2ff4287d22e8925445d12c1112ad15ab522e1c415b3344afd163ea144ce4b0988a7c4ae1e304bf3488f07fa5cb2ad46907266ff23cef5885cced3e0ff339b49f27227cbf83888a5aff60cce2e4ac779b436a7c4f844a34a191a0e1ed2ead056c1e2ebf8485c91e5b0224c123cacb6bf12e3fd175f9de7b03bcb616d2e3f9655a4aa341c52e09dc1eae4b9ed7e5ca7cfa11a9522eef43c1ee56ff5382b51aef0893068e20ec146a7c12583cec84c5c494da912f869425074f8f6bf08d6082e4d31583c3d1693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Clash (0x20001810804000200000000000000000000, 0x2324685fa202000000000000000000000) :=
  check 9 7 16 0x2348dbfc9f10e2756e7f9a412f8494ec1244b93d9164bc6e982b58dc44539273d836c9d169324629d117f85c964b522d0e3fd262449d5bb64222c137460ac523295fe1b26b3fcf7117919fc2232f0a1a5c8cff46a9cf611b231258b811b336094e5b7fcb47fc442e8ff3dcf60b53f915baa143923067a4a132522d111238a9273da9d2609560c44222dd4556a8524c3764a60888b062e25b1b495117f96d3f2b1095088dc350a13e5b21a8511552b64935ca2201ba857fc6cc3330858da5a0f72f445bb0907b222dd2384f92d068b5b811a7d99a2eff0266872d9f5177f86d5b9a446846e5e4fcf52d84c458289123058a152f1b7f824af7469432305896cb2848a56c942973d87bc8c091a4c8cb2850b58dc4448c8a45a841ee7b9192ed9439232942964ab129c247272c9ec3da2d2622e0f7a3c45825b0495fe86c6d0a49a5d3ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Clash (0x20001010804000200000000000000000000, 0x232c685fa202000000000000000000000) :=
  check 9 9 18 0x2b61e93044b757e06e974f29387adc1828d43c832fca59785c95b472670f0f6bf4987f07949c3c4883f97497b65112147b24d12bf5bc3414e8d294832f821a796095a50c941b28792c1c2851a12583b642360ea1438509ec8d4991c833f91e0da3e87d38a1a5f05f82a1a0daa13f9ec1832d38888c350544add7f17182538d93f87b9ec415b288ad4dd305fe222a78690706cc1d6b0530444c362e10d8ba243db654a0f608f92cac894697ec1016d1ebf348c107b92afe2e46a427d07b3c879235821155ccad0d8787107f8b9ed7e8b21a0848f323929447b30656a74986ea142230745a4c1129d82c5c9788bc442932f84a14934483dc5c1ed0a49d2634a2d7f0d5ba541d52a0da7d424950956091d2642849a2412489848a5c941ae2309349160719294c18c8e8b4dd26c1468f703da560e60c4422325456127b9fe855a8038c95828d1d6122135782a4c829ba1254f5828d182ad37613111115a82e56b15295257bcec0b9448d71b96825667115aa4aff2d892bfc8b0305132d7f9a4116690d27b294fa23c891f47b5683e9644267a956ec444ee0e24b07889ee2b47b9f4dd1bab57fa140ad399c48902cc14ff219ecfa05b82c9d0745a4d7e22c99c442d50a277332d622f7107444b646d113ea4a2156aff9088892f445830909383c944965a08d9cb0507499250c19ca4c9cc464f058b917060a249d5c836982890c14492abf5b9a444844c6c42512972355a2370945c1a516bf5ba140bf9788960c6d3ba4821d264a133a4a241ee925cb062e3040da451d66689112b908b96d124697e6905f9a5126ea151711052ae4bf92814a896e91c92a664ae224462e08956c464e5b06d1a47544afd1684a4e1a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Clash (0x1010804000280000000000000000000, 0x202324285f2202000000000000000000000) :=
  check 9 11 16 0x2fc3fabc851cb3b08d579ea0ad8697e71255b25cc5c10b0d3967621aad2d412b292592556a1abf6c95f470853d52e578fa16c1c4fabf0fa5a9dc45d7ef522eaf948173259da2e5b01b522699d9eabf47cd41eabf12a12a5b4e97eb594adc036985723ecd52e0b6710b6897a84a8ad1130d9d9ac224fe8d578112ad9096db2a502157e8b0838cad66a2768c9ea8b495ca51c970bf8aa4a25dcb3b8382266e5fd1c0b56c9f49dacc843b844afd16277493664a0fa635acd46c92b45895ae4af0fad992a960a183350895698248bd40fb358cad622f7042a5c60c942250a2755f099a82b52f090ad23582b588852a24b90529dd2e41852a35170d02c52e25d83499ac243e8ad849ee03ec24d25cc5446b0460ab56b1197831abcb912ac11823044ecd55f0904ea0cad44a942b4b620d4a1eb378a85691a7f43583118b9172d435c247a8f51ac778b80d21a51733448dc57a95070d5bbbc20e529f48aa5247ad5b2428ef09523582631b230572a50717aa56305de089229dc6b3682260ac12153a46c5c0d29594a325c83d4e32b394ef4686911e7108f7ab053ab50c195a0e4d61211a850714a8691c53ad95ad2cb60f75a9ec448950d98ba75720e29d1a4349726d5acc44e9098c87725b25224449b294a66f58b8348eeb92c489162f572836a247aac46b1fc3f91eb577c541b4ee1125b06d98a4a4e9dc44962f58b8faa541892ae4b510960a343e9195a912f516212d92ae54a0c2b93e8731f4a5569dc24aef112e5568635aa152e052cc62e892448501224496e5a4f8b80d3251c4b69120c8529835a3cc1214890eea530847a156a6d04ac1db2349120d3293d94a1b291294d67d11e0be891f48f3b88f6c81ca9741ce23b42ab57eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Clash (0x1010804080200000000000000000000, 0x202324285f2202080000000000000000000) :=
  check 9 8 18 0x12f15f232470714f4cd0e267234891215e5b83c5c5a889286dd1ec215bb0d0a52dc5d5e3643664b0d07a9fcdb175f85fcbd2926292844bd53b170d22765b4e922172a5224dd338f2035abcf289172a509da0b062e244895fc361e8b24a27b317f93a6e89ea2cb58391514a41d165a9dc3da84277357f850bfc91abc3dc151583a762e22430572449dc35abc1ad5e5cc1c488dd2464d62f075790b090a51092dc5c695797e112a51a4449ba850d20f25fd05123057248cec172793fabe1e8b86a5483a72142794e8835c84361f2307b4ac1e121ea42afc4e93b839830f4584f64a7701b5fe699ea542548336a847a84661e83cec7fa0ef5348710e26950a756ae513d12587a5a8aa220a0a469e5b22a838683ba0ca14486924450a24d97a89d13a96a2a6ca22771fe89034a0cda4ebd4c3171b213b0f0f6a087a96c83a5a5f0d8ba2c509390f5369ba63879b27fad5092189ba1c8520c6c842985fe1ba8584a250f04e4ee9121495a084392277215625b033a0e5e4be2e3761287a2e6603da74dd308b15aa142e4ee141879dd5e9508bae68214a8397a2c0af3d94612458ff0b186a123dabc1ee1ad93c8690798688536c5c9506e9655e3690b090d28b41a24d6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Clash (0x1010804000200080000000000000000, 0x202324285f2282080000000000000000000) :=
  check 9 9 15 0x91a3c172a548e2e14a97a0c107498bbd6670f14a14b213061e0b5388715097252892d2ca56c9fc0be5d5a9722e54a0b53bd245abd5830f8ba2c929724d5ea07a93cff4f9182c64b2322c1eaad97c45077b8f708cad5ee60cd5110c199c5c9284352528d25110faf59982e662b50ada4c95ef238792507144ab492b044960f092e425cb244a1224a4d07992a3410b2591ab56225b2560899cc42ec949d5c94c2152e09b34a34896087508fa4a5b2541d727d052ce2f594883a86125cad5fee504ecc47ab061e09d4494a5cb042e65b15868224b641c5c7a83bae49d2d8b94b9067d0d2b57f93d0ce3d52e529170d12e0b996a5cc2056c950b493d61f23182246b1112b93061a183354344c692f587c5c11ab52c62a60810a2355b498b8ee4624ab1418b911a58a1456a846096a58bd52eff998b51b22e4c30d03d4fa3b27c3c7b10f446560fab52c48d11aa17a8284b3233055a15a5d2953a22286c3c895cc5c0959a65ac18ba125a84f64b530589f4b55cd3c525ea2855a92896cc5724ec5e461f4b553d2eff3f852cb442bd4458b95ac4426eb54962a15b2516af52851187c8deeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Clash (0x1010804000200000000000000000000, 0x202324285f2282080080000000000000000) :=
  check 9 10 15 0xfe24aa13d5caad0feaf094b94af918da44891abd1160c3c91891c3d093656a579821128a9748ac44c1089304bb0f0c129912569157ac8cfeef1b2448ad0ad949130f2b8f53648790caf26cf21e4d915e950895695e6cbbc47a6d1aa505f2e64612323294b6504509ea5ac3dca0ad919832514309395152bcf511226a891eb152e8244ee2bd1b4902251b33a4bd64615e7952c35deb103955b173f95e11197b95ee3dc12b3d84b042b4c113a5d22a60c44ff170304ad869fe2e3e9257bc8dde15f233dc91815a7ac8e925cc5e1a0d73715e508b71784bbd621729522c113157ba1a089889f50d91bbc364fe578b65f8ad15e2c4893c9065cc35df17529ec27a8ab65115a831a5c9192e7f1493484796cda1b6224ab047a9b21a44ab64feb577812e859296450a2448e4b091f40d31796a220fe525de92cb5113eb042564d9a441bd65284ad5ca0184b63d9dd721edb27d234dd04a9acf23651a0f25c9dd2e242770ee2e52e419ac2346b8b9fcf6ef528454c19996af52422d5426d052984ee3d47725cd68486d3f9ec1b6462152e11e1de53232b87ac55294962e3d92324a85455071254693d56a861203d9dca19e9d48d5ab9562ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Clash (0x1010804000000000000000000000000, 0x2324285f2202200000000000000000000) :=
  check 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Clash (0x1080824011000000000000000000000, 0x124385d2000000000000000000000000) :=
  check 9 9 17 0x115224289e449b042e982eb0ef948c60c196bfc91c353e12a4497536d307799e1e0ef0743cef2223b9df294983d5132d106c10eed34fccc95a6608643d8323778f541846d0699c543bd0639b04eb1f8c131837c1c6987f0c689878879d63f9a73d838eb80823dd63fc8c3fe76d38a97423e898783ac1d0f45683114d84050721ccc26ccb1b10a22a5d2160288b4d3e11e6308f9984452a6d8799c47d36731120eeff27d364292ad3559f42523d4c71b3f89507797636319f50d8a9114481ce1f2b0738dc35d60da44a0e7703e99e2a8f5587301f5128a98cce3fc3c11144a2a633382263e6723ce607abfcae29c8c733fc6c0c67d1cd1eeb4dad418d298a831a3d8207591a270103197c7fb04fa368085288ca9fa6c8d1386c6cfe2370d1f446cc67f0633ec541fcc639926429b41f4fe0c67d47926c187915161214be24d831f44c091a6c6cda8988d9d485206470d6981368996e4627a853986d49c3c122759a839a3c9b3ec042274711e1bd224984649a5f42d34a203548d34853ac35d6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Clash (0x1080824010000000000000000000000, 0x124385d2001000000000000000000000) :=
  check 9 8 17 0x3c8569e50ea7048d370d538fa95010f07409bd36498439571b15a244ea2325f43c8c8d9352028543a0aeb53821d0a6f12543a6cab09392c145c8fa4947d4d94e2530748c841a53606f48a6c55ae64a22a69092966929b53c352a10a7f15a9109591c95330877fa0a7d08a9f51a498894550aab77894a54349f41112b4b243a48594a94315055415361f6221f55a29d25081538de3e8ba9b348750de539a6326d09b37a66890449f5259a88aa333580816c938c88dc8c7f34a9d2586a144965a10a893e84650a48e4a6d80853c7c25492a6e9226c3190e0ea9ba49a54e8cc8e1a914fb4c4b4b2448750de0cb1b539b441e6612b251fea724c6f3685b0a743a046f2148924d5b2b1014288fc04ff3686d95b4d3e2361b666042c04ba6f494495fead69a7ddec111a11a7321f234d810eeb48a9c8f4088a8eb82a234904699c7f28839c3d077588d60ca40d29b36a24494b32109192816f1533c6c26cceeb0733b9231cd374934c352a1128f2addeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Clash (0x1080a04010000000000000000000000, 0x124385f2000000000000000000000000) :=
  check 9 9 17 0x3f9b44aabca6a5c4643593f2325e9aa745c1359296d3e172e527c4a925729de6106d4a9f556ff1222bd7212a7f22a9f2ae2e13f4fc6448d3ea9043c8c48cca7f4f9a447c21ec2a94e66a40a3291024a349acad1936ae54f0d1121d54e4992e13f1725d2501a6a3192e4daa70b94b82a4ea6d53c0e562244362e99a7c9701a63254d35173689127c21e322468d5c9b436a5e1aa78d89f8692e54e929b42e64a0da9f3ebfd57111260613f922e52a424d2a7d5784ac94eb1f5560935cb949504ac94ff30a2e3eaad0f07048c35030ff1fe0616479729ac529864a09595496630913b9acde23f0500a59ba04ff17494770d1378b83792eff05314b054a496379fc1fcfa41cde7792c0c4887906f3ba5c6d9283c9b62ee54d82a8fa1dea1429dc93047dde3fdca5392a5d561194da946d222444154b6ef44a4a1174654a3b4d94c45c77a24b610524a946d4dc6c0be811547d8c88b8fa5344a141194294e4a37926974f88aa7c1e4fa52922ef11709b8ba04fe13f19428728eb409fc751b427e328503fa6d0279a284f92411b3fcdd367925d4a204378eb409642d905409ca7925e8dc7d230d11b7783fa7c93244205364884da7e3723368154c72b0da8d9ac910da9b4b84f903190d641502779e54b0353ab47782b4a2a34a5214a6ef2564a549030aa0fe9583a072b2944ac52a35de819acde0fe22f03308fc49442c04ff40c42903404ba14a8322e89204da224851fd5a5b9d9039594c10a7f9dca525442ab64a0ff058bc6d3e12eef06d34a7c9511f75c0425d5a0ea42a5456a7cb60fa49a540ea730a58ca0c9524cb69f36c0d4ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Clash (0x1080804012000000000000000000000, 0x124387f2000000000000000000000000) :=
  check 8 7 15 0x16aaf1333591253a5c5a84fccd2e0faa925487b9425e4a8b96b2157c1c21d2a15e9554bac0da953e839c1c3ea24eb579ca0ef3b9543fdcab912a1cb255c9841aca6a74b91106d538734a9a47a8694aa240823e9dc874aaa56b1b03ec1d6a09395a330f152891261847d2d52a21e7d5482d65717445cb075782e5ca4ac9419d2a235ca17552b53bc2061ea74b88399c41cce7d03eaa42528107d7faa6563bc1cceb5086c54a989906152496425ac4e0eaf07f94c254d7134ce4a1e43d4b977a34954354e0812a9ea5d0e57aa350d5aa5e3641c29e370d14e20f175796a951172d61e2d61a0af909f51783aa5d68f021caa1e486b949f8994e4a0633a8f31b089bfcf2e5539d6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Clash (0x1080804010000000000000000000000, 0x124387f2002000000000000000000000) :=
  check 9 8 17 0x17ead36912e54891345c0fb2989afcff2dc13e4787982c4e7a2155aa7608ad29c53a5c4b892944a547abc4657e06d4f9fe5b19c972be4a05794c8f89cf4214b6ad4654ec1358254b66f12706f23cb67d60afc5686f12ead609220b606d348f25b3eb057e43c88a52408d70725ca50fac157c942951e10a9756888bfc2da7c7fc3caf0568fb0f2d86b57a3d82a79591110183abc2a62215e9115e72c060f1701e5030757811a3c9226f358fe770613fa052f2508d13f071298da5c9210186a455244ad4204da23c369fc244fe0daa5444b6610e5358ff3f9bc378793181e4a66f36a9d2ead034891966523c9b413e53488deaf928550952448d94853a7e1b1b07f96d1a6d0bf39c1c4aa256ab74dc0c12e9b56839a9c22536b524d6e13d87a9cbf60849b0460818e0e9346abcad07f56a0e9b1219a882a9cb55b95a4ec49ca445d2652cd411ea72d6270560c0c126a714eb74895e5a841abc1d646a7136b72d4852b6361cc4dc5cb583c350217e7308386a149b0b547886a3d155793707020b0d44ad536b72022d440ce6a72dcbf9485544b052a106bf086a0c8748a9c45d270704f4fa9b0833ea9e1e26c39ad443843c8d068ba9e1a05d89cf480a6c9383a3ca0a2e0fa8f22680a0d7e23c8fc04f5034c3cfa8308094cda9353b0552eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Clash (0x1080805200400000000000000000000, 0x124385d2010000000000000000000000) :=
  check 8 9 15 0x83cb5151a70501fe0ed3969fa03a9fc87918cc1e4b6933f4fab909d8297e20c41a747d2b4fd4381bcee418509b469a0339829a5190a7699268710749a02419a62b447cfe6d829e51617e9341483096c1d01acc7c3f8f619c7f49906b94ac5c0bf354457215b17057a2e3687cac0ad87d6e73258284d502832328b895d0cee932557f03222203172e836b4d032060a2032f08bc560359095698bb053c88290569a3426b034aa0a9729d72ef2061dc3a9e526172752047121e126fd38cad0e0ee0da712e4f241a4c80898a4cd33883bcbcbf41a1c7e8fe958b841cfe41a5416c455fe8090c7791836c45060bf073fda6873e8699f41f4fe790fe40c833e8ba7ea541e52669a1d16a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Clash (0x1080804280400000000000000000000, 0x124385d3010000000000000000000000) :=
  check 7 7 11 0xa70f2448449755e0757e9571f41e668b079224224d63cabd1609e20cee6f256470d12d3a83c9dc895587953a4a1226f0758fa2c09546c063e07929cbdfe87a0e66ef0893f83b9e44db664a2243bcca7520c794583fcf26d1358c9d54e0f3250833aa2ca74a844c8426e3690c34469161bd3b4d8816cc9408137ab49b3ca9e0b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Clash (0x1080804204400000000000000000000, 0x124385d3090000000000000000000000) :=
  check 8 8 14 0x14eab12b438364de5d509129306cc1e5e12244d260ad30f247e0a5f9070892dc15a691a041e4de0ea8ba5e7912f46d4e09b53d64f244a1d0210e8b0439c4ee8949879026ca7493ca0a38c5c4d84dcdcf248a0aa71173582934b8b9d4f223e6d82a2da70d1421fc15efd3f9172540816e4a5d09fa766d92c340ba779294e04b24c94a73684de62a70de12cda9dc9503393c912112224de7f11936912935fc0c868928ff8accc8a840c6c1b62a1224b917598fcbe1ad340cf20929768647d1513f97c35a7491021ea8b6989303f94d16d38ba260aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Clash (0x41080804200400000000000000000000, 0x124385d3094000000000000000000000) :=
  check 9 8 18 0x1054b9f4830831071786c642760a69045e0b0308faae4240e0a8b17f192482548b2ecbc4aafc4ae2a08b136832e92b498ba4b0534a843bcfe418830fe1bd07211068712169869bbe2f05408444bb0d1d43be82025cce2aef8b9313ac8441c34c83aec7e42818492564ac8bc7e42d340ddf0545845d0e4db4c06b8bd05a68b4aa24405020d3439f4772848924e5e075458ee44975de0ef69cbc08b83b4e3f174aa0611f30b4c4990608b8fa5483495a71709b92c0e0ad907f20e424389720cab24c126ef8bc14ee21c8310511735a1c972ada6610259fc87699067d4aae41729321c5ca0e660959da0c930485de9344887419366f14e2e17e531728da0c107339097f033e85f0ab156839983be6622ea0bbd26652acbb2109355a548745aa425d0213a770fa95348888274df2177ccc4ea04950834383abbe42274526232121d025f83fb4c934ac5d120fe41c848721a27759446421850e775c8a3cac88841a1cbf3385fa0d3b3310620d0e4a9f40a6bf3f90e10e5fbd5062ac19d068727502498267214494c256669320ddf17549c444840a249746dde5f85f95f172424abbc25e2063e778bbad0612b1712a779dc0ce778bae41fd2aeb4989511224a538f88986a2c1126b3890611f83912671fd2a45c5c0dad92e4ba21a8b4494b4ec4bae51b9088124227502892e60a1134b47d2aef6981d4fb4f29c45d730112129d168ba4b05256067b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Clash (0x1080804200400000000000000000000, 0x524385d3094000000000000000000000) :=
  check 8 8 13 0x47e0aef24a4587fc94225de8b8280ee6f45c14958ba4c778ef1ea86c5c40a9d071b08ba248106f3bae61b2308690d8ba250245b4c0af3669e7549517909250ff2ea1aa3cac8982c0c1fc979c97207f8ba4c4984eae66b033b89d0d65f90f390d38693a894087d0938b849cb4ab3e9e52a057299fc1e4fe57a4c8710e7d548499dc9ac0c9505cb4d0324d2a7d2861270d3b8404a74348c35b4cbf4083c9fc7d2fc434f20fe6b6c972d34ac5c234fe45c254eb218180c27d2f94c1565f44c351722f0369a2cf707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Clash (0x1080a05000400000000000000000000, 0x124385d2210000000000000000000000) :=
  check 7 10 12 0x22c17516ef0fd9592b5ca0e45a5440cfa20f3321d16a9105758930818ca1c1e4a705458fd2721b4f25cc15138187913a3f5723c9ac1d505979053c90e47a2dde0fd30cad2aa70a723288c948b81854bfcfd4388b94e1c50208b20a9c833688da269d22e8d9fe72698292a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Clash (0x1080a04000400000000000000000000, 0x124385d3210000000000000000000000) :=
  check 9 9 17 0x2ac43444d0d44c5d5e8122e1be2645e0a9f22c172eb5484e9ac21b173ca5444526a95791710d3ca542e52610f112e4faa955844c2461a4353a6b8b84e89d57c5d56810f21253ea5d72951178fa2cf7071de20d2a25c4d86ca1a614ba5450895242a18fa2d5612e7d1066f036656449fcde955787aaac10eef5391f4bae44b84e9f42250637c5d5e25c829a54e8107d578538deaf20eab3c845cdeaf44a5445d124ac92c6e0a4a92612a6953a7ce209d8ba049522e254224c3054463e8b0fa1bc3bd13118b83fcec8ba37054fabc3bd2e0fa974aae4f6fd0b936855bbc3655e1b2af55a548127cc21ec10e9b88aa4de2043f55e5cbbc20c936c82672b55906975ca549f08aabd3b9092a2229b43817496cad73073d4ef55aa4fa0929faef278496424ac1d139988892593bbc1526797c1c83c4caeab458ab091a68ea5583a9572b4a88dbd421a33459024f92a91829a41030d40e367e896c4c8788c6488905254ab8da26045a7e5689c1606d9206b953a3c1fd360f6af0de9b055c6cd61bd36a740822e533fa6c8f91753aad160a748936fd1175788babc9b013d571b454d637a9cf30d053c7cea23e795583c97c3c87e9e49ea71bc9b8ba2c6c845a5c4b8369fb0d45aacf2ef9793e1228f06caadde97045c7b37abc2acf2a786a041d5b25084be2f0d5383ae3e3ad130d55a2c23f1786845a863205b86c5c16e2eaf03d9fe1a8b44a7e26038a7c9b2be2e8106f4b892c353611aaf22e9b055c6d1f86a9d020de6b0434b65f8faac92a6c978ab779368fa9d167911705b89a2a779855e434ef45813b8bc4cde5b1172d840984f6af0613f9fa8b4fa260aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Clash (0x1280804000400000000000000000000, 0x124387d2210000000000000000000000) :=
  check 9 9 17 0x244d92e45cbf482ab48287949906c108f3aa0a1b30553adc2dc5696f0545cf229cad6ca6c0de8f3f506bf156126ab2dcb94e8bf4880d9829ec7992adc97182bf45e06771398983da743c93ac141808da8ce60b1313a46a0d5e4d8fd106af365562b44dc948b882abd5a5b856c94a755c4c9288da9d5e4b84ea9caf7ea0e1a22efd1075793a15e8f2dd7e60cd45683dcad4e8b8af2b4274afa49a45695e6096e7916ed992c1606810af15e933d841abc6cc144190f6c91289aad1e09183c043660f134156e0899265348ab40f27f829fa87b044150689a3c11382a3db2ab26c3d51e4688d20aad20ac1498499bcc189abe2e15e55a3c15aaf489129310592905272892ad6e0439e54e912bc57a255b1386857c944055efd02eb64ea448f2b702b66f2d57c4c1ed4e29c1ed4f257e89687992abc9b5690f23c8ba26af6089094f3925b13137255bc16068b057a4c9d86091e2f2d83a020473cc843063f177e820d5f1722c45e0e127177e9e4b986840db25cc9445cb981c1c1169181adcc19a84594f2b0bf92c3415e8f2e4d99283dc849b7e8b960c0c26e062fd8247a0c83838bf48f578a760a4e0a9509321c775587908990afc9722e9322a23e872bc938baadfa2430f11345c34559264d5730704aabc874ed0650443507175588340d1649bf51e12689c648cafd82a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Clash (0x1080804000400000000000000000000, 0x126387d2210000000000000000000000) :=
  check 9 9 20 0x10796b04ad899135792a22492c4c955b854abc16e79106895795321119609524b52557880abd6f130b72d857c94175b2b741ca990983351825b83bd126ccae4227c16e326cc94a789c44ea15a60c4c1193f91e4fb64f644d5a0f67925582a724a050c94793d86f569fc23cad96a462620e8f4a9fa908fd1fa8f262c180abe2e11e3f54256886d3e8eaf11e7e88f0fd4f898c3e72c153837bf4910509fc919ba3c7eb055e690f64e5821bd5e24a772b56e79077d1c3ea2efd12d1f4fd32a3c10317a8ab4b757a243f8a14f81ee2f2507da793f2b479255bb660a242fd41cad304222c12dafc119a6c4c954f89aa22c1244af5fc94222c125cdaa70c13c860c4c2b52ea77f97e2bc2be43072fc4657ec19a84b6672b0c1091306325ca7e4a1bd4f1315e53a5457afe227517e609525389d0914fabc67358255824e8ad3fa7c0872789abcf62b42b4c189a7c56837ab60e244449e45d484f6af45c5c13ab9182bf9595a579b2182579b29f2fe2e2b45684adfa892b4f6af45827d823c8459edb25ccad4f054980fe0a35136c94a722d5a792040f65b9b4f220a45add029d1114aa024062e5f9170259fe2ebf22d1ea908b03fab4b736c95213c87b4a83f89d5bc960ad94dc0c9088f9f5526c86725e2dc6ca3e428b2544392e029c5d0e670a6977e91621f4921eb92fc1117ac5cce4590d1ea99995e43403c90f497ebd50d8baa487869365114163e20ad9254f5478ef5ba2c1ea8f45a4a0fa8135abd061530f0b787a2c9716e43d526c90721e1b5b25ba0e8f45843cfb4108136657250934a88f4588f54c1c44add5e56d2c10544b6516097a2d1b3cbbd2e54c7e26ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Clash (0x80401080804000000400000000000000000, 0x124385d2010400000000000000000000) :=
  check 8 7 15 0xab11355936b522681abc122a1498af0af48a0e3681aec136815788f972d955b4c2543661a22a5f4092aeb578b511549bac1126d2f95ed355812b1b31aec57c4c0e23e8d91e516eb578459fc75abd76930b94885f55936202932ed5ed33dc1c29d3a226ab26d6a1564d8930539a489a89b3351269b75a044ad2641a555e8f05aa2cab13175b4d0208a9d6ab1d71340d6a69a04081a2cd35d9ee92912c845bac1de6340d76699744355e245a66f09b5781227ba198c3ae73035da2a22c4d9225b69a04f22367f1d6b50d324d02af03caac9395aed12ad1125a97207949893409124abad5e15a79037a4cd34e8959b41b6a339509a40daa1254ad98a241fdde4aae576c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Clash (0x401080804040000400000000000000000, 0x800124385d2010400000000000000000000) :=
  check 8 10 16 0x55a242255a4793e2e444833a249177ab5763042ad030d7580ce9b44c6d0f3ac8b30475c345dbbd9663044a5656869ea7f81731f95a54f65b808133cad2a7b5d8bb28f0d7584b8ab87c7cbb23e224b983a2a75c6c12e36c122c41cd207f4b9dd7275c343042ae3f2b4b822556692e53aef659cc53856a9c15e8b56912b78682e4fb0723c0fa7183a7cad11b4796e569130d044abc8b5b95aef558304fe9729c0d7319e95a15a6b7593d5cc35971305ba7453abcf6122af05953875abd22ad3641d74757b043ad5a15a53a52eb4883bca5826cadd16444b72228908f35b653622c7588b48912ad13a539366c8eb48add7703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Clash (0x401080804000000400000000000000000, 0x800124385d2050400000000000000000000) :=
  check 9 9 18 0x43e5695399a6cb4b9d6ab077c0d2e1df1569ab434cef56a22af050a540933fa1f2b50b2d76578ef0693fa8446d7681abc9f60826e37390fe7909f948f2c108dc360649a2641a456e2dc41cb786bac1078fc34ef56b4c43d8212e609ad5b03a7a2c4985dadc116bb34cf6ad48832d566d348435765789f2b44ba0e75abcfa8113e12626d02eb25d5a91176024cef0d3bc7240ab45da0607f45c35d6b74896408165c1d3a0c2eb02468e7186c1d5e5d8a12749f609a672126a111eaf3040973ec6d5611395c6d96305a69f049a051e21e93608a106d1a5424a93ac15d8989229b5b822d22609141829357976811655b0310315ad33d857976659f41655a914ba624c4275766960bbe5212ecb08f30652af043d1713988bb34d2215a15f5383a1eeb103130ad45b4c1a68f559a45788144cd3569135ba46730d1820de8b26c3ad3648a055a15a1d6bb4dcc422d3656a456f03098a1e4eb2d565d89d2bd6e60825e06435a73f3055aef3c89d2ac3055e1a697039cf656af3ea5425cc181a7d73252061fc3fb651657889aac237138683c9727b24e06eb03bd2f119582e64a6f8983d5030d40c9f8db4d1e1021a6ef040c6dd68b2ca44227314084a64a81818af0bb37a5d15779e55a043d16eb89c34ef026d22bb3649336879236bb2e4d93d9134a426e52137293c9732575c0d6e22abb08a9bc933cb4c69a7c126eb3484bc4c930eb408eb8da3ed33cc3596a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Clash (0x10001080804000004400000000000000000, 0x4124385d2010400000000000000000000) :=
  check 8 7 18 0x634b95ea72d4236659ca7324d565381cd567b25d7613538c1d5e7d1560f683a2c18cf6a75da84928b59a87d6586d082102933eabcb75db04176673945babc9220eaf08b045904927b107459b652bb5096424cbe41d6a5d845abc29c8b36aed42691170b7559360734dc3d96b534a240938babd76116a7112b50a7389f4f62ad1ed90d95d81fd42c137845c3194576af32c1cd7641d2eab3e811b2899cf683aac21a7343810d95c7ce73f41d56cb40d6ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Clash (0x10001080804000000400000000000000000, 0x4124385d2010404000000000000000000) :=
  check 9 8 16 0xcb5ac8c4085dc8d6b1b12e2e59660a7c5a85ac8d9614f1b5d83650a5ca9da6ef06caed5a22c5a972c14f9360f6bb34c2b6463db64970d3428f6b953c0c3952e1b31757972060ca516ad09772ad59628422d5a57b950d01b502a13660e86936284c1224d956c5d7626aef232e50ad45c341255dc5d022ecd325dde2245ab2dca2f1a61a7074591b34dde49434db28b869c408157924fa22f1b459075abd5561cc49cf539ad45ca66972663948da9cc1458b5236ef22c91b952ecb10f16e7fc6cc1a9907156e5998394eb0d91aec1229b8b87aca48972886925779c4f55597232c3ac8c3bdb25ca5c34bd54ed335cbc33916173334b85c8f644ad4e64189296a116b539a5c1729f83ccc246662e42e52e56bbc225eae55ac6d961cc15a910ad8db64c68b20c2ad12e55d8b9083c5d0a224d927cc225cfa36516ab026e46d92e50a658917aa9da687044abcb5a68172b5778a772c6c1c5b2539125cc352e13e8b0e592abe0e25c8d855a04b94bc345593e2d64e4ba36e565812ee556c945788babc97050a166692aadcb071721129f2ae2e1de6b4ac244b215745245b25ca5d4f0d6987b029dde593dabc36b040b9929ed5e5d15a1ed4e609ac09e595788babd421175aa7c9ca56a3abe0e06353a052e0d28560a2c0594bc955a083b94f7255788b53b4e0713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Clash (0x10000001080804000004400000000000000000, 0x104124385d2010400000000000000000000) :=
  check 8 9 17 0xd95abfc839aaacd30ab0833e94eaf11355ad5021d67d34881b4c69abcab3cc941c51607b398f27d024d165f69c5d564f87d055976102eb498e669cac4997703928bb1022edd63adb2938b9c55e097409ec057d0e36ab9a9c56b070f212f0f5390f1fea75d91b067318e70f0d30726a12f3538a242249740b956acb07b5383ba4c4dc0d074582ed024dc0d6ab7020a2d422ec01d67192c1cb72b499067d1038d96e1039a98c40d0f9aa4e0e8b57815d5e8b0e6cb5a89312640c4c64a93759bcf20759bd5e0e6cb5acc512c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Clash (0x10020001080804000000400000000000000000, 0x104124385d2010404000000000000000000) :=
  check 8 8 16 0x15f0723c116c13f86f4bb2cd300e34540a5aeb102ab27e0f17050c1d5e07f24d5e6cc1c975684bc6ceb539822bcc110260a2d6a1a660a7c126ad30516af0ad45adc24cf675a9e5a20422d021c526af04b9a6a737a3c24d5ec107b5792e305a62bc9703da44b2304d62ea4c1ed5e0e2af8389360a0516ad10f758a707b24d3aeb4093e14e932b5073ad16b792c0c2b52e12ead14e45ade1e0164f248a5cab92ab5a60975698299a2c1ed6e1269756a9c4b8b760869a3e5609169926973055b2581bbc495a60b58da0489558b560840a9c9f25c4fb042bd120d69f6092293049a2e1e21e794baac4e4f244922091a5cf3257fb4d5a03fb04244c12fa2d264bab49d11f4b956b5049a2cbe22d2ea70c18cc0596e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Clash (0x10000001080804000000400000000000000000, 0x304124385d2010404000000000000000000) :=
  check 9 8 15 0x4ec1d5610740a4d5eeb099c1cc18a8c124b0740502bb34c4cd1b8a8cb80bbc2c856a36ff5d84ec0497659a61764bab4cb44849bfc56b2d82e51960fecb838a70ab659770f305de22c22d826cab41a68f40a9c08b56a9c9f4091260ad60620ebb3ac9d34c34d5a8b055b4c53c6dfeef1315a92e1338dbfd761560c15697d164bc3d962b5a6e5979ac83857c1c569bcc641da620e305d6af2ad260eb57a3cc12b441d5a60aecd34080815793ab74d9820f68b204c156c942055a6096e1828b12e1769b40ab49d2de4a12e699b426d3a24a5926d7645adc1ed2340ab54f3d8184bd773348c29d565d9a71b0c16995665c045b88108939adc933057612ead2ad970f0bb5391614e7b14ed312ebb568b70c192aecdf037781b536b711e4dab456996117033d865b4c8b49a9c46dfe2761eab025e1ea72b59632c5694eff5d8cb16ebb34c176ff5692643d9669965572f729e41a6ab2b49b839823fc7312e60b2c9b1fed34f8cb0f2369b287aadde02ee971f6595669c0424abb5698269bfdca87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Clash (0x1080804000000400000000000000000, 0x100104124385d2010400000000000000000000) :=
  check 9 9 16 0x5cc947d1cab5136508bb5798c928435725ab2c0fa5abfe2a86aedde15ec172d3420ed357850cccd32e43be02c15dc5c07b5d9a68183a362371734c8d9a68b8691b0cb23da70d405de0d332cbe691971920e65a25caab053956b51569d348538ab34a763209d5b957332d5121562ad0a3da9cbb0759a50ab50bb7f88b2d61ab76c832d3eff06993e8f92c0c15685538ab6596f0d5c80d25caee069d0b981a7d821de728eacb1762ec4bad4e528a2e9d17648d6e9b1161155bccd2320d76036c5d0b1b102cb2e5a6a7045db26707186ad486a66978d83fdca77add7646c2f83d54f1b32ddf0d0cb408db0769aae5e6b14e05f6c972a7698eb1ec970ef27d6a45942731b2435722e54ed355816a3394e36ab02e64aab172a78db4d1e5d825d1216a71399d622e8969aac1c61a72aec34d5625d3eb9838d32ed821a69f2ecb93bc5a89722d3e0b977a5e5f1f05cc94a78d976ff0895a8b55594207d3fae53f0708b5396a0eeb52749f5cc35968710f659363ac1f4eb29d1e5babc32dd6b50839255e24a6d5da84d2608ab0b732e6223eab0d2cb2bcb738982b545d1214eaf156b56c875abc57b048b812e9f83b0596699bc10769996975581270f95c946992707578930a280aed827d043636ab47982069929827365ad57295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Clash (0x401080804080000000000000000000000, 0x124385d2010400400000000000000000) :=
  check 9 8 17 0x494f541c44c3483857a0d074588986aec3995e1e48796a8936516112b50895a916af77c4c29c8b3992608f77d0d135a883c6c22d0649a54a11270d049c3e86ef5db2c21f4331857a4d1612787a0e8b116a70ad92835a3d6a4e94e2d5254a93717e13abf9bc6d2d4942b56a4ec9d171386bac0fd40a24aa1b244974c14e890bf51b44c7ea05222843ad3656a44c118248a740eb40955761ec2b50294bad226096440827bad5e6089b0eb2aa62bb305420eb4daed5a4e837a6c22d02ad075a04ef29489e42ec40bac9fa74aa24c498935fa6cbb1421bc9d4d9ec27e49c3cbf4d8774ebad22d914207b4e9ddd6b99282ecc14a9e4d92e4ad0b9328889b53656a440de4d9e6621e5225c80da7994a8582751317e84aaecc1092bacf6399169d9e81b249c94da911fe9d4d83ca52bb3ad5a8153840a9c1564e23caf899ec0aa714e92a224ad3a8125759054e44cf42266248ab427512bf40a2c50875488f6448509228f22c950af4aa24ae2454e9b056a2d4e1653a13a7b1fd424d81252ca055a5092a7b252eb488a16c83fc6c90cc4ef44aed6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Clash (0x401080804002000010000000000000000, 0x124385d2090400400000000000000000) :=
  check 9 9 18 0x8b02aa54f595ad4ef16a6d0bb46c922269f44889a7d6a7d044a0e3616a97899a70d0124e6970256a71b39a26b59481b4d345a24b58684ae529527c12949bad1b44cbe24d7e4fa2c0f58d96469224eb39ad53a04aaee2e4ec6ceb025cfa9f2fe3611347578eb8bc4c17c8b4e92ad33dc1c4562e4a92e0953395e630b54a9de539ccf61c42d63e1ec3da9c0f6695a99c7d39a544fe520b5a1a5e3e9285aa548b4960f2111595a0f178d9314944960f177581f5169f117459c483826c898fd2444a0e3b9c62e9d29c8a8a4c54d926c1773b4ae2a83c7e2e53a55a6fd226116894b8364eb8bc34fd22c49877a4d127d5784ba244ba9c8b6981f52b1b0eb929122260f135aa3c43cfa539d68b88792f75965267a84798c878a775875a9d2922517135a84598c2fe2e45dd677a4d7613aef08fc34be4793e8b1de1ea793691b75a9c273070ef3ec55fa12f4997dd71769ab444c938389f15aa741da62743bcb210f3be527334d2a4988fb4c0e74f21bbc93449f47a8734aa9d2e1123fe36730952266283c3c43c0b26795c7c8fc341f512ef41ce614f2b89a5d6acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Clash (0x401080804002000000000000000000000, 0x124385d2090400410000000000000000) :=
  check 9 8 19 0x1dea12749504bd052ab91263ac551853a0d34fa241a67b4f91ed9578ad0d33dbbc23eb97e912955dc5c43d2e23c3c849b2c32e42d33ba5caf088b2da6222d357a7d124a82bd1e890ee0ee7911f90b4d96479fa9701a707249ed7675887cac47d9673141909d6d33f52e95041e831b3984968f1b57a7d727d089a3d2a1967715e1c483c4d2e9f07ea5ceb3b8f602ccad2e839f4878991122275bf443c43e571b3bd2e3db2ce6955cad41b52e0d34798492a74796c83699c7b20e1ed253991541c6c3be1f1310721907498af8b9b2eb5088bb4d1b0af49a264e875a4da70715e6c8eb1174abf49f445a67b22e0ef2b9f5a621a3c1f52e126d38693a34c5d9a71736ab5128b22611250d134ac6d6a1134fc6d5e05396b434a9172b5d8226af4fa25a6093458faaf034cbe8945a7409539a7512b50e609f5aa54eb2bc8b8988b0b98ba55a67b8387b044ad4af2ee227f82ba3e8b29c19d72b5019d6a53c7cff3daece64983697493225a695057bad264183da75a623f114f845657113ac22b1facb4c8308397c8969892abd2f75a4d2b170af4484aae44562e223173fcf68969bbdfa226952221faef3e9d621a794a972d30a3c4d16069c360e5f126eb1f52aaf478951267d29c0faef1253e94e953cb4c7787b21e894aad49f659a4479fa6587b23ccb3489714e47a2d5a0ba7ec940f27b4aaed425a856aec4fabc092cb23d2e57822711579553e7d0932a89344d5a47841d26899c48f578ad5d84453e7b41c4d4ae8f69a2c11f1345847c4c4bb2ddeb54485787b23d161268f01ed128b95a4afd4a9a4b56c88f0834f849c1c4f50792bad2aaf07d4a9debb32c15e9f3ead57275 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Clash (0x401080804000080000000000000000000, 0x124385d2092400400000000000000000) :=
  check 9 7 18 0x5ad1e561127d5684e943591257e8bf1ac27482a75a9a58208b9fcca8928429ad43e88127512ad0698882cad49d30502a73d844ab430492b508202fa0673315a9ac1ecd2a74782b4da4bc94a7025e572529ca6c105c96c5ca9d1760a3c8b1822443f52215b88a5caf3e982b9182ad928c11faaf2e4d98b814cd25cb054e7b498142fd3fad42d622508912864a41abc1ed6a8f16aad4dc0c194be09395a36694780959fcb71b23cd29d6088bc6c496568b9258d83be2f3b46cf6fd5793907b3f93a590759287aa04b2c10fa44c3fbbd2b1268b095bf5de7da08c10fe409824e9ed1b8ba255ad31122257253853c6c44c18cd2a78dcac25a1046989c6c9395a2cef608494ff2b08995a4c4a80ff13959de513e8830fd41c9636b94b825645a26694eb04103296087e8ff4125aa08fe7d4487d1820fe7d3d51341495de86ab5a6cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Clash (0x401080804000000000000000000000000, 0x124385d2092480400000000000000000) :=
  check 9 9 18 0xb9122ad0d348bbc0e2d357a545c84ad1f0757848ab423e562455a5cb4d1332dde7d0bf0eb7e86d60aed4257815e5dca607310af948eb40a455a2e4ad1820ff889ec4e61ec1182bf508306626d0ee915695f0312b5089156bbc5c838c1c2e5faeb0b975b055e953781452a40c81bfd765fa740eb7ea750223c40d2b47bad2aaf02fd764ecfcaf4085da05dead3ec941a582408c10897792a0ff073bcf60ff3d4959660851e42fd44606bb50875a74911a648bbc4886597e819c93f21f0344ccb94c955a3bc224bac1182489025fab460925304f656c0c086974e289a24958382ea558220f0d56bad5e8b136075a7448b4d36592255a5c81027b3f9fa60c0c103889ec9d136fd112ad4084dbf52ad308156a0e205826c8791ac831fb153643660e449829514c17e0e609074a95a8b25972eb57808b2ea84d31508aa85de8936444ae42548957b4d030b9578deeb2562e4de778759b481c449d1de1be22255721bdd681bf54240c3f5121fa3ea2622812e55e7b1d621e8fcad033684aae5fa1064aa24b95782fd16203593b9a419d2ab94eb0413a0ee9d34d2250d24b2244eb03e9226f2bc7795bbd12ad5dc5c0914bc44b9088a852e579ec5ca3c4bab401ff2b889ece66936843e7a794a8206632956972c181895a545785cc8606fd102ad10f3c843e7a6d10f3ca54b92b606116a12b4b98bb05d60eb4acacb90379e52ac109777881304b2ad08abbe568f6990d0879a67960a5596a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Clash (0x10001080804002000010000000000000000, 0x4124385d2010400400000000000000000) :=
  check 9 10 15 0xb503897cbb2f09f5a9fa1f4b554c845496a458935d9a665a1c4352a1177ed0e366588dc5da67b17627ad31de89abcbb3e854c3434dfa869c469bd46cc4cbf4587ea55135a8b52370d1761fa5d4596a690e5568ad77869aa5967d9fa242d52a2d5ea0955aa4aff13327b2e7e13644cfcf53684f597211de9521c1cd2a2665d2551eff3d4fa16acb34c2a5162a56a69c6c16a8595913138689ec848725446d128b00faa98fd64ff9fccc6ca9c948549deb23fc10f1ba1a671f3e9eab57ea5c2929ebf4ad8f89322e16a99cf5218fbf65648447e42f5056bbd4e8bcada607d4fcf405d5a8fa7334e7a56bbc4584f666954bcd3958a08839ed8c3588543b4ddefd05ac5e665465e2b57e16aef9ebd637150399f52a15a7d22d262dc39526ad998b521e12b9fcf666976585a9528b88572a2c127219eabe26089658e2a911e8b08f5480e25d4baa48f3e845bd55b3313344cbe86c5da707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Clash (0x10001080804002000000400000000000000, 0x4124385d2010400410000000000000000) :=
  check 8 7 17 0x12a69242a10b542996a905da0d424aae45d857976fd8b94e17ead44c956c8bb34c4ac35727b05cb4e322374d90a261134fabca93e83bcee27cbc952fcf5121419de348b74a841bf64e3e9217ac6c1ea7190b4c909b31345844d168f26d6a8910d899a61de898ef3950d5a9ea55059778591fa9f2d5967291e7d4480e2ff999f41fa5d3eb2d52971fe2545fa5aa91cab72b6662a42549f99a5d9608797ccc394a999bd44cd52ff6984f552bf27c22d52970929267d909ca5aabc1f5121f55245b4e2707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Clash (0x10001080804002000000000000000000000, 0x4124385d2010400410400000000000000) :=
  check 9 9 19 0x34d2ead15ea105c942d34281df1b90a26892155e21434d0a6d1a60553baed26439c5531715e5d810b134ba55b2449845d95e087d0642774b808dbf6661dda6cb90a5c89abd3e25dca15e8910a4853d3b9fa970e646e2644d5e9f1075d88390739cf4fd4ba557212b1b11e2563e5dccc99b4c08f9090e4369a1e5dc1c95877bf421f1f39b2c8fc4c1971f90b4e820bed313d0ce3bb4e0e4ab2c8f23e1c41c52b2b46636fd99a5c89549f486844d2e614a821a95484ef8d9a6436261de6d1a6899c5261ed7e5524241c3be5ed349bd44cc92242d3778e5899f5121ea8388fbf6420f5838f6711b4899585fbf45fbd636bb44c369ea0db07224f590b4d420852aa548902ee671583869c1e1a12f1b4adfa7102931b8fccdfa0719997e0e047c849f99bf447b4d134b9127d54a2c25d0a24aad3880c6858d99689a5c12efd8da7c12e739f811f4b99c82738384b8970f6738fcfdfa955c8266cb839df2144c1dd1e0954bc6c43d2e4792acb3e90a17707107254fa3b8da975ccf44ac08ba4c6e3f333e8438734aae40538ac7eb226dfe11f2fc85967d4bbf552b5029e671b32d2a2a41a6a726e365ca14cb4388b1069513e0e6b54aae4698bf2557657a84f63bc3d841bbd2b8da54778fd438fd2bd2aa10cb9e8d31a72b3bc7e84797cfa02f8714f94e66fd458389defd5ac6d0e32c418735a9171b0b536cad2aa98a8579769527c255766981c656bb2671345a846984db4d0f2ecfa34c44d1e4f842c4d7f3343d1632d135aaa60e45c7783951e7d45d0d89b4c44c779f4b244d3e4aabc1f5de4aaec434e2266d37a8869fa714a8fd1b22550d49dfb1b5f823dcb33366268b11b1178dc34fd4aad51269 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Clash (0x10001080804080000000000000000000000, 0x4124385d2012400400000000000000000) :=
  check 7 7 15 0x29c4196a6308994a54bf05fa455a538932fcc6810da4955a5794e5a8a74aa423645aa24c15f9d51612948c94b50895aafd370301eaa7949d4b5488489d54211b5a8e54da04893589b224b54a41faa794912751de14e9120ea13691f7e9a52abb048e1a954892911e6b0ad86c4c43c8b34912955a8224db2107ea04b23f4d244a5576cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Clash (0x10001080804000080000000000000000000, 0x4124385d2092400400000000000000000) :=
  check 9 10 18 0x48abcc18391e097304aaad2a44b9f42fd5a5c8489ad5f250609ac952da9e5615e4644b95f2b89a424a9443e81acfaaf30572569d4048d355e60c9e264ac5c00ea4195c4ce66d2b582a73d860ad441d0260912ad050ad495aa4c62448ba24a93a854c6d2e4960f2115e3d83960f333052502d6bf2b929a4c6408a107b57a249ca6654c1cc120472892c1d0260ab62e2d45689157a243da5c0faaf4891216aaf0da8956899cf553070dac13ac4c0ea431ad1e0ba3eccc932668f0729525da6a5a711521c5256c902204755aab60e0ba7e9a582bf4586cab4b5125083449425d579b25494f2108babd0a0f6d95aa5445d1627f2583afd37030da17422e892e9ed5e10da0975520a192a2e7b034a1582a703e9751246d8221b4129d1ea908b9ec8b9484ba2c819ec30517451527d2783dc8c7d22cc14083ea248f055449825b081a0a2e7b0f68f91e8b2eab62611e7d22c4887d1520ea5b8d9164d9b50a16d1e0a93a902459b582a743b4c0e599a37130893e975520de44c87569524accd1b040ab50e4aa26a76091b102ad072904f556b0446cba0e53ac1e26a94584ccfa4597486c4c1fcfa1fa7d2a495288c143ae40fb234390d89ab52e4341f486c4e82a9304872262469143a9da6cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Clash (0x10001080804000000000000000000000000, 0x4124385d2092480400000000000000000) :=
  check 9 8 18 0x9554821a7b41d2313304b9484172609f4a2950ad0adcb52289272a1c1cc18992b17578c10816084087d608896cc1d1648ab49b07f5682b6532548815a8b48c1c8f44982af5f84091656a5c142ff36b0421572214ad6084ba464211e57b0497899ac075959b5524595e05b949d5829553c0c6093607b3792b45a5d5a5c8549bc869fb175781029b44abc2672b37916a990881872a5e5ead03dbbcfa0eae592840c862eaf0f51158ba14ad3065e2b440b051ea73582568b4baa44583d5df2b26d0a2a51e45d82a743b4c21b174482732b8bbf5424d899b051711795bf55243cd91426cc9441dcb33086ce656a2857c1da7175692b06722e2e8922e0da6f339a62243bdea40cf64907abf6663be2e6d45a849b099b4d162e5faa99086c822496c1cf522c5c6f388419bc8b60aa43e9074583fc5c8b4088909bcacdea99e887c5c72a5c7289ba4ac145656919be5ead43844bf4c10897e8fd6092320e1cc409641d4b6b995b05033eabc9b2849492b305fa22efd34a2d2a04f58333459741164ab0666fd03052a409f48b8382462f0730606af26c083bd4ea40b051611681225ca045a060ee50449c60f173fe5606ccad16488ff07116c181ab57ebb087a540879be568b3bcbabb50869a444950eef044a5c496528b267132e87d1020813fc1d173311240aed0ee55682e4ea1d576515a65d087d343965e75839fa1fd2b3306995845653073f6663052a8b548a909587a268b0e535a5c43b4d4ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Clash (0x10000001080804080000010000000000000000, 0x104124385d2010400400000000000000000) :=
  check 8 7 15 0x1e55abb016cf29b368e556a44c1057a54ae0af15e9b13615e9b4a89b5fa764b03758ad65887bbc13b253cc0d766f131ae875aacaa27d82136bb3692f0eb57c85fa17e9b03ad36753cbf52210799c8444cd66f22605b38c948981afc3ac828397e2fd12ab4e90f196e544c2be261229d5fc0d5a8b0bb07992a44c1368910eb909debb305fa0cb489e4247033bcf2bb56827e46cb3ac8b051394e691aec0e6792567a0953dcf57656812325289e53645c0c07b779ca65cfce6898fd75aad3aa704ac1caa7a87ea549d12a915d84abf41fa952a895489ea9d6580bb4e91e5d2fe36ff43c87b2dca4f813a53cf6267b03acf626274ad5fa2c2760e29c224f69d4aaee06b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Clash (0x10000001080804002000010000000000000000, 0x104124385d2090400400000000000000000) :=
  check 9 10 19 0x733ea549d00fab58d9743ec867b1322ed3039aecaf24813f1b9ac840965939a556a2a735548096734a8929cd7f3503ae2e46d339097c9f44cba0ce7344d7e8b24227c8a8259f66a953985d89ad53a710f544d6a4584861f351135a9a7071135ac9483a262d64b3d36809357953210ef1783bac2268b4495e44c45e0e99a1e899749f5493344c41e6689a1c955ac6cfa8f044e0e952a454a5d6a08f878e65d11283ad42a6028d8a983893438a939626077c3ce71f29d2a973e812b078d9cc41e264aa5c2560e24a954bc3c0bf0f4ba9c83887a5c7b224e60fb0f44dcab54eb2c3ae6621e8b5d83be5715266cb09d08954a2e8250d4e0894a99653cacf55aa4b1b3ace643d17152eb32d2606d8da9c404efa4c5da621c4b8bb4cd0e23621e0e714592b023e5687389971b5aaa47a895c6c53b4c0b52bcbaf5ada4aeb9784ae2a83c6c38b4c8ca4aeb43c5c17621d527d29e36878cb04bc6d3a8acae4a22b1b34e2eef029e372b45c057c5cba8938997072a84f67f1b08354a2eef4041525f438bb196892d4ba3ae022865f9ec1cfa13d8d9a70712741d164bcaf8bbadeb2121815642a10838daa44a89765a9c275972529604aa74ef3f6981524f3bd8c19cee9309da5b4dd7172360a94b9742ea54c641c21d3e04b9dccf2b4a9531b03ecad2acb3ace6b58f83ad531709557825e3665975524e9f41ed2aa74dbf48b819e26499f61e05f729134e99d6a394394873304bd26e587c4d1629c3f62e9d3d483a268b698fd455072fc24dfe7ebbc928d38db9576ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Clash (0x10000001080804000000010000000000000000, 0x104124385d2092400400000000000000000) :=
  check 9 9 17 0x17ebb09b32dca17576ad048c955a0913dab4fd0fd95b4c0f53a92dfaeb5783ba741dd3ac11060e241a1d523b89557bf4225fa72ab5761fabb075a6dfa60aa40bb72c0d7e4dab4a717083afce2023a744eb057f030e543816e2e874e922bb5683f4f6479828382b60e47cac246267b92c0c45d12256c141d2a20f035faec1ac52d1e5b09d9ec0e4a3062eeb579f41075f9c499a7a20e9d6588b9df2f7ea8576176c105d4e81435d7597c50a760ecb05f22433a8410642cb40cba43bf5521f44483c9ee0641c449edd6fd08992e5d2fd12c157813a593060ebf10f5086d43a0622e4960f035faecd322643dca77b2d5a8b0f24f47d608395227d6584ab048f1ec116532f95e45d1eeb12a2bd1e60b4c43d5290b2dfa2bc245a634d166b21d5aa70083c4cf6af3e85b5fc942bcd6296af304f71729c53883a4d5a5a91e2d4a3a57079092523692ab43a82d6373d2b5ca45e4ac1049ab4c13a82b53ab50b556c5c57a4e4b078991b05f35926ad049d6b1b35926c107d9a9354f48f24aad358ad49c1d7e8b0489f55e5494e2bd5a9b8188dab414f3d81b041ee2e45447a1c9512ac15395afd69847d337ec6c2667d4b899a4d1707021a2e0e72c4c3053a46d1345825582fd69a9c29c6f609ca4e88707f8dc4d1669ab5969f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Clash (0x1080804080000010000000000000000, 0x100104124385d2010400400000000000000000) :=
  check 8 9 14 0x1165ab2c83bac1a57e90c0c92860a7d165085da849f5acec20d160bb7fc6dde72aac0894d95632e0e8b9085096a5d08b8c86ca44a192afe0612581b64284d2b522422d3ec19e9b41d68b3583ae4ad95f94e14e912ed2a246a72ac32cab34912952fd6b0d073759192259649889176b58185a904f508b6585aaeceb919ac5a82256a7b26d2a4583fa2d7f039d827a2c06935c1dca1deff0b534c3434c541a56a45c1cf58d90f06b34912b56590d759cc75a4d569d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Clash (0x1080804000000010000000000000000, 0x100104124385d2090400400000000000000000) :=
  check 9 9 17 0x81abc4e88b5488511e7d0eb868405a67d72c5d5e116a12a4338eb4855e3fc5c2bcfa9515e0d29d38afc875dc1c3e840d127d5783ad4e6d54820f175f92a0ef171f50ebb4eb04116a12e92a0bf2f5491f043a15a64ba3f0d08b35c3cff53b2c22d4e5a8af11e8b057a6e4b178d82a40b59cd2e0317908428e24eccd7e8b03eabc9d9092a5fa4e0e0bf8ccf42d5169d60843a3c0754da1d0aa72bc53b05a62033b04ea1e4622c0a72343b4e1a7fa9d969f0eb6c95222ab54949724a5a9b4d37f853bfc22aff539ccd34e8eb25c458715a9364a8d60d2b53644abad4e7312a1d69d53b4e1a43d0d04acccfa0b52ecf662286a7759252d42a4ce6992e539b4455520a9999752e7d7f854a0e1b1b4781f53b214948fa62b52325497e8508fc84fa8b92b4324a08b9090e5fa3c7136843a24a92545a952713e822ce32121c12ab522ce2734eccc404ba2252a254a90b522ce61f5269d434e2bb012699a2cbe8990886ad44da750e2668b5f809d8ba4cd3151ed2a05f8d9164997480a144564247e1a4e89d5f9c552eb13a13a5f2e87d4a845a2415e7d2eaa495479012550ad38381751204fc1d132112a711219cc953a1014b899a5c9f83c85527d01a4da734e886a552ea709d254ce22487a0286887ce60e9d39854c841533390c1c0baa99090f0112b0d4bad596ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Clash (0x1080804080000000000000000000000, 0x104124385d2010400410000000000000000) :=
  check 8 9 17 0x13f83b64dabf4d95e09ebad264d9b471508af2ed5b0309356bbce518207925523034d9063f59643c90c0d766f2420d2bf4f9265583ad219e9ea5d20675bf55e4b46d3f41b4fd98a241125d9e9fac14a881c1ceb20e89a06af27c23d7e40c49606bf4d92a6d075a6e424f826dd683c8457a544dafe06fd4890f44c2fd1217e8f3cc0d5a8b0da1b445ab43f52aa15d844d16eb0f28988c9367944e4a6d3f52201d7239e9e4db0327c3f4104f3039ea5582a7048a2e420ad89a2cbb09b5097445845a44894d95abf819cab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Clash (0x1080804000000000000000000000000, 0x104124385d2090400410000000000000000) :=
  check 9 10 16 0x196d30d3368b6458410d39e90f7ecacf2c126c25d96910969c43ad2140ce2fd22e3ae26c1458083c0d7e7145bf5220f28f0de224e247bf49584ae0e8b1f57689820e5b3e9fb2b45dd6c14aabc26e061e41b582bf1faef255761224bbf4cb03c9b606c153a842565a242242a745dd67126c45d5e4a84aa25164c42fa1c45a54cebb7e82565645a9c40d4e45b4c5067a45dfa0fd3c94d4eeb10f9984f61e5d3f51612b318baed824b40c187cf4bb313f49123289a1e7eccc0e244954ba112609bc694aa2c05360bf67a7287ec3d2aa765aa418287071225fabf34d763043055f13116224449b57657883a2c3f5126d60afe0615f1321dde4c487a2681a2c0fd959bc8b5da1cf554ab42a4ad41c4b9255784b95ead225826b22624472c5d5e12a73539ec2b51209344952fd203079082a60e2a58256d1c15a7b6082a4ad95cf60e9389836ad44cd52c12b460a4d7e8b05abf6424a8a14795a9b81822f2157bf43f52a8d88714f1b54b04494c181ab5a61a6609fc8b089925121ff133bd8269ab47f87d72aa5969f0659cc0fb212a6ba92c7e361425489765c7e0289892a5422d129f0baa90659cd2e69c7e0e045a0e370f13387b2c25a71458da3e9961b5425a8116bf2e9c553079a8eb05fcb496aa4a12547d38c1c083afd1671448eb0cf1f26d2a15e33cac8bbad52fd0ef4b952cb0bf4490f44ddead498a1044ddead4b89704b9c5338dbf444b2d527d023d2a973ca9c03ea5ce2fd32d5272ad5feab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Clash (0x8100082c010800000000000000000000, 0x124b85d2000000000000000000000000) :=
  check 7 9 15 0x87a4c35889a4a6746511498e6ab094a4c73959ec4f48d0a2558aa94cb49212d2a96d210b63daad0a828ab049aac75368fa552341b556498f6810a33e89584c164a21494a448d1054f9fc2153e7b28d5b2311a8c95a7a856c8e0a07d34a141f4b28d25557151094a9098281e48537a4c4264a0eaa942656959684a64a0753992c7b95a5421e6f95a4cfa06f40a7d5ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Clash (0x8100082c012000000000000000000000, 0x124b85d2000800000000000000000000) :=
  check 9 8 15 0x2356a5b95c45190b542633351118987dc46123ecb49a83be8735849a68ca2608784cf4ad88c943dd0669884a0cd34a869a326d4f9ec4a5213d61e44c1271195a3309252485199aa2644e5afb10e3dd1ab59fa24212549126f27c834a842a7c95079426ba7784a6135d3bc7922a0c9688306d2c9120be53224f2a33e96a1b41b546ad84a1e3e0fa6d077c94f251909448299df25369dc1f4ee2151210f25369bd2723095215f68481a4f6952842a5f684a24ba10950a0c890ee2a52a508b54496c16a8988a4a42a1cda146891a69524c4f683250f53487727d12853e88c841c656a44d14f53ec2d4ba7d4680b236a8cfa50a1c42834e827d51a1250a241f5ea8d56c5469909498224de939581467d2e87328d5a89125898899cda6952b21e4fa8d07d257092e92b0ef3f92a4c8a4adea1f6553d444e4a48df72d2d4112a3254932e869946a9929f41e50a28c91bec6f44ab64307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Clash (0x8100082c010000000000000000000000, 0x124b85d2002800000000000000000000) :=
  check 9 9 17 0x44c43a1441d151f974c107944a0a60a349083c9448942929115349fc44a1410735c4e5a79609f421d050ba36a0cb99194289828aa41ee525d24405554a54459d87982895439b4b9091369828d378244ee6991a590414a72341e527920a1550583a2a484f6b93ec943683063e48cee45968ef47c3d9132b48c244839e64a609f6520f2369832382836c4425e6d88c552306f368fac143c2424cfe548b90b6a9214ea2271120691895c452254983092140913d8d38a9833b88a4683bee5a4b448c64378553a90eb9414a902e646889d4aa48d2b82c241732d41a260fe83699090839ec946086b89a4683cb4ea12d35a0c96c4c3fc8d0efb3685506128a0e21cda4a47b48c94a908334e76853e837a2484a1c424ca44843a25420f689415a67f087299a68556a7c2b61220a5f15c9f0ea82c24968851b4568592f912369e4fa1b44fab612878f87920a0db254393e7d03ec14ee3690f0949846a325c98529033c7e7682a521523d50b3b4a487123969a6ada080b287a4a5254d064a7d08f9b4ad4392991c241732d418ee4682ea248d9493b02fb4e76834f80af2d9dd1d0943bee2a15a8d1ac4edf669923246fb448fb4695c7da7c48e4a6992384a4e0e11f969d4969eafb1f4113093690956844a12226594a5094ac0c4ea9aa24b63cc7c89a5626b2569bdcfa87212087a09e4fa930f20f26b7d91205f44a1c933ea3582a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Clash (0x81000824011000000000000000000000, 0x124b85da000000000000000000000000) :=
  check 9 9 18 0x1157da4cb527e11309608d31a61a66f4d94e15d472312ac1929d428c1752a44ad5099a849bec20d2ab503ba4da624d47234564aab0be448770792564a9327c9b225a68183fc450f1273f28c6991b23e8dbbd471511b519a70784820e44c85a63fa4c1268969a7c1566b4291544a8df60738da5422a7f4aa0e9b07f2895628cab8aa3d6a126772545aa6c0f32387a9c8a845526d313ea37d889a8d6b3b1024fd6a0d2b5425460d248c951110b094f826ca392c8d4e750ce12a55698455ded34ad1b28e1208497d46457d877112a326d0f5aaacdb3d18210a910c181c95a67b881cfc41d13111232a8d68506d40c9f6986d51b0612010a918ccfcc1083c849260ca526d32ac1d5122143c9dc7f49824652650be6d2ac754fa8df624c0852d9d606214751fd472320623c9351b051553cb46984fa0c0f31522642d34d91e1ea5f30443d832b0f542a7d460ca3b9ea8f2447aa6c9f09b2ea4aa309f8dc1c222654793e5f07dc56365187340c81a6c9f28e22890de115496365b478496069196d368782da3c8951b06521744d9470704fd3651cf6228907a99d46c13a885088cfcce4fa6c26da651c1c4797c0b6690d2851a69b9a93e5184dcfd0727ca3889b427da68788f0ee795186f1750a0eea327c8f88a25567d0a79684991e6914e0e66d3796a91928f71ee9b27c9324a3ed261f536d309f488895a8fa43e56a39d845636519f487869a4c9f9abecb510648d3648d1314e0aa693ca4c9b8787d519a7251234d8735384dc94539f69344e1e3eda62247d51b065204dc94b67d0ee0ee9520cce47ad4494da0779aa0d6af724a05b9f974fad30895a846d1e5d3ea8d56dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Clash (0x81800824010000000000000000000000, 0x124b85da001000000000000000000000) :=
  check 8 9 15 0x8381912b7284ab08d4795ac10b58287d8189e9ea92aac8f27c13e7d3ee521ea929e50e7f8d81098fc14961e557432122128503f9f4f284ab50e23e919f443c25574b02453e453d4fa5681e686834bc919fd0e47c22a3e9f3d43ca1c8f1dc234a2808449dc36a7cfa6b55c6e2a0ce3fa248f1129f0a09662a2256a0db1f8485b0f27f8da1d82a30ad3f8ad48894c564a2227f244ad21456c94fa1e4438873fa53158484f4ad24a2b6527f21e7f1110f157d8379ec1be53230873e9424495a2265315112224fa912142248556b053e0ee7d1233b8de932841e64a11b418a89ac5612855583ca531b0771fe364960a7d0695588d948ad0771baad2521c0eeaba0a0a793e84bd1f2acdb430979ad569aa531b8483fa1c937dc544249f4481e4fa7f43b0546d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Clash (0x81000824010000000000000000000000, 0x12cb85da001000000000000000000000) :=
  check 9 9 16 0xdd094a6cae4788f439cc0cedd41c8939aac2ad12919bb0f3dc20e7d94c84438a711e87398890a724e52dd4261e07d84912737bb042e4ee1f729839251f53655b4c1d6123e9252b81e4db253b94e0911d64a539b5ba0f248e131f374444fe1dc4a4de911053ca527f9181b6323c9d5bb256981fd424d9d44f64a14e4d9b4ea11a81053a041f4d2959ec4405d92cf52b09949ec2373d8c89ec941bc772d8fe9507d2a9ee5284c8c136519d67a4451a28cfa8904d5131107b4d92251c64eadd5a85ac2494a122b41f4b61e5021f52b2992a5a15b2912b0911ab5829ea9b01b61257448dd4791aa30671cd025185ac245aca52aa760c0c14f233286e90996909829b6061b40ab83cf63696c24dd20e4a4a3c1d238d9bafb11196892ca6467d88707f43bed1f3d4928fb8a9ea8308f42aae367d056c1e5a11f2f8489ac24224b6c12ae366ecac44c5ca53073e9f607f3e9232907d4383ea248555c1e372110507d47c95290429f4a236c26461ba8f60c0d46424889098abec4288ac6e125d23611b4667e754548aa1df60a31b4bd0548e126d042cfcd225a8abed12849f42464a455113e84b51228e53117db742564a232949298a92d44955f607da267f3b3e811136c55127d51911044bee766d1127d48c848282a8d23e9224b6327515b299282b653230969d4dac184c0da69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Clash (0x81000a05010000000000000000000000, 0x124b85f2000000000000000000000000) :=
  check 9 9 16 0x3d9f69304455a7f9b90e4cc93093949b44fd1b4ce22499fdba0f71f1dc9312d2c9126d0fb37894bed263b9fd2a9b28c50e120952dcee4a084a3479254dd3bc952e12b250fa41502425054a52a5b096c7cb607b9a9f66e0de951e47d03d99cfb370573e8f24a83ca347d378674996e4a6d4dc0c26e3e1371713709498770879aa6ca39291708196c7e1de2e202774450e9b089c5d0ea33e81dd1743afc930439b4a5224de0fc37c5c24b119f94a8706f8b88896c77439b4fa9b09b3e844cae8926c46c9b3ea1e2ea3968771157d90e971030aa3496c8ba1cde40c819bc770ef170d21b4ee873ea6ca36eaa43f81fc8a773591208988a066b21dba568234fe1d52f1b088965124b9ec224224ff1b88a1d46ef212405093a90e8b88705752a6c959284dc943bd1309829090878d88d9f65b42ccc2371734a8c4d8875492a1253bc043ecf695a39094960a20b03152494957dc5e366d96811226cff1129c5c112532d895224f6405254d9bc45511778224449ee227f8bbedba0449fd0a7b28c428da225469320a10a6d92c0c214f6ef56a7c4951912e4990ea30a325254a564a08996a1c8d27ca38b8a5286931fc2267b97d0e49a8cfa5b9d84250792a4c20b078aa274b3591742424cfb014642128d9a87d4ac944a8892553e3e91a11a44d0d465b13e3bcda46859254fa873d82dca4222454b8ad4fc942a4379dc8a07f8bc443f9ed3e1ec7727c9751cb5f6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Clash (0x81000a04014000000000000000000000, 0x124b85f3000000000000000000000000) :=
  check 9 8 17 0x88c843ed3737088c7e930514a2371f1238da76094cde1237879528ecf7252362131b4ec48a427b929dd2e46488cdc3d83c9be4212e3fc8c30897295423b9ec931291ee46296426f36c9537030972f8494de7b26c2962292bed260973ac94529298d849954a54bbecab50852c6c9281965b110db25509ec0c27f9ba148f85f4294a49492bed26a38b83fc4c25e360dea54d86d0da970da853dc96069f1157d8509fcda1844949a9128447c9a79908494fea12153e04bc84de7b1093f8484f697ca52efb49850ca442a7d1504ba448ac24793087721493424fa7b0979281b653118abed4614223f451b5213b8de7903ea4cbe07d44927153ba8c1e642145a4a531f24e4a08a49d0e129755bbc4951a4944ce422229b28c9392ced22055c6d073b883a6d4321454f22ac24e0f173ed120972a9e44d92e910da14581c96468ac5c24cfe1552e04dc952723489bc9691549bee5240c3ba448d13e890519edde47e0e4dc5c4ccee11b119290a04997c97a1cbc3d8ef1b77aae12e504b949070e5838489de426f3590910323e889348f9dcda445cb2501bcb33b928489ddf7213d8445f6734f824a979d92c12548c8509234c23e90a7b0974550727e4a77bed46214083c24be7751877c254289079309120735097c890f27784925414fa8d014e3f25268184ab251bc0ef22d0e3e99c24ee42a5d56c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Clash (0x81000a04010200000000000000000000, 0x124b85f3004000000000000000000000) :=
  check 9 8 16 0x1071b8abec224858497422b112472594865529b407534c6489529f425afb4ce2297b7414b1992891112a57d889276933ec841de4694a321f5154a4454ee42c041f43e9132d2162afb8d8fb46c0ee6d348b24484a489a3bee5b1588c5c4d9072e925444da0ee93088c565220d4a6ea7df6111839ba871073750eab222a527cfa1069f1dc4f8ee930ea5587b9dc7bc450e4f9f64223325087838875291f10f079282e9e443a962a7d10e0ab3ec8e4a0898abed254662211b2b9acfb26c224be3baac8d9f64da1e0f2d8baa41158d9763e4982ae468a9dc939282ad2f1f24d1101e5130955c54428829e485153118a912919b67a042c6d139ec9492c7c9a855c6d239291246c8da1455c963e22421e5f1b0778bbee23151522e454a262282a4aa53e89324a1854249c8d1107d4987b50a22223171f513151099e8ca4251216c8529889964c26d4691b142172a11f51f8dc5449843a447d3b9432511544814b293dc6df692c45baef08d13d8dc8c10f1b48b7515a488dcf49b454dd9481d4eedd2146d5c9011298d937251259692946c5444885226892a52508755ae65b078b812e754a63e4490a2532536cf4419364484492542428652250711f948f25336a3612049c24bb3d0ba4b428e5b96c5c3691a878dc54498499764a135730711b8aa5a94a260bab992b75f6e5043ae62a2328ac7c93077c550e853e82eaae1221221cda4990b3d23449a9444c974167608a971ee8724c0ee61829de7d2855723021ca554cb4fa4689d9b65315928891121ee5aa522e1de8924b335582251b1f9d82265b1713f337dc562220a7d10a499ac494d64bbec224d609335a34ce414ee47c93267214baae0ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Clash (0x81000a04010000000000000000000000, 0x124b85f3004200000000000000000000) :=
  check 9 9 16 0x12109b4892509fca65afb1f64295117499421e492a1d094d85cc843fa1d2e28556e523e52d2625c92a4cfb90b1c050cfe4a6e9b60649494b7509728509b47d8fb8986536cb44dc1b65b177da06dd4f81de4a6ec0c969bae508db75cabf01f69b1ecb4415267d9f94a1192268f2d6ea7d22558b90933de76465212e4da9b9297783aa84774f8376925972c94137030939ebbcda1cdcb09024e4329369ba43827f2949cf4dd1428777bed2e17e9f1213ba5c930a58ca128383fa7c0fe6d9da5df72d0972ae122acc237a358f1112a0613ed099e9d5174f8729092e51a17295308a93e9dc2267b298533ba7d562272d1f41de2a0e5299ec1424f94e67152d8358ee6136aac548a94f942bf0fe4685ca35de4fa5d0e03494df68da7c234ee4f87d43aac172a1558439568bc653e7b1ca22e9f09f3eaae7e8912d0da3ea1d3e5f81b4fa77a7c8d284b922557151093093e1b48d08d1b58eb943a5e2212d5581b5569524d522442ad72849b455a35ca8731e0e85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Clash (0x2000081000804012200000000000000000000, 0x124b87f2000000000000000000000000) :=
  check 8 9 16 0xb94790a4b9dc8bbd6366b24c41e8a4b46d34842d05720448f547d3e361dc8f839ac1de0e92a4e2e04b9ad0a49a3483a4aad84883cb5151123bd2e0754b934ef1b10e1e4ee9303ca14ad3bccdf60d2752256ae503d5063d5125f23c96c248a0ba7706ea24ee0ba774b9ac3b85d99a4df623c225063b9b41dcdadd5a8429dc3dcba8f1ee1de362365b429de873eaa40fa56c6d25948428a92ec6c1071b42a4a7d3741f4ee42ab51e2242e8fa690dd44869478fa7715a2b512548faf535892c250744e3e26b194ad1f3d43d51947c6c6e88f959cb257ba7c0834697612112771de853e8972131f12d3ec05138380db2929d14968a146c241ee3e4991f7781ddee6124e0a7d9290749444a520ee7d3c879292a184c7c21e1210f0592bdd5ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Clash (0x81000804012200000000000000000000, 0x20000124b87f2000000000000000000000000) :=
  check 9 7 19 0x1732512b3a90a15a85234949b5de111214b66b72c240ef42c24f59e8ef46ad48c894c941f485a4bd62e0fa8f0457aa0317548369a44a64a4a5eb170a180c25ca087949f49aa14ad3d49a844d050a07d97cf6224f5ea6b01dc97152214fa5ca24f3412d5119e82a67b0911129ad65e9ac7ddf1524a0f5449425f0be8723e2e282b908526c5cad0ad50c24b53b892c5c770d645e0224b172f9f5521219996a0ee42a3e4a1dd73570893b90a974fc1c21c23cba773e836ae5ca2e41dd258f847cb3412d6227d77b740dae510a9f2a4b992877a256a6389f11202d9f6831f8d96aef39424a569f65a729eec78a846e42850853e8890ceb595822cb62ea90859695a4456a92b9417ce633869214d61426749b1e0e0faa94442e64ae523e2d5caef6ec4c7a8909dc8524cda212ef484c7112e53d55a3bc18e7327cfa5c8ad94c9410d095492d4258e77c4444820d1277a390a99821cee7ac5d520ad92d053d4d5de0892ec2443a14b90daa11a41ae5a99bd5cb1b8a83ba5c9313363a344f98e7d2120ee932148710e7d5491b4f825c9f35cad3363c9410e4f94dcab98392503e9dcda44aa4077889ae36ef24a8aa360daa15cb95bafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Clash (0x81000804012000000000000000000000, 0x124b87f2000200000000000000000000) :=
  check 9 8 18 0x368897bc4405f99d0e431cc21a7c893ec6c3962e045e2a432dcccfa0ce6f1127d8781be472d2241f64add7ba3c1bae52269588841a550a20e9539403ec1d0a7a90e6641aa4dd1dd1e1bb110226273f88a5488a7c03e96c5d9f8ee44cf52a29ca920c13f9ac94ba7d4f91a8539815244c6d2a46a161e246851524484ac86a92350a6ec6d117bad41dcf527e3614eef2364f9cc72846b954e4f9724ac4e2206799a546b0b58d85a9de4a5324c3be36236485cab9224a63bd266d06f95a26242534f87723692ae48972cb484884972531ae3614e49c25ca8d428a70172854a974dd21ccc2152a929524cc495de72a42851def52e8a7112e546c8c224b97295206f5ca5488aa6562a41731146a9ddf1347877226891ea90a141b54e1f6772152624325424a7094c24a78f9b4f58dbbc9283ee46899e4899087d9e48910a8892709368f5112931cd1387b955a9704ba9ce610e6d41824a5b368b544cfc2324487b224e641cf42a86d34cb67e0a6873d62afb4292308c9525508935844aa4ab2d3d444e4a7d90a160e3bc9084f92e539294f3309790846c448527ca19287aa5d4e7308d087299e52e17c494a60a7250f3098fa5cee1344b9e489428429b4891072f84697e4a7350c8c398484be7921d2e234890e54686f44a5e2221c3ca5c9f12e89428909bc469121f689496427307d9cd128750c4d5ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Clash (0x281000805010200000000000000000000, 0x124b87f2002000000000000000000000) :=
  check 7 6 15 0x1a4448ef1ec63a4c49a9454a3cfa14a6d31c9491b84bbd1a1528f6ecd4465293e823c9b2dca49753894c7e12152a78da2e0fb190a78cb740cf3329c53a5ea3130a3c5e7615a6d2a5373788cb40d2ef44844c265a5691a52c142d4f603caa47726cb4ad1f51e0da31cfa5b0399f652829e52608f849d52e16e9b2324ce121e4fa56b1ce546c940f7a494e7d8c88d9f51729e5af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Clash (0x281000804010200000000000000000000, 0x124b87f3002000000000000000000000) :=
  check 9 9 18 0x1cb2912941ad447816ae594c24eb250ba428b590884ad42a56a9f0a7a281456b29849727b92a226d12995936213298887b2520f7252cb942d4b244849a9c89899b429e56c72d8a77aa344864a1ee6d394c753872ca612ad152093359dca93c8ad7b9ca24c84b94a927c72ab4f73bc3de5b059585b9dd361ca7b9341ee771727f298fa791ee091af9e60a0e5425225727c53835d461272a0a9394cac1cb292b82bc256e9b36816a597298e510baa915a9f03cca676934b836d7cef1ee5393b4196c09b82c244d9e4da4f8b572cdcf6048d24b9289533b45c9da2f3507d969ee9da7a0b63dd223ed250936c141f41f4d61f55b579dca42448d4d64a046a6b2508f3fad6773d3dcea07d15b572a6772529e531913d94bbc0f67d9ea528b94ef58dc8c8884b60aad1473dcf627e67113e84dc4494c6d238b8832221e6527bcac2328336894c666b1b07925cc22dc12ef78c9847d369529b15a3e8da54817261368fa5b8d8569d4b913e7d2a5ef69036d260a4d427c7d2a677298d84eca66d4b4ad0da1dcfa56ca41dcada482d94cdb053c89b25a7713e7d7bc8e4aa505a976323dc369ef1902b94cda792a4126793b952a511b3b816ca653a449736ae443e560a97b9731b9d85906d3388f72ae4eb359284999d2d0b9928fa6d2d45ab949f0da29e365aa4a1b429cdab92249f96889729d622dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Clash (0xa100080c010200000000000000000000, 0x2124b87f2002000000000000000000000) :=
  check 7 6 13 0x12d89a1c7b29c424f64388bcb54a0eea9394b94a4a18a81ed0a50a9e4725089ca54a04f9ac7b21e2e99cb443c262b1103da34d64b86b2427b27e4a25a7b5cc1c13f13968fa569de212750f53dab52e0d625a6d8895d1ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Clash (0xa1000804010200000000000000000000, 0x2124b87fa002000000000000000000000) :=
  check 9 9 19 0xf643b766a10f298ac6c4d49ab74ad8da843e86eadcf293026c6e461ec3f94e06b44a0c7b5b84a62a6e9fd0f1b888456123c9ed42094c56123cccd266d08dca4934264a60825e531b22b090878a9b67a08742c6c0f3232969325094c6e2b11304fa45449a5c792855a0c199c540fa7b94c6c876e9dc0ad529960e10b0744488cac889292e60f219990710e4d4ef94cce120eb2d49444b7444bbd176093d0faf52b40a325368fa15b21969154b53513552982758881d67a5d2b5eb2905296cee889ea0d64496c948691f4f58a9491b54a832e65a56c5c0832dcb4773690a1119493c214a67f3e8f52155a878da7c2368509b1de66539365a05b88a2488ad48508591a9cda0a79196c7720cb5044c54b65ac4429e4627a9ac8d6a838f2853e85a9ddba21452c1d2522a83c2511096c2512c10224bb2921e7a0d242c8d07304349b65a224850be52a0c870beb53ec6d3e10f53c95152224a6120ee5d3ccf441e6a444c194a5629c7743a2f2d08929cda488f2dd49aa41093d9d4891099290a6d9e9090f548ca55a04393d1a56c2456ccc9aa7a9293d07726a1492ab50e8b87acf48d2b52d94c6e4622f5d11a8ba52ef1260f7373f8ee53ab44695a0ee9b94c94a4a5a0214d74b4194e5c95a92cb42b652f58b8929b426e4a8d08592942ad29d0f1b8a80f2a942cb48d043cb5528491b2506d42a4ab92b60e03cc1ca18aa275911b8aa5a0a726893549647992a4424ca18a8932864ab96e81e51a2a4ee235275903ba4c0da5b94a265a6908a9e48996bd582e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Clash (0x20081000804010200000000000000000000, 0x2324b87f2002000000000000000000000) :=
  check 9 8 15 0x12b0a13cab511087928878a9bb1b0dd0f6ad22a82a263ec12964ad4b2b51133850ab495c94f20a7a5c7d8215a50c94a705acf4dd305158f8dd88a1e366d0dd9595a4b9072b62248c44b062e2443cb051553844c7ca15a8c12464b907292e444835c1e5a9282db052329c5c444ad2c9721e5828aa9c889114494234ad4dae51822232b3495a5c87b96c14b1b29a0c256a51d4b642a5e4a4942b65a88844a1511909237799427b1b77a0cfa0b6c104295b2da5c1d258b81a63672cf449511214f7349f4dd5aa7c20f113065a0c13aa246921445d0a222429a5069f091cf4dd41e8220e2208f44a325b6090a873e81ef2395c9511454889260ea16d0f2b45e5ac153841827cb71b8fc948a88ac6e7a854456aa90089439272d3e94e5b41d824295a1825b22e41cf27b982214795698441d0a465079295a24c08fc55128c97cb687609f67620a48d4f0f082a9c7d499ee0793ea4d4a1052d91a936084f9266b2b4a14bc943588b95e464bc1c0735684292c9335c952e53c4656c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Clash (0x81000804011200000000000000000000, 0x202324b87f2002000000000000000000000) :=
  check 8 8 14 0x79478f541888a24418da9f35cb411544c7cdb093748a98223c77c5447b048994860a24ea6e83b9748510a125949a62a1a54a834f83be2b1148c1a6468508bcb5351e9174782fa02928c52352b048aa0e5293b47e521dc690892296d82429e488891c951f3dd367aa0d0e7d0fa10936a5cea4790a1eb0f10b15304dd2b88510af50779f4f241c5425a5b3685f21e5b3eb0416e3edd43a9c25323349150839a4db2923e7a10a7ac8c10b234191e9f08f91a2a10792a7a7ac8d1542a22873e80b71f439f5bab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Clash (0x81000804010200000000000000000000, 0x202324b87f2003000000000000000000000) :=
  check 9 9 18 0xdd46a9c3d4c2972d424aa1919ba6d0913b8d60ef2337506b7075538fa25c6085b4b943090a1418a7c44a146a9c891f4da7a81dd1f2c8da7d24625d2336a9cf61ba2228d20cdaa75bca43b94e48e420fe597a82866a113498a9826d3d56f170c213356bd6461071111144a3450ab62a11311285ba1f47a9e5820a76ec457216a5b1230c18f96cfa2855a2448f9f5ba4f3b85b0b92d985091f42d92e850929ba6098460a9eca1f51222a60c24895ac7c8b96a27b098f94e2242256b1f29d0611f8ac252f1136a1c08f3b9eb2308316e127aa5cea448a49a4b9022582f5a497241c5e5a14420cef2dc5c294ee3dc5ca943be229294a5ca443be2e892d90a5308497cee246754197246424b2d4bae54a610ef4049ea0ceab536810e8f91a151103490b3b3d4ef91ad45283dd0f250f53096a36c5436a94d222ef542a0cfa109779dc2964a84842c950977a5d5a9f04fa0c5b21c0ef233749f9d89ac8c3ca5c3cb750e91a48dd0ea43cd5721b44686d234ad9192e8fa46521eb15222c141c20e5a890f577a4b292e44b6522528d80896bd52540496ae62a4052307f91a1c9f8387abbc88ca4896094e2e0839dc853a929214db3d112456228b9175091f28489228a622e374292925311214a136a34446521430709f4b9129194d0ead8492b45c16d0e94c7c9484bca5223ac441d5ba4692ea11113be5211177a1c8d1ed178a91f285114a5ba1e5826d5381072ec24693a9133d1098f9ea8d3756ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Clash (0x81000804010020000000000000000000, 0x124b87f2002200000000000000000000) :=
  check 9 8 18 0xad2665ab040795ba4d8256c3c1429f2556a1272529d5a548849f4ad0174b69594b752d3d446d3e0733e9bb253d656a921e43c4b4b71b949eae5027cb7233d63717609fc1ce22425ca28494c94a756952088b752a969eb2b23687b95829711a6e81b652a749494c852e04fcde7e90cf4dd5a8971ec84c645ab74f51ba02d9acde770f23797e814b88d09739612773741ecfa6ea7d6a0794b9747d04d378fadd54c941f4b54483f9f54a1023a9743b9028d4b82064a971cab56ec451e037ca64a7b0fe0f2a106792c84de29c4dc414f2528eaf71dc940a5908ee4aa13d80f23b929bcee7a88486d539eb2972a5d5a04994cb60932d94e4725083929ea7b29c4a8733d8212772dc6c82a841dcb69510689369190e67b02b94e5b8dc8c39a251ab55b82965a4b60b2b081568294f323049d0c7bcecce6f28649a76bf368dd878949f56b2502055a469be4a494234ad92ca517998930e66f09f2794e24a53ca42361305399ec29ce6b7054a527bc967606f9dc44fa1ec7d5399cda12956c9505879194241b4fa469cb295acdc449024248fca43c903258284252a548fc1094a9523f9a95d254a94447794c94fa1298496a8bcd494c145a8ae7b88fadc7d15e460de6d4983ed2452a04e526c945261220b0944a551a1178d9450522e82c7c88a4b339682566b1103ec44d32546421ea992a5a8cc5dba5b15a96bd58303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Clash (0x81000804010000000000000000000000, 0x124b87f2002220000000000000000000) :=
  check 8 9 16 0xd69f12d9db1c3d83db1ce52a54e45c4b62f1b4fa14468112958da121298dc8dcab53fadc538a76e94a2fc2532b5380d75b84c151904260aa136839a9d232992a5d5a4944264a7b5b84250a5689f3d9133f0a742aa4a53742b456c1442afe4a0829b4f725048c153f2b848399b48d0b2ad2420f66d56c154e97096cad4ac788882c249488cadcc78b863a532d45c5bc161225ae553d0c08d99ca6568c84de2f3b96896c251782c444141b66647afcd6212526526b56917464ad10a3c8fa0f26b4bafc1e57e8cb1e76046a94a3350f60693692a5b0f6c73e86d2055a46ca4252a79fc165725608079229dd6ee52a44a55a2dc6e9fd8254c3c30460cccad4f84fc4411396c86664fdde87844c3dcaad1ba1079fb75528790f72b065243a5df693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Clash (0x281000804080400000000000000000000, 0x124b85d2010000000000000000000000) :=
  check 7 8 12 0x299e43ca04770798288f5f92a0f29553b041829b9a827d223c906bf13a255829b9284683cc8cf67f26c7e827e0a613d8674dc7e2ea322211a234f6ad20c23483368811e4c29b92840a22831fc09544a0e2626c44a5546691139ba464192a7b0d982a26089a4c1502222894aa362e0919b6a74d0f641c4c204235027936647050f246a554ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Clash (0x681000804080000000000000000000000, 0x124b85d2010400000000000000000000) :=
  check 9 9 17 0x4a47951a44b9081948f232d729d0956091b2364dc7d46494246cb3f860d2d465d4ec240899ea0596236893654612ac11d4d90ea894dad40a33c9b5221e52a4e848d464da44c12d4ea13acb26c3f49d9e936bb40a9c4e942608c2056cc54248aec205229d15a613c8245464e9dd7228c18536122ad5d89b519e4255766088f9dd46890274ce933bae41424ecd5ea8fb662e05966343499b49523e1fe46cb09b9284dc9646a309d9f84ea252a56aec4e8a32529d50b06120a39e9e43f93d4aa74d92e4ad0f5508a1255765c895609d40a59fd96794e865a749528576275b281538f512a91274122ad5d93a81051a5536c1196508915684dd2315af565a053a890894a8ee4a55a2267b0902249d91cf5ea8fb656a7b13a1864609b36aec09b91965229d3065212a9b0f65d9369113a126814d95b293c9720b960922a10d97aa741853a9b0f2449258f8894a9b2a309d488304c29b2b4f23d512236a16caee2e26c2531f26d26c10c12984a9ed1209533c7d36a3122246a34a982bb848519ec3f87f6c87b5da043d89b51a5413679658509967b26c915d9b24984893723519b54e01fe465f65a044db0426d825dc24305464d84092a36d5c5195af594825652a32ee12890174db1b0a338ca5ead95aa34126914e98209fc8d3b3d305721232c9729d3049da968fa8c9b8b891b2c8da8c23f4b5184de3e6d4db061208da449d7ab641426d49b054e27446b050911a23f090e6755083691b296088d6ca6d6a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Clash (0x281000804080000000000000000000000, 0x4124b85d2010400000000000000000000) :=
  check 9 8 19 0x22f1b0bb26e365d1252ee326ca742764a951199282762e929b430b05365aafc848496133d5d8672129b2ed820e5489b3310b5424963da2442636c105a9a5097292a4d25a8c82d507534ee36928369a48942582bb51a345184964660a8e121fa895a84d9370db2351a44c12d54e1460da7904d9b64644a8d226082ee4a6d5094c18cf23f52a0a1399b4136953c9432351982a70e55f8831fa8951ad4d2176ad284225465095b091261473d4a95aa70a1898609faa1519cab53d82fcb6c13645f8bf5a9b29b04896e125aa8ccb4f834a749126260c4c4dafc72892b95361ed7717056aec9d9e89d05d93a919e9a41969d9e89d729ecf207e9ec9b4ecf52aa714e17cd21540ff139e8ee2252a9d3d8569fca723c7e84e95a519e9ca7b5d93eb5408bb13144a8cc12b4071a5976934e99632d361ec4c4c192aeccb8993b0bb8b883929b44da77230bb8ba24177174949b3685b4fb05465304e9ed7607b33a6c1ecfecb0da32cf64daecf20f7254a88d829936793684d9e52b2351a9c5683daed3a44982176812252a45c41a7c1c5129d255093948c8729cd36c151ad51b291b223d764192611a4daecb54a917019cb2a10b59bab5766cc4c06d53aee7a4da545a872ad54248a8cf64b45f8102fd50aeca389c5c4854227ead5d9365189b06d51a0c51afe36b54251208ba2576a127c4488d4da5420536bf05c9dd2a05dc4cd25fcb40bb99c4cd2fd44844aec9b46cef46a8d8311 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Clash (0x81040804280000000000000000000000, 0x2124b85d2010000000000000000000000) :=
  check 7 6 12 0x1369502ae025d4e84d8fb12ab54e9a4056bbd3a5d29a4e5250a044a86920f2d508b556c440d32f949070d248cf6a350848ca3a7c5412b1f84c1cad091c263e499ec04dc54db3329ca4f2045cb67930a6c1de538b829ca49b7da8d828d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Clash (0x81000804280000000000000000000000, 0x2124f85d2010000000000000000000000) :=
  check 9 7 18 0xad3f43c844a0dfaa520e15a898883ed369d122ad3048949883bf5b3410b50a76c9b488bf447e4649a750e4648c80ce8399a2622fd899a42250613550c84364c3059192627f1913f91956ad1119fc142854a6ca22fd899ec7da0e1227b47e260933c9b244c8c123493667f1382a3488850c8c2750250c1ca5088cf4fd20936a703dc1d02b594892c14810daa53c8fd1147ead40f6815ab2c9344892c8cfb28c518609060a4889aa342465b113f4d214296c8c8894251ad65206b519268d44613070f216c794092d27441e22528f26112d3ca9cd21e48120c51a9d1a5aa6c14b133ed0614b1346896cc444e5251c1d1122294bf4d22ac8d067518db113f526898ba544990645c0baa1339820e6a74e897c5652811258494b8b893049ca4a65aa8ca129c8b96a53a04113092d54653a562a8d08d23814d1a693646b5191f121a6c5c3ca9d06a59982454e734cc8f14e07667468f63594aa31022d5121e4364d639a340444d32d3d69f173596a8951aac1b2a34696a0f2a75281b5469093598c5c2551b090d2095889a47551ad5120daa30a535a9cb57aa0e362943063e1cd423f5b2a72d424b2905aa9d0311348834984451a7ea9c88ad5b33d14a1293494252cb45060a90bf5118b90514655c456a8903651a44917509ec4151136a3c4ce2e931986ca3c2356a4994e732941429d4091e235b2449ed56ad899110222ab359a4a144922111449a411588a25566b2851aa30a34892a50855a8c4a88d22a1b5566951c44cb069a691aa1448489a42565a1e542891954a83019cda8d998810a333a3451a271144a4df6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Clash (0xa1000804080200000000000000000000, 0x2124b85d2210000000000000000000000) :=
  check 9 8 16 0x489c65a9ec6c0e32d8dc1cc13741b4d207134cb4778da1213396c6d09489ba60a7c137233c81b637234896ae513348982071304d32d29a9337512097cb4d26eccca750bbc1ae4220f3545c0d263998912e6428b9b4dd4f889d344be1222572dd0938a9826911206d4496a4329e2a608224da2258253cb53d25e224855cb74eb1b77c441fe5a12688a24a18a81a65b1b838936081ba6b44ca4359821ae37174f87ac6c284c1ac89130413c9f1ae2b492996a6904393e6a4fc24791362672327d226e89b0d64d9a49360ca5ca112692842845b9690a8720c0898dc8cd211b42556898890a6b06b3c81b5432932a9c979158984a5bb1309527ca294c56669377a3425289112b91e46d96853c3586b3d8ff298dcb4224d68d8b83b9fd331ac1ae2a253079983f9ae420fe6b8ba743bb0427529969ea266371fe6a0767f8bc6d3e2348313e652e44693a890c11e69a10e794e8896e834a44274dda7a46790ab4e9ba89969dc2872d8d8534dd8da24c135c45dea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Clash (0x81000804080200000000000000000000, 0x2324b85d2210000000000000000000000) :=
  check 9 9 18 0x1dd4a6121e13a7792817305296965f83c5c8fbbc20e6b0d2a12d51ae5222528fd44429505a5c1c20e66bf8b89305ccb5060d60d68d2fd26428359a49383cb44654afda5c5d3e030a250611f91a2433a9cf74b07e9ad125aaaddf13053a44b982a2207744cccb952896a9426c71349428d050ca505a7853c8d365fc945089b46c04294d20d28d4a4b99690a0469ecea7f50c1e2e11a35c948310a88c241c51a4e838a349d6cad40d6a59989d5ac840eec12d898ae4f5185065a852cc6661fa468ec3f4ee1057aa2496833f84e9a477106b902e53aa508d3fbd64683b642547aa260a4683649f232fd4a6135c5d3e112dd06d489060b73d4aa9c2d51253825b4f8b96a4347c47d6a84aaca78a9821ac42a9cb50b94ab04ab10a1133d8496add3ac44224793586b0953ccf42ae2250a243062221cab8f916120cb170953c9b2ab1eb352131130844b648a873449831f5a835c8c6c942dd03299c963596a919b47b53a340893da0c7aaad332187a8491e49da4a2488ae41dca7aac9f44906d93581e47a9b28d35c8c0ee1dd31449ae2eab30a95de29c1ea6d53a44c12d40f560a9d092d4da6ec4410e712846b1430726e1222e9b212a12454e12b295aa35cb1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Clash (0x81000804080000000000000000000000, 0x2124b85d2210200000000000000000000) :=
  check 8 9 13 0x8d4aad44853e252812349f729829308d09521d4211a953fad4468dd142e55a93a9b7d877a9c11743a048607935a34a703dca54e0d70946bbce69d0e52269d21c4c62e1067794a550221c103134694eef39ad5560fb91a048384ea0512b5082a9e46319069f0849cd3a20c6c91247d1a889cd6aef65c6c4680ee929aca649c8d3a20d6a23294a4c8313b2104eb0526bf7d85d196899269d034c8d3a1ba630c192a22937dc5d2a127290809ce468d246b52524a51a4a4252813ba4c50ad5ba049a35372960bedcb0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Clash (0x8100080c002000400000000000000000, 0x124b85d2090000000000000000000000) :=
  check 9 9 17 0x224950d6fb09b224c2d30ce1ba6725e26729ee6991950810f1599bec4db4cf71eea76ca1444d3e1cdf6256932840e6793b94295848829e48992b1112aa130819ce72912e4a926793e8176953999d095a825cf2224309e5a695c7cbb3d86b0f2698e2612d50b07095926223dc4ba4cf202f8bc89399254202fc1cd679020e6a4ac465a3c9ca89088d1cd9998895da85f646435889a24be4fc1cd90873c81ccce7125438a25261073892424da66d50c2444841e6b332ed426cbec8a0d68908950c25051053ca33250829c4294be898f90a20a6750c1c17707454dd84852cd445cb71569869a241de6384b75075083bda715374f76cc44c205b92a1c1cd267aa5c12b2d929267aa944a839a54be1ac5f4b9cb070c63586b83a24faa30e21132d6c888a247920a3648ac45052945e41511389841ace607f2319cf21e5ea7d1ee0d7131ea633ca9e920a70539e46b4baee664143e94e799198c2153e0e2d9082794b8ce438fb131f60ea492284152e79444f719cc22ecfaa302491546428f236444899c262a92c4505308a324a79414fad32c88bcb52542484ca43d5de898b5424f588a241ccc2a172819e5e829ca1dcf53c98c214d713017c5e67948613c888b94f7449cc228fad340ab411f3de22a12c9053c82f84905ba0b4cf751a246705f8f892a560e17c21e3e49ca512793e91328c791124646743d063c8a0cfc2267e7389826ad99d99c9f519adf61078f99c22506f75a843c4dc8cf2829ee6308c9b51535c4c3c88c9ac3599c7936a4d4ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Clash (0x81040804002000400000000000000000, 0x124b85da090000000000000000000000) :=
  check 8 7 15 0x851ba1ea44576699251e1132cad55b29101839461eb0129d0a0a38da0f2d4555a06951c94568494fb2325d470f1361f55a3d824a4f3094f3142869215471ba484ba4c4bab4858490926c84b4c4953a84a8c3d5a65dab652790f74297614c3691b929a40db253490b095190906e9ce127ba8c6129c478733daee22a125e1ea97226bb2d443c1d1e22afb1f4b54247a9260a6c5c7d8dbd4932eca5461de16a5f7aa264f5690907d4391347aec1ea89c5ca60d2593ea8c3bcf58d9ee89ad62289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Clash (0x81800804002000400000000000000000, 0x124f85da090000000000000000000000) :=
  check 9 8 15 0x12992a126ca7405697e2ad9226898fad41126cc4e222141728589c454e49839a246ca9d5a2e44251e429b40da872568615b2589913226ad5ac7c222b98992a3ca9e36970793e96a445f61b2fb47d251b21ce3e1126b02cab64b1f4b91e791252fa762625f1f10f1315a254f247d6acba58f512a8f1ea971114f87d42427ce237623293a8cb0c2710fb27b09abc44be8912b478f52f812aa54497df6d90c256812e59254bf153c80b25fab8ad949e64a0f33d0224b65f3c8898893f15849111412f98d0926a0d3418ab656b1f8da8c0a33494b414142b63f293c87710e89a149d049ab48fa2249a24be4fa8e2e1471f0a143917498519e63f43085044cbe9311358ad2140c27b2f92ea38fc6e1247c3bb2ca521c8f084c7c92970592562a47c934b94a018479a0c7cbe439648f0638fa7d12a33eb4c365a621246da6635683c911849b32b112494f3130b57ac6d4615b135380f26d51a272b14e5a86d419172d48aa55471b05b0f3252e91284b4d1ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Clash (0x81000804002000400000000000000000, 0x12cf85da090000000000000000000000) :=
  check 9 9 16 0xa75ac144e96b0f11383a22568d982b4c2d4f624d5a2b54e25624e470544d1ebb1b246c3ca2733838a72e5091e4d947839c6c2131f39c1c4d6220cf1b6c9ee84a3c33819ce71f44ca78d9eecb5a8449cc2d4e61cd0e2265b4b9133dc1c1118496d2689a3d761ec1acf73ca94398fb6cb7447c9324acb3cc1c388f712d849e6460cea1839b252a3c0bb1ae125a96d12222896ca5d4613333c7c03ea3cc6678dad489891cad1e0d3339ec9304099c6d49a3e0ebb0b61a693508fb0b538a13070fb8ac4512294129424b72d0bf1f24cf307364ce2472b0bb96c1c5d81c5766783a84d947a8e2e9507b836bddb2850d947843a14e6b58d84383988fcbcc694cce0e714b99606d30a128525da641c88c247d3d40de660fb337abec7db2c0e2538f9110389ae468ac6df61c41c53a5f25d6a65b654611f5ac1cd908dad51e56bdc21c2566689c1cf7389333dd1b44d5a9710796838c6e120d6951c4d23e9ea65846df65a9c491a54cb375b2a39581b25343a1401c652f52791e2d9ae3607ac54d71b34d1341e2234c0533493c9897cd71b6ca8e2e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Clash (0x81000804002400002000000000000000, 0x124b85d2090000400000000000000000) :=
  check 8 9 14 0x3f53ad30fd4ea2227512bb1fa089c447eb6492810da444839f492b91e52e2271101a7073392e493eae5761e489112fd091cac927d0ee10c2e4899a9ae366ebed46950ad91a2607d4aae4798d844bf444a74364b926a5da629c25dfa1bd122255b1306c9bd124a8d94bb4d760923c87ec5d2a892745c84f44846e2e7da253a7708d9de2e8703b9f5721e5b29751bbc224878b8fa1e40d3116c87944a8df60ef1f0d93692e3cab4184f2495ee5da8e4649517090b655a92a0e6109726e7644c443641b26b2fa24878b8693ea8da6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Clash (0x81000804002400000010000000000000, 0x124b85d2090000402000000000000000) :=
  check 8 7 14 0xbb09369976a9037a4c7d54b1c2269d25441d2abb8b86f031a6c833ec6c49906bb54844527130949e62ed36383ba74498c7126bb3789d3eaa4e2fd05d3e8899bc7d02e9f46f99926678788885ccae367d7b897a2612b073dd727d3bda68f0da0ee5d7e833cb5f62526704996d1e3bae4fa0671dd413e9e4893643e91f2ee0a0cf2b4951541e82fd8b841833a0d1e4502dc5e0e237072fc46d7f2b3380de4a4d3b831b4c670772366720e6af7479f55212349bd41852a89079274d624b1b8f92677126495a68da3dde3f44a42fc7ea9339f43e9117d8e2771053ba4c1f46107a4f358f73ba258ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Clash (0x81000804002400000000000000000000, 0x124b85d2090000402010000000000000) :=
  check 9 8 16 0x3f43f5b25ca5c102d97eaec2e47922576112611f430892984fab936642a310e077569e4b93652e2244bab57612ed33ec0874492e7d8f8975dc6d46ef0930932e92aa314efd0fb7aab4f22b4518f2fb448810897da8c226973c890bed12ad6cb1c448894acbb51867095c86664adeea33b85d05b839c434c872d92e7ba3c266d38382da1e5677a8e2224c3b83b9b29524ccea37daa43c9766c8790893c8d95dbf48f01de47253e9fa0e2dd1132ee2efd448795c8dd1138bbf5b2a34a87a9e4d90792e6426ca5c1848fc6cee4991f5c8611fa237173ba25b24943f4c63ba5c873ca8dde07a9743e82e99d260d67d4ba8e0e45dfa79024da6fd3c8f504a9e4ef0707d968f22271769bf5468909528c56947137eb658e05d8dd5c9fa63c1d26710dd5ca3c498499365a06b33a4c44b65fa019e0e7196a4df602fa25fa92a1c18c8325cce0f3252dc7cfaa354914388374fd40ca43b8919dd1eb91fad94b81f4d92e912fd5d8b90ee1ee8fc14fd5c9f4d9374fb01de3e88cce5a1ddfa1ddf624c4968288ae4fb21519131b2ad3ec898775cc6c224ad7e83d51e56d05254b93ad30979586ca5c364da9356aec47d2612e930772ea471f0778293a8912a3b92b2263eb93e84bc4c21db23bc6df6a37781de6697019d26715d92efd1ee8f2220a0c44778d99cbb7e87abdd1e3bc7a88d90cce418c71f1dd467d1761e48710edd224778ee835193afb54895a6669ca43eaa4224a905d43853c452667898899e450c95a6fd07d698889b4d90ee794387944814f2d6ca0a7a9e52ead0896e95a12679928949e41dc3f338c6a90ef053ea8d8f2f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Clash (0x481000804002080000000000000000000, 0x124b85d2090400400000000000000000) :=
  check 8 8 16 0x3f4d2569b28139c6c1ec1c4d23ea0329365020b947c8dee89ad405acd60f1b3de4647e2697035c1e26568fd06d40ab5426c8813650965b1c0486231f44cbf1b3be821d4a0a431b4b49d658691ea83c6d1f8b88fc6c918facb8483d53a44a571b1234ead5b2083c6cbb170be424ba175fa951124783592441cc2449d63644c20f172484347d6b1b3dcd211e4322447e4683985967d5ca8c2b4cb6388aab4693f53a22f1f0fd8ba75b205346ceead03b9ee2e1de7d45d5a0eead65a7432dde0638f8fd77a27413e87ebbd131fb1f8ba8d12d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Clash (0x48100080c002000000000000000000000, 0x124b85d2090480400000000000000000) :=
  check 7 8 13 0x92cb662a30da4c64acb089b2ca3a08f6fd05b3686d1ed0745dfa69038c1cfa2260e6675d9a6690cb4a60e4b8f6797ea04518d30a73692f137e81b646a765b647e996073839f511106fd94889c1cfd4bad4246a31ed0e0fa7acbc7b0a77a9d52e24a7b196d340ab47e840cc489ca465a9cf536491c24da07ea8e2e8497c44d4e19c9351a12126a7659b4d2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Clash (0x481800804002000000000000000000000, 0x124b85da090480400000000000000000) :=
  check 8 9 13 0xa724c126ad2cc4c1127d9780d25f3cc5456c94b512a4b62e5ad2e2607e9a5125692f43c7c426632b16b2365a8c12f2f498891124257297518f62548909d44972fd094955025c8142812abf5123ca3c12f2f3c9421112c9f4b544a8c45d422827d448b50fa9d1e502ad89aec4267a11e773487b125659fa694e8f50ee7aa5d5a1173bbf448d969d079479174eab50217449ab497113988d2fd12e51847aec1dd5a1ddfa97111a18798f92d12f1f89a8e827d04ecb5fa888456827d1fa6951c5c47851c7d961b497a5c23e5e4bd261e63ea3a1c2512090d0509659e4426229721211f84974fd449151ec970f64ba4677088d04ee893ea8d72d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Clash (0x481000804002000000000000000000000, 0x12cb85da090480400000000000000000) :=
  check 9 9 17 0x1069d33c6c1ec41e42ad23efd3653ad320e0aa89044bf5426c9a51e56820e692253a479847eb64a111347943113daec2e56a07d6596ab95181cd969d2ec5aa8d1250c7e91f1312d83a8d2e212a100fb233b914874bae40ee5fa8e12890ee1425ca3d760db091f5466c9d41e52e1e4897e843d97295a9b28197865ad424dfabb05ad2d962d4ee5f91ea3033b2d3a518770c2bb0a77e9469d5084ea9db26d21221ecb5a976071278ba309dd46893481b2a77ec6c27b1141c8f8dad40b93ebf4b58d9ee9727e41e4629cb544626bb07b9de462128dae4d95a8faa33d8cb1365cc9432d1251cac52c8f9971b5191f0b93ec6da70709728cfa16ab9225fa4c53a20e7d044a8d732d0fafd3a87e9e434d3a7eca489365032f1237b92e3648969853aecb58880ee7d69a5c65ad4755c85cad5467b90820e675ac6c0ce797eb4c47aec3083ba75126c84b573073aa8c1071b07d4eb4dfa4785cc1c4d4da8f2257609391a2a13aa1369dc889fa892fc1b49d968fd3c8fa388fd5c91307519a420d6a20e772e5a6123969fa3544cd3069c1cceb95d86b0fd2748a5aa241e4a18399c0d26b8d834972451f5a677236bf519ee2e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Clash (0x10081000804002080000000000000000000, 0x4124b85d2090400400000000000000000) :=
  check 9 8 17 0x1df150953d84a9edfa3695a12b349edb23ead45a81dd0eb51f50aa9053b650a4556a7289fad48989bdc2b63647c255128507a9f642ad039a54ee18d0a242d956bee661074087b9bd127103aa24b28589a5c2b410b17419eec608956c844fe422152a5fc1e660fb36ced9645cb529c45d120696ea0667070690aa34a24a647d2e225196e8890e6a983a144490710a8950ab4509121bc7da2552cb89b1c0a93bccdf6215ca08942d35ee2e43ed72124fa7aa241f4fd4483ea24a92d69a970ef9e9177a877c7cfa05f3b9967d549b3158d88506cc6cba1b5f606389a14fa8913d05f4481dcfb5735a5e27b098fbbc086a93e96af58d82988935c6d33113097dc54ab8174d68963c1cd21f6d907ac6d0a36842ab46d7d8fa8912d1adf63e87da247d549b2971ca07d449732d12f09396661f68963997070cb0c77dc25123ed72dd3aa8c464ea10a59465020756cab4cb0f57b9de0df331f4e511929c5e26851ea0ba85998fa84823e7d2ec84f744d5a970d223e7794d138b845e671f8484bc7cf523eef266dd212cb08fbbd21a0c4cfaa344832d126d0ea27e6ec4e2e1d4c21d4dd84a154206593cda0e28f224ba6f0873483b9372547c3d546691b4818a83ba3c8532d124b9f552d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Clash (0x10081000804002000002000000000000000, 0x4124b85d2090480400000000000000000) :=
  check 9 8 15 0x4b86f4a96a71090b1cd34286e8bf0921c1de638d67784bec215de7d51a243ec34cee7d4252e1f43ec7d8db75460499ead489a5c2d626bb0b590a8d2ab9212424236dd849f6ef3dd4608f8bbbd76a1073538898676ecad6a27f2b44d767b846e2b17518d311244d4244d2abb1a6112d3084c7cee10f090fb2f44c6e2aa377851c246ead44b576a172829dba7328c3d49e4386e9cd2a0fb8a974fd51a258e691ba3e87d29c6d5d9b24b8972121dc214eedd21c978da8c3682554f1b23e264b946bb10a042c2636dd5191e4bb4dde1bab542443844cb57651a85ca3744bab485095a54a384836486a3215f65aa258e751424b8fd16a3758e4b93f5dcac0faa790bed2a0a71f653a5c9ead636952fc1c52a5fb1e8611e4aad429dde8caed0629c2573d4a91eb50a74aa5c9f8449562e0fd53a54a12b5de15b29224b572aee260fa890bb50c5da681 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Clash (0x10081000804002000000010000000000000, 0x4124b85d2090480402000000000000000) :=
  check 9 8 17 0x113077cf52a496265b031e7a956c8ef5c9528707eaed0208f89aecb534c96a8dde28c5fccd2d728fd2272d10a36ccc429973f63a24089cb6667daec44dcad38b89512632d02a1146255f6699964fce52d6268963c1c26c65a556a1cb136988b96b133ec17e893aa149fb2d8edd05190a7d5c9024946c828cfb1b77cf52a0ef42a548f033a8cbe770d3929f69b549fa0b551ae4c712d8491311349b1cde0c74a9465d5a88f11ed31171acbea33eaa60e2d42ec42a8cba9508f5d9a616408f2d90e4ac6e7b1551bbc429461368508ac267aa32e832d265192b2b7eb1d121d440865b652ab539489b4c32c42c4cbf4485a9c495a768505acfe56cb4ab1dbb411de6384fcef2eaa4bb8a863b2c126671cd0a5d98e0e663ad5966d26a4fcc777c5451c1d0e28c8ab1c8aaa5ea04d9b50ad30dabb31c728a3112d331cbb77c540a37d9a735395521bd8f079693316a11e4292a51d05de63a240a72d67b1b77c55fa3bc1b2734aad4e509377b4c2766f112b54a9421bd0969824d4e43cfc28449a1e570965b1dbb2f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Clash (0x10081000804002000000000000000000000, 0x4124b85d2090480402010000000000000) :=
  check 9 10 17 0xee97083aee9a069c9469c1cf721a3c14677958909dcef69a26973e926a92b44b82d61277196519fa0b6bb8383bc6d2e7d5487d267075c9ba9501dcfb212552e12e611f630a12771f546146fb1f5528906eb652a568b50fa11f215aa5c5a85ac6dbaa306ea8df69515a1f63d5192e226975ab1d121f65ab2ca31f419cfa2d43b9f5469725a27ac76594725d4707549d45686595a730fa9704b9f51e7e9965692ab54484b93d5a9ba8f0dd63b2db208f2ead40bb34cf721c5417669974b6894793320ed31a6873dd134b9f5528120e4b82550ed977836a858e17669bbc5a869bbe2a5192e10b3f83a1d5205aa557222651c6d529705ac6dde7ac55fa06d4392e711f55a46c0ee7d5c82e4a31b518a169bbc0db0950b1ce56e8a905da25de3bd531541c63bd425422497a0aa4fa0714baa56a63bf423d420da8f1dc3e8ee970773ea12e51094b8eec744ab41f6361121133f34ce2970224dad3b1a8dde425ca12b65c258edd19884a847d96aa915a255fa0519f636fd54a5c1b58e909ca4fc34d0a3954665cb55256c1c109779caa314642b1d420852ca8d72dd12a11ebb5096a32d524ac31ce6bb11eb50f565aa4a344843984778773e8519dd6a8907d7eaa52e07121d764ba5465946a92b42a52612f0944b1e0e2131b03ea252e2122126d69d8d46ef089425465ab9450877a849f92595b2e12c76e8ccea32c42c55071362a62a4ae0e1968916ac70d947aa4da0ce699768f3ea1c2d5de8385ab2d1541d52f504b9f5524484fcfaa99991525d4e224951132150e909ea975abf407d449b5765a816a8936ca5ca137074548963ab416a67639de729a612a671fa23dde72a5cd33eb75032f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Clash (0x10000081000804002000010000000000000000, 0x104124b85d2090400400000000000000000) :=
  check 9 8 16 0x152930975a9527d0b544d2a5fb749d0939f87da4d7669849aecd363cbc2ed6a05b2fa745dad62e0de9d24d5224c499f45496add639a41b56a3e890bd53a10ef547d2e054a84f599a3e5563a7c1423d53e7312a90a5c91a26b545e361139ea55761eafb47cbb6388b98e6f285a67b1ea0ee7acccfa06d34c8c1dcfb1b8781caf51ead933c6d6a25f3312f8dbd5133652e11b41c96729b3172d42d5b2226ef45d4216aa99e9ca6d06d19ce5349f57669a3c1dd2a03b9cd3e7d3bc6c8737793ea7090ccc7aa0ccf174e8f513e4b8974784bcbc229ac87339f552256a94843d6564187a9cd3e8ba1c2872b8fa556a08f3ea2e9308995853bbd1741c6c45c97335d89d9b2275eb1520f3304f94d3a23e95338f71769bf4508266e597bd51f284e626293284738793e017d3e43bd4e71b5a83bdea6f1077a87724ca18ba75a645c44cbe0fb1572cbc495dea15d8d31077dbd47703cc965ea163ab4112fb90873538697793e1b273038845339ad3a4793e7d54844dba0a0b74cf2b39a556a16a890224fa9d35926a98787ac85a614edd0a721cbc4a9ec4ab64509f653849c1c891ed2a5534c41dfa1fa695081ed4e9b569e46e86ea7c8937841a7cfaa9041c867d20efd0449c626dd4aad58ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Clash (0x81000804002000010000000000000000, 0x100104124b85d2090400400000000000000000) :=
  check 8 9 17 0xd3509ec2fe4a2849b1c4da69a7c4a84bccd2334d3e2544fad4f614ea12d4db3d0872d829a5c29e2a7334d3e1a48b9f6d934cf69d0e54b834c3dee07b9ca6d509a42471936aa5760bb2a64a142a93662e1b2415a9ea5d08b8a745d42695d9a64b9520a6855a9b43bd120e2f51dd525d96a7d0891a6a93b9425a9b2dd8da3c1339fc5442b4d3a2fc38a748ba557607305f5d99cd32490a956387d97463b744fd8e71448274f6d309b3db1c9f8c91f04e9c5ea8fcbc8502ee3e5d978d32ec4296c6d2d50e18cc75f9a40a139cfe669f54c1c0d6a941877844bbdf653a749f8d94a94eb51219284fe4297a75f65aaa4e63642249348cd6a9878d90dd3487d39aa5ee023c9f2ec85527d6989b0b54492324d524ac1c1b5b224cf754897c85130f06b7d94e5ac658ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Clash (0x81000804002000000000000000000000, 0x104124b85d2090400410000000000000000) :=
  check 9 9 17 0x65cc5fa14eef32d5a790dd3f5466588bbf4ad15a7ea5c8daec6e9177e8f52b4fd3ca8dde06ec4e0e970e234dfaa316aad1fa10ead3f4f25ab2d8e8904a8fac79688dcc446e623e9c5fa16afd4249283f4718392e44cb4b625cee7d518b50895acc42ec240ee89519367d65aa43b9b23f48f3657665925374fd1f5460fb83cb47d90884a2444cd347869a4c7a9e4d956a5c256952251e224972269356aec1f6360db099883f4fa89212a16ea8dde07abed46897285186ca5d5a659e43c884a8cad368848f4551b5baa10558387e9f546212a1568792b47d09e3ba8cb565a258e1273f126bb0fac734c25cfa0938399d76fd072cc56a16a5d849ea0c799c1c46e3e7aa5cfaa30ba0dec734e0e20f2d1f512cb54cbc31dfa38823c7736d340d3639b62efd5182265aa33f411307518dd65869c5dfac7508c75a8fd053bf59638b1c8386d3f51e38aec25afb268faa34a87d2d425493839c405f41914da7e84d077929b47d9188b97c17cfa369fa950fa4b62e3ba5e8783a8c7e8953eb2d526903c97c23f1b1e9dd462244b8a77a8fb6c9967956889aec46cee1e512439f6a35086ea8dca5a84f5a66c9fa7906d3c83f54f3d509b272aec1a65a1b4dd8481c65b07375f63ea8d2a09a369fa7906ca5c9b3cab4b51fa32d365a83f4b7170d3093ec849dd4689639ec12d89a855a284e607d9560e07d2e9dd5a894b83f62e95036cb4a695af58d883c6dfa1c61265814cda694241c65a56bd4226c796b2df6196493ea25465a81dd2e2dc1c0f5918f54497c494da41dfa874248a20f2d1b5f60b67706d3ba0cd925d6a25c4b9dc693ea8c424fb1f4fd449060fb2307d93cbe8951b2d529f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Clash (0x8100080c200000000000000000000000, 0x124b85d2092000000000000000000000) :=
  check 9 9 16 0x1b4ba712541132d909ef0312a1732f2352e0bf8bc447d03f9748d8b8909e4fab94985fc5c172938bc8c7d3dc1c3bd12143052fe2e3ea4a1f482c5d7207f8ba241be2e53ae4a9053449170a9a096c44b650e05c94e971706d508e20a921c6341449bd265399e262548ba4ca725c254fe112bf4d84ee2717415266708ba24b93392b829ee06fd1114689112e17526791033c9727e9864a09b2e891c4cda7904aa4cf23dafc0c2951c46b3ca34256d92253b44cb60ea44cb57f111233188d1ec127132d85d5fa46792b824e265b33c1c3388706734a247b2da1e25a895fbf62e12d7ea243649e8d0d65f9ec3da4c2a42d9e48d228b911ad924e5e3d85c9526c9147b7ea1cfa48c25682b907d43aa448cf2489234cc46bd499b64c7070d94ad33a69411a4892365b117da8c19c2fc8e91a447e1029b1fd421ef111ef031ee24af7888969ef1126a44f51363fa86320a34886b1c51a3f0faf504ccc69797a84f20f250c8433c4c4cc244de7dc4e228703dafe220be797aa8d12283130873794f151135191a309f70711307f90a265b110874492e50bf5b2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Clash (0x81000804201000000000000000000000, 0x124b85da092000000000000000000000) :=
  check 8 9 15 0xcebf889ea871721b49d7da4c09d2bafd0620ca9bd47d4392644cbf4bc7aa1c438fe930b941a74de12a9321c1ea8724e428992a83077a26260ba4dc841d513130e2872fe22093439c443a0c895c9bc18d12255062530309531831c6d07114d88896c89b6483439f4cefd0d63c97e0f541a1c93368449acbf08388a0f3b06d3c97e0e2bf41c965a224872fc11b38a1e9a837e8930ce3f9120d25f224329fd261123891441cbd0f2d7d87f1b25f1b22dae42d97e950d934a6c04d338bef541848c5f839124d82f915b25b20e820674da0e5e873ea8c498519e4653f97e0369e5265f9c50e0c669cbc446660d6f591a5e137113d5a687097cace225e794da4c7f3781fd2b2d2460bea30de7f0da7996a4c9d7d80b6a331a54819a68b8674bcde5182eafc6731a6c17e220a4902455fc442eae41fa4583a8cb697a1cfac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Clash (0x81000804200004000000000000000000, 0x124b85da093000000000000000000000) :=
  check 9 8 15 0xd21fd125fcb41732d9597e7d0d2205b2a712e4388d25a46bec7d4988d09396b64b91b2126495ca227d3dc1c6c8f24484a64a3660e790c689468b90f20ff116c83cc957244cb4137253c9128d30817317928184913ab643a906b9226232d2522252688883c5d29445b28d7d83dcce3f98c3f83d99cd23cb640f65b3392e0f2671fc7b25e0eb93ea8c095a8cbf2d9ecfa097388fe450a33d9267d26d1a22f2d04da362e930fb518a7368a3146933e84963f170672d9f51b29414f2025cfa46cd5119283ea347b96a0b2b0fe2e89397825a8896cfe7d4687f03fa36669328e2f075cb040fea344841a8db21b244a8e525c844c4ca314683089518f6bf888a31114393651a243f90eb90d38b90e25d46d93089b097b046988ca42069b3490e10ed33084bcacf603d99cb66951b641ecb625c1a64b0782ae4fa28481ca4319033db654efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Clash (0x81000804200000000000000000000000, 0x124b85da093004000000000000000000) :=
  check 9 9 17 0x12505ccae4b13142f74141eb232fe2e1ee91888972fcf717e23536791114bae64aa303da84d922ab46c9721425c9fc7d244ae08389c445ca8cd2252a12e46c9722ec4d053dbf43585f9466910537a3536538f617494c142b4cea30f23eafd26c109d7e97e3f63217e7111392b041a60afd2b63e1078997e690ad5f9fb191054684199c0a66f3f9edfa56a2622105469ec1a67b07b44c4c9e82bf422682924793fab54223244c4c48d1a1068988895c4dfa7b6c81b321414da25def4d22441905449b28d08b9ed128c8d914f1904199c1fe6e7b8ba26262427b82bf44484dbdc2262e2367953c151a0f2449fcf6ad1ee414f72fd2e4a453bdc2751b9285309d378c725348f2bf4db0606810c12b62a07950a5c838d8891b2505fa5d88896a5c912247d0a78883d99c3d9fc934483da5c935cbf44a4f2222976c81e5a63d9fd12ad9088fcb52117244847cd2892e5fa0923cc855a60b4c2b64b0382823f2b4cd1a670a79127d81a673712624c1a4e23ea34ce2243c91260a34693fbec81a360e224cf253928790f26ca35f69751850bf4a311ac11fa25d4656853820cce69924f7112b5420e2226a13f8de8d60ca46089d0fe9325d4607d92a8e0a30411a5d318f6a3949e444c29e2690c44f603c98e5e3da5c3ed429356b64113609fd1a40c6cbf41ed4e519f7114bae4da25c7d034e0a7f46a24276560a190d3e52223136c813a4f3799c0d267379fc34cde0cf17419427b44bf44153a4b8f2c108d3c903285122072953ab502ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Clash (0xa1000a04000000000000000000000000, 0x124b85d2292000000000000000000000) :=
  check 9 9 17 0x5d9d9426577a5c22ec748902bf1110de31c855202a6666390a1c935f85f98d8e0935fa54969175fb1cf707093908349b49d09397a22894f87ac1d1112d888fa8963849683210893180dda4a248731c6db24982265a90b646d45622ef09721c89969336c93b0da38a1c968d96ea2622c75c889034afd2a365126725c978349d65a6ea4c31cc61073e98cc79986ea252620e5e871ea4988310e419266d9682497cfa6ea7d52a30174fe6cc841267144d12a34f824ca131ca44862ad9089364ba9f04fa252609f224c72d6ca8dde24b19090ca51138bd4790894f8794da840f707909461471189b658ead0c62053e12949a540fe2852a49ca4a9208ba9f09f498f64dafc4a5260be9354834a347f092ab4e24aa4d3ea38b8ad0f6a103da86264aa7c27d1a15a9788a8dde1728d03f3dafc9512d4cc3dc957e4aa6c25c7f2992a9f01ee2af54b89f4a80d27194cb51146a8d8ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Clash (0x80081000a04000000000000000000000000, 0x324b85d2292000000000000000000000) :=
  check 8 9 15 0xfd3040de790791d9fd727b03bdb244626829ecfe07b5095b1341495609529f0a0b058e41d2641841c6d3e12a9f222122694f888ced26c73dafc60832a324497e455489321c892fd8e468a90835fc44fd11a43b053e10763b641525f83a4cd6364222b93295a6d0835c8895fa5449856a4c6960889a257e41a7c3651a4a92648c56a7e7612d34a52485b2464892b6771f2f9073583c87d49a32c113e910be4a926895fb1cf613e89036913314948aa90c19a8532fe4a2629f09f46b042549d77ae427cfaa9969a4a1c442253e29b2d548b9082d84fd31a560e25a9998c224fead2a5ded98da8c142790798f926c73d8464fe81040a84f679569052fc9487b5fa0a43a048297e9f0f61ed7e3c90e21c49afd0592b1c06f91a34f295608444de51b05529b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Clash (0x81000a04000000000000000000000000, 0x800324b85d2292000000000000000000000) :=
  check 9 10 14 0x5ccb4fd0285731b3186b51bbc2350ec70479d57e043c6cb64dafd121d5b29f172305365f81ed5b290d2a37788f0f6692420da7ea457ea115a4d9035f8a30bf509b6320f68f34b053e17f110875087b3ca6cb963828d3e81847c0d7e41426e0ac7254f34909b7b888b049aa853e2842850e9b63c6441d2a0f69763ae4c254c9410327ca9488969ba9f88afd1e40c206bf3dd1e4aa7c17e714993ec760860994f513a24d8247aa5032542233354afc608d9090bd667074b854c1c153072fe66c149b1cd60d94ba547787eafd126ca7c7a897304b98a877cee2220ab92fe0ec7079254b94b92125282b053e2323c9729712a838d69363c94f61ec6c84ce4a6d60a7c4953e12a8760aa456823652465ee5f9b446a558230553034d9bc05fa54c6a390821d155fb04fd638226a360b1d1a0f2c1107609b2182c749a5c4392e4989325d8ebf28cd61ac47a06bf041d2a4490ea90ad4787f234d643bbcc6a3031aa51e569210833a8c6a951a7e3622409fa0a5e4248512d90934f8970bea363afc7798e102c78cb0425d2a1b2365474f778256764392512b0782a5c41d2e32a8d8eb93d84688cb04f60695fb048d92c0c3aa7c1127b309461e52556847e926912f92c6582c70ba25e4f4393e2466b3dc3de766f1ea871ee4950e5fa0711608c751aa5367d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Clash (0xa1000804000200000000000000000000, 0x124b87d2292000000000000000000000) :=
  check 9 11 18 0x1de532d0389b47d949e48ba2449446e6a8ac1cfa49492cad1720e25e5644a2f1196ae44b44bc457294823493292e62ec1096a46523c846e46448449d4ef2d6c9331124a84b4dd4498db243c6c224873183eb652e6ec45722341e52e4a9dc2e52e46c4582ef0d9908126655c9fe0e1074465241d1144afcd912b9292f12f21838484da6ecd622b99981b4ee17c16ce26b4492a3d92ebf3640832d9b69a4383e85b36cd62201fca71741cb5356cae6360b6711a4388713ba247d1254190e0fe513480ca53839fd2609aa26365b375b2b94e88d83fc6e5ab9297194452901fcad89ca4b941e5a0773f92b292e6371703fa34d2ef60a7c8d893949821dc349e43b8d2bf0791a4ee9b224267111e4d9a0a1c3b9b27aa7cfa30448e67074451b21c226661fd0e7d0792fd2a4b912107998fe3c9f4830fe89438951254b9c48949914252f5318ee419de49cbc3383eafc794a877488fe0d63b8f46d499a424a4a8886b18c5f16e36609070ee2dc6cc13685f98c2497cfa9f9682472b96c1c0b63fd1d0f1b0873b9272f12583a7dbaa909998e821f46ca1cdd1ba895c95a15a912257e46844c4d1907d21c1b4f63eae4b648c945c9220f6d92b5120bf449224b91a639985fa24d92a49f35c1c6c91227c2b626895f89f0e236a1c4ce421adba34a2572087a098c4490e9f54c465a2272d28e43cee91c94909330895f95b2d056d0642f594812a5796ae5b3073c9010da7b13e2321de7d8a914f6970ee44488ae4793d93e95069292a191783a27294665a88a3582c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Clash (0x281000804000200000000000000000000, 0x324b87d2292000000000000000000000) :=
  check 9 9 17 0x7e825b2b374c6bf449b31123209da7d7f298d8349dc1a4ee9f4e846dba4d98ebf3c81d4da8f23212e9f95a4c27c82cd4ad47ce28d26d8205b182974fcad1b5c882a7413b3547b040eb3509d2366ac17bc644d9e427d3a6e84fbde0ab930c941dc837e8f26c83cb043caa48936676224833481533b418ef2d3053e46854c4411e6754bf4d6222b9123638ee4f92ac13d89dcd45697f25135358fe1074394bd63604995cf2bf0949c51a47b0447ae452cd617e578d9dc35936c708d23d8252cbf3585f9726b8da7ca6236bf06d4788d8c972c108d3c84fab51247d72609b30517e11b19609b31130c5c0c73ca24c10797ea4a88a4cd63f43c97e9531c8f0b60d6a9224f75f83b9acf760a6c82a221ad7e0d67723d82933484db1c4a58e252c73ca320d6c749b051a18e891054b92a0834a9131f3387e9dd3ab900d69791ca492194d21264bcd572c13d81bab99d8da54841573257b86eae53a45c2e64b358d9ac13a655c92e7b9ed3e7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Clash (0x20081000804000200000000000000000000, 0x2324b87d2292000000000000000000000) :=
  check 8 9 16 0x365de9098e6305cc84b69f0bf449b263c442e47995a3e01ec879690cdd2d9272b4f89708dca52ead7791111109f388751e5729329cad8e54c9427e561b25c9532b88a0e17e950899daa412a899585faa6228f9a4958a9304b69f7e84988723cb64655a9f3bc8c9724983593e5b5492a6cc1c41d2a173074fc140935fd052a1412d95c19cb693548892a48c86d50505969a51f03fae4a93297e934fbf69624c2bc8cbf0fd0955fa4cf20f224d7efd4490e4689512a9321d825b63c5c495720d2b918248cfe931ee561ee795f87b0bb2b48c3c9b2ad225de126bf07f328970926b2747b49ae53e3645b0dd2da3c959a4444d98d86ec1c892da1c45d069f54860a1c1e5726c952448933488724d1a5b10725d3e319ad8e7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Clash (0x81000804000200000000000000000000, 0x202324b87d2292000000000000000000000) :=
  check 9 10 16 0x908877798c2347608fcd642b92d89a9dd2e1133b5fa7c5f92b5c8184ef191a425cee349291a57e52656c107e85136a5cee26a8321c1054a9dc874b984b6b94f83cab5de54c942448f11e35a34364fe8706915ad93f9ee464187908d1e652c1364b91725f9852a12a7907a994792ba0c6907aa0d12368f24a879319ad520fe359a4d907f5c9521fcee2a5ea07f348ecf546c8c23c388ef29254a9609126c96c1b44f2d9154b43bc95015ca0c0e2c1478ee3d92a4187e9d47b1dc14d1ec1948998d7311852b4484196d52bf4fc5c9487712ba096d72256c1088a5c9241ae4f615a8d0d94a91a6b0433c8776092325d72871064485ca5c8d20cd60ee9720c898f9edde09e9b22408a694a93679038a5489339334788f3496c0ce979a9b288895bdc9b242839339596c494b61258f96cd98391245a091f0ce833743be6697111268ba9b97a1d5212e5f09d5c821c9501202a93bd193d506468549ad7e6901c9d52e0c28702ec860a28a5d725f912771121526941b653e7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Clash (0x81000804000000000000000000000000, 0x124b87d2292200000000000000000000) :=
  check 9 9 17 0xa722608f54a7dfa5690f445820975fbf44bab4c70d654d7ec13e92b06f609528f2b41054bcad7209794c15827b05cbf49193ec195b1c9589f5691e0b73b4ac3b91e9f60afe4a01128f2fe77112d85c9fcf69f0114ce6b1edfa07d3cc64bf60b1e2e2b4358509ec6b36a5c790711ecb91e5fac703da7e2618e7b27e0a4ab054e2545fc3c2b5de0f656c85131525f896a855a25ea960ccd3e977da4c25db263889364444fa92aa41dd3a0933c92aa76385fc444457e4aa527d549a418e818292a3c9edfa2743dc34c449f37aa51e1429f036a84793da5c3c8919e4813d86cbdd3ec756888afc09f2d93b239480d69f15cda815fc943189d5f92a828f2611115f92a7b87ba34ce4149504abf63e4f0a94aa0a678b92e23412a8d0b69f94c140b68111e469b63227552f70309b502bf929bc20431aa57e0c6f726a036a7693359286788a52bf348f73d811b3cc8e52953dd19469f47b92a414f73d894a0b233dcf2a76085f9b31b0635fb1c4b81e64b2163ab4a917e45449a4643e2f294a93e0bf3ec3c12a93a59fc975488aa54102571ee861023e98e66bf63b05f69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Clash (0x601000804090000000000000000000000, 0x924b85d2000000000000000000000000) :=
  check 8 8 13 0x13913d9cc24424da3d536246ef49a9c1de79918795297223e4fa441fcf223512a513eb98b875c3c48bbd4e0db1f1129f1deeb84a8c2e51a1029111ab93d94a1467b23e9b3ac4989b4a9d65c8ee8d8b84d91f4964675cb43ad2a8d84abc0da7994a728b9121d72d0834a849bac9b449b412a6d49836c953625424dd64d9b5128d84b041d64488fa5536551d60e6a326c5b60c24da091a469207348d263660964182a37a857a6d22898680e6777a9231b08fa6cee4aabcc10524ae513b844a8ca705b8f94e9b36c251ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Clash (0x601000804080080000000000000000000, 0x924b85d2010000000000000000000000) :=
  check 9 8 16 0x45c0409b4a73f9285fa44d92e448c253a5380a7849b4739ed2d825b09d13b9fb64b657892b64c10b9224caaf8b820cb6c12be1212a5b539ec4e83ba45b2041c7cee2996d725f81b526651fc1ddb26096c3fc6c2449d2e4ee7a89d48d122748920cc27b8b848c46b04a65b02263e8360c6e122742fc2365d849dd2a20d1ac15aa8c6c824d1a0a67111ebf29db33f4891707a9c5b29d21a1b28147a44ad3d97211b969fa7520436522bf23709048c4e9a25aa388856abcfd1ead940c5d121722732944cb46ca9d2505d6c95a5c8fd04ec4e9a7ea226f2e451a0d1317528499728d294892fc44972fd21221271469722e54a20cbf44a8c44d1f3890653a2e2057eb560a2c1267b053904b629d2624d7e6d92836afd1611a912127b11f8ba1289578236399650928a4447e2e5f8849ecbf3aa856a16a5d11f5aca445d061dc9e9747b4a89308f9dc929546c2418cda3f5168960a6c08d53c8c893f82e6472522491c24235b2a74e891c94143233dc255ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Clash (0x6010008040c0000400000000000000000, 0x924b85d2010080000000000000000000) :=
  check 7 7 15 0xad0ad9889d29deb2903fa759675916590ee13d362b4848715784fc66594255a8b26cf62f8ad29d290a3ce492af2741c66a1253bcfcef2cc25d691051937319487106d38a740f6959ea8c9f8770771ec92958fa6e12c103d9469d036a8c9b94b046589d4092aaf988bb15ea326c28cda9d7a85da7436a8c9b136419763da561289075894bad2365bd53a4d946d9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Clash (0x601000804080800400000000000000000, 0x924b85d2050080000000000000000000) :=
  check 7 8 14 0x1b47920440a6c4255a1c5722b61e3c88bc3c848f25c96cfe16d0f77a2c3ca125c80f653209e41e4fe81658659b5360a55c9fc911b4eb45a743684dcc4ef3c84d88b1e61e6d0424799896cda75bbd22a313a274b213a5950a121366d041c8cda7596475c25224953109296dd623ecb424f64c6473d102ad06d3791691102a526cf2bb11b5d84ea44f224ccb2eca526c4ebd47940843e52eb1b47aa9516d9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Clash (0x601000804080000400000000000000000, 0x924b85d2050880000000000000000000) :=
  check 9 8 16 0x4e9373f304eb0ee0af86a3e773d92975a442bcc13d9d6b917223e79364c1272b93b83cc3536a515a3044da74bb4089106d48a7420536c137875a741064d96cda91304714582788b2ec9b4e923518a30de9e9b47b9c9d611b36a8448ceb3ba741b53a459d69b2b652912c8256469b08b2ecee2ed5a5188b4da440eebb2055aa50759be4622d3d26d220db5152ce42c8204f6bb5680e69d8fa0536244102a524576ad05299e3e5da6cde122ad304eb2769b45ca4f21d6af0cb91a74c111f3884a95d5e52a2d732523e7a845a749b15a7b28c277254ec8d220812b5765782055e6fa3cc4489667203dc7d3a2bd16711d60baaf458af255767714a102912957675ab4458246932547d0212c814aa6cf224c4a84092aa53d4febb038a952a7aa8c1466d09520d763d9d68198ce5120913ac7f499dc1fcf6758eb122655794a8b5c82967e020d4abb24542459b48da74a37acd5116cc5c1fcf6245361ed16038a45167b5784a9fc50a444aa257647c284713682268eef5195e7b23e9b0b94e92a28cda8b048c5cee4aaee620fe7b0a136a6c4aabc7a850a6e3e57a8c20dea8fa4a146891ed2abb91815f3138a24ad08b9b66277a52057ca68f3d2b627390254f3299f8274bb3ccfe472575892bac494ef75a74af26c0e29d26dd61c49b51a2c3b91208f3da4d421433d2254624a9324a37c7c834d9b41b5261dd7611677579120be5792424dd65d8f689518bb0ee368f71f2bc6f4da558309 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Clash (0x6010008040c0000002000000000000000, 0x924b85d2010080400000000000000000) :=
  check 7 7 13 0x2bd46891174955e425365da4409b60a3d3a6d0774d89b03b9b67b096083fb2d129511f3b8759968f9b5ea4240a38fc24ee2131f4da55821b41b6128f1093ba55425d08b488495d67750815e7741a84ba0af44cc509519d43654e5792a2842aa74ee0154e2cb3acbb4e92b314481ddb25382a9c5129d244a17a865bd41fc2da2d1b489641fc1d64519984711453a47828b2ceb7aa255a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Clash (0x601000804080800002000000000000000, 0x924b85d2050080400000000000000000) :=
  check 7 8 14 0x2ed3a49a043c840b654a5c8814a94251832c82790659b4f2123209e5032728cb94e9fc30491aecd94082953a60a0460a54de21a2d9968b098cf59651a74ff1f0659b4f20daa102da549d08191ab4822a9e5765c82da74082513ca54812943cae4f56081e53a51295b28f2260f2c12eca30fd45ae63e12989bac1d73f45a26c11162053a4a8955094abb08b5ca8e8e1250814792ac19fbac4aa8e46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Clash (0x601000804080000002000000000000000, 0x924b85d2050880400000000000000000) :=
  check 9 11 16 0x122244b67505ca8d120e2912e42252228d831f3c8deaf0f56c86f44889409729d11f434ee23dea1023325a7915e2be264a9de6f44a94122794e91f23ed9509723641fad93aa84af2549d0957e8614eae4ee0817ea440ef2d9d522a3122408816c8f24a88b255729d9e851c7c1027991a3caf019e5337364ae09d3ca046099e3e579bd3613a810de06d9ea75029101bd76814896423c274c2811028b9881768f40cf522529e55b2509b3692a2455a0774ecc4f5448519dc8b5c81469d284da4a9e4145ea4aa26a205d509464d9b4ad254245fa4ea6289052c8aa33b916b98f91f1fa113209eabb0bb9aa44daa11721128b8f9437aa75b22b4112ada49b25ca4437826e469d3c8f56c9b4449722253a95051a0c569468b4492a22444a2c4d8459c5b2609b4b9172954e9740fd2fc7d461168957889569d43f5123047eabd364a8890af4486f4dc9c1bdb2774e875a440c29d23e6249d22790af4ea255a81b2c5c23e6d608f2448369dc9b22546578659fc1cdd665a3c24cf29b060a6cde448e2954e860a8c9b23e1b5464597695094bbc9b09b419269eb04daa108f3c94236ab43ad7250912146c1458ad1969b126c112949a84da0b650b04b92252a9d2e848a8c3ad4660a840516096d4657cf411279578609b54249450b04eb09b92c8c8951cb42ecf236ab4eb09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Clash (0x601000804080000000000000000000000, 0x924b85d2010080402000000000000000) :=
  check 8 9 17 0xba9d2540519963690975ea48a2413aef4364289a5aeb1463d63e96a5286972c108fae44f4f2af2fc9b4a80de811e653313643acbab94e8408bf51824d7e4acfd366d11b13a0de9d9493f6ca6ca249c8c1faaf091cfcf24fd0f9488f6c9729d9e8a35f86f4dbad232509b5781d6792fe7a5d5185d0929e55e2fd464f4a817624a51759155e4dcb492891c7d466d488931261266d25523253042fd823bdd61cc9b36894a2451b049e5d4ec247e8424bac14a9021165d11681045b04ba44845a46cb2ed024f4e83ad5efd176459369d48ad44e892bac51824dd6533c9b522075b05265d996794a82db043685d9b48b3c9721239ec94fd75a44b53a8459b4075a4cf291368eb305fa116d91238fb2d3b3d0e22d438a75b260bd41b5224ea6d02a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Clash (0x401a00804080000000000000000000000, 0x2924b85d2000000000000000000000000) :=
  check 9 9 16 0x23446ab4b929c4e51ab10ee08b96ae509468f69d033a3477ad92f0ab98a34a6bb040a34b1102298d73b22916af0499e48d5787b21a98ce445819cb33722d26b932846d1c45cbc97bf4246b6a1116af4483f68f4109197866438653dd2c224a5a0a5eab3b85889698c9b9ac934489d84cbdeaa30e6424a749526049a255e2e54a5a894a24a5519748b8a5c5d4692c345292208ba1a451590ab6820cb8ad0c252a7509eaa309ccde2e94a4a8494e934684e62e53a4c1e6424e4f58ba8d630f27a1eccb4e91a0a13d94649a44b20e648a749328c2b54249996579ec246728d3c84e912af1825c95e44d1d1524c05ccb4af3cd341e54624d5e60ce68e8d09c9e5461034d57982b18b88d2444a91a489644787313af511eaf5594628cd621c35a3d96895a83c9729d2441e51a5883cc3d469302da74f639836b049d10e3da8ccaa13d54f2309d2b4912c85699e2e5882e89546a1ea3274ad1125c93aab8482e5fa650f2b12b48d08d4892a5c962a3538b9092a354e4e83f54e911729d329124727eab43d164a5391fa9c8812c56a84a244684b62e45425764e8bb5aab54222e7b28c1733f113173296a4312224d5a0ba892b4b515a8d4588909344a352b090b591ac55f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Clash (0x401800804080000000000000000000000, 0x2926b85d2000000000000000000000000) :=
  check 8 8 15 0x39a3446ad44b4f2294f50a5448f28d2e62e5a83ca948787a8c51827444a8cee7b43e2e030a0c7346a256aaf0894e849a751612a8d1165aa04b9024e828b879fa8b81cd028d5aa255e45c4eae4af29452d5e87a2c0ca7b43c5caac8b498849ecab12246a2c9557cf455846c24b55080da46a1e4555c252645822e833da7c20d1aab04f9d48a3da2d5e8951c4c3055e5289ca52a153846b049109fc94f245922931821e47b4589184abe7a09136cfc244f284c5410f45abcf2a5568a528cab0a38ba125aa3428cce236122ad169326228d1a4b4f62056a84a840918ba0d2a1270f3f4559ed16af44aec11246a2d09a1811b31a19b43384ea2c730e68fa1a256a9182251684d0c47c8fd0d130f01ad1e895ac8d5e234116849e484a262b430894984e86f44943313d509a1c3d76cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Clash (0x24401000804080000000000000000000000, 0x292cb85d2000000000000000000000000) :=
  check 8 8 15 0x113233fc5c27512b51254e94ed916215f39468c153a4a930a76c9268b84467ad95a846ad423eb52a8e68957aac15aa74e95e1b28f2b48d5ab2c21f2f278499664a2226593c65ab54e222d932c89196ad2756a26252a3511033a4d1a88ab62ebb06098d4e05940963395a9720fe49d46758de5042ed1b112c52f57c5c20ca357ad5120c15aa8ceb5fa5452c9c88393a24bf8b8af5a82e53a7f65a7c244b20a551a44f20919cbadb20a7499e4910a755b642452665853a4caf3c9b22ac53a35727b0913c9720afa3a3672eb0792e662c19e83d9d657ce41d68d49a44081489ed5e792955a0d955a04c15f82e54655c3c51afc93a7c2b682139a5a8cbb8b848a8c2e9e451aad2628f3975abc40b65128b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Clash (0x4401000804080000000000000000000000, 0x20292cb85d2000000000000000000000000) :=
  check 9 9 16 0x2d5760b98b9dcf52d415e792e682a50f24483b917415cb05471b0933c972589b22bc12283a49b2bb26c9dac62e1221628344d244f51ad95a8a72d4224a54e85b57a343649d3f95ecb0ad09b8b8cb539e6922d5126caed0212214b17051a3536a73cd241456a8922eb92c52b2310f4587a9fc3fabcbf0b69f0b9296825597e6c94b07f1ad5e4fcb42452abf9d8275b2488ab5cd645297251d5e9d90f418ba2c58ad636176d909d2bd9651ae4578d92bd761120f5244ef2d6c972a32ee3717028cee7aaeca24f5b2b591c1c4888f244f62e51a1e4d92e4de14a9d30448912af2ec2acb91ae8e3f9768d8b8d90e28907144a356a0ee2d55a912742764a0d6495366f57996539e45247aad636890779281c5ea9d2244da44f6122a72d4f546b65020f29b156173253796a469dc173253796a58abc0f29b9296acb4a879364b90792e98211a91568bb558c1274d9092a74aba09dc24b3b9c8c1448274af9a97db28d4087b4a848898ae5234ea345daac2366a9387f1b292a34c12c6468129c5c2b6460f29560a9c1c5b25c846a455a0b2814ec4967f41053ce4b9489b260a361e1730f0ab259731757a2d2620f3b48c2e83ca44ab2742370f3cae48a156af3d82be0e8d1dd2b170891d4eeb529c136af8da0e878891ea15e794896a24572750f2a5a0893afcaf0ab5784d5fc6cf607124a44245264d9e40e31b57b651a8b2c546eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Clash (0x80401000804080000000000000000000000, 0x4292cb85d2000000000000000000000000) :=
  check 9 10 16 0xaf0a528e1e28d0f57a343664a8088f1fcb54a93b09b3ccc4893644c67224b4b49c1c2d4ee448af1ee0e84a551abb27c52853a2caf41a4648e0e2027ad0c23647075d86307946a944065e46b04306821729d80a54528f64681ec8d389734b2ad5e1227b5f94f142bf05c9fe82af4a8a50b93f9dc244899c972af3d47e94ad94fc1d471b16a25e896c8b511a7e93a47c9345837bf48d4aa255e08d1131fa59fc49afc6094a24b4b8382e9fa4544abc0f2af2e69649c1ae82af1568d1ed1224c969ec49aad7e9503fa3422d7f27498b108b1ed0732ae50905c994329ec8da58174fd22995168957a7d464c411aafa588f55ce44688d5094ad912f7e8da4e89fcc430939445b24ea951a8926214b4b14a1e5233fa4848a4c9fc441ed227eabe72ad08d5794a5584b4a56caac3f622af2751216a910911e4f652c7c23502932248488d3c91237abd5a8b11a1828d2aca108d2c9e6720a5888fc3f9fa46abd12955dc4c15b39989b2122772bcd99282bd373915f253d4d9469620893da742751abb15a139262893f86f5d9ed1aaf1393693946b662624731364f515a449b3130fe3d848ab4ab0433c9256ca748a7720e15e914c6721826d4494e13af544c916ca352641c4492d4e9572f4942965a5c8569fd1a55abc2053a5386ca74a7468650ee8d016e728d48ab4fe5585592c26a879c47f44ca68d57a4c364ca46889558ab4ec3ca125c912930526b66d2765e46bd61e13a52d041e54e8d3f8a50ab448ab52cb448912fd09338a355ea34583b973251769289b57a34b10792e4f655845a34b157c4c2d44ec3cab9792f1732507f3dc1d42468294f26b0893fa355ea31fa41c2e60e8d3f4b18a85ca7433a8c83a3c8b1fcf653a4d2aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Clash (0x401000804080000000000000000000000, 0x84292cb85d2000000000000000000000000) :=
  check 8 8 16 0xb9057a44f5389728b2d424d3acb252588226632328cb94e92f04ecbdea8914628e5e80a943c81e6632f3688305d975365693b4324d12cb458bb05ca5546122955a847e8257aac17e912e4ea47c9f2bcab52a8d171b09d91b2e0e0f24998ca32e4284cb91926a70274ada3c6d0f0ad939b2f50a5969b257c1c2b5ea08f6c95a5798e3614ad91dcaf2e4f5839ec405ea6593b09d44bd4cb2bc4054a1dd3a5cb661e2ac80bd413a658797ed92be0f2fa184964e7f0f59d94e4ee820776caacaf156ad97c3d262748917220f2d3f5120449ed7e7724caf489d4365724891205d879dcaf3c81fab9309dc5ca2556a551a2dd721 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Clash (0x40100082c010000000000000000000000, 0x924b85d2080000000000000000000000) :=
  check 9 8 17 0x8d0759fcb6950a15aa3c1f51a0691f6567947a9c0f20b66d2127f4ac8d4e20c4256a0872b14731abd4e07581a9dd677c8d1e7b1138a982918212ad919831f23c48e3eef0ad9d90960bdd4675a1c172594a8793051a07989bac7b3e8790ef3f8551133be567d3c8f61de879f4db2321ec10792a92903fc8d0f9c9e4fa2341bce6909213c9f57307928079249433d89bacc1095c4e5e8fa1f23849153048a9828f47c256796083ea8d0991c3c1832337bad4e930699f424cdaa72c8d25c836ab61215b414262a15b290953695b0960829cd26d142494fa24a7d2b65247c8c0db094191e40b060611324e767f1419c95a7d2525cc960e9f12b7b84f9f44fa9c212878fab421cde2048710f094f9b446849c24a71f4ad36c3c15a6d0794694649c94fa2556aef91851889a1d5a7d087369a41f5de89ca444e5f098a834a54930af0f68d28c34a54939c840a355a7d1292a81b6725906d499e4fb250739483dc8d134aad60eab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Clash (0x401000824010000000000000000000000, 0x924b85da080000000000000000000000) :=
  check 9 8 17 0x29d0269053a3e6f4dc0c3e86d256339bc7d49bbc09592c1c958958f91f3dc0c23e9b819094a8eb43a9e4603eae52b2523e91bbceb4252622a44cac4251225434a9c569f41f64a4963e94c26470304ac8e4a56856c8c56a24fa84bbd3e7f0b98380d32f9f62af7052e9e7f3ec8c1e5253e87749ceb84a4c25684c443dd0e49ab4fa1b4888f743926ad1113682fa4d5b09448934341a677a79f646ab77a060615c8da69c8c24d1311396c451208196cda8956c244488983877c55070ca893f9112570722647c8cc220f250c6891643480c4cb1144c24da7d4f94ea3092a6c21a9b75a9d024348d4a8f707aa9dd649491a9e1a813bcf611e46c94494f281095c462a2470f21a3ec860e950869a6461723c97c1ee468aa3c40a24953ea12ef55823f0391c2507041d727592c341ad121bd111730711340cca69a24fe07f44c4461519f53eaf09a15a897a81e4da55009a93869de799ca526992821a8f81926810813fa7c9553836a2456bbc20cda5688889c9b6072d24cef44a7c12389cad0396891b4c207234f87543cde8936a5612c112a3ac1b4fa758eb60a13034d84092ac14254e1ea8d1f50d578690da1129b60a1208d53a055f0321208f8ff2581c8c37bdceb4d8f718284c8d4e953d8276637b9d6182f73ad4e47a54a307b9f43dcc6894254650bbd0e1a53908f8d86787846c1c89579ee4948990a1a950837b834c8c47a255e2127d08d57c8c3e8da8951bbd56b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Clash (0x40100080c010200000000000000000000, 0x924b85f2080000000000000000000000) :=
  check 9 8 15 0x1072721dd5a00ee7ba4bdcc2499642bd26439e64a7d07d95a3e21c2b51b2520def09048ab50723e760faad23f171173288f9f55b3b08b90d1e48dde87cad0e0b92da1257c8c212879589748c4423c7d3a90ea54f852ce51107d9290929d2e8a88d60cf409f36d4cd70704d1b4f225e3055e798b8509b48d8489105cc8e4a793054e051294f221c9f36c94fb2b4990708321e46499f413f2b36896ab4934ba2b0955c4c2bc8f9d9250b9538faef0a746abc3d55f173d891c24918779b54e52a2f11052abe760f28f3bcaf1ec57ced0991c9406d34a9d173c91ac149820d72752441ec832e65a56c5c2448336c24226659c9f53f03015b1f2be128d5590e0d27d2b53e122919ec93057a44f6172af499f42951a8082bd227b5cc5e0e1f42b51b2312b97a1c1f51aab1063ea7dee24b2307d91a1c097539e47714a7d95a4c0ee9384891a1caf0da933eaadded3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Clash (0x401000804010280000000000000000000, 0x924b85fa080000000000000000000000) :=
  check 9 8 16 0x9188972890b988982750889d46b448d20d6655ca940819a65b2341cc248830ae4695280c11ec44d27aa241a51e2e42ad7327122d346e227505b22492608c25ca962e1dd6b0d0534181dca65948820c9253528195131334c08324ce4a6a58b8969d420e06014e569725c4d262272d0be45e568d9162209ec46272d24d8289849095a9b43a81266d3f8ea309254a04996c8c6d18222e5f2068b82f96d264536a2612ad0ad444ea07ba891d2377852abc9ca4c36c462e246ef2e41b442656899ad1215e6b52836a4cf7118181a68e11e488da89456233704f448c236a9414b1783a07238d8172a58b9942124b329ea92c0c454961a54a2271129469329117ac6d061079ac6d032367a8694391f2310707a6d34c456a2571503495f259ac1c89057c1c8988c4c1a4da23c23d0e692bcc323558919dc930a53682acee95d262269095c4e4709109258f624d5a55a25a67d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Clash (0x401000804010200000000000000000000, 0x924b85fa080080000000000000000000) :=
  check 9 9 16 0x4462e890f2b910f918184f2875285cc1c24692245732310e10f0f30a95118b81571148cea695ac6c2adee91896c7e2ed30915298223e9b244893e88f1fd1f5691f21ea71fcda7584dc8ca705a94a69919fc2e64a12241c96462447d0912690723579dcf624a9729c53b048b8fb0f0a58b8919e4fa849fc3d80d645a3cacf5848879ac7b9284bc244961e6b1ed727749c0c42429513156982126b97bd539046d1e72af7584251b1128483143270f584bac44d2188b4c0d25ba4a721253ba22d33dc44a4aaf3e82bcfa8d1729753c8c495421831105b889b64e5784688d57ce4c12b452bd5d607f88ab477088a44fa893ada7173d824a4a583238fd2c3de461ee7d25e29cb72b88b4c2b52f7abad0e1b4970444be6d848fa8911153c0cd3091b4cee578ad1e43ea126d539ec0a144c26ae8a83ca9e1e2244951a494fa792c91708984a5d2343cda036c26234749606454890774488d8a95b090a5929f48a92ea769cac2342bd22369733913d04ba24d66d9cc24922444de5e1f5a717122a704b9b65f0956bad26434868797aa73172e4164439b6220ee43ab539494f21dc30c4525579ee7d11212e34913497b88d2255eb50ad8f88f25d261261e55a88a2449a5c2226b44844512934b90e6d848791ed5f13091bdd0e2226d449235c844c44498931b5128d0469862249ab6120ad9197c4adee8712b2b52591a4c223132f843c4cda3ca24fad3246a388f579390db092b44255a7d49bad56ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Clash (0x401000805010000000000000000000000, 0x924b85f2080200000000000000000000) :=
  check 9 8 16 0x36a94952889514e0a273379b44252ab52bcf60539a4db252d51f8b85fa540de8329cd2295091098da54a72d9b4af07736ad53e2941a54a46ca43698e790349b4c73c91a1061dcd26d234369e54a6f0639ee731717e05b379b41dcdac725caf468d21241069b2fc926d44c2413e369ecd24a5024a89c9b4268da690daa53d4f284a9d2703037c0e124255a52881a54a55f88f11295578869a440c813db1c1ed8f17091c24f69511796a1d4e0b50f6a703dc0e529595a1b232124355e7aa07174d80c789906699cc5c112af4a81be568d63c2419e1e0da56c0d0d4081eb2d229e4811b58e4252aa749bac63852c35ee14a97779d607952ce44d8419b53e43834a7c4f84f4f7238fc0d0737ca64a063a945287f4d8eb49a030d34ce62e0814f90e499a4638a536903291178188fc0d2679538c708336a7cad09724e062b416c97bbe56107038d9366d4fa2412536a6e061ac92a4cad63a34257237584fbbc92c8e3e0f66f08da24da9f45e0622447c926d0feeb49a5612d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Clash (0x401000804014000000000000000000000, 0x924b85f3080200000000000000000000) :=
  check 8 7 15 0x1e62e8110ebf3bc0ce5949a9c0a1299b40ff2d36c24a7052a1b25478488f325424848f27b369bc0f6529b4894f83d9b54e938181dea73dc0dd64248944c29dea1271384bbd0d55a5c91848ce440d4e7924697c24f60e68d25c0e68d3e846bdc88c7c1b5ef2584c8c3acfa149468754b96c43a86131355b1c06f8184d9b53e1d68d6391259103538ee1b536449e4fa0819b4fe3a8818b9243ea240b66f81853a05364b9e54a0d60f22c9342c9dcf7251023b80f26d81c951737a6cbf03c9b60611b31d2426e3e798ba9c165de1f42526f2c9b43dbbd0792824a9b8fd262e0e63bd2e919d65953a4d2227c9324425703206c73ae5a9702465b234b97e29c55a5dde12e750fe894f817e46ab07755a5c9f2458f49044c4e561134fa5c8f81ee5a4993f4992c8e0613e3d95675a5d8e24447d5697a5c157294492293779b612d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Clash (0x401000804010000000000000000000000, 0x924b85f3084200000000000000000000) :=
  check 9 9 18 0x9294e1f4849ee6f1fd6a091409f55e24a244b53e906af4fa2e09592543090dea709ec94247099494a53cacde05936c94a74253e246a719d0977b1c244fa0ab254253e1548d1958eaf49c0c24aef918ef12a1de5b53cae2621a81117868fa9f09f3ea2e07d4093e5b89bbd5e1ea86c6c8692b2252a0e64bcad3f135a8234eef763aac23f0d7b84d12e8d09f13b90a255e7d77881a46f70469dc7d26cbf9f827def3f81cec40e7b1309fcf6072907d81ae64a2269f26c3bd1208986a043bd129f3fabc1f4ee435128d83bd728f9f48d4355e4e57e4da44c78b88aa3440ddf3522609f92a5e0640d8e0ee97779b612d3006d4f9de3689c940fa810b93ea7e42af12513eaf3d4e646c7aa5c8693eaf3de460af4f92b2b89ad44692e1dd2ac75589cc5c2856a4b9269522e398b9173174996ac77589782aceeb992c347d1114082360281122959c8955cc5c1730d4885cc95264b845e0339023522af1f4979aae69a09386c95170935c9f642c769c1c1eb0910d88ad41bcb546869868fb2511a8107f57c5c3ea7c254fe1a4f62fd4a154254d2a5226222764a4952365620437954299e4f7230faa50d202aa5656732be461fd4b1163a4e060b94a8f240934424c21eb0f86853c8dde8d0f208ac8e1f1740895a041a50f2dc8c12e632d90f11590c5e4711778839a4b911587c5c21e7546c2434820e4391985727d4aabc3d6528491207d84bdc1eaef46a1a97044c5d021020ea773ea25de4aa12af91846a5c1f52a18c6b40abe26b55583d54f2316a7a841a355f1703dafd225096a0faab57a544e62e1571715eb54a91705cc5cf29363c1dd68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Clash (0x401800824000000000000000000000000, 0x924b85d2090000000000000000000000) :=
  check 9 9 16 0x81909fa2558e791125c87ea24b96984acc4813d47aab4b93ca5c13a79369720ee4f816d3b2357a04f60d39da468104ec84469e656f71ac28e4612335cbe4287869bdd1ab94b87308a9ac9f939ee970918f28d3b92e4fabc408692b62a18c7991b4c28f439384be2af795a1e13e4309227e226b91a8d12034cb28d2f8889dd731503bae4ba23f155780b3438ac9c24e5f2c93f1f43c16ceb2b51a24102fd23d1227c955c80d349cee4287964c718e87a34f297a09f4879ee11a6d6387d0fa3f53a7b5781273b48cfb3918e87ca52e4ad0f21e11f9da74a649d0f3bcc4ad15e4b84a4fa8d07d368ee4a9a5462547d24c1a65f3ea358f233c8af31c37cacad50c9434c4483ca24eea32bc97a181a6a3274be1126d28d2f438f8c70874e893509b41755e4e91f44449cee9351a2407334e3e49ab83eae4795198e2541f54636a24ea979587b8f74b9b4568569752e09308a971ca2289254dad30ad0ba93938952b49a836a3e1b5265fa1a25a624c5c9424392715056c55113e88f49a240da934484f62a47d724a974fa22a8956a5e56a30934a89350b1e5f09020d1a5f34846b1c274d2af9183f487394b88313a6906334a3413b27398734b856c243f53a849a48d5188f0953488fa0d02fd57d0c9a9278889723d022b81dc6d88a8cd2102af18d1a7d4481232d9dd1a4797c7b8f73b91f0f73b9f52a388f746a5c4a84aabd1a08d479dcfd3ea2572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Clash (0x401800804004000000000000000000000, 0x924b85f2090000000000000000000000) :=
  check 9 9 19 0x1d60cd2e479dc12ed325eeb3bc247b12e07d978f6976991791845d6dd6f50eb8492e0eb43a8c28e4675a3c34e5e3da46977a9d40a6a34397608faeca72f4b875a8c48d29978f6971d62532f698f651a2deaa503bc8e1e0eea51cd135d85298da617c97295460ee971eca53d58e1ee973ac1f58e7587d5187d3d5a7230973acee7a974b2227590d3458a553bd61a8d1ea1eaeb4693e498286d38aa2c234f675aec7b8f545ad48a84bcee7d3d5d69ca74b214a8b09322cdabb02965ea736b4c247253e94e7aa7652048e875920c7c1ee7b14eeb4e8a70f68b2349d69bd4f281079528931eaa30eb209ea52aee2e1cc930a592c4ca307aa8e7228cf2eb4587b0c73692f8ac4c45e5a97bae12a10f70f746a8c116612e90210261274f61114b9ee3c9a65d96a5911e814696c408a38b96a1cc51e9ea325c3dd1ab591850e4e91d1c3f53a5da05d63dc2ee221e64e0c3111e63e40d052309f234a63d94717699dc5184925e8b1b62e933e84b9e4759235192e485a60ba790f28fb4c97a09f43c84be8f210f3416985064286c9dd68b1d647d464457717047bac8d40ad5ea00ea31909fb412b8f68b0de3b8378ee633c83b9ed16bb11e4987b3b8771ed16a3528444ee499f41dd6a750f24bd2e39946479268d22e25d26979420b69705f25cc2a311ab588c4c44e5e49bac08fa1d1e5a01e51b491b68675d1cee97851e87274bceb7a9171463b91f2b3ad260ea4688d8b96c9e84fa5cea6d88b4e1289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Clash (0x401800804100200000000000000000000, 0x924b85f2094000000000000000000000) :=
  check 8 9 13 0x21d4a3dcac2e84e48b0d3f52a0eb2d529dc1a54a3a821c8a933c8309a4444c67e9dc8769888c344461a5d3f55e8914144513090891dd2a3ac0d32f1ea24ea24c7b1dc6952a2c758759d6269188725d112bc91a2a89845abc9c9fa9375cf4a627c1a53e579ec4263e88a5c116534792ea595834a95091ec1e54a4462e3dc8c91911116613d92ed312345e8e45d761239ecbcfd1a526eb3b81d7091e4ba0bb3b925272f1a4149228c28b34bf422cd21d4a522c9311449f42467727d2e8a8af1a5d6088cacfa1117ba5ceb3b9752a4443e87745845c4ceb579a512b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Clash (0x401800804000200000000000000000000, 0x924b85f2194000000000000000000000) :=
  check 9 9 19 0x1fb2b42449893114ee6903ac8a873b9063d8439b449509369d67734a74456121232d97cfa06b0d67d49a5c872be5611f2f92e7123c24dd64b9f447caf989d649c24a61d70948c24d0969a472f7aa3490a82226c745a2e1165d949170972bda72b1ddfa2351f4a4691212555e43cac639de4aa51d691834e123e9152622c309f475c255e1e487c25237a9311f412e593e817da72743d2b4c4eb84a4c4c52aaf10f8496a2be46f546824e1f2b0ba425265ac4ceb084cc6269589375c5c6988f2fa1e2bc9d5a8fb233488f21a8bb4cf72ed1348c7b9171f4ba21c9f38c7c0fb093a82e9f6460b591d1c0c75ba4aedd67703b924fa1748f9ee8b08f249f5a675bd41f4899a7179392e1742346d2292a710234966d2f91f2706d23cbe0d631a5e56d32eceb84a4e5e2d43b8b67d034e3f498b83d274eb458af5a84fc7caf259a40793ea2e3e1f51757974029cb48b8b9a66d34893cbc4ada64bdd71725f1f3ea4c0f263a495e0ee698b92a0f6af45d2f24c4e9a516a57e87504ba3443cee479f6b68ac2413e579ac8613921c9c23e773491a4fabe2e7b87b98c57a356b231173483ea7d168f96a48d5e2342d8754f87d09f2d9b4b5348369278b96c712d51b5b84c4c294c20b62fa2d1523e9585989a5e613e89cc8c46c543686391a268f8256633f6c7498a9f424d16a58b83a8969a4c27d0ea38811f2b8a96caf30a344f84fa5a7d348ea16c6924d1a6d84b4e2289023cd323246eb3b834a3c3d824cbe691ee464c469759dc4693a06d2198421c772ea74d2898b9ea08f3693a6908bbd4892e8d2eb4ad1613a7b09d3ba240d288d1cbb24d13130bb4688d2272f494ba45d2f49bae12a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Clash (0x401800804000000000000000000000000, 0x924b85f2094200000000000000000000) :=
  check 9 11 17 0xf702dc8c9295294212493e8495291ab904fc85253ea2e09f96d131f89abcc70da63890a054d4553fa184a954af12ab92842bd092da2626bb117468a5235722941172dcee428b1cc22e8127cfa84abd12d30f20933cb1d4a5c9154b824e829722eaf02a9a53ab544845d4a7924a5a92f8b9dd1316a16ab9898b52be2e8975834a74274d2a522e7702ea4d4a7908b3eae4294f20a3c4e834306f89a3e1bd272f458126af2a8774ed2457916b909d34a962e8969857a24972741dca74e92a1cd422548b2957206190d051744d0c13b430a14ea0e4eeb1254e808b9fc94d29d25caf408539f5721428b0b6971164e942bb2be563ac285164eaec14b3f45abd131307d44972528959283c9728b0813784a93e8b1cc9d3495e89496262e41731f4589da7d5e2da262ed33dbf40c2af4696a11abb14a0a5899264946abcb59583e96c91cac409dc3e92395869d1ceb84a34f22472b06d3baed424242e54f230975c9124f91a22484a5e26b508b96a572193f89abc12e8d5c94d11b0945d125a88922e6d49828e6d37a2e5b89aec2954e102af0fa8b0f5294de1ef3b4bcfb210af22cb69789736c251205544a5721116a742572d3888b911622d025aa2436a4c53834a844aae40d26d8b916895d96a57c4c112bb2d65e22649aecaf8bbac52888d05125c80f35ba0c86760f293049a268311979470694a94a10341449bcaf89b4dfa8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Clash (0x40100080c000100000000000000000000, 0x92cb85d2090000000000000000000000) :=
  check 8 8 17 0x36a04790a5a9a5e37a4c8d0f29cc5c2fe268b116116a50a79892f529e406d9ecae728a9078b917539a44bd4a8ab6452883a2ca7348f26c9c6262533122649a94899078b94e6975bf4424ee0db0f498849cd1a4a414e1f1725a46c26460f25d06949897c55166d212459254261f2b0499b516bf049cad168bc1e26a31d61b53e05789a944249eeb1bd0e1640be6751c5d0946820ebf75d4ca30a59582e9e5398b8444c26d236131345ab424c234812fc4cf798824d0246cc60e1266d09398c4c1270f3695b238481b5272311a0ea932048d25e4fcacdb133dd4ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Clash (0x40100180c000000000000000000000000, 0x92cb85d2090100000000000000000000) :=
  check 6 7 13 0x7738c44693d41b4d27a9eecb009334a2cce2569799e2a4bc4dfa22e695191525c2354e1052f133dd969512591822d4e14e811a4794ac4dfa22c0f28b4ac4d46a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Clash (0x40100080c000000010000000000000000, 0x92cb95d2090100000000000000000000) :=
  check 8 9 15 0x16b2304984fca55e34a54fa3684f9b41a52a15f134f9f56a02f9cc9734cfa4902f899a68b2460ce6b89ad51a047cfa952191f3c83ec95ee202f757c8c4e4fa38857c5c8b4692ad33dc1c13f1315eeb3e834d5e7d8b88bb4c53893126af83c4c8bbacd244c92a2f0709397bac759ecf241c15f079cc4c444af8988bc7e0ed35290722e83bac07d839ad5e47c57c1ceb34c4d6afd0af07babe0e7b226973e8339b447e26879e54e12314f133ea5c89819cf2fd379261235790c2532321a5cfb074a9131070f07b31bdc20e7320e3e7babc48d1383a5487087ca6460fb2989a5d6acb1361965f3aca53d51a4f84f9cc7aa2c1ee22839962fcfa610eb1971348d1a3d53eb52c833c943f63e8b069a6c2da2c9f8f9ea6d0cb87a4607d33a349f89ad65244c538d37aa2c47e2e1d6f5539969b14a0becb539ea45a34f2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Clash (0x40100080c000000000000000000000000, 0x92cb95d2090100010000000000000000) :=
  check 9 12 17 0x2726f0da3de722bc8bc8c9383a8c0927d8385396cdacb22e3ac899a7073786f29d2612707518f615f0729d96fd057c1d25425461b436897879ee83c959606f29cce519cc29e3e87b2dfa750af8b845e3ed344c57a4d160af4a9cc7a95ed312e933e8af0af8bc8cf648c3ea5c1ad2e3da3e57cac47da6f5057c5da68984b9f517918af49c1d4621b3111f8390720f1f17c2525d498e635c3d2e7d23e4be1e7ba9d968d1a60de3ecbd2e0572e94c12b41939f52602ba4d2a7d46857a349522cf622e930909c5265792b070a0a72932bce201f46f2b9c5264b91657ce60f1315e2be268f894c7c1c526af83b4dfa0fa9549441ca60af839c62e1266912e438be8d3ec8c8f8309163ec7c3e8359852a49abe0ed3045c3c7d498d20fb2957824cfb0f126af83c4d46a503ec8d0e8387d4d8878de7d1ec6d4252e08751a2c9b075cbdea44d0f0d63791396cbd963da5cea146531f41d65a17cf68b26c12f92c8d0e246495d72f4b916771d620e8b25ceb69bd54a1367b43c1f5960bacb87a5c4b4b67aa9432c8fa5b070f597bac9642469a9c1a65f2d85729d967d919642963e25b31107699d6f52951617c96a94f553c351aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Clash (0x401000804000080000000000000000000, 0x92cb85da090000000000000000000000) :=
  check 9 10 15 0x6932c445160d6b5579ec32cb29712a0d695519165782c8a34ac44cb4b91ab92842fdfa2bd461474e86b4b95efd1961f622a3a08d325caf32c4be4602f3ecbc36d1e22a384a2432cad2d4b62bcd32d4d215f1108fa8d7e8b44830a5c89112a312eb55cc343d81a53a891eda607b37a255e0ad3d91e5ca2d6a0af9c81ed2b359a669918292d33496411b394b6470988a2547172461f6363d47ec4d1648c3d4fb1b11189a2c1a4e688a46b95a8b507a9ee372344c1967d89a468903f5967d226361135a9c51ab94b88fa2c970531acfa7311f3991223e8d254c7230de5c9122d62e1cc8ba24d71307d4085d5c84e86b5aa04b9919122d46f06922656184d681899ec23572113211425cc964649626cb57805f5fcd4d31b09ad06362be26484446569ad05967d0af8da271708b1faaf8b81de2e6103bc5e36b54a812b7ec7cba91c6c46c868f9a428f2b4d636cb0fd4492a9a88d98e3eaf3eae5470707b5792e5a8b90b983abcad274d93991e06cad6227b4180d27145a24b50fa0493b9f52e8a8446827d44ae5461094e96aad1073d80fab995c240fab94a91ab55198c5c888ae56a8f9188f112ad088a2ce21128b6ca8da6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Clash (0x80401000804000004000000000000000000, 0x92cb85da090080000000000000000000) :=
  check 9 8 15 0x11b45891c855e7584bd268fc84eb08a44dd6af699130bfa1a26bb2742ed720775cc863ed33dc1c6c913226af2ecd352a2a26dd61259c9a4699e4a10a1b4e3e8aae60e2d4af20eeb1079f90775a3e6c8759bd5f130eb41c838eeaf3488105d4e9a4a5448f26cb4ce20a1c7c7769c1d133dbf42fe26418359dc1d6772eae50910246b656a20c24e1f23107a5c4c89926eb57846c8c369dd1312689afc24cb989a47075da3c878234da5296d1e44d5e4540d26d50973231215ca94978b90752ec9e699a64a09334b644e52522ae61aeb3b822d725296a27c3c0d249cbd11898eb13b8da730d4461e5f1159182767323899131a5d6af44824dd6b91230939081f4bb21a1a46b9225a71f046a72369a4795082eccf3b2848ac85728f03bcac9d34814a7d349ac48da71f3c92b05f358eed34484963e7d1a73946d15272fd0d33ac8572af8382253b0f2220f6a183a2a52c6c3493a1a498c9d123da0e52c4d7ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Clash (0x4401000804000004000000000000000000, 0x80092cb85da090080000000000000000000) :=
  check 8 8 15 0xbf6ca2ca70898fad44596af708b8d96a75816e826f0898f87949a2da6036c7ce68b037c852f8fb4d231d6b53dc1c41834cd28b29c2048212675b4cd3253c8551a42d6267b236eb25db234c3783d9bd2e1a7075dc94af0d3348af92a228b2d5728f0839a4a53c834975725f8223132f9a449627310b9224c236a9408fadd1e5a5f849a3f2f69c1c43e9e21e779294f14f2fc9e468f74743e3634e0eeb45816d72692256aa3107698b91e52e2625ca5c40941175730701b4d27969a1e0d3839e4b93655e6f92887a5c87a6d4e23f3d17211340b64b94b8a38399d6acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Clash (0x1000401000804000004000000000000000000, 0x84092cb85da090080000000000000000000) :=
  check 8 9 16 0x1b2a597a3ccb1259784e6832b08fd0636176a548d1595ae54608197a5d23659f407d4ba05969d05f98ca33d88b071a9abcbb1292e41f50271a9816a5f8f974f67305ca2eb29a87d030d04fab92e9410773c9731f2bd4aa38da5e2821467d57ae48905aa74af12e7d399268165845a4c204a53c837a4d120927b28c92bf5731f1fa0e2929fa458fabc11692c7caf4b929496822944588b4b88b37c7ccb3dd1c0facb2be7294852a5a7d3f5732f698519e465a2257ae42bd7244ad647070d95282572f24ce4519e449511a0ae47b3e923112b936451851c95116c869a2c4591f97a8d72a5968792245a88334c7d40b2ca34ebdc172a33b95e0f2af2e60e2944e8364ba529de02a33f4284f66992f13aa12be9f07458fd538579b2a50f641dfa1e53a6ca064aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Clash (0xc01000804000004000000000000000000, 0x1084092cb85da090080000000000000000000) :=
  check 9 9 15 0x2769d12734d123cbf40d6af276270f1290e29d87843eaa9d7e89329414b0f9ca8c52bf4f2097309748989765c3c4e4c23ca8d727d071948699bc87a4ca59c889a7a7bce42a824e270f0bf8da8cd252ca5422bca513a1bce22fd466944887a3c294fa0fa699ca8c146931be7afd23572089389730f0a59c90f2fcaf44bf45797e2726122572388529dc8f3c93aa3a0a2c13abf9d9960cba9cf55e46c10c9324abc578fd44c7b3ea76522bc17f532bcbb89851afc91bde766909d57887c4d17295081970f2bcdf130a37bcec235264fe760e26f5792f2bd97293c8578d27d049aecd348d1e50465a34f75796c91891a5d970f11334c3eabc932e843126bb25ed334bf4294973e9fa1e424d4a694bd1e07d9e9ee4557a8d7325091b2d114be7a09d87c8c08d1f4e31b2483b99ccb878de234339a55e7394813a698f88f9dd5e730de7b0d2a34487311f1bc8a772367b0e651bf41ecb67d06f3d8379eca33e81bcaf339cca37e9a40d2671f4e647a3572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Clash (0x401000804000004000000000000000000, 0x1084892cb85da090080000000000000000000) :=
  check 9 9 16 0x147889ec08b6cbf51b4968e12e7b3785d92e5196b4784a3c4252632d2e0faa352851a4c37a5c1be8ea5a092517709364b5092a968ea332d1aaf1095d90947836683277e82368b44a2a52d1d46bf11b4596a1f5961b4d90a769b2cb52fc1f52e5fa2aa32c8b512e52bf48a835abc12ea733b65fad3378173114b8975793b570cb5cad42fd425786d49869495119e85f9b4894ea8e132f0814b94a0971794e6f8982052e2bd4a5ad4c1b297224df1338836a4c4582ba2cb512f0997c4c2ed3d4465e22297126bb09352abd1b23478690773e811f2334c248aa2d426d2e40b5249dc504ee2d6227d5c91a970975da46235265f83bafc934583b9a56a891160ce4b8bc773e88b05d978b6349f57244a95460fa6909d364ba1267d0933ca74d92d4d22d51a6d1238484ecbc57a356a49a245183990c1c4e6a797891c7ca746a5d970f0af07934869409f6460bf4492f1b0af236bf449b3351b25c88aa84b933897c7cfa4488da25155f97424b2d8496a07b3b9a4fb231239691a11e8d96d1610c34ae4faa55191b25e8786cd4d2f0811fc3d2e22a7d579cc16a6723cda0771f5723c9143ea352e44a8c25e972263e9281f4db2f8ab4d96f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Clash (0x80401000804000000200000000000000000, 0x92cb85da090084000000000000000000) :=
  check 9 9 16 0x5ca3e870f14911ed992a0211e6320c0479c65711ada8d1207ed0db28f0c6ad03bd6e922575b44972a35282ed1e5f9351fabb57d0c0573bd04142f52b9a51e225475f95ea383c6c38a7205f9fc7cf24483ea9419d26fd033a963ea35cb4c0bb97d45021270728ea508397f394e976a134883abcad3c852c1d72292692851f13f8fb4c1ec8f378a124d7ebb0349c4deaf4491f1a4af15e5dc1c2360eb90d24795e895a837a3c081444e33f448af0af4793a8952bf5b20b689212bf083c44b28494a06d34d2d1e225315795c0849a4be895f88905f22c1d0957a4c88925112d35695e5fc7d471328e15f478982e4a689abd268a9a615f1334cf60870744c4982e6b66f83a4b2f097a25263dabdfa24ad90ae53bd483c4d1e143131029303d93e7e97b4d5a13c13cc2771a44795e15eb90af47a266a23caf5290c0be772e8775295e4686915f1329483448494ee751a57208d86a4a89abd2f23db2570770a1468d25f34e5e1075c9f4a50ea8957a4d46eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block377 : Clash (0x401000804000000200000000000000000, 0x80092cb85da090084000000000000000000) :=
  check 9 10 16 0x1112a6127319791ead093a3c1cf707d568b90409f55b1f0b556bd5122b52e4bc50d76ad1012b9298f8834491f5ca8d4a1ea25ca73d55b5315e1f4f54483e9e4892e54aa37b8b905cabe3e7b3d411f2bcfa7914ab9a091f17250abcbf3da8c2029d408a55c852a24449721725f52a8c733b83da754209d808bf1f08195c3cbf7a8a111252a8c3c85f449427b2e55f5383c6c495261bc5047d569e417dea505263ea2419dfab98f82832b4bc7ca5a3e8e0797aab48909d282892b5ea5f23d2512749a22b9978a314aad2745292f4955a6f0d93d65e8f06f8394647856a040da8156946f50dad997cadeed30529e64a0b992cbd262b45cc94a750844a744e502a094ead7a8a108fa7b645c8af2fd462055b470bf418509746c8f2a52fd4701040afc8fa78569474f97bd63640441cbc3d5121dc5f4984bcf3013d48952a8c143255287a965028aab61e274295470f2fc5fa84af08715cbe3795e931263d4de28d7e46d4324d5f4714a295ea49837ae527146f523da6508b9172af3d45c85f7ab4ea60f677252f52be872f83bac4961e838234e2538348b55c99e0e0895a94ef556d4c52a0c173015282fcf74d2e457a95ee15e224a514ab9a3cb4bf83a8e3615a9311215a6f3697249d471f0933c851cb51292851a4d1147d732f2426c9465282dab49e2944bce3070b692ab4de0a3a0cac112f5909462e5b32f47bdda61b2a72e4a52fc890b5294898d8969b32b444de8f2625c94a47c3492f57a2293262bf44a8c4b4f22951222526ad8982fe4e1eb274ee1ea301eda65f23cbf9c89389893294814961ead0205ea7344d5a04ecd28987a4e5729e2253557d1d471b0b57a95e43c46d5f47519a634c49527a9c3c6f09dd1ce2af49c1dd70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block378 : Clash (0x401000804000000000000000000000000, 0x92cb85da090084200000000000000000) :=
  check 9 9 16 0x242eb2b42260e56b4ccb13632cd23ad5a47d1a0bb91ab4a35281edee759a5b212e79123308615d8f225d46a55cc94225a647c47cbe57a242bcc211e6152ae5462ec24d3aad09348d125c8792e41c5125c9854aa3879b22ec2ed2669c1c2253a5dab40f2bb0a6938785ca24a54785ca255ea375c5c1a51a15e7312e8f15e48e1e7bb2c48e0f115c92320c1731b3aa8c4795a37a46eb44ad426dfa14e9b5681c63ed31a649bac4961e495d609397a3e692267b365a6fd1238791324dd624c83c7da6ad4e856c3c3d5069194e6ca26eb5a8b5093276722349d448284ba790b5468d34ece469a26893dc1c0fb2b1dd3a5089311324cd29d284e21a6938ee9d26ca13dbf441e2a1d6d95a8a39273910744cbe893e89b7e9130fa3c9b29346a3d5e2560eeaf839a4d90af0fd5793a892fe260d34e912af2fe0e7b03cc84eb364889b69a1dd077e8d91dd6a4fcaf449351d6691e4d92251a8f1d61266d3ac3acfa599c94a2840de4b4e91e4394f3107746a94f23f44ea851124cd344ab57622313023e5f3c9130790b4ccb3ac2a81ee8f4698421e9b41d969d34865a6c65ab4a5049a3d1a528a556883abd97393c8696cc9447da60bb8dc8c5d926ad87846d492fa1e9d047a4e0eaf24a83aedd61d6235768f6cc5c3652e12e5da351e4e83662687a5c7b9138f87ac8e1e9d6580f66d65836bd5a65d9e55aa703b96c671237aa755a1ed0725d9610f2fa0ecb095c4d969d3491e41c5dab42be268f04ee36f556a0eeb4488d2241c4f646a3c91857c8d3a4789ec4d2ecb6cad61a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block379 : Clash (0x201000804010000000000000000000000, 0x4924b85d2000000000000000000000000) :=
  check 8 9 15 0x15b2992cec2465b9293337a1e4f837c94f64ce0e9b08320e9b8b99607f8ba250729420d22957d86f1121de898994afb8689b0938b972849f624c185029b0de77489ec136678ba12892951aaf06d4f9de0d28957a1211245e366d0ea448da8d015d5e7b8d9130d4d8418894d94e4a9b41b632949128d06d11e9b2567e1227b1d55f0d65ad40b5a39a53e4a94a2555e0672bca73b08ca7cbf2dbed2604aafccf2d0774a91222e9f8d82d8de6946489409b406336a04d2083349b54a5ac348b8894a8ee368af295028d4db0429cf65282e5f63d94e84d1c5a8b544c6ca53683691a9b3ee1e51c2d4f64db955e2363dc5c0f73b4483d98269112a541bec2bcea1a56a11334995128398252c3422eb93296a28e295f7331fd066d4f848d4f1b044b068e2467b538af49beddea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block380 : Clash (0x201000804800000000000000000000000, 0x4924b85d2010000000000000000000000) :=
  check 7 9 14 0x2d636a33ec11293569828b11b3ed46245361f70d40851bed4a5710d3654608b489b2245032525536086ad5164aa6c46d1616a83a2e1a4a89b0d999a2e8da2cfb7ea8d121178da2c42a0445a36a313649a858226c3ec9596936a3529a422e7da25075184250a459a4a505934a8d821461227545842916832553733095136c199ad429666fb8688b0c1296668ba6cfb7e82d4d983a2d5a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block381 : Clash (0x201000804000200000000000000000000, 0x4924b85d2810000000000000000000000) :=
  check 9 9 16 0x15e910a77795ea1077c965a28477cb53d3689515e912d61b23099a44a19687f86872a841f69548a7cafa38b56cc1c0ca7f27d164d97613b8384f9b6272d06d9d8579ec41a2cbb89bf62e136a1849350ef96a7a4f9b4116634f91b89c341069fa388b26eaf05932a7cef89bf5f60fd458da7f3bc1167f7eabd095aa244584fcccca228575a8af3bc579de8924d42c11238d843d12652d516304914257648c2247f0f304288b5425122e4fd60abcae13477c349e91b3ee1a5d97c3edde879b4284fe579b3071164b5097782d4ca48a125757a243b8779b445cb2fd44926c1348b5147919f6a10b591916418833ec112b59ba2e36af17620d235385dcb6124344266e8946c4b58257c8df6ef3d82be0efb1174581232d1ecd5f68907dae52a3ec38a2ce520f094896c60815d1665448f6832d53e750af112fd7da4a22e0b98bc85f68ccb50d9a88bbf536a50b59497620f1714afb2d43dc252a2ec48df709232e546d422244ee6a4db061e0713dd1c20d8252a2c529821d48b27a555e6c8c114a89c5d252d4d916b1b424195068b20e22669236af425125289ed1d82fb4f843646529826514e11b4ac25826ccf484849abd2d096a4cb31325b097da25de8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block382 : Clash (0x201000804000000000000000000000000, 0x4924b85d2810200000000000000000000) :=
  check 9 10 17 0x2444f95b0707ea455e1bd3e89142448ef07b44abca748aec4d83ee36bb364da3ecb51175796a897e842922af1425aa255a81044abd1626c9122e895da940ad92c5d093da6e0215027b3051aaf7d847a94a73bc528a57dabc3f54ac108bbf54a20e9122e89112a5579bc26e7d81fcdead489eca53055e8d046abd2245d3e22e609b54eb5458a70913f9164dd4eb527c0de7d9ecfea3a0eaf6582355a7b1f6890ef498fe47823e4aa1294a73d83dc6cc1469b43d8b2494a70fefb5087f5a88ba84a722ead07f1ed428907b4494e56a94de81044abd223bd4a0d2a75a80b26f48ab477a9cc146a2d7616a9f083ab48ba255e123072253e15e89529bc3054f1b0915688babd1216a9f60bec5395e4fb2c16a753d9374580a594a466e8b5786f7785a9ec7f23c4dcfb3a8de8ba3884a3c47848a3516af8baec9f130a17d94e459122856a4f824cd2a122414e4fc24b244972c13a841d369114220e3ba849b224dabb2bc0849ee0ea15d889579724a445936af10750851d430748e1244aed220f6539b582751120deaf4593641c3da249b5da965a26c494f6c12bc15e9b22cd2b50896095e2bc2250634a947b45877a0c9b04fccca540972c17d84582266e914d9a56b3b0d209157bed125c9d61a136b50bb12269122755793e890eac121a048aedf6458de83448c14da95fa2241f66744a6c9307b658af44ad4164a23d8869254a11b36a133d0fb9e9030750857bec83c2422e8357c4cb544aec8b09b4596a0b594cf52d8483395e5dc25120ce9315e8b5cb051a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block383 : Clash (0x21800804000000000000000000000000, 0x6924b85d2000000000000000000000000) :=
  check 9 9 20 0x225428308aa0cdd8ba2c20d2a4a626c110992a425882556283609270f03dc866ea389ec4c2454a25a896098c4b6b64b489c25ba13d84a54830a131a25827501c65b5b4485c9132d4248d6eaae5e2720b98ad065a0cb1530414b15a7a266e0dd2ad2a509ec21b174a9728b12208eb9459941a52a42812d91d64d31729529489dc042aacf6692384bdfa949a430a94ee89ad90c6e834a24c1948348713765a895582c67a44d9c4689514a89156b996d3c304823044352da7a24d24f9186921a8d22c2951a4281ecd2855c994770a0bf66e4bd294541626d319fab90950c2fd21a9a46a1a58a969e898b9ac06d9496d62348b13065e11a5090421e469105991a2a22d8269087369fa6eae4caa78d858c8430489294b1469fb1787a8c0d21a490c5d12375628348d1303352a465584de5b17435233486e9dd623da8c862372313b45c4cae44c3764622e26892c4458b10dd2a9168941a7c32cab1622ae823f4dd8aa0d12950b11ee6e0858aae4a51562961a10a7b2adfa898b8ab12d5297258b746e84fa249552c6e46a33588a9bb3d2246e84f677214494713034bf512484a3112b16ec3cad49abc9784854a83359260936ecf4295060dd34a95160cf2f49a26260af409833d252205ba4a58225ea112671349dc0d28b245374182fa4c4a67a90a0d5e5a8af24c49a346955a252a20c9325a892440dd3b91512a50934898227a559b4183479ea5efd449a424d2220d8222a6912a369ac0daab34a0c9344a3546bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block384 : Clash (0x4021000804000000000000000000000000, 0x692cb85d2000000000000000000000000) :=
  check 9 10 17 0x2252a089a24d26b29496ac53e11a9508534ac526c132c17e9b2ad126e832a94bf14a0d32d35827cd2852257e4a98d828b13e3f97e27e462c5ba1366717e8b44845d3eb12542fe2e8b60c6ca786e9122454b2d14ac197897a44484ce234ab3765a892fc2251ac14a819d12589fcbf27c1627727d2217c7f05b83a7d728ccb427cbf8386e92b07295720713296a6317eab1562557e1a53e75295128b00cafd9d845994c6694489f468492e41b6925c9a54ac19980b5589dc8d16b23a690e139a7b04116692969e892e62e7f1560c6717a97289855a5646235826e816b23ac9dd132fcbca6845c4d1245d82bf05ccd4b15281a51242994289352c54a9131834ac4890fe85183394d4f613da3a669122458a96461125c9d43d9acc148c4487aa2444b04d2224c1529727f8ba7e36a3089ac506918609ac42ac5261829b4f40d6ab27a252a0a352cbcee11212a4fa95620c14fbf427e46a535a0c2ae5f13022d12ab9793e48e2ea38dabc4689b2268b2bd4a15707234dd2c857c8c46eb32f052c6e5e878c846c6c25e878dc6446a3257c1c4186f45843cbe3257a952209b2ca55190928d608551132aa0406f48a94a3a78489d51757914578930ab2aabd0222e55abd4b2f1174bca512ac104f89abe8a7aa3512bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block385 : Clash (0x80021000804000000000000000000000000, 0x4692cb85d2000000000000000000000000) :=
  check 9 9 17 0xa7a5e22d3e5898c4bcce162893fa0c044a0e9e7f4a97ec10f54481127b52994b5234fe304895f8509a41fe9e8926c304ea52afc9a9368d0489d5126085fcbd4afd4a844a4436a94b92340d25ca24952349e6b123348919954a2d4834b441a94da10a69295fa1ad1a7f4fa8c558255fa56a24dd459624bcb14192f1128d0488b50fe83252953483f9a54a892e5157e91a8b51841bf4a724c26c936eac497afc2551a089a49725a9a47514a957ea8d830f02c4aa95048513411a50651bf444c08344bf4d2952c4aadd2185ca544d53e27d2aa304fa9495418955c8a528c899469f2049544bf429626ad14a2c42264195642894f89b08aad4d252a252add358dd091246894a844bf44ab74d68309f7ea461128d08d91a7c8b3fa8e3608997889569ba6b2c428cfe26f2f7e834c55ba9587abc2b4a543a260913ac842955f13449821fc3f4d66ecbc294897e9154a55a4a4896ec84569fa6e89bbf48d57c4d025181826ebf6532f0a59a9156ea34305366e92f09340a360e5908b6e851c3cee4bd368381ddbafd2455e6914a349154b51a06948848abcb2832ad1526cc17e8899a42064289a95156ea252abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block386 : Clash (0x21000804000000000000000000000000, 0x84692cb85d2000000000000000000000000) :=
  check 8 8 15 0x17e8b05cb745cc668e97883a36120b9369ba63089374c6932fd162320ca9111994cb4da14a8946d1e36a312f8d8969ad1b51926af0913a82451283ca42ad12b906144972a503ba9512bb9695e0a33aa2426d764bc3baec1bceeaf44972a57e8830eab104da963657aeca310217657ca60e5915e0ab309dc4ce8297aec156613babd4a896e81b60e911220b996cbcdd0f6bf5197646c89b74ad57a245382d55acb5d89b24c89ab4ab57a0420d5e12afd488329fc3baec4a92d0553dca5ba56abd125ca95161371f8d60b94494a6e9d51614a0a5a7cb4f536c8cfd8da8c0aa892e4d649865c8c9356845845c4c52a8d122260e6b6eabd3f21 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block387 : Clash (0x1000824000000000000000000000000, 0x6b24b85d2000000000000000000000000) :=
  check 8 10 16 0x1babb2d45a83654e045d7d4e81244955acfc5dc8e7a08d45a441bd02bb11ad956c3414e6d375163756224648d5a8a8a16ecbdcb0f09f1764596add2bc22516ad09557ac6421235796a5dcec0ad27e5ad9458fe0915aab57658cce1a0dd4aabc43d16930a15a845c65094884aa85773312a4955e93a1e424b54cd772372c1c1633b08d23e35cfd6b23578895d808941a352aaf2b456c841b4af5aac61e0d64aa25150b156c24568ca508329b4ad0d6730fd4a94248a0d128a81128f2b8d6af91ad636ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block388 : Clash (0x1000804200000000000000000000000, 0x6b24b85f2000000000000000000000000) :=
  check 9 10 16 0x295ba0b514af5376a74345c6c266dd8da4651c5c28c952da4297a1e0dd3492144d04374d21ba8f24c9522d02508950694aa242d67e45a062b2f072a04d64a94645a35562d49084855e99cb5254ac5c5ac34484a38b8a384847a856a1ba95232ad156b5146c112d45c9ea199b96470707b8b803bcbd6a8d559cc16a73116a52bd1283358dd2127b21ea722c53ad414a6e984ee3d916ab0aa488918496a284d20d28b06945abd092d4ab44a0d2a22a8d0185133d46b744a87aa851a48a9c6e86913d349d47a8d24265eab44ad4284ab3d92208a91506a1106912d4ee0f68d22a91305ea0b53383daacef5b06ca34699b89214a34d250d559ac528d260a0d131751bbc41c89374c25a857a24d90897e8ab5696a810fd57a95160fea148cab13f50956dd0dd306320a133ccc286674d25e8f8fe1bd5ea5052d0666dd30512fd0a56e982156dd091578559a54a60bf51211eab839071b2b51126f0fd409b2ab56a2c2ad1a16aab6e84bd5e3fa0cab3049c81fe674152b75fa15e8d15eab044c85332d6823db752583a562e12a204af4898259043cfd02d90579bd222adb2ad14a0aaab2bc5967ea58b846aad6a1c46b0feaf11ab54a89309557926489d4a545a261a0d953a133f1b2dd08d4ab041854a36425506af0697e9266caad160dd34ce48fcbe2e1a46e8953491aab2856a0a3469573d046a5546dd84a248484894284a2422d12a537822db33f0fd4091a8908b44a950955ab5df13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block389 : Clash (0x1000804002000000000000000000000, 0x6b24b85f2200000000000000000000000) :=
  check 8 9 14 0x8d34cf5df0f046bbce539ad45a90f22e5abbcd63bc5ac34691dedd1268d4aabc0d695394be57846a561e08946c3ddea30f5448f5528b528e2e4a8f572839a9c242d9a19068b00819f944d68d39841a5516b52461bab522e4205a9a4b93b9166320d2aaf1fa0d68d0898fb76121122e423a262e4347d1605f25efd434d246a256aa377c6c7782054e870a777853ab4f65f93344899a25bb0d4586ea54034c6d030d469cc234e20d936cfc47c1cdd4086ebbc09e71349031744a2d6a0a586cbc34afc9091721245c7d128388ba42895fa54172dd8d92d11f5a8b54265f1b44bbd462241128d5ac345a8839d5ba0697ea25078b83f52609f3f28e2e5aa261a8b12183a1a0d23aa2c86ad5090a0b74fd3491b1744a541ed024257205749cfd1b051a55bb090389a52a40ad51744bbd5f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block390 : Clash (0x1000804000000000000000000000000, 0x6b24b85f2202000000000000000000000) :=
  check 9 11 18 0x29452b75165a897bf48d8b81a51ac1212dd72841ca487083488fd0912d9070d3b8a510691285ea2841b4968344820ca1348a5449b2fd30915304890ee8318244906750f50b99bbf50d32a95162947a9294690ab1036a9516b906cc3422cd2fd0fd5ca966e7a86122ca4a52f521a45a95062947a94a6546a24d71702262e6b2522533d8fb051a0b942cf444894cf63e8d6ec246c844cf40ca8948e9f0d060913179bbf40cb0d9198246897bf5126b47cd21faa108b36897d25fa8906586ac48d7a897b748d84ad487810ab96e848ca51a590b15a9096e9fa0dab1469067a4f48d172dd0d2fd0c134922375b30d32822e91919b4b10978ce6d509ec20d42c17aa9dde14efd2d4237333096a9f106112fd3757e1faaf52a2c25f3b7e86b838f61ed7e052a0e773349d3e00d9319a57e46cce0f2d1222444f8fe0c7335fa6e694481065fd24d28960860cdc60a0d4afd45c5c0d7334482fc672bd1b34a256a5389384b4c141cec14a5c9ad07274497f17019506b134ad53e14ac13645c86960cf48b917609175a88babd0615e8d99445d3e83374ea2bd4a8909323610d0a5a9a5120c73346d826eafd170d2ae27b1f10f2f29636087a092910f1f44c6d0691bbe26a3 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1000804000000000000000000000000, 0x12428542000000000000000000000000) :=
  (branch 100 (branch 101 (branch 119 (branch 112 block0 (branch 115 block1 (branch 127 block2 (branch 130 block3 (branch 136 block4 block5))))) (branch 84 (branch 115 block6 (branch 127 block7 (branch 136 block8 (branch 145 block9 block10)))) (branch 129 (branch 103 block11 (branch 91 block12 (branch 127 block13 block14))) (branch 79 (branch 134 block15 (branch 144 block16 block17)) (branch 134 (branch 74 block18 (branch 69 block19 block20)) (branch 74 (branch 144 block21 block22) block23)))))) (branch 105 (branch 86 (branch 84 block24 (branch 119 block25 (branch 79 block26 block27))) (branch 81 block28 (branch 71 block29 (branch 126 block30 block31)))) (branch 117 (branch 115 block32 (branch 130 (branch 119 block33 block34) (branch 139 (branch 91 block35 (branch 81 (branch 84 block36 block37) block38)) block39))) (branch 125 (branch 81 (branch 84 block40 (branch 79 (branch 112 block41 (branch 127 block42 (branch 139 block43 block44))) (branch 74 block45 block46))) (branch 91 block47 (branch 86 block48 (branch 126 block49 (branch 66 block50 block51))))) (branch 85 (branch 137 (branch 119 block52 (branch 84 block53 (branch 79 block54 (branch 74 block55 block56)))) (branch 141 (branch 119 block57 (branch 123 block58 (branch 127 block59 block60))) (branch 81 block61 (branch 87 block62 block63)))) (branch 129 (branch 81 (branch 79 (branch 69 block64 (branch 90 block65 block66)) (branch 88 block67 (branch 70 block68 (branch 61 block69 (branch 52 block70 block71))))) (branch 77 block72 (branch 73 block73 (branch 91 block74 block75)))) (branch 81 (branch 137 (branch 84 block76 (branch 79 block77 block78)) (branch 84 block79 (branch 79 block80 block81))) block82))))))) (branch 103 (branch 101 (branch 112 (branch 96 block83 (branch 87 block84 (branch 81 block85 block86))) (branch 88 (branch 84 (branch 115 block87 (branch 127 block88 (branch 136 block89 (branch 145 block90 block91)))) (branch 96 block92 (branch 90 block93 (branch 87 block94 block95)))) (branch 130 (branch 119 block96 (branch 129 (branch 90 block97 block98) block99)) (branch 136 (branch 64 block100 (branch 58 block101 block102)) (branch 70 (branch 148 block103 block104) (branch 64 (branch 148 block105 block106) block107)))))) (branch 117 (branch 130 (branch 96 block108 (branch 91 block109 block110)) (branch 88 block111 (branch 82 (branch 115 block112 block113) (branch 70 block114 block115)))) (branch 125 (branch 96 (branch 77 block116 (branch 73 block117 block118)) (branch 91 block119 (branch 126 (branch 136 block120 block121) (branch 66 (branch 136 block122 block123) block124)))) (branch 129 (branch 81 (branch 88 (branch 84 block125 (branch 79 block126 (branch 114 block127 block128))) (branch 70 (branch 112 block129 (branch 130 block130 block131)) (branch 79 block132 (branch 61 block133 (branch 52 block134 block135))))) (branch 73 block136 (branch 130 block137 (branch 112 block138 block139)))) (branch 85 (branch 141 (branch 81 (branch 119 block140 (branch 123 block141 block142)) (branch 57 block143 (branch 145 block144 (branch 49 block145 block146)))) (branch 81 block147 block148)) (branch 119 (branch 136 block149 block150) (branch 123 block151 (branch 127 block152 (branch 131 block153 block154))))))))) (branch 112 (branch 101 (branch 91 (branch 114 block155 (branch 93 block156 block157)) (branch 88 (branch 99 block158 block159) (branch 85 (branch 99 block160 (branch 87 block161 (branch 81 block162 block163))) (branch 79 (branch 92 block164 (branch 87 block165 block166)) (branch 73 block167 (branch 67 block168 block169)))))) (branch 93 (branch 91 (branch 114 block170 (branch 119 block171 (branch 129 block172 block173))) (branch 96 block174 (branch 86 (branch 114 block175 (branch 119 block176 block177)) (branch 81 (branch 99 block178 (branch 114 block179 block180)) block181)))) (branch 125 (branch 81 (branch 114 (branch 96 block182 (branch 131 block183 (branch 75 block184 block185))) (branch 119 (branch 110 block186 (branch 96 block187 (branch 82 block188 (branch 75 block189 block190)))) (branch 79 (branch 82 block191 (branch 96 block192 (branch 110 block193 block194))) (branch 74 block195 (branch 69 block196 block197))))) (branch 96 (branch 73 block198 block199) (branch 91 block200 (branch 86 (branch 85 block201 block202) (branch 66 block203 (branch 131 block204 block205)))))) (branch 85 (branch 137 (branch 99 block206 (branch 114 block207 (branch 119 block208 block209))) (branch 141 (branch 90 block210 (branch 69 block211 (branch 132 block212 block213))) (branch 119 block214 (branch 99 block215 (branch 114 block216 block217))))) (branch 129 (branch 81 (branch 91 block218 (branch 79 (branch 90 block219 block220) block221)) (branch 77 (branch 91 block222 block223) (branch 73 (branch 83 block224 block225) (branch 91 block226 block227)))) (branch 81 (branch 137 (branch 99 block228 (branch 114 block229 (branch 119 block230 block231))) (branch 79 block232 (branch 91 block233 (branch 67 block234 block235)))) block236)))))) (branch 115 (branch 88 (branch 101 (branch 84 block237 block238) (branch 105 block239 (branch 85 block240 block241))) (branch 82 (branch 93 (branch 96 block242 (branch 91 block243 (branch 86 block244 (branch 126 block245 block246)))) (branch 105 (branch 96 block247 block248) (branch 117 block249 block250))) (branch 70 (branch 130 (branch 139 block251 (branch 90 block252 block253)) (branch 136 (branch 74 block254 block255) (branch 148 (branch 74 block256 (branch 137 block257 block258)) block259))) (branch 130 (branch 91 block260 (branch 85 (branch 64 block261 block262) (branch 79 block263 block264))) (branch 136 (branch 85 (branch 64 block265 (branch 58 block266 block267)) (branch 91 block268 (branch 79 block269 block270))) (branch 64 (branch 148 (branch 91 block271 (branch 85 block272 block273)) (branch 91 block274 block275)) (branch 91 block276 block277))))))) (branch 127 (branch 88 (branch 101 (branch 99 (branch 83 block278 (branch 85 block279 block280)) (branch 84 block281 (branch 119 block282 block283))) (branch 105 (branch 96 block284 (branch 86 block285 (branch 81 block286 block287))) (branch 85 (branch 81 (branch 145 block288 block289) block290) (branch 81 (branch 129 (branch 96 block291 block292) (branch 125 (branch 99 block293 block294) (branch 137 block295 (branch 84 block296 block297)))) (branch 77 block298 block299))))) (branch 91 (branch 129 (branch 82 block300 (branch 130 block301 block302)) (branch 93 (branch 114 block303 block304) (branch 81 (branch 125 block305 block306) block307))) (branch 85 (branch 70 (branch 99 block308 (branch 114 block309 (branch 119 block310 block311))) (branch 82 (branch 61 block312 (branch 52 block313 block314)) (branch 130 (branch 79 block315 (branch 99 block316 (branch 119 block317 block318))) (branch 136 (branch 79 block319 (branch 61 block320 (branch 52 block321 block322))) (branch 64 (branch 148 block323 block324) block325))))) (branch 93 (branch 99 block326 (branch 84 block327 (branch 74 block328 block329))) (branch 105 (branch 125 block330 (branch 139 block331 block332)) (branch 81 (branch 125 block333 (branch 129 block334 (branch 137 block335 block336))) block337)))))) (branch 130 (branch 91 (branch 129 (branch 88 block338 (branch 79 block339 (branch 70 (branch 90 block340 (branch 83 block341 block342)) (branch 61 (branch 90 block343 (branch 83 block344 block345)) block346)))) (branch 119 (branch 117 block347 block348) (branch 134 (branch 137 block349 block350) (branch 139 block351 block352)))) (branch 88 (branch 101 (branch 99 block353 block354) (branch 81 (branch 99 block355 (branch 79 block356 block357)) (branch 96 block358 (branch 86 block359 block360)))) (branch 119 (branch 101 block361 (branch 86 block362 (branch 81 (branch 92 block363 block364) block365))) (branch 99 (branch 80 block366 (branch 108 block367 (branch 64 block368 block369))) (branch 79 block370 (branch 74 (branch 139 block371 (branch 134 block372 (branch 144 block373 (branch 131 block374 block375)))) (branch 69 (branch 139 block376 block377) block378))))))) (branch 129 (branch 88 block379 (branch 95 block380 (branch 81 block381 block382))) (branch 125 (branch 119 block383 (branch 134 block384 (branch 139 block385 block386))) (branch 101 block387 (branch 93 block388 (branch 85 block389 block390)))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = false) (h98 : c 98 = true)
    (h121 : c 121 = false) (h97 : c 97 = false) (h124 : c 124 = false) : Goal 198 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 198, (0x1000804000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 98 ∨ i.val = 107 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h98
    · exact h107
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 198, (0x12428542000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 97 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 106 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 ∨ i.val = 121 ∨ i.val = 124 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h97
    · exact h102
    · exact h104
    · exact h106
    · exact h111
    · exact h113
    · exact h118
    · exact h121
    · exact h124

end OMA.APpair49a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair49a

def c (i : ℕ) : Bool := (0x410828002600180101080404a204c00100612000801000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = false ∧
    c 98 = true ∧ c 121 = false ∧ c 97 = false ∧ c 124 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 197 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 197 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 197) (d : Fin 99),
      0 < d.val → a.val + 2*d.val < 197 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 197) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 197 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair49a

namespace OMA.APpair49b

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

lemma branch (p : Nat) {r b : Nat}
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Clash (0x9000c03000100000000000000000000, 0x4281c4200000000000000000000000) :=
  check 9 7 15 0x5186f4db6cc708932848d8e51926fb0f987b6ceaa903a93544a8cc62253645428cc78aa243aa4c83a2687549744c91228e4e4d84da648910a3c843a656b034f93907992c9c28d129b6d828db689264448f29b639152620be9f222799be6e44d0e8913621e1e041936794fa258e85040d3e14c87a8c51a9d123d506c77d829c9431d0e4b9470f3fdb67554c741fea3319361461fe5b43cf66326df2099252895194e7b14e4462a92bec8aa6c094c45129a9ed464d9ddde136931121c52e4dad421e899a843c45de4da8db628c87b6c4994e7106f5394645453ca5257dbbc0ff8a98d129b639f41dd264d488a6c2250edb21e112ef7d9362229b36d0e2fb1d46146fb0a37dc540aac74f94634c940cea37d9b6891116da4d528d043a254e51843c55360f6ef20a082a6cf64193d2e3bd0eb56d883a5c7306f10ef5278937d84ba0c936dc3d529d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0xd000c03000000000000000000000000, 0x4281c4200100000000000000000000) :=
  check 9 9 15 0xe1222ef31c4e819533237798e9b080cee3a16e3648cfe7089f1c24dc6c0973197e6a4dc76061364d0b640dc24dc758e0758284ec150f3d81e4f6674dc8dde8920e19271107929392663a9b8183fa4c1e63a88a6d8e0fb1177a944e84cc063a88832a6646222892663604cc944e9326724a4e9ec9882953331133253da061e013285a5d36622664a6d82c8dde126a52228ea6c43e3afb63a9c5392309b63c1d0392a3629c708a340a2424e7685888890498933aa0e4a91c1c26647091063843bdc32346c1368dcbd0653cd5131114e448538a344c6c51bbcc70ef35c961e8188326c8183f945372384d34da0b227d1212f337fa6c13b49a0cda3fce214f0f9e831a0c11153936638d8a709f8da6711419b5133511253824c9aa77fa22107114d827d0a21512831070f9d90f7db1c998714f8937f84d9bc2167a5f1c513038e88723677a9c1fc87929c29b1c240891bed4e1bc7f9fd369723627f339284dccc7dc8e12029e3b53339ac4bc6cfb87a0d3aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x109000c03000000000000000000000000, 0x44281c4200100000000000000000000) :=
  check 8 8 13 0x8d0c68926c41936a508326d2e10e4548d4498c7f26d46db3bc36cfa13b2ecd40dac96d9ca7f246ef448c91069a83cc7536db07f4d88da5c9b3eb94ef5284c91b3b09f26c9929646ef08d948a344932e5246c75a9dc26d4e09794c1d4a2341f512a703ec4ceea572844a344be3a45536a56d84fa6c3b8729e536a528d8e9313506d9ac7449e128d4f9de1266f3bc3c8494f28d4f9de9b52846d2e23a8913b254d9bc4951a9f3bd6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x9000c03000000100000000000000000, 0x1044281c4200100000000000000000000) :=
  check 9 8 16 0x13ee126c3b85262a7f43db68198e4d1c2235b61b67f7298e5f0e12c84fb85ca0b6e163c4c1e62a1cb05818385f60f2e1919740d25b7090e7d05f978878c58e18ee14093e8d88bbc27c23a597d93e93728e104c9fd0afb6381d4b24fc542c90248c9798c813ec45dea70ee638469dcfb10adb3952e1fc8a84ecce6388bbd360ee4550f6dbed031358a87d98c8788bbd463bc28cb3034ead410f0714e26a8d498fb4bc3c093899ad1a10f4993e1072346cec874a6228ab1caa08d3bc4c4688d63c0c31d27151361fc77a6ca324c872e8779bcc746c45c212c6b0fe63a0c5390f445b6729034ebee3aa911a22b3531817e5f1508d2fc3db605f46c55136386d2349b09d2361e27440a349b8ab6c21f354cb1cef5a88d08aa76db46a5c20c974f86d17446cbe9718e8746aa432509368e505b269925ac545ac4e76a33b88a91d63a6c379057788e9b49d4f889c758ea70ba1cb1b13e385f6a7378474da1c53a3ed8e9f14e7541aa50a0da9f1ca6d91363a344d88e88e965c24d935ca0f6e110936a6d8ea70d60e6752526d6d93610f136c78ea149da52389c243829a7c6f639b50605f0bb0f6dced2e0639d4ce369ac106758ab6cfb46aa52731 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x9000c03000000000000000000000000, 0x1044281c4200100100000000000000000) :=
  check 8 8 15 0x2343aaa4a53b87cc1c3ecee3ee0ea949804696cda934f84fcedf307049a340af07499b6527c86d4ec0c14a7710e933690324d3aa9063a34d6082a5e06db3bd3ab54d852a6d4e07f4d4d2630f2c726c9d826c9aff3be06991de9d222a711541df26d81fe2a9b25cee20e6d1153bb6c0fe9b2490726cf24cb1d2613794a6c49e2af98888d1f226eef94a6c1c60e1bd3693097838510def94da7606a509d4d83ab6c3ab948108ab6cea3fa8c3f86dc8e2a9b0978183fc55b69d3488d1b697294394de9b08d26cee27438a5c5262a9b1b5b62229b28dca6994ad4fb25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x9000c02040100000000000000000000, 0x4281c5200000000000000000000000) :=
  check 9 9 16 0x1dc4f8773d8489752e27c6d9eca53ea3a0ee970774ba7e4e631074f94a27dd213e998e95a71087748cb1d27d2b4be52bbc3d8974d89b638970976da1c85548e113626d3e63ba44d90e13e9121e2a21ce12f8a326c1bd36914baa4ba244971279eb6c4db1c639053bdb67f9a425c1bcff3ba6e0663ba4fa090a5d3e3924edb0f64b9fe40a641373f9e82782ecf50a40a7c3ecdb98a1cbe03290d024d974834baa63a0a940a7ca31360bb1554a1c152814f819e36a94397c749fe26db67b569d4348f602af1b98ca66a632229b6d80cefb36c1a62a88a2c9b31cd58e0ea554c5521b63ee6a6306f6d98e9b1461bc6380bbc438de36e62a98e844546631fe5fa2c4751131b6c19c34a8cc643819cc6a545bbc3bd161238abbd36c7051a033536cc677a04fa10222305265160ce7521d46ef1b67d867518f345aa55a890e270837ca41ee524a493afcd27108a892c9d07279fe694ba6c44e7e17e2fcdf2983837a6d13034588b08b3790e40a25de10534a6c4d8ef43a241163d9a489938ff092c14d24f4da5db69d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x9000c22040000000000000000000000, 0x4281c5200100000000000000000000) :=
  check 9 9 17 0xef4e92e2741fd1625dcb29489f425ca39aa4e4750249d164d846e6afb27425c9d7dc75057289d08ac9d0f3f91a970be8783e995153f91aa36d83a95425caa8d475520a93289b28cfa46c44394815193f4ec7426aa32a65e09d2a51651c9d2f6d87f13b1d445f7157791523a8107745bfc1bc9a36828e531546cd41573b87837d0e2aef0559be520f61fd3a46ca44ea061e82b94132459fd3a146632a4244fe9d87828cc61fd3b352a63610f3526a979b425e6d4b9521fc3aaa49d887cee6a9798d468d10f22c459ecfe7783fced1a43a762a3bc45aa4750fe205464d9526d10e21d36779029d8eb6e628909d4887d6483fcfe77040a74e30726d32127459371d24226e3a949253ce4e8da5c3ccdf078184eca49920a9489d89a1e897288a93d20a8e9b53223a1dcda9923a9d64cc455932988265f72f0cb273187dc9e2a87a25df010349fcee455361fc9f9e67fa2c889fea31273d90144a6c137217984d67f293b86f0de8945a5e061034d957117788186f89ca44b913448890fe1dd129728c9b46c45ca112157312462a8189188cf44c88a8ea7f11137a25361d4425033f912f34452e6d08b3fd113b898c55128d54ba42527f275220f33fa0532132409fd92083a2e5313013cf644a2cff2707f48a6e06045a1e6f2cca424b293da6408d37c4d0f94a22897283fd0f459c40be9945833965468d1329b6d84748ea649b9f9b415643a462228d3d4fe3a0ea55c9c0de8b21e872f8aa25de09f293fc174d61fd1a1de771b636cef8e944eb150be2625137a1e43c6f3ac1c1dedb33836c5b293cc779b67537902890db8a8ff0ea4c9b4fe9b098a348b3a9020db33a348a86d99c778ea127544a8d52ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x209000c02044000000000000000000000, 0x4281e5200100000000000000000000) :=
  check 8 8 14 0x6da7c1367f2053e5308b2a49b92bcc1928b3789d7f845a448112240c24e91027fa64475f6c93f80b2913f8be5b0fe445c2871117da6e7e7b054bfcee3fcde0999293449532489ecfe778a9035a3552409fc775185497c38bec23532212751fd53253bd3f2301c52329475527781ee531311174aa4ef4580be7f2ca341ddfe234873faa444e3a82bbd4689109265c21bd5224e4f09eca51193893ca5117093d4a5526f06f88afd1611622d22445526f4d8770fa15270c4626192870b654a348b949ac13254c952179a4605b46c8c549be52750fa265164252970a753f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x209000c02040000000000000000000000, 0x4281e5204100000000000000000000) :=
  check 9 9 17 0x26cde5fca42fc54c449a0519ee522663b3523aa92fbec11b439be5288c4c1472382889a8c37a763aef08d488a577821c48a360f292953e031e47298494a11b5290e4d549b42a54b1d3f825d531d1228d3a87b4e83aa0422c8e89b529027f36a641e65b4084ca12814b907459369d5f84f9d491a744e8e50718392e9f2747286b3b97e9b94a44fb2524625c358778392e9f9488b14a48e0e3bc7f3ba7c0df1d9383dc1cf39aa5d921dc27e5307025cde770fa9f94c8c0eeef0713b9fe461c54a994d8275328b2044087d91735205324da5c1fc38a749b4ca957e09d84c9c2962644cfe4d4a55fca40da6f4d9df230f62fc5f9fc4cbbd464d8f30bf7dc9c9b4b84ccd481528a5146ef91c75130111626b1b4b8444d31b3bd465491b26a84a2c45a5c7f822e1288cdd013f91177a8ca93691b1fe971297289ab94c64a5353690954a8d1a1d4918ef404fe3aa440fea5388a93aa02405126d08b388294e25b4f923778911c4ea404ef44a35361110fe99349233d094a367f4c90a449b426a999ec9c4460e14a7140480a24da9b5f9010fe77a24368ee0a55fcd4949de3624e7545a5c1ad8e4592e223275f83f871839ad221079ac441ae0e44cef2909dc1e6b0164a7c296261df3d88a8c5f93e4464a13f0714a7f8084fc1cea03bc1c7b35ca4754884f6470144a6cfae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x10009000c02040000000000000000000000, 0x2004281e5200100000000000000000000) :=
  check 8 8 14 0x26cd28d0fea91531d04ee433d7088384dc8dcae1949f41159a9a49a4692f2467f235464d82da343fa6d8e4ed2322a48e0a43a8c0eefb978519de46ab7782ad8e8d54a240834d9c4a952841cd2c72a5120e241d3f3512e5291344b942965e44bbcfa07f3bd3e7d0ab0978da7e6a1569b63855c8dde9112377a2448aa67a1f4e527a1074fcd452b94fa1df1520e714d9ac728529f592549fc3686d638156633ecd5ca424a554a251ae9122749920639ca911cca472ba463b244a53e4d874cecfb8a8e12444db1e0ea935843a6c8b02d9c5227b07b4d9054fc8c3bd220ba911b55240c54fe18e36c6b549de910fe389de1bd528b0c746aac44dca2ac8777a8d12ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x9000c02040000000000000000000000, 0x102004281e5200100000000000000000000) :=
  check 9 8 17 0x3957e136ef136db82a0e13a247052ac9741dc3493ec9489846c3d8e6d92310f55b1e2a09b91bbe0a22609a8b4e8da46ca4025d073d0e29d9aca61e1fc6d27418d464e94a8d26e2adb10f9a8c95594a4db1cef98a245f8897284487f4dc5513639dee903da44a94d8a30de74907136e94fa44810ef4fb24fa0a926c8c11b234fc4d5a0914da34409230101b507235484d9c4a93251ae904b936e9489021b697649f47782da7d0228d922372911b2354ab4ea36c6dc5436e2a1f4d2749531b0714fc4c324fa48836cfa970ba2b4e29b3a902468649f43e94c749531b28c36ab53f233f848c6c18d1b98b6c12f2dbbd1aab0fe1f5b60a6936471544ddea322a3ecda1567da5c8746aa41138aa8e4618f070ab48dcb1336e52146e522aef82ab51217e1b699828206271d234ea25291102693ec949185f838bf8991d7784c9fcef2a43f9de54c7482864c4e3a2a62a6d05b4392e3f9de8d98a241f6421ca8d9489b11a1fd929f136c725e136a52464243aa62a08d2d8c963ca4a983ba42449f9089f156c7468db4d843a6c8b12597a472110ec75483949f3fc8c132c791c94133233267e44bbe0a26c55936c783813e8d91b94c711622cfe10e6b3ed3ea915619e3aef08d27c914a4b20fe814c845a472154b8626ad0ba1fd925283fa8c3885b35c1c3e91d93937214f84094b1b44c4d852c6ca34fc8dca09133c8c22d3222c91a7cab15645a95931d77c0676771051320a332a64da2649b638671dea32473b1b5531d105276a931e620a32adde28c9b6dd2413651c8ddf053ea3b3d4484db1cef091a6e0e13f1b1361129b639de54c8c6393ef38acf44d84fb243aa6ca98aa35d285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x9000c12005000000000000000000000, 0x4281c5240000000000000000000000) :=
  check 8 8 15 0xf328cc4da810d60899e72135cc5963bc9fb2cfe9911b36dea1fd968d2060fe791d5ea0e73165a8c475ea3b851929639ad1a2643be0610994a65ea3b9b4fe9f2061eb3121f0701b53f133bc54a735823ac77acc494c1c88c55f63e47cc450f455b6871b63fc1029d9f9b70f1bd963b80df133ac840a328cc4ea46b2e2a0ef44cea379dc79913454ea40b2df28b0cb1b66f1967f3a837b2e0e1fc1df2145502870fe779d5f240c4c915439468b22a11a51cc61e81b6c2771541e5e454f90a32528d989de83cee1e1bd0f28e26cb2f83e61e28d3e6b14e29e2a4760644ddefb21e8ea228a8651bc475f651c3e62db077bee765193b11587be5113f85f3bc6f3a90943c1de631d4cb2cda93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x9000c02005100000000000000000000, 0x4281d5240000000000000000000000) :=
  check 8 6 13 0x7311d3987346a7c9b21e3bc5f8a89b839f210790c6c9b3783e5463b26d021252fc3db68710f3e422b217ca6c7c9cd0e1e61139ecc5f22fa05169d121948fb1132ea450e3a8cb1966f1369f8381dcaa91125949c4871368111544dde1d47322d3e437c8389c25d1028728c28c738791143df2db01c5b7294590241c39c3c3be1ea33ab2cbe9301119fc54a6fb079244a6db438ef22239b6c37875338e6cb498398ef3b8cefb05f398f943b6c1d4e60eaef40ccecb518770774991d3d49137ca422a913793ef3127444de3986f87881518ef48b851689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x9000c02005000400000000000000000, 0x4281d5240100000000000000000000) :=
  check 8 7 16 0xa301dd22597287763c540f539a7e4675196197153590ea70de1033d58e9f21cd649c1c084a8e4703276c7358889acdb07f8d84260723359b68aa8c36d1b7aa9c70946222873fa2c9a1fcee1152c9fc36e1e8981fd170f8aa8c1fcb237a9d9603aa8e2adb0fe3a83f91d0f2c8decb08aa8e5270a2d265f1152986f35a226d8771f6ef226c74f8339fc32cfe535392938444596359b73303ab6e627ac3c8a8db32e667aa1e7349877b843a61270c0c1c259338e684a4c36e62cb10996bd54689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x9000c02005000001000000000000000, 0x4281d5240100400000000000000000) :=
  check 8 8 16 0x1970906d9de67919fef503d49e4d3593a1d432d020526072326bd47fb2cea103090eaff4c9b406f798eb0992be4fe9b09d8e8a33b84ca74359d5ea26c1ad3a4c8a326dde6d0964dbe4fe1dc8d9fc17c6db1c6d218fe6b0d63b9f6a344a7c226cb4443d4cb444f9378f54fa25070ff4c841e064d3ac846e1bc224bef5129448eacb8787503aa266e9f51877212cb17c0df290ea38c9612f90f337a24f53fa2c2367d9362a26df2212a34487d9bc99c4444c743ed123ec37a6e0e7cd5c83912e9818ef3b8db444475b688a249084dc865288c1dea87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x9000c02005000000000000000000000, 0x4281d5240100401000000000000000) :=
  check 9 9 17 0x6d0ee0713b997097c9d40e27f092c25f30307f9f9b643e0e1ff097cb2cea8b24453827ceb031dd16990e113e0fe713bd36779d87cbfc459d41ad3e1b536459fe064451d01b5e69b266123e5232565a0427f3107da271d77a8c9b87da271d779fcea1167f3fc0fe7e94b9440b6cef488cb1369f838910db424cf0f27c44d323a91144dde0e6754f8849d4e10ef99a26cb22cfe437c8384ba51a2c4c487a2aa33a8e640b6c45507239071f30987b2cbe029bec8a4d9fc772040ce9b3f833cc502e106da04be7f892a04ce1dce69936a4c1b689948455f6914384b36c43877a1cfe9b0fe20ee144a2c9a1f7071b6f90db94a44899d238636798439c48924ef37c92183a2c7c85145870c8cfe9b27e0629c103949d6469b0e1269334f8708533f9b5368121e40e0e8720e8b1b67d86d1fd3e3ec1b622db5388dc0d0944516897a82a9ac44a7c9b083a2a4901b93e0e8a944ea0f3899ad228b3b86d0ff33b6c11128a533313128c4cf37ca2a448896da4413491448812064a62a7ca444b4ba8928844cd6917983bc44c3c6e3fcf4ea8b0f340916206f33fa6d96112db0f93f8f94552244b2c1fc8b21845954714893a24481a2c8ab2c8a88b8792288b6d1221e41e06455defb0fe1de434889143d12cb036c551107133c3d12db1fca491937778779fd360fb8ebbd9641c3e5fe8945832e521f6cb87cc44f62a98c75b60f944a0e8b09bc8e06fb12989b2c3fe3a3e61edba981fcb26d4e9d422448bbd037d86d4d91140c222893e4cf0f6d84317d0745877a6c8b3fa1c20f033bdf622281a0e6d4d843dea8909189a1e81be44ce070745b85266f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x9000c02001140000000000000000000, 0x4281c5244000000000000000000000) :=
  check 8 7 14 0xdb1b71b03e4de8b44c4d03081d3cde2f8cb0de8b06f948837086f43a6c9f07097a1c9e091a6c9f0740cef3fc3cd021d4ef438d5f23fc20d26cb25243a2cbe40c06f9493d3612729659170711b3abfd2f21046cd5560e6ab0e68b20d0e246a727e3d54e41926fb041ce73f3bd26cb033a1c3849ef59889490f2f26ae183a2cbe1c483883a0d566dcf5f21961bd566d9cc1bcba8b44843cd46f0e12e84099d0e8b13d97a6a94b2c3987322c839e912db25e9488a89e8723ae14a66a0e6cb6dbed2f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x9000c02001100400000000000000000, 0x4281c5244040000000000000000000) :=
  check 7 6 11 0xe69f1b636c42b1d3e1b61ce468acf440e36f551832a0ecb36c8b103518a3459b6f5499150632798e215473d12387a22f55397c04fca4c6fb0833baacaa10e14e6363bec455fe9483aa4caacb33825331384bea32ac419157d863c45566da1c20df6559de6dbd4e689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x400009000c02001100000000000000000000, 0x4281c5244040400000000000000000) :=
  check 9 7 15 0x1bc21c6f42a9c21cde499d41de9b9090e1de9b3ec3ab2d265d09ec550222c385170f116a33284550e855387fb6d2108d94d0e1cd270f042902534f90e48db6c70ff8d9966d82ccc50e1cd26a33a97c268798a8e1070a2e6a37c3c1b70f9da8cca0e2635392136c4d8ff818791cdb6a33aa5c1166f8786f24c9b6387951821ce70f1f644d0329b1c7f8559cd8e1cdde1ea731e5b6a33a8559cc1945f3c83a6226f24ccc1bd1653c3c4f841a7db61069f4d91344556c70ae114eaa342828cc79b9e499a1e639b66f18e22d46810ef1b82066f43df73d11539cc4e96387fc0cdb3bd46750e110f319c28b08aab3786da0d373aa149a10f9fcc4fb0ce40b2c45662ef12e4f889a2c974c445b84f32acde4091419d2619d361e64453665cfcdb998cb0ce9706f31a2e1e19c1d4bedb0ceef5184fbec4fa6d8f3706d926624c62677844c9311748671f70f3bc3b9dea313d559f6c78aa1cba89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x9000c02001100000000000000000000, 0x4000004281c5244040400000000000000000) :=
  check 9 7 14 0xce31dc23850289063c3cf208b378f30f948c770a4c3ece62224c4deab44a1489897c1e4a2ac9b908871264397c1064f65be4890f943b6c9787836d26429125f25d155182254f2912587b6c4488937aac9b639d417d3e136f91550a2473f48490c1c6589f1bd36f948831e2b2f10f6dbe50e09b2ac9498c8470a8d0f09b23a452e32c4565e659bc3aa7c408cb339463988aa1ce14597c20f0f9d9c20a6912230f7d892c3d116d8879e4489d596974988786f8999731065cd662638ab0ce379f2cb4882fa8cc744dc31512399a1e0b26f48817e0f2f1bdc31144974489073c8489c4ee10b135381272381863c8cff8997c1dd224184fa445f49c1cea1119998e890e14588a9e5461c29b63a4c36d8e28d0e11199820c8aab639bd128515640e0e2ac9b90833bbc5f0cb77a4cdb1966d93644bfd463e41bdf7132461bc8955936499ff1513649c1d8e75268e1107908db3ec3ba8cbe850ef8a870c558e871258a8870e69f26e0e0f929a1c4d855c1e423908726e0e712184d91c0b4c6714ba4421e2207565cdc878a8659bc9f83887065458eb3310e3ac84328653aa8cbe1ff2122a7fa8c41cea43a452e9322a0ab6395444d11998e163888c0c79956cb3bd226f2287fc4c44dfe7c91b70c544f86f4884d9bdc3119b9070ef709f3151de3bdc248c451343a24bb2d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x9100c02001800000000000000000000, 0x4281c5244100000000000000000000) :=
  check 7 7 13 0x1b51a41a1493146133219192384a22f5026a3409a6d9aa24c604ccf5fe8a9124d44d0a04f98d1211a997fcd5eb1b02263aff7a8224eb1d42851bfd110cf230637fc6c3aa1441a4cda9b0ea429220c64d9b4858a88d98c31b95120de7524c8e84967f33112f336c25114b87fc4c79c541fe6e37c451acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x9100c02001000100000000000000000, 0x4281c5244900000000000000000000) :=
  check 9 8 16 0x9b7fbd43bd36930633bcde51b2c55a6615713778ab639d40837fa7e361de9365877994445ea834d89f1dea306f89a22c755a140ff8dbd662214c70ab428853f94663bd62203f9c6127aa2c1decb9da4c1e66f459463d4a355a142ac98c4d1b99842606ff3bd46639d65a0634b90e26b111ddcb1b0a52f8f39a8ff26b11729de0a572c6cf33f81fcc7370fe3cb94ef51a2c31e6218e51bbe2628c7aa9622ab2262129703ab94de8b3be661028b3f87f3fcef51b2e3a4d025d96919788131c9186f2ad96918887f8ff729df3120e3bd3655855c451620e89cc51124ccc9190379898cec40ce2f34f90e889fc455263bd3610a9f55b1c8988acdd961273b0c738aae22919681bd3f3726c872ac7f842a2cab26c25cbecb9f8459bc1bd0aff445ca1169377ccc8d887778973b86f42826d16779bd967f12624d3627d56c78e9743fc770879798c888969f097038d83bd114f8ef499e40fd3e13ec73bd26833589199443a5c20e33cfc857a9264444fa4c8563a0cef4d8a31de93146499e477877a064b445366f0fe3bd268327e4d48184a0688a5d966d09aa1c43bd50327c13f119b9037a92e360a391c0c31e771110e7703697cef9d9133aa4cd60ee889ccc71069f22644e22ef5587f851bfe272d036cbe63150ab99831957357ac45968d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x9100c02001000000000000000000000, 0x4281c5244900100000000000000000) :=
  check 8 8 15 0x4ec13e6d23431d1a529365f07090c1d1685090a9491c265e25e8b7f81362290cbe0ef513d4f837cf48d838ab10755b1c971fe8b3b8c709f91c1c8dbfdea750f531848dea6b1ea4543a9b4a542846a64ef1b4f8a511a3fd4af51323a91a77459fc11177cec43b1cd69301d5266f11b7fa0c42513499b6620de511d4908f289a4ca311aab08b2449397a0e2a0919f9dc1dd230940c0909de2b434465e9313f848419033bc251579a227f4bb2c4c87ac25030ee429c4ea0de758388887792cfcef0ca3ac54106ff3aa5ca58e8970fe32d2e83cf43f8ef4299629527150ef8a89313e77c86467f83ba1c27e0e0867f4b9c65a12e7132cef8e9d4ba2148181e69f2669b2548e12889fc0ca9984a22930ef3f90e20d0a6584fced271512d3c9061fe973b840de67f3bd961e4247093fa0c3d5071d2c9d4da9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0xd000c02001800000000000000000000, 0x5281c5244100000000000000000000) :=
  check 9 9 15 0x51b1c266424fc8c27a972265e18e655184fcbca391a6ccb04cd36499466d25c1024d288c689a6824cbe41cc426c83639468913a51a5ceadb11225c89468d24c81124b4b906519b49f3184ba64759084c883319b40fe319bc83a6a240ff4f075338fea325e83268752423f9464d14d9286fa79466d234c6976dc6c38431e5e28e523edc28932840a5c7d840cd63621451bedc243a263a12e4d032d02fb9782063b358da2436cfb41a1d2936870c8c3691b9a98e8946c4425c27f4d3693b299984f89d13a32d0249cfdf62534b06746846d2d073f6d9b465838cfdb620546979788725e8d888040cc49f2f26a65291367da7c24c831f8673f8368fe8319d373f0974e86b4684091b4d132750ce0974d4191b253681b53e20d3a51224046d349b31a5827cda46c967e5304c9acda4e89294d1a10646c967e673f84492e5f03a9332d26875469fd46db91c247f93106d33bbe4611209e4d4c8224449466d0da8d97cc42654d26825e81a6d445366e893691a9731cd6360398e2991d63a24c132979e9ce5f3f008d979b662639ac6d96018e372f9acc488842cf41069d3692f2597cfdf70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0xd000c02001000100000000000000000, 0x5281c5244900000000000000000000) :=
  check 9 9 18 0xef03fdb665cccbe9719619cfe879b68b0e22773f1de7987867106db6387951a4c51836d8e3f9473d1c6069f1264c5de24d8e09f9e9465f12937b2c1973328e7aef8189b36c31ca36d97c37b2c7120dfe750939f83f822e9b3d999be0628c22cde1166f6586d945073d7f9f60932aeab353bc18f3331bfe620e19fa4c31d0677aae228521e1022ad0b358d9079482998ce118e930c729a04498c71bd5685889030754dc24295fe0cba6bfc3f8977fa8e071b9681fe6b1b4fc0fe7140cec31d264db8427ee1498c73bd568523622c7f418ca518ef1bd56a5079499021fd4a0be8b25c1c33749917353bcc72a87d99645a4c3ca8c22cdeab42c3c3bcea08b42cf43fc6d233792e25c7f0813fa8c5187f8da46fb0de1bd364992e26d8e1166f3f88151cf4cb030639b6429bc21516a52884d5034b9164094665146147314d9b6a531845ccc9ec0ca3106c7041b1ca3a8b6ceaff8e93404f94625cab418e265cd4c71b988418e4ff1df2346c2ace2156630e64bbecdb4183798d961969707d97eb61575b418a36598e373588843dc20a370c3c1352e32d46ff196db8dcc44f9030974fc6e0e0834fb6c9b2ac7584ca69a127291d40974fca66b0712e18dfe1fc146652f8e29f292ff81c6e5a196a3035b852651cdcfb0fb328fb4b94655897a4d073102aeb7354ed062ac102659aa5e9e36d3f0204c75b8da7f359bc441358da7ca3ad9961e437a5e9f030a31b737051ccd1b40cc4c654436cde41cc4eaff8e9b43ecde4f9030eadb3ecab848ff07f9fe5a13551a7cff2f8ff65c0cdb8d931878519644905199e7a65055cd4928786dcbd8e551b6228d09f2f89b1b7292ae1222c949293fc0e368e9fe09665c745288b5590e1fe8b98a13351318ebbe1e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0xd000c02001020000000000000000000, 0x5281c5244900100000000000000000) :=
  check 9 9 16 0x67111329217f9fc3aa5c6392137c1c0feff3a824d8e9f1be0e1070752814a99206757fc6c0750ee65289fca391c242432f37c1c9b2d08109a853f8194ff250922064d3fbfcea1966f0de077249464d1c5fe754b9291258181dcfe712145198c32a65fe4d52c74428817f883a053e23b037791d23ae121d2900999fca69b256d81de9a5113e9991c241b61449991997258488d93446d3e529965a0439c6a212ea594c963b031210e22643c99c81c6c9a1333f65c751128bfcfe247110338e523268c7389fc9f029a7d8e3fa0c20667708709fc872c9bcff03c99c723bd3224b07445c2222ef27c19e06889fe526549814d91c24fe77d5c20e469784f8df0941e9a1be3a591218d89f9dc909b651cc41e4fe63946598ebfcea6d13f94821e7e4f97894a5f334b83a9bc06faf944756d9fcab91822d4a4b9bc8e81bca24d1c6461354a0de534b9fe064ec07199d264a90cbc4ba5e6f83881c7419e464b9d5fe9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0xd000c02001000000000000000000000, 0x5281c5244920100000000000000000) :=
  check 9 10 15 0x31e128d097a7e12879b44681b709949b53f230854588b236222342632f26a2e1ea50852949a22d1a21c1299d93c7e9f3688b4bc9f13f2390888a7d8f07087bfd1a4a41a4997f9354a0db84a368d2144ecdb1f8a610aff8d9b41c62210aff8da953e12d6d92d5293410f52becdba18db0ff208e23fc9a94cd6366d4b9fc0a58784c4db0f77cec41e76c7358a5222879fc87a5df61fc889fe6d0fb19cda97295b693063b6e5e0da2424d4bb6e361265f0ff499b436a3a978780977d9b73f31e4b2f0976dc8e120fb2049392cbc0da9f25e364bd1655c844f926c7839d49f84b9b65e6d89f12edb07da7c1c53edb3fa64ab91852a2c2ae460714cc954b3504f63b3b33bbc4584b09921e6afb22c9e9787887bec278858d89f5592f4591b13eab1f697368a7c942049e9787cd443c42a7e3643c9f5591721838db0116a59a9ae3a08b26cd6360fe976da65fe9d09d8784ec6cdb7f90f4994623ac913a6721e7f21e889fe222ef3fa0c444ff979dc13a839789309d55a0e1e0838ea4dff3136887a349d06f06b2f87537a0e662766b2761e8b09fc466690845cbe1e938384452624cdb4e9c438823a813267e4d3a840917350879c5323aa0d3a4f08792e7e6d94623438a046f106db3f8839dc8b106475113691d06d20a0e1e3fcfc4a622db499952ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x100000009000c02001000100000000000000000, 0x45281c5244100000000000000000000) :=
  check 9 9 18 0x55ca69a6d22a27df63588ab1c6d558c743a348d8439ac8b13eab89845a5c4faac1b54663a1e2b3b0a59d8469fcc779852a8d561348d0ef918519354b412444588b8dbfe9a0ea8b0da63aace218e6f43cb44edf61fc5d4d9160da4b2267f18efb1134f8639cc87b85f6a703fdca5d96a2cde025c54e54fc6c3a88d9fd3efb07f52863bfc3f9b53e9b22c6b41851c3c51829c4dde770c75293a2769220ef922ac744cef969bc8987136822c4cba4ea7d56852262271d1dee17d87799d361cc3a8779d62a848389f74b8799db612977828d164d89cf40db9499cc787a268a9b49781c4ceef0e551a7e261355197c31c2966adb14aef9b8e26787c76762261f7138e9f33b05d248fb22d4626d8e7504fcde26e19681138ebbcea70bec9b0879362a07521c9a94d2d338eb6ca6d2423b33458e17d9372d37887a2c0be733694687bec4bc1c66a5352f2fc3e76db4b86399c63a1436d2e3ec8794adb21cce4d02cbbcd63bd3623b0f454fb6d887b6cfb4b88727c8aa6c29b6c77639b50618e44c879de52cece1338e66b10f9aa2afb08304d979d62adb46a4c999296d838a2c22e1edb2688b29d0a4b444d164dc740c69b338729c516753ccba1d44551b25a6c0a62092cc623a4d6da9cda0ef1cb0f37a2c459261de9322e3a850fe10f4547f3b499b433a750643d1d08187a2b3b23af308e8a387a4e7622a6f799b484a7417d46488394df0f45828d2997c548aa521be3b0f6d9d52e06d3bcd4175221dd2e6f558ff0ff498ff3f947130c6146ef49c3c1b6674994e05f9a98cef518949fc1fcee1cdb6972ac1562ecd4c625f3b6da8c5e25f3b1473f92e33ca66e0e625cda3fcfcdb4ec551acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x9000c02001000100000000000000000, 0x1000000045281c5244100000000000000000000) :=
  check 9 9 18 0xa71364587f1de3f0db3fa8d3f030fe206efa68ef36e2acb0398fc3c99e1e36d8e3ec8a9e5469308ab6cc708b99833cee1e8abbd2618e51c4c3389b6384d9f66551bbe0644c9f845bbdb70f0fb0db33bbcca4ba8d96750de1166f81a7e2069f28c4fc8c1b68331c55f622c0c73c996769306f819133f881995469f03937845c3cc7419d463946ab77a140f2851d41b693428eac7204aa14c4d9170312e1b67f298cecb04d9fdb61034d9fc8b51a040a633c3c6db1c3ca8c5a930ce22cdb0ef379b6cb87889a4c4dc0d8e0cb7fc4c3ec4dc0c4db2cca55bbd467508329c8a20c36d4e6f0deab24dde022cdf4d89c0cdb1162064ee1e51d352628cea28d56efa0832a4cab88a163a18e93040a6cfe5319c476064558e24703519d5c24d1157089f1c28b1acbe15622c97879544589b2ac8b3792e9165827d0a49c741b6854466e1034d9fdc24d18e0938aa23378e8a37097c21e970c6a38e89712e559bc7f48b2df61c32308b9fbfc27cab1fe931f2cb488439ddc31509f3c98e24c459bc872ad221167f70c444595648d3f6391510e931dc8ab2dca27f3381c762648c978a4c8dca4bd97150932ac874883ee7e55cb431d265195723455c31127655e1e65870914878193f8891132e2b1d7797409f83c44839de1acfb22adb4983ee6b2965c3c24cce27c877d81cdde3f559b6c72a891c4c638899fcc781827d471349ca49d8c749c544b89d8fc873f8454b2ef518ab63c45c28d23a08b89b844f833a2cde4bc74fe10f22ca26f13eab4289b039cd52e8d2ad969d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x9000c02001000000000000000000000, 0x45281c5244100100000000000000000) :=
  check 8 10 17 0xf941c9312e296220971fcbc499166f839344f9114b89352c74529222529f3f83ee0e4d0fb83ca43ba1d266d21e83a740fe4b994ea4e86588926a70773f86f8384251153ccc42532c70219a4a27f0db8187d8ee7f063bfc6fa6be49784a0e751061b703444fea52683383ac0d113f814cff034452e36d4a4d8e83bdf67f394276a512e8721281bccfe49cb4236ff969092441dc973fc7606499d4ba212872ac55c742643eca26525cff03252237293cd4a4c9dc3bd321fe993c88741a4cda22c36cf9849fc2426f4b91602945e4d289bc3ccde973fc0c3aa4d3a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x9000c0a004000000000000000000000, 0x4281c5241000000000000000000000) :=
  check 9 9 15 0x36d2289222509ea0de91448ea8b0889cd1248a9c7a864c0d321113d91148df689538790fb8888b1acf23287dc4512529c42d9f6a74f8990de3ee22a71119982dbce268ba19fc999033d822d3e2965e6b8383ba067b3ec2f8db518f653c143b8559cd3f07918fb49453bd61e0a718a2448956770a53087da8cab44a862a14264883c8d114484fc1c891564fc8cf349246526228a8791431579a042467da262a878e988b96a210f3d9642854a1e4be11379a947b3f8ea8b089878224f63a964e52fa8c3f8fb88a9e868d08d0f28135881ccc24a799188d3b9d4a70529acf2f5285fe20e812644445585b38c1cd6790572d9428b4f843a0421d024899419df21323a8c4f61f66748c2a9034ce12f91117da464444164b233fe067b26887087339b488a9488881c25f67b389e4fe9b0f625290a84f507b0eec99dc454a8a8a11293da344a54a8b519132261ed2246c440ee45c4d4aa1558791234688b40a8c1f2873c9028aa6c3686d81a6410e738a826d0e797ca84ea0f691016e7e6789a2c07b88c8cca22afb40d0e9b3f91512948bec489ec0778ad6e4645448e065090f1d4a5117da8c5291d87a2a28416cae6728e268b0a30a3a49dc51a840ef3fa293f8a8a32467a7dc464623afb878530a329a1c8b0a611d2dd1d467789aad123243682ac8e268902da2482a6e46224917d81bc7b91a268923557113d54eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x9800c02004200000000000000000000, 0x4281cd241000000000000000000000) :=
  check 9 9 17 0x2242267b338e12fa2c1945f3ca7c40c774f8a50cb8a9f2529fc7545843a2c499dca7488499dc20a874ebe54217c558f27707b2f9f209bc74f65f509568b1156d9f61dd569f448b47c80ee2ae2282a26b67b9187cc44499430f1967cccc252614881e4913bc1427e0b1113ef544c8db6102890a144c8d2912221cf244c450f7d8508708fa489dcb689051cf6770be17d129f21cb68b0930a18aa1c0f7398e8a1949de8e1435f07b24cdaa71fc9e85098522499de46fb8990c0ff033c83da34818ee21ee13da041847da4cf6a10a1309037d9b60f6613b8db53a46460653aa4d1108d0877d9fe221fc3fa344ea1c36e52fb659e41dc6da9e2210e9d6581c91b2949a44414914993a10e473c8cb13a9108d48c9652a18a8117134993a5b11110ecb3f93a7914e1133390e5b49996910e10cb3390e9149843a453aa17c84f829cf65b49942285567dc4c12650d140f25f9ec0cf501ec913bd16924e5eadb292ab91c142731348d4216c28f3d2d9ec9e93d93bed23819962470540dea74c749b8fb978ab4164e39448b852913e1b60adb3ec4faae467cc441b6f9938db2ae461171336cfb1f66da352641436cf21dd5694c8cfb8881e6927b253133ed424143ccbd2923afb65c5512590284ee75102a71fe4624e919e448d4f117d8102773a8ff23296069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x9000c02004200000000000000000000, 0xc281cd241000000000000000000000) :=
  check 8 8 16 0x7b29453996f9394798e540d12bf0899dcf532d161dc0b2752268745b2df20a516a2dca10e6d204448f3529027c97e8b27c3e4ea12523a2c813d93e5299727819e4206621dccb43df2514a523af51ea65bee064fb2408e7f3fcf624a7f40909089a24b25f4f85f1923ca7c1970f3390e1ec30a243ab243fdea792f88a97c894f965b60be7914e196253033d9fcf224ca74887b227030f2db44965ca8d0828ea6d3c9420eb233b881538e504d8494b031022043fd96f92951607f92cea439b4075919b481269eca5819e4fe9b02fcf6594088107d929186265b4f8fe8948e0607f2cc4c9490f91a441ee0a4c61e88896a0617e5949ca41dd231189a25ca24624613251430f40c0ee814f89122407f1dcb33b3d87b24516935f9560fa1dd22bf50c4df2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x9800c02004040000000000000000000, 0x4281cd241200000000000000000000) :=
  check 8 7 14 0x3844d83fa6cf7230b6102793253f3d83fa7c1ee7a8b448136799c9333d91c7427cf213f2344836c7523648891927b0a69f037a24b6224449bcc93da2e061123e50e5b1ec449f28b5081033d7c96c4759222cde6d0e1369167b49c4c0de7b03db6d1649b2ca194864849bed967b0937a8f544cfe3a3d43686f3da4ca791806497cb73b22cb33d7cc3c2c81eb3f2ccec928df033683e42464a939383dc9d933b048be676db40e42242a1094be4b29312164b2c6582cb246f4990edb8787f0f91b4b60de6d49956910fe264897aa9c29db61eaa724c1e5ca9b369ee47051f221c9f26cf20db2344843be421c949bcda21cdb7ca452610e55ca4439568912f4395679658fb12f37aac65a4c9b123a4a044382acde3eca51d89a2d4315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x9000c02004040000000000000000000, 0xc281cd241200000000000000000000) :=
  check 9 8 17 0x16c17e912db94db0892da9c3e5427285f112db3e47cb94de06f8393c25be4e55fa2c22a5f2c9056483d8489ecbf45a4df22449907994b2dca7f1122fd262fe060591ad22649bc40c49943131325092524d23077cafd16264494de93112a76d824cfac9035c0cb6894f88b24c32c9ea71564987ca843e54240d125b0db94892a26a124df244a45166f01233b2dbe52620f0306736be41425b7c93c224de1bd269145afc4583693c8b079c25020e5125b819269f38835c2444a7c3da4c1ca5b45b2c368379b45f89499df3134587d87cc4d12714fc0cff270509be0e3680b7231ecde3fa041e64d252913787504d16e4a6f21c3fc813d90e3787fc94e23fd967f3c9b60606f2acda9103fcf725819e5ca122509bc7a94240d0e0da3fd97253d4ce796d845a4406f93c250210e4f06d269bc40909369fcf202da064e919be0f030de9306dc950e2471512145c144951707379fea17ca6c17c4a513489bc4761290a044a5092d816e52893793f7a837ca52183a2c41c2fc24e223b0923a814490903097cb68937a7e06022cde718981228b27cdf1381ca49972889045c867a03da24fe8b0898390940a7c1223fca521459074f9be270308b2f8fe4f89e8e43f9ed021fd220f68b21e9137a4c21c94a2e2687a85f2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x9000c02004000000000000000000000, 0x4281cd241240000000000000000000) :=
  check 9 11 18 0x2062a9b0ab44a942254b030fe2ad12070a7cde52ca6263be0a4bc27c9b3bcf244c544dbe44a4ab74a9622112a52527b070a253f1b8196c528529fe363bc7f448e224b1b1de55c4d32771139889d84ce4b3b89cc6522770f0da10f338f6368e653137c8ef030cc62601ee1f312d87b5fc4d257cb85020faef05f2526f0f6bf89a22e144887be532930ef44821df2794d8499f27b22532cb046a9c48dc224b2377a26ab36e2224a3a54e8d246ef26c53936779b446cde5f8fe77a2c07f448895fa2cef116a594a47132461372377c1429e7e17f27137238a8ab21c22516bf8985fa2c539fc22e2a8d26dd2089a1cf67f29c14993cecf644d565390e8977c44252e14488929470a527b3f837be57e7781fc8989b84ef4387f4dc0cb6226445de8911b388339ae4a7487f132ff0e144838652613dafe261fc8977a2c204fe9b3b88d113150793f821e7f45c4d0311677a240a28b3be8715378879c49b6dca421cfe5381fe77258a88711545956ef44c440f729264fe1bc2d9fd4e40d36f9658829c41128729c8b70c3c116717c8713d94a7f0226679dc8dd21b48943bbc94889ba491a4a99368e1136389967f3fdf265038c8cf9938fe116879ec74a94222899c64e3f83bbedde3f9491343843ce2db246ef82894c8c1df1391a2487be5c26f11620a19c5b8aa53492c8ef22dd21dd4a8d016e267b08e8b3ece212588cec7d87d8f60862d9ed1713444e3294164e1f32504a69a593d87722d1224a5b06f3da2df31370afd2691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x9000c02000440000000000000000000, 0x4281c5245000000000000000000000) :=
  check 8 8 16 0xe5156ef26c7ccb516409a41cb3b77828b94f94fa1427e0e0b6499b481a053612693c1c25d3626c933fc0c26606811023ca7d7e06d9e5371541c36cef3693e2fd329303ecda9712e9f8382da5c4ba7d7e0499c532bf3f9de3e433812e52710fea3369e537033ec9422dde25c7f07f45a249aafc94a6dca28c22a7f45a249b6d845c1c1e5cabf4982666b071927f3bc26a7f3bd1649c0a23897e9a8d0e538864c74d67f0f335a8c1fd468b4fa24224fe24c9aa7ce2bf0f6474e509e7d0bf1fc1a49e7d36903253c88b44a6e07011321021fc25ce2bf4ccd403b28ca4e21bd1640a6e0608d0fd13354f8389069926a0837f9fe370108d448494f27f3fd37036d84cc8c4d88144933331233c8894a4998ec0c11655a66764ec20d327b132ab91c3ddef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x9000c0a000400000000000000000000, 0x4281c5245040000000000000000000) :=
  check 9 8 15 0x193354290f0ab42bbc7f26e7623a559f2e5969343954e45489cb44fa4d468d06d4c849c1c24c7f36ca4f2222f92654e20e7926409b2dca4f2931f210749849c1d37293c832a4d33033ec947789a9c5923bd120fa713bc9b9489b0ef329f41e5371d4c89f24c91851bbc7f8ea24133238e820e7d949e41f4fe9992a6e07010909a4c61167f045c063a87bbc8d028cfb1d444da2027d908889b52607d81c85113fa6cf213e19cfe22c45c050377c746d911468fea76491122230864935015182ac9ac9428204ce8b266a73f8405fe632ad360813ec3c0a345c3cd64dccc37c0ddf1d44bd41f69f428405ea7d05f10b117aa0e80a25165384d1ea7d388809ea1e4998e87d1bc899dd26475154451344a2c2250a4884286344cbcee45aadde4041377d98cceef10131a7c3bcee934d8a718422c1dd169329e6b29091948937a902692251aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x9000c02000600000000000000000000, 0x4281cd245040000000000000000000) :=
  check 9 9 15 0x4cbd5010819b5320f532c8ceeef1d213474994da2047fc04ef3c9327f047606991d28535849842bd4d703394818325eb037d9dcfe04c9fcdb03394404fe203038ea0536bf0ee1de772fd364687cc544de531103b97e4194c0cfe06d9f2473f994bf49849b6c4d8653f927030939fcef3b83fc0d372109b46b96021de8b1017f9de9b2344584d9a5ca39426dde72ca6222348b0969b819fc1fe76937489b0259fd3646c0c4a4fe4db6c26cc64765255bbdea2fc7727c80985020bf3fa4c0fef33b87f5f93703055bbe260bf26c944957e779372981ba44d6060f30377bd43c804dc0cfe513cc84ee7290213667103779dc12f033b8ff7a9fc4b8ca9336c05327d04fa14324ee7f26c27d26ef8e8394c64fced1a47426d7e5591ae53e65a0859bc440c93bcd48126a6f031fe0fb9a936638eb6c48e1e88bbdea236632228988146c0c23abf3fc9a0635f9f4fe4d83f9fe6327d1ae50ab89a0611b3748cab88bbdd211546864c0cdb8e93e610fe778db46a041365b3e89b46b960289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x9000c02000400000000000000000000, 0x4281cd245240000000000000000000) :=
  check 9 7 17 0x136793ec043e84c9fd36e903b90a4d8e81df1d319565d3e65a0f27d808156ef1fc9a0a33788c74318853c9567d74a247c826434a369a71809134543ba35d29104f9c5ea1ca8d08d4fc0c324e2f53e841cbf268f51de3a630ba0fb294f81f66b29265b641df2715084b5b64f840c0d7e06d949e5360f98acec25c0c81a64fb251e6236772fc9b7291b6d8f3236bf0799c47b3ca6e0701129728bf03e83893cda409e64a9b81ba419335418259b41327726cfa5fc6e0640c7f8649014cbfd071b6dbd4fe1ca792023e9eadb0649f24f8fc7f3887703f6d9fc184ee1edeac93e83d62226b257c9c47f5f8809dc7c8878fdb63e53e7150cec8080ca793e8fc7b3f83950305fc0d9335368ef3b04960f358190172bec3ee0687b6ce2193353951b291035f85fc0cee7290f6d9169949855937251118db945092d11d7fa84ca4d8c91424c5924cc6c1b63b017ab6d4e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x9000c02002000000000000000000000, 0x4281c5245400000000000000000000) :=
  check 9 8 15 0x32e1ef9036bd47ac04f944a7c1eb010e13ec853e2267d7c81ee0b2306d91c4c7a81ae272d3d5129f77a8c1de65a8c5190f65c94fa2243bd16519dc5192ecb80844923225df1374b940eb2d226461129dcbc3e85328e2680bbcee020e46ef89a1e8911d44844a7e0ee942b1c018e0e894bcd53e778449dc474da3e83ba247d42bbd8e0e224e6d7c8879b58e0fb3d77a24444fa243231131377ba522c926a1133eafdf20f7130fa48c42c4cf605b428ba7b3a85d1f448e2a88bec48e3b13449ddde3ece114c9b0429293e98cc246c1c41d0a0ef3ac8d0796841c1c42b849b0a391a26ef3ebe48782225d37a0e664441bd0653c3df60ba792153644c28e627ac7420e0e43e265d22a4551d899ea7d709232471344443e7691a0203f28c8ae989c74293238aa1e0a32dca494ba6267d7781238abbcee7346a258ea1142132f50dabf38826506f5708690e325037afd4244907226bf38837a2489a1ea170a2df22fc98a2413d7cccca344a14091c24da839c40b6459c60e84a266a25c08322ce3358dc1dc2f54f84dc044b91689028d16e144a1443c87a251acb7292713e1f48964c141424f22cc93dc3c4bd429684193c7b7a839a8444839a65ea6d53844a142260af54fc8c658659b4a310a50c8e2a4eca132e1efb02d9c4a623ac948c21cda459a44594685037c54b2a144c4dde9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x9000c02000800000000000000000000, 0x4281c5247400000000000000000000) :=
  check 9 8 16 0x809964a749b4226cb07d44b942f9fedb3181ed12850ce0db010473da25f66da4c1b60a87bd5de32c2471396894c8deaef06d918850daf584b6d1aa322626dd211396a2489ba50a3bc495fe9b36c7f9de8349b1c43d9621e9312587a02cb728496129321292a02cb266133929b61213592c251b46bd5b697082b2c32d33012124c47fc6d1146bd5b6046e02cb0fef54c898c541ff1b65c04368ff8d88788bd51adb518749a46da4c77a6414711127314480da892d83da252715445d2445ea8d63b24659270ea42cb449d1294c7437899389f5b63fc8e82cc4481448444b2893d6460c67b28a1158996d1a4550f11b113188d40a25f6ef025e36ff3d8f93ea4e3fd1a088be5265b222222893d6467b77b6d460ea215c246c8c3e88121451a34be43ca3113a49293e8998ebbc8d44bec7c91a4452251b6d8ea11b64f8ef089bbe629f44826a6977848e2af96d83e4a26f1f27f4fa250a0872351203893d2f0f4ccd41258ea652e810993e87f9c48e93d8d9fc4ba6e0211b33bfc8d9fd12db65851b84115414fb2d96512ef11a2528925e021ec9391a246ef51a249782b6d4243c43d32099132709ee970f40c8c4c9f68da7c27c1b612974c94209a991020da4fcd53227e0b232631b4681be46814d8224fe224ce3d9470577b6dea9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x9000c02000000000000000000000000, 0x4281c5247c00000000000000000000) :=
  check 8 9 15 0x36c0431ba662085368fb3507d90b853e236e923607f649b63b0144c0ff1d7da5e0643c49c4c0933dc4e4a7d7ca6422681405123d4144d2891f516040c0513030818a9f208181c05128b4da7426424ce27d3083ccba1f729498319747d44cd53e17413e5b29a4c214154ba892d98c0ea6713f0707538c6cb608da7c812dc75f620f114848890220e632da249345c9c23a630b67540a6e060eb252432d09dc4424445a4cab252da1e5d016d27259d8a1c1d1622d367d7c8499f4204b60fb1144d162028b4d88123afb0ea9b4bc0c384ea1d43ca241126389a1ee124a9b2e84486145c4c11277126489ec8a84749a2e26e126cfaf95189712e24b034dbe4206974dbcc0be713485192717ce3351f2839226f20e9394893126f920624c6f7cc9c1f26f489469b82a2d3aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x9002c01008000000000000000000000, 0x4281c6200000000000000000000000) :=
  check 9 10 18 0x14a8f063be4c21e5368d04ccf49a09a94d0934c9472a651a1328506f38a3537011021032524aa93783fcc5320fe794a41c5366f0a99593626e03098e8959e42094af9020c94f24c5526f0ea0c6829848198873105308eb2b26e4a80c2412ce63788498c733a9053fa651a950ea1059c9532328e3a16c3e4a334952750a93a9bc0c677c449cc15f2614683d9847f08f3994620a4f3d87c92b0520b310736387351a1f253a87b3fa353220a0693a98c9b4b9ec852656aa104d894a6c71819ed2e21e7f0f2ef20649e56930fe1bcb5848b23ca6d622069a9034b90f49ca43be2af95289716a24d463fc55030e295937091e42073d88861848a5023e773d30a8c51a4c9b8a8a325c51bbceaf9468234ea58a8c3bcfe588b13d9353bcd64ad261fc8d3bd470f0b3094c83cc941e51a495de4dc4416e4b09023622f940932234468991e4c72506335846be622ef3b8a31f258c45094dd049481acf2999282c646f3071949332584cad2a0950fe9992c8c234f63fa8c28cea26d6a1ec8d099639467592c0c4b9361ca750ef308ef3abe51b115082c53608d3d9c4c99ac7c1468d3267b1b04dbcca334a5264c74136a129431a54e594c944ec2553729ae9031deb124c7f9a8951fe360d63fcf4588fea324e1e992529788ecbe6a4bd35468a32353709809f412b29518254c3352a532133295a88d05a9a4c29909947aa44acfa9307d4c91e46a8e4a2643ec6c1f5324793723136153256396b1d8187d0f20d2750ef479367d588b1235532508525cfab58a834a8443d464dac48d24610aa10a67b3f91f0ca95469369980849a143fa6418d464c92e8d0a3264ca2349354a3c28d3e5491a4ca5413f2335848cf66b31849aa449a565210aa94ca6e12dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x9002c01000300000000000000000000, 0x4281c6208000000000000000000000) :=
  check 8 8 16 0x4b91e3f98c3f9de8703498e027ca342a4ea1a53a0ff3f87f549d5261f27f08734aa51a254939294ac7494b741dd0e9d11f415f28d30c941849d0ea973d8890dd3f90f779143f912e5438319fc468fe9308dc04c618d363f9de879980779d4f7113fc3fa7692690877793729011b2f31cf49b88be64a7d0fe4d9520479e47f54a4cef2361e2467f11292bbc22552932461366377a3622fb10f2f84d4b80dd22c7cfb2fa249d3f8971fd3613a13a7f3bc8a1d5ca6906e9fc8a0d27d0fadd31a250eb504a9fcbe4d887ca47fa1f250c61fc9b7283fcf52b013e8730ea950531358da24c687087319fd1a0873fc04256021ff253ec6c1866a0ef314a822ad50e07f224bf353ec3dba99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x9006c01000200000000000000000000, 0x4281c6208100000000000000000000) :=
  check 8 7 15 0x22aef1028d102455de22af30849168a99274fe54a24831153ea4a8492910f157796c2027d4492a4c897c264e02253e411f647151ff1b0fa1e68912a9f21e84a648a0fa990fab520d3b1f3f891c943ed3a44843a256a2532b2531b24b2311243c7cfb157783cc544ec2536770ff3193647e021528f47c1369d92bfe121133510e9b0fb44aa63b0310f449324550f3e8770ee9521e8f9e4973f83e9e447e124247d8aa251a2341e656950469cc6d84a255293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x9002c01000204000000000000000000, 0x42c1c6208100000000000000000000) :=
  check 8 7 17 0x23420a999e899548224f7373251a5f03ea64a59489982a0226552275361f509264c94699c3e8309fe4b2651a4748a4749ea65921ed3a7f07c9ccc21d4fa1f27d27d057796c8081d52e7d8484ccd4404fa43c834c90f7d9fc4ea6e760fa4c93e7920c9d09d1b86d4cb2416e7a4e8a1c960282bbc4ea6e3e7713611a753e88d1363bdf2949f43d83fce4b22527b2351d4495209f919fc8d64bee7a1de810828d08a425024f91a7f11a1f2ef234a99e8413e4ee329d64b110977f93d14a84c051a04ccf4fa8d23aa93a8809844fbec994493b030594783e9fc8eaa4f213b2b0793f83acf552fb0fb9ea65923ec7d2621d61282cac2fa251a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x9002c01000200000000000000000000, 0x42c1c6208104000000000000000000) :=
  check 9 9 15 0x479a54a6110947932b11034cc9c4c84b99484a7487348b1888974982c5267925cb50ff3ca642ca74ee7f0fe17d261e4998d947639028d16a2756227af911b94c3e3e21c246f931a34b188bbc4554a4383f9deb52053a07f349b4770b24a622ef205629b09f8282356b3b878811362051a7d2061024d82a64137152c902b58f826e0654c7420420e46773fc5416592102c74684698d3654c45f648c40ad4fb22a2d60b1f0690ef2331a5224663236874a4fa0d2635ac45de474264be419fc3fd6a4ca6c91840ad62a8d09a0649a5024d09d4c992833f9de7710584841ad4ef09b5ac1441c265213b090819e91a9909d4c8994d9de46ad49b1f11d2e8da3ed52424269851a9398a240774cac4933e825e125d19223e06499b440cca7d4484ea0c4ea240c6654481b512616493a69052a3c890fa991790f0da99425921123ed93154e9dc3c83b9e4fa933f84f903479941fe3623e06499f43ce368a91b818fb4984cc6c47c0c9347cda2128f4fa251a3ec50e4a13182a65124a44ca24fb1f7788d3fcef13a7f31c0fab121d1e3f85713b44a1e3e4e9a47f8474f2fb2647d5893a770873c88747c0d3701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x9002c09000000000000000000000000, 0x4281c6208200000000000000000000) :=
  check 8 7 13 0x1259d90f5098d03081a54a130a7c4961e8a81fcf246c943fa64ee9313e3f91d1290ff157c8f32507935c04fa405329b0286a6799fc8d41894c0c9f09921cce2228d11a425321b50f1f2784549b31375fe891321429f266660e27b1429f2964627d06439fd36b5109133013e87723a87a252623a0ee933ec9448c42a7e6a1331f49c04feb108306592c0d2a22a8524b036e83762afb424993f88184d4698c234de874496211d47b7423edd818fb41a24444de1d5f61d447bed06a14f8214a64f51edd04cc3c46c2656951030ab0f444dea1081cf63a87a224c4474dadd0e68d44612894988ec0d11089375024990f0911e3f842b74892853efb09384a6536a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x9002c01000000000000000000000000, 0x4281ce208200000000000000000000) :=
  check 9 8 17 0x2031540c81824e524ec0c4981de533b7cc564a1ca4e9fc1ae3a455ca4a9e6027d01b50f013ea6449843974de4c8e50339be7a10e21e4a4e9bc47bee3b0304090e6f23e7b110974e8874a91226447a4c856ec26661270914a20d26264264de934ac9410f258191d11e9321612dd36849c544392624b1f8a933889bc294938abec990f94a888883499b424ce29d92894a4dbb093faa4424fa0c6492647fc743785184a74848ee81881264e64e8f21e499424da1274d09337a74993f9f64a1378f9b41b4f224b097d8369e4ee7d09d9b69b1d07f418951b61207d949bcd29d8089ac043ec7d274ee1fd271540dbab108188fc251a6b1032884bc0d4a06928c251a9d20607f9dc545890f1134837c0c772942924f9d87f2c62212e4f47e06699484b8694e9441dca2b12342066b9493a87849f64a06946c541df3b34a1d0520a99082934f65904ca144bc4503279117798c1bd323d8829b48a86720d0e4ccecd3314482741f44ea1c9f3b3488742c540ff23a4c243fe4a3ee3b036e88ea5c798878891d829fc7989283d9a50e4f81a0a9d50ad480881a54a122a1b47f3ba4e4a26c32603157d826c4d9de6d1de9d92a540ee7324d2a4184cc7c1de4a7da0dde174448953b9266d4dc042660206f8f9fc4dd2681a6e3a04d954ee49c9449bee2add5884e9cc95936930fe4c6661b6124450324df6890731fd1d84a2a0893ee53094552609b929f71d11d7d84dcce4b0981b748e91d81a220553aa34dd92811f0399c75f6a1548949dd090fe9b0949e7153f9de21536dd06e9c47f26e524ca856a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0xb000c01000200000000000000000000, 0x42a1c6200000000000000000000000) :=
  check 8 8 15 0x2930915f270185273584a0a8d0774ca125395e9b23a17e5f849fe57b84426624252a455ba0898f8af84984274ee9915eb5808b508d848bf4ca244761225e4e20a849851a2650970a56569f04ab763a049a248da86631d04ac75fedd5384aa4e12a91c20bf1d3e84dafc70a7d325a8e1070a3f3d949f470a65094a82563b351328d26ca950810eb5449520fa3091335246e12a44ba1d332b6e88490f1d0dd4f95f2704aa263e578a54253e8d04c96b358f82ba657e9b80c0c1367d9e893cf62682a1226c44cfa9909a9f656a750be48e82be467b809422842be63092131544d1a0a78aa2684a068921217f1d89a55c211a4252b3128552c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x29000c01000200000000000000000000, 0x242a1c6200000000000000000000000) :=
  check 8 9 17 0x8d8aa8426c9d5887d115af96c8344925113130890f2349d6921ba8994c55420454fa8950d24069319021a4b27098e5b4dd121c28929d2b3d8893704da54899ec4606ef1255f8a8cbc22652e1878929eb2f2521426997c3d521ba8d1094a9bae10c60952dc751170ced2306d1e8f24bafe0623aa1034cc542a90bf43cb6e1235ca931ba4265e0fe2c4b5275de5490509919c2202b13767627a950494ca9546b1e2237491c244ab952608d47c9cef02e93b1d2c98e47602890c98e8a577852b1d094693d70a541128d2a64612b231393680ea951b68e5b49902e1112a98eb760648c36b1c6e81ba6d2f83cb752b3b8e8dd0324be6d296771d5481b5ba1e52a9370c0dea9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x209000c01000200000000000000000000, 0x2242a1c6200000000000000000000000) :=
  check 9 9 17 0x25455c7f2b18e8909289728d7cfa0513e9dd6a9b14211b9eca43d6bf253e8a120a928a19cbd5271ba8093a27b057aa4a7706b3e942974cbbc3b83098d1a12731a6542235060ae990654c9023eac536af11d092b1e228d0b69b2a51e8715e2bc6e9350f54ab855f2395812b4398cb725030a3d1a4c895a34faaf0b60da991f63a12b3e84acac6b4cc764ebf9da4c7a893c760213b1d23a9511d9dc0412a638ebd4d695836a54b114a8d1eaa911e23c7abbc52a34c3239287717e4ba246eb8444aa48d01d52ae16e8a991cac374ca0b6891d52a375c27b8484251a275ea0a93c8ef23385ba830c910164bd491b74c63751a09d8ea0c9770a240f26b918896486ec8dde2251a23a8370a553223c4cbbc8d132425c277b756a9f047a047d3692e4ad263d42863a047be4b6a52d4fb2504cc7416d267d9288ece5ea9504ba6636dd3082563b2b29edd4481d52a7d07572884cad8e4082a3492dcad2a12b1b50c9411f2584b751a084cacfa7aa54dd7089707ac74dd35a6552109444fb4911d4cbd43d5322642d9dc973e821d4a7d5888104790e4b2d97e7d2d53b251022fd322649d2c4fa20411a4cc8c9a2053b258484c88726563250bf4c8f65890f2b8eb7536ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x9000c01000200000000000000000000, 0x22242a1c6200000000000000000000000) :=
  check 9 9 17 0x24b351ea445250f592a5c4de4aaf3e8af24af50a124e7725dea57c053204ccf6a70f53bbc2226d5393218c319fc3fa6c50aa5010319c25b448a950a032f728449531f0a53e96a4c94f0107d5083ea9deb1177a1c112a7265ea4151a414994d82d86e9e4eef5708dd26a95040a5e560754b992f5284c643a9d5201367788c7cfb490a153cc410e69469320993a9dd2a0fe8d47543251423b91f4685aa5ca70873e932774dc05caff22213d88cd443bbdea0ef80a0c3fe5677a564a2031d38446abc808404c6651e4bf3682ca0d3af54c852bbd6a9f0af21e3fa543f91aa17c88d0a187a3e2355e991122251a70ad5ca11f222772be7a7d2722855e9908fa549d9e88fcf49d1153ea8512a74adde284508897287d63a344caa50e394bf11a708e15f9251927723ebf4a83f9ed420e11c2bf929f41dcf299728890dd878254496ba7c9f51e5b5fb84a963ceca388726226676e18782249511263894ccd2a7d2d8254c73e9bb250953da6676e15f95f2b4989d895c8e13311069905fb1e76046cedc32b246ef11a4ebe64a1234693b258488e9dd3295404205c2212e14995e22484b858e1ec4aabddedd4f87b0b5448893da363bb9444a5663a340eb2b0b67713249afc4ee565fb944c88749b1cfa4449d8309e4ee26414a79308ea7d5fc952a04cc9676c76eb84474ea1432b53aa5ff13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0xb000c01000020000000000000000000, 0x42a1c6200200000000000000000000) :=
  check 8 8 14 0x36a64475bab10849f4b61f562af04b9261282a9c3689915f093fd2a41c83a64b5508b515f070b583c55ba29457a650906d42a9c578dd5090a46ad60229c2c4e6578b69511d49a84264b5838b58ab76569f04554f1f0de9306f7fa12959889ba644cc1c3f87f53c55ba50aa444a020e69f509331ba50c7411b349b4955295f013e8af0af9e91a368b18ec048d836ac63add4c81124ac7563018481322957f1d9d93c0879aa244cc063add04696c4cac60250a7d6b03047d5f059e93d093579f499838af8489d0fe13a719ac1d0545542f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x29000c01000020000000000000000000, 0x242a1c6200200000000000000000000) :=
  check 9 9 17 0x1159fb940712d9b54a19d528f0223038395c8f2dafc206713681e54a5b498830fe93708b5126dd8a854c54638a524d2747c0e3a08941b1cef16a12a8d92a3b0388a7c84909084cacda8f54810a50aa4e73306354a4d3f2f1097a909548274e6a920eb12860610758c0c777291514aa104cc966f030959e86d129529627d2364b11778368975ac0ce50e66f04ac4485639fc2756a455ca63a3c0fe444da40d2b292664a40e024454e5084de226d58bbcf60b183a2a630b13da0e35c0c54cbc839fc9f880a95ca132791bd528f49842c542162a819ec1e64b07046c960e1fc206a538c1d262d4a950ca4296064ec5a87958c0c8580858a0d2a12ab12a45a854c756303215ba29ca90a93cac5ea5106d7a94242844bbc12536ac4a7779cb1b1625aa3d072d824d2a36ac4a73984f51d37552896398c8386d1bab531e061526d1fdea50a653f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x9000c01000020000000000000000000, 0x2242a1c6200200000000000000000000) :=
  check 9 8 19 0x2d9066d3e8834cac409d50a0cf626b2583ad40fa52c769600f27792c75627d222b52da3c2d80572dc95627d13d44ad622ef1522742dac4fa096794c88e9f55e09d92a3a5723a49532af5fa4c204da4683d64a20c36bd63b3515e814c90110136a648d0439b532b15aa7c023cca9935c94da1326706ea64772783b93325779b5625798e2843e96c3887d13301374f647abd2609336902a92848d0499b64a1744492a6d5895f091ba2546d5895e994f90112e2d8254f211e9f3196d260db294ec94398419543d4927309d52a5e661ba7accc7a8954ec94daa911d3c86d4c85d7a895c75ba23e950630c6731e4991b9f41e4fa2a532dd1052da740ee4d49879264fa6e89982902144994163e0999bc6c3d9063e99dde1944ca54dd4f9b64ab12bcde1622bd3301132dd0c61c53a1b54a4c84ea0c2895e7d58c944ca843b84c87d2c49d92942778f84192f1f3789d25d1e12e7d2143eac55e639ec46899236026e86ea65629f5ac8c2263a4e83e49b25284369257c8f94e9f423a4d92a654a0f58e8896e924444e66d01b64a9b9adba7aa65524244260a5291d4c89d944528772553a3ca1c17f1b9d8a54383ccdd326d3ec941e454a764a12a4cc7c549334cc963af512e3b87d4393229e0fa6d92a1c4a8da998eb756247410e21d627d84c940da898e89992b756aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x9000c01000002000000000000000000, 0x42a1c6200220000000000000000000) :=
  check 9 9 19 0x13580c1c3cbd48e93a46809da3cdb292d9c60e7a8ef2520e4965628495319c26f1120da3cc944485b4a9bb2b3190923af5375c2b108f848155129735aa49d91d041c941f2a5929f4b73b3188f0953ea3a5b07ac7501998036be4fb352dcee4aa538afcaf24a6e94217f073e9323fc10f1f9a81f43eafe523c9b64aa50494c32b1ecfa6eabce21b43ca547d0fa2467d12339a54dd95891cae0eaf2851a23af50999e91d6e9eaaf295c223c579fe0674aa650925cac0dd95c75253786f849ad52c71035f87c9038eccc2555f094f841d2aaf6382070152a7ca70955493d53b1cd612aa52fc3e57e0af89a54a1639f419241a558e113639fce15f90135a667650444c24538a750be44253f0304154e959188aa9e02c73d84f8849ad5258a245284ca957e0a936c250523ec953826a61469c4bf0a2c1cde1f43e66a8d386125b578a71f409a924b7091bd5e8d22617f138ea12e111a8eaa58e9502a4e24ac0e3a153154ccc753932a115e2bd3e265522a62615f031322be06e10a736aa63a8ab7656f325e43dca4fc24a106dd7a9b6121ca9599e1f2f54843d4ae147493c0c0c65b3f8e2203293854a0db2947562e55f811f338e93a192a72fcda207334b8a13fc9c9287f4a9428d12a7a872c4d09020cdb036e9eb1d5894ee106ea9e5e478385ea6ea3cda3d4dd11129a0e890eaa14b8209ea5311aa13faa53efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x9000c01000000000000000000000000, 0x42a1c6200222000000000000000000) :=
  check 9 8 20 0x589bdde1119e84e9ec3dc4512ef0dec75392f231110993256b0720ee53f836b74f5102b529444cee23a9581b95c229c91c0ca10a19193b12558c0ca194c4c075428ef4991c542952a50c45de3743aa8485274f50f56e93a97129389122468893dea6d1117a8754294209d25a2446a84f58d81dca194cfe0e7f03d6071d4450a1ea752348f50b1d529f212214a15388287f42a9c13aa73fa85f281826542612545aa9c892124056a539c4455ba29cda08525c7157a856b2714e2d44ab754244a1227a957c9fc4e8a529d2a1bc42ad4a76eb853e29c5894e9508aa254e57cc4818539129f14eaf91c058e236a923642453a85f281abc23b01388a57cafc14b0346846c2403891b07809433b94a12b51295a814a7123602b5819ac0c2b529e028488496b1d8190929cb5389ec2d5422d6071b9a90315e52a541131540e6add70829d431b54a7c2bd2a0af3ea542149aa856a9f2d89f29cd614e27d5f233db1d06f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0xb010c00800000000000000000000000, 0x4281c7200000000000000000000000) :=
  check 8 8 16 0x7b4ca4b1315b0902b68b2583abc3e824e3b314c8a5044cea9998a8dfe26c3c899569baaf83c841f54a44a124c9253746eac4ad15a99908126793ec9489ab509098c6dfe486262273142a6546122dd2b44ca140b6b13da856a9f14213203193e6149a94a192cec9b83a1228456c24102495333b3b80ef4730cec4a612ad1253e9256ea652600c6932dcee4a7d50c4d46256a108156c240f3214a824ce26124a996e94204ca06569356c1d5ef9049aac0af94c54f604796e526104b36a6526a52d4132a39d84267e8aa0eb10da1b4f92da422ab2983a2aa5499f64a098c4d56992c51201b5629392c240db315184cc95620610c2999da4d4b1324a0614cc954a5895f074a8276f92dc94991153ea8c9283ec960e24c7ca3a9989aad42c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0xb000c00800020000000000000000000, 0x4381c7200000000000000000000000) :=
  check 8 8 15 0x7f12938a764a7d2640e93f92ca60799292d2eb107f2586ea24851d28091d6e9fd321126307fa5d0644874ca4a53f92d62b503f92e4a0fea537532a30248da14d74d0c9725588fa07f2589750c94284ae4b9f4509bd3a14a4e9f490a654609aa664213284cad3b92c1d5e81090cd6061264f5027d3755e20437606a35288fabca307d0feaf28e7a81508146a524cf223e49aace32520edd262509ba20edd0de47d2b579c48389f9c642454fe51a864a814ebe4204246424a47ca247995aad3a28c49857a455651a7457ac4fa131375132b3e4258f9374af0303ec84c612cfe1fc8f9e5f22370341dbaaf4ca54428850ea912843aac4b69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0xb000c00800000000000000000000000, 0x4381c7200020000000000000000000) :=
  check 9 8 16 0xc90749ba9381a64484f6a109f24a9352b1c1ba3ea94a13d8990952dcad26af0f9308455d27d449250937ca2a7d50992848192934083752aff44cac4f91d959ec4f85285f4487cc948fb74fa6d12d7491d80a16066b4ca8c2bd020dd44a64132dd35912815187b6381f542614fad41022d49952c867607716c969d7c98e0569252aaf14a13b56c0cda226a506152c0c096f956a0407e5f50a553a07983a132b578a12958e5b498256618a83bc9542048c7d267756be44985a92552cacad8a8a52b4185224c926af83b1cf60f930c943ea844960ec70a14fad4284b64889163abc4e81b4fa970f9378774ca754a25c4493a812640a52d9ac618190a9f0854f932c75aa0c4884c9ec7d4b83096d3a09287d7c984da3b81ae4a614fa5c1232583a2ac7528990fa12b92be53a810b6951159584ccac749860ec757a4c8484ca4c6783837927071f3094a81f2912dc7c854f89d202091959849383a555e0509f62b2b1098aa4a40450c9666496570763aae6a7116252852abd26518993da3615e6f2d40998394a9d0a12da5e769326a12e6ea6474a4aa535899132dd8da8e061134c8dea515e0635094a20f031dd3a57c942755a57a6676930c68184c98cd6a324a28caf82850c9431abe0e899edf22bc2dac483a2608a9f4b6a59da4c6b13b9292d5896a568908df43579ed8e7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x9000c00802000000000000000000000, 0x24281c7200000000000000000000000) :=
  check 9 9 16 0xdd20e9d15ae101165d95a74e637430a0c2261e88a8dc24da541e4122f583cd4e22b5469f09f4d841e0a952532503792b3320d128b0a492b2b44a4aa370b9409383a54a3cce4210799b96222b44a93250a8c14b253e83ba95ba1933d374eaaf122459422b5925284f9bce29d13a275ba2b414a6357b7533537c852c8456ca5110f9569432511d08a7d4483e60e9307d1dc6f2d86f41e668956a2c12a99296762b4a5908a57c83b8994a943472944f88503b964b6ad45b94f9448ad089294dd2d8a5376429503ba2d1252b949083e95a590da3eb7676f949a8c1ba44cee8e3780ae71929b41b662890773888b4a8fa42b752612d4ca4a771bc3e4991329513b3c9327d929120993ea8c916ea4d4a1c41f4f2a50de0b73d0eea34592d47532895083b92641d2b2506f26512a158b1dc3130369127139852c3d46042cce6a7103ba55924d5c2a34f8142a39a98c406529b1261138ea25424a8a124b0f0a19289394c4d222544a48544c4d46e1728b10fa9911642a842869280a241430f095649cc122c92860e5291333949c4425071122254b1199a6d8efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x89000c00800000000000000000000000, 0x24281c7202000000000000000000000) :=
  check 9 8 14 0x116375332b4a85acac8b729310a195a543d87b5696a52b9424a7d7a9123d4895296a4a88956a7dc24b42952a2955b211ba1f4dd52b1c4a85b6ebe40e53da84ad98892a6492a85f207796a64f96e9d41ca5b9983d93ead45827d8f2d4ca24374c792863c9456c84fa06d31be4c74c81e54b2515a284a5929f4224368dd4a97c7ca4a7b9da5a999584a87d508894855a5f15a7745a4e26a31424858e23a8911e9711eb5458285f3251ea1b4185f27d92c844c86ea663e14b4f8ecac24a997c8996ea2d4609f4b9844e89d37ab4265ba212dd4e884b748da3a9944ad42766a07c96e4b434b8396268892e8b5681d2e537d3412e63be64a18e4e96cfb3b2654a93388a0c142567b1d1431f11b47d06e908b50874ad5629703199d321331f04093f3b3a9272550be42654616a2d5632509951cae3a03d4ce4b51a6407936a74b525ac636dd04f9273b0895198cfa04195e76e918d6a374204475ba892ba8cb54ca953703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x9000c00800080000000000000000000, 0x824281c7202000000000000000000000) :=
  check 9 7 15 0x2c42864a97216761844ab241ac325131d9da65461ac16dcaa12d51614a12274a964b3b1220f97294d261d31125272a756a8b38c0c9584acfe221628907b50a2c3260240512326228aa8e7620f0311d4ca7431e52a11421f42460ea54b93a9338bec0a144a3d07999131225ac6c284e22b6230703ea5cc20da593743e4b26e9c55a0e30737441cb2429ba751324a4e29d5acee0641d132220a538c953a1f3250a60d7112fc1d2e24a9744417d430745cec4251341ce214a9d07b95858c0d019da5e3afb4991106ea96665a8dd4581ac6ea24faa52d42266a22592999dc0c0c980cd44c9921930144c0e3afb51c9c448a588a0a1dc930854ca24428499f54a95045a15325287949b742d4f622dba8490903692cb68b44ab62611d50b94444eab507d1121127b56a2e260893ec1d093952e9314a16b2584856a4c8972a56a37db84226221c42864ac73960e41d2608b50a44499120f2932244960efb52b1c0b61f623298383eac54a6ead6069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x9000c00800000000000000000000000, 0x824281c7202080000000000000000000) :=
  check 9 10 17 0x3d872ca40b2255333ba3be527459fc4954a1f2ad18e3e55a4a8f95096cfa255320fa0faad2f96d214580796e92aa5309432507cab6423e444a9412a2d3764b2b12552b1cb67d063be4fa1f27d2f86d0fa3d96c48c855a8b047662959083e96487b75f2116631dd8e999db8415a7d8888105f409f53a41cf91072cab51616c9a877588284b192c75ea8094c15a8b88c1d2e2047c92e8b57820f113096cc703e96d420c2af0d29758c94081519f5428b0da6390112e51be4e99086ecf4929bb2b8ea647c885036a64ca44ac429a0ea14b852a54e914a7cc855e0c20db2540532971124c90aa503ea64a192be547273187d2740fa814e82f9f448a751663be4204b60a68396d16970749f53a0ef250d67d2652e3743c91e7d2658ea524a03ebe64a5f4e92110793a44245f283b9516264485174341cdd4bab42544aa94ad31c919284a9847911f21244c74c8ad12a56be48eb749745abce22c4a50814e8a514a7d25562569d3250c728cda4b9250a329687413a4ae9920e12a7d4e8810a6b12b52e25cad12a639f54a5b01f622123295697e0e7ca2cfe07f36ac4af0b12948f14a7f4e9070fe25a958e3755e7d0fe0fe25c954a12783be55e994dc0c26cda2630f5181365b36917074740898ecd4569fd4aa30568405325098d47278e851a841299ac9542569c47f88a5e0624e7515a15b1524f133fca450850c7626e10b1529018781f53a4955b438a8b103c9ed2e4ea842266aa38e85b1121fd5a8b02fa86622b54aa323b0f0459f5430770cedcafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x9010c08002000000000000000000000, 0x4281c7a00000000000000000000000) :=
  check 9 8 16 0x5389105953a356a14e614c891264a726c47d62770da0f9839e54a4ca4cfb25152041a8d333b14b0798a2453898a660a2666f1f44f60a99838a9849311058fc1d119d844c7482a361e41c294ee0e70757a644ca9c3e884aa47136826e224ae0f2920e992a54a9315e1b4a93ba0eb192a542232f83a1e0e27d21e6f3bc83ac64a1c42361e892c53206f339f420d1a3ea448891a8553a841068d538915a889548579241dcc3250fa3692b1f0af49aa4b58488524a9324aa11432f0a1398529f44ce6a84a24267357ca1292a4c7f1f0994a8849069526d26af83b7429c3b94eb52949e8b112336a64ee146f920eb120e28c7cc1c773c932a5499f64a0ef250998e86721e77c8e4a474589332519ca33b9b424e1e4f96307024d07949e43ea664aa54a814e460f25b21c83a3526f903799c459dc37c1d26a55084a9420e693132265262bc8d3b3bc7c3b80ef394ac75254c96a14ca335851cac3e94c0a655548e6458a9265467749bbc9f6e88d0a394b7429414dde9321682126dd84aa4b1072c74fa0df0728d1610a3f14d4ea10958e8919b40da93a6be414685398733786d49c76620a54292336cb402c9cd0b41919271d6ea6513130a75092312350be4a99282954e8911627c6f53a852595809558d24ee96858a555f258482254242a7e2612a7724aa1095429494981f5133d509bc4a86f50a7c09392a352a50abe0ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x9000c08003000000000000000000000, 0x4381c7a00000000000000000000000) :=
  check 9 8 16 0x3e4dd06e9bcaf4893f071ba20f0f27df6f5036bd4e9037c1d1541b75221bafb46b2c99852bd499b75b69b106798f3529136e844cf394c1c8eb761222283ccd13226ef03ba8d4a0cb39ca60f0f7da5409b2689b57a0c919688ec3c496221231165c1dea1467710a9b08d98848b2e121748d5ac541bc9f41c1dd21467726c1de431d23464884b24ee4d9097a9b41ce1e06b96c255e1067325a9137c1d2a1232a9eb2d4748aa1c889072ea44918832460e44441e633d7c9bc91888a466f1229f2360efb509d41e4579d486245ba1ea671ea773680eb2d83a5415f23838f989b7483a1e036bd65f073e4a588ccc3687a9b506488e23e483974dd5086d2952a12a6d12a1b4ef0710765c466b253781dcda8309b2eba420c2572597a22cb36bd49183d6570f077988c9839bcda950e21dc6f3695e4692add84883a6c09b239e83b9c4c936836a4a269dd4a953a4146957795e0ee6d848a50eecb0ee6f12aaf83b7532931d207791a0ee94188519277132326466d073999e7074aac414c20a15260a2854a91322618c934890f3d1238eba4ba4544b5df136e92d06dc75970f44c20e5d48a3a52c4666146750de1229523a1267795b2d13749743a8870ee5192a93113a691f44df2cb98911222db7a9b420c953ba227aa3432e3a0f56dca41cce236a548da8848e5a6d7cb7612065b6ce641c47677113b851cec20ca651c450f0f25237451c8e2a878146dd89975238e84550f3d88bbc48c91c451544eae1df2344ca687888ccc84c8e0e10f8ea233344d966f0f522283212dd44ca61063754323444f583841a151151a7df60aa4d1b4438cb3588998c8332cee36a3444cee1231542847db6831dc6f65b756a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x9800c28002000000000000000000000, 0x4381c7a01000000000000000000000) :=
  check 6 8 10 0x8344ad447cda06d4ca4df3051f28881b4ee9949c3c056a465222443a8494ac4faa38a850c548f9ee0b2b146fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x29800c08002000000000000000000000, 0x4381e7a01000000000000000000000) :=
  check 7 9 12 0x25289284ee2d456cb451d46a191c540838e9ee770f07707751a868e0894ca0c4a9cca3146a10c90615299277abcee3a142a391c4c122c994843879929b62628c4967e51c4d4a8a8569bc2464a03a9cc854a9233d649ec44a8e4711 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x9800c08002000000000000000000000, 0x204381e7a01000000000000000000000) :=
  check 9 9 17 0x9ec442250a912644f62282a6c1130114e44c3d320e5445128558a4c6e92b06ea25425694b1f538515d26e98c835aa4a4f41cd3264c76024f4468489bd5a23ae92b63e24415a8939b267aa7016d1a899e8449bd5ab5048ab4a1a4823543457c85174c96220fa24a775095af911f3e8994760232429d26994a84c9f55a6d82cbc255622c4215d30f03ba263f013e848ab44aac64a26c4d89b3e8449cc44b263b1f03ea14ee0832b49e5307d429de3e57c3c405060792bc7c8510a770faaf3a857c04ad58c15320a556b249901d62a4744888b24891a52a1bd327323e16d6252a154e7b0e958850a54939291d07d3d8db050da494254c210a7d1b51d295123f8fc3d3212a4ad426111550877589f424b05404fa50829c3d053ba655ea30dd1f2264475329508e9b4854c96add12a4c89949a968e77039a652aad07ca3a6f428529dc12a7394a3a6f4c88307549992731bd4e14a538df1d5aa243754a112a524d322626d5388910a771bc2246e912934c9ce3a14f3f8893114a1dd269923ea77c93d3744f52699284375420e6774995f250853b844a14a139839cac8913222499399dd271d1259fc468e1ba5b0933e833112933247c9e42254a854c844c756a779d8feae2449886f24dba9929c192734c9271d44424e5298be43755e3763a22623472221b4dd1624ca25272329844ac4162872be8f250509dc52abe5288a2c1cd267c8475126ea4ca5a38285132d09ed4e3e50c3c3754347918630c295284374a67757a654713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x9000c08002020000000000000000000, 0xc381c7a01000000000000000000000) :=
  check 8 7 12 0x13273448b516b09405b7330fa5a9324a84c9cd13230a52d66623a990856d91565a22b5448889cc444e24291541b6c928898884ca0c732950b2353888ad49911139a9c454f9a582b622f999b6c84915445015a84684699ce22dcbd4f238f93c958a144488c1e6614ead20e828244eae91ba995aa143752242879418912427d242993ece60429f6664c98d12a191840532850831ba731e4913aa85b69f0b541837532736d8419225307d3d9bab51222560a242729ee023947183a641f5f24a8716ea4e46af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x9000c08002000400000000000000000, 0xc381c7a01020000000000000000000) :=
  check 9 9 16 0x49429e4b1109398c244490949c1c126919281dd5b2384874c94a73e62af3092984b588b2c1ce0e1cd5a2127344850c1c89498b53b8891129353829df31165c7c285464985aa24933b850a9492c45f60c6499dc8728db6538889cc2b4ce4ca8c9365c3c2b51610e5b18cea14679ab4d60899198cf353a7c32e1e5aa12425ea212993babc48e2a01dd27234ac943e9161ec43d4aa34a832e3e7d22df2ad3c8374c2a3109798cb12a611f4e627c1cd2a611f546ad0919eca732cc61b66d419e6b54481b63e8792c29e563b9061463e63f314495a083388e67712aaf848389dc39ab60a18c225ba4a861389cc38a0e0f230ad7c87712aaf226120ce952b47c9d427a261edb4c824c15653156e8454fa7344d2424dba52a5414f2f8aa2248d4ae550d440f9929ace23d4dd4481c55e65c940faf38aa0e083c8e3e712bcf6e907729ccb3181113d93c9a61419e6895a8831cc539c43b9318f8771b61b5473165a2457c245786d11f3b90f659cc9f44c1d323cc95a2c38a9c4fbec0449863ef96d9f711053c7e7a14efb528a303e9333d39b2ca744c3c4583e646dd399e641847cc271499127ac1d4335 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x9000c08002000000000000000000000, 0xc381c7a01020400000000000000000) :=
  check 9 9 17 0x6ea443756a992c45aa7aa70192af489856a52824546934c9010993d9dc3b9265786f74c1d627d0fa14f1f4961e1bb3d8081f4dd99a4485041ccd2293264b183a840c9294c2a70324c23f3d8eeb58f8215071f87a1227a74ccc4cd0a36a0c1b53252b760e41c84cbc1f50a9f13e6480a3878fca76d3e810aa54c9141f6c2c98e8518da9907b1fad439922a16ec7e0289084a235f41c20289428449154323378405128502247d99c1d62f510a2c4245ba8983a853e13141a02891f42963af5083ca67a14af58ea861efb12641d0f58836cc449c1d32112915a824439a26522c4a151c3df6cb099418a57a852c05ba09380b2424c91809eab11620ef1f32e0284a64fa1dc538f51de3edd1961dd4b0f4454223a4c6466f12384a2a88cbc2d4dd91853cce220d628d926111d97c8e031f0a380828df64c5325aced970f44b6c14a3d43da9c8b4ab2444844c7d09092ca6570f4990165a6432c48cc7094565e22a854f84cb2cf587d34da095749eac929441d113791153a865a2540cb3da456a22af9509325324a4a427d6ae98aa132b10f52bd41d2a1244ba2952a0af32e52911e695294d623e2955e6149c1cfa2245a95144c8c4a54253c894cb6c112b591c548a849a64a16582bd06a11d2950951fa643e4e912a3ea64a51f89157a4c48836a6494ad63e9793e8991c1dba71 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x9000c28040000000000000000000000, 0x4281c7a02000000000000000000000) :=
  check 8 7 15 0x11311347a849b3189901b5df1144a6d061b437542375068f1424cc0da63a1a671144a6e5e871121d27f5093209ac7d12084c95ba9123e894089ec95154698c23662928929bd531353843c4421cb71522b1f11598831899234ae0c6279b50e891fe868306e9124d95c0d36ff23a4bd4e579323a474a9c9910ea11153d916ad3891310ea110e99102225328f12583a26af11344a2aa73f84cab429e53130e2122449bcff5380b27f45a455b154682362ae928446a241be2611b251ff134ae2aa754bcc46887b74ad225320897f9fd4211aad3746ea843184151aad3d86340dba99578235160dd489168184ccc234fa245ba5083765f150dd454b71f4498c11b2b3d88d0f72b8abcd4e26484a2b1f0a723bfc3f86ea66133326e8fc0c22b1f046cee2a0da878fbfd123fa0d36db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x9002c08040000000000000000000000, 0x4281e7a02000000000000000000000) :=
  check 8 7 15 0xfb52932891221624c9dd42af1ba2954209eb262b1f047cd27b9ec4512a71325082b5227b22d5e494a1088a24f6ad538265126d0a5509f4264c244b766a7104c9c64a2948888e9ec8e8156867b9e98e3ea744882a64798874494b1d11214aaf81a0a7d508891061222467b44c7d4e57c54578815393f0904ca855f036e9fc14e116a784a064a1062471522b3131c7d123cc79892c0c95bcd5e7b22d5a8d2061baa14188d23e892848aa226b11a3750a348dd50a0d4ea907b568919a5ba0ee25309819fc246af3dab4dd4c9030819b50ead06b4287f81b75520ea4cc0c0e32981a95421c484a226713340e6e870858aa221421ee2284c8c21c8d31a63158f93c3886ec0d4a40d3207199bed0e7f043cf63e20c476671f286626ebfd129b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x9000c08040000000000000000000000, 0x42a1e7a02000000000000000000000) :=
  check 9 8 18 0xa992a94fe112a50b6dd4782a5bb210a194a95110752d8385072988c1d3e05d13d4c9128295b29296be7f2421bb21489c22b456964feaf23c10a99242913d863548489073e8da2bca156ca4fe9f91854848ce24d4cc94e91250e931c8c833d91d6e9d46e843a0e3a88a25ff0311e042a069923a568ba591b6be7f23d36152410ad3f887c4cce3da2c479de20e2a224a188a6d0e06ea84a73344c206064043f9531d44507428dd0a99ea3c374fe54c1d4283028623074183dc7404ccd4a538c94ad94c1e061ec98a144ca845b0b60ea5b10328652529c60e40cf67f29e469b4fbec41d3210e8f06d3891d509d29f2d8215d2a927cd607f3853e44a14132719090723a891014c912a59a9c21010e29912338ba4c23fcd53f03107469090ea912c4fa4c87d0998e9353ec8e0211b2b0489f4e246c1dd21842049991864933231214c9234851f43839fc41e4a048c54b284c964695a355aaf3d89ea6427b154766a7091a85074a1ce18989f2266f2060e4754a1d252c554e4548aa3a7f44a842427507f37c4c384bb2b8a8a75288d3844ed3e7f83abd16f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x9000c08010000000000000000000000, 0x4281c7a42000000000000000000000) :=
  check 9 8 17 0x13ea5224112a34795e9315e4f9ec48d02040a95ea50a1c445ea91a7d46fb083a65267d8285d315028e1e6549a265ecb0938486d4c8264fb2514b03445420854794f7d9467d28428d0a489424c848c2449b2421ea33d8af91a64fa650ba454a548cfa770cb0a78fa1ea324cda1229321e4554efb11f4547ea33ea3a898089128c40e3a88a248e83eabc8f81a95eadb09f8390708f2dbd54a4949910737a54f61152268e9f7d84793e5b052995079da4c5684951ead3084295f23539327b7987d0539f51252a840fb494abec26b1d1b52a0aa1e54b03247090933bc54fb2511f12a9336852913291132314e8324cfa4744a9122154e255266d1268f89352a2a9185398d127d9ac0429e3e14e7d0834f93353c751223b010fa405258ea3f0352bd5b60fa2ed0c81b6c1b6918aa0eaf22644cff7981bd125318cf36da9c89820cfb3b8383c906f31e70707d32a0e3bc0443a54e936837a54f693659fc2242ea3e46224a512a12137bd523529132b23a11d7a9d33b3e83694a7d2769bc8e4a11d91c94e94c9ed260539b64610e7d52912930ee2244ae4a749f4ad919ec81903809122455afb518264fa24b1551a1c8ea2207ac3cfa4ccecf647c7ac3d114480ef2597d0e2a9365bbc105919f52a23a6f2428e9f5ea03ca9526455432b2241131d7ac0d4605b5188496c1b6268aa0f3b4981f49936a0e932bd2b2514a8a8a5454b6a179b843cc47b6c2bdb66f32421df63fd966da0c20e6f4265a10637a0e6d2964a934a87fcac83b2cfb36c3fc20dfedb5389f7d827d46fb52c75ea1070de6d226569308995a8c23c20cda9329e2a2229328c49a0c455266f1fea744b2dd2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x9000c08004020000000000000000000, 0x4281c7a52000000000000000000000) :=
  check 8 9 14 0x19d32ef23c1942460a7903a9e62309af8794c9fc52a1c2d847a643c9ec5094c5b9181c647070369e6469914cfe35a7c125919fcf64f90e3e4753e81ecce389e443a8409a7b27cf2754cbfc1fcf22640ce299e5327f23e063b88f0993fa9452c4515438839fc6b0812d83cb75420a13a94c41d42993f94f234fbec08abbd472f4380fe75264e643d0c8fc0dfecb1f6117119980813cbe4dd9b8793ec944453efb818dd0af7ca8443a0a27df61f311415167902be3e7b91811a7b92955f26e8791b60a9904fa04a64caa4ea08b99bfc7fb2c4c8f6af0a98ab748d1023da8d4edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x9000c08005000000000000000000000, 0x4281c7a52020000000000000000000) :=
  check 8 8 13 0x24b1143c3753e13f3337821d3edd7dc0cf30374a2877d87da1d1211199bec1bca1928a14690e4c9d53e02fa349537895c3d3275579cc0de8d254e60df1341cfe11a4c532756d80ea8907589a64e66f08aa34d6398899137ca6489234def306b4091adb53b2c256873a81dde64550e4f9d41e53e4dde66b32e12224235121baa14384094c7347b6c22a329ccea4ec7335a7df605f4691f409fe2051edb3cd4ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x9000c08004000000000000000000000, 0x4281c7a53020000000000000000000) :=
  check 9 8 18 0x4c818646993dbcc264f6db0e608988b6c2be12f33da9c132224f6ff6582d97caf0aa4551219731454c26f7987b0f5648f7116d90e8b06f92891c2499029c8e4a9f8189908f8482c9f2812647992c8c50e120f27123c5f4cc1d5e44c88a7c1ac99c960e142ff050a04a58ac1c2d87fa850e2bcdf13a1bcd160f610d16ff0ff4c9073d90e2841da448737845627435787b07cc9666899bd4ef3659fc1bc0c2379e49992c0c7747907109a186129e5715047cc43acae121f2810614c9230940d0541e4a4150953c8d5e27c4acee4ad5e079529dc95abca18387f0fe770be16c873fa840c2a517cdeaf898c907f489dc29e56898899fd2238819a9d92af0439fcbe529f2a18abcd1626488abc2da9c479230eaaf3dc0c2be4a0c93ba2c4acf67cabe2af30ee5085f0f24c9d43c9ad3e0f6793249921e8a9d55e4548a8a1254eaaf0f988a0a8a91579a7c09592c15113c942185324551144a3ea2736d821e4aff04c8993ad0dfe223336d9cc3f87b3783fbe62610e7f06f3fa862af311f0f9508794c9cdb62044acb27cc540598a9326f2fc4de6af044c55e6a76584f83dc95e67dc241ade624b033d87da066b4f86597c408f264912731edb6610591d83ca7cd63a9121ac1ad227b21c9f0a192b6cbe21d967d15e4be2a1252f985b624b0f659f68b0f33d84be2a8b123579fe7b6da9c44512102a71f617cfa53a24920a29514a3ce1211edb27cf344a04c21f679c2414b03112db4a902611127c9f43e622879d28b3cd441968b2127b29dfe0b62fa243ca2d0e0a78f889658a714ec957c543a864923154591e43c45b74351a3421e67898244c2075226bf11075226bf030a544922777d94e7b5181467545a1d96ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x9000c28001000000000000000000000, 0x4281c7a56000000000000000000000) :=
  check 9 9 15 0x819b4dd112106e94ca8c3e431a2418d131d268f5063449bcda06f3994449612636e843cde13144d36266303d6566787a8d1a037cc52a749b4f921e21e6311d959bce651b7532a71122246f8488aa251a4c8285f3132270708d5092a755784a9133103e5324b37c24475127cc4d150ff318224de638aa354ef3008f97c264a40c81a6ca38e9b5ea24a53be5424451f1e611efb519361d433a8c633cd4f1d44843d064ce066b2241fe129b036c7612a314609b92a3b3311ea323e6384a9dba23c0dd2a9acc62855e6f13144840a8e22a746843e6295053c7cfedd4cb6c2440ef4397c24a77482e8ea79c95420959d9fc4ad33979be0e27a4689e9341233d379748d9289e9948d53a85f2032a64a79290926662838e29521e3b91d0eb0941877468914c40ee6f20e5f0911aa78aba48884c65f0f4442566f97c1e4a0deff0eb0f5381d4ee51c95110a788b6e12f5368850ca73107455225d0e68d07346a22222913a9e73310f2b91e226e9222f53c90f418f90da489dc48c44df090319547326911475ea10b3d0319367a732229137879c74474aa489d54221e551b46d99c6f46a9d124a463125838479961e1134149444e82952268aa1e8d94823c8392d0cdb319bc4ce4a8e88f88f51d0cdb31851d0c87a543f843d2a7951b6e530925211e651be121be1e4a4238df096d844c741be86637fa9c4d8d21a5093983fe4b0f44d228e829c8f328ee391091e49634934da4c47fa9c9b428214429967b1d42438871348b3294aa65ba93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x9002c08001000000000000000000000, 0x4281e7a56000000000000000000000) :=
  check 9 8 16 0x24d4e4d823c9332c54ba08384a64a524c3e5260eb094c94a7da6c9b2d0ca2228f1321ae0688a6c9a13683043a6e1311499b45252611f8e91b1523a46c454e4a491091c449a11e6520d3e43c748d7d82466340a9c2362a878831068d8490923a3694646c554e9398a2426e2211b2b26d26126a702fa65462652657c3c28e5a5787fa531f10f959369336c2662099479cc0794c4be87994eaa30fe9b91853a3443cde1366753a4d1240c96a654a95028e46759288891d519d5f608d31c454e04f5265581c944991aa77c911222fb29c444de8d22211e20d3e43cf5f60eb1153c7512a108949818e661d5266d067418c649a24a35382049a27df71d25244a96060cafb0ea20e3a469f6a703aa0c36a3b333ec8d53a26224a425e83252fb92892cbe2209392cbd35989b48891146a2612f512f0c73349820451926857ad354e11e44d0c4dc943f844c8d0afb048cc71f0d651a349f24ebe1069394a9e2a3d44aa647a84cd22245f33d48cdf210878f8215eb333782251e041cf4be894fcec4fa1df71d81820df73b11d50a8caf050ccd2b929250ca8f25532938783ee064bdea8f2bc23e06206fb4f90e9b0994a891a049947812326cce064fd3e5121c25646994d9fc5262a8e88f8fb8ecce0627dea8923e2468d5781be6725107297aa9c87844be63e7a88924af54684743c87a540ca6740a9c8f51a4e12dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x9000c08001000000000000000000000, 0x42a1e7a56000000000000000000000) :=
  check 9 8 14 0x10ae9328234de8f839126b099538f5439290a76e91288a14224ea1128511a758391ea14fbec41883478833b8285de7f9bc20e95919bb0901926d4cc8c1e4774cb752a4b9581bb2ba39fe223473fe66929bc7fc24d606d89a4a953a40dee914ea18a884ba4478de3fc6f3aa54da1bc49457a665295529132b1062952a2572529dd20de8d449ade693044d26419952a0da3cc4a5ba934ac2449a9c52811a677fc8c4a43ca65ba52a4d2a1e6126671ce46953754e4b9584f84ae6e9f3fe0620c27e2641a249579c243a5e6a7358455421dc419b5130f23c09dc0dba8f3591d0791b63add1ba41a14f5445129f7da8c284ea0e3071226d3751d4982bc36ba4950eedd4985794d3f23848498499e65a4752b25075109a69b646e91fe3bc1e503233fd26dd4c847c0c7791f112643760625b11838509d47f1ba0fe44cb4dd38c1c8f91a7df69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x9000c08000000000000000000000000, 0x4281c7a57000000000000000000000) :=
  check 9 9 17 0x485251263d891bbcca8f081c8cf69b0f33da0ee91161c28b26e0e9509326844dca7c8f4ea116f31265187f4dc8c0ea714593665c1d2a22731121799370774cb444de61264da56461214dc8c3fbcccb1e6e93dc740c6ef518de41c7b12624cf3234d84d60ef36583789b212a714e7f91849a6df32521e1c4399fc0a33a9ecca9b91c05b67d0799ec9b01ecaa599187726df2db041507919ede64d89598431a9db6719291314639b6c0ea736d937230799973139c1d2a226f3137071edd28d0469ec11d48cca7b4792a9323a09f839d4ef91a6e066589ac0409338937439788d8f8611f223cee7f06138a341fce29b91c244a8299c5260f6184e651cc51b0f6db740205327583a6d3e20e14d074f8815196c898a70e930a7c29e568d8a870c55137c83ea7c37a344ed3e7f83a2c7c87f83a268e8f926b074c8814d426b07348b2749f31544d1acb7990543c28e1e8d1021851a3f8329d43a8fe7311aa34c84688d828519f6026353c8c8190f4c892c0c929cc92891c154e4450f9acf43a8be77468489d4494fa4cc0d36f91354c83a8f9518c68d87846c949981b75b6a10ba29dd220ef336cfa77881c7453ba448de64843f87f3bc8db67d4c8445b6f51078190711353c55e6e946b241adde06b3ea7c0df2b1d8f56493207f9d8d6792652a0f69947a4e0607d3094f2509ac9647010fa44d1a70a8c0793e60f2544d1a7081f53f073f88aa266553a2c12b3c9f64a44c3864b074a822cc27d80a4de629c29cca9903b9f60240deac90993b8fa53a840936ec063e1a4c98a8405927d1018aa9c1ecc21ed26999a9c49287b02664a7731c8e02049d2d2330c9499819fc3e64a0f325879258aa35b6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x9000c1000c000000000000000000000, 0x4281cfa00000000000000000000000) :=
  check 8 7 14 0x8d98426e7b779fc1edde3be228e83f9ec74a0426e7f3d92e8b2a5322468d045cdcf67f84a4c1029327e0640c2130349a2c4a5165aa7d1aa332c454fe48490b2ca32128109096a97296568b81871093cc61253909459fc22681848a35382dc5451c4d168d7c829e432b099908fecb13190a2d52f313a4781df05959cd2e286712a454c3d050a381a22f5126ef458f512177c1498a464f5de07b91926ef94a0b0f4c849916710c207b30a8de68d102a909394845d0ce246847c8c8a9f29328cea54c447c830a4d2377c154e40c4153211579cad2e4f9c424622d4675037cae8af38aa344bbbd6adb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x9000c10008000000000000000000000, 0x4281cfa04000000000000000000000) :=
  check 9 9 18 0x1e6a53e80855a9f4c7354f93513e9d13e2d64616b2346de68d0909dd3acb0a5328b122c3fc1d266585a9942756b070a525e8a485967714a8b799f60607d4fa2c528a50fa079318ee7d87a644b838c747d47906b591aac4bb2dde11f3108f9a8a752c7490a36194358318f4fe42cf41adde0c65f3f9de460e6774b83fc8c77a7c93588264fe13263429dc6111d81c854a7d01d547235390f3d87d52873048cd73d3e90f48cee990a6a777a744b821e999ec8c8da5ca53e84cc8d1e1bc8a94b1f13d79c6c5289b98c51c567b2353822d971502766b0f4ca13233ba35b7010295de7d0912940559a8853b9ae1e993e8995493f235584b883a6552ab658a525c4b85891a7b919054248b488fe9311f46d3e0a949c26468332e060a9849d48d038c25227b13211a9181a5c0ba0fe991d51b0991a3a8f26a405058da3a0fe9f22220612911094066a123093a9010c65f3fa66460ea8d212127949ee0642526914b88d91d80cd54a7d02452f1b0779f5223fa3c478814887f1099a9f532529ac4b83bc927d1fd3252888a1263469ee4625f094145891a7b21297295260ea992049108dcd4c640a3546a76dbd43f889bccab3e9110774b8276826f2d5061031f052a4cc6294fe5ac84faf38182d4ff1b0633eaac3d844e9b29458295162951b3541c0d3e24224d4a4bc0c106a53e897658484fa9905a9de42a589aaddee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x9000c10044000000000000000000000, 0x4281cfa08000000000000000000000) :=
  check 8 8 14 0x7f94829c9d3b0304ec0cf64551a4a55277b6c7988d05b3891a7b025e46713d916469df116da9c8884ec4ca7226714f827e46716d9e603b9f41f4a7112da5c184fa07d3690e228f11e047cecda778e923029cda45d268a9ea26231377aac4f888bfc47de64fc9e06111a2c0c3d9021d622db468db1156da1c6dc443ed0e772128ec0d52a30ef222db99a0603fc84db0308d8ab6c12cfe45aa5e621c06f95c55e6a90a627b1579b6d4e1e6db558ff02c9d5b68d0754682f9d4816daa546cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x9000c10040000000000000000000000, 0x4281cfa0c000000000000000000000) :=
  check 9 9 19 0x222976588fc8c14e4798c8b3ec44418690693ba7423cc616cb27d91c1423e764fd1b8984ea3f2f0da8f11f41b2e0b3155819c33a8c978aa2269065c148fc454e7d0593488332d3a1f40f73f2693b053fc105199a49b1553893c548aa7421e22a77d9fc44506246630fb115389d0633ec4441a470555bbc10419de6690fecb5387f07f208d26320546246a70698fa8e228d21e415de4548d8a52f9067f14a8d51829c150f10f1fe13aa58a9fe76a33b81b63a4ec15151de55e0a8aaac0db1b0cf0f9a88d934264be539066d11b269069d3f84d4d2630abc6cc64d46a8e3e47421e2a830ef418c6ab03f9ff1531a66a710f2682ae2b353688a934aa89a6d21e41a74fe0da04d43c7d0f9a98d1aa365cc5b681a241e6a3428275e7270ca3e9fd9602a2831273ba96c31d9dcd44288b3e82147d919b4e2ab4f80f66d3fc9c10e939f60e4491a225031f0a508d44bce3e21c08d36a0e6af33fa8c0a391d850741a7e0614a12f9d90345c75f69f23a2371d11f41cbd2ecb11b32e3a03ba744fe3a8997b2c32e3b1b4184bd2e8908f12e7d9e8528fb3b08e9b4969744a141478e94b3b4788ec7e5e7791aaddf0101fde67f9b54613b271fe799fd965582263e6d08fcd47f92944512659fcda26a8946a8e060834bb2c23c2151f0f9191b10f9ec8e0247c9ec6c3e9220ee8f10a3ea5e432344e22ab7788da0c0ca6d3f88f46a8c83a2208f3e92f2377aad3ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x9000c10003000000000000000000000, 0x4281cfa48000000000000000000000) :=
  check 8 8 14 0x26c1c21e7126a942947da64e277838c8c424e32b36cef499b4294295327dc1c9a01354b3588bec48db70936a0c7d849cd63a4be121cc36a449790f37a4e0e1c44761e994252ecb01de0e6f96843d0795a4c7c879c4d323cc658a33bc241dcdf073acb4778ef958ef9483be265184d499de1f1d10609737a1c8b2165621e97109209b4ee049c3e6b0921e3e65a6f83a7662222fb26623e88cce1e4ce260d29d45be47c91f32e1e275169723689824e3ecb4be6624448c449d7d933079e90f09990e570725c4ac9183cb422d2e52858a5ca587c743a848e5a754a6120de7521f1d7d90743c754c9b5ea95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x9000c10002000000000000000000000, 0x4281cfa49000000000000000000000) :=
  check 9 9 15 0x1b602db1f26da9c2649a2647aa02db3e4da8909a0db289bc8b429221b6b108f3d912a722cda950d6245122641dd4a44c042671d80a22f56d9f21bc0de5b949f41b5168904ae52493e865cc488bd50136a9d2a7100c2db80a94914781cd0a4d1b64553e479b51213e7b1dc478ee9312e1b53e894aa8c9d0db4c8244fa3b9124fb6dea266f906d88b6c9f56853bd446db67ca2458899b6cde36d1613423e466d9b54e95318799d44760a8915a1332344a7c1132d4a907212f34cd5af9065c155a45509988ad053a56666f0eb094149f7ab6ce21e71514e9f3e489847e264f7c8fb6d8449165b4fab53a1dc1dd32951011dc9544a7c918912553e8f51c9c428475330f2451223f0f2454e54c6582561f3d888ad1ea9527c8b1970197c6c88835a5489264ad8d8950f5488ee1d52a7d20a87a6596db39822e771106d07936c140fa779dc3d32cb49852b6c9f1221233d07b8fbd47a9ccd6951120fa449b5ea5692180836a24479dcad0429b43e9dca71f0ee930898e8fa5684492c7736bd61e991ea11e589b55a0fa952467a1232f1ecad8f8488da8906d244eaf51229504996c7336ab60a25446dea449b6020e9268fa7b1d22567b111124f63614a9518cf647bd49387a9e4629c6588324c224e649b2e3a8f9b432c9ec6d0649a4653c844b873095a4cda974c82b6427312139c9c53c7db607d809b4912b44c8832463ea791c144b897538fb026656776db2ce61164b94c3eceecb49c3c4986d8e92310e4491d48cb71f1a54e21e77045cecdb1d7dc4d3aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x9000c10010000000000000000000000, 0x4281cfa4a000000000000000000000) :=
  check 8 9 13 0xf67f03db6cfe23afb77a4c16d5a2028303ba4e0256bec0ee7d25602db3f8db081c755a0fe7b80bedde9f044bbd5a418ad798ad2027f266ef049bbd5a07556c45097aa02a76da5c226a796814a934fbec4181d6126323a9753b6ccb7aaa444842bec8ea6a894f8539b42263e1f71d47bd5b60224db017dcd41953e295ea7484fc051248c36a5ca5569970323a369350da2963a657d912112cb53812e7520cb493a6b1d7ab6cfe0eaa73ec53a5c41a9552a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x9000c10000200000000000000000000, 0x4281cfa5a000000000000000000000) :=
  check 8 9 14 0x65a9c21d9679a2c22cee43d1f65be49d99627c7fa4648dea7b32e12444a511b9bbd51627c4fa244f9099190e7b295f70321245844ca4f35388b3ed0921d3e116e91f68f84ac8e12f581844e6252a128b1fe2048b79843bfd96a77c897294658be8b22a22622fb0126613a964818aa22a76da34798164e693113499d43aa1c3fe5af39588a8757ca4d96234798814989365c5419731998439d51584be5160954990f2b10e0db1549b6df60659e681256235967a9167525bfc17cea079c7c9b2b369f2871f220422b0997a1e7521c97a3ef395916930889ff37258439b4674084a6631544425e22f53ab6d4ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x9000c10000000000000000000000000, 0x4281cfa5a200000000000000000000) :=
  check 9 9 15 0x36c22db6a705b81853c55b62127d965269f1e6818998f353c85967f02d88e96cf74d8187dc8cf9499b6246db538829ed96ef12b2984697c14cf6359c61224c36bd41b5ea7110929a340b671298f636bbd1608f9b5f29379897ccc446664ca3482bbc88810521c45de7b919e64441b62a889c48d2422872f88bbd26a76d8095469de7397a1c0494589dc7cda717c83b9170f415de93014f1f38cad2a1171541d097c84a613071331f81bcc455e61e68b04f1be23331b50f38853c548ac3d114691d1162432b8284152937cac7b879cc0df332661e82a4ddedb65a5c25e060369ae530922c1033f9c4ef94bed2610e3ee060f29710e4a5326d7a9ac0e329459f6936d823a3ce2a476224d11d07591c4666f535b6c25f0944491c7515368096430de978aa272b22de61ea973e433875908409949736c55b6935384cc7c4cc1d15075454ff0908d3584ec3d321332143d16db0810de99399161f3090fe45c55e61e68d205b6a708b3f87f3a8770ee6f0452667e7f8388aca495c2411b291d65ea70a1c3ce6359b6992f88ea2afb424a705f1be5e752627a895cc612103318ea64424fe5387737bccda10987a2b4d08fc3d1398931849d489a128abcdf222a8b29c1fe1209a774c94e6d10f458849de564262a539c407717e630f95a2a1b4f38487ac45090712fc3d4e754ba4d96a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x9006c00040000000000000000000000, 0x4281dfa00000000000000000000000) :=
  check 8 9 17 0x2ac0898ea052f031621563cd4f150775794eb148806f438f67dd0e2aa70be7f90f58956a3449030a387ac4894c8f3162a72ac47d62a31161129925e8151c242f83cd227b26a9957c0e4e632121dc2661efb4187b7988ebee061d48abcd2942484a655e25e578898fbcc4bc2556710894c82664b3581887ca5061330379887a8414c774eac43b87784a1e99578948877f844c5509379f6634cc1131f8abcd4e47c7da040fa9d94894c3c43e3afb44ac411f44c265207741c95fe99519fc79845bcca34482c66b2181818d562bc55bcc83589a4979fe5187993e56898a889043c75126d84a6c51828c24633cd4e2066325c8f94d8ec2512252832b4519254d9fd3220c424de8955811f2f89b98cdb1d44a8c07f1bcc6898aa9c3fc36c55123fa6d62a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x9002c00040000000000000000000000, 0x42c1dfa00000000000000000000000) :=
  check 9 9 18 0x32a9cf613a3ce133f4b81dcff151ec3189f8de57954f62533b3be2a9b589f40a73d87b4c84bc450f34ca66a10f9fca5ca1bd5222c1bc9e9b0c618d4e475464ba1c31aac47e0609b43c0e3a25e0ae51de3bd4653a04fa41451843933357d9fc22b3b349169b018506ab8aa0aef4e88da3e631de8fc440fe79a9cab07fa4a8cc654c551a08ea5e1f3310e1521fd1a36c55095398c8d88da75324080da87235ff1547d361b41374b8a9058f84eca61e4f55a0c1fd3243dca549292a63a26c849348e82a4ef21c7509409094c9566336834a6487132ef26d3a25672c1433aa4438269a66aa0a5e06d9dc551f8298d1aa398a249487fc8532548ba03fbfcd2878e84f622633cc31abc3f84ec16629b3d81373f94cd4e52a49f929989531d0fe2042c4e53194640c45055386f21d367d13607f51903279a50e40a75121f61ec9e459a488a24242453fa64a90a93a9741d662545279488326d1254c743d906459021de81449f43e9360b627c0cd21a5129d4ba8429e2a828459ec1e6af3d956710f69b0970b29b3da86522ac14c45652f35384bbcd56710f35392e51a3455946ef4485312ef31214b937034c844c4479a340ce7546a8c9b10345837c44f346a5d52ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x9000c00042000000000000000000000, 0x42a1dfa00000000000000000000000) :=
  check 8 8 14 0x224137152188e8fb888de4f44a0c404e98a92e036a3c7795c544c62a263154063b3503a66b1b3b8db1144a8c8882b653278986f8392e04ea460259226ad4c88f11e8d3bc14611aa398a032987a3b35087cc4c64d9bc234ef56c4512e500ea4d949549147444ca38a88308f25a8e6a4a44bc746d37cc51222a2249188cf4488774b89744a35d220e831dc44cee8f0839b49141ac425e0e1be3a037cad3f25c762a84a25baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x9000c00040000000000000000000000, 0x42a1dfa02000000000000000000000) :=
  check 9 10 16 0x2f8a33f826a242f8509133125cfea3099448a33fa6dca132162834d9b411b114da244c8991424f5131141506977783a54f3513a9b28c25e2283845a9c2226344a8c9746b944c86541816c8936a0d36458811127d888a24da1133540a0d2e08b2fa8480a644063a8da221146d8aa2546ef97a1c0a14c9d28aa8e6a0dd4cc9450890a65d2475126ecd48da3a1099283ba65067f6ea8c495d2568589dc47492ac67e4f0ad929fcf62226d448264638dc9446d321133595c75ba9b8188b2628d0ee9908d31a246eac41126d11e44b743693144a34c6a7056c0cfe11d81b74e958a6c11b9a9fd322355a508ad8a84acdb312628d2c51210641096891064da644de3a8aac5baa354bfc1d28f2b5221d28f1fea71fd4214e3f9fea126ae94384e9a5022267f0ad82a5c25e4e4dc1d3211a8913574a026e8de9911f4391a23a8744892c151d07b4783f92d13354ca5c4e88ebfd124740df01374ad929fd324744767eff58a6c4488e9b43fb75321bc6e8dd4cc7c44850a664a13b258483fa246e87f8493244c9e3b3f20237532415128f4b825d1e7b41d5e810af9a929509022753204bcd4f6083d34fb254095b27848af12735a5c2be4f0709d34893cd5d2dd9093d09acfd0e9b12b3d8af40c9e3a8b8182362ae9284235d2891034c848a0c81588b144b741ba83ab4fe1064499c7f58a6c3a612898e91d28d2b62a045a063aff6ea9c494ea1432583a1223add23aad12556c25074c883c94959171546a5d52f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x9000c00011000000000000000000000, 0x4281dfa40000000000000000000000) :=
  check 9 8 15 0x4183ed3a77559365384190955cb512212931f6ab48424b09559269d83a544ec378ef2f9686f2bc2be5e9d5587fc6c888ab7d90f256ff1fedb266879bd4f1d44bd41fe834d888837a4cda91055cad2608f9f9948379c24a78a9152268aa22ab3fc4ae2a4b51d7f84dd1e6524de60ee3797557091fea744ba44883fa743f9e526558ab0918aa4ca32750636c8191d799fc799b6af4d8494ef2f091a088f24e1e26c8f2668fc7606db3fc2464a1de0e12b2189aacde21e474fe89146094d3d379a9961e81a3c8791522b0f9484be4b0747423b2f31a530f9a88f26e28d130f6da4c9784960f353791347aadf61e47990f20e1ce1ef5499dc1fe9189839b6c9387a3c96823ce725349228e88ea36ff36dea8307fc6d366d036834c961e932acee1fef547a7421e69948ff4dc499fef58ea553228c6d1461461fe526544b6c1b4fe44bcc0be6551c3c51895a36734c824ccedb79bfd4edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x9000c00010000000000000000000000, 0x4281dfa41000000000000000000000) :=
  check 9 10 15 0x568ef1555b6c1e6dd8184c9ec7ab75b63741f4ee284f624a773d5badb499fc818369dd561fc3f87d9dd06559b47b49bbc748dd7f9151ecab778831152c8f27f6d87f83c9fd02f303b93602db2561221c3dbcc7f0f66ebfc1b63a6e86d10e8123a6ebfde7030814395649bbc1267f2ac479ee7e1b425a0c1dcf3012b4ab8a8f3097c846d92c55badb3ea6c928994181331d36c6d3646c9a91192c540db1d32892cbc21e5f2b0ad3f92993bee2a9304e95b2910e929f656252777d83d62243d15959f44be02fb21e18df68f21d12ab778809ea7d1f6ad0da2854f1d042c251d3e8778ef87ca40da7d77c760256d34978879dcfe06d1e5264e9ddde23cef4d8539f644a1335055a24fa7dbbc0fb3b41a6e0249453a6d5b1511e21e913b86d21e9929d122244063ea71dc7d832a64898797c48a3cfa0898fc564e07d2647e3d43a9f47aa66368326a1333599c3c1eb338e81f4cb3587becfe0a740c747f91f154db75b6a302064f0710649c9b838a3c9c474ba956ec0de60771216ecd49b31c1c23e2aef5584cc0c9d05b84bd501051bbd1e07990d0cf328d3609b84c749a9de28d367d80c545383d5463b9f481a54454fa53a448d82547d959ce1e9914e2548da6607273184ec9428e370108f9291f4c89ac6cdf0326b0f3f89bc0c13b21244d24a4f3154db75b6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x9000c00005012000000000000000000, 0x4281dfa50000000000000000000000) :=
  check 7 8 11 0x8ea12771cc4a4be1c49497ce645c1c496124f522f91161163d488913692110f95a432f242f38383f9c41c516550713bc24328458e2650e25594a45f26f1221cc6b4082fc3c4a9097c9fc913891d0ee910949c4ee730be8b32838a2c9107784922f9122db37b74194e60ca8b24477379211acbe3f81ea7148cbe120ee9117c6b2524acea17c913b86b45cbc2a8d61163acf5252fb6e1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x9000c00005002000000000000000000, 0x4281dfa50010000000000000000000) :=
  check 9 10 16 0x23b0f25e12f2f878771f27fa448d37c941ccca2252e3b925455f24541bdf3257fc2427f099781b5031d455fea702767e778a82230f484ba5f19c0cb0f2f9dc11aa32f9fd1602263b0f338244ca4b9c4ee3f048cfe227f7dcec489133f8779fc3be2a911ca77cccde4cc1129189a0e6f111998de7f0489472b8abbd161254567e7f22aef7d8911f28a92e7f0ee1259f90cfe43ddefb0164dd389746b87843d2f117782d083994ba28c598797cfe8b9d82f825c652e97d16710dd84807efb32a441c4be8b4b94e7308d0e30929832cfcef7d8650a324622ef459dc1de5d065199dd2241c53a132b22aef3990f0711f309a18ef7da45334b832ccc3e66695c3c1098a9548644892c5484be507224ba35a45166f9791106f4bbec27437a462a0e25f07da5cf937666a59be1e8b087a2c2fa9d2e123150fb3966645c3cde896dca422cfe51839a9cbe22d09838929fd0f28df2266430e6891b4494fb8abbc998ee1de122abe48a844cce1e23b157d887c5622db378a7067538de5f06dcc5f61b66753a251a21f3141c43cbe7c8df250db378fefb5085f4ac8492f99933022cf47199c3d156d9bc0e6659f86f4548a9cdb6fb06f0de7387a2c1ccde4fc08aa3398db2b2f8a305f36947116da9d2e7500db254b94cee5388b12b39a9dfe04ed2e4e276273f01b48a659fc246ea2cfe1fc48444cd69192871849dc3e64a3e6261234d8aa34def3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x9000c00005000000000000000000000, 0x4281dfa50002000000000000000000) :=
  check 8 8 14 0x37a040fe9925c0c11275256993783e52b399be26a7121539163e48aa9d1aa304595cfe09e4b1dcde0ea6f0754d916f9579091f244d12489bcdd53848c549284ac960e1de2a6f0feaf09737a2c4ae2a45a9d1a08e7f0ff358fea72bc84a5c3f9095795c6e88d838a789a1220f212424c4989d5298392984be5039291320697206dd8e9bd32f3131458369bd365183d47599947113cd4e43c3990f459e69703e4ce5322ceaa31f20ff2f9d546245e6a7468794a47cc0c246424cc329d49d87a5c9b29d32db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x9800c00004000000000000000000000, 0x4281dfa51000000000000000000000) :=
  check 8 10 15 0xa122289274e697045a6cf24088b4e87d44a8e5e8721e2262a4444a4fba3c55221252cc553a00be5950cae52449297dc544ad1622e2282a1ef951845a3e992249eca494be4728917c89144c4447d33051121dd22122f92262a0f536a660b2f4ba4c45536222136790de89468509d4894384a6670f4c9cc4a5f63e4486527cc3d0550894ccc94bed1205f37c3d32934b83d9f20f28d9291624287c1532735782f83ecb275439e44a52621cf250a5c438fa2849149be49488710e793e89345894a2b3d7da2546db11220b2f11597c6c97bec254f241532264ea10595d3c8abed12db4b8fb0798a8879dd1216d2edb4e81bce691036a45f61b437c3d3297498224b2870794a5127701e4a6598a8439e52e3b8978dc944f5124550e1232f4bbed46ab (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x9000c00004020000000000000000000, 0xc281dfa51000000000000000000000) :=
  check 7 9 11 0x36c445b6222db498fe9104a8ab369e4de0fa2069537bccfe06f3991aab53a5c1fd0e1f33b081538fe212dd1f2a10fe459e50f377fa8c285b67281b71555a44a12c8810817fc0e1203dbcd02146876d9ca530ff14636b6d0e7d3ca740f65d090a65160f2994a9bc1be0e2430541d097ca05e60f64bd143ca8c1ecfa9d04cc15e651a9db6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x9000c00004000000000000000000000, 0xc281dfa51020000000000000000000) :=
  check 9 9 18 0x12e932644cc0c122651124ca5d26126a70e69755b9455911498934581e68955927154e8fb1e6791f6890559e5eb110f34cc0d2e24479a655edb044e525f0defb0dea72652636c6d8486268aa4489a650537a4d1608b50a4d3a4bc1128747cba07b30c851f37bcc2069945890c0cf6db10f4c884932264f63f1e62254e3e9325f2228b0456572f849ddf214ef90ee82a2482a65ca1172f0897dc45056da4d2e099116a790840c7e06f323e29e2a3748f9ee06db5788b09948a4c17d261cc9306d829f6db55a74243036d8f33d8449744565edb55820f214597c4565edb49a5c2641ed2303485e6053ca52e7b0a190a65b6af939c4578de102f3539264c882a524ca4c1252dabe26f3083abd022852727458810849ecf21126f4c837a1d2a3b91f24f0757bce060993ba4c424f64251220b1f4953240d094a8933bbcc8788b20645bfc974384587d50d0d26a3132af7c845a8c06f92c46667d8949be261f29112522d0f889f2a10993ba5e7693729fc1e5b607f24d23250db87a65f221ef906dc3df2994587994e610617986f184e6794a829d12933fc6ec0c1fe892454e3e81fe7f3c922871ba9345be4284b240853a45f2184814481f3252cc547aa24970f592b74f2db51889a0e24a7926440a447f8184596c22c3dc96268f9fc40a9df2f310525c793767243d054c87b0f94a888bd525459e43e60a87a64ea28c3e62a912654edb57824c4450544a2aa32bcb27d0913582f9c5268b2223e62a1b6a344a9c2860a2ac871bc22cf60a72f9648b878fb8aa4e5229c53a8d12082a4cdb87a2c518ab87a26a77ccc44c89383a2a13ba49662228c970de990f65587f498931267b45a465241c4ecab89ca411691499b7157cc95ca8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x9000c00002000000000000000000000, 0x4281dfa54000000000000000000000) :=
  check 8 8 14 0xef1257784dc040fb2139a5db6790e91f5ca1de834a9b691083b94244eaf936ca3318959def909131c1d2a1e40f6f91f2db3192a8d12b7c8f6ef0de1a5ca455de6d913222ef7c9d4254ba6da764aa10f34e875418e92851a1d5222143750641e269525c3e497878389432d489d4de1b60d637a54ea9184aa44687ac1d52778779f2772544a952f328c96237531baa310f399469d9a83e5e69b0dd898953d4eaa93782549251c7c1f64b090fa1dd470f11a1ac773e83ec25e6970a38f8a384b75b699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x9000c00000000000000000000000000, 0x4281dfa56000000000000000000000) :=
  check 9 8 15 0x106913d84d9f43da447f40826e4b09136974a853cd40ea53a447f37a3437a541225d3894e1bcfe12b8aa26f940d1a8b08e91a7f1367d9288d458828fa4ec8489be54e815083f9340df2183a543a4e21c5024593503ea04df1f49e0e1bc3fc751f6ec0c1bd3626c379fd4248498a552596890a6c7f1214d8ff253e89512a50a4a6f468488ff1f44dbaf94c853a751d14e11f9ac550311637c1cfe37418e2aa71d5228d046cc43ac1d2a275d206f83a067f245ba9954bcc1017996e12137253c8374b27946838c24790fa1e67d29c7990a1e97408409cc90879cf60647e2287be41217cc0d0f3db743764e7783d98d1a0b68d21e7b3fa2c2752e3bdf221edd222f946894cac6ed0c47d2782bcc9b882a7536468ff033dc947c87b11b46b74978088e8799ed3a469a479be60aa7508a110f40d42f90913aa5c9d03fa848f9283d4fe954583fbcc31c454e8d54882cb421f3580a0a8d040e42879f64a7a92d0f38fa349d989ec48451c2428c7f8fc0cfa0f33f89598d4628e1281c7c4693d51c3d2a1e64687d51c7c1fe3f0311a4ad470f50be420a9d908779f48d8792724b09405e60fb212361349d90bd50181a5c9a9438d86b07f92c6e060ea9b49ca928604c48e73a9c9cfe49c7f51ca43f936f98486b0757ca3435aa40ea8b468fea387b7532db (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x9000c00000000000000000000000000, 0x4281c4200000000000000000000000) :=
  (branch 97 (branch 96 (branch 80 block0 (branch 122 block1 (branch 128 block2 (branch 68 block3 block4)))) (branch 90 (branch 80 block5 (branch 101 block6 (branch 129 (branch 86 block7 block8) (branch 136 block9 block10)))) (branch 84 (branch 86 (branch 100 block11 (branch 80 block12 (branch 70 block13 (branch 60 block14 block15)))) (branch 80 (branch 78 block16 (branch 70 block17 (branch 142 block18 block19))) (branch 116 (branch 83 block20 (branch 68 block21 block22)) (branch 122 (branch 83 block23 (branch 68 block24 (branch 77 block25 block26))) (branch 68 (branch 152 block27 block28) block29))))) (branch 86 (branch 99 block30 (branch 81 (branch 119 block31 block32) (branch 78 (branch 119 block33 block34) block35))) (branch 82 (branch 78 block36 (branch 99 block37 (branch 81 block38 block39))) (branch 85 block40 (branch 83 block41 block42))))))) (branch 96 (branch 109 (branch 87 block43 (branch 81 (branch 80 block44 (branch 110 block45 (branch 74 block46 block47))) (branch 99 block48 block49))) (branch 81 (branch 121 block50 (branch 125 block51 (branch 129 block52 block53))) (branch 77 (branch 121 block54 (branch 125 block55 block56)) (branch 73 block57 block58)))) (branch 95 (branch 121 (branch 112 block59 (branch 77 block60 block61)) (branch 85 block62 (branch 127 block63 (branch 79 block64 block65)))) (branch 99 (branch 85 (branch 112 block66 (branch 84 block67 (branch 119 (branch 101 block68 (branch 125 block69 block70)) (branch 77 block71 (branch 70 block72 block73))))) (branch 90 (branch 101 block74 (branch 109 block75 block76)) (branch 88 block77 (branch 86 (branch 77 block78 (branch 84 block79 block80)) (branch 84 (branch 101 block81 (branch 109 block82 block83)) block84))))) (branch 100 (branch 87 (branch 86 block85 block86) (branch 90 (branch 86 block87 block88) (branch 85 (branch 84 block89 block90) (branch 88 block91 (branch 81 block92 block93))))) (branch 90 (branch 109 (branch 110 block94 block95) (branch 85 block96 block97)) (branch 88 (branch 84 block98 block99) (branch 86 (branch 84 (branch 73 (branch 76 block100 block101) block102) (branch 119 block103 (branch 77 block104 block105))) (branch 85 block106 block107)))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = true)
    (h118 : c 118 = false) (h106 : c 106 = true) (h93 : c 93 = false)
    (h98 : c 98 = false) (h103 : c 103 = false) (h123 : c 123 = true) : Goal 195 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x9000c00000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 106 ∨ i.val = 107 ∨ i.val = 120 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h106
    · exact h107
    · exact h120
    · exact h123
  · intro x hx h
    have bits : ∀ i : Fin 195, (0x4281c4200000000000000000000000 : Nat).testBit i.val = true →
        i.val = 93 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h93
    · exact h98
    · exact h102
    · exact h103
    · exact h104
    · exact h111
    · exact h113
    · exact h118

end OMA.APpair49b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair49b

def c (i : ℕ) : Bool := (0x4048002014060019010c09800602804003202080100840 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = true ∧ c 118 = false ∧ c 106 = true ∧
    c 93 = false ∧ c 98 = false ∧ c 103 = false ∧ c 123 = true ∧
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

end Tightpair49b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H3_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h121 h97 h124 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair49a.forced c h102 h113 h104 h111 h107 h120 h118 h106 h98 h121 h97 h124
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103 h123 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair49b.forced c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 h103 h123
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
