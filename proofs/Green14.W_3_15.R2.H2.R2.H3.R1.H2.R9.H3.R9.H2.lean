import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 202 positions. The second does so in 201. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair40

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

end OMA.Sharedpair40

open OMA.Sharedpair40

namespace OMA.APpair40a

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

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 202 c → Valid 202 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 202)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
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
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Impossible (0x110002c01000040000000000000000000, 0x5029144004000000000000000000000) :=
  checkBlock 8 8 15 0x2166949a2c3cd92a528c0f399c8c266f352bec2952e5d85da457e7146877b0c51bee0a0f34d9a4429644183fbecff4da8d9315089adcee598235774f3ed26618918b38284aa8d927f186ef0831dd765985fc54e28d9d8a7987350fb5fc2cef07d9873d9c83d8ef395190ab717e2ddf661d5c1473330e6a77ced421927d265054542ce0a508bb83b0e3f0f07d0fec36491a12b0507d3f87d30d36a13248d5180e32392a3576f721e859235f843cdefb5b94626499cf41dcb7250f3248fb87c5424b235d94a21e7d9dc48a6c7da4abf8a9c51a23e0c394c7e467da6c09e7b1cca39e9233ed3644c37a3e47c8d0f13d87bee5216ca3090cf5870f43adc26d2e43df611a5bd5c49b1e4abf5088b18e9b2344da8d150909666a2fc3ccd29b8aa959303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Impossible (0x110800c01000040000000000000000000, 0x502b144004000000000000000000000) :=
  checkBlock 8 7 15 0x5394af30c961c7c21c1f5469b61992a1082af67a8c828d4246c5c11a6b99af53617a18ebd82c8c3d91641447a8d36a16185ea344853626d46a12660fa9b8f87d5092f5e8c326825cc28552c64538a125c2f49a6f938c38fa4705798295e68516e48af4508919a4915e96f050348ba7707b4db0cb750a8df715020d4e5bcf45ba8df62762557b3d4656623c3ea9c64c7c1f73d37af4a11352e893c84a35097b1961c3c5380fe699da9d92419421bc21d463da8536f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Impossible (0x110000c01000040000000000000000000, 0x582b144004000000000000000000000) :=
  checkBlock 8 8 17 0x147332fc5994e8507f4585397616a10919ea0abd1060833fc654e107195981c4faa52cd265f838a5c22d368d0b2c909732516a72fc25e4eb3027df6832fcb2a39d9130835194e52c6426c14bf3263e0d68d08d9ebec1c6b3190832c825d66c33ec9b055e822d3661af4b3232c71661dc2f4e28b31c93234d206f4daf5225d21c1f43ecfe779391a1867d95632465233ed36a3046ce5f6bf50c545089aa8453c14e229c3da8425d4e41943050c3528a153b24fe5f84fccd1a29c1bd4f054dcbf4dbdc27a4d4682350b37cf4242bd37a6c13d5e974de4a947235082367a4d2422649b9e91a136591c62aa58c841c2c2949e9b1192367a995f8137159fa8c484b218e4d8aa959303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Impossible (0x4000010002c01000140000000000000000000, 0x105029144004000000000000000000000) :=
  checkBlock 7 8 13 0x1050935fc2d1317e5ba1630c9b3fe66126bf0935fc4c2de668f90803ac84ab1f42d26bf63808e9b4396f1f48547030b79192108751c7e068281fcf6b731c037c9ce6b72a4a23da6e16eb12181a0e21c486069b41cd24844789b2a8ef1869b34a43053fd46f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Impossible (0x10002c01000140000000000000000000, 0x4000105029144004000000000000000000000) :=
  checkBlock 8 8 15 0x3982ad057e6f16e0f6a34db0c12ab70c396c7cfd819ef0711e16f295f8b7759fb131079687f7587f136eb40c26e06c33ed6e40d7f0b13385828cfafd2dcf716e23c8751ccc1ed2e152974ab0e1e25424e1e13646afc39ade0613703999bc04f9ba8cbf8192717f032dd0b909f485829aa4a310eb70b72d9469520e1e10ea904894d0e3dadc21c7b348de9b81b0e3e24f3927607f51c9c61aa42554625586b794c3df616e590937d986a91415fa2c4a5fa639ef4913618e6f25d860fa25d870f59922831033f57e5b8879ef451f4912dd8695838fb04f43b0c3facc398b31ccfa43df661adc49cfd4990b459037dafe273d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Impossible (0x100010200c01000140000000000000000000, 0x10502b144004000000000000000000000) :=
  checkBlock 6 6 12 0x19f210759e8833083badce7451540deb35b8b3419163d899a4c3cd3337a2eb32a9747d063985264d8398f6ef1dea95b9163e82dcb2ef08f77aa47d53a1c3a89394830a2d9e8f88b2ccfaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Impossible (0x10200c01000140000000000000000000, 0x10010502b144004000000000000000000000) :=
  checkBlock 8 8 17 0x2dd46fb0499dc953985ec5df74540c81bf410e51bbc3f50e47ccf5192b4aa44698b8215de5d85cb42ccde3ec47d0e519a428d365ba4e14f1f7ea462e87a16067c0df713045a9c9b3d84d9671f37851c4c14e51becf717a385ea9c9b28e4612afb1464ac3c14d7a54967135bd7c1367b21ce6146fb5b8126737da4727899fa2471326e1608b43a463f52667a8c8987d4a966b781d24217131f4c21366f21ce61228d3f49b819528394843d37a0c0ca71039b8488f33ec0d0b498a364c7c10eb728c51a2ca616e8f43d1f5390f40d1f1dcfb139085bbf42f4a71309b3d94e0913daf56e67bec11b13a18cf4da167ea0e0b3d0b751867a8e4e50cef49cc98984dc8d2d85826cb751d760621c7dc4cef26c4dd1ea799e246f74d92b0b99a0a0875e952a708754b1ca310e518c728d227720654a6d0725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Impossible (0x10800c01000140000000000000000000, 0x10522b144004000000000000000000000) :=
  checkBlock 8 7 13 0x146c396c5c85986f70691d5464585196efb3b816e47c2e6e870fa05b9ba46691ed8622e7b2ddf6a34dc5416ea3485860b716ea37dc54f73b820c63b0d0e1ecc31f6ff2dd4691c5437891c2c91c1586f74dc94878cf0b78a82e9cd6631c8b61c4c246fb4d91616efd455870510616c7b0c2c71cc8b61a1c2ddfa1ec7f986752362a67a8e8a12efb0bd379457da6c26cde20a6f46acc234c27da8c31d061f6a347837b1c2ea8cbd43b0caa30c1ee26b32dc5ba1c3fca23fd0e3fcea5ba8cfb19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Impossible (0x10000c01000140000000000000000000, 0x105a2b144004000000000000000000000) :=
  checkBlock 8 8 14 0x439fc5fc2cad82457a59a0e3e53853863a0d22bd01ce4e5f9fa8c63afdf62cca70c72a9748707d9fceea3049b1cfabf89c549b859c7ccf126bf858b32fc45a8cc746808b909a49a6f0fabf20d370314629c4894e7f4a885c4d8e1229329c85b0c0c334934de9b5ebdc45517978b337a665f93345cc329c3eace3e1fd1723e3fa9c9330c244ee31d4ec90c924cfabf89bf420a5f9be068985f9342fdf64148728d33418e21465fbee2715484083949be829981bd8e8361bf4aa0639462a24dfaa314625d663248763afcfb19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Impossible (0x4000010000c01000044000000000000000000, 0x105029144004100000000000000000000) :=
  checkBlock 7 6 13 0x2f58705028d172d81a8a17e9326605b61aa438aed2e176711857f2d0fe47d6e85881adc3da8d3611626e06b72ed7f051034d90754a16c984b6c1bd0919f2d3b8379de67cb5034d82d97a5909b38a44db1ee85c242ed3648a0e0a26c24e6627e06b72a592eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Impossible (0x10000c01000044000000000000000000, 0x4000105029144004100000000000000000000) :=
  checkBlock 8 8 19 0x21420f2384aec102b39ab8496885adc51666e12ee1242428d222de132d75bec85845ade067d8819038fadc3f50e40aee12bf11710b9aaddd6c91b62dcbd2c9d644c89bac4b4856d9df0f4585ebad4e2f43bdd62dc4a5f67eb6c2cd2e41bbc16e876d9de5987cb46d84bb6c8341d868b94e20dfa7989385ebbe46c37b81665a24ea75ebbcfb36c2ed368375c140511650ac377946538a77b842e5a82adca975b268a21e1df0f59a5c1469b206fda08949fb416dafcfb13623eef24d6ec93e875d24bb17e1d6a7379643f60a36d7e1d74964c7c22e0a2ed0620422d6edb5fc0c40864a8cea771051d6b737af52210b12959c0e46972562ce16898a77b803dadd871f37906fd244a381c15c33d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Impossible (0x10000c01000040004000000000000000, 0x105029144004104000000000000000000) :=
  checkBlock 8 7 18 0xb308aa94ee81b6c1298ab6e8213381b6d6e53946fb038c568224f15598a247c10f1f42e4236c0d6ebf05905943c0db610b9db1d1775840d0eeb5b94ec908540c9329e7a1c23850f0322ceb08b42b0c93031cd6c38a81bc9ec722d0a43a9c226c74291381840b0c0817ebcd0b3ac7f0306f4c8c2851d663a4cd6b30737992326acf1ac19e818ab84242eb8fbcc2059e4d88788167c55c25b81a8d06136e13cc3cd06a71feb30e2093709e6491c58e07b42b1d4e1dc851038f899709fa93599ac127151154dc0dc21df1579a1d2e1e645c61bccb321093758a7b1c9b799ac40cf32c8f33ad8e8709375a168fa06b709b77a9d920fd59a4c107418aa8c89841841d3e7685c5526c70937e89b09920d26fd59831e2a7ed3d1752c0d7f19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Impossible (0x100010000c01000040000000000000000000, 0x105029144004104004000000000000000) :=
  checkBlock 8 9 15 0x9b14e2f58e2a4b381a0c1ed4e59a5cbf029e0a6f9392e14f057e97e226a91fa89acc7d842b0d064ba9c8bafd8f4524e59a660c34bacdfa04faf62a7ea0c8b986b363a065507dcbc63a9d2e468fb186fd22f031fd0612d81c5d7ea50b7859e62cc27de659a9e3e0c741bcc3f4de53acd7a42ccf16611663c54fd43d071311524ebd5396f05a2887853a5de6830f34b98e7da6c90b0d4aef0a54691713ea529d0629424df65d94a44d4e8309f5996e3ee8a27d4a8d35840d6f0b4a4a782bac0a596bed0631c31d4ef31e663acc0f377cb666106f32cd8e6b8a8818d6619341e71526a9cb313ea5085b0e1e0de9b818c335aec2154e979087dc0d0f0bb87a0699cd427d161e64b33d4f151f613e8b8aa362614f0b21659c5459c0e0ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Impossible (0x10000c01000040000000000000000000, 0x100105029144004104004000000000000000) :=
  checkBlock 8 9 14 0x2170510b4b8bd7dc545e8bd61bdc2993617a9b7b81269b97c25f613426e1667c0d2d01df2d39a069b5b84dc2d668d0b33b9368382bacbf04d91ea52ce76848598eebb3a8295ee2ee127708d294c3478a54dc0c09b2cdff09998ff0a581a6d07858ef11a9b2962b2d4b8144d31525b0909b81a52b708ac0d299da95f62170347c3790b7592eb38282dc8dac81365a46ced4b15085c164e08d368ff275b98e107a5a4c8d5dc2447d0b36885a3e42063a352d8aced4a0ea8d4843494b2d5dc0d7edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Impossible (0x10100801400840000000000000000000, 0x5029544004000000000000000000000) :=
  checkBlock 8 7 17 0x284285ee12f0345bcc134e61e67f036c14fe7b50916eb01bcea7f5090a7392eb32460ef42c3dce0c2b78290550aec40d6621c85759763bc14a42bacbb2c8e30541869176850ff5d9e6a54b8611c447e16690db3d25c1d6835483f47f3991d54bacc740cbba39d475848e8aeb4e50f858e210eeb2ccbb5b869475fb05508a511f8294af36494c5281c33d7388352c0cf7799031064b83dc7542750379c61e7ba15661038290e6d0e738a14388717392e0fd37a3c83509d41bc39d2e8520cb220ce2a55dc6450d23759e6256062941fabb40c7e90392a1a7152c645d8879d6570966d5290e214435d687a06a538c15061037999e8520c1e7453da552e0d2fd2942550e3494b033cd929b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Impossible (0x10100801400040200000000000000000, 0x5029544004800000000000000000000) :=
  checkBlock 8 8 15 0x4650f37a0cc906fa29ce648499c63a851920cf4dcb61e10726d666f2dcc98e82cdfae770a540bb869950623c34a6d92a5226136142c939e4a6938606045d8e59cde4aa175d741c5063fc378831666f99aec4956621495708bb52c0dce0c29b0eb4d903037c0e4a9b5299495649ac42c9b125469fa207254d9a4a90549d506e109b998bb8789b20dfaa532859a6c2edfb1d3852a1761fefd349951d50a5c1425720e168992b5d8952cc37a841c53e4da0dd66384b93426d765999439ccf879d6a109b4b8fd26c21e0e9750974136eb39873aec9f8188bbad0f599bc1e6c726d42c934847e56fd03b9372792a2e1369ec944f96f1767bacf38e8859034d99440cf34d9a54b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Impossible (0x80010100801400040000000000000000000, 0x5029544004800200000000000000000) :=
  checkBlock 8 7 14 0x24e092c14e7274dc2c4a93342e4eb3052c15362150510a829a50b475670f07b79b1c47d3e106a520a70adc429052a90e50b1d260ff2aa4c4f9ec8312641c3c0e12b9ec933789320e1e67085bf4834f9fe7359847a1410f37a0d4afd4f48c841a964263c9442e1e24b0b4b5fa63c1537030ee14b294d99e26c77c950f2cd1a04dc9e7b1d0b33494b0b12624d360ee9f41b3e0a04db3e4a82d640fe7b2469b2ce4a829a4152cf3a925599365ba1e0c2b72cd2a096a4d6e6182c75420c28320ab731c33c50bf41cd42b78e94a93083474c232841b3e0a23a8d254875b820cf33f90e6511d494b28552a6d92eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Impossible (0x4000010100801400040000080000000000000, 0x80005029544004800200000000000000000) :=
  checkBlock 7 8 13 0x39e3a97007341c9e333377859c64e77f84bc8deebb0e78c882a3c9720c875d8a110543906bb23e5bbf5361424ba0abb234b705b9ff21508b764a463f60a9b348465768307f995923f60a4ba6d4b0306b4d91d267234b45bc0cfd5089b13f1f09b80a3f036485dc8c2027719e9b4f63b2740e0aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Impossible (0x4000010100801400040000000000000000000, 0x80005029544004800200080000000000000) :=
  checkBlock 8 7 14 0x12e32441536972ce1663a2619f1908f7fa0a85a843490b3d926975dbf44d8ff0717fc8d0b59859c641a646654b891a6c3fd0b8ca46b344c49936bb50bdc4b88d2156641850a3d1f2ed3625c4692eb316e23eb748cff508ff6492e9b3480d2851ed929b1fa4d89f389528352c0c1a56e1265bacc1c54a838291f10b5b90e67cdc439265b8b385a27470fe679068ec15420679a56ea10529fe16295de8fa069b64bac21d42285762065dc7d365987ba5c7399250c4c328759949b508970935093eeb64c2e8a075a6d0e46a84d20e759bfc82c4c0ff4da844da3646f71235092314241c9c4abf60a23e9b33c48e0282adc9f64bae3a61 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Impossible (0x10100801400040000080000000000000, 0x4080005029544004800200000000000000000) :=
  checkBlock 8 9 14 0x9b5dc3c63a1e106bb4292b030a4aee1e839d610f70a551909f41a9439cca21e8352aee06fd03844bd368391c3d76325e60b341c3dd70d10759829677370a59d89b4ad770f21f1f819e61665b826cc2832dd761074367c3dd705020d4afd4d8508a54dbdd037982553663c742ddfb03435d61372552eff03bc8d86d2cb64353610a4a92c4aadc9395c3c3888d4292a1c295465fb0323aeb59821efd41b840ab0f41c7408367c9e32435fe25620cef8c91d5095447861152553bd064b9961e75d143bd2e40c2a855328e30f41a1443c1dee78cbf432aa4434652a8777390d3f6327141a957733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Impossible (0x10100801400040000000000000000000, 0x4080005029544004800200080000000000000) :=
  checkBlock 7 8 11 0x2468387c34c90878ea842169b12341aed0e6503ae3a7ea85264744b9df2d0e79e88ec7d26a15d877b9c474fd50a4c8d599d449824e1f0d4b57610e974d85f11a4ba4c11a77cb61ee759a147096626c4995576778ef12d7e8878eaecb77392d1de8e9c27525a26c95bf5035da1d2e21f2d0b705549aecf33bc754295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Impossible (0x10080801400144000000000000000000, 0x5129544004000000000000000000000) :=
  checkBlock 7 6 13 0x34c2de0e69c3c7f1a6176b73bbac0bb5bc3e5614b7fcae3a84845acc8330c20ceabb83bf42dd7659986699fa2dcfd34cef1512e5981ed4ef33f83aceb1d23a8b087c74ea3db0da6081c24ba7b1fd6f3d0b77587b6196620aeb0f6b31a611e5939b0e565d875c4c7587b778ff09328b70eabb34cee22c4bb0c41aec41861a2d0ed32de0f2507192a2a2ec45c1d22166eb2ec7b16e5d9dc90c1e3b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Impossible (0x10080801400140000000000000000000, 0x5129544004004000000000000000000) :=
  checkBlock 8 7 14 0x1073ee7a2edfa7514e1a67780a6e8f8459867da46331516e464fb619660918c9fac32dc9781841e028a9a5a72508cb0e1e0c932c9c30d9e7fc0cd39287d9d47b1015996e22da6778ac4c123213a8910b72cd2319037955061a516778a9741527ebad4e24a61698454f65d1bc3f4a937a2d868710f4791614ef33f90e4563210987acd1a0f69709189acc46606bba383bcca9ec041c4f648c64ba3ac5da3459a6e619072705da36061fdd6186cf2ee4e1cdde20e81ca51f7ec940ff3d8a85dc841dd672775c0423efd598fd619f62441b656fd3ed763f4bb454cf4849181c64de14e0733f92329227013dbac40d1ab312548aed6f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Impossible (0x10200801400144000000000000000000, 0x51a9544004000000000000000000000) :=
  checkBlock 7 7 13 0x3cd666f1ec93939fcd30fe3dadca3897c5cbb29cf78e87324cb316ed34b5fa14e22eb30eaa7939fcd31093d8feb79e83f54e7349c84bbd031fb0592cac27a730f6b722c4ccdeb32ee8a2167e9dea72ee1265010e4e679ec175f61164e10ecf17cc2935b82de127b08297cc27d9057e821bed09087c24aa615ba4d7677 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Impossible (0x10200801400140000000000000000000, 0x51a9544004004000000000000000000) :=
  checkBlock 8 9 15 0x1a6871097bbf47b885952a731d0f3d0ef43909212757ea3a425173ec439944390921289a1cfb8e9d67b450a73d8cf0ee8f9df2337885acc910fea3a6c0a93fc253685c8cd349869845308d33aa4c96a46a7069cfccf4f4a644d2334cee32adc246a9348d33090332a6c19e7b5b9a650cb742d13136d33f4c23f50b0b2164ca3badce60a64991414ce644c1867ac7499d4d354d1c5b8a739906698ee18536ef43c940b35bcdcbb84a2e1cc3ce4e7f22d4e2dc22e4e931fc212935ba165d89849adc8d0b79784da0d76539bc0f6b72eb3df625b271233791d2456e49ca426e5e3f8ef41c2c1035b94e7b26c9320c8ecf0733783bcde9b29e46599091671d49bdc26cb78e8ca41a1e4a1e69b0d265246438cb250a79085bc9e4b591239f87f1bc31cde5d3de4e9282ecda6996cf60305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Impossible (0x10800801400140000000000000000000, 0x53a9544004000000000000000000000) :=
  checkBlock 8 8 13 0x1868721e1ef0f84a2610ec32ec3dd76773abf434cbb3b81fa614db0c26dfed3438bb2cc3db0cd37bc545d861826e46c37bce52d8284bb4cf32ec8b917699764e586799f69b8ac04186d343861a44618c389976266917bd15fa1d44384d97487619f6911562a041d15f6619345154ef704acdec345e8a48bf60b190d36496e07f9d68b1522afd8c889986690cf7d92b618cf64a162456f09829090ca4db0c0d29b308478f74761b4d0e34cbb1336987faccbb84994698b75d9dd2a26c8710ec309b69859984f61d587230870f69b619bdef25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Impossible (0x10000801400140000000000000000000, 0x5ba9544004000000000000000000000) :=
  checkBlock 8 8 16 0x99bf4186917ebdc22d134888b0de918084252645ccd2120645a467a1265534c4b92645c0424d2319638474f6a7424c31268489326d225d7bc542dc912a84d9925bcfc1172b3f88b488539fc9139c9e1216e6d2460614f2742d8e45440d26459b426e0645a441065593b1cba12784cdcb30f6c30959ecfea77b80a78f9cc33d225daec0c116c748c54fd061a427e9be6e4754ef78c8a725c7f11a8b1861c51649b1c1367b61bde0305085a4caa12ecf0653da9c8b3f8499fd6e0972dc939f97c7f6988a9541fcde69a46498ee5bc744160e91809fa95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Impossible (0x110000801400044000000000000000000, 0x5129544004100000000000000000000) :=
  checkBlock 8 7 13 0xe73bda6510b2c909b6981ad6ef364c542ee1e14f27495d6698485ced3838f334cbb14e92bad37051ee20a64bde1a818c9079c14fe64a6e2a5503da7da608b9f986d325e5a13ed30b78a9ee5b0f75386f619fd218282ccde61c9c0c3799fe2b053247997605b379767112d99985a67716e1872d0e32169c1dce14e7f24ad302ca9cfe5b9a7050b2c90389a6fb829921c57639c94cb43eda637c14c95b9dc2c849ca26f69893033964e61f72f939be0a64a6dd71d0e7928479bc5db0c0ef87ac50624a6f69a6ce741ca2186ef08b3885d2526f30d36fb1664f96e0bb87cf49b779e683b4c3ec8b34cbb3890320630d76d383b9e5a13ec304fb0dded30de0ae715b9dc831625b879adcde9b11625ad373c1e0a91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Impossible (0x4010010801400044000000000000000000, 0x105129544004100000000000000000000) :=
  checkBlock 6 8 11 0xce186799ec9f2896658a5c4b8832166612e9f3096248837ccc8330c932c61efb1f622af33ed267f8919bd0b27cff5992707793889c3d0b330e3155b962d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Impossible (0x4010000801400044000000000000000000, 0x105139544004100000000000000000000) :=
  checkBlock 8 10 15 0x4fd36fb08b5bb240c396cfd2e64826d16c95bc2484bf41454752e9b82bdc244ba498fb48c12b3796e660f67e9bcfb49a46551871d2453e08b48cb4193332ac556ed30c3878b34b99206b999bc4fb0da60f6d35d839becbb17617cf6399c443cd3308fd43cbb8b8b727df61770f3ec3ed3ed36195430e1e6484ba7df7093281e661418244f66f3eda69f2dc424f65baecee176d343c45d2369a1f0516ec90de3881bda6b32dcca21e7bd160a6495406f61c3cc999839bfcb730cf37dc24378d31be5a106d33de0a64a4536ef1664d9763cc79a4b1d1549122e92a0e0a24a9f2ec106774f976ef126246a73da6c26e4613393d14ca49976b77d8f3049c75e60938ba467b1eef3379f69f2cc474913b891055329ec105389be52779382aa3b3342adda6eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Impossible (0x4000010080801400044000000000000000000, 0x4105129544004100000000000000000000) :=
  checkBlock 8 8 13 0x133699661d673539644cd152c8cf22ad32ccbb22ce32b04292e6f69c1c5d843aeda675864bae26504c98a8c325c22e5a19461a1d76d383875c4d1518669a14618c913ed38982cb262b2b0df0716d1433e0e1a6eb0679648afd40e0a0854fbad0364c741d71f9ea4e41c1fe751c99451ccaeb30dfa1333fb0c4bbec1dcea7faedde107599bc7b1dd6f092921d69f379fe648c31a6619bcb21ec40da6619bd0538869a7c698d337a0a713b8b30cf8193efd0589d57681b4e0e91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Impossible (0x4000010000801400044000000000000000000, 0x41051a9544004100000000000000000000) :=
  checkBlock 8 9 13 0x9b37b4c1f71342d2e22a6f256c322a9b0f65d9952d699934503de0ac337828a5b1709b2cc15a664a442ccbb7f8871bcb782815d77470755dbfcb77d885a6d930920633d36246819bd6e2452916f13032d1d3e5bc25de2443d8cb134750b698424fe85d1c428730f68542e1248bbc3f8ef26c359650a818ca48add92103679bc3dd033789f64c2438a442529f09330aec9b84922831038493f699fa6486996e611c4ee24e6f07337906cf4dc760aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Impossible (0x4000000410000801400044000000100000000000, 0x4004105129544004100000000000000000000) :=
  checkBlock 7 7 13 0x1fc3f89739a7c7591e6f053bacb32edde5710f619a6093848739bd867f7980df43399667f06f53adcd375c7411e6f05dbbd861bc37b0da61771775a0c57a28428fe570859fd3e5da0e12652129788eb3df60fe6f10e3799cb70eb428759bd0643cbdde1d6850eb3794e7f1868379a6c20da63f8c30de61b4dcf07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Impossible (0x4000000410000801400044000000000000000000, 0x4004105129544004100000000100000000000) :=
  checkBlock 8 9 15 0x1d65dc4cb3027c24d76778497452fb2121ce41da6879d745089b256f092ea2c3b8879d66f13e21c723bceb37c24cab11d613ec32cceb1e69b3f877b0d033acd314ea2879a9e129b3d9061ced33de0e17624efb0f791b0cab451762168308389bccfe878eb3cc9b64c24ca1f6650f38aa731d0f364a3a4d906324cb091a649c41c8d86539132cc37b0cc984861c5469c0d097382ccde4d8e753d142dd930975d850a5106f04dbae4e1d69f2edde83a282ed6e16ebb77cbcf384849bacf70eb8b98624eeb2ac7430cbb7784b9dc9216ef30f34b976ef2d85dcbd2b475d709b098491 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Impossible (0x4000000010000801400044000000000000000000, 0x4004505129544004100000000000000000000) :=
  checkBlock 8 10 15 0x106e723cde59064bbe2e3ec77962f330c79c2c0972c9bdce7d9870769849bec0b13fcad86e7186186a72dcbba1bbe1f45061cfda61bc37b4cc37785ba2dd69104852e9b5896e21efb16ec9758bb24efb176972dc759e6c9778f330c30cbb999f6ef1e640d6675976b773c24878879fd09385ce27c2153e6f1fda60fed343c0f6b13799e87976fb4d870bed0f39c1d490bcd625db4e0e34c69839c5c5bc24fb7594e5964c745b88fb84c22c829cc391a5c267450f63fb845ed33ec384d34b829de67b1c2c32edcf4118608e9ed4e5d987234b84fd2ef37d83d8feb169a6ca239cef097778acbbcb773c24106ef7da465a116d30459365d5b8b2f32459315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Impossible (0x10000801400044000000000000000000, 0x4004004105129544004100000000000000000000) :=
  checkBlock 7 9 14 0x9b12f4d96e10f5b897c5d0f4d9be5afb0fb8e8256b7a3c5d0b96b4c45d6e09f8b9663ac92463dda67d89710b94b4dfae121e34c2ec6125d870f3f65a8992d49cfd8e869b262a27cb7084a7e5a67992eb06f10f37adc9795962d30b76987ea0e3e20df6bb3b88330cd33243f96e0ff91ccd2922e45986bb69cb422c45a5d6612f296984589159ccc8ea2ed3096974eac35dbf60ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Impossible (0x110000801400040000100000000000000, 0x5129544004104000000000000000000) :=
  checkBlock 8 8 14 0x48b1c436468d0914193658bec26d629098ed308ac0d06a509a19448a0d8e29dee23a9f1869b69c1418e5da0e3208cc8e4ad32ecc37b9621e67f1e6c714e08332a9c9ba6d8659c3c1393da6d86f708f4f826e7292c5d66d382bbc26e5a3ed621a7210b369bde4a4b40d72f96bed4a11d4fa0cb72cc42a2c0f6774f84bcef270b792bbd36fb09b3f91d13ea54190aa782bac358eb1074194e32c854a5886b0eb96a963a052c65860a51beb248c0c81c1cd7212c64a2342ccbb3794e1f6832cc8b29e4211efb29e27192c62a1e659c9c045c9e7296995870f052a9cca5b966eb11d4188b5b8929bd6661b4e0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Impossible (0x110000801400040000004000000000000, 0x5129544004104000100000000000000) :=
  checkBlock 8 8 14 0x4c9b6522ec91b0def0506b458eb34d3616eeb087cf56e54b9d4e34c29e5aeb86826da6f706996e8f81b9c2ecde8590e10ec93ed6e0b77d9acf753bae4a087aecde64bbc3acde439869b0c318e75a65de3f936a7829a48189979826d06eb0b71fc4ba6cd24cc84ba137030b773bacd6176e71ceeb4390310b649ce13e594184db250eeb3de4a43c5d9137dbae1a1de13947c9c165763dbbd864dc3c0fe9b79976f724616ebb438b7458fe1e7272ed361de4fbeca7086bbd769941bae0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Impossible (0x110080801400040000000100000000000, 0x5129544004104000104000000000000) :=
  checkBlock 7 7 10 0x915d96f1907735bac49e3a0de64a0d0e041aee329158b4c0d6855d881c64ef41a94166699699220cb32ecee34cb3166c329c5889161bec29d0abb8cc5479919619665d89eb0e1e0fea70b74ca4a777583ad3e1226f5da0cb709f43d3237acda705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Impossible (0x110000801400040000000100000000000, 0x51a9544004104000104000000000000) :=
  checkBlock 8 8 19 0x1a72d3243dd3641a947d831d3e83938539fc2cd869b324d37bc1441863a0e32648b30c32d8d68316653a5cc93f8b16981dd2f2f2c429cd27f106914dc5431de61fc063a464e6b8cb0cb310a52a6d065d89b136f32ed2e0a54dbcc9f106c30bb48841bcd8f0505da0d22b17d84656315294136838584dc8c9c9368361c161e64853b0cbb7b827dee48c5d8b12ed2319379927fa2f250558ca5b150c327e4e43c798bb26d0630d1f27379276489f09158a6c7723e470569bbc2961a13eef041a94de9b2ddf623b2d0b7358b37bc95a624a9f043c950a10a6b12530a1d4a9b6482964e830a537a9c598fb4894e0ef86a0c3ee7a9b52cb45988353962ae826e4e83215f71d14a2ec8342cb75385359869accee34cc924cb71bc3246f3494b2d4dc960aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Impossible (0x110000801400040000000000000000000, 0x5129544004104000104100000000000) :=
  checkBlock 8 10 16 0x830eb8ea346d11a910918c992469075983d986f70d30d2c93591aeb4d9142353e06f64aa5365983dcd28c94434c136b39197669cccfb244d68d7788f2cc11713699f61ac37accfb7f9ddcf15034c84f73b8918c93601de3aeb49886bcceb34a6c8364a94154c24c849bcc63c55210eeeb8e824d32bb4883bd228c9746d52830e1f3b1ef1909f699dc87848adda67db9d1e1867f1870f24445bac8ba1e530f7919ac830aa06f75a1e8d1fc1bd0f73b4cd27710f73c1d6604de46b342cbb9cc5cc312234c37b0dee63c94618b37ba2af30f35288e9bd6e24e4865e6f7d834acc612ec324d2a592bad3705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Impossible (0x4010000801400040000100000000000000, 0x105129544004104000000000000000000) :=
  checkBlock 8 7 15 0x14f397bb0c4dbcc49d364a566eb0e158a2608567c14b175a2afb0558785db845da6e2a0999be1ebb529073583adf7418990f08aa6c5d883cccbb42b0e1ee13ad1d588b330c538799fc52a7e164759e3ed62eb82a0c46470a162a0eefb1f70f2566b8985d9bd257b8611d71d1360bb42cce2a7db85621e6f70d2166b142bae0a8d04d955063ee16041954de9b8a811732aec9f24cde8352852a6c7d8fb24a2a54a8a9bd36ef1f62ed0a1e66f22e2a1f68f26d4ae13582cdfe8d2941ad0a3288b8ab84529665bbae2629461cb448e4aeb1670b3ce0a0938e87b529843b852bccef4d9bc428fec37b81bd668507dc15d71d037aee6626d862ed0a176858ab8562d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Impossible (0x4010010801400040000004000000000000, 0x105129544004104000100000000000000) :=
  checkBlock 6 7 12 0x29c25d4e8b20c5d87faee4625e85c9da67e9ad190d35d92e43cc287020e1ebb26cb346a3204937a351969ac408369aa68a061c3d06b18ca1417689c3d2e26e9b6981acde8b0d683548c2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Impossible (0x4010000801400040000004000000000000, 0x105139544004104000100000000000000) :=
  checkBlock 8 7 15 0x4f92e5952a0c29d9242c69cb519528c789bf45889e99f2f19f13136b1a2c2412eb329e8a29d4a23ec328eb3095c668aa78291969992f71f620d7648d8643834e0a7e9bc5ba1cf74d87ea1c7ebde32187330c989bf50f069987337ea1c2ce66f70878786f7ba1445d7630dee87c14aa1e72d0c37e81feb335ccc4dbdda7250c39c892c2dee24af769c14d211361c3c2145d98e6f35a26589fefb1257d89b79b26120fb618975d9ec870972a4d63f5868f03cd4e973d92725ca93f8186661ee2ed343a6c0d65943da60bba2cbc64c4dfa8352bbc28e871e66996f050f3829a61768727d0659105938f391835c9d235d85ba1cf7415362656655a2889becd30b3899ef250f32654e1bc96bcd67053481628d91d152508d89962fb848f30fe43b4cfb089becf63f90ea7037a9c9f2c82a9bd0b093c14aa77a657654a0d4aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Impossible (0x4010000801400040000000000000000000, 0x105129544004104000104000000000000) :=
  checkBlock 8 8 13 0x2447f0fe42cdc1a60a1fc52a6c6b42a9c27cd605d1ad0b150bafd4b88c9fcfd63830cd6a52c50569a0c1cc82b0cde648379ac4fbec8cb0cbb6981ef05619bcc953869a1c2ee1f052c40b699a7df6058a462e6f5d9dc1f69734cbb528aa1fac30b137986bb48c6506214295e649442a5c1bd4ad39790f2d0a56992e061aecdf1548c6424ac37b81231737aecf769c14414a53490ec94dbbc588bb0679a64a48a6e0a10ea569852a1c428d3439dc9b2c42154e495761debb3b9621e6a7294b14dc1506eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Impossible (0x100010080801400040000100000000000000, 0x4105129544004104000000000000000000) :=
  checkBlock 8 7 14 0x45a9cb30a714f155d9161155b9766f699ac53903598cf619a611570a0d16107157d891037cb5c209a6f29d4a835d89114ea533d4516653c54ba20f0310781a9413b37861d654b0399c9410737cce4a1868f5294efd0b7479662954f1535c8452814b5999c864a08b4fbecb30e13a94aa734e2b131861f645bccc306545ace4e0b3949bc8aa9c8b30c20d4e45986cf818819bc20cdf1530da70502aa148359822b2f3bacd762edf634c87a3c7f2cd86b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Impossible (0x100010010801400040000100000000000000, 0x41051a9544004104000000000000000000) :=
  checkBlock 7 7 12 0x22e1366b7db4c5d9452ecea1064f42827ca779c0c35bec3ee1699b4d4b21024f0f61a2e65a28186bb23d066542ac458896a8ab13a85dac50b1d25e485e6819ee20c23536419ac3bc9b94ac6662524d5391715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Impossible (0x100010000801400040000100000000000000, 0x41051b9544004104000000000000000000) :=
  checkBlock 8 7 16 0x2c427d62d30de53bdc7b92102aa7e4235a0cf729e2a32837c0cf734c61869d14c74fa0c0fec740d1d418caa7829341f64589f63a0e2a7bc4c515066984ce428313e48a2ca78a8b30ca8b0838f99ec3026e4e639350632a9e0afd03f8cb053787b9fda614e4d93efd037a6e2e3f54f0312f4d8c3061cb6168a9753ed341a9405d9ad3725414de538495f653c540c399a2a5d419a6fd06f13ed39294e61bdc0fed320c9b92ac494829e4ef38a8c37b89b1ee67b0d177ec168a0eafd0f32ecdf1511a1366b378d31bceb250b726c1522061b1cf7829bc859361ad7687a0c8a84fa0c6f479761748ac1423cdef74db4d4aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Impossible (0x100010000801400040000000000000000000, 0x4105129544004104000100000000000000) :=
  checkBlock 8 8 15 0x93bcd9e5dbf434cfd2c887b0c3f54ebb73a1c5d84ad77173cc9499ec329dfb05067aee4a2cd865389b09b1ee0a99a9de6f71062cdee4383dcde61cdd13132206b305db4cf37ea4281a0cdee70c33ce8a30dee2521e6c34ae8a6f325faef829542066f458fd3f840d2e2668b08b99a5cf77e92499538ee29c3f60b030d682b4c25d8653a64a941882a3c2ecb24ca0c3f86b4191e2672f43cb46982cb4cc3264bb82bdd0f13379820e4f0561843a6c9720c9969889a0d053dd76fd778d330c3f469a1cde82aecfb08fa5d8643d213f5055da64a9061c0c96b4cd68f10f61845cf6067d87e9ad051fa875da9dcea52424cda610399a2c117334ba6cd323d4a14e5d1aca21362068b9bc0968587b0cfb418e562e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Impossible (0x10000801400040000000000000000000, 0x104105129544004104000000000000000000) :=
  checkBlock 7 9 12 0x166f70c752848d36c32cdef0505da3626fb037a6c9193ef7136b12962a2c447b0c41a948d3fe260a536a5263bdcb182b4c42da615c3dd3641a94cf82810ab769acc8581fcdea582a6c8335bac839868190322ad3898b30cf819a64f2960a22cc30b775a9cbb13e53acc106bb30d037e88b06f45accc3106bb69c1cd6083accde61d1562e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Impossible (0x50100801000840000000000000000000, 0x5029544404000000000000000000000) :=
  checkBlock 8 8 17 0x14b0f0872de1e7b83f90e5dcedced3105509a6eb045b4c9752a4a1d65a4554209f759666f0e63ab4ca103dbacde2dca5699426d82c0c25d2d8780eb2981a9525092c0d3e40d6f2d698bb23a92b4ce10b7878cf75cb42dd771f026e6f21e7a592e54a14a83045e7a5b9d92585b4d3e0da2e5a73d5bc0e0a20b2720a41606a322e0c2699da1649606d364843974828874598ec95094c1b4756481233b3aa7cc929424a7d6496e16e5b52a2e0639c0fa872d90f8ab24a50419d413f372ca967a64c0c294fa27b0339cb263a2da6093c16066f22681b4ca107f966062661d4e2d310f0373a9576048cecdf0534c82b3c13737c0e0ab701073d829be06a575c6420cd33250e3256e3acbb528a0a0b0b3ac22ac92962ed3348d341469838ca4ff8ca0aa52dc3fe6685899c3e2a4960a52b26069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Impossible (0x80050100a01000040000000000000000000, 0x5029544404800000000000000000000) :=
  checkBlock 8 7 15 0x146e70b750c2c25526508a124dd64d89305d5b9c29526e6682813e2fcad26b72ce1624c1198ea8c2364ab77589f13e9373ca5050b7508bf49c2e966114208d5b89373d2e4a1ceb34a841526b727e167301853f4b31cf624d164953616e950714d972a570890a4a9f0b34fadc20d4a4f5375bafe17030a52de6e928b3295ce052a6c7787cec31c9b87a4cef0b792a6f030ef1bc70ccd6651b9d1a0e79ecbc254b9a6cae0a24c4ad0b2a92ab75081ce654fa0c4da8ca12dd9315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Impossible (0x80050300801000040000000000000000000, 0x5029744404800000000000000000000) :=
  checkBlock 7 7 12 0x75027e7b1f54845a7e06a533c0a348b3e7a0658faa427d064dc0d4a8d0b726d262e45996e4dc960620c24d460ee835ccb59f0508d948ef4a93d82a8427d9e1260933e9cd9f4940d6e09b51b3ca18288309340e4e9b28d4ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Impossible (0x80250100801000040000000000000000000, 0x5229744404800000000000000000000) :=
  checkBlock 8 6 16 0x106a52e41cd72091829b4a92547d5083ba8592b70829fe4161e6d2dafc2a4b63db1c4654a4a882a7e2a25a8accc648c92fd6e2fc834fc7c4963f13094afcc95292aff1198791e7f84153f3d8a98f3b2d863c9c7705732c541729f418ff50c7cf6a30a373846a0b154f84090d335b82fc6f2ab9c9f1054fb8526051c3cb6e720a9f9d843e2ae714282adc2dd2270837c3cce63a4c9f3d827e4b05284bf85acc47e0a23e830409c51b0f12537c1423255414dabf52887c544694325414955b863c550512dac93b8aa172564a6c6488d1071927c4fb9cc95292a14ae70fa39d4a92c6439e2a52a344556ec94082953e1069f2fcb75cc7c2e63e0b32e69f591732792c2e0a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Impossible (0x80050100801000040000000000000000000, 0x205229744404800000000000000000000) :=
  checkBlock 7 8 11 0xa51258288294a8364c7c4960a8cb3c43c1728da482fd169373c548782362aa15b9c33395acc136b764826cde4185c9fd7e2dc45afc9b64a4c5f88b64a864e03facd6ea116e324b78294a54841cec26d6e70a342ce92a117ec98aa4e1f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Impossible (0x4000050100881000040000000000000000000, 0x80005029544404800000000000000000000) :=
  checkBlock 7 8 13 0x16f0b16e42e0a226b727d9220ca35f84de3e96a0a69064adea65c8834fa4e4e25ab706f49c1409b93a4d6e96b2493a3ebf398bf54bac1fec95196e2a57edb07ba0d138c896bac4d9070b44e0a0eb19738eb42c46505759fe4b5b67524d7ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Impossible (0x4000450100801000040000000000000000000, 0x800050295c4404800000000000000000000) :=
  checkBlock 7 8 14 0x14a2956e73c0c0b79ebae4e1275fb9e062de26bb18e04fd7e7a9ba7eb781c7c024e6e8f2e606a54f93d206db5b82e54a6dcf5760975ca7cd32840eb034f9b6b305ba44b9b2cf40eb47a953e34d6e16ea159834993659e9942356e529b69ba597e022d3e59c0e9f3716e2e2aca7cb75ccf41065994c9b2fd2627cb706fa797e1266f20c8b4fa960650d064f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Impossible (0x4000050100801000040080000000000000000, 0x804050295c4404800000000000000000000) :=
  checkBlock 7 8 13 0x20d471908fbfe06bf034c568ed30eb4687ba0d261073b1169f8191f24c8f94185a324fc0d7e0972fe164fc0da6a5054a85034684dc0c935f8a39dc50c2c6f06d9bc0da6b70bb81890cdd4224c196164550b2366f034b4a15fb6c4cdfe8aa3e232ff5d85f9bc25e5b330a3948bf5dc6427cbb9dc5606e70ff519d628ce639d2e2dc89bfe0610217e8b26dff0344e3e0d33b8d38c917131464fc0e2ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Impossible (0x4000050100801000040000400000000000000, 0x804050295c4404800080000000000000000) :=
  checkBlock 7 7 14 0x11d37acca3095bfd7614190a84a08ff94c660669a4c1ef1d8c89369875d1cff5f885c0ce704ba4def1d095b9d038ca3a730ff469a691599529f08ab9c40e16bf31d1a26e156069344d0b50b6c8190339da61d71f12f035f913045a0cff4fc0c1d69f4188b1f4eb698d313f035fa4c13f158186f5db9e32a50499ce8b2c8489dc6da857e6391340c5fc7d151156d9cd46c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Impossible (0x4000050100801000040000000000000000000, 0x804050295c4404800080400000000000000) :=
  checkBlock 8 8 13 0x11adb1a62edcea510608146c55665c8d339d4a9f0db4d841a7d4650b2441881a0d3e1eea31034993ea5699426d869a06a52341dd1ab314abb23e9f7387fb6d032069f08fa7e26819fe126772347fa04c2a3648fc216eb86a0640d7e73847d7e739a4a0a94ca09159a4d1f3ac08fd2e166b4fc0c5990b24d155296e27e06d30d340e92e746915014ce66d1dcaa8aadc759a6085b4e934b504e61a681d25ce7ba35422dca516e73d142cc2ecee4fa9526f70e75dbfc3fd4a398915b881049ceca67f916a54fc0e3329 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Impossible (0x200000050100801000440000000000000000000, 0x4080005029544404800000000000000000000) :=
  checkBlock 7 8 13 0x20e77949c606206833be3210e7764a6c25dce49b4c0833bc3e1a1530f22ae7328ef03ba1cef73a1a49a0e32bb0e10ca47dc2bb7381654675478c9087a1ceeef20ce14d92109769a35728b10341851c0dce39da610b81a0c13d9096546e734cca0834d96f033ac4b845a1d3b73b4e321268b2062330343a6d927d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Impossible (0x200000050100801000044000000000000000000, 0x4080005029544404c00000000000000000000) :=
  checkBlock 7 10 13 0x5bc3e0e6170a8a16e2ddc30f73ca50d0917386d88b73aecd343822cba2ccd370b9d6e65176358bb06f49b9db61ce28ee73a926bb36d9e1666f10337ca41761e123075db4d6f2d0bb1548711d1f4ea2eceedb49849a1d6ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Impossible (0x200000050100801000040000000000000000000, 0x4080005029544404c04000000000000000000) :=
  checkBlock 8 8 15 0x10f418fa46440acd3d1f4244555d9523ea85ce93038b9cef9681ddfe0715d9dca925e1e9350b6c0818c8ca0ee408e31943cde45a0d7654b3c464c2c91a62ec59a5c40b4d2641dce0815db3e320ee36cde9321d421b68724c24e1ab76484a5420bb4a4e137c3dceb71ce649d616ea139ce64b86d8b93bcb441d72e75da1cca25612f0f968fa2cc37aed428ca4c166973be1e13d87a263ea4d42db05dc3e5a0771cd06bb3ae32cf09dc4e32c93ad1406d9ddc2bb2e40eebb8f88b739b6cf077a6e6f73ade9a16737073bbc771de8b5db3c205ceb78c859adc33d465c96616685d242ec0d6e1234d0b39e848d261b3b137036dc3c42dc2d306d9cd6e1028351819696610aa8e9c26f59b9d1a28c5983b9d57645a4c1dc6f9490e3e88754add4211386cec81b9ccf01de1b4987b6c43cea67a2c134ee40add9315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Impossible (0x10000000050100801000040200000000000000000, 0x204080005029544404800000000000000000000) :=
  checkBlock 7 7 14 0x2ec5d804d49a8652db33c499a6bb878bb89c14324f619ea33a8699152a7d21e73839d066521e41e1689a5cea103739a66b25c6db3d2a25467a170f09385c4e0ae10836d9a61068109f9b89f4199426d067d81869a7c25cfa27d0612941a7cca20d370324e16094c3e064bd2773a0d76a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Impossible (0x10000000050100801000040000000000000000000, 0x204080005029544404800200000000000000000) :=
  checkBlock 8 8 14 0x4641c4a133dce6495419e655d81c5272159b845090712b94accd387819e9328652eb4ae320db49cad2d86d142cc9387a1a2dda624c40cceb733caa34c2dda6b31cea970a54516522ee0683825e56b30a1a0dce0d33d6d9c2bb33e1e126db034a869e9d86992b2ba2ca413eb34984aadd4213d5996f37256072785c1424e4ba7d2613e8308ca0d3e93126a975897a0c20aeb3ba4ce75d8499c44da0424e329f094a0d3e24d7e20a814dc2c26e7a32887ca473c851941aee062069b1ce4b92981a7da6a50c7498e15199e54867adca90d3519ce8ca0444d9e85b24498e75195275a2833d525bc3cd339ca14a821d7e64c0c70a4c1a69b9dbdd1909b40870c0d2e13f38906db5fca54a7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Impossible (0x50100801000040000000000000000000, 0x10204080005029544404800000000000000000000) :=
  checkBlock 8 7 17 0x1cc1d592930a51d57e232a5325370305b9cd7e16e7340c9364bac0eabf5099e2056e2066552b6c22ae15c903206972fc935294908750c2ce73ad073856ed310e27cb73865236d9e8587d1ceb32ec176e78c87d4087d4b9c459bbcea126126e759c3c17e8d499430b3bc4f840cec37ade1e1033b28616d3040927377397264869ae5c3038a8cf0935da062dd66e702ee5a6b5b926d310ea14a843b2413f0339da649cdc39da6ef17609781995a6b952894b6c39926b717e42dc224ce75bacc39c93599b6679c41b69340d7e528b759cdc2dd6652bbc0bf49c2c2353f03348c22cc47e069f33c12e8397f0b3acd22068d34dc267a4c30adc9a1670b2068711f81a7c23f034fa94cf23eb732ae41d6cf5c873acc45656d35ba560a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Impossible (0x450010801100040000000000000000000, 0x5129544404000000000000000000000) :=
  checkBlock 8 8 16 0xd2c38fd344ad871d4d4041a5d9e4fc0e3e11e93166126c785c7c18e4bace3f134c915020d17032cccb1f0b38f89f2dccf81c4d4e1139398eb3095c9d270b024d66e795841c7e26bb014b4b2bc7d164c8bb08ba5c7d0673c0c2968a9fe5697b4e2e08349c1c39e571745409f41a4e4e95c4c2cc4a9ec991ceb71788b1169524e838380b32e9ec9f28d646908b839ee2cdce6f26495834a5e2673a07351ceb732c7d873d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Impossible (0x50010801100040000000000000000000, 0x405129544404000000000000000000000) :=
  checkBlock 8 7 14 0x24e164844fa173d81a9424d038390d96842d0e33e26bb0878fb0cca20e196264ac0c44cca127333baec0de9583837c553532a5ac34b886897a270d528cabb40d1546c3c3286752935619e62cc4a859996430343c21e952884a52b0f45ccac3052a64f64989a99440cd6a543aee5608d49c0c19656c328e0ee7095818e75b894b1c1847d9585b9860e9549895c5440d1539e560de9340e0e956184b9dc08761c56569aa530341c40c5dc3d1795b9cca4f42ee1681a1e3fc5386a965a22f0d25a6521a31ce2a54551ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Impossible (0x50080801300040000000000000000000, 0x5139544404000000000000000000000) :=
  checkBlock 8 7 17 0x77255d68320a8712e12b2ea84495431733caa26a555995214247dd7090a13b90e614a824f431ccee5991433c519a42566f9e974ee0f6cf12b5f99e614ac5d0982a4c17e933b9660ee2ccd69292575cbc872fd058488bcf4bf4243be1e1672b8b8878c9940ef3d196673510e1d68334cee59c948f841cf450ace2e84c14de8d29c4183b9ad0e20ca310336a1d0592881afd190419be7b053be2e2324651f0ca6b439b54ea50439bc4392d7f91b25146022e599ecb5a6518fd0ea53688c8550d68d1ecca6f12d3dbfc9310606b3d99432a34de1ed270559a644c828cf6a720e830ba37a1cda21d5211f2889795881a5c5f329ec39833e3e6523e0b66541854c7ce7072e8cf49a1d2ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Impossible (0x50280801100040000000000000000000, 0x5139544604000000000000000000000) :=
  checkBlock 7 8 14 0x1252525384cccccf4164b03050a4d2a828a314a1268367c164b174241525d5292a28e49824e9729264e72584c7c33c99a7d2647867c14a3117a28eef347ce62dc8fa8c37a3e5f9dc099929ad0537acc8284162e529750646865415329f12933cde8fa464e1266b14ea52fccf13e2de5227c9329d9f058195319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Impossible (0x50080a01100040000000000000000000, 0x5339544604000000000000000000000) :=
  checkBlock 7 9 10 0x20ac301f6566535a640d68706b20cca8cc0cdaa521e08f51a94c39d91d45e961e71941d2f3327e12a938b9fe43d17778ff8ca0e22ec32cc5396e4998703059a64d62652661a5c8b86f4c86b254876186b1fca75b82667e77499ce5729 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Impossible (0x50080803100040000000000000000000, 0x5339744604000000000000000000000) :=
  checkBlock 7 7 14 0x24e2e52c0c7983dace771f04ee5a5d4a94a1670f09593bce0aef03da8e4e02e96c7b9dcf61e14b1792852a4b4b1ec0ac9767b358783f974296962ce4f3d167254a60b3b8f99440c9707152aa677190a33e84b66b031bc9aaa50f07232127058f8511ac20ab78fc9cfe2526706b3fc9c43aa61e10559c94951055392a43d0e6514e174ce21d05254e6a18181f642a91051445d3782ec7c733da552f2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Impossible (0x50080801100040000000000000000000, 0x5339746604000000000000000000000) :=
  checkBlock 8 7 12 0x20b1f01dcc25d94a0a0992e9ae4e16d530f04c9ac979f5264f82e8d66f46a5c4f8bf4145fa54a901eca32595a7e520fb0701dcc305929ed9e105ad93e17f1da5c941333b90887cee0e8cccc8ca9d46264b704c99cd613325518b727d2b330959994e4c89528dfe12b3316e9945c20c7b32a9d3f2959c0c0df2b0998292a7b4f8469ad6e29c33cf70904fa949399c652e4a453c8414ea54fc64bf33e062972904cc9e128bcf429e0b1f2fc0a54fccca79dc6546f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Impossible (0x50200801900040000000000000000000, 0x51b9544404000000000000000000000) :=
  checkBlock 7 6 14 0x40c47903418266068379a9485a068c9038280ca5b4192f44cf339d2ca9416120ca19606834c84c99440d064cc15169f037a3ce60de7741833c7c82c0ca945841c149508fc4ce70911f39892c16068b4f8819dc81a2cbb4cb3c21aa393a0692a122068b8592d11b0312581a2d9eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Impossible (0x50200801100040000000000000000000, 0x51b9544c04000000000000000000000) :=
  checkBlock 8 9 16 0x126f309f2ab3c2cd26990932653f25176379265189314f030dea94fa944b4ca06f9d9324a56e6b33e4a0bb379c54a8d0ca24c2073794c954607b23cdc3be5a5d4aa8422de65997642c59c5c0e66932c965a0c3251252ba7cbb33c92a652642c31e166f3dc96c5d0911909352c964e1671714a16eb332c965a1253b94c4f99e8b8195c233293ba0699468bb24e7b976679dc13e3bc64aa4a88bc642353e52c964e0f73bb3d769314a014a5ba7c2d1732c9494c653e0a79ea5b1722c116654f91b2567c0d0612740d664aca50b50c148c92d24d4a14a45c5c24cd64ac2d135b8126f3948a11426585adce6d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Impossible (0x50800801100040000000000000000000, 0x53b9544404000000000000000000000) :=
  checkBlock 8 8 15 0x22cae5dcf61e699d85dcd41ee4ea5cf45dc6406b45aeebf2b8fb0c30cc70194d2c38f8ee8b93bcc1278cc7cc74582de0a79c7d660de69226cf2cd768d02963f332640a79ea663f05798ff10589b3d7697022d764b9950521e8ba1b2d5293510f94c141ee1e0a54169f29348829a5772d618eed3010f052551579cac21f1f899ed462265185d9752b0f11534b4c1765d4ac144b529878d38a85102564f28c14de9aa2c8f8b74d60a4d45d69a1ec265028b053799516152871ecbb196191aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Impossible (0x100050000801100040000000000000000000, 0x5bb9544404000000000000000000000) :=
  checkBlock 8 9 14 0x9f93a644ae664cd9e17ec74c922931334b8bf5b81ee651f63e9761824cd68b3dcbf08b5b849a2d3f3329c50b0d231512647d6e6787b0b734cc27704596f278fa06650bf49d140932de4e8b8f97e05ba2e4f1f02eb1cde5fa4d03a7cf53222c31c9f2e96f032854e0f737a849f33c1ed66071269bd165bc7d87050a902e9953e9728e667b84ca8cc716e5197e4b9331f3b84bcac61a2c4b88b29d069f2568bafe060c73e92434e664c8453b8fa6122e0a69f2a666714981bcc220ce23508737871186522fe3e18e937b9f63aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Impossible (0x50000801100040000000000000000000, 0x100005bb9544404000000000000000000000) :=
  checkBlock 8 9 19 0x2065b089a0d3e4a8974691750a0643418e4a94527090c749a066b04fbdd2645e0663c2e6ebf061a7e5616e4f88b27d4e8482070b459a445a85872b13e5b89aa7cb78a850a2c8720d4e16f3f16e52ca425c6f2dd1641cd5871f328b707bcad2709020cbb358f81ecbaa195b0d2a284818284df5f93c2d15109499862fd431300775ba165737ca64e13e838182ccde27d064bc9d3f08b5b97e4b9660b742cdf27a7ca53225c458a58a8b314a8b20e4e65538691ec1ec26806ba795cd22b3296e8b939bc9904a9cd1643a5c7ba0d871f9ec1420a97458ee17f0b4544cc152608a9f57eb750806b45c567ec3264a78181173b52a361ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Impossible (0x4050000801000042000000000000000000, 0x5129544504000000000000000000000) :=
  checkBlock 8 8 18 0x9b20c36d159aafc1e6bf22841aed4a4bcb43ccaa1773b1375f89741bcd4b191a60eea32957e4183488752a3c832fdb6c90145b6bb028b6d7697146d306f30def192a870a0c70b4c70a3428cab198a86dc3c971466d92f2d030bcdee51c648785dbdcde0929b3092e8d529c40ef15708995f84cc64099106512ac3d25455b670a32970aa06b28a5d0f6da2abf599921e71505139afc5fb256e04ca5db669030a5db636d7f2d115698994b90620dd7191ee4b8fe3dd0e0be4b985e6c9529f489841e12bb6d81dcc2a32eda60a33094469cb43f89490f095db6d7e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Impossible (0x4050000801000040000800000000000000, 0x5129544504002000000000000000000) :=
  checkBlock 8 8 16 0xef11f9792af30265fe7999566136ff41c99bccbb52b6c16651a7cb79999e7b82a53ef32de2a28c0bb43c5c9f41bac26d2e12e5922e9f22aa341bcd4b1910e02965a5d4188733e2651b84b75d96608aa06826714a4c99f2d077ccd362267b29576265669701232d4199576529668d6dc3c12b4b96814a4aade5b2733d2b026697474f9e68cc7dd604aca61e28ebb45627410b375a560a54ca0e1e255e72d6dafc455464551a464255023498470acc6f4f839cb4bb3ad6ed31a60aa832fc22e878a9942fc9b32aa4233158fadc4d9061de9b2fcca22c9b3ea95e62268f20c459941feef4d9f40835299e7696a8ccf2fdb6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Impossible (0x804050000801000040000000000000000000, 0x5129544504002000800000000000000) :=
  checkBlock 7 9 14 0x12d67afcc923216e27aa77b97f19799c31505d9ed0761879cb52e10941a7d7e9510b709337985985ba352228c7bb0cb73ebcc2ed0625c4ce2a7b9528379a963233c9a8874084a696a92edc2c3294b7878f30a975a7c3ccfa8ba94b75f82a64ac30915195217f131198a92e8352bcd925b052bcc96b0d2e0a59e8549954e0a952cf536c312e548650a9359ee7d52a2af364851a269f146cf1179bbcd7e69 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Impossible (0x4050000801000040000000000000000000, 0x800005129544504002000800000000000000) :=
  checkBlock 8 8 15 0x10e910915fa1e698b34b9f4648910c92fce633d2e7d2291b251b628c34d76bf25d0e0f336d2e1529f5fc24ba1b7094686d9c5c265212122bf25d3e087aec5dc1d2edb3cc28cbb77b4d86152bf5ba542fd760e2bb05d9949b97b4dc21869734ca313338a6c5192f4b952830a98bafde62fc1f5925f9841f5060611c6527d619e6970c341aedb6a5045b0c9b6d81c546db46870c54a50ca06f4d9c54a8d698a50c36d8f352a6c1e697283152294aa71156d8ef36c22a876da8ca94d879aa515539943ce6a24ec307fa6c8f99b6cd345c4ae7af3529527d648a30c92fce6b724e519a64b9f436d924b864c9c973ec941b7299b897539de38885b4cdb2fe4a650f34d94e1a6a72fc69964ca12ef33acc30ef799863cd92db34ca321625337799b6bf3e8f309777b4c26da6a3026e52c33cd2edb38a965a69 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Impossible (0x100050000801000140000000000000000000, 0x4005129544504000000000000000000000) :=
  checkBlock 8 7 14 0x2eca31feb308fc14bf59849567055d9bc176ef92a2a1960a8b27a5f82ed472921e4a1465fca44ba1c95916f38a840d7e4b9a72b08359bac40d7ebb3a82ee4a77125959d62fd766f1228b82a4c75899c4c11a619994ea377846933235d628d76ef9281e6b377a462a45ca70369665132851859759cd4e46a451d82adc488b78282462b2109338a8c59c15ce20a7b9bc485133dd0549c9e12b5ba1d4691778f70a3779943bcff48c5429d66638a77384ae2b4577c14ba06f5d828e8ebb4790f4507d4b8ef439265d9eea9089a0c53a44ba1edfe41526b33ab0c0ea1530f43ccd050f6f7619a60a32a9171511625e6622e2ad31162a48b90946c373861a8ca71f4a90c363c54116a730d23057984383bd0e655bccc2fde6f7415d6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Impossible (0x100050080801000040004000000000000000, 0x4005129544504100000000000000000000) :=
  checkBlock 8 8 14 0x23e073b095b0e4f1f0d33cd4e4acff619665bc5479824c9240a2d86206810ea4ada681b2434de6c306136916a5538455872b2564864e69bcc0ca37cce4eeb5b84ecaa9920434d0222ceb499d41329737879a4e2b2f11f498939de81cce4a08b499d62b21599ac06164916756182fa4d4a20645bcc4f59240b0c22e060d68122e2ad310352bad4e8708710e389a6813fc619e669a96761df3308124cea3bd4af30295de6599933698ef79c543fc719d9e703458e614ecf24a930feb7295d6a3094c0c22b0349932b3958599bcb7295d6bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Impossible (0x100050000801000040004000000000000000, 0x40051a9544504100000000000000000000) :=
  checkBlock 8 9 15 0x10ed36496e45421e668fb24d36196c699dc2fc2ccbf819bc620f74196cd31662ce066f6187baa4a32fd9e09759a652617ea96483262e7524e324b777a267707ba5d666796e93a284a60683136bf0d381b0c931135fade2a1fc13297779dd0324c8bafc126c94598e81849cbda610620da69b31ca73bd0e23f0334d7f4f041d3cc32d82fcdf2b25cc749bdd4af30499d5065f8495468367892b4d6e0bf67c9475033c8e8745e4ab76490324c49b4c0a923ccd0e21d8ec907740cd6106f38fafc1dde64191f0c2f349bdd4aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Impossible (0x100050080801000040000100000000000000, 0x4005129544504100004000000000000000) :=
  checkBlock 8 7 13 0x24e66b32ec116b329de6699771505d22aa7698a75da9427e2a454aa2cc30d66539d5220775d9e675a0c0de77aed06c31762ec96a752c8430e3e08b8aa3e4899525598eb40d15206c322aa5094c0dd645b3d4f05075975061e665469262669f5283a91a914593b6188b1167520440b0d4ea316623481a9576799d6126b304fca4cf41bac33ca541825e772acad26bb3789309149aec9f0939497667c0c4165267bad16bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Impossible (0x100050000801000040000100000000000000, 0x40051a9544504100004000000000000000) :=
  checkBlock 8 7 14 0x2ccd32da7c1058fa0cd32db0ca51156987baed9e0f6bb529dc23cc25d81de6f4d94e5d8b823d1a610bb3b98e6f0832ec5d261471725e106a3949a614994a4def252fc12549cee53050d32fd1e1a65b1069337841c0d4ea54f8f728cbf08d498935197f250126a39fca6070567bac51820a5594accde0a3a2a0cbf8b91624e1d683246070534d4e045c0d06a32520eb39a0c9781a9cbf6787bacc4bc0c93848a9e07055158624c698779bcba47dee9b28c7583bcde3f975365191f5fc5c23e832db0c13f2193a9d4af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Impossible (0x100050080801000040000000000000000000, 0x4005129544504100004100000000000000) :=
  checkBlock 8 9 15 0xbb08d30accf30bb2cddec329c0ba5953a1c77861bbd665b92b53c147788322eeb22ef3308b353986a300cf64a7e767598446932bb4183d8d6991328d0a346bfd66550c37f89941875c156e116c9264b706f75916cf5388b1058fa64c327ca722a8fbfc1de8b3aca339add66206a7045b0c41516990d627a35066f2dd769111525e660ef51a0a8b619d60a381ccceb4f88b08f3bcd32c83bde7274ca8ceb082bae4e8184549724bcceb40d1654a7c12782c549745952c306f4386f0c31f9326b0489dcde87a7aed061e68b11743aec971d62ee060bb369bda608381a7c8b798bb4c881b4c9730ceb1a681a2c43e8abb2ccf4458799a68b27c8f8284593f031033693e5d916d3439854ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Impossible (0x100050000801000040000000000000000000, 0x40051a9544504100004100000000000000) :=
  checkBlock 8 8 15 0x28c732ec1fc5492e8379a940de835d96616ebb094cee0a8ab0c0c953c9e0a29e2af33ad224cc13ea930d15799768329d4b1f08b9325f59847cc2c90deb3264a9012e4e8b4d9327b92e4fa95060a937843aed9e4c8a36496f4508b6496e911460992e9ee4fc9cbb41a26a57587bb3c55324a92dc5d88d5b992910a3998a309f28e4e5da0dd68988b027a2e4e4b810f33459bcc254a6c9f79a95de770d314e41c544c899599865b8459361bd6f1f1a69f33d4f054891f11f0f69f28e2e1467705f9ba7d164ca0c8f8d34f98ea7528c905d9bcb792853a7c53841aecdecf0539be5249d7629d9eb73260a910519762e16ea726c419dcde4786f10545a0d13106a74fa95d703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Impossible (0x4000050002801000140000000000000000000, 0x104005129544504000000000000000000000) :=
  checkBlock 8 8 16 0x1865b94f479fe39e3b032a630c51a1dfe758116ef61aa59212eff73c251310373a6e828a312eff84824d7e972a50312e81b9e0f290c730d525990982821ce682986b731c414fe4baccca29e8711f054d82dcfe45c9ceb10e49a5c4a66e2de4f035f93d186c926d0509749863a5ca99685bc9e06bf90843d146191a2cc49afcea5860b27082a4d7ec783c2c1133b91ebf8287f9a437b9d050c214cd23887fc1caabf3a845b9c42cde77c1485a0e77884cad077f88f3be0a24dce756196e23c41d09478935f83b946e72a8e7779d442cde425de0479ccd284d857f0546aec4a63a0ff27186b325c093939bd8646aee0af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Impossible (0x4000050000801000140000000000000000000, 0x10400512b544504000000000000000000000) :=
  checkBlock 8 7 17 0x11382aecb31a6c90b78ba2a64a0a23f1706f8f9ee5bc148fb243262e7f93528e26d33288fcb4f734c1be0a3fda66923ec94db0c10339ca4bb5197e13339a067711aa92550e2341231740cbf8582ad851a6d4760a22681adcc7116a32fd0b41592eb186126eb40e0a0eb84c7d0351882adcc30289ed86759d52a095619f419d2a931468d5991517694c148720a12e7d5981fe4f819a60d3478f6a739b0cea95958b316612d167fa8c2562a11a9182adc08b9cd09a2922754a91f213350f6b73fd464d5092de0ac3043b0cef45b24ca414459176983aa4cc975a8c40d1ab30a34991abb3b89509395acca320623566206b361a2c51873106756196e2540e65f4a9d51741526bb838458750ea5541526bb20a06f2aa4ca35d9170311f40d1a64bad7ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Impossible (0x4000000050002801000140000000000000000000, 0x4104005129544504000000000000000000000) :=
  checkBlock 8 8 14 0x12112a82c9e8223d870b04d2552610f353e810ea39ad253714628cba7ba56660de43954174f637a55870f0974387bc3cea12982d95492682ee0b0f10ef70ee3d90e16e7b1de1e5d01fe4e5182887879d52b09049987290c394c16b608724e530f1664a4bb8482ee1263cb4e71770f619d42ee520bb61d164f0541861a52511d41f68203acb64e6f61c2c1d4fa1f68221c9312e5d1d6121533b1eeb31772b61c3d2b0710fa28bb04bd861f331928798f090a4c9e1ec39a82ae7b61aec083abb0d095dc9e0b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Impossible (0x4000000050000801000140000000000000000000, 0x410400512b544504000000000000000000000) :=
  checkBlock 8 9 16 0x29ca28519b60a97c5d09084aeca7829a65fc4c21e2620c84a8c85afcea17f1382b2428cda638849752a048a9cdf2b116252a7489671f829a6212a30bab310951afcd30911f57f150b35386f6180ff6136cae13050849dcba955b8a347c28dee3997f130912e834e56a730d465f82270930a8cee4b8f7639d4458aba2cc753853c9d221b445a9c2fec31384c144bd8f1564bcc3e834cbf3f14f372fc14e7faf97ef38a9050bb5fa4cc3186c98b82aacc8b94ebb061a9cdb050c353a1c414c3498619ed6e126772ea561e2dc1752b15045a1d8629c28e66bb08754b0e2a29e0a691864a851916c38785bbcc254e651916c38a9f4758539d65d4aa0b098f812695599a661cac4252a11784a55056191a8b10941845d7e6122f09499095b90f0e68b1268361aee0ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Impossible (0x50000801000144000000000000000000, 0x4004104005129544504000000000000000000000) :=
  checkBlock 8 8 15 0x94a132b0849ec779597e5d045aec81976bf0f61d669a4cb33eadc87176c39582ee9e9330e0e20e5f9451707b818775d9d6b721c8b90e22f3347e0ec32e88ea132f2fc5d84baee0ec33ab9c24c438859fcde3d91c1f526f79585fa1c949c443e527b9be0e0872ac3d1d0bf43c245b90b5f9871312949884afd0e1065121d87072e8308819440ee3f9a984fa8e883a8cbb84a4c0df3387a161ce7fc750b11d7bc3e0e89b0ceadb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Impossible (0x50000801000140000000000000000000, 0x4004104005129544504004000000000000000000) :=
  checkBlock 8 9 14 0x11746836cf7879bd872905fcad0e8e830cbb338bc24c9010f0f6db0d093bcd2648511742edce1df336d9926f06da8d0f090c743848a1d92c31a859a4c3bd660e70b6dadc3bd6e6db24fb35023c3dc3cd351a26c377822f2b3ad2643cbc186bb839dea30b33eafdce24e41d2eb316605530a8cbb07d51966ef878bb89ccc0e32b3be6a49c49aec9731cb38790773c2421e94a8c97029c3d1e4baee5621f130de21ebb479c443cf7599f60ec36d9d4226778780bb2b9a8ff69a8d1361877a8c126bb2ce56bf739ef15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Impossible (0x4000050080801000044000000000000000000, 0x104005129544504100000000000000000000) :=
  checkBlock 8 7 14 0x33c619b669a1cb32dc930759552624cb308b83b4ceb5b9442ed261039a9fea709132aed867510533cde4383ba4c1ad76873083db3c6f2dd221861f5273d41cbf045a4e52b309137903454f6b728833d467d1263ad662073d519444a4cf818b733dd66dc150207b4ae06c320a3ae1248accbf1261166d995860b67fb0d228eaecea4720a2ed260cebb43836e0abb0bf51a4cc20ff5da1c7b489091094999f0519e1b70941e0a187093296420ec3968ca913a8679f420d4619eeb36d7653c1502730a32cc91839338488f9bc75c249182859c1c37afe3a1d681825e52b38e944818555191f59c150253818566510595192975c2434d4e59a44ea9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Impossible (0x4000050000801000044000000000000000000, 0x1040051a9544504100000000000000000000) :=
  checkBlock 7 7 14 0x40e161fec327e12db0519771f898939bd865b81354e9f059a7e06b71465da0dd64a43dcbb9d92981c7424e5b096dc14207055981d576776787740c9f5b883a172d0424c2bb82a4c8283e8ea97414514392622d6e4fc0db6bf08bb0e5a1dc930ee96addd6d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Impossible (0x4000000450000801000044000000000000000000, 0x4104005129544504100000000000000000000) :=
  checkBlock 7 9 15 0x9692d10f37b0c8b49830e4e95bbc36c276bb95a5a5d6194f0f127619d695869accbb30cab1773d1416e8b29c37b0e3e14e61d6429e26eb186db81a442a70f42d173ac49d3e2edb65bbbe5a2cc37b0cb78f8619290c35d947276dbbdcf0908b986a329e7622653c9d1545e061038acadce122c326c26c8b819ce89adc0f70325cde1d5160f7271062065f0e732a0e973ad85861070929d0248ace3ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Impossible (0x4000000050000801000044000000000000000000, 0x4104405129544504100000000000000000000) :=
  checkBlock 8 8 14 0x30c4253e5bafc30e0e05dc3e12db5f894985a69307d8382532b90c1d861a70724eb3116a92ee2e24edb3ce12e7067c9c48ca60e212bb2cd2e4ec26b493092222ab7256949849181b85a640c84837945260cf89c9e06db5f85b8b729cfb0f0b79487d909c30745d09455cf410cf879c20f6c30cf7596ebf3863e08b5f9a6910a790b86065043acdb4f88bc1d1f61c246986f4591f618619d56616f0302de2b1f41cde1fc8b117070fe45944eac3548c2e173994618b712e549bc69a9c4edcec38782ed26d32fc176ef30eb249b9e2e1b6bb0f36193e9716e4a5b679afc8b90e24cb75d887bbdb6758a32dde6e784881b6c5ba06d306f4f92740d6ebf488c31bcdb1764253e3bd8605dc3db7493b82eda72b498cf24c618599bc7d6dc3c77877b6e1f0973d14eb2d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Impossible (0x50000801000044000000000000000000, 0x4004104005129544504100000000000000000000) :=
  checkBlock 8 9 13 0x20e8316ee109aadc30e530370b4c33e3e0bb84a4db6bf01a717276c383c75095d85d9d661c763ee70599bc914d60e9585dc4c94c0c3ea12935f8972160f787a072b9ab4dc22fc5d891949c30f02ce1e6f38653074251573d0484830c16d8684c1d764fa5c1857633d6e216874a4cf2e8eabf6d9a617eeb21e1870f1ff1d5d8bf186ff8fcac4988b6193e699b60db81ca56e187334a56628c425b687146b72129307508733cc31d9a87fcce1219e872dd22c35dc1dcf2d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Impossible (0x50000811000040004000000000000000, 0x104005129544504104000000000000000000) :=
  checkBlock 6 8 10 0x113266d333d1f053a1e6620683c848761883ccda6e70939d88f984678cf81adc8187740cc234aa50e39d0b11340d6ecf5fbac81a261650324e1644c1d6132d07fa6e665f89767c0d52db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Impossible (0x50000801000040004000000000000000, 0x104005129554504104000000000000000000) :=
  checkBlock 8 10 16 0xcf42c8a40cea42d66132439270b52b6c10f0320e16116a367885cb45059e59c0d6e04ba4c89adca5a0d2409993cde166782166b22a1c6533c4dadc9fa4ea7819d0f0b4a52ea5a0c0c5484196c93528a5195323a839a06a967cb5b6bf14a9692d24c116512950e42ce6b775b4c2cca383881c1d9e0d33bcec6d8b7294a336cee2957f038a81469921cb722830d330752ccccf9686dc251504ed9f41819a66dc1c81afc3ae128a881ca53334e0e36d035fadc81a2e1b72995a3e0934ba06699aca336e0e1d681ca57eb3288cf0d6c3023a2c964c830d1f03424ff41db6a30976d8d307335bfc3be12db4cacc47c459a529288818e7074cadc818b710e51c1cdb999078f87fa2c4f546c307f90e8b2cb4c819fedb8aa94cae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Impossible (0x50080801000040000000000000000000, 0x104005129544504104004000000000000000) :=
  checkBlock 7 8 12 0x1953f1530d1f1035db3c8a9159083aa9440d864f89746ace0e6b075b3cc33290324f1f5994b0504bb0e6622b2741d7622aef0328ef334bbfd0759b6c2cd1a207334f98652859c9db614a7545d053b94b09f998c322d9f0336c2356667986bb83a8c2cc935d8ff08b51a4cbb0abcacd69f1264a51a45d4b150de45b3e064a51f20682b3dd620715059a34933aaedb6bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Impossible (0x50000801000040000000000000000000, 0x1040051a9544504104004000000000000000) :=
  checkBlock 8 9 14 0x598a509b93a566f61c141bdee519fe1772d618829654ad30835393623e0651882a4da616c81aa46f136c75f80a3b0c9e76f740d0b105126a330b4c4bd2d8f9ee14a832ccd385afd3e28c45952206a34f91a82afd9eeb0770599d5ff0929666838598c3839d6163dc30e0e12e830c74fcb409b30d3d1f0385830d2e41cedeea520e20e97859eeb3828ff44c414832ce172d0754b831e1705528975da4c12e694f846d057626c05bacc16168304fc2e0a9308d3588d10b82a4d3e6152c0d7edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Impossible (0x410100801000860000000000000000000, 0x45029544404000000000000000000000) :=
  checkBlock 6 7 10 0x1e71f206b710f4fcd281b24215a68a90f8fa0675a943cd9e20c21e9734a05031b54a711035b99e0872c96d9295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Impossible (0x100410100801000840000000000000000000, 0x45029544404020000000000000000000) :=
  checkBlock 7 9 14 0x245e64ed0b077aecb23887f69a94e1428d344dce122c921c752dd4315048cea5909a819e820cb33d5285997422e8a0f65b9226d93b3d42eb10b368d3638859bdd621c815b90b6481667ad309ac939c4085d9bcb2508e24953d36add221a69f0489353e7170849ea20df0b92822cd32d906599e9b413e7137bacae81bc5b20da6599ea454b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Impossible (0x410100801000840000000000000000000, 0x100045029544404020000000000000000000) :=
  checkBlock 8 8 17 0x52c764e22dde5bbcd0f2ec378205766f2856f031279690a2ed4a8199e21f035b859add42eb1c22456e6494a16e615c816c8b474ea9f00b71742a2cea24b0336a94c92cb4c6485bae606508bb2863e21434e765dc3c33d0aeb868a13248198e45bcc21ea15ba06b30856794a8188b0bab750bac10eb92d84393f3b3cc5cbae5a08b9da944ee2a93a7d0a42e06d3a78bb1035b90a4f9c252a04818e15292267a0c1e681a054a9718ec91c214a5d4890a47427729529c3033ad02d31034790b3ad9e3ccd36496e0879d5a65d9d68509720e1610b2769c0d1f529648a887c8c5bbae5a03ac3da6799d659116cf42863a7c8aa94b781ae406945b3e161926d5ba867a53 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Impossible (0x410300801000040200000000000000000, 0x45029544404800000000000000000000) :=
  checkBlock 8 7 14 0x2e49321edb0b949adc2dd26509cc2e4bf4f94a234a53b80ef0d3791ab9255261bd432709b6d827a9fade335d4889f2dd7227d4b030b729632286524a61e19252cec59a4c64a864e17e5ba445b97e16e5fcdcb99ec9c4dd6e4f94a5cca45b8b72e53e4d816e6d489b75d5fc96070b1298988523ac92348eadc9393897a1f29024e1eb79694327a784d90b64842994bf4f8935bc9e4b010775b93e3bc8d2dd720de954983d91a651a41c48d518935c936615090acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Impossible (0x610100801000040200000000000000000, 0x45229544404800000000000000000000) :=
  checkBlock 8 8 15 0xb7294b90b94f97e5da0c23ee15d84fa0d4a5f827ebb1f10b4fc953d45572db1720d32354a9f2fd065b8529729f01734f9ba7e17252fc11ab94f81c51ab95b9c31f6d96c142695d96e12941a7cc9529b410b5fa85b66496647c2dccabb708bb2dc9b52842db74f05bc7e5ae15cc3c1b67127c9b3489f5c85f88e6516e3891a9f09f9ec5ce12562a0b75cd945f85bafd729f8fa8c8f8b78c93e24f5b4dd7e23ebf20c41a948f964a19e9721932713750e5b1509f94c4c9485bc2e6e4fc645c84fa349b6d9196494a1926d36c0929f2fd1ab926d6f1f32832542bf2949512d6dae69e2342de6e709732d49c27e3228c9f96a7a27d731f8b84de329cca40b94fa349b8b81947136afc9b17eb95bc7c1021351ab73244651ea5aec2e4a91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Impossible (0x410100a01000040200000000000000000, 0x245229544404800000000000000000000) :=
  checkBlock 7 8 14 0xa1ca63b074acef45c09f2bc35de27cb32fe1627cc99680de4b3ce0eb7324ee3250a1bca792f83a16b927c85afd2616f1346444d6e5993f0124cbb73c9c498b37386f5b85bcb439e2f278090a2dcbf85849b8424c855c93673a941dd2ab75dc3c0f35bcae9e2e62e4bc4f68b0b14a5cbcc4a63b0f0c92961f179d895b8495adc51bccef968f344c0e6b724c9a2ecb74a9dc518735b97622e8352995cf15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Impossible (0x410100801000040200000000000000000, 0x245229744404800000000000000000000) :=
  checkBlock 8 9 17 0x4b4e7159a1883518bf73c7c126bb36cb73b88d04fc9dce9da94b30b373adc048a35731fa6a52db32c4c2468663a3213ba28772852216e77284fe65073d15df190b73282968a8336dde50824d3e8d2dd733d93943059b9ca193a7697996260a532d849392251ae63ef314a0a177a272f5d945167370a132c4e4f0b05b1432715e160b75cc74474b71f13e5983badc19e932487748ae4b3378599245992a9173c9c23572c779d3c4ee1717024d6e70aec738e75b85bc363e106e15dc4e828b8bb04dc7d4a102bb67a0c16ebf284a6932ce1601ee3f275cb1c5f8e152902216a1254a50cf2fe4e5d842a35c2b94992d0869c4d252973290a5a597293c7d4621b290b95b98f1f89d05b70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Impossible (0x80410300801000040000000000000000000, 0x45029544404800200000000000000000) :=
  checkBlock 7 8 14 0x854f96e4dc9c598b993839adc2ccde9f26e4b030832944281bd1f3d46429632832564e939d820d23270419be7a1073d52c660627a13f0d06537cf6a29196ac45b836984855085ca7c9311d2e526b704db24d24a89550a8e5acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Impossible (0x80410100801000040000000000000000000, 0x45229544404800200000000000000000) :=
  checkBlock 8 8 14 0x17e1430b39d664da4428646a331c28506162bf294b749850a3a419ce4d599470f04a9225b3681231f5091e6d5b843e6e5b5f83dae420dc248ac58e2dc830838797e4fa4403da349b3d378057329ecde5f95562c75982dc959f94b1f1258fc4c3867aa1852a3471385633b0b73862a0eea10aa5c9c283309ed4649448ac4e12dc92a3c4993d87946a531d37030245de7b93820d371944e0640c498a5819ec1c27732a6c24c37a44c781c944d94a73bbe7a4ed03103638e7778b7295733d14687cae2a22a9f43c244de649268eac427d460de8d27d6652d26e78082464e9f10ab31074a886c9d155f9729317217f3b13d4e64e9192c0e16d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Impossible (0x4000410300801000040000000000000000000, 0x80045029544404800200000000000000000) :=
  checkBlock 7 8 14 0x2532344c53d266d97e106856786d9267f43677271019382dd736991cb42473f9494f0439073726d27aeafe1703246899420a16da0ca32dc9f19250a6e475a62e5069314686886a8d3f3b93929039a3d6e5d93f0b818509a434ceab9969844f45baee4633c67a0cb734c9f0db5d93e67a4c5d92659a1a34cb34fcec28e9f80cb64e2ec2fc9b529662fcb39b82fc8f9ba775d93c2e066f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Impossible (0x4000410100801000040000000000000000000, 0x80045229544404800200000000000000000) :=
  checkBlock 8 10 17 0xc991bbc7384f9cf470e7a3aedde80817e6f48848afd273b2161727026e919cc8d6246409b5fc8c9f489466d9773f44e5225b2313e51849afca327c5fb1e4e06752afc50a8d1a14aa331d36db09f6d9263d9764dade3e05b49a7c23d7620cb94fb6c5d8bf23d6e4f85fcdd392a89f3484653e8326c41926bf529b45b9024a4835284fa4cb713ea54693d167379388d0da46ac6725ca461636c36adcc728c5baec13b51ca6ba551261b46da8d426912742cb76d836e3f272dd4627d8eb930869a9429502bb10b5d96edb047a35424a89dd75392a85db6c9f3482733b5faec8d2dc9b0166770baeb4d4a6d1922529b5894a4f96e49c4f53993c2ce74a5a605fa96165bc9ce75da440ca9158b1cdf03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Impossible (0x410100801000040000000000000000000, 0x4080045029544404800200000000000000000) :=
  checkBlock 8 8 13 0x1071e627b578598f2705da0e4e13752a0e321768316e20d76db8f98f0305da0c9385885add6620c27aa538506bb2cc5dade06294b71670b0709dd06598709dd72bb6985c89ea0e16bb31c9b1c20e141c7d7703026f27349729394839cf7275dacdb70f01c52650ca4cf93852cde064b61a06759b6c59adc2e42e67adb9396ebb1722e52641b3e1e0a581cdc4f61e16e59cde072905baccca2cc835f849a945996e52cdc2cd26b99ec9e16eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Impossible (0x4000410202801100040000000000000000000, 0x45129544404000000000000000000000) :=
  checkBlock 7 8 12 0x4fbdc4fb3c4fd7640d3e5f99e8d1fc10b3b91822d7f2910927a8d9fb3e073511a13f3b1bca17ba7a11abb22c9b8de41a4c235164f906bf67c9ca39374fe06508a797f2d80a4e24f0344d9eb707f5b8c747850adc8f67850adc106a581a7c81885285035b8f75db3cca143271274591e41c0d7f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Impossible (0x4000410002801100040000000000000000000, 0x45329544404000000000000000000000) :=
  checkBlock 8 8 17 0x47c30d3f0b0bf13e27a832fcff2713ec72ee3e33df648413e93298ca5f81d6c313509fc4ac41afe42bb1862fd26c78591304f696b751828f139e9fcbb0f63f89927cca0653acf4eea32fe4f1f73c2422c48d1abb30c13283939264592346afe3e24ebf11f4191a47a7d9e12622d1a9f33cbb212658589aafc27d271f30c8fb3c47d9e5da344697e45847d1a7367adc0a0a953e831969e27d1f84c2cb60bf52c7c5d9415f91f0b90909212b724c1dcb750c7cbb5180832fceb5d30841a4c9f04f95526bf9389946c7c2fd262fd3e478f70b63c0c0ee9337881d3d062468547cfe18f031cc83aecb31265d88fd2d0323ebb2ccb63fd0d1a40c4194a932cc20d9e3786f20c37906934f85330d667f2ec3f8529fc196068fa7d06a3938c3242bb037b0e9e0c3abd2d274fa4c5841fe533d84a844f53e679439088f63c0e16f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Impossible (0x4410002801100040000000000000000000, 0x4000045129544404000000000000000000000) :=
  checkBlock 7 9 14 0x176930a333c70aee821768d2dd7e8b1c21168d5b837cad7616f272ed7e9919e808bb126a0a2c0d72b0854191a772fed29905dcacdec38fd3417e4d52622d87698f830e7b279497707083cae1611f0b1fc11f94c1e4e833bc167418fa4e8d4c81bd272747c5153b93c1d86f710b94a5621f2d046a4e7a1bcee44d7f273cd16059976532aa4c850b35b9dc3fa0cf312b42893bdcee96a344a64e5dafd32eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Impossible (0x510002801100040000000000000000000, 0x4004045129544404000000000000000000000) :=
  checkBlock 7 8 15 0x2fc4ede61359fa34c72de26658fc54eb16e2430b7598f4f02dcc25dd165291891a1446aee5a0bb77ca5ee0428b7969de65aec8c0de5f9849a16f2d39ccb297587790a6f176bf1465d8eb5ba166590a641469696e652fcc78abec7790b639760934b4bb9e885a4cbb4182ee7b0b5094c1a62a1768722c7f858378ff4b454872edde0f6439856e6541e1e22b1f08f9fc8737bbdeec3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Impossible (0x4000000410002803100040000000000000000000, 0x4004145129544404000000000000000000000) :=
  checkBlock 8 8 14 0x1768f85847c3cbb779ee13e934186f10f95c2c1ce16b75094ce708b378a33f8834f8378ff0f40d6e0ff0f24e87bbece650ac976657784597713418459771342c23d762eca373bbe12042bbcde50995ef43085a4d761963e28cb70f6bb73832c7dee09f899cf27073a54a124e96216910fea331ccb1f8481552243c2ca0cea930b74887f328653a9c2145071f8ad3418e6f4990647d6e5d8244de4f9472712737b85ef07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Impossible (0x4000001410002801100040000000000000000000, 0x4004145129546404000000000000000000000) :=
  checkBlock 8 9 16 0x2fc93a16932dc7ba8c2341fe4ea17b9d743091379273ad1a19ea15bbcc4996e17e9927c17e6745a341cd7e50ade067b8658580932cd32e73de4e132e75bd2d0ba68a1037a45763f87f51851bdd3e650bb4696e127270284aa759396e5da8dce13e4c9fc2457659a35ee770499fdce20c1dd169181afe871f10bab8730abbae06b742e521034f98e28427c5d3b8e6935fa1f5704ca7cb73fb9e4e02ecba753b97e930e663a7c4197e9917e126bf2cc24d06a1a7e4e7f10f5d93e1ec2fe7f4d938830ee3fafcb327e868d2af0b0459dd1a5089108d3ba2d7e87ade3f130a1adcbb96a3e0ff1f21566798939ccb309f2ee26599231f2151a2530f03ba8c7f4c93f272868797654c21ccb4351c7dceef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Impossible (0x4000000410002801100040000000000000000000, 0x4005145129546404000000000000000000000) :=
  checkBlock 8 8 15 0x24e1e72724ebb8fbdc31d261771f1cf075982364e5bc1e5b0f079a7dee87c5441e5a20ec72de9e124e106546a44a301d57f2748cb60643c1267394c4dd605fa4e2696c9c0f65ba36060770f6489951a41d66261dc08d5f91e268190344d3e65a18b716e651dc83244a379c7c4986393f1304d28adc1953e39a3427d0646b863f418aa2c2fcb331e521771341ca782fcb793c4c5baccbb1cea32ec7c8592b83cb68210618e652fd1a5b85ba465b1f8187311ebb24cc710b94a4613e519fc5db863e8324e9194121eb331c21506bb8fa35ee99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Impossible (0x410002801100040000000000000000000, 0x4004004145129544404000000000000000000000) :=
  checkBlock 8 8 17 0x44c3f91524e5dc1d867da4c1c62703085a664e8aa340cf5dc9e8240e520d267bec71081ca4d211f0b3dcef3ab0e42a112141e52e711540e6a28628df703106438fee79489dc7c3fc8431e2a44e0683cd43a89f8181bc925f9a5165290a18f1f3ec116778f9ce509d4fe206cf0c781c7c79c551b27061c4e3e11f89a424923ea3818cf75adc9088fcfe521139ac7e2a143437b894c4d2375bbeba242f7095a35761d6b72ed9ea11dee71139385da0c3db0cb7708e19a85d9bc997b859c3c3fa8c50b1e121775d09f73877a1ccf9fc2642286799461c2c789a2c63c2442b0e2b1fa69943853e1c2931ceb387a2a0eaa289370c3ceb03861f278fc55161ef1517e958770cae74fc9c2531f5fa570b12928294c7cee47656b728a94bbe120b784a846f45440e2a0e12dc7c84a84e7a69943863e2530b7bc1d8695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Impossible (0x410010801100040000000000000000000, 0x4512b544404000000000000000000000) :=
  checkBlock 8 8 16 0x7382ee0673c4d0793a57414d443cf7016e8b61d061e1762dd87138ac7ce7a699419f0787830d266f7ba068a8ca9504ac1d267390b96a2630c4be7618eb38f85dc7d4e0c741a4c20d8f1f61c4d17063accc38fbbe2a2ecd330ca0861d144ad331d48e0e9309959883cecbb454c761c7dee033a2d068ec5427d06a303db0e2ac781cf411f455d8498934bc2c31e16d390831d0a27d268b0a5a4e8349b0c388bb186c722c9f49c2d1f061cae3eef8a830e16c70bb3b9864dd2363966930b35d8c761c7dee39c23c47a7c8d294a34598e7da0c5b832a7a49459461871f23d8e4fa651d0d33b820d9f5d13541c55167d847d068b3ed1d2d90b0d326d76421ee9f27ae751d0e071912604a9be0e93216162570b9692b0ee095da66b0761a271f34e1f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Impossible (0x4100808011000c0000000000000000000, 0x4513b544404000000000000000000000) :=
  checkBlock 7 7 13 0x16699a58a5c7c5ba65471312728c93afe52fb0106933096cfb2642dd32911192de4a16f257d8b74ca8e5214ef308c96cc29367c0c33e4a1bca714ecf1f7018c820265464f651bed171134ace6a7af8cf135125a3c24e71323233c24e531930838c654f0303aa4c599bca592a2e195f7274188d0a1c9e52a39193f91a6f0a33b8fe11948994e607f518e72780add32eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Impossible (0x410080801120040000000000000000000, 0x4513b544404080000000000000000000) :=
  checkBlock 7 7 14 0x404041c3d77176986b759bc2ee8677887cf66a3acdf0923e43d1f848f307741bacde9321e7587747e12040e56731acba3da154eb7051cf5a67582eda72f47cefa3821e759964e5505d995d687a34ef0bb9381ccca7b90901758851ee1e83b4cde09ec7e560bb97bae325549843cd34291a6b0329cd22468738090aeb5ba6447e122dc214f68396f1f4a483c061ec3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Impossible (0x410080801100040000000000000000000, 0x4513b544424080000000000000000000) :=
  checkBlock 8 7 14 0x1866b4c835c4e1210e570d65da65a73d1098f99e1a65d95c990c389c267a0c387a2ed38099405bca64e67c65d617693698177035198423d465f8cf418bf2ecdeeb9288cc0cd33ac0df3d4985fc0e323ad03469de0f66f12787a4da6bb8b87b0bab7033cf69392c0c9392789bcc5b91a17f2567bac75aee1221e7b1de5bbcc4996f030909bd2e495072432b49835974655b83ce4e6b0f32ea8cb780b4c37926126611956e24e7324c1ce4ed380bad327707721ebb1ecae5f83acfb84a8cfe45c20e5f30aeda60de7b039afdd67f3bd9e0ca7b1bc8323a23e809742ec24fb32a567f02e96e1e51976ef0489d66a20e614993d13d96c1c2567583c3cef5d851c9d0f05da0e1e8b9950780b4d8649c40cca7b1a610375c4e127d9740ef09899e71f07b619d67dc056e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Impossible (0x410200801100050000000000000000000, 0x451bb544404000000000000000000000) :=
  checkBlock 7 6 14 0x7b22cca9589f5fc9c34cf645984bb10d779a611a652fd3f2d1de4650d798ef1fd3e34c79afcb30468ff5d93a7e02146f31469f7b8a5032c8d3e1472343d6f01969dc106c75388d5982c966650ab9dc45994d659c056e5da140d6b32a837accc74196e08363c6423d6e7769a4c0c727e328317e1952506b91c653e8d0ca0e665146bf3bade5227cb711a5fc661703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Impossible (0x410200801100040020000000000000000, 0x451bb544404010000000000000000000) :=
  checkBlock 7 7 15 0x2970b0f730837119949ee613a86f469dc202929d48d938939d40713aca6823d91e6f45cfb8ca4c92849bec8b8c893c961606538c654f0306f5f97628d161bc3883d9bd272711653c0d3ea50434ba8d5d83ac0d7e20640d1a37afd161427524d2a2165b1199f884c95199a90b3a91a0caa73ecbb030174f71930a4d3ecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Impossible (0x410200801100040000000000000000000, 0x451bb544404010020000000000000000) :=
  checkBlock 8 7 17 0x2dc4050b5b846afd9e093a166b4997ec72ec69adccf12691a4e9f37c9433cb72c893a5e8cca4cf4fbec3cd8e214778feb35b99e4fa9c1e6a74586b1e63cda6a71e68b6388b28cb303bcb7232ccde4248b5fcb422e17034f806f4297542b327c8b12377822ce6bf236061ec53acd4329091a9e5a08559a9d43015b81f70339a7cbb25493823d3e5bafe06429428b67d7c3297e1bcee18f232ec5fa8c28d1622d8ed35280f66b92b1c245e63b91e9f08b3b82464f194f966429768d2dc2dd163bb4d26678489dc49d6651994234e6bf0a7a19a612332bec32a9e0286846c050b2fcbb92a9443d2321693c967a86846846a2cef271cc6985d30a1602b710b928a71dc952fce6cf96845a7c5bb3c9e8fb8c867c9de613e6b16ecf92a3412ab751823cc33f4fafe0657 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Impossible (0x410800801100050000000000000000000, 0x453bb544404000000000000000000000) :=
  checkBlock 7 7 13 0x1e68b2ec30e1e849ec7f18e1866b7b861cf61e294699e6599766509a22cbb34ccb01908618599866b7bcf4618877b917909963e1770f30c32b4e5a69063c85097994677186186f790897116b3176d308b9eb0e1e21c69a2cb30f769b0d8e85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Impossible (0x410800801100040000000000000000000, 0x453bb544404010000000000000000000) :=
  checkBlock 8 8 15 0x3cc96a949f2dc6794a5ba9cd30bb6794a5bbec21a853787ba15a647c22cf610e913788b31ca218e6f3ac5443bdd42c30215f67b63834e1a34d467b45884a5ca34f884a5c22e12bb3dd9e09551a84fb5b909086c7d165389f7b822e2b2d2158e5d9bc9085da2c8f29e5a3dc9542b4c43d2a2ccc728c8b3285198f153de32a161850c42bdcc7619f6799bc0f6bb52a122ed9e970c79d90a123a1cb4f761b4c27e7b8a84252ef36788aa8c9489fa8c8fb1cbb8a9ee24715809940de8b0dec78a9ef1961a84575f1a621a8b5d8ee6381fc8f063c9e7a85879ee6f1293284598f3d42b4d864f9430a1c2d9ebb48c5bacc1945988b214bb32d0cdec3053d0e7a10187d0d86d396893a2c3dd3eb321e1170f244ca8c9eec38f879b3c0de8b8a9ee1ec8722e1e47cf363887a2ca721e021e68b11579b1cf78cb0d4257 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Impossible (0x610000801100040000000000000000000, 0x45bbb544404000000000000000000000) :=
  checkBlock 7 9 13 0x195328eca434d8642d1d26494a44a314222d9e4f8995fade133d08d3d9164852a16e8b0b0a351661c550b9ec7c6996e1865bc7c51cf64996e90b3d160ba9724cbf4f89ea644fb0d8e13d8ea2c1071f52eba9109f32a8c216bf4c986c794846a2c2351661a7c30d3e5fb1d4b19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Impossible (0x410000801100040000000000000000000, 0x245bbb544404000000000000000000000) :=
  checkBlock 8 10 18 0x3ec22cee9929cc323280a1422cbe0992eb1cde93049a64a130e02187011865293f198588b0bf809dc45a9480b0c4650797a021014ca5d7e9369c841ec27d2f19939a663869d3c3781ac92489be3e499a6b708d8fa562552624c254df1f5bb3c8086f06552a344acdeb78f83a9ad269f4589129445adc52b1ca334d4e0c75299e8527c09f8c97e6b2692a9309567a85f618f0b34c4ad199ea141be4e18f27858a35ba8408545adc97939471f61c5425cb608b27d1a2dd333d063a7d07133ed2627a6f116cf2340eebf51add4309061c042665693093909471f35893049accd69930e3208f96e868343427d2653987193880435191eca6969f49a126f08541a651a29c4053261cec256bf4ca4da610ec308553b1c9f2cc434959489a31d3284a4e16f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Impossible (0x510080a01000040000000000000000000, 0x45129544504000000000000000000000) :=
  checkBlock 8 7 13 0x22d3e277474c9872146413e8b51848adca34abcc20c938e8955b96623c47adcb3458328775996e9f23d32eb0a1acc4f926a309e9628337aee4e14e9f0b15d94e6f045d2d2a9390c5c4f845add328b986475278a85bc9c16e9f93a649aa9dd71325a0bb36d152a4796610ea310e1549141aec8f12ab708f37841aeca36188b5ba9cca1665ba6424d4609549d0d77173bc3c12a8b30e3a2968b22ebb9096608761d0e1f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Impossible (0x510280801000040000000000000000000, 0x45129744504000000000000000000000) :=
  checkBlock 8 7 15 0x518774994a4756e5f89308d8e8f632a8d3e1775327cde5991d04fa8e3abf19424ca55193e5996f19458465232509f4197e599345d91e5b97e654cc9c2fd1a3f8bf1956e27c7f24cb793865233294bc2dea2528799741dd6e6594c9d321fc50e529f53c4c53d3210a5d9954f0f052d0ce214a9f28c52976772fe4e12f93a8d6e13e16f2f3b9eca72fe3a2fc2ed23210bb27e864a52f4997e142932dc516c2a551c9e322527f23c1ce5ebf27c1ec935196e16f2f132bf4585896f294fc9e26fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Impossible (0x510080801000040000000000000000000, 0x45329744504000000000000000000000) :=
  checkBlock 8 8 14 0x14b170c351976db0b3024a34b732a8ca745846516a31172761c4c142a32dcb314612b275b9dca74594b07f3bd2a07f51994b74588b59c9d86f3106499e611d44cfe9317eb7242ef465464b8ef5d82c506950a5419265ba2c0fe9f528ef27d464f5421633d4abce4efb01fcf7274b68625a71093d0e7a7f0615382aa0c8b5d8a8a5b3d52bbcca25b398382dd46a724e24ea51152ea54b70fe49d6e52a2cca83b0e261765996e99047a94a323e89c1d3d9a81a6533d47dde5bb0db70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Impossible (0x510200801000140000000000000000000, 0x451a9544504000000000000000000000) :=
  checkBlock 6 7 11 0xe6bf1767792185c9449e3a9682ecca95044e5f1d2ea46777d844cf68ea543f91942acd4eb72169688cc7483938438f64991cc726d1603fc9d264da8c77844e8b1d3baddf6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Impossible (0x40000510200801000040000000000000000000, 0x451a9544504100000000000000000000) :=
  checkBlock 8 8 14 0x5db6cb33244856e9107b0eebb21b27b4a94122b7294bf85849a7c24d2217f378eadc26c8392a964e87a2c2dd1e11a910915bb4cee13e5896f272ed7e2fc1dd062dd7e9116e2ccb73b82dc9b275fb4cb214a770a53ba3c09f46c8d0b09191ade4e5dafcca9917e1bc934898e09b2ee4e773bcc718e041c9e46774d9ec25e9b3da4d4a27725147a19272f24aa1c8d3e214474ee4368f271272f12586c8d6efb0ca05939a451d5b89b5286507798f2737a941327b1f67332a7cd20b786c9d0f0654f9a51d09b2ca950aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Impossible (0x510200801000040000000000000000000, 0x400000451a9544504100000000000000000000) :=
  checkBlock 8 7 17 0x6da9422d06195629f035b4c8b8e9b61f71d36d2a4cadc4fdb6528b77d932bb07152848d06c71138ea46d34f84f9bc0e3198e932d35ba9c21edb1dd764f8529626f0ee8d162b734c2dc9f699643b8777d9c51e4947d8c95b976774aa4c1ddf64c90f59810d1e9f0ca0919d64a9f3889969a1e0d33ba3d2634a8ca7308a314a1e6654fa9c4facc09935a8d3e59afc0fb4ab244cbcd465983dbec6494a2fd3205d32492597da8cb34f9dc4183bb4c3ed92951c48d5196220d6693938378875f9dcef27edb046b6cd2419669929d761b7253ec3ec6541ac495052965064aaec4facc0e2833ccb334c8f4f87152a9d0b3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Impossible (0x510002801000040000000000000000000, 0x453a9544504000000000000000000000) :=
  checkBlock 8 7 13 0xe25fa94a19ac1cfb091c1e5a8fa6c9190752a3f0b1362fc8faee26778c7246ef26d8609b96cfcc70e24ed367792d91a8cbf2ddf71509b5296e216bf17ebb11f5fadcb317e12e690834ba949e0de831fcb74896417683859de117135b946654c886cd49cca5214545d85da0d221c54a0e28f41c53e729b34cb44a6961474d8aa0e1bd771f136165063892e22a6f25d66519769305bce67a8f8779365ba8cc24b88b12385cf5075da85870f09ca8cbb9d891cd45d9473b8388e98446acc46aeca58f877aec3bd76488bb52a0cb34c8a30296ae7126e6a93026e96835297659c7c21d465da8586f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Impossible (0x510800801000040000000000000000000, 0x453ab544504000000000000000000000) :=
  checkBlock 8 8 17 0x22afb34c53814aa731e4e838a9a6f31173b9767d84788f53b0cc927cb307b1233d9e69b25cbb589dc85938bb0bb58b4cb313623d761954e59b0e1e091264f627d4e4d976d306553976c37bcec6496e42c255770f61832a9c246d3539669f07f59828da69b3884daec9388f63a9ccac31a64db24d214ed30f3938264f72369a7c24e6953818ea728cca699a834cca639a426da6a32ce46c31465d84ab0e1eb74892330cf30c7799f715032a9c9b61c3d4b2d053a7dee63a1e05baee6b0f8589dbdd272ec87acc950294f6f72ee7691a6c2ecaa18e4d4884dc3cf749d4a8306526e1e19519255eec961848adc2964ea724ec379c7c2ce1e51879a9d9211efb1ec8b2ec116692465a51c3c4890ef724e515378a9ef190bb879378a87b994b72ed4f9c891bde4a79a6d86a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Impossible (0x510000801000040000000000000000000, 0x45bab544504000000000000000000000) :=
  checkBlock 8 8 18 0x1267f58a0ca704b9a592a11f66187f9bcb423ea54d93e246fb29cc34b8a513b41a7cb70c94a84f6767f4fa9c1367f5993b8f942c314a16e511c50a49852a6cb7909420fb3b926b72486903b9752ab727ca70caa5284fe1dc529bc59a34a120d228b9385b93e65142a72461433d0a14fe7a7f1069f93bec13efb93b0d460c350bec3eca74f94a7109cbee4624ca1938fb0a7a88599a4a59ec9e5a7f63c545f9f61bc49a7e4e53829e472127e24c41ac442a9d3f279d891a7a9924ec33ec4982ca4d7e09f8ea4df661ac421e0e4894f7d9860ee995fadc2474f26cd2a796b4c1dd7e08d9dafcd65982ccaa698529dcca833d841942699473b26d4e13ea70dea107fad8539464fc9d159d8974dc7d86f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Impossible (0x4410200801000040000000000000000000, 0x145129544504000000000000000000000) :=
  checkBlock 8 8 14 0x710a52caecb131c6d88736d6e4f836e16c7529628f0fb5d88b3ed6e95032a564e8c89f419321c4993484fc6479adc102b79eb4e3a13d8eb4c8352a9c06551a3e960caa3146bf14627da6a71b6b39383ecf730a7c990519c4c2146617ba94b30ef9282964f256da2ebb3b8599a647a9c3bd76db04f9c63ab107741841a7c69a9ce2a524b41020d4a590f32ce6f0ba2c650b3b0fb5d941428cf13e36932a72fcd236c85976b7264b11b65ba1671489270dad328c830fb3baec28cd33090634d0a42cb75d96453a167d9c54a2fc2fd46cf1c45fa44bb1de5061638a964a14ecf2c409f94d3d4f2342de72d043a94aa2c4bb4d90b2c5a63ec1370f48aec6989f4290f5da95060a530c94fb14a8307db4d463ed255283ba950642d2959cec9b13622cf394a172d38867bec6f0599be4e1f6594d96e16efb45cf769c752a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Impossible (0x4418000801000040000000000000000000, 0x145329544504000000000000000000000) :=
  checkBlock 7 8 14 0x2965e0c997a1d4e14e041aee734542c9c92c7d873b0a2aecb330d0b0b09f28c9312611a85ced06bf2cd3223a8fced8634c20cd34f98634d4a8547d4ef3216033e0e814192a5511ea5020d3f399da8ca0ace4a24c245761766752a0c21452946674189159995321063bd768528c123299d87f27e4e930834da6a20eb32eca393c7d86db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Impossible (0x4410000801000040000000000000000000, 0x14d329544504000000000000000000000) :=
  checkBlock 8 8 14 0x27ce2048aee2eb13b98642cec5152621576058c1d2653d1616e1042d229529e56186a7083b0ce253a9491256520a74fc8cbb029e5e7194976a5325de30c45e5e29e567170cb429d6e07b5894b3b698038a9cd3299ca7b3b0b39dc7d86918854b414f232dd7611332d440a2953da9c45aecb708b5bc1d871f04aac4bb618bb89b3dc2024e527134accb712638428d365bca4cf070aeea641d4689c7e828b0bf5296e1de832fd761de5bca43857651891599272dd7f1f32a641fd2e41e5a26c838975294671498ef06f499c2830ef41a5576256950e2b32ec10e655da0cc90a541842adca34a977078fb0db70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Impossible (0x100410000801000140000000000000000000, 0x4145129544504000000000000000000000) :=
  checkBlock 8 8 15 0x30c324c32dd4e5f89123acf30e53030c753859c2c7b26d86f722614e8b4a429d1364b1d231510e1f69109179a2622d46cf042cde8b21ca33285d9bc872a8519075748b0e2a246c3325eeef02349345c9e261069330cb77da56166c3061a8ddefb2a85f9768b14628d1659976654893d2529ec745519f211e69293d8ea8c2ec5d94ecfa387b0c345976658aa4a9181b9c24e8a1458e9229394836a448b83f9b54f450fb29e8a48ca490a8a48c2d6e116bf649ee14e37a0c2fd761ef258e9067702fceb25ac83f9d49b1748d2de3a24c1551d9294e75174b23ed03649b417e4da28195467b1bc92a4e4e10ea781a2d9eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Impossible (0x4100410000801000040000100000000000000, 0x4145129544504100000000000000000000) :=
  checkBlock 6 7 13 0x42e433b09f7b828dee8599e5ba3d260fb9490a93a7e762fc5282dd1a9101acb69f2fe46a5aecfc106a72697e16e8d48809b37cdcd62457f5d52c2e06eb0127434eeaf0394828e3a90c0d9ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Impossible (0x100410000801000040000104000000000000, 0x4004145129544504100000000000000000000) :=
  checkBlock 7 7 12 0x38470ac458a140a34894af38a82954ef31e6c3385ef1f0a7ae84fa9cfb528b718e4fa94b18585b94e916784588b4f98630cea13e8b46a441b54ea57983de4e8fd342de82122cf53c545894d4794b2170c0c94830dc24884ae42e153b3d298189122e13e9153962cf758b716e1228d59a2c28a9c175465b94e52bee2ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Impossible (0x100410000801000040000100000000000000, 0x4004145129544504100000004000000000000) :=
  checkBlock 8 9 13 0x73c9c242e129c0c27cea09f47907032068ab9dc207b63c0ce752a9c24dee699ce1ce8f25e06c31c220ee142da66390b75840e52eb1034d93ee17d8498e147b1d864a444cf3939a715137459f66188b1a6e1235230301cd7ee71f6a0c0e5208d48c0e16eb5b89f2167ba5eeb0e769848b860675c5c1d73b948c7858f30834ede625dcf455062afb2163bdee818f363b0d4a42c61bdd150eb8e9366188348837a7c8320461b1dc3031156983cd9e5b9ce0611640ca5d661b9c7b84da056e4fa14476ae186f731e3e09f41c8442cdeeb1514192ef38191573a954e4d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Impossible (0x100410080801000040000000000000000000, 0x4145129544504100000100000000000000) :=
  checkBlock 8 8 15 0x95ac4378b377aec41852c5c52bbd772104fc4df60a577c9d8618713698488915ba2c245de89b0d6605ba2d227da8c959f6bb12f89a56d353814a9f5196625ed353845c9d871311345859b0c2454652a2e4e0a545c9da6f32ec09f51d14910c32ea964efb41c541bcda2649f495465994f05f45a9c8f0fb1a6a79ea2a9f52822d071514da3a2a9bc85c23ecaeca441828e6e8b29cc33ee9a29de71518645946cf19e379c23854e59aed230313f5385d94f4509f418a2a066153976a59e8538b789d145d94e0a39bc0e6a132b3146a75ba4652122a30553092224e6f5d962830a348a9d9eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Impossible (0x100410000801000040000000000000000000, 0x41451a9544504100000100000000000000) :=
  checkBlock 8 8 16 0x48ac5de7983be8eb190b4c0fe7da0de71514594bac01fd06a72ea7cb7324b213e61accb12a89970a1448c41841a949193bce2a2cc29d67230c770b0c1869b488c329d4af37bc7c186b113e4ca9c09b93c7eba8a99f2948806f4d93f5d9ba2cc30d3134993684d4898ea75280b72ea7d4e3ed6214e9f14e92932b73ce5216e589bc26cde4fa36161bc458daa71dc836789f14e638ee6f06f9b86f53adc67b26a20b74794ecf0a1d464ebb90a4442cbb4d94e14f0b1dcc709b35947254785191b25216832dc45a9d3ea57581768329eae44d8f4d08b4186f29c834885994f4d63c5426f17ac84891ea72cd412ecfba6c85c303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Impossible (0x4000410200801000140000000000000000000, 0x104145129544504000000000000000000000) :=
  checkBlock 8 6 15 0x6f049d66bf5da341dc9b419ee0fe7b0519c4f65fc9c870539ecdb0b258235766d0f75da0c2554e5dc0cde1467b9b49526d26cf02564f1d3bc8367b24252913b9662ec849227b24c10b81c24e25117e0a245488aa2fc8599f031ce128d36867c9d034f52913f81a4664c263ab70679772b07f5b90b4797616e876794c146cf96a069b24222d9e5dafeb2226cf3dcbb19e378fe7bc9c51966ef2430b3481375d9fd0c5f881afca32dd9f278e859653430b7146cf3dca3aee56ef03fade9e166657799e40cbb5fc2e12db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Impossible (0x4000410002801000140000000000000000000, 0x104145329544504000000000000000000000) :=
  checkBlock 8 9 16 0x42c2dcde4598e33c21d6e5198f1f06d5ba4263c2ca623d362165b96c23ceb2131d7e25263944aa19ebf11a0cf47d1b575f9366d05dc7c47c2d7f2109b8fa8cd2046a4c8f5f9b4948cf93a8cb731e3b03034a1c8d9ca3a0fecf24e4e10ecf2344da3e0610e2f20ecf3bc40d3b9a9de8f3084da1d862527f30d660cf83a430b0a367bbc8d5dbdc1bc439d4b20a39ed6440d0ebf348195867b0953dadc0fe2593a4c14727498ca6907bbbd467538815745afe4e27f1f33e066d039adc932ce4e7f2ec67a3e1944e59f033ecef28a8d1a25c67aec9b11f939fc6d03bb9c49dce4b5de738f99ea3a986906d9e97eb72163ed7e5b9fc228ef3485b9df6128a8e524fd1f49c4d89b4690349afd8f09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Impossible (0x4000410000801000140000000000000000000, 0x10414532b544504000000000000000000000) :=
  checkBlock 7 8 11 0x30c2ecde19e24576639bd861959209b469b4226772baed6f0914633ca30f651a6d86f7186093afd1a8b518519dd265b85ba8c2ecde6516e2dc8d5d99e77051a35766796ebf7d84e51a5baec11abf5da8c3291d4252642424484a8d7e934682fe12489456f290855d845a44934845fa8ce206745afc24cdaa346b3e06e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Impossible (0x4000410000801000044000000000000000000, 0x104145129544504100000000000000000000) :=
  checkBlock 8 8 15 0x176e71a60bf36adca36da430310b3882dd1f0339cbb908519365917e7196bac4a6061871f0a39bb6dee55094d0d2716651bddb6049a8cb79fb4c5b94e6992626ce72fd9e0934fcedef2775c7426e3e06f5b99f03758589bcb7043ac4db2b41dce1bc51b3c1bdcec338a440b77d9773d0b75dc2e5a09f40a0cc91770b26e3e252712073510aef0bf59c2c96a0626f035f976b717ec975828e4e5da4c2cca32ee4ea5877a8cb79fc7c26d46136bf5bc0c81847e4e7f3ad661dea35dd4c519763dc5faeca38f875adc41a8e07296d8039b0d465dd2e3edb127519d62c4db398db3ad3f1308f14e9f5bc0c36c3f83f9464728cf5861471f1467529d3e4f562651270929f40926122a31bd6e1dedb102b75d820df6bb24d62770a1c0ce2589762ec36e3e9327c5dac64e1b67dc9c4fe53035bafdcf09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Impossible (0x4000410200801000040000000000000000000, 0x104145129544504104000000000000000000) :=
  checkBlock 7 9 15 0x49869ced3e6d96f5d919f73f13584b9c17e17e9f2dca59fd766b030835289340d6e2dc40d4a59b6cca11eb710aa5037a969f034d836e4f2d091cdd6e0ce37a6c8f24e8352c0d7f0b083528519dc83498418855397e9f24c0ef5d308a35f9062154ea59dbdc24d6e5184fa9c49d06a326a22e4e102735ba16bf8184fcd44248b5fa8dcecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Impossible (0x4000410000801000040000000000000000000, 0x104145329544504104000000000000000000) :=
  checkBlock 8 8 15 0x216c32c4618c7968812dc63c2c7726e3f0916629c2950a8361bdc091a9d3e3d9873b7b962d316619e4fd1d4649c93916a33b9275f83ba8cb733c93946bf7d8a305fa8e862fca35bc74910bf5ba869ac2425735538ee5f93513993a6abf51b3e060a78eca5a6e7061c2d4a136854a439e5213e30c4d85a267f39e4eb301dd071f77820cef1f73a8cc78484db0ca1a7c9312941c7c27e5341b3c5188f85a3e6791f12947ce64d9b473c857eb727e26a63d5d7e13e8308d4f90649afc48c35afd1a6130e3e14c47a6c4d84f93c5b4191a4984fb1cc2bf30e16a581840cc28f0c78f92923e068304da8c9309383881934934db1d1a1fc28683cee4e8361a9430d06252838facdeedb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Impossible (0x410002801000140000000000000000000, 0x4104145129544504000000000000000000000) :=
  checkBlock 8 9 13 0x9181c7c8390f4a9072d107a08349222565b1f8188d75a2c146b726e724759efb0de5191f4da1647408f89ce4a2915b841c7c6f42dee24c41d768312b5dc2d35051ce66e9b095439134e42ee5632a54f6b787b0c49c59c2e727992742df62163f8874d8bb49a5240d8f1f4180a3949dcba9306f5991e21d7f0b0ea1cd923cc8f5f9667f085977399597e061c0e3e879ec5d946772fcbab74a887a4ccf11f5dc2c47d768d1fc1ccfe05d9de4e5512a7f499920e71f2451abf01cca64a944773d90e46ade2709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Impossible (0x410080801000140000000000000000000, 0x410414512b544504000000000000000000000) :=
  checkBlock 7 8 12 0xbb33cae2e8480ef2f33aec1cc6147a8df69310f4287549906c311593836a2c12b1593bed467584ae2af317eeb3ed9e539fc40d263ed465d881a4c1f64f2aaecee13951994348fb0db1384a3abf45913083879d66f28c20e1e51a2d668d00f6c395c3cfb11353bae8a1d63dcdca717e952ce123ec0cf158e877849ec3685fbecee9317614eb312b194f6c387895a9dd6852e9131033ad265d946fb2cd1ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Impossible (0x410000801000140000000000000000000, 0x41041451ab544504000000000000000000000) :=
  checkBlock 8 11 14 0x29cdb0b47430ca7368c322d462dd2228c9196c7c4e54e1669b42d86f716e14e6916f1d3f87d986539a422d867dc754629c61acc1fcb7324ca954890b0bf3fb248d63c544a8b75385b9469529e2a40c5b99e2dd4f273689b0a793b3c8d24c29cbab78e90b136c323493012a7b539fe4ec90bf51addf63243f849cad46b733e270917e379261f6bb3b916106bb4d8fe22f2b29e4e85822e4ecf42d922ec3ee8a7b226b30918ba777da2e030cacba9529e131d12d8b846bcd0384853d142fce681c248d8991d1220ff235193649c9d090cf2fcbb0304a974eebb7d9b56eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Impossible (0x410080801000040000000100000000000, 0x4104145129544504100000000000000000000) :=
  checkBlock 7 8 13 0x4f9bcb712d8b8b787a2aa705dc9c8b8b8d314f13758bb256a741c2c5de0ba6d2dcdb95b0e1e0fb40824d62c33ecff2707dd1d1793a5eef08397a56d38ad147d849b0cfb10f61a9cfe30c958f361a9d0769881a9d6f1d1b612636d86a33f81fdb71f5b816de6a30d679b0c23ea38ab6cbb7781fd0624e3fa8db69f0a73ecdb3f8939bc1471f6d9d5dec33283ed4727226b72ed7f09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Impossible (0x410000801000040000000100000000000, 0x41041451a9544504100000000000000000000) :=
  checkBlock 8 8 14 0xb716e8b32477a9c34d3e2ed6e1a6a764d14b10699bd6e4386f58a4442cdb4f8b35b8eb36cf364c2413eb33f8bf488910b761916db87848b0ca77b859b0c45adc9f04fc4d7e64aa6db8484dbcc6d88348bbc0de91618c3454a32edb70f06dc5522f70a34f99242d860deb32ecb721e5dafdb7092dc7c1bd22117273684d96f0928e3a053a8c91accb63e16e26c40adc9f33df75108b9bd6f09758212bf85aec9b11f4584d379f6b76dc0c61840b6cc35d96605d8eb4c4091d5388e97586b34f883a3ad3061a6e128eb256e8517e11d69adca37d884b25163782de2f2b34c848de4bcb77da6dd61cc0de9b8483f9bd86b31095faedb693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Impossible (0x410000801000041000000000000000000, 0x4104145129544504100000000100000000000) :=
  checkBlock 0 2 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Impossible (0x100000000001410000801000040000000000000000000, 0x4104145129544504101000000100000000000) :=
  checkBlock 8 10 16 0x6da7c6da4c0bf51c4cdb2eb9c2dd921ce93324206db5f9ceb72ea2c1469f32464b0cd64185bb0cb3709152dcbf16ebb6d861a9c2dd865997616e9b6dc7d0a38453a7c1b4dec308f3acdeb781929136c920c2dcdabf498c3286b7030e4ea33f8819b65f9756e40c7f25ea3195c3130a32e96e0bac32dde60519763e5da52c36dbbdce51073aed263bce70ea73aeca324d8601dcbae7519d6ef42d3e03ae526f43c0c9339c851039487773836a2c9310e775f9756e6116e02eafdb6708c32b20d260e159c4c93a1f0b2ec2ecee49cbb5f99221eb337b6e3e2dc36d06a3226eb818b709f3f8a329dc26d87097e5736d6f13146419661cdb65dbbdce81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Impossible (0x100000000000410000801000040000000000000000000, 0x4105145129544504101000000100000000000) :=
  checkBlock 8 8 15 0x1155bb8433c51b862a8b2046110f2ec1269f58976eb9da3e8183ae3b2b2267f21eef162598935db4dce39c24ce793b4c51c0dc3171039c869a7cb71135ba56e7a2834dd69f8e99216e3a96c0fed38a946e770873b4c7388726e3ab730815e8a34e3a8502f9eceb89a5627cb78eb9d02a705bb9d2311573b850332834dc30343cda1069d891bdd156d86b1bd260d383c3c23825c7f32974eb2773d1424ee723e28dcf0f3dcfe83829e2683b9da610f59b6d371d0b14988fa4c23b2b3f92e69946e78a8b328dee1a66d28e06e12885b8b111e6f7786f49851c9c5b85d93c3dcf45146116839bd6e25683b9da6146db4dc74c2c3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Impossible (0x410000801000040000000000000100000, 0x100000004104145129544504101000000100000000000) :=
  checkBlock 8 10 15 0x2142fd76932c4455f622ae7618c35894e7f067badf66da6c1f6a32c506d321e1a6b14b4ee1628342879cbc36d870f34dceef1e60b779a6ce753834ed2eb12775c0d39455f608a9ee819bde620ee75d9625161c741fc2fdb6bb4982fe4e554f8fb045c0cda24c9f3bafd6e1369321c9f10e106a34fbbc3b88b40cde146f336d7eb73085f85fb6d76931264e5763794ec3077a9c5e3297e9f0937583d8db57536065da72b72891f23eb724c8a85bbbe3e498c33cd0a514e5920db64a8c7585d51bbcbb103519769b081bacf336d36b74090f26cbb03fc9df640cfb618fb5db9c1927f93bcc16f2f89a5a1cf2f8ba3a16e9316ee740e52eb58c244d889b4dce818212513fc9c47cc2061c7ca351424da40c0c81a2ad35b84f9dc41d26d321210930e271593a2ee7519091f661c0c8aa0630b4d62e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Impossible (0x410000801000040000000000000000000, 0x100000004104145129544504101000000100000100000) :=
  checkBlock 8 9 14 0x4d8b370c7c2ddde738a3709150aa70b4d03162eb37c5c0cf2dd76eb1cf15a2a06fb049beceb3d824dce75ac47524849d465d9d46d2885dc7c5d9277d9d6831768a887a4eb328cbb8fb6d02206e139c819b47589b3ae060db035b92617e83599441cdb63ae061b6b32ddce8137839dde9f24c3bdb6bb3844d9134391f40976b730c2470870c7c7f84873c9cda127498589770f455ce49de7450838f893d0c65738146e7779d5b607f93b9d0379c2412f1f8483fc7dee8a91f0b73f94636c9dce0a395d5e06e102dddf1f24e12c92881761ebb28cc2c3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Impossible (0x4010200801000042000000000000000000, 0x445029544404000000000000000000000) :=
  checkBlock 8 7 14 0x12a9f04fa1632b133c36d132a57608ba94e254aeccf3b82a5d3414b5360cf4a9dc9b2c5f6176870b32a5e667bdce90e94f87f0fab32a49f58a141e6715490a1bce95d845de66f4fa96328308b3eeae36e4a7986d9dc6da6c36d665b884acd62851624943dceebb94a2e13e8579a94e20d33d16f25038c653e4da95d210ab71e6a51098f867c261e7dc4c214a58cbdc2de4a52ba41dd9e84b6d728d02aa0dee0ef250aa955180ff19639f49b255625c8951724abec0d70f5ca2c11e8728cb10f3a5a547a42cb1398154a258a550a7d5b858a14a908d51cac10e8f6393e41841a7dd25c87f27de7190e93ccda54a6d4ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Impossible (0x4010002801000042000000000000000000, 0x445229544404000000000000000000000) :=
  checkBlock 8 8 17 0x1f493a14295fe95a171520e0c79a9274a98433e4e855c8938a24c9541de6ae15d94a0c3429fc8fa2a47d7652b849ba084da54b32941ddc2bb132a090718e9b2ec7f385873b96833ceebb186a50e1639f4083944fa3f3f84a4512acd4852530738acd2e22d0922a5dae42ed0a52915295d222a77116bb5cb842127722d724db3d1b0f2661367d11ab9289e65199e11a10794a7d732725ca38489541c42a2a8388aa3442b859eb926c38536a528e1efb08d5c885cdc85cb64a2167d216bb11342cfa24a97c2c8d3cd72c7a083fc9df60bba58c779a273509ad2e0e4a515265f7278484caeccf0cf8a9fc63a6c454bb5c9d28d87afc28c87859848aa951f4a53f87710f3ed2ab11861223e9fd62186831f54b3b33e4e2132722b0f3cc10f01879e6a54da16c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Impossible (0x4010010801000042000000000000000000, 0x44522b544404000000000000000000000) :=
  checkBlock 8 8 13 0x59aec2c58ef30bb31d625184dbcc8fc5dd25c8749bc8b2e6328d11959843a94fa0a58cbcc4650a873a57297047e2a0f38aa3562519c495919450a9a0946957dc241dc294eeb10ee45ae4a30514ba7719e5399814a5d3bae52ee95d8872c4951630707d8996297618a514ab12e4a3054a0cee33d290c395d060e957dc3c4f91e14aa32c485255f68b89184aa2e166f1f631e168f8382c617190b17da16a504598ea53ebcce9968a310a26b276195291c1c0954daa47e5196ee9020f3530ae54628d414a9d3290ee077999bc8b74aee1e30c3eac4951372c6330b0999f50e4abfc27e320a2c66668bcec20ea32d87ba4418e91065cc6494cb66648e7e26d2d8bbce2ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Impossible (0x4010100801000042000000000000000000, 0x44523b544404000000000000000000000) :=
  checkBlock 8 8 15 0x8bafc25e66107334393319e63a0cbf79c640fe912e47e22ec728c31d065cccde689a344a82dca5a5c5e160a58c96f3331c8b79b242dd922331d152b759820506cf12e24441b3c46506a5999bc2952e8b5dc3c1bd5214b0b10b92a357e2ec4a56220d0f0b33c16252a0e662c4a5454973ebce322942957f0b28d92f7133162f79796e1195b9f6162fc9f02563ab1296661338a90ab1324fb0f041ac51a4f8255627764bde7612ab104ac756227d4a6f0a58792a8b948458a952c3d0b3dcb11762a487a2d4a5bc6422d4ac94385ca5417d7e2fe2b0b15212ab13262a428852a54b0f8b880a54978a52e4de324a53ebdc14a6f9988b0b16393733979ee12b2d8bc55e6d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Impossible (0x4018000801000042000000000000000000, 0x44533b544404000000000000000000000) :=
  checkBlock 7 7 12 0x296669f33d726f0fa215155c94a9708a934a59781bcd69f19e9b99a3e132b32669f85a0c0cf95a8ca53f82966b374d8a0cec0974cd068a8acae1627c2e59e4554a7d04192f452a89752a6632bf0255631d1a4a52e4a79be6601bd0ac752a2b193eb4c2c4a52c86992ea53e86f1f52ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Impossible (0x4010000801000042000000000000000000, 0x44d33b544404000000000000000000000) :=
  checkBlock 8 10 14 0x85d2cfab703fac4fa8503fd2cbf5b82fce74558a54838a94d831e332f42c22f339b9068725ea305f36ac4fa10b309f48325d7ea5025cd335c65724a9012562e3240fe5bbed7e46a8c116b9469171f57ec7051d065e4062e5cb4cae2c452962d31194b88ca9452a1c52a8c31e5ab1699f42dc4b56e7d26da62dca364a5434e7a1a73d46846c7c1168d4fcbc2952e8728e32b99982a536b105ca7e661529f7d97e9705fcbe8a27c7d9dc1fd6252a6e66d3029ac4fe2e53e45c7d5fb1d0715038a5c33d7e46a8c454cf46ae66a136fb18e8a99eb9254c9548519c429654a566651b246793f8aafd6f09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Impossible (0x4010010a01000040040000000000000000, 0x445029544404002000000000000000000) :=
  checkBlock 7 7 15 0xc2b989854c8dd240c3c5388b5b92e618954f8c327d8e26cc309b97a9cb108b1ae5e58adc26e5e74aec14a6f97845a95d2589873b878b90b95b94a2958e549ac9f05c9370f979e68707da94e2152b73eac426e46234b179ba65b3308da4883cbcb163852c6427ca58ccbc27d06b196c2c958b94a8ba0bb41c65620d28d14f45748294d67125e29452ac4e2f32e448ea218f5179ba65b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Impossible (0x4010000a01000040040000000000000000, 0x445039544404002000000000000000000) :=
  checkBlock 8 9 14 0x22c7d9fc0ca95599544783dbdc87329a40f6b92e8d67b89687d458f64dcbc8d43a948c9193e845d071952ac410e7ba9cb128834c9d231f41f563199d8b9136954f65ac310e18ea734853bde3a20f2d06f8b93e43c747d5885d9bc53a7c8aa1e4dc5c54840a9e1e2a47d8c91a8752ba406f53ba62e2327d05b2ca9c9b05953ba50e45c4d58804b3fbdc20e32e921d4e3f04ac5d627b034a9d0e4aa3d3e06b53c4c3eac4538555152d4a8599f5625107d58a4b1701cd02595388b2a4fa0f632d5c92cb52a875bbac7483ac8139934695384cd2a7bc541f54f2d6184ab0c4ac747d5889f97c0de6b30d2a02d9bd2a510953fac4fa34cb56e13d99d3c0a7a7cccde4f906eb08353bdc3a53625cb75ca343bd2e3ac3be661de9b106a7359667a2328b27c4d96c2326b3eb1e5e31c9f58cb54af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Impossible (0x4030000801000040040000000000000000, 0x445029744404002000000000000000000) :=
  checkBlock 8 9 16 0x1944da5463ac458c5c5c899cb52a58b3c089996668b5b845adcb96798edb09b529625396e0d2b71de9544cdb45827e468336c3bd4a4f9b658ccd2e4cc3eac51336d8ef30cf459c225eef5d8bb1132554e58896cbd765bb840ef5ba2cd64a962f3046add164d92edb9985bb6c254db99b840ef3592ab727e66f316230c4aac5c25ca5c61896cbdc2bb2d861a9c61a6499b3c8e92ae113d99877a5d6289bcc27cc35888d5bb6cff0914a44d6e277274b58625e9b25ab720c44dfe44d6ebb30c2de5e22cc344c834a84aa5d62cf70861a641c2cf2952e1079dcb586b1186b9096ccc861c32d6191ab76dc3c045a64cab727ccf898154cab709b418cacf4a84792abb2129f0fa4aadd62eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Impossible (0x4010000801000048040000000000000000, 0x465029744404002000000000000000000) :=
  checkBlock 8 8 17 0x9f2c4c30873cdb617287295c3410714d9725d8f359a343bd060e185a0db659852a2de61772f276679c2db3a40a70b679c2ef035cf44db6d4a58bcc8587d294e16d9d21b6cf21ce177826e02a57996e6614adb0ff6db0cb305994e691f67a95bccfe36c3fdb6c33bcb314ef363cb40fa87528e921cb15d966618830b92c46e27b2d0e25c96d4b331fc4f986588439f54ac779c642ee2627f357983fe674970a3e19eef09b6184ca0d23839de59b6c958e158966f396c245d9666184dccde6f70ff59893b3ca508358843ccd164c83bc8c58b3ce219e3d9dd195cb84ef5d93b0cab102ec7cca40c4c58c1d8630c9b0714dc54f710661a672d23444dc252838a0f2d6191ab10a0a550989838a558630c2aa64b10eea541aec589133f9362c4c30ce9b1ee5dc1ca2107469de651de7d4cacdb70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Impossible (0x4010000801000040440000000000000000, 0x46502974440400a000000000000000000) :=
  checkBlock 8 7 12 0x23db645d664dccc0e25c9bdc2bb11e4d966c722641c83aedb679c245283b9bd76638db21cb13a4c7478db25ab731d7236cf33a536eb0bb708f35c90b266b326cbb7b82cd3e5b9634513e16683589c48e8811c54ae90f37bae5d71904588f5dccdb67584585cc256edb21236c38a2c995caee2604cae5b6c70b90713dceea5378589dd9e132b9295b6bb41875c75131d70909b22ddeb72ec0cabb1d6772dd323fb6d670f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Impossible (0x4010000801000040040000000000000000, 0x46502974440400a400000000000000000) :=
  checkBlock 8 8 13 0x14b2f45b842ed624f986ef0529ad1630cb163bcc07d589864c94aef8584753e59d5de6f7053ba53e3cc79bdc4ce7679ba54a23a6f22ec71f44747d37acca523a52a7d62eb1520ef91accbb5883a4b13b88b934e954aec7b26d4a0e21627770aec9b678bb1c2a51bc212b33eac406f329556663a65b61bc4eccab12642cd620cb094ccd523032a6626838bb58b84a517622ab33843e9c2b1329360b163c7c4dbdcbb83b6d870f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Impossible (0x804010000801000040000800000000000000, 0x445029544404002040000000000000000) :=
  checkBlock 8 8 16 0x8b28e66f31e6f70a94f83cd36a9043ba4debb5299eeb0a55d9d63bc266bb37a94266e95db86460e19990975aed9e20451977092948b0e132a65b70f0c74c86d9fc9b1b6bb3ce2a03a506a9929e652a7c1bd4abb7584cbdcb91e62a4bb75a943bd7616e8b79c56320b736cde67848acd32651d619ebb6dae426c89addb61c26da0c4399e8b5d96715091a0d761728745a961e8d089c5566084c8dc27b043d028399a26cf5d8458b129537330a599bdde6971ee22ea311995bdde608d89b1d270cf2651a3f88aacc8b5bc3db620c2a53210648d52598fca39292a9f0fe2651a79b6c2e5761e74154a32cf17621c439bc3fa6506518a979a95d6bf1175b8295068b10609537a5c296024aa2d373310614a9b4596e8ba8c51bdde62941f54a9b1094d92aa32fc26cef146f708b4dc554a87057d37333de2af333db6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Impossible (0x40004010200801000040000800000000000000, 0x800445029544404002040000000000000000) :=
  checkBlock 7 7 13 0x5fb6c28cca2e52a9f0b94a8d32ce66b713213ea37d8cf5f9a6610f391877b6c26646b73a4cf17e34cbf5bbccca1b6137335b99e8d2fcd3928b94a9cc1b74f0db91946a5256ae11674ca427d0627cb75fa66032711a1232921d6e10e612e59e10e5f9bcfb1de5fc954abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Impossible (0x40004010000a01000040000800000000000000, 0x800445229544404002040000000000000000) :=
  checkBlock 7 6 13 0x34a8c21d2ac90bb5b93e12ac926625576b701770f35a564707192ef4382552291ac41f562c9091a567fa7ade2ee912a14695455925f81acfa8bc8c1f52ac95884ae7e5f24701202bf080aa68a48a556ef30999f6b13288bc647179899c3c2c6a24fd1779c55d2e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Impossible (0x40044010000801000040000800000000000000, 0x800445229744404002040000000000000000) :=
  checkBlock 7 8 13 0x1175b863cbdc3230b7489231d33370a2ebb3bc24451adca58b99efb0a52367a4be46070d6e832f99859ced337f9330e152a5d0f7782de66cf7db6c4d9194ac95b6d2e25458909649069b2dc648809df3d36d4a0ef35bec4ab256e8b026d4b2f3be7a97998ef27c425627081edf66552a0c0fb095bafc1069b2c92ac9518ef2969a88d6d8a9648bf52cbc212bf418e13bd462c50959c8d8ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Impossible (0x40004010000801000040000800000000000000, 0x840445229744404002040000000000000000) :=
  checkBlock 8 8 14 0xe102de6651cbdc2a52547d848ac4b77494a037a1c5165eb11ed06650a30329bd073397a95c2bb2cc404d2488973e8e13bc59a5d2716e779c2bb0e20bb41d3e0267a67353284b9f46f16e5da1c26d06cf4a877a8c324fb51ce4146832fe53270e14d84ccbd079189941a5c1c28345aed4adb14607146c8cbf5899e0b141a6db60bb99cbdc23ecf336dde192ef0f36497e7d0ef5d82c652970e19499e8321eef6d8972fccf799966a19efb03bd2eff3ee665d825dfe7dccd9edb92809b38a5d625f96e2fd0e64b6cfb0ef4f8bf5b8549f5920714da5cb758bcd2b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Impossible (0x2000004010000811000040000800000000000000, 0x40800445029544404002040000000000000000) :=
  checkBlock 7 7 14 0x1371758bbc26c3dac5a67d83d88751b4dd26784d8779f54a2554733404cf6dc3c11787a8da604d9ae5e95a2c48d366397efb052a0d2e1fd460a58ca0c593a454a545165e7dc05373379831d7e41a6a8d087d1666479012030f3fcfb5286520c8b3ed469b49db71510620db68994613eb128da6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Impossible (0x2000004010000801000040400800000000000000, 0x40800445029554404002040000000000000000) :=
  checkBlock 8 8 17 0xbf69aa53e55034df69f79c54b11761e69b22cd258922a51c2048aed62e12662fd7680966db878bb7b833d7ea9405d61a6a92cc589b6bb19e8b0b334875acd22999a827da6f705faed0669966eb9281a66f4fbcccf2c4339528bb862a36cbf2ec9b009e3f5d9bd524652283080a6cbf8a9eef3529947090f6da2609b8ab84cf5d80bb8bd14cae1475621b6bb0ef5d9d67b9bc8798e759b6fb529c47b89f69a46384899e669ac436e1e8b9e6b38a9193ad0f037bacdb41afd4ae906dc3c63bacd31b667aecde1b636e1e69ccc24edb87a666a0db91bacd39281b725298709acf72fcbb0bb5fb6cd3379562a0bf41bacdb22c20cde1ee6f38aed4ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Impossible (0x2000004010000801000040000800000000000000, 0x40800445029554404002440000000000000000) :=
  checkBlock 8 8 14 0x13d49416297aecde1c2a54b859aa5330f1b633cfe2ccf309991bad5287afc7082ed223f1ec1e7154d9523be4a7d58b4c14a9733db627c91b6e2a7582054622afb106999ee9752b6ccf4d8155029f0f7799d65db3c21d7606541afdd67da95520899b6976782a576830836da265da5d4b0f70828aeb2a92a152f38aa7da74109f5884d5deb10a36988bac576e1043ccd76a58781a7339aa7c5f906cf07da7c74aed060b954ca57ea57585faecd31a6ff3ec2cce20c737ccc8b0a558bed0627c99a94cf5cbce2b19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Impossible (0x4010000801000040000800000000000000, 0x2040800445029544404002040000000000000000) :=
  checkBlock 8 8 15 0x36cb7878db5f8fb3de4a550cf388a37097e2fd6e176713845fadd02950eb9a9c28a870c24598992268aa95b65dc3d2e21f2933c52b84eb7d8cf11367a2ab75f88bbac495d6b7385a74122a2dc28e53157da461153eac5a6176515f70f70894a7c418b75f821d7f235da951733dd71908abecdb34cb1778116b77d9a61f6cf19f092457643db6708d441887c5c8bb85766da94e21eed308bc8d6633db621e5569c544da95d248c43ddebb087c556ed3099a1c6733e1e22687a1d7e4cb6d728d02056ea3898b7040a551574c5c77a1da60fa9504d9df0f52a1c26e1e8ab3db6c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Impossible (0x804010000801000040000010000000000000, 0x445029544404002040800000000000000) :=
  checkBlock 8 8 13 0xdb21eb7079c546191a9436e2a1e67098f151b70f32acc265b64584c95566b9044dc2b330c14b3d3a477c8e66f38a9ee029ccb1589b0cb387a5c599364581ad46997b84599445b6c7d15230a65d6226db093a8cd685889c9d9e10246932b348db6eb9289f079bae463ea6c7989f75a8d4abf1e611532a2d6e3ccdb5186d90179c554a3ccdb5f843a4a52b0c2a44ba2e660ca7f7bbcc455e645536e953826d4ec3152f336c6dc94186977ba94fac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Impossible (0x804010000811000040000000200000000000, 0x445029544404002040810000000000000) :=
  checkBlock 6 7 12 0x30d4654bccdb08b799b6083328b74abccdb51a442fdb6152c31862a50199a6cdb2fde6a5021e7335618a528cbf6dc3c0658982a67a8bccd2ac336ddf0909ccd5860c341a7ca36d8a330de6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Impossible (0x804010000801000040000000200000000000, 0x445029554404002040810000000000000) :=
  checkBlock 8 8 15 0xf30b94f87d589ee22ebb27d4aeb2466182e5165194b33799ef150a7528759f4a71362a54a7789b70c8d0e212bb3ad9e1dea310958accbb6d877a6c2a50e531190cb1348dde176876d9ec70c1ca561c3c38492bac3ad16a54f91529448a12529b66506da462a22d4ae9518531c2875d84899475c94465e7151762edd622c43bacf779a95364541c279a6e2a711220c791b84f345e2a92995660db8785997e2a388bb529bd25038c662a9294a8b5ca34226e15983fd66e1232ef5d9862468327aa0858a6e46173418cccde602edff2d8ab8612266f32ecc37b80874dc8dd277aec1ee2644d9e5ca0ec32ce1e97052c4db6026d06813ea8de6043c54fedb878294faf37ba1210954a7d0b216db0e65d88144e4acf172152cf152a52ccdb3ebcdd6bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Impossible (0x804010000801000040000000000000000000, 0x445029544404002040810200000000000) :=
  checkBlock 8 9 16 0x3ac75a6cb31b6c925cf7089c9cc76d807e832aa12a942c4c89bc9d2d59b6c89b3dd6bf05db6d864083853ef30f779b0e32172f305da05d289b3cc34b8e10657090f6d922bb2460b777cbcf75d9e69b1ee74a261c5b6b9031e5ee136cf391a1eb34687bbcc4d90f5b8425768d27c87adca243d9e79b6d7e16e54bccdb64c542a475a6d6267976153071ecbb618195deb3212b10bb3ce2acf30d2e2169f10975ac4b70878f375ac536858fe21e7f22d6edb5f814e918abcc4db6c152929fdde1231579b0d929504dafc836d9de09b91a35c21d26d841cf51608b27cd73d3a52f33798106e191aecc304dafcc93e98617e5da0d3220c9b70b6e1e0996da268320ec30a9649338cbcdee1529f26c3a6326daecf3074a0de645d7663837bcd368d093b6d064d93e2a49979afdd6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Impossible (0x40004010000801000440000010000000000000, 0x800445029544404002040800000000000000) :=
  checkBlock 7 7 12 0x7b0a763a6da72f04c995f62526569a8c495460fb292657eeb09b1f62a29c4ba6c25cfa133359bc974db4e5e0e28d04dc54fad33254613785b4d015fbcc196526489727a9b79841d36519f42027f4bb0c2469b0659cb0d2e5fca41fd2e1fd7e9987893afdd6db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Impossible (0x40004010000801000040000010000000000000, 0x800445029544404402040800000000000000) :=
  checkBlock 8 7 13 0x192a31e629da6202db5fadc10e9b9783bd32b36d9461299bbccdb5f9f480845add3643d663cc84acca74b82a6672f0a75b8a5bcd86a369885cdc6d9e7015f9944b9920bf5bb6d9e19e42d015bafdd61d2c921c21dd6b769851b6cfb1f6132b71670b146cf5fbac146c3779d216eeb3bcc380a16d332c940b793b4dd20db5b9f4a72cc324b769ba65616edb0c9539645996e519d27d4d833d2e69cbc5ba1c24ac3699f6a30b77d92e14e9f978a74385b93efb1356196ed351bcc34d4e598b738b844b879adda60d38ba7c22e79d3d1ab759ba44251e08f46944f327df621e9b19e79bed6e266e11e63cd1a3e9869759b6ccb15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Impossible (0x4010000801000040000010000000000000, 0x40800445029544404002040800000000000000) :=
  checkBlock 8 8 15 0x9b6da94a72ccc31365989cb6d870f045aa5320cf51a46eb92afc28c99accbf1dea74f83cd4ef744ca36182fdee75c95394546191599bcd4ad3123136db24618733708619f5b6970c34db4e2a21e07f87b0d334d9ee973ac136db878a375afc5487b93dd2d352d04598b31b68b14659a64ca059bbccad3054a3cca5c834d52652ccb95fbae4a2cc1666b37ae49b1f636d360d34f9b66f22c3a5c31759952658a8e913ea336c3ccca0e93dcde8131ce29b0654d946bf1a61ad165fae54a8d09b216a574814adb3a66739878a31e6a72fcc31e67d0e9699b629d864ade6a57b836cfe6999422e9f74a941fc8a40421e028f3289ebcc79b6d4a9b2a41467f3288b2a43fb1e66102d314a9b74a9e2ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Impossible (0x4010000801000440000000000000000000, 0x800445029544404002040810000000000000) :=
  checkBlock 8 8 15 0x4b97e870976d863a6e5ee130c1766db866691986ff45cfb1b61b6c74b94627a8b4d9015f8a90912e9b68b1f6972fc234ca4d97ea341bcc45e664cdf60c3419c409761a67353896e5fca42dcfa99a1c28cbbabb85b70f08b5b9865183fcdd364ec9dc553941843a8c09ea3454a932a0c1c4de9b97817d0e7d22e831fd7e1530b1193e936f32e479879984918c83ce7b33162710bbb4c64ca07d4598457633152eca94dcbdc2d309f2feae10ea72fd256989f2fde61b70f2fd76eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Impossible (0x4010000801000044000000000000000000, 0x800445029544404402040810000000000000) :=
  checkBlock 8 9 13 0x4d869c1c9b28b0c698699bcb230c79b4ca2b71b61cda654b240f6d35b96643c3250ed31e6eb4d8d31e6eb5fac42e86f2c5361469b6485bbcd7e1b6a31b6b31f6c30c377843994bf6dc546d9625baee1e16ebf0bf4f9cc5896ebb75880cd42eba428d8664bbc1c53e16562649cc77aeda6910b769a0e2ec34d52b727cc32eae43ed865b8bf495d66487f0e25fa0f2921c21ccaef17eb76d858aa40baa93793e58ccceb03eb250e4f822d0ec95b80e29ba3a46973ad633f0fb5b9de0b132936fb38ca5e709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Impossible (0x44010000801000040000000000000000000, 0x800445029544404406040810000000000000) :=
  checkBlock 8 9 14 0x1729f30cb71222dcfaf336c1766d9e651439863a4749c47d69b842fd3e2fd6e6188cba5c2849743cd22c9051a6d6e1b61c56e8b27c22ce2b34882ccde7170845a1ce936d728d02ccc2d37084dba458965221466d9ec146e16997e870b369869a1d7eb708cb1da631cd35fac4fa451d230cb717edb1b65943836e1e5721d6219efb0b33d91a1753e1524d9c562f31e621dde4f96246b6e1217e2fd3e1d2bf5b97436d06175f6b1079acd6e4f9b610f59adc9f36dd28d4882c4714ba1edb2ec4f666638ff598a95d93d6d93d69cbc18e838c861c652e246b12dda6f30d38783eb4de60b787d96661e62dda7518bba5c265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Impossible (0x4010000801000040000000000000000000, 0x840445029544404406040810000000000000) :=
  checkBlock 8 8 14 0x77b4d0e911660cf5f9b66f5b946186d325d0e17edb3ad627d0bb748972edb6162db162749526daecc3708e133c2c5c277cbd0712e5497e46870a5c8d58bce1205f9f5625bd2cbb75843a9c30de6b722e61ac470aa416271709d2bb69836e1e870bf75ac430da62e96246a44162db3ace211aa32ecb143859a5cbf798779e69723427de66dafd9f092460bb41b6d2f879e62332f69b866a651337f8fb5b92f3edde152488e980bbda61f6699b6450e95b972678b96da35d725 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Impossible (0x40010100801000840000000000000000000, 0x4445029544404000000000000000000000) :=
  checkBlock 8 8 14 0xa32ccbb0ea0eac74f87d5bb4c9716ea1073964ea0eaa139da65bb2418e9f2dcbb6992e2a448d0f85976b7508284fef328c4de1621cf34583aa867ad36494c152877096e07b81cfca564a6c39d021bc7b2059e22cbb0bb73a06d309159a856e11640984cf14291648192d387cb4458714f993030cf3882054645b3cfa64976e7192a13a82c8713a902063b4c5a4d70a7d0a12ef309f3cc87b4c972c837b4d02850d39bc0c117337982051641ceda6164715db9d4b19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Impossible (0xc0010100811000040000000000000000000, 0x4445029544404800000000000000000000) :=
  checkBlock 6 7 12 0x4ac5196e146a52dd370304b656b74a829517014dbcc22d46037cacb6b7256a322d2a202f343d36d30a12fd1a2842de3a52a2da607f5f96e9316ed385cdc1fc8b7993609387a8da6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Impossible (0xc0010100801000140000000000000000000, 0x4445029554404800000000000000000000) :=
  checkBlock 7 8 12 0x28c22e1e1e68b48946b302ac3d661fda65fa4c28cf64fc8f43d360b995a8c4a6469b79895bcd0f6983ce56931e6a30ba07f79cad263db4d2a10b5c92b8ea4d521267f0ca7b0f61367b489a65d21e14cf326d220ee51914fe690738581bcb64d8794b6990f3ce5a2fd0f81a3566b721ecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Impossible (0xc0010100801000040400000000000000000, 0x4445029554404900000000000000000000) :=
  checkBlock 8 7 14 0x1fc4285b97e812a5270f1226381954a9f0ca8f518339dc9128cc74d823d26b711ea316e2dd1e949c24a54a9b8784fa8dce1228b1cc4db1c4d916a35fc0c1ed8e09b94cb5de18f035f89101be56772685cc8e5a1164d81ade1e4bc0b645916969102f9265b3dc3c5fa8dceb30b9173039e8c79684dc0cc75f8a312b48accbf73bcc51870b1c39d4a9f328ee03dc3cde7710345a94a331d362170f0715896e52a4c775f840e52554741be06e10349de9281adc9f0ef4bca399b9d66038c3e9281adc0d26563b8572d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Impossible (0xc0010100801000040000000000000000000, 0x4445029554404900400000000000000000) :=
  checkBlock 7 7 13 0x4da9426e858fd6e28c9b52afc2797e16f0b8789f63b4c1fc9128d3e07f41a7c3be7a20da681a8d4a67b9c26eb181848bcc4f5e6a30b154848ac49f28dc228ddeb373851b9cb704fb1d5224c8b26d6e5cc0c63bcd7e2564d854cdc51ae526e105b6388713741b846951a7c0c73ec9449cdc39e6f2b2d859994951f42ccca3eb1cf61fd294dac4819e61730f95adda72d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Impossible (0x4040010100881000040000000000000000000, 0x84445029544404800000000000000000000) :=
  checkBlock 6 6 11 0x24e56c9276e72845488f6497f0b216226930499bd223dceaa18c81066f99bbdce96aec12f0b6497edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Impossible (0x4040010100801000040080000000000000000, 0x844450295c4404800000000000000000000) :=
  checkBlock 8 8 15 0x42c25e072d1034d9763be5a4ac63a6cb911e40d723b98e4db6d1a28d4323045a34b71764591a914842349b47b1e06bf25610650a8e26778bb12e5fa4ca1858911365d8835185fa4d8e176bf23522b109b5f93e46929918974f48d2fe16a511640ade07190d22067d0bf2aa349313e1f52642a07194b562116932345cc0d4a1430b40d6ed313b6996e9185193f3b22e320a39fa6e69cecdb48d1331e06c91b640d464cc22d7e1033b51c0c40d7ebb8c82473351b6dde13e5d947230a345851a94fb1340da6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Impossible (0x4040010100801000040000400000000000000, 0x844450295c4404800080000000000000000) :=
  checkBlock 8 7 13 0x91122b136c27d5227da612351b4dde525cf2d166116b3488b316691328b331c459a439d66913885fc2c37acc8b1039e8c75fb6cd35ca34378b334d265da844a49ec2e064280aa83388a32c9dc8b4984a60642c8c1226f81c2d62226b30a35fa441ded3478d324c0cb3d9bc0d06a54f827e774522c2fd2629a5951c0ca289f5894d51b4ca282fe073b3791648acc4adde246819be52bb73c6420c85a94952852e0c750a4c19562db5f8a112389a4cdb14530b9d46c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Impossible (0x14040010100801000040000000000000000000, 0x844450295c4404800080400000000000000) :=
  checkBlock 8 8 13 0x13ebf34c1f562122b15bb9c14a830915893f0b1575889f52bdd262dc4ed8e102bf48ac424cb62fd229993b2dd46a58189597681091599466985fa4576b173c6427da61237bacc63b4cee167190de166555894af712225d664fc2d261bc8f0bf408ca9112628d0245a948c97e276b322d2214a711954663a7c17e9f51a660a5389025322d22b781816693379541bd169173a3469848acca3468d30de8d0fe0de4d954b92451ab32556ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Impossible (0x4040010100801000040000000000000000000, 0x100844450295c4404800080400000000000000) :=
  checkBlock 8 8 14 0x44c89a7cef05fa4d630b19269859a84bf85a3e77a06b71378189b64b6c11ee76da1608d2e5270b59895bdce74cd0b69848cde066f06d9a6216a1498d2455b9020db739a665103419ce69c65627d04d9a6b181881a6c2ccf62cdce63ac42060642ce769a7e3217e9b0bf51a7c738712153eb3103519a648d0b36d673713e59ae46d97258b1d1a17ec71fc106a54fb4c6da6c39c9f2d8d2a3648498d34fc64a113e34d930b029646a32ee3214a7d69b9cf7052a7c2051aa381873c0d662fc58acc14a8329a7da625b036dcdc2353e6dae45889f899926d84fb4d190b94f88f6dafcc981b1c7f3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Impossible (0x200040010100801000040200000000000000000, 0x4084445029544404800000000000000000000) :=
  checkBlock 8 7 14 0x2e5c26da1cb787d343be5e0e15d946cf36c4a8349adc29bade9ae70bb979ce1dee743db6152f32ed9e0b970952971464bde6d34983bca44a5dee11293861ed35bcb43e889accd3498ef0ee205ce49aed0b28d9e0b377b84f30fa439e6d35b85da0c0d32ea0de64399428d06699ce7d10b77a6f3d52c64204a533d461b70f23e28e1e81adcd30d334a95360933acbca30718eadc6986f73926e1599030195c2c72ddb6819670f0935b889cedc279b4d728d166232699dd261464bbccbb0b979a1e4ba4d9ea12061b69b43824e8a7f79a3a1033967840d36652556e0e741b4c9b080bcd36479954ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Impossible (0x40010100801000040200000000000000000, 0x204084445029544404800000000000000000000) :=
  checkBlock 8 9 15 0x1ced31430b16e27c6dafd199ba169dc0c08d5bb9cd332903284e78cc4c7382967650b4c285a6e7143198982dcfa50b4e160db9bca51913b9ba3f211425c96e910469365747e7e4fa8e0687103699ce898419cf131cf0325f0b8cb84193272ecbf85b3c599295092131c7f24d030b94694b3d698b706552a0ca16493b25f1313b939471f25e25f2789a3e777391f0a1328b726a2673873d16532742c94873a0c529cf2109359a464e295a663cbe32f310fa190f4983ab9d6617e50aec2ed0a7316eb310f468b75f94264a4e164bc136a5384e79d8409bd6f0f0a5329921770f4297e2dd2650c2da62ecbf087a6d4a870bf2e4d69f1194991a648a92ed0e4adc22ccbf14b379db9c294ea0b987d7d499588ca4ca5326430b81863bbc49a842de02c904ac9cef5b93e095379df2759b9c8e89363a163fb4de74f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Impossible (0x200040010100801000040004000000000000000, 0x4084445029544404800200000000000000000) :=
  checkBlock 7 7 14 0x28d4a5bb9c1629b34cdb2de1e0876da8c39877699c279946b773d34136b191867aa52e2a44a5b6b70f336ceea37382569326d627392b5bc3c12b2bacbccef69cb41dea54b94628c9b081a953621f0339d468114aa9047a4cf358b1d0627687a4c162939d883799df2d0779db9da71901d54685a54a9678518a34d9a614649cad2a549156ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Impossible (0x200040010100801000040000080000000000000, 0x4084445029544404800204000000000000000) :=
  checkBlock 8 8 15 0xcf93a76e7042e06b1176cf36cb7878b71c2bb40cf336cb31673773d342e57659936678cf2ec93136b12e426cb332b852e252e10b34acd6b70775bbccef69869384256b2654a52b1b669a527773cb44a5664d92d699ce11f4d9a69739c39d62b377834d62c70a5818ee9b032ca56273acc4b61e4a6067396616640b8458b3d0b77aed071905cbcd0b49824d52c70e6b7079c8d6e24d8eb96d854ae40e754a3e56b70b135b1da62068108f818ef699dc36e1e81adc32a953623a329543ab6c4a65a81adc25d2626e4d819dee10efab82dc8c9736e5e34d6ee759a340773aaed2609b4bbcc4d85ca4d5277aed9e0eebb1294692ab340cf35ba8479863b6c63b4c2024aa4e1e81a6d62508950814ab4d6ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Impossible (0x200040010100801000040000000000000000000, 0x4084445029544404800204080000000000000) :=
  checkBlock 8 8 15 0x24dc3030935b84996f0f59834bbc6538546e70ef6788ea6c4db85625c870b9c70a4d669709b1234d966b113b3ba5693256b787929799ded311f39dde4ec95b9c97a2851b3c32ac4aa19e8311363ac4b70ef58926b370c6428d8e5486506558b1c36e3aa9478639953609b6991342d2e63cbc1265f739b624d6f0f0e16d8977396eef59a3424d665189b1e6930eaa36788d09b599cc24d36770699372b3b92a875ba8431d1e10343e7667d253640cdb04da1ce7509b70f049b1da66da3cf309b6db3d460d64d9dd6ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Impossible (0x40010100801000040000000000000000000, 0x204084445029544404800200000000000000000) :=
  checkBlock 6 9 11 0x11928450a4c5894a07158afca1499cf031261fd6e638b7738252f74d9c4b931d7ef309b5882e606a95296e21eb721e5a3cd4243c91adce716ea1296921ac9cbcce70f35ba863ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Impossible (0x40010002801900040000000000000000000, 0x4445129544404000000000000000000000) :=
  checkBlock 8 8 14 0x18f0b43cfb1cc7f90901f552872d87d52d04424ca8d899e71f12731c2ed4a46d062644e1e799dc04968251308eaa943854c24195528b08321cd6c7244929d53e50c484e2639291d430a1c8f0874fb1d53253ed4a19e27d22909cd6e0bb2491757039d5cf384916911f6c746c0c3fe4a24e737d87da4a718183091c7310618e4740e16398733f944712163f8e2a5a0840d8f252163fbec10e7d1d64a4a5f6a5969253ec6b0e21ac713a8716791c1d4d63783aa2c6f63a7c819f6799cd1a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Impossible (0x40010002801100040000000000000000000, 0x4445129544c04000000000000000000000) :=
  checkBlock 8 8 15 0x438bb52994968529c3418983dcea0eb1f7096ccac31dc21e060ee075b09ae063f96c734f9661d47bbcc79adc3bcfeb323c7bb1c214ca3ba3ebb378f70bb3a90e63c4cf3494439455d9e72b848b3023d26a99e8ca2ed66919c33302167a5312f9da3e659986570a2e1e8d2060cf1fc8e518a54fa4d03a0847526cf07140d269f4688d04fd1661a7c27ddea3a1cb485584252832668b0a99fc953e87822e869f67c0cca05b93e7f93a1f2d25a65014cd69f24cfe87a3656fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Impossible (0x40010010a01100040000000000000000000, 0x444512b544404000000000000000000000) :=
  checkBlock 6 7 11 0xa34b50f21f0325b3311a96a071d05bcf6071318625eb721cacb0c2965f0b29eff968519d421ca387a1679a2c2a8a321ca24288b3cc7152b1d26031dfe4f5296e43cc743d0e0719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Impossible (0x40010010801100040000000000000000000, 0x444512b744404000000000000000000000) :=
  checkBlock 8 8 13 0xcf0cf21ccabb18ec30c342926818ef130711553e3d824caa6118644cbb43994851c89316c539c4a3061a7cb60d69f49b1c8b2880f33ea2cb649924775287b9bc215865199e8b13b898938591f24de6146610d651a2c9381a7c24dee5190324e265dacceb19031de6f7498c75991f2cc418a943ccd7621ebb8b85da1d131768193e12f7f944d60ea9f0cabb43c65168d0f39184b51703166f3041c3d2a7bb0c10f0f45aecca09545c0c1ecd6bb3ccee1948f98f3d1dc22d7631c3d90e6561c3e2627c96aecf377822d270b44c23e6521642bb097ced1fa094ef30f78f92642b0c27d6614a9f13e9379829526c70499854a42844ca52496c8532a2d0f33028a2d3e61889a7d0e428289552627c8b52a0e3297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Impossible (0x40010800801100040000000000000000000, 0x444513b544404000000000000000000000) :=
  checkBlock 8 7 14 0xc3328619d5466796c1338cc84de8508c9ede65d899bccb34f90e25421e32f3226bb67a5c05296e6b21e328b79889a94f75d81d666849e66b3dd668d01ed0e8528e5a08f379fe4a83dc8d2b10a9508b34a7aa3a1cb586d312a22e4a9f67b032c4c8a875181f67b4bbcc3ee26bb679210f3459a6870f348a421bc7399a540ea43964e6a312b11634d4643cd52dac82dd2aa315e5207b4a9468b1d44d4725b887a56522471f89a1c85b082ee670f0a321e6ad38099419f213dc9e519e618e6511363bcd0e0ff519ec5b93379a1ca2122b321ca33ac6586a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Impossible (0x40010000801100040000000000000000000, 0x444593b544404000000000000000000000) :=
  checkBlock 8 8 14 0x53a5c14ea38fadc498959ace20ca6b54909097379ad1321d1a9f13b8f901818919f51750427e129709f3892b85bdc42626c7498256771f526b729546bf11a818bf17ea128d035b90310ea128d860dec380b4c196422dd0a4a9465f82269f299aca314669afd26037b0ccf32a5428d6ebf50bec22d2e4181ec8330c8e060831a9acbf2452608b41c7c4197e9340cea16631c971eebf499bc40e6a0c7978d5268b468bf1465fa4c870d34595251043ccd1f45a068d5b824cfa999dc29e6a9f02366648d2d0e8b6783dc9a971a70302a59f2943946a12140f730a150610ea9509a6756186997f03035a5ec76997e6108d25d033597e51d7c13e934b91a6981853e97126d3438d351ccc1468b0bf54917030754fa4c92206bf1f69f29c7738a0d4b19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Impossible (0x40110002811000040000000000000000000, 0x4445129544504000000000000000000000) :=
  checkBlock 7 8 15 0x24ce720d46752c88539cca8f21e7d89351a543ed621d49a99495519dc58afc0c213d1ea33297e58a34438919a434c7c34c0cca30d2a3ec3ed2a9340d6220c7f1865d3ed231fe40e4a8707f47e66f352a6c20c41afcc39d9e60a53f90b3b14af34d8c707f9da069b2fc83106c30a55f9d423f3340d365fbccca186e74752aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Impossible (0x40110002801000040400000000000000000, 0x4445129554504000000000000000000000) :=
  checkBlock 7 9 13 0x37a0c87acc59a6cbb0819864a40df6bf035afc48a6c855b94448e6617e4da94b77dbcc13e872a94a1e66f4d814a8787a6c5bafd160de30a1c8182dca329a3e46739a4a59286913642adcbf0732aac4489d4a524696bcdf66509b5983baccb725cbb26cde26c379a4bf2964a16f0f39c49576bf45852a0c772dc244ca52a6c2dd228eafdf671 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Impossible (0x40110002801000040000000000000000000, 0x4445129554504000400000000000000000) :=
  checkBlock 8 8 16 0x146fb1f6bf091b0d6e0589bdf68f4d8fb5fc0c14a9b1e6a981a760a547c0c11e9b819358fb0e1e1a5f616e91063a9431d4aa92de07253ed7e02475b3ea8e660759eac48fa8c876197e7f11e07f58c3c8b6192e106515d824a871d6667d09f3a90e8b13d48cfa1fd1ec33ed46ef1863494a3e825cfa41b0cbf3aaa408f999bc9eb0ca327d622e834cf49189ed3586399467d2fca2b77399441827df6a32edde294528fa971e6fb5484fd8efb43c4be6eef0ca186753e86503aa5d867d20d4aa910373ade7a0f38e97439d46751f6b12947f89714659bfc52b1cea799fc3cca69fee7294835192e5dbbcb73b93b10f5b94650d373fc93296764f5e6fb087549623fc2c8c287266f352a5d363fd031fe81c94295524d96e79bed7f2d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Impossible (0x40110080801800040000000000000000000, 0x444512b544504000000000000000000000) :=
  checkBlock 7 7 13 0x11aa302ecdf3b8c96f031032d8a35dc5c11a75518c923c2a63b2128c8c91a912de068b11d16f03478a107f50b249f206b724d1624d767985507527f193b92a4764e9303ccba3a9c6329f13e09f389d632a511d4fa3479add46fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Impossible (0x40110080801000040000800000000000000, 0x444512b544d04000000000000000000000) :=
  checkBlock 8 7 14 0x22cba7599827e77192de068b8b113d8ba9449e2ec92ddf6a30ba28d3e2362e5bacc4796e10f390c934a2c7d51b4c1f54628c694f9761a67d08b3ebcd6e1335b92ef305b9f5e61e6ef7da8c3ed338baed4a0a33e94a75146f307d294eafb10ebb8c85892479a94690b3294ba589c51b6104ed06439be1e43d270589bd06ef28e2e14264cd4b74641d4c2b308751a2e2614f10e5891b3999c3c5888745c4c598b33d9921f54717698146838ca7c49852c9c52bbd47177d877a9429f27459a6b725c49d061acfb99a7c2cc7dc8477a8cb193a271909759a344bd4616e8b4ab25e7450a199828e6a5bccd66146c92c4b7166518fa2c491a8e4a75099c4d46876989713e2471992a8df6ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Impossible (0x140110080801000040000000000000000000, 0x444512b544d04000000800000000000000) :=
  checkBlock 8 7 16 0x28ca711a1871340ceab30d3206c32d844e66a30d392a0c8194569a9d3e146a1037954ea28ce246a7c34cfa38ac44192e2c552c359cec2a6765183dceda60499acfa1654b3d0eaa38193b14e9f43cff0fa30e76146d340e6f4d8985289dc9e42899468329ca10be7d7993313e529d48714a4ed4607d549d4b72962643b0c4f850cd62643a661465bb0cfad30a348891294ea27c6b12290947379dc0c0a59996d86186a927ca54196e50848a7cc92954ef332a2c29d166194d023e27475b89151a2c2c67612303a6a7ca21473348c0baa553a2c528a590a26588590b2832c5469f2a4ea09eced1628dde4fccc0a345cf513a393f2748de6fb0fb0a6a464297a2ca216653bfe761950ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Impossible (0x40110080801000040020004000000000000, 0x10444512b544d04000000800000000000000) :=
  checkBlock 7 8 12 0x1528d30c549f4b108bbbcb21631754a9434d7628d3e488bb5881f6ef5d987171338bbcd4a1228b1529f4687f0a999a4efb0fe14a8b93b0c4593e7da8c29e261472779a4ad364d142a83dbed4a1fca9192d3538ef0a5459632715258b4d861a6c919255116911f44f89145a954737 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Impossible (0x40110080801000040000004000000000000, 0x10444512b544d04000020800000000000000) :=
  checkBlock 8 8 15 0x113908fe30d426914a5b9fe9103cd6f213494aa9079b0ca348a54206b77d8254feb729de640d761845d96e8b1627d1e689a9da60fe8b12745c4c47ac4871170ff27a2893975229561d7c14ed32ecd6146c94a83fb0cbb5483cda6c91a6bb1a6818a71f5e6b708d2dcd24894aa3139899134790e5181a546d32a5424ab0d16570fa23d4a438b74a81d4c248a553e0a34391e5b053b24b74a9ada602456252d2d1e6b0a309e9668a489adde9da06950ef3faa58621458a548d21ca95d861aec2456e978c979a9c1fd86069479456e5d83cd3eef34c3f8fb79add4e6b14e5d91a69a1c528d22949f478e21e6b721d4e0fac323542a30f35b8ea4383ce4ec348a551733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Impossible (0x40110080801000040000000000000000000, 0x10444512b544d04000000804000000000000) :=
  checkBlock 6 7 10 0x69896bbd4e592a40c28d26acc1a65bacc52aa65a7d069a47719684fa2ed3047b4ca39da9c34d1e3fa1e3ce2ec364a542dcd330cf630d76186fb11abb5485b9a67b2ed66a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Impossible (0x40110800801000040000000000000000000, 0x44451ab544504000000000000000000000) :=
  checkBlock 7 7 13 0x4fbecd31f6699628d099bfdf60a5a3c9c5296efb7993334d230b726a3692850c387899826a6d67234692324e99bccbb8cc7c69946599e63ed222ecf3095a6bed6e2473d0f39ebeca30a334b4d8613d7d9d4918539f6c74b91a41bcd4b2d14626df607751ccd7679811e75399163da5411669998f6a321c1f74d3dca23ec8f3a9e643c643ce4e1ed467b8a343a6d86a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Impossible (0x40110000801000040000000000000000000, 0x44459ab544504000000000000000000000) :=
  checkBlock 8 9 18 0xb74a946c307f9e847d17334da5c28d1612e8b538554a89704f4baa54592a6f08b8f9fc142a92566651cb536c914696a063fb4c468a9116a728d924f8b70a54d93e53ced0a53d3d051cee7a8ec9e5a05199516c9254c350bec7d869a2c93bed6e22d9229d3e09ea2e663fa6ca329c9f52c64bf0a5cce46458b77d97e29426e668d045a7cb14192e1ef3552c64bf8f84cd1b2334e076105896f278c99223afb2fcc94988b22651becbf1f609f3b926fb9398699c6445852a6c12b333ed364bd465f9dcba30deec99dd141169f12ea58c8a96482c50719324bf498939bc28df630cfb1a68b34b25422c4a50a73d82a506b17dc8cbf07d22e9e53cbc2c435b0e9620c9eb4c7f45869cf425ceeb17dc9e5a054ccd92619bc135069f2fe06c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Impossible (0x140010010801000040004000000000000000, 0x4545129544504000000000000000000000) :=
  checkBlock 8 7 14 0x7179a94b304598ef31163bd368752967331e64ed4604b9254ec324c99a8d0226607f43ccde6a703be66f335adc44cc33ccb60ff133be66a34584bcf335c849106b90a27034cc49ac41ed6ea359b9c4081c58ea52de8206b639172f08545a1cb753844d62c7204b76189310b968b32268b7398f2f0b74598e11695b9cc753bce66d31030d373a06a709e926069b5284ed9f0329d46026c965b24a94c345962485133dc1d4d6930259265f308e2b15981450a44d66c321ca32264ce0650c8f3cd2642ac58e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Impossible (0x140010010801000040000100000000000000, 0x4545129544504000004000000000000000) :=
  checkBlock 7 7 12 0x519629b075519e649a7c2c506c703a89649a7d0646acc42a3e73834d3ea52ec5dace42106a57b921242b331c4d9666b14a083738ee6559936b1999bc418b742846aecb703be66e75b974ca8b03aa7cca42881a054a20481b3c854b851cb427d8f0369859adc48d76699672109f69967130b397984cf28dcea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Impossible (0x140010010801000040000000000000000000, 0x4545129544504000004100000000000000) :=
  checkBlock 8 8 15 0x73acc0924f5d835a7d6663a0c2c5760deb14f98e058aecde12ef3779dd362dc234c26b06741819cde4f9ce8330922b159ccc16ee71e64cdce81ace261ceb311a2dd6643ccdde037b9c48bcd668d27c8f8d33cdce818e748a95068b06b4798e4f9621bc47ac49f418162838fa068996c49e2620d62e759b0c4198610f0f6987bb0cb33ce3e21c699d420d3e63a9443b3e0612144d4a8b30c8727c0ba874593e1ec40de68fa268b2ed4b3d08745b3dce39c1bdce9f33cc3288739d48513e528f6419ac418838190af70d32d81d5a65b21516873088729461b9d22a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Impossible (0x140010080801000140000000000000000000, 0x4545139544504000000000000000000000) :=
  checkBlock 7 8 12 0x1fc30cead333d0f12b61a1c49df65dafc19243459662268b30e6a07f45a1c64986752ca8c2ccde34c6f09321d52c3958a35d824d865faa47f2ec13f4ccea79a4ceea37d95424d7e4389328ca254817f2b1ecee932a4c33a9f451879b0ca359828cea679e6777d82fcde772cd7644cfb3cc1ed920eea3146bf4991328c97946bf46d1c21d465d8bb28d9eef06f778ca43b0d1691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Impossible (0x140010080801000040004000000000000000, 0x4545139544504100000000000000000000) :=
  checkBlock 8 7 14 0x40c2dda6618619d56667c4c0839fc0cd348e6aa30a95397e3cc3f838c9563235181ed2e812a4a769847d4655040a1ca5ab90379aa5860753595444e066990f10f2daa497b4d061a67751ac5673b0b1205660feb121d86122b12dc5164ad30b75f89324562b31025987f5890ec3a48899e6874841527f61929599a679ac6672b0f353883619665b81fc8ec308139ade2624c18669924ea1a74f79a944a4f34094ab7358a906996d4aa724cc343869c3cff16f0303bbbccf93bcc4958624c32a1d29898b78191d460a349c4c16e8195c0d7e8b081a9d861e68b40d6e116a7077ccd16b735840d26b72957e2fc4997e5b9fc24d1e5b88f2dd2303588b105fa2d263d96e58944164ef1ee461fc774982cbbd8623c919dd62750ee4cc73133a2c8dde5fbcd46fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Impossible (0x140010080801000040000100000000000000, 0x4545139544504100004000000000000000) :=
  checkBlock 8 7 15 0x10659ccc20cbb5f9bc27e7667a2ca72824eccf7d827cb7359622d9284693ea32c451accbf798469acb1428ca29c24d167d94f1348422d46799f648d76bf0deb11662cca727cd3899760deb358849aed7e5f3ad1420c49acccf9089dc0c1d526bb5f840d6617e49acd7669c9562106a911ea32ec51848ceaa33cd26bf7d8c2550bf5d85d9bc3cd465dafdf6598599d43cd6e4f8a32cd1a6513e083ab976523ed9e06f92927493aafd1605199e8b329754e911a611ed32fcde7d94e34c23da65f9bc205465f858a7c41a8c13e5b51926bf92beca73a812193a7e8afb25aa72fde6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Impossible (0x140010080801000040000000000000000000, 0x4545139544504100004100000000000000) :=
  checkBlock 8 8 13 0x8d123779a67508b5396669bcc0fef330cbb53a1c18683548c327ad33cd4e21e75186f359c4c16e4b21889a2cc39a83ed3e831dcc32c82669f7d94e45a0cb379a8c13efb6491a23576325521867da8ca94783cd0ab15995410eb16187fbbd4605745962a3046a2ca2bb41843a2c1e6c92dd1640e26fb2ec21cb745a8d4e03ce5f2d469868b29d669114661861a464fbbcd33a892a8d0e10ebb3cc0ef33a8de6fb2a434e5a2769f0ef4f8ce3fa8de68b176226f345952c3418bb0b6175e6438f321cc22c9228b05bbcd16818873cc6169a7d4ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Impossible (0x140010800801000040000000000000000000, 0x45451b9544504000000000000000000000) :=
  checkBlock 8 7 14 0x2dc518a35b8f317651b3c51b0cb732a443cd0e10e6f3fd8628d6e7d1335d9869181168d5196de71f16e09141bccbb52879cce3e0b13a99f45089aed9e51a442dd760419d547257d847d373379a94e213379a941d4f33599e58beca31fed33e9dc4381458658a0c293255896e71a2896a0cd312335bcd4a0b7288d643b0c1ed2e09b69a1cb2548e2a516e0deb3418b369ac4fa850bb898ba438911f4468f6b3518174a242dee799bc23e5f51879985667b0c73096e12b399941ee4a910b7289f5468705391f131b946166549ee8321ca32a8873e92275618b7266bb3ec5dc4c4883fccd0ef303dc8576439137bb0c3ccc34384a5e65d45a8d9ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Impossible (0x140010000801000040000000000000000000, 0x45459b9544504000000000000000000000) :=
  checkBlock 8 9 15 0x44d1ab30a9a385d4283ed46c9234aa58845a8c31df6b148847d860be4b0b224a7d165b06f4584bac4a37d9dd0352a0c13e592e864c0d2223e08381924914f934c752a9c418a7679665b97e588cf2c45b9628508d1bcbf2b8b32c50693a28126cf20d526f2c40a39dc9d3e0c73bced62fb2a8538c75fbec8313e1f6bf5b9668d4884bcbc6506b4fa0c3f8519fc1a63fc9d269f41a5afb2fc18e6b42a06a7529c4619f61a6b12ccbf2b85faa4206bf34d02b70c75fac4819f640cc799a94e22473b89830cde4cd2e8540c10ea542b4d4e10f2d47c206a340b3c9318e07f639672949a3e8190a24e26b108b8f90a49a06a5419f454828d0689b1d920f759a0d1361861bdc870a34594430d52599d4fa053a525d67a8c1f47f5bacc77051afca764b1d22a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Impossible (0x4040010080801000140000000000000000000, 0x104545129544504000000000000000000000) :=
  checkBlock 7 7 13 0x5993ca31a62dcd33d9762ccb740c30cea49b4c3daee56950c3235162cc6191a8b2b845b4d0e2ec3488d30c967f833c728d64a2c5bacd4644d0308b2eca37783da8d3369b0c28da6c90ef3d8aa48add2a650d35b8c92de420754996ebb3252a4383aa4c4588b64b4cef252b7519dc0fea340d1628c8b59851b245186f59a3422e26051519cdf6939389307751bed6ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Impossible (0x40010080801000140000000000000000000, 0x4104545129544504000000000000000000000) :=
  checkBlock 8 8 17 0x1168702ed9f35389295ba3a3f81fca27d0e713a6a5422d2634d6e05d38aecd34a90e1d43ac4cfb34c1fadc871133ee72c9519dc11a0e69549c9cb77d846a456622c93245761f6c921244c154ee0a2733fbee4e9303f9452ab723546bf1f60e645becb39392717efb2dd7614e22e272f69822e3e67c4c1dd2632447cdec319e2a986935492f698935ba5666019e77339752643867a2d9261aa47991ed3069618850fa952eca22cc9579ade424cd23121348a94389e1a67d4a84ad268b2b12b1f66625d1625d4e21c7b0a94b96e479164399587138784792aa9126bf2dc5b97ef308753b4cfe2dc234b729e66bb16ec30552dd2a53bcc699662cc5b9dcc33d8690c343b4c51cca8d45c4c1dd7e12a733f83a9cd926187705d4aafd6e46bed473d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Impossible (0x40010000801000140000000000000000000, 0x1045451a9544504000000000000000000000) :=
  checkBlock 8 11 14 0x2e8c36997c69a9c2fd6eb30a30bf84b24fe0f6c369821cbb2b1a651bed6e9523e0d35b97c424c395a567e0eecf23a8fade27610de2128d0d35197efb64b1c1f713174955d966091c4cfb228ba77095329361226921cef255185bccc92aed133cc12e5d9de26272774abed9e0691d5468996448dee1393e91e871ed469b08b1ed2a438b751822e264f16e67a1c9b88b2ed9e919a67da541ec45a1c7512b43917331c96ea33284fdf648dee4f16e8701951669438f6a34dc9586ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Impossible (0x4040010002801000044000000000000000000, 0x104545129544504100000000000000000000) :=
  checkBlock 8 7 13 0x2c49d90e85109859370316613f3fa6dff2d0ca1626542a06498650eaa310394adcee1444a4feb12dca34dbec399134f92625d665d87719430a129f518958ef2d02ccceb12a92d07b519458643995de0cab125a514ca510ca28ca56ee70cf4b9165d8b31038faa481adcbb2d89dd045bb9e8a47c7724ce70932cc8e39c9cfebf12e194bf85849d153624c4dbfce73ecfe8481ddf67f9fc3ba6d4610a551f610a9b7fc2552c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Impossible (0x4040010000801000044000000000000000000, 0x10454512b544504100000000000000000000) :=
  checkBlock 8 8 15 0x33df66995509429941dd462eca3618655b8489dd9e1fecf4b83fcfac369cb45f89707e1cd17479fd860bf4993f41324212774f99224d095fbec6481d5927f32b0d4609195c5d135988124c999f6715d830cbb999f695cb40517da7d46245665d8b32eca321c2c9d58611ec3166bb20cfb58995de30ca32ec2fd26192938189fa564f12b999fc48a2d865343d994408fe45afd46510fe40e83295b829cb33d0b2a08731bc30d62539d485059a4cac77195934505b9de822c2c31333790eb13289f30ca4adca3649540b67b5b946439260b2c33a92d5885bcb656162613b9f5a6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Impossible (0x4000040010000811000044000000000000000000, 0x4104545129544504100000000000000000000) :=
  checkBlock 7 8 13 0x16e8b29c850c34ce5b09032b0d6e910b7429274509b0e6933f88f0479fe3afb12e4781950b2b47cfe4db0d095894547444d7ea2c240e6872e8ca424ea3dc8b25c3ee8a7f28b0d52db146899a613b7d9fcb7045a9e272f061becfe5bbce8a1641bda6a71dcbf2dca98e83ed472708b5f95761aa4f308b7994661ade12e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Impossible (0x4040040010000801000044000000000000000000, 0x4104545129554504100000000000000000000) :=
  checkBlock 7 8 14 0xb1166589fc163093294f4d85b5b926fb048ac5365bafc4ccfad310979879c257e3cc2567f7990367d1c26cbb3b7db6c2dde64cc93bcdf6e71277d9ce34ce78bbbc28c7db3cc32de729792f7393b13b7d97e914bdb737 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Impossible (0x4000040010000801000044000000000000000000, 0x44104545129554504100000000000000000000) :=
  checkBlock 8 8 17 0x1e6fb5f906930bf34de6386260de5fa6df7030bb8785b8812b3033cdb64d5f9c20c393ccc4ce12db3841095d9b6a9386672f03ea8e4e4cdc25bbcdce0e18fc8c2a5864f9031c2b327c4fadcd642428cfab713e81b84f62cc3faddb609f3da8d0316edb9bb9c06b3dadca71c2c327dced321e13ea32ddce708e1699dc48828d86121b6b7123739b6513eafe262041035b935365116ecf05364ebf3eb9c5fbcdf7412267d87dd15094286da440f399b8646970de09f2dcbb416dafe3e06f8fafcd30a910954afcb78f82dd23337db6c69b86060f36196436c584a2c3a69547501b659519fc79bbd3e0872c9525d047d5361a09de75619630903fb0c7b22ca20c33f9a6515b9660b33784196c7f618e46158859ac459916b70779d6aec354b85ce65 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Impossible (0x40010000801000044000000000000000000, 0x4004104545129544504100000000000000000000) :=
  checkBlock 7 10 14 0x15758b0cfe1f74d5b9a6c9113939a63ed2b968519559277049bee4e0757da4747969030a6c9d464ad6efb64afc1f64e5b81dd6efb4d839c9393c4c2ce4ea1859c9d6f1f5f8212b1859867da5ce70e78f87f09767ac467addf67705b9bc1fd625bca45bb3df61093bac52e9b11f84823ce649ac5f6bf968fb122770ee9b1360ee9f07f39afc49a6df61ce9724c731269b61ac592db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Impossible (0x40010080801000040004000000000000000, 0x104545129544504104000000000000000000) :=
  checkBlock 7 9 14 0x1d5b6459fc24db61fd86b10ea116bf38acc0751a5b67f328a53b80aa7722d26fb5fa8c2ccdb146774ae5a28ca52cc2c4a37d9662c487116a361826691a8cb34866f3d6d964caef091599b6146650479ec8a23c7f22ca3a6b6c812894194adc2d8b15991616c047c84a33a9654a8b2dc16562b332823cff49a8cb32dceed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Impossible (0x40010000801000040004000000000000000, 0x1045451a9544504104000000000000000000) :=
  checkBlock 8 9 13 0x33c0b72c49e514281dd4a5ba8e5afb0a321c295465490ec396b4c328c359831e7a9b1dc30dee23e0665528819d4871a43a89b7f9deb3043c2d8e779fea596839a4c85206b728c5286994881adca22dd9f4110a3fe761df373fcea2a4b767cb40c74db0c47adccf818690a33aac4cf294b2657d85bc4c3f8e24d8ff54966970fb3b87f0eaa52cd272714a19e1ad0e450d6a514a3a9955222d6e13d9dcdc102a9a0bfe430304788732c0d361847149840d06499452d58848e271f08f0d6a5438a51d4cb0354b1d7edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Impossible (0x40010002801000040000000000000000000, 0x104545129544504104004000000000000000) :=
  checkBlock 8 8 12 0x9f13e47c2411ec74dcec42d7681a6e639d41d51a3dcef0ea8d378529626518e3aa34c20d2772945894a9b96a5c518ca1d54a0a9819941d4eea542450cef5192f2b4784b88f46a94b1081a968329051c0d2d84851a34d2510b19d926cf4dbec1451a1d45108f28a361252859a5d272ee5614a7507f5b92759ccc58852994eaa33bb9c22ca24688d3a87dc0c0e65d98e8f58994aa1544a562654b48d081c8ca294b1e124b4939948d1264680d70346cec7563984136c79d92694bed4abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Impossible (0x40010000801000040000000000000000000, 0x10454512b544504104004000000000000000) :=
  checkBlock 8 10 14 0x2dcb1279450afb47cd310622e850a34f94ad3033c4cee9593651bee9245e3e8d14a1dc0eed347a7c2cd1ab751cb42cd1a9689f2dca507fa35665296f1319e5b88b04692e1252a0d3e234b759a8c3ed061df0959ac4ca16eb340cd314a5bc84204a58b830a7ca53aa8c295067d909599a634ca3968598b76992e6f05f424de7d94b3346ac4ee1230309181aeca30244ea8b8983fa4c2345149902a37dc9c94929598204a2fb1854645add7ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Impossible (0x10100801000040000000000000000000, 0x44445029544404000000000000000000000) :=
  checkBlock 8 9 14 0xa322ebf04f61e835d92e2eceb3cd7ea90eb5fadc11707499ce1130e2a799aec1f4a7a2f3d9d854c5c8b4991708545a2f3373b4e1e2ec928773ea4ca71e71f7b899a53130859ea5214f338fc5c7b89ea049f3dd4e4d8419371749b4cbf75c64172db87873c5c09b43ccd1626c73ccd298bc3c83bdda608792c4d0f047d3e8326e3269c5dd68d0bf759464d84fc4da60854d91f4fbac13e93588379ce8b99b4e2e069a2d2e491d61232dbad361f46d699650ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Impossible (0x10000801100040000000000000000000, 0x44445129544404000000000000000000000) :=
  checkBlock 7 7 14 0x7d97ea913b97825cbf34d274b7b8519c43dd529734c6995263863b4d3251a2ebf81c648384fa2e067ba349989daa586247070a399c65760bb959dc215765bc1c13f133ce665f8bf5b85da1cbf54c642fcbb8ba36064f443d03539471941c41d06037926333d4950ebb0931c4ba22e93106875daa5a6e71333ecc3879ee21d6e4ccfb30c3b8874a60e80a0c40e3e127297dafe5a0d68b3ed1adb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Impossible (0x110000801000040000000000000000000, 0x44445129544504000000000000000000000) :=
  checkBlock 8 8 15 0xfaa90fac907d9dd2e5fa0e41cbf79cb48f858a344d85941a5a5d1069f8ca46051c64d69926d7e1bc5ba9c770872d91a8f146bf73883b9c41ce223d36972fc22de68d0549f50ec96dc0c54861d2c81a5c49afe324688d07d5493343b25b6f717e3b9ce3dc9fc7ce7253039292d0bb96cbdf60ee9f2ec24ca38c871469062a5927da3c379927d1525d946418418b3194c88f7dafeae20c07ba0d2671265038c8b712340cd719235ce1367d64c944f84653e713a8a34cbecf62066d27c1366b37bec206459f4718cb9d4eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Impossible (0x10000801000040000000000000000000, 0x44545129544504000000000000000000000) :=
  checkBlock 8 9 15 0x1d669b9c2fd3f2909f75c5c0bf54c4dd63ad030616d85fc4dd68745d927d0a35da26176a32fe060a347ccda647d3305bccca72e869984a73ed3f290de23c5252d97ca5f62054e0a727e665f9aca33de4a7504b51f4d974589469f97c5dd60838bac4c329cbf0fb498bf81835a6c4fa8c1fd36b199b4c1454d93e8f9762e53bac4d89b5391f12f0361bdde6099a6e9e8314fab98ebf48c18f0348ea206fa7bee66d3069a4c99c0e9640d360d342d5e8af713b87853c0c12f53a1e2e89b4e668fb9c4091743d0e22f3758946103295f8bf17e751294ce26871299291f58c5c8e206a7103539a73347e461e7137bbacfb19 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x10000801000040000000000000000000, 0x5029144004000000000000000000000) :=
  (branch 106 (branch 128 (branch 109 block0 (branch 119 block1 block2)) (branch 80 (branch 109 (branch 146 block3 block4) (branch 117 (branch 140 block5 block6) (branch 119 block7 block8))) (branch 74 (branch 146 block9 block10) (branch 62 block11 (branch 140 block12 block13))))) (branch 94 (branch 116 (branch 83 block14 (branch 69 block15 (branch 139 block16 (branch 146 (branch 55 block17 block18) (branch 55 block19 block20))))) (branch 80 (branch 115 (branch 74 block21 block22) (branch 117 (branch 74 block23 block24) (branch 119 block25 block26))) (branch 74 (branch 128 block27 (branch 134 (branch 112 block28 block29) (branch 146 (branch 115 block30 block31) (branch 158 (branch 130 (branch 44 block32 block33) block34) block35)))) (branch 128 (branch 56 block36 (branch 50 block37 (branch 44 (branch 115 block38 block39) block40))) (branch 134 (branch 56 block41 (branch 50 (branch 112 block42 block43) block44)) (branch 140 (branch 56 (branch 115 block45 (branch 112 block46 block47)) block48) block49)))))) (branch 126 (branch 116 (branch 83 block50 (branch 139 (branch 105 block51 (branch 117 block52 (branch 129 block53 block54))) (branch 146 (branch 103 block55 (branch 130 block56 (branch 67 block57 (branch 58 block58 block59)))) (branch 153 (branch 82 block60 (branch 74 block61 block62)) (branch 160 (branch 69 block63 block64) block65))))) (branch 92 (branch 112 (branch 130 block66 block67) (branch 115 (branch 93 block68 (branch 117 block69 (branch 105 block70 (branch 97 block71 block72)))) (branch 117 (branch 95 block73 block74) (branch 119 block75 (branch 140 block76 block77))))) (branch 134 (branch 73 block78 (branch 59 block79 (branch 143 block80 block81))) (branch 140 (branch 80 block82 (branch 62 (branch 115 block83 block84) (branch 56 (branch 115 block85 block86) (branch 115 block87 block88)))) (branch 80 (branch 146 (branch 109 block89 block90) (branch 158 (branch 109 block91 block92) (branch 74 block93 block94))) (branch 74 (branch 146 (branch 115 block95 block96) (branch 158 (branch 130 block97 block98) block99)) (branch 62 (branch 100 block100 block101) (branch 115 block102 block103)))))))) (branch 130 (branch 116 (branch 83 (branch 77 block104 (branch 140 block105 block106)) (branch 69 (branch 117 block107 (branch 129 block108 (branch 105 block109 block110))) (branch 139 (branch 117 block111 block112) (branch 146 (branch 117 block113 block114) block115)))) (branch 92 (branch 109 (branch 146 (branch 117 block116 block117) (branch 134 block118 (branch 128 block119 (branch 158 (branch 97 block120 (branch 132 block121 block122)) block123)))) (branch 112 block124 (branch 115 (branch 79 block125 (branch 89 block126 block127)) (branch 117 (branch 76 block128 (branch 65 block129 block130)) (branch 119 (branch 76 block131 block132) (branch 129 block133 block134)))))) (branch 128 (branch 115 (branch 105 block135 (branch 117 block136 block137)) (branch 117 (branch 80 block138 (branch 150 block139 block140)) (branch 109 block141 (branch 119 block142 block143)))) (branch 134 (branch 117 block144 (branch 123 block145 block146)) (branch 140 (branch 80 block147 (branch 56 (branch 146 block148 (branch 50 block149 block150)) (branch 115 block151 block152))) (branch 146 (branch 80 (branch 117 block153 (branch 109 block154 block155)) (branch 74 block156 (branch 117 block157 block158))) (branch 80 (branch 109 block159 (branch 115 block160 block161)) (branch 44 (branch 115 block162 block163) (branch 72 block164 (branch 176 (branch 132 block165 block166) (branch 20 block167 block168))))))))))) (branch 134 (branch 73 (branch 117 block169 (branch 109 block170 (branch 112 block171 (branch 116 block172 (branch 123 block173 block174))))) (branch 66 (branch 105 (branch 112 block175 block176) (branch 125 block177 (branch 75 block178 (branch 70 block179 block180)))) (branch 59 (branch 143 block181 (branch 150 (branch 117 block182 (branch 105 block183 (branch 138 block184 block185))) (branch 157 (branch 100 block186 (branch 70 block187 block188)) block189))) (branch 143 (branch 52 block190 (branch 45 (branch 100 block191 block192) block193)) (branch 52 (branch 150 (branch 82 block194 block195) block196) (branch 82 block197 (branch 74 block198 (branch 138 block199 block200)))))))) (branch 138 (branch 116 (branch 83 block201 (branch 139 (branch 100 block202 (branch 80 block203 (branch 70 block204 block205))) (branch 146 (branch 103 block206 (branch 67 block207 (branch 58 block208 (branch 148 block209 block210)))) (branch 69 (branch 153 block211 block212) (branch 153 (branch 62 block213 (branch 55 block214 block215)) block216))))) (branch 92 (branch 109 (branch 95 block217 block218) (branch 112 (branch 105 block219 block220) (branch 119 block221 block222))) (branch 128 (branch 109 (branch 100 block223 (branch 70 block224 block225)) (branch 115 (branch 95 block226 (branch 59 block227 (branch 140 block228 (branch 50 (branch 65 block229 block230) block231)))) (branch 119 block232 block233))) (branch 140 (branch 112 (branch 62 block234 (branch 56 block235 block236)) (branch 115 (branch 80 block237 (branch 62 block238 (branch 56 block239 block240))) (branch 119 block241 block242))) (branch 80 (branch 115 (branch 146 block243 block244) block245) (branch 74 (branch 146 (branch 109 block246 block247) (branch 158 (branch 100 block248 (branch 150 block249 block250)) block251)) (branch 62 (branch 115 block252 block253) (branch 109 block254 block255)))))))) (branch 116 block256 (branch 92 block257 (branch 128 block258 block259)))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = false) (h96 : c 96 = true) (h122 : c 122 = false)
    (h124 : c 124 = true) (h98 : c 98 = false) (h86 : c 86 = false)
    (h78 : c 78 = true) : Goal 202 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x10000801000040000000000000000000 : Nat).testBit i.val = true →
        i.val = 78 ∨ i.val = 96 ∨ i.val = 107 ∨ i.val = 124 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h78
    · exact h96
    · exact h107
    · exact h124
  · intro x hx h
    have bits : ∀ i : Fin 202, (0x5029144004000000000000000000000 : Nat).testBit i.val = true →
        i.val = 86 ∨ i.val = 98 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 122 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h86
    · exact h98
    · exact h102
    · exact h104
    · exact h108
    · exact h111
    · exact h113
    · exact h120
    · exact h122

end OMA.APpair40a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair40a

def c (i : ℕ) : Bool := (0x1122008040188004520008031000402000b4090021a10002 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = false ∧ c 96 = true ∧
    c 122 = false ∧ c 124 = true ∧ c 98 = false ∧ c 86 = false ∧
    c 78 = true ∧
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

end Tightpair40a

namespace OMA.APpair40b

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 201 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 201 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 201 c → Valid 201 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 201)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 201 ≤ 218 := by decide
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
    have hvm : ValidM 201 c g j
        (Nat.land (unpack height code s).red (tiles g (low 201)),
         Nat.land (unpack height code s).blue (tiles g (low 201))) :=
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
private theorem block0 : Impossible (0x200004100811010020000000000000000000, 0x2001029140000000000000000000000000) :=
  checkBlock 6 7 12 0x23303232a2a1f0d1158ba6a22ea31bd0353ab429d5a4b50d5aa7c43e66b308fcb60a8e9e63ac1fe6f82a2e7993e73a988a9e67f1fe4158679a5c9616b230b581a3f0512d81c5c82bce4e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Impossible (0x200004100811010000000000000000000000, 0x2001029140000020000000000000000000) :=
  checkBlock 8 7 19 0x79c64414f71d23211744a8c53a5d8e29d2aad0972ce0e8690d20e7b9d69514661b1d1e81832ceb42c5ca514b0d1d6ad4f840d9651c5ce75780a38ba7cc7759e659c150d29c96820e5a8e95a9f75827d972d81a1b4720f15246f79383ad5b23051d8e8357bcce78c98c7f8c78c861882bad3e851f416a9f75935031c5ce6a727d964b85392d8695968a31d651a7c4d59612f4361a4e958e84acb42d5468bc9c5296b19869c430c4562ea329d5a0e747a4ecb023dfe73cac96c34a82ea0c5a95aa3093a9d2acb4f84162e8315a16a97106a78ca4ef30955388ebfd2e47b0d8e1129f23a1d7171eea793a547f92a27c93a562e61ab5667f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Impossible (0x200104000811011000000000000000000000, 0x2001129140000000000000000000000000) :=
  checkBlock 8 8 14 0x11737a5484887c5d9659a14186b34a94a0a74aaccc37f82565ec379cb465837b2d3e22b171d62bd966f0f2c35281cd66759bc455063fb0d2b1d03fd6e31d4ec33ac1fcc639830d064f3fc871ccb2b34a863a0c7f848cc70f1ce2ecb47821e1e5b0aeaf3ac1c50e7f9e67f23c40cff929cc619fe16c0a73296e7b0f8bb2d367d22e27b1729d0627b174782ce2e6f29d2a2dc398a745e3ab323a8ba3c4767e43d4e8ba6cfadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Impossible (0x200104000811010004000000000000000000, 0x2001129140001000000000000000000000) :=
  checkBlock 7 7 12 0x454fe1fe7f63b0c48e7e8b831b0d171f48588acc3f86f24a7318637a5d6613f1d81a6c01fd6a973db1de611d5a97f031fd3628a759ccc70c64da5c1e6a72e879a9dba3e9fd672709696e0675820ad4454c647b0c1be2e0b6f343cc622b1724e429f4a79facceb3fadc25d4e3ce1212ea788842c8c4b87f12e63a0d6af311145cde25d4eb39e90309ebcd361e6919fe4f599fc2cc8328a14faef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Impossible (0x200104000811010000000000000000000000, 0x2001129140001004000000000000000000) :=
  checkBlock 8 7 13 0x47ad4a5a196ea302de9a5d9184dad4a53563b03032a7d0a1069712ea714e1e56a52a6c21646eb1174f94acb9e82ca94524f2079aec8ccb57903206759e44959649de67f08198e468b92379abcb29b3ebbc8b94e0ba6ea8c29cba30c9fc65276ea5cea212d50ef3acbe355129f4286a9fc732dc2126193cfe7f86345ce69b3eacc7f94612ec32ccfe041bae0a9f45c106a744841cbd2ef3938850a5215e72d0f3539f63221c14e2156b3d4b94af33fddec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Impossible (0x201004000811014000000000000000000000, 0x2101129140000000000000000000000000) :=
  checkBlock 7 6 14 0x59a5c0b6759ccf63cceb3ecfe9508b9fd363cd174a8955993e1664fcd5d627d8e57075c5e6b070c34a903829cf1f01974d3fa54c79382cd3649d2a4f9fc24f1743502a309579b1cae83c548a8e73ce3229b114aa1a12ef345dde48ce7186739d41d673919ce32cc3102b342a1c27ce621e951969f42c5e6b33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Impossible (0x205004000811010000000000000000000000, 0x2101129140004000000000000000000000) :=
  checkBlock 7 8 13 0x3ee32b74cc5b8ef4d95243c9115287ccd971716e9e83ed4f478c8b713729e8f194f536f30b72e91581a1e0b781a6cb332cc621f352dd0e246879fcc71cc4d61ec30a987b2e2e26eef12222a633fadde69522a16e950cb409f69a45477d362e4553d266ef22b1979ad48183fa047d8c8a6a6a3d99a3ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Impossible (0x201004000811010000004000000000000000, 0x6101129140004000000000000000000000) :=
  checkBlock 8 7 14 0x16e3cd5e811e6b316e598b39aa4a17e4105d3fadd069523c43a0626eeb8b81ccaf5bd15e69b2231f1363cc63bed02445522cceb3ec2ddd645d034d9115995c4964e889f6834a89ac5c166914aa1439cf325a22a999859cbe3f4d09b6589b5998e32c0c70f658e69b29c3bd22f339d0216e411de5b87359843cc68f21ca721e9b65c5c0738ba3d9675b9c779664d89bbad6ef34a8398735993626eeb43ca710f47936539bd971705f9cdd61cc3ac82266eb43e2e8f65b9d533d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Impossible (0x201004000811010000000000000000000000, 0x6101129140004000004000000000000000) :=
  checkBlock 7 8 15 0xeb41a7c9708ca454e1e69738ad4752228b9ce22af332d039384de071547d6e12f33445de9517e1d6ef22e22e8f77859a7d6e8101be2e73bae9a22eeb4faa49a1dea75a827e0a3ae2e79a6c8b92b45ca74d911778eb5ba443ce4e3cdde9707541aa445d3677ad42a4b7888a90835496f1713e59996efa688382a140eb438884dbbc0e66f4d94ecb07f5bb0e2e13717041c5cfeb731c53936ef799752b3d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Impossible (0x210004000811011000000000000000000000, 0x3101129140000000000000000000000000) :=
  checkBlock 8 8 14 0x12e6941a9406f7598f171d5069522e0b78ba3c9f7598659a14136792c8fb30d0a21e5910e43cfe3984d42b0ca73ed2b1d1361464d11e03ee7b2398c5c6f30d06655283cd063fbed450573f8187317dd7506654ac340eb5fa0c87acc3fc2bb0cf33f9d641add2a4f427e835f96eeb08a27663309fe0eb8b98c8334818e47473dcb2cb478ff3cc318deaf0a76188f29caf65c3c3fe76186fb48e2e48d0e2770d48de630cff3cc1661a87a29fc1f73d8b84f49f493bd0f91848cc71765bad367d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Impossible (0x210004000811010004000000000000000000, 0x3101129140001000000000000000000000) :=
  checkBlock 8 8 16 0xf6eb32c8b88bc3c8ba7d6608f8b9cd9611e733dc879ee86a5d8609f7bacc7bb2c8b9174f91eeb9398c4f91731dd63fce76587d0e616d5a9ec5cc76181950b0f1057fb756627c63baccb10f39cc68284298c215ce878b8fb63b0c214fa0fa854562e1fe734548561ace862fc9f087a9d0e2162eb307b93d4ecb0dd398e74b90a164739cc8f214fac39a8a722eeb0dd8b94e79acc73b2e4e7f00df1727bad2220a7dd441e6658b96b2705fbecf39f94b153f81d6637da7c435f7053fc9887f2fcde318911f65d434ad4fc5c3fbcce607fd0e1ec33cd2e9b1238b94e1234dc5c59a9d223ccf709f7b9fe4e13e59a0d0a4bbbc048cf64793cfa9107d2d4c61f566857584356661a2a428b4082c349c9e2cd0a7d075c1445d8629cc35993eba06561cacb38ab74feb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Impossible (0x210004000811010000000000000000000000, 0x3101129140001004000000000000000000) :=
  checkBlock 8 9 16 0x195228353829d069105b9f4b591a6d5e4bcf422e8357843cc691c5d36eb02ba6c48dd6a58b83ea6d6a7bb2c2456a528b52156e246eb7784ed6aef0eb3be9a6a98c49e2a5f89b12375bbe7b172e83edd74d4d63a3ec8c9dea50b77dad61a1fc48d338b9f6eb015cc6793fb2c1e62e7d91522afb44a8d5a9f06f1d69f0cb43a467f9fc21dd687a6e66082cf5d63f82ebadaa868eb3bd5a9f15a22b4920cfe9396ea30732b85b9cd27456927781fd22652b41ceba7d6ea6e2e15a3ea6d8649cef1273f9173983fadc733fcf34890e7d06ea5cea26b3d4750d44b554eb323a1f68ba8ca730d5a106eb1ee0df3356a1b19053c3d5a86cd4c621412e4fa0cb32269253844a14a58c97430d4a5ac3429c8f619d659ab4fe12eb33cddec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Impossible (0x300004000811010000000000000000000000, 0x13101129140000000000000000000000000) :=
  checkBlock 8 8 19 0x6389115e10657984fe4898ea725ec320ab586bcc136c332cdd5487f1494b879cad3f3f9856612e6125a56acc4bb0d8eff1055383760a79a9d22096bfcf641bccb36385393eb71e72d5ac0c2074d919fe1372b79a0a0ff3cd4ec727ca9a8bec19661aa5ce32c2bcfa13b4d985de1de5fa5d8e2bc7f07d4392e3fa5aa554bccd543e1a05fa6e1a63bcdf7330c373815e7d2de9b5d4b4102a324441adc61d469a2a65b03798245ba31e5e05aa9eb3039695dfe01fd226559b74a52b463b0cb582c7c14675818a904fa9d5a256a76ea1cc37f831d86ad2d459b760af700af408811453e5d2fe9a2fdbb032a427e062fd5a5ac364621c4ec0ea6192ace921468763ab42447559952dd7f815f2ba69744bcbfa6c34dd0fb86aa40a981a9dba56acc25c20d2eb52ea1a122a752830d12a325c1ed2ea756b1de715 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Impossible (0x20000c000811010000000000000000000000, 0x113101129140000000000000000000000000) :=
  checkBlock 6 7 11 0xfb27661812a6343b0e6a29cfb10a21443e76632952ac354c74152a7599de5a8c3839f610eef27cbf81c8c30d5a32cc710eb33f821dbaa730d52ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Impossible (0x240004000811010000000000000000000000, 0x113109129140000000000000000000000000) :=
  checkBlock 7 8 14 0x1530d0b786b0de73b05aa8e066387dd655a5482ce5f3f40dbaff1861ac51a9e0625ac318e59bfc136ff12ab75a98703439f71d0fb3f81069527c295470d9e95afb93830d2afb1469ecb4a494f7da6f0d0837db756e0b99fc12a7f7d946b79e9741435192afb3f8a310740bec954dab6b226d3d054a965a56a6ea30c34a81468127c953fd6686081256b3434d89537552095618850e2955a947595bbee3b17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Impossible (0xa00004000811010000000000000000000000, 0x153109129140000000000000000000000000) :=
  checkBlock 5 7 10 0x2a5864d60ee70a94b54ef304aa6c81adcc70a77993ea9ac903166ef6e95aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Impossible (0x200200004000811010000000000000000000000, 0x953109129140000000000000000000000000) :=
  checkBlock 7 8 12 0x9522f0f3ec39e1e43e2ead1fedd063a8cb37f8ff0c33fa162f4306ac1c29d46ff8b9e60ff37986b34352e9b117598f3869feef24611e9532c4a91e42c3e2e48c1bd971706f95c1cf318651bfe5a30ca714661bfcfb8e8ef186879f60ff173cdde95061bccfbaea961a26c950a779966ff3edbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Impossible (0x200004000811010000000000000000000000, 0x200953109129140000000000000000000000000) :=
  checkBlock 8 10 15 0x2d5069f13f5385aa9cdd3f8654d85ac9c855ba047586f13e1254e734d96e024add064d8b75a824506b74297430ce6dd3fa546a8cb528ea06f26a0d2a11e41bacc71fd0aa90a32cd4e5a9860c34796e45c5d8ea54af42861accc73bd2e059b2cde51c5c11e6551966a710a10a3f95d2ac354c3c22efb5b9237788bbecf33290f079b1c732ba9c16e838b9e6fb1175b83fc3d5279b0d2a48c45e46ef2a454cb54a041bee4f174756b0d0a9075a7d52852962e6188ba7cc75a91724602e95d0a8307f39a6e2efb2cc4b98ec34a842cd5270735a9869b0a3528854aaa59707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Impossible (0x200104000811400800000000000000000000, 0x2001029140010000000000000000000000) :=
  checkBlock 8 7 15 0x13e8709f43c5c1125b5a877c8d17a589913f1d49d2a9b22a293197e83d9fc1ed2e4dbbc549098c897425de7ecbcd612f8cd4e0a116570feb73bd2f0c6295de7b4abcc4b86d02e904e6870fd39a0c7b83de4e558c9033dcaf25dde5b9f5323a845c543f4b74595e4395c5b8b71d50e7b9cd121170e6fd979744f4f64fbdc4cc8ea2efd1fce61f516875086321c7b27c1cd6a4591d3fc9c10e3d93f23398fe4bbbc3f9fe81a1eb74aacc8b88e93f3f81859cbdee087449fc4567697c6497aa5fecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Impossible (0x200104000811001800000000000000000000, 0x2001029140410000000000000000000000) :=
  checkBlock 8 8 14 0x116b707fa2c6f25d661a5e72f0f34d8731fe9b30c973ccde0732a8c7173fc65b0cf34c9e4475a659a5e40d861873d3ccff238799fd03026ddf3d2b91ed34be468708ea1d6623b0331d86f71233ce5a1e448cf2438e66d1e63cd3652c81c8d667d2b81b4eaa308736891cf52d3eace5e1fe9903ccb4b77facc9b34c37c0e3a1427d07d879fe7ba066998c3684dc8d0f4c8b640cc745ea21e6c7699e5869509ea3d32032a3d9651a648316608f51bfd173ccae34a3a87368f3246871a4132b37f9177990f2f08759bdcfa06f3ccc445e0631c4ca8c9b7f91740c3ca8de6570969f479599472f087265664d9465bc752add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Impossible (0x200104000811000804000000000000000000, 0x2001029140411000000000000000000000) :=
  checkBlock 8 7 14 0x30c3c825cf2ff6e86193cda1ed16b310f0ca44b1c9f6184fc76069b04facdee8b84db753d2621367f28e7ad50573c8c6b30a5458369e4f659b1d0379c9c6183a8fe5d51830cfef343c1ba7b1fcba22a413aa8d662473f27e06b709f2762de7e4fc75278192d04b6066fa7a3ec379b4c5a811cf2c71cc971428b0b79e82bcf65a9b7986f27da61d47908898e6225c5a95c999e89ec8cff969743ce5a88844bcc5354baec8cd343ca5cb6620f74b49c91a2e739e9b45baa693a2209e6d0de3d96e5b9e9f566ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Impossible (0x200104000811000800000040000000000000, 0x2001029140411004000000000000000000) :=
  checkBlock 8 7 16 0x518a5939960af97bcdfa8b0ae39821cff511e6fd22d276a8f70876e87babcfb1903cd5e7da4a2e44bf4d34c83f62edd5087d0e60ae878ca4e8934d6ab30a127850bccff8c8f37e9a614a3cbcc44b0c4bde651c648ea2e0898ccbde6fd34e961054bd4a3e9428b1168993b1c0876aa24a1419321072f1e4874582bd327d087a8a1e15cb645a24a1598039ad67e8795c9f43c8c264a13ebcda6ef1ba1473f426329689f69869cc52d77822ddf3111f8c9a614a4f77a1c132dd8c9faa379a2e4ec2d50ed328d273de3b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Impossible (0x200104000811000800000000000000000000, 0x2001029140411004000040000000000000) :=
  checkBlock 8 7 15 0x1ee3562efd206dd0c328d062cc59bbdaaa1014531eaa7d2d5e6ef07d4587d59986fd979ee16e25afd4cacc50b1dba37430cfa99117379e6b511623a8926566639e70513e7f88cb1d8665bdeba4522e146fd638b328c63b74459ee5d6a81def397a2c4b8cb3c9eeb33e84d9e67d088bf4f21869721e793dcfa6aacc9f4c84591421d161ef034f98e71079458735998e8908bc0cf3458af639f56a0474f3513e9033cdfb170fd81a7c1fc3e88b7eb55e6ef12f031a5cd257a2de63f425dfa7961b1d4b49 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Impossible (0x20000c000813000800000000000000000000, 0x2101029140010000000000000000000000) :=
  checkBlock 8 7 15 0x7d088ced125283560a4f4552ac70a506144a6ed536807da4a261b3925e1e2470304aa1e3b0d414e202253ed54de3f114143561b0f3fcd46382661ab340cc73e843a041c4e69f56c6409988c353e222995988363bf421d119a98e111348eb4d4ed2e11186934754c8ff09e9f4c61cd0e3c98e4cc749d93208736c74c631c7f9d4993ccc443e6a63a1b114a8399441bcf295039cdd3e21e5f51a1d5a23a21e224f9b436bf4445399a9fb0d26211136a7d0640b1daaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Impossible (0x20000c000811000800000000000000000000, 0x2101029142010000000000000000000000) :=
  checkBlock 8 8 14 0x40abe470331d2f0c72565e10f6acd4fd23f031038e90d48d2b40d5a0fd6e9b5aaa94382466d3dc0c21e1e25e328e8dd21e06a93f41aa892d952c77fa8c2a4d616aef419fa8785f08382c6410f4c9f622fd3bcf60898c8feaf43d2723288bbc8791123b0f54a321113fc3dde8791840a0c4452a1199a85139af5425ac8d3e2225b29f0f12b8ea5c448873e9ba4c93e10f9cd4d7b19132348998e86923234b750ea906e8f7499794d95bf5feb30635e82f632732ce5e10f31acc53e7295af44c8735ea72598b397c6495bf41cd7a1bd2a4651d4caa5fecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Impossible (0x240004100811000800000000000000000000, 0x2109029140010000000000000000000000) :=
  checkBlock 6 7 9 0xb52b431c959d863c665e8fb4c292ad51986e715a434ad4f8ad04fad64afd8b8ad14656c6463b4de703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Impossible (0x240004000811000804000000000000000000, 0x2109129140010000000000000000000000) :=
  checkBlock 8 8 13 0x45e96ff0a39b8e79ec4439d17518e73fd1761c748883fb0ca38b812e7b51b1cbd7f84edfea345e069b2468b845caf0979a23271173996681a4e6391e39d0e146e74b41ff2d98b0c22e7fb0d2f39e6288ab4eaa91e63fd1747486a2e7fbed11111329028ecf58611f73bcd168193d0bb0944439cfe3db744085b619cf491e648e1a3cc96bfe065495c1f681ce4c640e761fefb8bc7546b70c7097cb61a7db0de6819ced3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Impossible (0x240004000811000a00000000000000000000, 0x2109129140010004000000000000000000) :=
  checkBlock 7 8 14 0x88b1cb3229d497a041e72f39d02a91173c87b868ea0af869ec75638464d397bcc8cc0d590fb7f88b79b1c1f75198c5d020ff39c2da6f31545113f4f28711d278fe11e691864d3ca041ce531c50e0fe694b9d552ad1273f4f23fcf30ff170f70d4484c61a8703fcb4f6895984665ef307ebcd238c891bfd6f0320615f2f79acc3ce4e4756e7ec5d02b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Impossible (0x240004000811000800000000000000000000, 0x2109129140010204000000000000000000) :=
  checkBlock 8 8 13 0x1199fbfd170735696a09756c64fd458fd49d66424116ad40a1a22d4b1963863c9cfd5ebcc34d6e2de461fb0d31c4b9ede61f6bd738122dd59bfc1863269952106972448b86a56f3979ac59a065e81fecb30e76ad0cb7fa06bd548fb39cf3246739e6b56982d5a6549f65ea4f4b09fc5df73d98837517172f4a90a973cbe22791231bc8c9fc8b5981127f5e916cb2a454b4dce186ad15a84c5cd325e739fa2b61a8b1023f5195aacc0e73a8f28b56aa5e61bb190a96ebf42473f6983fdfb598cad60687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Impossible (0xa00006000811000800000000000000000000, 0x42109029140010000000000000000000000) :=
  checkBlock 8 9 17 0x1f4950954bd2eff061adcd3a68a3018676814bbbc77b4c25d16699ab2d4de5f0d026aa4fe1df2f4b94625a4b4b7519a6952f607313f5050fe1533b7e83da2e063f50351848d34166614b922459ac8715240843aa4816a96aa312e51bfc3a845a5ca98681535d41d353b77845cacb3086d5666ef3082a4816a95b0d51bf65e4dd4504896a51d74c39b8dd9ac0c354da2261a0ae916eacca2822cda3f96b53a8881d4512bd82c642f5321a4c308b77b9cfa434ef9c9a69b8a510e1cea545bbc0a13ed5506b30793daf4c20953e9ecb31dee74b814a6145c3426c7b30af4b303da5656113535ec9c9782c445787b136574592e11941cbc0bd37abe3228a8169d4c25d4a12e7b296328b869fe1314e6bb194350502256b193692a0d336d1e0b2d097519164190d52cd606e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Impossible (0xa00004000811000800000000000000000000, 0x4210b029140010000000000000000000000) :=
  checkBlock 8 9 16 0x25c0da50aa6a60a943cec12ac73d90e3792f2f27c9d89997b4ddf1140c4356e31d86599a64b822cc3194b48c85a9c5062d4c74b46f4d82d5069b69d4c146b58cadc1a66d74a32136e9465461354a9ed8ec381c1427cda2b8f654c7ba592e0911ed8e574d8752dc1165b3a87eb54ad439324baa406e95cb798d4e963d92f03116414989d4ae1aa89254a92d87b4bb1d4616ea31532f0613f9bd0504cbbe5e82a5d6604a946a9a5a0a7f0a35492a971fa25dd24a87b1329751a0b0304a9b4fe119449ec9b2d9334bb1d86ff0dd2b51610e6d889fa04cce6770f425119f83a66a9f14641aa44ecde4f9110a9a9cbd0607e9d65e9925c1d6129535bbda604bcc4967f34c28e220fb1142443cfb399f88892e56a96197ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Impossible (0x200200004100811000800000000000000000000, 0x842109029140010000000000000000000000) :=
  checkBlock 6 7 9 0xaf45c64618ad2965e20c9757cd423d0222d96619174fd7afd0d38e8bd7382561b1d39e7248d2f0f1ce31e5a2cd7a23abd45dfaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Impossible (0x200200004000811000a00000000000000000000, 0x842109129140010000000000000000000000) :=
  checkBlock 8 7 14 0xaf79c3408169c34c78ea4673c3cff0f31e6ad45c4e63284b561a35484c5c87458871faff5988cb547f9e68bab58e6106aabde64262e7f9171cf354a8fd599cc25ef339cff408f33fd8e59a5c1e719424ff32839b9cff4c89910f1fe1a6e9fa8103fc9a811fd326d0fe1ff2d102fd4b88cbf4ca222fd509d5aa04b3f9cc18cfec30319fcd33ca652a08e1e67f07f91bfd3615c3498c7947a043f8739fd2e459d48e9ce0918e4b66d0a88ee1e79478fe7f8793aa1d5aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Impossible (0x200200004000811000804000000000000000000, 0x842109129140010200000000000000000000) :=
  checkBlock 8 7 15 0x65b9c5ebec3cccb7389eb9e13350b3918b37f8e784bbc738ef34cde16cd361a5c1d436a1e7a1cefb8489eb9e2212377c340eafb39eba0c7379d65aff34c186c7379160c70f39c0e6c3739f73d3fc441fc354fec322cd3879f60d387cf5cf09a9aa416663b0e1e3ed2f7f92f10e0872d8fe6d2769761c3e6a09d92e631e61ec33ecf303fb0e1e79a1c0f29b0f2c33fa65521fedd43dde03fc750e15263c75870f3ec86bcda739 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Impossible (0x200200004000811000800080000000000000000, 0x842109129140010204000000000000000000) :=
  checkBlock 8 7 14 0x39c59bfd090b3698bd2ce1f2f05997b113f92f77887acc9f435a73d073bbcff43d162943ce1a40ad5a63d04fb0ccb2f4142638799635acc225025e9de1870f1ad673d3f8690fd77b9c1faa187acc9b32d1623ab526a9f0d6b321a1cefd4363284bbda6611fa42437bfd2f10d5ac8dde09984af596618868fe810d541bbde6730e239c445faa13a81a566619fc1dee779a2c257117393f77831a844bd1e779ce5b87b4cfa07f73a2c1fd36c35697aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Impossible (0x200200004000811000800000000000000000000, 0x842109129140010204080000000000000000) :=
  checkBlock 8 8 15 0x1237da7c6982f69e6931cfe22c730bd2d4a5869fa69091cc61ad577bcc6585ac244c94a4bb4dde3bd7ae711704db1e3a8bb0c548a9619167782a662ef69b9e1e48c2f5df1712d77bce1a7e8186899c92e7f0c33eaa48b8a54f9664b86f54bf486899548da5998ed3889e427c3793ebd7d986639660d541a043ed3645af443506c77984fa2c45c8b79986598fb4f9cc618ff59916977e897048c358e2052e83041a5c41b9ca525a2c27e32b377848c34c718e1f4c283063bbd0659a5da6054acc9b88bfc0575ebed165998e9f34c4088cbed7ae706f6992e0574ca0c40952d30399f552977780df0d69a5d8e45bccd630c22de70d3fc186a98782a5870f39cfb7e837c3ce769c44f32f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Impossible (0x200004100811000800000000000000000000, 0x200842109029140010000000000000000000000) :=
  checkBlock 6 7 12 0x122c724e4d4fe22536bd14a091a065e619f4a569c35170a330e2ee7146598e77e82cd0f0d31da70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Impossible (0x201004000811000800000000000000000000, 0x200842109129140010000000000000000000000) :=
  checkBlock 8 9 15 0x152b3152d31a659adc3f5bac318e548c769854af56efb0915ba5eef04ab4ca397834ca24ba55862dc51d2f69a7cc316ebd31df7050b3978990da1fd52956182ba1c9f4bddf1719620c1b5baa3444c301b50f3ea1da6619473554861a5461946fd01d54661cbd354a9baa98b8549327d0a997a55de2dc2066acb5eb9c1a6994098e031da64d979de91359422850e025cd27d0fa8728e9b0d0af45a4e815a84cbbc9784c9fd6e132e7779aca11321fd425bc157a1fc3dbbcb734c1327f69b0c16ec33f9de630369fe6a698124dad32968b25c7377b9d2af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Impossible (0x210004000811001800000000000000000000, 0x200843109129140010000000000000000000000) :=
  checkBlock 6 9 13 0xcb0de1a6611250e7d3541866d5b9de951061bc30cd21166995cc2870d330c9a3f536793e9aa0479fca26d1e4754ad2432d7a09ab73bd2b31087b4cb33e8755197a0ea6d1f52aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Impossible (0x210004000811000808000000000000000000, 0x200843109129140011000000000000000000000) :=
  checkBlock 5 6 9 0x48c9ab0cfd0bd57986f334c9ab9c39da60953e9ec730b53192ae731de6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Impossible (0x210004000811000800000200000000000000, 0x200843109129140011008000000000000000000) :=
  checkBlock 6 8 11 0x4fa6e2e952f48b850b553e61bf4d307b5783dcd4b75e92af310e147354a93ee70fa1ed320f74f45e46264b5255237384896b5315f171174892a5bb7436c8d6616a491d5a6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Impossible (0x210004000811000800000001000000000000, 0x200843109129140011008000200000000000000) :=
  checkBlock 7 9 13 0xbd3bc699870f28c69865a24f35e9deb5052b9da64d821da6a53553e51bf41432f7d9ce1a673bcdde17a9b0a373cd430de6b7036a1dba52bf41fd3639d162bd66ef8b839d4af343483036b9d235282d4ae870eae769bbc79a46b307b799f6bd3e843512fb3bca16ad745983fbcd7a6384356a9f31da60bd87a64d51f45e85ea6cfa44ad5df39 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Impossible (0x210004000811000800000000000000000000, 0x200843109129140011008000201000000000000) :=
  checkBlock 8 9 13 0x4f92282a9416efb51a54bd051b9e6a04fa55f7514d879a2c4ab0c61a8d6e18edd7e8459a445b9ddf17091b4c8b26cae22caf34de66183ccea8b2f5f616e7ea2c48d061d5a6ef739f43a8fd146b70ba9f0a3a8a54c77d88977b54254c76193e738c33cd362cc435867997a0a30f599fc2257a8b5b863cbc45bccb739d0f77843dde7d31c4f84fcbe1a63ad5a6166c331cbd27ce725e9b10d3e83ccfab336886becb3186f34a8f35eadc31d4ad302465e87116b7599ce0fedd48ce779bbc9f39 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Impossible (0x100200004000811000800000000000000000000, 0x200853109129140010000000000000000000000) :=
  checkBlock 8 9 14 0x30d2a73097c752a5ea6c51adc132d525546919e620d3f270ea20c8b5e9ba0ead50753cb0d2aa904cb565e8e84cb5409931a8daa5eaa49f08b4a82fcbd46b78b85a92b170871ed2a5a8ca45e765bc8c54b4dde29e8bcb4bd04ca94912240ff2325c9245a55ded579c34868ef738ef2ddaa0c743586739ab2f1cf239c84a89561cd431d869b3bd2e8b91739c21d6610f1d10ee7519b41324d3ab542dd46132756a81b4ea4ca8c43b4dce057439b4439d415cea4c9e586952f5530f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Impossible (0x200004000811000800000000000000000000, 0x300853109129140010000000000000000000000) :=
  checkBlock 8 8 13 0xc71664fcbd0bd3cbbe4b2309b619466985496e6196b490956eb55662858e2cd7b1d0875b9527782d6a6b71a60dab72a65ec304aa7da625461946895b84ab0ca34cbee3a0afa5a2c21d172f54c6185a8c34a97cc797b4c53d47a98a6a5586b779c34255a631c1fc794ab4d869184fd872f5b81aaa397adc1fda6c30d397a7c03797e5e9f69947044a54815189569cbd6f0d0d5a98a52558657b1df624e6930c24e69b1d0d3f96f4f09531da693cbc638205aac793abde705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Impossible (0x20000c00081b000000000000000000000000, 0x2001029140010800000000000000000000) :=
  checkBlock 7 6 12 0x828f275708e1203053f90eb320a1d42027d30aa50ea12946a8829c25f4a83f4caa107144ab50ea30568e26f4290e4340e279ae93d4750ab528506071299053792a9b9f6ad2222224d6a9c21114298d053856a833f82325b43ab4d5385129f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Impossible (0x20000c000813000000000000000000000000, 0x2001029148010800000000000000000000) :=
  checkBlock 8 8 14 0x102e13ea5c20cfa8721e10f3ebf5c275031a1ccb28e1e7f0da0b6e1414735690e4184154a7ea0c414e24aab4fe0636a9b488ab50544a7c07b31a25aa1fd5a088a55aa7f5285a95a9f8c84cc45fa4743e90f11027cdb312783552e4f0a541a7e228a9fd530d095568735483fe32b54b91f0a94bbfd46214232e140ab41c29535546894fc0c428fd10a9f10aa12a50e0fa977091910e4bad5321c2952641054ab865e830fd50a1c43e461f4fd7f8fd9aa06973a89f25c868fa56c6413f434a906e1448ff03abfd0fa4a14b516b0d21e445fe7090f9a8a986a5415b49254b686a7cfeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Impossible (0x20008c000811000000000000000000000000, 0x2001029142010800000000000000000000) :=
  checkBlock 7 7 15 0x47421e1ec71ba4a85fa542a52e5fb760699098cad2a80ad421e22097284fd3faf63a0976ec651d04aa1c7f879195f92f390254c6bd3f887a5491a5d0f333e811997a3add2f4c28706d42a7c3a8756e93e8088712e7d23280b751d54897c65fa48cbf25c9f709ac1bb19918a35f9ed322873144482b8463c042228525cfe955aacc2657a2f45ea65522227f599460bd47cad03021d0b2b3facd6acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Impossible (0x20000c000811000080000000000000000000, 0x2081029142010800000000000000000000) :=
  checkBlock 8 7 14 0x1116aa0cbd2765e9bc10680a1d124ed4a70895b855aa32021df235e9c2b3152415aa5f92a1cc284e7235e88305f9388370c0c7f1cc82882c9e1a7ea02d55182864661070a0cd6950779ac809ce46bd59a6448c2149988a0a8ea0cad308415c275cbc08332bf62282a330d20a23a619dc0d2351856c74978439e499215064bc442068e97c140f6619392e42a2b2359ad4112c72f4c625454af4e616b190b529622fd2a4152e128f0548cda246af5ac0c29b11a393782b1d06020b3770984a92c88c9fa389525986cbd46fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Impossible (0x20000c000811000000000000000000000000, 0x2081029142010880000000000000000000) :=
  checkBlock 8 7 16 0xaf758386569531d4615e830829c2af20e9687a64202a32f841c9c87bf44cb855eb55984d4a1a6e87bbd5e51bac375469a88285780c9d193840fa4faea4e1f52287bbca18a380a1e465de2fdc2dd57acc22606040d24bd4891938532af59ad40fb27106e181bee467b0855a83bd06a51de0b577a0e5e9765841aa441b1c47e0654a648c91f81ad54612ebd013cc2a95092b0ef35af52e7d20a809c23bce13c8e117b1943cdd7ea644062212f557788c985c21ac18506a32b4910d6977ead43e8a98790f778808f32f10197bbd321de87a5c7f5ac8d6687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Impossible (0x200104000811400000100000000000000000, 0x2009029140010800000000000000000000) :=
  checkBlock 8 8 15 0x2cc8b8f3136b32dc9f7ea2c9705ac756e778cb3acd39185aa2a9b25de61d679d3c4b91525d3e57ccc3ccde16e614ca2a4bad65e6b097097698971cd66a11fa0c775c753d368ca9f998cb26e2e06b2cd3e6d0b38ea32fd4c8b31969723c818889f465308fe4ba6d6a8709f3696eae839ace2e4c823c734d92e4d5a816b2fa8bfe3205ac8e7eff1fecb0b727d164cbae3b051a60654cbad03458698d34ca2e7f4f917035a6cae8b25c1bcea459cd6622c438de10398995161e7153f8799fce69b03f934ae164e6b306f2ca5d6a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Impossible (0x200104000811020000100000000000000000, 0x2009029140410800000000000000000000) :=
  checkBlock 8 7 15 0x1bd32950874d87f23aa35a9844aa5b150b7458952dcfe20a7f1bd3e8506593cda116454d8875085bc1475835add4645a64514a38ac5d3303fcf62a81b0d2a0fe871ec34cf61850e9b07f9b50ea32643ccf62bd328b5a95c4586b4c8f25085b9acfa6181e4de618f68b21d6a05543ad46f2643bcde8b30d2a730c67983f9f58630c97bfd1706143ad4854d81bd0a43cbd425188b9bcf31ec870f61550eb50f61ed36c34ab1c7fa0a4645184fc9cdb5d04fc0e3a79bf5323bc47686979deff99842cc48ec162e0a1255fe7331c25ef3a485d7f8fa9740d86d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Impossible (0x200104000811000000100000000000000000, 0x2009029140430800000000000000000000) :=
  checkBlock 8 8 14 0x65c14379055a9864156e9b28413cba3f4da2656a3aa8c0ff61addaa9f0996183fb0d6e0fe4fd0d2726c474e227d0622aff194feb751a545a90e4f81be3a96ad52a11d36a648fb0c3288ca1cf330cdab527c4f89f8b9ba96896adde616f3f27e3a951e617c9f8ea3ed551c0c1327b919e60e6fd0e625a9991bad035b84aa6c4392a0b7919ac96a55365795c25d960f33c92a6f2dc874dcbd6aef1862550e11d4a9fa3ea1d361069f5794209b8bb5495115318ff3ccf64fa2c26cb2369a634c9727c9b4ab0d46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Impossible (0x200104800811000000008000000000000000, 0x2009029140010800100000000000000000) :=
  checkBlock 8 7 13 0x264b31322953f2335426d4a5abcc16acb7f8294993e96b2d798f66a83cd064da94164c2b513ea99e9e41f54225d6a52816a9b79bf47d1fabd30822de6c716a9b32c1532591a2eb3a5a221a69716a5e94a17aa92d4fa9b0d54d93e1f56a48d52b39ea1c1329b9183da5c9685ecf56a54a6de613f233cc26d3e136737f9e6b56981fe573a88537d4c7fb547f89dad6469f2468bc9c2d6471105ead64627e2e0f28b424b579cf56695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Impossible (0x200104000819000000008000000000000000, 0x2009829140010800100000000000000000) :=
  checkBlock 7 6 12 0x1254ce8e6993d88869d4e0aeb45c1f52e4452a4b60a54826d4a549e40eaa926c9f25a22956184953343a8412b3343a0ab3096c14bd4d84b60a854aad5a6ff05faa43ead52e09ec9d167d52845d16418829ed672734d2a2f47ea1c0d59ec9cd39fa548bafd42f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Impossible (0x200104000811400000008000000000000000, 0x2009829148010800100000000000000000) :=
  checkBlock 8 7 15 0x4cadc9f06d54bac52932f309199439add42153234d81fe754451d3084fd365b93cfaa1265a604cbfd36b56580af3f45cfd3a8ff15cfaa159a1c3d8835b92e24e9f09f3daddd61cc4f51527adc970ff38a7da61fe7345415de68ba3b270ffae96b110dd136f32b8e73d59a5409b7993ea109dc753d4fa66ba0ff2ca548f2664a23c495361cd66952956a19459836acc9f5094a8b04da7da6475d69911e0b3929cc973cd2a52ad67e11d39a562f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Impossible (0x200104000811000000008000000000000000, 0x2009829148410800100000000000000000) :=
  checkBlock 8 8 15 0x13b4ca8c92bac5b851a7c2fce651addd71106e932a30fa43cf410a735bafdd665c8c26426d4b1d0954c90edd51bfc117155187ea65095fbcc2d5162556e6a95257837536a95f86d1fa369aaa5284b54744556a9f08b7e8da3fe3a4faa41528b3a826aa5274c88aad4ff4f893a2c49cda996a882c1e3a955180a3479363ed2c51c554a5aa2c456864d827e86ff23b155a87fc554a48c51c556e9513d4d84f5366527a873fcfa1fea31257f9f428cdb3d4752aa961c5c3a8799e52a27d3b3548abfe66222ff43d8624612b157995d6a0876aa14dd2a40aed343848d6f1d3fe4a7d0fa1967d549aa3cc1b5e67b0ffa8a1c24e5d829bab74aa2c49d2379c2423a854d8f33fd1d4a84b9f442a550e41421491a563aff4fad67e13b8ec1c215365090f1bb114a84dc8d464752582bfe2eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Impossible (0x200104000811001000000400000000000000, 0x2009029140010800108000000000000000) :=
  checkBlock 8 6 14 0x3f4bd1f42543ea1e4617eb334ca37f8444fa952f4a32fde609545adc48c879e86390e4f22d2ab307ebcd06bf04b5064d4a91643a8ea6570973c831da69722c10f50c8cfab34388351841a957e6916e2de4625d9616f3d3f4c745d461472d3f44550e095a4cb5ff3342517598a1254426327d28c09e7d639672d0b3358c752bf4bd79cbc22efd31cd34394643c25e5e69a3ef303ea5d8eff10620c8736843e7a4f3ec5d2ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Impossible (0x200104000811000400000400000000000000, 0x2009029140011800108000000000000000) :=
  checkBlock 6 6 11 0x28c7f986c72f43cd8e8b8955ec9c7984bb2d7b19023d46659868b8b8479171707b43916f363845b1ccb5ebf43c815e7d45bcceb63857c5d233fd96ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Impossible (0x200104000811000000000400000000000000, 0x2009029140011c00108000000000000000) :=
  checkBlock 8 9 15 0x79bbc3cd8e425aab30d58ba5e0b72ec5cc74587f81b63e7b23da6c72dd036188b97c5e87318c7937843a5c633e8175e68bd2d2d45bbc1f4f6d304f1065721e7d10f3da1d16b730d66950d34a9160fd8ba2c3cbbd5e186256068b08f9792aef5b81b4f6590419cc2a9de97979f428ceb20b193182b9868b28d6e2dc49e2297bcd177eb74368fa6e837547098c86d77830e5ef345dfad51d61cc7b22dde698a35ba55669914621dde099399ec28de67588328d6e4381cd331140d177eb747d16e186b76e8fa079a8d061ed0e597eb55662fc0c397a0c7d2e97e0b29743acc0d57e9650e47a8d8e0da3e8ff69839964c6b32dc8b8b74c9a61a68f61a8d2a1cc212b397a5cb723c22efd59834accc74ba1d7aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Impossible (0x200104800811000000000000000000000000, 0x2009029140010800108400000000000000) :=
  checkBlock 8 9 17 0x133027d2a9921e6225c438872dd2b253e83693e9535421cb74ac9519a681ed0a6a92b25069acca94395e152955b9f49993e6aa6411e59a1cae1953eb59e85292b25069a5cb34395e26d6e7d0874f8f6255d69908f2bc974fa5eb55e92f0a59e83d95d2b254cc7590f15eeb3d87b69a64b596c8c27e460b591cc566039d4d3e2f56e87cc42cd3226c9f2f56b239e8cb0bd65a0d230bd5aace5f1112e0bd5494a8f6593604b9f6672f06395d2f96a5566ff02f65e2f56a9708545a958e05e9cd06995b82552f3312e39aa40b6859e92ab71232ba5e4bad5362544ab544665f090d54b916990c73797a4bad566f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Impossible (0x200304000811000000000000000000000000, 0x2009829140010800108400000000000000) :=
  checkBlock 6 8 10 0x26cbf0a55fa7cd30a50f6529baa306d4fafe3269c8c23eb54d87ecfd666385f47d4613b8ca657ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Impossible (0x200104000819000000000000000000000000, 0x2209829140010800108400000000000000) :=
  checkBlock 6 8 10 0x214f6b3152eb20a17aa975a7c26d4a4a821d0a9b07d43aa56609b8292a850874aaa4a369bfc16b1934d2e5183fd167d2fd4a2125ea5c9528d52f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Impossible (0x200104000811000000000000000000000000, 0x2209829148010800108400000000000000) :=
  checkBlock 8 8 14 0x9eb4c69884b74439f56e4fbac5b88b16e7d05fc8cae9793e9975c4434d6e4388b045a164ab714a4292a698fa871fa9975c743985ba55a6459361ba610953ca6546ff1113e8876e97e16e7d295faf31e60b76aa14a97f87fa5e6aa1c9f9984aa7c97bcc3e90ab721e7b34c22e5e17f2d4be3243ca35b851adda6ff4c857c54d35a832d0e990e65b95e4b81a5a68710e799fe99549f421dd61255ba6c9706d82a5e997fa1410e7da88994248522d6e48cff16e8ea65a695075c747d465360f69927c7d7e9a6b59facc2dd66152b7698a520a12e45a6d2ab32a4132875993f54b4dfe03f4ca991c5364aa2c1f49924a5c2650620a9916a952a516b77980fab74aa2caf015eb59ea6cfa10ed308397bf53261048e5e995b87ea653e7309f3683f63b334dd2397aa5d6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Impossible (0x2c0004000811000000100000000000000000, 0x2109029140010800000000000000000000) :=
  checkBlock 8 8 16 0x4344faf4cb09b5a98e3f865af67a870878e8c3568c35985eb1c49d667d9fd3e1868b0832cd3e7f5ba541ce7f409861c47d9fc8330d3e065619fc9f5b8b705ba54fe1ec74874f50d5a8c72867d9e67f49d5aa34bc2cd3e3f43f5ce0fe694fab54605ba545baf53efb09f2ddf6c30b57eb9e7a3f65f1108b7e9221cebd4f84f6969527d661ba9b09f42820ea2915e9e55e0b788b0c738e7a8a7b1d43546e125a8e9fa56830cb342cb42cd3e519fa25aa34dd5a5904fa8e0e41d5a95a88599468304fcb546950e196c0e62e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Impossible (0x40240004000811000000100000000000000000, 0x82109029140010800000000000000000000) :=
  checkBlock 7 6 11 0x86a7c7facc3ce7ac7056c35e68e9ce2542dd4703146c77fa2c6383c9d2b3428e956a1a21a7f34c59adcc710d3f9a61fd3e3a87f5ba8d2ac30f2748b75188e87fa6cf26f4a90e0b779c342dd87030d37f92779acc1a69579b1c9a12aff39ce912a873cd5ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Impossible (0x240004000811000000100000000000000000, 0x40082109029140010800000000000000000000) :=
  checkBlock 8 8 15 0x2d44b84aad5363ed3ebd28cb31ba1e688cad034a92f03ed86959cbce1a6508ebed4659834cb34a9fc8b0ff459e67d9ce34d86a35684d967333ec7da557a2cc5992e950957f8fe7395ea35aa0422c2d596d35ea1a8f1d20e157964ba8e85bbec5190321d6f1d4a9fa23a953fcb340c18eff40e32fd5a91d3cc7e851bfd964aacc7d8a4c64318ead37f8971fa698e2a3255e6c7568839fed3385190e7709841368379859bfd96818c74aa2c32d2e438ff4aad42dc4abfe62fb5ed64818b7277033ec7db0e3a09f4f52b478889f9184bab417ad332cb35aa1c6387db1d5a5b845ab4fb2dc37a7d7a59a542d5964a91f8194923edd4cc619f69563a8dff43 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Impossible (0x240004080811000000000000000000000000, 0x2109029140010800100000000000000000) :=
  checkBlock 8 7 16 0x2b4cb1f60f314ac39e9462295027d5a52a8c872fc1d55b093085bbcc7e895569ba84a8d162fc4a907569fa6ea8c48d465fbcdf60a5889118ea54fd0874a89551ab5860af799968b039c452ac395aa425506052a2d5e4aa0de610606545a0cbf5493ea50711d51649c27dfae9425021f64d54ab483826a7c752ca9627b093ee4e1f6a522d521173d70a554608f7ea947e83abf516ad08b56aa4205f627b094455270a5587170955b81854a56830ab4a1254ff92a12970957fa7da62122556a54a5c4aa7d96bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Impossible (0x240006000811000000000000000000000000, 0x21090a9140010800100000000000000000) :=
  checkBlock 8 9 14 0xad12a6ea2d0917e0f28b2555a7e9bab308b16695a5af422c95569fa5eb1c2b68e9197b0d02f54a9b2dca19e966374429ba9b284ad4387eaa50d086a0d16b5284b30b540966ad51863b4dd269166212952b61a1f6a522284ab58e12ab315ac715a4d92b0d2b8b3254a310d51936fb166122b32f4959fad69226d1f1167da8ce90c77dafd5e7b01350a97599525282a54a79419ba1465f26cdd568fb059bfe5a2a5f6b71477d8a5d352d8687fa5d8ed33852ac3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Impossible (0x240004000811000000000000000000000000, 0x210b0a9140010800100000000000000000) :=
  checkBlock 8 9 15 0xa309dacd3e28d6f1d0874d92a0839ead4ad2545567b0d4f85aa044c56a528a5add2b1d0384f2b52950656a7cbf51c5c0eaa931c31d3e2dd86952fe2230c16e952fe9b0d91854a0c04f98e871dac8b702ca0c9a16e4f98e3a27c9b56d658695015a692c98eb202ea54b24dd6586a32fc26c16f2341a567a5195a28c52aa42a29f268ba52a55865fc462efb0cb5ea2e09b2857ad32b42d438942bd6987e97cbd32d66614450e16a2f413ebd9fad5a68b88bcb42b6634b6192c05bc75864dcc62e0b54fb4c1ba654db0c8b63bed2a1197ea941d64a48d8645ab4fb23add0465a626e46ad3764a204955a916b3030d2a0a14ac76869fcc5f691c5d46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Impossible (0x200004000813000000000000000000000000, 0x42109029140010800000000000000000000) :=
  checkBlock 7 9 13 0x10a9904c9967a96ad445ab41fd2e3da8c4dde6146d58c86a887cd4d395ce52a3842dc959c92ef345c34518977fa1a9f025516b73689923234dd2f3233055a83dcb4e909b5b8f337632ff09b749ab0551c0c979118285092ef34186ac4482bfcf31fe79a0a06f87d0e229b0ff2b8f3106853fa06b720ae14aacc10e9b88828e6288a334d34dfe255c2c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Impossible (0x200004000811040000000000000000000000, 0x42109029142010800000000000000000000) :=
  checkBlock 7 9 14 0x51adcc70c7464ef7596f2f088adcaf050b74d8828bd4aa6da613b43bbd0509782a55660f64e4b781a5546ff0954d9165e887255de414939114167ebd05ba2cb39cc344be1a21e3288bbc26dd205ba8cda4ad650596c0cae1df2f07d9bc44fd3a426c879789b7490d51c64ca4bc25d0e1074d51c650540bcc69946e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Impossible (0x200004000811000000000000000000000000, 0x42109029142050800000000000000000000) :=
  checkBlock 8 8 14 0x25cdd28420d3e5784f89f3f95e3bd2ebd4d825ddf2f3844bdde4abfd661d23bd5e9b04b9fe8777accfa518222bd4fbac5680973b3caf53ed310a13e6b21ce95ea6c7783be772f17ae14f875a7c709feef43acc7f9ce20d0e79a8cc333262888255662dd46ff0ef5995e5b8b751c44ea27c4c51981bfce75e8375472b0ff8ca5a5bc0e0a28c5998e142f33ad7a8302b9ed463cc82b85661670f3cd6e950a5a8dfe16f0579b769e0ef59bfc51b9ce1041af5361072f15d5ef399a2c05745cdcef4d88b1ceeb0ca50b4d3e40c2f65ef35784aa2c10a4acf5052b9cef307f41b4d6e20a4d9bc1fa8b5e90a8316e79835bf46d22ceb9782f4d69743bbc3ad0e07b4dcc50a8881b4aeb745a556612f96bcc7fcc4e70eb9ac443fe0688b74368f3868ff989fa3cc17de70321a36a7cb38cb554699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Impossible (0x20000400080b010000000000000000000000, 0x2001029150000000000000000000000000) :=
  checkBlock 8 7 15 0x83096a263a82a5c08399c3cfba182265a973ecb529dfe3de0a799c47987f9ef514260a25420c2f512ffa8a5c8f5a8ad21a215124aa9c9d15998a22970a5479ff437d9fc4387da3ca54297a1130f4b87ba9497c060a2b40fe8953af5fe274a503da9d334b96a41cbc5f16a28df617a890bda49fc5ea9d2eff79c6413a7f7988709d4386f5384ebdca790815ca79ecd62e0ca9588a0ca38784a93b030a580bcc1dde644bfc7f8f33fc1bd1240a9c7720d7a52c6410f339888711f4494ebd296224cdff0f4b818cfe1bd0609a6f4a946a70a79886f43e22445e622a9527416d4ebd7fa5df6a91ee08fa75068723e1e2549d829031159ba0ae908f8ca756a4b412d8ea0a6fa7a3f0341c4a90608741cd53b8fc3d2ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Impossible (0x200004000c0b000800000000000000000000, 0x2001029150010000000000000000000000) :=
  checkBlock 7 9 14 0x8c96d126f17a3a83aa24c618c3ec64853f4de9725a404978c87ecf47ec061e8311f08325e7aa94661e142879a5091e6fd37425dfe1424ec05e7192ec840833fd44a13484ec063305037602fd26e121f66e9fc25dfe9b448485fe9707f9fd2e6f285529521e21e137017f9edba50826cd27d1fe811ed2ea303aa765e18c17a6f87aa4fd5089b82887ce44dd3f11415f6f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Impossible (0x20040400080b000800000000000000000000, 0x2001029550010000000000000000000000) :=
  checkBlock 7 7 12 0x9741a8413af314a8bc44e9a89fc43d4a25612889d29b0f31e5d288a12d307942825dd33534e068c83a52a7b1fc977fc7c1b50a4189ca540f69536a4241a6cf20859094632f70fe4789b529422943d84a9b54a6ea6cd33c84ea0e3301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Impossible (0x20000400080b400800000000000000000000, 0x2401029550010000000000000000000000) :=
  checkBlock 7 7 12 0x2064b98c1e4c63cd2e1bd06a903ca5dfe0f72f106e91e5e71910626d123ca32137112747909d1e4deff9c8790718ba22284f283548a91e44accc12a9b979191e54b1109b8092aff4bc3c3de1e07954cc62e22f0f1fb1526ef7889e67fbec908793f83cbfe3211109731bfe5e5d0f6951fd36dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Impossible (0x20000400080b000800000000000000000000, 0x2401029550410000000000000000000000) :=
  checkBlock 8 8 18 0xa941c3c6ea32ff0fd69bcc1f6ff4a9017e90f40c4ac04fb6986ea5d123fc4b9067bc3c879fefb0379e50a16d2aa101126f1c8f4a1879f625e660df0f3edef2101ccb54227da7015483f65aa134dd209b7baa4891219ea5c1ec634d9e411787aa6aa45c4fbdcf2fb0a35483fa6cf2d322add3a5031d069a32ad0d38ab7497449421fa7b0fd7d9fd2a11744a6c225ef190f2d3428f710d32a6ca934c11f0f3c88f215a644ab48b88590820d0a9b25cfd284f2dd348790d33ed5aa937423c9b4283ecc69b5692a5110f3c88abf5bb170429ec6e9069b87843e2f3d7d95c3fdf669bcd031113607b799a450c652e0f34b9a6694641fda65081f6ff799a52e5d90827e22fb7b92a101a690179c641f65b40ca14a8406227fd251d4bbf403e9be9f039e8fb8884b98de6d31ee819f6808fb43e220e54bc05fe09f0f8ba6cf2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Impossible (0x20000c00080b000000000000000000000000, 0x2001029150010800000000000000000000) :=
  checkBlock 8 8 16 0xe103550e612a54659843821e924f8894a7f9c2614d89d0289850e0de874e84ac441fa652b9351029d27b8536a941c3c06f54c563a20c10ebd5485ea7d3689888ad13abd2963228c17a4e9bd527e8fd0a9979bc5e91d54cd5aa2f42f4c2a9216228705e9f483224c615a5ec450e9b87a844d8a3a6cfd04c4eb07a9a8ea92f53e0574dc3c20c896a8a52b69a9f02a66e894faf622fb13621e8ca6d7a27ca50fe1fe895ea6c45502404f2fd8e840c6427e931513e09fa49e47f4d8618c912858892f11108742c3c7f30a6c1d31510b1122a7f9ba7c818838ca3a9d70ad420d3e4449bc8536284839a89527c16b013094a6aa0690a6c23a615a946e13c82b486c3c52a7cbd3fd36166952b44da94ff5127427566e19c843a7427d4a09d809fdfe52e6a5710d5a8b34ea0e3305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Impossible (0x20000400080b000040000000000000000000, 0x2009029150010800000000000000000000) :=
  checkBlock 8 8 14 0x79c6487b8516419bc7fa0e20d0a11984bcc26da6ff4bc84385160de831169b87a1c26ad32d61a1a6e1839217f8206631d0ff9caf425c8754b5425c9b54b861e9506aa861e23c8769a8c04dc3d0734cd3214660a12ab510e90cd505121879ba82c1c2a5fa4660b0370834d5321026da65ac84febd28c1aadd8cc15ff1f1e607ea1d42a90895a95281294698b552ce63a0d346506f324a870a19a7395aa6e7da12955e828da65ad2d190dd8ba3a23ea94a9470341dc31516a2d40873e92ad312d379fea13aaa4898e8b543c2325d9792a69bcc8c83fa6c34d3e89908b543d2aff037a256a10ea93fda71d5e85ec64294bd8ca5c17a6f8c8e27ea843fd66dd6a84dcf421e57a99533fce420c7f23c479a672d303fd4d2f28c660b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Impossible (0x20010400080b000000000000000000000000, 0x2009029150010840000000000000000000) :=
  checkBlock 8 9 15 0x4ba94d512e1ba43d664f942956a97a09779cb54afd1334a81fe694ba857a82b4c51cff03937851a55fe4fa865a2544bbfc9f6981363a79a5d4a1429722e875eaa452834d2a54a0d3e04654a599f4b590a0a9727c52a2e1a65aaf642272a582a6c5289cc1426e0aa52d4d33c952957f9fc28c7fa5e5a25421e9b34cbaa32a4b58883ec6440cb23fd36a36a84b88345c643fe423fc4bcbd363fda6a10a98e91706d4d8699b5524bc461e871e60f69b5aa557a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Impossible (0x20000400080b000000000000000000000000, 0x2109029150010840000000000000000000) :=
  checkBlock 7 8 13 0x9b09b3da144da5e760954d95d7a54825e869b1aa20d7aa943c4469919598438f30f1364fb4d52e11a61ec756aa221a65aa6c0feb5466968b5ebfc5a85e8bd9cd2c3856a0f74b69bcc6e9115a95225aa952bed2a152e1748254df2d0955a9ba81051bcda66e84d96a54a55f7111fe20da64d917438d307f9fd2eb54a952bd3a42328328c954dd2e464868fa0df0396aa4bd699196eb851315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Impossible (0x200006000a09400000000000000000000000, 0x2001029152000000000000000000000000) :=
  checkBlock 6 6 10 0x83549ac0893590733978a14ac548e8a184c042333b868226332f8a81bd0644c843f86f3d8a141a56029f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Impossible (0x200006000809400000200000000000000000, 0x2001029352000000000000000000000000) :=
  checkBlock 7 8 14 0x25e1b193ec1c213e9d8ca0e5e7d87ebece14ac546a8d58296a18c474833083d9e55f0510993ad4fe7d84fcdcfb9992e12afb4662aa7090bf4ba0970e295378f6894256a106508a727ca593ce60a1069f13e9d1274fa9c13a834f94a13e52d4d6a6b1fe294a1224d59c8a11f4894bc844f8a52447fa867297c163301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Impossible (0x200006000809400000000000000000000000, 0x2001029352000000200000000000000000) :=
  checkBlock 8 8 15 0x8abec588fb48ad44f81bd12b5162fb48abc7d827df6ad58a0204f9ac809fe4e425fa955aa5c4a87f3783cabdf60619ba041e5123f52a6f061379fc1e5f6af0794aa7d6a105939fa8c884954de77cbd2ea71624143490158ad4fe0692c56a6b4cdde213193ec8693d7dc541d66b13b19384a920ac41fd42050d4e5e6f446321431982c053e2545aa0b011d407d3fc64c61d52a5485ac64fb4fac55e274319fc971bc25f194b93aef2bc1e489888de7da7c8a8274970d99827dd33d8282aa744e9fc97232ef2663a53a75a7d6b3b24e1ed5e7506306d31952465fb2f3781be332f7780fd979b4565d1fc790f274c64404eb368fe3cc14fb4fa854e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Impossible (0x200004000a09400000000000000000000000, 0x2003029152000000000000000000000000) :=
  checkBlock 7 8 13 0x77c7c152ef8aa0287080cccb53edd60838fa760a465c29f04bcc3333ed425687d025c04faa912f8aab4d61029d4043587da04891fd3a8aa0257050aa4c250d6a0fb330693f82295d12b58a8a909d50c944e84feb29095d128ead602874d82250e4ac54224952da7425cfe4489b09d90c9450ad50e26e0a4ac053eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Impossible (0x200004000809400000000000000000000000, 0x2003029352000000000000000000000000) :=
  checkBlock 8 9 13 0x276f720e0a70a7c0835aa9d3e20d5f1722e29c53bddba4b89708927692bdcb64ba1d6aff20e4542254e4cdee9b13da3897096a958a0e2211958d1cf78288aa6c98827d5293cf54e16b3108f37a22a958a0e2e0538a754c8537332c5fefb0dd3ee6613687044c45057da7cc604dc14f72f2220e958a4f3d4060a9f084b741fc9b74a13051bb335393549ca958c5d06eb12f4656a4b9ba3dd03829c229420e0699a3c23e06a716281a1e2e20610975a0c8bc0d622328380c1408325aa5628a91982890a22b129e2efb4f809b43ad5058085aa6dee631257b93a374255ba8ca0a6f26d4e4fc0dfecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Impossible (0x200006000c09000000000000000000000000, 0x2001029152400000000000000000000000) :=
  checkBlock 8 7 15 0x11909f84a0cbf0fb4197ea3097cb52e10327829f6146a104fa0d3a3bc97a0ca386c6428dfefb99a9c14e436671941851e3309041502a3318a94188c9532d7f9dea74b87fa5c9f07f4b8814fa0c1fea999a8df6274a51e44253a529f6436671909525e8e5284bacdfee15fac40fd3fa95163bd462c4224f6a71fa9f053a7cb197a742c61212f84a669d90a5c27642a18c836ce42ccf7274644e89d8c962a78281b4f3170a32cd3b190b30b3379e52a5293a27612fd5fc04162a3978a357886ccc9ac24a74f840a2c4253aa32c44f84ec650286a9e0a0893f90a414b141a7c0be7952a2c475124e89f529fea37d829cba9f0404b27952a0a43a2c4ccc23bd16a3509174147911743a94244d69f15e830da1fe7b1f6a548a8d7ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Impossible (0x200004000c09000080000000000000000000, 0x2003029152400000000000000000000000) :=
  checkBlock 7 7 13 0x1052fd8b1742427aa73197e41499a9c3dd053297ec54d80757bc1e63530a97bc444251958c1462818a852a67b1158c5d06fb1361f6f7318a704ecce5f190a74da330511145d0529e8efb41bac0e1316068382892bfd2e3fc465fec5274f77d9193f4415c2f71163f5063aa7411781985061ed2245b157ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Impossible (0x200084000c09000000000000000000000000, 0x2003029152400080000000000000000000) :=
  checkBlock 8 7 14 0xbf053c658a4145fbdc90c5e069b04b9baa74090e14e973ed620fa445f74921e7d97f3309158a9cef628dd163250c55fa327d0893d9521bb33315194152e50a9e3e26cc50fb0f23e9998aa113626d0e3ab741ed3662afc254c20ea7b0dd8fa1cfa2c54e9780853b74a124a0873e9e5c22548729d530f030b864a0c27b3eafdeea30a914edd2fd02136bf0a72d9ec878f83f9bc29e72dd43c4dafc23aa13797e51936495334ba1e02233050549364a99892c750e9709770afd62b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Impossible (0x200004000c09000000000000000000000000, 0x2083029152400080000000000000000000) :=
  checkBlock 7 9 13 0x20d470f88905928dd2fd0f06ebdcf7393e84cd46c545841ccc1066d808c512e54a0cdd8480c2659c9f5ee1338c9f499a2cdd77a8c465de13e022a43ea8cbf08ccce1e9758ace5e8716643d0e3ec205463748588a2451aa487953335382fd370310f3dace020a97da0c14e835489d8287b5facc14ea9878a97da8d62414a127afb20a266a95197e871f65f9ed8b17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Impossible (0x200004010809010000000000000000000000, 0x2001029552400000000000000000000000) :=
  checkBlock 7 8 11 0x3fe2ebf15e315feb512e07d4a92f475f89f2be068318a45c3fcfaa98788ca744151930b148c88bc3d0e799f50611962ccd2ea313a2763201073d4e9bdd317828970871bd52955facc8185191f178784190d4a93ae94660acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Impossible (0x200004010809000000000000000000000000, 0x2001029552410000000000000000000000) :=
  checkBlock 8 8 14 0x3fda7153ea2e8904b9f6421071748b1445e1e828ff6e8799ff33699169d0bf7986e8225ff0f7b9f5463747f84abfd0f9991e9d69aa43e92d4647fb74d30699f65a8ca262a0dd3ea0deeb309b429224092a1669b7b8ff0812562af306ebfd36d34e98ab508cbccf61de1a71f7f9e606d5ab4c979ff153ccf719043a6c8f69996a94e87b0613e87d0fb195fa0aa37b8ff45c11787a8d1681c140ff3da667d5199645a5c8b845cf6ff3cd46bf62a9428de631427b1162bcd6a116f30a579afd0309d315e6b59684cde67ba1462840ccd3aa30cb52a5c122a362afc0bf7fc55e6b58c82733b309375abdc28d165ab160a0e92556a28d13150a3798204958ac0cff5aa75a69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Impossible (0x200006000809030000000000000000000000, 0x2001039552400000000000000000000000) :=
  checkBlock 5 6 9 0x3fc1de813e885538a74bc644183da154f05088c5cfe8481f5071709daac2552bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Impossible (0x200006000809010200000000000000000000, 0x2001039552420000000000000000000000) :=
  checkBlock 6 7 10 0x1090f6439f51129c8494e3eb1480c144247f9dea756a5c107094094a0afa6c563229552111869942951132a44848a988a0d8afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Impossible (0x200006000809010000000000000000000000, 0x2001039552420200000000000000000000) :=
  checkBlock 8 8 15 0x46512254a745414e8588a12c54f81e54e892455efb1f61026b628225f69127d5e0be893143fe3293826a153efb2554eb523227c84c9d197d83f9ad6a204a50e319232ff202ef53a5c328fb5683eabc8aa7c0b2b52b692970b5438fb4b8b53f95ea58c90d12d8b9f63e96a910fb4552242a7d8abf17e1fca93bd2e1fc1fd6a84afd3a0fe1ed5ea717e95086aa5192ba7484838c6484aa53a424fb119849f70d0693fad52e5794e4ba384f69afb03ca7c7f5ac04e91019ba5e49c86a741fd7e9729e8f1913a4648cc248ac056aef05a9f68cd250d4fb14ba18abf28e8ac643bd6a1f417e8e9d8cc248487d8c89d5498afb23262c15022fc54c5c435193f86954bec4f89f549dea70fb414c29508cc352211742952fb02fa1666bf4153ec510d8c88ec9d191195fc34fe2033777886a9c8a8174d34942a129f62ad62283 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Impossible (0x200004000809010000000000000000000000, 0x2003039552400000000000000000000000) :=
  checkBlock 8 7 15 0x3dc232b541bac8c8cb5a98a3aca32ce5e8724232c1bc639ec9c56b16128081d7474197e041ace7aeb37c9c59a069ecd5d3170889e5192320f78ca74752d4e2939111bcfeeb4183fa149ebec1d2849c53a1f7193a50a2058a8327a10aa7a3935424c58bc0d9622ee9464c5424fb51a7c08c9bd3f0581896b15192a48c80fb1d43aa4ad8783db15f6790ef53882bec1e4f6a721d8a0899aa32713bc1e4ea8290ec556a5d4610ea90853fc1413aa914f1943e7615a7f82854c740f27f37ab50e970ad9283aa749754afd66ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Impossible (0x20000600080d000400000000000000000000, 0x2001039552410000000000000000000000) :=
  checkBlock 7 7 15 0x2320f6af5386d80a2c4e8f2027cd73729cd33946426e7f2be72539e5160f34d15e4fa2d46fb0ee29c4e4d27f0d21a4fe9f8283fc650e0da7f2bcef0db013ca844b429a9f9cbed220c3174383dbed46bf097afd0e5189ca1cfa222a31fdf60693f882903319a5226b27d4ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Impossible (0x200006000809000400000000000000000000, 0x2001039556410000000000000000000000) :=
  checkBlock 8 8 14 0x40ad68ebf3dc64692a413e878c8d2d31520ff2fb4c7f2a5379ca3205f439ac09f38a04d6a35fa741e443bf62e1ac25dfa0e3193fafd6a02fcc26b4bccd175187786b5a8fe7d4144386d3c92aa145c0480812f9ccf64e8ca7cf212b157d8690fb3fa74792156a0799ca032d2d4389bd1912f8aa32ff08cc550196bbd2e20a1fd6a3f5f60ff8298d2e6906b979013da0a0d6b5414a14fc641fe6e21a694b95e7d8ff1fcef2bcf60daa10d611c635090b3727afb4f9e5161fc12e5e9707999a7c12469379151399ea663f09125c926f9784661a8acbc4be6669779ada6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Impossible (0x200004000809000400000000000000000000, 0x2003039552410000000000000000000000) :=
  checkBlock 8 8 15 0x45407b5fc568609f5398a31542232f729d6a5b20a20a635396a9708fa1d3a62afe0699a6c0df052d429cf2c54542d536f7318314f2a709b7bad49f81b2c4658a0c30131426ca91f4d61364a985ee0f754a1c9162c3cfb3c8439f52511911d90a1cfa4ce22c54b9051f6910c5488a94a9dc82a6c136f73ea2e7da027b040a74f7388815484cdf69162a7d7ea312a2a410ea990ccc0cb4dce492aa50f1d4153a15311099c76427d0cb8c90590bed8ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Impossible (0x200404000809000000000000000000000000, 0x2001039552410400000000000000000000) :=
  checkBlock 7 11 13 0x1426937a1a4e5023a66a7f09aba5d72703ca149d20506d313a0ba6d2429d24420d0a699a41a6958ea42369e54e0276b3392e9644464e69820d42a72e9e56b01069a756a7da222fd02143010a7888539165d4e82ea2d424081b53a5d24434d7e815ace4d22062d57e813fc2729d2ec06320693684194e6d50cf422c5fa74ba48cd4ad44612c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Impossible (0x200004000809000000000000000000000000, 0x2401039552410400000000000000000000) :=
  checkBlock 8 10 14 0x31462afd3729d1910650851ab5122fc34e6674ab53a24e7ead47fbec242b541b4d4e29c6997e9d2860221ad309afb143010a76997f351a65096a7dbfd8a1334bcb40a97fb162ebf095418a97fbec14eff99c844585d50841947175f8a91bc41a9da7013a4ea0a76998a4ce4274d54113318a94e62bed031d0a30fe957d97e10e5fccc7ea543f632b58080fb3f9a6613cad415337999a72105f5aa554e16a152a10286728b20e6eb50a15ab4d0f590a99b88a9528941841995a68ca8c17d0606140ad4ad106a935afd8b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Impossible (0x20000c000823000000000000000000000000, 0x2001029158000000000000000000000000) :=
  checkBlock 8 10 16 0xc69b25e9721a4bc1de5e9728d527ebec44a1e0bd31cbd362f5fab50fe3941fd2ebd0a94c82a512975e95b2f8c85e81cd4f210774ca8d532f1fdf609b3cce429c894b8c626409b9e9e4c64bcee42a903f93d2e53af40c66f4d84f4b94ee51064cd2f4b932b387c444bd369a8106579d9fd0fa184e632465632f0519ca561a2431110f4bd073559a0610e4bc644b83bce5361132109790a64b58ccbc1366344c3c484f2112a73792e1364b93cb3879fd7b0502ccfebd0a95ec854e519362b456c0c4c91953af440cbd4489cc0c4e4febd4d9be0a40c81a6c87acd6aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Impossible (0x200004000823010000000000000000000000, 0x2009029158000000000000000000000000) :=
  checkBlock 8 8 17 0x16613573aa52a2a536a720c25445cf28f3fe42136a71055390e6f0a95386ec5d054dbfcb70325e3786eb85192756616b0d073c84b5a39194ca66bd074d1e6a51dc25aa66954795245c17b094a9fe40b9d050dd5980de7990a3c995ec640de952da420bd449c5cea9539cc20e3a09942536bd43533212b330837c750542a022227d09d4b6622f62270a0d52444e112a09970a0c8cad51f0d23aa97d87da647daa5051159186ecfd4e03e913498aa02dd0993a4c2b54daf44aa0a4eacdfe0c70f3fc4c82d9c4e62127142c843fd2a4caa4266952261243c7fc54991cd1e5488cc2446656ff0a987ccc54a654ebd739fc14a8f7d81e4b54795e0673853b9c6ea6c7f22e39ccd0207f132fb3c8731fc3fcf299739f552a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Impossible (0x200104000823000000000000000000000000, 0x2009029158010000000000000000000000) :=
  checkBlock 7 7 12 0xa754c5c11e3f516539530f8ba9411e875a9ba133217faf4295524c903146a950e46206a510391a24a1a656a023d36b55ea2481a65bb1d0a36e92f0a754c5c548a91527f29d46e52f61f1113a1fe9d1fd6a1b54a12e9d4f85a93a7f59816a8945a6e2e11e9d09d9d84cce5fe7f0694e82d5fe7f4c84fa728b1fe7f25d129b04ed4e7297c657b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Impossible (0x200004000823000800000000000000000000, 0x2109029158010000000000000000000000) :=
  checkBlock 8 9 14 0xa9047cd62edd1179ac144d8fe137170957e8a54d85754c44f24d42248131a6c7f6e8869fca90814d9532310d204de1471d54cbd2f0f090c45fa26428e5f1d48c1e52e449325192b1154bec254893989ac845661e1bb0f4166abd394fe0959aa044ba95fa0ea474992fa5c1466584a232f1fa256225e85ec244ac467e7f09d3f83ac751107940af4994bc3d52e71114b84d8b34b8ff113c87f0a937a5c12b4d9526f4b8ff1145d2a1d43fa6488c5d4628c0e6872667e7f22e4caa40cb2f548fe8cc2412e8b8ed1e1d2970953092e549fe7efd025e5ebd2a4b62567f2a44fd7a54a2e5b4a93f45d470f73ccc06f3fd532d3766212afd26c4baa6220794abf46326d4a04ab9cfe549f751088becf2fd1fe97c657b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Impossible (0x200004000823000000000000000000000000, 0x2109029158010800000000000000000000) :=
  checkBlock 7 9 14 0x9f0bd4b825d031d12ee14a88ead5470f052bf51e14a54c844b952246bd849fca39f854af65e25c25dc25ea54a387b9c8887eaf484a22ad1c2a30798881f52e5192b3f7097aa973888aa40a9739e692bd7f874947310b3394fe54c444f8374b54abfcfe097438feb54d8fb39c9754af4255526e88ea5e0683b85122a425d368c952a50ea07f44ad51943830ad52abd091a5ca3818a973b853b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Impossible (0x200004080825000000000000000000000000, 0x200102915a000000000000000000000000) :=
  checkBlock 8 8 16 0x4bab40831ce425d4583ec741f61e79548729166b18cd31cc45a7443911778358ef231cdca975a84450231b9443cf288aa54e991d609947c842f827a05054788f8ba0d160eb479171710f458434b9e5521ac1326b99b4c0a998bf666970991e42a5fa88c85061fb334baeddea5020cfe7d7784d61f2d0419961e0cb33889f5520e60fe630c67347aa54eb109953805334cc25952ccd172653d0c6459a688a9d0e26444532a9384032a5e668ba2cfb2c952a590810234cd4fb45a9517052c65a64ca9e0a102532647dab46320d629f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Impossible (0x200004080821600000000000000000000000, 0x200102915e000000000000000000000000) :=
  checkBlock 8 10 15 0x485524d60e2a6133d058c664669c54484fa4588cab432a9dfa0a932cf612099425629525c39a9e0a2673534c4184b92e6645647099f9fc4a93a4b8a58b916538a704cc25627f0485324ec5d064594ea9052c9506d39e93108334e129506f1325727506b11fa4667e106e191a3ae999c3c2554a4e89ac24425326f5886506348ab4a9264fe12b0f1094acd52eef1521522a4e7534582555a4c9fc2762a87929f62428b254871bc26a8b369327f095a98fb0ae378ff53a3a2a7348d4eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Impossible (0x200004080821200000000000000000000000, 0x200102915e400000000000000000000000) :=
  checkBlock 8 9 14 0x1f546e52744f4ae2131177a2e20e889fcef72890b4d4e077975068b4e870a227d0855384195c29cdf3d3e9e41fcfaa323a7fa22398319cd4e9554a6422dc26995245c4ccbea9152d3839f64cc1dd46419a695023ae92fcfc2549d3bc5d0651aa61e10e9522dfe1dc13d9dbf6661f5a688a5c4b854bf5170f3113867a27b1708cd44e54d676fd22f1190a0c8b93a0eb354b932a377a9407d9acfd0e212424ca6307d2ba0cfe14a0ea9d264be5181fcfc3e9234ec2410a9937c5e1e83070cb4794c8ca4a87da55ba7f5481952a1f5326312a4c8264ba952967a054cf4ae99254fa4d5170779ac253a831061e4838ba220ca7d3fa8ddeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Impossible (0x200004080821010200000000000000000000, 0x200102915e200000000000000000000000) :=
  checkBlock 7 7 12 0x8f2b8839f4c73d22a23dc21c2614543a62e90932651273fa2a2646170a0d3a4555a9f2424c841c5c4cad6221f413b2741994b58490999823cfa1f56b113851925e16b4988c262aef0385f7334184b62e614783c9dc329fc4467a991f64854e3f853c5e2a22e692053b99a3cfa484909f4993fdbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Impossible (0x200004080821010800000000000000000000, 0x200102915e200200000000000000000000) :=
  checkBlock 7 6 12 0x39a54145fe99af407f40c266631845dba11731cf61274a542a6e97f815cc73d84af4e7351333f81c62a7f0891d51e4c9cd7b1912314dd6266bd17a530ca43d7a3e98cfe22e570ae950ff2b9f47fb743fc9218e2a1f5323ecff47af4e6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Impossible (0x200004080821010000000000000000000000, 0x200102915e200a00000000000000000000) :=
  checkBlock 8 9 13 0x48d3aef037cc521a188384aa424717428ef1238ba0d53330a99aa220eea913aef918dd0fb6eaa4ef132133059390954a2abd318991321f6dd31aa4849234caf45e911424faef419fc0fe634a9170de084994ae3d3e98c8493b8ba0c4ad1721ccd52eb0997f899c24e1266428b81fe2299454ff3ed171328ba5f33548549bc998653ecd40c66f97bec133193a68e9ac141f64ba3bfd7a730653b906212634a821e32828f2815687f90c6320d7a26448df63bd32834e88f1ac8b9521adf684c8c4a87f838a94c8854798c38884a14266127daf5520df3d478fe4080fefb54c841532399a6b094ea0dd69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Impossible (0x200004080821000800000000000000000000, 0x200102915e210000000000000000000000) :=
  checkBlock 8 8 13 0x20a9522612730bda8882af4e6919fcfd28c4464645d09445321238bc84e943d7aa90a587a0a849094455226afd02050ae99ac15114fb4c1fc8b84856a2e228e8fd445a6394888573987f51aa44ae1e88b4d32088badca45c6445c862552efd11e10f114fa1ed35287ea7d1722c45cbc48cb70f08b3f88b54812e4b9f9fc54a7dfa2a49fa2ee922e1e53054c251e3f91716b3f7e9cd7b3313d3488b34e227488b254e5528ff04abf51925ccc97c8d7b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Impossible (0x200004080821000000000000000000000000, 0x200102915e210800000000000000000000) :=
  checkBlock 8 9 12 0x15251a0517352429910f1fcef51952116fd3ed3ee10a97e88bba61e0a947a2c07790cedfaef4b80d68345c8425dfa874f89f0fd7798546a50872956a54840984419de3587ea2d1ea5286475fa07740c25deb54b854c243f4ef3590c21ce132a321de54c24e19e8385124ca5ca990a0cd34faf422e7d4493a25b3122ee90a910932a554656c44748ff27546e14f828d6b173bce1266a95284ccfd44aa42551643a741fe3211e89548399fd6a528e14643be12b52a53a971a621d1e4f4954ea7d7b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Impossible (0x200004010825000000000000000000000000, 0x20010a915a000000000000000000000000) :=
  checkBlock 7 6 13 0x294b102c68b0d4c9e452845c84a34cc1424546fb04dac477a8cf2ff028d330d77a2e7fa1c28c4b4b2a5146990a34c84cc84cb17828ef232828409654a8b2652e20a4b5164b88bc0d5e22f031fd626528c2241fe8eb127496889025188b0da459ac8ba8cb152a0df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Impossible (0x200004010821200000000000000000000000, 0x20010a915e000000000000000000000000) :=
  checkBlock 8 7 15 0x103474af20623e3abd43ca508f5488f5e82161a5e9de1e152490fb54a3c9b0a97dabe0659ac4146b187882a94245ba87ac55e07954bed0508b3ca948e843d1ea93caf421417a912a492dd9085291ea92f420caf3ba45f6778ad2f45e886994bd245073387ac4df1722a0da9d478de07d37d3c72a3d322742c67e1129d47b762e87162264294de8b13ab382823d62a92940dea947af4a37d82654a8726c48532a9132b314a0de8f26e4224a7d43af5a6ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Impossible (0x200004010821000000000000000000000000, 0x20010a915e200000000000000000000000) :=
  checkBlock 8 7 16 0xa577a5cd304ba963212a51cbdf68b9fa83a7c22c4b82252eef919a66e8ef7fa2ea304bd2e7d448d34a9bab34384bcf26f08b97c64819257fb4c1fe7f54b757a40c979ff191fed34fc548187f11741abe1e46410357a144fa768e991d23a54a4a8793a41d2954796673042cb606afa3c5e0a12427aa91530d3b848a5606af091a3947528a9294910c67343cde0e6955789151c5cff0329232d20a7fa3823e07472bd2f37946123170869e67aaf22ea3529fe9f7d87f09554abc8f2cc132b3a7832a455f0310f91a8e40c733780fa6347c0d0f4d921112a904c9d50f31a555e59c5c51851a642651e37a2aa3c5e06871178183c91e3f946a98abfdbab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Impossible (0x20008c000821400000000000000000000000, 0x20010b915a000000000000000000000000) :=
  checkBlock 7 6 12 0x3facc2656647831c654e23c294d28e9629b0c60e69b1fd629914f81a9cdf051320da6f43d5240c3191981c953612a7f21d660699a9fc44aa50f07354c049b01fd6273a9a5f1953b7413661319192428ccae0622a7f21d66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Impossible (0x200184000821400000000000000000000000, 0x20090b915a000000000000000000000000) :=
  checkBlock 8 8 12 0x4e6ba9f07f9da9d1717645a941219dd75394d82ccae58a5f218ca6407f91aa41ce2e3fa6d625981fd0e58a6c48d1297963190989cd62a953b740a739c6642272274a7479cc26d3a26c6344a2c7f8289d112a70b353a2c539368e9327f438919fc2651e54c26517a99bd367358ad40cb5d2bb05152598574fa3b214c85da7409935a3d524f93b2113e23c8727d3b05928398449dd669901fcef533bcae8ea6d6ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Impossible (0x200084000821400000000000000000000000, 0x21090b915a000000000000000000000000) :=
  checkBlock 8 7 14 0x2cc4856b033ec4c8599fd19378909d3054656a0a797c65f6731313988ca9c474fe9ca54a94bc206a92ce6211f258cac5ba0571fca7a5cc448e3a819df39081a1d2f2b82ba3d6253c656a0f29f4bc56895929fcfd0fe2541de5743a25194d94a136872553ab569c545391706345a942c66a2c6329900fe5737d1c47ac6327982857132b10319e54e079989cd1ea97d84a8a54391e4ed334f0b3a3882a6c4ea1c8f34811ea937c8547254294de4cc16a60ff058ec9454beda6bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Impossible (0x280004000821400000000000000000000000, 0x20810b915a000000000000000000000000) :=
  checkBlock 7 7 14 0x15d365995226ca980a241ba87aa4ef2d839a3cef1070f4d966b1058bed5223dfa1cd0327858c8cb387a9c152b147822c9ea93f5f6829de4cc47925809fa84a42599a482c742453626c2469b27aa48f2450659ac61ebb09b58a025d89fa6ca73bc14e8f7e9de7322d6a2b4206a72c66a9b6ea1c4d9115893a808484e228e5b54ac48b29df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Impossible (0x200004000821400000000000000000000000, 0x820810b915a000000000000000000000000) :=
  checkBlock 8 8 16 0x1011521df0129cb326d2e759a72f2ec4a90f4d84b9ad5243da71d11e26dd63f921879012d51577ac4166978c81fd4e978a726cb558b744db4dd60d311e37ad5324dc04918977ba032f030a6d6ab177a1c12e69c0532265d6041ac5527e9a68929df69f12f4d8eb40c74cf5621628f5d88f11e4654e89058995123f91e99808f70c641d665d9a67f23c40e9f2313629c539cc29cb58cacdee80cbd0e1e42cc793f936eb3ec0fba396e060de919066108388c9dd6b112745a421161068b449bcd303f9be861853969a4e9975c053f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Impossible (0x200084000821010000000000000000000000, 0x20010b915a400000000000000000000000) :=
  checkBlock 7 8 14 0x59ab414a7907f4aba6a28089b3a63a6291116719053c64c545e42795693b0518a146c58b8991328f08b9bce6a727c62a8d52fb07ba6c147253b94f1981826d33314a905115919fc95265663dc275ee9945c518738b9330154b7451890a8d8a8c8e9465210aec53dd361fcc5465021153fa6c43a8dde1d28f10e3787f1cd3274a6d2ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Impossible (0x200004000821010000000000000000000000, 0x20810b915a400000000000000000000000) :=
  checkBlock 8 9 16 0x75a069b207190b574cf50113611f47449322658a0736e95a5da24255ba86a64c5888b584a0214a85057a568e4354ab57487495a8529c29d2aaf0e947a02539c4408e95296a56892abd0f4aa6cdf171660bb4a8a759cecfe8b82d4c65194e8112af70374c73526e2f0347884a8c20d369509937acc2d632136994a89959bde5e8704c9fe422330d103217d853cd456c4422e6137ba4276122128514e7f26dd33d11942c05d629c20e8e4eba5090a7a8c84c51d206b9194a8362a8e069f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Impossible (0x200004000821000000000000000000000000, 0x20010b915a410000000000000000000000) :=
  checkBlock 7 8 12 0xbb8ba6c15d164adee62976a329c485160c64dc0dee0c7035d92113629c9b81bdc0de9b4592abb206c53cc14146a95d94e28c9f62bec8c826e068f20428e028b09b8ea1d3a2068b2054eb51520a947a64fb27d8a26423b2123a9581a1d76d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Impossible (0x200004000c05200000000000000000000000, 0x2001029178000000000000000000000000) :=
  checkBlock 7 7 12 0x22e872dc8ba9445d4a5b8b77d82be2e2bd2e7b106b73bc0c4c829e430f17f17438f61329d29429632a710e26aa53f97e57ccc38511a493317738731cea526caf14a0d2a53f8164d6a52455e835ba2c14a79132a387846532797f87f8da22e9d08b9854711295070f4388b052c3d06991327914a4c86d3c8a541a1dcea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Impossible (0x200004000c05000280000000000000000000, 0x2001029178200000000000000000000000) :=
  checkBlock 8 7 14 0x1e6a52dd239c93d88d6c244999ca22244489ac848b18897d133709991858c345794a8b0b186a030909d91a65e605d48e065906d84a24b145c0c24d8183ac848cc364699828a4932e106b3de468bc0c1747e8ba651ee7b449330d084a33233aaa5f683070c351205d44952b17d8fd8484bcc24d081cb49a212552766586c8d3512196bfd3297045884c1417e12f345cc2834e81dd4ae110d7dce47989d82c252222c4349a0ff90934ca7b1fe17d0d3087ea5d227710d26840e470d3f4ca3aa0d32bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Impossible (0x200004000c05000200000000000000000000, 0x2001029178200080000000000000000000) :=
  checkBlock 8 7 15 0x3d98506891230929417512233234251158897528489956efb0a4936461e6bf17e41a42654647925d4a990fb45d4a136bf20d6e106af101509f64197f17082c7d062654245c48d22995fbcc45c99a4bfc416127dadcef03086c3c4461ea14384ca943c899509ecbf0a53ca1e2e40c81a9420e070522efb2064ca85e611186cbc22ea51861e81a0c45cd23a884c5d3a81afd6e8b029d32294f2878b88ba256e0774c8f3230fa23e9929e5aff4b88b223171fa7f94e8ba2287a1c4e54eb726542ef0897d9423eca108c9e532538c652a5c897f853ac4434fe9914a14a653f906539fefb285e61172fa9414a9929e5e888a708cbf4ea29cdb11132a587a0c25e8330a12970a77f853bfc14e5587c463a29c43e2e43d4f117ea850ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Impossible (0x200004200c05000000000000000000000000, 0x2001029178200200000000000000000000) :=
  checkBlock 7 7 13 0x3fa843fbec3fac410d79a0e327daa43be461cc778485530f4162e834382c4fe83415e6099c6517210834c935102fd43962a973a9c285528488310d82943233d8436328314f05798a90f3528a90f3173cd19415028b73abc116a50e6a726cca29d42b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Impossible (0x200006000c05000000000000000000000000, 0x2001229178200200000000000000000000) :=
  checkBlock 8 7 15 0x6b7d94280a2c20ca197c640fb369cd06102832850ea9414434fe081869093ecb67305d399fd06b104f995ce4d54227c435524fac5054182c4994f994a1048a0454a7e1a25efd405de8339813f2b8ca132f2728c952e74148c87ec653e739de04fcbdf70d3bcd682a0c9ca3282952a145a9c3c8a7508464f282a841e5fae74587ea94a101fe32a5458a5509e442607051ce45d094f94eb141abc212af868fb4f84255e0d29952c3406d3ea2e4f5295f030849cd629f41afc42425a9c4b552b186a0640480a6509132a782822ceea9052a2d3f370ae0732a61a8bac5053fa0c84827d172f2c63213e22e5f0d41a9df611657cbc22d528741542045d4b0d3f90a3991781a047da124ca7d7e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Impossible (0x200004000c05000000000000000000000000, 0x2003229178200200000000000000000000) :=
  checkBlock 8 7 15 0x8297eaf0990998ba851990909828715fa7c27e0a22e435fadc8297e2fd6e13ebf285322fc2fd6e4ec1612485090a990a842129f41afe2e9b22e45d522056e8184367288964548a94bcbc1fd6e84c141330d4167270bdc164a98183849939825cbd234bc36662a44450a2e96f0d294feb14f854c5c7b0f6bf1112c85494a29ce6650595295242a0ca197909829035fa7c3584f94f2f0a535a0e1a8ba06091819069f2760a45d7eb7458b11629727cb70b12dd02818a5214994fafc3f96e08ba2cc620b3942606269953f370b7978fe266152653fac52f10d58952f74fa0c1ecb78691754882963192a4994fa9d36fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Impossible (0x200004080805080000000000000000000000, 0x2001029578000000000000000000000000) :=
  checkBlock 7 8 14 0x1fe429f14e4f89f0af42c850541a2c053994b5959a51612b8c9124ca2e0a5897e4444c840ad6228b2c5def30e62d42d5169929cb172bac3866a8282ba6420a5d52abca741888a647f89953c85de284708fb90a65cabb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Impossible (0x200004000805880000000000000000000000, 0x20010a9578000000000000000000000000) :=
  checkBlock 8 7 13 0x2d4122b53992341c15174d95b47d170321aeb0fb4889f4c87da44a145c1cd22750fb4fa943f53e8ba1a998884192220c41c0d327711d2e83bcbc9b4c8f68b14a274918ca1222c2ba0d329f8280d69b72ad49f11643cff45e5a22e728ca4403fc5eb641925161dc834fa65c2a30a502450a7f41a64399068186899106424488918fa3a993ba8c5291740a6e060694656a84a0c4dd222c506434868fd2ba44434d223f0340a0d6a730329853204262a3b3ec8a7748a8d3ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Impossible (0x2000040008050c0200000000000000000000, 0x20010a9578800000000000000000000000) :=
  checkBlock 7 7 12 0x3fa7e721166d3943ee1a1947377a244e5caa1889a43681c4fe9f40d214ec144161a1dc86a0d3e06541a7cc23ac405fee50fd88bbc3ccd60fd88bbd069f399053fc27e0b1f81a64425de1113ebbd127293e27c0ca834f984123359067f4f880bfdca7311f41c0d32b107f2c8459acd210f9584dcc4da694ea3240c3f9071d0e53f90e4197422cd69d0fe459de4853a41cf532e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Impossible (0x2000040008050c0000000000000000000000, 0x20010a9578800200000000000000000000) :=
  checkBlock 8 8 14 0x7f8a723215f2d0fb19488d217532e158a6c0574fa85062128ca44895887b0574c93a53a3c18d22af0e1204b2848734ca7d170520a20b0d0b188a0a9f3f82e9fd5e20641abd361324f98c4d93e18c4c9ad0681b848b831c0c834fa5e57c1516fb21aeb11d3f888a64a7778e102e9a516811063fa653e20c14f153fa2c20470a228b34bbd0e0af45a3b0308b958818c85184826cd68b1cd329f8282bc464fa81489328326c26a1a0d3492128cc3421a8539a64712328141a7d62f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Impossible (0x200004000805080100000000000000000000, 0x20010a9578840000000000000000000000) :=
  checkBlock 6 7 12 0x1328eaec72872c0532a311d51bcc1debb908265097ecdd0f14e13739bf532e551c444ddf6274106514891e6d8494e133218e853bcc020cbb37819b61220df64ca6d3f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Impossible (0x200004000805080000020000000000000000, 0x20010a9578840100000000000000000000) :=
  checkBlock 8 7 14 0x5706d53bbcd61de612ed4658c3c22d322644caec854be1a1329f22c454cb175181fd3e8545562fb0b128d3214a8b45c991162228b26445c751790aee1e0bb90a64af13d90a941fc8b4c95e395214f9ac265ca8195e242af1fd3eb113e91872a1b2f207230bb48c5e5a8ca8df6e104cc341331f81a7d461469f2bc8f89f53a130d58865102b109ca9499214fe27d155195e27c2153e7f13eaf58c35f6f305dc3c15ea397c5d1622445aec588a722e329cbcc1e68b3fa5e14a7f2ed5efb8681fe2e6504c9632751c34a711952932264529333986bcd3e4245da64a51620b1399dd324594e3dc7c475168f0a3309f645abc045d1df68b9654a8483ed46579951222c0c25732a8d324249953a7e0705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Impossible (0x200004000805080000000000000000000000, 0x20010a9578840100020000000000000000) :=
  checkBlock 7 8 13 0x9c933610e19c9c404ccbd470d05dcb5124be7321829e64bc9792f9cc35218887115f031173fe4282aecf370d6c0fef309951c34117474fc0c4e89d25a8698cbb4484f9ad332182845d5e9b01326b9ea7de690a2c1332125f0d9ca2aa38888793e57a6c7b70cdc21b119c8429769b28d321471140d2313ef33fe32a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Impossible (0x200004000805010200000000000000000000, 0x2001029578080000000000000000000000) :=
  checkBlock 8 8 16 0x84c5c2469990a330d1328487b832a5c834c96b21203194264611786bee2252a7c2662e25afb4192e0b5579ee06097919e443ad5de10d3da5c4bc1e67f233dbec40cf643ad5ca1d438a943dc8cbee5e972d53ee1099c865a0269a47bc863aa90f6fb414f22a4395c2fb10182a64a7088aa666828549e5054c94f1d044a7e6653ab52e0449c6067723a9f0892663ae55abfc80853cb47d12d4f8889355252c342229986a1305418295c32d4448ca124444c94b0d41a7c524fa418ff53911294633f8890d28894a834faa5f6404889014450d9198c194f621a329850639a7d6af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Impossible (0x200004000805010020000000000000000000, 0x2001029578080200000000000000000000) :=
  checkBlock 8 8 14 0x119919ee064d40429e3281121848969cd4e5f88cc352141840beca72d499426069f041c34f60419853248d1ca54f8970775aa3caf015eb5919f64d20cef1716a4c9f69f81b84394e64b88bafc972d6064cc27d327316a4bc0d4e80bfc828fb043984f28494a1052493d328386832c541fd118ba06bf4144cc9da9e1b194087f0fea709923eaf86a0613252c34fe830205f684c34e6bf10d21b113fce63f89d9fd32b54f83fa5e52c3420cee4f899a9d5e14b0d0967d3fbec7d857c5d0926506438fe0ff173ec14b193c902610fe998688b994a4c25193eafd52f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Impossible (0x200004000805010000000000000000000000, 0x2001029578080220000000000000000000) :=
  checkBlock 8 7 15 0x96a655272b9c232818288baa5ceaf21a12e4b4ca89908a3cfe328488bc441fe2e88a0b2173823b032d8fe5aa2f47232a570a7c4084656a9157842489869fc086934e685538e248932b54f82161a7727d7e39c39a04434fe77aa42442589181a64ee10d1f4fe9954afc2127dc3473bbc5a85fc36328148abc2fce617f1120410a409847639abe6611717f0d30ccc86c2410939c3666fb2d8133118690273086a163284abd6a069328e65d1192e85d888549a54b0d3fa7d06f3049cf2838b841bcd238c890c3dca7782470f41b9d5203ce3291418e73090a8107d73aa55e0b582c640426473f4cbcd06a93957eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Impossible (0x200004010805000080000000000000000000, 0x2001029578090000000000000000000000) :=
  checkBlock 8 8 15 0xa5277199082b4e24cd1c4654a8382a2c4ddee1072d13a4c8349c50241c1516b505757873c7488c844456a4bcbcd616a590633597c20672449c60a08588ccc204b27287b569cd7e4440e7359ee652c90a8928e8ba0a88902b509d7b8d61ce5b1b4b2a541888ad42d4e699a07371ee3dd6a5289e834dbec464e75282662281cf56a15a8b26e4de3273932b520d0e2d57ef313a0eaf34590d3dd324b452bcd177d84449a992248ca960a0ff56852c3456bfdf65922486a652e3ec0e6697fcb5050ff7dc644591ead07da4483968fb8ca9426820cab11869fe995f84ea64710ef4e8e2ff4456aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Impossible (0x200004010805000000000000000000000000, 0x2001029578090080000000000000000000) :=
  checkBlock 8 7 14 0x16a9b0974582fc973eb948ba2d5abb0779cd1220c973e813a892ed070f8b916036a74ff77841e72ad729a445473779ca795aa8c12182975ce438731e643a2c3fc872eb9439d16bf25d6a48c3d9e6830f6bf25c2f9ff0309b2e8fb419035a97e8b07f97df61f4399ecff4b83c9ed0f4181cd0e7f9756ae50f207b3ecb52e0ff1748d2f3fd6aef51a643fd764d877c3cf20a379c357e0bb41a642ed32579e443e2e45d765fa1c3bd765f946ff2b8ff04b5068b57bcc22b0d799de06b7fbbd2e25a990fb2fa2c7fbbcf25fa8e5e11f81a640bb28e06834c917050ef519034583e9dc77aec9d4ca5c1469986afc22cbe3f828e5a59090c8e06869e55e5f87f08b2f8fea307920d2245abc3cd02bf9e9eefb3d804bc850679a2df6af2921fc828ae8fa1f214181ff2d4cc844861e7977aedcea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Impossible (0x200004080805000400000000000000000000, 0x2001039578090000000000000000000000) :=
  checkBlock 8 8 14 0x9790a7ca90af27cea10590a2eaf097909529f41a2c445de0a7829a53e5f88ba455e06982a7c4cafc3bd224fabd061fc0cafd98bbd3946422e7f3bca73ca0aaf2223ecfd4b4d2035996225943853ce42066b19829529f45bcc13941c85160a790a2c1067945aa55e5fbac14e659090503c9d505264972e9170f24c9fc5f43caf214181e4999ecc4888f2143114cc85de0f27f05f4c845dfa995f8f2830750fa7941a2c2181b53a7d419fe8754aec2c9214ca222655226b214441073343aa5764f843bf44cc844cc449c89ac15218ca7d4ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Impossible (0x200004080805000000000000000000000000, 0x2001039578090400000000000000000000) :=
  checkBlock 8 10 16 0x40a0ceb21053a2e2f11053cad21a9844c85070503be22815a81dea72d4e605d36a14a90ca5aa051607f32810cba815a942692267b11439355f8038a04a1accdd6a53cac29e6b19029e7b3995c460af311d8881753d474fd43c449c8818c92305538142ef88a1c14f2b9cc156ad301e552971527f27d4e0fe18c7335ad427e42bf45840c44102b588a1c08b35cde730522e206228287ebbce6a703ec4552bf7992113390b9420e42a94141028b54afdd61fe7921c3f421f3935a05218888307d43c4552a72d416a73889fe3d91190879a9e0a9f699111478e85d88c8407382974bf90a748894eef1117e823f2188a3a4f53b943e87d888831063fcfe7d3c8475fe790c60c6793ea9c3e93a83438439f40518b95e22835faa57699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Impossible (0x200006000805800400000000000000000000, 0x20010b9578090000000000000000000000) :=
  checkBlock 7 8 13 0x111047d46578ecf6272274fe51a65064bc438798ba6c7b20c4dbec3f93a9940c3423a9d3e8774cc0c1fd4607f8bc741ac9e45cfe994189f89e6b1114062e7f4d845cf31d21a80bac7fa1ad343aa409d2f96d0e106a38b835a8df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Impossible (0x200006000805000400000000000000000000, 0x20010b9578890000000000000000000000) :=
  checkBlock 8 9 14 0x9951c0caf04cd5e8b116a786cbc05d519949d2c9024bd4e9f04653688c342ba598c8d29f9ba0207f41c3423277418419de06a34c822cf66d0f69b8759ee330d0d213f1913e27c6945ce61a09f8c9b6068353c14034a2e0b2b4f8195168a9e428e5e40c741fcaf2f87f27c34a9d17058690509f8a8a782c34a98c80539a53e8b2be730510d9c89f54a2a45d0d41a8e22fb08745843bbc0f27f8b81ecda7977a2d4e1de830accb4fb3ca0a8b57826b1945a1cff0da7fc153ea10fb3f92f54a06054a6662ef5193d2330523a870919c841c7d158ccbc2fc0c1fc4ca1c8a1fb2f3488788bbd4e0b64da1c81054a0d4620a693fbec0ff3982821cda48cbc544a3058ca9d3ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Impossible (0x200406000805000080000000000000000000, 0x20010b9578090400000000000000000000) :=
  checkBlock 8 7 15 0x11634d3ab53ec7da2416aa12742756a53c0d352e8106a15ac0e466909ea8c27656b52e93d91a64264ca41824517370fbad9c469a0d6a57a04050ad66f3909ece4d2a79587da242269a2650669848902695a9375fce61b11069a9cfb2d5027f88126e9953c4cad44d53226a7f699225096aa78fc649189b9766a8884ea8c16a8b1069d226066d14f1105fa8d3250841a84d32fc913680b29951a0d3b359ec2501 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Impossible (0x200006000805000080000000000000000000, 0x24010b9578090400000000000000000000) :=
  checkBlock 8 7 17 0x12f10e21d4ed30d38c89b8bafc4b5a648d6a509f605fcfe6f0d4082a5fe87097a9ca334b4c51afe620bf5093a691425faa4b580c7481a1a10b091fe9d699422a413a5f418ea3da8d7e0a35ac0c40da626aa750cc440d6a6991740d7f018ea640fd77a0434a656a07554a7aa105250b37284d28c8fd4c8a104da2d0a39922509a4073959769286a64265393fc8e7ab506d54850ad4a7778264a232943370814cad67ad3438535394f61a4355222b170e6a941bec328549961210d2a4ca89244ff7d91d3f532d3041c34c239ad54620c10b355095b094344fe1afb0d2b50e64343f45a8cb0d3086954a0d321d49948a8c4666a147354c8ad849f65a88509bccd1f34ad4fb86b4d7f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Impossible (0x200006000805000000000000000000000000, 0x20010b9578090480000000000000000000) :=
  checkBlock 8 9 15 0x2b9fc0ff3eb4d0e7daa448d117d9351359cc15114188497c82c7cff819a607f30a84fb12f1192bc15067d96b0d09b9068095c20e6b1f2fc0d1605d84b4c328459a56a3d9431177844632831e43e87d43b4d52a31fa26a874f52f6980eb9cc360a7904be328295d1d27a0c445ded34087783a95d4643a0c79109979ded354a9c09e5d444329ec1070548c0d4611d69a0d0240413b0d0793bc75d640424c45036984461a1d62e4e92cfe830654192d26675c75a61f4358d31111134c74fe9b1063f89b08cbf6221e63a832ba8d52bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Impossible (0x200004000805000000000000000000000000, 0x20030b9578090000000000000000000000) :=
  checkBlock 7 9 12 0x25c5262f0303da5e064fa9d0115226426c8787aa4ef3c8779f49f2322327d549df1108e98d5218c809ed1177a652e09b8bc0c13334d262e25df69f5fa8c29d220a3439367d9e410d0ebf549debb17e0818ec85113e8a97d83da5c9b0a35f8974790ea9051d366288bbd32d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Impossible (0x200004000a03600000000000000000000000, 0x200102917c000000000000000000000000) :=
  checkBlock 8 7 15 0x1fe465526f23e1d5425288fb9d3a83264388389454a20d327f1093a87fa849d34a5c3a93234834945017f86e9d55a264a3a02ff445428f03fa95360ff4da253a4c9421f48303ba2492a111241a752e5d1fe0ef1d3ec43cdf11908454923fcfe9712e832b54a5484b93d0f3fc264721ee221c5fe8f509e4385364784652127b9ce141a0209ac760f3f044cd53a8883888988a464ed55194d8c70f54a1c21ea123ca53c8a14c81fd4a650975093b2109750c25ce2844ca3c9b0c626d4a7f7fa542561e23c83106892564223e838c84ed3d4e61f53808465367f1ec4f4fe1fc9d87a3e835281b5364a9fc225ba4aa3d5b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Impossible (0x200004000a03200000000000000000000000, 0x200102917c400000000000000000000000) :=
  checkBlock 8 7 15 0x26c06f74b8505569422945094a1ff2121d331d3a447814728cb51ee92255a1324f0be485ba874eb8414e898f82263e9d2b5c21373f23ead295d30536c0c25a462b5fe12150c1dd20e61fd6eff242808e6479015b8a70c236a3d431d4c8454f203f9b4ea79909d211f879fb2173924650fb90bfd4a1fc3f93d2261b0f3fc21e893fcea528ff0f63b8ad3aa24a50a536a663f2113207f4ca9e3e56c244967e2960e3f9cee907b264963bc060a9503796f0f908fb09ea76423cc3d4a4c89929622275c214a296225f26a8890714b1190c7c6f14a04ed4b534e9324f908992952b0f738256431d07d41843e22833c92a995388fb843ca64a50444b3b861e7f93e42749bd363840959a937078e9c21331173cfc9581f5331d0af11384242e12666a9d4181a4fb1107d92906e14dc3d0ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Impossible (0x200004000a03001800000000000000000000, 0x200102917c200000000000000000000000) :=
  checkBlock 7 8 14 0x27d1f40c7494643b9c8790379a469903c9bc1bd3b0f9e810e3c9be9f03809d21f43ea1c43a8c87851c555a793a5020f20f28587cf5014cc74087a067a4d3c84190ea14043cc9a21e3232a043c84856e87d54795267a8ca02993e83ce427928d5b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Impossible (0x200004000a03000800000000000000000000, 0x200102917c201000000000000000000000) :=
  checkBlock 8 8 15 0x4444769e213352965e0ff4f04b2fcbe668a84666a5d28ce98fbcd0f09b528a129414b211e51e998e935043cfc1bcea8f2950a2263ee94260a056c56627948409b3ec8474a94998fbcd03030dd0fe8fa06999a81030d3f65e9710d749bc4352d2588693d367f528990b6a57389e847c0e02097bce573127b21408fb0631fd5a2fa054a7921ae9039a3e068790380a663a0739fc0d2f43d0d05bcbe5709095b9d123c8e72de120e70374c7c2761f0182a5414a5b4867a8093609b36cf53212342ba509039ba4da4dc7d2182840cf2132858892f21b114260b3d7d84a90a730749cd0a4394c22452c34a9c853a8314a12f5692a734090a1332ecbce909d979d30d039a653b21418ec1b4fd97bec2983fc4443a043fab420e3e106653c9d2a5a884392a3ccf41be1b2f0f24d41b47927a9506204ff1f9da6de69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Impossible (0x200104000a03000040000000000000000000, 0x200102917c200800000000000000000000) :=
  checkBlock 6 6 11 0x25606a908f4f89f81a644488308f9cbfc974fc142ab478f9594a84fa244da3c2253e4d91e957f90e13e8323cb52845aa563a06f47d4c23e8303f92e86ffa9a7e0abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Impossible (0x200004000a03000040000000000000000000, 0x210102917c200800000000000000000000) :=
  checkBlock 8 8 16 0x83378febd083978977e9217fa7c4f82249b9aa04991079f9ce87b85521c29b21e73a0d7a8723a0ff4ba24388de3f91f395e9520de1be0e87aa49f70a544a93e2047fa7cc2a3073c64ea14656d5486a07192a5e6106a928d322067d21a09e9b21a839089f51bcce752919232fd136ff39c0a9279bd364f82a502464fe9b224265fa54a0de620dcf2104fbcce744a557a13e832b49513e07f5ba54dd2b49651a24295061069b25d7a819bb19828bd09f204dd56887cb5521038ca043faf4bb210ad2de07051034f83d8fe4b5b8819bd529ca55c31f1464e4a98e83f5e683054a0e3a8ca1c07f4f91f392256a50a557a05192b3b86bcd070204bd2567e875ac0dc315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Impossible (0x200004000a03000000000000000000000000, 0x200102917c200840000000000000000000) :=
  checkBlock 8 9 15 0x2a454a6c28cfa0b739e87214a8975e9533f03a97aa94b84a9fd462543861ea90bd5a9fd372b04097aa90feb7258f61d4869ed467715216a6f4d96f0309b4a85b9960a40d11414bd1521053faf536650a956a05e64145ba5424257828eaad0a93892abd7fa7c7994d096bce631d3852a2322ddc2f38689727c3c84e5374b7f9c2848ad2d5ce9521d7a3ec2b546a908cc34955181bcf27d25b0d41d5281b844f8222ad285ba8f2a4979069f3c873a0cdd4450e0deb527d2abd44c5416eff4a812e79265469512a12f337f93ea93a812e795187fa8cb7448ff132b712ea33fa560a04ba55531d8190923243a12a10ff4b8a143aa4242f34d865099828caff4a8212f34fa5426cae3cce6995a9fc3fd3e4b85095263438f307f79ad52a0619c87390a641ff393092e9f82a257b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Impossible (0x200004000c03600000000000000000000000, 0x200102937c000000000000000000000000) :=
  checkBlock 7 8 11 0xda830ff4da3305136f7082a0cfb278977b90e9903fc3dba1fa7b1fe7f4ba5408b7fa6e0a3ec4c8e14650f0f038c8505879bd0614e6112a75136449a4ff13622d126f4ba741bc3a8e2444f21124ecd4e14450e8387887bddf6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Impossible (0x200004000c03400800000000000000000000, 0x200102937c200000000000000000000000) :=
  checkBlock 8 8 12 0x1018c9017ea7406f50cf50ea9082a8490a0a838c84cc65ba1ba95415fe7d9cc2ce1e1178793c0e29d225e70541821d1730a240c2890c2994abfc8292af36e9fc419023ee32266810fb24a24834d84666681285fa4bc47e32f3050a766a1e67f92e325d90844a6c2663f198284e8fb7ea6b090de43c7fc14dd3f8631bd36894aa5c22444c14de2a42a502434fe4f0de12b214466a2660a7d98d2e04b9326990a73350e64450e4baa542f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Impossible (0x200004000c03400000000000000000000000, 0x200102937c200800000000000000000000) :=
  checkBlock 8 8 14 0xb3082a5566213054f9fc1067f828419fd6650843e22795484dcde491fd36971fa0feb387884a0c8ca2420e1e8709b38646954b88920c41a5c1526f87a1c955090946411982bccfe8309b12e324251982a5c1cd0e4d90643d0505d41c652ea18fa7411f97a0e324643fa6430841984fe8925e0a2548904152a7f2661e07f79a749f8ca0c0feff4d89d829fa87889276329703fcc67f4ab756609721ce719082a2d3689105484878c84bc7cff242819bd364bdfa9d50c044e86f112971fd361127f1121334321a893f8894dc14448790f28970936fb4f831a3a2a6230f414389fa548a944a7c4dcc22230f0773ac85527ea02971034b882a1c894ea6d42f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Impossible (0x200084000803600000000000000000000000, 0x200102977c000000000000000000000000) :=
  checkBlock 8 7 14 0x101369037b9d2a10e9414c236a240e944b9d528294a1d22a4f23291c54c0413b1d908175fae7749c5422030f06992a03054da2c1ce95142891e4e61527b9422432b87a24dea7031a26a224a9b06f44a9c9925501828730f23798c3e8389e41bce2e954a2c53912990e9328f295739fc1624d4df51828990e29d132569e4162714ea6df643c0f2752b933190e98cbf4274e21c5d282a029b50a3c4a8414dea74484ca2c6f11250932638c8e94141f6b12494e878829351681a241a51640cde8c9f53609b284de4aa2dfa032a247973a32829326305395ac4495013e8ca10182a3274a9cc60d321414e94da94fe97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Impossible (0x208004000803600000000000400000000000, 0x208102977c000000000000000000000000) :=
  checkBlock 7 7 14 0x90b9c5694a80841a54a52b8ca7f0897b9090a744bde0a0a7329433373890b9ce214ee725c44c1425d6253b7453994ff3506e9fe7a07f44cf6020fe8328612908484dd418cb3d2866a23e50a2501112f707f418956e88b5095e22095376a7390871fcae41841cd62f091124e88384a231f10ef71699c84b90c060a9b0ca1953a0a19ac251122f014a9eefd06113641a5d624e408b9ac863e7ba253ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Impossible (0x208004000803600000000000000200000000, 0x208102977c000000000000400000000000) :=
  checkBlock 6 7 11 0x4ba1c21cb173a232b0898e8b121dce21e3e7b9c42254e405627b91f73c642c51e4b8892b434a5d0e9b12e203174452a0973dc45eefd08f2252e06f6ea3d5a1c53ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Impossible (0x208004000803600000800000000000000000, 0x208102977c000000000000400200000000) :=
  checkBlock 0 1 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Impossible (0x208004000803600000000000000000100000, 0x208102977c000000800000400200000000) :=
  checkBlock 8 9 14 0x12a5712aa51ce908a728612212b1294ff352741bca19a9055282867284d4e2222f094e4ca14a8321c4260a6f4ea6c13a6f368294ae7f1bcf204ea0d366f588184fa36a0c7943aa40b27f1bd5248d354443caa50e21c970ca4e54a919fc4266a1fc654dcf52a1114187931a1c39e322561215e22919fc4b911385366f58ccc2554a1124ec866a06d4ecd5c213b2182844c1444ac6231f087918b1888a5242596729b82c043846303698d4e891e47b37844a6cfd0fa44b85114b829cf24b98d0ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Impossible (0x208004000803600000000000000000000000, 0x208102977c000000800000400200100000) :=
  checkBlock 8 9 17 0x9b1527d25c990894d4a50a78e912a29bc21d5214e7921d12529b642294b128425d625494e898889712e6ea6dc20a7739bc9712e4dac666113212c44db84264fe50c14264fe22516439c2e78f8a11631114305808082a6e7663449bc29cf28725dee490529e54207f3e9e4a10795293530a0d320a937838aa5064f2c441a1c414de0e2a52c5067f4d8439f4992b43e90e9b0a93ca85165702a4e236c8506246751b50e105459852e02a642e7415064f07121e4282a2cde9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Impossible (0x200004000803600000000000000000000000, 0xa08102977c000000000000000000000000) :=
  checkBlock 8 8 16 0x464e181a5c1367791bec53b9c222957d841e6a54ba474a0b19385cf45052a6c9d41932137053750e6d1356e81529b254ef1741436899549c3117d8971352b8e6a71f67127443873275061f68321d4ea9385cf210819f6a1549fa3dc7daa4fd88881b7422d129d2b4a9709bc1374aac4a99a812ab18494b350895392e5694b5182832a5c53a64294ca957e89188332a5497232a72b420d3244aa444839a254e4c95a4d420cca56ce54b054567e7f0ee3ddc20a14c925210874b83a51644c0cde1b52141a6c7f828328a94392f35054cd519ac854a744ea6aa129e424a8708a52549720e41a866b691951974bf509135a282556283264a53fc15cf1f1219192e8286eb85051d237474c1536709b44d82c4dee14d5ba4ba3282a47213f60648482c6412334c849e3784ec85629b09588a3afd15a06991a2f2158b85f68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Impossible (0x20000c010803400008000000000000000000, 0x200102977c200000000000000000000000) :=
  checkBlock 5 8 9 0x59a049d1f4818791524f98d12112634dcdc408fa232b33a87958c94195125a8b574890a7cf295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Impossible (0x20008c000803400008000000000000000000, 0x200103977c200000000000000000000000) :=
  checkBlock 7 6 12 0x28604d6aa49a4cbd365244f9fd2154c8c2c66a978b52942d5129b29ca1484c61029b0a73c902631fd670f0894d9353fc141f64a1627727c2ccf24e818c9a9b2cd0214e632cd1223a4858c9418d123fc04a72953319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Impossible (0x20000c000803400008000000000000000000, 0x208103977c200000000000000000000000) :=
  checkBlock 8 8 16 0x7f4fc8c12a79a4a1b0f04be1e639a8204c6894d8817e843d4e449426310791a6e27663879fa6f54c841132f4d84f94323549fb01246e914e07937aa4fa1247e9e4b54a85d1bc1e61e4be325a98c4be327327d121194dac4a70a9449362329b25562539bc8c9fc1fa9b37846536b129c9e5a844aa4b129cc64bd670f408a104dcbd53230a78689f44a0258c6416d023c843d24c62474959c3e660409126387cd420289249029b1e40a7a4c3ca13cbf41fa81539151e4fa07b551e5121848950aa63a27c46512599347e8e61fa6572c0459a1ea74cc449090f4c89aa64fe086c3cb339107378fe894d89d224112778087f53a663305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Impossible (0x20000c000803400000000000000000000000, 0x200102977c200008000000000000000000) :=
  checkBlock 8 8 16 0x1668727214b392a622918599fca90fe95265fea72320715294f394641a54a9f4d89d4388e9fc9d4a89d13b3887fce4fe9f087ce4c621e639aa32a709c9fd3e81a6d122429f04fa56860b34a94a4cd0ca79c82c49f43909fc15d12162a74cc64f30500e2a9a492a4f1111632f27c3cde4dc1fa794164207337aa6232f538445fa445c2790652766e97a253efb112103449bd363a4445fa7926a06f4d9b602894f88c9fa7b01f5d24c9ce6a9503ecd4c618c7354a254e404808a94fc8c4e853aa49d90c3cfd04f98e6a40d3629c9d8cc143f52a2a6020e7014487e9e43e8e6a953c450ea10891faa1254e1438e14f8630b3879fe4f9d2614d85093a6f0255d27740dfe43a6cb30709e43ca1ce930a7cb61ff234142ce0270d2c4ec4fc4523a4c54feb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Impossible (0x200004000803411008000000000000000000, 0x200902977c200000000000000000000000) :=
  checkBlock 7 6 13 0x26ae7446663f0329118f92c5b9f8c70f0e74e911329fc328730ff2da048798c87888924b67da3e6f2683b903379343ce326380818cca3f1fd068913f3f90e1339188798c6f8c9342da1e3f9950208f9249a6f10f8f8fe6544a6c1ccca21e65025b9cca7541891994733c81d288926aa8c9341cb0f418fe2999502081999943fce73283cc76066f0328fe5e878653f98d12a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Impossible (0x200004010803410008000000000000000000, 0x200902977c201000000000000000000000) :=
  checkBlock 6 7 12 0x1070d274a3c11f87cd4ca478fe830ca375660fee5419e4146329d10fa1841d66654194920e81c8515465ba8921e86823f0743c83989951211f07435d295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Impossible (0x200004000803410028000000000000000000, 0x200903977c201000000000000000000000) :=
  checkBlock 7 7 18 0xe904cdff31349d26507f2c8f39981e71f2693d07190ff8cb748c91d3d91e4194911f01464b23fc3cd071940479c24ca9d1015a89ac3c7dbcd058484fdff2316b0574a548ea6a1031d16aff909d23cc121444928c9348f1e9bc831fc6911124ad47fa2243d0683996b20a67f07f7f9a410559c7c9a479bc63a18484de4919447c0e0289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Impossible (0x200004000803410008000000000000000000, 0x200903977c201020000000000000000000) :=
  checkBlock 8 8 14 0xeb0137487ccc3c8eeb30e93a8ca3c902a724214332cce222670f41dba43e0a08990a3c23ed30911305276196670f73873a3cb3097c25ce79ccc878fb73a0a79a9e3263039502599890982a021948f2129520c4068616d6695a26224161a04b6ea2432a3c23e023a52a8c9ba09540a24b67729c348226466ed6cb6b37f89920c3fd2a13a4b41d644cdba2127fccd2a4c84e92d07430958ee9529dfe16a82d0e135b7384ea0c41994374967f902891479590659829e8f2b7fc65e67f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Impossible (0x200004000803410000000000000000000000, 0x200902977c200008000000000000000000) :=
  checkBlock 8 8 14 0x1661069b3850e9d1334d832a0c6f03893d069b53aa43ed3a4143851e799084e9bc9b3fc54a9cb7030998c9c21bc4cb7470ad42a53a13331cd4e14ab9d0e1c41c60a7fb9c809254cc640926f7d82dbfc6f738494caa54e242829bc39e423fe66809c43edfe738829cf2153a671922e7385abece7a3b851e7304d95cde1cc1d2614aa029291e9b5a91522b231cc0df11ada9cb30fa2d53244a3248d1547a6dba29c1dd3659c7c4062305088cdcc2b5151539372233f3fd36dd799314250520b1f08fa1c0420e125a8834c9c20fa6909541a6419507094d98416d4e022622571bcca1c2654ea6d06a98783784ccca612da2a39a54991257f80cb354ac250f9e8ff8a8e68f1d208aa91152496c7944879478849851507d194b6a9998730e28f2a5064ca9dce7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Impossible (0x200004000803400808000000000000000000, 0x200902977c210000000000000000000000) :=
  checkBlock 8 8 15 0x9796c8f1114265e12a8173c3c06f88a561e7f832943093fdcf330dd40512348194c6890659ca94446567b3c9057484ab75053a42660b59044b7642749f66a7f101889f623ef31098f881c7de67f822496f38097642395113fd153ecf22cc3f94299113018284fdcf3374c640d27f4e8693e88e9bc69408809a44904f3f90f41a743fcc64183fccc8390a04378c6418379243f8c6819086382a24ba1ff234143ea25d20513d9030920ae90c640a252a9b04cbfd2f396b2888444ba4252b338793f7d8e9106464fe4c5093085664274cfe3e4662a5d07f9e4e94a895409cdce0284eb2179c6602fd0833a880924fa0a33d408730c6ff0de7f87fa23197e8299be1e3b21e7ebecf223ef3232ff08ca06128f8637fb9dd2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Impossible (0x200004000803400800008000000000000000, 0x200902977c210008000000000000000000) :=
  checkBlock 8 7 14 0x9d13ee91e414b174e8409bc294df1148ca5c5cf27fc3c4e837ce51213b4fcdde674821e89424ff379b411311464b379a0e3e09b449b44654a46512832660305080a1c924085b0998fc1480880a26724c9368aa55fe0927908190a6c3ca549979b74204f247ce225479528449e437496957f87311339036a267ae982889032c3d1287254e90952261edd0e98f874cf507059a82649e95c7c414e27345632109328f33f4ac1d26199c5c737e812d069d132790f2e908ca24b63ca1d52e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Impossible (0x200004000803400800000000000000000000, 0x200902977c210008008000000000000000) :=
  checkBlock 8 8 15 0x834e845cae4e985129b063418833c86d13aa139c6f1e50ea910e20d3638879425fa1126f0c687254799c888a1d53331068b9117ea3222e8754c0447cda416327d8fb7e837bec40b75361fa4da1c2a63a6f0414de57275121e50e9f3fcb703027de7375086f6e811f09998edce1cf173884fbcc2ac7c97c5490879a7c811bd0613b1f4c91547944478634493220dd27d041cbde67f84c913218290f018c82229f41bccff22efb050a3cff1d897c662a8fb9dfa27c319033fdd23a50613f1d43a845087ec54f2fb043c549e256fd8f8717fb9d5273 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Impossible (0x200004000803400044000000000000000000, 0x200902977c210800000000000000000000) :=
  checkBlock 7 7 11 0x21e25c731fce75a839a3c7fa1e12c8f5a9fc205669b9c964032975366f4b826cdf0182880c14fb4f83786f2c8e2328739ec71a19fc1950e3884d37a6d6a8920a25dce39e6a07f8bad5054d880c3c2d666e73edfb09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Impossible (0x200004000803400040080000000000000000, 0x200902977c210804000000000000000000) :=
  checkBlock 7 7 11 0x39e2a5b1ec3f953010809556a8f06f4488cb850106f4b8fe895aa6c3a8fd3984f20a9f4ba0c2670f22d3639d0f1bd521214d9a4485528c9d4465ce8e9be4a1fa13d2ee743d06087c14ba47a6ca93f48791e7e9be02a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Impossible (0x200004000803400040000000000000000000, 0x200902977c210804080000000000000000) :=
  checkBlock 8 9 14 0x831663f5420fd41c648c841c65e670ad43f54241b9e3e8b03f63f19419f69f073a0caa5248c91973a0cfb7e94920d36106b570a029703849dbf5e6838c8388389426f41a2dce46426cd29712e478ff87a32a1808739427120c1194fbcd06509cc378b3449421fd06970464e28b5a90314228efd41a6f1979840e32b57084c88c9fa6f509128b73c7c3f84cad49da5f197982d4de3fa6dff012ec840e28b4d8fe04d974de8b25c7f4493239e121fc4ba425a8fe834de321129f23c166692267a0995293c47bfe867f00ff2ea2c7f9fe866f25cd2087d0cde8b1fe7f25d129b11f1fea62724cd4d2f7fc660305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Impossible (0x200104000803400000000000000000000000, 0x200902977c210840000000000000000000) :=
  checkBlock 8 8 15 0x8c872c652e4aa94b31fa242f38ca8425d428c8970fd39a850ea90de05aa660a730909bd4220d3e1431f27e0a8b063598ca18d0e82a5e321670f07fc85421848face0a5a838ad52a232a111730c153e47a2c21d05444de40cca47a5d360a18793e3796c444929754a2409943ad4a530952045ce5364b84e4ca894aad4a52a62211f3925c264832b91ea52ce0a0734bc7c39ad45ab744de421374e4bb194c94b05255e60a3234644cad432844c3d2312339a656a272b352dba950993992e13e26c894a86952892ad533539cc15fe7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Impossible (0x200004000803400000000000000000000000, 0x210902977c210840000000000000000000) :=
  checkBlock 8 8 15 0x73a1c7487fa7c73829050ff414e930a6c995a9ba021cc29b88ad441acca9879ce7f0717f81baad70a5420d424a838a54e95aa6cde0c26f16a9b264fe106a10134de41a6c26aff379067f30c153e0733798475088cdd5a5706f1fdce50ba5528b0655a93e3cc41accff27c4b3f8b3708829348286f5aa5445a0d3613e4d9173709f329028354a5c0faa520c465ba8f0835496697a58ad4381feb36e848dff395a96408b6e96b4b7f827f31acbf5ce794252a1ba41c644652e3ec834f9421fc2b516571cd527907096add8186ec0ce74b8fe8705ad2e86738378f6b54d8e770a551315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Impossible (0x200004000c03200000000000000000000000, 0x200102937c400000000000000000000000) :=
  checkBlock 8 8 15 0x51a32a522420a9d4386ea1d4610e3fcdf0537536070a5cbea313623e9b4ba94ef031fe43c1ba693ea5c6f174384de4ca0c10f5bb75193ea1c70870c0d1210337bfd37054e82025d41c3d191218787d8c9e54a8b09b1fd121fe9b1fe7284850e1e7d9fc1fd4a9b3c9171321213ccb4fe7e845d367f3f5f6a50459654ab74188693a4d9fb090ea4747d529e443a252e12e711433f9faa326c3f87f3f61ea727e3fa3e036c84f6a306d88a02891118fc261eb76ea541bc9091f3fa229521c1bd3a529322233d2231714a29533213c81c26d9aa749943815ccab71179e89e98e432d4a83850f35444a51bc9da22254a5264e19a98dee8387845d32830a51b4fe7fa6c4b5fe8b8889fcf221b234440ca7f98c5d06950757fa2e26488a54893ca8c87bddf6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Impossible (0x20000c000c03000000000000000000000000, 0x200102937c600000000000000000000000) :=
  checkBlock 8 7 15 0x1fc18cf21fc7ea661a8193a9713640cf29f01c3053981d4c6794ba56423f49b077349321326544a5e1a1fe9b0fb4fb8606a312f4b9113f5f61fa9907d93663449330d4a8828ff0d1f650a653ea724227c90bfe3a40cff4e848623375081bd3a2154e3293c1950620d4e3f810755989c24f4e9129710614e4e9bd0e20c4ea1d2e51a848894e12e830833fa541d52e1d542a78e826aa727a0c0dea71c4952849e974ec840caa72789c994a54bc361e4e41473981c7523445f6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Impossible (0x200104000c03000000000000000000000000, 0x200902937c600000000000000000000000) :=
  checkBlock 8 7 13 0x10f529fc1a54213319528dd5ba741069d1e60a4b82ea9d429f03e9e4dd3f90f5294e29dfa13b394256e95041a94993c81854a794a96e05bcf646892660a16e891fa995090f0a73f861458e6b76ec5c0957fa6c4bde7194b89512aff275ba07f3cc150f0919fe1edd2327ea641fb07398fd4b87ea5d4ea12861d4998c87f25d360d2755b8dd7ea764243c3f4b7878fd2ddba61082addfe738bacc13b218c89f246b73f447d2179c654247dbb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Impossible (0x200004000c03000800000000000000000000, 0x210902937c600000000000000000000000) :=
  checkBlock 8 8 14 0x242a1166dd4cbf5051063f532146973751216e891fcfd4a8b70fe83095435353f8835ba24995981d46f439120ea874196ca30a397a5d530f12e45d4621a7f4f84461a7f0653fadc4bdfa994a86f1d4990653f902264eaa354bec10e9f2a421d3e4aa84e651828e332f4b8956e890aa490acc2a567230a990851aa646a11fadd7f87ea32b3037a84b68701bd0ea90dedd2d8378ea89424fd031a24dea94ba540ea950819aaa52e6ea8e1f330fd549663747eaa52b2cd0e224b74260a07ec84ea4c9cc0894a9532b2665a9707ecad2add09990a321332159c15fe090aa5fa0894a9532b4bcb42cdfadd086a0c59a5e5e12f0d3f64212ea951c6421a9f8cc15e71f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Impossible (0x200004000c03000000000000000000000000, 0x210902937c600800000000000000000000) :=
  checkBlock 8 9 16 0x7f081cb4f23684c65a9721d2aa907f8290520af309788c3d064c43cc3c43e22515c3054aacc41656818a950886a7c8100ea5f95a1b3326aa4952647f26d2e20b036ea8c12f21418ff1ff215982fa244b8e68320e87a850e43c7fc5ce112d3f90e112389bc1464627afd969d52e07325cea8322c485fa8750aa52a48421d16a127d4643c4f890bcd2f3fc7f92181a5440d0f1943d520f34aa432d465669703f5e72d4656620c3cd069525e8754a847f83fd6f394252a40c8ccd484a5566dd16e207094a844add3e0bb3d59c163e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Impossible (0x200004040803200000000000000000000000, 0x200102977c400000000000000000000000) :=
  checkBlock 8 8 15 0x2663f1109b9181d51ea37091f7b8a51213a68f3514a4cbf44dc8dfe970a358b7426c2dc26cfe479e4dda1952b1988589329b2ddfe22f3d12e22f433f46eadcff4f08bd0d627e96e484b74ca3c4c62aff8e8434feb111748d4628d520ba7f11ea358cf4f770bec4c8992dc9522c1dc9bc5c922552145cce221529525c2ca65fa0be2550b330979a9c25bc85150fe6e95ab10b154a321471770bee7e385351ba7ec45158f8890f2a912a90c4454a2a12a90d24a93aa94b11115b9217ea65fee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Impossible (0x200084080803201000000000000000000000, 0x200106977c400000000000000000000000) :=
  checkBlock 6 7 11 0x28c22d2aa52c4456961164f1f695142a3909477484aa2ca35287f589d43f83c9fc888e68b4a83c9fd4e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Impossible (0x200004080803201000000000000000000000, 0x208106977c400000000000000000000000) :=
  checkBlock 8 7 16 0x1090a54abf4294852549b9e62226439a54e1295fb2104abf66a12a511e4b18887e95d4b17087444e1ac9d2588992c4e1a2852c74708a19e9f443839a1d0650a764214a8309588a1cda12a6551909444e10a59c91270c841f4e621dc24901cceb1d41852a0ca1889b4be2b48b9195892170bec4752a09528c84b1465062c4f3113fcfc5289d9081f49d41ac40e945a0dc2fd9a889384a507d418994a87d255167388c7c4c63a0da9552912106895881d55a8b06f4ea0ca3708a5116132a5419421072321d2a4f0994190e4aa9c1234acc54a13f45e6283589940a127c84954582966b2104f90ac5069d9e82251653a1432a941f51622e9d4185698d4e8708ba0e6226622951173fa8c1fd2a07f9fa2e6541ac66646414a834ec845192a106895889d106872c5c3350fa7ec463f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Impossible (0x200004000803201100000000000000000000, 0x20010e977c400000000000000000000000) :=
  checkBlock 6 9 10 0x2149505f2dd2a7ba0c1dd2aa321e5b8de7e83e93c955387351c844b5fe839067eba4484f728c7ba0cfb11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Impossible (0x200004000803201000000000000000000000, 0x20010e977c400100000000000000000000) :=
  checkBlock 8 8 17 0xfd08510aa59c814b3d4a9fc42a2c870dea7908991329510aa72b622123a1a5456a1c8b29e2e7081466d529fc3fb84ca02554a63959fc2563a2554a4ca2c29499404653f8de9b7f81967b35202b713d90a020fd2bcf5014a8655ba942747d2793504f3ea94fe202655bac44352a3e93a12a3c95d4a25a951e4f70f2991ee9ea945292a22e614ea5ab19884954c2dd2ab106fa7aa6a52a6f7132254a514e852b8750a26f1b53b3d90c74529620b1429343ca5413d32529627d2bc440deb125a9922c9e0de9b22cca06599ac4f742819562571d44d4da3a84f8ba1c6f4eb85070f0ca12a770fa7f1361e4fe37bfd62224449d42642665a952942964286ac4fe01bd3b3d4b6435316f1787a0c0734a91275265fe798e87307d39a64528692962e3dc39cf426ac532831be220793fa1e1bd3a830653f888c3cde9b28dc2fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Impossible (0x200004000803280004000000000000000000, 0x200106977c401000000000000000000000) :=
  checkBlock 7 8 16 0x991ff3913f9c88f9de4209988a0a0174ca8958932638b9fc444ae8f7d858c452d23b0509ece60b0d1fa21a7f10a990ff01328f71787a0c4c905889094450506d45a642650a4588fc1426472573fa0e42e72220fea3090c05392ea2490a2f0982813531a2506329fc9d58b7420d4a2027b20e0a08bc3ca39ec16122140be6d3aa3ca728d32a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Impossible (0x200044000803200004000000000000000000, 0x200106977c481000000000000000000000) :=
  checkBlock 6 7 10 0x28451dfee7043e7add286131112e0a19a9d5d2a5020317879fd063fc45d07214048493d88a030f1218e84191f3d88bed420a750cc44f623170a2508a17fc85ce99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Impossible (0x200004000803200024000000000000000000, 0x204106977c481000000000000000000000) :=
  checkBlock 7 6 13 0x13d53c3c3690609e838f8fe21244b748387c1404b369fcf241a643f81b4ee7fc150f092329fcf21e4328da1dd177d9fd061d24907924c44474f274c14474f23e9053fbfd2ea50fe0869091f61e87279840264af3d8b9849e1947710584932577d9fd066e8439c4749058f9dc434c23b8ca7f3fd2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Impossible (0x200004000803200004008000000000000000, 0x204106977c481020000000000000000000) :=
  checkBlock 8 8 15 0x4855a471175383a4eaa77f95b054446e8ff444ad375123fdd2b120a23a12c20e2e7fa0a8891cda9c9e61e0753695a7973a9414b117d85898c651cdce4f480c14994448884ccb54a8310588b742c5ba870b18894a82a46fb0972e9324450525d624743cc450552b9e4205d31ac4568ac9b54a889327911158b74375624c94a4f6421628337622fb04b3c8849942ba0d6256841a654a444890ca20d621b54b3d4ce1ee78bd0c4b5320ca5d1f5621d32d4152e0ea47d5a5397488a42b16e8890895195b050e9829d482a94213172e84b4b89697417512dd41ac5cf35 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Impossible (0x200004000803200004000000000000000000, 0x204106977c481020008000000000000000) :=
  checkBlock 7 7 13 0x222891213a60f054dc08388976124484bc8562e70e9968829d5ceff21227305444b16e8959ec7d1d436a9d420a14c9124860a73a22225625f418248b27b07fc851239e12754bc3c7f87f92150cd5d21427b1e43a4921edce28dfe975289ab9cdd083ba63a7fa5d6271 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Impossible (0x200204000803200000200000000000000000, 0x200106977c401004000000000000000000) :=
  checkBlock 6 6 10 0x24305074bfd4a027a749b90b85ba272ff14213790a6c4f53ae136c7e0a6f0e1748266329d2960a27ae147418d328e93582bfe4238450a64e913319375fa97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Impossible (0x200004000803200000200000000000000000, 0x220106977c401004000000000000000000) :=
  checkBlock 8 7 17 0x8f4ca5c2de3f050569e4ea2241e54a5096e999e850cf40da832b54a7f14a15a6f0baa59d8a54c90e9b1bab7888ad274891e46e89ab74834e95a88c7dc21c27906e9bcb7a1a6e8909b3855a0dd70d4d3b1f04e94b534d96f0182c3c4b9018783f54a973a9010a17e9358ca5d0f4c8a106992a74a504dcae8a26c4da5e6b1f272464b74ec060aff04d61ee10de3760a8902e97d32414e137a0d3a12e7521e14987a0a573f84ca75fa1bd6e835287d13b191c44c8997fbf542e705296e83828990b790b842dd3213a52a0e72265c30587c341fa0ea4f87a949d4182dd3a4f6e8294d24c93d4221e03e95c654195b0f529327f011d4b0f3f91e9b384f202767b0f4db743855ae74383cab434a74b729415b374294b1112587b841430f9b9066e8275070f849c33d0a9a6c4cade1e7fc060b17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Impossible (0x200004000803200000000000000000000000, 0x200106977c401004200000000000000000) :=
  checkBlock 8 7 14 0x9b01fd0b0552a0c0c70758882ba46552a5c42848e428528d623f4b720b195295afb1234d84491e9d2945ba9c3dd1223d5a52a6cde1131d04ca3d363fd6f234dc378546728f4d851c856f055082468f4dc140df214784f60a8f1354e49e9bcd248512874e92351b85ba26c5b921829321ba37c147928dc28f7d826dba8f136e10509366d8fc1415a374fa9b9f882a84ad0d22b5c224251b75629b47c8c2c53615a51b843767f050519f53656ac51efb06ea8e7e3751d829fa047a164251ac47d70a5cef03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Impossible (0x200004000803030000000000000000000000, 0x200102977c600000000000000000000000) :=
  checkBlock 8 7 15 0x1331113af30b63f856a1c7f4d9321ee8509d8e88f97cb6a92dc8685d329174e94e7f41c3c1bd6e3f85ba0d323dd5a0e9709cd0f1fc1331f7096e424e93fa0d2a424265c2834ec1422f0f4042dbfcfe708709057fa1e7f40d36539351363fbfce10831fe7f194e870c0d32dd1ee1951187844506650ff3a8f2dd276320889950639a54ff0ea9d5492312a4ebdcf37091148c4362291bdc8c86ecfe22f30ba1d53a889ca6ebfcfe3fc415ee135889948ca9e1e63037a1c1950637c3d2d4a837c3d3aa911f82890a1e062549d7bb84761ba7704260a40a2335879e66309d3790586911415237b84b4dda4a0a757f8375ff51799fc475fe25aff23a7fc3d2a7989e9fc814eaa44a8637b837a5606e12d88110f448dd40832cfcfe951e63744161f3d3fa753697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Impossible (0x200004080803011000000000000000000000, 0x200102977c620000000000000000000000) :=
  checkBlock 7 7 14 0x5b0831ccb6a72221069539431a061e9714ea3037a1c0de9543906a728e1e41c29e46449c30f3fd2e0834484abece6a71fea303a9252a72a5c9b2d088a1c3a65a1cd12a72d85b1324aadc3cce632a9cfe1fe771fc39a9c29cca9921e87519f40e216cbeb73f92338437848e42709f64f45cb67f1cc0fb7f9fc7390a12974a8752041d6127321e4d40be732da463fc25219fa5d069d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Impossible (0x200004000803011008000000000000000000, 0x20010a977c620000000000000000000000) :=
  checkBlock 7 8 13 0x13421e83224f296896bfdd270c7441887087879d4438aa395d2709463a10f210dee110f319961a4bc7f43c21b2f31bcc0b64d3abfe5a9504908cc34c6812681f64d3a92421e6326a047f8e92d071908693f9030d79891cb41e68126c74466224cc4b4e27f79c35361d25121a65018c9275418ff2d4aa940be4b28891cfd0e0e2f311d799fce106f2ca1d3612f7dc841d54a7f07f87cfc1fe7ef3385069d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Impossible (0x200004000803011000000000000000000000, 0x20010a977c620008000000000000000000) :=
  checkBlock 8 8 15 0x2661a7f02963f0d3fbcc10e7d5187f132439f4855384cbfc1f4fea54d8196227d2742549d438a5254e5275371d03aa74954044eccd1f4381c2652ba556e45c0e25718c9e9b5396c18d2a4288512a5b94b173861a1847122270994a73e832c5ce14e9fd070f07d1c2650444ca96a54a5868fa833f86f12112f70c3c9ef708891579c354a0de653e88ba0c6f3853a7f4d87306f399fe8783298cfe223173cd3620c73195327d0733a8731fd32851321217f9d4de9553888a64890fe4484bdee770e6a71fcff3e9e546fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Impossible (0x200004040803010000000000000000000000, 0x200102977c621000000000000000000000) :=
  checkBlock 8 7 17 0x28e67311ff0123ae90b54c88304aad622991cd156e94a56845df7151122256a7351874bfc196228e90225a957f97426622265fedd4b9fc18d0a1d31d21e0e9969d5fe889752e56814e899ea425d2b41fd5b113fdce12e22e7388a9289265bb3506387a6a040ced2f0f909327483fbed0f0a787c85013a62e2d47ba6a26b4d3752f0f88856a8c749fd351016e9035aa65fe9b08f528309fd2a07f47a945aa6cd205142a0c7fad40b539b763f110e681c0532b704b89711d47c0d6a951d44b50a569a6920f787a0c5aa8c20cc29b3c843c319e4eaa307f2ea5c9b0fb39840e7a86cc4ca954483dd6b4907f1ce7a47e062dca38797432c3532e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Impossible (0x200004100803010004000000000000000000, 0x200106977c621000000000000000000000) :=
  checkBlock 5 6 9 0xe63f9bc1e682cae5a1c3234161a971053fe5a56884cce2ee722a81881a6d0596a1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Impossible (0x200004000803010014000000000000000000, 0x200116977c621000000000000000000000) :=
  checkBlock 6 7 11 0x215ce7f0e1399ee6508f3987db747d1c30d05d374ee9b086bed0ab73fa0c11e737096e041a3c9b8bb741fe5d5ba150d061439ccfeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Impossible (0x200004000803010004000000000000000000, 0x200116977c621010000000000000000000) :=
  checkBlock 8 9 17 0x14501363a8f12a5d1507dc74fe8183a9fc714b89780a74398455ce7996c20e2e8f0c6909e680a5cfe23c879fc51e4297708222e72d8de1071730a027f5bb742752e0c64b20420cc679a5cfe106971fc8ac5cf34d9035b87f206972dc3ee4a6ea3a22e7325d039ea3dc2b501bd36b52d8710832d9cee12d438a9ce618ce70ca379cea720c3ece7888652d4888b55bb762e86c54378ca2d48306520e5a5d5ba14fe4b429e42dd4146e8f77d9c4474ff95a6a2861ba491dc85319cf2b88831cb54326a5d0e7439e682b76427f0838e9fe1c46f908378c72b88a6c40ccae14052e8908f8ba0a39c102e78ba75052b4fe0fe4bc3c29c658bb9d059a8309fc455e6fb0ca28e7f79a469723f05079c0cb60fef348d054bad5360fe830754eb9c47d3b0523e22e5d43445e1a853fad56f09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Impossible (0x200004000803010000000000000000000000, 0x200106977c621004000000000000000000) :=
  checkBlock 8 8 16 0x5240fb2e9fd060c63884ccbe631d2e11d27f32a0c31a3d2e8503a4e2833f9461a41fe0ae920a79c652ea512e529058c84cc446f1193ea941d30538a5d154d84ca14829cd6eb52b46e856c851e5b94a47cff23d3623c2328f90a9411f213a8f380b752e2b447bec7ba5c0ff4d994ae1357fa0b198fb75464144063a7f8ff8ca6c37838d2dfe47adc8f8a325d1ee15ac0c0b788d25097d889115a4add095a80e6b55b937490b54384193de7193a4fa3ec47ad43eb74232b58fbcc465ba12f1979bfe060655195ae73744794e519c428df61ecf22d8455468f5a9fc568890a7569e5217d906014d5a7fa1d25ba9b04dd25ba41839a741c512a35aade2e81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Impossible (0x200004000803000c00000000000000000000, 0x200102977c610000000000000000000000) :=
  checkBlock 8 7 14 0x1374b4e52a792748509b3c88f18d4204f20ab7379368520a1f637a6ca13ca54b7030829c5061d20fa9520cc66d5082430541a7d03396323fc41c3c9793efb7e81fee53cc3c8793efb0909e52a42906206792153f054dbdc1fa793a62e1172d865829e4414f24c8797e8995bbec82874c5cb64c9173db9d2a09b3cc3c7e96e1e62e7fbec0fa99908b74ab9dca4441a4e93683c995070505ba14d28a82d994813cbed3e7f099465ee798f3748e91f7211f6fd81801fc74c6378f5363e87d8a144656473ddfa79082c3496e94a80eafd7f9e4204fe31847905fa993a5ca97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Impossible (0x200404000803000800000000000000000000, 0x200102977c610400000000000000000000) :=
  checkBlock 8 8 16 0x7b98c091b750e4f9f8de272f77fa6c4fe12143218fadc1ff173c9d226443c9fc0c1d5cf1731c2412f03749331f3de6a40440e7b094e486ba422f0f84a724263e7ba02749740f6a36e9213c8fe994d88b9743aa8423e063f9444fe0673c7c378ca3aa240a181cf4da3fa656e9504252a9b81836c0c0e6a136a64895b844c34b716e27274c349b4ae6ef33f84d4b685135379fc48632106995b83c9366f0174a67342a0cfef309b37909464ff2dc0e3e041a74e7218090d0fe13a714493231cd41e55a4493240d0d4850a9b03aa750d41c65ee9f084cf52a06d349d2851fe88a549d032a0d0a4a93b353f847cfe4ca149d8c9110e69927e87a5f091064be121067f448834cc7c90c056eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Impossible (0x210004000803000810000000000000000000, 0x240102977c610400000000000000000000) :=
  checkBlock 7 7 14 0x1fae70e73994605f26c652e12e89728fd43cb75981967a0cb3d1e5ce87bf51923301549f43952e226424387d9ce7325e7a1ca4f0f2a91217d9429f2cdee8509e9cdfa2029711243e024b8faa37281faff97a5d66dd0b7039cf552797d8a31461e4e6a973873bcc8916ee52cdba508428e73721edd9a8a9050984a99ebec1e4fe184e654b9dfa95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Impossible (0x210004000803000800000000000000000000, 0x240102977c610410000000000000000000) :=
  checkBlock 8 8 14 0x2852b09051924c24b83dcc249194fe891174484ae12514d44ae1240512dd4a93e9b07bc348942825cfe8911285375662b4166614490a8772c646e89eb74a14aa32fd07bc84fd7d90f0875bb756603ece77fd24f210e79ccc5720d427d073d24f2ad549a412a9715a22e957e8ad5490a214378c6951173f8878f9eead4d9e61e0f2548ca85026a6cfd3c8ca951174a92b45d471512f86bddf612e6515a2252a45e6a7f0f20f3399e52afd0654aadc25d463c90ea97384bc3426e667b8f712ea3549f4030a6d530f3c88773ab6321097ea5484a320e6890cab703ca5692fd8b9fc3e88498c7d4aa5c4252a44a8dba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Impossible (0x200004000803000810000000000000000000, 0x1240102977c610400000000000000000000) :=
  checkBlock 8 8 13 0x43e12b73f416ea181c045492e3763225c47dbafd025d47038fc64ea1196e92f1f3dd12394732a49780bfc8b909146b70e651bfd5272b9c87823e6e3dc0d4241850c8d0f0fd6e8fd7b946977f91f04eaa6420a3959671f8ca5c26e9f3985bc7e067f92e7ea8447dfe7eb75e73507dc0d0f54881a856e1caff436661fe79285ee21edd0853caa4a110f6e823d2a519b542b712e275fb33081aa4f2f798873102970872555251087c8c81549e4878a31cd6ea1054c8dfe3f5421cafd73ccc285fe1fb2f7da6e87bde420faa9206dd20628d6e6ea86031d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Impossible (0x600004000803000800000000000000000000, 0x1240102977c610410000000000000000000) :=
  checkBlock 8 9 15 0x7b3edfe37a540e64f378f79085652a4fcc55a50a02fd1423dc3760621edd4b98e4228d6e890e74389751838a0c44a5dee39c4ba8c4b8e78aa565a40c12afd399bc1cca34492e4abfcf20f25b1b4308399bcff3c8e29507ebdc9e0b6614aa75421f7030a34480e49ea12553a3cc3c28dce12f2d39dff330ff91838a7428c924ea5c4ea847987813b3da99bd237dbde420f32325e7f83925a4fc0cde1472d79a8602a91ee3949692d50bfce7548455528bb9dfae91061f52e738fb39c971f63e8e74392e12e7521def2128d52152e774813af73895a39dd2a94e4a207b26bece722e87ab47f818d2b213961e18c6f22ead3cc857da6c1e64d98839cc5ce74a2e242fb39ce956bf45189b42828e669b0f726bece756aa4f209b3cc85ba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Impossible (0x200004000803000800000000000000000000, 0x41240102977c610410000000000000000000) :=
  checkBlock 6 9 12 0x13a73087cccea47de641a5c10f0f44879c248728c518e6fd54a2e06d4495331051c5e7b09328ad0874e95aa98cb9c207174481cf218f9f632dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Impossible (0x200004010803000040000000000000000000, 0x200102977c610800000000000000000000) :=
  checkBlock 8 7 17 0x970834c95228cad12f96aa49573bf409aaa642e72f93e91c1c5a80ad458fe5f20dce4baa4b54388b0872d837a151610f3f4baa4b54a82d50e6151c3c8690f0a996a32970208fa8b41b9c8c90359b7409786c65020839ead4ad45820d32b5465665d9084bc3422e5a8cc0ca9039e432d7ecbc40dba0e790c3c13e614b856c3c8373cb5525bcd50e1ce87c850d16e4866a20e7ec85cea92d52a086a426e92a6f4593e89464264da4aad41bc4aa5e0eb30b38c821a4d459664f92a6f12add44ade0b1f1198680474be5b819f50245ad439e5aa94383f552e7374b54a85a9ba812554715025efb90ab4b54f812e837ea430f25e91bed5207dc855a6f04fa8c9ab525e0613541c1523091d24d28cad566f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Impossible (0x200404000803000040000000000000000000, 0x200103977c610800000000000000000000) :=
  checkBlock 8 9 13 0x10aad02e9347145a6cb310a818a35b92e50d373fc4593e59cd4dd34a2428cb744966990a37390308b73a06954952f5bc2440c16e7b2b8fea39b856945ba0ff5695c9914a834f88359c6407f5694a9f40cb39a826e3f0303493ce2528692966a9f2ce42037bfd5a598434e2a52d5061064d4ca7e32f71194185d232a54587fa6d662242e87f4c89b4654a50d395ba2c4b88cbfd6a1bd6e9f258750389a5425296e8b3744ca7d4612343caf432947f26437532b73fe2f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Impossible (0x200004000803000040000000000000000000, 0x240103977c610800000000000000000000) :=
  checkBlock 8 8 15 0x54a5c2de423cc909095685f4485b41a1d52e73dc7982570f54b9d0e518830ad43b9ca33fe3e7bc6416f1f44839e431f8cb7447de608741bcc11979c863eb34b8a36e9ee9913643c2a5fa09f8fbf426d17014b84cc05035abcc2327e9528b4191ee79091710327de60be7d1fc8f8bad5467b8f30f73e88f4c91913641c85e69707e9194191f214591954b9e6aa50b78a828d6a59528b709b51a95e64385accd321430f3f49690f3f54243d029504cbfd6aa30a596821c725b50822e593f828c92895ba056b1510e5983a88740aa4b34b9f63f5424c96af79892f16154b9c12ea92665a265ceff4342966a265fa01f4eb552949e27df6830ff2589da9e4f2ce1e265f69721e7ea8552f790899132b306196896c854a4b532a91ee3f52e22e8196d0e7fa8428e061b441a7cb34cad6031d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Impossible (0x20000c000803000000100000000000000000, 0x200102977c610840000000000000000000) :=
  checkBlock 8 7 15 0x63059c65354b96a990255669721ea19a8809015a906994d90f3ec1cd2e7d9e427cda7da8456a05531d0957d89f4b887569420858c98c2852e3f89787a1d661670f1ca43d661dd465693e7f0973193e9b3495212e255f68c8972556a630a33193e166974da1d0225ca107d8c936b30429b686b54cc440fead2d6862d4ad81a1a243430fead4f9212323f93e832b41b66a9523b0159c1427e06246fb72840b950327d2e1037da7d5a09f4ac15195987904b994c70f0f24bd119e95a1bc798ebed52e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Impossible (0x20000c000803000000008000000000000000, 0x200102977c610840100000000000000000) :=
  checkBlock 8 8 14 0x3fcee9707982ab410527a6e720fa7e9e4e94ba94318e94bad413251878995a8106778ca94ad1328cad62209b3ba960b0d07f9dd2e03b9e5329b0997fa3a3ba5d4a3ed5a1fe9b0ff31902975ab9413210ead408ca9b28c52a0e1e07d88c64728ff4a8e54d9070f0e50e1329fe958798c132a50faff8c9dd2e070b963b4748df6a90997d84ca162270888bec3cc14a91059a9f665528264e13c8e942a2a574356a3ec1ca6d3f4f2a5070a650a265ca74a1ab54a846506851f60659a9a4794360aa5088a1c99385ca0e1446427495cff42a2ab54d81d6860d28590a1b0520a791c209b2142a2ab556a7c3c89c9e60a21f493a56a08ca150656c1410b118ca0ab54f9522b456c14e1034c8e228e9fe82ad5361022061e70c451d10d32c148288ed2e1e3ec8c21f11a6840c3e3a82bfd2eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Impossible (0x20000c000803000000000400000000000000, 0x200102977c610840108000000000000000) :=
  checkBlock 8 7 14 0x28c2147ea666aa1119319fa46487a32b328532394464a93e9fb3552a5c1fee943d422941ca977facc25e9504ba0d4ae598bedfa0ff909472f27c439460e540a0c72acc12a4f3fc7b214bc3c4a8952b4f209597a5c1cd069f90bec908519ce467f8ff0872792f21879f6a154c740a1264db359085989f56cd5218cc143a427d02794a851831a0c7d4bc3c097c3c9f1d06597bf52e25efd4fbed520a97da7d5a15b190994ac1566e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Impossible (0x20000c000803000000000000000000000000, 0x200102977c610840108400000000000000) :=
  checkBlock 8 8 15 0x1357ea6421cf22b55243e722a5d2103508f3391f61f6772047d4baa54a0fd989e481a84b516a7ec05331d23215b19099418439f4954bc3d522042163226d6a9a85aa6ca12a49787a1c2861e5aa3299598214b5408a52a533190b57e89b27c20d2aa94cbee1a0995994a56c6425d3613b3ca6c21cfa4aa5d522a4265fe975995b0f15a26c4ca5cb37e820499aea1d0d2b632b572c4410aad28e728c8878569069f2566b3910a5a95b198693515b1981c140329f52f0f5495a4c456c65235984baa4ad12e8fad4a30fb4a9055688aced055aa7e060873c90f25d2aa94644fab48787e9e5194f92a4c84ca05194bad5cae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Impossible (0x200104000803000000000000000000000000, 0x200902977c610840000000000000000000) :=
  checkBlock 8 8 14 0x1bafd21eb70735b83ea5d52ff0fd4a84a9bc26642ff2064f92d7f8f3235482dd2a9924243881a5e7325aff4aaa542132b76ec744c820d16b74ac141e60627d464182de2f0f243054584caa438a3cfd11f79c0c54b952ea507954854a543086d32865549e4b5528951ba7e8136a5329e553171364a851a3d2e25552e58885bb740f26d5296e5a9bb172ce0a1214ba5445d6a4e52b11072c3d46a58a990a9426d4a1cb4d548729f52e28dba1372128c4863a955aa6452e5a2d62f057f8ff0b57f827d32b526e958294b210b79b8b716e996ec5de67f0dd2dd464f9661bc3c9ccff0ff51a8552143174641424bc64fa4aacc142b3394fa6e9a6222dc1d4b751a549f2cc0feb32dd2b172d60a25c255fe45ad49f05d59a0672c6412ab54594681a6c254c2598b3398b581add3289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Impossible (0x240004000803000000100000000000000000, 0x210902977c610840000000000000000000) :=
  checkBlock 7 9 12 0x26651850a8c797f8a35bcc407da555a9c9fd6a6e9d281028e2efba1873a1c1ce8b3e96aa3349520a973a1c5b9661ba569fd6a950657d856aa4b773856a556a395baa340c440be7d2544dcfaa912ab34b83cc5c4a84acdf113ca5aa97388ca8dbae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Impossible (0x240004000803000000000000000000000000, 0x210902977c610840100000000000000000) :=
  checkBlock 8 9 15 0xfb4aad42cc1173aa55f6ad12ab5ac9e4146fbac8573c813efb569e502a90b3394f33912a0f27554946e9040ad4ad14395879c75173f4ad40a55f615aa915a5aa8c830fd2dd02957380f317409baa30799e52a27c7920484a562eb52cc194fa4aaa67b1103ce32fd5483f51132aa4e52067a098becff969ce88aa47f8f308bab63b312469ec45f624711739e52a45c9f254a91e61e7394aa2e4f9e40f3173951644448e22794ab9c27de64661a1ff43465ca3cce73fc18df695095799fe9b54a5c21a69459024fad54610622e2e4ab9dd2a50a9969ba8c83a52aa3041a5c0cb3d88a2cfa428519e43783acfd177e994734aaa5cee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Impossible (0x200004000803000000000000000000000000, 0x4210902977c610840000000000000000000) :=
  checkBlock 8 9 15 0x20cdd79c650f0ea5490e152909d487839fee72628c86ea8d2e0a350cdc83232dd798e573a640fa695192a26c4da2cb70814a96eb3394a99d826d029539441aa4465ca1dd5295b9d0e22c28d16b52a41f6422b552e707d90b751979822cdab53740ff0f5a9069b16a3e9bb19045ad4dd39d2a3984f98546b74cc440f222d3f2156856c84ff0dd25e4335518a325c9f2b44b8955995a74cd4195664595a2b53e6905aa55464593e993f8990889bd2a4bacca1074cb4ae3fd32b54d83fe42ad434dd8c8e710685284dd28d0304fa2d0b190dd90a0709037a55664f8a1519d511015d1639a150650839e426d40d0d5a9116ea656f0512a2424f92a8541895739ba4650559848490b74e7a1a555a40c4b8654a843c44f30f037a2e6a15b3187a5a0ca9509ec84de7988b9d52e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Impossible (0x200004010801830000000000000000000000, 0x200102917e000000000000000000000000) :=
  checkBlock 7 7 14 0x45e7e3c9fc1ba9982bdc0de7f8b891254995b84bc94153459283ea6c953f92e4ccf40fe9b15a87398ad4bcccf79189982c1c3550e489320f61ed769905b9ce5a0c3190549ce9290cb64a9b3e92a1250bb8bcb47d0ef19a49d29127c9556854a5426e928ba443d92a48a6af709943a5dbaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Impossible (0x200004000801830000000000000000000000, 0x200103917e000000000000000000000000) :=
  checkBlock 8 8 16 0x276029982a7c7b092a7d3a08ad26762766a82c9482a65fe2029d2b47d375e621c87a649f13e2edfe79a75ab1903de6b259184eba62e1941f6129522e9d6a825a918bd4509799fc22e7f4e9ba4c821d764bcec09a814e92b250f76ea65171ee9a9321335543e222ec48a64878c9f5fe1fc1952a8c8fb0907975a65e6276ff1079190e8289d1f440c6421cfa797fc947f827c8732c85013cc5c4a88b9ccf33e88b9bd3b090875da65aa9b0b63dd324287d1cc5da2e4c9bd364b84aa5c1cd2a4c8573eaed0e2543fc5c9b25c3e891a0d3a4aa03090464af117592e9979aa41aadd4e83acdd2cc452a13a691523ea32ff4750592896a44ff09b4e8e63f9226921e0b6953f8e6a98b88288fb561a9f20a950929cd363552a7d0958281fd2a8095de69d84877082a153e43bad32b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Impossible (0x200004000801a10000000000000000000000, 0x200102917e020000000000000000000000) :=
  checkBlock 8 7 16 0x48df641b841ba6f48852a1c916ac0ce707d4381f50e9b7f81cd0e711118b9f67f7384444dc162e870174ff1721ce617506e78483d9544182bc5dce829fd32950977484750ea54d87da55ce08f26c977fd243ed2e1f659529e5c2e504f12390c5df610d74c8d0e0ae20721378e67d08b932071278869b3e95c7b9be46124e60997bc86068f04cc749d1f6463990f8b84b69e91c8606877f87d1218b93299a1c4462e0792b9f49d13a889266626b170799ec4439a470990a0c0dd2ba54993e9fdcea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Impossible (0x200006000801810020000000000000000000, 0x200102917e220000000000000000000000) :=
  checkBlock 8 8 14 0xe7193e94a4d27e35613370fa356128326f0303ed26a317015ce7217d9c25b839c84e15a89d1059ec0d0d0e2b7848309fcaf4ca54264f20ae8321d6a041c456a617588ca0432a449990d849c2950849ed2a1ac2c84d5b95d22b539a7c3862e4c9090612b9cc444aeaf11d40891cfe2243bac091a0cca6ecfcae439fcfa0dd3f9848b9f50906541a6407f2bcfcc2874a81fc97092320e67595d062068b96d0e610ff9992d74a124ce328e9f4fb4e81fcfa8727c970308e2533fc5c3fbed4aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Impossible (0x200004000801810020000000000000000000, 0x200302917e220000000000000000000000) :=
  checkBlock 7 7 13 0x45dab0d48452b9411ee137aa41cd6a52a7c9081fe2e6f549ca0709053fd224d5a9cd3f25242242734f825d4ae172952710416124c9527f25cf79189696b1720b091c2a939a5421e4610d4ca542652a52a7e0aeb14a1f719247094e891c252a2444ca12295d2b54f88bc850920245e124ca544252a2431d48cf20f301425229f6a8f70918a9d29082a4fa990996ea0b3b7bc9423b434f92ab545dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Impossible (0x200004000801810000000000000000000000, 0x200102917e220020000000000000000000) :=
  checkBlock 8 9 15 0x12e2b456c363214aaf10d264b29505aa952e9f7089d10a4e94a23e818184560639ad5094fc644b83da15324b54a2652a4fb8425612212950692b8ca9f5a90d2a68b87140ad4753991f09902fa650b0d45e7e52a54feb701dd0e958682da7c81a747f21a40d3a6e9862e1fcb7848374ae950a53f92181a129d3e810d404924b21d3a972220ee34c8cae3747d0ea9d2581a50b0d3747d5b9fd32a941bcc3cd2221a24e998290a79c8d2a05ba54870521af34f9ca1054ea042228720b09739e6950185e69d4387d1ba4e89ee747aa45a826a71a3c24b582899a149107da3cea5ad245a93a7110538a55ce43486840a75521ad6f092d5e69f39842499739e69502466186a23339f84fe221942b9f4858693d328484c8195327d88cfc1fc39a74852567f0973aa4e510973a0a5a84450a994242760e1e69d84932e754a7d06eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Impossible (0x200004000c01a00000000000000000000000, 0x200102917e010000000000000000000000) :=
  checkBlock 8 8 12 0x1018ba6c48837a9536ff136233257fa2e4044d8c2ff45d4a871173d90e22e1fb1752a1d23819dc414f6265ce22e7fbf40b27340d172381ae767fc0d36874ea2c0fea37381327f5184c9fd06e75283fa647d21222f0f11f96bf5323ea8cf6206ff45c24a6c1c49b2c8809b47f4ca950e9509b9189b0a997c9b459bdfe0ff7ea549187d082c949f1f405fe993d83fcec0bb0135a6c1fe470da9b2c91184a541be2e4648cc05fe70a650eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Impossible (0x200004000801a00000000000000000000000, 0x200102957e010000000000000000000000) :=
  checkBlock 8 9 15 0x20c0ba575192393842623177ea540faa33f90e4587ec7517213230794a8233232b93cfb1141aa422c9988ca456672bfce7569230760693ec953615a732cd16ff0e6e7549170eaff21c195fa889fee70757facc0e73293552854cb8420c8baa50e08bc3cae773d82654657092c7ea68704cbf440cc29b34d0e1c4d33da5421e660de43ccd174d899cb5fa08791946571edc2e51a64d4a7aa6570711f4ae2fc760624669d4c0c22bd4d1d92933033584c9f4265a6819bc48cd3a989ca465781a2e874d946a97f84c9fc16499989faa30f21f441a64fe7ec84218a61f609995e0f23444fe9551813a6f7ed4c7711588813e428a9f64621dc31702ccfc85889fa444fd0757eb862e9941aa41063b1dd0e4a94604aa23433f4fe70d6420d0e51aa62e0fe957db95cea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Impossible (0x200004000c01800040000000000000000000, 0x200102917e210000000000000000000000) :=
  checkBlock 7 7 14 0x22eb74ec4f88cbf606f33ec08792a2f035287f88ba2e03035ba6c20b094081d56f014587307f5b933018b8b724a4cbfc22d6e4cc04f7818424ee9123e26b334043aa650645c641dd2208fcb4b2394192afd1094092a45add3ea30ff4f8de8b905092adcd28c8fd4cbfc13541bf532f38f80de832ac64fd079c64fd279fe9f12a037692699dbfd1d20f0545a128bade02b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Impossible (0x200004000801800440000000000000000000, 0x200102957e210000000000000000000000) :=
  checkBlock 8 7 12 0x9f4048b8f74147bc76064cc16b150b538bdcaf030713ecee47c454ee7140816cb27147a7d4647c0bf3599a7d03455a6ff04cc760209981c7440d6ea33b851ccc4161b2f0b5869038ac7502232fd10e41b4c21cd63ba5c26b33405366910d3b9f640c3fc5cfb8a840e9e8380c75520819c632b52a5170e23ecb5358819c50648a8c1bcb610b0d4188710341632455d2835a9f6d34fbcc8c9191197eaa5d63a43ecb5359334792241a7d46e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Impossible (0x200004000801800040000000000000000000, 0x200102957e210400000000000000000000) :=
  checkBlock 8 8 14 0x838c8a9466127fccc2d869947333481a677999bc99bed5274c7480820c818fad5a70504b602875489f1034fb4c7f3f4868758f8439dc3ac063aa94180838fc34af1907781bf4d30d640dfa0fd30a0da69f5184bd073502ebf63b0159a642a5d623f195181f6a97e9ff2122f158e82131990a8e0a0a975a2c46642a34cb9c232ff45859b7459946f34c822ceaa908b54845d668b348242ff2ccb481ad5330139e3a40c116e751a0622dbb1916681c248e87590a2e1dc22cee3588b8bacc1dd3e5990b214cc060ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Impossible (0x20000c000801800000000000000000000000, 0x200102917e210040000000000000000000) :=
  checkBlock 7 8 18 0x309b647252d43f5521526b4c96a394f608c9d5059a9853ea3025c5ab954aa30dd22257278c293accf616ae52a43755299051b74075239b479279eea6b37f841411e14330a048f56cd632ff928614c8e55a9f6a307fa055a1d60ab34fb8409f3fd4b034d820606ff0e19987b09a6b20ae13f5327da7d46d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Impossible (0x200104000c01800000000000000000000000, 0x200902917e210040000000000000000000) :=
  checkBlock 7 7 10 0x1322654a4d9fcaf12e9f1322dcfd4f8b716eff45879bf4b70f34a9fe2ea3048add163f445a7c4a916b75182132351a7c870fd4cbccd7030dd8c8fe5b83fd6e8b10e7f4d88b45c6eadc22f0f3d884c3d6e7f4a87ea541fcfd3c8fd8c9d54221410e6d6ec6449c9a22d0a9b3f4428f6376322bc8b7e9d532b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Impossible (0x200104000801800000000000000000000000, 0x200902957e210040000000000000000000) :=
  checkBlock 8 8 17 0x9b132a905d828790e6a934c3f62f11414ea10ab307fc850aa90379e4a13a9521fd6afd12a2d6061d64a9d4dd54b4c3f552464a90dd98bf56711027e32850d335ad643054c89f20627c1ed32953abf47f222222fd8b932a904c9d546ff52bcc03fd668b34c75054287990f59a428510ab54c851aa4e55284aa6428d32eb34d172cc376428bc148294a28e2e12a99444a55490959bccfe414255666e891284a53486f12ab328d5317146548e51524aa8c830956ea323fe2eb3888b382a2c23aa9242d341916818830ae07993cae4f8ec30a0c8b3287f50a54dd51830b74850917f8d28b59a64eab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Impossible (0x200004000801800000000000000000000000, 0x210902917e210040000000000000000000) :=
  checkBlock 7 8 11 0x8ba543a62f1d0549fb177989502bc452a7daa415d52e551b9c1427554872b9d1752820cfaf3212b345ce588adc3762e152b78e874ad4b7095374faa92670d06eaa4ae8e9d3177981528352c5c0b547c5d4a2949572a8dcee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Impossible (0x200004000a01280000000000000000000000, 0x200102917e800000000000000000000000) :=
  checkBlock 8 7 14 0xfb04cc8421d32e1369250a529e32475326d82c0c3ee221ce99132831321329d1f5c288a3e4212587b84295010a54ec94fa4cbfd0ea92221093fa649d7380d66947aa4106e784a4a3fdf6a10ff7da7423b013e90144835c051e23ae741a66424247d0650d6ff3ea9491274484657fa650e3ec1664a9d2244751e0ba7d95c232599fb9d069982af408541a663a2940febd80a6421d52414a14cc74529edfe29c3f8bd41a6427a7f4c84c9fd4f2126a82c25ce95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Impossible (0x200004080a01200000000000000000000000, 0x200102917e880000000000000000000000) :=
  checkBlock 8 8 14 0x1070f11f4f642255110242573ecf6224aa9c9d778849f422283879fe87043a3a6f8781e67a3a9f622a754a643a4ba1fb333fc3f5d2a70ba9ea6642035a0cb244533212541226d3c84a88390cec1e67b114c975de26443cde778874ca0d52a526a484de25420c3ec8c893ca84ad3f8243353fc1cff0a530a552e06f41a74951f40de83879fea94384661e779bc8290f414de778874a89cc1c184da8aa1c953ea94829054b92aad0694b90620e919fe7f032ce60e973c852cc52aa1928136433d07f9acfe95079879fa82a0c10f0f41aa48906b4b890c3d1d11f8ca43053bd069d24a14b3d3fcf21ff314a80c7073cc94ef4ba853208982ab40ea959aa8612bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Impossible (0x200004000a01600000000000000000000000, 0x20010a917e880000000000000000000000) :=
  checkBlock 8 9 16 0x9eccc11f034cc1411d37b844f60a8f8193d09d80c149282cd3305809ec88a0a2642764b0580a1e1f230449b473246420db210369bd364ac94808509e48990ccc52a64fe026c84f2a94151e1f4495324152ab324a494998caa50e0133538cc94fb279f43ca0a080c84df254d83ca85327f1f61e41e55a6f2a44ea66422660a8f054c95361e492a94fa04e4b2b326c8f014ca1cae08f7dcc423e021e55259a1c11e4d8eea60de9721c8f08f3c889294a13f92f333e89d2b21429b99abb014c8a92743ea84871e45493a23cf223c9b3e9424cd4c1666f98939a9a6b0f92933054cc41526f35ccea68f25df7212720915993b39929f610e9d24a27687d55259ca660305348389e44c83ed2e63264f243a5440480a667e7dd2c4d91e5982a51e2952e4a9434f3e850c053213337a3c977dc844053221f259cc163aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Impossible (0x200004000a01200000000000000000000000, 0x20010a917ec80000000000000000000000) :=
  checkBlock 7 9 11 0x1254da1c1f71d3f9392650e3da544a84ccd642ef10a4b52a2649f89592932874daa409b43aa44f46b2cd0e07b9e9bc06f36a767a8f4cc0e4614a27533214140f28f4c8909f41f6432543aa44b55204392e691ee427d4cacdfee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Impossible (0x200004080a01000800000000000000000000, 0x200102917ea00000000000000000000000) :=
  checkBlock 8 7 15 0x2644753252bf515082c269647c829cd324b81325d7ea0a6b52c8411f0f2564251851ccd1f0739e8379e4439463ca933d464519d4fb1142532a9028dfa9598a3227a6f8483aa1e6f08932c2425c923abcc4261e3fa1443e7a1533f25e9ed4c9ebccfb1f8884ca144a84bc64254ba5abce5e9abf40c31f215323c89948c7ead503110f24284ce5f1540a0d4aef0839a87322b1d0f28c9d28a89093d06a5265fa106852941023b77bcc4ce56778759cc204f2b5102a59ea1c47ce627279529532188844c240e66d20d0ae92232b0da13b214183a507354ac2568528a434722274a333f39c7e0a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Impossible (0x200006000a01000880000000000000000000, 0x20010a917ea00000000000000000000000) :=
  checkBlock 8 8 15 0x3ca94fe950794490e57093a44f23f893a44891fdf6651055a90a758135deb588877c442064d428814ac16124742464d86836d3e07057481b4ca85050bf476954c87e96b1d3bd038a8256431d10f1141602464408b590c44244da27b113c8d24d5d30512a3284acd5425ba663e730da21b113c9d21130d3a5030ff1f4060a1fa991214c90e74c74435d226b193a63e80c153a1159c9a42067a1ce43111032dcba40c156a0ca5d03ee5e90976668aa0b1910213d0345469329427903ae3e42a2b3b86a06e952a0c214b52982d4eb4284c9752b3d3992f0ad90c4426a853495b050f2485055690e81034c1487278329fc32a0c6f3c9d2a5a889512a5685493ca6812243884293ca687042a663e7782050e82c64993a4a67f0464bb051e4e94282e934711153f8f26552a0e769b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Impossible (0x200006000a01000800000000000000000000, 0x20010a917ea00080000000000000000000) :=
  checkBlock 8 9 14 0xfb0136c741bc4d642812bc7c8088f8defd0738fc165e81881cf481c063a9504265f3337890c463ea909095e3e0852bcf6124f450c2447e6284cbdfa21c80842d4e7a57087484fa6e9a622ef136484e9414d227b4f8e93d03cccd1534ce41b4838fa2b191054ea7a8aba65e27a810d64d86f079419a5031f8191f03c92f0d9987ecc482c84524f2415d30d3588a8fc829bc874dcbc9ca424849c9d30d999038ac752a47c4d5158c92d23e2052e5a88121c6330c65fb2f1159791f0fd99a5d03909a5dea526e4748ac369e0409ce0721414a3146a92563eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Impossible (0x200004000a01000800000000000000000000, 0x20030a917ea00000000000000000000000) :=
  checkBlock 7 9 12 0x97bec0659ea64873591f0819ebac86becfaa90fa1ad0a80952152750996e90b012030f75acc9f2320e69d8188fa756625484acd1f97a0240d018e84484a98e120899798c254c703435f73d4044ae1213b2180bad3f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Impossible (0x200504000a01400000000000000000000000, 0x200102917ea00800000000000000000000) :=
  checkBlock 8 8 15 0x25c9f20e9504a8d26f5982ce320de8f34bfd3e9d07f928476767f799257588ca4492bad66244eb5b8575257f9fc137473fbac0d6ff48a1eb30eb3993a1067f2456e3cc4953626de64e9fc26c833fbad3f3f9c81fe573cebb3b0ff4ec94276ff47ebab31120ef391cd3e8eade429927e0733ce733f0c31d4c843a247f0ff37a7443e46225fe995983fc3c02b9fcdf394949a43bfc3d9fe43a3c9d8ff43d259cc8443e460993f8e753475fe79cfd361069d2544ec640957fcfce60def312575acc8f4ea653eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Impossible (0x200106000a01400000000000000000000000, 0x240102917ea00800000000000000000000) :=
  checkBlock 7 7 12 0x1de7f07f4cadc9714247666848a10972eccd0910337ad5361fe7f07f4c93ab54256e25c1364f3f89799a6440d0650ad5094fc848483d9349f9de7f4d81fd331d5b813d3f944de5096412f3320ccb0902c9ccfe9908e83b4d8a19e96e5927a993fad53e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Impossible (0x200104000a01400000000000000000000000, 0x240302917ea00800000000000000000000) :=
  checkBlock 8 8 14 0x77c8c5993d878a14f87f1239f8fe87bad3d0fe1666b1fe460fe594fbbd320feef43c87adc8f050985323e90f3bd1221e77985159ea6c50a7d6a8705aa74878fe5aa656e16a99285662643fa849d23c224c24fc0fe899cd4cae8ead53608aa86666109b329429907f4cad53e2845487795c7f4756a9ba584c6967f0284b59c9fd32b70dd9886ec8e72b31331d030994a19996a16a7f4ca7d2a09522566972a434847aa56e23a972a6667d13a4e427672695996e4b80fa8cd4cd69b25d52194a11224ec64a94fc940d6775991e0873fa8492aa53624a5104da3d52651254da84d212b5d0da4ba249d4f84ba863a990873f8254fe11e9d4fa3a734c839adcb344ad642ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Impossible (0x200104000a01000000000000000000000000, 0x200102917ee00800000000000000000000) :=
  checkBlock 7 7 13 0x25aff90c743993d77a063fd529b1fe0797fc75520359ecca7f9f5dea31110ff4a9de994254627a4e60a8e97427aef3fa656a9f146254a35989904acb4a14ca7e5ac845a93d0737fa7f214cbce3a0a31feb39f93e5aa662247407f4aa64ba1324f1cd3a9f075a7d1d13b214cace0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Impossible (0x240004000a01000040000000000000000000, 0x210102917ea00800000000000000000000) :=
  checkBlock 7 7 12 0x1392a427cb334952b739ce915212ea93bdce09f5ac0c266818cbbca927221d5274c75e6a515210e4ad64a97f8e73fc21cc2a101fd36f335873a250e03fbfd3e4d9652ab59c8b50b57fa1e32bd23a375fa2330d2554609f329baa92f479cac1532d29f1979c366620f2b041ba53e5b96613e874089f4ac0c1c6721c6324aaf56ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Impossible (0xa00004000a01000040000000000000000000, 0x4210102917ea00800000000000000000000) :=
  checkBlock 8 9 16 0x24a24a779f54b35166358b54d8549c438ad499496424aaf428eaa1fea94c96e0de6b0fea32dc868fd4fa068300818c9bddf2f99a6d4a4bc1be5e2a4465df2f3592a9b0958694a9f09741a64b70acc6435c8495378954f86b5bad57af31fa0fd77a5ca327d4a2666f0fd41a64133217ea7c5092ab75eb9c73856a040f6b73b93651a256a0ee51a4a4d025e76bd4f94659a0d3213e51bcc59b741fe2e95d7a4f840d4af341ad4e78c810d4192af34fad5d30509092a6b5b83fcf6b327c599034fa0cdd4c92f0bd3bb9c7983fd52f35ea6c37532b306537a7e660a2c66424bcd64aaf40f699255feb312ab7119264832560a4150374a7d6ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Impossible (0x200004000a01000040000000000000000000, 0x84210102917ea00800000000000000000000) :=
  checkBlock 8 8 14 0x4b9ad5277c8414719869fa146692a63a1fea90774fa8d321de831dea3054c761a7f83f6332f77a6c4d63254a7d4af3020dde9752897043ce4b6ff4fb9c49447a540b59fa6dde4f89f4acc6b212a9f1fc598ee4fa5c08f4b9bc9935aa6424e43fc4e65eef379ac951fc978449bcd64aa5c90812f1997ced060de892d52a9f79890bfc9088ca0dfa7fa5dcebd03fd3252aa4950ff54af4d627e4be1e839fea9097a1cf33fd52a512e1be5e0de3fbcc54bfcd64a897c3cff43af53603ccee87869854604b9bcd6121349bd7aff59812efd41bccff0ca952cc052c661a7ebcce710eff30a8d3ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Impossible (0x240004000a01000000000000000000000000, 0x210102917ea00840000000000000000000) :=
  checkBlock 8 8 14 0x255f6f316a5682b6933f13d2b56aef79c448893e4aadc255ce3ec255f61f6959e9d29f79827e7b398684fc4452e321373f88bcc1498ca8e9aff77a94738fd4f84fbfd6604fa95d2f386b844094a0de48e4a3cce79ea5c1e6b541a7cf216ea527c1a46ea05664f91952a6c1de977385ab752513199bbdfea1438b5073a5c9fac9e45993ee111d5083fd671d11d7fa7d6a14b7fc74565fe9f3cce41cea179c252abd0ba0fb3ca8d5a146a92cd6e20ea32a41465f3e859a553f3370897bfce111e2555a0c6124d72f5487fa1c1feef97aa5363843beb2ff598f31de3be5e4abfc8f4fccc778a179a226ec2425c9f7996e4cdfefb043bfc7fadc8f5083d816c926f799acff0d60af394642bcbdfe874dad57a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Impossible (0x200004000a01000000000000000000000000, 0x4210102917ea00840000000000000000000) :=
  checkBlock 8 8 14 0x12b05090bfe6a888444f6ef73a8c255feb31e68c828d5af388859a55c23be12073994ff51a55329f1fe266ff56952152831adce02652a6f5a942ff0de099359bc574156a50bcd3605aa6e4225dde8292aff5989513130bf426de71107f4dbfc20cae25cca1072150a643be2273c253ebd0dd5e8486070507332bfc1fd7ae725e0d27f5e8e13fd660feff4fd3d321cea302568703a3c152f8481ad2a994441fc734caf56ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Impossible (0x200404000801280000020000000000000000, 0x200102937e800000000000000000000000) :=
  checkBlock 8 7 13 0x15efb11d3568e264264eaa529dce0a744b562e2730786a2c077839cf214593926f217d8a33ec4f4ae58c353284851c3cb12bc32a65098ba542554628d322c44853284a551e3785399437ac484b563e14b1922422e6d379f651d172111e21295589096aa455f031424a94a284459f6918c87f22c3f9aa610d54d95e91848e70de1b5171fc8b5392ad51cd121228f1fc80c3cfb10130c74212573f91f90b9d32bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Impossible (0x200004080801280000020000000000000000, 0x240102937e800000000000000000000000) :=
  checkBlock 8 7 16 0x7f3bdca5ea94294b223ee17287f5ea6422d4a5e942195323ec99889112f4d58481d4a554a2cbd0a57790f5ea643ed53110dd88c267a95052a667e29c295323e94f3f3f81f669264e19e9fdca3843a93d4c94f1177a8c838a51aaa32f54e928a1c75f650d5321241d16af1dd3fa38bd2a50908ea161e0a14ac4484af4fe77a64116d54a8d22849512abd8481451695549114753275029caf889d4e12a5ba384ca5e8a339a267a0e192cd42a5165389a97a6ad7676fd41d0909bbf5323d94e70c463f210af7d87d8487d4c8889340e6654c9467d375523ec99729354442550a15d227d375deb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Impossible (0x200004000c01280000020000000000000000, 0x24010a937e800000000000000000000000) :=
  checkBlock 7 7 14 0x1470908ba25094a857a2d52dd04f5bb3f54a1a4f672152a79082a4a79f91d376434f426220a354a9d2512b019184aa8cb104ab764309051cb4bd9096218c6f146a72f67aa98b845a94a306545946a970c3c2c54a12a54cf4246634a8eeb128c528375129514aa958947173f8a3058cc52a53888a543aa8d53172f61efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Impossible (0x200004000801280000020000000000000000, 0x24010a977e800000000000000000000000) :=
  checkBlock 8 9 14 0x99729a41228f1947b87a1c3da5415d4a4c8589227d22c6ec252a48ca70fa9e9432111f095485904f67690d3cae955e85ea1c950dd4aac62e0f71709d9f563190994294a2127b4a869294995182b9f5630f0849d52a3494645d62dd7781527d9094a4757a6ecf4123539084ca3d7a24721132bd8ea5414a3ac8ceea310a0616ec5c994352a22b1726552b17dc442c53245451b75de8b845cec28e6b25152528549f54610d32aa4ef58c5c4864a1dc77ac67688c7e1e0a53f95e0ca992222f63aa935cf4a791787a8c232a58688b9d5ca15f3d25a6ec750f047994fe879471754ac5f6e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Impossible (0x200004000801280100000000000000000000, 0x200102937e800000020000000000000000) :=
  checkBlock 8 7 17 0x8ba031d1ca993ec112a98e94ae70730e6a9264fa529cb110539135387845e1e7dcf501918e68190f3ec26cc639c05fe2872513d3fc24fb1093fa1ea773af41cea57784d9bc730e6ff1ec1cd4ee75e9744f6a602034f3eea70f2bc444061eff0bd4cb9cfe043d7a5788c24f609988a3c4043ee22570ff4c9531d03eaa4ea0fb21212bd4cb9cfe632127b91891bfe0695084c3cf643cfb39cfe203219181124f3fb9c84c3cfb07f3749929dce7310f4863b235e829d124cc8414e8990a322be127b81c144493a22403ed3ea2ff4aaa4ea1127d03baa52a448e675888369ec84a560a1fe1cee5398be7d048646499e9fe80880bfc4867ae7729fd32a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Impossible (0x200004004801280000000000000000000000, 0x200102937e800100020000000000000000) :=
  checkBlock 8 7 15 0x8ea25c2739ab2117a17a45c846535512a702bc3cef4281c26590870d4d7b0f162ef355129b014e759e9631111da7a2e84b561e45c21ea79e963117d853cd44861244c44b173847058c469e16289424a92be2f0f0bd4d8b13fbec05d84944fee7a1a5406d8bc3c8eabc22e6187901354c6a75e82f45e8f7170b147becb3491018783fabdf60ea3dc3c7f53a2421f176aa0a21e611fd7b094a87db847d90c6a83f95ed54a98d532308ba2daa45dde2241d43aa24bd90a0aa70e19aa0a9d739cc7da1203da9d21318fb4260a9521daa08ebed12a97088914f05044952a74ab54caa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Impossible (0x200004000801280000000000000000000000, 0x200102d37e800100020000000000000000) :=
  checkBlock 8 9 16 0xe558a42e128c58abc06945c857a588690af3b8feb170c5c0bd4c95e06518bd0954d9170357c145e89cb552a03acadaa95454e551a46ff23a1327f2be462bc26f239ec444f57a70857c0e3b17908449fc18c4e89931aa4e5a7c8c22e8f245c3035880d54d98e868b1aa22e45e030f918e6bd24a4753a5396213a4ca24a78f8bd0895ea6d5f03829bc394bd4c85eaa444a64152d52f516195124ca9e420fa995883fdf72142429dfe4c9f614ea9116993ee42654a82c4fa9908885d84944fe3da568614e7f1dc7fb9483857d1cfb90af42127b9f9fe5785ec252d3ec7d9326531a56460bd57a640ef57a64913a82a4ea8b4ec84b11059b9de274af84845bbcbd4ca247297a3543e87fa2daa9aa3a7505188a644e87d4c912bd90a0aa7398489f4395fefb044aa5aaa7089779ca394ef39a6546e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Impossible (0x200004080801608000020000000000000000, 0x200102937e880000000000000000000000) :=
  checkBlock 6 7 12 0x279bc7b07e93e6a0a93acd54a8294e8b08498d621d54a9708b8fcea0fe8b2e88b31a540613f9d52a3794e7307e93e421c2794b94e07d58c25224243ca127f3f52ad5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Impossible (0x200004880801600000020000000000000000, 0x200102937e888000000000000000000000) :=
  checkBlock 6 7 9 0x1430929414a4ac5e6204accd3b3584cf44b8de4c84893a6f8c897275c201feb25d99c3c1952a4ecd612b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Impossible (0x208004080801600000020000000000000000, 0x200182937e888000000000000000000000) :=
  checkBlock 7 7 12 0xfd1fce11095895250cd422eb141532489426f0a990822e673b74a0a0f25322c485c27ec5c458df333ba7aa50fe1852e4c9193f47f5383a4de8b48c895483a5167521d0505d1526f459dd3d529942650e8284ca1c795492542484a627f1c44bc64e12a562d50e9389fa06f9eaa6120b199cee32266e92c474bf49ca129090958aa42c66719a482c4e93b9bc50e4258c5dc29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Impossible (0x200004080801600000020000000000000000, 0xa00182937e888000000000000000000000) :=
  checkBlock 8 7 14 0x25cc73528f19091d1e127daa44388cc960a7d9190fb8cc154e6d109a38a3c660a58a44a98955884ac8429e426531874aa43aa849512ab19a8fd212b12e85095258cd40eaa12a642fd02b9554258c14de09095e673504c95c3a9be4274bf5055286a8998cc1507073508892854e25563350999092a939632308bcd41f4eb09455625d02bcd4a983a967e7f1524948b9a81324fa9a1ca3845a74a93788ca754a0a9aea2d2529e6b2114a125909bd3a116a12966a53ba5fa8aa1242429e6a112a113284a4e9d29cde52c644c89558942529fe0b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Impossible (0x200004080801600000000200000000000000, 0x200102937e880000020000000000000000) :=
  checkBlock 8 7 14 0x7f426664ca543fcde2550e9d0749bd1643aa48f8368ff7e9523b374de0fa91264425bb053a413331cd4c215e123d9233fd32953fa841bd121099e9de7d4c8184ea3f5165884598dd24487ea2d326520a794aabc10e717f8893a44e9124a892a848974bfc1fcaf31c266a1124cbfca389d224997fa6b2113a44ba44cc16321163f845abdf7211e48708922c87748f2ff5484abfd17778274bb353fc22e6ae923e7da5412b0922e51dff2132a3221295116e950ccdfaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Impossible (0x2200004080801600000000000000000000000, 0x200102937e880000020200000000000000) :=
  checkBlock 7 8 14 0x3840ed2e050c24e999cd52a7f15214a5493b353861e27f337fa1c27f330a53ea1c977f95e6b1278a9ec29dfe4322a23315053d663254cccfe1c2977d8e926a1254a84ad25633584a6274892a5dc333878d51079e9629915a970d54d4653fa4e53a555e13f538fe4bba5210e93f8a743aa44bb8470c55fe63 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Impossible (0x200200004080801600000000002000000000000, 0x200200102937e880000020200000000000000) :=
  checkBlock 8 7 15 0x37c84953bcfefd08cd253facc3c0af379fdfa87c74254254a732a3250cfcfe1f425c652ea5491578143432e912950654a91248ac5de0a2329bab12a4a10652852a2a5bb3f074a2d2a489094babe0e0caa72a4a115a4aabcef7e85494e6f25c15e51194a12ea541dd224492ab187cd4458fe3c8708f2ad27ea7438890953f8954ba84265fa549129aa9e4203ad252e4aab4254fe0c2954ba843f52e4a94244a9dd2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Impossible (0x200004080801600000000002000000000000, 0x20200200102937e880000020200000000000000) :=
  checkBlock 8 7 13 0x1225092b51056943259abf40ca95589523a54e1f41fcca952455e50c24fb08722d4e1426d878de06d92a12a12546a942a70a78ca64fe10948ab42125d3fa555f0515a508d62b40ed424ac94fe4383c8fb54a2c74a54414e921cda890a145a7e548465219aa2cff4753bfc0957e9fe8e4dc958293512a50bf49c83c8ca369fd424ac164a2240fa5d28a54a924441cfea10994490f1327f5095a2b55f05849f743 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Impossible (0x200004080801600000000000000000000000, 0x200200102937e880000020202000000000000) :=
  checkBlock 7 7 15 0x11248837858c95092b9aa9103ccf4ae2727950912993f8529fc0fb25708af329aa6f21237542569ed2e2127f0ef29e62793844b88ca64793f88b5491225c7f9fd422127f2a4264fe8925d5e06b9abfca90225163f994a12ebf54f2106f5383c942a72a40ea7f7f9fa0a1929fca78fa951607f50c94a70a53f9162b5c2ff4bba407f9bd5a57112992a4fe0f2448fead4bac66653 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Impossible (0x200004080801211000000000000000000000, 0x200102937ec80000000000000000000000) :=
  checkBlock 7 8 12 0x3fd0f918c68704ac76779bd327f0e143a8c0fa871dcf28910e1dc06591c85ba7f318fb1f6af4249939a544283ed5f234a94a5188babc7f0709862e48d330f96839a542b8879bcca9910ea33e88704ce1f2398a55ba13c492131f1bcef043cd5173093391899a2f2d70c3d3a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Impossible (0x200004080801210000000000000000000000, 0x200102937ec81000000000000000000000) :=
  checkBlock 8 8 14 0x7303ec84419120652ecf6130f9a90901f613358ba0c735798c318749ba654388798d2e71042643339a8354bb093a445d092e9943ee56973187db75093982ba6418e867d112dd11593a6a2124c944fa225bb17419fc06f569ba912648886f5687d4c82ec2484995113752a633f831c2499056cd495879ff334b84accc3864b350a5374959893d90c5c489324f4654a83ea54970778ba766b0912e4a8a51ba958b83ccf53311418194fa56a242b50987899889fe970e192863848652762e889dd46ef07f83841a8c9715aff9aa4e77812add3fccc99888890ad5194a4cbfdc2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Impossible (0x200004080801200600000000000000000000, 0x200102937ec90000000000000000000000) :=
  checkBlock 7 8 13 0x4ccc4f27f07d3c87ea0d33213a41d43a86d1f4fb45cf27f4a90e21c1a4fe993ed06a90e17f83ea1c953f9150573ca6a7f47d064bb9407b90c5d19328a90f60f31f889fe993f88ccd5110999f5fe88b852eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Impossible (0x200004080801200400020000000000000000, 0x200102937ec90200000000000000000000) :=
  checkBlock 8 8 17 0x4d4fe37cf48286d27274cd47da0b193f8194ff3b27a991193aabdfa079888ca829f67f11982a22af43c2761ea395c292752c90544532748779d9bdc3210573c94390a6a1d43fa65fa74a548b88ba74fa1bd320ca990da2cc452a445393843ea643a85f3e86f4ca1c45832c5d3215e22959e8fd0f2385fa83a2c22cb248e0e385fb330af7ea1e0af3e90f32cf6463f44ec3c872bdc3170953f89557bee422469aa3a709fb3374aa42a62a0d27f2a445dfae19e81e4953a9fc4d48bb84ff3d1fa70c7e4215333079256420997ea7e4f3ee7a8a9fcaee503f9766212d7ea2e5d045c54f3110fe36b867a27b170464a9b2cec13a5d9d9dce5acbf45393d4c9c227b438bc4642ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Impossible (0x200004080801200400000000000000000000, 0x200102937ec90200020000000000000000) :=
  checkBlock 7 9 13 0x6a93cde485427f4c9221fa88bbd2e29c7ebbc728e5708e15494e779e47f8ff4b87fcec2e9d41e64a77b85161fa3fa2d421de992443bcfd2ba2d4f210142ff90cec494fae145ba666530265fe8725497728613ec10cfa871dd5323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Impossible (0x200004080801200010000000000000000000, 0x200102937ec90400000000000000000000) :=
  checkBlock 8 8 15 0x70817cde734ec841bc87b84fd90a0c8ca8424651319052467951890c8c3d8573ea3b115082232b509fc44656af9391f117110a114228623092ec5c146ff6a84cc20cf4eaa188c85fa951118f8165f67e9743cc451f3f84bbf5fe41c226431122327222fd465421f4445fe37a3efd53b944aa7a142957e9c20a14ac24e18b839a542627b8fa8c51b85fe1ec29d429526e9fa8721031873539f48328eaa13936a427d254f33d88bbc3bcea0c6793f863438875187f0de3853a729aa8707d3fa8c3f4de48c6f3a86f04f4de572693c653e90a03e9be7a8f93d3b21418731233e8ca831fc14cae21e573bd063f8e6791fa274fa87087a0daa444faa3538790a377bfc8310f919fe0e6ff48d3d6ac85090ff146733cc452aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Impossible (0x200004080801200000000000000000000000, 0x200102937ec90410000000000000000000) :=
  checkBlock 7 9 12 0xad0569f546e5083879fe3e8835188301bc9e8387a762e08599ab4dd45aa45788fc241fe2e84a8c28e2247e12a74a841a543fce61ce6606d32a2419512734a906a728c13cde22e6d0de41a751245843d17210a311424ff4a81bd126d0e27312a1bce73328c13a6f87a3e8353aa50ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Impossible (0x200084000801200100000000000000000000, 0x20010a937e880000000000000000000000) :=
  checkBlock 8 8 14 0xfb72c847dc8c7b0fb23b0129e4243c2467f1ed3248dd33521efd4a825d37233ecfd729217798c232f71d28b4141b4fa9b3783f4c6992427ec752f0311614cfe09587a32829fcc60f229d13513a44e61e91aa422e0253c642a5f62432374cccef37853ce43a61f330496426f8cacc40481c964228f2511ea7749ee4944e6029b4d41b64a48c660a09aa54533f98e1e0a739c65f7532b890c044951ea92423a5ef3524a1d27f4049b29cc61d27f0e937a6d670f1250e253aa642fb10108fa8c94fe5449d125a8c053705348b3273051ee1ef2587cd47d901829257b92574a6c495364787318d4e0de8922e1e0a799c85f6a91ee74bf63abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Impossible (0x200084000801200008000000000000000000, 0x20010a937e880100000000000000000000) :=
  checkBlock 8 8 14 0x2b491b94b30632f9de3bcf6990fd31899779ca18c82c0c9c9d2951eee58e8e510530c0c254fa4ca8cf6a50a790853a24a58083a666a79a9c2404257393f5d3330909ef259a874ccd36b38780c7334dc85f64d49b8287b93387cd5051354cc922cc74cce1e267217d83ee42894e4e982a6c1133559bf63abd079528a39258cc8444c16065383ed36792252a25421cd622cde8912199a9d7a21ebd07f429124a899cd4fd87880a64898ca1c21e8ca150e4e84eb85193f4a34cc8492892a6d195e8e14cc1566d515a1330313281c8c70bedca13340dd2614a8384a7331363bd33035e835ccc6aaf470a64ad1058e84dcb41d9257093723998e14c9bd66b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Impossible (0x2000a4000801200000000000000000000000, 0x20010a937e880108000000000000000000) :=
  checkBlock 7 8 13 0x8f1524ab540fe9b465161fd52a51339092a089a888f22d53212422b9ab1953af44d8fe8c84ca3d521c4575eac42555225aa97094e384458954d8fe4863226dc26352899b844d89947aa56224639aa47104c9ccae22c8954a9ce15e9e435552728549c3214154a09b99b84998e6a958810f54937212c6a20a9478914d94e7398d4d23044a2c73548546ae6b4d94e1cca9a6ce158ccd7a6f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Impossible (0x200084000801200000000000000000000000, 0x20210a937e880108000000000000000000) :=
  checkBlock 8 8 14 0x519b47d01a4c75345a6d191362a28506d264fe9510e9b3181b4fe9521c7d51aa42324da1cfa569330439f5471d54ac428d2a10ea3599218c8a307f52a544950e4cacd52d514e528ad29c2c5eeb38c8184fa4491d5398d52bd26622f2506d0c27d3564a4498c4c89b23e4aa354892a948f2c57ae113626daa17dc2354a513626d4a06195d6dc3034589913a428feb106d4d88fb85194c93ad5598568892654e599fc2cd3243d4e8b8a8ce44eba4999289292590a2f3b80a6c9d84ea642c53656a443553a265664795a6d928573554f195e851acc4aaf4b129406f34d4d164a81bd66876a8ad58a6c1ed4a598b156821d12a7294d52c4995ec6422c47d3251acdaa52b84f305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Impossible (0x280004000c01200000000000000000000000, 0x20810a937e880000000000000000000000) :=
  checkBlock 8 8 17 0x17b1129448c2557b11294993f93d80d0c48d2a2f622a9051a24a5a8b841bd1213abd0955894a264de7fa1a120434c66544cf43fc85114266a445097e832a9425a8b2654b21132b104ed454a2f5626f2229084e9bc3ca95119e837a657a1bd1153a1d520a53c9461bc3790f2109d37ac4a354d45c2832a20df4380a4e889c2051c3dc35107f83c05120576032338687214ca1305054cf4444f2a329e1e1c29912a3854a1527988ac4fe15311054d461e3fac50537bec40c794892154923083578834487dcc5529504aaa55e9b02f4f2af489520a990abd366f58841c84213213eabc9511213a4ad0e030f3d808970a749b27c0c7f0955494e27437aa4a7418950dea959c3d0edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Impossible (0x280004000801600000080000000000000000, 0x20810a977e880000000000000000000000) :=
  checkBlock 7 8 13 0xa7599fce12a4264ae4e8710c29d1b5527e82755227562349bc4e91213c5754a9c7a0957ec24991017e9c29d1b4ca2949929cf28308eace1e10159c3c36844962612761e834dc14225621667f5681852b09225360655894f214466a0df0343c0d33d2c6433554826ca990c0dc2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Impossible (0x280004000801600000002000000000000000, 0x20810a977e880000080000000000000000) :=
  checkBlock 7 7 14 0x123909c437c14af0b1388894251e1c55e70b744a89ec45baef050c041c5420ad88a4438a8448a94f2142dd11eef9e87f113058094e86162690e1889e43bd3a8902c49d296d331426873d044c844c89d58bbe867ec0506079488dd4a9422bcca7f0809fcba5784eac4de88bbd670f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Impossible (0x280004000801600000000000000000000000, 0x20810a977e880000082000000000000000) :=
  checkBlock 8 10 16 0x3f43849b44b74106a99e8574755efb08ea6d122966991850e9e57419c30f1fa09941c3cdd3ecae0fb7e9c3030a5cd67b0f349742647da1ea73bc1fc1b50f47aa49134b766210f47aa4a57082bd1213da994cfe34d0c87844c3d1e39aa421e8f5494ae1909e480a121424494c226a2a1a0c50accfe084cf5014c95a3751d40512af1010d28ea250929844d4543418509328b06680a25670f4dc14225361dead047c0d129b206a96e8275c21cd528f2bc0caa957a6c49c1ba8924932af4d82bdbb4970a45f606ecf53670c8c0ef453280ba573e8cb453f8c202ea6e8a610513e9fd32424374ba574891e0279c55284a6d3a830449fd364eace1eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Impossible (0x280004000801200000000000000000000000, 0x20810a977ec80000000000000000000000) :=
  checkBlock 8 9 15 0x13613a8384c0c405ba48486a650113b0941a54404fe1362650e632127f1324e9be1eb3027553215281bd3a3ea66a943886bbc1f66a132858681f5464f26f3396aa5620479f55287086c8d5277ac44947ba88655885189695d535186a94f21128308352a2c2426f9b84ea3ca541c0e0a20c0793f9f48f20d528295e6f01f4f27f1bcaea50549f4ad15252a0cfe09d9e88348c0d0f052c867ae50919f4a52764287aa4deb17d81bd3a4d9521129d242a91bd1f0313a1133d1f64b4de41d252207da6cde891f6879f443d0643d1e43d0e9d5496677ac5bae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Impossible (0x2200004000c01200000000000000000000000, 0x820810a937e880000000000000000000000) :=
  checkBlock 7 9 13 0x265533d03aac52ebd058c644b6422467ae14189ec9c2c4ee59b852f0302f6129713699908b121292a6d353852226b2504da5cfabd29ca97babc1c214f90a13534ca0c8954935086a0d5299598972749910958a433513a4caa47bb857b0f04bc063270870a5d19494de0e2970b193a44e15782f52e7d29dee3f84c9fc2428337af4b31ee90a13353861e7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Impossible (0x2200004000801200000000000000000000000, 0x820810a977e880000000000000000000000) :=
  checkBlock 8 10 19 0x1f684c0c21d32849f69510f4ca12b32021338ea1cb14d88f5493d047aa69e1cd5eb17d8539f63ba3c166994b8737dabdee1064dc0c9a93592a130f044c75ee9e91124b194256280abc29cda0997bc651e378fe4d4405394da6b254261e872324251e0995390663578404a74c84ca9cc6af7b8fe243354261e7b82af440d525983c8f787aa4b32be3a3dd033ec044a5c9da7c85f6879d27b887aa4f243c358fb7ba6dbb1d5e94a3742a64248a64112bd4b82467b0341848cf44baf4a9394ea4f42f52290c0d1efb3dc14afb5487b8eefb5e84de424c5eefb81abc4b52e4b50652441c34e924af75482769286ccd7b0f5881629128e2a167054cc0c1630f5e966394b34cbdcf60de9722add0b34b93d41a643764af714a3a50604e9bcee83548589f57a26b257bc3d0ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Impossible (0x200004000801200000000000000000000000, 0x20820810a937e880000000000000000000000) :=
  checkBlock 7 8 14 0x40cf713a990137334b9ba1e54e630fd8fa66b3143318999f499919809629915327a9d06570a72a5068f8790140c10f4192a639a82ce02419bd368ca6423e0687a9c11f394da323fc960abd0203039fb747f8e840d1653a6c7f828f721a9acc42a6a3210795e9212f5333e8b32a5162cc5984f54a0d4f114161ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Impossible (0x200004004801030010000000000000000000, 0x200102937ea00000000000000000000000) :=
  checkBlock 7 7 13 0x26a91b543bde70323e7b8f24b8871e5525bbfc1467bd7662969220f2f7133399bc969ee977fa0ae11fe0d6ff40d2e1472f16f058fa66247050e13c92eff7bc641fe971fe20cfa4ba8c4389b379e65bbaeba1cc5bbac9772c449785192ef31064bcbc6f93a1e122bd09e5e9f4954d828e46f354843bac7f9cd6f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Impossible (0x200004004801030000000000000000000000, 0x200102937ea00010000000000000000000) :=
  checkBlock 8 8 14 0x3fe4a9703fc5cff568633ea441fdfe0f6731e67f9fcb73e83998c7fb84b72024450f31a7e709fe2e9503f9bcb79883f9bc80addaa9d0bd3786f3f87996c6f3e843bfcf34b83fca2ad1fe9709aa7489350ef818ff80b548b9357fb853a6913323a9b29e2e0975e974e179898af4e510e9b3bce17f87f9fc4862e3e8ef09af31f54e910ef7f9e69705137917438ef7983fc5c2475d8886f21e427d6aa6e92791e60f6f3438d516ee13cd3a1ef053544ee2a136797b84e92251c5505246f72bbfe4a20c7907979a5c3282d8e6577f8c60a39195c831e5e69153a671903e9bd364a92e12b018b828e027907d80a550e274484fe75c5c2052e18d2aa77982562e6f13ab722e2554f2121d1911790c0c4665eff6a9230df0345c1fd2a3c82d8fe9b254a33ebfdc2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Impossible (0x200006000801030008000000000000000000, 0x200102d37ea00000000000000000000000) :=
  checkBlock 6 8 12 0xa3a0e3281035cbcc649cfe1196ac053f2312f3193e4663e47c43aa491bbce19088ca14ef48897af4d505e9ab3d91bbc42a1cff03bc9a7551a7cd6990ea1034720228e4640cbc8093b91bbcc6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Impossible (0x200004000801030008000000000000000000, 0x200302d37ea00000000000000000000000) :=
  checkBlock 8 8 14 0x9395224a4a9adc21ab190d6a9386074f109ad89089529e66d59ac3c4c82a47999c35c208970a23490bd53a4b010659082257b678085ea1b3187ccdaaef009b37af6670f8888ca647f26e0a384d505eb561e6f1053561f0910d4290f3bd7a999791909177a650910f37880af53284c1417b0d77a0e1cb073be4a4cb864687206090cbdded50436766f779eee18c84cbdc99a124c919818449333d099418f23faf5ded59187ba0f25206275c2319ee9982a7c408f24c85e96e3287a0a17a8903d359e5c20e135c8c3be762f54f550d2793f81e47b2d0ee9d2655220a792047f135969212923cb84bd91ccd36136612b40de9b5e95b0f09b09b1dab51d2f4df2309b748790d23cb951928d5a032b84f274c8d054657b25048bbd7a9943818666e10799285766290ccddf2341519099c8dde70a653eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Impossible (0x200404000801030000000000000000000000, 0x200102d37ea00008000000000000000000) :=
  checkBlock 8 7 15 0x1095ba3a5b11920e4c98c4ca12b74f91d23a4cadd4e80bacad09b818194aa8575a744492a4d84da25fe17a992030729e8a4d43fd368cd4d119084653f270994f98c9b13e4c94e4eaddd6730e918e4a3a5094a94e7f09b90a325e81c31d4f9bd2523b018b81fd12bd5381c3216a93429e32bd4c9e44a844a7d7a27d3a16e851fc2dd0a3fa543acfe9d378851223dd0aeb04b49b03276427bb8442add320e7192dc27c6f86848c64892656e850793faf54e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Impossible (0x200004000801030000000000000000000000, 0x240102d37ea00008000000000000000000) :=
  checkBlock 8 7 13 0xc2b713e12380d2ca9518276132f7594781b5411551c349d7792309128cfa4ea6606e108fa1d464e9314be121de91222eb1014e9aaa34c896a1a6520286b54bd0633f9d610e4f1747f2dd467d53bcc1862e11143932a36a856a6c9910a4d844c74242f78e9f552871edfe21414665549f51d02747f30bbe2ebd0ef4c91784a3213a6f21c18546b7a587b2129d2dc43612952650a0a7264eb31c5c29d468722e2254e8fadc9d54b55070f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Impossible (0x20008c000801420000000000000000000000, 0x200102937ea10000000000000000000000) :=
  checkBlock 8 7 15 0x2d9fc4485a985362244dc3d3208ecccc2dd2d46e81861f39998694764a5aa84fe12f91a327311d2d891c752a7f53853a040a79cc3cdd92a033326448e9224689204a15396a14e89405332f26695892c8d0f9a840c94b54d92f4cdfb1d4b98c26d421372f5a89aa5e53b744892f8c8fe4da84b591901142226324d95353cff398790f272dd40420323999014c96b2f1ba8794f3f9332d47f4d899c45fb1d4ba1c16a4b96e4a4c94e25c3fad49929e0a13950c9499224a70a1a864a539fcb50a75247a4cc64448fe1d27f5aa6e469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Impossible (0x20000c000801420000000000000000000000, 0x208102937ea10000000000000000000000) :=
  checkBlock 7 7 14 0x29e3280c150f13a4654e5a89b879de1c3252d4fe08953c1429d32489c2dd103358939ad324494e41536b557c8c5a81f5123abbd014b94e25e1e1d680a648ca9e0a374465de6ead5c201cdcb0129e331116ae126a13c7f4dc3c0995089b5acbe22ef91a1c112994b94e495c209d4bad4a74960a04d9de6150a64a72d450892936652753249d355387f5ac16469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Impossible (0x200004004801420800000000000000000000, 0x200902937ea10000000000000000000000) :=
  checkBlock 7 6 13 0x810ff439e67f1158c88784adc232819781bcfab579a5c476628881cd6e77a0c8b0ff77841b556e871d679888cbdde3f9e6720ef43c450584a841059c91588c9c7f93d88a2aef3c82d65eef0809ee922bade129506d202ff43cc645cff0369ce5f1f1098b90f889ab3d7781118f9b5de759cd6e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Impossible (0x200404000801420800000000000000000000, 0x200902d37ea10000000000000000000000) :=
  checkBlock 7 8 11 0x43c3ce2274a2e42444942e99a9fc48e064ade611650bce120819abcc09d2ea7cfeeb74c9c4f82ea851287a5e0739ca262225e4d06d44932830daa184adc13a40d4427e4ea18c8465065792ef33fcfe121399bd0f08b1cd1240932835bc7c20d32348107279c9a4154e636a65424a810e6da89fc1fdfe0b6ff22cdb191163fadd1301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Impossible (0x200004000801420800000000000000000000, 0x240902d37ea10000000000000000000000) :=
  checkBlock 8 7 14 0x30a048931bfcf30f337c9c4c8406672f7f91513397bfd01444203339792ad537bbc272ff9aa0607f80bfc7fc0d6e22b394441fd0e2652b0177a844bc97c044465ed57781fa8957cbc8fc84e9798202ef799ff2f4b92f25f010999ce5ed503fa1e028a92eff40c418d54b916f33a543190ef8b845a1c264c26f99a3e0749862e6f15e7b1018badc874187ec5c6304496cdeff075a26624ca12b709521e021fc254fe6f116870feb76ad2c3bcb722cfa0fe6f0fe8711d3faddaa07f31cd5ff395086abbc12b35135979d26f99bfd2f0f079379020c24b9d2ff45e1e48c226021bd2327a31a561274bcd1193822602f32964bc3ce97e884835a041a4fe6f79d2d113fc22a792248a0878bcc515348870b679274954fc8dde4040a12ec04e7533a44064e2864212f2f35840e431f3c9d2f308980825ddf1f1df0197c4632b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Impossible (0x200504000801420000000000000000000000, 0x200902937ea10800000000000000000000) :=
  checkBlock 8 9 13 0x4da2c9389f8cad41cd6a9505abcc37bae723749712f45bce320ff489d6dd484758e6b54d8eb5ba64368379a51992a2e5a8284d28b05d2cad5174882b9feb54a9fc378971428b4d86f02e9fe7f4fad4378a11fe9b459a6725b81be4a5a9b6324f5390777fc64b74ca7409b2ece4de1bd6e3d826cb71ce435d0e64ea0c1ce72a125d321cd278b83184c90e7325dff190e612a6f15e7b268da7f0af3d8c622e5912e2647b4a934de43a6d6a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Impossible (0x200104004801420000000000000000000000, 0x240902937ea10800000000000000000000) :=
  checkBlock 6 7 9 0x929b0b5799fe911394264e5ba5475879cbe323ac97bccff4d88b3ad6e99045c6509488b74a9d443921444873fd22212875081ab338887fad4d59c9648bc252a7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Impossible (0x200104000801420000000000000000000000, 0x240902d37ea10800000000000000000000) :=
  checkBlock 8 9 13 0x48e121bd3a44932d51de12f4e9bc8b1f43ea65aa2132179c6412b0993830bfc7fc9457a5f094d81fdab251159789792a6f6a90f337783be4697b5408797a6e66ff8780997e9bcd7091fe79a7c425124c8fad58ca5c3fd2f4d96e265de4bc39a7e8e2722752a43bbe660733aa1c928f384a54fe4cc274757f9e7211fe3be22878c82548730c5c254fe0ff2134a5eff1fe097889fe87256664c8998bb561ea103cdfa990ef7f9fa8c9e72f4e897bbc46445a647d3787d4b93e25c232834f8f65d11d449326f4ebccd608c9f439a65de6b0fd3091943e22284970573fa6dfe894387f2124493249dfa6f1ec3f4fe4b95e27a6f77bcc3f839a7c35abc799fe4e4cc25e5e6b1fc222739ca7ddf2309d978f688c3d2ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Impossible (0x200004000801420000000000000000000000, 0x210902937ea10800000000000000000000) :=
  checkBlock 8 7 14 0x485e609712eff386b2871aa16b114bcbddf1901ee72879dc3c4b93e2124be426f25d365b89f0734c93eb72d5060997fc445bc2484b552b0504fc44e13c892ce54284849e131703da561270bcc1feef9c9c284c8d6a24ef33fe320958ba46ef246ff6e837b8488a851742481877cbde67fc642469b79877a84f225c8ca46ef4392712784bcc939df234aad5131506a9cc0ee697f89092aff425aa97026cd2ff7492b0f464de1fe25eff77a33234f80fd90bcce141c640973f934833b8f38c837ade130543e3e030a5672a11df1927248c48dde41bccd61bc3be12f33843be7270c8d2a8cad62a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Impossible (0x200104000c01020000000000000000000000, 0x200102937ee10000000000000000000000) :=
  checkBlock 8 8 15 0x28c37bbc4264e1329d77a7c9b03fabcf64f9de0ff17112a71f477adc9951814e99274faef22eb790917273272643e93aef2dd2aa127e16f2308727e66458439b52153cbdde4844394690cec4c8fd84cbde612f3cd12fd0ff439f49d07ea653b214b89d40c1e6fd53a4b2150c648b9fe0952664aef24aff424428a11e47f779fb173d83788c975fb2f04aa854e8bc44464faff438256128b94e835bc3c25d3a3fc284fe872dd1628c4ec649b4c821542ff5384e52a7f08cbfcb792919539254ca751d90895053cf64693a2493a662f05095849fe13b1949cfd43d4e2541fb215092a794262e4243fa6ca702ebf4b2951218b94ea143917097c252a50a0c348a4a74a12554e8bbfd6e1e6af2064648bbf49b4e5e66f25e2071926d5e87c8c4bd059c8a34dbfd32dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Impossible (0x200004000c01020800000000000000000000, 0x210102937ee10000000000000000000000) :=
  checkBlock 8 8 13 0xef91a661af316ea1444286720659abcc2062ea9445fadd093bccb79cc144c877a643f533173784cbbc2228942c5d393d883264892843f4a951cbc285121ba811bd1154c5d0e44412aa96e92545d431d1215088b28d120eaa321d52835bc3c27f2f778579bc8787886a64518319ad32ff4b8851fea30892ea7c1bdfe446321fc37aa4612144e5199a885549fa8b87a1d4212b173fc2127e9bd2a7f946996eccc7989907b2d8fe4bbfd420b751854a1e22ef0a397851aa5faf3042a65e69705196c997f89dc85faa18c81475341ade1e1fb2f11912142c3e22b70994bbfc4b883146a925c4bc65fa90bcdba1ff112420fe8579c65270857fade0b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Impossible (0x200004000c01020000000000000000000000, 0x210102937ee10800000000000000000000) :=
  checkBlock 7 7 13 0x4bc4cbfcf3132a125e4353281a1212f2f0977e87e8da61438a125d469977c6499a130f0da40e13051ba3fc425ba95090a5dfe99378fd2464ca32974f8379217fa6479a8450933778f3079bbe5efd4250719028dfa997996e1329728dfe84b750f119121419fe6eb853216f0384c163e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Impossible (0x2000040048010a0000000000000000000000, 0x200102977ee10000000000000000000000) :=
  checkBlock 7 8 12 0x9ec443fd52e1079c14ff8f84be2aff415c29d1157f81ccd33d07543a84a302ba0612950a39ea66223cc22e7b9ec240738f8ed4675a660aa7146978265468bbfe3a053cbce6850fd45a5497875a150e2152a14e7d10f419d5469988853c6410a6b4a8ea4ea660b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Impossible (0x2000040008010a0000000000000000000000, 0x200102d77ee10000000000000000000000) :=
  checkBlock 8 7 12 0x40cae4d45a5470a4a84881c252a9d21e1d71144881102951129d8489d09536c24892663ea709f4293a29e2f0125e1327d8089f79889708950ca2650a09942d4e3ea74061e27c2451684a544f8914ac042663a3d839c0d3ea782a0c405fe45424aff91c05520a73e93b151fe24aff91c04d23cc48d0f7fc041ca7380883799d6a74c8254fe7d051bbcfb0110177a9c28d321f4368993ea8d4f191462a60222f3d0859e9f51d3f50153c3e2201cd0a992ec0423280c9cba26489039a667284cf4da10e994aa9c4948bc04de0f6890eb378fe3dc9c84912a353a760aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Impossible (0x200004010801020000000000000000000000, 0x200102977ee90000000000000000000000) :=
  checkBlock 8 8 13 0xef04fa5ddf190834cc143ce3a2447d204955a91148d17475ba0fa97448224eb2d4fc546e87fa2c0d2ff4b9acde5181df2f0dd279ecdeff12e4c5ba90a32f38f87f8fd4c9ace9069379d2b51155a90699c644b84ba65195ac153e9d07da58a31435aabcef9185a83c9f5bb2303ab765e977f84c9f4ad098a65fadd4140614cbf69625c28ddf158ca0ab509b5a8266325acbc9296a4cb752eff0dd4c96a16add255257f861233152247577c8d0e112ad27440c613693ab509d4c87fc0c975ac153ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Impossible (0x200004000801020000000000000000000000, 0x200103977ee90000000000000000000000) :=
  checkBlock 8 10 14 0x2554e09b8a9a56b1d46449c9c853ad67a56bbe2a0fea18083f602b58cc4446424f393f93a8cc056a048cdb2781a025518c2234f9e83ca0e3e7f53c141df118c84aa6e0a4844f90341c64dd233054e86e9849711d81857c0c25d22579470982c9c88bf41bcd222f116ebbc3adba8284bd423dbf5055795211990bad051352b8f6a341882cbd2f1f5384d9faa106b938969bc9d7e9feb53745081edde4da855e06d5aa8e324b84e55f27464ff4f49b6ec440a34a96b3d274ae09d7fce52f8c827c9ab5254dd09395d6a894dc160299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Impossible (0x200004000801011600000000000000000000, 0x200102937ea20000000000000000000000) :=
  checkBlock 7 7 13 0x3fc43b9c73838bfc1347e3b8fef34da5c3fd2f25016d0e9b3c81033d47935cf1712f7383cccb331fcf74553e5b87f8fef34d8e73851efb03fbccff4d90e040cb6878cbccb74183fcb641ccc1fe2e0ee5b20d17232ef08343a2f2399a3dce7d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Impossible (0x200004000801011200004000000000000000, 0x200102937ea20400000000000000000000) :=
  checkBlock 8 8 15 0x1231c24c83865b333dd0eff18c4787f0fc1849e819de87798990ef43bcc29d0f0f5ba0c1ff491fea70797f9fde6132655bbec0a72dc650e4c82771581c642dc7f3190e7fc05e62dc3ddfe87265c2dd0aa099c6692779ba8129d0e3991522aa7087ab9de7f8e929e1f334787f1de45c6399a3d0708fbbcee53a64ca0e68922a53896ccdfe871fe993c8232611c49e779ba871fc45e4670891ced0222e77ccc0b73387a9d0e8f2dd06e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Impossible (0x200004000801011200000000000000000000, 0x200102937ea20400004000000000000000) :=
  checkBlock 8 8 12 0x8310644c3c2661f212431112122e81a65063f88314f1944cb4246f37d81363f40bcd2e4c8ef1fd1f23284825c8d327d9029f14eb741c341339884091257539333b7f87da3c8908120e7611999c3cc6a708cadd069973840bec7f88195d121fed540a9c3bd069979b7425ae78b8ff07fa265ae1475f64c8879f64b5ce5bcc4e94454e22e113117394c778caa70ca3cc45dce4fc8c53add0614eff12c3fcbefb44cb414e3d1f6594187944c75aa75 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Impossible (0x200004000801014280000000000000000000, 0x200102937ea21000000000000000000000) :=
  checkBlock 6 7 12 0x11e612331523245c445de817387ba2a7f1c44ce4b197d9e47d8779e43de32348f21e51952c9438666fb7fa121338ca0a593a5092463ede6708829a470c65fe7120a798909c5197d9e4e697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Impossible (0x200004000801010280000000000000000000, 0x200102937ea25000000000000000000000) :=
  checkBlock 8 8 14 0xfb07132b9ce1032b9c9e1eefb8183aa645d0f7938fe70bed2ed505289d7f995f6070cf49aa51de38877c64e932a747973820a70c64e92696c414e18c9d23fcef3287bc14e70e9828e97095ce29d21a811c2242e7444e13fc9a869e56a8f1f62242de46fb265ce1de792dc29a24448e7465de2256e650fb2e873975de708614256e756a871097739a4929cee94640ba7f3483f87f8a9a56e7081d4e25b96c7f8c8869fc713cbed4a0999ce127dc641ef253ee3274c144d612909d2e7059829e673845612414758cc8df612173975327f20620699425e624f3573bbc13335308ea74b853a45426a64810f709aa58ca1274838a94fe2127b5bc143acae358970a535c0c3ae9b0d8c89d174a53f88cd445f1179ba469d778484ca69039c84d24363281424444c239a656ef304ecb6065b83a53a7152b856a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Impossible (0x200004040801010200000000000000000000, 0x200102937ea21080000000000000000000) :=
  checkBlock 7 7 13 0x19532dd2d411d3ac55f612d56c94a73ed2e14399c756a1d41d686790978fa2b111115a933016ebfc1ba7316a973f853cf66a2d499bfd17455de5b89accc45dde9a9324d60e7dcf4dd908dd0ad8f85a8834c9cc4ca5dba8a9fc6e8dd4c95a5a9498abbcb788b9c1ce897d825df64ca2407b8bbee7a8aa0c97a66a52b65a0fb4185d449644190325d0d7da94993c8839fe11e7fcc606790832ea656ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Impossible (0x200004880801010200000000000000000000, 0x200106937ea21080000000000000000000) :=
  checkBlock 8 9 14 0x91a9d171aa2be2e4ca6b2106537432a64a4852c5cb54781d506dd4c986ba0ea991124cad4a53552f110814e8209124f26a9d204ca4b84c902975ac247f892bfdc28ca12464e109ead65e9ac244c5baff4bccc16a7788a32242ff4266629c4bc2453c44f34183ebfc1d47d6ec443fcfa6a8ff4e96e5a9dd331f0a78c8b5465c22d41667a7d2b41e4fa5689fc8d4e0fa692dd6b49888329140fa63a4ad44e95a2b5121f49d5aa061315 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Impossible (0x200004800801010200000000000000000000, 0x20010e937ea21080000000000000000000) :=
  checkBlock 8 8 15 0xe10616ac5c29daa1c2878b88b94e3d5b87bb844cc8f3e93a29daa8706129daa70adc2670d6a899abc872dc7f1364396e813e8999dc8710f234ebce328321a14e4cc8daa10d4c840c354ed5799fe24ae1070cce46ff56a5c4848aa04fa868438b78ac8d1770933133439dc4cd0e9d265fe09d2fa0c9b032c05069707e7f0c281adc0e2874d888a2f0d4488aa1c9995e653e98c4e87d15f4d8c9270a74190e3f92f8cc54978484bc344550e7d88a05e6b50a788890c0d1507d81932d5446461324641dd069930a2b113856e4648ac8c4f5324082262a635a89fc7cfb117989ac6488d2412f49708ee40ccc1dd2e91a65fedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Impossible (0x200004000801010200010000000000000000, 0x200186937ea21080000000000000000000) :=
  checkBlock 8 8 14 0xaccf40ad99a0a639a88f1273e98c71328fee70e78a82bd4ef31099795f0543d360fcaf5ba0c26daa14e9b115a1a4e7f569e48a85d274fe4449ec264e0fc449fcaf0af84a23155bad40f78cad50e8b9177484bc9d09464449fc45dd6223177da6daa0ad44bec45d12b509715f1597820e9b1f2bce22b4a73acd53fc641ab49424797d8e98288acbc6a827ced4f1f8ca6de646415ef33e8fb6aa0c888888f5128491112b79c65098f83ec662ab55bc341ef3b43a1291853c644ec256e3dd1f6a90537453931415071f0a74187b5aabde614e970b78ead408792a6c48e4a5a95cd58cb75ff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Impossible (0x200004000801010200000000000000000000, 0x200186937ea21080010000000000000000) :=
  checkBlock 7 7 13 0x111385f6879e4b51d23a62e26c976a814b2d7da0dc27b0ad9186152870a74a541838a6d6a8709b0733e95a529198a9e5f648c386468ca7511232a541852cbc9194ad54bbcc26452a0df607344c156ab70f7828570996a9c241abc9fa1e46106e10f241c147488aa3dc2b58b84cb75051331f04dc8dba41abde60e15a906af16b1f5b8ad07bc664a38532dd2327089b2de3e385eeb504164a9b3da5dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Impossible (0x20000c000c01000200000000000000000000, 0x200102937ea30000000000000000000000) :=
  checkBlock 7 7 11 0x13606b9cc9d3270c0c12f019b86e9d54e708adce44de430312e50c0532ef0f226e0a13253c3ca154a061fb0f09712e999bbbc4c8a13754ea997a1c7087d29c996e83b984a725e1e1e4a12644cc164225c4e64b0504dc944ba6672dd8182652a53c3ca109753898994974c90edd54bfc26b1d308819953220695246102e1418ca4ba6489828262fd2229c9530d2ccbdf69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Impossible (0x200104000c01000200000000000000000000, 0x200902937ea30000000000000000000000) :=
  checkBlock 8 7 13 0x12f1bab70a527bcc4654287bfc375e6415fe43d6e950459328379a7c3c8a5445fa5b8b709b7f9e60a10f449ec990ff4ca5543170994f84dcd74f79a3e1194fc8d2e1192b97c4c96eaf47d423cc09b35a655f236ec0c4c8618b80a7a59acf72321c14e87a5c5c1169f13a4c94a8797881a964613e6d12f2ea744bd1699a942953a14f4b7ea65e7194181e6a504f92dfa999787d7fc642549f3a84fccde60d67d4cc8d2e22e5d3fc7984e9650e9187d29d6e83053c8cb745cf6af01fca7919ff213ea6542ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Impossible (0xa00004000c01000a00000000000000000000, 0x210902937ea30000000000000000000000) :=
  checkBlock 8 8 13 0x12f2dc97a5c265ce7f92b1cf090ff6e8e73fe4284a65fa4d81fe1edd39d6e9512e1fa831fedd7988324275242f37389712eff20c1cd02e74c80fd9ab9c9e831219ab74ff088bf542419d50e08795bfc8304192cfe39b9d6ea916b7ea1a3f5ba508870896e94287c456e2a410e6d26696dd0999327525a5dfe0f6970fd419fe50c6412f4bcc5217eb75e608936ce425cf34483acbd524c82de972f90843a9b2f8cbf43d890aa5193a8a91fd0e4cbfc8c952112329b48343c45ceef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Impossible (0x200200004000c01000a00000000000000000000, 0x80210902937ea30000000000000000000000) :=
  checkBlock 8 7 16 0x4be1af3045a24c20d28b54b9c2a4ea21eef2be2e2a43f65e4bdce91bbcaf79a0c152fd9d82128cc8e1a7e9ce232497dcbc0fd8ca472f25bbde67fa5c43d52225093a844952fd799fedd10f419ba0e66507ec84fea14a92e0fedd1baa120c28646419ce730dd465e608ccbdfaf33fcc6977781ba9b32a040aa6540a5c232fd77891cfcef3edce8354a641532f778ef8790f087ce4d28ca2c3fde6a95082126540c5c1866a09979c85197e890cd5feef1de3bc7796d1250aa5ce87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Impossible (0x200004000c01000a00000000000000000000, 0x20080210902937ea30000000000000000000000) :=
  checkBlock 8 8 16 0x112dd25caf123798fd6e9ce9916e2dd122662e45cb7132e77790d82889265054b85709b8b813d3677934fd41a24af1de0e777bf6623bcfd90a64ca12e896ea0416e9d242a1348869847e873bf49b419ba810ca41add128b0653740ca7f3bce67b0ef6eadd122626110d798fd1e6dd98a423f5ce6526a485faa14ca545083484fd2e3f419940ae8332a649573888a850e22e0fe6587a0c15c40a0cca194833ab9c4761e888419d4957ea841fd2a40b756ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Impossible (0x200004000c01000200000000000000000000, 0x210902937ea30800000000000000000000) :=
  checkBlock 8 8 14 0x10d8c9baf31ce1031939de69f054bccff4f9192332f3fdde872666e83f5e719779f421a7f3be5a0daef0ff508a173bf50f98827ddf2f12f7ea0682bcce71ba77bfe32990b782a5e73c244393e106e108bc3cff43bbc951de1fe8921283739f69f3082430979a7c1de834388cbcd3ee70e74cb74fb284e62129f0fa8cbbc266ef077cbce6e77ea068782131926eb32182a0c3e85bcbe12132f38183cd3243cd497bfcb777b743e8ff4cdde4aa863e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Impossible (0x200104000801080200000000000000000000, 0x200102977ea30000000000000000000000) :=
  checkBlock 7 7 13 0x4a85387fbccfa7554a84b508b72872c8d425a830a5490a06b5375e69902663af35aa94132549d4a57782652a610599eaa61e09913739b94eafd1060a78eaa4e53a834b95327d5081fb174a9ca995a8a10ff4bcae996ec443a8dd4596a4c93e3981852a5d0b54f8a12d63a4ea662f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Impossible (0x240004000801080200000000000000000000, 0x210102977ea30000000000000000000000) :=
  checkBlock 8 8 13 0x12ae70892a4eaa10409a5feb537413f53c0ce534ce421b397da320a98bbec13efb72b9d0620c79c656a23ab539d3aa509f0a98bbecca425ba102695a869034a0cfaa9508731941177da54ca2a54211684bbdba7502be2efb32841bbdba1377ec5c0fb2335835bcdceef5aa051228420d42a91deb51fe1dea973820d5234a127d508e56e9d4778fd1f4ca225ba20c1a506ef2556a8153c4407d86c650608b44bbc1fcfaa96e81ad3a812556ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Impossible (0x200004000801080200000000000000000000, 0x4210102977ea30000000000000000000000) :=
  checkBlock 8 7 15 0x4c90d8e9fcef03eaa6420dd54cc5fa2d63a849091fa84bbce547532e713225e811069986a060833dc5d0384c1409b97a544a932e73289950877a64810e740942eb6e81e6b54092b17020cca81448695a932ef3087f132265ba1e66939d6aef244e62641127d739f66508334a8553111ba2848c9baf339d322a4265dea11061f53228612e7090d0d2a0e699425dedd06d21cf377a1a117214343ccd6ef39d0243c1947335bbd214348b4cad6220e7909114ca129503dcad2a1ee0686ad60a0dd79cd41d66a79932e700aeb5408f5034488693e81cde3216b0339e13054e87fb740fb39116a932854bf506e704aa84dd7984bd06a973a64102205e63a8e74cbbcc21d42648eef1ce265ba1f56a813988c9f43f4eaa11021fcea0ea834c8a184b9d531116a425212252a16a574bce7425160ff3dc650981c154f1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Impossible (0x20000c010801000200000000000000000000, 0x200102977eab0000000000000000000000) :=
  checkBlock 8 8 14 0x9709772bed052d421e973e8fe579df230754b8977792a0eee540c7f2bc879064bbbe469907d09530c3cf28ca0a1194ec0d6a254dd07554c3c81ad437512974cbfc11213b1577c64dd3e84bb94dd3bd321198abbd6a374112dd9ac3c8f04ccbc8f4192e5ab95030971e487b753292903103155abbe4604864aa93cc3d1941472ad49192e3e83e9e552dd7fa1c25e9d419fe1fe952b420d2a9982882a5417c752cc84a9395f61ca14b3181a2b3b4442868f7fa5e4ec6412f2d986562743dcec90bfe070508195bed6a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Impossible (0x200004010801000200000000000000000000, 0x200902977eab0000000000000000000000) :=
  checkBlock 7 8 11 0xe71ce872329f0739dd06102b5528ef1dee710f77ad48b438fb083464727fb9c1dd5a41ad53e61119978fb4f9de27c4fcb51973877a1c3f4fb39d027fa7d6a6e9cc0794b8ff6eaa4fa444779024dd19739076e9f5121ce1de694656a4bdba814e84353b1913d4483fc5d2a45d3ae7074b9d2a2553ab54f89f1194fa5c22efd1067d3ca32e704f9c48122ad404fc351719419395aa754b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Impossible (0x200004080801000a00000000000000000000, 0x200103977eab0000000000000000000000) :=
  checkBlock 7 8 12 0x1cd068128623173944089588884c45f6a90fd424ba2727d0893ec2448c923a87b4abcc19672dd88bbc4444752a18dca733bdfa4ba320ef91c3d09262ff1193e9ca3ac441e67531bed5333088bf5ca242729d7115480f6753cbfc41830924d6508509cca9438f71177a0b1f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Impossible (0x200004080801000200000000000000000000, 0x200103977eab0800000000000000000000) :=
  checkBlock 8 8 15 0x21295889947f8ad45a124260a8107b0952792efd88a321398c9217ec45ca14245bfc0ca7d1f8509bb430813b9f4f65a85ad65171177a6499856a0456ba62e7296a16a1e6813ca540baf31d502ad1de0ea0fe838b9952a0f28f56a26221e49f2aa13efd2227d3ca33330fd79bec938832d4106f3a492a7906579aa6222a427cf21c56afd74c5c3fe3227a790a932923153373cc5c3cad622ef1178889ccb43e9e5528cb954b151210e70999879cce324e47ec549cad63a0834596b2182820e3223e9f39c84ef4c8099829fd069293c0b57ec55d317266454455fa3fa2d069f099278fd0839ac7e328abbd4a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Impossible (0x200006000801000600000000000000000000, 0x20010b977eab0000000000000000000000) :=
  checkBlock 7 8 13 0x4344364677a329708b434ca2232b8e88ba043ca54f60f2fd464a94fbec1a50d4590d4f902b50fe549329092108ca464b35bbc9f4b877a7c4f9fd6a8292d242b5415ff01040cbc3bd034d53e8b077c7cf69909f45c148abed0621c7f0be21dde388fe09dc0eb31922ae94fa0c22d0e77a6d6a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Impossible (0x200006000801000200000000000000000000, 0x20010b977eab0400000000000000000000) :=
  checkBlock 8 8 14 0x88ccc548fd0a98bab5f65a9172a4568a4cadfa54bee231505ac45054ac048f8890959cad63a40474a3280ad60a9d1194ba6e4a906465ba4648cad4dd88888a32b53760a20a47d6a89027ddf199a87f3bc9aa7ce61bb033f44be33058fa0d3a1316eabc1fb0d979ba57a0422f273f5f620739445ba1359797c7f50a543d9116ebbc4bdf66e87ea841fcc6fb4a92e2846ea0c1f65e977791721c25ceaff3bd533303dc652e26e955087ecbdba1df19376223749ba560b1f53896aa43f52aa1057c8e4e1425d7ead4dd020d3e9d8cc143f427dfab58b8152979189ca84973d9f44aad5de6ec460299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Impossible (0x200004000801000200000000000000000000, 0x20030b977eab0000000000000000000000) :=
  checkBlock 7 7 12 0x22f150a98b9ca1362643f9f5534d13630c16028f8569841326b548c30f7b9e477877984358549de75439f43da660220b1d12b87ccc40d0e7d0f6997ba5c466063944b933011df153f8991034d9ef053bd3ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Impossible (0x200104200801080000000000000000000000, 0x200102937ea20200000000000000000000) :=
  checkBlock 7 8 12 0x734ca1c0ca9958a5e29c5794e95284994bd7add0959e9fa12f6ea64b17284da640ef4d9848b3184bdba8739a257ab513a09d37a7d325382663a26dba39d0d1608e95eb54483fa841ccd69b3753323013e6337a2d12246399bd33215ec14132b16e84fc144de0a8b26ea74264225415e9b91ad4224445124ca2d2a90b742256a13f394c93790c157af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Impossible (0x200004200801080000000000000000000000, 0x210102937ea20200000000000000000000) :=
  checkBlock 8 8 13 0x5e887a74d6439a44a9de4fa24222b543dde9b2a408737c45ba0eb11738284dd3a97a102692a4d62250f1191a0a7308ecdc9bb9d4f3f884b9d234f8849095eb9c425ce9f45936f31ce23a2bdba8982a1a09b95bec53b9c0e739a9d021229b4f82468586a252ab51120633fa252a4cb762221afb1cc27552e707d42a1ab584849c854a93efb04a9128588ad41bb316a8255bb49224538829bcb544a16232306f4885ac44c222efb2d50591a4e2bc9f79a6c84828aa4889e682a9dce088d262e812a5ba0dea70a7888e784a7ce55a9ce7ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Impossible (0x200006200801000880000000000000000000, 0x200102937eaa0200000000000000000000) :=
  checkBlock 7 7 13 0x95c9c888828a53699516a104dc167a80ad4086d3cff0514a3f5aaa1218fd24319232b520305399366f24e4d84369e739992180c8c24f238b90d143235a84d5d30d4863249e0a83020e128ca1e6a4d67a03cd467a4f6127f2a404a8f3491d9ce66fd8b8a909ed767721243114ae3ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Impossible (0x200006200801000800000000000000000000, 0x200102937eaa0280000000000000000000) :=
  checkBlock 8 7 16 0x12b45ca90fd9eb544064e54af4117054183c942355173743893d4c1cdfa1ab216ec5cde06fa393c4250e8b0730735ec266e4f427450a54de43c25110de8322e6717739051061d317404f6a50dd49e7a74880c9e0abd0bd4367ad5082af5063dac69e7f0435359d8b16e93573aa473af5064d81bd7add152e7222908e75497afd436561ec1064f90b9c2b812d5321738f6bd45c7c1fabd4c90a2a4bd0810eabd4494317419050a96ea0ad50a9418f64aac420e0a08924c450145dbabd4d91f13d6aa0c7b13d4088b9fcfd52854c24fd5eb9d16af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Impossible (0x200004280801000800000000000000000000, 0x200302937eaa0200000000000000000000) :=
  checkBlock 8 9 15 0x17a873f91e0f2a91fc21d52fd4f87f07f88a944855ebd15211c3f57aa93fa1ca68b1059a81957b095482262e6f090bee2e09f3cd246d8891191aa4fd9ea3e11707140a7cb12f66a1356a9325ea1c9aa32b154c2445cfe4f827e7e791168707526ac5531104c97e7e4f84aa7c47c7f21254a7daa40a1c8489ac252a0a943a7c7f47e42bd25bf66673052c45054f837c3d7a4fc484b199c25050b1728b1097094157a1ab114153e7f9a89da9423f0990a0a9f13590b96324fc17b1f30a7c528d52953e72cf4266762f4050a7e7ebd21edf3351ce7217e898af51104ecda9f4fe66048d7b1798c3d0944484a229f9ea1c13b8fa7daa2049dc7d235e93227c7daf5113c887b549f27688c7c12d3e05b7ea7e7e88ccd0f2123248e121232795c84a2291a267e4442bd0f9188795c6f374849cabd44cf62e0eb112f5094fac55283 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Impossible (0x200004200c01000800000000000000000000, 0x20030a937eaa0200000000000000000000) :=
  checkBlock 8 8 14 0x11109e1ba87cfd52294a977a0c6e893c141df3337b7437bece60dd40a2427f0f98aa4548878787e88754cf5bb211521df116e9f6b1415071704cc151917a0a95ec444ca3305a99118bbece6133a3bed190f79dc15069f050aa505464e620d5e8784eaa43a8a987b7487bdd3377837c9c1dedd414d20e6b14484462e77a252a0ef4d942690dd77936895ecf45790f77bdcf61eea11193a84667f331bd054f4f77d8992a54273086c648cac6668287daa49b3be7a7ba0d3f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Impossible (0x200004200801000800000000000000000000, 0x20030a977eaa0200000000000000000000) :=
  checkBlock 8 7 15 0xad74a332301cdbb113a51284c5c0fe853d8939366f075939372339a541fd2726cf623a5526c8ebec991d284a324cc8ce62032d4341961a7f26d069f054c3d061527310f4da7e7b21c2726f8084ab742554301142f73d83de4e549bc8758bbe4649c93a8426683a39ee7ebed3e06f4d8e23f893c05069f1397b86f0f23f874cf5011d2a1398a141a7e4e27b3f2bc3a67a80c950f4dc8e0a13e4464f231ba7d9110eaa926e4683084bbdba1529f7d8ef1d3271522a50e49cf64fa6c26327a78a49fcef3d90e1d3274f9ce460ef88952dd0ef438274ae87549623dc3c3d858cd43f93b4fc9dd288c1490873779d220ae9938b121a9f21d532341cf4919235a8ef6ecce2ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Impossible (0x200004200801008000000000000000000000, 0x200102937eaa0a00000000000000000000) :=
  checkBlock 8 8 18 0x27c889ba5ebcc416424854a14a82c853e3747789f4a953231061327f1329ca6e470509ca6e0a4abcd7b0104e4a9979dc31a7e4627c405123be2209aa6d33059cc8cf605ece64a4860a88c8c1329b20e0a9f6abdc1dedd4890a2f4854491e22e132950f7918c6bd829bc2252a246895eb744252a4084f98c0653da662284c8d7a3745aa33237998407bbed0f919bc9f5e9e6a94d879c7c4fbdc2126335936911de1ed7a3792345c3a41aa639a9be2e0d55ec25ce799fc48cde79a6cef4a874974465e640ad432875849d2bd135849de8cb553e61039cd7090de2470f1e6e9319fcef4a8328b57b98c7f3bd3e8522e1ad3e06f6ec5c9f6a84ce1b1979832a147d374bd037a55ba1957a7f73aa506b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Impossible (0x200004200801010080020000000000000000, 0x200102937eaa8a00000000000000000000) :=
  checkBlock 8 8 13 0x109088a663f0d04ee4333868919232a4f34ecce12d503fa262254413a6f3f9373d7489aa7a9d2f61209a850955e9fc2697a9b4cc149081fcde5d8891120a889fc4d623338b890c1d114c8710d5274fe0ea9d38cd426b334ec648b830d551928e8ba6a654e8309d57aa984b9c4661a9090902c95d2a123259947354c45175e89d0164ae954d90907335c4552bd05ec468f0d2a3176a854c44939ac1d4e66a92145d3a7f73bec93828f2393ba5198683a6a22231f8cc3527799ca7781952a0ba4ca54e69b3bc13d30c14ae4c50104c95d2a9b39c9d7ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Impossible (0x200004200801010080000000000000000000, 0x200102937eaa8a00020000000000000000) :=
  checkBlock 8 9 13 0xfe999da54de80c8cf302553305919e6b51473de864664e11952c144a9117bb54c6fb07b9bd112f893cf5ce8083fc24990d59383fc24cafb20e88888c9d32414274e282cd612e70e98290105ec04c699246e993ad52a0e2fb569cc4057a133113a62e848731e4232f7829333dcbd6a9c4224fe9387b31859111416126539a55f60ca871e48f11e3c9e7270e22452a8084661b23798919f69547c48cb24ca12915e9cd6a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Impossible (0x200004200801000080000000000000000000, 0x200102937eab8a00000000000000000000) :=
  checkBlock 8 10 16 0x222040a1dfa836ac640bd90ccd1621d21242153217ea12bd41b9c26b197989504d6132f5493f7da0daa06aaa66a0957e9cca95ec244187d8fd4ca0d7a22d53217384d4152fd97b5507190bd08354bf64284b9e3e9d050a96421fc266229b07f799cc133273bcd6b5073379275a8830379ce4aa13493a0def31e683448909426f2428303cd06919ac02cd0e46a1399067f9cc9c4fc0aa7f50ce6ba92a6d33055ec041cd322656a12f4a9cc398992252a9b2a5f644424efb264cb230496726d91a6c1bd23a38889e5f609b37c05327382890892ce5330522225f2b54897a5444a6ca95ebedaaf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Impossible (0x200004200801000000000000000000000000, 0x200102937eaa8a80000000000000000000) :=
  checkBlock 8 9 15 0x2b6124f5d31707f4390f37a542656240483879f654c20c7337ac4f782821d426ea6449d1277ad416b499789977bdc07b98e5e4943cde2d4a943ac418cde3f8e99e93f03fa867290a64878deb58092f7bc164610e91a844c8ef099cbce6919242467f41c3cde20a6e86f48d115a98448dbaa943ac62ebd0a98b854a850e03ee232f37c8dee8f83c9df230bd1baef9184e899cbd7a28efb54924ef8b9bc375528758b545e8bd5a84ce32832d41426ebf552d5123848e95aa0abd4e9210a190a9448c1ddba48e126f97a3e132a114333424febd8084f1baa947c4260a13f5eccca96ea2e7f2d562f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Impossible (0x200006000801010828000000000000000000, 0x200122937ea20200000000000000000000) :=
  checkBlock 7 6 14 0x46419506d586a0440aa422506204febd0dd5488cb544aaa61a07da33336a952815e880aa44a8a5355030d1061f66e92502bd2786eaa4125024b52a5ac340932341502bd5798c425196a815f099798d2a06e925aa8ca0439a247f5e83f92c2bd026354cac294bd1f87b7f92709eaf6426e831a556b4757c0c4bd063f83561b2f31820642693d84ecca81086cce76631ee320fea9355baef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Impossible (0x200006000801010028000000000000000000, 0x200122937ea20a00000000000000000000) :=
  checkBlock 8 9 13 0x5eaa498874aa65a5e854cacef6ebfc4c5de5783a4e27796877a743be5ea58cc341ac5ecbc8304aaf6922b50e7f91a3210d6ac8d19040ccd2791a32bd579df0904665e815e8959cc771c2af18e6606ad24c72f0952a496ff35835506355033f01fa0e7e951025286ea749525aa4fefb083318374d663449224e840c7e831de7f03bd0665184719fa1c47c7e3f9ec4bcaf9998d2a20c7f3bc13a4b3f8c647c7f3da54358fe91025c84ca124c639a257ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Impossible (0x200006000801018020000000000000000000, 0x200122937ea20208000000000000000000) :=
  checkBlock 8 9 14 0x374406b25bad4122992a42657a909de3be2e3303da2480aa62e0fea91e54e0cb11384152a73297b014c9248baddba17a7b1e4829cc0f29f3f84a9fcae20a952f47f398cc39844a9d7a77924084a54fa632badd6b2303f9f4662a333266a75e86aa9e0a12a6102a4f2651f4c62257aa71fdba091cf5335398c0c2651cea2bd2547f0953faa29f5a96e830449cd6a112bd6e84fa0c45c923ea54fe0733296a44906bd2554e1173cc9c15309444ff3f8a8868735e9530948413e83a8c44e102f56a573993e54cbe66fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Impossible (0x200006000801010020008000000000000000, 0x200122937ea28208000000000000000000) :=
  checkBlock 8 8 13 0x2642e84caa4fa14739953335e93a0baa75284354a9f212bd2549982a0c4093e4a884a54810faa91522a54a4a9fe9f998a927c5493e710f64fa9cf21316a93a485274acfc4867ea90ba2652a1954a9f41bec4c832c45235e9022b4203278b870a55f689088af4ef41a6422f317fa02a99f85d117888ad4cd02ef0caa93cb7449e468c886ba49910d30a2b3b4a880bfc909de24eef9d974466468aa230d4f89bcac88c5d3b0718c932ef27c84841c4505384c21094ec8e2a13e834dd2339cfd7ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Impossible (0x200006000801010020000000000000000000, 0x200122937ea28208008000000000000000) :=
  checkBlock 8 8 15 0x9912209153c8dde7fb745387793ea72129d908991dea748a0c1ff47708b7848b7246276570534c7372ba0d2321d6eef3fc4a87495d06488f29f5a96c09fbfc992bc8dba0954c95d060dd48a42571222543c90747106811fcbc24495358992bbfdf6024a0c8282566249485f66327cbcff1ed4e374b55b8990ba2657a4aa0c24448af435a567a5386aa441c5aa7905ed467e9792a8399becb70ba10680af5323892d49d1f24e833852a2233704ad34ba88bec254d62bc8d220ae27a57268ca915bad53e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Impossible (0x200006000801000828000000000000000000, 0x200122937ea30200000000000000000000) :=
  checkBlock 8 10 15 0x212950fd9e84d1fa8921a7ebbc4653a9e9bb212e844c360a1059ca25094aa040c641cbd1f2786374882c7e0601fb3d8693e5e634583edfa793a52a4bc4589f210c7232b20d2631067b919e425813c9683042974973397c65dea5041a242a66681318731f689254de4848096b2f3a422ca61f48b358ff74ccd050fe77a0cd21bc1d26ea0a811ccc60d674924df2f0e937902af08b7d9ba3752a829d2ff8e9014241a53a109319248b4497422d3a6b081908ff0507f40612092811bd12956a810295318df2f03ed059ea04ba56abc4265e4abbcf6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Impossible (0x200006000801008820000000000000000000, 0x200122937ea30208000000000000000000) :=
  checkBlock 7 8 11 0xde571ee7afb054c74f211d24c8c88bec6f4aa0add082a05060809252a996eb54152d54bc4588b44c15234188ccbc1bd12e941448cc6955a81f5522065d44c844cc14264c6956e8328de57109939749511733455f6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Impossible (0x200006000801000820200000000000000000, 0x200122937ea38208000000000000000000) :=
  checkBlock 7 8 17 0x40a7c244794f8feb511d5287f0b7828399742667349c9a790f22ea15018897a0da6552a7d6a6ecdc375de09234974e90d3050d52798d4a09098e0a7ecbc414d27f5e96e1fa409aa5d202224ba3cc842f4a58fba414a6d9e9211b4691d23c8d2a52f63f05074a94d211cf2b54fa0c1072f6a9fe20c99bfd7a5b818ccb3323a113218ba6e4e65f3d4153efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Impossible (0x200006000801000820000000000000000000, 0x200122937ea38208200000000000000000) :=
  checkBlock 8 8 15 0xbd2769f13b7488c9d29f2f63f0517add099cbdf608348e233d07ecd4932f6ea0a3fc48d323edfe77b74175028306ea049e6f6a8ff089318637f8f62552f77b743fcc63dad4831ba15a7d2e889749bd7a0799ea66fb03be467dc44ba5ead45a84450b052d506378ff7dd453e13eb511107d2eaf56a6ec8413241a7e3f055b9cc3ecfa1ff054a888a3a6d6e84cc141ee0a950379a56aef528fb1f66ea548faa4153216ec5c52841cf5baef6a84f11f37c1422eef9ea0add037cacd64a9d2b55e90d01b54a653fc8eb510534a0c6f0b53567a82bec47c9a07152a0a5ec656a0795ac84354798fc14e941ced3e7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Impossible (0x200006000801400060000000000000000000, 0x200122937ea30a00000000000000000000) :=
  checkBlock 8 7 13 0xa545a1321054c3666e90808e9549dc54bbe664240ee6f97cce32970465fa913783f63e6f4583be33334b9013f5092672306ac066684c66422671974a84015cbaa18f96f5d45c1421aa920c9537854ccdfefb074c64952030507ea44ba74a84e61fa97c7c5664222b59979c319080c648cc9e3e7fc15160ba359cc105939bc4abfcae8b5b88e8d26f0d6119459df3337a24830958e9ed2e1130142422dfe8085d3992f210fd2467b44a129507b8cba44664e4648980c14feb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Impossible (0x200006000801000060000000000000000000, 0x200122937ee30a00000000000000000000) :=
  checkBlock 7 7 13 0x45a5c1171d1a6664bdbaa9077bfcda7e92ab507f037a85de41a1c9599b544660a1212556a7d95dc21015abfe3ab723e1deb520c2d60277820a86936328310636ad63e6f4587140445c7c2331f3b8809bd161163b9bc2032f3ea1c8cba55209a691520692ccbcd5459ac1ae5e8777ccd2e0774b9395a9f6690b5116d590a0b1903bc34e2e901dc7fbecd7334064274aa4fea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Impossible (0x200106000801000020008000000000000000, 0x200122937ea30a40000000000000000000) :=
  checkBlock 7 7 12 0x7ead40fb115a9aaef07788b5ecdd6a9504aad66e0955aa65ba09bc453eb577827cca4c9deb52941de4ee464d5a8b56e94a955ecf40509cd3eb54c82d5fa652a54a25c25cf2a1375aa0ba9f3541a5529706b8c84c9ace64a92eb52849996a8ea2edd5ec8451d32050a65fe52a7c8b5a89f0de4fa8495049cae4d12a26a0d3e6e861073248c26d155429909cbfea64644e5fe994f84de4f392267e52ad57b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Impossible (0x200106000801000020000000000000000000, 0x200122937ea30a40008000000000000000) :=
  checkBlock 8 9 13 0x4ca7ebabd25e08b4caf56edd048e4209591bbdaaa599a129706f4c94a266061169912ea57784c85d264ca8b09182932734f84445d4f9cc0de7b248e69704bcca99244713781ccca99244714fa2d7ab5069888a1374475baaf0ef45842a2d2a4391d57ad532829aa1deb53749391910977a5d426e837a5c12432a2cdeb527cd72f2122a52e09f8ca2c99a5d4245dba06537a2c971cd6b2107e9de6f0deb70ef3796f232bd6a22f3d057cf516b76ea542726f11f379ccaf25d215ac157a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Impossible (0x200006000801000020000000000000000000, 0x210122937ea30a40000000000000000000) :=
  checkBlock 7 7 14 0x1ec444e15a870ad52a9f0ef8883c952fb4aa94bd12a02d5fb3f7d943113853e0ef88c8c206921fa794abed4a13988c8d7b3d052c661ae91424460a1aaa91d2bd0bd35552971326a87ec657aa19983f62296a644be1a7ea220e3218c9214a9d225e0abd5a84ac44811ba4452a43adc09f96aa666e11ba43493c64dd97884c8d1122edd4aaf62a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Impossible (0x200006000801400880200000000000000000, 0x200122937ea20220000000000000000000) :=
  checkBlock 7 6 14 0x2ba841e4ae52c1449e7a06d20c441b48e1cdfa5d07923a95422327e9cc39c449e87388a02a127434adc0f26d4cd013293aa55acdc15cba5282967b27080c0e42fd2dd6a0b52e82ec054b5325e4be024ee3f21206e9446324d4529fc44adc3a4e24d51113aa58c96f1f0fe4654a5aa425bc060a830419b4b55b8fd999522de2afb0142639bc266a1054ec256e26b09998b78a8a908990a33054563ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Impossible (0x200006000801400800200000000000000000, 0x200122937ea202a0000000000000000000) :=
  checkBlock 8 8 15 0xfd419218293d739f61fa8303a903214bdce829ba578f96e4f04a8815a9ba4b2de961ecb79b874c74374d2b718c28f0525b55063a4748e98c8e95493d5bc24419198296a99a2b1f739fc7e8a93f4ae5b87e92cfe464a90d53598d2e0f3337dbfc2e80bad590d1d2f4b8631aa8325c4192f1f4060a11d2583ca04ae472327ea5c835a86ac647b1274b906632a5ba25f1922afd2a5f60da1054098e133504198ca9848102972a6424b7eccc4bdfa8cc55ceaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Impossible (0x200006000c01000800200000000000000000, 0x200122937ee20220000000000000000000) :=
  checkBlock 7 7 14 0x9ca420e798bf5de6921a083738fd7d97662890e7848102af41842a94817dc3425d06ef8c84ea5c25dfae74dcdd0e73481cc3632a5073a14a5286329f9085498c3f642e71064ba94528a97d90973a7cd64a82a5354be1277b9d0f330dd7e84b9fa9d294dd8c82bdfadd8b850a94295fb2121ddf01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Impossible (0x200006000801000c00200000000000000000, 0x200122977ee20220000000000000000000) :=
  checkBlock 8 7 15 0x405faa4a724342de1afb1113f53ee70b786a061fb0d889deb5358284c735065738ff4b88fc0c975a942fd099d665a04bc7dfb5973bbc13efb418412756a32ade4210393ce51f4060a6903dabe1a117a5c556a1b5215083695b1173882c0c7dc5c578fb3f9ec2046d32a7e4e07b90abc45d213f93e4865aa113d90a02b51219795efb13e27e2e13e4f25e42e77e80f6977e901a6cb427a7b27d15ac827e573d4c622e7779e43fe967d80f2652056a470c6973ee5e040a156a405424708098d5e7fa5cfb3d8419f72f4141b5063c95a850484ba7932a853e3f49ac1413b058f9f7210438f257d65117ebbdcf1921a49e0a13586a431f4563216b0d10647e1b0539cfee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Impossible (0x200006000801000800200000000000000000, 0x200122977ee20620000000000000000000) :=
  checkBlock 8 9 13 0x2267a568657e9d2e703f66e695a88aa041e552ff7d82672140bedcf1d03bcdae7438a99083f4f254b9d5a08595cdc204fe77b9c8a87922a69205fa0f32b77cf423e4adde31b9cfb3990b215ac442230d4d4fe0ad889fc86a6ae905acdce73681ceb25d21b1120507198f84ec6603051ba112226133d738374fe830d22753e8aa02b58e86907d214d2b510a0859e9f5ce10a695a873bbd1f6ec840ff375aa1c3f4ca6ea56223fd1f23ee70e7289034d48139e128088344a7e0ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block377 : Impossible (0x200006000801080000200000000000000000, 0x200122937ea20a20000000000000000000) :=
  checkBlock 8 7 14 0xdd0834fc1427e0a12afd73888cf5ba9912a17b1127295484485cf054cad44a84cbf5056e882a249ca54384fa695a93e2d44ac15ce9d1ba17a779a54a0ca44a0d3e23add2950e4e486bec528a96e8895ac7415d5e2be12444fb424e154b9d2b1510923a2429f4757b054189512a12b1106f3589541512bd4c93a5709d44835a14bd4cc7402e9cd7a6b4c94a9f5a844af44a87f0419fcae955ea3a82a652127423abd90aa5bb01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block378 : Impossible (0x200006000801008000200000000000000000, 0x200122937eaa0a20000000000000000000) :=
  checkBlock 7 9 11 0x1bcb53749525c152dd3792a4b906bd1c20bd7ecbce98c871829029f0f673a3a7082ea7c19506a52867a152e707395cf2bd4a839d3f1774874b8511204445ba3ed2a16a952a4e640af5131508920e32152bd6e89909f264fed544424319242b53fa94f225ab51fa54b741fc44932dd93af4a54a86ec6449cfe8caf60b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block379 : Impossible (0x200006000801000000200000000000000000, 0x200122937eaa8a20000000000000000000) :=
  checkBlock 8 9 18 0x12f2199ab41ce71ac882995063fd52bd077c455a2221f70d529425ea0e7a384a57488cab4bd102e73ed131507fbec3ece2e74157a08ca04e66b102e91c220a5d4c87140ad440d058f8449d26b2e81358f974e319264e9384a901331997975fa549bce6bd09ac34fb17a9a9c281c7d158c8164ea409ad528288faa47f74a950607dc855274c743ee424395274b850556a7424f055e89d0132fd2ed4c3f49da9a957a5484265ebd085aca9643190854c83f4f24ea22655282e8e6995ead45a888c9ca51324e913195ec15060692eaf42a64214afd4397a14abd829fd4301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block380 : Impossible (0x200006000801008800020000000000000000, 0x200122937ea20220200000000000000000) :=
  checkBlock 7 8 11 0x1ec27a633c87973bbc45e5e0f2654ba0412377c650990a0a54b543767a39d2e1f71713386c648c86a92d2e44bbd021d41030d6aa5c7f54ac42c43d9e41624b27a041e5fa733a8409e473bbd0315225f197e9f61e606162e7779d52ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block381 : Impossible (0x200006000801008000020000000000000000, 0x200122937ea20a20200000000000000000) :=
  checkBlock 8 8 15 0x7b27c47cca2056e0b75aa54795e8bd037a554a5eb9c21ab53287ec44a5384bd06f32898c5df6508e12f56b3d4a8a574a7cff1506ea557a5b94a4f84acce3e27c374b54aa0abd448a52f45285bad52a82a7c27e326ea0ad53fc042d451d2f444c70d0734f83ac252ebd0975e83ba5ca52549f86a2ee103297481739ba4fd1791bbc0773abecdd4a8848a51d5f66ecfc1314be7efb259dcef4b829bec3a97a5b4faa6664445b9f50505bc65025e92a3bce12dc1c2653d96e40c653eb58f812188a4663778d55ea448291717b097386ec9cef2dcfa0eb17070cf62ee714ab77d8732123a4ca635aa544864614a792161a0c2466127524efb2d42d4e6b72e9170653ac24194f2b55ea7cfeb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block382 : Impossible (0x200006000801080000020000000000000000, 0x200122937ea28220200000000000000000) :=
  checkBlock 8 7 14 0x1090ef84877a542771932880cdcae4663e9f5aac40ee998f9521de8741408788965de3ba645eaa40d6bd908b582a7e0206981c7d1715221c6b3486b7397aef16a0bd80a3e5d90836c24b52660a9f5385f10d0ca9945c28a42a71b8909742b8ba690e2810ca057869050a995aa7d627303e9cd322d416b1586a94894f81ccba14a6b4f952a7039c753e1324f9cc4c8734f9ad7b019084760253af4143091130d05ea64e71f5382156a4cc86029f8289f0529f55286a2e0ca892d53f150990996ea0abd2b9528b865030ad57a90a0a552953f014a81ccba990ba32844bec99194b58b85a882cfd32854261a9501a53253a14a586873454a7194fa22efb6eaa44167e05b80ad442c84ba20a1754e8ba120d33d7da144563254a948fa2ab586a7d627f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block383 : Impossible (0x200006000801000808020000000000000000, 0x200122937eaa8220200000000000000000) :=
  checkBlock 8 9 16 0x1125881fa6325b549f2f031c853206386b5562a9044bf4a91fcea1d41fd6273a0b1f259271ec294cafb1fa7d93c6a9fcc6bd1273dc0c484c64844f4c6a52f4f64051f6a822b318c9116ed5d621aa5d1aab13744cc816a88cb5562a9101529338c9ba0869a642a510d5297a04c94b0d10d4c902fd2c497336ac66ae6313d4054a294b1409095e9ee5e204bd1356a94b2113d88ac4267217ec7c264a52f45889e9ed7b09abcbdceef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block384 : Impossible (0x200006000801000800028000000000000000, 0x200122937eaa8228200000000000000000) :=
  checkBlock 8 8 16 0xe713990b54508856a88573a94242dd8894a9186ec45ceb101d6321bdcf210fa3aac532a904ee0ad52590528ed539d323a90508cc149ed545cef1321d3092793d8b9dee74e88bba542bd112162690fb34ad439af62210d82a43193a4828bd3c9d2631153290a69528de414a53a48294ad51d21054e9942f4f26310d5a97a6991834ad505888429a4de13a6f18c8a90a69528ec348869a56a6a9521d25d2653a4152721ae9101329e46921b15529ae76203370d52eac4e91350a99abf4a50cb1190911588bd74b9c175327489693b1f90c142a4739983f6433d8ba4efb3a824241829cd429f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block385 : Impossible (0x200006000801000800020000000000000000, 0x200122937eaa8228208000000000000000) :=
  checkBlock 8 8 14 0xdd47cae811212baf4a5091122dd7797ab11051c4a5369217e84093a6d3f4d69f08bbf532588b1355523ed7a1034c96273a047e88cbf5aa37562a9097bf4aebd8f87e9d421c92a92844862e47d52d51127484bdfa5d3a4e750af4de06ecbce73aa044c93308799aa445e420c32f8ca05fa80b5403b93a84de264d63caf5de3bc81081414bd8c9d217a88c64fb549b440bf40fd3497a7988902b5111428ef1a427aa4e9368358f2a91214c84f1e552657e9d42b8da2e815243379b57a6a82332f5e974877e9210fd90c450507e9bcba829d2bd5aa853e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block386 : Impossible (0x200006000801010000020000000000000000, 0x200122937eaa8a20200000000000000000) :=
  checkBlock 8 9 14 0xb71904b62b4f8c891c05deb51174056a1aa8116cb58c8e7102fb0c21f6bd8890275549c273070d24a9153112d8436667110288bbd272a612266ef2a41957b11175324840e675444a5549c3337d84cc6439852c853a8690271088a126513b81a76b20999d99602ef25ae15aa5c5e84ec64e71a5de7d89fa4e771192eaf4ef077c05051a4bd4c90d4056b3b0a92653a233095e8e90bd8c9d273264ba759182a4ca85034995de8c974464ea4aaf6220655488aa74eafb079328d24ead54a7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block387 : Impossible (0x200006000801000000020000000000000000, 0x200122937eab8a20200000000000000000) :=
  checkBlock 8 9 15 0x9712ebd0d54ba645e85e9c2b52943ee2270870c349552877c8d7b3d21ae93fc541fad58c9f63856a09990bf4ef46439cc25a9ac3f612955e87303aaf4a5159f614aa91ccd72116a953f88caa4e12944354a4c994fb0fe978892d9f61843f88cc36765d1d4d6225094aaf52e38425d0efd07ec64d643a64464e64b8154ba974caf4a504bced7a70a0614b191fe0ab58f83a4eaa923273b848b874cf56a7da945a82dc24fd2d65e212b54aaf62a9d026643238ea222326f52a0a1125d1de1df334853249e1207f4a9cd4323013a6f2e9ce663bc4c8d6738481fa99399ab3326f0990c6409cc452393d74ff055e83cc449d025542733f93a991213f92e12e594ea941ccb20aa3f4e6974c8e2528284e6990ef9ea0a1faa139a54a53f83beb241632594247785d4b8fe994eaf56b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block388 : Impossible (0x200006000801008800000000000000000000, 0x200122937ea20220220000000000000000) :=
  checkBlock 7 8 11 0x1be4e7ea6425daa25ce73c8aba5d62ef07dc5d6a2d431a9442562d51f52e10526a1532811f60b191ad4e73ece20b16e924fe032ac5ba414f32339c6f4c8414ca6313301132d51f435458a644656275319df093ed2ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block389 : Impossible (0x200006000801000808000000000000000000, 0x200122937ea28220220000000000000000) :=
  checkBlock 7 8 10 0xfb2f0fd7fc0c3a6423fcfe40d627e9096aa547e8fb3f50131840dfa998f8febd202405aa5897a8487fa94ad1626aa042330997909588f2bda48969aa29602751ba81202202849267a1fd623caf532ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block390 : Impossible (0x200006000801000800008000000000000000, 0x200122937ea28228220000000000000000) :=
  checkBlock 8 8 14 0xf2992c4d53ec1956252933171ce09982c7cb10dd6a94a5896b17939fe27a991ff177ea54959373762e16b3d3a6464644acac254e950c5cde1ba12aa182a6409550a64de415cf2b8faf45e88110e855a8ff7d888cdc354db1f738de49c2f64e1324d4288694a85299bc17b018c84d1118a9ac7494cdeb5082cd63ee79d86501350a73288f2e73a90103aba49539a02329b412a999ebf4254e652af5429f12a254da5e879379019184c88baf6233d454b16e8a51e44a9cc8508588a1317111a48296935b8bc549dc7dceef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block391 : Impossible (0x200006000801000800000000000000000000, 0x200122937ea28228228000000000000000) :=
  checkBlock 7 9 13 0x589325f0e216a718c84c9e5fa9f14217add3c884af5ceef00fb7ea55332f2f81e532bd20447d2a255aa12a475ebf4de1cf3d02766f01918b5379cf1917a8884aa84de73bf53e2f4889aa5e9bc13279254dedd26a5562213e4a976125262ae777d5c22eb1265020fb9797c6f4a840d12142797e8aa6f5e83c92a6f48c2557a889aadd77840622b514245d035ac8c255fa142fd5a9d2829bc8abed3f27 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block392 : Impossible (0x200006000801000000000000000000000000, 0x200122937ea20a20220000000000000000) :=
  checkBlock 8 8 13 0xfb109939c29505aab43edfa953a4fe12a970feb5588e71317ebec12a7f889c2b58ec5425c3f93a39ad42f5115abf4ef4a84aaf49184cc5d6a2644ca54a55e9fd430109504a9bcfea139d7a4b8950e140d5a9d07f0955ea860258a656b1f082a649f37852ba452a843c8fb4f9d250a262a1aa9701b532ef0b58fa7d427917b058086a9642064eb53ec3bdba992941c277c5cfb6e96a17a654c83fbed3e8925d62af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block393 : Impossible (0x200024000801090020000000000000000000, 0x200322937ea20200000000000000000000) :=
  checkBlock 5 6 10 0x2d431c5c2b9175a94e9f02d6069092135cf64641abd0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block394 : Impossible (0x2000a4000801010020000000000000000000, 0x200322937eaa0200000000000000000000) :=
  checkBlock 7 7 13 0x2327f29217b51958a92f4b58ca5a4b5191223fa7dc22924acac2d57a4c84fad491708f725a19cc2227f12339af687150734a93e72824a539a4b6194b588a5e1f437aa642730408de47cac7725a5d7a0ad728a55493e7f02656a772b85acb4952b53e7304b3ba5dc333 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block395 : Impossible (0x2000240008010100a0000000000000000000, 0x208322937eaa0200000000000000000000) :=
  checkBlock 7 7 14 0x21b112429912309232a523284a42ad2228ca12b505ac566248c16b25a3c642267b09828b52a41133732abc830991214ca1295a19527388af4152bd2447f2b45e8266b317464e63fa06b5a38449329511792af4de1527f40d4ae103de46734191220d5204bdc24cc340b7239fa5ebd419027399884c0c1952a929cd22106399522a54a2952b0d174fed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block396 : Impossible (0x200024000801010020000000000000000000, 0x208322937eaa0280000000000000000000) :=
  checkBlock 8 8 15 0x96c14e139d4c0a9709ab0d099a049188a42939c27baf65e2a41ddc292a547d0a7889c21de668a921143889c337125a19dd037baf55e06ad1d2e41a2a4f04a9cce186812f0924a424f5ecbc40cee24b3f1caf770848a5c50e2292d1d151493ba06f75ea3c5a8225c26b5ea0a38424337378a6399273ba06bd7ba2aaf3dc8c48d6a8789143cde48e421329127e7f6aa0a1bc53abc2657a610af9e856a0482a5428e6f2d512bda89cc06f39a451315053af4dea98888f0de1de465295c418485ca7b919fc24ab5374a5478419fd0337d1dc317 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block397 : Impossible (0x200024000801000020000000000000000000, 0x200322937ea30200000000000000000000) :=
  checkBlock 8 12 18 0x14b09588adc2dcfa15eb715eb54aaf4152a57f8970890dea990bfc955e9178aa744866601f49e4a98d17115ba0a20c0e66544a54a91035b89f54c8412b534f96f0502649584cbd2328aa213e4f44845a7c4f9ad52044984c68b5bc4431835a2d3e1cc398731169735c844ca55ff331520b58ba252b155e81fb119fc5c20d165487337cbcb706539822d130541a7c27437a5c7f93e6b9785e93254bfc264e69f4accdaaa7097881a3caf3db845081f6432f40d1e25c309dc9bc0d5e153110a93bc84a1089908909c3378e840b85213b93781abcdebd918a1256a1c652f1330a9869cca1a3873484a9286471113312247912bd20ce503ccae3b03a3b844e606266bd88a0a20e5e1430391b553ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block398 : Impossible (0x200024000801000000200000000000000000, 0x200322937ea20220000000000000000000) :=
  checkBlock 7 9 15 0x152ff3863b211072f02babe2e22e830fd8eaf418cfe20cd69f739fe054a94fe45ce741a06955bc5403cc75527ecf42431941a950573845c4faa4c7531fa54a0c39d2f3592b336a89798c06aa7cc72f99c643553e09797ccdce8bbf425e4f242ff3184b0e7113fd3ea95e827254c44d507f8b8449a61edd2d416b0997b9c8ba5e13ed510d318a5214a94793e2a57b1135a0ea627c2f53f0581cf56ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block399 : Impossible (0x200024000801080000000000000000000000, 0x200322937ea20220200000000000000000) :=
  checkBlock 7 8 17 0x11d739fc20b0304fa1b1139cd6829fe7aa710982a2e20b4729d3e45e1e1748ca94048cca6344932854561a070c9d1531a24998ba542642d5326170b944c81f67b23375c26a9ce1c2dd0dd4a80b32d709f51e6507d88a9d158baa4709aa354ba27a464ca53a14a94561a9f3f8e10c29f4542262e848654f8ee065868faa523d52153178a9fd5eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block400 : Impossible (0x200024000801000080000000000000000000, 0x200322937eaa0220200000000000000000) :=
  checkBlock 8 10 14 0x12ae1354a3a461ce919ad2ebd1fa394a99e82a53b3d5ec541e4fe2944ccce428285b11997a424bdfa243174446f549cd055e81fa5d979cd056aa9c1e5525a84ec860a14b3d888549b4b5a38222855794a54d4c7eb965e1c3030fd86aa4a76abdc16b050d50ea86af66635a5cf78c88b9cf311ef2120b270bd9984fe2abd7385aaf50d4860b1938888a330d1478ca129d0792e88ca23518693ad50ea1d4e66a852c853ae73f826666539340a53a9fe469d088d1d332d88ba750d3fb5448e621ce2207591cfc1d6461ce2273a5c05b9f99622af998a70af3a8732be233390af55204e9fe2e4760686a3225f330995ac0c92af497470af86842cbd179088bb9cfe6f025e432f8c9212670d2d4f216c194ff1754a95c2b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block401 : Impossible (0x200024000801000000000000000000000000, 0x200322937eaa02a0200000000000000000) :=
  checkBlock 8 9 14 0x2543dbdc2a5ce8baf41fe0a194125224ddef0370870a562e232f70915eb84f64143786f44c5c22642e14247083a9f4fea920470848d2ea93866648af5ceb12322468bc34112638baa5aa025cf6b1a3a2a4bcaf54a4f230895a887ac5527ec5d7a099a65fae525e2bc6f01ab3f1fcbcc69799a2a4bdfabd1113c9231234b881579e57a6a88bb546aa147d07347912bd2640bd1fcbd2e038c8cca40af511578fe7558aa5cea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block402 : Impossible (0x200084000801000020000000000000000000, 0x202322937ea20200000000000000000000) :=
  checkBlock 8 9 14 0x2dc2556eb5074c960a4b8a50973db84bd5aa74414bd5a92ea700539a50eb75a9bb318e8fd0899ca32b511d9ca557a08b43ad5c31513226b17464a70e992c7cde1c25b45413cde14f19384ae4ca45ba12349090c74dea74b88ccb51d023caf4b988a54fe331547c1bea6919218e91f4c9cc90a5d6ab1090a54dd828aba842f54319052d0cda2f52206fabced392664255c274abac4df438cc14123395e8474f2872649ac6562dd9285ec8c8c919496729dc1423b395e922dd5394b0e198c8c1d257528709d2694657a0e12f4c26d4f9210954ecc51958a3a5b25d6af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block403 : Impossible (0x200004010801000020000000000000000000, 0x20a322937ea20200000000000000000000) :=
  checkBlock 8 8 15 0x6ecec246af829ba1ba7d255629909512a4e95a9109f2be872110e1529d2f416cee54d1d154782f4a924c855edd58c5c2421e4de52cde7617aaf3be461d25ea3cef2543be46f747d3a12e7b8489dd5e7b08aa3b3f3dd1e10f317792d5792425a1ba779e97a3a62a49478830f202ecf532772bc8c6f57c5c9f037c5c971d2bd3dd1e12297779370e94a8f21e54a5b4fcec11e5908f90a3a91d1e92048d24833bd1e3218c4dd229f1bd3f3983d8ee910913ba655e8fadd62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block404 : Impossible (0x200004000801000020000000000000000000, 0x20a323937ea20200000000000000000000) :=
  checkBlock 8 10 14 0x1234789d48d0f0113748e122129f2bd2153827e7e8715e4fa560274857cdd2358ad415e9521e0207b90abd4e16a9909aa251f2106f4795e91c0562dd04248b369968e45c2256aaf099849d244a7c1bc83a9c7d4e16a2332557c8c5088cc8e4a539195aa7dee4644a97b092d43da742d6121be3ea75b8579bc4ed6a56a7c37857af4dd8b8b75aa242d49a15e652257a990ad538b75aa4b1923e15e952b4bd5381bd233d8b84ecf5195aba48f82d4afa1a545aa756e9182f4e65bcd42f5222f56b3d8bc256305090a756e09ea25431705ba252a9084861292abc9f35c8e021ba6d4844f854ce480abc9f91c95ee133251324dc1bd52dd57c5c3c812357a467a90c5dbb014640915eabd2e24abd82c2562d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block405 : Impossible (0x200004000801000000000000000000000000, 0x202322937ea20220000000000000000000) :=
  checkBlock 8 10 15 0x1c40ae912555e09a8517a834fadc106af829055bb84132970715e96f054fbfc8488ca7dc27f96f151d213b8c9fae117a56bfd2e038cb5c27fc556a04b4182a66d8c9d283389febd0835a94ae18281b49a891fe06fa5af52a1dc4fd272b93f058fad56e9d04cabc152dd57942bd112b78bc040f719a594b5aa0a18d2e4542953e27c0f66d2067b092256b055b8fd4d47489f5b95e93ad4dd0849099a89ad4e325d1d2a54fa2e1129f02b93f099ead56f052322a7191baa920a6ea1c8aade964bbfd7aa7 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x200004000801000000000000000000000000, 0x2001029140000000000000000000000000) :=
  (branch 100 (branch 88 (branch 116 (branch 77 block0 block1) (branch 128 (branch 84 block2 (branch 74 block3 block4)) (branch 132 (branch 86 block5 (branch 134 block6 (branch 62 block7 block8))) (branch 136 (branch 84 block9 (branch 74 block10 block11)) (branch 140 block12 (branch 123 block13 (branch 138 block14 (branch 143 block15 (branch 153 block16 block17))))))))) (branch 83 (branch 128 (branch 94 block18 (branch 84 block19 (branch 74 block20 (branch 54 block21 block22)))) (branch 123 (branch 97 block23 block24) (branch 138 (branch 116 block25 (branch 74 block26 (branch 81 block27 block28))) (branch 143 (branch 121 block29 block30) (branch 153 (branch 116 block31 (branch 81 block32 (branch 74 block33 (branch 67 block34 block35)))) (branch 116 block36 (branch 132 block37 (branch 136 (branch 84 block38 (branch 75 block39 (branch 57 block40 (branch 48 block41 block42)))) (branch 152 block43 block44))))))))) (branch 123 (branch 97 (branch 99 block45 block46) (branch 127 block47 (branch 79 block48 block49))) (branch 128 (branch 68 (branch 94 block50 (branch 89 block51 block52)) (branch 63 (branch 119 block53 (branch 99 block54 (branch 94 block55 block56))) (branch 58 (branch 84 block57 (branch 82 block58 block59)) (branch 119 block60 (branch 129 block61 (branch 99 block62 block63)))))) (branch 138 (branch 68 (branch 139 block64 (branch 150 block65 block66)) (branch 115 block67 (branch 121 block68 block69))) (branch 97 block70 (branch 90 block71 block72))))))) (branch 99 (branch 97 (branch 88 block73 (branch 83 (branch 106 block74 (branch 130 block75 (branch 94 block76 block77))) (branch 123 block78 (branch 78 block79 (branch 128 block80 block81))))) (branch 94 (branch 121 (branch 105 block82 (branch 69 block83 block84)) (branch 105 block85 block86)) (branch 106 (branch 121 block87 (branch 79 block88 (branch 127 block89 block90))) (branch 112 (branch 88 block91 block92) (branch 88 (branch 121 (branch 89 block93 (branch 81 block94 block95)) block96) (branch 82 (branch 121 (branch 98 block97 block98) block99) (branch 130 block100 block101))))))) (branch 101 (branch 97 (branch 123 block102 (branch 88 block103 (branch 128 block104 (branch 83 block105 block106)))) (branch 115 (branch 98 block107 (branch 93 (branch 94 block108 block109) (branch 88 (branch 81 block110 (branch 83 block111 block112)) (branch 83 block113 block114)))) (branch 112 (branch 98 block115 (branch 93 block116 block117)) (branch 94 (branch 127 (branch 123 block118 (branch 128 block119 block120)) (branch 139 block121 block122)) (branch 88 (branch 127 block123 block124) block125))))) (branch 98 (branch 106 (branch 93 block126 (branch 81 (branch 79 block127 block128) (branch 117 block129 (branch 121 block130 block131)))) (branch 91 (branch 115 block132 (branch 95 block133 (branch 90 (branch 81 block134 block135) (branch 80 block136 (branch 65 block137 block138))))) (branch 88 (branch 81 block139 (branch 77 block140 block141)) (branch 112 (branch 79 block142 block143) (branch 115 (branch 82 block144 block145) (branch 121 (branch 82 (branch 95 block146 block147) (branch 79 (branch 130 block148 block149) block150)) block151)))))) (branch 97 (branch 105 (branch 93 (branch 94 block152 block153) (branch 83 (branch 84 block154 block155) (branch 78 (branch 128 block156 block157) block158))) (branch 94 (branch 106 (branch 93 block159 (branch 83 block160 block161)) (branch 93 (branch 127 block162 (branch 135 (branch 46 block163 (branch 33 block164 (branch 71 block165 (branch 20 block166 block167)))) block168)) (branch 123 (branch 75 (branch 112 block169 (branch 127 block170 block171)) block172) (branch 88 (branch 75 (branch 84 block173 (branch 112 block174 (branch 77 block175 block176))) block177) (branch 83 (branch 75 block178 (branch 63 block179 block180)) (branch 78 (branch 74 block181 (branch 67 block182 block183)) (branch 128 block184 block185))))))) (branch 106 (branch 93 block186 (branch 123 block187 (branch 128 block188 (branch 83 block189 block190)))) (branch 93 (branch 114 block191 (branch 84 (branch 115 (branch 127 block192 block193) (branch 80 block194 block195)) (branch 74 (branch 91 block196 (branch 126 block197 (branch 77 block198 (branch 63 block199 block200)))) (branch 69 (branch 129 block201 block202) block203)))) (branch 88 (branch 89 block204 (branch 84 (branch 115 block205 (branch 75 block206 block207)) (branch 114 block208 (branch 74 (branch 116 block209 (branch 76 block210 block211)) block212)))) (branch 83 (branch 82 block213 (branch 130 block214 (branch 136 (branch 76 block215 block216) (branch 76 block217 (branch 142 block218 block219))))) (branch 78 (branch 112 block220 (branch 130 block221 block222)) (branch 123 (branch 68 block223 (branch 63 block224 (branch 58 block225 block226))) (branch 128 block227 (branch 138 (branch 68 block228 block229) block230)))))))))) (branch 95 (branch 88 (branch 89 (branch 112 block231 block232) (branch 93 block233 (branch 77 (branch 121 block234 block235) block236))) (branch 93 (branch 106 block237 block238) (branch 78 (branch 106 block239 (branch 82 block240 block241)) (branch 123 block242 (branch 128 (branch 106 block243 block244) block245))))) (branch 105 (branch 93 (branch 91 block246 (branch 115 block247 (branch 94 block248 block249))) (branch 83 (branch 115 block250 (branch 121 (branch 79 block251 block252) block253)) (branch 128 (branch 94 (branch 130 block254 (branch 121 block255 block256)) block257) (branch 78 (branch 138 block258 (branch 143 block259 block260)) (branch 138 block261 block262))))) (branch 93 (branch 91 (branch 65 (branch 130 block263 (branch 115 block264 (branch 106 block265 block266))) (branch 80 block267 (branch 110 block268 block269))) (branch 115 (branch 94 (branch 65 (branch 87 block270 (branch 119 block271 (branch 135 block272 block273))) (branch 57 block274 (branch 145 block275 (branch 49 (branch 153 block276 block277) block278)))) (branch 88 (branch 84 block279 block280) (branch 82 (branch 81 block281 (branch 65 block282 block283)) (branch 76 block284 block285)))) (branch 127 (branch 80 block286 (branch 75 block287 (branch 125 block288 block289))) (branch 139 (branch 106 block290 (branch 94 (branch 67 block291 (branch 61 block292 block293)) block294)) (branch 145 (branch 106 block295 block296) block297))))) (branch 89 (branch 88 (branch 110 (branch 76 block298 block299) (branch 75 (branch 121 block300 block301) (branch 130 block302 block303))) (branch 94 (branch 123 (branch 127 block304 block305) (branch 83 (branch 110 block306 (branch 130 block307 block308)) (branch 128 (branch 130 block309 (branch 110 block310 block311)) block312))) (branch 106 (branch 128 block313 (branch 83 block314 block315)) (branch 91 (branch 110 block316 block317) (branch 112 block318 block319))))) (branch 81 (branch 88 (branch 84 (branch 82 block320 (branch 62 block321 block322)) (branch 79 (branch 86 block323 block324) (branch 114 block325 (branch 119 (branch 115 block326 block327) (branch 64 block328 block329))))) (branch 106 (branch 123 block330 (branch 128 block331 (branch 83 (branch 143 block332 (branch 153 block333 block334)) block335))) (branch 91 (branch 128 block336 (branch 138 block337 block338)) (branch 112 (branch 123 block339 block340) (branch 115 (branch 83 block341 block342) (branch 121 (branch 82 block343 block344) block345)))))) (branch 117 (branch 91 (branch 128 block346 block347) (branch 83 (branch 121 (branch 79 block348 block349) (branch 115 block350 (branch 106 block351 block352))) (branch 87 block353 (branch 79 (branch 88 (branch 65 block354 block355) block356) block357)))) (branch 121 (branch 77 (branch 88 (branch 75 (branch 83 block358 block359) (branch 87 block360 (branch 63 block361 block362))) (branch 83 (branch 75 block363 (branch 87 block364 (branch 69 block365 block366))) (branch 78 (branch 94 block367 block368) (branch 128 (branch 63 block369 block370) block371)))) (branch 69 (branch 83 (branch 94 (branch 79 block372 block373) (branch 106 block374 (branch 82 block375 block376))) (branch 91 block377 (branch 87 block378 block379))) (branch 65 (branch 87 (branch 83 block380 block381) (branch 91 block382 (branch 83 (branch 75 block383 (branch 63 block384 block385)) (branch 88 block386 block387)))) (branch 83 (branch 87 block388 (branch 75 block389 (branch 63 block390 block391))) block392)))) (branch 125 (branch 77 (branch 88 (branch 91 block393 (branch 127 block394 (branch 79 block395 block396))) block397) (branch 69 block398 (branch 91 block399 (branch 79 block400 block401)))) (branch 77 (branch 127 block402 (branch 112 block403 block404)) block405))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = false) (h96 : c 96 = true) (h122 : c 122 = true)
    (h133 : c 133 = false) (h141 : c 141 = true) : Goal 201 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 201, (0x200004000801000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 96 ∨ i.val = 107 ∨ i.val = 122 ∨ i.val = 141 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h96
    · exact h107
    · exact h122
    · exact h141
  · intro x hx h
    have bits : ∀ i : Fin 201, (0x2001029140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 133 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h108
    · exact h111
    · exact h113
    · exact h120
    · exact h133

end OMA.APpair40b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair40b

def c (i : ℕ) : Bool := (0x2100408041002c0026000811090004028002401180305000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = false ∧ c 96 = true ∧
    c 122 = true ∧ c 133 = false ∧ c 141 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 200 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 200 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 200) (d : Fin 100),
      0 < d.val → a.val + 2*d.val < 200 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 200) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 200 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair40b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9.H2 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h98 h86 h78 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair40a.forced c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h98 h86 h78
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h133 h141 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair40b.forced c h102 h113 h104 h111 h107 h120 h108 h96 h122 h133 h141
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
