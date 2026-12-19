import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 196 positions. The second does so in 194. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair32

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

end OMA.Sharedpair32

open OMA.Sharedpair32

namespace OMA.APpair32a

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 196 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 196 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 196 c → Valid 196 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 196)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
  intro c hn hs
  have hN : 196 ≤ 218 := by decide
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
    have hvm : ValidM 196 c g j
        (Nat.land (unpack height code s).red (tiles g (low 196)),
         Nat.land (unpack height code s).blue (tiles g (low 196))) :=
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
private theorem block0 : Clash (0x80001831000200000000000000000000, 0x30a81c2082000000000000000000000) :=
  check 8 9 14 0x2d6260fd34cca611cc8d408a71096ea1a7334d2a2544aa9df237421287244b6274474eeb529d031916a8d81bdc0573aa2448d02a72660607f45a2e4cd0c435029b10d7d932d34a89f22c1e5329b23ad311e2065745bf54a1fa3f5131729c1f269c55f653a543f51b34cae5390343421d363f9fb1534cf28b5684cc6c8cc5c8e845a04898c95a12aa74dc0c26672455a67b881a06330d5abd408b409174fc153a0fd8191e4f95c6b52895a2c52a7c46c348b8fb4f83a95ca745bd55a027e36ad98bd50509f7da1226d4e264fb14f159d88d45c352ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x80001831000800000000000000000000, 0x30a81c2082200000000000000000000) :=
  check 7 8 14 0x3f91739cae361f24a90e1e1cc56a2ca505acdd394488b52c144fac445a0a27c528fa8b4389f5891b4aa6c95bf606f50f57d8fd4562627422b0d89a2c1bcb60f30d8aa561e4342260a9d07ebd47d45a94294f545ab4828399175344499869237aa5606e104ec64e6898a57c8374f5434fe734a847512588f64e8375ea8ea250248c6606f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x80001831000000000000000000000000, 0x30a81c2082a00000000000000000000) :=
  check 9 8 16 0x10d11b10144b4e5aef1163f895399a6f501dcf70d10eef22da639a7422a9587843e0b173e4ef485161ea957b83ea32e13e62622ae102561f2d10f1d7abe446dea7ebbda6a5086ad5ee1177a83a9f46f235ee95399deb108b0793e91d45be437834cae8b43a0a4ac0c12b0334cde438289bc630fe8745ab41f606b120e4c90f1153ca0a0f643cc52ad38688ec1415e46870fab110d8287d43a2c1f4ae4ca5606b57a905046c66063ea2c3ea5421a81a2d0e43c40cde46a2c46d16f54aab5c209539a4610e7f265eb1b02566f095688c92446a2d6a10ea57e919119a0ab49921a8cad409586a1d6ab17ac0c4ecde4c83ea2d0e4a9030de07b4aca612ad1213c91f4a8954693b5888095c7f2429543ad61a10d569434b7e88b2644363225636b57ab4dde9b1ea3bcf556890845deb05242ad8d98d160f58ba548b2843f5c290886bbc294d6871c3213d516ad1177a9f2b1819170871169b9787a9b4794a942a50fb4a881a54a521445bd5de10945e1a9570ab5a69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x80801830040000000000000000000000, 0x30a81c3082000000000000000000000) :=
  check 7 7 12 0x950f5528858fe6d13289398548a936cc442ccea541c6c15d52438870e6043209bd521cd3331368872369944846cc6874854ad3087428b13f95207998bd60621ab123a869dca9698d3116993b41071b969ea79206872620d398c6dda0578dcc5ea9544854c6c8b0fa44b4c10e678dc0440d6243bd54a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x80401830040000000000000000000000, 0x38a81c3082000000000000000000000) :=
  check 8 7 13 0x1eaa71ea2332144a8c4c810eada1c6d4e08a71234815185691331454816985393b3f14644c2751e51cc5a634c274a7a6a047b8ca241e50e3d932ad90a2c26c44a0e738d8857b82b9fc46dea89518a71621cd4f1b22aa31462c62a8d22ad38b846d36425a73d058a3cfe4b53651899087209329b28cb169cc6429503dd4e8b8c93607384a2a9b0439c4ea455164696240c65468585101fca34b3b91611a951de2a9b21209d3f9dc95919ee08745cbcb18aa8da70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x80001830040000000000000000000000, 0x3ca81c3082000000000000000000000) :=
  check 9 9 15 0x1a6991f49d2144ae1282a541093d90e5893d3a0833db15330d0e28088d8688e832c748d2f8fa633687d27e20e3b0152aa418b138692a11a23c8d3698d52233110874584a98c8722cda2625367f193dc342234d8c98b0581a9c11b0d8183150d2691a830ad46b4d5225418b2b82c0d1223b03202a952a8c0b139c3cf621e7353a46046a66630f46c3dac53607f44c6d461325298b1b43c3163645a9c4b420e812551a62c6cae2548153a8e2e1fc833dcd304a63a8d11d41a64bea30e22768f7b93611a5f0eea55198c1c4da20e73589160989fe1e37a3dee0714c91b3125b070f73ba95472b03395e3611e39c6d4e45896820cbe52cb5238d95c234bea751c5d52464879ee12a9b699ec69c1c28e53231062470f5395251a04136958785490b41a3dee06d37bdc117153c8434aa6da62644c90e7b9c547310a94192353936020cb25f46a2aa920546b18687b0f6528a545a1d050d31fcf644a5422a79248e21ed2a8d92954ac42551a6284197e360898ccc5160c6772a42b516893f8991c4236328ea243b87754a95eea3071459170f79894646a2c4588b8291a7b946812c63211b312048aac4a35483dcda8d62a9e06f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x80001830010000000000000000000000, 0x30a81c30c2000000000000000000000) :=
  check 9 8 15 0x1cdba52a548b8830e7177aaa47a9daef03bbed171178a9ba7cbd4e70f076c4cee418ed0711da7f234f6435ba7306e9fc9e834a8dd10d3d5067d54bdc3991d81812aad819fdea8487b0faa52749f9f30d14af5778909de9502b6432312b158684aa127b778869f51502a9ecfe957cb4dda9b0ed1daef918f53b50615317052ca63aef03fa1d293e8a1be62ef581843a2ea50da81c3410a573b850a14919f6952d89d0ee854191507f248e2950da3d848e63097ca150e22a954360aed69a7c10e654688d4093640d2a4f83d61f231021bb05236874a9cc1ba95415ee48d292331b7ac0cfe1177c881be52a40d1af50f5878fe0f795ca48dc5ce606b46922f52551581b7552a713a425367b883698f5818852127545cd37c852bd426cd3328424ca7134df2ed083389a6f743846bb40d39ea154229deaf92742330d7b88781b750208d8ce4941a34850fe1297aa04916ea9cfb54823685388855487f1531b7dbd40be21df271428434f9388d23c8fe8756bb53ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x80001830004200000000000000000000, 0x30a81c30d2000000000000000000000) :=
  check 9 8 16 0x26c7f2a4d3384ce95076b852a45839a248b1da652848a2148911f33a54d226cc510981c4444916329c4338ed3fa85f2632460f5385131745839a6c7f236e14a842917175481e61331109989c4a1116f77c95c385da1c5155383597c70a9cdd54850be4dd073389ee3d5c29503997dc217d166e94ea92b92334c35a2c1a7078b9f221a7cbb63e6707cc8dda7d87daa4f940dba7f091be4e2708c24a8dd548a9152fb8d8339c444b84dd81a9cc68d0c2255c20953c98c4a9ddf607cb74ef4b3dc1e642d31039b8f5699f66345a94848dd7d844a7f23242fb76915136f53154e40c2bbed0909b2b93a213433f5f2ed3dcee04dc850d769c22f8716e8790e2989d48f9fdf34b081bdd4a29c8190af71fdf21ea8d0719ca2614b1f8190af96ecdc22aed7c94a709bafb45a1c222a54592a06b45aa5f61ac7f0d3459e43f88d919f669984224d61fd1669844c55f6717a8454f28b2349508ca24e31703e6865538a4242a1c1fe567c87ac5e3323086cc62a90bec2f83fc8d1b318a1c7c3f5153888a9e642898bb4dda0ed42916d310e1da85234877d8ff07010a9d8cb162e7d8fb45dea4648bc84fd76a240f57d9168935a95c29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x80001830004000000000000000000000, 0x30a81c30d2200000000000000000000) :=
  check 9 9 15 0x1a67b1a6a510362b84f911569bb43b61a14a6e9bd160fa631fc1fcde8b7c8434ed3d5a67b1117ea94f9779e40215da6791bbe361f477a747f07f7c91a8b81a1c1ba7f819a67083c9fc69bbc0ea7f3db8612031a070f6ebe4f5384d34583db84458fe5488b2a5c2f54c86ecacef01fce270c3422b3b2089d70933213db4dda950ed1daef9183b642431de7abec6f0de10aa176890a85f689318a183fc5470c85f63d4485da7abee366345822d0a8725448e1a5098aef2742561ae10858ea465298a1167b709f3218181461a8b2a418a7ba6a465289922445d1715768a570c841ee1a4454a4292122e45e431522e85265da455ea790f6206993edea045d127931c547b27485768869fc6d1da9d70a55a69f18a112e14a93e13af72641ea8931be42431b2a98a7aa7c3d93e454c607cd0cf637c3d1b3987bd0c7ab8606953f81c28d338e67d04698c7340cd60de737b81b60639be48d4a9fd520a922aed386861db2103762f318ad0df619c6eaa5218d8454f2dd8798c12b438788bc6d0e7308722b193f48d7694a1da95295c31307eb86260fd7a9c23d8cc1c4668d4390d4f8f50dd4686ed0cfd7ca1c7aa7e6e14ae13d47a8fd3d5c27b87c0d16a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x80001830000000000000000000000000, 0x30a81c30d6000000000000000000000) :=
  check 9 8 18 0x10f041bdc31b4df26e8d3033cedee7a9a66320d4a7d2261cc09dc4c873d7c91320d4a6ed05ee0ef52848626f77ca2b4169a2e6f1ea1f47aa0c122f541b4d4a0ef0d6ea644aa6c4891e122a57d81dcae8334c4884c6031d41bd4fb4ca8c20dde11f2169a06122fb0e21c506488917d90a4cbd5469f10f8b82031b35946a93288d1522a52a978f30f04ac7c4ac451da6a2f037c848d528b98c73031c8d021332354c3c07b4c91a7f3cc0c033c5e068d7ca8dea14a9507b4c87b46850c153e1427b4a89f14a9548848e1a7b20a9520a9f4ec0ca3708275ba7344c2421ee1a88cc4415091ee56dd39a542228d51889a1c10d3fcacc69539be43e5054a8954c836a35112652212a236566f0952da74f61024ca34951f2a3046cc4da52886a35ba9131c0c4e8505fadd0dd87a3cc621e6311d86b7532133030fe23b536e8819fc3f6268f7c98c47823df313047be4dd2e9fb2b319327337aa5eea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x80001a18400000000000000000000000, 0x30a81e2082000000000000000000000) :=
  check 7 8 13 0x951327e8c14a8fa8b1fa4392a113113f5de9b07d3b452a65074daa44a81be27115284bd1295769150eb212552e77842a5521095909d499182ef4dab4254a5448fa3044494a8b56823643c653138922851124aa641cd2a08545a24e2309152551b90ab5da2242562a7ea1438843c55122249b4ab05c29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x80001a18010000000000000000000000, 0x30a81e2482000000000000000000000) :=
  check 6 6 13 0xc10f6ad41484a8c4355a60bbc04167e9d32822ef9a2a0a8a9961aa34192a0698acec455174690aa327d5aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x80001a18004000000000000000000000, 0x30a81e2492000000000000000000000) :=
  check 9 9 16 0x2644c9ec84a8c44e22514751cc3aa561a11186cfc9da95137ea2c226a588852a6410b114754a797ea1a4a84bcea29475318de8b14a11f979d61a0a59ec45094750d7e9ed2e0f652c744b8f63047b264a57e84b9d47d9ee1a790f62127b60916954dbbc23b07358f60ea0751dd24469c4de6b0efa08ea7b9793302cb0683154a83e9ec3ece69518cf74f87d07527cfb3089f3e9e48aa52954d8ef14194bf4267293c86f2329f144751ace21830d465df2f044ccd3e52bdc14b159d8339bc751ece22940b3498aa3e7560a55162771546c3062a23652710755293e3d91f2f942182751ec608c69f3883dc552a8b1292670d2a44fa562a8dbed46f510a12f2f7a87a9e44563e7a8eaa32f89b0fd3ca5dde12aa31360a33acbe1a28c4c9cd2a7b07586a328903acbe1a256127ea5ce22883dcf2510a24c8794b93e7b844c5485519340854ebdc794592e014672898ad25465f0de2761e5463f116993d8792247b2653e9508d4d90946cf2212997b819d166f12e7b1369f212994a84b8bf3908a945124b9167b11546cc68ba7c95519c66204dc34f646cbe4b81e4f69b25ddf45034ce5131522a154f64f9321cc1e6464bce67b224a90693d946112147593ac365f1520a5642ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x80001a18000000000000000000000000, 0x30a81e2496000000000000000000000) :=
  check 7 8 14 0x44c3470a74f50792127b45c3da7e1a8283da2c9f7a9ee95077a2cfb7a81372f44c9777bf41e487a489dcbdde21c7b4b9ee08b2bcbc874dbd4fa4144d9165184e4f71b7dbd52a2329b036986328b08cbbd0e22d2af53dd42a503edea7d4383ea953604aa5ce2f583a223b53225420d1a4342548399a35f6f5115428434e29b1f285235ea11b150ea974abb546a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x80011a10000200000000000000000000, 0x30a81ea082000000000000000000000) :=
  check 8 8 13 0x1d44492e9508d458216634508d2fa55db1712e41deaa90fd459521da9b3ec1fcf68b05917d1aa93a80d6754b91333116fd7a83d9ac246754b93f3309ed2e1207f909eca97dc1d2b0d040a3e2a0694d91b1546dea1dd2a234755681ec9f9ec542731598952ed0a93a854a547576ab6420204bb3d8ac043f846d3f318a81fe0b1b83a5422c459fcbe83ab62eb507596a0a0898aa55190754591a22dfa4aab62e7a84dc5482a7427deaad09b17e12425217d87122a7b45a561ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x80001a10000200000000000000000000, 0x30b81ea082000000000000000000000) :=
  check 9 9 15 0x3e410ea9628c52b61a106a94c888aa45688720d52449830d5acec23f391d61a54852aa56a7ca2c8a88d56a0220ead7d841c753245880cccad0ad388714391a5f09b94847602474e29b3ed0f0706941a956a20efb0f60f29f4589f044a7c8d98a2c0c7398abece2ad09f7d88b08b22afb31a7d5ac1046cb4f611b2983815b159da54890f73d91a09aa913e8d2250e719881c673151157dc1c8940845a248111e448f7828408f465439c4978388f33b4f8f69560ad61a0fb86ccc4751e075998434c74d7dc552ac17cbd43881173ba0e726586845626f9508162718cc5440826507394484bc9f312a52b2101f69f2fcc52a034c65068108d98a542152b1b44c5c47cf610620cf721235121ec26d1a22e714acc44ecf721043a0ce2b18a87b97c45a249b0fb44833a251626d524f9c4455024f8f69597c356a0e2b107144828663174685f44c0fe3b38a270d3da2c1fe2a1152fa34998979ee2a1ed2f0d38819e2a4104f2092e7b90a54434c2254e222cfb46cc623e8b0957d8be2627145a262e9f046e32851428d2f83ac848d07546a862a234754baa55aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x80001a11000080000000000000000000, 0x30a81ea082200000000000000000000) :=
  check 8 7 15 0x14221a5b4495b3b086a3e324495a7ec2c12aad849321192fc3486a5443652ad5a9ec4581171d43cbdf203c9465e7bc355a232811eead07196a548683c9ef314150d4a95b035abd41370946cf94a8319744d84dc6e02955a81e4e6ad12e52c97a6e128b87f7da5443890a06794d847c855a1f68f4aad61a2b44650e08b1ecbf2956a95fa22c22ca2ad2d49921a7907f5aa1c1331f3784dc7c0ff2d2595b1b5aa55eaef07a9b52a25b193d56a042a6d0e7b9c4038a2d1723cf331464878aa2407f2ca6c775aa2e1f72f86a12955e85acb47abdc4a51786a555ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x80001a10004080000000000000000000, 0x30a81eb082200000000000000000000) :=
  check 8 8 17 0x3c885a2e620e297cc52b0d40c22a8b54838c557a1f42fa24a911744c544cad6420e22148da5f155ea2f311f646d6a8ac84f222e631ec8b9fc9d22a4557a8da2e7311b2787b3f93a10b2f88597cf67da2e413992f210971ecfe714abb404bc64fa44a965a7683dcbc4cbb56a22e8487f0be7325e42ed07b4bc352ae12c412d52985165a9520f58fa2c7b4b88929425e7a112fb86a12c52d642434fd2128e9eb4105ec750a08b9ebf4bd5296b11086c0c733b4a52a96b213c84d8f67f0b53ed2d8688b9cddb214a884a5ca53b562ef21276898a1b2f4b850a64bd9186d1c49511e510ed90b84286627aa64f62f42b9b47f1cc214c221af54b97a2f54a3b079989212d6761434b42c529849d94876c845ac0dc21038fa148ca957a5f10d4485ebb51d4288ea3e8cc0c3b65228c35ea5a9c516f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x80001a10000080000000000000000000, 0x30a81eb086200000000000000000000) :=
  check 9 7 16 0x216f7080bd4fb1b1197b8214faf58da3c236877aa22990284954167a3be32ed20b1142ac47789b1ed8a1ed2a0e21c536872c48c89512a40a3b057ac0d1712a418830b6953685892a7f9193152bbc7a8f5419212a4c54d8731367a9ed2a99017cda5b43814b193eb864207a93643abcc5de8f8d87b1038c83ba3e1a711038ca1a27681c35013d9f42148f21b0b9884cc0c853db142a58a0f2439b51e5888f52932ef1033e83dd1e8aaa50580b8622b53f46283b60b1922ec54491a2031d0da44bb42249598a32465dae103e9373d438f20b58c91d809f484b15ee70c448a87bc44914492f212f762bf50a08598a251920c9516a2328576a024a9198ab848098a3151252bbc2d8b53c90e224869e445438a6d6a7da1dc28282d61b0b40410a8980a1a8b7bc443b43b51285454a58c87b9bd8afd478405128b42c1124b92d0e3c9364abbcfb2624abb532bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x80011a10000020000000000000000000, 0x30a81ea082280000000000000000000) :=
  check 8 7 14 0x11a9506b86a0609d8d9ec1334198bd50903a916591a52e12e75133949be0e2521fdf67b0ce8d60c352aad0828654c9ecc12b52a0e30520a438832652af581ad413242bd4529f50e2652a21a95016652954b9bc9956aa4294fa057529f58244828a955a43426a94714041c4ea4294aad358214d246c541bc1bcb28d1a61aad2952a21483ad41c632c1224454fd9b906a50609c632869124a81f49f372554b2f0858391e7e982692350ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x80001a10000020000000000000000000, 0x30b81ea082280000000000000000000) :=
  check 9 10 18 0x4bcfaf943cdc3ea540de4c9dc234e24c4c145c34f207b7d9170d11b2770d3794ac12652aad2842627907d3d9129538820e7b4a916715688741443a2c4be664cd0e1ccf6956083b8994aab44e44c9e4ee22d0e2652ac181ad411e4c9365e0fa8510f35a650e07123b0323e3622a0fa712648520e3a4304acc4e30d2960e875a822e1a25d2a712855aa91158d81ed2a99242262894caf50d5a9fa5883ac5425cde3aaa44b93b13b1f3ec1d4e6993d962950f209745cbce2588b104f389629713b97841948973a9ed2b0d1212562a03a944df214baf55aed015cfa97a1e324b445c65ea264852227ea944b844c44fd52a1c955e807d52aa50e4ac6c37833c6d0e0889f5528752a3c2a5ea0338fe4b4ac6d114485ec451d52a649d94a4c8404fa8b22280af50e47d1b4a822e5e11f97c85333c88fcbd2a5e9bc1be662ba34236969092113933cce5e878688690d4a9bc9904ac8e1a8da1deac15a81f5826f1eca5022cc28d1a411675869bd2e1215a9ea6f6094a3d451214a50fe4b9d4f6790fe0fe0ce737693a419087b023e673a8f64186c852e528bd25e424f65e91b0d21af560a555a03ac3477254ed3d80de9599c34ed4b94aad0ee252775684ccde67272909f52a08d378ff3b1214aa1d115ab0562ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x80001a10004000000000000000000000, 0x30a81ea0822a0000000000000000000) :=
  check 9 10 16 0x1faef3d42f6264a860bf521779eb331c27aa64226ef7e92aed05e99c7644ca13b8990bd33cdc95818ed0a7033784ace4434ea0fd434ed99af4a9898ed4ab84f531c2c17d1a0fb032987eaf4958383f4cebd1da950ce2264ab860e7703d66ef72c4cf03858a52424ac24992424a9faed3d4c61f423dda11f331d45f86a54384fa47818a8f7b92a12b0770ccc1864270bb61aa940c9792f8891f435820c3217689509599a06436268d4bdc2bd379ac3dc709cc791f47baf42863a8fa64c24e9210ef8fc4c8d42cf7060a54086d267e597b8ec9f2f060a550b948435c33342c3865eed3de26673a87917c7a9ac0f2389df1f42cc214b133594c1d5de434182fd99bbd0b3b6261de7a9d52a6711d42e421ac76c7414a6170c2e264aa3cc61c421b0b89b84f5044d063eef0c14a8e21c416471869ea779d47611230d2c5e90d9dbdd0b2fcbc4a83891276c4c6091a958f838c75ee3984a8e2f742c76671c217dda4750b8682163af73b57a77a3cde8b075769c20f2ed4a844cea7d3b4515c21c4b1385da950399c4f77a8096cec9e597b8ec3dd2a8f44cea4ea2e1a11345c441d51684c342626d116951d84a4c28b24673305eef512a22c4a51639bddea7eb86060e6ed1f5091da7506976c7c3f5da848750a5369e4a14c9fdde7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x80001a10000000000000000000000000, 0x30a81ea0862a0000000000000000000) :=
  check 6 9 12 0x778ef08ea1d16f53e8215f2632321f2877aa2d42414f54a8c122c83a5420e8f11177a64d6c55ea9443876c5483886c1cde3eb151e085bde221df2f7ab1532a903dc35820f70d779dab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0xa0005810000200000000000000000000, 0x30a83e2082000000000000000000000) :=
  check 9 8 20 0x1eb313fc6c398734694a3dc444ce229f0871ecae117154253e4450908552815d16878a9ea8da125902b8ea7313e22954688d88d849ea08552cf6224507538a5536c714346846cf6220854ac4612f90272658a9dd360ee757c87f4fac499a367a81fce70946850e227aa0b1b3d9334f88f1292f83199ce69522c1ecb1329290cb09455024588b46811657469153d99d014aa6e1a1023d95c2562a9f04ac366606b39a54a1848224be6b1239ca0e570894f8ce112632b4254e6449d4af438aa348a8506132324650d2b152b8654c81c62a671ac1941cc7f154451b31838a5440895081436126338942458d715949325746811a6310246ca5239dc541ac9e2bc6cf69b63b041ec3c850c6cf6734552ac5056be626122c52561a11b4525e31c1627f9fa1e52f527b018d80e6a129d8e8d15a0cead4687358a1c314ad9f86b45a7e2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0xa0401810000200000000000000000000, 0x30ac3e2082000000000000000000000) :=
  check 9 7 15 0x54b1c215f3131f205fa3653073e5234d811b314ac1c4481cd2a671e60ebf7089cbe42c51a3884fca56a568e14ac1d530d063a142c66291ad6322741067b8cad51208745a755a16b0d20ae12a52a2540bf3da54a74d89509f44ab4a72a5c30d10a2857e5495a5a854ad54f1997c8421422ce2c7988a1549417c8b12b486c641c55a7aaa4152952357e9f8589c41ec829556954464a95a84a9ed5a235362fc54a541454e38ab58e6701c51a4a98c7b5f811b3b98c348c9194492b2145d6a2333148446a555a8b9c858cc44fe324d95a2627958c34252a4cfe66a90919981c52aad0c6a99fb1e0f151ea1c53e11a836387a894bd5031702fbd5069f0264e331204e68283fa7c8d8b93190894c1c17cae3fcc49ec5c4f4bf2104f8f7317aa15c2955a80f6e189c844554ec727c042d35eb2b45429d131798813f4d95bd41cd132170a555a1ea4acf4ad08741c642d51941c1c2c458bd4952b4a19fc55531b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0xa0011810000200000000000000000000, 0x34ac3e2082000000000000000000000) :=
  check 8 9 16 0xbf4460f090b52ec851710612b1b8889d2b6129f045ce620f175ac6d2a5280f61ed7e52cf636526429545cba020f3995cf52a80ad422e42c14ec1404f97cc11ec0e6572fa356a2b27f03d9c4ff2927d5a9513e21412a5f2967b294695b1709512a8d5a95aa98dbd45480e7114aafc08b4aa264f1ce22ad44819c224ae8d27d2aad12b03aa34ce3c98c3ca7d2abf838733d439a558226c3c9110673ac1e6617e7b1ac1ee965f93c0f74b9587b339335f936736095295053a24752aa261ac174f63a8359ecd218267182bf275124f0ea0ce593d8a760912732a52aad1321e43d932bf4a95a2b53ec59092314ead053cfcf6c504cce6674a81ccbe955fc1c5689499d4b26617d7e734ab06130d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0xa0001810000200000000000000000000, 0x34bc3e2082000000000000000000000) :=
  check 8 8 16 0x7c92948c60afd364bc1634994a470754854c1cf962c343d830656953990a10ac78c98a04fa54b12056a7f31c4292a13e8352aa4c59e917035b1cbe3dafcb10a714ea12c4be2c54aa912a0bf4f92a5f2962e4c507294a763821cfe5397ca55498b291525358f19468a704793e3fcad1798a54a956c6c27d525a83058e7c96a9508dac43e52ac18b9fc52c647cb14ba2c42c458ca67e17e58d0cc58dc5c5483dafd174fca7339160f74913ea929cb18db1c5fbe51a4cc11a7198ad4a905fb1e6207f98ced334d8234b19fcc553070919ecf9162b54db04c58683fa2c60c340c13fa864658be450aa41ecc163891c649b3161a21d520f739136c17c9c4305f208d9cc358e54a9c08ba1a241e61a7b38845cae9f1ec2d62e7f07952a6d8254a555b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x280011810000200000000000000000000, 0x230a83e2082000000000000000000000) :=
  check 8 8 15 0x12b0d28446e2e53bd44b9053db1412e46e328d8a8256368d088cae9b056284aa2c1067b4a90e3fc6c1c5161eea91fc48cae3fa5471314465ee7b296368d7aad44cc8b9f886a2422e26a525dfa08b8b92f294ad2300f64b964e2b5a194f190528f654a2d173f84aad6471b7aab411b195a84588b4093e898295a445fa1370511a1ed4e4c845a644d9168d1099489da9e46989ecce95868b507b8d8539ee2a950a7266630d3f48da468b88b0f6459c4898cab5eac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x284001810000200000000000000000000, 0x230b83e2082000000000000000000000) :=
  check 9 9 16 0x45426d2f290713f898c751f3c92e0f7197bad51706ea34fe11a5f294dd438f610f330ea2950e319fc9f9b9ee3741c5ba7527d7e8b0a14694a2054e0a94699c2467b3388754a9ca10fe1fd0e528f608accd1a6327c1c4fe879ba2d5a1ee971237b9369904698cd608d3598df2038984c68d27dba8b5f81ee864d9127f2a454a9c12b430d2a907b3f912719888940a2d6b392321c481262955a94e2d58a152bf2c420d52b529c5a8214e33154942c58e81ad8a48e2ebf2c42056262a9c14e81254f6256622a562b54682247b389428b2d458a9cc52522556a10ea953c8c4fafd5a04c51a755f8fe11a9523aa922d3258d3c46562106c721cad54a9dbb1b0a50a146a9c46d4a4bb148b5488b1ec11b1545d17370ce971196e899ca52e8b9c48e91a1ba8d548f6a15684dcd717136971162462a8da324cb757efd0974ae661ec99b751d07b21e9622a755fab5161031d13e43ab56a0633aa2440a9c2254e09f228ea7145ab4a508b11643ab4e203d9c4ef1d2b512b58c806744a2cea53833a2440a9e32dd04fa5c87998975383aa1c7b22a8ccdc99afd16ad7e846d325891408999c552b48e8282a041156e95c4b9ed4e4e5315047b4ca549b89a4aa9421d1631c8b2554ead043ab4ee538ad4aad536c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x280001810000200000000000000000000, 0x270b83e2082000000000000000000000) :=
  check 8 7 13 0x475110fd1377ec4e723f6222263a4744ac7c9f5fa2c236564745fc455b09088a555a588889ed8aa7088ad6325088b223191315aaa55a46d8a13aa1044c756a102a722cb54ec640a54acae36c58284657e9d08b8cab49512ea905aa5d524c58a18aa70c59dad4f62325496517112529d97e20aa713f4acf6b58cb061a1094c4e258c64f90a986882afd322c4a95393703098c99468829ad3ebf45ce408d33afc2c68a62a9e328ec6c257094751a8282054f058cb05baf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x20080001810000200000000000000000000, 0x2230a83e2082000000000000000000000) :=
  check 9 7 15 0x2a496b118cc5019d1a14b397e953335697e8b06e9d5fa142fd375f26298e15a1faf9629d447a95522b4436622a42a5fa631f27b6eafd161ba830839da56c52464bb040a94aa361a236c722c857e88daa58abf4c87ea7463952ad09754a5425d1a236734a895a651b54b154e11162c842773f88aa40f6c512ea922e230d5abdc8e821d5b330b156c55f20b590a2e322044c422e3aa156a0e58be50d10245443666dd47cf75f94e0973acc55a954688abe421447543157cab5fa11538ad4dd07ea2e3e7bafc19c2851abf25ceaad22e41c999fa7bcad7e07ba850a2851a459d55a57115458954560e08b56845a3542bf7ea366304b67f195a9ba0ea38a2d211f29748d5a8754bb425d5a4e886bb44eb0482ad502404388eaad4342955a4484ec34892db043f50a4351a10a609d55abf4588384ace7116295b3d0b595c1425c860e32b4866222b075f94e1ef2956bb4116bf8a856a5e221153da9d170bf99a65830d4a8a110a3abb44551641d1576a542351e8b890bb52ab51163b50a1da754a897242ed5aab5520994ac34a513a08946c35054a94ac10991172b9ee8d7e899c35154aafd8ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x80011810000200000000000000000000, 0x202230a83e2082000000000000000000000) :=
  check 9 10 17 0x11a5983a0c7122abf30441810b1541bd444b04305ea52ab4bf8ba2c4c5da1fc8480f33d8497d6aed07f252ed56817cae3fcc56af5a580b67b2fad60a13d4cc15092b57e05d3d9cc48c132733dad662ed2fd059088910983ad49480e6b5a5cf48591bd4c52822b2f50bebf224a53051b150731a439afca59e93a60c162e95014a8b95bf6924a81125795a0e957680574796e2e710f63f85f1ece622f3108f8bc1cf50e605f39cc5da7aa0b2b2da5421632838f52027ac543fc1ca58ba0d6a16af513a890a57eab4829ea9560822d5afd31482a541332d2b58b211054a8f54688acb441c969c4ae454d68d628c5214953d55b175fa7c04c9acae8d27dea1324d0259fcbe8d29401667af546a0e2e4dc04768730832c8d25f46a556a00309acb3294697e2e45bd40feb52f90776a555aa90ed009f9d9acbe8d8b842c55da83295ea5081adeaed2652a1c4f520a7aa55821eafd27a1074c4d65f1edea8d00bb3d4cce51582a557ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x80401810000200000000000000000000, 0x202230b83e2082000000000000000000000) :=
  check 8 9 14 0x1194490ac727c26ce622e73454e295484475ea1ea834f846a0c53ab58eb10f514e0e28329dea812b62e08d1fdea834f84c9c44cc1c3d4e3174844c4e28504cd2e622525b838829c50a213073d53113138a15158bd0d2ab5083428715a98e2333f244a12c5ea122712b4284be58bd5178a8214b59f91d10a103515ac5c234752bb1dea83284ad0252757a9c4a12ba560e46441a1c508852528c9c50ead1632b099418e20e2ad4386b0d69b1c48340b1dbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x80001810000200000000000000000000, 0x202234b83e2082000000000000000000000) :=
  check 9 9 19 0xc54ac14fd02151660bf53e3152a3148caa5babf23a09d5ac1632052c8e02b52b552123539cc1ce660f6855aa7c132a514b1d80aa58b2111a13b05296322b4828717e89908d4c9edbabf4284aa64a529d52c711612d53932c1099a58c182ad52a2d42965a9522c4fa0c08940a0253ad69658a342d50227d5a14b291025f92956c8d1a08b9492b4b02153e46a54815a9824a55b233fa67431295697e3053e40bf48a90a4c438afe92c58b815b29406666112341a646295a2b539034a1d8a21d1a56c8cbe10212940ced1a43ac5baa7021cd2831fc26287809071d08134a36965688723ab12050191ad4132dda796a22cb529cdd2dcac5a8854f853ad63a7e85886b4fcec3165a107314056b150ad07f50a028d27ca72584fb14d7232f89f202c511a17d0e4cd3eb5058a34ae4a82157e574c8c22b4c54f9ae0e1fc43a3c4c96a162b5469fa832554b175481ba7521d07430374955695e964187b9ec0e3155690a9f5fa2c0a59495d2d46896afcc17e81ad2a27d064554c5c182811e4d6235160f68d254a92d88d41a9d8ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x280011810000020000000000000000000, 0x30a83e2082200000000000000000000) :=
  check 7 8 13 0x465ea7d42ad49d12abd04a9ed8a1e48cc156a5ec440675ec34f543a0afd014a8b2a5ea0f70d0a545c7d1b7ed2d0e22c0f73187923339168dbd52aad262868a711132c36420bd8cc540ce45ab4cb0d030c64fa22d5a4f94e5abd50e07338ad427d1242846caeb529ce2bd0275163799d5a444889ec9f53c340674596a14f3f38ab6623ea2af54a8f522208745c653a529eaa72d60ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x280001810000020000000000000000000, 0x30b83e2082200000000000000000000) :=
  check 9 8 16 0x1ed2a58c4410f1d458a190988cad2a58ab48e82551b312c56a6e8a908b508750cea92352e6eafdfa2644ba2c3eb1c3b9bc7b1524585a9dc9709746a2ce263a822667550a1c11a9794845ccca707f3da6662950a73fac55a1f27d09dccdba21c1e50f1d434fab109bbf448cb27c9f50e10f1d58a0a4aa94434de3d8c722d0e0673cd0433a2d2a10e6f0873b92b3358ab412ec73d88cb760a15a8b4388158833c7d1b4aa9c3b93286919828ad09f22ce253c350e07d269dd6208799ab47d4aad582f50b57a82b5ea5ac35820a54fab44a55b0d7e91100973e9be164fb056a1826f1ec2d5827956c364215a60c84bd1fa18218e754b9427d2655a539ec8484fca5fa0ad5497b19425ba5a88cb0452ad5eb1b4387b0f625e22ad11111ab52f4fa24309222a733b043066242e2286b745a92956898c3582f54a90d07986b74869ba48c7aa9429d0edd3f84a52b0d474f54bab41ecfa139484fb3b29cce25d6a16b1946c877ab0562ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0xa0001818000020000000000000000000, 0x2030a83e2082200000000000000000000) :=
  check 8 8 14 0xed4fa1c4f5ba991ba262dd5293e214a92349f4caf4bf07308da967a82a15bb112660c671236855e94a22a455eabf484dd17a2fd0a6e9329f54c1c2341f2a18aa328da1ce20879990d2a46c4362a7ca468711b3ca4291a9c03990e670711715988919ee42957692301d6372125646485f2ed295de22a614447c9e442891c54f554a227ca1c0e7090e715087a2a73a1a36919c6621e40f294c26867388a55baad0ad90833a347b4a90d0e6957aa0a11591a3650c14ad0e60d68127c7b13e48cf6735387903be525739a3439a7d5a956e97ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0xa0001810000020000000000000000000, 0x2030a83ea082200000000000000000000) :=
  check 9 10 17 0x8c8a7a18bd41886a24455bb110ed86a4212b2124250c55117c9155284ac5427e57116eab4274ad869ea6e827d6a7ac351529c4fb74f21bb150bd3191a379cd2a5fb06668b0b17a98a1827353842a2c07b62a7d6a1123dad44c4f6ad15ac17a89f1fc3860ead2c5da0993d8829ed627f0c682932a76e9cd2a03ea558ab52b429c894f819d6a918b10b533b86627b4abb6420b52160e8a8b152848a64fa2624552b3f56bd42b642ed1414396225f314a447ac5ea76a02dd548123979c4a78c839a5656132832b49590bb42555a4bd524881bd2a82a9ca93984295343cf410ead0e6a7a1a5494c1516dd5e8a14640ea87284cead03fc8d5a7b042933215aa244cd5a09560a9cad2c62209939a5419d2aad0a739af612dd77c6c1f2ed908255db218d8485f26eab4465ea6eb048c884cadba7ac6d1612176ad4a707a9c2b510d33ab52a7b012b3990bb55af9058c4488ab6565e82f6232b8db74e60099889cd4e956e81fce6957a9db2b0588730953a9fd5add3b6568a982f9042ca731b74ed4a97ebda1880aa437602bd1bb1107c952b16e9ea8f0a72a5ba769ea86a6421b157a9da26e87254b14bc04aa2e86f58abb5f2058c6d2b2b22a22e22bd256f96eab406753c3419e2a42af5ba22c45be42fe2a58a5f0d7ab06670f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x80001818000020000000000000000000, 0x2230a83e2082200000000000000000000) :=
  check 8 7 14 0x99132215da4eaa44298280af42b5da12e8509783aa4404f552b0407194bd69286a42ad999ac27d017a9de0c1308e24fccc3893e8b2620eb239084ccc49a4251b38bb408b98bd6922133122df2dd060c36661320e699869f32f91bbd5a790a94c89f6080e275769327722d5a1827d2642655225ca912e4faf49956bb6462644caa4c104bc2499778459d499234242754c9edda4fab4e69509945831a2d0a132850c199bd49d5081ea63839fa7d04b4fa712668583bb41ba6376a6552bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x80001810000020000000000000000000, 0x2230a83ea082200000000000000000000) :=
  check 9 9 17 0xbd10716a0ea43769dc97bbd5a25497bbc8160c8c5ea0c23cea6f1da13aed1dab58687515a777c83b55b2320dde7b09904ccbd7a3755a6b0dd5eafd3e22256983210c1182ad3787510a2f512c1444c641a540fd31c5552bf3387a8dd5e95a6b1ba2649f1bd6a790fd76afd1e23c4aad4c12844a87707735870bb48b4a90cea2983b916792551aad0b53b8951da7756a220b68160ac47783a9c4e11dec15695283810a959cab511131435c2c190822dfa3151ea95f98c2c41cd625aa3e0e7e83bcf209a671e52a6303aa54633c916589cd5a095569630d04ac84c6e10638abe40b53199d2a529eaef609bd2f33017a85418bd4b52b31466420ad25662ed3143f692454fd5f876c64ad254c590af5c26e9ea1235e9ac0dd399bc305eb23568215db31052d54486627396c04f55a9e414b60ad602132b5768a96e95a0ed4b512b52b5ea952222d5ea76a3a41ac5df1b25a04e4ef31389c2ad0b196b05ea8891504bab52aed908fd095569faf5246ed04aab5eadd12376a2a52c8552464dd2b42b5da5fa2a7eb857a1faad0b112a4461245ab65a17f2d7eb74117313894225d621164acb422e2aad60bd5f30f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0xa0001810000000200000000000000000, 0x30a83e2082220000000000000000000) :=
  check 9 8 18 0x112285820dd3fa1d5b4310190a868f11e83112376220f98aa22790ef9090e5307c9c4a72f12137552295de8f5686eab48ac847acbd8333080ad5c20fa10a8344af444842a25dead2a5da07f2156b172a497952ad7ac6c384464a97a873454a976c6c1198a9526ebb63670af51e3842a5ea8aa1c5287cbb50d3750e3b64207795cf2a53d4c204f88746b762e7cd0e2a3d48aa1e99be44ab7552630256727b10f3312ae18683e687154bddb130dd21aef4f9c243812a5ed0ce290bb4a93741396ea55133d90eef8d8dd25e8d9ba8738421e323d50d709f27b879cd5a0f57095c8a85e985151bb1b8292a630569861a8ac4c27dde12f3292b0d7084abbcf58d9cd82a706081cccf334aab4a986823d531b3040db1b8b899c344c61e999d52aad7a890a84a921a0e137a54714482a67271216950a97c91a4aa1c7c8e121895859ee1ead76afc0714fa144153e53c457a12a414955297ef504abbd4edd608a122a30542bf07b42ce69529c1ed3e0f6859cd2a2424ace51b4554eed44c3393e0a18aa1c953f83398c4383c95c878992a10e2f39d0d1a07a9f33398a128ad0c89c4616dd04ee16898992112ac199861019d2b3390a32893e5da0c2296231b099ca4e7096ebbd5ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0xa0001810000000000000000000000000, 0x30a83e2082220200000000000000000) :=
  check 7 8 13 0x857aaa5624545741d6a2d42556a053768a57ac5d628516a993f97a0a93f818cce495a97a50a3c398a97a8a95ea654f1b20a21448e3305839050853fc1dea2348cc6c4a8858cc1d7a0f558a146ea6552082b74895ea654ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x80001810800000000000000000000000, 0x230a83e2082220000000000000000000) :=
  check 8 9 15 0x23e12b4342e628eab45e9ba0a986c45322228d9bc9911142a7c8593e4685161737256230d0758c875226f94749942662dd56bdc60836a3436a5cc17e82852e429190fa46932916ebf55211b2902fa7d1a3188f92cce970ea4cb7442e528c842c6d9bc65ba7c9c4236792540c7431acf29912a256367585825c6c2369985952dd17ca2266871f2752349f0878e93e46c6413e6b2981ba67259d6860434c92c9f8dc2ce33111f4c84f9762aa11f28e93e4748f8d69f286321434fa373b11b4a9d616115a4ccd197eb055af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x80001810000000000000000000000000, 0x230a83e2882220000000000000000000) :=
  check 8 8 15 0x41c660ae1429f4991c4384fa07970a14fd449babd0718a8f55096ac10bd98829652fd375de27446a9413b1f7eb841b4fe4bbbd0e222224b58694a60bbe424451b11a97236889c48596b0d0e250838a36512a4de384714b838cc4388f69739bd410a7a9c6328e91d50b75eead1197b8fa86a1219dfa43c70c848d14a14afd70c4c779c27b88ec447a8e152a2a6ea34f929a36870374e633a5870c84869ba7abdca68da7c1c4ef2888d4388fbd48d435c20718cbd4255ea86b861e2389092a89bbcf72752e7b5687b137a994b0500faa530a1c7ba5bf41bb113d90e1fb2916a9f3d47b0fd529ba87a58a50dd889ed2eef3e45e9137ea0a2747e8898a96abd294869ea56a1c43a0a9f298296268292a633388fbd41f54a3f55a612328695b113db8582a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x80011a00604000000000000000000000, 0x30a81d2082000000000000000000000) :=
  check 8 7 14 0xc63797c7108937a3c25a8922cc69705f089268bea54581bdca529f4849da7f4d89c9a44dcc72f4b832b051e0a588cdc195cb3104792f2f3ac34bb21097318a52b84b9951a2f84dc6c19d1646d1e570c14d9124b9a64207db04ea8f2944648da4a2c23536459bc63099a24be0925f22cde97979ac295da028a94a6571bd1621435a350b12f279166f4b85709121ac12bbec4bbb51f1302c9bd822467d2347f01be1a8d1f4cac14d82fc644350ac14988cbb417d0a3fb04754bd2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x80011800604000000000000000000000, 0x30a83d2082000000000000000000000) :=
  check 9 8 17 0x43a9c5386d43a6c1caf989a3c21c8f36c6ca514e29d160f972a1b1347b0429e422530d485f25284dc350929e4625a8723c8b89844e326d113479168909b21e5ea58d822e268908b898c6a58884d917330529ca7d4d912479272107d395364b526b1609bc86843612871fc25eb1a48e2899bc19e5ea70874594e58858c350a62c3c2a8b19690a23ca77289b6290efb7c83951e3f94f131521bce67e884bedca62a1d1210a9b23c10afb47927130399a4ca11932923371c5130e28586845995fa72a1c3aa263edf284839cbc1cca2488e2858691725afb72ac5828d02261253998a725a89244c640c207374694b112464340be4586c8d37464fb29cc72f3582147d86cbc8ca1ac10d240cde0e529a2485319273708b1267d22666216ed08931cbe4621335436065f0c63494a25e7d0de8535a9e42059999bc21a6f9992610b0d464869f646c1109978ce19c25f093b4932342c43e5efb3183b819273712f9689fa5a849cb2f919268591643d198197d0e1238cbb43be6607584d250f2f40c1de6f24c878683bd0b0d7d9ca84b056230460bec8b3b41827d224d21ad1a1df2d3790b060c2e5b332c488beced4994c918ef72896bec9f9ad0e45cbc349117d916768e522cfb37a3e2697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x80011800600000000000000000000000, 0x30a81d2086000000000000000000000) :=
  check 8 10 15 0x2d62b010b5107193e837a2c8344a94b111a69811a6d38c640e2b58a94b0143a6cc50469c4c54d853c36421caa52d4a7898891ca1bd12a5314b50d32b84b87d5a98cd343a6c21c6f398e589a9e5f11040da6875a88aa24438235f6e544821e9669ad62b01548808404fad336a1c8ca5c25b1343e5e0f2972251aa7025e6d26d6a46cf602868d33ed12a988a3c226856988b548214a57c91b0f539130894592f21c8d53c3cd386bf43ec3ec17da68b24c970fb899643ed164b815e2653499e65a7d8c814e2b1908cbece209ca362b193ecfa1f6654ba3c7d824c06138b4e5e6599a34fb8680af19468e277c54fa9b588650899791f0d4540f28b52847936485126503c9bce689a161a72bec978818690d4bcfa444434c72f041319e51344a5d4ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x80041800640000000000000000000000, 0x30b81d2082000000000000000000000) :=
  check 8 8 15 0x136226a934d021518e9a684a040ca83438d383c853221c0df110dea929e263c88d06738a6c38aa50e8f98a2411690a1d364842368746a2421c4c5131346e22a703ea3626971110969f622874484b6228783aa51e41c2a65e85a3c43a6c0df1310747936872a9c41df2f8494a0c6a54261646a25330110947861043c851130c2cfa1df2f1139088780c2c37a3d1206332a5c90c1c1fd2e83a3c8483283d38c84d211469778fe2472144477a030985a253222280c2cef25c1fcef4050b2988783a0c42d16895284b9f4a50a58089998c25cdeef97a254e0a585a5e89107979632d2462268f20e0e1f54a1047d295130154821d326d222809014c8e289099132a5a9a068395c0e6891f420f2d9991b41e468390a0a779a4107231f642294528a59a9332380a230b20e247074192e77ac536e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x80041a00600000000000000000000000, 0x30b81d20c2000000000000000000000) :=
  check 8 7 17 0x829f2999ea2411b3108999662f908b47c451222491c1c1f5121848b2647d4f60e88a1c888469168ba1e0e11b1142d1f138088713643a142031b444fa8f043c060e2230744d017ca658aa92c426c938a9120718aa1222a8f22a8b1c4d72f23604795ddb371c62a1bc9ba5c8d849e49784795dfa38c4e620de8f26498a4c0ba3998e3e98a2c4c83ca66574592e0f2a585847a241f5169746c4e220973e825cda5145a94930fa1952e1bd1e690de117313ed267101d99c36a3c730de971c4933e83e9b489a946b25cfe0da9744c1c65e89c1d16990e61fc6f0dea54592e498459bd1e8911341d321072b8dea54590920e99112339bd1e13134c1c769f6524df2f4b9e64206b2226d4c9fc4c85f8385f4284c8ecfe223134bc90994de970be1bd1722aed38897c5511779f617c7dcfd1783a4d62ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x80041800600000000000000000000000, 0x30b83d20c2000000000000000000000) :=
  check 9 9 16 0x4caa47c84253249be5622267d0def960ab43a622222ad2c5260c149ab4b13b61603ec4616ad0479f55a52a648888e9bc25a351ea73b626182839f40c18ec2c9b3eba484ac40c25f848f90c542e5e83c24264ca3cbb64210784a347c841e92c72fc2c9b58982ad91a5c23a9940889091a6cfa9930411b329128d89a9e0211241936813042266a10e6f4d9fa99083a6506106994dac48188ea25fa3f8c123f0311252a3a8325d36a774c14105529f4891124fe26a7808871f240626a7628ef26c2362aa9314b126225eef2a6026288346a9c0e6ef2354e40446a25528f24229411252a9e7aef234a98088962a6636020e62f954a16893160e25a20b1b4da263bc22e0a9b5291b01608369f32912f9a9524551a247077ccc411644a9c1a532718d81f27943907499c61629421e0e53994974d88714e9b22421ce29325c1c60e84be58b2107ca0e994381f31337cbd261df1b41d1e4bac411377a16792c65244c0d265359624ba6e4220e9b44c4a6270b7cb055afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x80101800650000000000000000000000, 0x30f81d2082000000000000000000000) :=
  check 6 8 11 0x111088cfd0707065549de222a9838549947106554c1d1e990613290d83a542467f20691a1ced0feef06743a0cda10f2327e8383a6c4c8104de2264b3a932ef1fd1e23d3606785a147f20d2a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x2080101800640000000000000000000000, 0x30f81d2092000000000000000000000) :=
  check 8 8 14 0x7f1320439326590a37314d9b43a899c8cc641820e466743843a0c19cc643cc55248c254967f23c4264642602874ca248082548391c84ce081cc4968921c909a51611941c8425c051184a5c8083398c874da2211177a026720c4048333a1d12a513620d331068b2463eaa49506748e8a994482564622d0721838459111072133d144ccce13661439f52f0d077a947112f092566286820d36549b4265060ce694aa5c04d99cd23ccc51341a9642ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x80101800640000000010000000000000, 0x20030f81d2092000000000000000000000) :=
  check 8 7 15 0x4d81fd124dc8e133118446d368c8e203899516990fe9710a44a9c48ce29b2891b0a78c829ce6631c5120ea71255372333c8411b4d94e89988247533bd37334ae12254194c689113449fc3f8264ca5f4484c98d064aa5c3e8671c5124b92aa712383843995122470725c7108b3790e8906544a65060ce63057339f54e48c48ce61850e53a24974aa6e432d0ef2f88cc854a4b8713bd2a0a7353bc0da794594b19538710e225e128381c636858ccc44181cd4e8520e464a828a152e48c14c1fe7a578d92333a0d4b214dbb505 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x80101800640000000000000000000000, 0x20030f81d2092000000010000000000000) :=
  check 8 8 15 0x26c53842906671bc82a1d366d08494c404da874d9520925315226e06779bc8753a2426d52a5054ccd1e4a84c6069908747a9c539de21f33808710e28722c8598a6cda83882a9c9991b77a0653a6c13d8cc85da082855486710f4167a80c6d32835295c918266468897d2e528449cd2a0134e66799a254e07344a1c8f112a738848d2e891c48f0a58891144a260df1b38a9e321bc1bd12a72944066689a5dde2245285f10d208be6f44a2c222869cc43cc6779bc86a1d12a70464de878ce260828906d44a1c9939a3d521bc630ce10143c14ed878989bd0f39c6c97044c248b37818e7e890889165344a5d07969014361f3307112a38a247d3383986d33a254e0413893219d4e8937867132224433893c0c2712661e6343c8d372f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x80101800600008000000000000000000, 0x30f81d20c2000000000000000000000) :=
  check 9 8 16 0x207113c90260c64464861828b41d26485db0b3bc7790b4cd16204464ce83c2dda48c87c2c694ca0c404c6415da3ea549f88098c29a0503458ce031c8e666f06f99a068b60a6c20536778205369523210305448f3233184da94102a5215368cc8c1fb0547c4e3a8184dc3c26e5a0a56098e5e20c89204cf231de082b050a4a92d1f130834d8838c9197e819cc6813060b0334a9c14f1928909063539db1923a1128b89a06fd1fe6e07596bf50e10f8e9e4065a2bb4c30911d87a2e162667694f23113969fc83891a073744ca734c642131d3a94e4a8ed0fa42a9cd29b04aa14c23e9324cc8992aed264f22561244e3209595bb61f0b9089aa32633bd1312626e668990f4294b1d0a587c2e22091c266a8c98c428fa9b10f95887ccd0efd1130cb099a9de1d48921dfa6911949919919fa06396bf66689828c6487c84874280c6a74dc8c791fb1952c7486842c34fa84832bf61e4351d26b098cc2d82ad1078481066786ccd0f08386bb432869568ea465060cf354ac261620c4ccb503304819068391f093f84990709778999d4ef20c4088199d0e19dda41a5536b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x80101800600000000000000000000000, 0x30f81d20c2008000000000000000000) :=
  check 9 10 16 0x40d11306328f25444d038ca9c2665f24e160429f4ad8ca172176a948487d1d53608537c4c9a8faed548fd05729831a04cf0300f257a9c2e360f21bd0b1b026cd28ba98699191b0a33b8599e4222c42d0e6748d02ed5283888b36954224de85026e42ed8d846c20a2cd257428214ae8b07d45c0d23224cea55384da648f089549d41db232891b4481fac74491e6f5390b464a958a149511b4d93385885c6d0a116894f41526598a6d322370b232817e89901953654cf5198dc85daa587a0c8187ec4d034089b60888cd420d0e9b3f532106fd2469b76909084a0d2620e834c9fc1b5321332323707419829b5884ca6c08b1b3184da051181a2440e2240a36a510e10e3fa6c21b0f31a264609b2ba048509b34a2606c10918c7533b49194a14a5760a230342632790c610a4ca6e4622c4da051211b8895d1d08199e6e8152a0d4f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x80401800604000000000000000000000, 0x31f81d2082000000000000000000000) :=
  check 8 7 14 0x52c6423dde8c848616f945812b214da95198d84c617338382a516f92948c83be2669232b18a89b3bd4b1b37852c6d070a541d0e4850747c2c3e51eef3cbec4583ee670b3c9fa12f84c8cc221422e1e65247191f648cfb85831985368ccbe4222719126ef04397cef42c249510b4a883c64ef529e52224c087859268526e4667119779372f0fb858fe227158cc1d62970953ee2a08a9c5161847142cbc2152e4bd160d68547c4c216611a4be52a548a88f8d9e6620a5254699899423cd238c6412a7f52c6c0e30b3286f0a530a5cf2478389d43ca55158683e9a4529e4718c90d2643c92aa57dcbe4202ba2c9323caa2326b4292a5f10a4a8f247a5c0f32f948798ca9522254244a29b21a8aa32086c8d15378ecef97a4c8c88cc5408aef37cbd0a3ca5d62d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x80401800600000000000000000000000, 0x31f81d2086000000000000000000000) :=
  check 8 9 14 0xf3233e477916657da0a29d2e12e8f5ac34908b17ca622054a44c40a948f698216674994ea53c831c8d6a9509b136d30834d9de69843b4e62a54a82462a7d0439c4daa7038ad6463bda641a6c023a2d06571bc82a50ae348b5549361f6a71351ccb589aa477939419f6b18aa3e331b04c666fb09941ad4163335aa129b058c2e661f6875aaa61a21c96a5c9320c1170d98ad4a508752822cb17da65064b843c8d6a9b4a842e6258a0c24d627d054a056a0f29325c43a0d628f11308343ad55226c455f693589c633070815388aaa4e2021ccb31698d38293103298662d34ca952afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x80001800640000000000000000000000, 0x35f81d2082000000000000000000000) :=
  check 7 8 13 0x1010835292a0de4b538694dc543e88310337a9ca925d124d90b40c5393618d2efb4ac441e51244c404ba8caa47926c2a632b12562a1012ecbc378895482164b96a252f1312e950958a92eb188a3c22444d1e4dc365e2369580811a6f9686f69a25011620fb4d9066344a562299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x80001a00600000000000000000000000, 0x35f81d20c2000000000000000000000) :=
  check 8 8 17 0x4bc20c9b11197a4d128523a1f28912d9e8f944b162206598a2424d124192ac57ea644d92ac106f358fb4d9261f2c5405321c4979158d926fb2651ea913222b2f4993611f2f05f9791a97047a5e5f094644abf5221bc14b2d7da4c7da5c52a2a424fb4b91e791173f9f647c4e2222a792541e4ae8f08d4a88d898254ea3ccbcc6022c34bb2f37a5c9b60ab42327d8892a2553212a7f12a1f4958a83e99c7f08a9f4ce5703e914ca2347d8a9be1a9b60846e12c14540fa671fe2a0464fa38994cf0d4549524423709379fd829b09999e2a9321210988cdcce3f82349122ccc2148b094451537822b332fa147f49a5d5ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x80001800600000000000000000000000, 0x35f83d20c2000000000000000000000) :=
  check 9 8 16 0x7d37b0424cfa4bd1162a644a9112226f4780898098e5f330df134c81e4c73344d82a713b29879254c644d2642c24d4b1323e2242c22a6f18cf24accc23e671360ab4294a71d62a4251e29c2943ca9e068508f53c4c98ac62229dfa1fb17060a3cf2ad26c3c81c6626b36912a7182306128bac51a09352a127d0798184be2a6f89a9cb14bc6410152cb616097629624accc4fcf999c4e1a4b424448a5e530d4647c849a5d63095684aa9c224a596c0418d0611a4b53962226a72c55a12313232b108d539624d9c51f158d87caa495046a54c55392f030a24839ebe51352a644684fd272f27f133a825cf2a508d39926957cab4628469254e4d95a26b2f13241a34c5449620f2a720d4b1b04ca548520e7a5887ccf55a25e4aa9d8b090a72b51a29c56a4c834a89fa4d63158880f24a9d6227ca3c1339798d133aa5c0f2634ba942328d98d3397a261e41ce37014243cbe52aa711a0949e6668d4781e6666344d2e12f89ccd624cd1301f4c639d4e5a15a4dca6672f53c342554e10b47ab4a70f9538469cd5a9512e56ac666085a355a53a3c9789c5582fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x80001a00c04000200000000000000000, 0x30a81d2282000000000000000000000) :=
  check 9 7 15 0x9385837c447117d3e08d328ea1cd3e49c452e212916ebdc27e2a0759ba7dba0894a8614b8974c844a549937919455272f0977e88f25c3758e61224c649c2c082893c9ba9f9880e24ccc4ca8cc2c12731264ca184fb3ca332f90bb44b84bc84fd838144e6891318a90788aa42e5138f8d697083985228a883c4515549bc7d9214460e939781bc14d2e73309260a31538cc41cd269103ecdcc2144e247ce7114687dc54dd02f986127e811a6194d0c1e4832f23e2b310799781c62b2f8f9f7210973983ca664997c49912719890911e8924dbb114fb940c28d5484466685a353e49844dfa853688f10a5f0de9505199ae41bd2a489261d43797c8546bf4244a94265e0bea946a4249b960e0729ce5e0be8539488cb5524a98c3992a548952a48a6f24c10a711b6862165e47a7d120fa9f23447d0b2599c42d1f2585f49c1c1ef19429ca0758598e264aa243a8731d4c60fa5f4faa41ca6d1fa99a14c610a8d49ae52ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x80001a00c04000000000000000000000, 0x30a81d2282000200000000000000000) :=
  check 8 8 15 0x1f681c6c7d9da4c87b9e49126897bed721db31245ba20679214910fb72ae4f709199a06dd379ac222fb288ed08987bedc222aed3841c285448e183a22fb5498c37470c1d3726e0759b8ec5f374ce83c2cfb358ed083c8c234bee13761223dda4c9acaa91a968fd84889bf43cc54254d2610309de73210654a91e21a6942b85da6ec2c9992d4252112d48512b9709cafb31a5c0e3191e43b5520da3acbd2ee13761625c0dd121352e72cbdf60e24263ee5036c6e2a4bbece69f091c1dca768989c2fd23e960fae1063479faed8587318c385728f7d88512f88a2ee53dc70c2c72bed2218c768e583a5e6b0be1f5da5c9ba7bc2c31bed2e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x80001a00c00010000000000000000000, 0x30a81d2286000000000000000000000) :=
  check 6 7 12 0x41c45e0eb1a29949f043a6d5281b148984fa5cb5809f20d6971f24ba7d8a315fa6ebdcfb008b38c856b31448262b544916614a898a7cb5097589ac9305ac250f91a6dba225faed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x80001a00c00000800000000000000000, 0x30a81d2286010000000000000000000) :=
  check 8 8 15 0x8d1c31510172c1c769cadd04f40c15c4f98a35ca769ee8908d9dc27bec42a2c0ee879083bc6e02b5729da9d25c1e62a0857d86f4dc0531448850f31510a2153689708c5404849f6f922a7282d9bc7d428e5424fb488634244288525b01729f73345a2462806e753891248ccd030754296a48a6dcadd8890d0898890b48c24e1086c451944a2c26e328590b70bb5fa9f1157081bb2d808ce454fb3309f8aa62fb2624c498c05bab57287d13137b94971f2448729f4b999889202f93780a33172a24f94fa2c4bbec808869f44bc8d98b94fb44ad62221ae10c6888633e846c051d5a9f67c834ccc893ec35869999bd16e5839daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x80001a00c00000000000000000000000, 0x30a81d2286010800000000000000000) :=
  check 9 8 19 0x15222e931335aa6dc27d8791318b8ea7c8fb4986924282ae50145a7411721131448e146c048ea02dd5aa6c1f2914181ba6f809346ea02b53ed364b488a03333ec2631d5ca227c896be602203336e9bc2f9ba8745aa5ca037826a25079ca066920e9345906e51363958a2541171144a36e53e41e62aed9884c512ed8ca7dfa71022edd43aa4b126c3989b62912224f29f7288aaa4454f29f26dc242c8ca7c14d3e58a5c11520a2d8e8d93646c9b6284551b3345e020f31705549a0229a2c9b6e84598c44e628ac043eb155258b94fb0591171506545936895492e11b8ac050d1f43ed0d2ca5c45ce22b8fb22cea1199797cc618ee5434f2894fb862209724e1a0fb4598c18d1b15549365ab84458459a60218c18cde871f4fb26c8983491b333ecc68b5489358b960e01a51731729c44be1a62818b439bbde320834651689254c54b91925ee14462a11711212c546c17c3ca2d124ab843ca32ed98a7dfa85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x80001a08404000000000000000000000, 0x30a81d2a82000000000000000000000) :=
  check 9 10 16 0x10723429667130e7094546e8899ba9908cae513889baa52b82561b2f12189a94dd37bdc4bcde216dd4c885bf51525413137994c28c8f28ac854a1ba551ba95232a548bb420e6f35a2608997c2489c44e605d83c4c7912d88b75324848a83c97e270b4bc0518aae485244d62e898a42613c95c33830c85154460e89835a2689979bd4ae5025672ed3961610a6922217dcb073591314d070dd4cb95161137d814e4333769ac4a889b94ed35a2cde088c4c8a85a42fb222234dd308f2045c2e27114c90b84a427db9403ccc50d30c2c8b978449451911926cbe42ed31a5c375ee4a88ec84f74c83f8c17b9c4dd06b42a54d20309c58245a54038c36668499d82f7468a51da7f0ed3882465eed3edba6b03ea128d608856e94af73bcae9b12a434236124ca6c1d488a15124454a6ea2dee112f725421632dd038a2e5e8d82f9cd2b310e20fb2f3cc8412f3985ac5da1c4448732367f25a8b8fc84fb0215124ba2e5e8d9e412f1f85ac5ca9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x80001a08400000000000000000000000, 0x30a81d2a86000000000000000000000) :=
  check 9 8 17 0x4584a83e9b62a72b856254a4c9b07788925536ed0f744882a5422ee132a0ab930a2a8b52872a2c6282250f0d255c27b83949598a2444c65da9f38bf421c43bece19f9da0fb82b74ef061205ba875293122426e0b0108bcc62a29632e10893892aed4f89b1129f2c41129f24e766f00ea414d9c4465ee3ca253e4cc4f5192f9136ea244491970a666eae54a8b089a254a54882962832253f1723609b98a9499a7dbafb8881bd26a90a98abec216b14b9164d822e26a526c9510d99a2eb18ab844b9164444d9268922a82ae47d5289358b960e384435c29f08738889cc43c9ee9f4492a4c441e2ee13dc4650288905729c2a55ca2c0f24aa26622623525ea58cbb5fa85107255263b43e5cb13222dd20a7ea55161bb053dc95033bbcfe3686d32a1d3620e830ee41b1410785be58a931017b88098b2d0ed8db750e9b548955883f94c396367d09d84295df6dd88a368325410f01729ba46df67b821dcb1b4192f10af745a244491b0897da1d057292a2471f7b848838a1cda3f8e7116ea6d3e9901172bd251396b84fa1fa3f5c3314a821b0735b84455c210ae1868770673083ba0f3386a2e84b852a935882db844a886c2dee11598a1a631158d9198496c42a2dc28912a2544492b0922dc27c846a141cd224487f4ac241fe02997ba6d3ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x80001a01400080000000000000000000, 0x30a81daa82000000000000000000000) :=
  check 9 8 16 0x5a84dcbd2b0d09b5a90a82c4517112568b54a87958a0a0f2b188c5411147e66892b676126ad22408929986670d085569121d56b198582166b0107146c34255228f9bc40c1cdba80a34aa3760a3e50a11a731dc6f4ac244d41fc9b05256022542163b01415ba9904650a712561a0e28d2548e91d388da1b676858090910b0d465bab54dbdc464890fe872563625c46c8f99a55f60f2ad11f20a5422a792555a47bece62121fd0e7da240e7153f40775a9062b018d91e952d8b50715a9fc8f85a8e7153f4266498ac04998d8fe951224542562b1b3f90eb14dbbc3a81dd1eb58a83cbec8b10e9b2c61a21445d0e071459348f3cc5407190cb4ea42890a2e2b1908f4bd0a084cbc8b1543a430d4490922c4d92f4591e8dcb4fb43446612f710a50d264dac55a084a3692fd4548d81c66642a6c8f1dd6a8bcc4fb1f60c273468f24251e8bc352ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x80001a00404080000000000000000000, 0x30a81dba82000000000000000000000) :=
  check 9 8 16 0x5325e909097092a109889e4957783e952890f24aa95db1b0fa25cf2708e13b6421e425d1ae123cdd4ac2c47876c8442a563609e7903b6424f449baa9111998729e495486169797bec8488f2366221311779c27684b895709ee445bb09088b75ca990be25e5f3c83cc84e12c4952652e6ebb616038a148f729de4ac5444488c54f24a962dd0254c51d4772f85a5df67328621af712eb13741bb097b858c64dd76cbc54a3e161120fa3b4b8975892b2f1128f7da4c9194a6e8734a8a5424ed04c9b4a6f70a58da54236ef36888a65bab13f8445ee6d454dd54a6c44438cc5ca0e225c2a838a24ea4654b2f1128f7093c12f2d298894784bcb4bae590844471a1c550906ec5d15a185f1c65e4551e23e42ed1151152f8e331a1a224c44861215e2a88a241d8ed2fa9427a5e5e0518acc498c451ee53c815c8f1f4ea1113c9fb1f0de1c4f31942a243e83092f70a14be0da8529a5c888889e63247a948cb75ee8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x80001a00400090000000000000000000, 0x30a81dba86000000000000000000000) :=
  check 8 7 13 0xe5908ef888ed98a243be364150a0e70b26c98bf5f295026e7f057281132d47a2c07d969b67e7ca6dee1128720a21c20a85279f4da09b20d0b0521c9d44b9637010ef8d93612aef3dc72a6c4a9ee851ca9d4481de8931cec485cafb4b890c2c72c449b3dc77bf5f2c50424fa4794c8985839cc4215f31d415361133d26c42d0ec504bcb676ef03ecdd0e8296225c4bc2c8fa2d123b8474e2b141536e516210ec54152e4284bce6b50879eb150584bee22dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x80001a00400080800000000000000000, 0x30a81dba86010000000000000000000) :=
  check 8 8 15 0x89085388a54acc44fc8290a89454e319025a7176a2662262851cc4150b15054a350e2448582a2602e5042bb6620a5419f4448b5768798a9c63208d3eb95154244b4dab5808a54ab8416c87202b512d465124abb48609d21a14a945666ef1098593645816a794149f5d2668504c67a794167f157d8b53ec8d9f67921dde12f9bb7422e5f31054ad50f017290d1ca869e42166252822b1b80aa42327d369c56a84a1dc21127114ab5048be4c52d48599c340853e96a9b99896cccb545c05ef1104ac6dde7b93626c48b14950933c90b46c9b42a261246498888a13197b9ca894581e62a42d2b3109d2147738c65dafd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x80001a00400080000000000000000000, 0x30a81dba86010800000000000000000) :=
  check 9 8 18 0x20a9d07ba361a9b08b9dcda45d3ac51154da540aee13092d18a4a9852246d3a0e53c92a4b16d058b84992d7292b310798aa0a2749134c65da03ccc62aed384753951689041512718c92a98813b419e6628910ec50e24e441c5cfb82c05ca04dad52b31044bb4b1388989e5071902d4fa4aa1e2b017087f09b439626d18a4a92f254c63cc540c709464ba395153ca028911544a95de1f60e6fb5a916dd08bc05cb051f2b11ee4cdf27d870ad45abdc8dc160225e4394dba3dc973ece1376327d27a0717d8fa631cd0e425eec50fb779ba3bcfb46c849f645cbcf2202e5829097b89fa4c8b11f6ea3646d0b1bafb1ca8b979e422f0172c144ee3e8cbdcae891ba2d499a129fa2480be48ca95ee2d4988729ef3f8098a6d10146be42d4aedd1baa543a6e22212833dc1f2f74d8f93c90e7105b77a1a046caf314349652a0c4668641a2c1165798876cc54a86cbcf282822c9b99c7c4d83c9c517197ba247082dcbd1b20d124da0a952220eeef4392a23f337bb15fa85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x80001a00404020000000000000000000, 0x30a81daa82080000000000000000000) :=
  check 9 8 15 0x5125c3e8fea507137845c1ca54c87d236479fcd2e5060a2ce23e83e99438b94d21827d52b844c8611a48caa642489217288d07dcdc8b2bcbc3a8d3217084594442b8496b94e22148d2642651711088a2ce52ba4413c6f8884f769272f6e9ac4b9ba6083850a97348708fd608d66707e985c260a5d1a0c177bf4a5374132389952d459bb2f083bf5226900678fbf4c297708e200ce8b8fbf5c277985828d378909fc455bac149a5425e226088510a6712a771fcd204ab850d30a5c42503338ee206671de1ac13751a0fe8c90aa510d3b886a34858494ac10c184876a44c18cb74ae14c2229745a06670fd609c41170933a54388ed918dd81c641d6422452a2667125e9523d830d37876c8c4d612425330e737085999c44251a9586b04a510384848bb632dd49bdc7784ac2438b960e384e51327113284bbcda7684a9ca996e8778fb6e9da213351f6dd3b526379541376ea0e9988a12e52552226b09212212674a8e23ec34dd011b2933c36662530d45612ef0c225535848fae1039a561a6ea2afb608093093b9d41de84984ce0cb09444ee8d0e5468206e14ac34e53743fbbe520839dcc295909bd2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x80001a00410020000000000000000000, 0x30a81daa86080000000000000000000) :=
  check 8 8 15 0x3941f486bec475f2e56eaa47f0699484acfdc2445cab50f94a8255f30f4142731d72813e8a48cb40e541995531d7cc1c4e49cc15293edca76c6c475ca828fa4dd220fb30cc43be628e9c43691d389fc9c90772a067da1d6b116ea6426b0941632254126673bccc9aa5297c2494837cbe9621e06b58680da7f5a838ad438c54fa48c640fa718a825e6684a34871f4cb0d0611033790eb58a82668733994fb1f4930ce47d2904f37cbd0730a361a95709090fa2d52b1522a0ca95234288246528d339bc339f666455f64d433a54338fb2f848454ce872727d1fc8d4456b0d77881ad49a92a2a27d5ac350516a40e220812365333206b58681bd2f3308c9f67eb58abbc5a825a9794a544aad61a8282556a770de978abedbac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x80001a01440020000000000000000000, 0x30a81daa96080000000000000000000) :=
  check 7 8 17 0x3fc6e5a868456031b0e31903ba3e3206d1fdbb19445018dd4cae4550d3481c47d8aa970111f0d4693302b9f62a9693c4ce2a88a32679781be0284a5e4512f86a128aa1c0fb1547e028481be2b3347e1a8d4abbc0fa0ae7d38a1e320de8d21d2ae10ae8e843c14e2818425128d08f3ba231d8093508f278c208d4e93e5f4b0fe232714050e46a144391f038684fe3b0101f50f4b40e3b0d10a44c65baf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x80001a00440020000000000000000000, 0x30a81dba96080000000000000000000) :=
  check 9 9 16 0x111012e43193e92ae1019cd2899888d829ba0a98d91b01475114850ee514a11b3f295ee4a823a34c6c1c4aee18acfc3b4e277820b1b9fc0470aa44062a7ba0a7188a0e6d01a482579880aea99fbbced38a0210f7dcc51d03ebbe5e7188a0edd03be22616ea950e8507182840e3337405ee101729ef052a4de0ae85022ae13e95cf78c8ef08893cfa570ef8e9c28d809b444483a2257368f715d0add22206d45487114cdde769ee1cb073bc0e24f33896b74ef1df03454db112b83be031b26240dee0cddf1146a247784449e6d19d12036bbe224f19ce26e83bcda7d1c63a06e93cce7d2244484b5c27d226026e9b426311779ee729c4aea943a3c20f2104699ddf1100619ecee5a97c450e04aa2e5f0976cc5120878ecfc11d36c6d0eef41c23c10f9f95cca873688da1287415122251ae58084c637010c232847bbce52bc442161219c15cceef88cbc206ef88a6280c7480a12953ddba99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x80001a00400020000000000000000000, 0x30a81daad6080000000000000000000) :=
  check 8 8 15 0x45a247081db2f3e4c26598a54c507795d121f70510287233070933588dbed0f116ea14466421fa1adc23b5ee77c64829eedd21d023bc374ae8510a1df19768ef37a741ef119b88cc45ba20add3dcde8b44a3c083378d24f1de1df2d7ca1d126281f311204c287414f76e883be52a0ef2ba243dd052b8249026b1850edd4291f4851110790a553103789dcb50ef941622dd45a6426e7d1f6ef3de32045932657ecc52ac10f943a2a25b012027cb75ca0296672f2b926670196025745bdc0fb77cfca58c901236fb22ced6ea1d0a3b433872ccd167684ebbce53b483a2c4ea5cde6b14a10145cccde49bdc8c8dd7c8444664315cfa214717690f374ed3dc5b09377a066737a1d1e26a10f0772c04405ee83b142671d97822cf63620413d27b96370120212327cc61ef910772a6280c750e7bb7532a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x80001a00404002000000000000000000, 0x30a81daa820a0000000000000000000) :=
  check 7 9 12 0xb921a8ca0e728e55cc2c0a588b74e507d23bbdf60a97297d172f10b768ed3ec2168b2fc84ce05f72c84dd838890be2325f909ba29522ed2463745f0be8b839f6e5979ac8e85f22270a2c0dd459da6b33c2e324dc2e4de8b42c2228b40cbe5c99e1af70ed42841dcb092644890aed359071ca33c0c395224c9dc858584551a42925f6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x80001a00404000000002000000000000, 0x30a81daa820a2000000000000000000) :=
  check 8 8 15 0x19c9083c995da4c9a4255c2445328d02497cde0852f92b0d83883c8c1a4ca1151ae1376124c890a266926e0f321449c24890a44d1f2f769ac23f0997a420514b626fd10a19d2b0d096cbe3f0970812b317ec7d0d45484b948a80f27338693317ec4c32a324a8869865f2176c2c4a84c9465e0c3132561619479466424840a93b4d7378980ca4535c4e2290cbc06b30cc6268d23e152969bb5d89a123b6430b7288fa546b0d61852a12a35ccd724652d89cbc2e4d64aa344bc86ae4d64652d8992b0b70a2c8c812a6770ccc6b1cb0790807535cb62337107729db21024a24da378e61ccea4584650a490e5269728b359165e0794a8ea1ae332f04ce1a8c9165f131320ea89255c272c84d21831544484a2a4441a4eb0d709ca6b468a52670d3b5093941d65a5561a76a2a72c4c60a0e0897292a4d384b997c8616fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x80001a00404000000000000000000000, 0x30a81daa820a2000002000000000000) :=
  check 8 9 18 0x121465da1da951c24456337338ec5304cac4e1249dc898c185becef0b944dca6286ea649208d60ccc7687d3b43061a8d7b9323b49923f11305630b3393f2122fb9421a4f48666256121ca7d859217db860e6b070c7d2a223437b9118e87d99d1341e16085cd4c26508990b95322550b0613cb941cd2ae105f4366e899722266170bdd1a8b02c47643978436265c9240fa3b2e4dd394fb978ea3960f5306e924a609586b84e5839dd0310d9788f70886cbdda8383ec2423e06e10a612b5397bb696395f72135a761ac8899c2e5cb0730426876479ee3586b1c2951348f8d67bae6421c22339513089729ac70a224461a8cbdc8b2f25e21a5cccd1388c740d67b914c21dc17c95229846b70a35166f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x80001a00400000000000000000000000, 0x30a81daa860a0000000000000000000) :=
  check 9 9 19 0xe545b84fb09309cc7cd23790e49a2dc2fd04d45a3c3ddfa374898fd77b15326083b4cefd1116e9111defd62a64c132860b860e172850f962a643bcfa41d2ac10fa1f2c51f53220e9560a1c1f60e374c54c98281a4e961ba9508f08f97be4f76ea647ebb4b9063358c13e9da10741b74375f2c54ca1c42888b75328c982174999ac7f0c54c98e0e938587d1f2c513d6e8c507ca0c7d2e80cb3d2ea0c329f65add4c9c20656ea42245f26347c4442d7225e08f9ebe65b116e9c30706b1267d8c9054552ac17d8858817b8811268ab84fa76907191ca24c40a0c40a3e22dd13123dfa0ca6160a548f8d68286b7b926119709ee6b0d6415ca70bf4464fb07428465ee6d2048cbf507107269bc9d47ae516a5099a25163e813196c2ccae17d86b484205ba8b13345870a74d66f83812d34c4c8f885c465a7d72c04474fa29447e028eb960edd085a3c7d7c8f72666b1ef0b0f7859dcfb8886ebe60ec54caa421a1f70b83995061157dbbc395f7075c832bece5244871caf9129474cb074c881c24770873382361ae110d709bc87839ad82b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0xa0001808400020000000000000000000, 0x30a83d2282000000000000000000000) :=
  check 8 7 14 0x72afc5fa448b20c5faa41312bc054a3b443a949f31848cdd53c14954188309599822e629f8a882a9636dd8883953e6313335b7495105254ae8383a1429d0641441a7ca742887548a523613e732152a43b74a98897e254418631212ba0d0a9f17ea983a642b846c6c4ce3611a9188b7471358394da48d1a71042d2f434466238a46dd438a51da972341ce2a1ce1225c2128d2b9ce2248b752aad14e1125698d2e375238288ac8c7313225273568734fb752ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0xa0001800400028000000000000000000, 0x30a83da282000000000000000000000) :=
  check 8 7 14 0x8d03ea1e5e2668718cce3751246ad4404dd43a940e1484d29520d6a31c1c4dcd65f80eb1599ac4b56e9de394244d658b760e8f11106f97a9c0e71142e66dd3580ce853492c70822c8d999ccc23740691fcce1e7321522634a81a52a770a7399bd6206334b744ac84318757792ae14444b52a6e9deb143ab42541dd02b19986b2c4a608d58ccc255623e54e459ccde1116eab4a50892b5ca53c841130172c1422494a032f9992111a677082dcbc8d0815396b0f11a5245ac35014465f336ea54c6c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0xa0001800400020200000000000000000, 0x30a83da282008000000000000000000) :=
  check 9 8 15 0x42c665e0a953c465a21a852a642e115a52887538a510f2d12add2fe2212b0b29d830f0d63951a6e856a34950c14aad443b750a202870e5378876e9aca75484c95c4053214b35429bb05033ad4ae954182fd3e6b08f3194e37a24394d64aa0ac104cab45694e952b8de82b74e71b0c10082892b98cce956e90e08f2fc9614ae10b53491add43880c54c14fd1c405ca6e86ea14ad4382156aed2944c50a608735694add4a95c11141a160a4aa9e36374c10dd39ab4a5076cbccf0b08ab04c6a706ec4429ab6168711185afe1f430f9868a54a8831155aa563643421e1a7120c454855aa560e1c486937255f2529955a434255da8084f98c20d3f0786a140f927c84ca468339954e10a529948d4aab44454e25e658684699d2ac17080ca859089f5fa244f82fd3e6d0ca892950a4cc0406570c84454e2bf44c1c32b04388839832121cca46ab5ca031a169a9ac6c2151222a8f4fc442d5320ae7356838a35820b5989a41a56a9921288ab6360ad2d67b110c6c183a55bb33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0xa0001800400020000000000000000000, 0x30a83da282008200000000000000000) :=
  check 9 8 15 0x45418d2a11a8f8aad49d052cd50614b234381ba955a9c257318dd20c2229577a0a708444992ba55bab5a8823d6a6ea1d212fcea850b5439325285aa1cc621d061deb53744398e5e1065aa1cbf34aa437482ad4bfa981deb54482c56a776ed4d3211142b755a1de7293c212ad416a6dd12a0614ca55ba8a9cab51dea76093315a0ad2693d824e95c254cea73781be672129c4cdba468de0a9a64aedd1017784c65e576eb041c4ae15d1215c34b74434c99d6a3054e95318e1020d0aed3be3208d42932e53be026295a6d04c448c051196a55de16b01235cac14f9cc5288753821d4edd8897e3742a63733152934786ea5447915499cab160841a1660d4c23488ad4a9999062340c597be4de41aa43762210142c6d1199ad4c687080b756a0308e2635ab7622042c8641a15bab54c8195ba855688508545444842cbd6b333182355b1521526dd60a5446d6a88afcce080b756a952fc08931926dd4a97f110935f89358a3c4456a034a168909790e66859dc4ac632092f22280c6d093b95dbab54a854be45491b4456a72b7562990654a83e5cadd02b8de616ea552254ab4e70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x280101800440020000000000000000000, 0x230a83d2282000000000000000000000) :=
  check 9 8 16 0x13b5fa248d27c8ca1b23072cc4e3293743793ea50879f87f222e5274e25890f1067f1cd3218c18c6f4aa5c87608fc4fe320dd85a24a98891f222950859fc8b88b753208b8ccd458c1445822e631988a2422d3e3f88b3de32dd388538636ea0b1947d2960d0c27cda1b5825f83f8731fcde22d3e6d0c6439629724288a95060731fc979ac65de42c4454b196e9291058f9090414488938a2c1c517058ca0c5289ea77358ca5287a9c1627f27e220aea5117112627113e31b04b18cb76865300bfa9a2eab3114ea530429663231559d93b6094a27c4fa1444a9c449c453b0517199a80dea534953310712dac4c102fe17552c663116e80ff3f36ac5112942353e4590e47d2a47d1953b060a444589fcc1099132dd2266229d828b48c7288982822d33316e9056098e131b0234ae22d7f359892144498c2c8d44a1a20a8c96d0f07d58a164fc342c4fa8d39582224c10c12c483194450d7784cc24263113887d6083a8fa5758c65ba8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x280001800440020000000000000000000, 0x231a83d2282000000000000000000000) :=
  check 8 10 16 0x184b731262951baf74844f81fdde878cb84988455c3193888cac5de0379c5cab12fcf76ea3c4c512425ba9911b4a838c55c214e9bc64957b88ebdcef1ca10f3fcfd624a97edd4c858a5c42c9f2c66f1908e91a715fb948cb84224b625d62ef0e22257e0fb3f1318eb9562dd47c4414e899a8e2286718281f66e4f11a1119dcdcde3283792ce28f29e1a4a919233150fb0d23695115988970fa8ca3e1ab177810f2ba14e221d631903ec848d04796cfab18c8439848513e5891a29687d0cae714ac55c27281a50a42cfa5b25c1f6369511e3eac44750ee52561f6329abddbac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x280001800400820000000000000000000, 0x230a83d22c2000000000000000000000) :=
  check 8 8 14 0x8dbdc4c93b4f962e908174a740678ccedd27bb0458a0a4d42143e912a52b8a54fa2c4e884c651f4484fc454a91c14415191125720a529a472ac4cea1c3dd28310e0e3198d92374846dd26d7e8829ac1d26d35a4cce3f440ba4874e820471749b44abe5162b436912e90339b6326b2558e8d08b5684094d820da8920c8d254ce112c108cbdd827483f5c26944821e614a93758ab458ba51a6737a5c84a0a0a972cc491a04a543877a3b3d414204d6112f94a91b43cfc828d6a588811cd64a99c339fc4ab1c0b141bbe2282843bbe131b2a5320a97291143cf426622953dc19d2e43ac55a2625899c06745cd4ae4f840cd422d030531810a41459a434a054b1908b2054a4ee222c4a8c8e0a06345cc6131b7492b058ce6570d46d094640fb1b4a88a9f48758bbc4163621cb18a87b9632b8eb9484a1a0892060b3f8cba582dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x1280001800400020000000000000000000, 0x230a83d22c2800000000000000000000) :=
  check 7 6 13 0x9108298d065fa1477a641127bcdd7e254bf23a8f23a99415bb1118e0893a86342a0e32112838297e0753492a47cc5bae91d2224954682551a7310a8b6eb04466364a90d4658225436a0c91a32970ea8f74ac4254465ee77cd51d4558221ae10b133ba418af7a19d3194b83e50e691843a6620c2954cc447c9ca7ba4422295a6b05baad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x200000280001800400020000000000000000000, 0x10230a83d22c2800000000000000000000) :=
  check 8 7 14 0x3e5153940677cc7d3156825562e186b0412ac156ba43e4e13387ca2aad0b1162953bdc30d6084a8b10d29533c35d297056a350e0ad7e8ad4a9ca0e2c158cc4c5435c220c6088d5891f0d0a59491afd74c3c4b843e6289047a7c4fb1512fd7293203f6628948ccaa91620cea9869ca7ea0dd2bf010a8933a9442a567a5881167147cc447ac5ca0952c67315058d0e62f9052cf5f31156915042c761af708ebde1a8a837cc443d1f1511e0de67399031172ac58204c99485549826723c08933a961658c45d2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x280001800400020000000000000000000, 0x2000010230a83d22c2800000000000000000000) :=
  check 9 9 18 0x41452b74bf06ebde328f072b753e25cdd52897046d366f1911ae13e4e51cadd47c4424622257589fc86aa5ba4b882b751e102dd25d4ae91198a9156e88ec654ac11824790d18af73e4e511974bbd2ead0e960844ba5063943051a22506e982898a3311023e626d38ba57e020e873f23dd31945474b05ba3a465254013e5319e6b3134902e941c6410283749ef051f209f98c644ad131174b754a1d2c110b30a5c11ae988a327b9f2dd568672628c9d29708933a0c7b88d9850e3dd1e02995e6243c64195131174b7410e715f852a15ba1fabf3a4748e6dd20cce3dc408e537afcdd3a45747aa48e88787885c3d2e11ae93dc4454a479bc3e4f738982876eab420dc20dee9829310e6e95f88eb94ad052d2cbf8cba47490b5fa3dba9fa7a2c7284494ae9878117114494ae93160a022d06894fba57e12b9cc8c1fe7e2c4ce5285296267729df113e5ba1ca74860ac61e8d02561a629bdee0459bce29f295d30508b1faa9749f2bf1f20e92c4ff0f2fe220b174c34f914a215d2828c110587cfd625fc44ce41458838cfe1a52a62e93e64608352a5452ba4bf2c495c16364442fe22f9052ab50e5fcc50d11146cce1fd62ef8eb769e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x80001800440020000000000000000000, 0x2230a83d2282000000000000000000000) :=
  check 9 11 17 0x459a4a6e921c202870a6ef918e6c123c4560e485ca60817f074acc5c214a15d1f2108531afc3397e14b279c4c194b75d204acc5db070874bcb177b04888c114b2380a560c14aca48f18e1a1630d12b217688898dbae94bccc1fdde2128abbc19d2d44a0eed4a847a0e162ed455c2710304ff2343906ef8c9ca087a5bbcbf04c98642e54760211977d2c26448cce3fbbe6283a0295394465da1069911e7f77ac4bf6e909083a58a998e461832384cc51f24684813e7f36cc4a541c643989cc850191b942164604a98ccf239085b48c13e730e26798962262a590a6a8302c6ab313694aef8cbb4132779884197e54cc5165140e2ed98a5f19445de72a520b176c65119ab75d31b058a3e36030515318e67120e5b19404ed70896a6b2111d58a02dd7291907d296a204ba2e9b434ce2284cac0a8cadba718c825d2a20e326329642ed0296574d88a42e574c3c1c488b066a04bcad8319425ba0c138cd40a938cac25e56c18ca12dd395d208f4bc440e29f10a639bb04242714494a60a56e902c47d94c350974a3625c25e1a8498c4250a9f60b76664d48eb0412b25c650960a36dd097c853595a524d450d523066add8cba646f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x80001800c00020000000000000000000, 0x2230a83d22c2000000000000000000000) :=
  check 8 8 13 0x12326688a3c9304996c4348d126ea14212e1a188f22a4050d2350ae13766626689375ee8b1da41d160e28b1b5321337098cfd264dd0dd839faed42b1c26471a49d23860220eed3a5ba3a49f03a6366725c868791870cb4475d2dd076cddfa3b51e9712d998dd3a5da202e1112e9375170f1323746ea5b073f5dac72223f5da314dd4c90d18afd07d388856eba4ce44425e233347bdcc60fae104298e868d880b84ed3a4cf0f0c6970455ba6309f74c6c9e4b8ce8b41aa4455c24e9ba132dd3b4e9878f9374a97b83b5ba3aba52eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x80005800400020000000000000000000, 0x2230a83d2ac2000000000000000000000) :=
  check 9 8 16 0x2560e2553260b1c48d8e428ed435d212a490958488586a6582f7040bb5d209e830c29321d32065439ee9923a47529879ee8dba411d0e7b9851604087587a2dd27b98d2e464394ed8da1d1105b20e3a08e5313344a0c224ce63132878d92e0ef1d4048e9ca40c461ee908b8cbdd0aa51f212f07768ed4c8769071b2650e4a50d1db1b7b81cce3451062033326aed8d92e23a72a161e1f51d7b98c87898c766649a3c20d160ca998e9da09acce3a8b0ca9980a95d2a908cc6dda4b8264a97ccc42a532459c445b050e4444ce6f09132f922c84863cc448a5e2aed4a80613391f1d45a133323a84c3c424c21dcfe4c90f10f4a4ae319848545842c75531b12e46c475312bc3d168481cce521d170f4cc444288513342c75165149584b05d24a4f9042c64f92ba440734690b4508d95a5612c17bab42b4c14b8a93052610f7c9ee8f07bd16524cd52e9047cce8a8ab04fa15220cfe39c6c25af94aa6a2232b23ae972c3c2a65607f19e57294990e4fbdd321fc4aa64126f786ba43dcfe3dd2ead0f74987b8fa55549224ba3ddab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x80001800400020000000000000000000, 0x2230ac3d2ac2000000000000000000000) :=
  check 9 9 15 0x2254a4fbb476ac487027563552a445cd410a6727ea610a6722c9caa64240a95dae9072844a95db1b908994a9620729fe3b23089429fa72aa45484c686999317e9ca5745818d164f044cc63a852a5322732176a95d30f0c1749de1d2c1245ee182f7638429d260c2418287709ee8b8c83e61f330f97ba4412ae93de1ec10395f2f7488426469f08f499234fbdd8273060a1dde0c12b9cdeec71d27b8e92547498c8787a2d5a0e6911094983ea4d1e3dc6743b05628d0749d4ce22c4adee77ccc9b9de1dd2a639070654a9de6390cea0c199a12e93dd1b23569062041d4fe3b84aa05828887794dd3090957495aed20d6230485095709ee0fd99c3dd28b11943dd24abb4628a51d5d20f726a047b8405024f32a24869d2ed47aa4638384ed30a13231db0f4a8234ea6730412b33309db0f22d1974ab4c607bcce5aa90fa850532945498c1dab1294ce4ebbc4abde4608ba1c74ed3961ee912a3bc4065b333e8255c3434cd1625477c2562c107f60825f2d70ccdde638328e514d6231d4c99bbcc784854963237693345ab50e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0xa0001800400002000000000000000000, 0x30a83d2282020000000000000000000) :=
  check 8 10 15 0xb11437c994dd39ab45284bccec56ec44338395ba7c98a730e539ab65e88aa43942430d4299dc26eb0412172897b94e24aab4e6bf1ba4bd820a937cbcdd5683cb840e305a1b760e021ce2f932ab4c108d70854be4a5152dd12a8d569826753883a7c8a913455ca7089f21e0e1f28a9725387ab57e8b01e5bb334f897b140db092dbbce15381e572b10e590a123c8415125f20e7e0f2dd386669f83818af9414b16e889266ef045889094850f958359f479204406132132b14a997a9d32395114cc5cc842432f9b9acb109f9acce0e5448629bcfa5d0ce6b06b42ac65ea7088cb5c2122c5728729c27d5cafd5a10ae1414e51116e962ad06770a9d8297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x280001800c00002000000000000000000, 0x230a83d2282020000000000000000000) :=
  check 8 7 14 0x8c88b72a143e5ee72ac405198a757262bf43f66222d2e0893766e8b031c65164146ec66122162f4310b418974681b53a8b45ce222c4b9f4750e598a75725301c62e5b42a3d3e4c8416526d09994a5cdd23d62e9058ba4d60d689375ee0f7359cd0b4881324ba1bdc0fb0ba1c252e172394e29f11d44dba7ca3474c6427d1d98a2a7cbf41173891ce61f2dd43d0c11a5f4b887d0cfd01866271469177cc4dca0bf312169907d4bae5d203e626e5989c51d08d8a9d28ecd4245ef190f73a6870b6e94d16ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x280001808400002000000000000000000, 0x230a83d2a82020000000000000000000) :=
  check 7 7 14 0x2942961ee13bcf72326e83ca34f9105465066b33887b84dd95a9c216a56ea0a99044c952da9dc2fd095a9c7d8c92a12b09082cae32a76e88d046cad2a3e9130f01c62ab13e89753c65c27cb04998dd3381824f96246a9c7d8cd0c08941a9c7d8c81e632a727dba106a9182215624651a44a9ccf3b2d845e7731226c125c44d830522e45d4e45d3edd3585caa44ce52b127e56e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x280001800400802000000000000000000, 0x230a83daa82020000000000000000000) :=
  check 9 8 17 0x608ad305ba73056b768e87a5c1827939a3c3961e162e51cb050b177c64315f277b74235c2728953bdba82cad0a008a89a59e66211f3189825df23ca248d254b970c3d057e894a2e11b31252b18cd0c4653e469ba234dd549628f0fd529196e891c1477b74a54f8792e51a48d620ce47c6415632449ca8d0b18cb75533b74888c64465624fba4e50fd1128cb84ae589f23a5ca44494ba4e5829e419d0a398fa9725611305215118c9cadd6096c1e4a520afd3050a0654c9e4114f272982854b846ba42c5d3050629df3d8888d56982dd2722a5d20b177c44fd30436931468f252982e98c8c105ca364646582e93960a1de7cc448c840a151a58ba4c16ecec464dd4283166e4a8ef1cab14bb750588897375827ecacce05b2fa34749eea9294c11ee7483a6327960c141e4818888bba5521ef1960b751e6b1ee748e10e144972fd232c11192bba61e15d1a23417512e908939ab41f4c6c16e8890b9729f2fd112c11fae9172295d27bc1438972385fa1ad5a17dd28d05f449721b55a74a5c7285c9ad5a082cdcf231c65d20897298d82dd299054dcad3a442c3c1ee70a16226087bc655a74a5c8c854be4f7569820a9234af1974b74ce8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x280001800400002000000000000000000, 0x230a83daa82820000000000000000000) :=
  check 8 8 12 0x37444ba43a5baad0fa0a582ba4ad1113dce956b75166b20c58845bf5d27b822d4a45d824bba4f7828e9089428756095b0920a0853c94b19749f415dd21194495c8e8b6ed0c4b87160885c25d23f42c53ae9060c25ee13a75215d28d15a7482fa24b9458749828531612978c860bdc426465288b42582e9828224f735962ad111848b945a2ee9212425d2459ca11544a5d5ac16e94c4f5c2215d215ac17b909418c11176094ae93960a42c1e50b888e25b1d2a904296ca61ee5b37b05ba8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x80001800400002000000000000000000, 0x2230a83d2282020000000000000000000) :=
  check 9 9 18 0xc10c12b42258270c6612458b102c632ed38ba42151a2b49523ceac16ebdc3c88cc85d2568749e4609fa74a24b91c2749baad4592f25e1ca5d3cba4c13f6121e44664258ba4fd070a2e326eab5da1bb0712d90962ad3f4435c2c19986eccc2247d374ea464dd42c2442431bb4dd749fa4258205f3ac248b2668d2a55b2f7ba5c10ae9589071d2032bb4e3311d2dd2984294442ba4e183829cc5074381d4a731454dd3bab48395a0852b6625341dc29f02e5fa7710b2f042a6a5f456627c88a90b436e94d5b0f458869fa9f0b183bb43e5ba9908b4287e8f23ea153e12932a64ed42562e91c206342ba4dd074a64913b84fd2cd72f848132dd2e4ca1733388ba42e4ca42b8417e421fb311db0f4cdd27ccbc909c2455da1ac215d27097cb9376670745ab52e08b56be4dd09f7e93208538a229f0654b9bab1748dd13e06584a264b2e4ee97038c646e9f25f2982e5c297184ee8b2455b4302da7c56b750a8f7bafc2c61e464dd0dd44a951612e6e8e15fa7c0b186a364612f7cc8c976e89f5fccc1530d46515255ba115318f29f2c48aa157eed838bf0b987bb5097e8a50549dd8a44a5c245317c8f98089183842a2495888f954b7412a7776afd32254212b14a8fa8d1013ea5c84b7582c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0xa0001808400000200000000000000000, 0x30a83d2282022000000000000000000) :=
  check 8 7 13 0x4f9c6620e21c5129f29632850266bfa19c53e5284c53ebf256170713e2528ad0ce2455218588da9c9122ab98cab427c0c64fc8513352350a11538a7d0b2960e09f85c05822369f042c85154f85f98df2710f925ca79892260a268d04a53e7144df284831c1d1390c2d5ae504ca0c25616a52e6225391110a85a7e0e29d8208727e7b114541328710e9f2568671039984429e67a21e734392a1154392f4389a3494a2a12e4c5f34312e26a7396c46264ac2d5add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0xa0001800c00000200000000000000000, 0x30a83da282022000000000000000000) :=
  check 8 7 15 0x43c85a5c4ba1c4ba7ca9016a4fcc61b0b102a999c1c018d2b0d85cce621528cd4e42ad0de202734f91a11b1554899a7c8aaa48d83887a244d4454899ac6d3e7c9c43e4e248a340289c6629f8a90f7caa55ae510213c237313890744a1439a3d3e11210d3298e0f3346c27e3683a3d522e51311e1bc9f44a0f1b04c65ee5ad88cbb616236e509796c2d0f0f089044cbd7289a16a93191a4b86d0675ca5d0e09f0724288a24974fccd5ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0xa0001800400000200000000000000000, 0x30a83daa82022000000000000000000) :=
  check 9 10 17 0x1527302b4fa8704394d5a73a192141c2c46838c841c55a88a025c9218391ee137423e2a25e85304ad2bd0cc623c374d70741cfc0e25c9bcc63996a23289098c1ce24c9ad06042a0d121cd5b350c156a028d052d4c7335aa5ca089428b95691e6098c2b582730769f50a6095a5707315a60a36a623d066b70c6c5c86f4793210b1525e83c2cf241d6a0c156860c04ad90c2c112ada18b90e28593e0f1508311aad2e66a063379ac8754c6dca41c0718aab511a1885a0e0e796e85ca1a6110d3e886c85128524286b0413c4351128a34d64392ead70ccc14a4495c9f044cbe670d70852913190a972a1c2948941a7c112959881132182a0c1c4da44c4e3220dca468a96e92e36037506ed3492c14a8376a7c448224d3354649f8a88927cdd5498c4f825cc72f04a98e5f0f27dc27cc451e21c1c2a52b8792350f1327c0657c8db0f389526e88c9e53e7310e89a2a2a65e33836a5c6547897c4d1502266b3d88b742a4ca4bb86663951512e54be484a32e121212eed908549949770cbc4692e12b356e9f311878549948d08acd4a99eb76366356843cc71310f319e505056cbc8f3184b9f54a12f195a921039d14c72f0479e4ae4fa143c8ca958692f10f4bab5cae137582a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x80001800c00000200000000000000000, 0x230a83d2282022000000000000000000) :=
  check 9 10 16 0x217111c4ea23e674aab42a5ba42c47632a908f86a7c0c68f2656a2e53e973e6223e44cc848d08f9a81066a754752e4c9f31108ec64a94491a244f96e9bc5488d4b9f26ea7d5af73f45c84d62b314f9ba46847cc447c540d7318eb75520919a9c44f842c74caa92d40e3310a1cc4e28f4fb7622047a74999c63a652368fa7c09899512713492e2626321d520798fa37314fae5fa1b44b9bb11129043a5cf23888748cc5fa11e8b9ba6f21d52f91293c9170fd399c4368e2b926646d117e9e66214398c550926b1147dba9f1ba1334f9441c53e4a66661988f703197d5333888dd1ac3749a8748a355ae507985846ccd1719d525a842e66fd4e8b521472a74b90b98594d3e1c47ea740be9985ab4234713997210a712b4b97e8fd1fb1b4a51772a7cda20a71135388479c48385a6447ab48c88f0ca632d616a90e5414be4153a2a5318d8e211172a0a4d47a7d122d43a888a3cc6438635c8889955224288a64a92256a0635499cb5088cdc968f2e61a0ca2525f5691e4193a21573317ec2c13311569723f4e506330ab481274ce8d030a350b9b89d4190b5ca7d2e4443882367118e631185a6442e12135aea670b1094c8e68d88ab426a71204aa5150a1c56a08d95a061aa921611a5491e738c9720e647c64e22348290b5ac652b88a7dbae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x80001800400800200000000000000000, 0x230a83d2a82022000000000000000000) :=
  check 9 12 17 0x44d5210552ae5fa60b9444e222341e5122352a5cbf4989158c92a44b061e1f4955ab8446e0a46c6e9a411e8352847cddba812a90546452a0dfa0858cb75522d45c9b40832899e321e4429a434ae4a6dd46ba414dd24789715a60b8411240a966a8882991f3d5a86d4692ee98c89708ebf572e5304205064b88888d8dcfd1f2967a20ca9c7d120714091f3f294c18cba60a0f9569357ec4d05072a2446a55fa1f313255822355ae1119a1ba61e1f31104c4f3437cab4f730420512569110ce2224529912838d8104d2a52b4a92349ba045296a295123e9024151b1130632e96e98c21e6ec450a20a444718cc3dd2088c3d6a32c64dd6081c30f2fa341d2798895260b755a26ee93dc3a4861118cb848c9fae92b50b0f0e91d270c3cbe8d038b858206943e625f1cac174ad43e6220889030f2bc647f05730a35d246582dd298711ca305d305085304b6b508d72846ba4c12db7636871061b40e3350d289428853f54a83749ee222f73f4c111a4e87147818cae8323d125292960ba60a222f7304e50d23c8e24447104142cd4484d211b3538c64da0833498d4a26a71052c16871960ba56a11528b945c85290a5111a5314a8f8ca3ee908d42a0a5681fd0743044a0e871923dd31103c90b1974b05ba9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x80001800400000200000000000000000, 0x230a83d2a82822000000000000000000) :=
  check 8 10 16 0x4242e55a47982388214f28f48506e11125691e3881126d9a9fa7500638da24ae47cd6624ba1411f179aa9506e92222e5ca609fa0fa711061bc8c97c8da0c7123d1205d41a24b95291a4bc443f4429c4de213193f4714491ac174c1412f113e811e6d304e319709ca153111c4215522347f42ca63883ec848d9e4a920a718ca0c1b5323dce2528718c89bb048385852a147d1c5528f74ad443852e87314455a4c83cb041358acc4c1a5ab5ca7b9311113e953191098f860a24ad8c80e3059ac5c4c612ad105889114498256c666e10a38c64b941d0dd208e9c55a8713d56a0a0e30560b94f70c18f82b6631f848c18685cd0c9ac5e222343e94a8905ac44fa419c442512c18cba4a6152ad10b3cb95053dc54838945170e2a98cba51edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x80001800400000000000000000000000, 0x30a83d2282022200000000000000000) :=
  check 7 9 13 0xd66d0c53aa149902c532dd999191214e9cb0b0b16e93a9983a5c225c2469f258877a6477ac44b5def94b915119529236e912852a41de6944834b7477a24b14c93e479cc10aa5224b18c9720e2573148d2c5ca0b15490b3d6ec3e36a703898a7572858a34226692ba249f538ed0796e88544a9d3246c9989f2354e4bb7444d1b5381e6667321482a9dba99888a9042ac4e2115359c63222a6b54a7e0ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x80401828210000000000000000000000, 0x30a81d2482000000000000000000000) :=
  check 7 7 14 0xf52448b3b049ae4ad8ea1a146ad8a820c455c25c9ea7196a4c115709c4a252a8c0e235a8e76ad8ca341ea83499463a47a886c8cfa930ae953f8869ea850fa990853ea95c21723ec8c0ce9591c1c9923315083a55063d5471b46c14454e60714a95b234382360e5721a4aa6506232850d641a3413c730ca5f3891b48d1a873bd46fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x80401820210000000000000000000000, 0x30a81da482000000000000000000000) :=
  check 9 8 16 0x2344765a4550aa12945a88da3542142493a54a03ca9543210529e47f90bed260ad499365288ca96373b11b5286749c5da60a13383a4caa5286366f052a86420a53ca7f217da4c028633319d9fd6a528fb8a8a123283050cc6769b8db4cda51bbc2d67e26d4a0e2414fa9326e1a232ef1de69c5d0550882ae4d3090a0ca352bbe3641c7ca1d0584a044145c88d925ea83c5d1a8590b69841506235a73b4d8a134c5288aa34ef5088aa5b3b69c5c45d1a69c152608d86a4c215427d91af908da0e9939890a3682cf49b6983e656732b90520a8d20c1a6991f6428aa0aa1499b448d2606d96a844ace6b54c849cae0a45490c351310b27a65053bda67b3f90b3bc414b67b02aa65f6f9478869726d2941b536830ce0fe4b67f237c8272679fa3636c8e2e8d041a6e621239899e1a2468d8b89192c48e2e8d3dad40fb139e9137c81062a65868265373112d988caf90194e26d90819df2658ac349e0fb96cc4909318d896cfc90c8cf64154a1f72d7ccf448d212467b242a50fb9cbe67a658bb4d0e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x80001820210000000000000000000000, 0x34a81d2482000000000000000000000) :=
  check 9 8 16 0x4550949994498fb3fb4c9b22240c4a9421bd3649b4d190d33791749946fb8aa9414b03378c707d1be0649c5542212937d82127f60c341b5424247d4d8f649a2f1569ab42070d3f85189509981a6c8336c36625288d0549c53651c347d23aa10df178aad44d84da660a60887aa44ac154a09192cfe9b23248d370520a1944c92343a6e1a194329fd0b3da5413220cdb1198a4626c43e7625a7f20d329ac8e1a52aa4ef5aba42853224ca30f69946489a33156398213d41c5cc710e1268d639deb94645c8a163952779f48c91702ca4d1a4b48d8bae424c875c9f58f055280c137a4c8736becd356b8445d1a11aa528d6a11f0b1fc265367d8fe77a0c43e2e23df610f39a64673d804941927238b99d4a8d1063bd1e10325c2c45d0639a56156068d3dad52a2060a58d9bc938bc3c01f5071b2bc8c10aa5419bc7ca3e2e1061072d87be5074ca34117479bce6085529f353419460ca85234294bf0749bec428fa4685197d32047cad4620e465f2061f63646c541de8b99d0642a944d8429c54648d07072b88307d8aa3c8d26c0fa9b21506a537ad55223487ab4a50e18a94a2960a7d1034681e54a938794628c42a949582c5c41821d5a734892a5291b2368d11b468e28751bed8ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x80001820010280000000000000000000, 0x30a81d2682000000000000000000000) :=
  check 8 7 15 0x83982711827f042c64e24660e8a94aed1218382ba4c8552a1a60b844562e82842c64be5286095c1d49d2f94b19119309fdea1db1b778711f441cfa529842b9268570bec1f6712a4ae3ecfe0c77d9ac7f3e877c5441dc23fc147487ab84be7ca15da08bc643a82ba15eae19897c20af53f8853d490c15c3074e88bc6404162f1b2ba750a0754ec14ed5c8f50d63ac14fae10f57daa54a83076955f24351d3d4ed9a83c954748275d2834c9237d9d4f53fa321f55200a3319f9d5f7352a62a20c4353a7f3e4a910d4e87a9f47aa74fe54a6606dd049b05c208f9265f86a143ca0a7d7694a07f3a8a51d622fb11943bb411129a1c3f9f4937dc55ba22a511ba3c9fc4244561a7d2f8dd3f87d3ba4d5ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x80001820010202000000000000000000, 0x30a81d2682080000000000000000000) :=
  check 8 7 14 0x86b4cfb2460ad33c5da60a13fab48d7dc544e88abb4fe1fdf20a52b67e61778990e17dbd477a949d3c83ddda7d9941953a3e9fc4c907264fe7bbe5ba3b49f9f499107568dd8298412386bb4fa22eef56c55a6771da20ef50873eb4ca17c91a2748d60876c34d36ea040fe857a8455f62054e7bbd51a6983d6527103f8ef2938c544ad02a70122fb868fb7c9eb2d3ba6453a34a56eaa42164652890a949d215c260819e4639bb41e47128a9c7d4684550746c1542041cfae182a743ea940793295c871dce222a773ebb5a6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x80001820010200080000000000000000, 0x30a81d2682082000000000000000000) :=
  check 8 8 17 0x23681c74fb07d8f81fcfa7da34a156c54f507cb75da3e5a606ecb4e30d3bdf6136ed038c0e7eef3a56a3e42660a30427636e95a814b355ac6dbb0311386b4c7d8dd7c83b62f0d69a36294246c17aad45ab76064f2b8dd16a46d034d96c26e068334dee77042a84fb768e93b41db1f8c9f6ef20a9b1da7bb4d4a07d4eb4c0fa81c35ee11d869c47d3bdeab56081a6ed898737cbdc1ee711fd6a3ec0dba8108cbb51a0e2ed699421159dbb5f613ae10f93cbb40f2ed4688dbd5f6508ed6987dbd4ed8a8235eafb34df22b6465f0e14695ac1076b84ad3c879469a6a52b80c181a364705048ce2798c8989f32d45456a951aed099818ad22a91bb4c129632ef8f860c148320a23719769328d10d9d90d89b4deec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x80001820010200000000080000000000, 0x30a81d2682082080000000000000000) :=
  check 9 8 20 0x48d15304dd23c399091cc5f4291f191069b08cc8d6a017d324ecb646b50b591b75d205191ad505375da7d9fc89bdce108aa162e1da7f91b4c52841a94c1828c1182f5047a754a8691760ba56a1ee8323c1e4fe4da65bb0303cbd50a419133f91769856bb432a65baf91177aa3669847a34d31237a8f55ac0d4a10386ad447ba4868714e936f560882bb48d852c656a74c0dba0d34294aed0a57dbd47bb75f28114a3a40be0bf1b4cc8d062054ef5469a608d8da0408dbd4ee65418fe99295ba2570d2561069986b74454a5909ee9587bc352b94a0608d96d2c1068d96a471b8b92d25a8dc8cf7253071293fb7532f508f95847cadea0831fe1b2d40e4652841a65bae95aaa469942086b864669882b84f583a069d41832bb44eddafb2843c883bed3a3ed5a13c146428dbec20e468ac15da712465283d636ed1da4860e91a750650b84a909d708f94541962a0be798c9c43bab4a576b4d0a204384e2ed1f2a72946984566b1b236d37681e65b3b7d87a8797d97cf9539ac2d9075095a1177acb5f6730ed7c850c1c6510a309f6f52a4be39a0d1ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x80001820010200000000000000000000, 0x30a81d2682082080000080000000000) :=
  check 8 8 13 0xf53fa344790d23286c54eab51da1eeed7c89d2341ee6729c8f869deb560820e1a14f0d39bdc5ac0dba8102f83f87099cbf3f53c8d1a3e51511af50f74093b2531b09599e6ef746a9c0faa7328539947b8a78da35ea996e84adef0d041c467ee909996bd44b5d20714ccfdea3a54f2307f418949a5eb150834081c4be7f4cb756aa910a275424c882882cb515768ed7b815b232f9f4815399c6b468275c2385db1b123768769c55a8399da603d4ed38c6d3a6b11934ddb1f107829ea11582a34454cad37691527ea3bb5098d89d9197d06c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x80001828010800000000000000000000, 0x30a81d2682200000000000000000000) :=
  check 7 7 14 0x14b1949a06f50fe2069f24d0a10d709d27b1ea1ce1ac14552a081b850af52554a11b76a14126e17aa94f30503fa2a7b214a19cddafb0fe10ae152a842a4b60e15282154ae1829bc195c26b898384f5528fa6f0f552a2a14b4b0a5709be1e1eaa5829ac14b19434ca5688b9d319415ea7b81836c3515042ba47b9194a7bc1491a2a032a44a536ce48545632ed0a59681c6333b4165e74bd5268d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x88001820010800000000000000000000, 0x30a81da682200000000000000000000) :=
  check 7 7 14 0x1fddaa12b40e69132b740b639a1c7b6e94a5a81ed3646b74a507b6ea860b0321e4456a126f56088ca3b2b6e839b74a57c8a12d46e982434f5284dd3dc14374e64da1e0681086cad6a20a41412e532b21dba7f3991a4d84341861add4db052621c43899869f2dd2844790d3758252c1606951ea0912883fcac07d95be52a2372b40dea6f4c9cc0bb29409194ace6936e96aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x80001820010800000000000000000000, 0xb0a81da682200000000000000000000) :=
  check 9 8 16 0x3d4df2306d389369509b0f53eb7646a90f54ac861ea6f44d5203cbb4f582943234f9fc25a7dbb4136b53edeac14544a4fedd4a88abd494a2edd549cc0e6913281ea6b46c8c1d28d7a88d6ea4c4da267f0b5415ba734086eb04851ea2d45a9ed3646886a14c17099c5a8376569f8f4853d8386732b379fc11b0d415c3131c20e18b9bd82931c22d4f51c3153d8da4e5f226c1765699415176e9cd2a3e40de5b91874a3526f50e939ad422e7d2d845caf433987aa042668695a2e7349b75530f0a54684aa64fe0e6950953fa655220a850fe8d2d426b178ca0add0919551a60882c8d176e96a951820fa7f6ea7c7c89fc5dbaa90c182a320de8bcd41328bcd6623060a95039c5cde2daa5ba021d2b316e926471b7a81fd0254bd44648d268950da3da34fe0da8d5290f60c144d8a52349b82894c352a7a952b50294df3543843a6e1a8b84694a872d63227c8f12ac182b75d20a13dc140992a9ed1a509fc913042147f82a7c7aaa5c303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x80001a20010080000000000000000000, 0x30a81d2682a00000000000000000000) :=
  check 9 8 17 0x12a99095296729122e4caa4255320835292b318bc0c14a918b83f9d4958683a9fc91296220949dcad8b9e41d4954366e7f11741aa62afb03dc75424a8850f21ed0a498609c4952841f5363d9d4ff155693a3ec4a612950fb45e2a0f28525582ad86bbc0799ec5d424a9170a59ea560a5683ebec414ee4da541d4fe4a90942817e128525582ad86b844650a4884295cee1ba9512a4e90a919dca12d84892a8a90b4703e95a5f254a1a5856c56871f3d89512a529ba9d1e40fa5747d423c8ee8ca150611536b1c8508ccb4dd4e90b3918e1e4c78ad0d260be85212951f426d270d0fb4ac544aa943cb760a294951156e9420f67f2752a491318a87f1e4fa1fd2a71050c2cbe5283ca84772d81dc8e9507984a84f6854381ec4f662f984a84136379072d414a10da613f83da850a952b4dd4c89515a42c650d07b569214a850cd50b3110b8681b67e3ccc5422852a3ec542452a50a3256a95c2ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x80001820010080000000000000000000, 0x30a83d2682a00000000000000000000) :=
  check 8 10 14 0x8a9da0faf526aed8283ebb5423cc8c20ee18287d1353abedea06936cd43bcf2e1265da8304ec5dea1c3175282766a750f2c12944a86d6094a09d8bc8d06e907d0853ea754a2750d60b860a0a574c145b474ad0fa4555a7f5081d4fe7d2a4246953fa64609152571d3e811e798cb049d2a62e1f30b0ff1d45d32f5117265221333f414fe0e3176083fc15194eba5bb030b93f885183037a8850fa7f03fa54859194a9376860a544aa9422a959d84a9b54a9370842c64304e2f50b952a0ee13c80993fa168b94cdf237d83b4f2f51ea3d4850f2e121dda84a7410b198b9323f84eaa41f6768bc8454c5445d0a13a710ea8554c6deafb1094e89d0fa3c9fc4253b19769ea4642e4958dc1cf540dc30541896836c1c498faa582b8542c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x80001a20010020000000000000000000, 0x30a81d2682a80000000000000000000) :=
  check 8 8 15 0x10f0713fc743f89baa63a0fe6d8891d8181fe6335094984fe9587a640a1a661edd7c88cad4988b58ca3add5492f0c20839498494a0a4a50e4f9d8dd1ba8354ad4778687f0ea6f21c9f8b586a0a23f1d27f0d6085ac65ba7c92c8887586843492c12963e6e9ee06f70c13e89d20e4ea7a958295a40c48e0e0949fe46ad07f3790ec132a561ae103dcc49a13b21232dd02d6466f19921456769507990a2a7786826613312461e62b0d7cbb43e9235693a233115a8609f48489b8fa7f3aab48c836a547d2850eb58a8979940de9560ab423a71444288eb03424da1c425e7136a1e2a032a566a874ed82b5869230ad3c879338ff3b057388289fe462b54b1b4251506506736ad47f38a1c2b4ca5a8b54aa65daef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x280001820010020000000000000000000, 0x30a83d2682a80000000000000000000) :=
  check 9 9 16 0x54a940cea560a34285de4a9c2ad0814795252b745084f646ef8a83a6469d8284e60a88cac4ae0ae96e87aa440f2ad305ea74c3c3a54b05081439113a4eadd286827d0ad03c9fe7e60bd61e508951eac18281d4967f3043cc14434f57b83293d2206d288f53c9064b3f8e677041984fe95123475f2869eaa96ea647488a9fd5a4a8233234eb84e982c2420a758c84fc96491d50b1064fc9e3f9ec03b93cf74b4149544492c18680f32b476630d6e85b48c6f2461334148e628283d96652490a5828e26087b374c14cc3c0e29d1fcf621dba15c6ea65829508eb753294aa5ea44448e1f0d0ea7b0836ea328708727a94a38fe2527d021a94b29d7a88c820dee433da473f07d94a6ac18689ac6c16c7f3ac644ad239fc35ba770f620d0e43486b04f594a544651e528eaa97483cb046d10b36847e9691c34e92549250a1c3b8419dcea4784ab046d4396c3783c9b50e1b5424340873f38c54509d26d3a9fddeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x80001820010020000000000000000000, 0x2030a83d2682a80000000000000000000) :=
  check 9 8 15 0x7a860bd56b2113a1bd82182f520e60cad6a0b5a995dba7304cba5ba27f3b1ba374fe9925a6eba56a70aa47a85299dda0da870da7f5a841a44a91153a89543ad4152991d56a5083b6968aad4a12b8990ed28a0cc13790e7f91bbc3d426552dd9592d0953da65097c8950997aa160ff0d748571ba7abe6864f0e98d91908d4cbd4e9a19dd062167d1c21eae1859526f15c1f2dd3e8415ea955a870c2c774199c3e5ba3d40da4f7cb74954ca123a44c825cadd2955a84a895709d2571c2749bc2649204abe53254b749d2b9dd067f9184ac241f3433b86e9097ca44952a6567304cbd4fa183290993ba0d2a568f90f57c9520e329182613d52a996e9fd270f12a132dd7c80c30f6ebe4f60a95291b6ecec46e166f1ec16b3b438ff3f037a94dd54a1a7c9190a95ac34f91f343859dd06256ed21e8281e4e2996e899859dc2855a10e7f0653ba65ba52be44c90d828f9094a66570f03fca5330d6ea5401dc873532887be50d4ab753252aa526f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x80001828010002000000000000000000, 0x30a81d2682aa0000000000000000000) :=
  check 8 7 15 0x45d06469a68483051a43dc31742421e8d8bb4d2b0d0a17c83eb4ca1011b3137a55a6508fae18aa94232a595a1a227392144751ac17481c4f6839826f1f445e1a485828a886c860e2470f89a54284839f67260a124c90a9d12d4684ece4853ea323044293ab9464a18ba95c30514a4152a115489ec4aa951a48470a94858f92951546a0a0e72d485c30f3e88301ce0e7996c14308a53050a5487d0fa4ea3483a19d30f8bbd4033cd67e91996724550a052c1e728acb48ac5c86b840389b6773f41c5ca9515969ef19469234544b60e4350746646370466434b1c28541e467909d5ca2a7a88aae490bd5c28c90aa58281dc25b15209ec6d234a598a549090b11590ced2f1151e64284c8cca0954550530c8cef0d03d32a0a3dd0a52c65a6ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x80001a20010002000000000000000000, 0x30a81da682aa0000000000000000000) :=
  check 8 8 16 0x871fcca42bb4102dd7d84561a6e99486a05daf91da2161a3e4708e18395b0d24221a7d9962aed3fa546e8851f5da0dedd21a8abb4374fe9938494a05f20e6309b486a144fc70c55da82a0e1822b5f683b84f71233295aed86883c2421efb94b75150614ca2aed7c9fd2a0e146a55523b0839bd2a25441c555203899506a9041aa54b0f7c88ad0c3ca044ea55da043c34ad6093a95011aa533c552aa970c5c858485f7051152a64609554a0f3f7dc35c24340c295247074c82470754cb62ef903292b3f8689fc45177c82a6528b854ca5177ca233f87a0a0f2252791fc879fc344c49c82acfe0f2938aa62afb6e84a8256428a9861b2327e1cd3a4c4f317769dc4a94a246ad254255da9d9c90d5492f22eed2b6120651ddda8713152c5c10aa514a4287f4a8eeed438798bc8c3b4ad3f852aa4798bbee2aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x80001820010002000000000000000000, 0x30a83da682aa0000000000000000000) :=
  check 9 8 14 0x3060a9521a0ef0d70c244b552184469baa9254468a554c8c46847a15024a83890b3f27553437a846984852543751e5293aa9748869eaf910d37a54215ea86aa5c3170958688d11aa91ddea2a454a2ee18a89cb85f22641e51b170fb8684abd48cba62e9d09693a779483d5f69d8b8245f27acd4195ea9d4caa5ba731ba132dd7c9ea15ae111a305f70d374308614c8ad709eaf94a84cb74f55484aa64255f294a2a54bec11a952a61ae109950cfb4a952f59f81828d4ac14183054ab84f912a096be6623ea54a94cb7423d2a54bd6561830d1f61f6652352a1829582a2ae1123709d28284ea0d32f51f2106954147cbd532041cb52a7aa6439a2a548276970d0faf99ca23297db74ee7f21608798c643f87f308e62744ad32296739a9948cc14eedd76a12043995daa14341327385887ca489bb436a64fedd7c9050ed5081dcfa736ea748d1054681ccde4ccadbac10998683d9cd426088d8282b62685be4416827681f626570770ef132b9cc21f0b39985332b6e9fd2a0dd3a54b1d1ea02ea548e922659abe50d0254ff2d87a3af56ea6552f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x80001820010000000000000000000000, 0x30a81d2682aa2000000000000000000) :=
  check 9 10 17 0xe16094a6e96c3ecfe5aaa422a76c65de4a86ead47d03d62ea55a8f56e9bd5205aa562aef0995a877bd62a0bf3f6eaa4fe8308d6e837bec8d117265eab51f6dd6087ac5412af54ca2edd549cc1bc22eb57a92d8a9ecf903fbe686dd4a870c54f90f525b75523745489d4c89f8549cdba777d9ac7d84ccacb53746089fb75f61cd323756a772581cd327da54f67f898b508d1fcca20a86c5dc21ba7f0469adc3177aa5415c1f5ea5aa64e12784e8749eb1b3395e2ea941c3c4c8ed7c8a14085aca42d6567b4a95210f4ec34285053d899608879dcf56ea547c90f1bdbaa9398b50f50657c9fc9e2d51a9502bb74a51447c843dea8ea364b6ea649ea941bdc3d41526715233a34a1529bd098c88c8c18693ae111a70841c851d3e818295378cc7b8b846be446a54a930532f58789506f3ba949d0205d28d5293a21a8d4ab060a11ac12a42358220d521eac1236a937c5c3e42a63a779c9f44143063af58788d2367f4a8869f2731177ca544c63a8bbd552996e83060b191324a9530d10e296324cb74484e2465826e839c3d325288d4091721a21f0b45e6290a2a7b0439334398b7450616c14a89f96c7f1cc1331b3de62dd54bd48c87ac65823d84e9ed320594696d4a4d487cc4234aec121add4a88cb7552e902169543b04b652bbd6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x80101800250000000000000000000000, 0x30a81f2482000000000000000000000) :=
  check 9 7 15 0x25c9b1421f441a84978c93705025e333f36820e326d76bbc3bd3250825e233526e5a10b479fcef10648e161c53677a661a048ea27f82c344da94b2294133232468340e7aa12fc4c843c150d419de9b36b94394ef2e9361cc839fc9b4c8237033f9b42071b3f9072304ccace63950612b33c8d37072b86504fd0986b9646131156232b19626819fcf51da436463960f0b3d8032b96a30d91883b96267f40c1457ac36463960f0b09699d0641c7d06141a126791848d2f0d04199c99969b5ca46e069b43a543b53620c2064195cfe950ae2370328cfe295069b05d9690d4ae0e8f9d83e8369fc7d86a6cea1134a907479072d041c8d0796bd412a7f0de8391891bb60f0d4c89acb4a540c2273f1339fc1e5b110ed8c891cfe5af511396a3207572d143d52a1c46d4c87a97d472d09b979473503d6c26799bb6460bf20e5b1183c350ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x80101800210000000000000000000000, 0x30a81f24c2000000000000000000000) :=
  check 9 8 17 0x63c64a514ab923c3b4da3954a9b1ea4244d44294aef0a951b1e373b08dbd4fa877689b0a92567e4658eed08dc8d523d8a963bd454a961e72903084c8dca8194a3e9da36876876c1d2a570254ceed91a4d8e7f1da12b071b5ca1b4a581a6e0a8304090b25a9b43c352a182855687798ead414f51233f93685856c8e06e53789b2464d50f0d043c34eaad24648cea4a95ae584820cad42c9ee502fab4fec73bd32026e468786a541067f4a95a2b632c73bdda9703ea060a0fef503dc266a85a0aed40d2a29519052c6e32ed7783ec142367d3fa32f5638ad08336841c8c5292e369bceb1d41448e0a1c491c2cef1133f8f6779364cd266d31e3a56a640a34b840c2c6526e46839d63a48d5b0972a8421a834c91e41cfa0978c952856389b042a0d324ae0ea910a247194992ec77683061703568305273308e9b66684a6c4daa5cabf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x80041801210000000000000000000000, 0x31a81f2482000000000000000000000) :=
  check 7 7 13 0xe14c8a37d90540a340fe4994d077d83ee63373bc378e17d9c51a9b00ce87386666d4d926bf13610b3865a8f7d8855fbd44150d91882c3532043c34f54dccd7e4b82172d3297e8f1fc2fe26970653f9de2fd365708f0e30726cbf46a4df695086c5c952929791806d999c52647cd40f98b9c5264692ee15f8f5047c4ca377a1686ca428ddf170246654d92e713f894c351a42b85f6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x880041a00210000000000000000000000, 0x31a81f3482000000000000000000000) :=
  check 8 8 14 0xad4d90620afb12a9949891a6c8305cd1cfe7b1234a89b254b53892d2349b20d328727d9c12b312e44aa150e0b943cb50d3e4414878aa15f63d843a6c8ea849507f4a94a7b5a95a46d2107cc865a46a1c1133fcb64220c899b63aa101c4d27f90ab5333f11d485425c82e4e2a1265060952e636242a12e456a56267f2fcf648c4353d919fc2673138afd2624c4692d5a8f91f236a64b51ee7a10a6186a54bf14a4aae50f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x880041800211000000000000000000000, 0x31a83f3482000000000000000000000) :=
  check 7 7 11 0x21e1a7aa0c0f586a64be26439c5cfe1c40d29996a54a507ca0dea2652a8d43bec3d51e26671246f54189b23c834a89cbb491c741c662f510d889da9543ad412a854183b66627c5d1e086bb4cf2345d0ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x880041800210000000000000000000000, 0x31a83f3483000000000000000000000) :=
  check 9 8 17 0x126993b424d329708ba548f28ce6b504ae2ea125c23aa13b656b596c4c31cae10d388714cad4974a97209ec865a0dac78ea644165a8ead50909995a2eed50c8c2553228c36a1b2b9089cc3496a0c1da712e4aea304a9726595a4e2e16a991c41332196a84b91314a972ed1261db310be8516a994a92d5cc3646fb12396a2a2fd8e20a732467129420d32871174992e45c88ad50f3109348e5a8abd52a44c424a5498f607aa55332d424e72b20c38891a55eb17071498e65f8fe41b1d423b438a4ca344c8abec3d82667296be4e61f6a549a540f697918399c546c75684c5f65f92e95a3c0f6711646d43a0c398519c4835a849c5df6f52661c4977d89c9ec3ece67121dda25c0e30d91a26419ed6a12d82a1212d919ee1a734ca5422f313884cd553103892a73919ee121db2345cfb82896c5deaa1a8a341d49923cae132b54385a9d45f90d5a898a349e7aa1c20d0e1068727a64ad4ae460ff233ec3ed328288d4a97f2b4988dcfc3a85096a752648d388990a5279fd065716a3ed2e13212e715a93dea3b55a8751a6c12d438418834393d332301065cd24ad91cb52f43bec475ea4861ab5b381da735080eaa14a9fe46991234aa26b513b76876a8425642fb4ca6693958508509cd33231ec3b49991a5c4b93350a4d8f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x10080041800210000000000000000000000, 0x8031a81f3482000000000000000000000) :=
  check 6 8 11 0x612d45aaa4ef26c0994a9b56a26da6152bf3bc3db4e620959c4bf899de85ad52f0d1134c8971179d9097c9034ba357e1273309784ca449c5c4ba65a6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x200080041800210000000000000000000000, 0x108031a81f3482000000000000000000000) :=
  check 9 9 15 0x1bd0a1c53283054a15064d820cbea3264a59682950a51a0c8f46bec1c29b23d46034a95468323d52b503ed1a8554afc1b5a65487d90911743cc5a6657683be62b510e22f3d7791afb2fd1e3ec8309b3689e9b50ed31eb234ca5489870cc6463bce17d8711da386128e92da60e12fb1c468ef384708e17d94cda7a9bd0611d699fc708957a8f541937234c88e9d41063993d1a42870bb4bf15478479d4852568d0ea4c51a42b84ef0b53f83d4eb2d3b5c2429de5f518919a67f13176a549e846a05da5aa8c1cd1a4a8e1828811dae142c7f5a8735fa3c1de8323ad39fa64f6a10d34a845da637c741f66f36a0d42216779c2751de954783fa0c42a843ee5a76b84ef51ae47686f0e3172543da65ea14a3851e4d9bc99045cfe4dcd66323508509fc8f028537211de4aa94fe254ef4795c2349b264fe479bc518519c49b22a918e68d9a84c9b40dab937a95c2877d810f153851a8f5f8164f68d03dc26528ba541de4f254f699070a6470a94fe46a6da6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x80000080041800210000000000000000000000, 0x2108031a81f3482000000000000000000000) :=
  check 8 7 13 0x97042d0e47995f68281c646875a80cb139ea1da6950957c81c24b1ecdb1306d3db4d2e21677cac34cf69531d26a10fb25e628a82d63a751daef0899d65a76b841958e3b62a257233edf23da35421f6751f6ef08f21df6e15ca8c0dabf49884be52e0fb89be46f469092128d4c843beca11f691cac04c9cd1a8791942c78585292efb7784ce468d07b86909265f20ca6d1cca37d97e871137d9428f0872f810e6d7cbeced899093ed469770876c55093ed0d2643bcde265da212852f844e7e5f9ec9350a5da6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0x80041800210000000000000000000000, 0x802108031a81f3482000000000000000000000) :=
  check 9 8 17 0xcaa947bec23e2a4ba349b12e3d89747936b527a20a4d5a8195f71504c954e6328e2f91ed1aa107b8b8409fd4ab91138a8999bc98bb470a65f210b15044e46e17ca1a9909985bb52e28c42d0e4c61a6d0851fc9243c5408687529322940fe533be266d4991e6f08f21e2a18e4ac554a8d25c2148f2884ac2c1c616215c3134b8146c742c4c1b50e9889a9b5c27109921e169532845dc27122e4ca5431e6a4c87f70a631346be5f61733b03d9c52e485327f07f1c62a2769786a3412e7b26ce20de3da4c7f0c297469643b4fe469321fc8b9de67235261219d932ed3da55a60551f66d1f61ee2ee1254e21eda693069c55da9723c0b2518a9f2255264b90e8d5f90b0fb89a651722f3108b9fc9b36a946390b3bca224c8f7d88d03db4e62711f6ef2962f1513608d96b862e22f2301ce5ae138c7d134c870a62712164d5c3137dbe542ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x880401800210000000000000000000000, 0x31e81f2482000000000000000000000) :=
  check 9 8 18 0x23aa132a34a502fe671508325c42546b5388fe4da1d0586884a84b9038a152682841c15152470950905295728d4662e8104cbedf21325cc8c24d32fb8ba26173238480e705918a541c5e36049cae5b234540874ccb6467da26246671b4a549c5c0933fd2e2e8991b8288d9250e27220a493995425cceb54783d9cc1b62e86a1ce20f67f0919ee2e7ca1c5aa0d3351469234cc438bf4c95a99be42fe462130d49cad364cc1c407b27afc8da584697e4f7aa665af90f596cae16950999684ccb5ea8681467d8a94b3f45e32026506877dbd4264ae7d10e3d532954688f028e1b17264e225b177aa0c7a8f586a5423e327a83ee5af54662e0cf3386a1d6a07196c5c20d329b26689a3c91a2e875faa40994aa341330b1fcbe979181acfa48cce8d25d461cc0f582a548d42932831521947146838a355a5ca8cae25c519060e6952fc832e6468d237190e70b3d8389054a891a0a7b5ca3410a7191a0c0f6a51c5729704b676478581234ccaf17849c41f838cae2e3d60a7b46afd26c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x200080401800210000000000000000000000, 0x8031e81f2482000000000000000000000) :=
  check 8 8 16 0x5094afb00da877d9940c28798ad4e21b41ece689a841ec73989eab514a833f8ad4d813cca0873295b313da65a626c1eafb98a66561f68f05a9426d399fc8307aa627b3987aa65068d1321fc7d8fb4ca1e6256b4e2e950997d870ab44aad49904acc53256bec2327db84b24aa3e261428509542a2afb264989174a9c21c25f4794a4cad5065184c4fea10f69522e52ab49b0ce254a11429b36a65a6ef0995a820d1e519c469851c8c2d5473f38a1e32106b51f49510b19233151214650611734a0c7d51a95eaa91170954c846bec46c655a87918465ea4aaa47b054a1d2a99418b902b4e26543bec54848d0e7156a340a92fc650a038c651a5117d0e4143d51a4090b193da0d46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x80401800210000000000000000000000, 0x2008031e81f2482000000000000000000000) :=
  check 8 9 14 0x20e471712b9f88d7cc343bcfab902fc656a14a833eaa4119438f665468fb07146819e2b2341c64fa0e1419f572c708ac6526232970678bc55a6086528498f70b5fa1e4b845cce931ec99699941cd0f2a8b9869a6067498f7178aa352a3ec7b10e7791aa3052c56462657e6763ab405aa5d0e712350586848d0eb5549de07b8c8ce43a343852eb963852c8489b851521e126850ca7b698859369707149afc1ece68d43a54518bf17e07184c351b2310f39c2c28e471943b1d5a2fc34d3644dde49a847d08f5aaa411a82c8c7b2fcfa21e65246973bd5ac7065438154e23edde654982fcce69a1c43a628d284da24c1f61a6392650c8c126c78591abf06543b4cf612d8589321d7e779361ec4266289a1da665089a1e5514991a5b093986721e89a1da68d073479a6a17ca55332f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x84001800210000000000000000000000, 0x35e81f2482000000000000000000000) :=
  check 9 8 18 0xa3051ab4fb1921677825b357d9fd0b132ef2b4be0e68f10b5f9060494199c919cd1a9910685ad4f640d4a9509941896a55f623a8310677a8d6a1068d2547d4741bd060ca83469365a85aa1c832fa64232839fa8e4612d3891d429f442a362a2d41bd1a8316a13c20669214aeb53ed063ea8d4aa91058181c2a95f9f715418f620687569170279ee3283284152878a8befb51b1c1fc9b081cccc2970878b8339f4734da16bf4ab044192618273182937d8b50ff1711e0155327f96cac11e2f233d9cd3313246cf652a0c3da4d1a2fc256b596c8c831f652982934d8fb10621c17d33234a5f65acb53308309721e46fb4ce5af90504b53da34fb96cae163ec215f68324c4181c57f3349849afd053e8c2085418735195df68d0935f9f70b63841a8c106f996a36991f223cfa5292328c47932834687f1070d23526fb1334d9290858d848a66471741917439f6bf045d071b51a4610d38cb6520e30d2347d08ba0d46486471d43ad55307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x80001800210000000000000000000000, 0x75e81f2482000000000000000000000) :=
  check 8 7 16 0x5cc444263269ab41f622b503da84b90d35cc450a3ed461027d25582254a10a13aa0c970a12a6364aa3c2272f46ceaa35a826d26674bca3142468ea46d8e0a33aa525906d948eaa13ea13190ea1d51e4b84a6367f2728da3e2651889ce526fb03e99c7f4d89999d260ea6f4b83ea6c7da5c88a4cda236fb1ed2ad356c544253244d82212671f51769831d1b030fe4a4754b8797ca2a84823e2651ca582fb0fb3f92925419d372f8a87dca419c1c62a6f24e667dcbd114b83da540f7294aa5c03e9be66659d92a9b60b4d5a22644d472f04a9327f26cda2552f115ac348b850a640f67d8ca1aa32e58e608a12327d08d3ea8cc1046a8c1f546b92858e60c154a2849902fa8c6d8c942ef2a56a096a5d324b5f7351097dbbc7d881a4c9b36b055ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x80005a01010000000000000000000000, 0x30a81f2682000000000000000000000) :=
  check 7 10 13 0x5b209ed2b150ee0144ee6594c5443ceeb54d897cc498ca52a82c34a084dad6328e84da1c2fe3f05818930ee9b27c185261bd369512a7d17e5181dd0343c7421cee13c614aca536b586bdc3d83b9ae2a4555a22a1f7154a9ed3e2231b05b1ed0f151157dab5460813e86d5ac6c4d637110811e48d948b581a230d077204126668d9bc998a494636fb948204fa4ad04195354a8f2b543c5536ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x80001a01010000000000000000000000, 0x30ac1f2682000000000000000000000) :=
  check 9 8 16 0x9f5ac642327584ab427537052541957e23432a6c932155a09b94cc426cce499bd2a10b3909d5190a26d2b3b0954d946873e89f04bcf74b40e52958482557e9f222a30e2087309c5113ba6e21d3e252610fa3393f2f40d2a9b5ac3446d3609b11b51a950f193e8fb0be2147da5cea9f01d53efb4ba8c1e41fdf6951de529b5687d93b5690e4e9ec10a4aab4f69f0f61172f9f67b5696aa307c9f4fb32846ccc4ee429aa128883bc24919499427e531556806f184968d08d25e46994c237a1e666711a7d4a88706743a548d207115aa6e1aef028cfaa5096afd3e3ead6320936393626d6b154a95a26c415f6214fa9d03ee0e1bd365f994853b88b82fc2632854fab47d815a6199a124b3ed2608d949846509799a12674d9210879ac240e69b25e42fb3d8c708499cca2125f5687b5fa5c185055fa7c9988d3e91587836a1c7b06f94835d24c28aa35f29b9787d884ca46735a5c4cd8e85a4c24df610f4b10e46a5e668aa1212f3309799ca5f29b83a561ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x80001a00810000000000000000000000, 0x30a81f3682000000000000000000000) :=
  check 9 7 16 0x46c542752a11afb1093693a2863b31438872748aa3aa14fb9413eb57b8b509f8b89ca7d6a4bb75ca266e52d50b110f6093849748aa127da1431e3690a1b0503887b8b90f154aad5c21175ca74a12548ba4c9712e45d265cbec13b217d96a19c4f50888ad5ba9b0954188ba4df635a143c849b1e2e246c712717254638854a8e250b84878483b13c9745cc77d83389e39a543852a284dd3890e9b5a9edcb0708984298f1b83c15c212e12e7b4fa84638a94d8c73d9f2957683da7c1531d4466e0f717838194da54cbe1e81be4f76ea643b8ed394f23b41d52afb3987505976a5423f3b769f61db1f50b947d834ce5da4c8eac73d838470bec7998a468525c3a88ab94ed3850a3b5150a184b950d21a42df64c84ac2c963b1cd2e2644cbb4fb2761da9745c6d4a90ae5639ed3e1433ba5c9108ab953e4a890b950d255c24cd544349f255ee708979ac7b0f69dc344e92efb72ca526ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x80001a08010200000000000000000000, 0x30a81f3e82000000000000000000000) :=
  check 8 9 15 0x19410e23b393d995da83a7482813e2e65415da45d1d1ee872451a276ed0e5769f7310eef94e83db96220f71701acbf3f3da66fb83c342473946d077084e48582b84ef5287b97c9d9df2313ba484ece28727c3597e7f151265250a77a36a576876cec1962e2349321e771508ba2b3376be41ee461273b8a86b276ed7ccbc1ed3b07869f40f94ccec20e2f95e6241e1205741c1d331b05f41889be446c542362b1b43bedcaa11f63d842cbc3da360f6851c4fb05709ee1f4214fa46507126429f60ae13ecf752814a8524e726b1ec8dc2421d4a10543c6d3a8684e9ee0efb72ae4424f60ea25e127b779f60be6b1ec8dc24244ee09738cec771acf64fbedca11598a1a7d9ac0768d3387122a869ee5f484f73b05f3587108ccfca53584fa1a365f3d93f173bddaad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x80001a08010000000000000000000000, 0x30a81f3e82200000000000000000000) :=
  check 8 8 15 0x12198a54a107b7294a85c448593308599a2e84a561a09ca747d3dc860a085a5a54133414252a0419be2f4b5c9ec08586a2b33708954cc2dcb071261f6b98887b0993dc142152a0e27b84c342e50a2465c9ee1241421a753dc85f61270b4cb960e42447e127d9d53b1158582884a8e3498a9333b3d8d60f69997bb4226a10be6f8590b17cd62132921621652ce5da4c80830d94a43397d939028c85159cbb41a4e29923cecf6e556a5c107198280a7178e9f6a1415ca1527d20a9576841a840738fc14e53da5532888990978fb94ed08ac5dcafb13222b17769f60714aca41fdf64453243443672fb2652b3b0953b63e5f729ed5a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x80001a00110000000000000000000000, 0x30a81fbe82000000000000000000000) :=
  check 8 9 15 0x21af71f63edbaef11507b4ab861a12a1c487849ec1ece270a0a42bedcb070709bdca7d83fbec7db9485872c2cde849dd2610790b94ef02530d486733f7284e61ae577bed093dab41157db74e186842ce41027d8aa941d61a1f6978a822b1f2f8ea7b3bab4498489d43d87f8da1cfa43408132ca52629f1b2369c9947d43c55f6dd7780be579c9ac7b21a10d38a1e2a1ec45e7a43c6d0a236771263d8f31756c244e90610a7f25c4bab4f611b6ea1a1c60e752141967242a750e08a9d4a54394c4e89cc55136e9944383acb445d269d8288ba761a4b83ab750d8ac1c1ba9d25cfead2c88a9d423729828439d62add40bedcaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x80001a00010200000000000000000000, 0x30a81fbf82000000000000000000000) :=
  check 8 9 15 0x43bbcf707ba7cf677a0e71021d3a650ee7b988fb1020f68738bb62a0e51ee633b3ee22098c7434c7e967b83c343d87bc4d0e4450214b112730d4f846cfb38a1c9954888bec43c6dde23e7b038aa50f1b0949c6730d098996768dc45cadd08aa0e4211b41c55de7b889bdcfb86838a1c444877dc344f8fb1531b43bbdba7d04cdf6dd3dc919338da22ef3b89fa0c82843d2d331d5070711d4c841e3a99389230654c93ceedd7283b470c1c47532dd294ae8311541e1a3bcfa528252e58ea1a434ae769ee711f5ba8754a6c0beed1021da5f43c541028726e2add7781066e9de0e4f0652647127a1c0e3314e84d9fc4e9ec3da0441826c9e6543cc44c90edd8ece5caa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x80001a00010000000000000000000000, 0x30a81fbf82200000000000000000000) :=
  check 8 9 16 0x839fc351981bdc1c4873c9291313892d6e8ff3b86a3ee504ce52773893d709520ea2ca0c3848741a841a642275c22364943a5446d0edd1c22751d5082a67e8712d9fa47054461a00f553394b63a88a1dba7172c1c42505438309fc67109989bc414c281952878d81b5ca76c6cf620ae58380c26d76bbc8ea4620e0ee55080da54c6dde21c0a9438ff399f8f3074ddca81c740fe3390336c6dde0e67f40c8ec1cef72c45ba9901de3a3ec55de0e145e2a82a541ec3692ae19a81cc7615c7f2d8f7318ba85da00ea539dcfd070d02433b419861a7d10b41b948b90b419360ee4da0dcadd20a1ec52bbcfa858887703b90c7f1ce369b1f604dcbe12ed989ec728988399c5371b3687db94e11214d8a64a8394e2538dbb4f6a1077a6ce58e839bec42e3ee50e61cdca77a069b88b75329f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0xa0001808010200000000000000000000, 0x30a83f2682000000000000000000000) :=
  check 8 8 16 0x96ca5f31545d5b430818a81ce2e8aa0cad097969ed1a4b5530707b4565208335a748727c8538883a0c8721407d8393cea2f82fcfd4e7b4551a05f4fa0c8d54c6c21e368388da14ad3c845506871073ca7c8d91b419054f90e85041c823d4f683278ee21482a0d3e9d0971e49d2883dc6c8d9e49743ab4e21ea7b1c411b82c1c9e2742648528a442460e2f90ef52ba0c05f3dcd636a723646d4ead4683d5067d017cd67d41a7d52ed0734284eae4f53b50609d5ca0c974f883ae4ad29cf610ab907b20d3a8a90a76c6c1cd0a1ec7ca849743ab66a1ec2f898c5d232bc1c262852b8ea43bd4429297aa9c41ce61eb1b43a8422e4393ce60e64395e261ea7b53ab51ae50e51ca76c6cd6a387cab4e546d4e1098a886a7491850ab48d8ab967215a215cb214243e94208652d3d5b158dccd0eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x80001808010200000000000000000000, 0x230a83f2682000000000000000000000) :=
  check 9 8 15 0x82b84e90a1729821825774c5c08cb84e59cc151aa715a1c3158c80fa6574a351925ae1829ac07d32a360a0fb1508ca362b057095a7b8651ac74883a35429908292e8d3295aa772cec72891ab49310591a9d1a1c30511791a0ee550856ba40e32d53b952f2b0ad8a91560a1a08756a35d2424435de74ab5150ef8aa9414ee925cf652982f58c82332346850a34466469d70ce40439ecce4ea128d91ba4c182c0c7a93a14e85768839f5c21153ebd40692ba14e2115389f50e22a7d1ea8570bb4899ea0b94e821d033b3ebb4f73d6320be7d21489a0eb93d5c30541821d5aef0e13d87b53bd40f65b53832a45061f4835487b1151ee6a834390270bb40bf073583d54a8ad24b60be7b5381d2613295ca713576c547a83d49e7d0f53e919769ecd61daf5464ae70c1d07051ee15c1daef3dc76871ed5a1da4160e8c9cae902fbb632f74182a4be4b1058ca0c0e3058c871569ed4f234686708ab85073de0a1dc8aa1d5a0e28d096425c27791a831c284932877294456923079708fa77a0c9622ef53943951a7a95a3ec54274ad2b884cc5ca779ef234397d431b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0xa0001801010200000000000000000000, 0x30a83fa682000000000000000000000) :=
  check 8 7 14 0x4dc140f7154d96a82b744bb8407d3cd243855a717abe44d838ad61a4e87d26dba8105912f21568252f98aab61a08da06523ac55baef0fe7083ca953653870a3c4c8994d9de46ad61a04f3f88146cfc771053b8fe2051a5aa6ca71de276713d50513282c6d367b24dba2527f1e470a4447a340ca9b3f89dc55134b879539ec3852e46a4d5ae509d13af5434ef5a88abbdba0ef3ca3c930f98a8dd394fe8c8299fdde0451d6428c9c4a570a5d5a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x80001801010200000000000000000000, 0x230a83fa682000000000000000000000) :=
  check 9 8 18 0x3d410547ba50256a34096a7632713d53e5384d94ef5235ca2349d77ad41027da296a1f45396a87265ea74a220f681059204fa5a9d4123a094e7da4a1e2a1233b9940af4b47ad4ad081a5a9dcadd053ab52e0439d62a7d2d5ba2769711eb5375ca7c821dde4c9cadd046dde7d43ad43da5cee3bc72a0a0973fb94ef5ac3420a8f4694ee90875a92e08f99bbcfadd40c4c52856c5c1d284c151e8146872a34a509b3b8389c24d9df358494e72ab52e22a7aa1a3d44362aef40a1c13f1970919235d216e662042327ac6e9611ae93d47ab84b6712b89711b7a9d28691a8c96dee8f13a082a34e30d3a5ca047cd61a46925de9b0fa10f191ed02a75a8439f421d6a710868f73c8e2875a8fa1313296af54ca6c1f4ea2d61a828049c56825a954fa4154f1908ea1cfa53a0a9b7a90d415d28103896d6a9f0f58d857086c8cee990f2b52b53646b943d83b9f48f3a94e4f85ac7c3e8f640a9d0e0753d9dc9f4cbbdbb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x80801800010200000000000000000000, 0x30a83fb682000000000000000000000) :=
  check 8 8 14 0xe976c8c1ed5a52c0c48dca22a7d395daa10ad7689325e667287509d7487b8a94a7d0f6a78182da3c3d9d48a88a9fe3a47c74a05da0b6652b48153a1e36dd15a4ce2a90a2e4ce5e15b153763609d949c32b3d849b9421dba4b89756c340a4c6cfe751294989cb947943995ba5281fcca9325c13dba3f92e3ca1d5b152c84bc34284faed21a8880e27f43c6e2add4088dc64ad2662b62a88b740be7952a5d3efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x80001800010200000000000000000000, 0x38a83fb682000000000000000000000) :=
  check 9 8 16 0x8dc0c20aed374f29f0ad3760676845543170e981b7485408415ee9d05f7d88cc550620d3a5692eed1d24144e61a20e22083889d62a4bcd5f6dd4f8a71238ea5aa13b44e88dc7612539db0537441d153751e25ca73d86ea04ad4988ab741bb3982a129d2b4974fbec237234e87b07784a74a73b5422b52e6e81ba8727e36750dd479269d25c850ca4bab5f735729c40829f527033b6568d81e5daa5206dd215023b4275d276a0c1ec1f5d2a58286b6e92f030d629506438a54b89ac4483c342b66b156ebed3e102ed03da5d02a7082942e98487b53c0c1d44e8ea9f4182761276c8d426ec6c27c13c9f989c62a8484d50e53081528dd1272b4e827a429d214813282c9955b3f9c8972144b62a8bd0e0e15a9f13e9d075274ad2790b358dbedca7f01f54b05286064b890c6c4e8ed079528294ff1783c16368325c243054192d1853925d4a56883c143ca949776bed3e243072068da0c1e53aed07b829daa125ca714a3a87b090a760a86c1c972b49e20e8307983a743ca9497242ad4fbedcae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x280001801050020000000000000000000, 0x30a83f2682200000000000000000000) :=
  check 8 7 16 0x237230f5919dc8f2169184a8db0b2da1c7293106f3892b2904f94b9447bbd1186870cc438c750d7a8f526a13b294ac142566b0d74848d15474979f8434da0966d8ecc4f28711d12af5988958e63cb9622996e9241bb234391e10d7786d4694c3d491b949f1b6ae8704a9ba87218dd119859b4950e26e924134da9d15cde7b0795fa3c9e1ea7d0f53e88aa551b1b1ea279ee4141b6529527e36870dd4fa3cb611ae50de3da552f3b11d1eae1ad8872b8e93d48eb96160f67137446b94438de3da552f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x280001801010020000000000000000000, 0x30a83f26c2200000000000000000000) :=
  check 9 8 15 0x486831d10ead294eef507ac555a86b943d54a09153c344754ea507082c9ed4e6786a540cef53a6829d37c1452895033ab646ef8a8465de74cd4425d23861e958688a877c555a4cd24122989c33333c34e90279bd5a869d30f728e109584ba4994360a8d0ee23e763d44751b0513e40a3c1eb159d8e73337819e1a9502562b3ba08818ebd4fa1ca6d25481086d45192728eb94e93692b0511b2365b3ca1d4e02466f3991a37054740cf3588bbc1e65613991cde0a4461a2363ae5046cee6598a3af54cb7411a954161a26413f4137c14956e90513edd749f21054e9bc16c9a7d1cc41682952649f7a86711a86ca44aa1c4c52a20491255ba8e86d23410f23374cf3b999bdcabf010e8d33c352a3d54a569ba12b05374728810e187ab5ea6e9d3490817a9cb1d102052a1d2b3b3e4ce1ea8f879bb33379052b43a61a82a54f9848569e48112a39432a555a6e9ed4e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x80001801010020000000000000000000, 0x2030a83f2682200000000000000000000) :=
  check 8 10 14 0x1153ebbe463941de3330c8d6a07aa65ba3a4f55ab941ea9596a7ce71b25622af922ae54ae461eae525437446b94c32b49c3c909f216ae52427cc8cf6374729bcbf23d094993309386899ca5ba953e44c899ba5ba87894ba56ae5958398729b532dd02550e43998135321cadd2550e3f90e46b54fbdc1d2dd2761a0e1569d3230e946ad5ca21c14a87a5a661ec8721c8c1f329379cd2a2d52f0dd408384b2533784a879869eb2343ccdde970e13b814edd97cac8f3952614e7b1057ac8420a957a8f556a7c15a9f949ea15af570a0ae539827305265ba56b941056e9ea7b958ad4f820a7b6e95b43385ca7304e60a4cb74ad385ca0a315395df231ea4a9ca204951ba778ac3cfe15a10d32b749d40ccc8a88a9ec3dc8dca3d50d3750253121829294ce563b9cd2efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x80001800010020000000000000000000, 0x30a83f3682200000000000000000000) :=
  check 7 8 12 0x749ea6eaa44ad32265f21d28354c3c6e9ea3e6220ea911ba21a8348d6a9f11ea974bdc7b933838f711ea974a5c3d52a394f54784ac2860ae58395c1ee5a9f389112661e0e699c1d2efb1ea1197bd047bad5ba0b54bbdc0eab54cdcadd8881eb231eadd8dbdcf94c8524db230835aa5c23681043ad47d8caa49f6ea3dd303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x80001808010002000000000000000000, 0x30a83f2682220000000000000000000) :=
  check 7 8 14 0x254a14342e54a72c4412b2d7a923285ca017e7d96ca4e2f5042a361a22af55fb866612ae52fd321c452ae4951ca3854a9703ca161a12a9996a2abf76c1c8e8e14681e4e2f55f886cac70afcf54ab04435057b894c8c1179ea346e09994a752f050276333194bd5d20955fc345392b0507d8a846a561ae110f4a89d1094aa360ae904eafc95a1bd58303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x80001800010002000000000000000000, 0x30a83fa682220000000000000000000) :=
  check 9 9 14 0x2b5baef15a2940cf033d8dead3a5de971036e84b9edd2810a1375ee0e152c1c9d93b4e9c252ab4e94b80e3050f250a9533838296967f56a5df60fe4252ead23c07d529fe0a1fd17245ba4bba6069f1ee4cd0925252b852e13a868e14352a6f070c24e297056c2c719d8958bb7606099bd5c2729ba977d856a5c790a58292e05982bdcf56ec643c92ee110d729ea6e8814b8e6fb53b0460895b052a1ea7b0dac1254264f63053e851294f823e1b2b21a6ea7d828896dee0c183cccf70f615a7b4c9dc37456887cbdba25f2d7a9dd3207acbcee9941ddaf9086bd666768a1ab50770a7d2e1177a8e172b042743bc4c3850a95569cc173072b5da7089abb442d3287bd5f2212ad41c2b6528d0c189b84274e2235830f72872b8472b04394e2ad038c1cc17a88570ccd3e977d84bb94f911edd10b4884253b290dd479ace642c4adcb0910b3ba652ead0185024a96c11e7d2dc2dea263153d44150fa1c5c47a34977283965244e765b20a43486c14e547cac1bd5a4a9ba7ac2deec109746a160e7230389dd3246a5c72a0ac194882c640714fa14b62326b4ace6c147ba606bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x80001800010000000000000000000000, 0x30a83f2682222000000000000000000) :=
  check 7 9 14 0xe509d394434e58589fb9429a74e299a5e0e47a7c285ca76a327a87f0e2ed2a51907b4562e82bd53e142e512aed4c84c9fc8c9eca920a0ed42a32573889d0faed07527686e51217a81d642f54e850d0dca8512e1434372a64fe0969f4eaf504e945ea85265529f83a22c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x80011805000400000000000000000000, 0x30a81d2492000000000000000000000) :=
  check 8 7 16 0xdb037ad352d0cb5393207b53b1cba3684a9190f28aa4c8727d8e5db2c36c0cde4ec142554626c9527cc23e4ef5dbec8b9176389b8897620651a6c32d8e7789b819bc25536519137c9762069b232a3639de7d11f91c5e2a2ec4a849b1d0f28d9681977170a32ee36fb82a341f7054f829e327ac8453c151308cae5133ec2d8e22af907b3eb1c7cbec19cde12b153e8484f78c9ecf953a0b034d84558e4a9f49905cc643dbd4fa1f53282c0c1dc5927dde4a9f2fb5187d0f556be40638accc7da8d1396bbd7697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x84011a01000400000000000000000000, 0x30a81d6492000000000000000000000) :=
  check 8 8 15 0x9310fabaeca31214588b5dc0c45831c5546f908aa428b2f80c68b979ac45a1c46cf6a3a4b1c1ec8b819217c81f51640c854610b4596a7d93a5f05abde062066d206424d4fa3c968da1f546098a1d6a6d12136be43ca7e6e23257090ad4da45a0b03045cbe5a8abe4232f7414da9f0813e84295d163db1c9a9b04e5767d9462fc85161f645c84a34fab413d3647879519761f4bb7d8369214ca3c40a6c20b358ca428b8188f2b40da8f2b64281a2cfb4f92103ed1f2f87a2b2d0498f451926799084dcbca34850b969f5f221c6d1e4a3021e5ea38a84ec1d1540e428d9f58ecb2420f3034c890c0d164f91b11547c8fa088da3c938593f031360937ed062a8fb1cf930832d27071153e9e505518147333e95a4f8ad4bc85f695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x84011801000400000000000000000000, 0x30a83d6492000000000000000000000) :=
  check 9 8 15 0x9087d22afd53c0c455038583f663034552a22afd53a6c22cfa53aec818379f4fd0bb3ea6536484812554e3e498a552149b2c2ec4a89525a36cad8e5da4d961167709b4a99611e8b4f9b6061194d921659766d11722e6d08b4dc859653cb4f24ec14998a712131a2d9604e61f2d7c9ad3605065b2131a2d764a80ce9522d373309587a4c45c49a2ce546e42bb3794625414ee527c0facb29e82f996984484fa850cb29e424b5f22427d29dcabb3cbec5684aa2d233bc30895638874bddf334d8414c6a703eb1c568fa8b3f54e4fa4c127391f23dc543bcf7193e932a308c9462764349a08439215693b4126e4abe44ac3e6607d3799c4a9ecfd53a6e06266f90a372c8d191334d8a749882cb4ad15a9551c85f62167910531a9c4851651891c551f485ca7d1ca1f2fb3964246546ad5da5c8293313a3e9cb0353826a7c1bcfa12d369ca7d43bbc29cf2fb02c95c9f428f627cf24383bd0e7bc643dc84fa07d439b4774ec0d362744ea6c11703779f546b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x80011801100400000000000000000000, 0x70a81d6492000000000000000000000) :=
  check 9 7 18 0x977da2c3c8fa0f3218ca8c3c840e332108cb1d2640c7b51889c6489a3303232ef5da5c4863240c7b51ad441c15e9a21707408493cc6513459078b890c65132560625c42ca713242a0c1c0af4d9094f40c658ed33e85d822cfabb27cf245097699033bd76811968389740a551b150fb4a8f222c9f2568fc8409ecb6393e8892b47e42799691f0ea32c844ad1653b1c7727c07569a2ca72d6060d33290a8b11732b1c9f90c653a09cc0c21516c72ba040c749b2c9cb4cde45a551b051136384c4f225689b1d270304c58e933ca26cb206bb8792b8284a60ea3010e652b4f68b89aec24e2e22b3123e4c626ad45c0c8a84163e87d3c11b1544e6228e5282c1d1622b1f41e2ec769bf441482c0e9e8395a3f505031cae42fb5398e1faa70a789a0e974142b50a1e52e25e0afb49827df63d40c8990541cad7da5c0fb3925df68983ccb60ab55181bd1649cac2b5260fa8b24cf21172d82bec14e2a7e8379137e9f55a82a5d76e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x80011801000400000000000000000000, 0x70a81d6592000000000000000000000) :=
  check 8 9 15 0xf2a734d16b531e5a20681040d36cb206a7458ee26ca763a760a1215193c9713623546ef113518899dc26cef210bb29cae51a0606087486068da6c20626bb11b5a8f646a8dde26d030a322681aea340c34142e26d329d8f153ec640cf034d819d0ec70a38bc1da61370f3c813651d3642fb1213ea5c446628d7288d0790a79e58e93818c704cd050b3c8359851b034d81363da9c8b639e59731004bc2df22366f639868307948328469bc93195370312611533984974591b28c26d0e4998532c798b4dfa82a544a8956583e6268b5d896be42ee27034b8236931308d51a542563e9f0234de8b1ee6245d3189c0da61772f0853592b211ee06faac8cfb1f72d0d6917c8957ea341853621576043c2cb29b1debb44cfa2272d45889c0d4e10a510b2f97da5dcaad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x80041801200400000000000000000000, 0x30b81d2492000000000000000000000) :=
  check 9 9 16 0x29c40536e90937eae4475d2790c62527d1073fae4ad458264ce954987f12b29cad99a2ca3778485f26706d1f52a934d80f27d49ae4f5126ad0ad45bbc22c31a46799088b829269b37bec10526a6e023ec25b017c8f97dc1d050633e916828404fb2343a6d2a44c4dbe49507f0fe95249394589cc4c957cbed5a8d07b9691a137231073e932a307ca6e5b217a87ec15d21ea7d22a0c649a2e1677bed5a0f26f04d9e4c6a722648c48d0ea348491c75ea749f448cf23f885a2c9b43a5424c1e5f32340c136872c9f68244d0b4594e09345c2df6ad1d87ec150204298e16ad1268987f919f5050ad9a9057e9de8b0f23f60aa706324d1622ddefb5ca5c4a87d94e263a426f053e507298f956c4ca7c0d1620b030da7f4d81b4fe3ea6c8d0794d94c2732b82c0c8b3791d1018bc14ad11b03056c5c993fc8cf604bc2e729505c9f68225c9b9180df0b4586f4d92f2d15a25c7d4d8ff233c81b5161b5de48cff2d1f52b2109cc6d1d48d2195a0e26c8d80c1410a4d4b93611d3fd04fa08599c748ec151623af553ba4c62028b1b40c63d968da7a93b1078ea64fa0da3e9bc67415367902e5333798e46e908b368613e85933882c5dfa4681b65a7da0a2d3fa5526a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x80041801000600000000000000000000, 0x30b81d2692000000000000000000000) :=
  check 7 8 17 0x2e5fa4da2c9909f7782e4ad34bbc0ee6391a6e2afb0e95683fbe4899de44df2ad10ee9404fa0794aa2e0a0fa22d370120e07933a6e2a82a029509cc4e521fc124fe4d98c8f0fe9f07f94c4cc70f2950feef8aab5f68d0569d21ad3677c0cfa2b49f92989a0a7f1020ff153d86398df29b03a98c9f8abbdf69704ba3c8d9682364d34a6dea7489723af5252e93e85d03e9a51d899f67f04bcb47d90bbd72b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x80041801000400000000000000000000, 0x30b81d2692200000000000000000000) :=
  check 9 10 15 0x5698c25d5aef1055c87f5095a10785c8450972242ad77c6cc69f129858284ad378f3339092a8287d216a11427711a13994a42637cab626c708294d42478a17a8793a55a1422e60b2b2b4748531ea6321c7b8793e0ba634b829d3d42fd222ef53c0c236464147484a9732b3a48ebd4f20878e9d34f508e982bf54e2b49188b5ca5c4050737916a10a0a5dea1eb0f4a92b07f3ea5d724e49704acb6930722af52422560e89a02255eb3350b1e160b92b61620f0b4b8fe9f7da4c378ad0638abd52a749214b60212ac7404e90959590174c3d1a0e94598c12b4937841e967d3bcc7438c7234b880a4ce901f49a4fa091d7b877d05d2630c60f57c9f64607d9098dde49830a3441e667d80a1c43887639230f93cc04ef909ee995080c2a143bd5213dc0fb2177ba56a1bc4fa2d1b25cc70214c6971e8a12027d3d46d26612e6353ab4f321093338933f91618e6109318cce24cfe45c54f21158796c8b31d1a0595698d2e9508dc840ff1b25e872d2468da3603057d87c8889fb3187a0a9513207d8abbc934391d7b822e828d82a84918439f43c99cf722d1a1f21f61f4b4b8873dd42ad26203e9ed2a23a7d43d04a74b9ee0f93de67375080f7a1d34db315abd42465acc5ea94845a346d03ca7dfaa782ba6069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x80101801000400000000000000000000, 0x30f81d2492000000000000000000000) :=
  check 9 9 16 0x43c9084dc861e8ca2c1ee932368b8591b65a7c5381171781a3a9f498949174f90e4594f033dd9642c2e6528fc0d1d3bd7628c28d971725cbb17689889a5d46ef13e4d89b6580cf292bb2d023688b8fb4d29d424bc0e32116cb2ec2ee672912717032cef411962369a8b958cb45ca7257418c8b914e5caec9b095469198b94ecb94c0e1efd2d446490a6e061f453606a724d96065c649b81a3a8b2557612abb01766f9ac8d5a7e8a314f0f4da33034b82f89abf54e14f1913e29e32fd49c0c5385398c4d5fa14f193f4c703458fd4aaec9b50848632cb42c51a7c28436b2ca728e321f43e93acb4dc0d6af502e57665bf48d28c6d458a1846ad5471b4f8475724ac6c469430fd234aea38d8a710a9387b2e2e1425a9b44f9161ec538773db2cbb14253a7cda0dab54ec6446d1947c3d672b56586743c4f9e4144b6b553887116a72053a9b1964f83bcac1dd031946c13f3765c5cde051cde2e32c9b8fa27354ac27cda4de3f190cb3b9732945847d37354a5192e54efd04d93e57659260954fa4c0ae6f2d946cb8b89327c9b0b94f9464d95c0ae534f82bb2d366d4586d5aa360705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x84801801000400000000000000000000, 0x31f81d2492000000000000000000000) :=
  check 8 9 14 0x121097c8e660f723486069b04da1cfa4ca8c9086326546bb09753899a372324690c0d3648490c0d76a124240c819b44e8fa36a1d214d85353703090a6e068b65824263a09f49d09b91c6ccb51ad48c818607190f715a09f216b1b1fa2467d266fd123a1be62a8d9850e16a9b2142d69a136b58d835d05fb1907518e65936872b6831597812d4d9769998c6c26e83154a81744655a7545903353e64222c3fa1c3ec8c53cb5a5c6c7c89789791a366b2666303fd05363d996873e93304a9fcea439e5160cba09f49b5ac5546d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0xc0801801000400000000000000000000, 0x71f81d2492000000000000000000000) :=
  check 8 7 17 0x56a7d1663c0c2e5771305d3e85dd255aa308796843a6c35a8ca744e061331322651c65769703ca6c8c89f25d0e53a2c45a560689846e5e8ba326344d76a10f618a7b4b9961bd361366105f94ab53e1f44cb14b9032a2c7d50899d058a1f41ad2e8b5cc54173294b516504fb1945d0e173151298aa2210f159899410f1b50a6c94a22ad035a5c3da6cfa0b93587921c6b6393606d30a853f4b45977199792913e0309fe5b314d87b5dc6c22e5210f2f27c4da366208d99ca5723e87b62c541fd77174a8465424a984b92b41ec8b4393231846516871167b2ea5c8f1024bc2b48a6745856a3245264f6bb89856ccc12a5d8ac6ccb00fe8b46c8a7d23ccb8c88ca2ccb5c88bb2d8a8707f5c95a233414440d71b44e964b9368ccb51f3e83f97c0beb93284556d0c254bb1345895315327b014cea8b1fc9723d5a4aa7d46d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x40080801801004400000000000000000000, 0x471f81d2492000000000000000000000) :=
  check 8 8 15 0xce1f58e9b06594e2e3e47f3ea8c22c3fa1c5dc4c1847f44ccb45976a3a4c6414e8b81830c8c2348ba6a23034d828cc73344c89947195da5c308870c3034d830a6c236068b659135da8408b85be66604f9e69a8b019c8e633c90b45aec4cd3723908486528b898bb2469b1d48b033ccd366597663063459135dae52a23c9507f919966923448a6e0ff373c87f4692e0919fe6e65d554190834a358af928e22c953f9ec0599998cf213731ccd2e9f51bec0fabb4b88d4651627c22c9b4de82593c8bb8983ecba8b46c45b2c22cb27b07d9fd1a478f611f299d47b1fd169f518309bc790b97d8f205d99ccb319e47f9bca52a09b3d9f42267b27cea3fa2c1f52e479960c72f07da5a26570652ca263c9ed16b9018d2e4792a4593f33a6bec079aa98b377dc4642d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x40080801801000400000000000000000000, 0x471f81d2496000000000000000000000) :=
  check 9 8 17 0x1f6a70919a7217da849504b9dcf21dd2ac50672ed2a898479226312a795184db1c3daed4212385a6d1306399a26bb4b8a12e4950fb4b862bed2a7b09f3a826cce614aa1da62e4c5464142d394c4c25d8a26c77172b52ca8c22cf628c147295ca02fb07b5d916a10b994b4cca1013292efb3b832c0431a5cd34da549a29c5a8bb53c0421da65d85dc4cd345a841960228c5d87b51994774b8cb2ed4269a54bb2d032d6aa307b43a52975c8bb222d332cfb62865be60220665a2c4ba06bb25e10e979ac35a5e7b4b8979bd76d318a0cad306535a5cf6a3a7822df6cb08b32862ca52e0cb43ae56aa33b88dc0c0874bae69ad322625c1ee26075a5d35a68b5caec34d167d8102b519a2d0e10ed30753ba5cf6a38c863bec2d5170310ed3048e82d343891bec1850ed33d96aa305d98cf20d37c9850ea12547c84cdf74d9181e4c6fb2d547014d9f414d7218d8e1728744c11729445721f6636299418af94450ec727da61a68f0a18186569a2d9644c9512a31a5c44d724cc3da55133283dc4e328b5d82032335cbc0d67d22e328086999c19da681a2d4287246819a6954d832c0410e8b31e920d7234084dbe6027d1369511e3e834be53506143b1cca4ab15468d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x80801801000400000000000000000000, 0x400471f81d2492000000000000000000000) :=
  check 7 7 13 0x44cda26cfb1907da8d2e65ae409785a1d368891151c0423446aec29e6b1fc9f7d84cc4c1ee5689a8d76979680f6a34bcb44b43ec86827d890a5d46ad69825e9788bec1f74b96b2c11b1b4440fb0b90a22972865abb80865c8c88b4df2c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x84001a09000400000000000000000000, 0x39f81d2492000000000000000000000) :=
  check 8 7 16 0xa12fc743dd3e23a794b9464aab4245961852e3dc1e4d63da5c7f2455a0b293021e62fd8a9852a6f0753d90e4a8309ac186829513b3783de3a851e682cb498790f6950f72b92623a6143b2c4990f334d893097359ec99be4504f69510e49b2d467d057359463d8574d88e9e52128d5a12f2b9ac061979ae3aad26c4da8d052694212f210c2870f2a307e8fa6143a42a10613c946ad414be09351c5445677212425190f1d1198294607d8a984328fa196765743a6c18435c565e4564251ab59625c14261a0c552a8b2322b4998d6107a09f62a8b1159da5c9b9084fc6c1d516504f64b53f1522a83c852a13383c84a5c6c15a7545902266633ec5546096a56731b4860afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x94001a01000400000000000000000000, 0x39f81da492000000000000000000000) :=
  check 8 8 13 0x13704da2cc223df6cb0874d830a6c9342e72952ec4e90712e2ec99932614ac2e5b23043cdccb9782ea2d334a80ff4f9dce5f608f25676fb22d4609ccb51687022e8287a1a54458c643939272950aecb96cbc4e52afb0cb91a5e12695283391972f96a8cfb15045c1e5a22c45b2cfa0a18189583a6c26cfa04f4d9f60ecba98116936592a7d2754613b3913925e7e999325dc1d157dc8499845a3c22d2e22d467d1e43ea84ea0a68b0a7985172f1460a1a5cde665f09b1274f3eb2d0e0973e815cda874d8a44cd219b9e40ae6d4da85331d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x84001a01000400000000000000000000, 0x139f81da492000000000000000000000) :=
  check 9 8 16 0x5a95c56a8c9325c4b91941c51c74fa20ebb3eca3569d4126a18ea650507b568d63e841d5afb5d81be5f3b4d88a8ff3b265460debb23c9b28e3a829345d83eaed057d8164c6439f5052b5465f09e5d83ea1c6b07d0fa9b2b93c1b63282aeea60f26b24d460ad8a97682933417db2c0fa671fc43a2c37a65361fc675d81fd768ac3c4987f25cc64cc1c5dc15f620ead07b96a2c18e0e7d265469510b26d0e475ee0256367597ccd05378508be658a1439472f4151613b394549704ec149e2b52e8a843c76668b1024e53650a2ab504ac5505a0bee429f13632d160dab52648c9f5ee23a1b5969b828950ce6f0ce47a2c525021bd1621c7b4aa6421e6eb500ad33936728b9090548432a1d2abb045a3c22e0a9b2692a9f0994a85a836c75193dbdc6b4781bd03411212bad5364f82c96b4102ba6e9682c651d45b2ea61f4992d4274de9b25c4984ccd4266833932d1d9089b82a2c1419da2e425a88b2d60a9f1a89b099a0a2c4d87b16a475169b65a1c8d822c797ec551fa0a542b66a16a9f26c9cb2e3af719607ba3d97398ec14c303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x84001801000600000000000000000000, 0x39f83d2492000000000000000000000) :=
  check 7 8 13 0x9504c9dc7b4aa6d193140fe47c54cb319f426cc52ba7422d362658a4a890ab47d0f9454fa4a9fc4152a9b0933e865a458ec57d9e42b4254f67d4d9327e83ec8d0562809b9695b337c98d7631c48e2a8c9fc6382b5f263c55054aa6c56896a42754f83c98c7b63b15f6970fa32d021157da2cfe0692bb2cfb0fa08b2b9dd97034d93eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x84001821000400000000000000000000, 0x39f83d2492200000000000000000000) :=
  check 8 7 16 0x8b92a932ec9b29c818255fb0353831cc7430f64552a90933034d846696c70c295485274104dc855a0634d984bb96be4458da1b53e1ee9300da5181a7c81a6891a57038e98e322ed2324c9f1412688b3694f034d829d26c73dc14e6d479364cc0cbb6290308b3b976819b45d98e242992ec4aa9cda9b09b8189b03794f2196a4d0363b14f30520a116ad177059084860a636381329596be61610f31cc6a724cbb62bec04dc6ca79098d1622c40861204da8f2628cc2c0f70f2790e7b82cc74989250f3684ea3b210de790fa8745a6e06b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x84001801200400000000000000000000, 0x39f83f2492200000000000000000000) :=
  check 7 8 13 0xa103ca6d321199c9854f050fb3c899096c04a731a8497053ab58afb90be40f9509e52646c26df21369909b99c042ea9ea6a125c26536fb9088bc048c9f6930bf0309ac3cfb06d9ac0cc6a7037934a70df03a9a6e0a8b053c3d368584998cfd29c7f5089b20607d9198cfe1fb0749a8497083d065b053090720ef91160ada0a167c9e47d3181f48f0749a6df695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x84001801000400000000000000000000, 0x39f83f2692200000000000000000000) :=
  check 9 9 16 0x12ac7090a0a4d2420db056390530a9cc719096d2d8f0b05f8c8a117e0a28436c1412e6182c6407b87c5cf24abf54f030a17b916025a3ba4d2cfa9725409796c0666a16384b8977b97c95047c5c8b31c141f52e82942c7105458415426d1e47d8c88c81ee0b19368fa796287b0da4aa84977ea9e0624319053a863220a90cb49d2b52e486669f7da4c097319861e1ef33266b54f80fa6199a5c4be7625f332550e1e5330f7c8950874588799a5c43d0ea16394113713e8b254de2426d4c867236790f31d2754f051058e83dd058e9341e487a5d240fa874869295a081e4a66f21c950ee7c99c23cdf0f9987b92a82ce4fd53a5c3e83c90f33569faa11438283dcc48dc85ee08f4fc147921c43a74485167d9b8651f54eb58187f22c90a5c4bdf24fcdc455f2794147c8919ec87cbd1b9092627c31b1cf93c91b82a9c25c918c6795689cc3d1b25e5a15b1525e42638454f2ad024e730f22cc24bcb5f282a55f69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x80001801000400000000000000000000, 0x79f81d2492000000000000000000000) :=
  check 8 7 14 0x4cc99223034042652ea311acb089cce22d313169a321a7312b45c99616acb26e7e16acb89c660609398c3c56936d363865b1e022350f0a765936a11970120665a1ec534df31d16a0c53d91b2b0235425ccad2651b1d9609f37a6c63ae463c65a612a8d1a6b909087b4dc7d4ec508d508a165823d02b95a8a10c53ca6c09d62c7cf68e942cb53c6607051361f4a76592e5193315ad329d3e29c85ca48eb14d37c89b20aa308c9be82098a52613cc3d0553b2c464fa07b26e62954cb4d8efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x80011828200400000000000000000000, 0x30a81d3492000000000000000000000) :=
  check 8 6 14 0x404a72641213e9bd26f50b9438fa4294e4588507d91a1c8b9781f5729340cf61da9b0ed43916b90bac505d3b5721332d484fa2268b53822c93959648cc868257113458a74d9463b43b6469b1f50f2f18a3b50e459267b3cc1431424cde53c4e2a4c5da1e47e8c55392713879ea1726d146f508da1e4649946ed051cb62240c40c927944d4e37b163210e9b029e0649cacc2f522e28c873e9360799ec0d0f4b54ec50ca3e87d4986f06519a1c32a4c6345ae60a8d10f31895c16060fd4491a33898114af134580fa46d04c7054d81b65a79216fd45405d37a2c79a080ba8b959bd1746c1526a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x80011820201400000000000000000000, 0x30a81db492000000000000000000000) :=
  check 6 7 13 0x4991651a342628b11f2e88d419364b48d989bc934488d11a11a638f8909be268b24d72d3116fd1a645c23636fb0fb8db4d061f2fb0fa9c8834cb4e421063ea3546f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x80811820200400000000000000000000, 0x30a81db493000000000000000000000) :=
  check 6 7 11 0x206499e476a8c2368b358f2485ea242f5769468325ea109ec65214183ec852611a675188dcf47cc8444642930224f26731a8d8afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x80011820200400000000000000000000, 0x38a81db493000000000000000000000) :=
  check 9 9 16 0xf6909f53d0a787a342643ca1cae3d91b46b1420ab98dbb4539135090e51869a1c8d1eca35cbf4455a6508284de7b23420d1a1f60a4c51969a1e2e0791bd0ef54c8509b47d050c662e1f54e7b0895188c942671e54e8d08fc162e5381ed4f0550834d0f1728d72fd088a9e321198ba0c444ce3ca9e0ac540c0c8982e4de938287aa1c1db19979e432c4c6f226937d82a6f53b4b92298c3b632464f58da1e574181ed123ecf43687b3eae51307d9f573052b40bb0f4146715b399dbd44e5ea3e89956bb5a61e40f3218dbd44f65a90c1482a428320a234de43a4c8285c90f057ec4c4c642485f6484fd8983f4f6890799d92182827c4c6b7eae444dfaad3781edfa8aae50ed38b889a842367a832270f21ef53f421e628f85cc7d1990a2645c21e8f137e90f7ab4c1eb3d2e92147d2b3e850cadfa46d130f5419a75321e37cacae0509be7a5c93d45c7d69c7c1bcce3ecacf602e94ea12e63f3d1423d61e292a137cad1b0581a2c69814f232ecf4235171350829d2244a342473d3c8a789a8602098c4da6891a6a17e84e67a6306d1072129cf30f090a4e1e8bbec27a8b8aa1e26487a0c874e642d37a81e62e53c5503029e2a794695b0f26a4f444ab52f90bed8af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0xc0011800200400000000000000000000, 0x30a81f3492000000000000000000000) :=
  check 9 7 15 0x98c4cf51135cb1cf92624cd1b4bd0e1528308d42ae42630345ab6270f266011727bb4f65b12b7691256c2dca22437a4c8b22e9963cb41539c95cce1326d11746844a3502678184f4ce8320625c40a9ca642c8d419bdcb3789a8453819c6f3dc4d1b8b8834588b05b8994e7b24c45d02837290310f3f91b2828d8191749cac1ee2e31c76b949322c8d958e520513130a6c0e364988d98c5391729cf7038f8a0c0ce531c8b24c18e532ba642060614b8b94e5b729167b89cf54229c11aa78191722e45d0f459ca7b499472b0a18b81ad1a32c5c12f039ea1d1628422cde4b5db2f045cf52d5380c4b224cf5da0fa40a9c54e7b179c9edca19c46c5c4eccea763c4d73051722e60a11a6729616d42143355c9ee26438414ce8d1ec9d80ca890caad284fe43d2cf7134583d6361727b8f9168b826636f543a0b3d01eea33d8b8468f7174082bc5c871ed1f45c4e0608b45e7b13032a2c9989a85f20b943c6c2e4f62668b978b982c7c224998d8265071b43bd407b98bb5170678b9173d508459ed0b13397821e97173dcf5722142651733a1c8b172087a5cf62e7b448973b51708a8584499cde234a12e4f68b56c4dcad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Clash (0x80011800204400000000000000000000, 0x430a81f3492000000000000000000000) :=
  check 8 7 13 0x116f9053a5c2fb4c7b4593234e37211dea321e8c9a689899a5c3eb4d1319469a66422331b022cdf1b7dc85deed1420cf357c888cb444851cb622fb77b14498932464bd728785850642b98d88dc849cbe6264bc893e51146889c84f522711036c4d2d7c92f9090b88a644be42b94b8fb5088dc4c9881ee2e7f11a19d0b37857235173da2e27113d42228b26c931ee5a25c9307a49ae4fa3d422e5b134c8631728b1ec9344c85a6e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Clash (0x80011800200600000000000000000000, 0x430a81f3496000000000000000000000) :=
  check 9 7 16 0x46a042049a46b9445552f5046c16468a863a34997aa6c5482a5ea87228971194ba04c73d81ee2e670618cb1c7aaa47ab951a7d10a2828724c31e327b3eae42e63210eb92244d8fac72060a3e40ef394c70133889c650e7d10172a2a89021e467d639dec54691518e1138cb1d0e7d1137783d9f49963b143ecc614dca0f66b14d8eb94b810f13729de2a537010f2428871ecfab95acbc4c87d314b963902172ed04543843ae4891f4c6e5205f61dac70c51f58e72c140633eaa5ea8c8a903f98dea439f49b80c8c4381daef338fe633e826e927798d1262bed1a054bd51a6717c7f1ec1f44cb94ef80a6c152871ecbeb95a81ec1f4898aa345cbb4ce810f5264ce0894699cb53d8fe224a0bec7b202b52350ee516a0b533a35ea1da7504b4b2f54687d2e4f55a99d0ea941c6c2672d4b83e83ea0d1a8131c0fae531e0262a660a11ac57d821536a93948188711aa93bc26cf2e5809f44b87b4092d54ae56b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Clash (0x80011800200410000000000000000000, 0x430a81f3496200000000000000000000) :=
  check 8 9 17 0x1be0a8922648d1307b89a46e582a8454896c8e0a16b33015cfa319050f230299f4897dc4dcb0125a07d4b9432d11f25b0191843cb62705639f2c51da1ca409ec40c07d20cf5cafb1cb132b82046d9ec0c768fae53da8420cfa2843ca6c7b63b160a0453cad49181ed0e7d08b26caea163c140c73d3e82f9f60a5a90525a9e9e542e5808790b53f8b50ff2d41c840f2fb20c40536b59e88b96a1c1f4c62027d439163ec72ad4a14d81e5058b8969748520a4d196428b12d3eb94194b59090ea94195c0d343cb5cb0b081a85161427d729de7b7ac6c10340c15120614dad49e8969f5ca63c1602204206813dc149087d40a0c4b5de63a5d8b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Clash (0x80011800200400000000000000000000, 0x430a81f3496210000000000000000000) :=
  check 8 8 14 0x4167b171caa704f6071923646e028182a2a729f422ed34062a06993501378f28b022e7a6f8b94e45d068182a2424d0322e81b4e2a1349e92b81a340de896996a44d0346867102b525cd33ea2c29cba46b1e0ab918e041c5ca714f139ec0c2354ec78c85b103a89bc1126740a0c2068d40a9e0ac50e518e8980863c15421f643b9572414fb395ea3d47aa6c3ee0aa12325096ab936810e6d5c9cb15087808908c3413ee3222c873dc1454919829f6f53e81e4a6fb0874d86b5c9431510e31d4210e8b205730503c9653650bd51a041bbc77b1cf21318990543190d34389b90841a2e0af576843cd35ca03150369f60626b1731e02095964ae7d13995a328d5cc162285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Clash (0x80041800240400000000000000000000, 0x30b81d3492000000000000000000000) :=
  check 8 8 16 0x113011125c82046d27a8489898811028910283468b91425cc4c43a0e161f488a24810ea8b8833ca26a103ea0d42448614383ea1d1f22e3a05f43c848122e0ab969c1c1a71d9083fa0512404419a7073b47683d9fe3a80c4c2270736c1413d3d4fe4d9b44dbb41b4f7074be42809e5429908d2c8ef2a48d7a89911b014d846c042228d80a1c7b3e81d48d8e9eb31020f51338fb1d9e91a814485d044cd672174c6409fc1f512ef23a102448fb1d0bb0143aa572a305ca428b224d2508459a501015e42ef9ea0e7aa641e441a5e4280ae431a9cba07b839ea8306720a6c85ae41fe4610733909eaa10831ee0a8085c9ec833f90177880c14484d220d4267265373d36806377cf40573398e7a83a6d0b908152879ec6d2380d04216ef95a3e47d0f1124611b50d04694dc14fae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Clash (0x80041a00204400000000000000000000, 0x30b81d34d2000000000000000000000) :=
  check 8 7 15 0x2e441e2a7907d35897c54f29724c41dea45c49a55fa612363b406328a2e5f378a822e27377e84b87b4a8df4b7acc41366909e1ed2a993f9123e8951325ca5c378994b8c2499f41f52e4d88d93cef4c849984991ed2a7f22e8218c256367f2640ff0730a2c1fd3649916570958d82cc1d260fb074b81ee2f0745ae65a1129302ecbcda3e92f42d128b2891703e98cce9907b4ca541be5e8b05cc7e823e9324c5da7d83398e0e9726cf321262079266833b4b8133373bec25d2251608ba0a2f1f41e420969ee2e7f1323c84499c9945cde08d16984991e4a3c5cf68b89c441de573e83bd3244c6cfe0ef3e8b4f61da8b08b769ec978983d897a2c9731c5410b4c98c8b3f92e45cf64dc84f2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Clash (0x80041a00200400000000000000000000, 0x30b81d34d6000000000000000000000) :=
  check 9 9 15 0xf5082a067a7aa244489ec1cf50ed8da27313094140a54768fa22f37458fe23e7ccf52a49a8425e8994662113171139cc150207d41c4d42b908730882a5c5ca1c9e17287319134584f5f240a240fef989a84204fa951058983ea1d06b98b84a9125ccc444a2e45d72810fe22e53769162828b924b94aa85fa889ec0f3314486123a2671508b41cc60e7902466183d04fa877a87da1c1e50207d3c984818e80c67d30d048b82c1c45e0afd5c898c5c4583fc1e2e7dbe44f5faed06741822cfb1d839e5428507d9081ee0afd40893085c7d060ed41924f64d830c1d27210f68123e42d260da76c84f67f11b7e88dbec7c824cc23d4149307908f940a1d2a23afd11d20e0e7d26c7ea541ee5212d419de7d8e91d23a18cfa8326c890f61b5f29583c85ea0ae07b3ec7cce0cf1d05718e827d83a0c224969fc9b8dbbc1f50623683904fe090be4ff072367ebb4f71312f1d8633e9f20f71b76825e5f3d26cf504dc8507078e9e4083249ee3e4987a9ec1b47d9092d7cc1cfd3fa554299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Clash (0xa0041800200400000000000000000000, 0x30b83d34d2000000000000000000000) :=
  check 8 9 16 0xf5101284c641a6c041c84ba8929cde4697250cd4224c62664bcc74d809da1e48317642ef1361f48928445616b93183ccc485c842430b3ca850609b3ca42f5224b949c1c0ba899a849a548912a768634b89549a86165483d4ba89040a0d2a508a19aa6c7aa02a904a942639082251653ccca095396a428380bbe3628418f494ac84f51260c67d0faa13b48141a6ca983a6440422642ef8da0e07d4392a40a6c2027d112f9338eaa93bd0610ab91f29b3bd2e2543e8f94d92a44c04f546a8c51885c1dea0ef5192e692e62a1367a9bc21e2a185ea8d0469462a7aa2e627c81172f5cc2c117338dbbc4b5124d9164998429cc6175de5104a98e164d853a65f277a5c458fe116631fd728981860e954d813645d04c6899471b779e6420de8b226485de7924d42ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Clash (0x480041800200400000000000000000000, 0x230b83d34d2000000000000000000000) :=
  check 8 9 14 0x46c81a9c4188174946b94044c88da9dd2a10419ee2e378e95387b2ea244b92d8883ec04950ed3da842652e12d769ed431383844c7c3dc8dd209953ba420240cf5d251ae44c81b54e7b74a840b9279bc813d906899a9fc076c8d1304f268ed4a9fcf7075088bc4d1b80a3415d422860e44a2207d40cf42263701041c6cfa76a85320fa812470122546142990832b88dd054240901204d27d0419f54253c75d29b040a5c2268bd4502899e863a4d0308981c7d07083a0c89a6c6c6387b25f0776913131138b9daa088ba365742812717959078995d3222f2b107419131b0ed45cb7133dcf54220c22e6f3fc4d1d037bb4fa42819e5644d2b3dc5d1d9ca85295c8266571d0878da0c81a3689889ce506117134ba042254e24e3a1ee268da85d2fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Clash (0x80041800200500000000000000000000, 0x4230b83d34d2000000000000000000000) :=
  check 9 10 18 0x18c9e833905163f931262ed29c41c5c4c63a8514e22506993782663e8999d2afd029a2e261133f8794d94cde2672131ab481a265384cdeb1d41840d4e44cfe5322c7e8075a0bf5eb0b1fa77cce3a90a0cde21681c7c03e90a83a0bf6161faf5067379397e9de8b9994f1d31ba40ed89d44fe20c20d2aed44e162168b23422c82418a7449bc9317212e8593dda4594e7b07d1fe7a236574193349a260eb1324c830239646d76ae4f6957e84498c15e36831da1066f4e48927c4c7787a880c86168991c0f541c851323bbe3612e31c5718c8e41c2e0e790f647cc61ea0c77ea172b83a26474983f4ae4114b859fb0741a55321336398c4d87ca6cef05f8589b77c84c67922f1324d5b2d20211f3fc5d0b216ed1da11d31c2cf285838f501ec9f21101a09da95839fc20c0832ba560ef944e5a7684ad272f106474c64986363c1e9209318c8383cb6021074b7ac2c3e907419f218c63890b1cc7073ca6d3208b9fc899093c4847c91390a66167956880cf41e682ad041cccc610733859371d21618c24e9ea0c2e3a809f483a2609ba69b6027a84b98c8324c3187d418ce9b0c64987f44cae44d030b8ea65d323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Clash (0x80041800200400000000000000000000, 0x4230b83d34d2100000000000000000000) :=
  check 7 8 13 0xf50893089cc5c818090142c1c1760240a8c4394642cc20957a98662ad2421e52613721242ed444995183d90790a0c132f53e97220f2f0b983a1d5a9385810b77a6622ad254b91324455a7ea9c185fa51932ed89831ae4438234b23b26e16ad090ba5078e880a14e91032068731d5a83c2e827d12b9c8408952e547392160e2270b41d5aed081748e91ea4add30b3e921063d04bf0b56a664697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Clash (0x80101800201400000000000000000000, 0x30f81d3492000000000000000000000) :=
  check 7 7 12 0xa33113d378fb0328dfb4107acfe3626c42c439f482246514283ea1d026710a3a8751f50ea390bb4116518e9fa0899464248c6dda0ed4767f2304dc863a485da7ec6d3208b90c74fd65c3c85827a994282150651932414dc85dab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Clash (0x80901800200400000000000000000000, 0x30f81d3493000000000000000000000) :=
  check 7 8 14 0xed08b99833ccd2641c740db3114e81244339161026726e8b81a26970504459ee0641d3502a17e833a0c14d33ced070b117130ca40cf489a8c1167b898de06d85cc529419471b036a0e6226e834092208340b2d1346d42fd76c643686d5091313141c641418d98c9941cf44ba8e42b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Clash (0x80101800200400000000000000000000, 0x38f81d3493000000000000000000000) :=
  check 9 9 15 0x834dc3c4761e07d41943538cbd414e9b42e1e226a710b44cda97113338a99bd3d042cfea6631d63608131ced9683093a6829e9b5331a7aa18cbb4133a09f5368c83186341c647f2168ca844659619c43d3231c6c8dccd069b76972b50499fe1e3f4829fa28d22ed22d2e4141db053391343d053b572fd508a328485895a6d0b8790b50946ed90a5423741408459ecba5a8a114e4a9a47b3685928245a041066722d027d03ec456a48c6f06348916695381054240a9cb53d9b6320fa95204409a44c8de0df112054e1b495499ecfe037cad97112844a88b4096a2d54209595c4481349f536132489195098c909429b2b44141ed4ea11427f9a921285373d03ea84c64d87d51a540f71f828a09452114e5aa84918c8a0c3c2b66aa12d415b192d66248841c65426385856a44b51b482a1e5acf4fe1970f10f9e82ba0cb525cfa25d5a51232a14da2dea09144a2c2328dd04ce22516810b9032cfb419ea2e520b236a2c1126722e9a818c88c844c6d1940d047b13253a460a83051204ce1271904d94cd25c94410f19338f681459229710b4c94e44d1f23f0514ea0c64ce4163646d191418ca528d95c29cda1266f25e0a2161e7b09bca51f9ca6b0b45a85fb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Clash (0x80401828200400000000000000000000, 0x31f81d3492000000000000000000000) :=
  check 7 8 12 0x1217aa6c116815c842a6cb93cc6446e7a46c8dbd60a15a790ad3ca6c951ec8d861246328791822b4128c14954984a9844aa042b4f220a954099c328fa8751a3407990ab6320794590248c654e2371901e642ad2e4c6879183cab44cbbc3e55a4aa3546fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Clash (0x80401820200400000000000000000000, 0x31f81db492000000000000000000000) :=
  check 9 9 17 0x69bf413f8cc84fd338fd1e54ea1082a1ca17eae420cad3c837c4d051ec2b4ca935082160aa11ac56a9c0de6528676142204df538da0c1e542933185099c284791a95a4c9bc19e320af194c636834d8990995682b4de5121e332f0671bcad194878ca2b3b0ad8c90e82bec032cecbe7b508949ec6f2655b136987944c0f2930d23298ea619627210245068d9aea689a341268d20a838c8499bd428dbf42633b90a0a2427ecee26098a664248ab4de43b4e2e8b11b236818291b0931eccefd50896a2aa120446d0212d49a266750bf441896cc4f622b31498489ed0ed38b87aa6ca10f541850a2cf61427b29a7920d264d832a0a490ca8106d3da650ed329e42950329865a121568834ac2df64550b0f20ea9330a2640844dfa491fa912041865a9943a55a648431a4c96a6c8d22efd099909fa454957d89099e26d350be4318799d8f511b7a9e426636465f650c8506519260f2831164db4c93057508a6a84fb4991715a0ada69e6333b07d4dc6da7210959729320cb21073d194ad22df6056c84fd9dc5d1b69a54236fb2d4c6a33382b51611640cec264fa40c6d36d307ec6490bd5066b24c0ad8cc6c4855a3ea2ad34d8699f41665a0499d9f64cd5e42a1499e4deef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Clash (0x80401800204400000000000000000000, 0x31f81f3492000000000000000000000) :=
  check 8 7 15 0x53a447da1e9b14997c2cfd113378f61bc7ea5da64980ff1b7da8cd311c7931bbc22e6b9ca361198d9e54e5c87912f87885c84ef7d98e663ecb949877c6c85bf47e88d8791b7d8c626226912847903d9953203c946967dcc51997a272126e1197e91521898f2ef69a2c0614d99cea049a6e5261244fe26c458fe518a71372331becf21073c984870633ca452e1233cca4fd4687b0913d91a7f0931ee52ef03fa4c7b32825cc6673cc85a69513141e1614e9112a43c2d1a10f231dea34c4910438f3239f916978c853c647accc3cc8e1e4c41371b53c845c9df332545c94e0f29b4ac8c2352a77a8df6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Clash (0x80401800200600000000000000000000, 0x31f81f3496000000000000000000000) :=
  check 7 10 11 0x7ec5d068131c13b5aa1434a44ae2a4833bd36f51494858e235521526399c970675498e8740877953217a9f4465fa0fd31a5dde0fd40a0d52152fb12d8c87b7ea5d8eb92720c7a4ca5025491544c83863468814dc8d2e48446d028d11b9598e9b272fd828810fe0c2673188163a6c46aa48dbbdf695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Clash (0x80401800200410000000000000000000, 0x31f81f3496200000000000000000000) :=
  check 8 8 17 0x4d896c8426cdad37789b0d212d699064243a0cb55489b2a60ef504d9de8b0da879890209899d270b05398e469b2627a826e1f3d1373190c6c136937dc1cf2217071ea3bdf682c84414ce81418485067b065859fa933d49b03d4f33d3d9f27f032c84f69792d1139e9137e995f28769a5441cfe415fa41c44e92fd34c1bd36858d35a80da37d2d0f9ec4c830631bd069b25b0b8dc85162671d09b499a7210f53c844c3ca0e5a26da67dcc6431b3f5de4b43ca6c7dbbc26cf28983d93d2ed30227333ccc61707216fd7c819d270b34c3d5060dad320cf631c6c14996be6170706d3d88b9fd2645bf52aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Clash (0x80401800200400000000000000000000, 0x31f81f3496210000000000000000000) :=
  check 9 9 16 0xb21e58e54d0431a46011e0a412ba2d06548df2114e027a4189a0a4718e324dc851622634c20e77138c905dea11420c698a0c539069b90890c640db3135b4dde3bc77a6ca763843c8552f5089a862e04ac8d43175c9f24a420c2ccb52a20d03173e51a3e6168c846a54970615ca4d8e0f2f910563a6ca9105309f42271740916a142c1c089c5d068131c20d131138bb4d027d8c913102081319268d9598f0522622a9377b4d2a44c409134b907191179cc1572464104ae20cde8b08b2cbe436bbc22d1b0522e778571f22b9de83204b29550829e2e6384152e46a04fb1909725689c1477b4d0221f2d48a5495895a062606533a2ed37c9de0cf2d089c5c414b611659498c72b2393169cf40b2939582c99e0e08e8b29cca8d4aa844b4c244c89c649cc150209318cb32d4144660a19d2b1711b44d2aef50ae4f61840ce8b08b69be4ef89a850afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Clash (0xc0801800200400000000000000000000, 0x35f81d3492000000000000000000000) :=
  check 8 8 15 0x10a8b116891160f66f44c0c2255208144945168bb2c22c4c40a8c8b8309027b32c2067b112cb19e7a89cec102b942837c0d968b359468d028e2240d44fa539168984c656a309951c45191331396a5c044d1349969765e2068b99ccb23622ef54192689cb52a8ca8418a4ca24b988a2a0caa1222b94b88897c8aa847d4584cd164c9366708b659326f0975c916418fa0c222622453e5321231b47d176598c1f422682998d81fd0248d2e2e7b03e98a972e837a2d132f3594145c6b0a1264ba9da0c978454ecce0ad22d5c262655c93b449066737a2c970fa629721f33d11262a6415a7f9a9f3174648a7b89811a819e88b984a14599c45c8d30922235127f0a18aa5c06533a067a12f413e8329eaa1245160ce225033d285327b0a18aa4d2ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Clash (0x80801820200400000000000000000000, 0x435f81d3492000000000000000000000) :=
  check 8 8 17 0x6b12aa10475132137ad4486763d48fc0d2f3ecc60b9508cb211e4f60a18aa5440c455f67a98e6e8f8f59dc84ce06b2ec541172490b4b8aae51d3d41e62a8180f717a59f7153d642ad37b4c5a87d045ca4663d6766f6985a99c25eb59688591a6303ed056af58188dbd5a66f3c92a9b14d8a91b06f449f2c57d9ea08b31a247d081889f2c526e8dbd5a646c224ce16b1b45deb3d3c813b31a2da61a48111d7aa64895acf440636fb063276d3459428b81eb3b9ea22575a88a98a6310162c6d0b7d99c22e2a045a64ba46e073d5aa223e426d520f71522ef94487aa2d333d040a267b116994234d1b7d9be4246c18e7afb116f5284c54aa0c3d4f23d52a1432f13d9ba16fb8a888b4d192330b4ac253159ba2e85bee429304a9f222a80a22c546bec80846bed1b44936b5338be3ed26a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Clash (0x80801800200400000000000000000000, 0x435f81f3492000000000000000000000) :=
  check 9 9 14 0x99a85a71d08fad65a093a7a5c892d63b0126e315f62031d11d80b14172b599c552ea31217d885a268ca5c898459751aa106f4b9212851614d9ea43412866689b4e2aad0549753212196a64a38e818d32fb628a7063419337d881699ac6992f3192f859e513081418429a45a9128d7da8c42d1a3ed226987944d42ad8a82552141a669908351a431911d3c946b503ca16663d96a08ec84cf3d0d6a92545aa6c284f64856a4a9fd32d37ac6c449012028907f44ae5460c795a26ad40428e5689ae429e265183ca9c3ac4c4ba8e07190b990889a24b981844cad0326c9751932b520620719206855c9322366305c9d49989a2d5ad38e88581f4c73d8191b51ad4505179e84de825acf606d3049c043e506899e80f33769c855a4a82242267ab5349f24698d46fb8a812651cad13209227b18e9922651ab4093a0c867a089319ac95969210969bceb135684a9fcf931c11a7f318fa9720d46fb0309f4819e8969bd122372125b138b81fcfa5490640cf440a253225c1122ccee827dc841ed2f1356b4d8b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Clash (0x80001828200400000000000000000000, 0x3df81d3492000000000000000000000) :=
  check 7 7 11 0x49b151948a034d3e40de9321e9608937a4c9587a344592611781a1f4146845e0687d050109b83c84f305242485058d862cb43e8d63791b1b42d0e1172d0c59ea0b1b5384699c234ce1f2c52350f172322458a5489146c6d46fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Clash (0x80001820200400000000000000000000, 0x3df81db492000000000000000000000) :=
  check 9 10 17 0x629e61e5a84dad5a73121e69a44698b516a21d32d38ec840d3439849990c1429e5a8188309b3794e7987935315f61270f21efb089309229969810649cf58a7906f123439267920d8afb10e24df6112614cb4e4240c15ac583862c1d1591bed461228318aa709b24cf241c3c9aa166282b50ec590bec2424941890a1d32d336be412b4dad64211d4dad426e430537837c6c4fe43197d9193f47dbe40369aca2fb41496c64c620a6f4dc850610f15b197d8f26315a8d3f5260fd98a570f0ad8c85a9bc4c9e4874dc8418632908379853610f2ca6b4146c16064751503ea1e3a94c0d0513601ee3a613ea1e0e0f2ad07bae96a0a33108996be4df0f455059d84d4c626d0f378180fb413197c94cdc4cc3df72169a2c22da6082ced1646df6d326e421e43ed464993682a3448526d330885bec124c61372381a344c8fa0db23455f20498fb3d249840db2d4148e0db2d32a6642d343879091a6cc63f6068d53a541f5a646822cd24695c45e1f0113291418b50fad3276474992256a9b0b5448fa1f53206f348fa8b034cca28cf4de9907ca2cdefb35a0e424989ca4c22d26d32352a20cb50809f51a419214048ba0c895a99d46a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Clash (0xc0001800200400000000000000000000, 0x3df81f3492000000000000000000000) :=
  check 7 9 14 0x45d5240d8e1331b45c3c3e846c7d16d314e45c266368ab4e061330f5489763a1c18f178ca8c85848a0c612828d878194ce0ce654c91b31245a622a8fc0c3f84ccba6346c5c3f9161fd2641cb44a516d3033d062e8d90385a6409387cac9ac0c3e932d39e83fa2ca7469ecc75094695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Clash (0x880001800200400000000000000000000, 0x43df81f3492000000000000000000000) :=
  check 8 10 16 0x2850a8d01f64da098d3626421cfa0fb052f9ec24d33330934cbeda721045a851a8d891d05368580faa382a461065712da0a643cab5f69b08305d3fa4c41a1e820993f8ea3cd043c88b1267f25e82fb56818e829922cf6d3908a324624c2ba0d424054656a362e950ad4593212b0b508c5050cb51b170958598a999183394996c8d1709536a5a5683697d8b217d93d08326ca1032984a191a55332d10e09b26a2c6d09336824cca610fea196a55332169be42451a5a84b5f28324c871064a51d90820df32d43b4c41ad53205735c5c7d0914684aa35f2fb117265061f441a350eb551aa41374d2b5f612b05498930c590a370511a1524dd24c662bed46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Clash (0x80001800200400000000000000000000, 0x843df81f3492000000000000000000000) :=
  check 9 9 18 0x23480a6c23f2d9a8993ec7d4d90146a544d843a6d2e2451ac70f97d8fb1851a20c7d07d8e985015aaa41edf223267081a2cc721d360f68b31e32971192f9192325f45a8431817e774144a520de5128532d39081f4fb4bb1d460d3488c234ca396a5c2832d3fa352aad13d918b569829e4650c5c50ad4d38290510650a34415125089abed368cc8428446a0e0b03458fb0b28d48480880ad53646a1d523ec0f3334861e82869234a17d98c11aa782c0d8e03fa9cdf0542c26c9ad30633792102ebee42488698298d0623a5d50843cfb31a0641c853685a2c4181f68b3698d42202831e53601865b212298c285219e9eda685a54123359e832c7642404fa25a3e9a432a54877d92110a0fa4f90922832542629b2892a41a1da626d6aa94c814efb2851669c8407953beca190b1c858574687b69a555a107170631fe6afb07dcd4c28d07f7d82462e3ec8c254c6fb4684cc041324198a021013e99d0e835aaa43e82458a4d95c256628d7db1d471b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Clash (0x80401820100400000000000000000000, 0x30a81d3692000000000000000000000) :=
  check 7 9 13 0x77ad51f1b070c14c22871b4f8a1a7ce944c0877e985421c34b7da4c1f69f3183a60a7da7d071b8b8454fb49cfdde8b0fd232e12d60a1fa709e409f21e97197e8871f63ee369f70a0cb58b9192331b1313c92b15043c548a47502b577a8c2364adfa794089511ba09e5c20f20e121c6b20673194598c455163c87ec14792551570a4d1a23263040c163246a7c184f24091b77a8df6c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Clash (0x80011820100400000000000000000000, 0x34a81d3692000000000000000000000) :=
  check 9 8 18 0x153353bc09549aa51ac70c74993e518638a35493e49051b1da64194285a09f409346aa4ce11a936394631ca925a3ea8da717113368215424d040cf24921d3e63a266d4863212aa108d89b1c44c9546a4e1e07b4ace5110ae2333563a2f2d07b819130d62ba3f2f1ed8e6d2822563e07b639274b839f48b88f9b4950cf0763a068d69a2c2050a0833ea7d3a08d87a5a7910b172747d0909bc7d3ca7d8e4b49d2068305363b4c275069f0934a90720e834f9a67d22e2332108335c6d3efb5186f04aa1e2e2229563c54205430312144a02329432d21421c43a4e4221e062429308f90b4c95c0c2266b6992a3cb1cae05f49a3ed3284f608750a434b10790a0d3e7d10f40c206513ea7c754188718e242573ece47b2150369a7422a938b90a0f32b47e060a3491646b069c1d2b1508c93626699268563a3517052b427c9328e565484ec3c69c1d1f6389890324c1ed272b4a88d89c3c28d0f9589ac7c5091b2b8181268d89a1f2b46d1f63c143d82362a87cc435c4d8e8fb4d161172d12b0f08b87a0608546c4c2751a3da4d8e5189d106a309d49946c740d3f050214f22760a5713a7b8f82166a5747e2606b1e4818995d4649b4e2efd2064f8839e4284da9f6380c2876392b0503aa7d032762e3ea0d46c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Clash (0x80001820100400000000000000000000, 0x34b81d3692000000000000000000000) :=
  check 9 9 16 0x69906a9202234d382b1c4e95269843dfa80b1d2610ec5226d320d467d063c4e322428198f1369919808206a126a044658e8d0214af1f63a06d3828829844451aa9049a2711468474a3316989350851c14a106994898c4e3ad33084398434cbe812850ac77ea2c18da6428752330581890c440d3a690e231d5482060b0308ecfd0388aa546b505aa3e060a19b9f69346c0d651a5843c5543032d5161168cc74c510e42842a1c1b6426b8c9110d68b214a944c54fd1216288ba15fa10f2f45c067549be8242a2f230893e91a56bee2a936992109591c547ea2a7d095c652610f3b02895cd643887a1c5511475a68b3ed8e10f010671a68215a690c635a7c873cc543ed52237171113e95afb22c1f686247173391e4b4ad7da4c18b4b2984599c3ec8cfb49a1e2a093a1a2d1b09334a3b177eb4c185159693734c45c7e3a1f73f12d8aa3b1f43ad546ef08b10623526a9878459de8f27d4209ec0e2e8b08b81906285270f7e96a1162156b03021527178793e08bcd5169f2d6068d07d5188da1f171293cc0d16049c3cae8b50bf60ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Clash (0xa0001800100600000000000000000000, 0x30a81f3692000000000000000000000) :=
  check 9 8 16 0x153110878d83285f4bcb622c50549fd0e8082c84fcdd2a4112a44b1622040b4e9b4118a204ca44c44fa09530a4341236127211fcd210f1b3d93f1156c543188c9848ca5d3e4587d548791194ba7c956281e4f61ec610ae8590a2c07f909f49783912950978889cc6489446421fc6b06b41ce45a986369f82b84236456392a2364aca456c55de1060fb0730a5d5211b8ca7c9531c8dbbe6205a9863654ca40fe9f21e9654c64506471508ac5c9f8d90e45e3263919455533940856c4d1713f054644a45ace5024a9531b70bb4296ef2a6368983598b418284ce73353143cbbc850ef4b90a18c8da149709da265a7b6998ac788b744082069ae13bca98da2625d5a03ed26361f60e1e55a1a6ad4e662510ef4e5da818a84ae72839fc18e368ab4c237296ea7276a0412f1397896a7c3da163618c25cfaed0fb2b07f8da47079cb860a1070512eb52b410a798dbbc47863ccd0e3587d4980c71baa8f5052d4819c81a4cead8a83d9fc934bb4c1f52a1750e1e53e5682ca55052d4819c83cd349d2b50a127072b52ee1908970a90ea878dcb4215c24f9de9d03e903393f8282873cc6dde2731345c4bd0e42c6dc25309f4182d66a7f22aef3844faa65a3e83da2c9f4ea2602e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Clash (0x80001a00100600000000000000000000, 0x230a81f3692000000000000000000000) :=
  check 9 7 17 0x82b1c08996ad51988847553119085721c10f1d7ea0a610ae4388717cf28563a2c3f4d64290e4449dc1407fa5c1d133ec54ad1078a88a94442a74184899e92983bf4ad2b83fad4f7174587d0a4c860f052b41e4f6fd4a81133141d168b8755a818e83073ec555204b4ae3d90e8b9793418e26839073d9f42b89d12e7d45e321165783c144540af0597c4d074580f3134595c7b8bbf58ee101fd0a089a09f4224bf173598e36102610ad8a9fa79121309f4973d81334393c12651a6a241947d43ad65f151521268911d3fad62a4b627110ce47626428999338e9847f438612152617c223172fd0c19ccb133dbf516ef085a0833a0c6b3c9072b6621318d9aca610f1b14b83c149727a24d5a9cc543d9059c92f210fd2d8d63d912810f603ad04c63dc6e0ee13e89cc140814798e7241d531b08320ee12049e7b5a84e56a4d274ad2721ba83ce63a0fb498a81fe0e691137ea2662510358a3392249a153393e9ba0559c944dd1ba857ea042162a24c7f83842831cf5fa4e95a5721c1e4fe7b89b8516e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Clash (0x280001800100600000000000000000000, 0x230a83f3692000000000000000000000) :=
  check 8 7 15 0x9f3e916e11fa465c272848636889fcfd3144fb84fa0e9444fe27dc27d129749c2fd4583a53e4084fc65c2729f44089d709ee7481d5c3193a4889c2fd4fa2d07051c21ef1d39424dc26296c9f0e13b84f14d3e6b1c27798a8c9ecfa9703be3a8c8a930d047ea0426e4bcaddf113e81f6825120446c8daa68221dde40c64e9040b943a4e5289027fa0a3305013e5b8fa37354650298bf47784f8efa0a672b9b8b641c4516dd0225523f944818e827d163d9f472a75c2020c8a876ec64454feef07b8fe512063ae51021fcfa26b054eb86361531d09795a36ef09f3eb844dd168db76221f49a822d1b9a9fc27cfeef6e95311485d2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Clash (0x80001800100600000000000000000000, 0x2230a83f3692000000000000000000000) :=
  check 9 8 16 0x3147f0e13ea7c628fd70a2e385da611c2385cb150817e9c28508b7081ae523aa7dda076a54f717076b84f6e522c35820633217098a04e9adc23f9fa4f459010863f8d6e10d2e98b872b85da9f82a0c0e55498e5b214fa15a89769160fd54a051118e7292377d04778475caa92da2c3bc3eaa48a40bb50e394ef065779ca8b102205deed3db7407b91bb62e0feed3a53e728768833dc5c1033943b94218fe0ed3aa1c8f2049d2d82d8f5069f7088b1fc3fa1c2150e4f88aa1c43a14ff23778214ee077204cf334796c1f41018ea14be124fb2320c7620283b8440bb44be024c63ae52da1c3f8610fa870613b9fe461dd060be8345876a040ba873b8ed419d4b69f54ad43f4c21fae13a62e1fa57638fd385ca0fd76c5c1fa8176aa4204f61fae13b516116810f676b85cb0541854cec91894bbce5498ef3d9f47e83b9032b0ee9321d522464521dde03ccb5c2fd2b5caed4b8233417b84bc74fd445de729f40c7378c86526240c75d21fa5763842831c755281729de8b09799a3625274a048954bb5ba1a423a774291e1dc970a944b948f3dcb72b07723d531b0fa2d87d478fe8b041e3ae53a552709051060ea831f48f1dcb6a93be360fe779947d45a1c3851609e4b98c7f729ed6b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Clash (0x80001a08100400000000000000000000, 0x30a81f3692200000000000000000000) :=
  check 8 8 15 0x508ec20afb889ac44dca2167db94ef31ab488841e42ad729c2102fd15ae50859260ee13e81cb2156a0b3b41df67b035a14ef37807d27697213dc144561612e7d3d92ae5838a138470c5dfa93087498d61119dcc5137b9138a84be26e1284254de450e187915466768b897a3a81384a189a1cc20934bbbc0ca878a92ee1029a954869685c55c220a6172c1c3085f4392a2043ca0a617288a9948922a951173092f1f25225d2a47e0b0770bf4f61f6ef41482b8487b74394f3070613c8d6438989e50572850ccf197b898a25077082d9e5051058ab84298d687a781e4872ba850508941e3ee13762efd4284bcb425f15a083ca151588bbc4a5fa1fa8588894bf43f50b1137bdc0a26ba09297e8968f24190b955a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Clash (0x80001a00100400000000000000000000, 0x30a81fb692200000000000000000000) :=
  check 8 7 14 0x7088511982b84dd81a2ca907d3d84849a7b23d16035b14873dcb5157dbbc0fa1267d3d824cf67d2760b21708499f422ae1414fa3f9ec2865a2168f90bec42d1e42d0e49a2dcb0711f7288e9edde0cb3199811e3dd2e2a89cc51f097c551d9984be9e6723cd64e821cce8ccbc7b49bbcf70d60d66f42913478f60c66b29814d0e82c760ee545bf470847d1370a2e064541f6dd9d9ec242638a812b333191e3e49a2dde0d73d12f9ba0e6125f31053cc31f42d16fd10b1ec79107709f6820611e4df4f4592f12d2c8c23ca2d077dc85caad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Clash (0x80001800100402000000000000000000, 0x30a83f3692200000000000000000000) :=
  check 8 8 15 0x3860e1c26b3955a24272ca5d29711d25ead1528f959caf707907f384c5828f2978392f1ca25e8b394d6971fc955691efb04bb84f6105459c28b9edfa1ee8b0e5359ee975684152e3f9f411b178284b9ec9b95b176ea2dd30310a0f70537516099975de9710a19cd643a2d5a0e13c906e50445ba59338509c2fd3a46372a5c9f08d709de6e82360ae13d87288d70a14226e1879ba0236265b95b860a7b7e8f70e5359ee9710e7bb755a2528d13550bf44451a7eb743f61ead74a2e06a712e0e14bb960e1c2fd255da1ef1d374375cb073f50a0e10f2978ca1e6ea9c275c204acb28d87b854e8bbf606c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Clash (0x80001800100400000000000000000000, 0x30a83f3692202000000000000000000) :=
  check 9 10 16 0xe5090c1d2e9f1177e89a9fc27b179aa3450bf60a13725e5641c44fd6e830a84b50e17e83fa85d25b03ec2ca6973d91913d748fd8ccdc8c96c1fae936a848c85b7b905232f737622414dd1b5d2b51ba3f4a97484ec1482bdcdd3f632834787ea22ef3841ef193f4a21e43cba622dd56820cc68f0fee53bc4151e11e637780f72b3e91b0570c4487888bbdba8a9ca70ab45083c9ed2e0c6976e93108135b75050879a84acf73927e0aa17288744c98856cc6267b03388d8896d0f95a3f0570bf445dba143177e89bc5d1f8284188d4d5378b9dedd02aa05ba13e205bb3543d42fd16a2041ecaadd2747d3f84466a20e36534682aa85fb059e84d62edd3f55ae9538509fc3f897888a18d98c0c2e11066b9fa3c1c297234d63940c27925dcb2131ab413e631ed1e43843c46a5e5ae145442b762211b7298ce13b42429772a2b133755aa701fe0f0531818ddf1b4450520add4281962a874644b47972c849509ace4856e83cc85cb1356b1df68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Clash (0x80001804000c00000000000000000000, 0x30a81d3792000000000000000000000) :=
  check 8 7 14 0x1029901ba794c98c4ca22ef4b831d2e2b523110f2122509e5ea77bf6069312e638419fd3225cc75688291b7bc64dd12a1e5eafd07ca54de1218d9e58e9911a384f74bab6069b037622614552a23c19dea3d5117b9fa6f8193e1057a8468f667409ba4fc0d3a0469ecf24e937230df131222425d26cdd3f4f2930445054698dee38437b74f54882b51a7e9bc7b0dd3da649183f633431c32346cc69b3c98448c540f71f4ae0a45c27b4d3cc3c4d91b057a942035a053a8d2841028d8ca1e2333d829e5c2026d02798c9f2f73f4916ec0d8ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Clash (0x80001804004400000000000000000000, 0x30a81d3792800000000000000000000) :=
  check 8 8 14 0x7ca5cde9b0eaa312e25d0334e227d19632d8e99037a5d36465466986592f50a6c08ab2df67990a8df21a71b0134f72169a5cf71419d848512614a48d698d33ed2ea34f83c9f48da8c0f297236a33187b04d978f297378474c297d241fc3da5cc251c84fad33ec34d3610e30a2afb035c851211a633e922d351b2d8ef5088a5d36465461ee9728df224c40cfa23288985f6a30fb51a5d3ee102427f88a5c8f22a9313e05d889eb3b132309d43f532a14b9eda624d960c2384ff1b24c3c9ec24cfacb0486472b3ea5c1851a47830a353e0fd8f9265f242484c27d3d845e366324d96d303f9d4c20f3217c84999c24cce1a4613f98c43b1c07f9b98da69f12422622f98abed46ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Clash (0x80001804000400000000000000000000, 0x30a81d3796800000000000000000000) :=
  check 9 10 15 0x45c06395a5dee0f7a0c2dba9b01bdef0b1f47c8f781b753610731a044453e871ea13e4dbde226f111318f7445364b9f5a68f00baf93bc2dba0dd3183e90448a42f51217ac1c1f4cb1135a5da64181ea4f7bc2c21cfefb04750f318881f65e6f07d2049a6b0def710230a1dead311b7d9417ea3a1237bc2c988612061ed31a7070f785bf5f2dd4da643e843cb44f9f40fd7b9ae26994b87c9dc46d0e236f7809f48d80aef735c4c245071b7e81f52e41c4df2996e87521c8dc5c1eb1b26cea43a644b84dcbd1b90844bbc9b889f5a6041a7e2b1b0419a7211071b22a659e8831a68704ccfcca225a69396c442532d979f204f8f6532d48bd446e02dd7da8c1266b2661e07aa64c63784c8c64f4dc3dee5189f0910ea3ba4ccaa37d822644e228c98e826f03e98e2699025b432bd06229b132a303e5326b4780cf2d35c440df1744c5526035bed268920c7d51bbc1132109390a8c9f7d881bdc13a83359317ba3c9328d32f569869a6c809f410f27cd4ca20d366394699051a665afb0614ca2e26536405261028f27e065187d0838e91d4d86151a65ee1ef317ebe5bacb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Clash (0x80001a08004480000000000000000000, 0x30a81d7792000000000000000000000) :=
  check 7 9 12 0x1e40a31146516f70a3484c62543fc5cf64d837622794583762e7b0dd2e8f28b26c958f83788dc84f695375f6e525232c32c9522ca4859d51730832e3e7d0a38bc648b9e642ed04ac550b978fd133254cb2cc55461bafd46c1f7293da540cb3098cf23da8c4766676bde62116512767d07d3d93b0c24d4592b2f07f8ca071b1033c946cb908dd094bdcbe8b26d42f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Clash (0x80001a08004600000000000000000000, 0x30a81d7792080000000000000000000) :=
  check 8 8 14 0x1968d3c99c3b4375f676945123c91a489ac0dd88994ea0aa6b215124883a9ea3123b210f52c9ca853ca2c7e9ea3d4fa03b6427eb2cf261449220e53ea2e089659152176c6c455124890afb3580d739428eafb4b8298cb429e48a90a6b11a670fa1ca7942a2a5f4598c4b83cbb48b7a8950fa970d68912e79908890896ebed178882332f90bb41172176890c7cf77a97c218909d48b8fbbc3b63617dfa08d33cc5eadd3086ec4425652ed07dcb63212aed8dbd5227b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Clash (0x80001a08004420000000000000000000, 0x30a81d7792280000000000000000000) :=
  check 6 8 12 0x76bbc1fe628c850850c6511a181b6630f9da2d96f71ac948769fc7d90a220ea533c87a9e476bdc6e8484f26e9fc8d76ca40b2f53c9d4c2444396424a8ea7f077bb4e5909e5327b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Clash (0x80001a08004400000000000000000000, 0x30a81d77922a0000000000000000000) :=
  check 9 9 16 0x5098c11172c4d126f1ec0918b9bc216e589945126b0ed233210a31144942f70a1779ca0fedd19628642f51213fb94ba0cefd0fedd17c0db11ae9da90b2dee1213a9321bb0b8f94c265ca7ac1c3ddfa7690f7a8ed90b2cf2090c5c179f4a679065974fa671fa06777bf62620e79909fcc6216374fe234bef710b1d87294cfe45cbe909e4f618c7bcec39643130fb9086ea66270b1de4acbc8590b44890c2d2a4699c728be4cdba90a270709cbddda729ea232f53b64226423626e50e589b74ef889344bdea4a48bbb51d90845d2b3b44dfa2233b4646ea43137bb2cde61052e3f2f4464248485a55da12b41044cc73985a3451485ca0d6cb3bc464fb2111a957a8e511990828c85ea445ca5d08b9bc2bbed9685a266b255121cb13065975de7298d43150a1338ea45c45dca6ea2a8937872c440ed65c5cde6135826a6f449448c9198991311285ee1426307ac74b2571bc444aee53ca143c848a3479948ea4bc0d6f5394c24cc1d161ba6b0969fb4920e35b943d66696b7616053779747945cbc264fb968611acf21de791d51721045bedba7ea42858309328b07f90bedcb13318e51eafd0ed359173d01d4d6f5a484d1adca276e53b5ba444911e5df2f03e984990309f692ed1d84ec867d1f71177c844887ac2df63a91676a54f697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Clash (0x80001828004400000000000000000000, 0x30a83d7792000000000000000000000) :=
  check 8 8 14 0x7ea9e0645bd421d4609098cf31942dea4f41e53e1e51643c843cc2cef046cae799091b77a8ddafb043a262a18c8aa8dda10a637a8769e476a8c8b98851bf41fa793183591546ed0949e606519f6f514609f3598c35a8dda21f0304f9adf6a37acc4c21ee81947193ee221da44e2a6303c98cf537a9c12376c7c6b31a8d228d1ee1033e916ef4d93ea104298d033c83d51a4acc41f28d266630303cc5e0685019cc68d25e7bc64de91538f71037c91b7687a9ec8198d11539e53607e984f93590e1faa14298c123117d82861ef946a3210a50be5fb13458235ea2450e4fd2cf723209b4a95e36ed48c1233531bed46dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Clash (0x80001808004400000000000000000000, 0x30a83f7792000000000000000000000) :=
  check 9 8 15 0x15c194fe445de8711a4551b77ccc50891768729ad4e12287778123179c90af926a2450e428f3116e8285cb3504bbb632a73be426325442c4a6367ca1d42143390a108531c6d0b9a9df210f24543f86731885a150f3950922f9728a1cd4244fe0c70b4bcb42a67f10e8d9cc6c0f29721487a1a22f96ec4c3c84fa1c996e83b5bb0f1db2131843a8450c3c4ba54ef04b52e4298c9f979eedd9991510e1ca79779ee7d03cc85ca9910e184254f97ba36dd25e620613ca5e42ed9183f876a151543c6c12e61318ed0c71b444f2a7088984a69e67a0f58da1f431331148d0edd2424382372930bb41e4cf2191a22957d897143230539e61e4b942f50f54a90e14ef53f499a85113cb745084c9ec87132a16ebde069b077a44613b6961f46112aed9181ae067d3b52e236f50394a28524461a5a2c46512136614a922ed6e87ca34484ca3c8359851a950889f2771ed22449130ce4d4d71146d1a1eb1b0618da5b114db7422b333083a9f3333b9334b8433d848a427cccd1143bbdf6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Clash (0x80001808000400000000000000000000, 0x30a81d7796000000000000000000000) :=
  check 9 9 17 0x6f89842cde676ebf438606216616e90b4ca541ee37526894292ad311b236ed3dc7d0dd43840a1dda3eb4d0a12ad30fd087a4dfb31859a6101329dc7f4a83f50a309450edd4ca6c1da13e6b409ef19040bd4b616ced3585b9184e632ed3d5f6890fa9546896bec3d4fd2f8614d835bed3e7d2552e11b4da0425dea770654da640c67704ecb741244ae6b21d12224850b68118c874dbb4469133b4b646c9b09b2da05014393e7d0f98988710f0110e8d8d93efb6e821cc240bb40e131a347da7e92f508da1cc2dd011aed8ad2513374438bf1b2d86ebb41ea8d7088d7698c933588d08d9999c4e5da7a9ba87063769ba9f7da240d6f508da04d6dd769321da751f41f4ceef0cedd43a6c9569a8c1ee67448674a8175c211ae14ac55a642d132320854491626226fd46616f76e84295c8988d709ea6f07aa35c26ea562e0226f748be4eedd4c8dd037b74d7171bafb069bd4dd319f53e046e02631dd3281bdc3dcfad34d8910f58b89f7da343e811a234fb3d44b862a4a8234d6fb7ab4c20e8f98df20919dc7d32be5327a8f53e49f7db7546cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Clash (0x80001820040600000000000000000000, 0x30a81df792000000000000000000000) :=
  check 8 8 15 0x224750f73aa6c242d34651223dea23e068100ca69279dc3bc6c3bbdd361158fbb4f76984082fa25a67491aed3d62e20af73748104cb75d29b3d48d81a2c81898cd50344921808206811fc65ba06ea24ce8123a3de061325f19e2e83099969036e92d12195a2c9e10a837b9ddea202dd74aa4242d33c844b4cfa34c3d4c28d08ac85160498a8c31f778e93d4374ae3d51a8ebdd52891237788923a7d54a6cce040cc33f44837606e92d9172a5f7471f68195c1d28c8754d96e06f73b8ef40c74aa49b9a610289769bb1d2343a4ce5708111240c0cb669823626d354bdd1e63044b4dda0ae7920516224810dd1ee89184633b8224dd2abdd03191ea3a89945a6c8d81820c41c76067dcfc31881a247d2790633c7dde87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Clash (0x80001820040c00000000000000000000, 0x30a81df792200000000000000000000) :=
  check 6 8 12 0x3c98c8c88d7494226c284c63d96c464c6817bc0c8ca2a4293622a638b821e62dd0634483da26330508990846a0632f526a113358881ecdb195083c834cd46388c65ba7a88795c874dba6068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Clash (0x80001820040420000000000000000000, 0x30a81df792a00000000000000000000) :=
  check 8 7 14 0x18d0b1b22223289285da8a83790f390871bc9e997ab4c8c9192260a06334a2dba20b0f07b964c68b0da0ee369450e23685945ef3110f3c9ee8d9a60de2b9a6439325145c85ea0a127c141ba992193a1bb0b878dd3a9dc20cee1ba833786f4388723c8d31a2dd30304c95e3a46423d330110add252f5116445010638da17212b91b37a0c0da8f2b8474de6345c0c4ee227aa061eb3b40cded37b846e02dd74aa403a4c643a14a991844a1ce94199e36089379e44fe22870474df213190e8b3a6060cf4d4449925e028a25db4b8f9bc3b5123e9e4088994c257278ce264a145a1da6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Clash (0x80001820040400000000000000000000, 0x30a81df792a20000000000000000000) :=
  check 8 8 14 0x46810efb20cc6857786eba513548e93d61e671213e880c74dd09a208fa1d24144844cee26673783e9ba205eb431317aa22899ba8e99e1e03a4dd4ccd4ca4f111858749049fbd4ce6341bdc3dc9e11d44a7af71473dd4221503191133a67e87c5cc650dde1bae90dd4cbdc135ee0998ebde266f1ea0aedd748449bc8306ecd61e1bb354195d130de2662641c75ee6354a2c0f64f455125084f455ea3d5137b80c6658c8fa0899aa05baf704cc74f790bd55222a8b12f21a3a13c45696889f68b18caf2103398cae8777b4c90843b4c8b8a91b11a69c14871a621e81828455a654ce6425742dea6e885a74858dd549425b15243c6eaa4ae778f68b74846cc51908d22240c64d344c14a11520933540b74e90612c8a6ca48e91b19375020db0b18436a341863285b4c11d449bd1641aa66290bd5ef03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Clash (0x80001800040400000000000000000000, 0x30a81ff792000000000000000000000) :=
  check 9 10 15 0x4ca1c831058cc4406f41c9a4193d3288847c64dd81a2c20d32116f50fa44c45ee0fb110ed44897c6d0723dea4d20c40cde33b750ea92621ba61439c213c50a0e42828dd8884e6427a91b6ea1d114151e1da83048d426143a22dd4cb9404133aa46ec44a14381b47a99c6f5483e9b4464faa937622874782a50f2301eaa93395c7f43c6c43840d16876ec4532ef102395ba3842a50e9b083708e17a9527d1de26c813c84dbbc5f2050ea11038e84dbbdbb1142841b842047543a84142879986d0daa92850621ddef51037b88777c44dd47a7c26c0819cc8516ed08326d0eef03d8814e53f21709522822063715475de7d8c84c516a901f71933ce5062042332f2fc8513458830ea10e8340c6552ed1334593322a8cbb4464d3117d846bec33a6d0eef07b8987b0833b4ae3dce64221c4188376ce4279360833d9364f46c44a998b95121373706540a0c4483ecbea91321f5028b0f73e8456768b3ecbf2f9b80d27d4f8cf3941c9481a5db3b22e721074599d32a941c8421e6e0fa5f479361164111d24299384ae3dc1c4e6424850270894a0496b849f54c6d06e508aa1c634584863a2051e630fa9b8dbbdea23c097a3cc68108ea05ea7d9faa43ec9b2a65a1f64798ca98dbbc3e8a911e548fb1d40a622043da241f4899ed133988b95baa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Clash (0x80001800000600000000000000000000, 0x30a81df7d2000000000000000000000) :=
  check 8 8 13 0x1210ee43bbc05745bb6420ee4398c9f779e4e11da297173853e8181ea594f90e792151609527cd619d26f5081c7dde709f4184918abb6460e135a548ba2af90577a8309adc29f3bdf68d1ea122878193e111819e41e4c643a45f23ddda3e5f6dd03097cfa3c8911123cc8410a577eb862e0c279046a4ddb174a88b84298e4645a4c46d158f8654999dde1d4242577d917769e421846e2aef8f9f4768f51237797cfa3a8ae9303094c63779c24689095c5f3ca2d3ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Clash (0x80001800000400000000000000000000, 0x30a81df7d2200000000000000000000) :=
  check 9 9 16 0x1ee95309bc778593091b046e833d77c550308fbbcfb8a9eb214483b63f174a87aa3208b90682618aa25210ecf609e6f4da7c508e1284a7878a11ba9f29e061ddee3bc164c64da7da68503bc3cce24c2547a8796ec0cc64999d4e69a440a190870c84c242bec26dda0e176c841db19909843ca15f71b26e7d8e13754e1baa78d8255baa787d0cc622afb085769ee8d8987a9447a9ee61244e10484c6a73c89570c3c12990c54fd21dde7ba843c81e66f3d319ee0639b9e50e22221d42f94f8952228ebe48ebdd36dd8180ef2130bb48a83ee27173e4d64aa342e9151c3133393e4550ea1032c4cd63f4c242b741c32112a8d7a86b1ea61215bb0f04390af97e8f946bdd260ed50c843852a474ed4c8f20f2456434b77953819bc0a2893782f843dc33141cdef5232ed3088c9847d92aed2862a1217686e9da6f7d9ac0766f30a562e23a5d095a1c548577a4c1418fc55de0f5289f43b4faa10ed3d4fa1032f974de89908143a0cf63e94a5e14329445faef02bd2e2e0c2ef8abb4f514d445127d881ca5ea45ddb213ca7da68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Clash (0x80011820000080000000000000000000, 0x30a81d2492400000000000000000000) :=
  check 9 8 16 0xa37ab4c27632115509fe0a20a8d12aa163b1440c40e1a95274c582840e1b0514b6280d68b63c649525a4986140d32c58288287121a6b1126162cb5f68d11208b38c150d1f64cbd53a43443642fb424994ab4d46c108740c609268186340d0e8b25427f2d8b9da21af930420e6095e2e77c6df6a346831a2d035081129d22e6aed0fa1531b4492f15d160c19dce4fef50e21a53a4287aa149d44846c349d3d58236a541ea933888bc6d0a1218da2e46bb44863246bd5122348b1ea7510d309dc7f60a8da6ad22e112a32367576a2a207176290308343a5f1511735b151a0ed9aa0ca182266a7520e9d235068b11247d164e84ad168d60c0c2562a608459263fd2e0e08a8b203152430741a8c4188ca34958a88b049cae2efd45409d459db1f07d4e92a769fd0651c6e0e21a79037cad2681a3582c78283b50681c6c8a840e2b0546a2ca91078286d6292ac75089ac14c50898298a8315a10f357684d512ed2360a8b0c190841a748dc1cc18288312d8ca25077695a62a8df6b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Clash (0x80011a00040080000000000000000000, 0x30a81f2492400000000000000000000) :=
  check 9 10 16 0x1037ac6c0f2578d9ee8f0f776872afe024193b1ca5490b1b7a8fb12176c6cf54aa8c28d1a1eaa31ca1c5468d23c909ea958d888a34a11ca7145ab410f1b8c9ea0a92dbec214e24abd501021d532d46e031147890bd4a1004f7ba0a9b9693623014c82969b7bc64e523290bd55a3d44850172838a1cbf2b903858e588a3c4042fc959d942f58da22991218c840d1647bdc23e42bf08534a55ea88ab6626d061568fa50834a747538a021db31404819cb0b1ea8ca02852620f24d1f603110a15f9ee1eaf72fce21ea694aab4da081c66168f88523c9d98c6c4c4e23ec450609b1cd2b3d09d3892aad038c849556942fb11f72bd412aad90890c6dea8884ec6d2d80cfc0e6957688dc0dea88cc5327b0bf8c81b63303405173e82fe2f01468142959acc4f57685b05fc65433511a1f438c14878c93d7ac0d1e0859a82fd067b8bc06220853187f4a97e232613d45f41823cf24292a4d1ea8d2dcec17f178083d4fb332f9068b1ec4f602234102879e91b018ba6b1b51c543982fe426d82a2a2fd2a11938a2c8f08c9c5164791aa301ce42714591abf5691912a1f71b56ce51508cd36628289590826e6d47c851f4653a119484f6f756c0deac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Clash (0x80011a00000080000000000000000000, 0x30a81f24d2400000000000000000000) :=
  check 9 9 17 0x1da7ac6c1067d115226671b7aa8c990455fb0d44845bd50d096c34fd27a0a894e831dfb31212266898b87f24c777dc348d90d7d932f54a88901ecbe899aa8c26f094cc49a365290a2e9521484822e899ac35463a8819bd0945d0d11742c968d9368d4abf40979dc665e81a3625c7dc651b519ee4852af556b043ee1a04ccc6368bbf445e763d84bcf23bccdf70d4a8215f60da48bec4049a47915468fa85729331b3b4216368a92a1331b455ea4dc9511625612c709784b963e8bbf5422247d0a146c6c1f62af53b4202e5456368f11b7aa6422a8d8684688d2230d3aa244561a7d7283ec548aa2cfb22b1b7aa8d521b423f09729c438926a3095348a172a1a8507a86172aa51a4984cdfb1b428399843d64244493729c51611738a143d4e538a2c8f254da03f4a2612f942852643083f4aa93459c4953dcc42325f1c6864782a9ec7eb947123cc21ec46dca8693c3dcf6394e24352b3151822e3246dfa7dcd422cbf0d0f63f50d2890950b950a262e526f0d54a24276f53ed378ca2221652632ed908590e63a97c85cdc1cd1a9511f45a16fd4461a1270d117110713088b39c7dca9723e4588b8b845c6412e8b3ee33217a822f354497c2f899a2e128512f7da163da553786b055abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Clash (0xa0011801000080000000000000000000, 0x30a83f2492400000000000000000000) :=
  check 9 9 14 0x3c91a7117e46a545a8e54a9dead8d9cc038c853b053944e5070e594afce25cab52e9312610d96890a4d3b0510d36b95720e679216bf17e53c143883ca3c47afcda5393af509093e5a11a638292eb95a87f0499bdea093379c48d729ac215ea0e7190514e7218dbd412d26bd6368bb94e21642d4e2e543572bf56a2c46dea2fd72465111190e3173952244afd8a08f309e56a057213058c9c495236e52128890921295829f272b151a2124260ac505c9c6320e31982ad4f54e9090889d47190a5cbf0e21d572267218491a88ad48c825636715f822cb27102b8ff212ca556af502d63671225ea9481267ba59c48990b955a05f15e963d02ba4e664c9cc1c5ca4bce611996cbd07039ab652e5a58ad0631ce5e49b149584a3404ccbcbe6b6295a0e65724d2a0913b912c52b40c6613c879234e63ba5666bf1ca0e641ce26b2258a223214bc18e66bf4a84b4fe4524c2497289049ccd8a8d11a9556a5e1aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Clash (0xa0011804000080000000000000000000, 0x30a83f3492400000000000000000000) :=
  check 8 7 14 0x41842c1ce71b13217307029cce2283ab526970e50d289389de2530d7c87d1ac43666ef39411a6b97872c1d2d909094fe22714b84ea2403dcbe432d394fa975c84e9c4ad0879f83967e871cc852b8394a321446660eb214a44847b1da544eae4ff070839fe424840e2759ac465a083c86663f9c61272a5d6a12d8684a4d69784cbc9589390c1c8882b66b114852e1eb2112b0d10ae583ccc404f61ed0a39882cac99c84e583c6d7ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Clash (0xa0011800000080000000000000000000, 0x30a83f7492400000000000000000000) :=
  check 9 8 15 0x395050b5394395267b8395a970b507f8dc150d03ec6e0a86b940faed8283fc6dca5a9ee0e082ad67e6320d1e39425d0eb52344492e089729bc4bad64201ec9ab538cd50e6324d5a8b10d44a3613a4a95e0e3083ac64395358da247b24246e0a20b1b7688f72c1d065681214e9532d2328dbb4bf31072ce5212429d8288dca51976c1d6a242e503fc1c89869da435ca95014cfb3b3fad44465a485caad4ba8c4780ae7172a84b5838f644450cda97ab44e499214a97a8992b61a72c1c2430799813cf61ec6d82a02e51eaa9042c1c9ab50a97a827c1c5a9ece2ad39c6d1615a7305aa66428883d4e2532d55b33039696712160e1217a9ca7156a4d2e11a4b572ad0f64bad44d5212b6328ba0eed1094861a83890a550d404b98bb948684283ca56230d39512213210955c95b0d4b856828912ad7296b210f5459ca12e8d5684ba54e55cc360f331ca212895696a0955a9128d0f6ad988b9266f526624284ab4a9278f6e583c6d46bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Clash (0x280011800000080000000000000000000, 0x230a83f2492400000000000000000000) :=
  check 8 9 14 0x4683f9ee0a04de12a34485f4b94e50c655ac512a08da0d46c52b63203da5cfa53c444e88ac7dfa88a2c256799fa2aa382ae44e83d6428b3dca30a349b155a15a62c351a04792b4993679428c762c349d11f4642ba34e54594eb921a6293a1131910995b151aa382b048293d0833ec149d3dc8cc451e07b444be9508da0e2a3d9ca7d2629d5195a1197ba1411a8f20c953684ac14f71126408f9b9b5eead07b8b856a333b4ae221df150f741c650504ea0dee7b8da8d8a0829b5ea8f10e03aa7687194ae0a72ae425e42ad0858c88562890c151907182a2dea036c16327106d8292ac54680e24f7ac842147127bdc9556a6c3958a4a87102351e7131633053d53a03aa3e6ac512ef556a8d82b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Clash (0x2080011800000080000000000000000000, 0x2230a83f2492400000000000000000000) :=
  check 7 7 15 0x284243317bad445812a8d779e46f48421dea56a2c7f1caf75ab04c704450aa9242b5306662544456b2112af9305ee22c215fa629326310aa963afc20e973dd5a25c2352e639ca791caf725572182b91eaad41c235721ed070ed90a1484b155a15b0d99a5c2b43ca565203da2e56ad769eaf71158388abb4fd5cb1d7e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Clash (0x80011800800080000000000000000000, 0x22230a83f2492400000000000000000000) :=
  check 8 9 14 0x4cb14ad279ac2d4ad4150a39bdc8c83eb150a8087d54a243958a09572a2eb52242d6963990ac546810a8b44972a97e844cb42265b171ec1ecbe4b519388e55ca2c11b2922cbeb556cc44b63218a8d16a4151b011525abd62e10126aa4951f44c52d46846c052244b15cb150510e55aa0c469326b2b9334141165f99b96ae4c411b01a0b94f509cc5e0a2541c62a909fa7d72ae4099359348f3e882cac8f262e546b1403e9a683217290904acac6b22d05fa7aa32ad278234d6fd072c54d6c52e58f071ea1ac3d62e9123c896288f2656a1320eb2b13331a0a0a953d5fa08b63c64e50849cdfa72a0a951093884acace6394d6c54688d2243d8d60e5229c48d1d5164f11a26a8923d8a41c045a4a266a234ea1dd2b2b7e9177a9841cb172d50946811a61a0bf4f54a9cd5ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Clash (0x80011800000080000000000000000000, 0x22230a83f2c92400000000000000000000) :=
  check 8 9 13 0x62b040754e913357691562a0c4ac3b461959fe961da8908f8cc549cc1d062548492b62a34b960c148b84377814cc27f8392d2a4769199a93377c547b080b9505266ed9fc1cb6152f703fbb47d21c541fe0a8a8729fdda4ec1c7b418388c28711541ce2730c215b07389fc184fe7b00be95389cd3a1ca7107383a551a4296c1218cd2c73216623d5352562a836285722a9513ab907f4e830a551ac50ef629caad11e0714ab15194681ed8b053d44a838cd495629ea734e96d82b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Clash (0x80011800201010000000000000000000, 0x30a81d2492480000000000000000000) :=
  check 7 7 13 0x1faf5116ad15a2b5eab50a7328e50caf54195a15aed216f55f83960276a0c7aab56b2301fa875f9a6ad3b66a2166521c0653ec6e4243b4c8d1235683ec6d364690147afdea09fa6d0e4d2fc4c5014d9175fbd44c4fe17d0e098a424d4da1c8f7aab56a6d0bf14ee532822e519ad1acb7a8cb196f5226e508f10f65c366a651ea8d019517137e9237aafd5af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Clash (0x80011800240010000000000000000000, 0x30a81d2493480000000000000000000) :=
  check 8 8 15 0x90a0ca125e34a2c031c6d065d3b418cfead72c8c34e7e0ca6312d32b95054d97e40c77c2c8d0458e27f2590b3786308b38b950343a6cbf7a885a3c1373d3f8ae3be16792fc23dcb2f50846cae5d113779ca4d8e54391e98c440d27f23cba0e28b42d034397ef5569b403d542792fe3656c5cda10347bd40738b9e636a10ea388879cd0344d0e0be38cc57ead4584799422d1ef512b3d51ac50d32989ec0446e12ed3c9467aa8434d1348e422467143ab5ca7b04c6667107b88c4cf556845bd4c581817e3e6310b56a06419eb21008f4592e5aad88c4c284c6a3778419c40db05102a397a8411f2f2e91ac53d42470b444c608f96c462681ab5ca97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Clash (0x80011800204010000000000000000000, 0x30a81d24d3480000000000000000000) :=
  check 9 9 16 0x4b46289340e4297234a1096b2e1a4258a12f2d0654392221d1a10f351952f0d24687b165e1964258a6f0fb7aa5e421f671042e5a75a487dc852347ce2975fbe425b2f7c8651330c6f997cb52e4b57e065699431321c44d7e87be5fa010e31c2d7f39485f32d7a9b421287448733d8469244482367287898fef97d87dbe542113259fc0579d9fe267b6990d047cb4f9ae94206590be5f7132470306f1ee76d34b897194d303d9952f2f07f7c8654b83fa249769c847c819ce2f97d8f90f997c8d033ed2e8731844cb4f9038a1df28699425af91d82fc34fd1139ebe4ca97091cb63625dfa7aa22d307f23e6a96a84dae522610e9306324e1a7accc04f1d91e754d61a72c4d2e126f90ca2672d469970d3b444dda86cd412e3da350ef58781966b86994a10f550a248d08999d2d3291a45d1365865c85ea50832c841171c4cb219cc4dcaf90c64986324d0e10d99c85de09643896cd6230d090be672e589a5df6394f50e2378fd396267b0a189913729ea891ea0909963ee53d4e20e2fd0f625b962697698a10559592610b9c9940ca7b19c75a0cd51789be4097c2e8b3190bb4319261faf91ec989f33589c3423f0b7c9177ea3669bd57e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Clash (0x80011800200110000000000000000000, 0x30a81d24d7480000000000000000000) :=
  check 8 9 17 0x1ee7a458287b46b94f5109033cd5092e91af9084cf5f20ba634bb1d8a76844c044f4fa768ed84a8c2466580a1248e0a69c7c0479b67a44bee028293f76c4dcb2f07d518968fa792243e896a251aa380872a340f6e531e5b01629da0229f426df67f4bc8f13d809e5ca48c4b5cb012fd13469b40633f91448e5a8d7298a8905fa2d1a628ed0fa8344c0a66d9e8cb01729ee0a4142026d8297e8b146ef080c8e5a25a7b1128d51b95eb1b11663877c25da09ec0e0a814241468984a0ac71099ebe58acb1160819ba14234f64bc144ba8e062269711328d7f311128d63876a5c1b63e4243d91a1071b84c7d124ba270511a1ed2ea3728bf06d3899444ca3aa9d49890b899468511789b95f2fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Clash (0x80011800200010000000000000000000, 0x30a81d24d7580000000000000000000) :=
  check 8 8 15 0x409161a97729f441426c97969f60e74b26d12e586a3421ae5204faa718265832e130d0c186a5c48e668d7d9095f8435f208986b0484be51a11b112252efb77813721435827c9e4406364b5822126309b31b04f97da344f6461f6264492144d8288a5dca0f626c2264193c6343a247b46c8c226260893acb62291a5c1c4f64483898d2e126891ec236669788857083279ee36bf6388d2224ad82fb097b05f6e532c2030d8790d24687a34877d90f12397c358211b0f123378ca46bed96f913d063608631826b7d90f0d97825f337da1e80c35213c90d025e032f86c3c4b84b9f4f70382a042364611b0f7c814d2279204329ed1321e2024191a266f4b846c14174a697888f9040e46793dc1443df28d65b1d4ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Clash (0x80011800800210000000000000000000, 0x30a81d2692480000000000000000000) :=
  check 8 8 17 0x5aa2c07ea2cbf07116c1a38617ba547bb1c235fa235eaa9042c143d49b3d0f5419368d182fd4a8429829508950bf442b158e0befd25a1ad1af55495c7a8215fa82cac3f50af74aa2e3158e7b046a2c1ec9f2160860c6e0a21a509d431d428506324cbe3da0e4cc3da4d8220e7c8a925cac13d827b2b808ba392e625f22422c9649b058e957e82152afd12aa976854c0482a556a3dc6087d436427b8838d817d27213dcf69507b92e5621526418838d92ec762c4c409f21033911b2790a7717c44a6d2a10d96d1c1eab5316423b4f554854c1c8930434a5c1f5524aa361b3331860a5482c6c8d9acf60c30d09560bd4ed1217c815e0e60c85094ab1526fb07506363a154206160c5c44d1b60b1d2a285da8281f583213e5ea4b4ed0ed4aa03172a56ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Clash (0x80011800800010000000000000000000, 0x30a81d2692680000000000000000000) :=
  check 8 8 14 0x25cc77e8485da7aa1a83a2c22e1a21e7521ef5315f2975681b5fac71214aad446dfa769ea1ee957c96a46cc70f731e666336aa5370b085076cacc70f5a8255eb1b3e552226ad4b8ed3d4046c1e66958684f60e4b61e637aaa488811b0730953334a90f1134bc85da0a943ccc4798c9325deaad020ef542c8721999011db21305178992b056a5cc132c84226ad4065a485eb0f31ad516fb07b0f6954592e42845a344d90e85226976390f7a9da08dc84fa4b423cfb2112d3ebe4ca4b51af55480c3313d81ee83077aa5a07b27c1e2e8b04bcb5eaa95681366d5498201eb392a934f68b5684bcda3d883a3d5a60bd409b91bd65eed4ac843b6624f60e60c5d6ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Clash (0x80011801000010000000000000000000, 0x30a81d2e92480000000000000000000) :=
  check 9 8 16 0xe7210f70348e1a950ee41d2ac50633e807b7aa0e5fa5c352a21a611364352a3b9cd8afb044e62fd4a9ead301cdf6819ac6383ecbf4b2469b31dca8986844d1769bf4e52060d7039199605733ccd097dc352a11346e829512a729ee32ce51ca9b4388695c82bdd8f2310977818ce70d72899a130d4152afb62a340c772c351a0891dcc796c4c3dbec968813964277bd4fa21a468fb231ca3951263c4c0ef0d7c88498dde11b0d44dcafb62a5c3149521ac710d3f52a4358e9b8181f2c51850386b1d9612a7b07e99d2a9b0958783990b2b63b2c7a840d461eb2143d964dc352a10d81886cb439c850365b1c95629e60a0634a8c507986a55261e4ff0f04c5eb0d4a86121a9562a8df63d47a9f41ed0263b147a81e4c65d62a8d2ea7039c6c28dde082c84918378f67998d36064d045c0cf243bbc2467b8183bc3b9170326d3662416429536a6c977a88190372a342367dbbcee1f67f08dd060a8d4aa8d8ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Clash (0x80011800000010000000000000000000, 0x30a81d3e92480000000000000000000) :=
  check 9 11 15 0x3b5169304a952731ea9322e1e6f0a921e953f9168d116a1022e0ef59095212a45952f54db4c88880a1552445ca06f7ac0cf22a4819531b23625b1b7291b014384849a671fc22e5e6f234874a8438430874ac855245bd406591c067a08b38c855a46b960e15a0e31b36bd41eb2f41c9e1fce606d56bd6069524220f09508f5568369e43294287808671b4790da7f4ab94f6242950ee22e4291bd408d8dc05061fd2a50b9413701388e53b4f55083d4aa4d9fcf74a9ed46b50fd7c876a8d1a28d2e69b1c18f3b4ac3e4e62352e10d7ccac3e51a9b4abed46051c0c73829ec31d4628d033d91a9788889c3ca1123509f6a307f1e5f209d3dc1482a86068121a1f6f92848d3f8a1235469507950a0a469461e44ae06242792741e4be4ec0e47053d88d11386c3df2c7658244f67ca6c3e5261fd1a50b2c9756839a54468256368d2b5ca2228d2b6067b0f5418508fb3bc6c2132f31a5dde2071b1ee236737d9067b44489827642717dc1c3ecba46a5dca0416473d8d9f61fc4f5f69195e0e5d0f61fc426364b0e27b839368d4aa8d6ac5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Clash (0x80011801004002000000000000000000, 0x30a81d2492490000000000000000000) :=
  check 8 8 14 0x21a629eabb29c07f4db94f587a546b07db143e5f6e551851b9485458ee7b8fb1f6459c4849366106165bf40e66730838bed46e54aa344387aa1afb51a265385d9f4a7083c85f689cfc2ee470310e17289a8df65398dca0757c9ca713b8729743edcb130fb729ea1f6e52162605f8999d0ebb45a5c4b8cb51826deb2181832c2bc1ca31ee42f521516022cfb2cc85ea8bd050d2524cc1fcc3234a61a8d4ab4c7d844df6973dc8b8777da8c959f643c47becdabb7c895aed0b1f31312189a147e921699465d8d342cbe10f2edf2fb34d0b38bd5160309cd128d07a117699cc6146bf410790becd32cbd52a1f48b046ccd1607187b152e1724a95c4a877999cc3ba5d46fb2560fa572361a1f7393d4435fab98b838bed1708f7da666d0f62347b4b90e8b89aedcabf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Clash (0x80011801000802000000000000000000, 0x30a81d2496490000000000000000000) :=
  check 7 7 14 0x889ee1a7ea548510d4a90afb031d8a72a14729ea7d062c86a64a5cb0d11e1374d4abf60608586a42f51ea86a54428485ea856392ac5658f5091a4257819970d09095e1a951224ab160a07345bd42c890b2d1685098bd49b86a541218699d0a1cc9551b15f679031e32c503da0546f53e87d08c9ed8ec5414e50c53dc343d5020f6f545bed0a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Clash (0x80011801000002000000000000000000, 0x30a81d2496c90000000000000000000) :=
  check 9 8 16 0x32c2361a03ac86324861ad382a2c9507d4b846a1437b1495868957e88ca0e6f21a4650769a2e0ac70c5969fa1fa95458458d27c9f40c23995cf986a540b273338eec57d81ed027c98e1157aa0e86c8c3e5072c8eefb729f40b23b9f4f67cb152e1233dc343db1cf90f53b865bd58e45a748a9177e87d07763c55237a81ea5f7d8ee3d3d80c307455030d03ec550d99a42f57ca55a6116893d44098e0f60ee4b9ee270d1f644d070fb4bc34d22ec973ecf6b9729f445c435f6631ddca63844cfae531d22c526622afd4587711747be4fa1f44367645d16f922a7b69895c1483921729f43d8ab9ece6309f30d7da557e07d9cd03050bb72a0b0d1291077da4617d7e63b961a7d0c77288bc3421319829ca7132d028905fa2e6284845afcfb72a0a41408fa596df682863a1261455a707069c24c7309097da241f47a0bf13398c2bf86a5448c7dc261a0bb5f9f486bedca2125d0577d9c479115389f52a25416e267d32d8ec546a8c9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Clash (0x80011820100002000000000000000000, 0x30a81d3492490000000000000000000) :=
  check 7 7 12 0x699f50a9507eb4c8d42a2c3e8ca1fb39838f6095459ed0ac70c56392a1fa9d2567208d2551717043944fec78a822e2f0501e4e27b8bbb48b9dec55da8408b87c34de12a7f214bb4681ed2a90c35a6ad08d20f1720efb2561a43c2561e8b7eaa41fa9544822e57218388b8a8ef083c152a62c85f60eb1517c22d3a1fd2a5750841d2b0522e22d3a2155a571078685f4e95a12a42a2c7d7e9a5a6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Clash (0x80011800104002000000000000000000, 0x30a81f3492490000000000000000000) :=
  check 8 7 12 0x8d22d12fb099aed16bf07b45851cfcea2fd0ad311a8ca5c909214292b071ee09751ccdf645d763be322561aed0468875da2ca92561e1469508b9ed7611a9585a2d7e04490a5586a2d031175fa55a6fd0429ed4e5d90b10790a1b2343cfb4b817731434bb2103ec1e421217dc1c8b86a8c956983da2c3b4ae3d92e4588525df6a320e41d464b845c3dfa1337dc1e1ad3045c4e424ac4b89745c4d177eaed7ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Clash (0x80011800100002000000000000000000, 0x30a81f3496490000000000000000000) :=
  check 9 9 15 0x45cae0611b031212330331cf69762a9c1ca71458394ed4ba74a12fd8e04ac853b0d13f639167dc1407b3bc8485842a54fa45b1d3a54b95a70708bc1c4b9edca116bf4a845e2a81a2c5f9173daed1a21446aed5222c0df0f699078b9dac74e8971313c92b82a1445410a7b9d913134a61e04596e767b82a354efd05d4a9153b4454be4bb94fa34c1f5f6e545472bb60e628205f70d045c5da631d7efd081c460a769fa152ed3f542112811dd7e95086becf2c520e1e52a3b9169d2b83f60f132ed2302152b2110ae583bec415022ed073edca20e485f6e542a5c8688b428ea04b9c64623c97839f4414fa4861a117137ea15ca0ed434b7073f4082a1b2b7dc1c892da152abf044cedfa25c4497f3b41cfa20ee50fd429074a93a5f0fd4a90a894582161a9512e0869f49d1ec860ee57db4cd20853e817da68b254774ec14455422567d3b848e0a8a9f57ee50977dbb417e858687d62c448a9155097e4b83ca54c504b8f30542b95f607d8aa548a83c92f4b90a46e569c1c4b842cac95a26a125e0a25cc75f817d0a4ea2c7d69bf4f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Clash (0x80011800200002000000000000000000, 0x30a81d3592490000000000000000000) :=
  check 9 8 18 0x2251afb025cc6710c6895fb9423612c711a2358e77b2c3d8fb0f97db94f51f51a1ec81838be62e84a8c3d90f21245cadf242d8e72afc1028b9170322ec71315fbe51a31c8bc144680369ce975338cc5da8b9f2bf72c4dfa0faa3063c8d158bc141172d454fd8bbb422f15425f20792e88d8b9bc2ec258e77b1596a1047845a34e550c4dfa14313658395f68907a9968d7da8546a90cb7c877b94f518b110897c95245b2cde0faed3947298b114b8a926286b94753d5a63e432e167cc34ed0ef889fa3ec96bf516970757e98aa10fb88911629da054be5f64bce5ca5d8981f28b38b9425b0d7cb2c85831c2cda4591206d89b95f212396a1245be5966f1f61f4ed3edca818f9458630fb7ca2cce9743847a2419d8afb1f6e50717c9233ed123f98c196fb4491ea9038bed0972891b9432df6f931832e2efb54a84919f623303223134cdde4cc91b94f9222fb31a5d4645c3f62e43df72d4243ee269187c8fb1f5463795839be62e08f21df713121478e3173690d0ed2fcacfb48cc6e510d998395f2449be260fb44ce2f91b42f9133e87dbe50b38a5ca60e56990f7aa2e8c8a4c3e56471bc8797ca09da504ed3792f133da2d7ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Clash (0x80011800800002000000000000000000, 0x30a81d3792490000000000000000000) :=
  check 9 9 14 0x850254f7214560e7d08d4a92e484484e2e5242234631f5172fa560efb1f20be7b3e5ca22c17cf67c9f52a22f0531c1a6718b838a2e2a05f7d8fa459c626e54682173338a2c99a2a11a7c98d177d916a304cd17151f71772b4c1eb0b0d37aa36668489734d46c78383e656639f44689a9cd2a3bbb48b0155ee8b25df263c2c43d07458fa21271639ca8bb4dfaa10ed729ee2544cddae53e476bde5611a951dcf610a1fa854697cf94583da141ee7d7ca5c215fa1ee427a889bf443cea43dea977c93386a2e16096b94e291254484e54360e0e27b0f67721e1e8b0f612945bd5f243dca4e422ce2e544626971133b889a2e838c64b9c5ca4588d0ee0aa69224e642b948b4aa8df61463d4f68383dbb62e41e1a8b090a2c8576a0e849fa08d51984732161a95087a0ef546907489422463da2e3b276631dc2870f22f073d9468b2f876a2e25c87a2e7b45cc44e62e84bec918c645a2f0738845cf6851218390f3d9128b4ab95a6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Clash (0x80011800000002000000000000000000, 0x30a81d3f92490000000000000000000) :=
  check 8 9 15 0x54a840c254c34ca46bec3d88d262f911627ef91dc8b7dc36267a87c87b32c341ea89549168d4ac3c1233eceb0d0898c886c8e52f596845952fd50a8c7e845a461a54873119769073283dc1dea8b1077aaa64248c11a852f92144a2c11b2d86aa5460733d8214d30991c3420f09869077ec5c3d86d41df645891c1dea225db214ab4c898448ed85a54a714f13878226837ec3c76b4d0a08d4ab4c7a92aa73b5464b47e846a55ea4ec5c08987bf4f546a9d96c70c74b851a4446546488a31ed2e8d8181edde977d821a794a91a85018d1b233edf2a30953c83c975421f2851ec19d4642c551ac7658485362260ce6b42be5970f09153c0c7d842bed0372883c8c1fce6fb32cc63ec226f9226e51ddf6732330350a8c3d890bbce57d840dcb3b11177838a8486a35ca4243b9cb077cbed4685a5d5ac5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Clash (0x80011820200000400000000000000000, 0x30a81d2492492000000000000000000) :=
  check 8 7 15 0x10502265aef40cc62331711943a24f96383f90e09b8acbcf3233ec3c84d9e6062270f7c8f681079518793f838c362a1e489c3df21f4f6c753b14b90f98a88abbdda22e53c558a1238da1e81037c5e4623cda23f1545822e2f3d504bb030a79191622cdac78288bc1453915829fac73bc3158e22f0540a244558af951a840f548a9cd63ecf53150e07ac0e2e7dc8d460f518ac13e446df67f31a8dde2068743cd30fd879427abe443522c145ab421f157e83e61aad4543e54e8b891ce5f61bc8f699faf53588aa9c3e61aad1f615b2344bd546a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Clash (0x80011820000000400000000000000000, 0x30a81d2692492000000000000000000) :=
  check 8 8 15 0x214fe812540d3237ca8c1467991a1e20a7b0f917cc60353cc8cf67f4087f4ac0c0f6799186f05f3c9861e5190a25b23091968cf131132da46a38a86b28c95c1431c3c1367b8ca0a7c87c8f68ccf43d8a30d919e49184da04f69d81b1c7e9ea11587bf4953d54ea9021d16c782845c561a207053f5123e823c7f7eb4cfb4152a10d7da36ef40c9b20a7da54225198bb1d8ac12061831945806169bf5828b4a835aa4850d64ac0c2a4958987e9ea6307b87a54c5819fc1ee3221b138787a9ec3f6270f81a2d4e22c3bdf61827545a1c081be67f2322cc61da95339ac21e5a0858ba2da60fb458f554c5e36570a0bd50d919a6182d321d16434ef76883aa50d3e5f67f0225eaa93e65a05f8698b2381a9d46ad0c182869a1d0a4548ac15424a836a1476a749522a4a9f6a94795ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Clash (0x80011801200000400000000000000000, 0x30a81f2492492000000000000000000) :=
  check 8 8 13 0x205fa3ec2fd1209198d36479c5f610f230e2fb07b278c6bf1232585f99e667da6cfb0d7283ee1a7111211184cb44265a7f25df6ef26c889131135fc44fa44c13ce70d7db958aa302130d7db15462fc77c3485109879f61f7335197ec57c92d1137c9d421f33438fb8997e77913063359c461172bf42c35160a386a2f2311b47a261c47321a899f546bf1461473f949177cbec3ee5e1f43bc9b86bec975180af378ba1aa35f98c0c27dc4d034ba2dcaad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Clash (0x80011800204000400000000000000000, 0x30a81f3492492000000000000000000) :=
  check 9 9 17 0x4b9d666849c448a9c14996ccc5265a5fc2443a9eaafd0852fca743946f5048cfb848ce7186b1425cc60634bbed8a5a8314f73f07b9f8ce9721af98981fe7e18a7f4b8f67c92c95884a1ac518af97d88cc0d334b98d46ef043bb546226389a4144e6388dea17c83e4aebf109388faa1184f63f421cce4dc4ae12bf48cfb39a8c848a344d7e699f68f448fd22647984f9103378ca71224425f281b152e0f634d2e5390f2f2461f68f29d121a68f284f6262fb1faed2d52f13030a24f94787ea227cd4d2ebf01fb139cc5d0929df20bf25a3d121133492d2e2465fc5c7d29cb53da8cb229c7d842646c54b9432f04350e510e27b2264614ef921289435f62470d4452ea304364651073389ec0fb99c24e68951884c8cfb4bafcc6e50d32b8a116a5d89838c4c7aa450e0399c51372a857e09b3d50e0cea7136877d97e510e22fdea9110b44d7e22e84afdca429eaa17c82e83f61b135f92c9b06f4d90f13332c34bf3946b012466758690a5a83372c4c3dc0d0e710d30e22cc350a40d6ab94ba2c0a735c354614f0d394b511b7d90d7696a53bd50e051a9d0e5fbd48b845cc5298984c62f3953b95f22667306f399720de737e8fd25a1f5fabf21d467512d8d877c6d46f51f64440c673269bc7d4390d1cd46223173ed1e53b9512a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Clash (0x80011800200200400000000000000000, 0x30a81f3496492000000000000000000) :=
  check 9 8 15 0x256458dc14fd0aa339238d9157ec0c115409eddaef0206818cc560a44b1c63889afdfaf9081808ed958424e24f101849da671da0718dc260289c557e1095f9c417e718b94f393f5f223c6722a6304099c9209b24becc641c6c7ca62fd44884c8c48e123f54e890fa53bd427a2e398673eafcf6e514e27b155085fb95f27a87d11b5fc541fb2d3ee36f505fc35153f5113e86353821a492ca1df6e544aa411b38c560212e7d818a7040c56669777820cf64bc0420e36f572952b5011309a4a0333053a6e7e3c84dcfe12fb2fe1a03ca6d4f238a844d2e5a9f24b05aa5e5e81a3622286a24f97d98dde1f6f90449cdf70d0892fcfb15246113232fd1586c248084c62ebf8a820d6a3ebd43e83e8e67127afcf648c4c62f153ec48e8b0944c6c25d6a22e2624f3d9c43ea128925d7f117292302fc97138aa327d12386a3277c2407d4dc8cc6358f6a7106454891ecfa8c919123309ec7aa1289a487a9f477c25cb1b041c648aafe2e84838a5c7b53c458ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Clash (0x80011800200000400000000000000000, 0x30a81f3496692000000000000000000) :=
  check 9 9 15 0x5f95ce2e5479de6d11620a7aa2cda0de8b3d4f60e53da2cc75f81b60b0302e4daed89bbc7681f689a49ce0a4c445c9e731ec7db4d7ee547a8406d98afdea28431e2ebf2e62a2d45c91576841afc6b7a9b44c5ca8947aa42268b4550f257031f62067b6380f70581a2a67409cac5538315013bd1e6d20610581c3c206b98298a810c529b94f6a718a82896c4dde1f44d97ec572a5d6a2fc40cbf8a869a25ca86a3d531112d0f68b8791340c81a5c8982842be5150da1edca1166d8a84f516d37c8479b47b0456168b69be4ca4cd1729d13132060a73ec0e56053cae931712b84b946d449138ac1436836c4d0945c26e67449f29b7298e0c6226e53388999cde6d2168986d38be40e2e507c936932b398a493da645c8ac2e265c9ed16bf5087ca2c3d6368f07332a2a454f90678a92d72a2626a10fa1f489b95127c9723e5161b4394de8922c89be50608745a37154288bc6c8a9cb130da7ca0ced47afd52fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Clash (0x80011a00800000400000000000000000, 0x30a81f2692492000000000000000000) :=
  check 9 8 16 0x89c561a0c7473dd2afd4141c4ae1eb07111809ea8f827c7e0e7b08b99817c7b38ce44dc1d1b0f6f52ba8dcab52e4838a37c810f3347e0e8b0a33ea122530745a2af904da8cfa226f920e5f21d16c77e9da08726c7b29a140ae7b42884a1484b1d3619c8fa67154591f070853d83da14c74d91e03993cf71f44d16fd0634cd2317847c6c18d1efb038c54ce9b1137da2a7b2ba8dcaa10256721be669487511f94a5582fd3b5162543f6167d80eb338598c7b4aa5ca308fa5c1be668fc1cc110b4b88560c4c378e6953085c98cd68b8683dad44263e23e8ba841ce3f093d5118384ac1cc235a2c86813e46319ac8b2f8710e257025d2cbe459ae0e04f359c4a13d87b12d3e8fd769f64ce124f44a8c4ec4a8e28b308838632fc8cfb22cd69772ab42686f359da5a8369bced2d5061cb151157a80d65f999f66372c1d1641c3ee0e18c809ad124bb94f94787db94445ca891f6216ed3ee660632f9adca970de18cd605f31c340bf0d444c6e583897cb431b952e8b568750f563bdc4088dbd58e6b12e0bf333dd1635888c1cf92228b9adf6630c776831e1aed3596a15b170f52b5cab58d95d46a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Clash (0x80011a00000000400000000000000000, 0x30a81f2e92492000000000000000000) :=
  check 8 8 15 0x10ef52b4951ea20e87414e24a883bd410f07a592320f1f82c04953d95ae5041cfa8b2f8634783e87d40953010ce0819e914fe9515212b1b425daad8b82368f83c04133458a98dc060e0a92b93a3fc6dea2367f1c55a5f026caf01839ea569edcaa3041d16858688b02ca2cd61126f22d2b0d5682252b0d54ae441442c351644d1f06f3586b06b45a16262125f11f3791f399847f0b999a12894ac355a03385263e6f30a561aad4d8212fd4152a08b83bf55b170f922c9b8aa0a1848499c9b0fb31a5c44dfa0c65f1f4679984dccc7d98d23839ac8b92984a2a7f4ac3546c104567208399c54faf512a1064ac54897abb410744e92957ea0a0d69522a4aa24828459ad2a9b86b054622a872543d80e28586b0445d0a82bf5169d2a572c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Clash (0x80011801000200400000000000000000, 0x30a83f2692492000000000000000000) :=
  check 8 8 15 0x45c158f192b4c51de17f173bd8a4cca5cac98b1dfa4ae0a9504aafcb59881174995a62fd5684c57f1562b942fdca17ee5454fa204e55a88a92a869ca7d1059c8ff1704b4cd7e8b0e56295ab516838c5c8291786a047e87f2fc7b3e8c24556a9516a8c95a10d3f4e52597d7e8ba590d095224b71706b86a32394998d68cc558a7d12a07ea0a612597d7e8b63c4c8c80c67d4a98b3318a4ac2462c661a22a21e1a7b9f5ca7e809b9b9c61281212c522d0d82822d3719314950818cc142629b88b956b03084b15de10995b160a7c83fb145683383099cae9b4a8449367309b35a5c5f2fd8b3304bc8c83933136573897f294a9232bb295244fe525f912953bd8b098680ad99c4e52f901c4d67d0aead314899f8633981fcc73f4b8972fc23e7e574ce9609195cd6670c69712333ccd2d4dc35cafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Clash (0x80011800800200400000000000000000, 0x30a83f3692492000000000000000000) :=
  check 8 9 15 0x1fa84c1c11e4f83a2ae52a4c71073ea120713a93c8b8e58ab1d8a0be451ea7d549ac4485f225ca2a58ef70e211ef55a9092d483c14478730b5399c4f525c5d2a07aa0c3d5066b22c5c8bad55212362a0c8f0c52b48a6b13348e0295842c1d5a247014ad8b090732fad5ca03f4d6f5262c541c5c72c258e57082cad2a4241c62ec51f44548a394fa84b1c81359051165ab94c77b9ec16b1b3982c9d4710ad3097d160bf2b07d998be63a2cc63d87e907050cc5ca54bf5db4b4cd1b2b8256632b1f2c52d4ed1115a9167c90a76b943e4fa45b1def1307ccb61a72810aed12983bd55262c349510d91901449092464ac360ee59984b820f4b2fc6d8ae5204f6039c5d42812220e3071ee0a7687b8b933869f29522e1078ba264f3d856c4d0d084a1a6391c1e661c47305f9c85f42c8c80894bd5096292a5696a7b8db94aefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Clash (0x80011800000200400000000000000000, 0x30a83f3e92492000000000000000000) :=
  check 8 9 14 0x893ec6c41e1b231199da5642497256ef1eae5136957d89712e1ef1981b1c25df695396220536526786825e530d84bed03053c8cc6253238d88dcb4f6212f925c7f19c3f9ec94888c365a446128d98df6ef096c5d421177ac6c8dccc7f3de462272946c12f2997c349192f9492e8dc25f6e556884ab51146c0c3038d80bf0326e36793d92e1ed0511b3f82f91f1b2b8713dc5e0e9520211f098395a8884c636f52064c636ad080a5662849f7072f9013d5093dc48e06793d8a74bb956ac5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Clash (0x80011800000000400000000000000000, 0x30a83f2692692000000000000000000) :=
  check 8 8 15 0x10f20a10a8756843e0a56c444382151598a1cf64b92b82bf60602570572c6e0ea108698e0ea93041ae1e4b84a5eb1b8382e552630c69709531b0666ad5f98e8b12e20a7b81845516fd0429cc8b8db9422cc6c75f982184a701ee06f73ba447c853bddca97085315f222c9743a061ddee19c730e6571f60e6fb40cce0df037e819e070f252fb729852ac15683887ac1dcafb06d7b8f20bf889844b62241cf28f103222977bab5ca4ab14ef012f2d38c64ad255de0fa8702d92e398fc7b05b2b9c6629504b9168611e6d6292b0581810f4a9ef313be071172b056a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Clash (0x80011820000000000000000000000000, 0x30a81d2492492400000000000000000) :=
  check 7 10 13 0x448f53ea75a61164ac0d4ec114e02fa4506c7102a762aeca122644dfa8ca1a40c214fad33b51e40cd30958ab1d4241c434c78288122cc73abb41124295e2e76817e6ad321516224c1081cc4be919125763a74112fb778c104ec662e831152ba858ec551ae43184581ea6d31cb522f95d9463e5030ae212ed77a060c58ba467d98c8b7ca8d42ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Clash (0x80011800204000000000000000000000, 0x30a81f2492492400000000000000000) :=
  check 9 10 17 0x86a6dca6d09b3889b08b36a4453b94c597be448872a6c9122cda3d453b95122446744c8f11643e265388f29dca26d8b2f7c9bc1f4ce10d608c5087a5b2f28e670d8498c21ef5434c619e26fb7c9330524ce751961b1320689c650f21619cc6fb0719987b818389947c9d48589b0410386c6481994e22070d42ae516226919f430626216ed424f99181f32f21c4c6328df67112f7d89797e46116fb89a06650899f70b90896a2c45b061a7eae5ca9711e099a6c7b10b4bdf6889729738c85034584b8be4d9a43d9214d929044e5e4f9897c899ed46223133d444e5e5f1214462681a2d2e717287aa6c22675889da7a97c18d368990323646e4281a6dea6d54ad44e52d7d9093182d4cf130b58983b61b2331a5dca0595c897ccd0b3898c3d875072964e23e8cccf1311307b89c35820f7137ca45161f2fb07ac6ce7170898d87d2d51789a3c630757ca2d52bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Clash (0x80011800200000000000000000000000, 0x30a81f2496492400000000000000000) :=
  check 8 8 14 0xfb728466368305d4ba247d63a8c62872a252e02165f0d40b147d032c350b0553b04428c162842c15ca21aed00838ac8e327d7683ea5d0562b1c25c821d431cf27d29d12e551ae418ce21198890b3d51e6d819ca1168508b819ed4e2143dc0ce54b84bc641db172892eb910140825d02b93140f65d918814b9f67a2367d7a936e551ad4224ea454fa17234dea05d69c55ca7d478889d5463d426c3ebd4ed8db4c2e47e8f4862f84cdfaf528afd0a223011014dbd4b9072b4e02404837a820ccf152166d5c84567a5fc041f46d9eae6228f0409f60217dea07d9ec545f5ca8d6aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Clash (0x80011a00040000000000000000000000, 0x30a81f2692492400000000000000000) :=
  check 8 9 13 0x1193d4db0340495101548f672a3c8c847aa47b80c441c52a45480a3d215481a4fa710404c2431fe362747f919edcb07023c791ece2f5090cddea7d276062752ac11ca1832145907022cf73d83b954207d5ca03153d47a8778aa0e8f54afc13b012e6367d9130c14e8c13eae4f51c49b07f2f89a903395083053a3e93d1521573174583ec04428851d5421d4855c817e0eb9404fb153b44dd019fbd5522463d9318889b0b9348ea3885c9a4711ecfb4b8393c3d60e0775c9a53a4142e93d82a2280c1c7b3e8811f5433909b919110fb0183aa5caa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Clash (0x80011a00000000000000000000000000, 0x30a81f26d2492400000000000000000) :=
  check 8 8 16 0x3b421425cd27c9f5eaa344417e1a07b86a244ddea7d4eb0463825cfb07215ca768f90734592e952141f6361172f1163dbb6268bb94224973e4fa84916c77e850a542852ae5022e1a51285ea08b83c34951f4a172a14ed54982bf18e4b8c725d2a0fa42916bf25c1f60e42c0422c855f92efd72822ca112a3ea3d7ee55483da1423339829fac108b3d8459edca44dfa1f40953ec34fd35b1c2431982a0e2148290a6986a2d829723d3a1318aa26791163dc5c4b8f6c701dcd33514285458fd07b7ea1475077608f70563a740f33d4348a12183c3441e1a8508da2507348f69d7d871266853f41dcd242a751652c1460f1b12f82a1afb1138aa367d92e9184851ba3c14fd024d06373d2670d839149988b3b92e3f51229f1b266fb22c7f839a47b3eb9546b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Clash (0x80011800000200000000000000000000, 0x30a83f2692492400000000000000000) :=
  check 9 9 17 0x3d4ed016b2d549ca4f03ead4d2ef31c142a7729ee964b40f67d14e852da84085268fb151ecb6b545829cfa152a72f92f390b53f85ab954e7b04ec154208a9f49d2b6734b5aa2e0613b21040bb43ddca7d828219ef054ea0c1c5da31cfa1d53a07d4f62a80b949abb476a66459df2f2f83abb4f6a11522a506203330ed7794b40dca27b013b5525f918752143bcd2810d29e83bbbdda418349dcfaa98a81166940c5c76aa40fe819c952e58387f3dad63610a9d25a21a812a4ea4e95aed1da0f72d03dcb49f2121516025d5b2f31cb5de15b2d54ad44b9230fe972988325d12053bb4f64bad55a16aad274850b5a389d90a5e91c149984b90a7990c360ee57dae45a8a122283b94f93d98e1317ab9422ac74184e91542b90429fe462473f3b94b72ad63601091dccce2227335098d5af90975a93a212a103e4c72f99a5d5a088cb6028694c4ba2572ef090ae50a39842c4d4248d6a4b90910ab91ecb58d80fa56ad642869c42761ab983b95f6c50c7628c5226315727d2267b077a24fa9b4b8569ec1f4b68b1161167f07d96a4733115998fec577862974a5ab47d72c6c2e53a13640c5413b21348f6f53e83489b22d4ef556c0d6ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Clash (0x80011800000000000000000000000000, 0x30a83f2692692400000000000000000) :=
  check 8 8 17 0x1f420aa13dbf4ad01ee1a3ec3d0a26b0f0715693a530f53961e0ba3ec3cae7b5ab0410a06332c4d5a7b0b926707908829db075088dc1d523e421ab94aa14910ba21a72c1cf94887b509cc8d8ce255f289aa40ba955483d4a2b50f65ab94f938889aa4ea0c685c84f9042c3666b935a5d5abf4598afb05099dfa08da227b72ad41fdf63ec46ccae550ab58a3148db94215fac704b61a63bf4ce2367d99c21f0b31a2cc742aa40429a6366720e970f542aa420efb99a2e421170772ad57e2543798c4a8c6ef0779966687a2c4cd162332d07f8d846cda4acc666f57784ab15cab50f61ca7d22c4a9ac4aa755a04795c8b23647c2c7b38822ce3394abd4e50909a5ea7d0779b477255ea9d0248e20f66d8cd2cf70c647c85eaad5ac0d829b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Clash (0x80401820100080000000000000000000, 0x30b81d2492400000000000000000000) :=
  check 7 7 13 0x20a2051a5094c044cd52a6f7d91a11a6d5098c0ea6d27850c162a83106455420938a9e4877d8284da449197da868a98c748449d49d82883c14fb8ba0e368b0fd408ef1df1b07198923157d838a7426a8938815513354563275254388893f5030541a8c38831c54122871e4e93890323468839d495046672879a92b1b022cc67146a4611a834a8359c547157d81ecfa710953d824e56fd83a060ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Clash (0x80401800100080000000000000000000, 0x30b81f2492400000000000000000000) :=
  check 9 8 17 0x6ea2abf11556a5c951d2f70e583b1c38854ba5ee3f871639d450c838295210ba5a1c1cb1b3f92f050e54152e930c612e319bb152d4e54393328699b1c935f9151071b2371982a2c4660a0c6bf99a368f016a75829fc3f8798d9ba630f2934591942d2e0bf31a2d8e7b8389702fcc649c64c212e6eca45fc6421cbf31897376673138a2d5afb141a1a32087549f43581aa04719481c53a4093c2250238aa66a752320e5839c4fa4e92a1127508ca24ea7140c150614b989c41fe72810833c92a4089f8fe4ad0e0e610813f9311c481107199a9311c41d4c22da05df151060ea5f3881845b838750b7074191e4340aa56a0919ac142460a2a60f171353a84e9524bd2d355a98f1902460b3f918224e23f8414e2c75f87b5ace42a61b078bb940dd94ce5070b5839226eaa61b330c20f6b52fce20834a8fa6105faa4e53e8b5569c49108925cfa5aa06724c4414ea56b94dd0bf99b1c4c62e7f18f190e51cb3343a2e09731cfcc794aa60f150d6204953087f11256bbd192062a26a6b07296cea4e863c64d671089389fc2f83fc1c38a24eaa94185b20e13538ca6665f1fc1fe0e7b5ac6df6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Clash (0x80401a00800080000000000000000000, 0x30b81d2592400000000000000000000) :=
  check 9 8 15 0x4b425c858ea850907acb542f912a05750ad6622671d7ac84c7069131449ba7c9c5160c77c85744c5df607d449f26ea2c43666fb5480c7311c6669197c254e2409ec38b756a12a7b0fa11a5f549325a863c6431e86f538a2c25449c861a48632fb97a8c4651608772c744286d4ac54455368592a1153dd2e2e4253125dcb1f10b1950bf4448f20f27b22e520f28b22afb8b8791ed32232633f47aa2a4a84bc25cb290734b8793d823517292f84bbec994acc4c20519ecbe69116859f622cfb94831cf6411850b12efb3a8459ec974ccbe42054b766e8b464fd3ec22d1a1bb157a894c55f68cb1c2d5164a5f6e502991b33459437d9230f729046d0e5315089458f7177283db947d8f7170ae1cafb4498c4aa658f310995a8694643d9d41ed6b2904b9e5169997c84e21172fa2c4563e214be0e31f8b9ca7b0993d88cc54ea18494a5c11e4b9ccf6859d43d52e5aa6642425cb2f08ba14759a91772bf542ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Clash (0x80401800800080000000000000000000, 0x30b83d2592400000000000000000000) :=
  check 8 9 12 0x28486c1c97a0e9912311ea920c1bb35a18309ee46b574bdc3f507214c6c7038b748d2855a1f44588b3aab52e0235168525d5a757b98e9307156854c5442cbf0d8381030d97840c360f3310756a4d2e11a9d2b48388941e3220f1915d6a4651523317569c4435f28aa0ea9098ce4be4b87aaa425512ad8a872a1a4ba348a8818692ea983ccd460633ecb41c4d63d44a4e63186335c1d524aa8c235190e7073881ca8d8aa0e8ca427151ab58efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Clash (0x80401808000080000000000000000000, 0x30b81d2d92400000000000000000000) :=
  check 9 8 15 0xdd0e9017e2a7d43c6506a326c10a4cc6d0609131c1c0d73996a5d1b08d968970c66b3760e8da241d4b69981eb299ca0e7d20e7535a0d46fb09b4381067d8c83aa0d131b08a98c2362a8999906106898dbed464cb4c2366321d968587ca6c0e31b3191f51b2e460993cd0c0e68d919c48a822d1b3f11528e470938b2dba4b895042c6d1742e867922add0f20d6a34a91911b156598412e631cd1a0d28937472a5d461322251a6e92e870e6950f610e894692e8c9baa3989c48c88cc6c8b659194b88cc6cf3217d8951ea791ba274f3170792aa646583cc7cf53a89b23e7a97c8a9eacb0a326cea959481970d3c92b2912a9945e62610892567a3edea2926332e32136951f445cf64dc6c2652a7ab2cf3211161f697089659f68d51851a5c17c9751a3494b74ea09546c7d3247c8ab74458f69722b1710a7288d2668dbd43748a85395175198c1e4aa99988f50e53d4ba79909c5a6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Clash (0x80401800040080000000000000000000, 0x30b81dad92400000000000000000000) :=
  check 8 8 18 0x38a2c989ea952128584793d36a1071484f55089b3d52a7b04d91f353be3a84b743bca9368f60b68f02a5073f47c844388747932ef7a9231027b0ef8a80ba7726cc238a1d1706920c250a08f309b4854ccc40c3214790af54a899c543983aa04f245d2a1023a96d0e851154790a23c12ce6994a8f26d08798826984398c2872553227a870ee9526317429ed431b23609d4397c7b7a88f932716e81e642f50484a92fccdeb151157db751e0773d5327b0dd998fefb0829ea5f4280c6611a4713b9eb318ac6d2aa311e1052a42826dde613a84292a792a4234f29090a45d2a7303aa14ee15321266713181e48598ccc96a324228679508e28b2f839536a148422e853087ba148f5097c45c50d468b8e850cc4f53ec14331909ca793dd3271254f61333507b4a89577952715042a65e0eb357ba85baad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Clash (0x80401800000080000000000000000000, 0x30b81dadd2400000000000000000000) :=
  check 8 8 14 0x11b432498d12fb08a90a6344a8450c466426ebec22a45485508de897dc6cc60fb8aa846b375268b22a1ac7f1318aa4289375f6237233ec17d0e0af1b91843a25f66e9c51aa307a0854a9a5ba45446e2b17264f2246750f58aca425f15948798b933313088aa2c851194989192386c551a0ea8d44a8cdd10b8a8793d83d9e49d2128aa8e2f313881128b254a33193b4145c7a92a0d34d8a9e49990818e2b211498a90a10a8ad25de909e542d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Clash (0x90401800200110000000000000000000, 0x30b81d2492480000000000000000000) :=
  check 8 9 17 0x21f2b3ec04a9ce9309959f64cd0f899c48788ec4d3138884a551310f479c4e68d02fe6b09486567da6c9192395a1e25b494c5f689c2c3885fc852a4290f7d839a3c972fe26d31137da124751369bbc2565a0e723849234d812f3993c6396c8e170708eb954607b95d252a8581c52b0987a2612b3108f4f4cb13698699b40e31334d1a8b026c9328e5a6395a26699d444e621c612955fbf4518859e47da8cea52d2a077a2e62fb12d2153598a54ad9090b017e5e7521426d46812565683c8c47b4e12cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Clash (0x80441800200110000000000000000000, 0x130b81d2492480000000000000000000) :=
  check 7 7 12 0x24c41656899ec859a60653891b3551c8c48e921c62642456bbc4850925b4cf28287d98c32bbd469723a1a73d257093da471b04260b2b3da26fd012f3993c953ec4ea21497e9ec144fa8d8280e7131170b23451a6e5b498e83fc8e1307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Clash (0x80401800200110000000000000000000, 0x130f81d2492480000000000000000000) :=
  check 9 7 18 0x34e465741c87a0a91869b2e26424fd839ec5f87dcc6166593603dcbe6242d2f4523a3dbd55a1fc3c80df1b8e9a6791a6bf989ea749b485a5c42ce60fecb3a62632da67b5a816acb2e97f3116a2264b46c1c1cce20b538c1e26698469bd967b8ba2c093091095a9c4fd9a85fbf51b11b3f9272385831a347ec2c82c5e0e3f41ccc60e72b3f87d7e95cd31d24d5fa047cd4ca5f997313a6430b07e9fce624648ce669c6dea8d3681fe4709031c6d099a8213058da1e477ecf441d2339a343d43a66b09919faa320a27b2398891a62737a92342482a360e69839a9d9628c4197f077ec5c3981ce7b23989468992b44d967480cb238d997313a4bf01b6473d8dbd66a44c17f2fa5a5a65cc6160bf5ac240f33d196620fe33cf5eb1b0c632b2da7213da54146653a9167a83d63b215a8899272f4a834e531b2269b9a67ac743f93612a8b9988b2160cafb8da54e606f8dcb4fb8985f0cb7da552624cf523c1fcf29b69cc4da0e93699451bd48308d95931899ea3d506951317a87ac6d213c8479962611e6511af54ab4cf6085c86622164b5a994242b545ab489946fd15a26f3542cca429095aba52eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Clash (0x80401800204010000000000000000000, 0x30b81d2492580000000000000000000) :=
  check 9 8 16 0x109434c708d34cef11369b965224687a361a7b02d50f0d4584361f2f2fd8e25289cbdca9708b878424cb2f4b9095f83a9a4e53d51af92124257e7d886a2733083c2e66044e3a6549d2dfabf26a20f0b86ad4d345871236fb0c24cc89bf5160e28b469093cafc84891cad0d839232fcf6b534d2a0a2cbd1b0946c216f925666fb07191848e12654b847617334592abf63cc48d9d23e825c9e45b4dca074b1ce59ac8c72821e168b3bce54b93527ae57cbec1f72f3886325e951319ca2ce985afc2fc38a5463394ef3d827b941ee628b4bb4cca3ec5f9f6c71f291a547db943edf29b1f2ef07ab2c659ea953bce53d8e54bb4cf208dc74fe42c17cd21ea5138aa49543c8c8b0899c6961c52a72887a5444e968b858658e33144c38a54e5699ec2126344dca11d31ccd1345a5d6b211f20a23d82a6466b4398d1a3c87b69863a5c7d81cd0e74cd58e77c344251a42cef44df68787ecc66af9328f9216fb34c46aa454ba5ea91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Clash (0x80401800200010000000000000000000, 0x30b81d2496580000000000000000000) :=
  check 9 9 16 0x3961b2312d0a31b3e5ea1eb1b1464392b077da0c04acb4daf58db4c08186a4323749ea4a81c60e7511d74a0ef510720ef53e4e290a565abf07d48a3422d7e11707484cb858485f68f32dde48c45c1d360f6831318990f3995248d372f07d92d1626c246432792e834382471d1eea220d52e5205470709190d023c83dd2cfb45848e4243a048b84b2ce201bda69b3c80e331699e5966d28c970d3438ef34e624c434e623db2e428b091c863683aa5ea0a9419171b21a11332946710fb51bbe632f069a6cf23f8ae1170b4386910b4391e3f91a06590a1c7f23da73130817ed38583293721236361372165cc469a1610e9b65bd4e26d21615cda348f56986599417ccb2343cd310997afc46e16f53890910b979970d409ec2a407b95d2e730d424e242d021363fc8c5f9ec4251b1742c388bf8592384c3663074a8879ec3887b3f97e041cc4e2bf858cb4dc848587f23c2f98c545467b07b84c34e21fc247352b92385833a6cd27a9b40cb2d389ea7b90a540a34a906699082171398c84da0968f4bbbc10b959c61a1064d9eb2390aa5d2b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Clash (0x80401800800010000000000000000000, 0x30b81d2692480000000000000000000) :=
  check 9 8 18 0x8bc1c20e6345ccd213dc098a544592af9a592e713dd4254bf40ea1ef137e9ea83be52e0f700d27b1e9966a7abe4ee9711326a3de62f922721328184ca97509ba8b2555a6383186342a2c4861e242e9121439428545ad4c71ba3e45ab751603098cce47ba5ee43431b758ea94dc2c7c81e6161c55af94b98e090bd5f242c3c97026e430f42886ccc98c4d2eb5046be5ea4aaa409554c366663c1c899078687abe49aa861e4bc134959cc2c1c52ea990ab51606146c351302a4d6f98398e09d46ce4a98ba272d1f221a9b2a65f2151bec918548717cbd454b763a07b5aa540c72144cc62e1eab52844c56a9503a8319e52a3687ac3d21425166103d616633aa5d42f931c7c845826e471d9696b21205ea2041852af931dbaa997847426aa33d83da54874587d4bc4df242a85fa0b599cc4a125e3d40e2553d4a232ce4f64dc4d44d2f2116a11f8b9ecdd45a5425e42a9131859f607132c84f63740e27b98885cc5ba611ba9745b1d5ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Clash (0x80401808000010000000000000000000, 0x30b81d2e92480000000000000000000) :=
  check 8 9 13 0x4d9077dc34858fb86b74d30d328c9b38a4246a541cc39672f937497438859cd2a031c2c72bbc959c994799081e43a8ae7b9ce468d08d9d6620cb357b90e4ab74236e594a1a0f9329ca71438734a822e726590bed360739092153bec7c8f71ee9b3a87f131849cd2add658468cb3124279394952428921e12b3184a3a48b740e7359883f9e43ca541e6427543cf61314ac6d0f475ba9b0ca3942166397c7cfb2e83a9cb2f3ca5da6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Clash (0x80401800000010000000000000000000, 0x30b81dae92480000000000000000000) :=
  check 9 8 16 0x1369509110b499f2956ebdc07f89bdc18e369b6e9f68b24245c2851321459ee194dd4a890a548b4db4c2628904f449160e71b039cbcdaf52b4d20e6713da541dd0ea990821d4212a909c55a7b225ca03c90e6d91890a24dd84cbc284ee0f55499c7f438449bc6e912692352b1b7793101ddca45d2c8550840ce43ba152a7b1317a8858487787f1f677256374b0f607b8ba547da2e62415eb3990a24948718e84242a4e31d9999c7f21ddedd518486726311611a7f7d8dd41c6c10b98cb64289a1af70899c87b3990b0773d49e7b4a90946dde6eb4c419213984aa24919067f778631122265a82c84ef45886a0dee1312ba242265e4ecf69508ec844249e3c92b313689512f98c2512ef69a6c4a8431de46a24dd0d2d348c448224a177c8e3a4692a7f31884810b0928c8cff4b073389ee246773dcfe69a0420c47e42d33749e1ba9b234d342a2c25b2395a2e123909fc90a2f1b3dd1221b093dd1b6ea54ae0f79ac348fbbc898ef7a883a2d423bd126ec742373177a1a8d43a8d96b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Clash (0x80401820100000000000000000000000, 0x30b81d2492490000000000000000000) :=
  check 7 8 11 0x10e1d33946a0ac73dc44df644c9512a8d5d9eead0815d8d215a4ac55de18f4148c8b877a548b8abecf2a3041612675d81ee0afd22a8d2751614661041a34cebb022f2333a341d6127f5d9ed2a075234958acfc3da2a3c9d24aaeddea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Clash (0x80401800100000000000000000000000, 0x30b81f2492490000000000000000000) :=
  check 9 9 16 0x12d454fd2464543969654c8ca222b233da8474874cadde1131554b749790701dcea56d0e2ae538a320a130a54e57eafc3bc3b9dee53e85fb941fa459a9caa93bd5a9704cd167bab61a12a729317ea758f0b0e54b8a91158990e8b25c20e4721611b0d99c5472a5d16bf5681d62f1520e3761a0fe1f4ad9fd0c17f3b8cc362a8b0ad8a9153fa545684a50205f459ec698ad0ce24b820471329431520e973fb9472897c644be1b3330886ccd2e0e545994811129503d945164b92aad8abbc1cb073a91522a72a5d5aa951bec82905455024248b92d3da350b4a822e2b0b72882c5c204f6e5040c160e77a34082c5d1b0733882c4c409fc8b3da55fa48c3a9fc4bbbdd22544aba4142e53a8235063aa852b07548284e277a04a91425497c7b0a121b194087297d525f98f0718e77952e90ef7d9425f884a3c394ef38a5d020717e9de97639f445454c1df60f6fd2057e1532f0a91fe465f075919ed42955190708b38b94ef25410ee522ca26f0a9254ba8d051bedde0e32372a5c30898c5c20e7528c351612f329317e9c49572afd5abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Clash (0x80401800204000000000000000000000, 0x30b81d2592490000000000000000000) :=
  check 9 10 17 0xe2a304c65e90cd4e2970e63382f922cb51a84436130f09722aa3216cb33bec23612bf084cbc1fc6725e7efb22a033ce5f7150719ca5e42d32e8917492f0677cbec97b4c1f28d33a8ce905f2465e217197493f0cefb51a5cc6ef0e20e2fb439420a24ba3410f3189bf494a2ed35f83ec8442c242697cbece28726a1427125df6a31fabf31b941f41f5de98a34ba17c633bdd20de2fcc4898be975f8cb06597da63792e25d1a5d07290b7ca0e510ce83a5df6870e58a8fd7c89746a3234c10e3ad2dfaf9097b4cfd288839cd1ae5988f907b8589897c9721e5e65042ce4a31990afce221c21f2f7c9bc3fa34d3488fd3bc252650cacb41e8a44d31135909de89b2d078a9ea5d1de242654ba0ee93941cc761cc7b242d3063909a67d2f822c84e50be72a5c6f1173e4a2fd0fd7c88d72c1ce2bf50a2c1de713387b09099cd34111e01d62b2f869c5311a4be1c4f6656981fa699cc552146134d046990b34e421a67530857052e12698ee6289885959165f11739907459ece2655f8194e67146a5426cce12238a1e2a44c717c8519451a046c365f1511a95698730ce7508d1ca8f398ea1165d3a4de510fe39833a8ce27282ecfcd33a97d42a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Clash (0x80401800200000000000000000000000, 0x30b81d2596490000000000000000000) :=
  check 9 9 19 0x12b3ecc67501ccbe38cc4c60e3351ed1ae5095c24e28aa0a2127b46a5442656899197dbbc8483ecb452c6b0946a1601c6272d3da548122a8285f9c5164541ccdaf517e7d02fe567123d511ac252a8d20b198b82fcc72d22df2247054244560a418a32fce28d047afce29b0718aa3b0b72c1c4751a41e12698454e2bf44d1606997f3138a2e6510fa48975184765698cb57e899d5f22571d036cc65a45c4c1f65689a8dde08b4ae0f1309731a8c9983696c288ea719583a9c436839964ea82cac83a2e268bafdca22a17e0b32d959d4ef22e27311de3bd2b3d92b22ee522e0e7d25225b0720e11f0f2fe56f934e2e85c252afd1ea3d45187919c28cbf099187ea8d0983cad2a1021f43ec64653aa5ddee9041e12753388a9fc3790782a35162273545422b3531a8c2165f319a626cd33c8fd898196467dcd546757c84be171522a3ed468d2128a919454f23ed46749d5de1fb2b2123edde4f5316988bcb5fa4111a8487ea12471faf93fc1c0fe4196a4210485889bf51a7f03a99c828f988fa6d08d91846cc5a61ded34789e9fa3991b2b22cef1ded33f9ed2acb0754392a2551a0e547c4c4787c9c5ea9550841e32830752e92aa17e83f839c1cbe7a87a99d1a0fe413d52aa15190712b33867839074aa85d2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Clash (0x80401800800000000000000000000000, 0x30b81d2792490000000000000000000) :=
  check 9 10 15 0xdd0fd1317ecace2951dc38a2c103192a8f50f98ba547722ce2fb1161165f08b7abe4e24a84ee3286b1c8b6eb4c8590b4b822c10f4b89a5d157cc2c26b1d266e52551598b4dfa25dd24d422f4b464e208b2fd2d1b070771ee3e4eee59587c87d468f74b4a91545bf41ca979a87cc4d191318aa2e8cc1ce220a8ab949d22d1afb1154a9ca31844c55161cb317e9f6d351a841137b897d25f2774b889be489c8441e1a113a594e433321225e639084e656909c4a17c90f0f0f9484a625d133f4f6f74581c50ae51ca97097978f60c30b2352a098c55ca4be433308a9948250c3ce28b7d88aa54838285ca7bcc41c52af97ecac25dca05f399c48d4a9ec3dd1a38890a24a1112718a886a3431a24375ee7142921032c5686711eefd3ba2c4a822b333b9c46372916fb5190b1463d88a9d44b8a25f0a331a5271978234bea31ecfd8b9310f65197e1a8b044a34c2273318b88abd44a65e6590a544be460f73b12945d0c31cbe2a4ee2e22c30a561a263210f646c5422666957db95a6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Clash (0x80401800000000000000000000000000, 0x30b81d2f92490000000000000000000) :=
  check 8 10 15 0x50e2a77905070869ae328d033974878aa841431d2362e7cb7412a419f91607cc35164a905078a8778fb448e2670e2953f420efb8aa2d1a0448eb159a99d09048bee2a8b50850be5baa312942e6223a735092a44c045ca6974389a16f96ebdc1153fc8e427b9310f5908718ac8d464893b129399ec0739a956328926e8c8f5464fb4dca31503ddea619d82fcbc8d8a922184184df2f04ee626124696f73dc34488399ec2866a89297159088a9dc8c919a1a764551a5f51c5d160919948d8a9c4455ba046a2e2add98c5c21a7b328c244c852a08931825271919fe2b214248a80f7298a9948d388399ec8990a541f7158b819e72631dc474909de7e4ac5646a377b4c1c44db74c6075979ac46a55467e9d2c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Clash (0x80001800800000000000000000000000, 0x34b81d2492400000000000000000000) :=
  check 9 10 16 0x47b155260895212ad49bdc7a8996e8dd918f54995ac7060c55260a99cc550712a4858a80c5d460c1728c103ac5616216f5318e67156d0c182f538a469b22e2b43162a83a2e6b9d841ce29d4040be86ad1218388d60b15caa363bec62847d3610e8ba849d4591747b95fa22ef504d4db1f475ca8b11a72a6d8208f959cc2170929a5c2826ec7e6a8884a5cb1f7e8438e6a0b74127179887107328a84c18fb9422b0b3c8e2126712a449a34e6504dd4ebd686049a366207346c7d4260b9424d1fa189bc7d1585bd411a85cc5ea0fd8fa2f3138a22dd2982a50b7a9348eb751e8b56824e2e4cbd4f73744258a13a629f462a65bb2b1ea306126e96c7a8c18486ea743955a7a9baa9212c53e860bd4fd0dd88982c54c9ac13a891172f9170a260c7ce2ad7294113738ab4a907938b05ea07ecc55a4c8fd4ec7d116ea2d470310b7e84bc7442e5a8eb05ea72845b949088ebdd8a6ea65520f509d80c5c376229925cec0dd7ba127ea647d629ec225ca7b87aa2e7117c8b93d3a60a2c11549cb5219d8112574ec5d2f72bed46d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Clash (0x80001801000000000000000000000000, 0x34b81d2c92400000000000000000000) :=
  check 8 9 15 0x23a729fb030729eb33458f56392afb0658cb4ac8d1a0e546a3c41dca8680ff2d8ad0dea9503ba64ba0e5388d284a565341d1a4eb15f611ec5045e1a950fd4ca1a4eb15de7707da3d3a086965f7154abd5a6a30fe1ee6f4d8c55183d6167ba4ca34b9961ee6f1ee9311a49a2c4853649884a6def0332d420f3150798aa5c3f814d1a4a9164dd2f3308d299fe2a4541cce28d62a8c252126711fd464ac5517a1915486161272107146a8d8ae509b459372168b9987f0fe628ea9751897099c1d8b2163bd5f6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Clash (0x80001800000000000000000000000000, 0x34b81d3c92400000000000000000000) :=
  check 9 9 16 0x10b3743b746ea4c0954c9fc0713aa350e8b028a143fa5662889433d6ec0c778389f41adeafb4685066f1f44488c252313588bedbaa30cb0274d683389216581ad067d0cb3ea3546fb0456773351b4dea7e8224faa30519f68acb1a63ed468190e7e93a1a69928dee85103658fb5190a43bd5ba3dc21dca7ba843953245b742469b6ec0c2465184cd2e06839d414e7981946850def56eb2c42e4242cf68391145d15a1850d0e83a841cb432790a79242a710e1d62221e46dd4d80eb2396b759622a8d4cc7908bcc686e511546b2c8393588952dd51bed5ac704c8934ac45ba508c77d85084c8814aa133d3fb74215bac7658a3072c1d2e63921658f520ee551bec7a8f78ea42434fb518ef133859dc3be8228df689021b3328a3c3ea65ee9b8883eca2a303ecf4bb2140d96d308f4d9f669893659eea11237b840c75a63ed46086a8df64dcce0e8183dd370b7e8a3053a2f3135c0cd365b755212149c2ccb20609939bdc7bc0d3665a8410950c849d090b94e26b4b98e65838c2444883c84e2e51ca12f090638ab94cb38a228d51bed5ac5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x80001800000000000000000000000000, 0x30a81c2082000000000000000000000) :=
  (branch 100 (branch 101 (branch 96 (branch 81 block0 (branch 83 block1 block2)) (branch 90 (branch 119 block3 (branch 118 block4 block5)) (branch 88 block6 (branch 86 (branch 81 block7 block8) block9)))) (branch 105 (branch 99 (branch 94 block10 (branch 88 block11 (branch 86 block12 block13))) (branch 81 (branch 112 block14 block15) (branch 79 (branch 96 block16 (branch 86 block17 block18)) (branch 77 (branch 112 block19 block20) (branch 86 block21 block22))))) (branch 81 (branch 125 (branch 110 block23 (branch 118 block24 (branch 112 block25 block26))) (branch 129 (branch 112 block27 (branch 122 block28 block29)) (branch 137 block30 (branch 112 block31 (branch 118 block32 block33))))) (branch 77 (branch 129 (branch 112 block34 block35) (branch 125 (branch 99 block36 block37) (branch 99 block38 block39))) (branch 125 (branch 69 block40 block41) (branch 95 block42 block43)))))) (branch 94 (branch 93 (branch 112 (branch 86 (branch 105 block44 block45) block46) (branch 114 (branch 90 block47 (branch 105 block48 block49)) (branch 116 (branch 90 (branch 88 block50 (branch 133 block51 (branch 52 block52 block53))) (branch 75 block54 block55)) (branch 118 (branch 86 block56 block57) (branch 90 block58 (branch 105 block59 block60)))))) (branch 105 (branch 95 (branch 86 (branch 69 block61 block62) (branch 76 block63 (branch 71 block64 block65))) (branch 99 (branch 86 block66 block67) (branch 79 (branch 96 block68 (branch 86 block69 (branch 76 block70 (branch 71 block71 block72)))) (branch 77 (branch 86 block73 (branch 88 block74 (branch 90 (branch 96 block75 block76) block77))) (branch 86 (branch 73 block78 (branch 49 block79 block80)) block81))))) (branch 77 (branch 125 (branch 99 block82 (branch 75 block83 (branch 69 block84 block85))) (branch 129 (branch 90 (branch 116 block86 block87) (branch 83 block88 (branch 132 block89 (branch 153 block90 block91)))) (branch 90 block92 (branch 95 block93 (branch 110 block94 block95))))) (branch 73 (branch 125 block96 (branch 129 (branch 95 block97 (branch 99 block98 (branch 83 block99 block100))) block101)) (branch 69 (branch 125 (branch 99 block102 (branch 95 block103 block104)) (branch 95 block105 (branch 83 block106 block107))) block108))))) (branch 88 (branch 101 (branch 93 (branch 118 (branch 99 block109 block110) block111) (branch 81 (branch 79 block112 (branch 73 block113 (branch 67 block114 (branch 43 block115 block116)))) (branch 83 (branch 99 block117 (branch 123 block118 block119)) (branch 79 (branch 105 block120 block121) (branch 77 (branch 105 block122 (branch 129 block123 block124)) (branch 73 (branch 99 block125 (branch 105 block126 block127)) block128)))))) (branch 93 (branch 116 (branch 90 block129 block130) (branch 114 (branch 96 block131 (branch 131 (branch 105 block132 (branch 84 block133 block134)) (branch 136 block135 (branch 141 block136 (branch 151 block137 block138))))) (branch 118 (branch 131 block139 (branch 141 block140 block141)) (branch 122 block142 block143)))) (branch 105 (branch 96 (branch 110 block144 block145) (branch 95 block146 (branch 99 (branch 81 block147 block148) (branch 92 block149 (branch 81 block150 block151))))) (branch 81 (branch 99 (branch 125 block152 block153) (branch 96 (branch 125 block154 block155) (branch 119 block156 block157))) (branch 77 (branch 96 (branch 129 (branch 90 block158 block159) block160) block161) (branch 73 (branch 99 block162 block163) block164)))))) (branch 82 (branch 96 (branch 112 (branch 98 block165 (branch 122 (branch 105 block166 block167) (branch 92 block168 block169))) (branch 114 (branch 93 block170 (branch 81 block171 block172)) (branch 116 block173 (branch 119 (branch 122 block174 (branch 126 block175 (branch 138 (branch 86 block176 block177) block178))) (branch 122 (branch 105 (branch 99 block179 (branch 124 block180 block181)) (branch 81 block182 (branch 101 block183 (branch 93 block184 block185)))) block186))))) (branch 93 (branch 112 (branch 101 (branch 99 block187 (branch 84 block188 (branch 119 block189 block190))) (branch 126 block191 (branch 86 block192 (branch 81 block193 (branch 76 block194 block195))))) (branch 114 (branch 90 block196 (branch 105 (branch 86 block197 block198) (branch 125 block199 (branch 130 block200 (branch 80 block201 block202))))) (branch 116 (branch 84 block203 (branch 119 block204 block205)) (branch 118 (branch 101 (branch 99 block206 block207) (branch 86 block208 (branch 81 block209 (branch 76 block210 block211)))) (branch 119 (branch 126 block212 (branch 101 block213 block214)) (branch 101 (branch 99 block215 block216) (branch 126 block217 (branch 131 block218 block219)))))))) (branch 92 (branch 101 (branch 118 block220 (branch 112 block221 block222)) (branch 81 (branch 125 block223 (branch 105 block224 (branch 129 block225 block226))) (branch 105 (branch 99 block227 block228) (branch 73 block229 block230)))) (branch 98 (branch 83 block231 (branch 86 block232 block233)) (branch 99 (branch 86 (branch 105 (branch 79 block234 (branch 81 block235 (branch 77 block236 block237))) (branch 101 block238 block239)) block240) (branch 90 (branch 101 (branch 81 block241 (branch 83 block242 (branch 77 block243 block244))) block245) (branch 81 block246 block247))))))) (branch 112 (branch 79 (branch 101 block248 (branch 105 (branch 90 block249 block250) (branch 125 (branch 96 block251 (branch 98 block252 block253)) (branch 129 block254 (branch 133 block255 (branch 95 block256 block257)))))) (branch 76 (branch 93 (branch 84 block258 (branch 90 block259 (branch 86 block260 (branch 80 block261 block262)))) (branch 95 (branch 81 block263 block264) (branch 96 block265 block266))) (branch 73 (branch 96 (branch 86 block267 (branch 83 block268 block269)) (branch 92 (branch 101 block270 (branch 86 block271 block272)) (branch 93 block273 (branch 95 block274 block275)))) (branch 70 (branch 101 (branch 93 block276 block277) (branch 93 (branch 96 block278 (branch 86 block279 (branch 81 block280 block281))) (branch 105 (branch 95 block282 block283) (branch 81 (branch 96 block284 (branch 95 block285 block286)) block287)))) (branch 101 block288 (branch 93 (branch 86 block289 block290) (branch 105 (branch 90 block291 block292) (branch 81 block293 block294)))))))) (branch 118 (branch 79 (branch 92 (branch 101 block295 block296) (branch 95 (branch 105 block297 block298) (branch 99 block299 (branch 90 block300 block301)))) (branch 76 (branch 93 (branch 80 (branch 124 block302 (branch 114 block303 block304)) (branch 86 block305 block306)) (branch 95 block307 (branch 99 block308 block309))) (branch 92 (branch 101 block310 block311) (branch 93 (branch 86 block312 block313) (branch 95 block314 block315))))) (branch 95 block316 (branch 96 block317 block318))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = false) (h91 : c 91 = false) (h103 : c 103 = false)
    (h115 : c 115 = false) (h127 : c 127 = true) : Goal 196 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 196, (0x80001800000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 127 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h127
  · intro x hx h
    have bits : ∀ i : Fin 196, (0x30a81c2082000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 115 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h85
    · exact h91
    · exact h97
    · exact h102
    · exact h103
    · exact h104
    · exact h111
    · exact h113
    · exact h115
    · exact h120
    · exact h121

end OMA.APpair32a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair32a

def c (i : ℕ) : Bool := (0x4000c030201003020805018004404a02600100a0304008100 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = false ∧ c 91 = false ∧ c 103 = false ∧
    c 115 = false ∧ c 127 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 195 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 195 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 195) (d : Fin 98),
      0 < d.val → a.val + 2*d.val < 195 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 195) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 195 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair32a

namespace OMA.APpair32b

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
private theorem block0 : Clash (0x40001802802200000000000000000000, 0x3028140000000000000000000000000) :=
  check 9 9 18 0x2349505cba425572e5279ec285da62be47c8612448d86a32dd11a3162284823652e5868f58a8e51da950e211186b952aa9678e9395116eccc3da2e07167aa49f749ba31499cc40e69d48b7474b3dcb1b095678809941cd1a42a84950853888fa2d2acf549ca6e811aa18ba2c5090567a2a6ea5437439a552237572e5045a35423b92a08d749943a8751c5169567aa636e710d54842aa4e208b88aa52a12b0d08d4f916cf8d9f2f70c510ae13fd166e80c27150bb402bb848ab9316567b9eccf3752a8b810a8b5088570c5446b3d520eadd1ee1528fbdd1647b140dd8f93ce29d08b1ee3e045a64e23ab15ba2a5c224e7b03a96cff509ddee957c84a90a8b11610b114ab141da7095c8b244f6b908ecc4f93a90aa972c4c1ccf20e235cfd1a10a4aaa42b88d25552ed27cf58a8850e15cb9415dc27a9da39c72bb4e11da7095d727b8e562a54f6fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x200040001802803000200000000000000000, 0x3028140000200000000000000000000) :=
  check 7 7 13 0x1323953a46bfc38b9c0bac5255ce878437f8df3302353af59ac2c3b81cf354697cce0dee10dea10671c2a11cc9a10e4d3b84f419450b150ba0e1418ea994a84cbd4e54e81bceb1d0749766288a647ab250ab309a05f3989980972651013a6165c9dd1a38826ab37b9c53a1d270c944d5c2b905c8e475279dc889c50a0e26903493ccae11d48d0445ce693849e0e73493c5f216e13ba652acf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x200040001802802000200000000000000000, 0x3028140001200000000000000000000) :=
  check 9 7 17 0x1caff1ff0b21a13270a852a728ea2541752246934755e85d324a1629ec2353a5c873a753264b74071859746f5e9424c992b309f3883766a4a9c53a72b3c255c21d2bd314957384aa84c507b3fe3e85af662010f3170a54e274af4c9598b9325ba6798450833d1ab9314bd0ff6e99e59a74a1338cf0278bee74acac73935255ba87c5cbd1eeb33887baf41757a5ca442cdee73827b9d8a33d7295059b848d4a98aa13d8bd09d2f5fe193176ea1e7b84ec5d9e3dd6671037a557a6291a5c870a54b3509ee967303db8572047b857a7911eb94a81ed2abd2e5220b32eb8433873c5cf68d314c950c540f6695e8c54c886a6420dd2bd324a2374628b34a9d2bd2e4c93089504ca54f61ce956eb14c92e62212a9d2e4c91ce7baf4e2193352541ea8d2644ca562e7b0c97a9ee6d01ddd25d4c9927bacd4212aa12f4b90de2848d5c93211ab95e9926d17a5c87901950f0f8fae4994a9427b33dc285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x48001802802000200000000000000000, 0x200003028140000200000000000000000000) :=
  check 7 9 17 0x4c4232a9388e541b3c11938a749eb317a13b1d3fc7fa65f259c4c0e29d192c57c89d050c65da4c992855983a93b312f4106e54e886c94b90ea859dc87a327154b3c1d209a5d2a542ed23a88a64c94297a0bb1d0329754238bb53a0915490a3b1ccea0e2ed0e98ea14215ea1d4e29d67ace6667142122950694a922bd0ed5e9d44452ac527880af4a1314c23142658a952843b5424aacd0a7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x40001802802000200000000000000000, 0x20000b028140000200000000000000000000) :=
  check 9 10 16 0xe250b14b31423149e7709d6e9729c885044656955c8c27b7087b13a1ed2a5caf4a90712f91e36b84dda383768e45e864f17a12a50934309dc2da1dc27b8fc4c1dd664048c9d217ab3809425d08cb3cb354c440c58ad349e8f8b91d0bd5985d6ec444287297a6121662548144ba852e48f8a91f1531d4441931f2ea142e99d66ed05f223312e467308ed15285254bd8a821cc2bd222994bc6759b86260da8522ae13d48a82e4ab1576a3cdd0e1868235d3356784c97c10a99325ea5e9c26759cbc26acf388b3508b34565e1431533d1e1434694259a825e9bb3574c5e163d4e511a4ea126725419e565e85ca148f729b42e5424a8a9285ea2f5cf1507322e712151a22ef54c886a357247992dd010b4127bd62e8682362ee95c8e51318e88d8bba50d54b3dff331fe0ff54b94e133876a3cda0e12865e870b95490108546ae442a85c27a99c2f5da8f8a88ba64548bd88b94c9042a84ceed59813ab32e850be5c2214469c41c4aa155c248a54f6273d41f27b89a1e3e1431713264acc11e614952a0b384cad2550972ed0a1c44c9959f2e18588ebd4ed2320e134a14714aaa41950ab9046bd53a548f54c97c0eaed599ca232ed395521da8d5c99c1664f7ac2d9f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x48001802803000000000000000000000, 0x3028140000200200000000000000000) :=
  check 8 7 14 0x4190f0ed41c4ca64f08387876a0e26672520ca9912219d424aa366a2260eaa10e641c3e37357f8144ea8509d50a025ca363a2340724c9966a8570cc412538a0c131a0b15066793818a714194c6789be40f939839c6cee714a8399013b9347491d80994b92551a22287a1a4dccc0e32733c2c29c4c13a6f0e6952e47126c9e4f88d07e7319c753bc6d0acf0f90ba953983a84ac6d324f04c8e3354e99d063b84c9425d04d50b2449419523354c8f564c2c0ca914a8e31109b3892a0ef1d50bb50ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x48001802802000000000000000000000, 0x3028140001200200000000000000000) :=
  check 8 9 15 0x20c2e5ca26d7a4f94c26d7a7299c0ee999a8b972cc413311868e93141e5c2955e9ec10b76a22710769d4e29f0e61c53e3da557a0db1d04fd0413f1f8dc14ba26c7b1dc1ee3f050ee33c2d333504d9993582a2644e16c90388fc4266a7326c7724a8c99e6616c8e9ec9589bb542b333c262a12e4da0324db1b82a8511599f21f20e215dc2b33e4e6015e265d708eb3505b3abe4f6a14a9ca19c13592b85053890d07dcd5112bb85054a9ec44d2af909a9edc21059a90593c95112230138824b058da2271092c14ba46e227b4aacd7a91062af4e2508469c493b949598827d06122279b4cf2712a071a593d07137c823a857ab9471020e0a46cd4e29f089be4e2956782e84651f82c6ce64ca44829f276882c6ccf42d32091404714c9f33507367bb4ce830654c9421ea9912aa127cba23212a7350ccd1376a15669d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x8040001802802000000000000000000000, 0xb028140000200200000000000000000) :=
  check 8 7 15 0x9102f687153186367966851525e826ab9709da951ac9b36a1c15c23f3f70ae459a852a0575e942e1489ec3857208ebb4baa1598e1131708e15c98a2e62a8f0e13898a9b5e845602bd07faf572e52cd2205ec95da8311a122e541c9c10b4c8e28359a153a2349d17a166994e8e53d51b35115709fe7296676a1435888ccc384ed99cfcbe192f511ae13693f7c83b50aa159a1c192e13b50a628ea106ff3b4da20df2394649da85245669b5499c01eaff99cc4be2033567a34ce4a8314a283404a121c33c19d66837691a714e8f633c22a5d50a540ba953d9f2bd02f623012e4cee5488e50578d8b972b841cb1b7a97aff1422571f0e15c9429895d2a7b12a508e195a2e1da5ea54f315010651728e24f4e825636e11113b52ae554b3c192a18e854a7488a55ca1c421ce29523a8490ea176acd0a73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x40001802802000000000000000000000, 0x800b028140000200200000000000000000) :=
  check 9 8 15 0x1ba99234488cf1ba854e98ae51223a542216854eacc0e2fb709ce1ed155c8e74e8b907dc95c2629b42e5c213648cd5ce7b2cd0abd1354190e0ff7a9f7311f68684390c5798b9cda1c22850a3aa6c871c2738b95ea443fcea2589a97d0643a362a07aa165f0b5988509a8cd1a7767aa45e89d5995226b1f428ce1ec2752a3e5222541e4923f428254b33c93cf71f9585ec24152a14283599dcf151221da4309121ae4c54a9427b7d91727421662a9033cca509068d54ba4bd374256956284192b315482a4853292b314e88d1529520ce948b9425e8570891284708e50aee142a54f68a813f2542aa59efb0245ba9d2e5ca0cf4e80e25d15e56a13da442e80932b6e9a58a47c5cb3e0a0f6a133dc2854a85ca54125369c42ba56628aa449d5e87fccc142b920c95429b448819ceaa11d2834690a4ac541c5220e12fae51a2152acf54b9e3673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x40041806002000000000000000000000, 0x3028140800000000000000000000000) :=
  check 9 7 16 0x479e417a833ca74217257caa44287ba5cf925817e167710add20cba43c43d2ef5146dd20dfe99226146ff0ff87a26f94a93a023dff0f44df29507fa74e6bd3c88721e7fa1495548479e417a833ca74b913a28d0e1dd0a4baa4a33104ba9e5610e975492a0dd2eb9c6ec2c2edf26e92eff0dd8b8dd85bed3210e9719621ccb2555242be44391343cff428f2bd98984049e5e5d859dcf54b84ac2d1322ee76e854b9d0b5ec0443e628992b07f9de629cb7443d161ec6d47823d76dd3b8f74d9a52a051cc51342be4975480ee85cbd0a45b741a5f225e776ea543dd2e10a9573822d2a8525c95a8dbb0d053a15a642dbb13025616776e937014cc442e50a3c82762f2f23c86a56ff0834e87d93dee17c8f69cfcf622225f1180889c46334512a0ee99859fe898e710b97c0513889043fe52f509b23e1612b3cbfcf743dea8992f06753c4ce73de331d10f4388f859fe4a80cb42d46267bc65258e88cb9c92842a1e331d11f0b5eae52e082a732c21e733ca540f275a0c9411f3969c4df234cf904bb2e528744c88834d0a4bcbd1320a6434d0a4a5114b8970ee8f215769508f43ae5ba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x40081806002000000000000000000000, 0x3068140800000000000000000000000) :=
  check 9 8 18 0x8b2372f11b1ed16698a509245c4450c15771f3fc050622ff42b74e6528f60e6dd2942a9ed76a710f4590a8f0f650471205112ea5c22aa12642961e429ba9d338872329d26429d3aa56989921d7607b4e90a52b4c21c772e83da1c3d9de3e2961ebb4a847e0a405325d11f1ba47cad2b11038cbcbe1baa14391e810328ee5f979760bb8da544ee3e5f3d85dc14ce47a9517170973883599c7b0714bae44b9769540821d2e810bb389168d972214d240a562206b33a1409738c465e8122c1172d3d8444ee8b6ea55330d266495a62542fa2c2562221c954094a970998288129427a2d2abb8f91e1169501a54f3d95a1a0a71f4390d4aa050510611679415324792aa5879330a75d93b2b12b08195c3ce6699e40ef1f2232b399a686a55fef91322e50a19c9d4b84b9c4a12951625c1dce226d0b1113605d5099e2a21e674b829c7df281438444f98f9dc7ca14a5077529f2994aaa429d3a172854b87147840a5c8b2a425d4e8527418516479721c5522e4a742cc425d3a1dd1943d1701047a15a65d9ac2151e08a5d4b8464d68125d3a799781dd16a929c8f1529d10a4789a11f32ae52e36a050e23e83116a58287b10a3daec1c5168f10230a5c14a8b3d88b25d1e3e42052e7b1e63e1a6711e50a770813da6d2abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x48001806002000000000000000000000, 0x30e8140800000000000000000000000) :=
  check 9 9 17 0x33c65026526c77324418ee0cf1940a94205364f821e8b3ecca712548f9dc38a1c9b4b833a04831167752c44888858e84299e26ff1fe1527111f46502ff6483265aa92144bd0a4592d4a9ec3ed524a9193ed0264838cb485325329788c341a68510afb22d13889fe214539130de9b4e9168113b050a72550b113d8445363baa42327dae4ca3ba0444cc22671944c2e65f0b10d4665eff4087da273f43419d4e4aa041963e7d87dcfe3286ae6228503ed4f113092f47c0df1f69a271d409ed2e040c64ca4da5c404ca8b032a32811e63a25c14f3f4ba06227b52af44f89f8580ee9942bfc4cdff0f8e841aa61a23b3342c9988594cde40a7e4a06752cc51d1166f0ce5184ea0c25cc654a1662ff0de099254f642b4dfe8794b1164184ba2cf625d966f5294192a4f3d8984b9173b06f4467689a149b14e9913b378a54bb2c274e2508a152c144454a4280cb3b38ce51d0194e33b34a1f1154852c1452ce410a6f1dccb1d50b263ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x40001806002000000000000000000000, 0xb0e8140800000000000000000000000) :=
  check 8 9 15 0x429772f8d99c2371197888c6c2e67e972ed030d2220849dce31146e5e378bb0979fc461a1de2e9512f8584161671264814b84a9331151a7c1c62225c3251e8b2054a428379c53a22c65a1c9712e519165f09929481178a164a3c6f02948331444814a8a32ed431f9e85d9be56177130256668b8b92e69a3c2544aa5e4e69a7c1dd274b881102a12957665c7e162227111e1dce25293a23c9d40a5409786ca52a0973d90b3189b4c254850f642c465623c42ccc95a562613e4aa144250a4a9de3ea37fbe41f71b97946033a061e519aca1548205fe7daa44b90f7fa642a5fec986840bfc22d0222d0f0ce42b24bb28d4315050c3c080c3e9699279e5165497651a962ef5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x40101802402000000000000000000000, 0x3028144800000000000000000000000) :=
  check 8 7 14 0x610e230a5442d1aa90254e3137fb1c1fe739c4694aaec1032f47dce47c4792b3f08f8db9d1607738a54815d98e1029526dee7b05c9750a0a740a15ee0f25d0a93ba141d432c2c9e42d0a0ca4f40a3c952e516042c7c8cbfd068b5da940cf2f858a5232ed08185cbc8ca7dee172a50a59983da56268597c6f45acc20ab92567e077979766650497c048cbb5ee0a9958b731205fe08fa0c750507730902415723fd195396c12ab976a32870ed9fa5e82ace260849852a4243bacc7ba6d0226d4a0c2954f8a51014da66811e4bb47d061697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x40001802502000000000000000000000, 0x3128144800000000000000000000000) :=
  check 9 8 16 0x1edf7051f62ce0a4a9cc3d833cace24792b0f0cea90b3388b323e7b23e261b495a328f19dfe1bca52548f2a4244f689c661e8b20a0658fc4d0f3d9220ba954151e97010b47c4cd23ca2c44d05348f29752822dfe61428a508ca950a3fd0b69a3c87080cbcba4650e0ca8523ca789a5d020ce6d1ec21eb38ca0c10b2b369a621644cff699752e8f48b9454895cbc97842cae2a4ba3da612e8d0553951e4a836a3c1bd2a409ed162348f42822c8742cca854bb4e260859e5028f2342f8853da561e11a14e8d3da1407b89cfd0f32a5df6e10489ee5e8294a1231b23e2571f8dcc4b339905122732542cca553c661e2541dd1e469b4408954281ae5f19489ec2051ea56981ec8fa59e5051018f9058c895c3d1f3988fa561a4d0f24090e0e1409950a3d8950f71f3b9843850a40840974e13ca0aa74bb9c22cca5388b34cee10f2da048d102a71fe7707d99c44d027d98519329133b91327e23289cfcb66553a152e1026508132a2c117193ba149552840a2c9109f20a88c65227107111f2966689c463225f1b82a1566f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x40001802402004000000000000000000, 0x3128144900000000000000000000000) :=
  check 9 7 16 0x1bcc22ec30a5d222908b184733881ccf66f25c1767b2e8aa8f48cb421e733890a4f91e79045acce288852905230509d2ee1e4c51622c22e1ebb3d85987f9050b0f0f9388204be733daed4e0c67b4b88b214244ba40a5d1ee70f94284fc9c0f27b53c3e86234469ec5d0f66f0f942a3d160ed3897cf96980234e7431ee62712fc3d1544d8ee104bbedce17c9709d9392e6f7083b4e63b47325dc3313c897408379a5112040f6e134a22087b4cde43cc4c2f9087308d21a72f1ed021134ed0c4e9e41ee1a81185c2970de16c97408f2b34288b25c3d92ee10e14ba043e5c2794785dc4d0b06189b4c5dbec1166189830a2c792761e7db8447d160c28b5db9c49d3a4585dc4c22c73879f6e108d5d916e7989ec1ff1369a3e879ce0de693b485cc485b864a888889ec45d0a8f86be41cd0e3787b1bd3a23e7513a3097c879bce145acce26503d176f91f83c9cc4ad1330b4cbb01bdc2410f91d8fcc29742a3610a3847145976f90fb738f270a5d1e2ec70892970ea7121434cf74b8d6813d9dc2cd221a621eed639c4810889f67c93dee910654088125a80bdce734a5cf647d0f24438a7c21da62752ee707c96e1e3e47b69888bec185cf1f065408d2435258493b0f4bb840ca819290510b598f67cc943e61f0d1dbdd0a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x40001802402000000000000000000000, 0x3128144900004000000000000000000) :=
  check 9 8 18 0x43c9d439ec4b88aa2c72a5d02455228f2cc274812a4e743888a5c910de40a227b7ba6c52842b9e62076b954e7314e4789752c44f220d522143c9eea516c9721c4582eb9c89bdd2eb340829d0a54cc4214c20ceb340a1c13a5d3491a25cb340834a148d16681439520f659a0425d1e53a149d2a626e10f6928429844ba054e21e8159bde1a0873d9844da74a90f74d89b4e91e069c4d1f0b21d0254a5c23cba0f69b7ba26a5809942754e20a3b89b7bc7447936910d389a1e10f0f4db844d81a71347995c208f3ba1c5391e3bc4ddb3113a25f1f43dcf013685da3c9b0e75d8e645a347901adee9b3787393c88b4c44ddabb47a44828434def7415360df27538e69d3d882b9ce109b7b9bc26cd385bb434e2610f428379d5229b7b9cf0d7c843822319434863599c877b9194f9ce53916851ee11997bdce7278465ee8298e1e47c13d0b1943853222414ed8c88d96d36f74fa440de8b899137083cc3d0549dce21a6510f76c6440a9c29a7c9b7ba756671 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x40001812002000000000000000000000, 0x3028144c00000000000000000000000) :=
  check 9 8 17 0x1f259821ccab38ca440f71331889a3c47a04775188ca1c92c3d660a389a1c8308c99e26465ee0cf1551a4552a1054acd220f92cdda9109110544522f759c64e209759a04e103bbdc87598a370aa4717a8a91053bb84226a931ceef70da28c22cee8cc4d5222f257a832e1e1b6273970c547b08ea1e1e11f45c4c8985d3781367b3347d0f0f7691d4142a63a82c6423e773091f4751976c4d0b3d5eeb3045a123fda64f32e26057212779f9971347d461bc26b493bc74106539aa3a4244251daac4cee0899bcca3b907530de318a254a467b1f7bbe5428513603db861b3f328106c72a67e6d08794c6589840c4d461233d24e8f89132c4deef950a7422c835498e06741aa602196912144890b131193b88ca0d221019a9f24f45acc0ff4599c9989a02c75082a66a15263cbe1620c8f28e2f01063c04a736827a2c857ba85eaa5059a5c6b3b828d42c745dfe0c750c9431e6b1f088cac50c7d46ff051b2ce2419660ff3386147946651d51625c8b11e4b88facd166114645a454a204914e8429dc23cda429849d11e3b92b1dcea14d3aa314613aa32163e7fb1d43137c842a1c284918284ea9cf58d9cc2753ea309910e9d28e7e13a85264a34fb1df6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x40041802102000000000000000000000, 0x3028154c00000000000000000000000) :=
  check 9 8 14 0x8ca1c7321642c4592eff7487fa5ca394a0413c42dbabb22d1e4f82ecce5f0bb85a3c42cc65306f3d870c3d96439952e25c4bb2c85b743ed2b3c89732ca44fe1e598a70b396944879e4a61cc96c4c799593f1ee971099fb2ccaed489b41498ccbc4ad2e0339ae273d59c3e0a14647cfc34e167fa1e1ef19139899fed38ea5cdd4081dd467b0f20819fc4d4e49442e4b0f25e2054e30c4d1d3293f12f82aec4be0b0b3dce73ba5dc285079a6837cac44e92974243a65ab38283ed96610da0f64bcb5968294607fc6c6596cc4ba9109732a05da28c1950a478ba6d0a37d8d34162613132a148b879ec2170f328899dc85a3c7da1ecb30a5c65acdc29507720c41b9c479166d12e790ee1dd0a7b8f20f6429dd1643c8b478899dd2a619887dca51d1299e9443ecd3949e4185164b85d92ee928e52dd08791e8b25dda8e9bb1940845c3c23cee87c2c4783da5e1ee746602a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x40001802102004000000000000000000, 0x3068154c00000000000000000000000) :=
  check 9 8 18 0x8796c448d29505087a4425deecb59952ed0d389b8425d46102cf25d0a28c971a6853db9c28e52052cb596b388a0a048c3cf6b37681b47b698975999f13708cf1a633d767b23ca310aa909742acc214d246dc240c35ce4102165e12ea52351f0b698b325c1ccba46a860a0284f6bb2e9cc52a3c415a63ca5dce097739cc8106f0284be738fc3d161430f5d92e7b0c2122409752e0553d9748d5d93e8f046cb52ecb11e05d97cf72d7f82047b9f90c9f7da8dda21408ac460b1f87823e7b1dc3d0a42c3b6170f47a2c2168f368bed307b7da8dc32b10642841a36e708b42b866a08543bdc43cf68b1022e9c29709189845c4dda879c20e70f73cd56616687073438be7b28c14305458a551842e3e5f69ba62e039bb4e75d9ec1edfea314a8288b7695206d4162a851edc26f097c2ce774a0a88840a8c37b2c791b47b76a5e566508d868a5518a1748a10a1184977f830b2e172b146a97682ed4a46828cae5dcaddaa13dc1167b95b860a08f4bc2d0521a21a8585b84ff3dda645c8ba8c8f0794b80f6552e90b1f5d91f2b051c363e0a193e3e7b8bb4c34cda3d9465284462e8567836cc430a9417ca198844662529765686c7c2a5d24350acf5dc6dce77 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x40001802102000000000000000000000, 0x3068154c00004000000000000000000) :=
  check 9 10 17 0x92ba49743c41bdc216e99aa848695206748acc6d435cf1102330d45bde226906d07729d2e67c36221530f08dc7e331142ccf5988ac5dd20875999e9125c06743c3d6636a841ee2e12f0f59c750d0194da67cbd225192e09795c3ccf59c45ce81069a5cee067899ee6d33d52e110508526b0559a44ba349424ac285764bb9c19c48acdd26504b9950e749472921410b2b368ca5184b9942ce7a8528dcf1140b74ed11b97869a14a71116eaec43d0a42576699ac429e5ce23a850dd428bed37487f850b75151cccf9a9024d4585d92ee704bb9e6a11ebb29caa1b50a530374d66d97a261ed157089174cac21623190817484bba4e28c9068b1ce1c28b2a88fb862a1ee7138419d2e6e99e8b429de1a0cf829c467a2c20aed10538bfc9a33df6973dd3e067c4dda813a4911d20d6673682066ae9102f74b880b9ce109770b2c0818db9e6ae9679940a19ac4c35b84ce74c5421e6b338244e1328ee676790e8554a345d81a6bb469147973829d0ad311ea37488dc1411e8121b75161cea33a4474caf71ee8520c51867214837b9d28b081328f739cee43cd639d768d5484199cf71dc47d0f8983cc4dd22224650a44626677ba2d66a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x40001822003004000000000000000000, 0x3028154d00000000000000000000000) :=
  check 7 6 14 0x73222709f60399b5c31b075598b36794ae587817622cf12d2281147e91214ca4dbe441a95ee6f28c22ea5222f79f835a8c3e6268d889a364f52bddfe39411198cb66614185cce268d869234e6f7679dc43dca136f7394de21e67b94889f285bdce60e5959cd1a3dcfb089be5ee709bc8584c65b3309acb477137bb3cee97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x40001802003004000000000000000000, 0x3028174d00000000000000000000000) :=
  check 9 8 16 0x12eed0cf0236bb22c632fa09dc9180a943b8f71eeff39d2e39d660574899419522e704590cca19e57739a62224419e8b328ee691d445b9df217425e563a65a91285da7106548838994d2122f7098b3cca697c80de5d50a45da043b1c3ba84658d818f0f98995ee6d0ee0db0f37be422c087c95ee393184ec3d166f3288590b7dbdc2ea2ceecf70a140b339cf5164d87a8ca7293c7a8ca47ce5469cc235ea234f5398e20864533c611ea4461a26b0f70a0c7332a2cbe166f70e19ea0c9b6387a9ad1b222fb3841ae5e202753e65aa506b1f896cd42b8969b3ee36cf11a1cf1b4b4da0daf77c8728a465234fb10d99888cbe161c3352141266afb8dbdd9e73070cd4e71c28d13585830bfe5a73a94405317b9d2708574289abdce9968279c5cecf8da2c2167fcc425a95ee70b1cee9910a10a6b39cca2958e0f5969cc0f93290dfe8b3ecbe1ca5b03298dee729cc394be184ea8d4b80b73f9ab85153b43d4e598bfcfb0e73de6a768611d4f77fbe407b2d1ff133edee72a5c5d8f98987398e8f95c991a6223a822dce7bcd4c708b73c7e0244d1f0279165d2db9ced30a94eea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x40001802003100000000000000000000, 0x3028154d00004000000000000000000) :=
  check 9 8 15 0x7c9663e4ee8726c831ee2cdd2338599c5065189b1ee51be40ee7127887c64ce39acd0f1d01b62667053279fea38a828e56677c8e20e28726d669110e1fea37a9c23dc7b9d4f536839dd20f52f9cd471b048b9dd28b0988749963a5f9a87faed0b3a58e678aa342cd163a91a0b332a2c831d6263e50e7a8235ea8326c3a86f92be43d502328eab37b88b0833ac4c0757ca6d063d502f738846902f765a741ddc2236e1898769c409afb70a3b317b8fb021f2570cbcba31d0e39dd267041b9e3a106e73a51a24489c648cba5da08373a273170c6c73832a571d1259794689b84e93d4a28b8a87710b4593ae11ce8783bb8626870899dd16a304fc9e4a10f3f3fe260eb351024cc43c4e6a65c7d1d87bddf23a41ddee74974749bc749ea1137b9eb0f1dc6f3a63a81040bde1e37be423e8b899ce1bc44cce45a1e1e092c3d1948a3a6747c777bbb56685 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x40001802023000000000000000000000, 0x3028154d00104000000000000000000) :=
  check 8 7 14 0x4da7444cea20422d4a4090b1d1135298e72997117b9ce2444d4f97b841c4ce770a740cf0f7b9ce85869944388ea144ea0422d028787887c6c52c0487a042061f0b23ee17bbd4458279d4817b821411665279d499258ba40bdd3a2443dc67a44ea2231d2450b19769c412f130c21859ef78e89722c33e3a48bdd0b769ce44c0e31345bb40412ec2d3240cbc859bce70ed3b885bdc44c82409dd324d87173b3d0a217410379d63a7683acbc15e36cf8583397dce8b044e7f1d42c9e136851013ba2c44ddb1967bdd4ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x40001802003000000000000000000000, 0x3028154d20104000000000000000000) :=
  check 9 8 16 0x3851a7297c728f913a21a992f8858a9f2e189813d1a3853a6713af9087c04cea57b9947f82962f0f3388d4384d5c29d11a85013b8799ccb3120a0209d4099c8572a95eef51da096a75ef0d7c9c41948fb9c3d532ff42d1a08545935204918db9e2a06f428329ac72c64cef7099328653aa2c26491329cabb52ba47a874b3cf94292207bc64ca33c20b9444d9e37bdd4a9701fe7574a94f951a1404bb946b33996260cf8ca02653d5ee19f1d0d6a51ee3ddfe85cc445cf767c043dd2e2959e8174a34ee1f21018ba95eb0f0737fba40de854891a0ca911fe235d2101879ff351bcca6752bdd06cb03d4713694a67429020a54e8e2856387281bcdae14e881429341da674292e7143870a746792e26433a0d4a101529c2674e842d32409f30d429941330d28843a75c232d2e1328152bd41f2919288ea04222813b49ecf464f942837a0ccf25c25e32814e9c5ee2048ea5c408cf38bb448851205ee63a140eaff428cb4b819d0a32c74206171b1cb197ba95d29b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x40001822002404000000000000000000, 0x3028154d01000000000000000000000) :=
  check 7 7 12 0x29c22687be4619e8379e54ef723c1be168790b43c44e7e1373187844cf73d26e3ef77c833dba37c4c7bc2c2566f1367b20c3dca970f74b86e984227413ecdd31a44f508dd05fe7d9ea3ece535a051e374309026b0dd7da3c1868e7bbfceea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x40001802002604000000000000000000, 0x3028174d01000000000000000000000) :=
  check 8 7 14 0x488d21ca63bdc5f3c9040b6319052e3586b47a0408a5f31e7e4783d8f25f08172a3df623c7497c204693dce425d224c975ff2b020672ff74a2244cfb47c8f76835a3c5f8b8889ec1ee5b408f63ca5c8f7c93120af73ecdd639945d88abfc47c5d0280bd440447278aa12ef73c8358ea4f1e53223f330fb98b1d0111e08b7c91e3e7fa367db9c39df23fcfb63bb422e26445f673b74c227f1307b2d8aaff2022371f23b9cfb0739f2472791e7fb750277 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x40001802002404000000000000000000, 0x3028174d01200000000000000000000) :=
  check 9 8 18 0xee0ae6f1178d9dd428b0d337825ceacf1bcca9105b3d65a4157604450f9dbdc566f0ee7506ec44652f85f3baed160e7879fe491ee1ee499888f9fe416ec4421f1172c052e065879f64339429df2f74087fbd4e73e4d3017c72572e8921bcda17c1dcbe651b5768b5086f0c78795ca7098bfd8e0b326c827ab1cd327a4e082f93d52ef73c8d343c0aa5720bdc15c9ee50ab2b020bdc69aedf21ce5d1a47298e5697489ec139408f4aa174c2075279042784f6e8dd72c047c90510b219962a2e8179ec396567527a4410b3b974652783d8ee651ea6d024c5dea739762aa1089b74ed9c8f90eee5859851629c1bc77859849107a8ca433191a06195c2d1369a0434d223081de16610ea91729752e8f0d60cb012162172d7b9f6770c204f20a027b185ee796387b9ec6d216f50ee0eedd3a8ca1eeb33e4f239c73cc41dcd232b76221ba691e6020f68f1dd424f08f3a8f218ef7374ca0bf1b3b985160ff7a9b439cf58b8650a17a9b4729ecbe0f6ff63a2d7699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x40001802002500000000000000000000, 0x3028154d01004000000000000000000) :=
  check 8 9 15 0xff32dd31b339a6852ec3688a97cf25d83baedce11e32a047b0859746547a3e5708f85c540ee8f2ba15d28b13d32cb61ec47cf68b0ee8532c185165db744c442b751623da70b898e708b3daed0f82832ca72dc7c69865906678784890a67898379363ba4e6785cc48983bc2cde09b93c163f257bbe41dcba1bc106e79c9966787847e267720ca77b81db3f106f727831a0e1e67488328da5f02f974f20dd33c4d1b0f71f1bcae4f01c9e4be3786f3382ec7cf71521443c5f739ba19c3d90aed89843ccf137b98516b306d0ee614547aaed164d83b88098516f74c829e5e5d022ceef9898badd0ea0ce8d9d446cb685c4cee53bdd0ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x40005802002400000000000000000000, 0x3028154d01104000000000000000000) :=
  check 8 9 17 0x8f0d6bb34c46e0a0912795dd20998083a995224090ae93d51e8b08591e91829fe1842ec42c2c9d45a0c459a6065459a64f32e168f8988509189a3d46f911a428974d91611342cc248a143d90b31a5c3aa8c1a4911867a8b47861132972eca33b8175168f26c32cee47885a26d335a144788f4b9063b976216cf3fc82a3d16690e953846d135191665ccd1e4d88b2ed068113a1d281539161033d34c8b1171947a446a09fb3e2685a5c2053a098a14eaff216cf459175da0c4288598485ba52e69a6c245064284bba4bb40a9c82e5088c15fe9786f1054b8339ad0542bfd4ec708348883216cb428e708573ba48ba3f134588541442818d0a771953240c4d8eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x40001802002400000000000000000000, 0x302c154d01104000000000000000000) :=
  check 9 9 15 0xa3080a8c8525cd34784650a8b41b9442b1c458a713147506e54292e11772a1497659e44782e90a8307985c05ca080b9506f70419d49e8b01e61e674194e8559a64395ee11747a8c8508eb95ee51a08214d69d22c9711ea38c8d3031a9dca59bdc9704193d3a4bb2cf28109d06741a45660ed53cc58e09135ce43dd4ec704199d221ed16b3408bb0a6a31e447a2c2054ec780827a3c28d1e8b2ec09aa2c9f314c902b3097404f612ea726d0251b1dea65047b2d0a1ac32dea8f39d464cc7fc6c1cf336799c850489d4812790a2e842d2335204ca8f459a62028326c25c6b3b94e4d9e425cee25d3629da641867bde32810f78c90553a44232a76991b0818cc75137ba0a1023d51e8b202973dcbb1227ab4d058582169728cbe8f2361d51623af55da0c3d502a71164bc15fe4172820ccb20a14395321dd028c8cf48bdc20a9989922738779781748679204be204de2664299c7713242a0b0b10b41883404eef767a2d66e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x40401802022100000000000000000000, 0x3028154d01400000000000000000000) :=
  check 7 8 14 0x3dd0e4f24a8991343c3c1c5ee9f07b87826a5d9ea1c9f7ba5429e260de4749133a325d12529e7a24438c252a0679ea4509829ce1e07789cfd19032cd62626a91929250f7134751b42d0e19d4f0f11999a369f7ba148f87b06538891829cc254e24da161e1194950b0f226a77ba7407c93cca71a59ee0e1329c41be563a47b329752a05d12af743cfc42cf782c7ce71191c6128ec3d0a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x40001802022100000000000000000000, 0x3428154d01400000000000000000000) :=
  check 9 9 19 0x2563ee111942818f1b97a75c225b1f82bdc20b3f45b9c4e90a02fcace6951b439ce9398ee852a893cac42e4af73a5221d2739cd0f3dc2171b33823f0543a5e7a93dee0f7299ea7326c829367aa1e1e0f72ec2d054fa1421e953990f21e730f7399368533a743b90e0baf511f8290b26cf587bdd0ac73a832bdc1225d3da2cc70419c63e47c1c4be8b1ea832e827a2c45b9c19626f73da75c225401b5c26589a1e5f4aa2c05d8ba9e1e0e61eb0b4598f2f0ee9f749f220aa71dc4965e4260a21731495138799c9f7ba1533350c77c82763e8b31dc22141eb1b429cc386368b0e197b1e1621e1e6f03d616730f585b758e1bc1c5ce70833b9ce13c8879ec1ee1ea73d46f4a81eb1d339f30f7b9cd3a1ce7ba1c2371d42dee3ca2631c04abd62e432a8e2730713a99d0e21c10e530a6e719cf72a8e27353c3c21dea0e6e943cdd859137c9bc8d91b0e70b464f97ba7d0a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x50005802002100000000000000000000, 0x3028154d21400000000000000000000) :=
  check 7 6 11 0x254488425771740c7c8f869cad1f4a8de0479232731ceb3582c2c1c52a0ef3f47cea08b8faecc73788f95447c8f251256388f91d3b0932d031306120898a15a63a845c7d8e0859de26d34a8254ef3911644cee63c7d46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x50401802002100000000000000000000, 0x302c154d21400000000000000000000) :=
  check 8 8 15 0x2272b26c07b28e96514599449427e4ef721e1622ccb0ee19cde1dc1de7e677fbde264540777fcc5ef13699ce8781c51e3bc4c1dd0e7332c928459bc77899fe262ff69a3e87bdca21472b3dc4ac771a9971303dc863b32ca784cf473c95028509d32c43bdc1ec8ed311e65c2e62214790731e4c6378f642cad220d3958a7208a3214bb32c25029509f4299643d0e5d8912ec7fa1e7b23ccb4a82569539996ff5184fc2d1d0a6339972543c21e1e65c7dee0cebb087278ee215fe51bdc3d8429ddfe2f91ed343e2675 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x50001802002100000000000000000000, 0x342c154d21400000000000000000000) :=
  check 9 8 17 0x31c93a7c8f93e7723e4fa1e99098a4b413282169f43ca7353a9bc1d6660752dd04077339d67f350ef1d89a3eff11d9d91d0de8fa3a751a6a78982a9bc9f92a043881ce3e8143807343c95031f3fd4682b9c044cf7929dcae651b48228ce2063ced435260b1f0c721e3e22e570f0ca3b88b3dce231c7743c4c7218f0f1dd134c88fc142932b42e0a43c3c18e1e0cb0f4598f1304fd064ef73780de53bdc8787c7ca305393ce24385dc3ca714e5da3da71349502e114613e774c81dceb3147dfe3788fa4a8528d020995d9471f1460aa84c7d020a787d0dfe73738459257bc140857b917058f869a14a322c1dda645a1c71898d312b2a913699ee8522e1f3508b8988b87a6495814e7387a172b3dc21ca79ac4d25429468170a546384f4ca8b26cc712a6390a4d9d4de0c73aa7a51cc51f7f90f127476269294c1ee3e9b40825656929d423e554267a929368173819473130732160b1f10e22c2fa56564d84a8f6438e6630f11622d1f7b98e31c22e2682cac9b0c7428654a93731879bc3dc9599ca39a851cad2a09593ca64a9370f42a05c29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x4000180a002100000000000000000000, 0x13028154d21400000000000000000000) :=
  check 8 8 15 0xff474146739aa3451845c3c22e6a9928d2a46b842e87d9760a4091d7f8851368d26442826d0b1d4d4954688525532ff98885033cd5ee8d7a81753a8b2048d04dc3cae4fa142141c52a999a82ba14df31709b44a895408812551a0ee8d0a34ac15d20bb29cce8d02e95cbb36a15c31511610e4fcf5f67a833a1c4f87da1c42a55ea8105da54877aa3499858a30854a9468112a4d5468ba341cd1f3a839a34750a389a36774a90ae97f93512f3ba5419e3608d398734590b2b8fa2653bfc1152f9767e37bee0add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x40001802002180000000000000000000, 0x1302815cd21400000000000000000000) :=
  check 6 6 13 0x8b11f7b9f634c79070c9df61eb0b69a5470bde626d01c26d9a8a23a62f1b1e50a0f5858f541a15160384db2f95c2d1769c5420b09428f54584a895a149174c2da6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x80040001802002100000000000000000000, 0x1302815cd21480000000000000000000) :=
  check 8 6 14 0x12511681099748a34e9ea0bee73fcf5468458a746853bfd330911a4061248b9c51847aeca74690f11b94bfd32f54a84a90a12a5f4e94e0772da149574cfc4a94ef5409ec9a839e3a81749ea0f6e73d47a8e7749465da051a028cab492ec1411e77a4a35010bb3da04205ce82ba42347922e82f54ac54265d21dd1a7a829dff1b0ff8da2c47aec7f87aa12775d922699d41ec7aa3ca75da341417fc247fbd51669a652a03b974cb0ff4c9ce3614da74100be957d8fb7a87b7fc6ce669a744288d749ea8b0154ce07d954ce8d3bcbc9e1132a9749547aed02dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x40001802002100000000000000000000, 0x8001302815cd21480000000000000000000) :=
  check 8 10 15 0x1769923422d1a2ec8b4cbfc46932e713a4597608fcb636ff0bb7fc4d4647bb410f4ea2c4c9e4772789ac3ce6e108547876985164a42661eff25247d32e7069a3c712e99611ebb46bb421e436988f4593ae1989b44be162ec8522dce44c3ee6274a45da7a836a143b873a1e5747a2c174dad328dc3151ce3b40a742bb4f59ebfcfb8d8386625f02ecc53aa78788a97c4ec4cff027bb49d215fe73c6c1092ebb63e7a9c246c3d162742fbec47c2631f39bb4f52fbfd4611f7abfc1234d87846e632d7fbb44c61ee75d9ec4bdf60979766a40aec0d374c7e6a731bc8b32e1626b1b0829de3e2445385f409ce36bb22dce20a0be814ea5a4881dd3246985171b030a2ce23d811af58f9ccea0ba753ba8dfedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x40001802002004010000000000000000, 0x3028154d01500000000000000000000) :=
  check 7 8 14 0x4f348be1c23dcd64f4d9ea0f64b93d965189b082ed3850a792268da020f52fc6c7fb1cd30d2973d84bbd59627d4618e0e57fb1cf627d466593c2571b2f84ac8a5f3d87fa9d96519cc738fb85a1a16cf609f2dc2d96979490a025e6673959c41a52e699ec35a8df2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x40001802002004000000000000000000, 0x3028154d01500010000000000000000) :=
  check 9 9 16 0x3dbfe533105d43813e5641097178be65434f51b48790f33c5f3282f99e418297447c9e1caf74598e369bcf601fcd47c9bcf613598d0d2e4359e654150ae1017c977f81465f39cac9b07b7bb1dda4198826a6c4ae26ed11b39a8c3988792ced72966cb067d1cf91ea6f0ca4dbb66285709e41ea7b27813dce7b4b8848d3250b321f2b92936e707dca4eadd8288b1eca326209c97d164b28e6a8299425d0a9b0973d84b9ec6f32936757c84109796c243c809ea38fa26ff42e5a7dcc42a83dd0a6f1133fe5a44df67b04ba2c73959744592e75989949b7681cc69959ec1a66f7c86f4b8679f63edda39033d2f0f21895c3ce65d3d843c9e5f1b4b309e43d1b869eacf4599428c1749e8b21e8595c141a6ed3d66279709c43d82e9eda61ed464d87b19e0d33d3d8ba8b32c1f33d3d8ed658b380bdc1ed9ea303867a8b3d99607cc4e7a7b32dee1ed47392786f09b0694d9ec5d32c9ef713ea3938394f92ccfb3dc14e11f6385961baa315c5d4f8df2b02cce25d538de51994e691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x40001802002000000100000000000000, 0x3028154d01504000000000000000000) :=
  check 8 8 15 0xff4ca9c28a6c1cdce899462344db9d191ee232f728d9ef522651b7489825c4ba154f2f46946e1868dd26df2811fe03d48599c361ecf7ba0a3dc3dc6727be4de8b08cc14e620a6d0cf7dbd5193e5ee07a93c737b9a66d1eef933d4e3ec6ea8cf565a7c70827df6dd4660a0f97093cff899ea27c21ee13b4769fe7b989137c93c89a15ee2148799cff06b46835a3492bb4e1414f620a7bc7cff7c92f6e93c234e182a5d3605d20506469ea6d20a7d8e1939027b21410ad389a0af90e13ca0a205fe7d90d89a5d4ec724e23e679962633c12e6d3e4ca12e818cc4dda022c9e4b996270d7085d26a1c265464ba12e5f40cbc3765687a33057393519f0b2170d0391766a7c887be4cf86995010ed27a6c0cecf40867a05da82c65eeb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x40001802002000000000000000000000, 0x3028154d01504000100000000000000) :=
  check 9 9 16 0x4c44b8e163a6c265ce4b5c2b304ba6d1a09f4189159cf5c2e5076acd2223a3dccf769e42341748d33a9c9b27833bb5669172831d36167293e4a74cbdc2154e6584598f130732149ea7135899ceb34cb8408d9a8de7099c993690f08b7097566918681e443d069963b8443cf2e50e1728990f2c753a5e02650da0f6e15381c2832149ec721e10a832363a3ec0833dd2c9e42c3dc2e53c89f4c83848187b942050ec7087b8470a647fa05ca0e13d9e58ea74b8e1039ca61a38421e8b27e829913320a05caf712e43c8172a6c7081e4e71738472a5d024fa9d9e083314044b91d72b84850e533cba0e528d050187849616e52360839ab3e17310db0111f26b1b42e5ae17ba6431ccf9785395426cf235a14978791b13f0b3844fb3dee8159bd42148798a024054e27c7c9cb1341439e02a7085c066ab34c81fe4f39b9411b0533a2c69a6c9f04f9a4e669a9c44d32b348822cc727a0c14e472787f9ec676388ca6da66b10b6590a8728d02dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x60001880802000000000000000000000, 0x3028142000000000000000000000000) :=
  check 8 9 15 0x2353a710e2ad2e4998850914a87b56c6ce6f704291b399c53a5ca2c2152a10a955c83dbb61e042a74b938a2249bb45053a1921cd7271445db0f46d1604cbd4ed2aa362368523d72955dc5c879760855c9cc9322dce6493513b293241731b42c45ee2542b5254a93e73032a566b0f0229e497a148d5ca2c4288956932bb70c343b84ac4425f319aa34e6234046d5e6a95338e31b112123354accd1626711264116679aa3576039c3cce43c3baec11b0f86972738d885c94234c939c042350b32ae5168509a9ccce44c2148a738d828232934e642cd51685a55c20825c9c42e62a88ccc10ae1228b946c3c12ae73888d5caedda22c09570d4c9f2366b1b42c9493188a4a8c848c9410b0f70a566a01168f32a56533186ccc46d2a326224684ad048d2e5da85c4deea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x60011800802000100000000000000000, 0x30281c2000000000000000000000000) :=
  check 8 8 15 0x989148d20a0f232a14af28e6210b4d88ae499095bdd0a056b24b99ac6c1a52a5cc45469f0de4983ca14428f2a34a91a0399548545ae428c7a46a555a64c343b822c6c27e6a88a16f711337851398ca5ca2d0a46aa40c64d4066a4251a11343e6a86a148d54847cbd054d41465d9886906945c166a855c8850bb25cbc1ec8725a4527a989a6264c428cf7131170f5ccd55ae5089b950b93831c4c0ca954066a8890d0a3c9352268f5481bd2a7291156a441264e12f4a9bcc98d89ab24ed87a14e6254569133d9844a8ca226f743cf639495569cc32aa464818cf69511137ae6561a50b1ec42d2b2f24c8f898951ef13324254de649ce36854592711609e9b3d9cc9323d5ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x60001800802000100000000000000000, 0x30381c2000000000000000000000000) :=
  check 9 8 15 0x11306395271a9cb421b4d8da32232852a51f331019989ac6e26c9095a4e630b92e9928f24d7b0b18a4ac958c54a972a34f896a575324d7b050930af22cc7adc4e028c81273f5e93a9111aa182b948c919232bd31c6395244d7a216ad28d2a61a092b28aa928abd88849d0b898a9152858ba2b4950851a7cc72f45684566aad63827c8f99a2c26cc6c75e9c431c3caf62a23415d8e57af622950734293a518a12766a27410a47d047b9fa2c47abd7b1398820b195ea2ca31334589f0f625547478a81ed17478987ba2e173112a4680f3338a98c6f194730f6af2a57b115cbb42a496768ed428f6444a90d2851ee36222732222225e90e36768750915e9c4389018598d1f3310a934581757a54a3c15d2a5e9167326462a4c7b57820a95234ee63042aa4c5889cc438ee935d857a342453a50850c5d324697456972931174a81ecd2955c89554c44454b9549ca0b996cfd278bbb546e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x40060001800802000000000000000000000, 0x30281c2000000100000000000000000) :=
  check 8 7 19 0x50b1ca0854ca54317085cc64a414794a94554992095889e424e4a8990b4a98422d264a91a4f82aa8c2aa2cf6715693f11a85842a2d3f3145d4227c05f1b4e23dc5d161b5528d05198662468518f63950a543891154885c452abd5cbb40a12a69286c6e8e01c4ba76cd6569506746895285daa931576157a4cd411a8b9aa7c1c53ead31407145b149588848824f4939a454335444954694576aa42b66a12b48a6a769c4c5254e61dc8f2542a847d1c4f92aed989c40586325d278bf474d4e24a95a914589a9c4c52555ebd9988f498950714aa1a48ab4122a14692a76aa546e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x60001800802000002000000000000000, 0x400030281c2000000100000000000000000) :=
  check 9 9 17 0x43d428524eaf132c70e14a94210aed10abd325163144aa15ee93876a648d6398c11b4bd37015e98a10f72af45ea34855c89f08d8286f7083a90b0f76b95420ed8ba847397a70a4411aa18292f7081ca9f2f52ba1d1dcf1b057445c21431715cb976c3c5eb1c6381c61e8db85115ebdd2a73073c6e2e13539c6dca284143057392770a54ed5c89562992a303b4e18799c97894bb62ea3823573479c85c8bd0a2f5ee8b0bd728ad15a99235dac73181eee13b5ca671053b5caaf10a215c224a4950abd7ba2e260c74ab141d542e5046d1ae55082451b3509538c455ae714215cf74a91a10942b950d09538c455ae10e5a29c224ac722e8b1c2950718ba32889555a45c70a54a15cbb4708ad4f90a3b58ec951cfc11b27398a1579162b42351156c3423636e55185700f72b8e4ca1ef1b28a166ae527c13550b950a4685195d0b4aae44f92a07bc4d0f50cd5ca0e66d1c443d42850f74f88d72985160ee50a14950f745c4546ad7082b572e50459c52b110116617bab428deea1a3c4c44c31b1e8e93c2dda42c56b1caf010b11709db3f45856bb58e630af769c31301a47921a14af70821c9d1b73825b1163cad13769cd7b31 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x60001800802000000000000000000000, 0x400030281c2000000102000000000000000) :=
  check 9 7 17 0x1d5425e9720714a91b2b888a3b962613ac718ebb17663c9e16ed09372a1a1ad5210b4590c931caa30861e546b9010d32654590e46aa52a2bc234e207388a167157a545caa57ae10e55084d5caa10a1222732e4cea9468bb0769c5762e6127324c994a838a4419e668b07345abd7ae70876392704b24d425eb960a0a93887150ae5da050a166b33017b358da32859988549a2c45926af73825e73cce6a64a146490ea9010e652866a649da850c99790ea999c3c11e93848338713251f3589bdc25444e72ad2f4c22f44790e4309f92bdd0a49a2c9988f49952af70812abb569521773502ec6d0927e6aa106b2eca19aae51a1270b1770d2a53214c4cd0a8b038a3cbaaf0915c892a6a42c6ce2735eb9c24f294bca612b350859ab9c11650a14ba08b5dae4959acbce6176b987817250b950a5708f7297a6902ed72877297b2f8987aa1499a541e52a4688d42ae4095349733542826517355dab61a142930935785ca14ad5dc3421526bd85b845c823d1aa127457af6261728f24e9f31c08799a2d0abd85bb6626d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x2040001808822000000000000000000000, 0x23028142000000000000000000000000) :=
  check 7 9 13 0x42421656a10a96e886861458ee992248556b242154254bd40ce9d9b8f622ca96ebe4498a0a1d523d916e104590a9d2a64a1c470aa4991ed2a1ec0ea671ecca0ee0ce95309953264a2c214e244a755aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x2040001800822000200000000000000000, 0x2302814a000000000000000000000000) :=
  check 9 9 19 0x152754e95ab7126bd14929837a256e08519250c54c3494452b33bb42b44abb6562a6ed4466e091329d42f4ca4199d6ee7129a4a1a15b2924abd7485eb24a906764c35c32f07ab24ee2b4a115a5eba4dd3d4be0569dc75a48e29b9bae9048b7592f54050d29884af41dd92f59780ea612a66a8aba56f1712223f31152914c82462edd215922a4428989233554a641099aa850b052f5d21531f08964af4ad70c6c548910929953a56add3210aa1245016482160a9d0850e20c28543af4a62fa4c3a8755683ba4d7a54addd27c87123a10a5121e12a10a098672226121119c99c50a1e3ead0953091d0858e9542a4ee873888750c948a82166ea18e850c764a95ba5db0f038bb64a7a8152f594d2417a91308ee67c950d9989905ea44cf2e9c4329d66e017b3548c94e212abd3250a4f0bd4e9dc26a714442464a7482666b314ac3c9ecf8d82850b2b0955097b0f14b299dc473d89d13aa1324990dd4c85d1d52a610769d4e226e4ce2695bb5424ca141752a2850a3a4a14eaa43d66a0ea71284c92650a551ea192dd54a441314ca142466aa9444215eac999b3ccef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x2040001800822000000000000000000000, 0x2302814a000000200000000000000000) :=
  check 8 8 15 0x3750a419529914226add48b240999ab3e5e5eba41bc21cde835484ac457a56b8442820d3b3505d42b241750a41add32848a913ab72f5d27c84a93339042944e250a7424a854e92aa976c3c27cd627c21592838d86e9d41325e98d360ea9d265273ba144a9113250a05e9d522284ee41cd64a222649ac3753a21add64a0d331b092ba4955e925113a5bb4c95082f4c33524e1255e99335a5c24214756ea65227b278495da0a0cd59f274ca0c12aed32506a90bd4a9420a974a74bd2b43da85da07ad066acf25698bb5114c8255da712829928450b24aa2f488bb536850c9418107277ca0a5ecd64a49c32507374ce121baad06eb250a19f274ea0c9b4ca44cef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x2040001800802002000000000000000000, 0x23028142020000000000000000000000) :=
  check 8 8 15 0x61709da10174a251511e29b857a853e49d0637c8ee1ba9547bdc3151e314b92652a11776a3c715eabc2255a5c808f93cc4eaed023dc325264daad315f239c2862a6ec5c87be456cbc7c9153e5da8f4aaec0a176c54dd8b87717d7a3e41ddda6ec5d7607097ce31522ebb578778783b57256ba4f5085649cedd0857086d5d9ee215bb0d115569728786521515709d27baf407123d2dee15a244e22b4ef1743d76f9298c90ad21e57af5128aba4f99780c2755694c374c237515299dc2e45e9de2a7c9130f5ba2c2f493be4dd4e8c527464bd446844a4a8b5eb840ff98a257a4ebb6863149d192f597811247458f27baf4c52747b992dd42876a74255c276a247698af910a30b7532c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x2040001800802000020000000000000000, 0x23028142020002000000000000000000) :=
  check 9 8 19 0x9938a740cf389ba554e88d5ca2c27cbe3b4459dae98a8850b7a0bb48d448f70ff999ee8b032a2d6e44dee992ec1167b995eac96eaa43a56e122e98a846ae404cd066b4327bd4c939d9e4d44284fd0d92f5405132ddba39c2e5d27a9931512574884a45ea80b763610acf0cf2eba444bb61e0ee31464aa636710a92e5168f1ed5e0809edce9509973b1410142cd5cea95dc5c386a6326660549d6528889d678dd64ccc19e774e92254a65ee1bcc92a55e03dc5c42a65ce9508d709ce122e12362a449baa95d867a6494a4af71ee670dd549921c2bb3de4a8f2dd1b09ac6dce5b9931716e112f70ff54b84b7988e91fee1314c98a823dee70ae4c9678b90a9949d2ff444b7325bb3345c344583dccb0d01bcc3274942832737b84ce2352511a92b851e9502566223d4192933277b927047c9cca6f5db74ed54824422e4a717b94c488e21bb253b44c9dc959387bcc552674e82a4debb01528f22e6f3189838867549bd110deaf93bdd8af9030cd64a84892cc515709d208574cc5153e4929d2ed87838d0c51e2692844cddd228747708339b48973cc423cb75c8be4c5ce70c5427827a249888d48c55ce26289455c31b3e49284abfcf97084c5528974c3d16054ba4e1a39140898d93ce20a973c54f947a2c3852a548955c87b44bb55ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x22040001800802000000000000000000000, 0x23028142020002020000000000000000) :=
  check 9 8 16 0x1bd3a09d7fa651a1528d4389945b1c12733cd5528889113545a128956aec4289508531a257a23c11ab9a4aa44a95a448795caf62a8b89d0bd98a544451eb90a0c555247c4a91247933277ca855e01d64e7f9ec8f50cc4b90af5092a5caa5171321b47703dd2dfe8b24eaf50952f95dbb4a186d225fe4362a2349288545ab4990ff56be48a844a2d0a7c9daa95d84c5128aa84a907fa2d428d15222e2a44a548489545af58ee113221a63cc4dd42813a56bfdf2638ef3102b442a76634b7f8c72a592dd45831d3a5092a85244265ba6783fd326946834aa52a7718a4e82b4c5ae8c5548a995cddf208d54d0415a54cc66ef9325ba8b338709da851313768e8b24b0d1093684698b2757916f915a629da3b4c97caf4f6172ed384459ec67867cce22375930d0997f82e5168531512193356e90d67aa42e5da1116298d16bd0612d84cd2d522642264eed578628ea56cdd2b45be51ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x200002040001800802000000002000000000000, 0x20023028142020002020000000000000000) :=
  check 8 8 15 0x385da8506f42bdc2e44458a5c97a8f959528b0e1a1aec1b4b9478ff08b42ae5522bc43d1657b845dbb47699c739da8f4a811aa994a22f715e1ea8d96b861a0cee105490ce21c285184ed3684285ca151f2b44a2c459daaf5ecc412a7719c5497a9b4281da952a9dd76314bd26288ab41b51aa10c23c9129512b8897c0f20bd2797ce3437690d70ae5161c27922e8d22c50862aa4a145a3d5f1519226447b2552256ad11aa94440c295958549a51ee7085568629c48554912c945844656950474aa2d76dd088a557612abb08d749c28b5c99221a6711186bdc1d5d2374324d28529a2d52cf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x20000002040001800802000000002000000000000, 0x200020023028142020002020000000000000000) :=
  check 8 7 13 0x8984bb456b84495c21c315225dabd08f7688f2147ca64ed0ed42a6ccea90cf8b895bfdd27c8a11112aa3b1514256be417c8f9585f5092b2f5d28976823442ab52b2b08556a4a18539454854aaf4a970a2c0ed8ba5476af62a11a991d21d5da70c55522f41daa14a8ed5ec544593526e2aa987abc1daf94690a11767b9c43df2ed2252a22299234284b97683499c7cce4894ca54f64ad173e42862eed0d23d8ea6292b3e4be4547b57c3d16bb04cb14c222d762255211544cc445662495314c82fcc5154fab5da2f422aed5ea2422dfe1329b42a85c2036a84a992a150911a314bb50a2deac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x2040001800802000000002000000000000, 0x20200020023028142020002020000000000000000) :=
  check 8 8 15 0x1bac70c742aec6e8dd5d98e152cf0679c4a19bbdc9e31c63b74cf4fa2c31dda0eabb458de0a1769dc15e7776a34388315424acddee1c437a54c206292b319bbdd525da2df224e952359e6717a12a992f4697b83b57a56a1476a343764e15aed3763e3e4e192a02996385cbb41eea176a655e284bd0bd8e876a54694e656f72bc234bd08d31656f7278ce610892793e2f4c93497285458b90aa9928485056b1c8e8b0ad7c9c22840ab279888b5ca543390f50be5db2b5d9ec050a54866f0264866f3b4825caa5ee2a4f9050bb5127cc5c4c63a254bd2e45ec74ed4b66e51c209747c9bc7cb2443c82ed2e656f7458952f4a90a9368757ca6454a2d5e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x2040001800802000000000020000000000, 0x20023028142020002020002000000000000) :=
  check 9 9 16 0x3264abd07b33d0a8a88fb3d520a948b742862a0e33567ba62e7084564a5cb857a8b13a1f32d1f29d050bb66a7099d5213ae9384989f2629d2675e8285ea495db150c97ab3c24aed8a99ea9384455da24ab92b5c2bd1c2f945c3c76876a843b55a8d264911da222dd43ce15698a8b7c833a14769ea6ea3c2e5da6e8dd7c9c28b54aec0854ed1e6209f9297c1c53a1175da2d32f94555a1428aa15c213a7507150b8426d0ac97a81c50ac908b4c93a54be5bac722219e857b85ca3d7608d5c85cbb542e9046ae5d264b3d011721d56e2e85249e912b592dd07fab5c27b856a445cb862a2143851ab93259e0854e9228d444c50b74ea64c96ec351649492b74222cf42864b75230d1ee495ba8aa02404374cf64bd4ed8b86290a8f11536ab61a8b4f82357645b841c30d45e368781425c944ee8d192c506743a1517151d286877116b94691e2230d0719aba4389c2b942b3c3b81a4ba774596e26acf2dd3223c7aa2c8564b75521c30f071928a98698a0ca3a98a611c276a14da8b027d5a629733143516879c3153dd7b33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x2040001800802000000000000000000000, 0x20023028142020002020002020000000000) :=
  check 8 8 16 0x9942aa66e4f047bb65626c22a8533b848f092c550aed5ec3c3865612a3aa3d3e5e86ecac76a3c9b03b6573133cdd47a7c86af50a0893793e6b19e38464b74cf4299c3b4bd4488567886b25ba8f54bdc1bc5ea3cea05cbb57a8f1bd12af0ea222754c85097a4a972790e14499e69428375fe76aa43a66a455db17131449c2bd388710ea2850e6ea14b61e43099e54a643cab433cd20f58bb3d3222b172a5da70879256e1152e95e9c4be22e86c542a4becf978e907170af40912eb3dd3178d82223b2a9742f4aa12a39d7a912e9c46297a2f62a245ba750855e842af4c93c87697b15214da1929118a612f43ca14a92e96c12aed9584aa44b933d5233c64a230d0ed98cadee6f4796e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x20040011800c02000000000000000000000, 0x2023028142000000000000000000000000) :=
  check 9 7 17 0x9123c10e913089506342a26125d10947912c908799bfc93147478a3cfc631bd123fdf23d96623c23cc649a247b08f9f8ff7c8f61ed66912dbdc0f2950958aa4c2569599834a561216e9376a250a072ab4957c83955a8accc569ca4296f0944cac23eb78d8ad7283dc95ee1927b112b784acd227308d244959c9520f2950a246c041c51a4aae62a43d1f15a92bddf20ad72a22915987b42485064d065f1b2dcff21242c3c5c8ad2f8db4717223446ab4be15a5bcbd6636ccc1f3253895a223012b51a5492a0df2f3e4b71ed671f26a1dcf6255f20f69159bdcc25041ecb3afa5f3f3fc8a87342a130f25e2151e5b84a8809446f1a50a8ad063747037cbd2a0de7907328aa50a0de915681bc8aa95bccc0ca853b55210a6506f1ee627943d2b1f12a506363941966a953d876b942e4d2852a51ef744836a351d3e4172893292a21d0a1dd5b43042a34f93886d3e55a5315a4287744add268b0952251624a6d095037cbd2a8ba0a250ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x20040011800806000000000000000000000, 0x2023028142400000000000000000000000) :=
  check 9 8 18 0x8a8b234be42cc44fcae7b1411419ac248b22932768155270946a2413397a161e12f84a254625e6d1ec934581852b2508d4aa8c992ec2368e498875da2e62126bb2349906142a559f0d084bdd0f9a8f707b95e6b094a8499dc06798d1249954919a8f724d2b095193226b2512606944cd48d24e12379dd7623eff16e8f9fe1fe7b1bdee0712a92b354493c2dd268f86f3fdee73037a64a1a08710378734494499a0942389546d1424c8e2659a832a44378da38a64a192aed16f90913982b96c8d49834b3cde043994a1429226d0bb1bd42489ec2929124cc2cf146142bb28d0f9884a9226167cbc126bb50893142f728d22f99287b0f6892849fcbd11034a3d0a518654891acf0a1878735192f5dbe6121fea107b3291acf03da850f28a244287f9ec8d11aa144a8c0f6655090abb7683da143b4f68d12ab9126a10262f73dbb4a289093879257b8ff5dbe516e504ccb484932f72dcf6439090267352f9146530adce6065309133f0244e70d97ccc30a4c9c8289c4a19281bd927130912273353e4435354c984ca0e6a59952b1f03093cf639a3609a944e75f33bdd16b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x20040011800802000000000000000000000, 0x2023028142404000000000000000000000) :=
  check 9 8 18 0x1bcf62cd165d9124985d9bc930f6ed4248b47a8404544a2d253c83b662570de3b5760df2522ced2d90e7b116063989cdda37a245080de5792a84f628c414d28b44ae5ca015cba37a0b25264da05d08ec98ea2c3b9169944a858e0de21d1676a8410f150918ac7c43ca6573382663a6506f3b4aea17b9766d13221a6f264ca5cb3c47542285ca27f1d7683b4b6511744545a2552851314ca227c81b4ca67d1d11809127682ed32ff033a2e2a32aa40937c8da71458bb1f30521532c703daeca32148776916e55080ed549462a3da2d728d0ed3d8c78a82663e8b7c88b076bdd167b04f45a65661153992f639f2599bc31ce27c966991463d966ed2b87ca2c2cd8e9923c46815516717c8f2a34981a4bf3511aa317408fa1d06399147b8d28f9a941518bb25033e4af742831d0eb333c33e82f9339bc47df211a5f5191e0de61175664490a8b067c9682059d04ba575091f46bb4106459948d30847cdcda47c28d0646bdc3fc8a8b7c8f91413383e63f3532a0c6d5985999ca367a655233c9792f37a14184da6786103099e6acf54c94a311a5082b9ed46ed10a4781da4195d6cf61fe454140de693b45e7b082cd48aa344a2d7295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x20040441800802000000000000000000000, 0x2023038142000000000000000000000000) :=
  check 8 8 18 0x7307f9cc9e3ba8c1ece61ed5ebd4492a07b32a140be8b3990a8d0c24e8572348b1164ebe5ee790734281eca2f74591a008d2293cf63b97c1dcbe73a590a5151a255a07b146399451689255733102be628f4488523419f33398f97b9e41ed165191a895695311075518569467f9cd1a2148f0bb4291e1d48f24c9d8e88f2149d46cc4da11d4296c872bc08ebb2bcda28caf2ee8e21412a3b9050a5c9163912a750429cdee5dbfcb643cc4f6031cc4e6850135531d2da8c2754656a340854fcb69b91a4ed263a1ec4d4ca8d8483dce6850f6af0633d88d4ea8c2163a8b989451224c07323a15ee7b04ea2cce0339ce920e7494488b4e8733abdd0b1d59823d52275473f23b0f1160ee7351a4c0e737275165186f57857946752340f74b4594649d5f319a822cce7328caf2a63af707b1524a9cc4952a5ba5aedf2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x20040041800802000000000000000000000, 0x2023438142000000000000000000000000) :=
  check 9 8 16 0x7ba2d170612669145a2edd0176c5275125c8855085497289285173398c74037c75124a88b5698b33988c72668d1174ab15bb11048c041cd22ad8b8898e81bd227525417cc249ca38bab50988b3c12a6e9470910f84ae52288824ceb17424b350c142edba0c28962846a455a3dd420696ea74274f2ad2547b849c34aa66a49cc5ba19ef756a4412243cfe6a0b322d23357b8730e697ab48f498733dceaa19286ec449ea4a9108ebfd760915692522d474b49a862e1168909399dba44a4412731445124ab1411a4a9266908a46a266237434893469cd22ad0639766f2b84ea8d260c7979765713a9345d1aa184be41951620c3995e37898d1d160de733dc8e89488c52e4489ecb311d7b8e6126c78b82ce0a8b9ce12222a924c4984e9951b7fcc488acd168942849c24244a929abcf71bc62901085319525b2369990a0c7337fcc51210f98a25f28b4780f28d45849a2df33104698442a12894598f11116099a2e62599ccf788823517317f84461331494f77ca455abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x20040401800802100000000000000000000, 0x2023078142000000000000000000000000) :=
  check 9 9 16 0x850612163e7b031a163a890a31468d9884ebdc2e5768d3680e2a32b87f99c8b5dcc44cc2451ce6b93d8424b9519ee2e950858e84aae51e4740ef1d2da8d190399ef498ea151213fa099c28c43a2cbb2be931d12ab94662aa90429ce3a0953da14a907b4483b9b44a9ed0a737b8f7052552734282e8de85448329cca912554a153a49c751715a215ee4a9ed16b30ff0e31d1fead8a884aec28cf7309760e26145e1243821cf673062938ea2c1dd1e4682363af70f739a4d1611d39a2d76ad23e7b8989b64e126116677b947310a243c94e69d3284dc15ef7939dcbb2ce6a2bc499ccf792d140e68d5191e3dcaf3b97636966073579768d1467708f9b829bdc715198cb3a987ba8cbb7fcc44e82353a737b80c667469cd5e1ee63112a9518af5dc74ea0f6116615195e2bd767f81d53aa32ec24d3a3c95e2bd77273983992751cd4518a35783a99c7b0c2a339d4cabbfdef3105dcd4e219c39a8cbb3083dcc3354cc252af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x30040401800802000000000000000000000, 0x2023078142000100000000000000000000) :=
  check 6 9 12 0x4cacc38879235122828b59a2e9504dce6f71eea32eeaa127519ccbb4abe44688d08b519767b33d2ab923233d2a3aaa4232f742847a24952a405d42a567e7b06198be51611254a3d5ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x20040401800802000000000000000000000, 0x12023078142000100000000000000000000) :=
  check 9 9 18 0x10b1d212bd27632891157c81554645cd44cd3a24d16b305ba4c8545af512ad1461ec478734abe55a07b4a97d7a05999516ad4c817546952dc99031be4f2ad0b74281ed2a7916e730f2854588f57af512020ccaf945a241dc0ef3f3dc9d9aa254608fa8c7327d2d165d81edee39a2566ad2e4099cad6e894e813ab72148fa09f23da243dae51623d5ebd28cc42a4bd448679672d19f2504591512bd4a88d1151ed16bd12616e9345acd5a10951a343ca2444ae40ce5b9147b45accf9012a8914d5a5bd04f91ed16bd9898412a56c3d6667854b3d152cd2d2b8952b4f62e51a11aad256122347b172a901ed16b99faf424e2eb38c84566aad022d524e91e7e399767bc95097c815a7b45c5c4951642af42b546cf03a845bdd0f274bb9ac755af912a1198eb3d3a0ad8ea14731264cbdd16b3a88a30459b63ab323414dee11aff5189a92af793846a249539be4235121ee8b1ccbb3d8254caf705323412a3dd2dfe737ba2c2367e7f839a541e4ee45bfe96a314b7faedf207b28a240ca774e9263d83d9dc229f26745bdd66ad2e44e8112617ca8f3f45af66271 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x200c8001800802000000000000000000000, 0x2023478142000000000000000000000000) :=
  check 8 9 15 0x75449baa909da5847aa49d31656f9111325127cb1c4e91a1428d4a846a242352acf374474ea649ba509bd521dc319bd7b3318e23a6d5051a8888eb1c6492b4d63b1b0b95ea3c7b09d2b58e31d0d88cc5122a41c53a488091999cc83a099d5335054d0656c96e888aa40ea712266288ab4146a94a9ba2ae674e846a84a912a7b1528f28e57417ca2c519420891ed1651cc4dd9a84a916429ec88a361a2544a811e693284ea0d1b3525516dd33d52062cdd1ea94ac910774e820d8a6e92a635499c12a62984a933a8c4c51d4e94b0ad276968fa6e4f18452dbaa99a898aa52a8b7c87111da486362a1a0694298c7e046d249e838d94689098a74ad04ed0506c5a5be428d1a47df22a454a7413541994854e98a510834a8836299261a0b758e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x20048001800802000000000000000000000, 0x20a3478142000000000000000000000000) :=
  check 9 10 16 0x549b44c815543414295a0773887b23e028b5ea2403d9cd42894580f67744a2d5a5eacc4d432a64c94291a08533a74a959b3c4056631c4ca1ab35698a54848ab4308e2649228b1099a83d98b0904798e3a10a413da2e7e891414751684acd7a132b30eaa909159ab43da559f110f61462841063bcfd52a34acd40ce631ed2a489be4a19c1eca39aa54bd0c53884458a8918a955198c3d8a1325464d53a778482544c68283245524ecd46f0f654abc3d841994915493a2a45498c7788a8d32033a366aa126b252231f111988449bd5a15a2858a4e84ecd51184cc44de229ac7cc9338bd2229ac7cc93d9cc928954c88d11198a3b3722213a711d43a98c1852a2451a4ea0e6a64cfcce1063758a314953a99c7751aa51631449d06244e695095489ec8f05e9ba651d552444399c55a6294223439a7439b141069533aa44e4de1bd1e3d9472ba0a2c1166528dba4a8459541dc7b5191695508670ea38a2c7731d5a20c8f04ecc5523091e8b020dba4acc552a32581ed8a5692a6713a4aabc41891298f614d8f4b0f62455230a2cde254282c751b14ad8881c546a12b52699a9847aa49d071478146913acd52a2455a0e29320c914ec940731ed669156819d663bcd53b0909e1bc7724d3a0779f99d520eaa951a659ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x20040001800802000000000000000000000, 0x202b478142000000000000000000000000) :=
  check 8 8 16 0x1669192cc5110c919309488b709136c5c48acd3acf0c93383ac951e8b86485bcc55227d4e3e0b7a0c5d268b071569224e892ab4c527424c8a9584893089388ea95077234cea92449d4c854d7c309d42a67e11a4ecc56e64a22489ff1f0ee30a4d16a3064952719f84e9333913264aa4ae13245aa44e9324a89d2a4e22a5226f213111124e952c98f8489b49522c18a45389cc9949abc2a51a4e830a2d321cc275fe8ba2c87388266832f448a30738486f4ccbd2545cae4d42764a1cd164c89aa65ff313244591a0a999546c54cc463e2127106938a748d0514ea6526c718e126712464a24e2e12a494e2449cc9184892d4d1112a92c5d1622c45a3ca3049cbe121c62e9562847c9437abd170918fa2d52bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x200040081800802200000000000000000000, 0x22023028142000000000000000000000000) :=
  check 8 7 13 0x1c2b92749911a3a53a568889c2ad86a2c33e0a4c867c4484b8499869ba95099389220e273678889c2895c89522c11b3584a2e45a2488838a2d1b150d21a4f62d81c66b1d35b3d5a9f0509d4e19289124aad254b7112a12e6120953aa44892843855a50a1516e5089418e62231f4a9ba07567c442851ae98b80ce8348a3495091889c2890892229512a6727cea2229538b3cdd4584a9d471042ade6286b7532a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x200040081800802000020000000000000000, 0x22023028142000200000000000000000000) :=
  check 8 8 13 0x109444244955c8dd4eb941372509a9ee4a9130816f3f48ae44d8614892a7b84af4244e18a9ba1415bb7532a913e0e29f17a912549d928bd0892750a7727e1226715266dd8b9cc8b89ac5c4e87b44c257a11ae954abc44415d0a4cc5d2a06eb14c2957286ecd442c5c9954aec11a44cc57a4a93a47dba4444692a2dd12bd8a838a244ce2e72b14464c5988399c4c58a8770e64f44af50a1cb33119a08c50e948a34e11d6671504296ebd288ea8912206133add32dd5484cc5ce50af3a8d24c91a6eaa5768b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x200040081800802000000000000000000000, 0x22023028142000200020000000000000000) :=
  check 9 8 16 0x1b50e8509947aa46295a5e88f0a19a8449d5ca1c57a4f27c87428244ca7513162912749ba18462c44ff959c5528b11e3b88ba357617717548494ce6d5e93e08d4f84553f355698a8b07fcc42b622dd33d0a07756a3576e5034a2d0a3fc234e20e29f56a2e2a57af423c87264ce5781c4bac50a1439222f8c52f4e31508d74b3c1dc4c58a42a64badd45aa6665312a2557a5c9ca0dd95a55760e54891a4a9354462a4a5bb2b27d5212250b941caa142a7c1c44d5729126e62bd10e20aa107198af4b7489864a12a7b12a468e9508712557a88c542457254b744287112a915ca2211ae91c51154b3e2e0e13bc344362e112a1274eee5067ae51a4a90a4ea7c1ed2a2dc4fcc572bd84886c245ec7c8b83dc5d1a7088d385523958abb067488e23a49517552cf1762dd12152bb6e82e93c19d229d1c59f53045e2aa11358a846ba59e628916eaa43883b91a718aaf4a63148892a8518ab711a3fd1138844c4444bfd2b31042a566a038aec9e8d232bd384ba0e246aa62217a893156f1516e07598c458a24552dd95ccd1673 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x200048001800802000000000000000000000, 0x220230a8142000000000000000000000000) :=
  check 9 8 16 0x39444af450870a25521d4e14a97b2b1429f063b753a1c28954a0c27cde1229f5981ce22bd13eb32a4dd6488fa1e9888537a2454acdc221e850c5548a94693e23b2b27c27d0a8323a7337a240e72b46992dd7fccc0bd37992894c4dd063a151283a985481dd52ff6ed1d46325662b659a240c595c75126eb2404387a149f51d1259b84475ca2571d27c9a92b8e97a4faa5120488e6a9a0a34c96ebfe668b04fa2448b754605d50a15663142029d28c854f8a363a24dd08b5693e489bab3648325467b10120d0a5692a8908b5698e54acdc227c4adbaa914c11add99846cc58e8313e1129f4c4a0b750a23552a37fa652513613f0d1d23fd11569bae52989b0e13b91e1bae53488f4d97253548929dc414ea184eee54345485cb85050e129cce4a9f037995ca4d44063a6f5499227c46b943864a2561a13774994dd2241c28534a55caa999a2ce60eaa9056a14394d28f298d61ad329f03894d3e13e4794d528b518709113855227d9261042c153a0eb412031d548f68b0959488586824aad3da443baa488a1423a9d2791d4286e92a42905528b9aa6566cf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x2000c0001800802000000000000000000000, 0x2202b0a8142000000000000000000000000) :=
  check 9 8 17 0x9905da554208b39d0e2a2a422d1a916ec5c569052344ea0c42ccdba20a9110ab967835ab4b94f8376933106ea8e824cab4a163841a2471284519220a38b91737523353084ce622628e9959e7328d168d0856788b6e89f51906995484c666710714c66a835eba456820c8667aa52a8f9ea04aa3663335e9090a350842a8c834ccc4f56389509587a14215525e88508544af55a043e674156952890458ad44d0667314a9cc99885112954c8255429922e62a395b8431c8b6ea6222d9e43c098c749e8b87a244ab3c62b740be8b98845cc44ab3e5a6eaa45d90a11e46ab59e056a2d1a856e94e660bba4a2c88a24c5046aa49d67ba4f513a568504eb3133cad4881429d45887aa48496ea12b6673104d4caa92b5d2cf4688b13170ab5125f06f0f656a265617c316230903a91b413388d3691333988708ea46d059e9512218445a4422d23354a5114689562823422d1b31289a41168d3395a914e84c56e61048cce2e8b54b74e60b92a5d2dd2244886e9bd526285e90cbb848a9274385522e63a46a2c2e5169f99cc5063d4cf12ba3931374e6224dd4299e33d315dc243768e4cc5cb7434b3d0a07599a2474b3cdd54a2d46e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x200040001800802000000000000000000000, 0x220ab0a8142000000000000000000000000) :=
  check 8 8 14 0x428918bacc10a9d284ba1741339bd050144967175e81229d45c5c07538a74858eaa50d67ba44056610a8916644a2c4be63090733d91140513175e82e62e849ec2dd16b305ca44bae982811b1d988e9489cc2ea14b71174887346ab411a533b81d56661080add1a4492a1d280a351142c5ce63a50d10132a6a1d31d20311429cc444eab345aa59ee508ea166620341494f62220868545ccc41a651222c09abd489520ca91459cc2255254c775ea0d6e05261a6d42cfc16e778488485ba25315e8849ec8972d6c99aed16739782e50b3512a25516730734892ae51012e50a468611354a833994891dd0a8b39aa59ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x40001800a02000000000000000000000, 0x222023028142000000000000000000000000) :=
  check 9 8 15 0x225528b4250a56b847a88d0f549ab4952661a1cc42919769d28b54b3c508748696e99e674581528d45c04a310a4993222a772be5e03b9763e95202e551a24116a92b49e1daa92b632cf045c452a4443aa4c8b5697254b762ee70cf7a88d11aad2661a047b3deb174a886b3c3a59e1c28d8699d17039c7cf59aa1a033bd4b923ca315225068b5484252b11042a84de1b5171d26210946cc6228945c869118b91d3a50d54b3dcaff047a2d0924c2e6222e5268d024d3284cd5f2ad7081729550a2a7b10950888a2d0956be5da1ca9322c3b4e53988b3391e12a8f499b4508285dae515ac7519ec24d8e548c711ea91528d2b5c2088ab66645cf6979cc0b98e98b0997a4c44612a372a2486a2e0ed36a3d261173abb417ddae50769c4c6ad2a4c503d93dda9551be5fe22206ec466667458f603bbb64e7b4be2e7f98c8887112246ae4a14462e7f84c5ca1ca4d1c51aa12e41427b8ba55da1dc7c8f97f99c17ce27b0ee2f84abe45f374cea9071284ba88b15167304aae4990e22b4ee2655f2f8ba4dcf2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x40001800802000000000000000000000, 0x222023028142200000000000000000000000) :=
  check 8 13 12 0x3d96e610142ed4449e15a5b0a92db756f3f0951531115248adeba2b4446727126295768852a41d5524e93e66678fa2c84884a74bd8282455a44af42f4a145c142dce6116ad2249584be5ca0ad10a95308279ecf9389541acf64256f1776c3c1430538421ea12f66a375927b4582a61f3504299c7b5092305474e14c81327710f569cd3a1c55289038924a18ca1e85043d2a454288cab4a121516670a1878a14a887a658e0a182a6487a5473459eddaf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x40081a04002800000000000000000000, 0x3028142800000000000000000000000) :=
  check 7 7 13 0x3944dd192e83ccae3a1e55a4ac548a8ad88895829b49920a2061a11195a042063e9977a5c0d2958a840a74950f299286081959ac879793d2572f77829a1d3e858b885034a152a50a4c27497a148f34a3a8187be43bd1e2b4f24388bcac95a3d02a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x40081a04002000000000000000000000, 0x3028142800800000000000000000000) :=
  check 9 8 17 0x21e22e525421c4ac3e62f9042a24ee112951dd3e52819e2aff2031f4baf411e7925e512e5011c57a1e55a175422e4792854a10a50c743c87710b358ee9726d0a0778fa16974aaf4f910b3d90e06b4b9ed763ca94c249c9417b014e857976714a81e512712b5014994a12a17d012553a7b0894ebe42e4f6a50774a913151122bd2a15e7b52aed0215e89052a24f210a811dd0ea107ca850a9f2982050ea52541e52a50a14142854a887a1d4abb30c5c08982a7c958582051f2b779111768110585976a58787128408995c2d3e13a4494b2b87c152f1683ca3c27c77aec93388f717050974813c92a142874fc2e961de892843bd2e25c89479e43b9428712642d0f5ea550a0a5889940daa58ba840c2bd2052e1122f4f65f529e4027cbe813da24a58b8449c438a04a55ec1422e7182844cbc7b5e89599c8952a563e8b088a5dde225ca22e87be43fcc240b944e92e42bbc4b84792f41113117283899d032f358a511d4b94aef07fc752ee50ff0ef7fcbe3a4c4ef87be4f21128b2942053a9592e9f0135030f95be60a45c284819e8853b9ec214ee8903d9371f33a952a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x40081804202000000000000000000000, 0x3028342800000000000000000000000) :=
  check 9 8 16 0x729dd124c888b952e1428911f8a8bd52a2c979994c214ee05f44ccd1615f0f222fb10b334b98c1155499477a8516435326e9cc8b8508af8b94c508857795e8b12e44a665615f170715791677c45f69304465efb0bd44ccd2e4194e10af90ffa0888a247b97b941c5f219d4a814c9ac038aa49e8b39845ccea54180be8b99cbcff49a1c8795e50c26467a19071f43c20e2aaf4090f10f4c91f44a04205324596e49a85f2112a507d94f434b88908b33a0cb752a057b050c247c8bb7502142f93950a1ec29dba3d87b4c9ce36204539ec8889905d5387b4c902ef436363bdf67310f45df2215f6932081ecd257c44ff0f622c7b53822d4e414b95e5d12f0d0fb4283da648b8f8267114cbe5fe3755e102dd3e4729ec3bcf72d539cc1ba6757a4e561071f0670ce978f91b0bb336e85e8bd7cc7c88b74e60812799d066117a11138c6d3324c25f2938bbdbafb05d2f63647cce0612e99d06375268b3b845c7c30916dd11537666f903d39af4459ec374ee8510f46ce625a7322e3e82a651295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x60081804002000000000000000000000, 0x3028342a00000000000000000000000) :=
  check 8 7 14 0x9509b43aa42a5025286ea644aaa6233d41417a850953baa6672f22a0dd42a553e5e90d97a0a22450a2299b742568e2f62a54a7c4a40f64ca7652dd4084de7a97a1622ef8d9cc15ca73bd060532faa467215264f8670cf110674392a5f08788cbc9f9984accc2f66641a141c50ea9052a54439997c0a55497e672f1ba29d0652bbc4154e9f8da2c1ac4454f433184461a145889c552432220539748645c465eef4989f10c97840c35de82a4e4e2224444657244a1c95548204a543c557b3f1114aa7e669720288a0a2f4f229505126954184992b15082cfd265292e4a91502435112f417622893741268988a541029f399260a632a0c4a916938b841c557b05388570bd859cc0898bc2e0a35a0cf6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x2040081804002000000000000000000000, 0x23028342a00000000000000000000000) :=
  check 8 7 12 0x29449a2c25d0212e7f9cd330d20208f40c94206028ea652e44b949880be5d9294d2e0b798a3d1625ce6bd26223ae512e1854abd928a52030f8b8395262854b0f0889c4ad29a7d16870ce5786ecac19d2ebd294c246c4ae2252c3c444c68f2bd1614aa90f613ee51fea96e91273020d4b0f23cee47d128b4ca5412e7324e1e578af4f852c3c1272b87a2c22a9395abe2e0a587d0443c174f2534b95e23c32a0c8945a057b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x40081804002000000000000000000000, 0x2023028342a00000000000000000000000) :=
  check 8 8 14 0x3942951943aa4bd30932672321178a93c5f3c85eab50e8b010ebd9294e5b4295202950e8b5ea2f1512f21dca4f821d4f152257a8511945817ce28b2e46743aa66653095c5c4aaf46eabe2a4f41424c9765e09b6ea652a67047a56663ca2d0a23c9911999a2caf2221853245912955498c7284da652a5e81de2f274e85e9844d94a9554823ebd82c54a9098b74265525ec7cef3ba551622c86c5c8292add2a49b57a0c275321de8525671132a153895ccc4282550a777f8ef5ba651222c45a671d29c08945a5425516e599842a554f1104fa164a19ca92dd161fe8553af4888894a88699d1625552999885e9841df114152a509330e287255528b1de11942a057a50a9e2a1028b29c2052a3bd1657c44275de2230d3bca0a74283313baa65e0a1cadff3106919c83110ce8b12f266ff98aa52a990afa1c15ba73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x40041804402000000000000000000000, 0x30a8142800000000000000000000000) :=
  check 9 8 16 0xf717224213317fb4c2e4734bc2c0814794488c64da2168f27c53a74f61a711102848815c8849dd2669c2d2e069d166311448fb101859f73310a4492e7305ca5c8985a4c12f419591b7f84ba144453184a25ded3358d30934bc2c24ab785be412624dff0f3bda7312528ca04f32f040c4498bfc639ec4c6128ba26361269712e97c06162247b1270b7d84d92e459047912e4d9841198bc04d29d10b4ba04879114c6128ba25a68710123e2e206220818bb4cf61768f0c79fa131144885a050108153c452e053a5d0a5498437823da72f848f68902ed131d3782e98425ce67953bfe620a706b29cde1cdfe499950a4780c6ff479266f047cccde49a2c08524ca26f97c251214e7909399a128956cc423a654295a12e850de45a3d1210947a25a7117cc4c15f0b459f60af85a2d2529c40bece610b5ca2488be4fb99840bfc4ce7f110a788be626f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x50041804002000000000000000000000, 0x30a8142c00000000000000000000000) :=
  check 9 10 17 0xf69528c14e4a9ce5f1195842c5c2863b3169bfc254e64482154e931421326b1094c902a7399132f093204e6959581d52a56ca45ba2e2b4a19e91103acc666499bd0929d2a7bcad970f063d062e0994da06520e727888578816992e49d040e741849e42726f445025080284cf0f39d054584cbd293aa54a0bde560e6419a64c9444e932b724c478264a241a0820a1c282a93984fa7666f76ea040eb2f39815b2f39b1cd343842526754a8ad13e12f32e8273378854c8dd99a05eea192c2c25e8b494a707956822cea794484a9a5520cb22a24953089d889849ee9d23d25289bc063a261f2f84a4a93044a14479baa93181e63a3aa3cc22754eff9888e84bc751242994dd409171164289ca5c53b1c9cbdcca84a649511d1d4a2097a2c2413245bdcde63c74ca89051a14d244ab42167223a852044750aa723cca4ac4b9d512d3024cda25e854c92a699cb76221065122e8488ea24ea8514e1b55e63b2c8f2b47b847ccd1629d8e9913329e630f0859e830a15323a89ec2512dd021c759dcc6668b94eff109988878e8989d46d6ea4c0f737cae4a22e4c94f2b097a9d8e7b9942aa251d04750a63cbd1622532116429954ed39ca054313 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x40041804002000000000000000000000, 0x130a8142c00000000000000000000000) :=
  check 8 8 15 0xa34cbbc286824580359dc9e9904093d329d399772f6ec2c46e62095959eb0b4342741e4953db4ca927977170975da9d022629d2a41472d98a2405da3d1333988c244c959ec6f424428a38b8ef84a25427512ba0889a9d2e44a063a226972ec8506f3d8da26c1ce128bb1dba6906394e416ea0498ab44c4de3de1e44da66e8989bd7651896aec8528e2e10f989de4c5a72f376128902ea251e08f98a249737a2ea9888c728cbb176f50a1399ef2b0509d495a6cb422e88d1c429ac4aaedde89b4c8e855063c4d0a5d83bd25471d4254228c1469a8521a97a26bb88a2434c2f90f0d394bd65e7bc2e820d38ea1f412251340889286d344c84c2e229702562ed30853a8a921439a8ddf1ba0834cd64aca50207321637415092f44c4be3669a2685069a130b97a5c1a641424f6a388b7532ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x40801814002000000000000000000000, 0x30e8142800000000000000000000000) :=
  check 9 8 16 0x10e089429e51657d0cf714e22d122644253a4c952ff3ddba730ff3988ba2caf3c8ff43810a898ed05ee83054c6d0f45827d0b1b0a52a50e8b2bc97bde22fb054a0d5e399264b852abc2955e495094bbe5293fcf225d0e43c0e6a17cc24fb7bb2c7c8654c9173ed1207c92d164bc7517568f707b5e8a5225f27fa5c3dd128da2c25c8b37532a9a08073538e29795c751722e19552f903992f1d4c9f60bb390f78ea5cafa0a25020896eabc4284fe728b2bc854495252c74ff1094588ea3dee109879cc42a2c45abc1526f4268253bde561262be2f394484e9cc8b3dd5af95091b10947bdc0bda0bdcde0bd7bab6124ca5c375127dabc1f70d9c90a4b88521a970854792e895693252845d5e893dca57ca2c2151e4c822e7a995287c994e2a988c4c5384cbfd1f46c21440a2e3a1dd327fcfcf6264899114cbfc32d3a578f24450b1744810abd7bcac40a825055b134048484250a612257a86c4488a264bc86ab6122266b444814cbfd2e06f8e9fe6106d45a85110569863a2f6229752835a142967a44c4d0d093127174494b1108bc4c791dccb1d042d04a18bc944250a52852a3c2762e84a165e475093c8970614ba14a71094bcd653a3e2608587d051d08f4bd0b097bcadf2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x50801a04002000000000000000000000, 0x30e8152800000000000000000000000) :=
  check 9 9 15 0x9f4291689a08a553c451d0858882863a49d0e12147114cbfc4a67a7bc3c1ed4a0e265a549909992a144a5029d0eea33584c92a6b5d822d465f43c43d0e4aa9c3baee8614f0d32c8919687a1c2067a959dc5c264a745e7622aa14465e040a548a42845a6453a054a4ecbc518a094ef75290a4e8a50e69522cc727533319e814a8b2f68711052b1d16444a54ccec2886394532ff045a94ae1333110a4bc4481099518f642884a8c992289743d04d64241328b528e26f085a0a5c8f22e84b75772f44c4c21297265124e843e82f72ed0a21e718b838cbc23e5e23e260a8a16126327c8b51a242252e4bd0a3b8978982152e6b51a66221ef0f44c3de1e8ea26990a18aa227ba26a70bb6e9420ca50ce49f428554753265c5d022ec4e9766f22c89a5c4ba8c254decb0a388a3d4a2148f12e8a90a479e42652e0c66f29d0a4783794e8509939a5cf32f04c9550214f1545c8f97a548480e31131a5d3245a8d272b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x50801824002000000000000000000000, 0x30e8352800000000000000000000000) :=
  check 5 6 10 0x2be232b0d71722a4364a1e62e09395a5c8fa9624e56a331cf784cdc95a8649a2f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x20050801804002000000000000000000000, 0x30e8372800000000000000000000000) :=
  check 9 9 19 0x14e9311450c547bc9c22d0a102bb25cf709763a9c41814e79424e67bcc4ca4091532212991ec814a8af09737bdc57c9517262ff0794cb1d4b3d0b751850adc8f25d7657a4e7b8a310a3c9025492a7b8bc146938b96e8a12abb4fc977fcac28d0925c932167e2141bc8517a2c4a97b095d88b0939e89e9921c3597621d26a36389fa5c212972dcd63fd26a31095b91e4b9fe45aecaf3de562bc84a6431d2652a8c3ca125796cf793884a8caf0de4c91693212bb1465d95e0d29911493639fe18e9922d4b3d11622d1e5189721428e22c7288479bd52f798a24264793991231c39a6487063a1cbb22e5e93a2622116932ed42ad08b8e811f414994193a3f091025064e9c8732ec84a5c8f95a3a99a9931042cc52652a828b11624c83638a52052e12e894ace24ea644367a56a9e7628217b41849098fd4c56c756f0f11e1ef4193a2e4463e184518af22cd2a52149d052a3c85a0aa425cc784854a95ee429164ea6425622819e8971ee992149d2a47ba04459024c5522129722d327103dc9cde578af51a5425e852647b378bb28d6ea19585bd04a125e16ebb214970a328cac63c9e820ea43d0543094342dc5b1772f31c4590f1f84a2e45e7221497212bb18e8715e9fcad27a0c4512dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x50801804002000000000000000000000, 0x200030e8372800000000000000000000000) :=
  check 6 10 11 0x4b84bc24854ccf4539cc43e7244829e871145dba12f538a740d0ca93fce60e28b2652695025489214ee479562e24e9324f110893b87742ade1203aa2622222895bc25baa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0xc0801804002000000000000000000000, 0x130e8152800000000000000000000000) :=
  check 9 8 17 0x813ca64206820f72d9fa9c044d2e5a98a3e952a442adc974ca8c8e84b9cc8956888b741313990a5514a79a38449bd27414c85ecb43ca95151b54ec706eaa4d60da4a97a858484a9ec504a14a9022653add4b54e2271f0833693a8a90aa74258e0112a925682a5a59ac1ba754ac2414a849dc17d2a7b6e931424850c29510aa904a95341a5cb43b92a54895a24859785f3db74d69951c6c039a56568dd058e0d71b017c8a4b4c34ba0a22a511288c2546cb16e09588cbd260444e6c727a648f25c44663095182553289063cb52a830894787b0639534ba097c42add3284a8e3609552c45154c42a54b214c74cc6c0954c97aa7988a70ca8345c7518e8b9528952cb626bb2220893c92ea589a3a02853a813dd2c1471144a14bb11d9b83ca04a125653150955193a4984a6967944c9d3783d9e4a343a943d89f4294add8b8050c7d2add949d427c176872f4495b1104bc451211144cbd314295abd8481d512a31e425e3a448ad2251d638ee1dd3e3dd2428cf611f46d1230a8c793b830a8d3e4c4568ef1d0d656913134b9144e8e65d92e27e228987acbe3a8106f0de7b23c8228c795288513142946dd3b898cb42626b2ee3631e274144a5532d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x40801804002000000000000000000000, 0x930e8152800000000000000000000000) :=
  check 8 8 15 0x979cd0b1b14a20532bb11687132a310a4265a22c22d12af28c055a0a046d44aec51916876ec4c24f1346d5e109a1d046b03d9dd069511e1bd260893095f4152c4d7612a770288f351389028925e21d3e08942d052b1507925a7b4492a4990ea56989309396d766383da25ef130ee4ad025692b2631344b4c27da614b1525b132557657c5c1941d65e7ba152e4a820a157226f410739790e87c6c8d85ca147313195a5e5ed33dc2ee5e5792e1d4a3944214a6939888510e9769839abcbb15a9796c4d130907bd050a14ac70852da5e2610a9707b4a9c4815da9c4382258ead25495a14ae2367ba24a51019f9ee9797897a5caf4f897c6c95b1c4fabc3a90e0cb3f5c902973dbee22bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x58001a04002000000000000000000000, 0x38e8142800000000000000000000000) :=
  check 8 7 16 0x12f0909a38a64a7097a0a9444c343780de6399a15fe0a3319173b478459bc12a479bd0f3198f3b11e4a847a9443a84959989d99d32ff9e8478a3214c73331c478de8b097329091bd0a06f4c99651d058e5144c4c42d1e27c27e6681102c9868096674a9324784c92a6f84d05310a53390214a670a0a54ce389326f308409c53b3908b224c20ce69408539c59273040a9c99325139c8aad053d84a628587cac9d82650a3c8854593665028bfd110de714c942659de660de142994298c812768b8990502165ea164c26571d25e4ad0b0611de17410954d8ee4bd33313794210b9598423e26a126d4b25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x58001824002000000000000000000000, 0x38e8342800000000000000000000000) :=
  check 8 9 16 0x214a90815784792ea52144790aa125695028a14c614285295524aa26631344414a9520451a1c868a9cde22978f840a549b12a77294102a98e83599d4a9787888a8d0b20d134784f502a104ae1e6e9a63e89a5447d2b408891dc8129836a249539a5c8990b2567320e1e47808332cde23534ae3ea91360e69b295120da894b92a09b39a041466288a3a52a241124f8fa0d52af37ccc28c6ec36762833d2b62615a479bc206563babe17250446271fac837a14146ff959dc89b1ca221442a6c890e2889921c4ee97568899c495bfc8fc452a2166d112c72bc4490a75047a8e56ff06d428872163e8eb25430910212a1a4a14090c73095294de1944ed4a6714c7340a5e66638812544ae769731e26a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x2058001804002000000000000000000000, 0x38e8362800000000000000000000000) :=
  check 8 8 16 0x54a56833111e14d99a3c4a89527d0a579534100ed0a6721833d4c4aa7ce60694293e7b23caf419bc4785495e6f41a966211e5154d8889891e6f6e8a909d3391e6f64cce1b270255023b837a04a547a1341878255369f067409ff0f042bfe1f093985284ac3d377f99c4f95387a1a8f99cac509364a8af09b254f69f033a54c72a41bd363b8554ca86832f40824e6f298ee9f136af418204a147a6cad2625088f2854a08f93a7c47a5e9b4ac7740b7667251161167b448c95684ac95cccce3d80c73333a14972a499c4533317f91112b224c33315b250319bcda2792a5e993090ff98a820ca6352a5c112a598a4a95aa492a2d1e2827b23c1bcf647a255f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0xd8001804002000000000000000000000, 0x20038e8362800000000000000000000000) :=
  check 8 10 16 0x4782da850a2152a4e820c50a1457570c68f54883142852258f3110a4ad2a0d214628a24c64092a85141319ba41aa51e43851994dd12a10a5328c8f4498c4c63b2b4b8a926f1d1113891e1066723d52047a24c94b92c145424a95411e894b9431d4298cdf3311d25667428a308528a248f10f37482714b9111431d4084ad46674a813a6f1ce8251cc51d6384780c34127a0c13ce28f32cc42288152cf5529913247d8e9588fb24f6478475024acac3263e63039a0e628fb1ccea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x58001804002000000000000000000000, 0x20838e8362800000000000000000000000) :=
  check 9 10 16 0x3263f1114e4dd162140e6834599c7b37a1e65098a2cde4b95e1171f51a249f84c99c88b24339bd0f45ab44483299c7b988858792b256bd5791e0ad989426f27e06937c3e57411378e84495b3706e9d63e6f9889f8df31a09928545847d048e945474ce4752e22d1e8112e284951ac833391e20c8154a944761e14c4e90f4ba828131ca247822cca568329cc838f91f3727a10b3995a3b0f338184cb3144487d05526f4c91f14215f419382652e2550b4104eb74f6af958265066723cad989bc4389509912e8932c7c93828d0a634492a0d24c9955b319bc445694250450abc1433d87a3e5693b2613530a55187e038a8c968b4949912a44942a56e94e2933364825c99a1499318294ce951948345cf431916892b45482263a222712094a970955399cc60893db74c945c7cde0a144c7418d2e638fc4b88725d025393329d9253045b1e6210aa72825094e8b95931284c75699e1e1ba9929c49682374872a54a8893364cfc2a63a117312849890ea95291d64c3d1e11217b413d9bc298973d91e51a2d5f3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x48001804402000000000000000000000, 0x138e8142800000000000000000000000) :=
  check 9 9 15 0x24ad3232ff042a7c8b7d9a71110a22d2a12a8b08144616fb29ce629c14e8545c46262131f030c7d170544c89c450b699ec1928530822e2610d699bdff3342d0520afb388474e23d9bc23e3a54a2c38bed0234c4b61242517134644b52a54bec09f69a16668484faa4857dcfca28b94fa162549f2bc5caa5f70d88a240f6c911d2e5168195a4a8884ce8a5ca130b02e552672b65a8c92f4650b99c45f60f66b29c3c90a8f2b447c2c08f53c7502ff0de4b6127d8309ee1a0f629a15090f6872e67f118988e90d97a1629a144be227f99c4665689880a3295c749f999bc85c948090211e5ca060a23c9f8584b482ad0ca8110b89a2423d0211997a166542ae6228b113308b988a030969a5c23c4665efb889fe2832b85857c2c254cefb1bc42d2e4593642d1f33318449842bd131142c202c98e9fe88a3c1848988ab62622423f2b338f69731c446263fd1199a4a6f1122330540837a242051e9788a2da6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x48001804002000000000000000000000, 0x138e8142c00000000000000000000000) :=
  check 9 8 15 0x2269705190b282a36e94a6798a65090a70e612b4151a66369f0814b92b0a3328254cf0f95d054a888285134103391f4189a94de12e339466511d1024aa94dda09130eea50778da26dd98cad32a9028f2d8587727c4b4de9769ccc4ba9e230d065c4e3a12a05b4acac31aa597135292b84844d2b11102a55393112a282dd54a8c86c2c095a0a14de06198d05113994623a6f52808a8398913416ec4c444e24a9098f9ba0e72d037a26833147626d34cb1c272a53393957823d4b0f4b8710814b9ba67284e61bb1b116849c40732e932672bdbaa15182167952c3c970dd349c40c2a587a05a612a9712a8912a71284ff119475a6814f84ab4c3ec9e0c2399a6811c5114c847da67110439a052a7b0e246c929c5324e899275022132546d42dd0dd4580fb889dcc2955182170f95a5406ba099e561972b8ca051169a958f051a614e7328cf65093f0fb82a3a714485691238b4caf4b850c2dba2b4998776e9128104fa5c895684c93b1f46502ff404458754b8da0eea31cc85a5d3234c37a7c3aa2c25d3e15516993ed131186847c441751e38899a059611f417fa2211f2b3d6169721a08f999332d435fedd023dff41899f625efb44e220ee8f95a9552c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x44001804002000000000000000000000, 0xb8e8142800000000000000000000000) :=
  check 7 7 14 0x4ca2527170a4a4c8308ca3a7928852b2d02d363823d0297c351d2966622a81063d2e365d8a151c74196c72a4bb9e946a58b845e36810cb4094ac72ed4e21a8110d979469f0bb46c86a8e62a94cbfc1471b7fa1628552216970974c95281868790a193abc8511d38a8c2dc21df6a94089bd048da1ca350a031521606d2ec554221d5251a962ec9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x60001804002000000000000000000000, 0xf8e8142800000000000000000000000) :=
  check 7 9 12 0x5da361431b51cbc12669129979c62228d42af073938955782ac45469f041a7636255764f80bba699cd29504e92a699c9c420d76a157c5c3388bcf6260a525682611c44aa854628c1562e204839394c3dcac9b4f807738cfd1788a54a508b2ba855ec710a11b82cfcaf44d1622ca31469911649d02579469d8690520a8b105508419ac41c1512af222a34f844d173f49c44d0645abc22e270b28d52c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x2040001804002000000000000000000000, 0x2f8e8142800000000000000000000000) :=
  check 8 9 15 0x4345493a7727c436669711210b2545d091c526c709998a1a25c205328595895c4512d31271330932e820c73322c4588b5490a23e8b18cc74c9ce6210950d0531145508a0a05a72f222ff95830a4e63d0450adc9312e12ed340834d332f639171143513131321a69722d4a274e213b250895d92e1a53a25cbb47824b273da748b34d3f414090908b9550252926c7024b1f29a04aa8491e458339d48952aed430513a4582dd4a77212895d81cd0a65a84a51fe4d99c44cde2262e9d23e4fa2c4465e1d5424ec258e11f1145c86ca5314947769a1c2a4ce2853a8488f45814a6133ccc23e668b0c209999c8f889841de62713ac252e1120772f9cd270945c84c7c8f5d8294c26719610a61979bc9f11730a248b9dda695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0xc0001804002000000000000000000000, 0x202f8e8142800000000000000000000000) :=
  check 7 9 12 0x408714c881399114ae1b331029d1414490a295524a8750319d6666727532a345c2165e0a128cce4ea4c1ce631f4ca2ec723e23e454a94222f29022a261253c7d8ecb071849090c727d46994ce220f69d10d4aa162e12e428295126308531cc5326b2622067a435133345e26d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x40001804002000000000000000000000, 0x20af8e8142800000000000000000000000) :=
  check 9 9 16 0x4c905165199c40a5c8b9178f96e0814ca165e4f11628d52116931ed3240818f1f51cc5065f067116698ce992722165e4f38840b4ca92ecc7359bc185160a330a2d4a429020a39fa2e6713928e668b54a3c22e872f8bb34cde13a54a1c9914a4ca04859795e0a32bcc722cc50622c195164ba646d21481478828699bd4a6120408b54cc4d2828bb40a221a68b21c5da054a414a8325166d294990de8508152a543250a14a829550212722e12c9204da5350cf41265ba8c2129524ccebb0d3358a55da5e5e0222734a99d17330d6972ecd310a24ca15dcbcde0714aa4c325424aa2d5f2b1160833926f093784cce5094999212e25d165dcf50221493b1c8b92747869cce5e254d322e0a18e6525445ade12611274e92e5da068224cbb0a323e47a2caf6481ed166152ce4274a23a8639d46d4986d5bc2542097379162d08b34a642666942977171462bcbb254c734897215330926645d76a52769784a90a6908b9ba953213347d165d9a6579a4c90d34595ea58bce41bd0a5d91e09737851a2d5f379593331e4e2149712e81254a50974984ca4d465d90ac797d062289 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x40401a00406000000000000000000000, 0x3028146800000000000000000000000) :=
  check 8 7 16 0x2167f9452e7329485838b9d0b989de892162163b9883d954e29f079384c247c2d9bc2780f2532b9451737a141bca20f65f214f28b448075208d65742a2422285209e4bb478858f684a627903bca647d051128a24216514494ae14b8a0a2425e163d9ac2882dd0a89528ab110a28c885a5cf2e548c4c0ee378ea1ddc2611c425c6f318f691149312630b39c85845b9d0b598f67132825ce64493e8498442ce63d8429044d44817caa614fcc4913ca541e51e4a9220a24fc7c93465120de9f0f2448c27326c1cc6f228f6914b87788592984911e41ee23195280854892b1f3392f5312e39a7c7b048cacce4953e89c2d66f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x40401a00402000000000000000000000, 0x3028146804000000000000000000000) :=
  check 9 9 16 0x5b2ccf6813241f2f72090559827e0ab3454f94d8f909e3986b42936b34e83de564298427e0a9b23d2205d9ed02554c44162291036a150e7ba6c1ce4fa6d0a0f7134153a13f050f782c4522b38c9c4858298f65b914a58a83fd3a4f1bc5293b378eeef27e36126ff08f9b8e207ba58e68ad65df1b4450e2948a8309ac7952adc0a2579f8de1bdde850a49451e1357fa3e579456f0b09712ee52951e13a515b80d697259950af9052891274bf3b22a8f9f8514b63e0651e54a147a595dcb3b7788a94a4f1cd5e7b8989122a22e873d90aef08548823e2a08f1bcae854554a51a087328e295de10b3b72cc4f71311712271505ce89c14498227112ba3c7b52a0a7fbde32890067599cd0244c3d178281366730830a15664491f0f7b83d904424ee0de7b42e0a8107b87b863e3e44ae827ca14225027b23e261ec07b3cb9e3e13e79225ff15011271228711dcf6417785d9ec3d89f4890a57a25cf1b0711e4ee448ff8d80e2778f9ee970b01bd127942891858e22867123df208544904f7139888512e1dd1e338f6e10418783bc7e6242d0f70842c8246d373109b4bb84b3429848b87cc4d0b2368987b3e616771de9b9881e6165f1ecb3709c41cd665292e2cc82a14282b38799cc209f5992e614da464a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x48001a00402000200000000000000000, 0x3428146800000000000000000000000) :=
  check 9 7 18 0x44d4a4e902651c41bcca828411a509052cce2249c648fc050a21e77232849bc9f3da2449a5e24d014496609797be4b3225014288690d030c246a49c3e566f252ff0869bd1f3fcc280a5c43e56a50ba52accce202274e2770914065a893da54415125987fa1c1a5126f080cfd2e530384c2654b94a5981be2270a5d132f42843a048d4ac21aff469dc384c2951023852aa505788a56b333ae41ff3f2cce20ceff488710b9338de9fcccb342427e7e2cd4b190a60ce5cd152e25d670d0a6469094fcf713888529bc0c942a24972946714c88ace671f0953b92e26b093dc4c3d821665429852e2554a25f1f59c95c2ad052c4501448e24a81e55a4a9ec144ea1fe7734a24b91138ca4a5ca949e172570eaf90e15ca9410d9a904a528a0289428226ad889e432a0414c639b90b3e62680a243852a40882c6501449a44a95aa512a2028544ae52e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x40081a00402000200000000000000000, 0xb428146800000000000000000000000) :=
  check 8 8 14 0xe30f11f38acca09c2988e28911e122b38683fe2a5107b8bc35120e2ff03fe1a5f2996f1f13e1dc2897dfe3954a5bc2d5a14a651ca8f1098f8e58ca1a890b7879fe14a4b93e3ead979e44062e85a1c47d660e2b38c840c7d13050225772f8b83494a1a4f69712e0eab31dca5308e26710d2e85d08d349dc713394a1dc8d294f65f8f88909a94a5f2ccc23a99c19c7b15a912266b0b0ad1ecbe3baee1e17c38ab45d823ab4778fa168699dfe0eeff0f24889a9ecea52c2d1e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x40011a00402000200000000000000000, 0xb4a8146800000000000000000000000) :=
  check 9 9 19 0x10d10ab902bae6624261a8911a872b404295b2f30cecde0a59599c4494aad06f44a16661127b2363e234f949a5424a8f4349f3c892c3495ae42966238a5a5ca24ad9792f0f6a543c8f24d2b0b085c44f221d0b4bd725684ce1e85ca52a0959acce3e0be892b42f91144cbc224ad2f847be4894ac261aff0389de1a1de0209d3896f0d40566099a17313297cb304bcde657ca1409d2e9a4ee7b10b3da3d2a0852ba3c9503da54de4e56e4b9943d842c44ff4696e4787b4a9dd721ec0a52bd0cf207925a94950208bc4542cf285a0a5a2540a1be496529e45115828a5ca68510a1f27952ade673126a8a92a4292f84c3423e6225b4116f339f831e83314ce1e4263f0112a287313c885a5c379e4770f232adc7199ae5122e40da8f7290a891c407b329b4c2648969926121512a50616497212eb9468853884513328a142cd6e2ecf6a54493c112b93da16a086146a555b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x40001a00402000200000000000000000, 0xb4b8146800000000000000000000000) :=
  check 8 8 15 0x4455b2b02ecae5e82a3c9f4040b38c9942f966ad232263113c9728997a0b0f03ca3c84ab65e4391d5cbfc59885a3e0205dbfd099795526679145f33121f0122e4242ce326f978f9879ec051429a40a30997c443c88528be49198a0285a3d12082a265e6f43c8586152a1414a579c881244206130b415128f5c85f07348c2c5293398bfc14b2f4292f4dc42cf29725eb339884cc437acc14b2f2d9667b0a30b44c455b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x1040001a00406000000000000000000000, 0x3428146800000200000000000000000) :=
  check 8 7 14 0x1270b3fc3c97272c4444dca42837a452ae1030d0c44c4d1b97888a372f7f91b13e8588f979e4434f227d123da55cf310234bf2b72886b85fe3fdce1119b88564bbd0b1fe22616e53c82241ddfe859866222522e704352530b9e3e85b852a42c8691185992e13be261731124a9112a26b134ccee4fb85ee970379949f324f742837a541cb1370a163947588a5d121ca892164bcf7889ce970de953c8859cc850f7309ec1e5cb110e53cadd22b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x1040001a00502000000000000000000000, 0x3428146804000200000000000000000) :=
  check 7 9 14 0x1e49aa4448a549712a8f0b31ee2e0de73224889265e25f1789a142051298842a25263fc11f2b40a030b4b91310f23e167f9e5190b395a330548b94225223fc7723d0a3bc1ad0a972348f102309dc72a24f21ec1ecd6772252a4c416f312cd224092f191359882e9452225d02899784bc7c43d1f59a460ae7097c450a21aff1032b10d7fa221df11404924164a851fe82a164aa3d2e4442165340a1566f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x1040001a00402000000000000000000000, 0x3428146904000200000000000000000) :=
  check 9 9 15 0x12e634295e691e414e6e81080a5cc221d027c84392e692044c5de43cf7809850a9b102309de1ef191021def986a152eb310a0af468514799446cf9978f989a15de02797c2fbfcef88a372f14397811a8f8890b2f7cc4dca0855982169b4b7fbbce51ca77b9c59c1632040a366a25c79479943bdfe26a8bd2dce7c9d426ae1899ce0ff3e4a3311133dca29177a161a0ef8bcd44d4f6e5072c2dc28bc4cf780a240857c9670f958186172b47d0208d4ba061a9290b08133accf905999cc29b2252280821602890893dacc23d2e44bfc1267f8f6419888523d22f9778859cc10f3baecba4888dc3501409ec19c85808f207b2ea2522450777c9664d825a73a1c7d0b4b844c3cf9082c7d2e59c950a6173840a6c488a5ca51386897bdd0b92be4266ff44e1a9293306799a1689984ee0857f8c31f3dd369706f06540c7cceb30f2488309947942a25c295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x80040001a00402000000000000000000000, 0x1003428146800000200000000000000000) :=
  check 9 8 16 0x7915e9521af90913a8af1e62a4548ac04f94aa244f86f4e86492a730d68748acc0d68727ce244c222a5244df2f093244de4fc350144822289529226f06b5992652a1d7213e504de8906f44acc24e4af94aa1448a1e10a59d2d1312288a26a50854e92225e8993e3e44d770d123014488ac44811151128588902a521e915c8196025d23e359bd2a7b0b34287b1bd224688528288a349108f9bd12a53c8a09842ccc2852ec59a452aad091898899bc3bd13889227b528234f713809250889ed1b1311388889a152249a955a21415a42cfcf6203354651291102a55cb942ecee569121664a9dc898084e9414a9730110144a32912e82250e9152842a1c40844902715c95a80a3443a7c232e544817ce67b0852ea241ccbe085879748143acd7256a44a60854495a1752a5cd645c88a99d2a44a04166854a89f2955b41059a548d42c0417287598b327d2a10d4050e5d2951256a44c2e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x4000040001a00402000000000000000000000, 0x81003428146800000200000000000000000) :=
  check 9 8 16 0x1228707ba16020c94d9ca8570994274166871ac969b4292271052a14a22dc73a5ca53c9921ce9b388970f72589f3894a64a15c239ce12dd22ad1c208270a14af478f739c89a16e14b8b30b759c2c10f0f9f90b59b9d22b91de3253e38421e8770c0477a4cc910f73a0a7c8f73bd2638592714d8958e164877b2536714894a080c7dce7b87970a5c215c243a940b759c2ce795a45722941e66252c3c8721621f0b529c242d66295f2f709b8784d52e771e63ee703e576e79885d489150ee499e49b245c2711c242c42ceee107726e3ee73bd2e0ca4db9d661de937ca152a1664ba441272f4bb940be3ba7cf22cc9f13186a5ca54ab9cc910b26a954b8a502fa94f66b25522324194c94bc4c27e9732bdc9542b855a6109b488e209f869c4917c88550501256077479c49589be5de728a39dc979728f12e42a94910214c32f959473ba5414a854792212a13d0b2f18c911dc34b252e59ab44ad2a4762625410d2a215725da951597c3c15b133097207b899854a276957cbddc26f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x200000040001a00402000000000000000000000, 0x4081003428146800000200000000000000000) :=
  check 9 9 15 0x9f16644c0452893295feb925e89ab415ab34b88ad1cc94f809180add1240536870773c93656849be48942a561e5244f88a9c50e42d725690f4551b4acc44d89b4f95a12d44d2511454a4be65f0d7f87ca140bb52add12870b93b83fe167c94d1212a890d63ba155a9789b84455120e2ff42d5a1c2ad979150ff429ca52ae487c050e1770f3fd1b13e0cf1546e6280a14528386766798a5a176770e133a5c204ceb39aa5f1f4ab9c4a5728689f568599c44da54b9224ad48859c041369186a029510d7fae45284a9ddc248ab52e0f9294ce3e53f2b0772967212a80cd4a5708386033588c7c2ce02385015cc750af70f943897c4626172870a502898df289988a556c4dfe4543badc25e3b1f12e2e4389925d9ac3e61a5c98c2e4f24bacd1221a64a5c294d612f2d31a24b356cbc4487ca5e8926d0e568ad1f209e4b4e8ad17cb952a26261133b21b2f03b9e62a405126925e26cce0cf2b1dd0af94ac3c11349898215134986829a5f0d15a773480a28998c4c12f279c51211263136674a8ef0d7c8794fbfdc210b4d03b9a49f86a26ff1118fa0289b841232f8691370a221c2ad12b42ae63a44488a3b01091445ff0da6a5c3492b5ca32a50274e2891129109d38922952161a95be5ee6f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x40001a00402000000000000000000000, 0x204081003428146800000200000000000000000) :=
  check 7 8 15 0xf78ea040f251979150f2a521425e2a43d0a13a3cadc85529452d0859ac062620b197b8930f6a545444cf72bc648dc0443d1352be5de89098810a4899cc2f795c3c7bc4df2049a267610c44bdc9395a030f051cf2851ae62808f71370a544ac09ea544864a5c258c2a54292225ea3984891ad2b137080e69716689246268cc45dead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x40101800602000000000000000000000, 0x3028346800000000000000000000000) :=
  check 9 8 17 0x21f0b3fe5693569d421c7585a120e6770ce935684598422dce769dce234a5410a89a9d1639c3b9c476a052a7b1262632d11e89b9423f2d98b9d0b9990b10b89a1440898cbdfe0ef133952b0c26541616930af40841b9cff0d33130a56122570f2048f041d04ea728a911e8598815f1b9a9273743cca82c2c10a9323ce242d0211d4999509010a8f9bc75cb3398bfc0e3333990616e1065317471989944756e7521552e7458c70e598cb51923e07320dde8525636e711340c154e89077216671ecc203fca71347a2c89877b9cff1db1342d5a3b9850a39c1a4c605d97c248b899852a42422dfe8542ce5137859de89823cea44d0b0922e62510852561e77a2644d33266e710a4ac2e626121e0e79a9de170144829c7253082c24e52dc4c93050d2b098789bbfce799909092309ca892be166340a5c0652ea2ca7348a70d28b2a51276839432d045b86f42aa506106e742c42cbe41d05128b3b4a2057a1e833483bd05128b054c7c2dd070b4594ee780865039e6e358c837adc6732a2c828ff8ca9c7708d99dda951522bc0d313278deb717d1653a2502a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x40001800602004000000000000000000, 0x3128346800000000000000000000000) :=
  check 8 8 14 0x819389141a267b042a0e36214ad848809cd4e1dd5e8909356a94528891841d512ad848448309d55b3705f9791a717d87b089969cc5688d4494b1353c441272b84852c4d4eff0a524e5e049cc683092be26f906111e9114888a16899c41133dcc4be2631347a465a031a04f639c3cff8288589742cc4a5047c2d131ee627114a813284ba147c8f6710978294a813b81df413aa953108b7ca62710388a6aa9156bb41da7ba188b1317694e7b45440922578613b8ca972e80ee6730902978681a4c27725ca70ee1dd2d2355a244f709030a9e668b4487694e175167108133c5429ce21da7124481959ec43e621c4ed3b8a70eeed95be421ef945e668d887256a77f87fa9d0a3d902893982f8f7312948107c984a5204ce429dc9106142a2506e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x40001800606000000000000000000000, 0x3128346800004000000000000000000) :=
  check 8 9 16 0x29c2963f330971bca5445c2fb12e1c28d244892945392e6399b9c11e75779162228f72888b9416d0ae14b8ff0ff44b9414e37995161b48b4491b0694b912e506f309128b42b86621da6112d77a442626536b84458b7077d04c2a73d84c50a5322cde8952844a2d09038a2dc276a130f395f238438a2c8f0774b8f67c88b1ece28d08f1ccf93aa2a52814f2d22cc2a570899bfc1cd1a3dc442368e0df2d424fb9788b7fb84f972a241ed4a4ba2a7f9097c8711ec737687cc9424b2d3d8dea570a449e12d30c4498bfc39bb4f908f7290a0b72f23d2e7f86907b30a34710fb72a2662425f2244850de7da254ae135c4c23d0a4687f9f20daa788b940defb424a77294ae1448218da3da2c44a340f92f995160ce5f76a4ce244c4b94afb0854b88d7c9161ac359b54ae139d2287 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x40001800602000100000000000000000, 0x3128346804004000000000000000000) :=
  check 9 8 17 0xfb43ce742c28888bed0f212e742e86630fb77a4c237117d84ba45ce15e654548570c343950912d87bec8b90f16e7725c96a2a8b708a5214e5455cf332987dbbca1c2c2926f25c1948a8b99899a2d0985852a15f6e10853951599b9cc614ae549c041cf1b778971bc717d813d6e8d39817df70d018cde857084ba14b773c06666b02ec5c8a205f60e665538a53d823e1a654544cd6ea570849a3dca8701ecb6758495e52853a965a2372f235f610b097c9fe0b757a231742484c3c5788588bee1a0379d4a588cc63212d2351e3d899a2c3bcdaa78c823b339ba2c2365aa77f9f33108d998fb85847d6e2f017282966654df71b10b1c49e1854a8a81cc825142a2c3ecde7f8214d246beca7478f6e50854563616e6512f7cc3c0ca429861ea70652153197a16fb4583dcd6130d06f52899a95158d831ccb358483ed0b2f03b9a48d42df653a3dca31c2dc8a38cb41c636fb04f3294b1f085295159789a994851313290b2f38c3d170170c4c0a53da05cf05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x40001800602000000000000000000000, 0x3128346804004100000000000000000) :=
  check 7 7 15 0x454e5070aa51e07b72c4c87469dc2a415293709dab7988f67c833a046943a0a40470a144062682a04f909310a369171398aa51e0f69721c10ef98692e8d29445841a2d4a469c26910544e6e43a054e6512622c8d5383a90b1108f48bb442b8422c3be3645c65da10128a04911168d70c5453be62608f42cc43d88d73c641168d214da3d9dd0e71 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x68001800402400000000000000000000, 0x3028346a00000000000000000000000) :=
  check 7 8 14 0x8ca226f014e7932936674b837a250b0f2bca088b15e222832b85a3c445122a415d0a54a24950225168f88845a261ee180844a14428de22289465168f5c8386025ca541bd12851162b84295dda222b985a3e6663088c65014488512a973d95e1194490b5490b4b98caf4783da143da5cc756c4c0ae6f44891222973848b56845a9c53ab432ae4953395e01bd724490cae850da85aa51e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x68001800402008000000000000000000, 0x3028346a00400000000000000000000) :=
  check 8 10 16 0x42e1a65464445de386023842024925a350b47a2402061241859c34987a2242e1a950ed8c84b5133788a16b90184ee3f1be5e244f62226f12b0f5c91203692a879788d27e6f1142ced569cc1c3019f93e063adc444961287a22e19788b21ced23226b091bd1170a172f5684394c0ef01adcbc6f092cbe12e13b50b26e8c82455a4ad4dda26c94a4a952e41a486ad70881246170f33826e6386a331103b98d2a256855cc2d1f3308f045a1e7e7b9688ca144a95a7b2e5da088cb55a3d94c56a4b0f1bc9ba3dc223e1713111978769150b448245da450ef42a350b5c80ca8797c44e142d5a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x68001800402000000000000000000000, 0x3028346a00408000000000000000000) :=
  check 8 9 15 0x25f0f09138a231904da15221944b62677097c264a88a6dc30112f429524f913445c215c9f76ae43090a4665e4f892a444264a8570ab41dd2a4043389f4da54a73989d24a4950a8b899ec0e1979aca723c9e2a488a9caf23d16070c04b954cb421b35428889c5531b097b84de5385490b1147cccc6424445532d097b861285c9c44421e2276cb5350e2afa9885135a4b850597c6ce60ef42cd42be1676c9c7788f54854a3dc22e5da2bd2785cb62646484a1a1deaf49c9c1c293223014a9274ac95a5a3265f533d9cc1a4e1244a223711808222718594488c06662331118e379441df1b88c04e615c18cae8f29c8b49a169a2328b2442e4caa9153aaa0264849cce3289a1442897a4e3293c14a0913506322271988bb41b65a2a44d6032f88a4e13a549172d89b867e89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x20060001800402000000000000000000000, 0xb028346a00000000000000000000000) :=
  check 9 8 16 0x4d5132709ad6d1211331978a74b9314d4235524ba3c3992e7b5782144acc512262855295c1cd1b29ce256a358f110894640469ed133f9ac055e458ad6384d6028923c5c893cd512af2b4c702bd132d80a9616102af25ca51224fd124fd2e52ae60ae500f3410e54894e113314e9ee8f27778a0c561e13315ca0a9d120e28715cf608acc5124a9ecbf3f0f6232718a895429521358bcfc2e4a5263359fc54294c68506385aa5128f232969159a88515b152944555a22aa58c95289a0c3d161228906145ab429c2c294ca46432cfd0f5c95a7b4b81bcae85a2424a5d48ae4122952324bae4a92e88ca049110b3be633544a3d5eed12d21335042c44ee18cdf1b9780c749379932f878214c6256372f05d1bca797c3e622540a756c3cf647a14a912a568da1bc8f15a4a94e7b429533104d50b0d9781e4de2151e15e632f8d82161b2f4b41e57254897b950d14f3524d0b31879352a415ca61ed4e1a4631c4c947a167e8915a0f28905120ab50a1128554a95161dc2549f3f43c14d123594e1334a9726521621711318d64593337a265e12f14c5e539268987a145391685a3c37a6a0699ac3421d0b32c96120de53a168925e7372832cfc4494f0f42c8745ab52ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x460001800402000000000000000000000, 0x2000b028346a00000000000000000000000) :=
  check 7 7 16 0x1169114a10a4b9ed021169110a48c54e3190a795a244ae2a8b84115ea592a544963629c1071727841a7c7b8acfd1624d2e26e89216810833d8894662a4ba455eb9006b36a0c9527cfc8f4544a9ce364649529c20c9e4fc6d1605390e7f434b897102730a53591585a0d5ee7057a0ca79f81cd3aa70839fa45121274b916410939fabc06b3dabc50e32979fa4572e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x60001800402004000000000000000000, 0x2040b028346a00000000000000000000000) :=
  check 9 9 16 0x14140424c44a9e870f1153d885283012b4b944c6c24ce252abc568f622f351132f4287b10a5724ca78789b98d2e053c3e863da56732158e1c55f111159f83cc548925e1e578911128a90a8b27c19e6697318409ec91294892e5060ef98c6d1710f4598ea512548a5c1cc42a266215a2b6368945497037ab51663a94c209733a6c378f2ad48d0487915215164b879245060af1b31c5c85729d5a4dc3ce67b0569cd8e5792e225229facbb411b44ccd1611e4fa1427e4b094350b4b844a2c9b136af41899a5c7b2241ee5e29c14f0d9a90276972898d92eef1273d92e9f09b2289b38abce6e721e0f2774581be4e650e2775785709b488f30f048a6e1e8310a8b0ca568578d9162632f0913394e9b2b61e733d8424de10237cce372f13a0be9d1bcf65683b4ae7729d2f42c3c07338c465e8d88da5e790933c9bd0a8b24e22ce649abd120ad4899c1de1e85abd4a0d29b085a6e1e06953a2440a6e5e8510a3790ead087914868592725f0f4441ed364495aa725f0ba18879dc84887a6e4a2247726d1197a14848528df0f4348a27e16ad9998c57884ccc6b3b810e1e611a53626cf61bc2663f30c3c9f569cd2ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x60001800402000000000000000000000, 0x2040b028346a00004000000000000000000) :=
  check 9 8 15 0x26cdb3308336841c5d4a8f0e52781c2712e4873322e93429530f03aa252215a6d4f82462aad076914e548a261e73010ae1454a73f11a9f5c80e3338acfc0e67b295da1ec73295c30f0da9f56a2c3861e09f88ae48910f709ce4fab66649a5c224e60e68d2367b12e39ab5de152455127104f9c4891ce86ad76b1c1e51210186a241d663118d843a4c634b846512730a58c9721439ac05129302e90944c3d27808399269709348893cd602892957243ca556c2dca05499e3614e4490a24e892e6125d0d70d4b98c214ba408224e26b5782ecc636730a9215722364bae5252b6125284b97489112a58cccdce047a151608745ae6170f0ae1127945843c8a434b8ad08538c44224ad84a169708b38842a5d1256c3e86632bc0f6b92b42bd92898d83251256d6e1e15a44b94235724d95a26cad4b880b25130fa19cc2053621d5a07357916653942e4f21e486c45168544853972651254d888c05120a6895ca14434de88829ae4912250ead4b826ccb01112b9042c3e4aad52ccdc32f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x2040501800402000000000000000000000, 0x23028346a00000000000000000000000) :=
  check 7 7 14 0x294ad04961e8552aa4af2124265689a2425d5a08539944ee08f28c6c4de268dabc97448a55ccc412e0ce9517cb759c26569291b4f81171f3fe6b1b26697989849584ae730f5997244c214899ac6e627121e23c26c9e39abc9d2a5122130f21289c7d254b809d2f92f0995a4b415982be2e6541443e561069c9ee59c3caf92d054a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x2040401800402000000000000000000000, 0x23128346a00000000000000000000000) :=
  check 9 9 16 0x1cd3a48a0c9b0f289c54117319b89b4e95248be48793e7b8f74c53a409c211739a7c4161f2b21e27dee9b48acc16e7525ce646c9731dfe20d3e0ffa1926c725d0e04293e6e23c77214b77fa2c4892d93a5c49e82213274783bc9c7324e934b56eaf89a24084acdee678784bc240b38494b0f95a3f05408e2257397084b522708f28f27cc709a9ce3646d0a027ceb532a6f98f9ccb33dd2c23d161228f4b95f1398810e6542844e3e6526ce23ccc41ef0f308f21e4f647a9425c85408875042961e65309414c4f2e112e4e4ce1ee854f8f628327479152cd369192a5498817d17314485f4f92e13130a7c9139863916772450e24b0f27c12ee18791e4f98c4961eb30ee1e58e4b8185164b9941d47b399e4be504424e6794fd2d2a17c9899207942a251e8b0649463e0f28947a5e2627c0ef51386730f0c947c4c7c9661cab32961f257bab41cd5a47c8ac3c395129f4587b4b854a7c2464b0f0ee3294a3d87956a2c3855a97438569cc1c23855b0f3fe968b03ca7cc623e6659a5caf4a8912628a81e62a8947a2c194f61126d1ac709e41233335cb51e97045cc51205b99513312465aaf89849522b314aad46c25b3324e5689887a046d52a3dee21e23d0f4b849a269757a042ce5611e9584a460ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x2040101800402000200000000000000000, 0x23428346a00000000000000000000000) :=
  check 9 8 15 0xa92120c29587bfc1c61e12aaf038a565633c3ce654a4c1cf1b9888f40839abd6e7b10930844d02e5478694756e084a4cca3513580b955e1ca4cc83278b73995251a68ff013f37a09466b1b109328933c86554abd0f98a242b53e2255e89889d05ee998043ab50a4ad76862e43b91e7523a8525667317f828ae432a240bf4b98bfc2f832cc57244a030f2bd260ea634cc394be578d241465298a947a24234859582148e7bc253332ae5029711e44d1204f44a0e721e52e0b741a2689548225070f11256a3d0a10a8f0caa92b489085449e45792b8781e5724321e8ea16660eaa91e64a51988ff16e3a9941cb2b194828f08f2dcca1d42bc6a6554a24b9408274d27704e4ba5b93c47a15125c944879359c827a253a4b8892bd0f23c772e5526580a9421c44a566a1dc89a24b952a0a2b44ba4ca5204be1129d0ee2e44a9025f21cc21025f224b94b81c4826721d0a930f24488919d0a40a944c4ee2b4861129384ade1eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x2040001800402000200000000000000000, 0x23528346a00000000000000000000000) :=
  check 9 8 16 0x1456e8904fa3e62ad4340bea52de1eb302955b0f59a1c5985f12b2f9cc8305d2facc17d66a58783898d1e425337f95e95052c3c978f91e5783bacc9792c141398ba5a84a24b31671321e0225689889c260a8108f448b759a449686543a1f015c82de4a889e41f3337f89147c4d5ae5027e667186872995721337f85f529265ccc50d448a51feb90972f93e21f310caa55cab50e404b92b4569315ca030f08580b1c31d12809725698c868815c87f9c4b9569cc4050a1930d4485ca955b331ca20333529021c480a24ad64ace5e1228f0eea52bc9303cb1e6280898cae6684863a674308939a672b425fe0aa6518479529270f2024cdfe52966e74a892c7cff1925c877192ad215ff3307fa1512c789b845992e126f91ec972ce1e126ff27d5a21f3311e97294b35c83e666ff1ec25d5a5c899ab54a7ca3e2610f95a9496c4c528389233587902b324e4a2568902366e7111256a45fe4b62207538a24ad64be488acc2052e59c961af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0x3040001800402000000000000000000000, 0x23428346a00000200000000000000000) :=
  check 9 9 17 0x26253101448811129127d72102b30818793e7b1852a730ad4f91e2242153e872992a398568874fcd566970810c24888159c952a07b8fa5caf112915cc142240bb0f44cbd1380848c9447c4d5a22421e8910f5b90ab3489cc23d12af01de97254151340882cad132cd2224e89cd602975cb941028f1ca898081852741204409128d0599952e7cc9424e83014a88921e39a264aa44928692250e10fa19671f4a91124cc989a5d5ae104b5229f23c5780c753339852e7c926073409266759c3c47c4c89887a0535599f3254a83261e7f9cc24d114aa4af925a2461e4fa2264acd5a20b2b13397a5c4961e43d2688acd72f70891270f98840c6c21d3619d270f0c29f5990f08987c047b84aa24e64282999c41479299cd66814e8f70f62dd12735783ca4c3c9724ac2bc8fa0c4d125125e4782ea3e6687c041dd0a4951397839c3cf644d1e59a041a479428790e52fa24a25c85ca149d11d9aa249308547ccd0f8085f49409ba4cae8292c3d4d09bc752587acd025308192a3a0ff47e867711a9f398ff49a2623a9f598ff9984fd05ee26e17c174e659a669595880a24b349d0531879852ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x82040001800402000000000000000000000, 0x1023428346a00000200000000000000000) :=
  check 7 7 13 0x774fc6c2e60a106a513a0952f9cd2252ace4a2549d80c3caf031e4af92955a22689295722949ca244961e63a1d1380b9420d1e4f8b70a92168280a242b52616f1d4eacc11e85224215664191281a08504ee85112a980a961e1265ba243285bc05124aa955ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x2040001800402000000000000000000000, 0x81023428346a00000200000000000000000) :=
  check 9 9 16 0x86cbc5285cb84f23e5ca748b311570a549cba4cf0f27c5c90d7c92b21a9f4bd66f71019784d85f5993f2f3fce616e870673993643a561e22264c346484b4e30d4fa1eb3295ee912021f32f27ce67492f16ee987838be5eea9113708b921a5cb844fab411d95bfe6297ba4f2325ee080cb61a0a598c3cff4ab843fd5a1672f86bdc12b297f817d270f59ba4ce97105529663a51e04dba663353253e17285122790489c5670523ae502b4cf2f52a2ae112624c98a7566202811029d2e47913a26d3933aa54ae9878569dc24d5a205d270acc59877569d31f113729ce97a3c2e4ee56a7c2e5c214ae9478ad4fccc2b4f297a0a474e17287709328a02a50599de3a8174c3d2e072a1dc29b6383851ef90814b93a25d22279c20e213a7725d031d1ca918793eb37b872a449b26214a48cb4429e5c22b5273e4a0a0270acdca970a512e9544dc2c70934b94a0a542d0494a824da4566f70ad48852b9ce98d844d5ae107b739e4e919d2e0c933a6d8f1f09b43825cbb314a8918285c95a730915c95ab372826d668508ea04ee4da5dd224c49a94136818e84bcad22b37b83dd724aa0449c55310f2c907726d2a215722555aa570c3c0ad3ca5dce12ae78a8255cf3104295a977284da45eeb39a87964a7cc325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x20040501800402000000000000000000000, 0x2023028346a00000000000000000000000) :=
  check 8 7 16 0x1bcaf45cee628905b93c879bd163993ab3039c3d02212890a72de122126159c3ca523d16093449cd5e07711647a04758ca955215a7910947a2443c7e6108f25612528a6814b810b3f4595e8915229422d5a22cee85232a92bd12510954481bd1b4490959a54b7459526122d041851611e5b0c254a2caf023d0b3f25b1f4585157cc4714480f716e368544c64af11e27e77c6d12a900a285a0a251731528131448c24f9fa2c735995c0e240a74e643c7b8a5879666f4589d5792e13af70718f96642a2caf25c25c9d2167e59a04ee0732694e8b102975c8c27b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x20040101800402000000000000000000000, 0x2023428346a00000000000000000000000) :=
  check 9 10 16 0x23e830905c94d0280a942e65eb325a47c25935539024d56e8916e20ca74083b94f4180a949e0694a94a890ad30acc830a747d4a5308d1866a23502529ecbe05492d13410a554880a24831dd0a5cccc2154a29572a747cfc12d9ace51a4e84ad040a929a366a729025bcfd124041de7f414654aaf1419780be4751641c7e6f434be7ec711629c43c17cf634cfd4e49a2d1263844c3c97a8f3f4b887808f8b9a4973f4595e890de4594eb33894a0855391e8b116af095c6ce61344e9cc53a0d1d458234b70957a2421eb923e5622c8f4494e1132f1171f51c97a9e7e97044d6cb914e854588ca9d2e57a9410a6f29e1e21487a9c934592f1bca74bacd03050a711ea99988d6388d0f2ad2548f03cab4c238a9d1621f050639c48153a2e08f29c77388c269475173f02146f72c748d87823dcb5b47c728510f2e54ae3b3345839a143965a3ca2c308f2388d21c51ac753cc51223b310439e662610214829307346828a163b339882da3c8940a2c12d1e5ca891a44680f2538eb95124a8e522d5a619889d40a9d2e12f1d072cce3a0e599c761e8ca2ca723a2754e8b89c8ca694751945a054aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x20040011800406000000000000000000000, 0x2023128346a00000000000000000000000) :=
  check 9 8 17 0x630b9449dc84a3c870e5928f9849da23cc657097d0e7ea70da3e52a43a4c29cf61caa724c5132512213411ca226123954f0f7c9cc1ec2891a5306d47a4e7e24c388938ea9d09495f252876a3ca564bdc1da57478de1ec6f4a8574392614c3fe5a871ac849da8f2cc1ed0e4ed1e5996dee16e85254e509584a4a72be4426222256e76acce6910a742837a945f4a89792a61235220a2a506f30a54730ee85448a507b27cfc5bc7c8f3fc929257bce65a2541f2ff438554a9c41c4f61454ab90e54891a18c489bc774489529c8d3893c32832cd4b73d809e5f1ecca719892a06d7296c711151225a2e41bd2b31329144bca68d96d4a6112a12a6113524cbe711b428a26620a77f994e57c9cc29cf608d49be4e2528184f6655c8771c512858781854e7104f42a2437acc12d30a26961123093c8742a95928b24a21d4a4940d2659a992850979868211a6132a56120f60827b4291a4a984126858791a4a90eb90c94292a89458469849aa24a725422592599dc4250ea3824e3a85495f253052b248d308d67b0b61a54e448ed64a3dee234234c2a73b43788d53cb4769257b8f9498214826153c3dca97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x20040011800502000100000000000000000, 0x2023128346a04000000000000000000000) :=
  check 7 8 13 0x14d2e2631d3fc329ee24cf30f37a14b707ba3d52ed03999409f2f9893f8e9e61e0939fc75ee3941e67e852cd2ea705b93cff2a4971ecca3684d29437a3c6514a32adc8ea620f7352631d328d2850de53897cc51d428455524294a4f053cbe628e9e56e450953d95223a989e4a724d0a5b098a9cca12679429c61e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x20140011800402000100000000000000000, 0x2023128346b04000000000000000000000) :=
  check 8 9 15 0x29487c6c9721e25cee59a741ed4af715197b1c3250a3996e5492e13a5b07397886c6ce531826aa597c3cf73ba14b30b34eadcdf3301956e0b74292b0d87cbe660a58a9dc25e979f89714a7712e6587a146f042a74b39f852cbcde13b352368587adc428a5214652da3e82114479948aa9412f3f23e3a978ba8511b42842a756f3364a2c0b79fa168296897cb416f374284ba3c87cbcca96cfc4aace6b09013ccae58783dcfdee0e67b93c39acd3a05d2d9a42350242a3cb34b81c48b15394a514b2d12d9fa1a4c4c2889ca6508a528ca4eb251647c458399950a84cbd8ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x20040011800402000100000000000000000, 0x2123128346b04000000000000000000000) :=
  check 9 7 17 0x5da09ec8512f24cbb092348a8549268da14b73983ba74794b92f63814a5324cde85013d3a4aa14de730254def93ca5e662829d11e971edda11e49a56852562cd2d4e9cc3283ccfd0a970574a8954ea5a0cae50de12a414994a7942b1d4e2dc0a67729d0a13b3513a852a56e184bf3f06f15e372f0174eea5548791042896ca742a3c8f9fe4b952054cfc9e30adc7b529cb2d05286946d0b413e67605124d0a8a8bca90514295252a756e0a249a14957f824cca14f2f4a9c4a504f328a952adc0829525ca7294f228a14c222a175524e8c2a50979e4e295073178ae8fa14ee0ba6514e49822be6667914e8f1edcb0f45cc44e824cf24e9bd0a4b44be1e7ca144d53a42a5a54adce6262794b8274be652544eca697a14524f98782166b0f3b99288add1625423cca42a1f358488d12e63a7479042cc4ca262654ea1249cf22749746c3c2766ac9093a741ecc28b25ccb2d0f20f33b7c89746a4d4f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x20040011800402000000000000000000000, 0x2023128346a04000100000000000000000) :=
  check 9 8 18 0x11663c7c1928b2f8f6a708b25e5a24af70a79ba5d1e11a96a5ca57fae4428f912eed31c0e6716392e47a9c11e4b458de23c24d1653a14c73c8c3410a73cc950f4a8b33e49719325047a5e6a7cc240d3354e8b364a9e1a23f3101be4f413d80de7b4e9a4614b94a9510922e828f11613a1848545cfcf611a7b13a4291a692052e1168152a9e023941ff3f4ba9ced07b4e54a21d2e22d532d43d7265116097c3cb68f42842a3d224242a4ae8b08b4e922b313a0b7214ca934598ea7869250799787ba451e21461458a5638ec3b47fa148f31c7e934a81daa929d1e498f70f07b429cc2ddfe478256626f1528f29c1ed4e3792a47a961e8b5ccac4e8295528f3289712e3dd1625d1e6906f4b897479e52a16e9d23423d525293b010ed4e9c44685492e6552ae65a1da85097479f210b2538c3423d1699a124265f0111622df2638570e240a74f61ee8b4787f9947f9e41e53a971ed0a950a54292e254a50f747926a903dcca8530a5e4a1edda12a692941a52a529ec9304b9950a46c749289ac54292575ba949799cbc0da4b94b339791a7b926ff45ae61e2142cccb0d0b39994a4e88584c059277 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x20050401800402000000000000000000000, 0x2023138346a00000000000000000000000) :=
  check 8 8 18 0xa902896e4f0a28524d167784cca28f24d2e11e75578e504f328794781449e529956e07fccc9e6542a2c0ff99a3ca249a5c0eb0947abe6e8908fa2e628783dcc248c950a0939e48248d04f64951e951125043be829524c38c3ce6445ee21e733dc216628a8039ccc859b92ce520cc442c44f2893244283ca26628aa2271458289cc1cb31454a2893252e23f310269e4889ce6292a2a8b0394a33144a5cf743d22ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x20040401800402000002000000000000000, 0x2033138346a00000000000000000000000) :=
  check 8 6 18 0x22aad2e51929c223274492a5984d61e912cd5a14a892542550249ce29d0959295a912dbdc3de22222792050f4a82dd72892b407584a2495394be23eb78da2e2cdeeef0a0a256f0f4884abbc2333177a1e8916e72acd3a730b32b4e24a8575b829662892b4b9254ee115a39dc448e2612f94e4c417251a3c551e0898299222503494c5118f857125a0a5a9a9bc8f02b9468215c5ca24b323d22b7048cd55a29e325ccee1e8b10214a812452a19230922735683090349244244d63094e6d5ca5c2051e213270732b83c907271ce8e8fcc44264e2942764e511cc8ac6488cb662b7448155023ca3c134ba2324d4490635a4572af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x20040401800402000000000000000000000, 0x2033138346a00000002000000000000000) :=
  check 9 8 17 0x48a5d2a5d3dc2462a0a2754b9de578a712e849449301ac928152aa6328914a3bc1e51e194a587a2c22cba4d4ca52abd12b70e601d4a24f44cfc3c8e6184771d5130f458309230f0513a92a894bab4232890deb33882de7e8b035ab4a297093cdd12af98822e62892944aa5caf12624d2d08b49c64b944adc0a28998a4a8cab522022cdea545632511842452e24f0906f45cc49144a5452884c3c6f07584854c64de077999461e8b22a938e684abd12b704a9ccc2095309cd22212850ef12309429cc48a5c21e6f214a264a2d12ada09141228f4481e513418a93b04e8f3194291e895283288ca149144a3c232ad8d844aa44a86f56a451ea5122b37b842d0c47d125cadc23e8977c6c123413c8ef8dc5420b1f8dacce6254054c6e7e37d06320c73f47e628908b93d1212315878e68f80a73cd061e891cd1f299ee02ccee4f44cfc42848c654b0f8dab45994e20cb337856c6e3e0615687724c6144d04224a5569729187adc44889429520a952bdc18d0a3c952892883ca2a4f2a5228f4582e5225d3dc4441466b3193a2a1e522394a554a244248aa451124e296329683592727048cd4a31513a73a0cc5122441966248a25155cadd5e57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x20040041800402000000000000000000000, 0x2023538346a00000000000000000000000) :=
  check 9 9 17 0x45d1e12f0553a0418e4ba054e25c45aa6623dd67111195794a4644c50a25d0225d526588c041be3a31e5e22c25e5e25d1b090794ba9c22e672d478f6030c750b0f1260773cc766603ca163b3347a2c05345a161e0ca854b63a46a9dfe0834592e6f31c1bcca1bcf2a70a254854a2ca7109289949e14e4129493144f30f0a74b8a703c904517fccca945879042953337fa2d0929e1e8f1edf20a940a9414e9715e919f9670507b4596626653cc4de6391d28e1bd668b45c0baa59782ea4dde2951d20a9d0b118c814aaf9fcdc8b896cd4639558ca165e46822d67193dc4602890814054a08c9ed22409273f578e62944fd4e973dc08953cbe621963b0f063205160f3318e8226628b45cd28f7f825d4e45ce51911945a942cd164d6129182ae414a8b488079319ce1ea70891ccc28d1a41bce629531235168ba45fe0449233345a122aa895382466653bfc9309d9bca20ae6f29c1ea94f246a261f317c845c24212c798cbc031a24f2a74ce62f912e2127318e89989f28d04598e898b88d1164b9e446a254f2d053cbe622cdee04d539173106f42a951206f39a2d1748c6622ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0x20040801800402000000000000000000000, 0x2023578346a00000000000000000000000) :=
  check 8 8 15 0x1264bab407b93cc4b325ce62258e7bc4418f3144848a4d5a7bbe4529665055a056d04e6792bcf77cc9493893d1d5e6392e2367342842a4d2a49d5a31c970973da54b70c74a87ba552e59ab42555e2552e7bae65a64812a7b216634132450522ad7cc244982ce33111ff1b43ce6464a0be5ee0e28d4e8ad24e1ee8530992f920430902ff1ee3e4ad2e44b676f72d87bc656664c452e09d4b9f265141308295271988a241133f9788d119208d289455fe43df27105298c38a22734491a193114bab58ea707b96856d05f21ac1bd121ed3aa72b56607b2dc8a8924ef94655f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x20040001800402000000000000000000000, 0x2023d78346a00000000000000000000000) :=
  check 8 11 17 0x89408e28b29c2254ead08526b334491e2cc11f333294a47c6f23d0a894583d99447a954f0102da3cca091969ed2a5c83d9bc42b248d569350f6213534792a21b334255f2d085a094ec94482b5124293c29c21cca5690a890b942a5c9e5304255a4aa2c9e7b25a1931d08927880a250a5495d1653a3e7e0ad30ccc2167e8d8952b4f65786f272429725495d1e8b03d91f3b9fa9d4a12d232569ed0e8b19284c7ca759c441dd125295a12a2355a3f4b85cc745ca94de2b442a3c4aa6a10ab91199fc463a891192e45c9a51e970b98e8b91731d47a95162349a842ae49fc463a31d1a8908147a5c205115c95aa553bfc14e712440c66f30c95114a89128b1128b09042c7d1249a9d2586893055476728b4341a6728ea9c4ce72295931149412b7fce66692a455af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0x200040001800422000000000000000000000, 0x22023028346a00000000000000000000000) :=
  check 8 9 15 0x122464ad4050b1102550a4594f41408504c26f294a71123ba741011c4de9523aa5228f61bd4e858bba41cd2a10592a32674892546422444a2c81276a6e929e820b995ba5250615ca231f089429118ba9cf6ed0953781ed1285538101a0cbd0b11038a453e4289f74bb421e6f27d2a20240d054e0a68727d22051428794aa24654ec5ce6ef23a222854fa3e042c450e8ec3d161d25c99c5cc6412257568915cc7cef04acb4e62e63e8ca7dda10188a14e104aa144aa1c7787870c04e903bc0442c651f889c33327a2c1192e4ce818287b26a77a1a8588a9e5ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x200040001800402000020000000000000000, 0x22023028346a20000000000000000000000) :=
  check 8 8 15 0x16e76917779fe8927c29489769c21db31465fe8b0ef3d829e62ed3fd12c70a94d94a3285ca442a4e2329b43b5221de915ba24e61173b4e26d13a7b09f7689d3da258e870ed048bb63e27b9c6f1023cb1cf645447abc9b2454a1de9d06937880b84e74593e202e13b58e8544a540a592c3d1976848ae427cda2e54b25048847eaa4f768714299caf9f8718ac65cf0504a936452750a09d2146177bb5176395e029d0b33a0a3b173b457b9c39e6aff0a78789d0e2a71a41a5ce9f4284063a4b5482334177bb48cbfd8e1166557cfc136852758e579353bc998854fa2c76a1254b1dfe14e850514289f54a2c1c4e6af73cc5120792e91f0f0792e4821e48908976a3a2248f739fe5140516852bc1050a19502194895782b919769ff0f13a429123b8eae745aa54ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x200040001800402000000200000000000000, 0x22023028346a20000020000000000000000) :=
  check 9 7 18 0x17280c241950a10a65152429dd723855a87040a9ce22448b10aa75c813e912eb9cef384ed109709de738e7539da9b4a80de95405c253cbc4247489f4abb6a6ef10a1da715c80af2776a448b4a877a154ee7989ec4a84ac0429c95568ee0a66b10ead2566f173b4ff779c213ea713653a55cf151724450172843b9411a81a4a55c2257411021c54e57880a54a937c5c4abb5d2192ad07182ba5fe1dc2b6663d9bc15a6f0d27799a2c15f4174972ed08599a9dee0b984c444b57215f4174bb4a708510a6f4a827a44a92b50e57830a1ced1bdd210a953a4254e287a1cb7218579c44053ab73583a52a7121e8553c5cff7781a5161e54e76a542bd013bcea25f013bdca3b4172e145ced879bc45a9d2a7b0714e886a22794a8a212f80872c066676bdc3ca54de40438a5415e227953a1410aef3848a10aef29cb93c8779d50eb7a684d65e99b841015bcbe8207b96a543aba4b776a3aef11a39429e3ae9999daff0518494e29c4d52a851de3bcaf9aba4961d33309542a9dfe11642a54872bc3fd162555ee9768795bb9e62384262ed8f9197f9052555e10a954bcb799b9c39d4e2dc50692869e448a1c244ae57a562e262874649576bbe2a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x200040001800402000000002000000000000, 0x22023028346a20000020200000000000000) :=
  check 8 8 14 0x11ee7112465daf71ce244957694a37abcc722c0ce9570a0a255da11305748e9778414ce6d738a5093c063a4051689232ed7ba1407144bb5d20474de89889c3013a423271232b944bb5eea901167b70a161e7f842c3cff2bdda0ae6710a892bdce2e42e5feed009176a54f6672be7ee7828184cee73b422e1276a2433916a5044c3dda73aa5d343089808a50850ee45c051256c3dc222414e6d2267f197380ee8544c3c45b9d2a06947936714040e725a3d16a90891daa987a95d22443a5018ea3c7710170a3a145225c84751e4053e4b2e516769934d20223c9f96a3253414d362153e6f2783fc96850e29f26e3884f9c50a8f45aa4119359cb01449195c870c9422d1e44c049ba32b954a95ef33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x200040001800402000000000000000000000, 0x22023028346a20000020202000000000000) :=
  check 9 8 15 0x10ea745b9c09b43b9495034a54de0e2874db841c47fa9ced4591e4d8479364152ba61e1c411e38c950ead2244665ea72e42e51e11e8b44ba5ce22301202c90ff5391e4dc3d192021d244a6c8f879728ca95ee851727484bd168f73888c042e51e2233538cb51901bd126b26e0211f2d5ca95eea908f53877638ed14eff385161daff042a9c45dda8b8789b639ec5387fbb4ef63a2445c8fb861e172a717267738ad77a950e1168a95eb94648cb943388c9b4a52250a57b9e0a11745a630f077bb50ac72bc29d0238a0215ee711657bb6628903ca9d1610ea715a5c94e67112205fe8b4295e24aed1dae754a95d239c54a245c9125685ca15c21e4384f2b91948973a9422301086a1692e18782267f1973cbc2a4719b838a154e80823d0a76b9c116a742bfe62073a9c833120498972a94054ae911180a1a23e86c44ed54bde6653 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x40001800402000000000000000000000, 0x222023028346a00000000000000000000000) :=
  check 8 9 14 0x9f030cfd160ceed4cca74bc7c8c853cc491738892b416f3356be4b90b94096e12e6122c4e9164ba9e5ee73c87388bb9ced48a22b982892a4453925524cf410972455a428cef92e440a225c94e7b03dc7ce64583b536998bd1f338670ceed22d2e1167b2154ee74a8255164294a0e68b5bd0408613a5f849274140c141094590a611164ba06825c84ac24b93dbb4254ce295165b93a4bb9dd30f11620b090854e87c9cd22ed10a8b3387ca44814b82052a212937c9160e28504a98481429192e5223f7699c12a61244811fa5e1e0e14a99309038cb63eed4f8429c41169294c2e4ce1fa9d020b9849166748c14494a71f8ad6494af910264b865ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x60005810002000000000000000000000, 0x3028146c00000000000000000000000) :=
  check 8 8 16 0x11e1c55e6b1521561a84bdc0a948abc2750ac7a9926054d16367324e5e1061eb2f39c6c9f84593a534fb1d0e1259c95249a2c3bc8b9c82454a1970132d052f54a4eaf0ce0cf4157b1e271709a9b5220daad0ef8dc4d334584be73354541173532a64a557845a948526446d33136389105556a7c15ea59f9094fb1d4711012f40d153b1725ea910186a2cc78989d07aa449f270509ccf72b027ca136c9c9d2952b44e6aa90116ad4f9ce52c701de52734e89f489530d7bc2c978889a488c6c8aabd0b458f708f9fa2c1165750922af21223d162454628dee8511222522579469d4f84ca0c50a8c4d8f65193a9f1061ee8b50abd8f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x48005810002000000000000000000000, 0x23028146c00000000000000000000000) :=
  check 8 9 17 0x29c25e3e4fc241ed4249c14265de0a4a64ceb38282654653b1dff1b048a967e09995d058e1ee1a15ea31ec19522245121ec855091f27044b3c328a12771f42851d054aff9c82b4de0c66f22c913395e22d475f051a45063891e56966cf9accc27aef95a4e142122cf42c9e83097cc4c29dfe14a285fe6f54a0a20acf598424e2912661428510aad416131f07557859c7e6647e13137cb2c4282267b23e6b277c823e6f354ac855487aa8485638f902a51f412ce6b134ac11e75195230d056bd66a32c95a273554847c4df2089195f24fa44a9869be6614a50ca43fc8f968b34ae528dd04237357a9f289a5607139a44a986ccd1608b56cd494b1c2b53e9482464ecf27d66f5054b3e6b1308294ac72a65e15a3d485509cd3f2b1230d4c8f9059b3c8f7cc4cf504153249b1e5e0d6ad24420b293690aa14fcae130b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x40805810002000000000000000000000, 0x2b028146c00000000000000000000000) :=
  check 8 8 15 0xbe91040c2656a129ce6152c72224884ec5d0216f173fd5273042a649139acc29c40a44852a4215321d522b339cbcd6274a90509be2e5993c45d6639a2c152837fb1d0f1b0d20ea8f488975282bcca42a442be4e4ba953211e7521449ab499848cf10ac725c179128b282428a952a65fe0ae49a2c282650e2ad4595e1268b5293a4f5220ea412b54325059c9c972bc32a3d222bc8b24c21682929dd421c4a124d5b097c842522548914eb3ca196e2dce647847994a55483b95c28248d1ca68f93abe2f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x40005810002000000000000000000000, 0x2b828146c00000000000000000000000) :=
  check 9 9 17 0x4ac4256699a22112932b45690a52acd8e42427d43252122964a9714a0b392cbd1f50b1e0b0b059cbc20d3acf39821c933391242cbd8e274a108997a4ea5578244ea4294a671542254a08550926772dcaa05148902a9122751413ba94cea312233d3a0ad2799d2e09d4191248cd419ccb9a9d41528333a955e6f9993f2bc0aa9d93a0412e6399d4a0534ea0d0257d0420a444e80ea635194d225287507531a455ea192837a8428aa108940b3c9127a74448294cf3d10aad22542499411252aa853ac704e94a672dd060b750c14a54491e48abe2e10a11ea33298c6d042a5cc2b31250519de4b27409229d1226380e745494aa811b53a2bc5195f2b31c28e4e7712b1dd465798f253a93d08f298553ba8d0aa10e210b2f5087128596ad8482fcfc5094aaf097112b70753ba8e6685bfc2b8814e94a488775092656c9411f3f15e9342e4a0a9379fe47912102b74e850c250b4504293e72a599c5c09ace4c2654894a3a8529dd664e86d29431d4a8510a2149ca94c24e9dd4210aa11c55a14b3916e4bcd410aa59ec5d131f45c4c132a945e3609f39c5c35acc5264e91026b014c9dd6695a5ca9042974e6102972856649b1e16f5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x40011810006000000000000000000000, 0x302c146c00000000000000000000000) :=
  check 8 9 15 0x449cc32c1a6899ac4c8a7aa5c870ff4b912226897da8c10929e267b308a4c4c51954f5448e60424e27b308514e94e01bc82713d9864b134ba2c7b911698459c4850857f842c6c9ac35f6895189bbdd0b4b81cdf6f728d9e9f03093c30838a649e236699ce5e498618f81bcc271929541dc9e12f47eaa41434c213d424999425e4f328329a69930912a5898a5076c4e7e132719794a4f7b80774c81bc8b9693c2646f97b4d12459ac4c226267abdd2eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x40001810006100000000000000000000, 0x303c146c00000000000000000000000) :=
  check 8 8 16 0x733290b3545acc4250a0e68509d279947145be44983ecaa736387c9946d05995e6a1da653d8da610937c9667345852b1c458ed448da21442a2d4a0e6c7598424e685212c722df25706f428f945d1623aed2951744c7c9eef109898ef0f939c3d664f8778e7134e889acc294b39abbc8e8e643ddef9076acd267c9c414aef3b4b39a87307328a75f28545877acc10a5745c4cfb63a1c7a8f544915638479124284293b1d3b885225151c517137ca8c0ed89a2dde34c22cab1d368d30f54c88576bbc1cc399d5327db1d122644c9f6c75289f0878ec2443bb442d32c711308738a271f0ee43c3c959a72f2791b778da057279de6576a168b5988f851cad1f4290b06f45c4ccb9a8216268b52a3b3304582cc71399444d42c4ccb8ebb41167338889a2c7324c1bc734590e49cd4ca4d4ea26a4ae3b5542c25f2f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x10040001810006000000000000000000000, 0x303c146c00100000000000000000000) :=
  check 8 8 14 0x7ca2c18e7b4c845985126592ea52141cc699668b26c8f32822c9786d14893a822d12d35290b2f09f1cd0a14a8b31df665a1c2cc2364f44a15394584288b7cd04a74252e053955125994a8b14a8508b0f64f9aa3e53a5da6097214f9a0a944588fa2d664b89752a64528734592ea763c4c9f99e1323e5165199e7104fa8df64c94e0519dca786ce516899a83e546870f69c88ec4df259a2c1dd1e1a6a7459e43681c5668b86a64ca0c2a32cc2ccc224dde1def92cce68b0f951b1c11e6d899326590b598265661ff0b1ed174586838c2489a2df2973a869a5c891f6c733c9f071458c2b3059c65160877798efb3489aacc4d626ef849b408b99c7d1d89be50a22c9710a4ba4c5381ecde4794f3b45b4c1dd0a23f133bd16b3089acd321df137d869a2c9953b1c27b139984598f1353be54af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x40001810006000000000000000000000, 0x1000303c146c00100000000000000000000) :=
  check 9 9 15 0xfb1f68551844a8cf22141d51606f429ad2f1359885092b4e927911b7fa8d8e34c2963a9709739831ce71d3fd3252845ced2294b3544a2c44899132892cc4b5fe42a94a74598e1ec44b3ca74b93c1d612494851548ea9692797798419e554f8f6495f206d3da5dea0b34598eef25cf53e50e08b7fa9c9709329d1634a12f91f2216891ec42be5161f25f21d2eed898cf07fb1c232ff22a7e7e6784287392a13137cbb54625c25c424aa9f22d660b342a7d9f0b10951821d467b4594e4fd3e1ec8963bfc4587b4b99e34c8db3d3e2258e13f0b0854992f3559bb41171f0349be6676a16721671f045947332092753c4c42897539a66a84be5ee1468b25c1471744b1c24a79a5814e8b10a978ebe424d161dd2e67ace26022e7f1d7cc4d46ed0754c84497d2e6390a112d311239a2c69a5cf91367ca14f23e421e93899f68b31c9743bbc34e7e3ed9e116429b444d168906d398733ba5c698774bbb4498734bb3dde2258e2169321c43a5c77a2c8e8c72aa643bd161d52e4f99e2164fcad1909727e931d42bb56623b09067a5e1e8eb2c212973bc2c45869539da0854b94645bb4a78ea13137cbdea271 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x40001810002500000000000000000000, 0x302c146c04000000000000000000000) :=
  check 8 7 14 0x6d10a8711629d17368d3438a711f1ed2f2786d8a813cef2f85a2dc2027c04ee41a644bd4e9125619c43a147b9a8da8b7bacc0ae53a2cda2150e06d4590e651121b51699226808da40512857081fe6d9ca2c1ff13458ee22c3b9b602990d37aa020ee993ecda857bb1c2151611729e326d698850ca465a67da2cc74383d88942984a701bc772bc750ac708c9edfe0369763a571170ee5da4a250a8b8995e037a15eb3508545a0231d4e6d7bbbc4590a12548b4cc72bc8ba4a858999632c24cb3659a70f067428610c2498ce57cccde1266d45849a448b53c4deef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x40001810002400100000000000000000, 0x302c146c04100000000000000000000) :=
  check 8 9 13 0x489747da8c1bd0a0cf3cc2d16698912022027b89a2dc229c49a2c850614c94e1dc7aa147b40517357bacc10b1329c10aa389c066a8c808597d0617017a880935428809851545d048d83ba748b898f60df3580a6444d32a770b1c1ecf24895e0f745922618c9ea11345d052f091308309ac43b2e32d30f210b198991963845d048b9171969bfc1850142842c6d136395f1da4821566d322c22cc21846942c442bd22f50c77d95e45c066aef04590b0f9582cd970f0c7134891388896b4ccb10b13096b4ccba08a789869b2e2e9106584798d22616998e5791622e6f2441e4ae6142c45def9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x40001810002400000000000000000000, 0x302c146c04100100000000000000000) :=
  check 8 8 14 0xcb489b41ed4ec71260ea612268b31e2222c41bed2b48aa424596116610f747a44da0ba8b11189906f7093222fb7bb2d52ef0cb0868f88828e231308f37b2e6a25e7707bc3df607da3e1e7722e27357091315222e26e142cfb63a2e106479b43dd06a90579ac41bdd5293bec7d84753a8357b2ddf01026552ef08f116a79ea3b17097778a98b94e59b2c116b32a65f0b8090b0cb4790669bbc42d06a9019e5f0f8b83d8794597ccb20cf785acd2209310b4790efb5498e6d094c2d1b599e5c21070b028df74148a0315024597175791669bbc216e14587bc2d0f08b85c5c20e6a33d17948839ca6470a2e85b2d22b31261e5664db1c08f659ae2e8587bacc28e2e85a0d221267711f4191ef770aa4caf5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x40001810002040000000000000000000, 0x302c146c04400000000000000000000) :=
  check 9 8 14 0x7ba0c9b1369727f2512e3853641a14196ef8c832dde54c7602708e1077c050727214f60659b5de9115245c359e7c9941a47f9547dc150d40839a2c69a7d2210ac78084fa44817687fa2f19034c5c8bc348b3507d9ec7345827d97171f30d9aa44851960cb9a99439a162e69c05de067c6d01475ef3500972f91533139a88521ed306f4288e97d3253c4d0b80b1c28df643c9f89963c9c13277979cc1acda970fb40b3e264d489947270ee459ccaa039cf49f131014cb1ccb0d70a24828fb63849addde1d55210a730d33ba1c7d88569bdc29e3a1353b92275195da42c4cf610a8b16e1b4ca0ba7742bbc1bd0a8b94e7d9dec744809a7342bdc2de2e92823a89429446d08b3288e39c95da9e91f0ea770eaa31ec3b4ea07737cccaa22e3a8511622d223d832c250b3d7bc4c76913928875b87fbb546077c94eeed07b9dcaa474ca8b42b4df2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x40001810002100040000000000000000, 0x302c146c04440000000000000000000) :=
  check 9 7 19 0x1b4891a684916f945c22cd39c917449231f1a6598d36583e5171d4488c8b33e61f1d424ef3986d0f6b3232a9212f948bb422b1b36869a652563916e109f8492242c84c3d6622dc2639f3052328491780880839c048b59c5cc740892a03151ec897081131936b4c8e89f69acdde0ea810678a87759916a902ba247b9f88959bbc153258ab86260da2126d4f89159bb60a5d076aa4ef368911018ebbc2168e9b4e6c744845c4c44e7b09047d139a9dc9f065339bd1d9991d4591f4ae1221e8ea132b028d14de768878eeed8ea131339889d24831358580fcc68f067319bca989ccc9ec24ed4893df23d42ea2c2a49e3b47ac750b879f27306d8487ccf5da910859cd32c70812a81d4e32f279dc368ee038a44c24f848404a6734c88ca45da9f59bdc7d83ed3e76a04232ed899f6a92888b3d84f5db0f07f94c494c26576a2c2466a848ed8ebdc8eb2c0ea14cff458573dceeed8988ea6c8b117899ee7777b4df247422e3e0e6f91ee1eed030c763645d2f69a26ef061226f999830c7489be5162331d27ddaf759a1c7a88cbb4435498e1dc708e6c7448f647c47a3e11d9f99447225160479950e48cfc44bfda71311f659093b443bfc4ad228f89bddf2a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x40001810002000040000000000000000, 0x302c146c04540000000000000000000) :=
  check 8 9 17 0x10eb3979b51519e33d3e20a455983ecda25d3f3f454126ef1165e768f74face327c9c41a713599f244c498144df1331ccced014cc7338fa7c498f976accfb7b86b03b6264f9ac6c3691735b4c24df60da9376bddde3dc13e6d76acc5246d59bbe32890cf19e8121ca38b8cf19e8f26c2e838c5d46894f80d70b3bca72f21cf759bd42ccee10b63b853626c3eddecf3284fb3c67a6c216d325d021417b99f0b48869a6cf780acc07bcd616b3489c240a02657a89ab846144427c0dab389c75ee0f78e8f736c6cd37a8fb06d39b1dc30144a64205668a859bb4f90769ee913692f47476bdd671938826d9f1b22c8eacc38865b3c45ace3af7032bec9936822c899f6f732a3c9b67b86021177f9f71b11e8b02462e85c6cd61230b7bacdeaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x40001810002000000000000000000000, 0x302c146c04440040000000000000000) :=
  check 7 9 14 0x4b9f2912a426c103133396e21e7b99c89add9eb307b915de07b984ce13d2e4513b679ed661eeb3549c523190659b56677a240db3f7788aa248f7c8449136591ef97ba0a08ac7dfe040b2e4a24eaf9ad1439c2626f9519660e657c4c7ca8d520f73681ef1936c4cd33d90f3f1a6213137b9094554628e4af90929ccce3e49585f369f3130f933bdcc2b31ee2dc7ca8cf795821caeb3456324daa522a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0x40011800106000000000000000000000, 0x3028156c00000000000000000000000) :=
  check 8 7 16 0x1121f7115190b5508597c7b06999cc2a5459948d02aa266a2350a146499c64a0a32a944146176514b4aa36c4e6a892348545808a97309121f6a334d5445a352b0d06d439120877dcd486a552e1ec97099c6d112aa241edf68da55469f0f61a4928938788b0dafb0413d86334a1725899952e0d29709732bb52a4c42a87798c4d0b4349893525b317d9a43dd165189305da3e264bcd46f12e05727c4d0f9acc5f6097a4c4d1b03dbee273176945122146d022e626d7d9da510874b847bdc89a1d161131dcc2bb0f68b44cb54ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x40001800106000000000000000000000, 0x3038156c00000000000000000000000) :=
  check 9 8 17 0x1fee73dc2154eef1154f842aecd328c4fd465d8f70da971e4bb67bec3c85da266996cda4fa9dde3bc2633573bed2b111ee43516214116879abbc7b87dc4ddecf0873b93ee73883fcf6e91e48a8176ef3dcd5fe8b4889f0ca34c45ade2a6ebbc3bd763c9167b8ef045bfce29742c347d9169588a34216ff14e4a61e8981e636a73ed1973b96621ce950955d8f2518d34642ecf71710ab745867a5ca32ec8b7d8438653ca2c439b54eef88a9429df6899354483a5228d4462a0f311528225463c83c9ee971158ca8cee07da8ca79f9ec0e7133dc8a9711b15459c422a8b3283ed167952c442dce646ce7748f212ee71ed4611b2366a7b03a4ca8d9ac55169177822c644d5464ba2425ce28d1e53e0e71ce79959840f6a53291a4542262a39d46a525cf3110392a91222c19d9e4b9ccca3ca452a047c4cff3d9ce3ec3791e4bc4ce73fd1b448ff06f28bdc3fd4a7925489a5cbb30cc4113339473f3d828e63190fb0de47c4ce73fd1b98945120e63d914e742c954ba45caed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x40001800103400000000000000000000, 0x3028156c04000000000000000000000) :=
  check 9 10 16 0x43e561063b9a5ca74bfc3a666cf39c2328728dce94bec0449963a85bdcdd077348954790e44d6e0ca7751a2dfe254174957b9dc999f6896788742d1d10efb739843a4ca3de3212999c6dba0d6ef059c6652f7045b762ee967846636a3043c6dd206574c6d471711951bedce4ac770418d645339ce0d64551c641ae3e8d76874a2c3a44a616dd9991a28c41bdc32c2c8d45bfc44dde19647ca50b7b80b745cd4cb0b08b32a35d2cf24a106678c88f3a51aed0c22371774a321771747c1f6dd9ac6d46e7b0a044992f7d8a3043c66265d834c4d175b99e8b13734bedde2eca317619d0e4a946fb73828dce1163bdee8f232a344820d6f3d4694439c8d08993e7a1f6677bc64a26d76c4408187ba61622e87ba4fb17624df659bbd9e12e22e6739577331119791151bedcf01065995024a851a163dcef2d195123dc2265b2f09565c2cde46895bdc25e7720cca85c3c2cd0e41cb64a01854677168f721d1b3310244c4962695328934689547819513135b90b0f4588781bd1144cb6265706d95c2c1028fcacce8d7692d28c8d03dd028b20c8d33994254de32a242ee5e4588799c1170b31a3dee51cadf6e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x40001800122400000000000000000000, 0x3028156c05000000000000000000000) :=
  check 8 7 15 0xe5999bc1cae137a54a7119738b770870a24de0da5f1964a284464c2e71bcef8b83961eb739d4e870a77488eba449b9c07b50c15d24443ba85ce6787840a9d0b7b8e713d739df174945ba2410f45ca68773a842060a06b87a1dcea769a1467832c54f23b81bd424099411cde8f8474c31f7b8284c35387bb41032f8284acca4a94f2f6984a93deee133cce3941124f9f88d9851777a160de89284a787bb4112d397827b4cae0de651dc4560aed8f94e1a71f85b84f619e6d10174865708445da709bd124f082bb62274a020815399415cf70570c54195da13dc242ce11c2814388908969b84e53c9856e4040cea71bd4288c14ef0893786f85b3d0a8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x40441800102400000000000000000000, 0x3028156c25000000000000000000000) :=
  check 7 8 13 0x3843d82aa3c6f19d024a843dc27b3c93c476268596e232674750b7b894b851d1ed0b2861e44e36610538592665832cf20f66d254c33112d3683fcf73d3cb848ea062697005fa593cd7312880eef738662973c88db9d1d035c4e327393c9740a8c21c89bfc95232509ecda226ff11382a327b12e4aa8d02bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x40041800102400000000000000000000, 0x3428156c25000000000000000000000) :=
  check 9 9 16 0x5d27a1c1dc893c9426ea1439c43bfccebb085ca5c27f8d31313c942ff04ae1e5750b850a12f33c4c284ce42bfd766f02ed432f899ee1a71d0dd308186730537503137f849cac21e45184f21e4952160b137092b40446d290613cc766212985b750244c43d0a9c91f0b0853bc7542ff096cbe261ef2b4bd132561e85b86668b10f029a150e44b4c7f96e42d0a1e505375193086e93d128b0ff4191e232694490a1dc8f2dcd6a303bd4669cbdce474d3415febb40843d170b466022031b2320614394d0a49b4c4990f82a2c3d819d0339829054aaed431708b4788f418812728b11933aed424645d88f5192e6ea04957384b8f68f07b89a170f05da8e5e214a34788b2ee161ee8587cac0f2854594628d768970bec41a3a05545a04116472062641a154208eccca641a1423b0f414ce0f2612248111d5089ca860a8545840c75054bc4c1865a50a0a18445a84891052aa0626bb7f811604495c9f31429032b69cbc3788b47808a679ea04890a10d337a249e45a165e12e5da045da2cf7137089708ba1c93119308b740a1e709ad0a4bb4c1a72f3bcda3bc833daedcea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x40801800102400000000000000000000, 0x3068156c25000000000000000000000) :=
  check 8 9 15 0x32a1e268b131444224619ab76260899aa3a611768cc45a608ca0696a3126bb09d9e4f61171151926112851134592a7b37811250d1cf64f4750ed38b821dba12f2d899268b06b8caed4eff08f1dd464982161e27946876991b087184a142842a1c8f40b4c935381272f88a5c4790ea37db9c4b44651efb32d2e0c68523c933dd160fb3591245a1576cf03a54f1b2991e08b190b732d2c262453d91e610fb9894315899263dc1ec8f1324ccb4b88b04acb4c610245899ed760c210e613d91939cef3104bc74e70654388922c739dc8a6198a22790739e465888c29509712e7b2271d8c92773a0546ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x40001800102400000000000000000000, 0x3868156c25000000000000000000000) :=
  check 9 8 18 0x46885a2d1e51ccc18543050bb4580cb3945a860ae912569b9c1bcce14982c943dbed4609ea118443c9e7b0c28f0f230a8d16e1093378da11b3193cf6216614783198423ccb99a26814b844cceff5d8614441fe7b70903053ed46ed133658e9053738a17491c14e1ecb8d85ba1c43a1443835a1c0a64f43a9d0ae7375a60539d96eff04391f138cbb4fb24a4bda62251e8f9f6e7518cf11a11346bfccf3390eed214a30d39c89d99cd64486999d0e21d46e75d833b9c0ff3da05117681dcd6185a64493cfb73a8c19e830c2d33392d46d463fc1948d4094267184a376aed2a08521e7e5dc141fe194dd8590c22a5382a9c9e1ba671ba8f42824b0f85b3e0209cc3e1629e264f1029ca1442bfd42e91191134a93c10e51994957dc5421cdabb88808d3391ea79fa671343c43cf647c2c195d243a223ed4715067898f24391e23a6523d466114e11989bfccf3390ebb408408ca4f018e7e4f89882bee2a3fd7667018626879f976879ec8f50bb51717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x40801800102000400000000000000000, 0x3028156c04400000000000000000000) :=
  check 9 8 17 0x45c6c06d32a1d161955f131ba4994e11342a9e3624c117199fa9d2e25c8ca2f135d8359765305d9227b9a8a14a8a142c242eca60778b8889dc5f8f9764d3da2da6ff0e60a19792a775d815e42cd60250a227b6985798c2dcd61ba775d9cc3b92a43c879acda12a792bc1025093cee8515ebb3d835926ff4b82bcf73544b4e122ec2151e43835c7d2e44b4d4e049cbe4e7312ebb2bdf6e71d214e8b2ecc60b722d0248cd4204919a9b51d02fb9e6a8ec24e61bb358994365839ce71b08f8baec254f732a33297db3c09e54a2caf8d97615f1b1193daec7d88ac7d5e1dd77433181955e1acda2ecaf7385babd123a62a102489b59f1b0a1c3d0e7bbec1acda12af74b91545c8fc6cfb3dd5ecb39825d9735424bb49846ce22bd12fb1f621e810cf53a466a550872784f5791606d458932255f3133ce61ec3bb3d7621e224da712bc4388736881579ed2e6505dc668e8e881284036a2d1b389948998bece99ac543ec43a84973d9020daa147a5626ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x40001800103000400000000000000000, 0x3828156c04400000000000000000000) :=
  check 8 10 14 0x39cd59f1b039a047767abc08722cd4858d809994d02cf8dcd5d24a84392a675db9c2159e1ee0329462b138799dc26e96e3740ee93102b79a90aff26a0244e7358b994809de16cf74a2c226652266a0989ba7332cd450a143750a870a132a55ce7b87bcac1959e852249570bec13d339ad9e4b81b50e5f489120a66711ea12dd193840a15b9dca244a1c08b19ca645135023bba62a2567311550a22772252aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x40001800102080400000000000000000, 0x3828156c05400000000000000000000) :=
  check 7 8 13 0x4b9168703992e87769bb153dc20d1245d9e15e0e65f849148b3b6162372b0ae7b8cf459220afa1cad2e531434ba25f705095738212af739cd9e8a8af0813bb3cdd11b9a8974ac240ef1b25cbeed85ba48f044bb44abed5ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x4040001800102000400000000000000000, 0x3828156c05480000000000000000000) :=
  check 7 8 14 0x12e8b42c45fef71ba8a8245ba4ba2c85254817f901040b766a7767ba434e1e0858dcd612176698d384844b4d4e7d8679ccd3358af25dd3350a788819f35299acda8540833867aecf68104b9133540c24fb4ab9c24c0f6792fb4e2a1fe674a90a1ff1f23e711ec438cf3ca14ee262857d85dcac0f70f8aa2c852254ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x40001800102000400000000000000000, 0x4003828156c05480000000000000000000) :=
  check 9 9 16 0x50c1450ba4225cefb384455d21b47f9edc28b0732487098c879ccf623c7f91e7b5d885c7c0e6f726a052e44bb402f99d23058d847a85760a16e9cc2266aaf10167894a85ba53aecd30dd33d761ecdd33d0a6b034cf7452e8e6790679cc46cce8348819c9edd33d760737db3d5e69c15ce036a9c933299c1433f33e261f7150733da247da36cf32e0aaf057c4d0567aedda043d9e5342c6c10add978cf0f315879cc23b153c90a215bad311b34c9e04997e5632c2e2a22a651cc20d131ce0a7767abdd202b9949e4e59e1c55e95c1423e2b98c9e0bb38c3c286921273f7dc151f1e62a454195197dc159eed19e0ca734888515f153754221443d9f010718287310b399959e42e2a912287321e0af3d96f0b8a8736ecac53853c3e2a42842bfdba10b0b6794c0b72795f0b8a90a6799502e945821e7767abc1fe7b45a850110206740b3c895788f99c2768133b3c6d22576e706d2267e8a87db3c478499947767912af408af06da483da2dd31550bb52b17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x40401800102004010000000000000000, 0x3028156c04400400000000000000000) :=
  check 7 7 14 0xaf25c9ecb19e599226712e2bc59a5d970b12e7b28c2ec9748874b3cb3338973d888a249751b9c28d3e09a51904653d83386757c5d9e0c2633852e79042e272b30897097496267b39c7da7d460ee7b25ccf5d833895c3c89b3ce67b23c87acc7f91b679cabb208339947b0ee27d12a311533e2ebb418cb28c4f839b2d1209333873659149f67c5c44d2ee557c144f8770658aaec793d966a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x40401800102004000000000000000000, 0x3028156c04400410000000000000000) :=
  check 9 9 17 0x20c32d2e598384de8b95882a5ccf3b9847b01cd227b2099623e5a6d01bd2f0b28d96738166319fa843859e1b4de439cc1165750a8c1de3997d42bb25cf66501cd668b1cea30a37d8a3779e4c210f3ee2ecf4ac828cab306395b9c33cce22ecf224de2ce164fb2c4b8977384492e794fa8c14633976412a80bb9595c89209560a083170832b13e893c9ed222a425d3e3ed2b44967050af658733d9944154679709144b8498884fa3ccb2cc8d86f0c6262ec827b488208970bb1bcbe6312ea9489ce560e71ec9251c440fb949141f667949ce2e010e370f3999d664b8a344865a5d3121eb38587786759867679cc890c68373a44ca7081551273abc1ed9ebb25cb303fe56895195ee111f209098986310f39966519764b8732ecc62a9ee561ce8306741810e1e6739acc9732845d471142512918282ee36e742c4190b3b9b427831cad313991305f95a44fb5189599c09ea33bbbc8f43d767b0879ec8313e1ef0b98a1e0cf0f11f3dc6e527348acd425d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x40011800102004000000000000000000, 0x3428156c04400400000000000000000) :=
  check 8 8 15 0x1dd2f1f1e99c8aa26a3214898e54295265007786a04ff4b99c4353ea30ff95a148a7905992ed397895994225a72f21a72c2d0a34c4acca3bc3c21ed32be562cdca86c2c9f659bc0e79a99cca82828d03150f2b39584bc3c82c6c4bb4c699531f0e54b99e853b89712b0f6b34165ed30af958b38290d1672b395a70b1caf71ca0af32ca65667825e6a82c4d330e585b4c933bc3cdf250959948a0d33542c22656729e4a1428774783fc5e8fc4d0b3d8215ca10f2b9ecb395c4c1e56725828970de8f28c7b023f1359994c24ad0a2254621e7f934f64508f28cbe368f620a851ed126969a2c1bd0a42caf728a307342916479b44288b39857519ee564446f08daa5059a9cacb0f64149f46caf9aa8c45834c6c7939442d2f98bdc4148a8b3786321a3c93c654ba1512fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0x40001800102004000000000000000000, 0x3438156c04400400000000000000000) :=
  check 9 9 16 0x44c350905dcb6120cafb67bbc225de2240e6972be6a5186742995f6e71f60cf37cb4fb8693706f22e6ecf7783dcac32a24328f285739a4256fb73884b941a66f428c61d27359859b9c31c246f08f7d96612f09728de413dcac425ca57837ba59e0e6e9599940618fa22e78b9f6894880e72b7d8de599ed4212b42b9cd305069c5dde22ee93ed9e1468925ccf08ba8d122ec2416d12679225992e450b3239126173859b9c6f50803cd362eef699ec9590b748e51ca1edded32ee129704527832c24146453c8ca614b865019cf31739b4c3ca5d66e7057c5cf20e733977173bcca7db3e5212e44966651e44492b12e8973bec448cf779be22089986569733cb311219e19ebb34cf622546224c349738b3033acd0b0f28cd3087b3cd3429467707b51a0c859150ce7767abdd317085146e744e7e176411bdca15f0f448518184ba6307985abdd269cac34d0f95a26e54b84b841339149f06795ba43d90ae759c24728739ee5d926412bd15958e744bee0a81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Clash (0x40011800102000040000000000000000, 0x3028156c04404400000000000000000) :=
  check 8 9 14 0x1dc1a6973bc94fb29c3d87b1018a834e5f0f9883fd4f1314ed33ec53c048a894584952f2f2167fb4ce73b9e40772b9024f50807989c3d4e8b0de3681be1e7fcc51620482a266f21ca37d87944c44e1e8b53a84f6089c164e411e442df626b274c43da9e260a789c3d0b92a3a650f20194d72f89c3c2174789b4e4a774b86f044da7313c91d82a2c458930659a8329b663134b834c151efb0e62032f37823c83989e46f2e887a3b0545a9d12e507da252639467bdc33dee8b3285d84099e261f73f7b9b542a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Clash (0x40001800102000050000000000000000, 0x3038156c04404400000000000000000) :=
  check 9 9 15 0x3d84b9edca74bfc116cf74c2c2dcf643d0b4252e12e2994e5d67821e730f42421ce948b4d66e703bda67b7f8699ec53877b4d0e74acdcea10654648c877add467b454425de2271945a1e9708ac4c9a134a73da85fe092c6d467b053b96729721e1752e29cef08621d4ea169acdcf1d21a3ec33c773ca330d216b37b96e0f66e9a43765f091138ca9c9792f213136e845cbc7b7db3c0a332c6d160f26ec6d13848244e71b44d4eb77780ef1b779670916667832a1c67a3cbb24c970fb6ea8ea210f178794c34d264b8499ccd325c25da6b39788caccdd2ed0ea773c444e63a216a1244d328cf61270f0738da2d9e1a61cc9367905ce06345848b3ce71b10b29aecd308da84e644c73459261bc48b3d7669905ba1a6911191c96ea1116535431d10b2384591e2622da64663a9703da448b0e784a867add7281a66f9589712ed322e172f116cf1222132b3d895c5ca79c83894e93244489427b109958973bc2e922863b0f04ae1f0b33e9206b87892a4e5f2b21f0b33e124accf459190671fcacd353bdc27b0f8b8975389ac261622e43d4e9169b9d6705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Clash (0x40001800102000040000000000000000, 0x3038156c04404410000000000000000) :=
  check 8 10 12 0x51c5ca73dbbc3ecf20a932bedde6eb3c21e5310936bec6ea9ca3778d306d122651e5a6a759821ca69154b9c46d4e375d24fe3214e970a789a261e5b8a7019dce458b839bdc21f13a4b94229cae753a44216e99aa8567050112ff45bbc6788c9b54e4483cb9dca2328b19ea938cc439dde46553018e814f373ed197bc346984d65ee77d834dfe650978c9130d375163ec459ee69a3c0e6899a65b20a9cdaef0459959e36aa62269 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Clash (0x40001800102000000000000000000000, 0x3028156c04404440000000000000000) :=
  check 9 9 17 0x1ff312564240f27b879a69122cbb22669a5c897f80ca8cca5224f94f3f10b319a653a5dce810ba1cc7ba26af2ec216637b885b2c7b2ec3da9c8f22626974085bc3c5b8b745885b2dee61226263133382327b9891313579292631942def270859bd963d9cc43df63de1632c85a3c3d9ac8929e2622685b2d6697488878e611e575791623d765108ecc4b322ca2f71e542ed03b55e45976514793d07b3291ebb4b83b6268ea1e970ed3ca3d120f6bb1e4166f7289768b20c2be7e8150b8404b946639abbe220a314eb3888418ac418e6632cdca5d48952216e521697216bb19e12b4592f1346dfe73a4a12246d528b34e2ee90ce17474b3d76699091098d9097db9d4610b308a354a2aff0a97bb3d163bce51ca54b9cf70f754b3d2f290e74892e51843946ef8ac443952e5d87399d2214e8b0f6bb06748acca31ee3fd4645976e541c150202ce371735a26cf0d377bfc0ca913588943b9c2edca1768f35822da6ff232e74389727e86b3def2903883ed766994eef489766a8a81125397576459270d377a5ccb3505d9addf1540c44dadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Clash (0x40401808006000000100000000000000, 0x3028156d00000000000000000000000) :=
  check 7 8 14 0x892624659673062d307ca1536458217314251b43143878974fbece625d66870fb9892e8a8186230b1ec17d112226f22284c3e162b8f66559842d663d9048d83fcde611327903099cbe8d85cc50969a5442cfb98823f0f9da167b699f21099acac47e1f1b26a426568da6e43c2d66f71de4c51565a368484251a88c7c95bdd1b45c8ca3e05f3dced1b27e62ff69849cf6ef08da1d124ba7df6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Clash (0x40401808006000000000000000000000, 0x3028156d00000000100000000000000) :=
  check 9 10 16 0x42c42c1bcfb858d33da54f932a6446dee0e66f34e1646d1d236a323a2153a85b4dfe7903ac752e529f2051bbe931942d960cb7fc644ad4643bbd0b1f64551b51828ddf1b74cd4f944812e3d9ce967bc2c49616f90de7fb94236f734e3e0ded37f8a322a8db4c0e669d2cf93cc2cbe34ca196687069c551b027c6e6b1d3e5fea31198f9197f8def765a243a4f72a94a99989441ef1925d317283ece67b25ca54a8859ef3743df20a53de3e47e1687be45992b519197bb943c87da8d4a0e65546a55123e4e500cb0b599f64139a5533111962951a44814b19425de87a1749046b2d4a4ba16e53c82ccea42c3d1b046c3d196983da3636ef74865a7c46e3295bfc2d88b25c4baee562ee36ef518b306f5995515073469274b83ac3d0b59c24112798792585a3624a755987f9df1b51a952a0a63dd2447ccea591f59852a3439a7c6f69a548d89f4a82ba7d46fb065b4cde0225971969a37534ee3e10b1d9ed3ef710b4a9d28c82951a4492acb518f711d46d0acb2549a94b8fa2a8dc2da6ff98842d66e5093c2cf798a2a11a5b5183a93137c2c5759a562261 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Clash (0x50001808006000000000000000000000, 0x3428156d00000000000000000000000) :=
  check 9 9 17 0xae116995da2a44cbd2504caeca70d24c85d90aa544cf65f111164257643a8408998c2411a8998a9ca19780e284a1d161f89e22d3253c7def370877f844a2c29512a7728a209929e3f351325381cd1aff98bdce2a08224df09015d1a879a84395d4a7f9768b0891664f39839bdcbb378f77f859a2d4a9950c3c4b884a5d174391a3fc6f0e5848de0ff20c7d171144812e733dc6f98c943de4b09028d0e4b07343c45178f9de3787508d26cc5177fa2ce22941d4a5929fe8722414abb3dd0a439bc3fe3e7b8ff46889529768b4254226a729cc15cca0ca733aa2c223413a9117294a890ff3993a378ce4c4a51fe7345bdd32dd13244c0e725439326f3fca550a2223442acc8906f09ac463e8b3984265f4144839a1410988cbe828935c4c4e8e584a2e25b0945d121fe8d212890a69f3884fa144f9097f8de7350a1dba213314dd25132111389de1e92acd137bc2c10b0f42e6277a262266f2942961642cde44c899bd0aa1929132160a550c7e26dd28e2e0793a9cc1fe5339a84898779fe7351a249f26c47e26878889ca8785a5e1250c3fce61c51a4bc4d4ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Clash (0x40001808006000000000000000000000, 0x13428156d00000000000000000000000) :=
  check 9 10 17 0x52a2477a1c0f299538a742ba41bb177498c28279255eb0b32c7a872a34f7458234f76ecad3184888a546ebdd321ef111ba256f784a2e75235965d9cc4b93a079528bc5292ebb7782263b41374185d2505ba8a92e8d0ee0677b9150b308f20ee4521e8250a95160a68911ae58b8610897b92f111124b8f738a228d08b779ca25a4188a954e10b50a94974c42ec294cef798c3c0e64506f45a94954492e51c0be46954e61bd168925dd24ea1741011a677bcc66a13174a2c45d1c9d42e8225c733941cd2a8d42e22dd4cc4c44dd28a888b954a0f7449764bcad1b8491f3dc4748ea34114ee43a95de3763e0ce8d7bc4d16a313a4ed0b44d2e4492a227390ef42a243ca554a11d77d0428ddf1111138a821baf70e69727c475464a97cc250a344b825e6f778bd1f42c254def730812af537a174144a951611b138b83952e6ec4428c9546dde7525e25f31729de28c3de3e979cdba223434ba36122171112a1cc1ba739aa24a50dd46c44972862604f6ec463eef007b9dc3cce84ca51f476628884eccf312631189bdd32d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Clash (0x40401808003000000000000000000000, 0x3028156d04000000000000000000000) :=
  check 7 7 14 0x1d50e51c9416631c65ee4641ff1977a94851d43a91a07730bbd4afb518e28921e095a8c9b09b28e3a813a89b42d041c442bbcf74d8814eacd158d976e90b3858b3a084683a8ef41519326152843e4b1b059d064b0b0e6264ee44a35c295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Clash (0x60001808003000000000000000000000, 0x3428156d04000000000000000000000) :=
  check 0 1 1 0x0 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Clash (0x40011808003000000000000000000000, 0x23428156d04000000000000000000000) :=
  check 7 8 12 0xff8dc4d12a52843dc9d448082657c8cb44c4c8350a148590b5994a1750a46c3bc2c529270f044bfe371365a542861e47c1431336c3c6f33889a170f226f928dee1970f1368121c8552844cba87106cb142850be1368759a1e0ee49d054a0ef13518859dd96614ac940ff7c9668389859a74a580883067899946942c1850639a340cb3789a161cd1a6d21619c618983de169387a9489acd2a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Clash (0x40001808003000000000000000000000, 0x23438156d04000000000000000000000) :=
  check 9 10 15 0x222850ca42b7425689465966e818e3613c8e98c9365a249519e26a51062369565bbc10b1d89ba4046b75071b28d0246d422042863a7aa3446b75d31704eba50626c4183dc7ba346989a0d0b9a994856e94a0d24688d7487136cc442cce1ef1342ceea50f741834bdce989a2e44e160f7419843dc1ee65418ef41308e3131270b98b752a990afa0810f32cc5330d0670ff98a14dea1225ee126652942865e4bd3a285ee851de2154657838cc53a0ef31599315088152c9415e9392824cca6759912508166932099c692950b17040c7c08a933290aff3380de659acc5257b83fc9f314e80ef312099442902a514a9d3dd66996e889d040ee93093978de859894b2508999d6644852a1c50a0410502439c43789b4e94a25e777ba164a09332acc42a262e23e6712627cff4dbdd32dd8580857f95f137ba2421626dd037bdd4242c8f95f136ec941272589c5d96f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Clash (0x40011808002500000000000000000000, 0x3028156d05000000000000000000000) :=
  check 8 10 14 0xf29309e8708fbe4ae8503bcbc20aed0a4a880a15121e52659820a8543e26572ec1e4ce93929bc3784aa270f3fd261058fc2cff5d842e030f1764498c4487f9f3418590f13089c3caed342a2c07cc3d26cb3c9160ce1132f204df1306787b4d0aa71a6166f78d82163657042a2e5ed33e61e0ee6d04137a14029a14bb53cbcdf370a73c926b322e261a71312ba0c152d06f1dc6d8987fa4c853c819d2624cee791b48b4acc4a49cb01087c15364595e93836a142561e933bc961699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Clash (0x40001808002500000000000000000000, 0x3038156d05000000000000000000000) :=
  check 9 8 15 0x2bc338cb4988510a2163643e1699116a759bdc2cd4e0b34a9bc59a9c9e49887a2cc20da4091b135d8374a75991722c13e2e0826d53ce6272f43d0a21687cac2ccde1b51608e6d3bc4c10ab39582cc8f2f89cf412b859ef2f4295edd4c81674195c3d96e5031a15ee196794986e9eb39226bb0d33097685458f50f533a34cb8b86306f0853791ae52dc4ccb0235ee5b89a4d4e116d324d13126899a71d0934a8856e8dd72c2d32ff0bb6e859c94dd7b87921687bdda60dd299d47ba1c81234771a61dcc28a9768b898870f27b98c729eeb30ff4585dc5c1be6e87a9c2a93943916dd298f70676e9ef250877fa2cee22e6f0c637a2d13130570ff85a1ca7299124db4d0a11f6ec146e8b392bdc05342a9cde1e52621479598458790c28b49bdcca0e5429bc37a2d120f733a14930459ca856e9ef0b06342916b33bc4c878194c2794986d1fe6745b4d320ef59c3d151ee499131301bd0add899de3dc9b85c9411f43a15bb170ff8981bd667949a9d96f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Clash (0x40011808002400100000000000000000, 0x3028156d05100000000000000000000) :=
  check 7 7 12 0x9540421f3589a140ae934a9f243c24dff134290f57b2c8081e6265f5181fea398d062a5d80f9394af31899e50a8b1119e8950958dbfc1e52a13a876590b0b98bb47b9a61161bda649cc4f22ccf604aa4cd3879e41f2ff37c4d96a70d387a263dc4b5ff1b04e9172f3787fd04ef139e822d2a7c99428d2a539ec851de6225442bdc1dd3a2ecc24590b130614ac2e0299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Clash (0x40401808002400100000000000000000, 0x3038156d05100000000000000000000) :=
  check 8 8 16 0x13d07d955463c8ef04949b2cfb22c645184595f179e84ebdc870309ac7765a8e3281027a8cca2a9163c86594695204f93090a2bc65a8c7bb9633110778c6539e495a1877a2d6612a7793c46dde85984455de4aa2c9d2bda6030a54ca8b2753234c3fd4e08b698c74324dde79059bbca24986f53bdd0a1272708dbbcf7318728e58dd2da64f08da873d3183dc7cff42d1b6992a49d0b3fd26611fe049bbdcb1942cf2232e53e495a16937ba148d851439ee9d10b69abd960699ad971f22a8da2249d5efb09dc7d1b6984cc6d2a4551f46c1de568dc74f965bfc4ae228aa321cb19445f68f86b05f3d9171f6983fdca412bd1d8dbbd4731 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Clash (0x40001808002400100000000000000000, 0x3438156d05100000000000000000000) :=
  check 8 9 14 0x21408531b2cf25da4c126cb3c889bdc49bbd0ad304a97e863d411323cbdde930e514626774287b1ee24c8f97c5b899dcd351a2c49846b2d02095374f681445cb1712a3943086945c4c0f28b779ca934287912631bdd96a71a6127418988d94151c4c51a5662445ca0935d893126a321428877428535da2e274111f3d8274d31346cded377877846cc28b07724ddea3216268bd042168b8992a51c45ba9900de10af74c94f1197b4dde0a38acbc49e8246a051701bd7659a641a6a23c87959a165e29e6f11898ef03cc4dde85049a14af89b2c77913057779e50a3dc1de793087942c4d468b051a2c154af196829389815e42d0432a8e26937ba646586590a937b83ca2c3c90a9389a9e6245c1a69997a2f1304ccbe268fa0409997bbda621e1645c2ba2c8bb2ca310b699174595e1dc30a4d469989c45baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Clash (0x40011808002404000000000000000000, 0x3028156d05100100000000000000000) :=
  check 8 10 14 0x829325e24b2b85b4c499dc8790b49847e17253fd0e46b2c8a82bc96260af1346e0aa3105598859bca7698a712585a4d012cc2589e9bc824db4cc209f0b0359b49ed349c973d895c3d1b085bfe631310b8f90b87859c2d1337c9485892c2d1b25da6ed0617f84dcc4f58786b468f6a76588dbfc25e5730c4d46790618992f518f6085b2c678fb4c7fa8dda0c2671ed4e8107ba8e364ac339e4379fe770929e48b9581ec9e794dace161261cb2f378be09e599bc51a4e56329e4194195666f1b4c28b079979fe328c215c9387828c5f2f12f5195c2ba4c24a6197c2e0a7789844d466712509b87a267fa173130853acc30c2cde79024b2b85a1e6137a2c0da9b279eda699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Clash (0x40001808002404000000000000000000, 0x3038156d05100100000000000000000) :=
  check 8 9 14 0x9330c3c4453211ad353c7cfb042da651d04c259c941bc067659e61ed395865b4d1340a22e5051a65f61a72f28d1303bb96271147cc212e4126502dd07bb4c930ef3d5a6cb3c81266f959eae58b824d764b9a43952606598bdda619c77519851608b1e52640c4c0d62826149bdcf2cb1ed4e34c49c4c89842cf23d99da64443b867859852731042d274195a22e511145911498f6236a317693126d398bbc34cce0309162677204699ed46dd4cbfc8592e1ec154ca5d8f30b0b32797646c1b5670b2ecfb98c45323fc43c239bccab3085cc4de4c443e82f73cb4cbb16603b99d1b32cc616991ee4c5fe1e5de2367911a42cf33169966cb0ae50511234234ce4b9decb3c846dfe77d04eea33091103be4a6520c6c23f497fc141dd5efb087cae0a4681e4f646c7c51984979e9ded32cd02ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Clash (0x40001808002400000000000000000000, 0x3028156d05104100000000000000000) :=
  check 8 9 15 0x959a50aa7087c9449acc8b09db4e1ea73cb8432cc21850232c08b3398626a77f88b29dde02ce7a7bb2e226d07b3084998497659e4538a72ccef1e4f73d9460ef36a6cb3234a325d9681768991330b216cb44c1e48189a9e0226ca704f599961970f11569a9d02e17a99489857bed323dc97b94c247c1dd0ab326ccb4087ba6c3dd96a77f888a9c9b0858993610b1388a648b8f70cf13045e273d3584be16673ba156607ba665f0b4d889a5c2166f92a3e85659847f88ba9da65da2610e8b22e10b44e5e473dc82855981ee8585a27251fea714f1765a05f2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Clash (0x40011808002100000000000000000000, 0x3028156d05400000000000000000000) :=
  check 9 8 17 0x2265dc941bcf241485c4e12cb0b3829ee105499dc39a128912f599f33d89897c4d1b42e021137c966f71e64a991023dc4fa042e95cbb115899bc1bc821a65d2b837c3d768b1ee42cae5da64da53853c3c7b9fed3019e0b25409ff0b0a722d251c83de826f21c92a2c37a6439916a73284bca637cd40df0592916bb264ef137c8793dc28cae378a21019ad04ba8b0a3a1823f379a8bb438981bdee519ce029905d3c8e625e7337a9d128517644d461465f3e419ca2771b417e2638994f5458194ae6d3e489089935f2368395ee7328d12ff4c81ee8b32be48953a341170b3891a3fc3fd1b131ff0b4c8214ba8b42409a49b4d0b98898cbc8d42cca0938795cee993685790b4110b3890a0bf133fc49c2cba1b51a8b04995e1e469fea78a91f1163787922d4f2f049cacae8dbdc092a6509959cd0249c2d6695042cf77cc4d0a598b302e9dc6f44a151620b0b04091277299262ccdf1384822cbe08137cbd664482ea250b13113214e2d332d4e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Clash (0x50001828002100000000000000000000, 0x3038156d05400000000000000000000) :=
  check 6 8 11 0x75037c4d0b7bc9439a9d170af85a3a8b84751281117449267521e8589b944d42130b2994f254093114e814287bc2c579fe8bc4c8b92d84a247fa6ceadd1263dd4e8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Clash (0x50001808002100000000000000000000, 0x3038176d05400000000000000000000) :=
  check 9 9 17 0x132750ff51a241cc8fa1e6728e6a49898a64a77f994496729d023a738793d325391d4083bc74de0753794e116514e933417fa4a850655188b092904aabb1e41be62f729d0a046cc4ca710a71dc89a1a161eef1320852781b4e681224df2f539170de292990de49c24ee166999ecbc46abe0a7f93d08d8494f314747b88d53a1442484cf65e0a79ba263a9987b94103054288bbfcaf0a34e8bb428854ccf4a61bc1bd0a4c8851d4a60e546511de9313a1d4852064a08d39a4c818491f0ea934ccbc11a8b9891f1c532ff3b8849d425f093a9ca4ea8c8544b741fe49a266798833c95094e94b040ace5e4fc950f428216721270584cbd170759795e1369f13e811bd0a0f74da04934cc95ca0614991a459dc7fa6c27d0213a3ac943de6292a27093b84fa04933fd367105164a8b94c8b409fe8512f728ff4283ac251209339cbc49a6e0a04fcdce69b0b3409272544dee996ec2c0e6991dca3087c4e6a7f9966214e714e84fc2d0f4740469dd173189bfc8142897c4c7ba648711544ccaa314e9d1ee1ee571dc813fd16167133fd321cc8153a15de4944684fc950a8728c2661e2265e4be162654e1395391284cbd1d409ff137284953e97c2c4be17170af1eea30ea999a810af745cc5177fc4dbad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Clash (0x440001808002100000000000000000000, 0x13038156d05400000000000000000000) :=
  check 9 8 19 0xa746c4c14f1d4291324d32e53dc215322148b2e84750a67409262744765e858d99608184c941ce121028522c9992c3e1604c954ae22d3b2f29c85053a147340c3dd2049c3cdf2b44c10b3524e561b48501cd4e8522e5e6f0de9389a65cab3045cae2374115efb4a904216851dc08599e568b20c821cc85174ee611c52a99274388859050a1c53a81057bec8b2642bdf645a8c939582bdf64c9c4ee236994da368a13efb29c06794a2df66d3a42ce368f815f13a0cadd215e3bd050b27df6952568da263a424dcb2b8ba4a21caf1969f7d9d41171b7f849a9d2545e5e11772cbe161f6734fa0419ce61272b1137f95e7728d164d83de6aaf27df653a34aa1c441966899b4a3093518a326d1a2e885a4c8d23e8b28d326122620c9f42df7271660de0ee99499032f47e267f84ae2e256e53aa04394de93858af7d9cc0814a91b1397aee12dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Clash (0x40001808002100000000000000000000, 0x413038156d05400000000000000000000) :=
  check 8 8 13 0xaadd4c4f508942c744add2106f5236e98ec5c36865a54e5398e55d9d309045a9d0a0a742bbe2a28c848de9d4488b29d151ea74c5c27e2e5388bb4c075a0cadef0b39853bbe2b296ea0433872a25d210b09594b7489399848daee1228c24cbb77c55174243d62e6d033a8e36699151271346d093b885d05eadd4580da6589a2c23b1336a4c7a9128353a3444d2a29c42ce69521434e3689a3aef0934ab94da07351cc414e6d20ca39abdce9085cd5ee74a144248ba1274cd51a4fa160899d65b498eb951210b1b42444dca4284a90b1b988254e6d384a348fa7c0234cf2b39a56520e7358991372c2dba99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Clash (0x40001808002008000000000000000000, 0x3028156d05500000000000000000000) :=
  check 8 8 16 0x70976132f4490f0b282099779a437916811c54e12ae91ba232a7255d28182871132132dd388e540a25f21c40ba8b42885b2e120ee23e5332cd422e5e85b94854ca244588b23ecb84a541fe7922cca1e4654a885394950f216d2a1a516ff2041a4a66f44a9dc31310987a4c0cb82cae1e04996e5e81089408e2f90a797835a9d9608b97994894cb862611f84b841eb253b63e878816597c3b4d69b85acc254a0a05d21bb2f7c80de994492b2f47c8f8254966f22e5ea7708a71d2ed7781bd127acbc4aa7c7cc94448e14abb61601ad0b13449134ad0423b4b8c90b4abb5fed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Clash (0x40001808002000040000000000000000, 0x3028156d05508000000000000000000) :=
  check 8 8 16 0x1a481040bfdd2a71dc195da3b5c20e133bb5361da779fe4120afb4ca0c0ee654c898bfd0507976bed2aa3074bb5360f2e141447dda8ba052ad30e5988144ef348cb314c8e20e52892b311c5da2540cb1334ca39a92a8b04193e6a72a640d2658986f69a9c1fee525662ed70a2426c44d4ee198905136d3087a0e264da170d3882885332828ca3311317b94f0f7fc4c0e14cbfe26d344be4112514c902037a54aa0cb9294c8b3ec8253932818289311208b2aa0ce240c4c4491738902d37cb741bb2f43c950359bca71de5e4944dc761ee940837a247903dcee4d9d64a539c4115ba817c83d94442df27126424b1d74a0a4aa05dab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Clash (0x8000040001808002000000000000000000000, 0x3028156d05508040000000000000000) :=
  check 7 8 12 0x28d1a44c20cbe3793f1740b7444902112dd5181be2e8488d98b74e20de26566dd85be423285cc4e2135395de85cc51223685cc482a052aed14e12a32d667c843e5e5d12a6f44c244bd661f2e54d5129902551259cbcde41a9e261669904aace03093b616e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Clash (0x40001808002000000000000000000000, 0x8000003028156d05508040000000000000000) :=
  check 9 9 17 0x1c29526c226f96e9ea0e528bb4fb98a0289044d4f0132877166f9415ba0f9989950139512990f9768dd085bb4e17b9b50d22e116a31a62685be4ca385ea0db193e48b8697d932dd3a4e18286e9a419662ed21689b852a711660d295224f61bc85a0451837a0ce2f9928dd11210289749ea22647d13419a6816ebfd0b040a25baf98b834df2651a6395fe859dc23eff5187fc6d0b47da67b1ba3a46ebddfe1ee89405c2384155ee21f35395c28ba242628d7fb743fe3e3fdeef989a0c0ee71225f21bc8370acd32106b3087c4ccb448f759b854e112389e4e90e904fc94da71266623a43de6a4a9cb3144846502e91193892b311fe8965a0c09538bfe620969ae62ff448051989adfe8965a8c468859e52a46420536e907998a54f67c811f9dbbc9f12a7289f3691a4cbfe631b1cb1945d12d3010f3b9ee368342c4da54e20f71f43d0b262953a512b3768699bcfb29c1ecde0824d9edda538f9384415dacb13176bed061da831da34df2a7469c41c4f63dc4c4a2f9414e11dafb41a642362e10665395322649886938994e57c8952328e92b31505da80a2476876b4dd28088bc152a3d476a3519448897ca06724f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Clash (0x40001800206005000000000000000000, 0x302815ed00000000000000000000000) :=
  check 7 8 11 0x8db762ee7036bfe6a6e99eef06345851cb4e2328e60a37798c28e5a7b7f8225de266ff229bb090e64266689a9cd2f90229c4f63982a9ee8210f3990ef933ccaed0f91ce5745836c4d0e0be8b3b4f6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Clash (0x40001800206004000000000000000000, 0x302815ed00001000000000000000000) :=
  check 9 8 14 0x7f889a9df2729a418d4e0ea8b44a94ed1161edda399ea1d61a126e77ca64146e71884790acf21d0b7d8898b6ef39d4e146e70ee1ddde33c8599e43905ba7505f45a943eca799a35120469cdde894c4e70ef3d926448551a4e6cf0d2224a533c869f30b3a905331103bd4e997f83be26ff39d2e24dba21608599e565f499d41130f42c77a8dce7752839a34a524c3ed2651b9c968478ef173b6262242b8ee7328c8f8dbbc4694ae56783aa6444e6ee50a572b3c3761611b35448a572812665949d49986b9c3fe561cd1aed9882351252d0452b945291aed12e25c8d448a51dc6d2252614a7551b9c0eb0d7383bc4c478ef1b778a572b3c9785f4994622e750ee3bceaa567b76226108bbd5fe224a314e6921dce3bd3212e53a3446bbc990374ce7346b3c8a99e6e828e3edd33d1a1467524cd310e8d86b9e5222a236fb1f69967bbc224ea468d20dd3a91b2f49833cc2751a546e788844e1e09339c3e132b22e07744cbd26538a722c67a4ca3088cbe3e9891a3fd468999b9c4b61211233c4c46c4444e12ef45b75f209987be4970992ab3c09984cac3dc4d257ca2a07399e2e39c9455678f9989941ccf667a35da71 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Clash (0x40041800206000000000000000000000, 0x302815ed00004000000000000000000) :=
  check 8 8 16 0xd34ba1429cc68d01ac7b9899e657088b0d68524d4a06b5293d1b133a425d4621cda1ac8728df21137c8edc21ba679cc1ce5bcbdba4b99e6b0e16792ea321d1a0d63bd26771ec0cf5198ca685529a429d13053c6dce8999ea5226f998884bfd1714e871de0aa8d84a8c8b86f19e770f96ec5d0934837c5c0def9999dca70de30a2d4a043bfc9f3346c4e2242421cde4ae12ff22d0b01be5f1b26beca70de19f37848529bd4e0df2f7d896becda1bc27bed0934cee0de45037bec8a85945171370a2434cf63fd121a67b1cc28a265e1127c99e36836b3e1b1119e14ad33d91e29c9712d34cdd120de7b05f96a24da23c1be5a859a72f0378f64169bfd16e18981fecf8dd05d29914a2941b65ae13e5161bcff23c8d08d7c91e7696c9e1137fa95d21137da12e108f7c8f6ed03e5fe7333a3546a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Clash (0x40801800206000000000000000000000, 0x306815ed00004000000000000000000) :=
  check 8 9 14 0xcf0eb1109122a942464af934c126f937806f52985fe7cd043b54a505f2912289908bce5baf93b4e28b069c5dfe2229925c91679f2089849a6972844d5f26796e1a4714ba348f3b814a5f448ca3b817cf63abfcc34107b5288d43df29113246a2e2327fc55da6e88bb75f2714593c44c8da2699a08506268b5292e0ea4c92e63025cc27545a4c4594e3b92ed373823e824cc6d9e12634d2e4598414a8b8a90aa119e19e453d8de4283da95169176ba40ff24c8af98491976848b3ced8d92712773bed2e1098ea240d309888376570945ce250be4fb14a3e497388f950bb4eea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Clash (0x40001800206000000000000000000000, 0x386815ed00004000000000000000000) :=
  check 9 10 16 0x10e74946e733c21ce28d14621ca33891a11b1342c69822cd61e469cf0910f38bed12e10e2144142ff89a95da6e9ce12e930739c50e8d3a4245d2994440879c4be369964a1ed0a4681448a3dcd51218407b30904e2652346d13128a152e085328a24693324a17cda42927134b9c50ee186a2c978425c32f8787f9b4e629c8f1fe73088b74a67712e428854882361a26b2d87b842129729e3ee79798e6616e235fe53b8439e62067989c45f7fa2e930de11f6e9cc6f3b9da4cc7fa1e93065398652dd269145c2d0e3b47f8349c421512978f88894b1f3bb9d4633c4890e8b942479121266f12650c5ccedd03791f27708ed1420714bcd444a14a170c261e1cc519c4a122414aa1283172999c494e25088544c25ba770469cd220194e69907399a248a8590eff70821cee71264a112217c7b389427304f398da3b8a54687f8de4f388154519a8ca469c4a543b861e14a085889c4a11bcb739852cf53544c7c8f6ea2e26f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Clash (0x40001800203004000000000000000000, 0x302815ed04000000000000000000000) :=
  check 8 7 16 0x3a43d4ce47c5c3d62a44811cea4199d4a8b0712fa16469d2222752228352a643ecbe01b66a777d917310717d922244ea45a26221424c4fb22c94a85ba6746822c22dfe3ed5f3537526671063eceea35281c5164197caf2140ca838fa9532e701c5cefb1129103bbec8b989d43b9a62222439e6b01468771163ec899f6933b99c44a8d4a0ba1751a73049b9cce8501ce16e93be6209339d0602654cb3c2bdba295220a395c5d3301ce23338f83bcbd0d47ce703bb3d27176e99c1ba73859fe4386ea351ee53091313199b9c34a2edd11334a144284186939c7c47cff39cad0d73a2647c8fc2d136e99c42d068f45883049c3e5609339c3dcf31039e626195c4532f902eb3c478509c48f7ccad223b80eb41219843aa454aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Clash (0x40001800203100000000000000000000, 0x302815ed04004000000000000000000) :=
  check 7 8 13 0x40b9c958959be361132b45b8407742a2e2a0eeaf44a34215cedd02251b4108544b95fe05d3391685098a1512e5708910ee8ca342be925d768af0af85a34459da87a14e57c82051a3bd0af96ec4c1ca893a8958ef45245da6eba4375f2235ce08932a34c20ef409dc11e8544b85f61d4475df1b11a77a2642be5daa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Clash (0x40001800203000100000000000000000, 0x302815ed04104000000000000000000) :=
  check 8 8 15 0x3e44adc2851d420dde10e83111778ef8d95f135b91320c85abdd2a5039addce122656e851b9c3b8e751c6d4a06b46a3dca226f90dd6791b07cc4ca6af5ba948507767823e26cf859c22148f7fb94df331114680618cc4d6eef3754a7a90105b9ccd633c0a53593c8ab751bbc294a3298dd43b9e3614a6b06eadddf135788ca94f911f11214888a352c05cb171111bb2f44e36578850529d4eea32bdce2340ee5f52a8c2266f23e5e4bc8f729468570bec2167723d0a1de770eeb75282dc917cb74106e13783b92cba8506e944de0384a681279942e9dc6f5ba96260174a2858e9d4418102af27c4c83329ba1013291f6ec2cef67849bbc8317dfe049944ba7706797d020ef6e94d066573a95d28b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Clash (0x40001800203000000000000000000000, 0x302815ed04104100000000000000000) :=
  check 8 8 17 0xa507abfcce8d065529f29906d7085bc641324f5290b1fe8d86b84e53e4ca08b77a14e223e09a9949e52c7c0de713290a52bbd167286d234911c55ef96ec4c0f58f9351a2054a1d4e222ef5216dd5ba1c052c5cf99993dce3b4295ea729f3177f87abfced1ca7708a9346537636b777a8c122ed8a9ba0caaf374e510a395164cbfc3742be168d9fe65077a0bbd16e7073cde36ed52ba444432b8424d0e226419d26f1d2ed3ee360a25d45c542170d32851bbd133ec3bb860211da0bb5d2cf0e2f94287a9f676c54f91f60b642c059e369f2654681268d979d2e53d407785cbd132e9d25186b46b3c8588b8ef45994852bc23662e589be5ba8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Clash (0x40001800202404000000000000000000, 0x302815ed05000000000000000000000) :=
  check 9 7 17 0xef0e742ceea1404e5112a70e76e8e7117418eeaf1016eb3df61a71f02fa4dce7c9cb11020dbacf8bc0516538dd1fe93067a4c8e65069c5cd6870dd6782fb741ba458bb3d0b49a3e773088d34c10dca1dc95bfcfb76ce5021daff1fe8f9ea8b23418442cc29322e5e8f9dc810af73881729f22bcee7aa0d4267043d064f739fe778395430b11f85a1ef93fc7c850994898590f130f9394d21f25f488368ca6742cf550b4d162269599c0bf3d0beff3bc82910328d33391dfe3ba1ea1768ed0897cbbc445de19d021b48b5091313539ec112e740844cbc204225f27725e3e8db9cff22245e268dbbcc20892fc141d4eeef7d877095ce4ce1cf17678ee77a0425dfe0f65f77a45daa3072817dde8b394a3348aa832081a6e78b99d39408e71da7b20c8104398a4a8fbe5350ea3d850a2cbaef3285197c15f053a48e672220be672bd421a71f073cc482af3aa2c146339cf312083199c319b5427b039e3e5534cce35a06560a3958699ed42ff405ea0ca18cf68b0617fa22679f23e43dc446177a8c44516af29d1299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Clash (0x40041800202400000000000000000000, 0x302815ed05004000000000000000000) :=
  check 8 8 17 0x429469922c8703fe6241405162328b40842bd5054cba43bd17499053a5161164140b744284f5fe8174885062816ea9c1ba8cb3d054580d327c4cef6ec4420a5b6e869cf502af40444cdd82a3222677226af8ba2c3191345a9cf606308189c15c33d102af10237870c4e5a0bb3d82a2d320dd97c2c8ba026b202e91056e90520a832e8ff405d28b0baa71f6374829c3133ecde20dde4cd17679dd0a04066b2f279dc4051146cef27a641ddc2fb51a2422e62057c5ceedd22d0b7c821683339b49911d7f9de85205da262852046d708859bc7fa047fa2c8d06ebe62e70896c2dda7b0449bc839ba649e126e711b9ebec10afb31926dd4641dd1a4583794d0a4c840a648b215c211a7b22e8522d131308b27aed45e26ff04cc5df68591707746912dd89abe0a0aa1132f89a370510ba080a66f95ccc89116938e93389bfdd2a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Clash (0x40801800202400000000000000000000, 0x306815ed05004000000000000000000) :=
  check 8 7 14 0xeea31b439d4701146f504898cd24091624546dd08b7f8917686f24a40932e7073cdd02ed8dba411745c4d6e0f9419adba809ea073a0d16691169121446446626ed34c826e9ce8174a9c126e7958ee1066d1de26264a709334d1653b9c1ed1642bb5d2a116e1fe9945e367d87c9bda609969bfccf11b5b86f699ae5e236ff7483d6366b046d1195bfcaa4b408a519ac6d6e993ed46126610d61ae36106b73e6260c2b73e5471708da15cefb3b8d305bc4cd38d9ac4cabce9030c6cd6236b739cee13735c6d327da8d021f69322e88b4cb726a408418453d8bb41045428f6279bc3d83d91ca641adca77f8378c33d132652849ab75f3132261bd2613728cd411ca69307b2fb4dce67ba51689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Clash (0x40001800202400000000000000000000, 0x386815ed05004000000000000000000) :=
  check 8 8 12 0x51a72831ec2326993e26a106795e838089ca0d4215e7b10ea334d12e70cf7d9125bb7424d426994e14e06f33bfc3dabd42ed8988107b23a84464d34483395e8350b9c5b92516e8967a3edd8290e8b069a043fda68b89917032a0e3e8129c8b73843c3c10b27d051713116e79884c5fe8795f410af8b93145b4c1bc32a2e8211a8b69b844bc5b22e261b44c8778f87757c96160cf1f43c8b2bdcf0550814e6b99c4433833cce3e57c5c16f358fa2e92848a0d0f0b1a628d12112b714244a1444a8c22e838f99c2dd122348950abcee34c1ed0a50c7caf45c4dbaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Clash (0x40041800202000000000000000000000, 0x302815ed05400000000000000000000) :=
  check 9 9 17 0x4adff1d0f595c5c1178284aa65472b7f909076cacc6a33d5df1b02fc152f959ea265d30b146254a3146e7468116518e9b47f9ec8d10a11a5b3d9cc03a9cdde7b19c8f8d909216269503dc4d1b77825636899cdfea3768850ff4281378e9bcff768ae512349336c4dc33110220546748e944d3211b312124ca8c28ceae98e8757383ba14990e68d07742a8dc224c236124593253c4cfb11a206268f14e49a2eff07fc6e920da991d48d7d9d34d82a244955e08498d322644cc5d0951cadfe5241332f499db2585927042a2e168ba129ecbc3d84796c0ca2151653ce6aa819788b45dfed389be4235ce12b09395c5c24ce6fb2a9271dc24e1657cae13410a70a74a86f4296f09978da8101265539902677d94e0b795d04818483b955092251e08b9ac4cfb57a360a2bc4ac2c109519dc6f9795e256212733b9132f046d165e57c5cb6084cbd1b45042cbce72585c4df2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Clash (0x50001800202000000000000000000000, 0x306815ed05400000000000000000000) :=
  check 9 8 16 0x132810af3b92569c2c1bc2dc5bbb4a23ac240b67377a043fdc28ba088b08e99dc23b94e812dc1ddde0eeef3fce6ed69a140ee459bc0aa84c94e6814280e66f42a04eadd07fc2ce63b845bb4ef1350ee8b38c3c1daaf3d9313b51d424e28588ac3c45bfdc2d34681029a9168d859542466623c67409d5ba4f16e2870f11f12f3991f25409070b06f97a1245c4dc208bb9ca727cac22d0940c4d1a1271705048284cae5e4a52510a46c263f0b05ba362e26a753ba1245823e82550979ccab091b48b40c4dbb050319cc224ee4782267740c25de73b74ea20444cb7309dc39870a3d02070c9d1e8fc4d17113768ea5b902ef3bc250a47c4ace2ff11d76847cff29954650732aadcef113338e28f84a051aa3022e66e78fa1624f09286234ef137783bc4d2603ba8e5628c7b22ed389bbd0b768539ec22ae7999a621626677f80f68b11ea746822c932aa632b4cbbe7215447cce8d21e08d2a8bdce9922e87b4d130614c8723a88497ce77f83fcce752352619c0432a9055e2fa64424e2a7408424f64c97c1eca32f8a344cceff0a33fce7264beef76cac768ed518e20ff3dc245522ced4c8ed0c28d0ed3fdce9933822eed3fcf699539940ef768da714690a518ed409dce695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Clash (0x40001800202000000000000000000000, 0x1306815ed05400000000000000000000) :=
  check 9 8 17 0x1ed1a0f68d28d32f5109264f60af89c2446e5efb6ec147d8734c92613538a343fe369942cda09382a2ca78a811aff339cc4c4e6a722cf63eca722caf02bdf6678284599c33a34af1d66a29d027324dbae7049ce70f488969a7133ec46dce067a0c6d0b2f92d08dcb4bea33dbfe6221e918abb41467b4a88ea044f62a44a34408409ec8946c14a325248829cba8a9cc91204f69573812295879472b08f5192b157681c49e25e29d024f11aaf4ab9c11aaf204ce00838da2a5324e925d2aa0495478810206566729e931f0834aabdcf056ec5c1bcc60a31ee6a891b5321471534d022572f113425327b4a844c2436a641ce124cadc2249589a9d1a2648134c1dc1b4ee730ee9398a0269a349483ece71b4251add14e4a5ba4cba4408816e84291b0910a995ba8c5186e984e20eedd0f6a7408539b4af28c7b46849cc53295738264eaa3074b4e12950753d8730b67549469a14da0be77518a98369cc7728c1947728e967b7383d8a0bfcbe3bd2e5b1b0a32f91a4b5090ff969c4f7134acc43883bb4c8b16eff46898994772e8738d38ea14917487723a815181ec46b4e2611a1a685a3c4cee95d0c3da2e914ac55daef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Clash (0x40001820006200000000000000000000, 0x302815ef00000000000000000000000) :=
  check 8 7 14 0x42b7433c9f091153599eed10a455daff45c19e8dbb51a1113ac244664eed44867c9cd349bbc1f25f899ee8b81ef2b849daf97f895a4c21493a36891e6822143dd2e71232898ebb43de56f9779dc09192b742448592b8517899f608d8cc4cfb7684b9cc777791b0529a50a1118b9da6b22e734482164b1b31c4cf767b940d2e122e76be4d612ee17d8f722eed8f83dd2f09097a09f246bb5de1f3090f9a0bb4708717c9ddfe244445ee779841e62677bb59e95027a266a8688d9158b9ca8976811a8938a2247d2e7cbb445ced11a4490b1b31b3dde23eef23f093844c5128a88aa1c47da6893e4e270bb5fe9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Clash (0x400018a0006008000000000000000000, 0x302815ef00200000000000000000000) :=
  check 7 7 15 0x10f0889da733b8da4f9e44467e8789fb743763f091da12534cfe12771e5f2048a14891e662f903dc667e93bb41a50a488ca1bc6944b840859ad23257094a7c9b4444f93867e879ddcb1313388a16435134943762614c4999666773b5f23edde1220ef31245da88c4d0b72bdc7c8ea1a43dc9ef93793e0df0b0ed469dc7dbbce61ec348f6e12342354ee53b49981bc9ee153a4a0e73776be62695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Clash (0x40001820006008000000000000000000, 0x30281def00200000000000000000000) :=
  check 9 8 15 0x1ca7bcc429662790e5898ef49a1652a44778262413cace1e7b88fc4c0d2892992608793e76434a8933bbde666f0936e92d448e53c813dee7912b728ea1e52a698886f24c95bbd0f42c255ba0599d61f350ea933b87588bdce221c255126f033acdee72a4c0a693368329152a6948c2408d48c4c931e61e1e40913794c939983cc443ca4471899b40919d9bd112966639a55eea70f20431ccdf0b0a537c4c88848c248f9cdee1e42350e710f232a4626f94a807b8c9a73b8993c34e260ef137b9bdca025cec8a10e5f359273f069a2487244f99bc7c1cc918f90f0b0c24887311238c749111214522f98fa16f75982cd0f0b4f824cee7313ab33ec8f91f4a8b3255eed377bb47c8e510d9ea7df68fa1e1f26f1669f059c7c9f30b4c4fbec3e473999cb0f4a8274d26b0f61ed223087734a164451a950a5538de0df1f84be43b80f753279ac4aa9c939f87dcee1ee50e5448ed4391d4988910b76a1e3e069cd5131f37ace26e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Clash (0x40001a20006000000000000000000000, 0x302815ef00208000000000000000000) :=
  check 7 7 15 0x42c23e1bd4b171158ba550977bfc2341bc1451250cd50b42922e510b48ace260448f6626f184a714a224de0de8953a449d4ab84f708ac5c14349448a18a94aef088a2437a95dee53c848cfc1e4de27a248d23e0cf1f22e6f4284d6171f48ace2607b488eeb37b8598ca612241d4e29d0413d8ea468379854a790f622430a94de53a452aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Clash (0x48001820006000000000000000000000, 0x302835ef00208000000000000000000) :=
  check 8 9 16 0x2cc295671d2344abfc728934a90f24a952ccf24484dc94a226a9512a19e9398843ccf89cc4659aa3b09049cd52aa73890f092cc41ce1275379fe529b484acd42f91f202949e7989a333108789a32a172871226794a82849e67cdd66ed04abfcea089729449507b778934656671043b949ea176a7413b44486678cf929126f04344cde4982249396914e624c6e9a50b0912d43c8a528498ca6ecf50aa77c83794f134444ee2677bb40866f99873465dacf14a12b2161e678cf929bc43d0aa77c9b5ca19c216160679c6764f4adf26f1097c9db1310f2672d7c86ebe4d2734a80ce9384be4398f61cd0b43bb56691 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Clash (0x40001820006000000000000000000000, 0xb02835ef00208000000000000000000) :=
  check 9 8 15 0x2cc14ea5136e53c90e3b5669119e1f6e1226cf1bdca0d2e14a8cf035a3e6791626ed59a147c8122cf52a22e53bc06f27ccdcaf914a244a57ca22b33c814e3da259ee50a77288d6781cacf1acde53cd522f947626091729bca706f9983794f3589b852a45c1432b42be429cf2267350a18489153cc50a21427867893849b4774294ef907b4882854b31057508f634cd49342b95c31306b52911235ca7c8f90934e9a4a5234610d233cf652a45c29533c3c0c2b38988b8ee79779110798ba22ef005b9ec9f0948acdc244442632ed0a79bb85cb13678ef0793ba34115de142ef7292aed1fe24a9567b842cc953a828a24729decf11f899deb376808959b3ddb133ecff70a74255de2ddca3bc3bd9e9508fc4c77a1c8ab376821e16b30505dab31a6267db3cff7091a918d82dd1a88898b94772ccff03493dca59a45f2790a7989421273501ec8a8967b94378e55091a5392b48be5c3131de1bce57c87733c33d226f2127c99e53bfc425fe5041bdf272b3cce1952669708ea46a561e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Clash (0x40001820082000000000000000000000, 0x302815ef04000000000000000000000) :=
  check 9 9 18 0x46dda75234216b33947f88d779ce360a740be423e6f29ce713029e26f9709670587a1410279008f20bb4a26d2050a46c4df208589bb4dd5982cdd30f72b4c235f20f985c15ca77abc082a121691599ca11e41a848901f2a1299be6644c33d6672ba4ce91878279e422f13318214daed29c1b5da7921d4206b8998dbaf91ea284e987b943294222ee93e512408a10278d71376a250a216879ed22b3698419122848937ba406d50c4dda22e776ebe408334e2e50ba616e5106ef57a9449867ccc2be0ad31053b887b4ca634d4e737490138433dd27a9ba8186833c43bb636579cdde26c425d2af19e10ad333e2e20ae910536a8612039ba59f3334d0553c3c285daef728409dc4150a20ae53a4cf0f004f9aa9d13136790b008b0944b8626cf1daef29e362447484ae4a8bc2ca653a0422e9594e8174c161e73042bb4225db1f8988bc2e1ed359a7408d39c6dde14aef3e4f587852a248d0284e71b4293ae189867a2609d399d5671d0b32766620c6f33a9413344a94404ee8d8b89ba0d0f11320d126f85abdd2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Clash (0x40001820023000000000000000000000, 0x302815ef84000000000000000000000) :=
  check 7 7 12 0x72c4cef024d4248c4c1d4de9572c3c12a528a52549787cccef30bdc8f84ac7c2552e6f89b85170813b86e8674ac2cef45c374c23a53a216753852b1b3987cc4c3e52a499bd25126044c75ca6f0474b66f8d93b1752ba61e065489cc294dd254ce9307ca44950f999a4cce266933bc95eecf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Clash (0x40001820022040000000000000000000, 0x302815ef85000000000000000000000) :=
  check 8 10 17 0x2999c3b807740c26930b0338f73d2167711b358778594c3da3aa74083892a42cee812848e8f6a742c5dd272c3c40a7c7484cd02e901dc4ce165340a15d26720a3a48284de0b1b7494d02738b9ee41414cce0f7829dd0a3a489094bdd053a4825339a061201cdd27b87a04a553b3c8f840c359e0533992e81858204be970738ec7c2fb3d4ee110b8f99e0898fb3c0aecf74bbd0b39870874a04be12d98a263f133bd2e254245d24aa7c1d2972f84ba263f1313e4bbbda625c3d92f13244a108e9c49102b9cc7b246a6a13381cca2891c52f1f42cef041a4493204898c8254ea779ce360713d90a4893c6724c7492a389127389b3deeed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Clash (0x40001820022000000000000000000000, 0x302815ef85040000000000000000000) :=
  check 8 11 15 0x20421c7ba4cea0ba95708f71a611f6997e267487cc7cef7b9d47b843be47b29e3e4f9de9576a440a73da16e93961e4f803a9be6713728a769877c24a77bcd421dee21ef7538de817c877c740739ba0a6721e3e77bdc9f03dcf68599e3e438f77790b216872553ed376a140ef9ebe4e1378a708bbbdf2709bd2a1bcef43885a8429c1d31d3b94ecf4151242c1560a41a84f533c3c448a1375f219e8911f33a85da47d4ef70ef3583be624c5f2829bd121de8750b4d0a14eed1db0b33c29cce01067922c5dea7499d9f0f087998e56781424a9863e194956799dda43d4ef70ea374c2142613390f3e54e050bb67e5f43b4d22a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Clash (0x40001820002400000000000000000000, 0x302815efa4000000000000000000000) :=
  check 9 9 15 0x245f3133bc09569bbe7a929ba25444a8c455ea5184f09521c3d37375d2836781dd1313048b94a94491350be444c74880b9626893b906cf29c5c112817490b7081dd2a0a71344b3d2b54869c3c122f54194269c2c8581ea8327a54890e929aa59f337283dcda1d5223c902a125c43c86217330673ac4cd3958813ba548586eaa6266990f095989baa944cd399a25f242c6e90b67a4472874a05a60115d2cf29ccc8354a242a6661430b2a50689842dd28169a562e6f093a0dba08937c4c44e2edd08a0ca834ab855225493a84dd085a0d2a51a0ae1729defb0939ec8d24f194483793d420d39cc2dd224f1323e8d074a44ca449430b4a840a5c772621dd154a902891139e912a17c88103dc864f254ea103172168993cd63b89bc4d0b244de89037a33133dcea0ea894664ea172919113171ee1ac35a8d1f44841c7d2a50c9c0f2a1749121f2912852b1525ddeed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Clash (0x40001820002000000000000000000000, 0x302815efa4400000000000000000000) :=
  check 9 9 17 0x6ebec72895c5dd2811057d9291d2818687309f46bd48113e414849cd0248ba62e0a26910974a049172b3c85882c3d2a8691b10219e4bcd52a51c3486a1687b95f6e10da1058b92e8127dd2384227093b89f67a044f88367a452a2169508174a331708d9a90212d8dcc4814abbc4643b9a646c4e623edc240b9512ed13e0eb0b22efb72a2a4a92b22e848fb46b949f6e8831cc42e0a7ba0445d123dc21683225ee899bce67508f8990908937c4d173ab741cc4147b9cc828137a548d7c9051cb0b09528dcafb708225f211f3342dca3ed1351a0a7b9d43aa5426dde1ee9b1ee82a25ca4a8137197ba0ae529c9c225de0ea8904491b317ba0a6d18c817292a1ee44d1ae522647c4f3bd174493675212957c9cc226260caa3778754f8ef4ac55daa1043cdef750837c4dba468374e20717bb74d2122713a9bd2a08186a749b87306d31a0e1e21646cc41dce6972168da25f6957080469cd12e5898474e68090248a35d24ac5c112224917b9d5ca11744c4c774cc734a9bc408329dd1a21b112352a10f39a55c212b176ebed9ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Clash (0x40001a00086000000000000000000000, 0x302817ef00000000000000000000000) :=
  check 8 6 15 0x11110ae13a41ec4449e224f2a545448ba5da6e83ab9c0a24544b84e986a2c1c2450dd4991a22e8d4654a709850a4c84251a76bfc21e5b2749e45a4a7b1b4a53c845b75d2e50994e892a64424f645b9cf2075268990ca912849d225db0f099224de2641cd324894b494dc39b961f0b748a506145922428195328b214217358fa44e621410aa5a0a165094110aa12466a510df1744bb4dd0379cd1223e9925e8fa251648b8626b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Clash (0x40001a00082100000000000000000000, 0x302817ef04000000000000000000000) :=
  check 8 7 15 0x274af02694f2b879fe43d174e94a85885a1e929dd0e13398bfd4625e57132a5274a7047a250a15c47a9c579ff0b3685700519ad2d0b317fc2ceeed0853184e9dc8f99844a144cbfc8f85b7626f911927aed204f622e2132b879fe737c8da26447c3cff7094a3e4e124a7ac2c4ce627abfc374a67ca0442d3a1ba85309dd0e117294a67b264dd748850f58ebfd1751b94274214eeed1ee2621429d4ae10893d861438e54c83e4e69121cbf0b39e5e0e6e7085295ce7913a077224e70b1edda6ec4e3e10ef91f24094ae7112224f610a79264ce3e54e1f2e543cbc438e63dc4c265ca10e795283a9da734eba61eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Clash (0x40001a00082000000000000000000000, 0x302817ef04100000000000000000000) :=
  check 9 9 15 0xed07f90142b86670d1221a444d176ea05311fee127885a2c22e26993b4205bb173986e93c89a1ae142be41f30f728f93748917c8b9f272a1c6ea147c9ba7340891070a14d21c3132270f47ce6893746d45a9c3d9120879bce1328ea991399f8f5859ce1ce993e4ed87a249e0386268b44838626894c8394a653a44be1c2a70f24c9130b37cbc25ea7708ed85a2e17dcf1f03794501448539bd02488409ad053a4205d2828ef0b44e730f398ed08993c769bd12511cf011ba7aa050ab308b85842984818984c916075459230b749043d6168db75ca027626813962ee93d4dd3e54e035b760a9d28c29d221ba6f06ec2d024f455d28b042a9e1e4bc42c5e2643c09e6525e769e62696a2e621170b10f174ac4293303789f1199a2c9d2be2f136ebe51210f4598448916e70245cb2f85bd4144f20f5020f73948ba440813c6189995160de872169942b744383d87b8793d1f04f429166f01ee7e8b2749e47cdee102893c6f4593a48ba62604f438ae319e4384f21850a6f53a2566a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Clash (0x40001800082000000000000000000000, 0x302837ef00000000000000000000000) :=
  check 9 9 19 0x82acca908b5495ae103b632732144365ea932861122868469da4d2cca7399e55ae5052546a9448a36e95aff04f328574488ea24f2076a44ca7906b59aa4469320c659a451172a1aad39873080a162e4ca948b11d4694a465da1d516a951bbc54899214915982153ae109110a48b855af92a44e9525682eba4ad769f2b387835a4c8d1091e41954f0f31876915de8b83b6364500cf418dbb43cbe49a65087bb4e122a2566911d21db0f469ba1bc15d0a8cbb6361ba85042a25da9159aa410f3bb861a22e6d43c777c8e13b4e954898bb5de102ef45d4e0f9709b55a214122ad0512b87b0f70929c9927a266a82b8447dda15a212999da4c93d1335709bb1b02455b3576a3a7cc3d669d3981ac8eef10a1071708b9ccaa34a75021cc2965b1746c39815d22e93a94a42bb5528951820a811baf94e806f52d04912062ee9091228489bd4aed54a255f13044aa454840a253b134164e2b44e8404e6992961e202a545acdea0f206139a44406360d6dd3d4ad39a64809ea8b5991f2f415ca0ea40a94435ba891ca8308bb749132832a44814e832cdc8bb748952acc06f19d16835293a56899a6c8372848aa4265221ca4f225151013b912a945a944c8494ca8b19d224088154a75670f017e2e81394a94e84547741c5ce552abdd30b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Clash (0x200040001800003000000000000000000000, 0x302817ef80000000000000000000000) :=
  check 8 9 14 0x768ed529224da144d8890ee44c5d4a45ddae906e9acee1ba774e823ae94c9db0f06e9ddd2a54292a4899c44919098a030f42a647686ea1532a526ceef70753852a6e848a04e19284a97c40ba62e3842263ae910a953788c9c4489125050a2053ae90671d2a095d2270a55da1c4728ea9102464a80c2dd242dba8513632a55327322e23333729c2091859944286f1412094a654cbbced38442a252a24aa5089378989dd4b1d11722a3aed06f5281bd4a898e81bd4b4110b1d76bbc19cca19c33b750226f414c437931879ba774c80ce913a902651254061e6e9dc80a254b0b74826522e91127303ac64dd388384bae510f928e20571d683314a9bb353299c1ca5d4e84061e9942876a1432865429ba5d15ce63a828b746e8dd7293c57529ddee8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Clash (0x200040001800002000000000000000000000, 0x302817ef81000000000000000000000) :=
  check 9 10 18 0x204141809dd324053610b44532676e83a63ae53b443e26f744a142254e12a254ca791d4404ea890e5748f76e9127703bbdcca40495449853203bcba9132ba62a01cb0120a65d2309dc1e4ee37a250a8b0f74f843d366122422a55da076a261e6e9dc67528254e7252270912733815dee17dd245398329cc7b88a643bc8c9131414a98e1e6703897c8a5052a57264e6135398ce43dd24d5ee4509ac3e2643deee5067a0a54f6ed29522ad0f61da71448711353bd12254891c5227b0448e3353da65ee05d2f85d1bd127b0ee0ca9174832934ef44a6482a6a7b83a9952a71458246167b15a4ab840ad2066a7b4cbde4e0f675116e1056912511c432a44e17ba64384e20e274cc532038995160e2e953c1438a64e148974112ef4c8339e42555a45a25c26f05f3d89aa4a989ed2a2b4e94c838c4c28bdce9254e144843ca0bdd17414ca5699ce90e25691226cad4a95c388754a95a449ec9f48bb427e321ef258281c4ee4144845bddba3c85509192ca4753b41de1628241879363889ecdc48c962f057481ecde53cf49b4aa04e614a89073448ce6ea1a9910d4c86f44944829da7120a3dc9b4a8a0bddba12585d0445d37a0814e6797904951c49ba4c14ed74a050a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Clash (0x2040001800002000000000000000000000, 0x20000302817ef80000000000000000000000) :=
  check 9 10 17 0x95032a64e148c446f0996e899037a54993299dcaa91321f3130916ec14959a9c23d456c4c254ce1124abe4f6e13786e94c8903a9e682f540a743a54a1d299548f512aad4889510540ba4102852a5d208174a65ea5d4e8752644c88eba4891229572aa43d5320917a974959a8de2542566af51294162e92ba5029d39c3c929ea10af53c82bb74674c50d0de89117529c2f54a85d1ba8147444848975323786524502a902a50317a1a621152f94c891be6e0ca6773929495baa574901132e91313a4ca9503d9de0a7a83ab9cf54a848c5c2f9bc2260a81395d29d095225ce2442250a79132957a83b83949e5d3c9025f19c6f079a49ca40a1410a513b912328dea974a961e8b1364f87b489321d47cc2499888829c28b10d98922990732886506ec9cce06745994a3312b45d4c8414ea850929d4ee8b05592a64e208927be4750f533a2c20dea9948cd422d0a414510e9374ee11683255ea6739a053a12a891328b088d04ca1ba494ca86ccd16670dd044c8341748816ea153205d389c29d087944719885d92a142eb75164d9dd521253b87745cbc21441a26774c81965f254599c1ba9989b954af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Clash (0x40001800002000000000000000000000, 0x20200302817ef80000000000000000000000) :=
  check 8 10 14 0x1bc15dc2375f214432a6622910650dd32a329104cb75f270a54cea91ba29e0a13256cd4408991327b1bcca5697dc20e2264672b5c24b0e132870a24ad3d9bc817ca745681c4e6994e82b50a675280e68184a74a78282254a4ecc484c1499089549090934ca455af9728910eea90ee9d0729cd22112852442b686224ad9aa5a734e9ec54848aa4ba568282459a91f7c932911d24aaa4255024891d3887754a74e66776c3c1f29d4887ca74ee099889da910409dc39a666a8e8448e2569193989893cef4b76a74f62148ea22ad0a5499ba3e52aa90917c9c20dd93be53b0913a25414b414764b0f4284aa4d5211d56a142050a9d0ee4aaa666ed0f9328a0a152a4d5ba23aa91d24761e853746e842c746ea82f94e953333b87ca4ced3844465a7c9ba9156a64cef7 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x40001800002000000000000000000000, 0x3028140000000000000000000000000) :=
  (branch 97 (branch 95 (branch 81 block0 (branch 69 (branch 141 (branch 84 block1 block2) (branch 123 block3 block4)) (branch 123 (branch 84 block5 block6) (branch 135 block7 block8)))) (branch 98 (branch 114 block9 (branch 115 block10 (branch 123 block11 block12))) (branch 94 (branch 116 block13 (branch 92 block14 (branch 74 block15 block16))) (branch 100 block17 (branch 92 (branch 114 block18 (branch 74 block19 block20)) (branch 84 (branch 74 (branch 101 block21 block22) (branch 80 block23 (branch 89 block24 block25))) (branch 82 (branch 74 (branch 101 block26 (branch 81 block27 block28)) (branch 80 block29 (branch 110 block30 block31))) (branch 80 (branch 89 (branch 118 block32 block33) (branch 124 (branch 110 block34 (branch 118 block35 block36)) (branch 99 block37 (branch 79 block38 (branch 139 block39 block40))))) (branch 74 (branch 64 block41 block42) (branch 56 block43 block44)))))))))) (branch 95 (branch 125 (branch 103 block45 (branch 68 (branch 112 block46 block47) (branch 138 block48 (branch 61 block49 block50)))) (branch 133 (branch 89 (branch 99 block51 (branch 69 block52 block53)) (branch 73 block54 (branch 65 block55 (branch 137 block56 (branch 49 (branch 153 block57 (branch 161 block58 block59)) (branch 41 block60 block61)))))) (branch 137 (branch 112 (branch 94 block62 (branch 86 block63 block64)) (branch 114 (branch 118 block65 block66) (branch 118 (branch 80 block67 (branch 136 block68 block69)) (branch 123 (branch 127 block70 block71) block72)))) (branch 141 (branch 115 (branch 81 block73 (branch 65 block74 block75)) (branch 123 block76 (branch 127 block77 block78))) (branch 93 block79 block80))))) (branch 98 (branch 115 (branch 105 (branch 83 block81 block82) (branch 93 block83 (branch 125 block84 (branch 133 block85 block86)))) (branch 114 (branch 94 block87 (branch 124 block88 block89)) (branch 119 (branch 100 block90 (branch 124 (branch 105 block91 (branch 101 block92 (branch 137 block93 block94))) (branch 127 block95 block96))) (branch 123 (branch 124 (branch 105 block97 (branch 101 block98 (branch 133 block99 (branch 127 block100 block101)))) (branch 94 block102 block103)) (branch 122 block104 (branch 125 block105 (branch 133 block106 (branch 127 block107 block108)))))))) (branch 94 (branch 105 (branch 118 (branch 86 block109 block110) (branch 69 (branch 123 block111 (branch 115 block112 (branch 112 block113 block114))) (branch 132 (branch 86 block115 (branch 92 block116 block117)) (branch 139 block118 (branch 146 block119 (branch 153 block120 block121)))))) (branch 93 (branch 116 block122 (branch 74 block123 (branch 86 block124 (branch 68 block125 block126)))) (branch 125 (branch 123 (branch 82 block127 (branch 75 block128 block129)) (branch 137 block130 (branch 130 block131 (branch 74 block132 block133)))) (branch 133 (branch 118 (branch 116 block134 block135) (branch 69 (branch 116 block136 block137) (branch 132 block138 (branch 139 block139 block140)))) (branch 137 (branch 116 (branch 118 block141 block142) (branch 112 (branch 86 block143 (branch 68 (branch 92 block144 (branch 128 block145 block146)) block147)) (branch 118 (branch 124 block148 (branch 61 block149 block150)) (branch 114 block151 (branch 119 block152 block153))))) (branch 141 (branch 89 block154 (branch 65 block155 (branch 57 block156 (branch 49 block157 block158)))) block159)))))) (branch 100 (branch 110 (branch 125 block160 (branch 123 block161 (branch 119 block162 block163))) (branch 86 (branch 112 block164 (branch 80 block165 (branch 136 block166 block167))) (branch 82 (branch 80 block168 (branch 68 block169 block170)) (branch 78 block171 (branch 66 (branch 80 block172 block173) block174))))) (branch 92 (branch 86 (branch 112 block175 block176) (branch 82 (branch 84 block177 (branch 89 block178 (branch 114 (branch 118 block179 block180) (branch 119 block181 block182)))) (branch 70 (branch 119 block183 (branch 84 block184 (branch 79 block185 (branch 134 block186 block187)))) (branch 74 (branch 118 (branch 64 block188 block189) (branch 112 block190 block191)) (branch 66 (branch 112 block192 (branch 64 block193 block194)) block195))))) (branch 99 (branch 86 (branch 118 (branch 56 block196 block197) (branch 124 block198 block199)) (branch 84 (branch 118 block200 (branch 125 block201 (branch 112 block202 block203))) (branch 82 (branch 80 (branch 112 block204 block205) (branch 68 (branch 112 block206 (branch 118 block207 block208)) (branch 74 (branch 112 block209 block210) block211))) (branch 80 (branch 112 block212 (branch 124 (branch 101 block213 block214) (branch 130 block215 block216))) (branch 75 block217 (branch 66 block218 (branch 147 block219 block220))))))) (branch 93 (branch 86 (branch 74 (branch 72 block221 block222) (branch 114 block223 (branch 119 block224 block225))) (branch 84 (branch 74 block226 (branch 80 block227 (branch 68 block228 block229))) (branch 82 (branch 74 block230 (branch 114 block231 (branch 119 block232 block233))) (branch 114 block234 (branch 124 block235 block236))))) (branch 101 (branch 86 (branch 81 block237 (branch 75 (branch 103 block238 block239) (branch 105 block240 (branch 123 block241 block242)))) (branch 91 block243 (branch 89 (branch 84 block244 (branch 78 block245 block246)) (branch 82 block247 block248)))) (branch 91 (branch 105 (branch 86 block249 (branch 80 block250 block251)) block252) (branch 141 (branch 84 block253 block254) (branch 133 block255 block256))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = true)
    (h126 : c 126 = true) : Goal 194 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 194, (0x40001800002000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h85
    · exact h107
    · exact h108
    · exact h126
  · intro x hx h
    have bits : ∀ i : Fin 194, (0x3028140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121

end OMA.APpair32b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair32b

def c (i : ℕ) : Bool := (0xa002110060009058001a00402005000289000504808001 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = true ∧ c 126 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 193 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 193 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 193) (d : Fin 97),
      0 < d.val → a.val + 2*d.val < 193 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 193) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 193 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair32b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9.H2 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair32a.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair32b.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
