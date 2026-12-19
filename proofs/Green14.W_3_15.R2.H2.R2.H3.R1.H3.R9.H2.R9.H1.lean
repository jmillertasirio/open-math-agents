import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 196 positions. The second does so in 200. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair31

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

end OMA.Sharedpair31

open OMA.Sharedpair31

namespace OMA.APpair31a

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
private theorem block0 : Clash (0x2018100000c0000000000000000000, 0x20830a81c2082000000000000000000000) :=
  check 9 7 17 0x41c4d52541af4b50b53d851afc40932832a8773f84caf4af2d5a705021506a534d8240c2960a81b050700f33b93b4c8d8ea3d6a5f85f81a6b58290e6d60a0d7a5920e1a6990ef35882b4d2e54b2d5e020e3651829da8558858c640e70177a3d6a7d021442beced8c8d30917d917190d30aa9990c0583052954620e415965d264415969757823b018da140bf8ea1469c1602991350269fd327dc1602c15ea24494928731ecfe1dda6c18280e681428849ed961b459609fc5262e32cc17db4c2160e4790941596ed5890520ac11da4060aa3202ef0878085192b60cf5254060ad35a8419272707dc8e368510a46dde92824b1b399648980837964917c81ce371708592c240b2b5236fb9ea4a17522d31560ac15ea54043b04993fc96461543e834c850ab119617e5942821e4a733fb063a1170345c1218bbeca203f9a5f65512a8560c95f20892a8734a9fcd30798b895849f32108ca149543a0e256550e67f12ad38bac5daad0fb2660220c950909ce3281932bf087264fead2be120b122b2c2b4d658c1c12ac156c24fb8b865abd212c42555a57c251901ad472b409630776822e0642a8caf2c425f092463220e495895e3ec0893dc84917da8d8255132196955887da54204e6a324485609fe0add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x80000201810000080800000000000000000, 0x20830a81c2082040000000000000000000) :=
  check 8 7 15 0x548a9499165b28c2a424aa9359cea649810b1b3498c224c64692a6b24d46fb03ed2a56cd6360ed4a95b35848999cd2206b8dbd54608dc75097a89311b93bd507465da8538808342c2596f52b4dd7781f50a8dbd4dd0f521a36a554ac449c8dc750a051c9e7a6301f2739398d62f53bc1c4e6dd4a91a036a551924e0a24efb20c939bdea632354a16230895499165b012aa393c9493b74c677bed5ac11de0e305318105929f6b66f1da0a98dc9454a2cd660bec2361245ccce61df093ec2c5f60c12b9c60b191823586b10935a551a1627154c1c1831946cef2a5272b9051530722b1b35854c1d1b99bd50608d6086095c41cd68d2a5ea4aa0c234ed388c10f5469c4c60e24694b3b04597ce26335bed46b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x80000000201810000080800000000000000000, 0x820830a81c2082040000000000000000000) :=
  check 8 8 17 0x42458b2c2fe027b8f565aa44887d5f8b69b20a2a421ad4de1daa910595876ad42655a9b16aa92349e6b0f53b4dd588ed56bddf61076e92282a575b15a469ad7e1520fb60c84f993d6c828a912b38ac5f6f7a19013dcf5054becbf2355a404fb5ac4424b1943a2a4cbb41f6512655a5887dbb47d9eead54c8424f015abbc6084dc255af9999cc235ee47482bb44263aef5887dbdc3b50ab15482354a26d5a610a5254dd5891a6f06eab53646bed829311907ac65dab5374c111b769f260a341eab124d0a4694a6e8ad252ed5aaa5f60f2950ed22d0aa9095948fb3b4d68d5fa8c4a81ec6f929161b52b054454a2422553277c24fb0ef266fb9d933115685195afb04ca55da214219ce5677c245491d8c88710ea93e854a640da5b77932f74255b1118209524c6c22e32f795c156ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x201810000080800000000000000000, 0x800820830a81c2082040000000000000000000) :=
  check 9 8 16 0x10e3be4a56ad4dd0e6698608f75aa664e077a1da6b52fe370107a94ab12d4de51890b744cbd57f071821ded317e1a683a14737d82a60efb43933255680c72156982fb2fc378854dc1cef6e846dde2560f3d0c6f707d31beca303be367d439275189a98c808fa56c9deed35ac445a810ab12d6373f3182d5a71b8488509539ad4a32b449546bf16a2156223a737b9464fc4750af75faa60eed046656b12d5ee10ab12d64e0b54592b7bc6d077d8465ef2b099608ed51c9d7e0fb428fab111626afb39946b504acace64589551afce221445a947d83d4d72b39ad53612b929161b52aa52362222bc9c7a92af728c8b95ad5a705094bd40992d652f59f841ad5ee8daa60e0939ef3331a94106a97a946bf01750610da71b7791b07ba0c21b4e36ef7aa3220e0eb58084aac45897e83b7428e0e778464d39fc95157dab446636455f607151aa60e3bc3ee6a77ab5077bad622044c754a4ac4469c55f21baf710a0853791725116fb52946c110a2154645afc4a9273de56b508512aa320d7e1bafb58841cd495bdd6a71024deb2712afb22d4a222f75ab4e0b3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x201810040080010000000000000000, 0x20830a81c2082040800000000000000000) :=
  check 8 8 16 0x46a8c92882ca60e08bbb60b194048d5188d608c146d071178cca4d61cc949b4ed589c48d88cc5c45bb54645c8da3445dde69b047b2c882a03250a38bbb48d304519520daa99491a6b0949ce0e60ac4e2f5034cbb1d518504b24cc74475820772c8832a974ed51c6446e3aef0734c8591dd4647582d37a882a8c929cc399b441ce6ed081b06328a9ace2b31664643ece682bd6521eb033d9f434e2a8083054727127389a677c8dea24e71042c6dea80b4c6b8284b9c4fa0a37ac5d1a1279495428da73d25246d2945ce222ea3468990858dc151569bd5da95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x201810000080010000000000000000, 0x20830a81c20c2040800000000000000000) :=
  check 9 8 17 0x4242148a37acc23709245826590a9b0b16594620d82d30711f6c134d4634c389a699599744b9f42bd362c47daa4e234c69a5c4b90354afc25ca99190569966af4c835a4484835548919acd39789782abc1df179482f8e3295485d1c55eb16581c4e6a11620e707818829327751afcc10bf4d89b8084da660a84a2e1a65f8d88ba0a8d9345d2c81b67e430beb150acd0a0e6c10244d38dc156685082accfea30735f882c2582229661a6b3212c1215325d07b489f52a0973cb2c44906a320e101309ac9520c41a2d46bf46bd42a47ab4d324147aa0ad3658831193d62ecb46834d5ecb1c428dea1fc2331b389cc65b4d42851357a91b45e0e4241a65b8ba147f415969558815329399c454a6485071469324490701ce52772b9c48d4aa8d7e0d34892e991053d5a6cb04b9c60e1cc1992e7f0fed3519329508d935ea0e637d4d2a2c48da127105b399fc5fa6c45e3665b4d428559bb48c88baa497948485f7053b4f6252950717aaa4911e5965189710a9b1c44252a4ca8c4288ca14912a92e10aa3126973888f9bced3fb2d6626c81aa41560a2548d8482a4ae7792a8c414ed39854a65461eea90ed46a8e53075f9090998482264294bec0e72b91a660a95038bee0a1214a5f7054aac42fd0a4a88b895849332b2460a81acd82dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x280000201810000080000200000000000000, 0x20830a81c2082040810000000000000000) :=
  check 8 7 15 0x1829510a04cbb4fed34acc40e2a38a8909f42d53295285dafb037cd42442147f84b067ad328434d823fbed2a0304de959584ca55a6b324e182951f5a6b50822642452a41b05a63faf64b05025451accfe54d45da5ac1c5482a6465f4294610a0857d9c4ef2c52b2b058a564f155a849e57055985896685036d44fe9688314628c519fe7afb93a54ef60bd47a83bcb3a096c132919fd2a475ded33d61216a263352a5464c52569c549881fcd7314a8e292bb45184bd53530d6a398851c96568abd5f6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x2200000201810000080000200000000000000, 0x820830a81c2082040810000000000000000) :=
  check 7 7 13 0x3b5ef190834950af512d829da1eb05424c158892c15095aa548aa12ad04650aed5897e25e9556c847a8235324a90e69c04fb5abbc4c899214fa0fb014143ecb5609327b9052a099214429f60b2505aa64d624a850b53890a9982c043f82d9fc8342842662809544298d322d42d60a92c0442c24fb60a55360fa855f88abec4c93592c255abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x80200000201810000080000200000000000000, 0x20820830a81c2082040810000000000000000) :=
  check 7 7 13 0x5ea14990993057a95162a120212abd4c891235829b02f5de853e9823bd2a202bd0ef5a97ac14dccc60882c9c5ebbd0ab310a22d5a16b192f435835a557a9b8288c89b5a97b0576856c4666182f51daad51bec11d42c057a7d9ea254bd17a465f625546599c45e9f659a6e0abf09504aa15db3126210aef2557aad3d519848ed7d871166f509108584b067a10960ad5ea7da560ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x200000201810000080000200000000000000, 0x820820830a81c2082040810000000000000000) :=
  check 9 8 17 0x4141fe0a10b3d80af4b10ed58a84257053d98224b2b3bd6a20311127318993fc157a951322540ff053ea657a5496207f82a548d20a0fe594aaf5829b03fa5582222790bd93c14b126a9512a76a850ab307d1364ae0e7ba5483ad4255eebd8295a0a15897b0511958bdcad41ddafb04aca61212526a1442892a1566060a664b2b5e9fe0a125222b5306560574dc052b5ec14b19382d4ad2f63a79255ded30bd8082b5f621602bd8884a8fa4d2f42c42bbed2a2157a711f6494fb4a82ba157a9b82afc0bf4dacdea568bd0872d97a1255ecada6ad849ee10eb51ee5faf5218084d57afb0955e9320955ecd5f6ad04d97e858ec06220b184cd45482c5a6132a1132ad2d4b14ad56127b82664a94c1df72b485da1ec24532b32fc2432559935060cd64a58942b37aa147d828c9a5526d7e0fb318fb3b4fe7b01fe7b0917e0be4d95bee86037cacc73d76a14d304acdb099eb056210a7f1829b0853eafc84a4a4c9dad3042cae1224e8509992b04de3043064b2b09992bd5a66359a54136fb4a885162f51ea7d1f616285162c108558982fba194610ac11c5a695958699c412737b04719584d69a54f540566b50993ecb5215364197e1362ba447f0e248a14fa10a1f6b5609241c4fe5a81f5229b4292b04d698e2410b5388b284a6d83254a83da5499059429833d2fc0e2c14a92d4c93d49d0a9b80af60b47 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x10000000201810000080000200000000000000, 0x2020830a81c2082040810000000000000000) :=
  check 9 8 17 0x7ba06a10154ff173e8fb153176ea0ab114225c5f92eed4aacc4249795a2e22a95ace0a22e8311741a567d1177aa5562b50375f6951f60a17e137093ec9416448e6291849f603bc9b84c968e7ba4482955e83e84dac4714ad1d6a12a970fa09b3fbed094aac44a8254de7dcad36b5839ec1ea973e92a03b5368395492c252a0fb8bcbd057a9c56a22240e0a0ef84cbc3f8e3053ec946992584a060fb258280ff0982c9622951094464a0fe93c452f8292add5ea644d5da213037a86e871768f2970fe830dd38871469057d82127bcacb33895ddabf4a858a0c11b2381a2e1e566549c41093bbb47aa3417d1a6b38a556aa301b4fe69bee7a4ca4a10982a4a954656a2447b9f617612069975f68496b3d1c60a955e84acba36af426caa8d2c4a10b12aa620f791cac9589b1c57a58bee0a22e99046cad462357a8b859c45de491dea184a55bac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x201810000080000200000000000000, 0x102020830a81c2082040810000000000000000) :=
  check 9 9 15 0x10581ad43e8849fcb54aaf4808950714a9627d5a91a0fb9784d94438afcfb25092c9cef3ca12955ea141da7ab4cfa18c769ead326d0a046cbe027149434c632e845deb2f46a556a22213634df711243093ec941e64a1f6718292d0fb3b87d1c5372588a541372f84a0add5ea6424669bb62a1e41a6ed2b9272f8b9153d458c5e067b840e4b1d0fe17a950a142b75ee0bd69d1e4b2345c4a84acc57a598f58b869c5c1329b3bcab210715a87134d329509090da646af4f32f84826e4abd0be97c5cef24a0d7235fc0c1df198ebdc10abd9a88bc552a778ef45c1e6427784da2ca90852bb4d7b2f92bee22ad08ba8445d661f3091df177aa54ba46820a832c884c5d1124634e2f054a9744052a8d5a884909828fe4162e08b9e65f054aaccb16e88b859428f212b177a9bafb12b8ea5e2426321e4634c69cbc958bc255a1dc8283b9650a46b74494de137254c62209b88cbc165272307b7c9253de466345e124242153669bec137217da128bb760a950957d88709b8892331a548d18612ad5eb042c5665f82565731afd1a125389748d1061c53242acd6a264264baf5132dd0dd3188d7dafc3180fe598bc9dea2564adf61fd33056e91ac102ac9cba45d1ab54a895c251510393c44fb12184bb43c8b50f742beca20713fbecb54384aa34a91157da072731c8c2223c9560616a871fc7a96a952142558248c5ab04e28d1e612254710d67907f4a91ac17dc5d5aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x2200000201810000080000000080000000000, 0x20830a81c2082040810200000000000000) :=
  check 8 7 15 0x6095a7f16a0549de554c9f55e6b0ad3fa2a48901549de7116a2d45ab044450ead3490c42882abcb50955a9211ea9556a1421602a99f8a9938fb49dde630792a56a2643b6327aac420ab18c9ea45e2ab5428a53d410a5925472b560a0c8283ca54837a87da0a954641f68498c5f42a2af5589520a93e9ac1de9b3e91a635783f98c8bbd431c25114555acb076cfd0a12aed1db2f2d60a9385a95b1906356a14414d72f4543fc9df61062560afb7b8fb4141f6ed5697e859082d52a11aaf4489ac55214455afb4241fe4ef58b8f50995ac0552a303d4f2b5428af44909568f51ea7d15e8911784ab59620a7d214ad0a5608405533f5aa1d36d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x200000201810000080000000080000000000, 0x20020830a81c2082040810200000000000000) :=
  check 9 9 18 0x2157a9b04057a8b9f9de0ed65ac460ad441ddaad9c8950f745c14cb13665bb50a630ad45a0e2556a5fa8c254fe1ad6a1120ed8c9fe0e77ce41827f82c9cde03ec152251ce57eb30f51c4b38281255e96a874d9671d10b05808f51253e9964492537c164e07f9ec45ded30b515258982f58385fab61217ea90a359982a51460da8759ad44289b0e260a0cb31820fa611c536d3438b37b97ebd808ad16a106955e8146959ac555afb3dc9e87b97f1d17f3f5ec06224ac10af541c24f708acae861ea8354c1dda0e29b03056a854da54890bd4482550ab53044c98224f010fa951c50abd4d996fb0b18a845a6c7d880a55368541c12a9b41e4a44a02c15ea0c3052a448894197ea3051a547d929ea1f5225a87f18238c957a0cb28e56954062a3d42558251923250f22d946b593acc305f60875e90a9b0b35296a4ac4da157a7d92826e4a851063e87d21536b522602132af2d424a914c87960acdead382d1c2153645832e6a871ac56afd461ea991327d13225582890ad8c936bf21d6604da14a37dc1488bbc0fb0976876a260a11aaf294a914ac17a95acb69cbc2d5da02c656850b142bbda6ad25612093a548926a4c52a92ab54615a92d1da7151622f5065688aa548922a92ab54617a7d17a89092d1d96ad69bb5f6196b32f4c10b35297a60b4c1472b9a8a30c151c9c146fb6090a7f9ea5459828d0a959a895acca393865a567d69c960a0b141825582832454659c14455061db35058a467e15a3b3f860d3c38ac5072751bedeb17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x200000201810000080000000000000000000, 0x20830a81c2082040810200080000000000) :=
  check 9 8 16 0x42a85631522e025663352a507518319fca369c5df61a61176998c872fd0a91c7421e6a1a7318bc5612ad22e0569ae63177d81179acf5f695466222343ee6a9545c38ab411a718aa3a56a161227a51c741ef119689b8ebbe02b5085849090852d4f7113052a3ec3bd2530983095681bcc69b2fc18d363e97f11020a567a5f89515230a641f42da54bf21a14c14dc8c2150e10b3d4a8e2092a14a9264b543c7407d42cfe7a1a52a90c8d36d32ce02bd025546233352f51756c541a6a12464ada65eab68221c48d0ead28cb58ca1612242950b54acc434d7b250b14a943150f75a9431906b318458ff1721caf518659fda6ad7d849506a910a54cac32ca39586f598b35ed4c1667f38856a8d531783bb40d35ea164a069abd4b2110a10a715988569af420d662156a38c64fa49c6983ec9d323885f9c434e7a7d1250c27d1c4929fe7e90a6d0abd8082a74342accaf15e3f8836088311937acd0aa550859c1c59bb445cfe4d8b526c7f7d832cc67f5081fdf6839ec41cc61b5a6855883693458ad47f45d833d0e21c5465096a196a114ac12d64e24ea142c940d342c95661327f16a4c9a6855ec052b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x201810000080000000000000000000, 0x2020830a81c2082040810200000000000000) :=
  check 9 8 15 0x76a5492af42c4aa7baa417a8193d17418419f40fa6f27a5566b501f7037a9f495588bd2221be0a76a54b1599fc16a87849ea4257e1babf8882d64709207050137035ec164a1f693c15bb11a1837b4c07d4d93e120d395bde0ab322e5e17aa9206b51fc9282f64abf548f75aa0c9281c52b2726d6ab383a645a9094948389ccf52588af44d897af64a24ab30714daf52783c152a8c8831666d1744257a8d2c43ecaa98849d7afb8287f84a55bac122a02a9dd065d4648d5a840ce241afc1232559a9422e712c506b57a8099279c4795fa34b36e9270dd8882abb60e7a9fc910fe830f24688383c97ceeed05f7aa34e2b511a115249dce2bf2122127dc45ba928791f6dd4960ac14aa8c09b6e9ea54abd3215f050715495ef558834ca37dabd1a071829f483bb5090ed3f8d61e506a30fb24ac492884acc82a0e84a8dbac14a82e9e446b7430546951520c68b579f54acb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x20011811000080000000000000000000, 0x20832a81c2082000000000000000000000) :=
  check 9 9 15 0xf2026e5e732cc257a9502fd16453997a0bf288b3214294a04d97c24446128f46c03f9165673949c52aad07307f8db4c26636a3039a8c69ad637174a81a72b478419a7178da5411e815ac64da28c1bd4f190a3448da954ec141e64a4251145c45d165ec94468d37b946a556bf44693a1272122e1cc6b469124ea8cbf56879049e6284a4d46ad92917828d312681a6c3992f0ff2914f1769a062750311a40e228b9cd26ad2fc2752611e931dc9b3992708f3c8e69345da6bd1121225695c8d388399e440e52ad224252713fc5c3dafc8a45cbf4c8831ec0ff1b8b9cc2049e22f2740e6211b5f926731fe23472c82aa4c15ce72f84a8d2b0d15e1ee6d8c88c8b51b41fda651a567b053f6361195ac6e06016a734a94a59519071b105818528cb20e0b1b9e9b43988b5fa0611f2746c4787f8dc9546ad07156bf62e12f69c9d030fe45ce6a32fc49e5e28d7e04996546718cab61af5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x20011810000480000000000000000000, 0x20832a81c3082000000000000000000000) :=
  check 8 7 15 0x11aaf07957b2c7b917185163dd5e6983fa3546ad069c956a7e97a0d72507d359eefd34ca356820d5e7b32ca36280f32b459a67d234448fabd16a2d51a7ea8c508299bc6b44b2c65842a1c43b2cef458449fd46225a6ad2bc6c41d0615a6b0214af055a97b1b02156b1b31bdd162343dceead5188528c22325042a2c494c24298e57053ead4a908742952bd69a3c10b053f6021019abf4429fabd4484151246a8c13935c650557b2d8a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x820011810000080000000000000000000, 0x20832a81c3082400000000000000000000) :=
  check 8 8 15 0x13abd4ac34f520612abd2b526f70062c968e9b95a857e46c49aa49d568414af1b49d6a7304489d81b2c0e67b2067b9c52a935687110a831ed6a7f03d4b2952349d12595a063f454c962f1b1214a98a24d4d2c898c5e362553a256130d56876a14468f53b52a2427362ca42a6561cc254ad2151e571ae2e3dc6c2f83dc958a5688d9cc7917c8924c7b4ac357e1da4ea3c2555a469177a93a45ddb291059592b1fe2e3dc6d6aa303fa6c83298a12b4c58b9250714688d56ad449656c50ad1ac8d4d8a38b98b1b399170e2b5126c5408a9132ad14632d5af54140f73b51a661472949a2ec586852ccb519068921245d9632c2126935912a32b61a82b153aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x20011810000080000000000000000000, 0x28832a81c3082400000000000000000000) :=
  check 9 9 18 0x10a106a33dc7ba36bf7aa341da8695d469527445c8bc6d1a0718c92aa30f58bc6dda4ead488af411e855e96a568bd3148dab6061038d8954eab4af658bf2f4a1ab4850ad42a3c45b2d2625410f472a6361013d495a3c6cc645a3c46476ad51ebd2bccb0f79b9ea389962752aad6981171b8c9c50102a5971b40d5a1a6659fd2b0d21a09569ad4bd8d996ed21a12f69ad4bf8d996254459a71b43445895699cc34d2a8f56bd6626d0ad658cb8ca223bc14f4d8cbde560bd2b49ed315e6b20a2d44aab4a1699fc3f89d116bd2b60627abd2bcad0955a89d569fda73f0569fd36ef0b52755e05eb14e24795a80d3516f78d8215162750d13afd51cfcf713f0cb82a748f8c849abc3155e56a8c32d26d30ad3f54665849b2da73f86c9c2d5023f47ea1aad4ec0e7618a85027c6c2b53a9895e628ad14f1944686f7459cc1855a042522bf86b149d0954e902b52b4d62742553a40ad44e92aad7ba8c21a7d1c57a7a84c93b215687d254f512a9093aad0b54793abd7b95ed3979ec34ca346810a8b31b2c26b11629fa0d6c59789591ccb1ae2ea303f62e6351b4d5a116ad0f24a9ee69a157a5f857a64bd0a7459a6ad049a362e314951e57e06b279a7370aa9522d5aa38684351b4aa8c1eaa346abca740851a143bd0aad29c8882798d16465a6bd478991197698a24f1b18b2182b2c22f0d13305316361ec415014365e8b9326b279fa07f8ba03351327ec140d3054369ac593a8c3b50a215fabd29c0d2a340e6a22c45ccb9ac65da28c9e93d8bb2ca77e90307b4ab4c1a52aa386ab53a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x80020401810000080000000000000000000, 0x20832b81c2082000000000000000000000) :=
  check 9 8 18 0xa9868549c5fa106f52629508554ac498962ad8da8c3f4a9358ad49abc2c4bd0f24ea3cd611a5692a6b51b1c0ad3c9cd1e0f5429c4ad2554611663d0c69b2ca30a34a98ead9085ea2c4692aa3272ad1a6cb8abe424d1e7e842ac6360939de4627506cb5784eac44e8d68f2658e20c11e53cc56a6398c65a4d160b18da141069d1f562cb69823d6254a142361ab5047ac4a938893afcaf469152366b5abd420894cc4f5434e20e2935fa55465f03eac4b53f91514eb52f51e1cc21a713f952b12f45488558b1caf83831e0b197e81c48a90af55a97b1b232fd45849e32fd4984acc44a9429917afd69828636852544164e9d04e9de4627506455a6af659b44d5fa0a71c6368b3e66231ca30956393ad34544e98ef909d6588d91e6353a2e421bc7f23d420e28b0409566a23d5a2052a4289097d3a2425f0ad359c49563a8d7e11b639fa8324c56a3620a993f445ab4ae49b4d7a18e8b20c930c2484812453a56a8c28c9e69882b4d02106552329134d054eb2d5e89162242a963a0e31c03c9fe87216391ead459266583ca2c20e4ecb2655edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x2000020401810000080000000000000000000, 0x820832b81c2082000000000000000000000) :=
  check 8 7 15 0x7a81f58f191213e9eb05589525e83fad4892a5331b07f11b39ac4af8697a07d4950a24e3d9f60ab12bcbd63c1c1f30715a83886ab5f24bd072fcf2739382425ed0ce67b224a98d87f0dd2b83eb747b39a643e86e9ac779bb2139ab55e042a257a54c6c4155e5ec1c1867a24e7b3e642ad63a6c10557c364e1eb2b7b87ba0e734341ace686abc9d56a4c8d8fa49849c3423263a1c6d6215c4ea0c828909ea58c3505939f55ecb042a556a6e88acd48d568dd0994ea2418e7142ac42431b4c52a7aad41c4f64acf98387346c388aec78aab68613ab107b9c65224258cfe1a4eab5261eab521446b7421ce242ab55208d40c5441d1a3d52b291152a5272ac34485124aa7446883a3512112631ed5a4e8234ae734ab1d7ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x80000020401810000080000000000000000000, 0x20820832b81c2082000000000000000000000) :=
  check 8 8 15 0x56953350699f4f6449460539ccf69b09526cf644b4c162a326e4edd90c142b55209999aa55e93c1c7b893a9c2b54ef73989d15af715aaf498ad519353bc3e95af71624e97a56a4da60cb57c14116bd2fd1e4ea148dbd51213aad0817aa2c56abc568f544a8c2a51e32d26458bd2b5121f45195af70a332d025697a47a4cf6d39f82b5ee8da3c5aca429dee5fa1c2155abd988122f749af4a383c640fa91659623e5167b8990ad8c9ed3306ea647b57a3645a6ce61ecad0915e9522a55af7030952bd56a2c1124dc9caa112bd56abd262b489254b50953dafc5a95b1908756882c9d6a7102d66b3138902489ba8d058bde0e6eaa54614e5f2a4254f20f6954896a0b58d9267b3e4e654af41c51e44a8c3d8829f495589f2cb045a4e5224d7a4e95e2551258ab5a70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x20401810000080000000000000000000, 0x820820832b81c2082000000000000000000000) :=
  check 9 9 18 0x26d1f376ec943f51265856b4c56bdc7bcc6571904da3dba1327b5682bdbb3365c347b81c57a8b15e31d4e5ea0c4150a3d5522c46590a7f29d06d39f89521a0b182a54fed320c3f94e07d35b1d0608f5e96305099568854a9fda73f0795795a4a962ef2621cd4e0c731ac4af41bdcf6065a2e7242cfca1a6434d054c906af0d3a590a14341cfca745af5131b0932f50d57854bf42fe669b13392a0b196385aaa482854ad45ac1507197b9050c72bc7b3e87f569055ec94434e6951624142731982ac43de52a963a1a1fa1f50a54b1d7a8332e37070fd15aa95194b058bbd2b3d82b5625197e7b63c9c24b334785ebf5062247b698ad06944afca9519973f053a255a49d973105a929518fea99fc1e3222c2257e8f41ccb1257ca0e6e87c95552a303c97e58a6e4a2a4bf4fc113315fa74b11e5461baa365c9c3d8dd0ad589bb275187aaa4146a95ac652b83bde1a31c414b12fe4e638494c238ab44367e1ed8ebf2c546550ad24a7e9cccb93886cc431afc86ad4b1519e495856a1c44afccb998a92d421a7999ab5468b0e2509021fabd2c4ad9b8569ee5217b252c4fd0a344ab58ed38a834d15439b4a314249451829d1651cad0d3987b94cd328d8e710f739a84f608538a8c9528451a1c9944ab42a49aab49511995bd42a6330d38829ce24a9a41ed0653853cada6f540ad40e25f1966d198254e69b26ad328cf632c9a8da10651d361a7b23286c1c436720da85284912a63315318f51153d6333527e254ad8ab1c3d6330d439351079287d86ce422b35a18853d56a4e90713a42a0cd33ec660ab115a44831cb52688322d4e7b45507224e20699f49b2564a7b1168948af63747 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x30005810000080000000000000000000, 0x20836b81c2082000000000000000000000) :=
  check 8 6 13 0x10d8390927421a9b58c1c47ab4e72702b48fa1854b159717908222ad3cc952199a2c116ad9b8538909fd62cb408b10a949ab53b0304fe8a558680e73340e22087919ce13370a29d5683cab42b4fe9d43562a30496228bab66e0716296307083cee66cb4140e33b46a8e1a093c160e7b051415123c91aa34eabc215363889d5484850a52af62220a71242a907942a0abd0414e27d5790a529051ad7a9b83890c451710a918f5848850a53c8791450b2188a0e9b56841c9c7109d93893c96120f638c8e0e10a7123622ad2a546c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x420005810000080000000000000000000, 0x20936b81c2082000000000000000000000) :=
  check 8 9 14 0x13afd1369932c0c731a850631c733f824e5663cf5fa1fc1e4e6204738198e9b4a883089419967f212fd4e894cac4041ccab2f1152a923232bc9c8688aa0420e49909cd0d919fc254e6404ee0594a913233f895c25fa9d51b044d90d094d0d2a4eb048684e9447d0fb0d91b2cfe2420e7434a93ac106d408813f83d8ff274eb2e061c4434e27f03f9a4da4e87f49b05ee106a52447151ac4929361220854dcde22730854d91186b0606305ee0d70348418d1e22e7381c442144dc0e86c14592722a81c44c141c071929368e1231112548b05073594e9b63af41c536519160fab149820e9b3fc9c1f56283093bdd22a324e1a093c344d9ee0e7d1361166d7e88b60a84bd0fa0fd359f536993983f50662c1c1dd223f512a32641ac9ecb4e83f8993986b5ea6c1fe0e3f53a8328d8eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x10020005810000080000000000000000000, 0x24936b81c2082000000000000000000000) :=
  check 8 8 16 0x8aa4c8aa2c0aa711e55a3052a6294aa314a0e23cab4c151852ce51557ccc569235188d06b458fe51926ad1f4c51063e858c55213f98a2565ec9515146c599ca55e04297a9b608499374356c845698aa3819cc4584ab054611a39cd497bf5210a34891a39b155e08d51b04a71963bd82b181c3445cc64d66629435a6cef9082966aad12ac151a3c05943ab4a7a1860bf51e11aaf10946af485418429e42162b014d80e2ad29ce6418791a67a306029b4a8ad15e4555a7f0694a829d5b03214f22947917a8528a6e4211a890359129546b043f4f239811335289550938855294d607952bf43c8d68d9e86b90ab546c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x20005810000080000000000000000000, 0x124936b81c2082000000000000000000000) :=
  check 9 9 17 0xa140c18a9d65c0429e4e08d51b0502658a728640c7f2bd36c1049a54c64395a25502a332e6e07360997270f258abc2564240962127a1a54ad60a8e522bc5795aa30a7a181ccbda1a6d2a11241a34ad51b058f151963d440a6c20d3a12b7bd0d2740d2aa36085193d27143948142937b9fc1e64e9b9085198e0673093904fe9d5684cbdd1513b215792f0af4dab493a067bb057a095a7b045ec1c9081cd4e182713fab4bd4aa6c20e95275820e28d2549d56a8d8f09058c9d0994893ac4c724eaf3d9070915e95e54a6d32314388892458a49a024e932af2c546137330b14dc0d1511528c9c4dbbd820b19ac9c274af54b1449d6224e4aac4fe13a62a454615299579dc3064e242a962c1d970d07ab1d1e8195e22a90b1cb1162af83818e874eaa4af7e84e82562a85638e6571ea2355e7f24a8a9eaa7608589fc4dd82839cc7ea747e8896095aaf49831d5b213f40fead8a8fd0bd539ea44b0429ce6ad3c8fd03f8e2c729ab4a743d0c15b2131835bf47163a3d161624f0a7908877e9629d054a4d8a5690613ac52b6068b04ecfe461fa9d41abd9717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x20801810000080000000000000000000, 0x20836bc1c2082000000000000000000000) :=
  check 9 8 17 0x9b5ecde3725236c516216b2160891659250a78dc9c46e4ead05a9e536106b505397b314da5602c1398b50f6cb07b495970312753952588b52b53612ab12b4c165c6cfe2d462b2cad30431596608c53dc84b157c3430493a36275828309d60b4c30636305a657af64a46c57a958a0a760a0c2b52625582732bc41b2c6584957a792c42c50697ad49560b4c6085497b31224a70955e8fe53b050656841abd9632c2b64a162832b56a29d2ac169c6e1a09d42af4af021d5a8b8d841b2d5e1227921da647a9469880c3456c9422d5aa53cb05fb1702d4d73d5e94e1fac148d36628434ae3594f17458550835895a95182b5182fd095418a58b829d073d91b14fe16b0d0b591b14ad01fe36952d61ab18192b12339c84b10e617aa52d448d96c535820e46c5909631b5790910afd0a55aa1c23d175694a45c8962c852f060ab61ab1698af08947b4c7324624644a0e36c523615a8f1071b2a54a15a7329582fd0d35a91b4bcf615a5e95d1225ed3254b560c35ef11045d099b9cc24e2e9d097847a0e2f27398950c14ac2501445a6bd928850af45ab4cb628d302a57a58b4caf17a4ab0425582ad92ccc2557a093589fcaf568569e4b110617b013992f29da69560c9e1af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x34001810000080000000000000000000, 0x2083ebc1c2082000000000000000000000) :=
  check 9 8 16 0x9510997a3424ea334d2ac11f42358a5892a14f2312f36c251740d5a1c428e7a1a693d36128192782a2e950a1c9527849272bc3fa8e2aad60cdc455174690a212af658848d353a558222eaf057c26464962ecb01fc551707f589473d4ab066e810855895a4be120da95136ad6088517f15415174580e72746afca52a4c1112549626092aad518a51b5a68f00714ac24e72758899a0b2f45d5e24f17102bf08149a54a913954b14b151899a3451ac491a2eaf34d9617f272a44594449e6a28c57947274ce627107951ac55a038863588f5264d9073f897c5c40a4c0638b9274d2c9fd47271261268f32c24c7393cbd4ed30e628c39946951e4bf049cbce33993ab5830d0589e60e41d5a608c18484dab48183050ab14195a2b547079282fd4258ab4938459c55a42b042c4c10b142946a59e8bf28cb156c962a2b41758283a0c2b64e9292535a8e2ec7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x424001810000080000000000000000000, 0x2093ebc1c2082000000000000000000000) :=
  check 9 7 16 0x2928f8d8a384ac426d621a6a716251c2410a6393c5c4d9a6c760a5410b1b5889560a9411e9b28d6210a10995c6d2a73069c26568f60ad41fd6a15ec520e5191e0ff033dad4854084aafd222bca750818e83256d38dce40a738a056a52c658204ab05467f142c509109553b0636d31460958db05a6c745e7a5d1a623c4656a5f94e62a2c23d6a57b4c2056a5f98b3d8d91731e0e038a258aaf6581fcc793c5c12b2b698c793c2481848d072708363cf6373910940ea60814194f038d869a958f19609b434d6a142731429957893c1c93c6d6232ca8a4e1327f132c59ec6d198b85f96a5885a96285399031b0a558902cb818a72062bd0669c6c2bd3693c1d8e7d09b4c85781c4f33b83a5f27465625f89107b8dac424e9334d4ec14a853a644983d9343dc9abf5193253a458a08b3ec6c36a6424e9b3ec1c14ed34787b519328111e0e32783ac4938d30572aa0ca78c9624db056b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x80024001810000080000000000000000000, 0x2493ebc1c2082000000000000000000000) :=
  check 9 8 18 0x5aa543052b0308d54b1caf07939854ad42156a16a8a90a571cd827f8d95e01ad1b1b47aa4af63cf43c85ac54a51521fcba294fa85436361f41f50a7f18e52aa60e24e3fa325d07f4ac3582b1063afd5a2fd821020d6bf47a5f3f0514391e13536ab57ec77e8ad22abf10a54a8615a8531d0e6309129cda0ad2bd0e2a3f582730a56096a14a8f35a0e3646c5688a9ccd660afe068b02a4d72f2fdfa16315578ad304214f221a950a7979155fab582730c13cabe4e0569fe0e60ac4116ad41ce640982bf81a4c6087d2b56215281060cf4c6419531b40d1624e454d72302c4faa98da0d5e47b2c6384298c838d87718ebf0bab1095958164f239a345d388c20f28f58ad4be1dc7e84fa8a2a45ab5120795698c2155a459843ba441dc7931ac54a02e9c4b327079418eea5115464ba11e41a2b2786ad42551e18e71448f245ab5822b421b3b9f854d4636106a9454ad63a3446b140e2571cc9db1d7e184b12368f5a8469c58a4a97c48820751639c4cb56a248c96248856a2d1e12530ab4a92c58ea53581c5fa08b98c6d5a5702c5071b2564a45a941345d1cd6a0b539cf431c352a7e9312330d262732c55ac13f84a60e8d2c4c10a59491ead048c550d2b91e4088aab582fd02b8e65f2a94a102892955e11e4c61aad29583270234e6fd5f962608c156c0d26a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x24001810000080000000000000000000, 0x82493ebc1c2082000000000000000000000) :=
  check 8 9 14 0x9b5a97f0320e41cbf8195e9915ecb0bf8198a0792f9c51aa34f47b95e0c258a9546ad051afcaf46a7a2bc224fecb14aa329d5a314464fab13dcbf08d5fa8e071b146136a14955a1326d11b49c50bdcf6ad848a3252132ad84a0ef79586297e5a92a182a72fcdb4d17e5881ed625aca60e4c9f441c48a8d7e8d0c14d8a9518935f9eead819cc28e2a162cb28c28d1b099a8a303052b3f51c550742656464bf2545fb14182837b97e6d0b52a60e659f42d60e2fd4665a360681038933070bf4ab0416ac12b69a2a5331b4d83060e9b0ad58b2c2d532569822b4b1305971b3f854a64932b41526b40b2cc12c55e0f3290e25692a7b1228905fa564e5ab05461462fcb13cc9c2c4f3030ad3f962cb05fc0d2a5a83fa54b551b067612727126af16a990549ac3e95d5ecb0934a8af08d62ad4e22bcbf2552258a8cbf0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x420001810000080000000000000000000, 0x2087ebc1c2082000000000000000000000) :=
  check 9 9 16 0xc110b0729418319042a54fb075898a232c123c86c1d6a4f2060854a98d626281c4c58d96c164aa38b0440d827707d86c1d6a2741f56a1238cc1d3a55083cee1a7110d88b155e7b02c91319089a19fcfd4e8274816091f195a98aa711131a0629c9d16a5393ac54fc222c55a94f033d820d5ec5274a7026b1b42a3cc646e067eaf5120c75e984236895ea1442a0c232858dc0d4a8b14a0e6bd388fe2fd0a4788c893a1a9539ac44eabc225224287157af60e17e0859f9c57b19285fa13d848a786c9c7f0775091ea53f44aa74214898c82151f19434e24a838a3c48c38cbe4e953995ebd60a4c8c9011061ee42809222457e1ec9160a253a1ec4853a80a24b15280b30d3da0c1073da0e1a715a88693a7b10b070733f81e5125993b044053b8690107b2c912c13188938afd2a090caca54f4ba7ec6c1015a9ed2a4482233f3dafd0748c34224a249e021123bce444afc7348a758aa312f888c57e8950a68c81632f3ec3622b50c723e227eaf4f60fd4e842c44fd47af5123142c50653c654a25447c044082ba457a7e897af4a744a031912b9c881ced2f49a024ac20d4e0f72751cec23cb244cbd3a04147cbc95405115a84893a4f52a449272f5ec3582d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x20001810000080000000000000000000, 0x2487ebc1c2082000000000000000000000) :=
  check 8 9 15 0x1cc854ecbe12c521218f01053b1caaad3d92a0d348a151221447a4cad10a22c8556a32d3528225061128391c8415a4f2f4254d27ba6881d34bd2b54b3502b547479a8a391a0e73628a511e23c53a951b56a03353141128538844a951b80842cdc52a3c735691b62af4146a51471b56a028cb1dfa17e609541cda62329798e7b38839ccc9931d4e24c40c73389ec40d8e89112112499ece21167b31c89539566aad031e06399ec2355ac12aaf4305265182b4fe9308d51afe6a950419f4a98c818d1e6d11e7b698ad40414e712b662a99a851aa41ec8f419f49558ad456824637390bf4a92415aa3a39ccf620651448979ec9183b161b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x200801810000080000000000000000000, 0x20a32a81c2082000000000000000000000) :=
  check 9 8 15 0x2cc46d6a9932c4e87b86862c35968dc843d5161cc9d1671b56bdc7a90d1093da755a166f521a9d29596b10c53986e98327868136b34a9530d9d84a96b0d0c1868c15a9ba57588539cc39a36bd0ad8dc7429e4e8da770d7bc44236f54344351b9ad2d0e3148dbd50104ccee36305970d4452a2b45a95ac515a0c19d996b30934eab52a2b58b0d9087aad41ed7a5ac443993a27526ad304b37bb84568435825696d6620429dee5b6987b92969936990e64e873275a64dab48692b2d82c61a5b0815a9ea1cd7a6b599064a536c12982c4f3110a74a97ac114e1bab32f62229c7d24c53bdd5a12a92c35827316621ab3609628110d5689960a74f613b86b04ad49c43492ad4f53c8bd16a4dd7ac14a9cc2550a14a871cd7a588a9569fc17ac15388349cf72f56a17a6b49c6096a93a9c8e9eaf7398a51257a9015a880bdd7a852b4feb3043932735382431d4cc04f53f8570569a5367f9b90d05a98e1ab193b4e361eac10a54395a4a8952949d2b5632514a2950d5989d568254ff0d252f5589f4868955989d56a659723 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x204001818000080000000000000000000, 0x20a3aa81c2082000000000000000000000) :=
  check 7 7 15 0x7cc750a5292a38ac41bb1738afc4754e414793852a428a73854ac13f44286ea54856083c818d532542c1cfd3057e9b2b41270501e5371d9289553a958256b4c23af7304ad9d86b0bf2b50a529864a848c10892da4c5691a17e8d3f4f2849ac0185068d254be1e54b3735c6e2ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x204001810000080010000000000000000, 0x20a3aa81ca082000000000000000000000) :=
  check 8 7 18 0xf67f4cc1483aa432e327e8dd136910f67310d3760a1f309389c2a34a90ac1069a641ce3641dee65a44fa264a13f40264f34d2699727829ee519fb1b42870b0497196d310d6090a0fa971ec7f6591b11b829c27b7bc9c2661a6e9c2a34aacc47566628b30f6698da8ec6d328388bc6417506f70d611b82a2d4e71053b4cba956086095c458c135974610d6106809663a86acc8d01fe2f432e91a9551ad48e8a907d3da54b5166858384161ab551843909829f28ba54b56083e4de7106f29cfe42a547d65ac45487312242536185171b4288da2cb34c81bd369513626d2a6eacd822a4436124ca546b22c0798ba1307359168da3546bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x204001810000080000000000000000000, 0x20a3aa81ca082000010000000000000000) :=
  check 9 8 18 0x2c42c4a90fab583a6cd31a62d51683859a1d052fd369918a2d5165f966a303f4f2a51f56654895091c94fe7d58b2c6994612ab32a44aac4c16593619651b1482b05170d16a034d6b3f41d0f59146bf2c4f78e8d30b16596a51a9489272116cb34cda196699b63a22e1ac182894c742cd6af7254b1069a956a58966116a76593509b37907272871d12b0d60c168e018a914c9ae7ea334c8a9a6b529c05fa8ed71934e7ea7869cfe3a83c9430566234549f536a191865a9c952c4bf1156288aad435afd1a2fcc17ea8c3f84f6597e11a6b51c8c4d58258860acca348865c9cc55385464b3f8ec162f1b142116f7998379a6f70853057e9b93841d0e7b97f558d91b2363da8c8ea36f7708a30e15a9631b162dd02d537194966e2c42668686a549ca4ab58db060a2cc45ad47ca542ce0e459828d825d16ad3051b70bdc0b53dca60e60a364ddf2b10b52c40fea1379a6b33d834e36b329c06d9394e4ad363686ad58305a384255a93084ca60e2a64a7ca8cc124a3dd46084ab5265498aa39ba0e16aa326484907589a6285eead94a1b2b12551853bdcb1568a31eec52ce0e609ec828b534d662a42357f092b454a02b551851cdd1d41c9a95269ab64a2540ff059383fa163a4955ab350c6c305ba1e55a252b108554afe0e41df205783982bf2c4ad50a6e460f2a307917d470702b6466b2f895608284ff2359c6c14f055a95a1bafd3046088ac6cdd35926ad5fa2e2e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x2000208001810000080000000000000000000, 0x20a7aa81c2082000000000000000000000) :=
  check 7 8 13 0x29c29c89112d32ce02c146c88860ad50228c16b01839827b5153a314132835a85296a7f59c063607d42c04849096994ead0a769946a563c74212c1958508a15397ec128d1b222b58cc1429d5a18a6b21217f0951a742fcfa42546c7838b328c29caa46a0412b0951a7425446a654653b1d82dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x208001810000080000000000000000000, 0x20020a7aa81c2082000000000000000000000) :=
  check 9 8 16 0x17ac76094d0702b4c24c926421fc39a5cbf8e9051195046b2494ab58da8cd307d5e9ba4744a97ac14444eab61224ec153809d24ad499224968309560818e1a495a98a56a5d461070d31c4063e25409d80a0c92b53b94244b0431e3e50ab5a67b06ec757e2f4202bd315131d4a42956b058d90d14e0c552a0e37192fc0c551a963246d12570975e94e5f9ce2214f1909746ce29bc44237313984d622733161a8f90d34d4f1d3755a8b03f906b52b46612a37582930869296094d07498869c438acc7ca8e57331664760e3744a9bac123a86c1e570946c2b5822144bab482a5656305a612a811024ac34ad46d6641ad4b608963863c057a4ec7451982dd10d374c58388eca458a750d31d5a11956c74274ad2ac34dd095286570560c241129d6097a204d31cd6699059c163280907202954644152ac5222b38682c546551fcd33150210162a8c31547054ead4f62644cc44f90fa4183d9f44661ac588ad438499448fa0d325e327d1014ca2622bd2222f438b858a1194ace27346e3a18b210f64b98b11869baad45d1c15b3141e3a8291b062cc54ead41cc12aa34e6280ad43e849a560e62851a54c55fa6f1118a1f52b5ac161a434254dd5f96aa30a76e85aa8c2c5467116a8d12b5ab4e1ac105aa8e3a2d61b074084dd5a60be41325aa8e5618a5aa8c2556a53b061b0510d5f82657e53a263646c29e6258c355a1065fa8cd30875a94ead6087d18a107015aa8e0f1d4e8bf1ba86c1ca721a0a535c1c7b37886a54bd3754ec121a1ba82b041c506bf4ca8c4165686b4d8f3b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x200001810000080000000000000000000, 0x20afaa81c2082000000000000000000000) :=
  check 7 9 13 0xa30a756853519362fcad8bcdc7e843c750548d25122549171765845d66fd11790a0a1fca3598539fca358b2e6e810b13d9212428b2c55a14b250d68b51a740f3075e97e0bd5fc1c839ec5ea1414e7921642ad4d85351b1c1295ec561a052cd57b0108b56856a0f1d4291f5289ac340e2855ec042763e86ab68e16641d5b490c7529662f51283c062f4b4383051b0d2cc8b886a2d3aad51a0ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x801830000080000000000000000000, 0x22a32a81c2082000000000000000000000) :=
  check 9 8 16 0x86ab4b3048e1a55569e44e9238687a9f5669511d3b6121833b86ac43b56218d120c6ad60848bd47aa5410efda0ab448842ac495849faed5981bd5ac12243f68215b0d3f64ab39d83b52254c350191c6c11ef528666428830299762ef9035cccfa41a95520af1710d308853c90f3324d5a8b1161237a9f5666087925449e467b5690d2120f2fd3d50a3b416d223e9eb0d4aacd02202359faa9076c8d33908957084ab84c1849faad4ea5c11f014464222c45a3c77868f56088dc244592e25e223d58218e430d12e22ca590b1b7e9ea04d9f6461858255182f58693a7909d22ec125e1a95568ad018d2a857682b4f3177ea22808569fc2b5fa7a9e4af1b0f21e4f55681f4f2410fead4ac344881fdfb190b2f54284bbb41e4b648dea3fc352a81598950858e85092a8505698d0a3facc4a859c650a8176c243e5360ee3e9153a0b33f982455682e8b69122e3b4f660a747f4ac3562d3076c944093ac5869f23f44b91748d22f52a47ea748d8977e9eaa521a7ea1220c3e5fb338b831c34f991b142470d4e9015282a4f98bccc46e0286c8d8b213584d88bb0491c855b0d3f44887b48c76a5d3a0ed90c34f956c944884dc9c894692ef5080bd4fd2b93aa53c81f29b86c942365f91886a2f337cbd41532586a747aa9562af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x40801a10000080000000000000000000, 0x22a32a81e2082000000000000000000000) :=
  check 8 7 13 0x14a8b0f552b0414b194784e9ed12bd07b8d92eb30ad7682b51743089599071b8b846cf6af29c45d0a2154ab324a183292371152ab67a1f34b0ad959ea730718ea220e6b33e926850892b57a3d4a5608dc10ab32b47b8fa5e5e7905ea94113173cacc2962ec18d86096c60a2cb3052a6c52a257a14b17608185375359c6cfe4ba1c4741826186c467608fa1c4519434216971f3d897be49d847c454aad458f90892957b1930656f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x10000801a10000080000000000000000000, 0x22e32a81e2082000000000000000000000) :=
  check 8 8 12 0x2570923a21d8a0b33ead6031b03ec250a60896c04137257ccbcf75e84bc94b50853d96a4b9e45ebdd5a17a5395b091f3211098da1c2b4f6f7629cc2a5f249422d524ad7af997909202b52b4f24250e17a15a8b62cbc428a55e85696d6a0a55ea448b2a4b562cedee8f04dc965e7b8b103ccbcf753954162908ee772556846d4e8f03d9172f3dcbaad62826cf31b08da3439accf2ad1ee08b23c827956b056b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x801a10000080000000000000000000, 0x122e32a81e2082000000000000000000000) :=
  check 9 9 17 0x4ace325095629360875a97a53cc4368895e94e54bb6361eb290f52d4c2538599562e790f52d65ef71664b88dbb4a739a540979dbde5e2ce3609d3d9134d7682d4a2790a231c6e47210599fc972288d9fc76a2e9d4aac55a13a56ccc21d3aa71024392790ad47a818e369521d4e262955aa4b2d13304aa6e4a2554f3b9385ea6ca725646f904a95b3314d2f058c66725b9d856cbd1610ea709d41912bd1623cab40f2839e95ab5073598894189681e56a4959cf48998a56371760c348c8fa4a93d11738bb56a1da7b5e8bd03d4c695a9bb42567b1759836ad4f912212a7b8daf51e01cd1e7176ad4bd1315e9ec97a5c10a7b12abd2d4f5978bd2d4f514e958dacd3246c14b7bcbca17689524f2f1fe36731428f062a2e5e314952561ea3ebb4c57b9272f39a5c4d8399ec9b76a2e254214c6b116a42cbc2c50a1fd2b178dacd5a09782c9fe36734aaf42d5161c4ad04185a9fce6419e95a958dc3412b53bd5174a806f399664a8b91786a557af960c244b85e9ed3a5985ebe51e085598215673b5a82f4b3429fd0f3d4844a8955e98a54843cf43d67a955a82f4f74b12a2556a57966539ea732a40f67f1cd2a43a14598870e6b35a8955ea6d33230475664aad67a167250959ead4c54c913178d8438734aa9c0a153a5636f5046d0a879281cd2b1b4caf44b64a10e7110ea710d3ca6c12796a4b313d4e642a5636b501cd671b4a8276432513a11b3d86c6d6a2142d83fc9636955ec5c3dc23cde8ba548d86be58301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x801810000080000000000000000000, 0x22a32a83e2082000000000000000000000) :=
  check 9 9 15 0x1372715af739c448113623ab540c040f656cbc5e8539ed2a5696a1edf2c10399ed827f9381e4f52d4d69912f0ad9296a4accd275eb052e125a59ac15b25a5a427b57c3420c16b1141b06a6568215da7b2d45a842bd4bd80c8cb628415d22bd017a9593c4492409ec768ed8b8877e9ee1bd1710efd48c3c90e21dfa7baf4ae0e27b1f5170e12a9174aaf61aad02464b178684dad4f50815abdcb107aa44562f5369593821a553c962ad10d444f240ad4c2c11014257a769091faed45cda418871093dbd48bbb450bf502853f8ad02257a614c9fa102b56084c986426b056c961a21a44af426d5a7d15a7aa642f5824cad64e2642657a2bc3481309e414a5a98d062d41ecbd93c048191bdd5e2b50d0f750bb42d62226d2a6f1116085ab063242860a9dea8314210abd29cde084b064e6f12aa710d76bdcf72f07ecf47eab64a5081ea853e9e4de0bd60905062142660253ad49105056ac12da543f54ef50877eab4c71712a2f4991322f4a760a54ad1225f22f258681eaa760a548523a22e9521d824cad424ac14a8b520d324950abd80c8ce71b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x8001a10000080200000000000000000, 0x22a3aa81c2082000000000000000000000) :=
  check 8 7 12 0x3e61aa321a2951e4cc447c82963b3b0a931c451ea714614aa34794e0f65290a4f27652aa622b531c8288687c94b33479f41231947a1ac5052cce3210b3563a1a89888869012447147b142029d8f848c44ed8c8c586a25fabd0368e33f9480739097e5e7b0fd629267aa5e1214e62cbc152b53165f21098bd65e3d8715ebb61a4c4314b58688563cec2941854f3b63c7c434ae1e46d47852a3d4e388429c4a763cce22ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x8001a10000080000000000000000000, 0x22a3aa81c2082000200000000000000000) :=
  check 9 9 16 0x47429e3ac14e831d2a5eb044c84ab1c8fa7582a7041c0582b582a222f453ab4b50955e95a20a952754e254835aa5ec10c12b51a62823488c9d0656b056aa38685ec442f60209d44a4ebd11260ab4449f2609ea6186ccc21b114788f2730d08f82a948093d86a758208f98b1c23cda3c8ff0d56a9c8683167a8f889ea23c1667b0d25498bd58225e4451e3fc355ab52dcec14f0939821a9559962ed2645991e448b52ccf22c4b3264b538cbd4623411a7198a9cb10b3948b31c416b312f967290b32daf4b197bb412b295992e09576ca4bd9184acc4b30951c4e6990c2bd3865f095685a88ccbdc2ad0852555abd132f502f612ad2a9ea11e49ab54e11e9d9441451f2f5a81270997a55f30d040bd418f1f9ea5612204389097aa328f0206133da1a556a25e7306f9ca243fa940e72325f099e92686a5421a794793a40ad54f056085292ea328423c4d583092663a76ab40e2829bc10a8938bb632868a0c75052458abd042c64e64094621215a4b8c9ce5e86acc62882c744088960852ca4c31997a1aa77ecac0ad62c46625242f6122cd292742b5dac77ed2e3216ac1030ad424e525ebb4bead007d30c74be8f569eb3b8685ac1417b014c96b1108caf4ad3d6a67cc2402c5db0d2f9432f56884c65011f24bd6b0d60d2c1115aa3c9d80911222ad13a2755a7ab061b3b938608c14ec150944480b1c10a81598154852950650c740d2775aa13056095a0c18c98b0542463856ad5827ec365f4b11118e995e94a5895a0f5405828894cad5acee3e20311314b11015e9eac104acd4bd84ab45983d52ab32d546166f510559ad58280a04304998f8b58095a9d095829da22422583014657a12b0956b1e467b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x200008001810020080000000000000000000, 0x22a3aa83c2082000000000000000000000) :=
  check 8 9 16 0x42c7410d9aaf4858ea6505080c150d60a9c86a0a49e02b520e869074a94eed0fd10b333d4fa0e6fd414f54c8a553839a145190a7b29c8cc34fd41dda1c3010fb1941cf520e538f7272156a8317a4281cd7a7b3e84893ca30e1279ed32bf1c22f57e41842af421507333e849d2b0d21a5faf4f51eae14ca0a233054341330170a22610fe20a88a54b621b193d5072707b1fcbd82a3a855a870cf4215071908541bd495c1c16a838cc35db4709919853b0485278255db533986095b0d183190ed82b84244895e94a56bf4d6244225325690170abcf60715a8cc25522429cc1c2495a861769ecb610b113b50514b1904fa58609850e15b353990afd0c12794612a992b4c128c51ad4d615a993b4e6e19bcbc2d5ea5e84c97c8e83da664e1fd0ab5484a5092bd809da3040f2813d97ab505e9f632272957abb60b23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x8001810020080000000000000000000, 0x2022a3aa83c2082000000000000000000000) :=
  check 9 8 17 0x5eca43c89ac251994b0507232119488bd5692a710c141d2a232bd569fce604a9cd82519fd026b056bb4dd988c182a22424a78c8f51eb0746511416524042fa3af5182dd1da5aa0a6e86ec1583191da29d6a28dba3b4dd399c412aed83884b74f56096a7f409ec12b055194356857a4c911260e25b48cbdfa1fc1fd2b391860e02b5f33538cbd07056ac66a212f960a0e978ad8c924fd8682f50b1d1ba1ecbe508fd1234a9bac15384852aa31221f542fd76c147a83d687234ac1c1c2991c25eab68602864695a1b74ad091a54c6bd6091d7e856b8519122c11058c94220b1997bf66e09512add414e3430a1bb52a2555a06d6e97b43609fc4ab84fd94c24465da0918ccbc993f4be1054acd4fd7cc34e612aa3085254e65ab04fd0a14292a5a96c99085254b52d86eb064620a953757e7b095869fa5a83e851bb52a7e9ccb5948a32d4974c84bb744a84aa8c50bf44ab05bb0929c41d0a41d46ed14e4292eb5829c43b61a8390d5a80f7434ac1c5a92ac13f6521fa8525425582a708583946ed07125582b5829fc060c267a76c152a7a8c11da953d56a7eb85032b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x8001810000080000000000000000000, 0x22a3aa83c20a2000000000000000000000) :=
  check 8 8 14 0xbf7aa14c10e64790aad101918e183b14224d64051ea515a0d656abd4a05115ae1415123dafca542841a95528b080c8d0762835a755e035a35fa82a24f50737aa1a9560844a2c15d8a4e9ac2f90d4a9ea4358a7b5fa644495a4a8ad256461eaa92247b0e2b141bb425686a3c86a0d8215b110b72b0b6204839ea832b4f70d9383db144ac148e87b629da1ed5b2103852a3896e0b2b428a502fa155a38c8c14b1988a0e86a0d52b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x1830000080000000000000000000, 0x22abaa81c2082000000000000000000000) :=
  check 9 8 15 0x15a59c6d050a92ce769722a5289d82abc45e1a2254a429014e84681fe4a85296368695c9d56a8c146c5548a9244b157be411741a4f3351825705a9a46b3093d4d6620c4290e1c5064f8ba8e3615a990930e197ccd5a0f2ad1fc1c26b489f5669746c264f245d09608996291a1174991a610c30956a8c28e5659862c5cf999abc48e4e4244562f1b09321d5a7c91b335195e1a09542ac48d86f4aacc21a7f12ae159a5c165663884cb847f13293b052a46a8c998b14d8e27e88348d5228c8346822e910f991aa6666b4158aaf40bd446e4648d2612624dc30d4b9170714291210ae11c47f4ac6c2330938838a548d708f30d04a9a5c29d518931264c6470d0919f61b1b08da04e210f0d5690521aad4ea8d6243486a0c1bc7612b2b20afd10525696e13ed4d2310970870a547d3f5029707140820c7f2b902e14a83852b1b12b0d56a8d6641426c7a9f5221f5621ea8d70c348b88310558a6c8d3f4b33ea042661a7e90d1273eac4e182a755eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x1810000080000000000000000000, 0x22abaa81e2082000000000000000000000) :=
  check 9 10 18 0x4ec3411aaf4188ba4a855fc0445d3a4294a86a24528711418b8a5d24c254a164aad054ad4665f82fc9563c9486ad60a23c3160a70c343864ac79d82966605aa3d073b35aa41c295c753d42c162e10a2bd23430b55690608d27a0cad314d6a902c4f6b54264f0d91bd43f894a550d5695e5483892aad224a9a5899070abc9f0d09d57952c741870a548683fcaca970ab41531986a0e8e2a42b485389124ab1e462d486854a14b5455ea8307f46a241fe568a90570a544352a1ae4a12b512a646ad8bbb415aa32be52253258681acfe51d2c2262a57af505092ab4fe22e892b546a58d818258c3677270589fc39a55019381ad02869f4ad57a6c4cd0a9384dabc3fa4e859296a1fc939c2a34a8734543f83f4fa4cabd333984b9f4a340c940b5409c27f51a66959492724ef986cac2767f939c21631d48c48d5a8496ac145c264b58292791a2ea32b8c11bc4a84352a553da2ab504aa46462447b82a1426e0a0fa7b5a982af1051c2994a82560a919fce15aa8d0216a832fd1702147d254de7f2fc1fcf670d1d1782c95231020709be0b2b4aa0241a84e71b7a84a61281434103254155e9b02da050d4b845d2b093f456873071849fc1cce20b6731ad02e14aca44552b0d51cac17aad4c4fe4c54686838942136af3ea050d11743a1a51ab47e8fd489c24155ebd9280e6b13fa14af28c216328ba1ab50853faf506262a32a610a7d95a461cc0452d9cd22852b4a38b841883428e75348c5890209a73508b1568e251c5e867f01fcdf5395a1a9b07148845cb238ab47b3f87320c39907470c61067f39c5d46e14ac6ddab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x201a004000c0000000000000000000, 0x20830a81d2082000000000000000000000) :=
  check 7 8 12 0xf33d77cc4b18bc3458a83051f70103b975f22ce0a5f8f944807ba99dc719380f68920c8727216370580a6425a9549844a1c244e616b3d989624b4f6957780489dcf72d4ac5c598127173b9ed2b0d7c845d270d0b520890d1e367dc042d45ac6e0286acc2441be370d4ae2e23649d14911bdf61dc7b20c1ece22c9cd6a95041bec0d3178dc364e4288d91b7dc9d2380a260ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x4000201a00400080000000000000000000, 0x20830a81d2082040000000000000000000) :=
  check 9 9 19 0x185ee7d2fc47d063f92eb127a49d234d89da47255fa442d536136613e8f23ed1249077cf4fa23e7d05fd4e4a7da453673023f3d3c91f7b9627d2fcc6599360faf709b24e0a5fc9d1f09b9989b49c8c9249d2347ce603eafcc6498e7273ed2b13343a0a47d7f23099a0e7b171f88f9f47b9dc47dbabf26c5f936449f649136733d82c5de5fad40bf809267efb1117dbb48889fbec255628092788ad44e4e2ed2488792c1449421ad60b3b1da4951d3fc8c15dde7d82ccfe2b907059f820e1333111938ef4483ecf4894195cf3178da143be363ec308713fc6d2a1e5620f73b0b18b9eefb1f60973dc95ee3ed62ef888445ef55266213318b96208b429c47bc96227976ab44946ead4fb247053e45a8fb568ef43842acc9320d63171f842becb515a1de794296a48c99906ef3ed2a2cc8306f1cd6a9558c5c10a4ad4cde09b254df53405115a9f65444a889268f26f4462e91c16360b18fa1424e42c5cde1e56a48c21a44b1214820de913ba5444636095929fe469b02c4f777a1622ad0445f705448499e47f4a9248d88fc5d23126fb2083cc5d2356882a4c2d6231b0959296b234d9ccf6c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x200000201a00400080000000000000000000, 0x60830a81d2082040000000000000000000) :=
  check 9 8 16 0xff153d9820f2ef42a2410ab5455230794cbb4e69503bd1315214f205d7796cb31519ec44eda0a4609a77d043052a8d1de27aef8892a2629576a467939ab40872c49542d1e2a0ef0ef4295e7a891de25a710f2ef39ab62224a9892a85020caf258ba64909624a84c9cc2164a57254f2ad76bec10a9b8e9ca0efa091a8501367b24984fab59e88ead48516b3f06f9996ae55fc0410995935824282eb040c6b558851e424b4c830c25824912260bed2a20c37a441da571fd36990ed0d2b5b085760a142b85282ba6c7ba3a2e872ce823b5220791b4af271228501dcf2632566f21906389cd327d0c20c2b51fd824281c4fe0ff2130a6491010f09308be8e0ee424c29696a428b347218993fb04e69592857a24913ec0ff23929f6378fba48419f4fb7289109524a4a771f6893189b061889f412536c9e8efb026cfa870828e96cc2b509b92a2213d93d1df617e711f56a579fa144a84d9855e1367d22443acc63428348fb39214fe10a832cc9b0b326ea7270de428af2151210a835f81d9bd37472b8430b54a895429dc2346faaa6ce69925a9089508541a6424495216a66f92826c9592a5b477d810ab33b98c234953090b3f5ab060305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x201a00400080000000000000000000, 0x2060830a81d2082040000000000000000000) :=
  check 8 8 17 0x3c96b113e41368797c1482b044960a84905426220b54cc243ee5f0560b74028904f28507b9dcbf429c64a1f226e225a80ae797cc5c3dd37113ec9458848e13257c831ac60a9501373120cbe120b17bcae0add4c89e805b49a8e41379327992a54598b54b4dd4ac2408537be65609346a6c9913284a541269b97bedbb0544582076d0e5f1f0ef97a472500f27b92d1c4aa4e2e09b90904991520f2ed2a925429c43a9262bbbc9083064a4995e5f1788bec22cba4ac8d6084c8f48d12345cbe0fb2f7783e9164ccbc4cc8e4a798883de5e1ca972683aa5c8b2f9e44bcf2dd76c255a048c957e710797c9ee136f7828872220e26d2360a9b20dba25ef9092984b197c2430a4258c152a990918293d04324cf32512d8ba4b091f626450cc238c8d2f92c152a4844c8979252b093dc09991d0e5693846a6c84a565f056eb065273 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0xc01a00400080000000000000000000, 0x20832a81d2082000000000000000000000) :=
  check 9 9 18 0x12e7d23e127e8b72b05b449197e95a11554c661b1b24e3e87e9c53a16673274892368f4892e569ec3d91e5495a2364ccc64e43511222ad4bbec1c55a8d85714a44a2f1b4189d1fa892b4f645c44842a26122261b1b1caad0e621a4942822f1b4495a6e92e852d613119e8fb14b1b0e69907d9583ee4e938ca3c16c934287da4d1e1268f46c9d3da244a51ba088da148f25c4bbec6e96c264e6479ee22ad979e40b34ca0e361661cc9d8b9ec0f6892ce2f1b26cfe7d844bed2e87086a74f21e41ecf31b478734c859c942ce12ad0797c8fd4255a73434c24548abecad46c2632d8d8f28abf41e55a5a91f0d3880b38bc94e6fd21a296368f48a542951e0f6892b5fa1fa918482a55a3ed232f86815b2747d0c2b68a488fa9b25a9281d4e6970a947a965efb88bdc2cd2a10ab31ed5a07d2b9b5f616646c8d9e4fa4aa141f4953f82f98d0a0be4b8f6853cab61a21a4ac6d3ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x10801a00400080000000000000000000, 0x20836a81d2082000000000000000000000) :=
  check 8 8 14 0x3142a58a9922ac1097bec9b42871315fa092cbe120f66f3ee2e956087d04ac5ce2fd12f3e92a4bdf644536991664d8fb26d2ac19b838a54c5049612919852a62a6422a84c952ac1949cc1ee96a6e7624f3b8b9f60899d8854dccd0912f9d8224ff4b3dc5dfa0e215536910e28d11741829acc9b38a1491891a2e6f39a55830d02c4e32510ec50914a98afd096c952a80b062e24410a6f38c5c1c5664b52ac186a744253607b4ac55090798ab05119389524a60c25119582566260c941c501429520e637a5583150879bc45f624e06f7ba6e1b253f42642a48592a1a9b7b90f119d830486499ec4ca240f27d16e128acac256952164a12ac186a22fb26c3064a24a91136c186a3a0a92167725434c588bde5e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x10000801a00400080000000000000000000, 0x20936a81d2082000000000000000000000) :=
  check 9 8 17 0x23c12e7d3991f2b062a14574491e56c6c46d121128562bf424f253da370d0934bbec2d42cd6a8ba161a237178a894cac8f11e1cc8f95bec8bc6e1221a892cc86a36570993e9ba10b5351d5a731260b51bcecb68f8185ac3446d0a46d663888ac24fb07d42d1c99569cc8f1f6571120fb27479f69304495b098d8850e2ad2ccf71f979e40b68f8184ee2e578d8fb1f6734b8113173684dc05331b1378185b2124047d9da6e3657166733fa1c234932cd5a07b10a48b064b3b01ee4b039d8608ad96a5ca997bee1a2b50d0f620341048ca4f697c96469b092b055a13207b628ed5a60a5c9b97bece6062a26826f2d4398990ad3c9233b9384cd6c568993c8a5225233b819ec1bd52428549826f1227b9387b132304a52164a5acee069b06096e4aa3892b04a59b88509354a9473092ab4e6c197bed1ef7040e4a710f73fab422a42c255a8cc6cae06095d5a6ecec9b042c6cf26ec5c2333b818429ee36fb07d42ad61ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x801a00400080000000000000000000, 0x120936a81d2082000000000000000000000) :=
  check 8 8 16 0x1ec0955998652ad05684b95a548739b04085a098239420cf285304af3d4486096cb30234b59acf4fe734a8996284aacc8909e9bd663dac44d68246b055b1b18204b4ca0c2d9fe362741cd1a4544e8e6c15ac6d2b0109556820d2a7360814a79938b15688dac442ab48960c55012b858c5526fb112225063d85896d664cd1d3c80de853c87dd441fce6b34a9c44283d9bcf2b156810ab129cec4bcbafb044a1cb13fa4e7b09d288f2095999747f2c43f9e4de214588f27f91843a24ad2c4998154de9d41a566b1b60c341ed12166711152161a8907b3891b1ec7f59a5e06f39a3582ad3c8224ae830a5598e5314a5275127f4383bccc80a2a6094a599fc1fc9338a021fd830d0933881fe3677608f659871236b30c2424de3fb055a730773996642a752afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x80000008001a00400080800000000000000000, 0x2083aa81d2082000000000000000000000) :=
  check 9 9 14 0x9106d3895a44becdd093cfca5928289bca560b851d11d958913064a12319375da07992be4ad2321824a91a7395892b04897d9bc8cbb5c3090a910a9b0754d8f2919284893a0f2934a90a6f6086ebec49cf66ec847ca45db0d044a76322747d9e418e7d9292a993748990895c844ca4a6f3ec1f44dbe4dd92a4c4652b9f89b265baed38852c652509d3dbec1f7194364b2709d378a59f7256e9cc3ec9b92a152221afb10d4ecac4293b1921a891224e9253884dbedba5104a9132b1ec3751a9b37886a344da1495275f69329583050ad928628733155a8c8569e4c12d4919dc950d3d84de7a7d31452ab41c66615242ccd123dc340a992a966719458999c4085449c6670d03ea64911268510ea93683e9b54a0c545a64910dea9215f210aad60c95361372524aad0e27b0f24dd0a54a2417d120de7d5495aa5112428751cc8556b05f711 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x8001a00400080800000000000000000, 0x80002083aa81d2082000000000000000000000) :=
  check 9 9 19 0x1051058496ac103b632857e810a893892d80cfc485133788888b04e61cc70bf5050fd82b04998631ce6f1149bec256522b63a04ca460286c4420a6f849054c84a9dd6ac1939ec3d882c65125281ce56e156844aa485052c744066a7b9fc0c0e2c52151210b3752cce226ea2c03b4e2809b67e52bee327c818a4a9cc8595a4ef9848274f74b0499b5019fbec49a42425217c89152cae0a0854494ae15681c4e195c742167e105448f67176a3b197e9251252663b0104a9ce12476060529bd272b4d82b633257db847d892d6c1bcb58ca4a9b049c9632fb93810a939296a7110949a5657056081f56a4898f014945286d3e64a3e442a260223b0181a2c7c8299b4751014dcda24af93895c6f0714295293998b524f014de069b0a952982202892024fca592a144954aa999880c6606fb88d1c9b863854a94939bc8606122809f61a0a54a9372509d8ec041373337c35827e83f6031d7085f9ec214fa9321a12a0d25b4e93648c9c8537a0609b38a149d49be41c50a17f2748b7490a941370386a027d8274e24acac7b4f448a6e4a09520c941064afb4994ac13f60a1253c880a24c5489bc38ad4112529bd528b1120b68708b2d8c15ac04da2943e4c180a4b27125315f2bf37a6c928569372515ac1294898188954bec215f6fd04dad49104f4d9b64a2fc4dad489306020ad94bec4fd220f9489f67a1f4a50de914d83ecf2752955b251160a236c952244838a656b01819ee233b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x8001a08400080000000000000000000, 0x2083aa81d2082000800000000000000000) :=
  check 9 9 16 0x2fc7d816e6e809045f45a241128b3ee7e25f257c94a24ac50e2894041464a11d36c96032311d2d91af9294c29b075246bf46522062cecbf1f43445c04fb4486287f5282167e819152325048ce7253b4bf489c5367b0bf4a870c7d11404fb4484458a8092a9b21a8c8e129622894289d1c2850bf4a9ec7091976a2486be4e2fd082a223d3d8dd958c511f82a228b048c164a24705117118f9ed7e105958ed7d86f3d8fb0244e323829ed7f253e8429ed2a18af91161167162a03114492510992c8c8f9ba1ba53038986767b12a62bf49647c488489f4dd07f3e9c4da1c48ec04c32591c1417f23829faed081a44f67c8da1b51210392914552141c4f6bf80829944404fe429ec48e027362c4536991013d9017d91970825f2b3787b849f64126447d2584b852a08095cc26d24a4c871224da872220893090b23299fc222114a3252462665f05488fb2650a3751a0c24525e5b2352a7310a224c24c9f68887f06d88a4410526c8e02991c4a27b4db043d842bec264fe46a6c1f6a53084494c5f428e68b9b87d9ec7d916750fb7ea1486854cb5f6c53881444d9b4713da64a51d47905b3d82c4f64dd15829f8299ec30a6e3a13b3d97c30a6d4a8506152a7e39a2e4a0fb429c4b10a9449630d044b74799089558c2410a8b4492f48cf611689214448be7952c45daad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x8001a004000c0000000000000000000, 0x2083aa81da082000800000000000000000) :=
  check 7 7 13 0x3bace4a1217c9253d9f6712258b050c52fe0a2467b3bc04448449a43b63e59c14f938a1a12582accf948a0210b1f70bf48c880a64404defb8290d10d7da4a514415ac14e14a90507182c8c80a641fc3892a7b82ad566c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x4008001a00400080000000000000000000, 0x2083aa81da082040800000000000000000) :=
  check 8 9 16 0x3ec24df61e475458de4126c4bd167d8a64d9f49795c49444cbdf60930632fa24c524cbd169708d4584dc94c522676f92cc13693be497928917d82fcfa215362fc1f4c29b5a9133b25210a9b484c5226762265efb248fb399ec25e914496612f42a247b7d89103a98a429c4a7331ec10a890753091a4aa6d232f7cbf425e9745936049cf6979d8ee4a39842a247313b03a8fa3c9066f2f1da5df64d41edf71125454a320fa799088925cb38887910a3ca5d632f76ab40f685245362540e32949a6e5e12a44cbc094d2ce642a6e5e937d83da029507b4a9bd6a1368512f37a541372f4a81c50a9b49c9411a934ac25f20ad26cdf3b024e7b42ab4919dc9480885405123b84991a44d155afb2d622c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x8001a00400080000000000000000000, 0x6083aa81da082040800000000000000000) :=
  check 9 7 16 0x5f891599f299136c1081a6d831909b4be0a1434ca6d82dd08b7d846b04dd8489307952a2cb3036a2c7f9b83d92a6c2951624d82fb88ab4598495231923a051a1be503929f417d251c522c53d859c640f992a4612951f2c57e8599e44d9c4144973e88fc44e2c50b159892a472b26df29507ca46123ec9b82b75322464bd627937481842c2562e10ed26d238f903929f7115692508584891214994db74469ba3ec992127d932dd82a5412b3ac6612494fb88ab58249460c0cfd18a05892e4a7d07920a5532495830907ea5d5a42824e824688ea4d5b093ed82e112212a990185172f4b919598796eab612ed02f8a743569037c8c503b3a890cbe4a1f58a49582ad7d83e4c197d0d03055ca725818c17cc8d37119b83b52305119445224c8206914d9ec88accc12287cbf449b041fd36992c60b2504d9c60a2648d60b744264a12520c240b392cacfb26e87054c8469bb0925e918494c30907795936993ee860dd7da4a4149c15829506ec86120609c5f71912a46c25c2207252068b1259196660a6c07530cdd2e49582fb88ab65273 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x20011a00400080000000000000000000, 0x208baa81d2082000000000000000000000) :=
  check 9 8 16 0x39ac66ead15a10e8f12e739bc441128709a90a49889ee7f1b0b1162c18684866e8f88cec23d1224b35568388fa730a95697e2a48544a3e224f4c11c423cea42a2421562ad86cbc04b42a1d36136851e512528896080fabf2552ead214f90ad5883f62f2546d2ac139844c644a8958dbf42252ac14e919075224da52c4418c5b3685b448e71b039bf58252a5411938a149126d12bf1f2609122d836ad47c9cc5a98d0e1d51b0a92321be02852d880a14a931a24f95f8bd1f470a956825a6c97a24a542982182b115abf03c98e231b0893e50a25d5a60cbe1a04aa26368510d4ab053b33046d7ee536898b951225f0d17e3694a21a7944bf41254067e9b4397e136bf20d121127952c6d0a12510a893e4b6089889da7d459e41125b318468f22d8e5449f34727a1c4651b09b38a250abf4788c91b5fa148b0bf38a24a5568979bc42841c64e22151279046e32839291956a1ab16095c2b52e608444e2fd038ac4daad08556845e4f253f52ac13986095a711fa5692e22e95609cc7ea768615a4a97f17012a8393ced82889fa0e65b1c62f0d01c61a9560a74f6154e513a732140b6799295a00b67920c0e770d425829524e24e8942afd1e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x20401a00400080000000000000000000, 0x208bab81d2082000000000000000000000) :=
  check 9 8 19 0x8f90c4418e893190d0ad42cfcf71b06ea3e4207d96a36730854486e9ccf698a3e2211b429f41d5224e8a9449f26ea3c494f64bab61b2f0f647a2a1224c934fa222c76e84793a494484551f250c7548c24b8e608963c5e2b110f618f1944bf41ee3218e833e854cf5131b43848bf47e95b15049522413d8ad44c6d2a1154a913310895496a2253a710fa5495a4493263c457e4bd0507b43a0a9b1154784cc5c8f414da2c4f6bf105928495222760a5aa3cbf2c4f71923608ac6cde2652e731054cb1c1bce2488f28f929f411f2d88a361152a622222a94897e8f2649a1ca8acc4e289044c562222b1147b74889194441fa8f88a332f3c81f64a7b2228f1c44bb1d7e020a164b1b31d62ad17d1c52889112832967e16b110895f92a8505ac44da6e94a2257ea94784c498a24e2bf2c4a19250c62257e4a9c51f1511e112c75f963111254a9631ba3852a3c712b45a889428f92948954c44464e24ac6c1134588854c449107142a244da22dd4784aa255b0d97ccc48872cc5120f9a2cbc0f2713768ec726e20add2258f15031d7e43c647938bf4388631bc793e9060f27144c6d0a0639f67e1f43e907177cc9442a0a8908392858cb62282b75324441ba8b20e7e850bf8a9228288a9c5fa22b0504164e6d92a46362d48297f152440fb3f4392b8297e8588d1c2d6223748911b8298c82a6e4e458891362d9c41c4dd2da442fcc6465fa112718dc450b2f4781e51e45cdc22cfa44a94455218b852ccd1588962dd5695c2fe2a1173e936733d82fc8aa54e60f7174e9c4897e88b95e1f52e8a854c84b16e9cc113554665e22caf3dc355a26f253f41e66f1103ccc61a8c84289b8695282c94e203c96e66850aaa988cbd1e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x20001a00400080000000000000000000, 0x208beb81d2082000000000000000000000) :=
  check 9 11 17 0x18a16b252244967ebf80c6c0f6bf3885fc05194494afd0929be2a0c22626138afcb139807d30a164abf0deb163ab462a6227ebf808bf2028ca24a57e83f506894c86f037a164ac70715f879459326d26e892955a5704ecfce24483e85fca4e2589cd5a930429060934738c64454ae22a02250a7725844a14993dcfc1373f42c564e49a3c06362524a526717ec141c448c24933ea062fe02212c522e0de794845d3e843c5d2162c9532f908b224ae0794595c9305745927258a83ac0405d58a0c8d9498e1628386a0257079286738a85892b2d86a4d824c9091171ed8e49c37c252147c94224de09163934b1a392923c31e8e09b93a3cdf25047a6c8937cbcae22e21295979cc25e5f0d044c865e92a3d26c1828a9042a6ce226d230d12309089848175063992931cde571230992a65f208b90c5415a792362ac12643883cab6122428aab62e12f959f44bcf290962ad26c608389755a939b9cc4160611a42a6c89609173dc3481809b9dc164b034867e10a8b24c22a8193e8e8707d8a87d0f29381c866e136c102b9c4fab508296b3d84a42499cc1e64a868569372509ef9416128597a3c82909044c5ca647936818224da9923c8b9ee7a870f61ed3647c168e9089dcfd4799b1e22dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x1a00400080000000000000000000, 0x20abaa81d2082000000000000000000000) :=
  check 8 9 15 0x43a153707f3d87f4db1c0e2a990a3c8b892cf48926c22e6f210f245afd1e147479bc132839e9127b091848bf4ca6d8f11011e8b98a2411246c5e0286a1c406364062e957eb842b5c22b4384b53e9c6320fa569fe4a2342d4fb110898bb8445d0abf8082333b7e8994d9c49281b50f014942fe769283c92ca58ba0d0a08988c05254cc6cae08b9c4dd48c146eac415d364943ca4a7d316368508ba1c8bafd053898afd016ab129936719283e9ec58a6dba62a641167b8f845a4d7e10a535888ba2e2270ab4e622e712028907cc94e262a6416705388416331726512628224f938c5d7efd4e852cfc4450524e7e7b0570912d5babf88a0a49a6c8b11b70a22203111c22d6031b4385a9c48b82d1d1ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x201800420080000000000000000000, 0x20830a83d2082000000000000000000000) :=
  check 9 10 20 0x20e6f0e5748897793a9907f7b83fbe5073be1aad182132970830e2994ed1e4e0fe173117492f4781812e379ccb99398c2e62249842c9cde7126e5e06b74a9c10b278b8855396c225821d2851ccaf08942853a25827f1c42be572f021676e9304ff179a8224449b4449c4fee91538083a62f3d9d83bc047192a141ccfe4c925428ee0c64144b064e0d6991274484052527d4cfe39b05366f085304fe1827f07f7485560c9e2e22f271c4294fe08552c9d3a5ca2676838d82bd0620d32713b41ca7f13a8574a4a0853fc95823884ee4a7f12586a14973e87144435a0c3593a6f25d33270959490d57857a244a9fd829b83c143b5054aa4a1db4349e360f3051113ea6e1a24e834e83cc450521a256220414ea0c43a560a7174888ba501137050389df113c8e9137051c5018d9cc7684d94f1b82c350a0db05086a6e9620e870ee83c15067110d3884b602849cd294362249c41d067110a9b82ba484a1a8390d106734262220e8746d0d7689b13701043482573c9c60a954c84a90a46e1aef40d070730ef41984794ac44808379e52a21410b3d8da543c8359e52a42c9cc63a414e794acac20cae4e9dc1d2792ba1a4ec1ce225439a146f4dc1582b520a425054c9053dd821db09076cae5f0540c88877a5d322541be5f0545d83293982bd03389df1104da448525d321df174add208339a644da15823f86853a9572dd086a025ac6d078295a18412ab14295a73082a14997b820b0742c94992d64f0d3189910540d321d28383ad41adee112852642d90ab582c6c3b50a569cc20eb53b499829f29d388991113e87698532b501ef113b60e638683ac44ed39a1536bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x200001800420080000000000000000000, 0x20832a83d2082000000000000000000000) :=
  check 9 8 17 0xf683026c925b25dee46438a6c2d8964d95c394e24d9cdd277ad41827b77852ba57272b7415af74b8f71ee1cd2a4eb056ae13e460826e224a96d6a8d9ba4b8304f68dc64b9375ca1ed1b1829d25246c7b538254b72b4656a710a549837924f67f04452ab5249ba9b749f305077a156a12e4126406f21a1482e9868304d63fcdc10b1b3787b46d6a3fba60a2d5c27c83a56a3f8a7430e9386323956b07182112c10f20e26f3fba60a5f8710e93bcba38a0c26c1c53705749fd6b1b2b83f4e21ec1ee8646d7e0d32529cb6499c4589fdd27cc141c60e0e3075ab853a38413aa774c14dd25d733b0955a91b0b58dba4c186826d0abf0a7428f73fa12212b52fd36e92368c874c64ad3f842afcdd4db947b8a709b9389b35927538feb58d8f6ef398374833fba4f75c81ee53253042d5829d01cd7e9b1c64b1b2e44662216b11306365cb943044664a232c15a8214e651539c44296a39a6c42622589fe3613a9316a24d3a5c9c47310a39a6c4456a1cc9d24cda7f3dba60a1ba7b0dd889fcc11ba9b072c1e4e9d7cc8c26edd7c841ad406960c141a492b538c6c2c60a2d519125938b58cc14e22fca57ea74104f210b195a9062757e10abf2e5fa7313a398851629d106b90a54486d3796241c6e0a0d29d0b238c65075a81ed4ab96e9fdd317 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x8001800420080000000000000000000, 0x22832a83d2082000000000000000000000) :=
  check 9 8 16 0x41cfd20e232e9232fd41d2e0dd74c3425e53075fbb41c6325c86e9ec6ea5cb56083b52a9d434b983c1403fba61a5cb7407142ba4c1868e93053ab52d882b04e941cb90e61bb05609d2839727f4b84d92e3855b250dd4da320dd8698e12e9048c353670c1d7f47053a4ce210a937e839a6c76c341cce24d84c9cd83056e89521a612156a41460c643b9ccb90952e60afd4bcbc18cfa4c8999282761aed0e260c142430d76a028898441cf612a3ec151157874d1cff270619b871111319368292426ca588a0b2f2da156a16b0513223333389c25ac44244b623311384e64d8929744c96b113dd1d7f1b01f4f325828839ec88a0a850958290593abd6a0a7929c484838a154f1904da64ad306120f2712c458a6c48895246124c8f210b1912b3d98c289fd4ec182b74255d288884a549114c9960812a5b1ae127f56a5c395363b4416361f4f6b126d0a4bafce63bc83afc8488c9c56a1c57eed04cad6022d44a8955a912c1214fe26476932bf055808c1494fe24f074aad4e3054e812aed4bba57323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x1800420080000000000000000000, 0x228b2a83d2082000000000000000000000) :=
  check 9 9 16 0x2d45c812a9b5ac34b9749f3230e92c5da01727b34c06826f085a4a5620c6f8bba4948691f5061d2834656248bb60a04e90a6926c80a960ae9384434c2055384ae950d29d38bb56b1b03fd2e0a7c9da0955c9fcfd172ed95a5c080a24de5ac15d270848c6c03cad583053b636e93f4f93861a0e2749bc0df01749db05095769190e3053b5d2b5132974e841bb4e1038a760ae95cabc03056a9b88cbc132797c9823e54e7b029e1a7b6e96a7f9384be031113b569324a49d12a56c3582f94b84452e5aa647cb0424b4b869e43060286a555e10a39cf4e910960b84589d210a7d91bb488857a643f90ac14a80c67376cc42153311305d2030a0c7d96d4c23283a9bb41be5b170614a8fa2232735a6610a5322ec14654f230611c50e45d1174911609fc1ae2e0889e62e956087122e7f1e5d2af8681cc7f4ab0457a6485294295d2608c13a55e26448e7b314747d39c44e180ad636ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x201800500080000000000000000000, 0x20830a83d20a2000000000000000000000) :=
  check 9 9 19 0x1bb21a1c54a91ca3a8a9455ba3cbb40c2f7a1c1411add88c0c548b103cd0c45cfeb18ab7447d16bf888bf2a5177681173ba19fe0a8322a3dd529395e0f776aa5ba22c1bd221bc793fc9e0a9308b3f8929e42da744a9fc9749847d7e7dd0c06f3f92f53829f69320dda8b83b8794997f0537503035a5df65784ae0a47d7e894582464ba460aed9398c3c8374c6539268982847e86635f89ac1449bed5e24c1e4e6fb0d605b45c0c6b1e5ba37837c9d270510539afd227112a48a0e44881a241be0e53c9cf240c0bb23968f24160e954b8175223acac49c1ca502462a4d82a25ba7f0af3ea122bc0a597904d6977d9091033f9094b9acaf01167a898a903529e47d83ea46064bac5baef889ec1167b11b0943429553076e820c778fe7b4a87d077848fa951eea591a5c26b033aa4a84a0e24e7f0419fcef3c8fb0352b74418495ee819c5164bafe2207b4a8f29722c53837c452a3e8839bd3a1e44262295275073d9fc8d1ba9385fa0e8b468bf5893a7182ba44583e9cc39916fb4688b0589ed078a8a574c0c45854c962afb1df096e82a4e6579f4a70f73988d45a1207f529f646971de0e33521af72551a1126d1ee4aa34498f6ef03e9ad167baa52efb2124548aa4d5e0f24491afb4b845df607f3ca2f210fee9819ec03c9c64315a1c1d16dd2121e51a3e87da3552224207352a8ea710758392e1e47139a068d046cd638cd5f6818fb83aa516bf8883fc244588922c790faa94bbec1123c98d2e23e792a516bf0b18aa2211549e225898c93839ee84b75daad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x2018004000c0000000000000000000, 0x20830a83d21a2000000000000000000000) :=
  check 9 9 16 0x44c143ece20713cbed2a254715f9cc14f0d24258bb5f65f880a24b1127869f6929c60a8307d858a4dda5aa548993841a2495106bf0379fc8d41c150a0b593a4a4590b052a48297e58bb47692a1f676c9e0a9340ce307046a0e0a092c14f6a70b15a91b828790ff053b840d17255f880c9c54a2e0e833881fe0a7b40c828ef42a0206b829fc8d83a0d12990734a84b4de0833b9bdde95107588389cc7b4aad48d86824d2a2550646bedf21065907b5a92241a5424e4e42a06458236fb2091283c3439857428ab014187d9cc3da549491d80a4a835a9c4095929ed4e44a0e2244c88544c6c1be4f07419fc20e71225068d82b0484860a341c5060de7384bbd6a14e832fc8da46b522c14f032d880a4b1d0b5589050620c4a906b52fce72724c25409ac140646893da0e2252e3c87130407172d0c9652a240b147533279dc1d067f0694c87320ce24988960a360ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x4000201800400080002200000000000000, 0x20830a83d21a2040000000000000000000) :=
  check 8 8 18 0xef07ba44ef20b74972d4264f240c93c8d6a16ab13882ca4484a5c849da4cb74fe7784b98c0c19090c931c4f202aa4cf2c146df647c37b05ba4bc9c45dba3dc937dbbc8295048d82955a89925421582dd3f9dea70e224727539ee07f919f663246ef4bab41da794282c52b272b416b1193c8cc6bf2222549160860a547d244f7828c107f37c9c74a221f612aa793c1583236e91114e29df71b1d21f4609be0a76c9c12a6f60c0c2647d8287d588e24952a4463e0713ec1460a22953a54f235a82464e4301bd2b2788885748e98fc8d7e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x4000201800400080000200000000000000, 0x20830a83d21a2040002000000000000000) :=
  check 9 8 16 0x24f05375231da0971e64f538283e4ef1f918829540de4bd4e4e0d72791cb43b882d1c08747829de4e779e4f788a645a8991de0c72782ad65a1c45a80973b9f68f05938dd77c44f27ba12e912a11af909931c8d2e3dc49cc646953235fab42fe4e2fdee2c4438fb7b9dc5aa6d322d42fe4e7945c46c24f7748468e2b5214b12647f1f29b6087c8469e6469708d8ba46fb02a5daf748cbe3eafd5a0ed5fa0af71d24b57e26c9325cbf829db271f23049720e0a2068325d6a0793ea140f2ed99ab57f4712d4d9520429f49ba3c14bf8882a57e3cc955a28b0311a429270e2234f26b5ac15097481c60ab526411ab52660a9b2b58323ab8fc1f48bbbc16a8580afe2276812a6f2fd373305acc52a3c90e96bbc4cd52778bf9abdc16a719aa5a0959aa143dcc6a999d1c5a8f20b1a3ad4794c95aed0952b443aa498853b04ad9ebbea7177d830496889dd3503064b2b29e4e90811a48c9c8ac14d81c50b3528e9b7d846936855fd4e0a15a45c1fe2f056085691afb54d44988b10ad8b9aca77d97e07f809064f54e85051e22953a4a7a2a6409295a2b041ac7f29e8a9a860a3431ad5367182c9c2d4a79ea4e16ac12644c9fca7a788d16a11a5aa55824d2b44c8ad53a66798bbbe471b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x4000201800400080000000080000000000, 0x20830a83d21a2040000200000000000000) :=
  check 8 7 15 0x5a9f563331da2c5ba819037d843a64b11ba588779e4711dd6ac13a62e5fa0c8b858be446c5d8256874c0c425d258c5dba9317e07788092b473bd0a9b88812a854dad5dafb3180ef30ad6232d02c66a8588877a54b18bbec3f84289b136857698e8e9fa4e2c41bd1ac11c42d4e2225320d33f6093f42cd41fd32429820693f982899dc9e2f0541c6c568850e94c90a8b0c12160a7f41840e225b0c13fb7422f396090b05499332d40955f98c837d9336ea144ae7e18245d1dba5a97f0312b319253ed27051398296a1ba8b24441ad53256882afc99b74b542bb5360b18ba0c418b13dddabf12258824ce2f72fcb176a3add5480dec11d21c56a60a0dbb111061253b4fe71276851f6c149c164f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x4000201800400080000000001000000000, 0x20830a83d21a2040000200080000000000) :=
  check 9 7 17 0xdd083b76229b1321624aa65ba21435c1cf75f817e9b3dc9d1b5a84292e7b1de839526b242116898d97ef77d89b08593afc0aa7b93a36b50973da0e4dbee0a15b1b12e133055f9edda15b1b222bf12d0995485542982fb88a6e66630304c2b5086852a6027784b64f0105aa167a93bbe36018dd32d2bd6a23582610c6850630d6b53064f1b1fe0a7c84d47f82c045a849e0a5a90d0b1b0dd4d92a137055a97e16b3f04ac14dd21c9c6ebbd0a12a794bc446e893afcdd42842a6d6a45ca72d4f284ba426cde1df1729dba12a9b5a82660a892547d8fb4a932539e44aad64ec13dc8c1123ebed5205a9ac8660c8cdd22c06f3f9165fd4dba1ad337dc1d3605530536b511614e7925dde5a8c14dbec748264fba39052a53890c747d44a0e0aa7f4db74f60c607d3590d6a45a6c2a84b982414a8fe1327f3ed120de7f09521ad4c14d9ee0b0318210a79305097492a0f7110779e4af888ed568f7234b81367d92c0c1f50a57916e93043e9120389831793a54f24b9ec3062e12b2507f3c92eed938929bd37078283cc4453b0426d0a5782a9e5824b9ec26d0a54856a3516938a9578a94bc1df693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x4000201800400080000000000000000000, 0x20830a83d21a2040000200081000000000) :=
  check 9 8 17 0xb69b10745afc25cbf928bf12e25d7e9909793a36b512e77bee223741ee4393afcfb46dda20edd0ed42afc244de49d1b5a9071bdba08521c9d7f534d98c5686e92e569fc639a84a9052fd22431052fd224b9ac7f29c3f8a73cba42fc8617e43488fe5ac6c1f65acf4774a95ac1938244eedd25dde16a772141c50e3b8fc6304890ca7304378d27f6e84250a4c90d7e24a99182855a9ec264fe29d1a088a44f6435f85490a43082c9e8e635ac6d3723058c1dda41e220ed3fc14fb8d83eddf1103fa3623072fcf99d91b0fe77223071ee2e1631145c7d858bee3609b76d1d1783a148d86ea14b525cee1bb115f93605576a76a949d1783a6420f4b8b90720f176e9f6c1998851e47f0fa972a41013fc14bf93877ccc3b5367f29d0b1b03c8fcaa9384168f2729e3621c82a6c0d7275a92e54afc429524b8fe3f00e29b3fc14bf2d64e214b554c6d321e43bc9b2194e851de973dc4425e5a51e362d43da36770f69b77892cb47910a3c9ed1707793c6e0a84ba44a8ef0d7275a88f9c446e66ef428851e4950ef42c7c216367f3b91b24eb520a1ed2a539d2854db064683 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x200000201800400080000200000000000000, 0x60830a83d21a2040000000000000000000) :=
  check 9 9 15 0x13d09598c24214c11437bb9537010136b19ac45d23a52591807d38ba5372710f1d0a7918fa21e3a8abbc0e3317490e0fae996b960276ad4235d25692a3a5ee116852548ead41c522468e954b9602bf029d0b238a83dd221e4b126d0a3893260a5414f1577c043be2a10a713bc953dd1a1352151671254a95fab62203c9c62f25093a14f24448890b315aa5450d0aad76bec48820cff212453218242d0c42842c8d363ead43b83fa6442b0646832fce2079429825b0889250abf0912c50a0635892285136c19ebec418919c56a16a7142922038bec828492c185366f20c29ce220cfe4d5372360c952a03eb956a4d87741d1c4289b469ee49c1fc9cb06224ca6ca73788510a9b2357f5312a4897e7287f29cb54950a0fe83234b511a378c60de7f4a96a234b538a6d320e5939041327f4191a770955a9f6468e23ee421c5ca92a6d83238081c52a5d07d4d91a6f10a057389f5362227146afc0bf38c968e83012ab5a7d0cbf3885fa1442927308951f562b54d91a4244064eb53588510a1f56a9b5384a84ad1d06770c1264de9b3fc8dd305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x201800400080000200000000000000, 0x2060830a83d21a2040000000000000000000) :=
  check 9 9 16 0x1c57e7d0799e838ad5360f238ad57e9500eefb779e41ee9b7d8f75f9c64a125778ee207275f9e4b1077bed093cad5054aa141e42ead43dcfe136852a5f67d9287dbe47d81632398c241c64afb5ac44162f791891ad5f7054a87da13170e258c15ba991f23ec968ef5ac2407bc8e7a4dbbdf696c449387cc8d117d90f054a877c2493a4238893978938b84cbde4609b53c8c4c884a34854dcbdf7056eb041f5ca4a92313639647035a92312748d0af72a40fa41b964f035f8a08716085fd4e232724ea192712a7b3f84a9ec394633e8634aad4c1215372382ba439477c25ba30445c55f60f2286798abec1e5ba5fc25da182953bc1fc8d7b84c9fc11b0930a547bbbe46970a74283de4a857784a9de632a52e1c4ef254f7045cc66b2f46bec91848e4a71235ee125998d63f50e062544aa349a8f7428f67108d99aa5f6bf88ab40f75fa444d8715a8de4b9f64a10977a0a970e2b50b137a6c16238ad4c64dafc0e3053c93626d7e1e43a98cb14b9052a2c41c5264dbed096e8136fb41845c15115a8971363fc14fb25041c960a0ab1107192c15095aa5425efb8b8919c60a0b597ccc9792a5ac2491a4f0588b75322d45a81366f1e47a5abed2d8881de7b8ba12fb7c80827b91a5e5b041c24c238c960a950779062226407b8bbbcba3aa56127b8f711a1f68d265372f49c3ed1a538a1bed2a1047726d332382b758212d234fa9724abf08d2d646959365fc0c09716a58932e540e234393826b2d132e53f86d60d3c9391a132430e2e512ac14d9253583ea6d4eb591c15d329 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x201800400080000000000000000000, 0x60830a83d21a2040000200000000000000) :=
  check 9 9 16 0x49bdd372505fa44b54da54255262fd6a0b59fbb552dd2062fc24eb53897f0740e22045c0c83a1c440e2b522e230782ba40eeb5045bb488bed6a152871f57e631257d97e83c0d36206a91fc41503929053ed0317f3b88d0c1d23c9c48d26c9e44552093cfe77053f85aba5170741a645a829c41c1e3b0574820d3646c4492a2ef9046bee22b52061272f928b514b2549e0e74c152a1df0941c24e4183a131107da4e5e26c4c9168324e0f056eb0416a42c04ada0a5a2bc405127f1eefb0eeb52fc101449fe0a5f90c182ef9e85faa42bcd67b952b53047f8086096c5796af724e7f8284960a849ee850a97484d254429f602265152028582ad4869b918202e5265ee4743bd0191ba43a50191a556b111de16a854a9824560216a952b5dafb01c66a6f4583ed83271827f10ab54a826516609bc3ddf63788a90a432024950142bde46b54dc14c60bf4dad4042a960ab54d860a6c30480a148b22a1c41ba550ab54dc442156aed7d98c12a857d97e8089abedda2149924a711173510a22d253fc844d5f67484c90b25768225165104296dd24ab054a6382810b3d30bbc711cabf0e22157e939270a74291660a24bf80846afc8974814a7f72d0e0f059d841dd3410fe10a2151b3d74a0f0508abbe9efb8ba0caf1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x200018084000a0000000000000000000, 0x20832a83d20a2000000000000000000000) :=
  check 8 8 14 0x11f3f36a0e6098c839830308562c8c40d12035a4607252560e24a63031a1473279ee46bf2062d91a083a2d5a7108b35a26421124c9b481a150e20c3da448511a919cd2add0859188c9c582838214f639c8d035f820d0a7d14b073f4c112341c05ca29c9198284a64a5244369094541228f9b9aca253a0311121a9a47076ec1448d0682891c1d7e4cd0312382a6426612ad20a91c1c0ea892164224b032150f116ebe410b1190a4612b1511156c8d072d82a50e829c4950898d829e367d829254aa1441cdd8287ea152a43a6506115549c482a6410b2b8cbf491a66459237bc449288b3943dc8ce24ac1d7eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x200018004000a0000200000000000000, 0x20832a83da0a2000000000000000000000) :=
  check 9 8 15 0x8ca36710b59ec44ad2367b01270382cde4a4849ba66af11608f21613052c422ce3219bc0e22dd023e069382886c0c4cd5e0144da9192cde06dd23606196c6d2aef88b0476a222624457e911dab53d83dc143f57e588bf2d4f6ed8a82129523d052fe4f25207117c84ce4a12b0d46bdc2355a2b562424235fb114352ae120639562f90e2494127434aa35ef0560d1c2031b708b57695a25aed14f1b2bcf62bc3184ac355a47ccc12b3386a228d2fdf27b837be44892a28b0d4684a838c351a9382bdc4a84aa36227b89537b85824250509976a4e3b511222ad3066644446b0526af1321834382a12f76ecbc24e065395e06181a45ee4241c57ef70bf3a892bb4f753c6d0a1de3b636998bc0dd27a3522578955a9ac6e8ed37552a700a30592ac4fa62888c04c54681629131c15baf74c829cd2dd0fa40dbaa90dd4a89335877c45eeaf568af0f62355edd0f6f7026c6e0249886cbc53c0caf24dba1230112a80a349b9379784ca4686dd7bc1411ae593a6681be58323 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x200018004000a0800000000000000000, 0x20832a83da0a2000000200000000000000) :=
  check 8 9 15 0xa3be4415221f50b1106ec15828d2fc4c982588609b5c282ad41bcb5319262227158824311414aadd38414a6d2d4d610b2182962c19d96c1b51a5a885182b5224bf374c60494fa712a4c6b50e307224839075abb6662142031136ad4dd0852d4c1889c33b818499c41a50982a24ad2940deed318839826e9133b81a44124c6374bf0e11fa8941d7e7149a14215820e570a34e2b52dbdc2226b3dca21326d1d56a0d27d5f8549ac5490abf0d61ae0add042c156b1b0ed6e83796aa9454d604f44a0eed5fccc1f5120ed6e9a45fa250a0df0707d5aa94dd54bdcc60f9444d65106eb04da3aad4445eebf1116e8de028c44d6dd908091294a26b92b74b582816b1b70d1d117b8f75f98e068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x200018004000a0000000000000000000, 0x20832a83da0a2000800200000000000000) :=
  check 9 8 14 0x2bc0852d69b35a384de06c591982f70c18ca020c18cc0cd62061124ac0d8283d1c12a44c0d820b5319850a57c8def05089428d608544983477b8a90b516a852a68ef7318c1083c64c1405ee58d1e06e1060c45ba2a5c20c63dafc2560eb50dea912ac103056a7b81c15ee17ee110a10b077b9bb111521526f29dc210b077b98c1c60e235c26ea0b034582a4dee1153110b17c83d93260b74d7233dc2b489308895484ac1d1a9357c344697e1ba6f4c870c1d6a38420dc31b4284461b070858898c4150a836086ea54bf1c2b504ab86369da1409570c360e12ae18db04b616a0bf88c1d1b42ccc4a60e8d817f2588c1e7703044a4d033752220e2d6366320e934295a2148906f86c0c2161a93042a071131830c1c8549c140e2b531926e16096dee11160b747d0c2132dd31ab41c2f9306660b529ccd030ed99a06dd20a8383c3483911182b520dc220dda0995a9b40c2834287d225cb051258394af7a3885086b850a6397c6d160b18a88a9bd2230ccc608f74696a8b22a0e28d5691107bcbcde454e28d60a4d5e57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x20001800408082000000000000000000, 0x20832a83d20a2020000000000000000000) :=
  check 8 8 14 0x1132f414f70953847a5498a1bc9496305444117173162a54b74588f2e15ca1b070b9709ee398389f4c52241ca8338a74246ed9382c62ee53883a9e5c212e5d62ae60e122ed038a45724498b053ddfa7b0294c32f379ba234951ac11b113e5156e9c4374d638aa4e62a4892544460e3dbdc113071ecd6e11077b9c28d1523b4ef3087570a5e1a222dd23222552ed22321097708f622486a228cbb454b765e6b24a1fa6f83829a0e6f44870b952e6ebdc0c289378e6955cab41c60a12a454e28d5689710711a897bc15173e41e4aa1852a3d92ee18683867a790dd07e613c86117d1a37cac374ea4681c2611bc768d4aab4e6c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x2000180040008a000000000000000000, 0x20832a83d20aa020000000000000000000) :=
  check 7 8 12 0x275063ec341acf241cfab907d8693a20e7d27572e108b8881cd7e35c25225293ac50999e4b206f3cb84ef3e98a1032098b1141d123153a85133888f79781bca68517e7d928b1222f71f5de3dc1d64a77b84ed1ee3dcee104d6a92c4e606b8a9ca891cc7b10788835a94e5709f572ad15a13356a15c26e8384b2753993ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x20001800400082200000000000000000, 0x20832a83d20aa028000000000000000000) :=
  check 8 9 14 0x8a9c4850fd10538c55724eafc2b8909fabf5c82fc897ea430d42952e1079429822b57254b742f886973210b9709dabf2982b48588a1aed9782750abf15242b845cb760f330304e6713c97e4145cb745cafca6007190b1573116ec142a87eae512793d8dd1ba38572792fe0f030710e27b2a61a399720bf3d9c42a572897e83882a73338c0e327e9530d1da9d1057e9c2386061bd52b98390708d3095ca910754ae4730b95fbb40ae37c1ca55c8e6e13755af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x20001800400082000000000000000000, 0x20832a83d20aa028200000000000000000) :=
  check 9 9 15 0xbf48a0e710f641dba6084aa141ecf2fd2b41e4959fc1c4ab05c282c34384f68282561a71608263175f9c41e52a41b860e9d1c2828e1838315bb050fd70a74f656ae416285778853943890d3ca544aac5c215b15445f224ee582879121609257ca2a11a77a1622dd046aa4b12a844c34f224f074e895a42085209e48d4ac3582e19d9251074eafd052c4549828914ead1296092188a0e255fae1095388989c58220d0754b762e8f10d129086ca64f054450383ae4e2105246227ea2476a230737444a0e528819039da5f3f41e0a112839c5112c5da11944513471259dc1ca570a3d0a2069508d429221228929e0a7ec344688d2222228d9dc16067088d03764343389038cc149db850a8f6088d304953f4235827ea0e7110a2460e7ebb44851983982e14ebdc2a5f20714ebe47b3c81edda7c9c4e15f876afc2e5ca2fdc284cc5157e8425c2b13942e51aa9568829e446ab447838a551a3cb858212afd374bf0bf42ab44352a6eb043e4f26e97e3e55a29d8343127538fd14ec12b4e2212dd629ec15ac1060ab622dd9b882bf4255df1115a2c42b61a9529dc2c1a387eb840fabf929527eb942b5ca6e8e5374de1b54ec18ba3e0601c4f31997bb4e102fce21e5de998da850bf389ee232315add10d8c91a2544aa355a13a6f234dd0479550aa70494df2720884a34dd3ba560a24b194244651aad24b1170b05ee73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x20011800400080200000000000000000, 0x20832a83d20a2022000000000000000000) :=
  check 9 7 17 0x5fd1c428713d97e44836ae52e4a49d23c8906138ae60ef70b95f9110615cafcb5838bf0b58d9f4891129d4298225c869c44492e52ae55b3315a234970714692f072fe1aa18549ac2255242afd1e02a4eabf9a888c84fda1cbd075c8c10d6ad03cc94ae8514a44aa6362b41ad5a0793e91257429531b044aa4975698242844a14ad2bc341124f8385f9b44bd075fa24a525d5ab9998113192360eb90b53e98a851ec2257e112bf2d50a20f2154a3dee6302fe228cd0e668d8ad06b56abc16a5f9b6622b5831b0b94b8ad60cce5e17e1c4f62b8d71b14738b04f98b818b1b5fd4c25f2556a5dee7305accd0a479825382760e7111741ea68f358b505290d4495e3639a144290d44b0435a3cf2830c1446768d8c583888cd62e091226230114ead11972b04173114350747841ce26f569832135846d1241d1b4f632e503a90b073067610b2188c3420f197294a90a22b93c91b04ba16230d232a711a29cf6b912ead438971cb0726b1b05a9c63212e7356a0246d8a5cc45ef03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x20401800400080200000000000000000, 0x20832b83d20a2022000000000000000000) :=
  check 9 9 16 0x18f471195f8dd5abdc20e8a952335f8b90309f55aa94b8715accc2b52e112bf3751e071429e4a98d823e4b05266295526392f119b81f64b190fd35c1412efd638a90a938a231999afe0e1c417e8f5ca1a8cc44448853c96b1b3743782fe67193888c952715c9bb077b82e57f3f05ccb6220a938ca60ef70717b8fd3c96b1b0713c8bf3748910a797b87946d8f430ad3c96a464869ba8922254ae483838912a93796a8f7b837ae4378713688c9c51144a3c445124b838a3c2a4e2b983bdd7f33a3854c34112a95fa3c7eae411154afd1e29d73430a55490b1b05aa3ce20e26f25d1211e6f5c8b5a1bdc1c6362a51986844aa438838c1d52bf2d51e41c41d52bf1e45fa3c970718c8f2ad5ccce5e6306b3889787b8d9ba715a8de0b5389e54e071429e4fa1228f1ba3d9e4975c81e58e712a4f7097999ef11115999ee27572fd5f83dcf6bf026bf4538a1c6d17729c4f6790f2dd0269e499888c297569cc223219f87e94c18f11a1a266e0e28510aa513242a24215125285ca944c90a8982d1e3637438a3c1ad528cc4414e714494b1b0894660afd8b899044a14718c8a3cc5fa7922222f1938c160e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x20005800400080200000000000000000, 0x20836b83d20a2022000000000000000000) :=
  check 8 8 14 0x18a5706b389527308d6091e1526b83a0c14c24253cd686ad11ac106f90c1e2a80c0c4f51e628224e343608215ef211720d2c194a347b84bc851531b160f0504867a8f5498a13fa1890a3e07174255a1230d2421038b9ad528f13342b1e0ef90b981820a4d9ea441d5728294a894783686d44ae55a2d5054c820a8fa198c73041d1f432e642256910b99aa260b030a1ab66b33045caaad909ace215a40cb931d0e206732e60b4301727182ca62a81a6707468112c7a1c841c686992661ad2e2430d42899ae60707172539ed8b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x20001800400080200000000000000000, 0x20836bc3d20a2022000000000000000000) :=
  check 9 9 19 0x54a3cb997cfc890a95cc1c970c742831ce28523cb910aa9839120853e9730d4bccc234e210b0d1bca54497e53844a14ae14a83aa442952b52fd1e404c511238a158e0629c4dea925d7216a8f0fa539125f9845a97e5caa423d123e98a314892958e8525e8620e2251e4f037ae4e204d44a9444afcb547aa444a5c43512224ae14a89638710a537a251e859998c1224d29cc5a98990549acea928469849962972ad4b9cc46cda39873253072248f46e1a1c48912e4a60e8d91f0d318892949703ea16662fd1210a891f4b94bc36a62a4c52341bd131b0c54495c14d5a7330889464c526a6294f1b0f27309a956320ea5ac648938a3cf703047ad65e2754b2160e448315129d4b847a2488a43070894ca363160e7e984a50fa23c712fc23cdf0144a1444a0e5ca5c2d51e15cb9308891128f4292f433189939852c84a388ca3d4b1b01c50a898d8e61c48da243887144a3c733d9731181c140e31b5f93d2fc1159aafce2469b42d4bf389ec2355a38b042b8d6af143988479e5823db1ce61e41831990b1c1e512089306425d63a9c225327e87e9531b479ad062b44063683aa4c510749447b063238860c65257e9e47e8b9838713d94a87039c566a23647cd46f35afe0646c4854a245121ef21839fa24490c1cfd3884a68e7160c6444897c648d8d84f63719234c760c0444852956324d424503a3c54e21ef19838917eae60a206639e43060210763944c156a3423c1be071792a5e24a9d4ce0ea908ba668222ec78391546b15f2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x20001808400080000000000000000000, 0x20832a83d20a2022200000000000000000) :=
  check 8 9 14 0x1318da149908598c1c428893c962c103da1dfa13a5d1bd1e6b0fd306322364144962a70c1a98b97e835c660f0548c404ba494918fb079391a62be410982a64a92988903ca1642829c412e9984972c5236220718bc9c8d60826646f911140ce220b274291a572a44788d2a4e260a226b83b745487d82a1a09d548e24103cac4a93e97319478a914e1193890562852e413a6b1278ca9c827b12142a26360dd4295ca710a82c64464aaa98887b13a0f6718cae4951154451b98838a1c955ca25fa042ac6320852a4e2b191ccc7e8715492d12d58aa4fd8b9ae0eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x20001800400080000000000000000000, 0x20832a83da0a2022200000000000000000) :=
  check 9 9 18 0x1ba7092d82790e18d9ba85041d2ae1374f21072ec5c4d622dd0f2e15a8304f9709ba710e138a9d0a8f2e42e50e3167a0e3077c9623f60a1ac45d12fd0b18687ec5cdf0721ac170a741c30712a588e58bc6d0a45d072770d4dc435c272c6d820dd58c44a717c6ebe505092cf582989076e9077ca0a111549ac41e1a7921ac170cec304952d5c26e86ead4d61cb1953c5d1e0d6e15c82167a2254a58838c1df2172fd82b948384aa15fa609622244abf47b9a88f1fa853054ae14e96c5487cd0cee054be67a414788cbb50545dfa45d23013a957092e8e53d0c232a7708e104b1be32a78ba3d821baa9266530a78ba3d190dd3c88c95409641a19e4534283cb84dd47c4438662fd10d9383853b3da183be024acf51e20ae521ae18c82e95c464e138ac4a6c181923053c8e7b172460e25ca03158bb94e115222e9d1c276aa4534781db33929c4494e277a9c753150a6d053c5ce229b3d48ca70263114ad4ca72bc5dde21416ab1a39c4444f2214b13ba55c2c18d9cc5c87ec1c6ea650e13a852e44eb052a152305c276c1c2c4a6730754289560a74b99985accc70b05231829d1233064e1c3074e8e15c9ecd697111222b948c9d8382552f110dd88a46736085483e66270b953b070fd1c4e18381bce2295c276c1d3a0dd88a25727b04b9e6221c238636b539b04d6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x118004000a0000000000000000000, 0x20a32a83d20a2000000000000000000000) :=
  check 6 9 9 0x872c40dae543822ce307224c17ba340a57bc6d0a0379c5cb1b8388aa54e56083dc7b8de7d38c642a50e46d1d7bc051eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x100018004000a0000000000000000000, 0x20a32b83d20a2000000000000000000000) :=
  check 7 9 13 0xc701168f929bdef05048b1e0e48d3215263c9454c449347afc20e0e28b2d8df214740712da164258c443e9114883796d520e25b44426ef737937889ac9085588afd173b47856a132121cf70aa07d549324894b25475ef3b24a8890e132bf0b63d8fef783c8d8edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x18004000a0000000000000000000, 0x20b32b83d20a2000000000000000000000) :=
  check 9 9 17 0xb11160ea898d872c8ce686842a9d8ee910e06f22cc64f7b8396627174843a144a88515ac1255ee749cc475eec791a344661a21b072941bd2ac12b818ce3194049bced1e918f7254254e699048e36953de02c10872c4b6305ee8f778479f4264c12b841ce254c651ef7246b17283987d52c6c22cde8f039a0cfa988838da7d5887d107075494b1905296e36264808fae54950939c8dd2b521a16a71479161c4996383aa147123d120a67346d079180ae8942c6c7307127838a2d128f7283de4a7346c3de4ac71cb0708f458e2638831c50a8974afc4a8912c4c18685890e5b47838afc0b687ac82d4e27308398ce28b2457e8f7287f0ea8b15c7303ea257e1f43e94b3b458e60fab10458e6bfa99c56a8f09584b1dd2dd042c35ba029cddba732fe461bb211216e9c4b12451e1bc24a855aa9417e852c4254de7331e4b238d816a8f2dcfc23cdea52fc0bf9bc94e62fd8f238888f07147a444a9cc3892a8d119434e21ed2ab504d29884c649bced1e10b258692b0851b5333b0993dc8c0c6859294e9363b758211e23d221bd232d41ed6a538b591c44fd38853a24b560c641fc929d8489168f8ca4608b8ca3d82dd7280fa738d9cb23294294ae830389627391b740730e6dd2fe230d219ca29c0b6a52ba0c44a46bf8d87124a38b751e8505314e38c6cae1c51e23cf646c1f4e24264a73918a752ad417e71107118d8714782bc6c8f4491911e71445ba05b8da225152a2c2fd258d892c461204188a64716eb1c23452ad6860daa5234950de4194f10621c835a8df472d85394ab51bc8fa0d16578d82d51a698684aa4c5a8de41d1c4692684c8ce6116a501454a6d1c64ab523424e4a93b751e1ba06928c8c9353a148d63b05d305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x5800400082000000000000000000, 0x20a32a83d20a2020000000000000000000) :=
  check 8 9 15 0x1c4358609e4bf2c4b68f11617e715691eb90c102560284b04b68d0b6a94783c9fc4695238a2d721d41ed1998895909e4a9089214e24251ac163ba448ce614e849ed72478bf728215167d038a2d2b9b9cc3ca3c3f87f3ca120fa469447911a7145ae4233313c97225612c774c444292b0bf094944293b31a9c53b95828886388d86ced090b1214e23fc9408f609634b22e6e063c44f272a14c122e771917e1fcfa539255c8790fe8c9ed8f232320b992c44f252919060cd4a28d47c5dd305029d5b239b8628e25b092a425b9d82033f359625b8baa51e17f3b0f22251e18b3d3d97f1105fd0e2e3ea461525562c1d8ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x1800400082000000000000000000, 0x20a32ac3d20a2020000000000000000000) :=
  check 9 9 17 0x15aef15a838c788bdc4044eb953d41e2e86ba4729ee74863972531ee74c1cb61d2b941cd61ccc51deb931cf60f673314c77ca5c0c141ce34b224b93c83061335047cc4e253b9424a3054a72a3cb6083253953a0fb252623ea158e83748b90975888323cf33b0399729745bdc116e59883e9cc8b31d2e052c94f272ced06e988841d2ee514a08b389060a7949c5834b729e5212c411707444ea4286b22dca0e5569cc72ae52ef770c640def93880b94b94e4b3b88811b09448e28f0a59292584a5449d2a448e22542548271224f2a76088b04ec5ce224572fd12938b05ca07147a144683db1d064489d1f48d5ca5c5c820cfeb923e22a507f1193c90725163090b94b9aca7ab8c72c41e58e7112a7f3dc8c106479c441a748d25489ac84a9126312a8d8481e4c7292754ac174c14928b94598e0e663c450a04ec9cde11a6f63ced1e116b91cc45be55a18a091949f271225fa8395a11738a76765c96c20e9d8b95a4789d398b94b9ac45c83a2e9d3895a0891c55a83c5d728b728929e492a1495a5c4689741d7239a2c22d2e13b2b12e6b14e470504653b312d89a9c41e4d68948d8e0b929cc51683c5dd2bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x11800400080000000000000000000, 0x20a32a83d20a2022000000000000000000) :=
  check 6 9 10 0x1c5730723c1cce247b045c8b983a3660a1c172ad4b88360cf4172712b60e2b472ae5014bbdc0de7911ef748488847c1ca5729f63211d83bdc42aa602b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x10001800400080000000000000000000, 0x20a32b83d20a2022000000000000000000) :=
  check 7 9 12 0x8f62c94c1038ca55a10737b9492a653a086a93146b1524158a88bdd1ebf1119b83960e88934446428ea249888bc1e428e848a94850e2294d60ba35b957f1792aa40ba26aa4e24040853892d1254c860e09ecde425fa249988b151edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x41800400080000000000000000000, 0x20b32b83d20a2022000000000000000000) :=
  check 9 9 14 0x47c65075a92ef73741bcf78da6e11b4195c03e9e632a58dad4dd9dba44ed12374e60718d9ba89233074dd1ebf182173070a541b04f20a947c1cc19e82754f313041825794829483314e8359c48394aa947a0dd223c11ec18ca027111e389f4304e20faa99e82960288a0c8f8382a4833103dd7662710e252b0632e95a81c632ad02349ee9a1cdc444f20d6e9388989444054a3e8e2e95498a8f0713c83ec95d215b1952922b96e841d3a5b1cc8882e662ad3a6362760e1314e8dd629fa112411a5525d479ac3f4ad3981c4e7358d83a5528890c2328923262b76227eccd1e8f8dc388d613556c543a4ada1b74e6224489120968338c1d3a04b569d3355c8dd0d6fd222359c41766635b151e4f5fc5c4251211ec16e81c50a489734709147a942e54afd047a254b11374234a223dba46d12c18c81bb3b276c19bc644dd4a29c1fa46913372bced831b1ba2fd1b2e66a52c7c23e6a0e27323dba089889727f528224e2469a4a560c5dd305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x1800400080000000000000000000, 0x20b32f83d20a2022000000000000000000) :=
  check 9 10 17 0x1070b956a5d1b1ec1ec4b8f67d2483d9c47d2a51eb51418d8a918cc5478534b88f2e60e10b0d9dafc628e21216ecd42964248b151e1fc2d51ea58d8b512e9e9725fc951b466230509e838ae48f5fc941ef35868359c435afca547c667e2427316a5fa3e6e0a75a9061c57f358d87d236494a547a1a8326e4dd4e2942a54a83265071433ca9cae232710e23eaa51eb520e0859aa251e41d72bf0fa119528fa634791a08d9a9d52529572dd9d811eb59fc44182710bf31a64a59a9fb251096094b190dd4d682274e2112fd235356094b1f0e220e224e8888e2b53d9353f471448fd5286f0e28f04e91d6aa713a38a0d831b08c9faa5a091b464e21256e8f67d2fd1b0838d95ca50a738a3c1e4f6b98883488938cd420d12fd4647ea948d60cee0a183290a592a7407136a9d0a2a54a8f0739aa34428850e2215128f2e66a0d73710a3c8b97ea326d92afc0e3192fe52041539073d8d817e6f31232a9304a5478a1846d0aa5549047f11e1f4f61531152983190274da7198afe4ab507126b113681f622714793a5c8124ff1b1c49d448448795c93a7f528a70a73891b1b069389fa46a7429ce28f295830504693e861ac1f64a2147d1c56a010a439ec850137a247d52aa51e153254147101c4ea8d9aa4b11152a55cb762ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x20011820100080000000000000000000, 0x20830a81d2482000000000000000000000) :=
  check 9 8 17 0x4cd0306d2951651c5c4151a3b53a30425d426d0f24bd2e9d7290510372a0a3ca2c4e9033ca8c394f2408da9752c641e5165794610f0328c934b8819d43c8dee514682b14e215e6f25d030fe8b41c1c57821cd208745c64e2e5294954b91aad12613a0eaa322d4a3f49d6094c62860a8d3a58840a8c8b52c642561a948394a57ea8cb128852b94ed8cc1d061033f9530729542072c84fa534643eab46287d528694e85286d4eccd07419ca14a72ca52181a1c2860e56a5441d2a485113e838c651156a8d2e390ea46c25d3b194858a304ad1262b4df0714607952a762f010ad092750a340c92794ec65ca26b0353428f1b3fa4f07044c84fa4688ccd493a4d3a97045c5d1a242934eb048d8832730345a4e0494e8fa751ac41cfa103729253a795192f072ced2727233034ba960a146e507f2bc3ca8c24e7e9792a4f07028cf2a51d5dea19262bc3a8f29d2b428cea3ca95cb1976d042c632255218882227f41b04898d823288b14ad90a5c5098c28636163358ca23039f825e7f114345684ec150d2b643039b82c65303072bb4813fa071b13a18a971e5163f43cbb49d39507338384352f21116631fa1f61a4cd274e90709599abc971fdca830fa0fb072252a24e894e83f8d695060c44e535ab52ea39d8394c544abc4955a4e89f9b47d62a5c286a663076a255a4098a2226b3ea8e5e1da63112af50c224fa12afd6095a4c53b0303b4fd9a9ad122058283a8e2e4f0a60a53c98c934588ba0d5e20c27ea53c8529e64e934bd2e0e50b183c34a194a233f20a35c5e067b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x20011821000080000000000000000000, 0x20830a81d2582000000000000000000000) :=
  check 9 7 17 0x2362e15e6f207077ea5423288a8d1a4ab14698f94592a0a55192b4134d1aad23213246a0d8a7e9ca52839606698fe6f2355a2b4af042a0cad41d16a513d4a8958298a7a83ca548d415cb4715a11ae5519df2f041917035295a5789507ea548d2b682a544547171037a91208d7ec5d5ad32bc6c2554e0fe83589462bc57a0c630b12565303056a9e2ed33782bcde9512a106af37b142066f4aab6222b456a2c0f295538952155ad325c20e714692a5688d11625cfe3bab5a6a349c341e5ea069c360af54a98a1ac418234d70362a2c9734c79048c0cb61852e955287e8c5289ad5e49410705698f221a8357922951fa1112cbf52aa50d3389128d51a045389512a52ac48ca9c15d4a0de953f54f172d846d06a5458829214abd4fd12781a4246d2aa5698fd22240881868f57ea541d5060d6834aa9434d124aa35468f08bbf441c352a8288d9fca34148cb4d621a411969a260a8692a21ad37aa8cc540862a5c21b0525562d322c3883d4be3b8f5a6a34988510ab1093c0e0ad325c8192e0973da046d8287751b154a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x20011820000080000000000000000000, 0x20830a81d3582000000000000000000000) :=
  check 9 8 17 0x9303d9fc4151a8b40a1a4ec0c1da9d448890ed4ea5cd618a1126b5291a54d4c46c34112c508dc5c7a0357a9133d54a94d6810953b4fe11220e4493d0245044916823da9517052a265aed35a75063b40f26b14503070229e48d1a5da40a244e89146b1448890a75121da6b4a8115129d08b8f4d6814191aa551876a5406137c6ca3448fd5092aa52a47a87f41897c6c29451b950524c6517448e24347f4aa75a6af24e2bca37c81dd4661529030fd8b9ac7e8a145881a24fe870e576a8c394465daa33f51252b4c50842a1c4f4595e395461113b476c5d4689295a6578d89340c4ec8b21c21c6b97a8d0327a5c8d07f1ec8b4b8974a83a9fd46d386821e3286cd414d0e464266698ca1c9526f219ac0ced0d24350941e429307f097449b66a388349ec970692da252a1a4388d2ed51b4d3aad14640c3ca8dea5782bc7f50bb4295daad02326d5095a85255da7a8819fca33b60e0ed4150ad30797aa8caf5295e360f24f03b60f1b4190712606499fc1ea83428fa56a8c4aabc233314288ca155a4a8491fcf67cb4e1a07d27bd50d03b4f2851f5ea10af552a8d1e0f70510a7d04297ca5518a581bd408538cc61a8392620ea32bdda5283b62ea32067b076c6cfe57a070704ecaea342a95ea8303f9b55a2152621a9382824cbe71254ad0ad978558b9edda52b4d3ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x20011804000280000000000000000000, 0x20830a81f2482000000000000000000000) :=
  check 8 8 16 0x4397c4ea530910994afc17319425ca9713a2444aa76127295ac115a4ebe412d8d97210934cb53b2f5a97e0855f93b1b2b51212786afdf221a1ec3dc34e242912ad2fcb94b85c9ac2765ef713af915a971ccd440e0e45c468855f95a8909a5693d84b06360952ba24c11830315a255829711b07b8d945195f91a858692b434244c6970bf4a92212a8d2b612c110d99848ccd2e254ad0f777a4309435832f39810583a5cb27d22573110f941ce23a8e6038c5e5286be4895683e62e09194c0e1a711fc7510d389cd821cc1c51a3a81c49128a361ac1088c865a1c5cab94b8468c107d92c251141e52730734690a2352a2551210b3f12792a5c45cbf07225220ee912242ca55830d5fa4c1ad1a1213ab0412a6122e6b2b8fa8d8d81ed12834e92e1ec7501ec93192f8b27d0466432d0d6f73ea5d72a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x20011804000082000000000000000000, 0x20830a81f2482200000000000000000000) :=
  check 7 7 13 0x40c1437a549fae44592ebf0b98192e57845a0412e8b12e9d82ae42752e2773f2960aaf40e0e7b2142255e4591a09d3d9c52e0714ba4e734357ead11a4b9334de228390710286abc8b0ad86a5e761129740c13a714b9ec38c1e42041ae4ff2704ec85729712786891369074694aaf07b2f90621a7b5c94f03828234e64eae4a704360e5b1b47a39abd2a0849c652734357ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x20011804000080000000000000000000, 0x20830a81f2482202000000000000000000) :=
  check 9 9 21 0x21c2b582bf0618295c889478da0e0974ca0eb54e89fc1572f70409c52e2742352eb92b4a543907111025cfb215ac1ce24ca04c12b50d5f84f182b5102bf0a54e9729735836a041b49740ad4af2b4232975aa7488ae5ef3306b6082951aad085608f6b58d84697e4bab61a08d7bc14a116a4b9ec46c3791952cbcd629446c6c9782b05726312e0869c666486361425f9360a81043a34bf25e66415ef118383e456afcf7a1ccc25c4bafe66395ef071ee2d49491156afd831ba38609ac35a5c0814697e6b60c6c3948ca846f838b92b52ef705784f5a942712fc998395a05ac860e710c6a0ab52e11b110ad90a8286afc9129d8333979cc4e8ef6094e568b91074bc64998812e49d8b91b07140c1cd6b59084e83eae440a9e227b08d5ca1a50c2953b17908b9256b58db060a03dc662241e36b50b5909118da32ad2e5ef030f63e53216b212fd82085a3a2c8dbdc2150d458fa30503339285aa147ca660210ab50a786860ad4a58da2cc60305eeb52b68e80c6ca720e22c25652b56094e571162354e50a06063dc1bd5af901d5ee6f56890c456a222855f81330988ad52b070955395a1ac999eeaf468414da46d2a2164229c9581c456a2148d5fb04e69b0a714e2d457c6dee7b888f909d4bad53246c22573172bca7029e0743a391b458a53f95e14f3704b93a37470b92b94f1727c1429ce614a6d234e5578f51731b05cc9d1b82d1c9ef70af296360deb9448939ec3de731b7a9ac16b1b309020deb944840888ad4e7434da558283 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x80020011801000082000000000000000000, 0x20830a81f6482000000000000000000000) :=
  check 8 7 15 0x234ad13a850fd4a94a0e2ad2251a15a735f846a54ad3f87913a7b0714694c4093a5cce41d55a4684dd1f417e9867ea30969e60a2e45892b29295ca8689517248a367eaf0530ad1fab9274de7ba581bd4e5c95a4341c4daad2e57e7b0a72e60a1052a2551a104f211ab908d4a8415cab57e8f398294de7b14a792b4b12555e0f57ea541d5fa3f492a1a4156afc7ea0a8d274b151c9c4492a235722b41c4f319414b972827507437a84acf43c8399bd2b297ec0c085254e23bab4e640853c14a5a1886a540e2739290d4aab4a53d84161a8909d7e8fd86a544e84a9852786ab546d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x80020011801000080000000000000000000, 0x20830a81f6482002000000000000000000) :=
  check 9 7 16 0xa195c12c6f47a9c504a67f083a568213ab51e42944eae60a7ed044849d5c93cff1b17212aa509d589ca7e9cc103195a9721629d7a9ca7e93cae1125ca74fd3d54f0303f52a58d04de8894aaf25a2d53a07125ad55a0295ea6392ad42bc9e832241356a418711063893d0346ae429606a78285a94b3f2140aeb51d572539cc2d4a52163683041ad4b93691a7ec0cf207a84692d5b4339c6d7e8b0b55691a5c8829c4ad4e9120b6811c45a907409cca5083bf47283a5824ebf82a5449dfaad0ad8cad4b2016683257ea544ead43bab410d48c152b110794a96a0bf82a549d12ab50b5389128d27895165228110341818cf23bbf48d4a84ea0c795c95aa52b824a9541bf44ead4ad0f3110661843f4c295468ea4e89d5aa042e4952b64e20a952b4c2a53fa8c928204da4ec656a7e841c15122047327afd4952a24b190735f93a51bf55a046a061a0a382a1a9d8c820632b53f57e7108146a244490a39846bf50d3891b1468b92ab4ae058c656a869fa429c44151a89004e904b7394967b1b828b1868897ea54929255883f53a392954611afd4aab4fe2041cd5a14a9d2060a13b05255fb4304a95a6f8693a4089d214a52b516102712569510aad39cbd4ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x80000020011801000080000000000000000000, 0x820830a81f6482000000000000000000000) :=
  check 9 8 18 0x11f255a9217a9fa5b25a14a6b5694e1eaad2161a036a156a8f242b9a182e51a5a9ae3618497112539e4bf037ab43ca94c214a5a9ad2eb999a2c568d61ad5e1098897e6b8d853ad4970f54288d1d5727916a102711adca8686f56afe662b4b517e5a84ac44d62b4b599c6c4696a4aabc04aabd032ba19def74d9cc173190b584a32ad928bf7e88d972fd465ca11b869fb050973a92aad08d3f52a2545ac955b098892521a10d82bd483ae4f23943b8e63cc357e9521a25705395120fd3950d269cc71224611ad2a8d27420a95469ea5cad502204395fa41d1a9511aad04153a755a90218c83bf4f2b952a8c16a718284aab49292b0584844a8cad7e8ad0fd2b64b094654e0ad5aa3c4a64a4e82967e9d7ac65ee08f889cc9694a88ad414af78c92b0513a46d4a29452a752d82bd64224a7ac15f22c42b64ea74b4bf1255690b11044a34ae12182a74790e69553a061ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x2000000020011801000080000000000000000000, 0x800820830a81f6482000000000000000000000) :=
  check 9 8 16 0x16a6d0b536849d0d5a8f093296869d0529b51e14a25aa5479b42c52620d4a14a6f9ca75ea4957305093bd52a5a9ca1c47ba3d29369720f2b90a349a5412a795cb95fa0b57a9f28f2e55b0717224e8f909de0854595e699b4ad05fcacda90cb56a11e4ad1a7103da9d0228e42205129d20628d3ab982890893c14bf36836c855a8f02728193c0e0a20d6224c2b52739296429d7a881d0c129279c51a8108b5fa4251817f474585f95526712255ab972c6426d1a24226d6b25094c0d0247bf52a3bc03ab4e5a614848592852c0dfa8f56881bf492ab42b642779bd7311081ae60e47823cf3034d849c47bd50ab1414954194622c25562568ef45c0c4e858c1cfe4588d2555e8312a0f6712fcfd4955a53b4cde34c8b1ec8312aaf0833c8834692ab9041abce2206834e81ad22f54aa8c0f69551afd02034cdf2d44c141214b9e5464d95e81a548524a428a34aab622112af14610569a8d12257055ca3408f829c56208d8cc15729d030a8d032fcaa069699c44eac5212fca77a91a1727b29dcaad0b13d927578d31ec0f7513c90246c9d461332dabc2b51ed30552ca8cc24ac9f9ec539622355a8f09d56962d341c03f47cacf2a381a5409547c0cb64581464abf56890a56539c4ad254274de7f0e256a5c254f6d358a15270d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x80000000020011801000080000000000000000000, 0x20800820830a81f6482000000000000000000000) :=
  check 9 8 17 0x1a6715fc64da07149916479b40e23a9ccb54a8db09569df250bf28e5a236a346852cb57211a49a6c46a8c2668b24ce2bf56b9405ca4ca33ca54ad8382053641846c2546950e5928929852aad0e55f84aafca551906b98dbf45185c9b4126b138ab5ca4e8a30b951afc8308f1e4fd23507818fe08d84cad46934ac3417f330bf69a3c5fae6561ee6d17e5192aad2e56a2b4a52362fd0951a5414e9326ca34a95a5cc0dfa1255fab49590328d268d88da8c935fa561b111438d810b25a1c6d1614e5ca3c23cda11e6d8c86d41ce6f71fc8b49846a25251113987ec6e4a4ea548393ab951810b1b52a3c2d63210ab5929c4890b5294fd4793aa724a1ccbf8d93a9569811e9528d3b272e44e85296a5f2c52a2d41172b34d4a34d6b3d7a827682835cc6c3d4d3419722366d274a79591b11a11a713d6368329c28c9338823c9e6d0a384a0469a4d069d2e64f198185f8bf51a547eae449ce25cc65ca2568d12a9b29c4b50325ab92789d53a0c488938a711b1195c0d1e83a4c2964f4491b49d254a844a353aa386c1428c4b97e51a5aad08b3684bccd5b0792899a2c4e89d58a5a8312e25e6615a7f23c9793a4c49d1a5682bafc11b0949e56934aa8e1af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x20011801000080000000000000000000, 0x820800820830a81f6482000000000000000000000) :=
  check 8 8 16 0x16ab91fa72a548385a9c48d84ab44e96a15f0d39484ad52a2d4e504f29a0e835ca04123337293a434e55c8e5046c1ce63f830ac5a70d4a869c9407b1eb4c30a352b0d08b99b955a9305c869a6d2a7bc6dfa0e5359e4369ca7bab632a50da12d5abd423516b98da4a4949f813b438192e57a0e6f21090c1d5e7bcac4a8f741817e6d8c93a929c469a556a0af35a2cf75cc6d0202161b3f90c1c13af72bc9790cdc838af0a78c972737b91629da72b498f746c2750a10b1b4595e69c8490869a0e37032422bcd38da5441883a0d2e0d71b4ac8dc1d16b952c14136894683991aaf2e44d8a72bd265fc341272b57bf52a4143f516b934c8526d4a1339286d0da7323536955a8a5494b503aa4e4a11e75698855ac842d536953dc2561a2672542afd5b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x20011a00800080000000000000000000, 0x20830a81f7482000000000000000000000) :=
  check 7 8 14 0x21632ed46c2350224e6d1270910b1b47b948b8449e4858dbf44088908951c3517768405131b0ed86a2ea372aa40da3da1636b11da46d4609f95e369900fa611c473478ca120b639206368f368444e62847d47cbcf73dad415e1a8d80d3358ca1a49c94954784350a53116499c48f16a959892704cad6228f0a393a4cf73d9110a3729c50d255124242c612908db2f13392c352ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x20011800800280000000000000000000, 0x20830a83f7482000000000000000000000) :=
  check 9 7 15 0x10289112ed20e11e7744a14205ea17d1280a341da4790b0725e4a3b5218688b88d40923073e5ea7d1da12176a3d127a8f624d0d083a4e1a7b10d3e90a970e6242f94790d4b824df28f3e87d23d0a69086a5cfa42aa64a1ec97107425f23d92f290e5448f71b388389123d12e0f71b34913410613a8ed25ce68d4aab47688ba22ed94a36029a3c733e95b2507323e4a7bc447a92a22c731acfa8108f8b8beed838ed07d3a9ee814ed2e12e7312a1acfa813dad424d1240847a0493893cbe3286a22897691102fd1e0e44a232b07992c3424e0e44c5c0573f3d88c9ad2e13345c6413d163d8e6810a5d1e328bbb41cc9738a4e0ee53e83de2259126e507325d020792f9662212783a232b498f70d049c1cfa24cf2448f6fd079a582fcbc4bc961a03dcd67f058ba22ed4a812ee58383d92f4b20ee507bc84c235c1502889f48c9173d81ed03198392e88bb56a0869d473a39da8f10d3a8e28b0fa3a83eb950d28a4c1d62211c49e0e751f5264a9ec16b2143483b94fa4aa5c7e9ca25f0d3f5da889191fb2721a7e9849721a22286944769d4d6a99aa255ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x20011800800080000000000000000000, 0x20830a83f7482200000000000000000000) :=
  check 9 9 16 0x5484295e8f071ec25290a3e0e102912d4859982d4b68f318829da23d1b72c1ce6f71471024791ba3851dca715cc1d3b7b888883a1476ab61a4916a2143e8d6b52860e4ba0488827b960e0ed16b11434d69756ae6662b41ee228487b5a9110a990c5d077682160e5120289a3836ab4b53583dc944287d54933077ba3c36876c5cf609efd838971b4d6a1813dca929fb0703b5114b94e7e1115aa5c89978549448983ab6660272ed8cd1dca46c1c095a268f077696a8f7bae4c604b568f72f05a9ee5e20e6d0ea7b8b91141cd6a3c6c4b80c72f76a5d5a428ed445470eda9a152f25c12f25889daad83ccc92892bb5ca0be855481027d83b948d0e583a3d724ac0eb2b94a230725c134e27b56bdce68b03dab50a8390709556a14b91119881c542912b4b9839cdee0f77e9c40e5839f48d38ae48507b41ce61ec1c411e7e75394c3075cab516038a05cb07107107729ecfab92c485020f41a3c94e602dc6676e55cab52e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x20011800100280000000000000000000, 0x20830a81f7c82000000000000000000000) :=
  check 9 7 19 0x8111144bb424b0d0e6e504582a25da7d1fa1da933d81fa93399da3b11c631fc3097c3b5267b838769fb4b44a541ee0e2321151283839cbcf74b11982ac5da9d04395cea2433b07d829da7ec5cd645c2ba0f2b1ec77bb495bf64e031cacfa76c1444883ca656fd30888c148ba22fd81a943b41d47b8ca7495988153358dbb446d177ea229508bc6e6a9d4487d1051e4e53e8414c2448f6817ea549d2362961fe365893a352262e3dbb60e22eed13a152ed3a8ff07116236e53a9fa358e417c6b3e8289f4891d53a1d4839173aa741ef3b2f9f5ca76d041fa89939ed4a8310d9288c9ac93224830939da5f07729110f7409da4ecff0724288a252a119969e495102394f2ed0e590872d2e323d8530f74997c7b3960e7d529192228cbb44454b2d052c864a3bddaf710d2081c4b693242b183b955a970f652841c6440e220e5a38e4818ca5c908f788828e7bc94c28182824a398cd1dcb072228c8186431920e7b0538ccae4a18c409ac289fcf70d67b82843c64359edcaa53e8712320ff193dcd40f7194b492144d641c8cc0cf23aa953a0e54b845cfe7b9ac649295207f579ee6b1156872a5c4bc450546c1028f95a948d8a1c65ca44553070274be52d0c7b8ca232f232038a04fe2b8d60e2b43960e18d2a359fcf6103391d51152c5ddab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x20011800100080000000000000000000, 0x20830a81f7c82200000000000000000000) :=
  check 9 10 20 0x3952e7d2244ba748d09e09f1b2bce62622d4e543d1e0607d728ed5a91a790ea5a9ca87998b5394fe2d44151a51c50c95da5acac0318e4fa4ecbe328d9050793ec65257690237b95037bc1c40d120769ce37531cb0383836a84838fd5296a4ec0cfe11781bf4b5539ec152b57b81ec9eb516a35c6c295422a56af7318285ee6d036bb4e57bc1c7b399290fd52a841113ea960a83ad6068f07f389034b8de2226d25c4ba945a82798d2e2243b56a2349aad62286a5c4ba96672f40cd610331a941cd03368278fe713dad436852cfc0ed5acce3288cbd0335a5d0e04b92e6625ddb190972cc443692e73237037bab43949d4b89d23512206751b48d11776ad440ce57b8e5588e42d6425885ac0cae1054e9ca3ac6c2c61a72c0cfe276e540dee4f838275124b9acf608b8da942b8e57b94c1ef1b9889d1ee416068b52c6421b032b903395ef0747a0c4152e4483dcfeed07b9fdda7d01e55f2b82a343a886ac47972a0a9d839030973e92a2c49508ccee1a90b944364e90c153a092a5e7e93b95db07098c1d4a1164b9f441d2e3fa06a58287f4abf4f607e9cb0781a7404ac3656fd4e9cd1e16221b070f683ac4ff27076d060e3dabc88a428cbdc88816e0eaf4aa345047b2983ea9483b95ee274a558a5d5a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x20011800000080000000000000000000, 0x20830a81f7d82000000000000000000000) :=
  check 8 9 17 0x1178dbb47687188a3c11a8f8893a07147cbddaa309b1ea0e2574d8b6870ed50ac4958d8588404ae872bc7f4d92b1b2753222c45a751b2555a4444be22633b481a2c10e3992810a4d4392a6310528a025496e361c5254050388d1c16e3624a80c449e22cf290840e224f4395c07acae8f258c82b64a38cbd0388bdd1e405191ea237014c8f54655a4b08ba14998dbb49e92f3dce21328f56c46626d057cfe36284ed08f56c465e4444fd42569371b2320954ec84a356c5cfe1094466a2228cc85da15b194e9032f223037b9ec13612543c14f53e9da3d48cbb542858d83dd364ae0a6111615c9fa1ca73dcc31920a15c49442a04af058dbd410a878ca851e0f283030c451e25f1b1629d8c84ec651b7a9f546a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x200011a00000080000000000000000000, 0x20a30a81d2482000000000000000000000) :=
  check 9 10 17 0x26e809062033b4c8f66d13321050d1e52870861068f206769508f3d9662f8479373f136b307d8c881478f6a59dc1405726a1d4a4089b0f543a968e1ea80a6c276027a9ec7aa024aacd32e50474faf78c81f4da98966f780c4409559d1dea0a788a3deead11154b1c0fa795287ac140753bbd60a9929d3a0449e5faa507b8fa762e11629d2a72a755a5498e31d62cb0a78a89493a12b2fa3d6aad04ad1e5609d38d1e33057b814f1f82a74a52b48d865a049d31e2e47d321270d47c65c5c9953a55fa1ec4ea94ad08f8ca3e10541c651f4e94356a2c8288d8f61d597053dd3a991f21fa9d31c1c53a5692a2544e92ac73dcde21a56a152652a3e7608ea3e0a85052a3e0a43a74ad4584350a5694d3614a6323a8b1023f54a3f52a568459c4874ed1d96a708f458873dd3a8d823d175327a2fc6c908be29c8f45a760a0f28303ca0ca78ea04414de29e3a4094a0958da424196c9b08b3c8718295c1373790bdcda2155a8f13911f1d829ee22c8f1be42206329d9dad5eac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x200011800040080000000000000000000, 0x20a30a83d2482000000000000000000000) :=
  check 9 8 17 0x2321027bc65ca294f707079415ca295ee0718ebde0e20af788a3c233077b838c5c7d72a22ad03e821e971d729c60eb30e22960a56a222224462a52967477783ece41414c68f07a5a6b1d4152907b4e917059cd4d29d1f499a943ea067208b3ea2f4b0fa8122ea583c6451e7a14a7d14a9d8095a9a8f706b529667d8283acd44f60f4b205058ec6dcaa3056a0ee50404da8147c64d646c988234e21be630183c744190183899a04b98895b197b8276205ea5c8ccf68ac6e0a1077b8f7569323dc6c41d5a4c8f67304c9ad057a8444da612841bcda83cedee8f4d81f516e5172974542771b45e6245e2a4b89741c1f52e2328ba3b4b4260ee5454efa392c2371d2321dce29d3da2a4b8f72327b25cef56cd425e1241c7b7b82b4bf3772c4546c508f4d89d0812dacc835ca324ec4ac9ba3c64206564ad66b98282bcec2166e8f22223c8ca766a8e81ec972b4460aa36288d01c53a8dc245691b1151b153b778235467b84aa6e22c54142621470740d2d058eae4ad0818e8a36282ccdb3d08b3c9471d5c8a31468d1b55a4753d314ad0b98e95a46a8e2f19728254b6830909e49a23237d1c4851926a94da56a3c4e8830e29d4089d52a8c1027b82809a4b829b4814eacc121269e51e22f218c91b0c58dc744187114a9b1bc838d87120d1e8b9b440881388409b5062954e9d82a2deac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x600011800000080000000000000000000, 0x20a30a83d24c2000000000000000000000) :=
  check 9 8 17 0x12ea11ea3d53253a743c8f54ec5c11752c6c45df2295468f0f21f54a9d7aac414af58d845df210a7952bd59649b1c3e47ca2c9d65b148c88ac65ca8b82cd3a1073952d0412f4b0a541c6e32052c65071b45a2ee55189d04ba766b1f09d8cc5c7d435968887928417d1a13b4722a236225b52a2c22d1a3c93aa708945827567173d84ba241ed4a8aa2c295164ec5d971f7eae42963e1ea954c849bd486a54a553842632a32e51a0a57ace44694152c7c24e8dbd546994249308b868996294a4ea9d0618a9924c395728b4b8a52741e4939ea548913a4698a0838d93af552895bf4753149d5ca2c32dea435462369527446ccb4ebd50d59a64040a36564da567a2340b34acb6714ec649b254c57bc2408547a4c9b2d99624c49bd416c9b24e7a86a545ca94f20934294a9b14a42a2d06a7a391909d52966f511a1d48d41823cbe41bd54a14ae52350d5ca2c2351262862c746d0b3378589345541a75ea86a647a8e51ca93869113d50d4a94a43416d3ab323cc721a314952958e7ea4cde1261e4b186bd45ca94c505c9c4a24094a9d41a9e761fab30fd45ae4c5053bf44ea54c71fab99e8c762b2c2354611aa3448a55cc6414a6d476860a327a0449a3c13e76295169d1665894acb418de2cca31b432cde11e6d41a94c518b1d166081518459054a4f419229d8dbd62ec1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x200011800000080000000000000000000, 0x24a30a83d24c2000000000000000000000) :=
  check 8 8 20 0x12afd1fa46d8a58a6cb30b17c842be58a5685cc5c8bc248fbe5ca2e4244c78b94e87172957eb2c5293a8b90d043a2d3a972855a1ea9d29456a8562196f563825d3a52bbc7b8478e2793de0e0f28b043a953b176590d22e0ea8b52a748388b9ad4a7d5183e84f4da79294f745c1c1b516cb50847672a31c409b92c7aa39dab41ef1d38838c7d960da873dd5a8b4bb957208586a747b865c756211747c854a03a93d165389a45d02a52cc0827545a8c1bce23aac4f74ebd40f2439ee815c824c815cc74ea3dd0a116b952b9422dea7287aa748529422ce2116754e9ca42ab4a242422c4eac4a39dbd41ad16e549a5c4263a8a822d0ead28dca8d6088dae483a5c102116814ea950d6093b4bc8414af56085290972996ad4685cb952ea30a1568a70979a94ead4583051b1d4449751bdd8b19 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x11820000080000000000000000000, 0x22a30a81d2482000000000000000000000) :=
  check 9 10 17 0x41a064a795c94a6d04e5731741a748d063ac50a2842bd42b92b5ca2b420d3a50abcb922cc752823572c728c5c966970b163c5d262e636ed0b97289d047dfa7d1497ea4dcab903f5ca7d5c93a408264b93eb964eb34b860972e50c19289d167255cbf52751813ab328e02e509745a2e22e955c93afd5780934ab064af50a1418de045928de95608102e53e87d45d2a4ea0ca31498ea4a935cbf58e13a930fab324e2430d5883e61a7ea558222a93bb5723e51aa304688d4093a4716d4610d4a9bc9945d66af07d9388d1e5da08d4593a3cae5fa3b4254f29351b1e560d6a52bc8b8275ea7d036892ce4faa0d4ddac7588409f4a50fe0ff3b63a4a8bbf431c7fa98c78bbb57245431e4af521aed092bb4f535c5d0157a0c1158ba55825c88bcadea7288ba94434fab10950b72b31cc28a9158bae5da1fc4ab04c54683cae4255fac151c1257eb04b927a04908570628b1f62ea50e531ea608152ce62eed41a8c8a8172fd4a9ca4f456764e44e50753769022941ad4a2724f76a0d46454418def522eed57ace370522286859a7476ae4f25190143420286a74b999cbe3e3b5091093c8ed42546b304eabe02a510a0f551c353a52b044e828dea850af8b9da9d86ac41fd5a12f45c357257880a949d305468d24e274a52b4f50f54e89d5c8c156c3666978c83b4feb30ed4aabc2ccfeb10b3578c54091ef91ca395725784bacd0e62c0542ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x11a00000080000000000000000000, 0x22a30a81f2482000000000000000000000) :=
  check 9 8 17 0x135092c9d1e102a32b5670911e0f68b7a84654a7d254b3518a592c142348b5687d07b3ec05021253e827f254d9b4369ed5b2f1212424dd321b552ad1c64a80ced1f1109356884cad4608d84bf422e222ce12ad3982cd6b11408ad2d456888890c45019d9556a7b0f984a0b2b47afc23c1ccea4282d6432f47c955a05fd1ce697a349a8bf24e561d51f1904a8fe3a90b2b3991e1273709342a3e332513604dcd65f2523a5688ea14df2b47902b584853ab41671f4a93511da381d6931d46a5e11b1d47cad5b097e9ea23e953d416a84c7d2a0dab58c8a74741c63ab57aa04369193d56a26c4dbd525978235271d0b536a3a5b14a9b95a3c95829e3f3d4492a14ab5049d6b4390cec102955a834cd4a54754e4ccadea9d82b0447dfa3b5524e94a0bf14b2b92a330558823e9584bf429c97849c2657254aa330502566d52c9413aa597840c7497a7656a782bd582c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x11800020080000000000000000000, 0x22a30a83f2482000000000000000000000) :=
  check 8 9 15 0x7e8734c8435027eabcde4ea542544aabcc128dfab90fe25502115408fea376ad415af903dad52a44932ed51afc3b43fad60a285fa20eb5518990951ea7f4e82e47b4b18502b56082d63a102b576c1c1da734a96b05028cc139c152a28c815a8a31cd5b475fbdc3e93a0419f4feed22e23b4b7bad440839ad49586f2d6727f76c160e041bb55e3b40738b9bdfa052ce4df1776c1452810e4ace6971776ad4ff073d8529f414b0776a020a5839f42960eed82a0c1fc41d1c1ee97177691123a81778204b641c9deeb55187aa745c8992566f4a84c91737a55ea729257bc149c84664b097792710305445eeb5608a305aa8d02f53f4254ad1f666254ad4c823a8193a8d6a182f512560946e5222ad0a5b04ad2d841c9d46b5a3bdd7f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x11800000080000000000000000000, 0x22a30a83f24a2000000000000000000000) :=
  check 9 8 17 0x3d47bac488b144e81fdca63d4dda1dae531deeb93bc2949d7789d7bb0452888bdd8a212ef60a34308ed4184e62e8358892bf40e234d2cfe02fa2c7faccae8e4962eed13a0a592c5ce57e81fdca9386163d4c296731776a0d721329520c0a530932794ac942564ab924e04ca550252a2e4f41bd5826287d039c1cb652ae42429592b0412ac757a3441d6214b25628294fa4e83b4e7077298f415c82566b2560a0def050873e93a52ca5aa483082a3b2b396974703fc56721fe0b177684aa3a998d64747d8bc5488a95de4443be4ea541c1cb0152852b960ea97b81ad2a1c44ac04f58bc542324ea0cf6f741d8a22f2b00694ec9e6a8ba22c50953151b1584bbc8c823a46d1cb72b829de2570593a0ef760ad412582bf6a67a815b4b92bf4f58b8b516a8d2120f3251254a92b5691a4b8b808f1ce2e612da5421602a907516d1e39ab6824560afda385aa348b86b5abd5021fac141c39440c1cd63d9f44160e1ca895490a3da2c1852a10560a0e4d6290a54a644d64e4d42360b2760a0e20a814d50a54ad43e842b14e52e4ad4593203ead4858e9fa215cb410495727d399025ac160e07e9852a56c944188393ad46295a3f44664aad308ad5a96d834705ac15013d85ac466212192c158218f0583cedeebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x601820100080000000000000000000, 0x20830b81d2482000000000000000000000) :=
  check 8 8 14 0x4a9fc0953fcae46a10978838b9b5ca568204611c6474b0baa13ac644b91746a4e03ab95267928c1d5421d5cb2f11a126912bcf258947178cc1c2565a4688d25c4ba8cb18c8519633f0632352a25d4658ab420c40a349349d2a2556251c1e1a12e931270794598c4592e938ccbc3fa5446696455064a52ea3728079279ae5f190b157c8c57a0c1e51693048a4e3258a2a16244c9c35c6506a38bbec274ae02134b3cd3e472b3ecfe1c40927f58a54970fe9d9a88698d233941d656a12468321a8ba462232b12b88c34f2a30889c4f2728814a94a971629d9391112341883578fe0bb0949c7f3ca04204e53fa8449c9738a745888b08351954b340847a2c1068b9ca044ba85caa58c886a5caf04acacfe4587f508e2631174595e3fa1a8320e0f2712052e05f4bc1d164ea4d1b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x601820010080000000000000000000, 0x20830b81d2582000000000000000000000) :=
  check 9 8 15 0x1b4fefb1f62567f82b4c6984868e919fd2a24682c2469bed0742a8423e3f98da634c1e62f157dab40fe42c8e0a1c4429f4ad3c818cfe9528f210f538c5d061f44d50a3fab48c88556bed056995c8b83e90a63095214ae8312aaf15a455277a8388718c97cf9429e5f6095919fc23285254df1b1234d83fa0d2aaf111939364650a798280fb23829fc1f60a489e4a31074da32af6e89398c4a90b050957c83c90a938290f2347c42820d5e7d06342a232b829ba166858c8124f28524d5b1769c343d4fa4648cbecf5528435f72708550a1a6ec644acfb50a1a6e850a14a58cb4e2e1fc14b191f8e21c536d30d33ea8c14319699468543838a0c26d2aaf1b45096651895699ea8524e2850a79057946478c9360a73cb749569a960a810f56e831a8424cde41c14508f241bed0a0933cbed468f08cc35f68391952834e1a3c9c47d0a395a0e90a32dd828435bb0708dbd4f24190d465a610d3cbd532fb0fa4ad076e92a7aa320833dbd50734c1ea7995c8420d1e3cc64e3059382f9c44ca0a8310d82a3256b4d0a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x601820000080000000000000000000, 0x20830b81d2592000000000000000000000) :=
  check 9 9 14 0x11934c3c83ac6472b4c9527a0a1cb194ba041cb11469a608997c1444906d302bc95a7178d8415424720a4188351a34828577d89cc15ead340a950d1096e9121f4894092334c34ceea34888321a82b4c8d4ba7410a449be0a41840be420d123488bc6d5e42c15a60854392ad32330708c98d0b0505b0b67f10ed34295e2131934d2e8150a1a0e319053c162edd14ad320a45dba415a685082c660e974eacc2332384a0e1ac9aa420e58c9851545879285074298c0c6574287f0879a9314462e5746a8df625e4a872cbc958a845c92631d4a142c24146578b932264fe24b470853c81c51b475195cc6fb699270a3cc5ea8d0a33aa2e7a83c9c52f1914622a4650a6324ea33c88bc54518a3458f24b9c51146bec3a890c45f64864e28c49cc63abd6460618c91a3ece2a304295ca798a22798bb4e1a1fc10b2384a0edd1170498f23d8bc84857db4c9714648c1e6470941cfb4b806972c662e4cbeda6484216468bc25076e9c53aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0xc01820000080000000000000000000, 0x20832b81d2482000000000000000000000) :=
  check 9 8 16 0x2228d34c34dfa0d66122b230d32bc5df71b08328d1a106a3254797d8519d23d185a6247114ba043a6324d875254455d2fd48c6987f41bee36106528fd748f48ca5d02a143421b4b484e98c89521b230f241947177d8939ec3c89598c5c1e4fa4ac8c4aa2efb3f5a611941a46814ba7428dfa1d2af038cce2ea34e91948d2e204122878b88cc5dd251bf4f50f5aa87545d298c840a14977ea74996982bdd24aa042555e1fc97a2ee9255a71b15e15f1740be44a815da71774bf542b306121c794587da3418cf2a157850c84459e445516a548cb3699152cc0c7159787f252a359a2ed31668bbf445e2a90a321bc8752bec059c5e6f0950a4648c7d22f1506345a95f62bc4492f484c6796995e3603d63315519c438888c9c21cfa7991a5c242978a9273dbec4a824e472725e22149979e44f64659c44c211693cbc28cd3230fe7b2529703aa5d464aacce2d3868225f64b9e40eb191e52e5191907f3d9234b8972548559c3451bf5a6714eab41d29d2944353aaf8b84364a79041d0e471b10d3e8464e25f15aa53ca8c264fa2331741abdf61f71b12a102837d9367cabd4245c15c9a6d22e9510e0aee98bc5415a63428fe2bacc2bea62851959a0421542f927423285368858a85095a5752815ea58ca8495408938959894b174ebec1f47a22a7d254c61fd0e2743192326693c5cbe858c8455273b95a7d27424677389235685f49e2e43a14f30d69ac422b33988223178dabe46295fa1ec3ea2cb31627492aaf1d28c8a53a51657bf54214b1912651cac3ec8c2132f99a1d2e056c564609536c8e366324c24e668b050ac646af1334984365f3343a5c1d458a96325694b07598c551217c1e666874ba8df6b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x20401820100080000000000000000000, 0x2083ab81d2482000000000000000000000) :=
  check 9 8 15 0x49c102898d92f052824893f1432f27843ccd2f19044d0e3611b05458834b84aa0d46057a54fe4ba8491122a315ab191c541bcea4b84be665f468a322c1e52e8d12e9d498791054b85912a82963233cc9c22a933ac6421cea8292a8aa360e22a7946449cf27b2341153892b2921e6288a5d5b0d0225068ad2cf2438828d66320e3641c25512912942b4e27ec542b8751f4be1023893b354483aa05112c54a835181632335c9c44a0c6f041a8cd6fd0ae8d57c5c102891ee0a4a824cea7921c41482ce5153184160f5341c6d160ff230fea10fd378812860a835786b1fc1fea68308c9c65e91a4d2e22a204911c6327ed2c8a8224d681131449c62e83056c665e4d6469751b941058dd1cb641448d0e972982262a8d07952a4620f1146c141e54a8395ab131845e4e750974091a4e83c9d49d22ee544a1c2341f4fe7545e0e4c446a1c7544a549382b8fe7d0f69d2987b8c8889fe0f0507f83822a0b191fd3a4aac50621d27031a9632610ae1fb07464be0fd4ac5c2ab15389d5128303e9c6467ea5d46c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x20401820010080000000000000000000, 0x2083ab81d2582000000000000000000000) :=
  check 9 8 15 0x91a7406d3c9bb233e9270d0fa18c298faa11e4414928336c6c4561a22b0d21a7d0f5214e29d2f9f22b54a1c47ac6c8f11e7d11783a74a541893c15074548a8714ec35baa30fa45dba1069d286320dd82a0c3d8939f4a128d33233fabc3694a0fe42c84429179aa331b91a661c4ad07a97ce249cfa2144c9ec42a955a6302fa14e21acfa5687d52a8cf24140d305429c436a5420e63938829b4fe7d12745417e368531907828214c65f3e47b8bbd506c70ae295263d90d08536c6cc64ca0a22a8dcd4429153e882c552a10aa556b1e8e465050ad8ca7442850cd4da464ad52c6c0938ca14e26e86ea0a533e92a56c365e24add0f6ad2840da633e94a2a6770286626d8da4e634285197c3c94642a95060533e9426d1274eb741431b31a3256a968e570a39086ec561a08538c643dab4774ea4c8d98e244c7464ad3186f49a9e2ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x20401820000080000000000000000000, 0x2083ab81d2592000000000000000000000) :=
  check 9 8 17 0x1163f94cd313282a2e1168294cd32bc6c1eda641a040fd3ca8d2a3e85328d1a6990525ed303cb4ca32bc5e362352711735a0c4a9174188346a8c2bb4d021e4a31ac1ec613c86b51a2435a558ea508ca0cf21ae5e113192467f34c20caa20da64f20a9790828cee448f44f0d68325c4be663fb4d02086b74d72f25448e661fa7935a2ea348a740f2a32bdf20e569a2c1a4f269a8c2348b309a650abd4a0f2a349c2362e88abc8a890a2caf8bb4dba050a15ca630c2a30234eb439aa4222b2311aa3438519a731143218b9320a1a3850c8e4343051cd4c64cb941e4d648c46a8ca18a94e0c67921431a8da7172ba241acc645d5e24279518484f24298da625f19143459155194e1213c90a6369c5c438f21426369869c8546e52ba96360953f919578147274666288c1cf2469a6351161e5a6579ec46851927298c81275399ca5a64c8e50d69328c7934ce29786845cf6d33743f83cc5c99698494d2d36ec84970996983cc5d12838750f27d4b890c5dba714e821cae5396c8ca8e1f5170714ba1e4653046985162242368b72a1a611fb113c88aa24429e4dd43844cdc8a9154590add2360ae8521b271f64615c6b29c44c9e2e799098c0ff3788845a9e2e11a6322c75045c862edd22e2248531848622242578b98516a525c7b3c88da9c8a9fc8b9ed2ad307108d8a9d51611b44c448d9c50e225150e2888e552c6cdd31871115a3a240af1ba1a1c971f64635822e325708b3591279222448e222b111c4d68d8ba8d8ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x401820000080000000000000000000, 0x20a3ab81d2482000000000000000000000) :=
  check 9 8 15 0x2348292746646810254d705939fa8c899c8c4aa45bac704dc8c46c5d02a108d1471908386a2e1f647054088c91a1327d45e46dd48a748d840c648b81f5467182a75063f495035a54fa8c9c52e11908582d4d233fc6c4652e3fa0542b30c7518a30a33e9272712a9d31cfe28c72c6c9389738a230d23607d939e4c64d81f6826351b1d1a1cb1b50807163a1aa399a344561a2cc519c42ea752e50a4d1b8c80f951cccaf2904ac8e128c9331273ca2f230f245912a388b1dbaad04e9e52613a274f3053764606f07928b23a8c34fb0512d1f51959a8636119429c4869f4434fe2763283081038a74fb0d93a32dd5184ec5c1fc26cfb1b8281bd37336ec355e21404298e367d3f87a891d44fb27464f24a86d07f9cc9d41086c6cfa09e93cfb0d93a332345d070563ac410e8d9988ba0c21c977eccc25cfeb3508750a372850902594aa5c1fcf22452a256521c54327024449b1e4e4b9e487a284bb1d4a4ac1d58f2715e974aa364612b91b1c18ea3063d063e83236111499e52f2ba981fdca4461a7b91c9c0b34b9f44ba34a312e3c94a46a0494a8656fd82852851a04f31b13352a0a970319e4de4158e8d025d6672cbe672d212079a58af50b941674b2c54663a966717052c5c753c9624b946394285cb052c4869ca9712ea30714e94ac791a4e32b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x80020401808000080000000000000000000, 0x20830b81f2482000000000000000000000) :=
  check 9 7 16 0xac974e32156c54fedd043a3415d0a79374214f20718a90b436ec84448d6bf568234dd9cc14790d6bf5c98c8383cc85ba3d820efda59e43e91b0511541ce2568f6bf5c9cc7e8a7224dd0dd4851e6b0f51ad1e4ca1d521ec1ec897e85347a1c225fa41d1e9507f838be22279274f7055c87901e6a31b3fa3254a2b070ae359325f031c14d607f3ec1519429b413a8f41cd61b485539ed6283089548f6102890c2ad4683f52a409ec18d52222635ca249d5f81172b245075c97c48a245692a8d09d3880e2758aa245f5ca0c5c95a44afcae07aaa49d41c1c8d1fa8929449dea07554bd4be088ae62a752751207147be4728fd4465a895f81725f93954713c84aa24a546dac172919381c55b152451a1f488a3445512b917245512ad5f98c2e4c25681555e38a744e8389d512b9418239113f4795ca257e7b35a8c46c4cafc832245288344a8cdd5488503cbe5327d588950e24aa242c66e4aa944ab755a146af11b38818cfa6d4c946b11461468b529216eab4ae2643681b533253e8f61313da652ab102c5ca71262953ca320f6790f695448224f3370f2955283982ea24a61e422d123c904713dc85baad3f812a5b8d8319b532b103c98e361627f1e43c98c8b5288aa54458e7216eab54ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x2000020401808000080000000000000000000, 0x820830b81f2482000000000000000000000) :=
  check 8 8 14 0x1ee1f493a33055894e852e44287b5c95e39449cfa98a147b24e3dc156307041e4f0d3e92a1212c4fb0d374f729d529907bafc7b8f75f90e8537441cfa3dd7e41dba995489521c4454e3f83d9cdee0a59098cfa792a4152f783a22dd56a6c0715694a48a360e0f3071075c871569cc0f2915c90756962639391b12e469156eab412e7d8cae412f255682f92f195cafe8e2e413b275c91a589f448aa44a844ab4c61cb1539afc1a552236a93e92a0878c9e421cfa4aa5c3aa0d720faa525c1e5ba4b9cc3c91a875684e95a712e4955f8ee6627422a711e5ba4aab4af091938e61274498c876e9191c506b9172234e6bf2b83e9115c9ba10e7956882cac7b5f9c424ab13e95a14a611f572172874189d2b57f19083578839cd5a8d112569250712fc1d7e6e8dd41aa5eea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x80000000020401808000080000000000000000000, 0x20820830b81f2482000000000000000000000) :=
  check 9 8 16 0x69aa45f8bf3dae469a94b10b99883e98d4a07d58952d32764e1625c9eca592a8c29552414528f6a35c9052fc2057254a8e4efd14a18c9294aa35c843a8cd3146971ece208569a947b58ab434d0e232b934d7e20cd37e9620bf2a820d0f190e32569aa43f5062d9319683eafc834587d1d5cab923220cfa29572b1518872860c7335fa2c12b3f396622fc236668b17ee538a8cb1097948716e82564e5b0e5988ea715183964a4a9844b8f6715f87b24a851f49558b4d5b151194582fcc71909556a340f70538c9ca95184dc9cad0dd4193656ccc5f8b92c4ad9387c9ba5554a8e4b0d112454f75688a9eead4d8589ee539c4892544551eb94184564aa91eead698b92b441ac44bafc1a715569ba0f2ad224dd7cd0c2e4f2698830eab92b42e4c6a57b92a255622e57e8f05c9d4952f8ad1d49544845ab5ba15a795282157e4692e71294893745c87934d2e114f952ab4c6a3998b115a172bf41516730e612a790f2a52fc89374663da8c1626d224e2529ba146a525c98bf4dd0bf469bb1556b4e571104162ab91e410ea556a6cc61228893a8905f8c9faa51322547156a354613f479b48907544a8cf7086a0a8f28e2a1466129cf611143bf4153113aa8d12b90829b62a2743d50a633dac506092a3dea1f54b3f1379ea2431843c6512a308cc950a28d4a3dac44a84ac5488a64fe44418ce2a325499449250de3fa5451c44b152ab5a71b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x20401808000080000000000000000000, 0x800020820830b81f2482000000000000000000000) :=
  check 8 8 15 0x47cdc948a92e5fa0a594bdc94ccd5b191524d9625f8dd1ba9b1062fda73f1a641bdd1e1ba739584aae4ad11634c8b56a946987ba2cd356a1422ca6970892e4ad9f8d352aa66f11105264852bca941852c1458a14a969856a342a51e132a74487d06d58a9c852bcf6830f21f5622c5522c4a9418853db4e7e2c4ad15a5c95289295ef1b03964a6ecf4f75683fc1418cf2829ba3786f4795af75c81ce2271494253192b66620b197bae57e12a1fcf2ad2a488afd363f40db058d80f73d91e42c1636999f632b10889d5ee5891b82827bdcb14151e3dae4445621d4f57baa50707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x401808000080000000000000000000, 0x20a30b81f2482000000000000000000000) :=
  check 8 10 16 0x246b1294fa4a891c9cfd5cc1c152877b88103de327d2760eb1027c7c7bc651706140a2efd83ae60a8314a48d5a48d52054a0e335312238840aa5072383a3416d260b62fa15160bea501d4c2713dc347a894932951d4f21323a9ec4aa24c20ea8d1199783a986467b03a9e4992084ca34e2dd39c2404c9ecc23994b2f0a51d4c242ccd169184853343242a54dc455a20a4ccac4457e2326f132ad2565e22282afc3cab519919ed621bb291d46e844c8cf92962241a6d52d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x2000000601800800080000000000000000000, 0x20830b81fa482000000000000000000000) :=
  check 8 8 14 0x43572970e621a834a9ba20d72b50255625a9cd021e43cad4e534ca986a14548d31a6b5444a9408834e8dd049cf6955a92e20d531186a6434e4a0f2975c93a13a790a91c48a851f488949374978487dc461a25c468774bc2572632223dd724e83d9a7111861a751118693a22223613454352e8739ab4888253253ec45153988d0fb3d65319375024961a1eb050714a9bb111ba10995c452a7a9cc1a529828694252a445ba7aa0449d2b0d5a80e28d25cc70944430846a56230d569090998486b0733891990cacd382cbca590d4150b254e81c5126301ad5a97254c72f4444fcd612e710ae35a062a86a22fb21288bdc154184fa4e9c6c22332b88c1572a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x80000000601800800080000000000000000000, 0x20020830b81fa482000000000000000000000) :=
  check 8 8 15 0x284285a6f58abe413a7334ca3909cb0522211aa3021e974338872d35a6ad16a509ba81069b74955aca4166715691a0717c9cd469d08b5685ac6546286631318ca8dcab984c7c0e6a34e9424cc35a66b92843d443aa49d99b4c508459c53a0a999a2c1ece2732c572ad05a83aa04975c93b4b3590aa38c84d821632a92d5168f13354ae497116152ad908a97c9cc5485747a8c4641f51f255496a0e64ca3d5ad388bec11e1734131a56a94585a93b1959857042cace22b6228d03750247ad49d35c640b56e9ad0208d949851e1ba6315d72a9518375026b18cb913309d232851c91e828f753162b939b964e0d616a8b13aad549cc26612a32124eacc0c6711ece607d5492a569cc54ae54659b952f07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x80000000000601800800080000000000000000000, 0x820020830b81fa482000000000000000000000) :=
  check 9 8 17 0xdd54c34a10dd4086ead4a98686ead4a906ead4a94d91641c35325c86ea044dc341cc834a9bab5106b93dc442121eee588d14e6073888f6fb08d8fc25723ec1f64e054c947ef73ee6624e633d9cc8b2ce1aad054c364a1f4ad2e4858881baa986c95ee1a71501cc7b7d9550230a421bb312426105cc14dd2aa064b0d152107055c905429bb1193820d530d2745c81ce52b52e623098fa8c17d721055a93a95045a12b594a84ad04f45ae4e6213290be9d2b44b63eb951884ca49d59823e63262a38aae49d729ee0e2b902d662b9284e2262a172a1a0715ccac30c355a730614ca0c253052652a3944c4eb0d568713753aa346809e8539a8409539cae52728730733ca22850614ae6621d669986ad5361113aab4991ba374469baad5c98c0589f48b99c3532429029b04a5027d5088b5a90e0e550a1a7521c8698d0a12595ccc1d51646ae49d0c30d569cc2d4ea4a49d10258834ad5ba7ac353242a0c5ca1a88941928dd0fb0d4c88307120d72b52342d4e2dd9487d08d3e9125cc442e5ba7131a8d5307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x601800800080000000000000000000, 0x800820020830b81fa482000000000000000000000) :=
  check 9 9 16 0x75359cc08caa48531b4e4a0f27308522cc65ab4e23331320738c9c48c88c9c5a639a3e2220a1ba5ca0aa386ce656f70569ce625c84c8c258d24b906b3ddeaa31394ac45258684ea3c215621730d5ac444352a21b115c93a485114ca8e0b270853a8b923311285520ae990d61acea7aa3d3626610b0d0f5219ca50a3d529b25cb91115485690aa147838c952b1ca07d88aa55a47ccc971ca2851e95bdd728b31882c9c49e82a90d61bb491ac9d9388515a509d5ef1d16a2b4b92d4f2548dd2e47dccd171109b359ee16ab9375521f74d0a9888c3299982a622409548886ea3cd679058a3cd69d10a215524e92a275722227556bde4f0d0f70ea88cce329285ac44569119987d0e2a1254b97b98c2751e429d486847c657250c164ee5398376524ca2c4447147847c9572630264fadd1d502479ac408b55c8dd46816add94a051154861204479024c93b2509d40b742b4f6f793c341c63a2e41d4e31d04298d53259fb9405068a4f45aa440a2327ad84eb748691e102dd4356a204713753b2708f218996eaa4d606ea064e54c75057bcad463dc568ad2864a1ee9fa0425e529d38c645aa6d6707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0x20401a00800080000000000000000000, 0x20832b81fa482000000000000000000000) :=
  check 8 9 15 0xfd1194447199a24971ec13aa39c872ab472a85fa08754a3c39a5c7b928959cc569463dca41c64a1d4850754dbf4875092a5a88956a3e2a4942052f2b3e623471625a82d54625d5b2907a9ee4a225525a95a8f0fd36871448ad4ba76320264faf99288f44aa4b51124bab62228cad09d255120ea634bccc7c8855888925d5a9386cbc1426d05095a8b214b1254f67c9cc2d5468103ea8cfd3892a5683ba8d129da387310ab107c9c4bea30a13dab52717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x20401800800280000000000000000000, 0x20832b83fa482000000000000000000000) :=
  check 9 8 16 0x8d22211a8c9cb294b90a7d1193a91a11a731ac38be43dce6973ea048910a1167d7c8851c5128f0612f881448909844849a813ec340c2852a4ee4790211a730814b8be458f6691178388142bd48f3882d4d430817caa619384b9851146c352ab50713d91141d2e11538be4318e246845cf67172838c65077b9ce522545492af922e8947893984a925c7916a112309564e07ba5e626146a561aad2322471990895cbc35927171278b83d49f358290b233891911992a0445d024a925127197288524a93126e5254be718384aa04264f24693f49e0e717c84c9047ea5481093c166a4c905256567144a741f4753181ee8b3890307728631d4570754592f330a98392ef79591903ea5e32f7102a99185f1ec1fb153e95a4ea4ca98b883a2e093729027d4c4ad8a845c5c3cab49d7e9c48a915388b540aa5271688925d1541c958e5839fa7b1520449d50238b952b8ca1b2f072bf4a90ea24c8972c64792d4e212719232891e4b508b239ed0317a5808b8cab5121ecea610a944844c65054e81d4d2891ed5a1ec975a9c42a4ea1167b5aa066ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0x20401800800080000000000000000000, 0x20832b83fa482200000000000000000000) :=
  check 9 8 16 0x41c25307388f941d1ea9254b12d443454a24c63d81532547ccc01b4e538ccd524f4798e0e08523d53071ece620e8110a7391bdc0f6ad10a2c51e56a7415a85838f62b41edcb0791bdce604a64e81839c442ac49d03dd2f959ca4ebf40e63f3e9054689d72c1ce2b9094c653a7b8e50e29d434948c646ae60ead4ba4c0eafd9792f8382b6532f4981b54210b1118436a849a21436ad4a13888f3f44962f075ca1a1131741cd66309d568234818ac1c0a17e84148f1738c1cfa7b1077eab572939f824ab9568b9889329711144a3c11536ca4b9a192b172891130d031c95725091256c551147d1c445120879fab490c444cc352f2f05cc34a9888b90b995c450d494ea0a192cac2e61a8f2b406327aa4e29794850c942a4e3114c81c5323ad4c2a51e4cc34e505aa5c152b9279d6a6730a1428a1264714782a62a3acfce506f8ca3c435191aab57263a382e4c74108f265030d3965f0799827572e512ead1128f24b0d0854485c98d2f1110d56811ea120ab97e95b19a3cac2361a1ca711ca4fc6f4795ab98ca5621a1b4ea1eaa94cccc2a499478309f4549d41f4a1309528f235726314207199c65ca8882b51aa90a947ae61a73a3c1dee8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x401800800080000000000000000000, 0x20a32b81fa482000000000000000000000) :=
  check 8 10 15 0x1c4e72b2321054e96a731ec1c4e61326b4ebf656a30b10e96ec661a8383983992e6b4e9c4a17e8509cc132e9849c416b0974a4b1941c1cd0a9ba3851c142056a12a5aca499213054e8733d894cac5aba44ad47059a9c42760e4165607151a04f71910739a6e46f710a14695374152812c5bae986812d3aa38282c5074b08188a0a2c61a50c7cf6119435126ea3c16a56c86227ea1b1f0757e9ba28e0b2b4587c8e94dd0c0ad44a2e227eccc2c41d55a1d542fd8c9291f2fd1325aba6132ba3873132e901c4be3b90a9d51c1442894c255a4a9422c4b5409ec7487caa4b588a6e46d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x601800104080000000000000000000, 0x20830b81fac82000000000000000000000) :=
  check 8 7 17 0x1ce13110737b87538c6423511848849ee4529424dca23ee58398e32971150518f26352a2a3ac441e4b188c5ca98391511a4462a7522b1784b74394465112a8e279254e60ea8b23c9751911039a2c11a6b31a5e5e0ea8b519c6122a49192ea37bad402ec1ce2973988f5181cab13f9c52605a92f352a4e5388f319035ad657110799888d88a54978711ed6a116716e8f2a303cc55ba0e2794bac4c60434b279989842363211a937b897cd5467108aa4d1a28dbb113a89d2c422cc6464e652c72ac546790399272f88a343d84ac351139a4612a614447151ad62efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x601800100280000000000000000000, 0x20830b81fac86000000000000000000000) :=
  check 9 9 17 0x1fcfa71111204959589185d3e9075892b1186c9c9394b959ca1cb4b2c65e21258cbc88c9d258b911092a4c8a72845394ea40a449d0beb191c642b88b9fc0e691204718bc66969390d123050712fa74e50faa558bec456120f6394969d43aa9697078b872a941131b9a9d50714a14ab18da222a60e4d512274222753d9ac41ce258912529fe33177d813a893fcd49288da22812c61b2741c388f62230d44a0e2972549c444d67b8cc5c39632222389acf72382a0c18e0e20b270b131848c9e0b072232386858c342c61b274e8b35285260a7bc6481162409fc711058390539a2a27f1141e4f0d3c81030d92a232741ca90fb9291582a232341b743f95210795a1af710995a1b150a9488e2e59484461a793dc102dd7ba2a84884cbdcb198280bb2d48cd42e8b330a0a0c305409fd2a035becc6790770ee6383bdc58b954a9704461a79275064c5114a89cc351141d050ee419d50207730a22951d47931861086c44614191679082a2cd6308ba3b8414f79188e770b32b8839d63e7ba0caa812763241420e833aa0a45a74154ae06b7dc65078b88b828107273b95422df64193cea8138822ea534c44710ea12f7d9ac7d9a4889d4e28b25c8f10d8888f20c919adf622e7723c710ee4a5067583a0552b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x601800100080000000000000000000, 0x20830b81fac86200000000000000000000) :=
  check 9 9 17 0x13b252d45ab949392e72a4c5a872a5cb58cacc20c3fa4e2e25c25ce53e96a469cc4e9ca93979e44a4813e822e1afb3a80eaa17daa4b3049bed195489759cbe4a0730a999cbe4afb1260ea9122d423c92f197283ac3425d02b322d6af711725e2a1669720c9d72ac43de861bcea45d1a0a148c9c40ad43749a8d1398cbec488917289cc9e5697091308692c5cb433983fc5d064ac1e44adef0d274e5a9c9d170244ff539f850b965f194981d4fea107340ad40ff179289d2d4979791b4fe531959c140eadd2d6560f21bca1ac4fe412242d46f2c65f197d848cfe7906f95825489919e4dd2368386c9c0f2752d48a4084191457906818b82d4e71b49c95c5c9fc8e1b19828b525e0b141c5e3293c7c06ea254b05255f61cb274b9050eaa112e50a54e67f1ba5092e2744ec34e503aa84e32f93828438a760a58c9cfb0f214a6f25c50bee0b2f14a07f38becc239c5e3293839ec04456b2b4649d39927278285accc5482730d8cc14a139c6dee1529305aaa5ee8b1053181d5ee4ec36324695273838548a55096a8b07995858c64a98d886a0a72c6dee1633325295952f7839cc41d3a937d8054d4e32f77d8a5508a12a56a8b20e49c72a0af703aa85cb3337854c44234da13a6f2c5ee0489be52e599c641ef1972c1df6731f649e0e1bb0711a4ebed52939790644439c1c14327398b149c148887113b27273198285a9c49d2a60e83050a2c0b5234d72f414b1279cea622d0602a6572f389629d49bee2e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x401800120080000000000000000000, 0x20832b81fac82000000000000000000000) :=
  check 8 8 15 0xb5394913abdd050ef013a5b389d612f7a5ba48c874c55de7ba8c03fa956a20a7f57d2e0e7b01d502715189504a93b4b82bf52e040c8cfe081919fd6a5b25c13b054bbf4475425a8b505ac8cfe7584a1a285fae9081102b53f4b61053ec644be0a96bf52ea37bcac3f48ba04b13f95e0feb11479f8a543a4694a8c2467172bdc1198f9c4b13f5461d55e1ca589c4fe09d7294e717bc15063f445dfa38c1c07583b94e277bdc3dc873a8da082b94ea3688b8de729cc3f62f154ac1cf6103073dc14d02a512b45e0e95749fc0eb073dabd421843a65222a81519ee22e713a41c4818bce4968509362e732461d2a53949520a819c8142473dc5e2b433f88a8e67b0919c4fe873dc728e55283acfd02a38cc1c8b8a14392a03a9c53a4a9fc3a8d643a2e8151bbd6b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x20401800100280000000000000000000, 0x20832b81faca2000000000000000000000) :=
  check 9 7 18 0x11b98bf4710af779fb151121de7510e3f85f77a948d9ca86a2495c1c661fc3fc1cef3d835a24a50f68707d8c93186bbe5e039c1d2a52a041ccf68a912918bd2c8a886c563220a8aa4c4890e8a97e0e1cc1c4bf053953a07b3961b0756849526409ad0708a914c62f9f4ad52ac405b528ff198d84ec647b0fd8a88c9d4958da266a8383dc6c9fc1c891533520e3dac61a2948708cc6cea4a882a54750aaa944cd48a9054e94ab19182faa40d27f838f67d10738a741d4ae358fea501fa333f9f49d0d67b224e215c3aa947b1ac8940d2c1525f3a92a12b393f5133507f838f61e4839c47f4e849cf31952ac62e831157e90d162a51f64e5681e55a4a98e660793967e7b18c56ac60e12a56c3408aa93ea6a5883cac48152c6449cfd0a98ca1e9646563079783de3221d533f1eead3bc10e8ccfd5277a94a8a4e77a1a828b420b2d4a9cb351de222ef3c9ca4089356ac64697083b966654a5612f338882a622750ea712062a07131c548a85298d523dcac1ece2e58d843bbc1ece235a04ad0f79591b1fe2aa991835a044660b3f01ecaa713f8d71b2b62e14a3c9840d6a54792a81169194543d94b1b01c65ae58c8a512e52a1d53070ef8681ed0e4b9c41ec9738a05318ccbc096a0c8b1ac1c25a869fe0e7b3884a8e3070ea45a950317a586111554916710714092a1c55a7b039672a938902979aad42b44e4e23e98c7599a4e2523acae4a13b2702064e752c49da8c9489868454c7338888a93f3dcff2b125454b521a873888a9c4c6a98392b1df11031ac64e49cf7779530d97839c1cef4150d01fcf707869df270568ea71081389fe860eaaf77a4f150818aa1a48aa646dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x20401800100080000000000000000000, 0x20832b81faca2200000000000000000000) :=
  check 9 8 18 0x469d62e7f0dd27e2d68e2862e7b3fc152f06d50882a34e5152b583854ad51e569baf70a93a92e28497152b53946e8ad469d5ee2b49743ccc41cf69981e4f66ec5d335690723c9294a9abf415a891b4d71b06d25c728eb073883ca248ca940e2a9358f29756cce5e20e4492efd050c5d4a3a96a7b1425aa3c838a520ea12d4f62d4a147c6e0a12e6d2341f5ca8291a2a4eb070368ea61378a55096a294b554a3dee63087368634b84660a43c6c25d0f33040a84973e9ba4351a4ebde0e21c41c2860efda387953c6caf3d83d83d9d60b1b075274de509baf74781ba4bad50e711f43bcf25a8ef6e9d4374f212e8738a355a7308db95ee4383de66534b88d2751200c2a98acfd2e871fc237173f92e728af0520a46c9d22ee5375053f8e54bac44656a4644684a4fe416324f25cfa2d55347869ca91bde0e1faaf41ca73d814d6b1b1075ac148c8fd838a78da2cb12360e5989b472a94b18c858c648cb9494aa416aa9464b186d1e0ef747a0c414e6465ee25719105396332f4b91204e964b1939cc234f28b0244bb2597849e565d82962970974e82a6a70d0734e92e54c8e561259787982c34a90a13ab9522f783857c548c83cc655e14a790f2af0e58ca5e7e2843cabc20a9d38a5c075979e494c161a58c8e4f0727e0a12be3283ca41caa18ca2305978284ff271053eabe2efd3d84c50797a7420e712c53af74789d0e583a5c25cc288abc1ba3d9bd5e3983955e86ca52e6b0af1849d37a54252dd95925294e58c825ce331868a788bdc20e631ca973dcfe4eac55a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x401800100080000000000000000000, 0x20a32b81faca2000000000000000000000) :=
  check 7 10 13 0x1414641f6327fa5892c668e396468bc1ca99533a8758683fc8dca141a9b95ee0e53887d0eae51fb17408464e27d295630782a0c48d152f88b97e1252854a952349dee0eb4b038c15ca830e5969074707f3c882d0dcb23266204389027304a8e281a588182d0cff170833a86921c753888314a7503aa94ee061438713acfd074707552c8d1740aa60eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x20401800000080000000000000000000, 0x20830b81fad82000000000000000000000) :=
  check 8 9 17 0x3dd2b05058bacd298840c14369d61b40dab139a9e2e718683997dea2040fe7786ac4978a78bcc52a03692a7f29eb31509aac52fa68eb2a50f1950841cfc82a7eeb1eca53bc4a8295533f7a895c54a550d1c05b9fbd4da98840c154a0729c66719255d72f478a14c4f50ee829ea7b20aeb4cc6c0f717389ba01c5ef1975a1a52cbc86b751e1173bca48bc34998ff1b4aa8c3de623d81026954cfc53c5dd622ea71318b9b497a2e7b16229e2e999eeeb8690d07f3bc5c45656a71322149939a6c132719894a8f6ec442863601553b17909c4954c95e11798c54274e31922e53c341532f3dce245d4f11758a107f3992f1ed3b21116484953991f1524211745c84e647c45baad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x401800000080000000000000000000, 0x20a30b81fad82000000000000000000000) :=
  check 9 9 17 0xa793cc6471b0dd4d8389cd422052a12a815191e1ca22e590712865ee53ca1a7323d5a0998b851cad0247b74e58880ad9597c712ecbc1c65e8ba1c2b54e5093295018d2b314cac48c92995a1a53c99c352b8bc545090d45d0e1424d4a8a122e95435622469507591c352baba163709051d250201249b098da156249c18d1f2f13b1708b47a9e3225420ce317081479512c52a5144294e2bce4e229e460a32b94f398bc6c11e53c6e4e29e2e91c461a0a746c3491a142bc4acbe3691a8c997ac14056a8e2e8b07174838acd5a2b4938a991ba4ea4790e9b0778b91e16317368a90792a55a7518c8745e4649c146f52c6332307f4181fe97394c4ee56c5e2a2b41fc83348e24083fab52f3aa8ce90fe870349052a266955193d748389fd5b1759c6e1a25624e8528d378dc5c8f04aba511398429064ca6f178d815d332b46d1e6d12f28c3aa3e564bc8f4d88f0633f8815194f52dd3178d91b22c8dc9c4a895749463a42ba6651c6cee15c45a851156c5cbe14f1630d8bc6c45d164da562351e159958ee41c5e36e936c541372f4c8459e52f0e29556888cac959372f25645c5dd222ee986845e5f2b22d0247b744d826d2a7309a254a331a1413274947311033d20828ce250a155b174be36b384bbc0f6dd408479ee4e4292b045d0e42f582886bd4dd095c350ab308f4289d23e0a86a55461baa1484b30853c9328f095cc4be3d9530d56899058c9cf610ab39584290eb14865f0d7488b0b34091eeb3bc232eb26e670d09ba1ba44d8759673386886bac7b47ab622f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x10001828000080000000000000000000, 0x20834b81d2482000000000000000000000) :=
  check 9 9 15 0xfd05293d522941c546ad0dea99da5c588af72c1425e935495a4943f55a62a2c54a654611151ab42946f4491a45b14089299be5e0de3e91b2f0a5968af62c5cd606b20e767d26546a999b7413701285820f251a34a156840a84132a19091aad07d46a8d8a12128d1246b1425a793f936ad21404f37c84999e87111f319f546a96ec8c5888d8b82a4fb2169834d03054848509283ec8ca710317699764251aa43c818e42795393210b2128c51aa646848142fd9ea42798bab5bb030a95881527d41ac62a82862a8c96c1c28d52568a958c349982951b3751851b04a969c5676058a0e2b4308d9d88d14aa935a8c5694662a0a5882425d5891a713c8c560c0e2e116d320a518d6247055081167146a8d212858aaf1ea29cfe468a728c8d62b040a790c5cc607f378f24bc840a129b162a84a1e4606b38a5d170c6262513062e1ea713062a8d51ab5ca1b48d22c851a63f91a0f6d352845d06a12344e6460d327c862e8962abc28e061212ec5d2344413e2284a8c48623353881d62284c8d033f881c449193181c5d1aad266818314ff0720618ad35390640cd71790814b2583ced2351aa5bafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x10001820000080800000000000000000, 0x20834b81da482000000000000000000000) :=
  check 7 8 11 0x51845a862ad30dd20aa145829cd61f546dd34d53031170a98bbec45d22dd2d88bc142452a1532f435177abedd62060793e9c4a97dbd41ea712a5037db7546b1146022e2a84a8da72b77813762bd62e95c140c73753b4e060b19e886a8cee951a645ddea51462551ae514612b154850d21aa30a38aa0aa569bd5f6c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x10001820000080010000000000000000, 0x20834b81da482000800000000000000000) :=
  check 9 8 16 0x11b0520222ed320df683b9441834cbb2f7291aa91050d6a923aef9181eaef234fb2311f46c141eaa935bed061168d3f5461f70528c1179ebae0a7ea54a13d5a6a51fa0a73ca127f25c9583cc85179bb4dba15eef0225fb1777a0a26edd81b4d4ab304289e8b698fe0f6950d34d8f620add1014ca0ad3919fc1ba8d2862e05da3a34a182a2e0608b99a5c4451799b4c394a20ba8b1fdba6b04ca5cd32894214ed312e24d170729a0d68b8bc0dbb215484cd2e4688ea848d7284aa5ca177835ccdf72303a986461ea8b9adf682a0c4352a254fa4851145df6d357b140b73d123959f6af1fe0a0fa95042b4dd682a854a14620d5e3c8f47d8a518438a15d628c7f81c15ea00e329999f5521fc1560ea97da8c888415465494e42d30519f63a14e3ea1e462a4d38b8a31fc888a71f50e82c8ca90d3548f3179bc0dbab1085868712063c87f7d9663bd2e20a7121ab369a144d9a6a57a8f51f61e9a63c83ac9a7f08375b4e0b3d0fb82a348b8776994efd0d33c88bbec28e2ed325dde08babceefb0a721e468bb4c7d8d38bc15d70d4a8207217abed0508d77a0aa505183a2e1bc35a0df682abd8ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x10001820000080000000000000000000, 0x20834b81da482000810000000000000000) :=
  check 9 10 18 0x3c824d431556952ef41c45838ac4c5234425ba071a3c551746ab5f6a31fc45d6260830542a511554b14b177b4c2a58a1233e9fca958869acc28d8a4ab04a972c0c6987da060849bcfb3ec152a7f28d625480ff3d1ddf646a5582eb0829fc8b2991548c84cbd468b81de2e8d69812b4b91a3422aad3c87f4a962a111ad3778529f43ecfa4688b52bd46088d11aa37d84969f2382a55d6af051cad5a608a910962a5caf918b1828132a30a399abd0938b144cd3654ac5ba097ab6460c53aa5c8d454469fc15a754b8ad46a4d473f25e126ad4b81d45d38ab4c15196257ccc2558257952d301c51aad2c666305a6570d338841ce29511aa9244995794e0feaf4cc3bb4ca958b75f6183150609e48328e6688abc7f15a18a56c940faad314f58acccaf91a5c48d5e22eaf3b8af58848d1b15116a908aa8d1aaf6281e51733060cdd460f33391a2f151ed5afb01dcbaa34a90a3ed6254845ca68d07722ea346abc0919dca33351aa58ad377845d5e71045e0aa76091710a54bed62f522e20a7acf5f63bc48e0b17049c162f2b26da614e8b89b46c8c28cb17788babcee7abec0f530cfe467d858ccc43a9c931272b1de2ed360a5428c8538a226091f06b3ec8d2e12a8d10a18285469524bc8c2b849944c128d1b177dab5d70d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x10001a08000080000000000000000000, 0x20834b81f2482000000000000000000000) :=
  check 8 7 14 0x2fc53810ea110e3ca6c6f92a941054293a52a3cb6a79db0426c2650ea9929fa1368f45d7edd1622bc50ac62e4d82855e54c5dba5f814b157aa1a5faa51e24f0d26f150b12fcaf1708357962529ea13b175fc95460a357b162245415ca7818a386851a94858aced82fb07d3d9160fd2da148f0284c33b47a2c20e0688aa429e1a5081b51ea5214a114f0d62b067a2a51210620d8a47c94dd0fa0614cb14f72322d7e1321113f906995394ac514e036b14a3254786ec0d114caa400e71d28c950d42a9d8a2854a46b0536f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x30001808000080000000000000000000, 0x20834b83f2482000000000000000000000) :=
  check 9 9 16 0x2844ccfab113b092fd0502862b332fd0e58ab41c5625f9052c4bf86838ac62ac12664960e047a1d425fc550d14b074d85fc1c52ab4484f25fb06060f24e9c48aaa411e792a493a14494e254a7563071054293a22a5d22b0d10338a7562c1418a50a5939e449e4b050c193c342b4a5968bf458ad18aa5205831504ba94bf14aa992c1d473b052ab4bf052c855a2057f15a182754f030429fd6209d389acb154c1c4142ea1ab193a422c53a4858ac141841c9c56a3445906c50e246a0456a942c4812a4ad9394a2a42955262cee0e6b51c5c4868628647c56668382b4c6bf1e45694e2b4c1469ce2e264438a18aa42ad08d2fe2ac141c0feaf8381e54aa12348aafd8250d2541d5b234d842562990829c53a10a1fcdaa107f8bbd56307083c15420da4122ef55382162a29c7f8bbd562c141835a5c1172ebd56220aaf2468bafd3a26a970973cc2444c5d07569c4295ea1ac0af238482ea262e60a0e7156a344491a83845d0738a342350738a257e2249092183a128b83d4c71548d1a715688b039ab62a8d1d49960b1546e509d4c90a2940eb2390a0a14590c8d42628919fcf70720e20b234da64448839191a2354a2468d12383a228962a8d5e1037aa3c86a6c08f35c5e421ad370708986848c38b16660a53ec94d73b83a8d5212124333318e71141c0ff21a1c5c1aca79d850cf5218480ff21919e46b8385290a7909ccb64681a1c214a24d4d252923206a53cc86229b09d9aa4624249493c8ce3438483c8e2234e63dc8e0e1549a843a5d033a90a7114a8d88a8d5add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x10001808000080000000000000000000, 0x20a34b83f2482000000000000000000000) :=
  check 8 10 13 0x1430502760a13ab15fced1e23c45c58a0e4e09d589ec5298aa79dc1431676bf60bd43587bcec22e8f35c1cfd548f65fb748390611ac50799d8315071760bd60a0419f441a658a56cec2764a12623b07494d67d30676f55f813a62afc15d7e992b4973b1077b83cc957e6b1edbaa3049646ad508a18297e07b53c14304c284932a10a947932bf6283a94aad0a556b0409341a9d830508f3eafdea10a4c9eea71320f79d9f448dee99839faa924e10aa71d4a59083c9d43da9e76132539eca991ab5ba9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x10001a04000080000000000000000000, 0x20834b81fa482000000000000000000000) :=
  check 9 9 17 0x8b54c849513b60a224c845dfa6096d2a3f422d3ac182a9c7e845a3d8212147c9552bf21a22e88aa40d29b1ce862a4429cc9d97a9d32117424e28d2942a47a8dd54a4ce280a230d06924e932960a24e2e1dc11b1738a4e935fa7546485150a590a04204a582a7428d3b0d60bec4c82228f9e96d0a1327ea1a534e82851143a1408ea84ba2854b25446768f45852c144ea3a86cec4be12990dd86a12fd95843c4425e739ba6536018d172147a47030994d86f06d28a6d1e40c4400df3192a6ca26ecbd1e4ec8b51c3552045c0d0d9daa42430354a640994dced1f113f421a20d3a54c94999d84853b054365691a8d7e0479d64a7308f9582125d30c352a4c8348834cc150d4ea8c4751e23c9d37a9490a1a0529b481a74b7259e8869fc21a852da3c8109984a0a40899416467395826c8c82a046d12b0d4da9d82f71420a140bf47ec350a4e8222f742c9c2132f3dd0b2b0c621a31cedee8b478399fc7da75321279797445bdc4865622dee43a3c21e2e0fa731168f88a641132f7d91609388cac8b47a8d52256fd0fb469124343ed1b173f53aa35787b90e8325445a3c9d09d8ba1a1024c90a7312a8f2765621494a8450a1d1609d97cf44bce64e902957da9c07f8b94d1a1154694b2b22d1e48c1c51b174ea8d82ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x30001804000080000000000000000000, 0x20834b83fa482000000000000000000000) :=
  check 9 8 18 0x45a64498a145846a4ca157ab4394fe09546a4d5e81b041741a5ca4555e8d3882128ab951a715694a4c84aafc8d0ad34c550360a8c998175465fb062a83a22057a86672504c9f44cb764b0949d119782fd4663075548e54c9f439418ddec15187557a34126519ca4cc1d5257b76462bc888875698253d0d2f07d7283ea355e256950951ae568d3d5820c6711d46087d3062a8d4455aa39b8af0af2a4dd499c437552990bf1157283e9272357a34e24c83eb7552a30a98aa0e848a324272975092640bb0949916bf17e22aaf13524c254645a34e22128b25e0f65d25e8b2bce2f550ab4284952e829a8d1a12a24e8d51d1e1208d34c55cac1949cc6e849a2c22c49c85ba08b2eb750aa929423526142e53dabc485525788d2a4dd4581b542af3dca60e0e53fa9c3e8874bdbaa94c820d5e5d20a6d08ab952a20d4a8297e8d60a0410e82c1c2165ead0731851a049c250a8d56952a33882355f074084bd4e51415822a4ad25cc122c22d520ba9925582a32bc12f095688aa8d5e2bc2125d8aa8d828d778458439744ca2c97c0546a942408d499c60e127919269492742529469c546af6ec34435175495a4bc25c8d97ccce6242dd2fc53c160608729aa405982bd54ac14185d1020949443db74d64acbd211eb0538abca52fc8389494428afc5d38a42ad08b9755a206698297ec1498091945bb21448511233992b25ef50737ac1d268d1094489383a4a1270946b74e2af045c1420e4f91a2e8d3881cd01289a4224a222e4f469c5cabf0ee20d0d4694a26441526bf7ab05469d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x10001804000080000000000000000000, 0x20a34b83fa482000000000000000000000) :=
  check 8 10 16 0x8f08b47ab44f51e1328f56881056c96768f4dbdc9506b23a4c8fa1ca7d568f6a33993a2546095a9b04a4fa71212c1264e64ea8d1a3049518215a737ba6d43230294c2a1479fa23c2568d9b83da0d3aa329c11ea111747a94a39b8164de8b132a325ca74ebd5830522e424e60d6734b93a2648f4d90601331d4a4e30750a04ad01be0f1d016d026d4754256c95117ba3c07183a054282c5d161094692ae50fa414750e53eca4d67306120a8b1f5ee0fa46b95058ba3c48cd61ac1c4d6991cc1cb1738a2d1a26412b9fc95ee7113b4c91745a56c182a7546bf044646814c8254f74da050a4793a20afd09d3482064a5350a3d16099929fa811174588b9ac23e2e8b26e0f21053a2d1e91892a2e0ef70fa0e28b1f51e4ca8d5211783a2c09d83c951745a64fd0638483ec951e4c81f64a459c40923e9ae46994ea8d7edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0x10201801000080000000000000000000, 0x20834b81fe482000000000000000000000) :=
  check 9 8 20 0x246a1069c5d0922efb9e824df72f80a5469853c8d178290948c14f0593c5cba01be2f2782ac44be5a0c6a184a0201426393bee7b2348497c5e0a5d4abd4475425883f9d424f018297e5d4a90146b9405796df7054952a45c1067b4ac142161229c3f89929da6951c60a5d7aa041c54203ccf62efb2fc01ecb73991bee7a1a636a964b054aca4ad056bd51d8182652a1a727529b44954b1d2360a88872c4410a56bedeb0907da94c63ed2614b1d12a8d51892a5452bd5a7059792906f14b2524a40cde52bd64f0512a106498a550cf5ca07936a4d037a9462855a2b51a77bee2e8f02154e59b4c10283518de770de102fb22d46bf0d38ba1220cbf25ed37d8711068129e4a9508569a464a8a5246fb264ee09993a8d7f0182845c0d5a091c252ab10fea72cc2c4a73883fa64a74964e8ba0c20b2f40e4e0b184a0743058d0e0a8bc9d06fb123818479bc83254fb2460a28c829cc116a382c0ce2bf029d0b23106126a37d9664c88f53c9e0ad37aa7407958c9c53b4e7a91855e4e83049c9da691a9cb3828a346838a8cb1071539661ec93bd4a741c1429cb229c8f958a33b848e0aa728dead32345188b3eda646afd3a0f591837c9c2ca6df60e641a466f0e69189341bec7d932bf049c162e91b4d627b038ac5261ea77ac5f65f9a68f069c5c4960a81234c23d449b4cbf05f9647a07fa68d35fa4a5982a042ba35f63ec3d4fe8305d31afcef23532a34a814e8528cd221295469eafb095938a346afd5b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x10001a01000080000000000000000000, 0x20836b81fe482000000000000000000000) :=
  check 8 9 15 0x90890a2d4e812fc52827aa152c84da8ea3c117419084594e92c752382a7409da1a966e05fa8d0249a74a582893cbc4dd4e4850228c40a9d1e95848539464b51e950a347a962a41447a549d24e4152aa3040a544d9262b7051e52a4ea9e4f2f86bec478508a13ac95fa80810b27a3824652b3918bf3784b53a7484884a644ca3cb11229d2964a9511a04caccf72529d3a0e32529e4701828244de4ed4e9d23424cc2123059288d84836cac9b24d4e9586bdd1709b40846a3d4211752a844acea253438a92b0a395a043da74a507539c962e957e85888d2a8a72c50a9d0123175994e3bcb4ba4d91a58a561a29c539e4870a12ea5a95045cb51ea510e4dc95a3d2b0927429e7612aa791c35eaef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x30001801000080000000000000000000, 0x20836b83fe482000000000000000000000) :=
  check 9 8 17 0xa316251c251114611f3d08d47a8c9b4a8579165750888a46a3266485161fd47291161e5468f56c540f683519620a7349e422e5d8aa8cb156814e792364e9b2bc0fe419e95a84a8d2b0d09d568569cc4167e9d4b856cdc1272158a76060bf2e95a9509cafd039f91e9d51828c1069791a76873f3f88ba549d0fea512a23d4a23c8136838a9d3b2108f5387f52c142048f9b8839cc8f45c3fa561a08f829cc1ce868394a7f4eac406e9d204e22055e3f84eac45693a86afc276130507986909434c63a847a545398c9d10d4a93a7182cbc0dead3182c52a7b8294f230b11f8ad0f2712747f3d89d2b49521a4eac51f1739a4c0fe814a94a06b2e9cc204ff0d0319c49586ab52e17486c248b9050b2752c6464c82b955029d295061092ec3447ab44085d204d60918b88f83965269d5fa8e4e04d399e4099579e449e8b05408da1261332d3997f2710791926af86a54828da1428b47a944564e57a06162792561a1e4369033c9432547ab536f503fa0cbf2bc82a069b0fe46a8d2a1fc46a8c8b15e0a53fd0d464d91715568bf28441441c9cba9514228e2e8d081a6c56a8e2a08d2ea8d038b87aac43f91aa30ada1a6e4737093cf4489dc51afc415629b2352a49c24e2e11a718a9a55b293981b4e2f51379ea548d4089b04dafd42588692c48d41d5a9304aa36661eaa70bf93a52938bc0c5394a56a2c22a9522ead46a8d1ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x10001801000080000000000000000000, 0x20a36b83fe482000000000000000000000) :=
  check 8 10 15 0x2b4e2a32049d04dcddca8d09b02e926ada1cdce612af50f28b0f7289261ea6d52a6d1ea108f4991f4244db944d89194a6d49c952a01372549ced1ea5395421ac8b26c254e214a6d4da044d89da9c52a2c9b36a3a8f09951837ac48b29ce29d7ac141854615a7aa2e2e1c44da548d4083988d26d2b050204ea569c64a4ab965212b050ad498d645936f50255fa932d91717478091518de7192c141326b5188b023e768b51c14e2f54eafc4e892c9e0a5081c53a29c994ac141021e4814cc352a56afdee8b812a998693a3fc9c2845fa564e5795a9b07126d2ae524a2122872938c9426c053a107508994aa0273728495425fc255af745c0de95869420f6a14355a4ebbe461ca7126c39646ad3f409b82cf4fd4a84a9ca713f49b56ca43d4135eabf1c64e7ea7606b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x10201800000080000000000000000000, 0x20834b81ff482000000000000000000000) :=
  check 7 9 12 0x4ba541a69521a9d9284aa8511049622e53d552d397a3c2c4a91528d7a8599a6f512f9392e12f93c15a643553254e92a990813e8449d423f2581a227d3edca49c0a2e538c2448df65044cbee4f050813e90940c990518492381b94939274d65648c14e22448ea1b2769c953aa303ca8e4a4a859a642433b92c0d3a49d2324e28d2b111094aac61aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x30001800000080000000000000000000, 0x20836b81ff482000000000000000000000) :=
  check 8 9 16 0x49c9c45d2645c0c24d42d30934585489d0953dc8d267393849845d3652a12a449a74459268f81c1c40d160469865f0969a642c4719384e9c52e13a930714e91f0345ab40e2813e8499cc8a89339a06710a992a3d0d5681d4be9112a8126440a3424c48c9f059ca1204f91ca42060e84a2e1325d489ac073244b32983a2e82a4e4e0f321041d1b2712541e529135c8c24e4a2360f17819c44992786b4d3aa314345926126a169845922097409c49b3d88b47d144088b47aa4b11269d8388d0817a881929f424492c1c80c5c45c7a24b2341c9f3f13591846cc5294962f03388224ae49c5da69d5182362e692061ad46499cc45854c95468f0a3081a2e2e839447938a755ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x10001800000080000000000000000000, 0x20a36b81ff482000000000000000000000) :=
  check 9 11 15 0x12eb1275ea6b939372304bb7438a749b4c89b83894c250d5682c60ee528c9937425ce6ad20e1f482c240839293d2741cd69938a7646f70a94780e2374fb252653b3b51a22045a7533054340990fa45cee4b054ea8c1329584bf6562740ef054ea8d1191b4c34d32519ca2a423ae5509ba8b03eaa5ea4aa640fb257286b6e91aa34095a494116a992ab4548ad519262a5a645bd488835a2d5a28c8b03eb4c8b9288b56c851d54b751e15438a2c3ddbad308b34dea6ea64414e23d63a0fa8f09ac860a7289313545a3dba7192a8c0e28b28c38a4e42ad0ad06b40b74930ad37682a992c1d3a2cc07bb4e4a9d25d669907d4e81cce29d59ab40e57b9f4ad5487d1ee994ea8c06e9c53a995984ba7424a7141d3ab3568494fae504ca04fadd0289c4a93eab43ea0e09e3752325125829256e8f2993880e2f5156729946a75466b0a939883bd4dd4ca6e4601f47129a7526a334c24e4a275ba28c0ad7294d3a50a4dfa548571460ada0c9d3a69a4e765b0283272da752641c46ab4a9024cfb257e84e9c55a0469f63e8123d52e5519ac839324780898fa8d0247b9441c2e9028f3eb755223e49d0d070a935a3d5a11ee506f479a6dd06f24cfd288936eab4041502718f93dca3d51aa34ea2e2f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x205801000080000000000000000000, 0x20934b81d2482000000000000000000000) :=
  check 8 8 14 0x29c094c860e9b1c5f61a659906818fc4d9ed4e812642ccde20e8324e2726f83a469b7d826cd2812454e474914cc341966f598e27d83dce66f479324643fa6448ce2fb949d41cd028681cc41a2c348107ac9d228f3786d4c82462290a04137212aca424f3948c35f621a47964488e681020ca4e66d53a542ce56838812463248446502b30953d8499c51e839be2e0e69521a1277a9ee42710a19cd2a419fc2452a41b4df634d329d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x201801000080000000000000000000, 0x20934bc1d2482000000000000000000000) :=
  check 9 9 18 0x94a041ec8323b2940a466d134214419bca3848419edf60da4d5aa7449e0e4d94e106464e26f07134cd2fb2653a0d34ea0c418276768369a04358a30826b8c9ee04f1b6768151e0e0a340c751e1238cc746953936715ac3406f39b4e720399b636d31a66f84834ce66f2054e096379cc848b27b2056a27421d36b5838af020649a1a6cd32dca48f272204488f67320d363f88b9bca5205a71b0839bd2284a75f601fd06414ad078b936538498de4109b65a9da65f823ce61850b2707b2ca6c7124640b4d6b4502fc5c165f69b1fcde1b40be2c9ccda6f205a69186a540a58bc9ea28481666f8b826a54e727037926634a83796a6352a3e5a14a5a9bc53871206a53797e232715aa04103278bc6e3a17c0fb9d9c54e8b9ef19051d36fb08b98cde911fcb23887f136811c49990a541c4419e48111ea39380519ae7e538f4e2818cad61a246830bf03dc5c83c84de5aa54cb93954419fc3d82151e9310a8340cde5f884a5439a0c8f5a9c53af5072c750a10a8323d4a40d3a0933193a8f063428e2b3151039c9ea32d7aa0e52a5441dca4a8a50e23fbd44ec1c276f54e82ca754b1937a0c1bd3a236914ab4e2e08f96a545f8bf20e329d8489b0599c49a47a14135ea950fe4da940e2f5428851b54a83246369171368152b4d4e09d8d88520e1a7134c10a4ac6cda0f6418c63991e8586cd41c54e04ed0d7e7a9c49b4187b28a9b21a96bd52b230da1066d0464e28317ed39dc350a1a7454252a0e269a0c8f4e9bc4d81a71726c6d06478d34ea956ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x201820000080000000000000000000, 0x20934b81d3482000000000000000000000) :=
  check 9 9 18 0x1367f094a36350e2613f94647a0c132819fcae479e41670d9a848ce945caf1b4193d1178cc34f28504acdf4f3ed092ccfa29cfb083bed09249b426506919f67d8d8fb20e7d5c9020e991cb47dc6c49c1c0ea3ea665a8da0cd38687d1175986d1f5421f67f41c6c9e840a86567ac2436831c5e1a40b4d0a20e7f086a6cfa1c5025cc8c1f4fea10b941cfe4d902830369fc7d959f686b4d5e95059847a84831f4c71b1e406f538fb1b74b4d0a1723e9e43eb4d4620c5089520da68157a9409ea740a1a1f70d204a793a2a4844c8fb2741c7db4c539f669c341a6a749d2a142a73ca04fe1ea1e54a69bec868551e5ea699f5460951f69f23034e23398b9f70d57b740d7230959f64e42a4ce207d95c8c8cc1c3ece24acfa59c9c389723ec0cfe0a574c5cfb06b8493224cf610af5749c4132e9a38e949a467f4181c5332345d193ec2a81ee428b9c4fa06b1fe467b7d86d107869fd33271d20fe7b7d83f9c4fa1fd33036e83ea641f6568c9d31727a8cbec3a68e0db3d22f19418464e2fb3a40daa5749f5272712a7493215c749a45f3ea15a69d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x201800000080000000000000000000, 0x20934b81f3482000000000000000000000) :=
  check 9 9 16 0x3ecac06f269cc81958fb3d11b7da643e91b2227d4287b9f547190919f67a0d29520c7d9c87d8c88d9ef192463988b8eca713d8b9ce367d1367b8893b0867b9f5470d095c6c4464e95a2e91c350a4e857093a2f3b2bc65061cc0d33586a152a0734a9066d1f43dc353609b869f4084c5ce6418fb3d8d87d0e641c661a8553ba41fe0e41c07945cfe8324e0e7d6e8599bc4acfa930833e8dee94e825d2a4d1221e54a538fadd0975292a1fc3ea7497938dd0fea527482e9052b749d3f87da74399f45293b1949c1cf60de630389ce0e74a751e04d7d888a0e632227f03f9a632833ea9441cfe24c48c93959f4e214b0741a745044369f27838499c41550248d063249c7f1c47d1153f890a064f077db7546b90811029d39820656735a821a7d6e8869ee9b4aa44136959e84da561ab500e2977b9cdf63e89b136735ac1cf604d509cc7a8733eacc9509d7d8fa5a81f5152bc8d0642566710869bcfa0df2b4352ad30b59381c5f67340c1c0fb0d4a9a638c450a02d49d37956a73516a832049b05a9ccdf0707d4d886a550a03ec34c695464715ac451e06311b41b4c9a8508f4d91b429a612b389cc834e9f404be7a4d69c6d0a3e81cb2339966819c53b0903e9cc93a3c7b3181f5067b4d84d9067527621a573ea15a611ea125c849b4222734d91e819f4247034191e9d38ad5d20dab51a61d2d320d6a48c6c49d0a24e835a83d9eedd0de254dab54dc346e88311131c356a8f0833888369a7532bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x8001a00000080000000000000000000, 0x20936b81d2482000000000000000000000) :=
  check 8 8 13 0x4084d89b3486109d9b67e813e9ee1ab5021d366d1ed6a6383db1cb33e81b4f6c74a83ea75ba991194acfa13a710a540881869f56a6e966a3094accbf127214e88ea040b3a3a47258ea76321c45fbec4e8a720d0292a5e0ee9da0ce2b586826e8f090b61f67b5fb1c0f6b5244aa7da742d656105262d40da6f10ab59d9ed7f0d4a88ca9c3ed024cca4488917d9022054f0d039c9499949f67505fa063e0db2b53849c35f64ca549da5612ba3accbf17e6f9285f9dd32242957da75bac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x8001800000080000000000000000000, 0x20936b83d2482000000000000000000000) :=
  check 9 10 17 0x14a3ea4725264c10f5639820a55cd04fe8313586886a0e4eb50bf09d6397e8f9282553af50f247b7421a63a0c8f9294e29436a54dd9598c04796e772b036a0d3a4a9ee4a08f9da1495539c58220c419eca504ece28cad4dd2d82764a750f5a1ad506c1236046496793ea9449e76dd92a12b95184786d5aa640734996a212835fa564a2d5ea0815f94e9504797e6f4d5119dad61a091c950253090c94a79dc3429e1a9523dbac14dc0c24edd2749e0736e9f5260dd2aa4d1e20c97025e42716e94b2b1236e92f07020ca6839d50248d3a2772b52c9c0bf2b918319f54a4bc654621b1107b93893cace3071ea12a7ac1ce624a7d4793223c7b5aa6d7e2748dbd43d63691c642766f48cff071ea1069d0a53c9f632a363820506b504da0cbf399218d98e950833f82fc28e772795a4c833882544a9c6132514612325a0c20cf693123418e651c9ce20b2833fc85ea1268f0ea83063c8d274181b6569331e4a2468312541a0424c41c8e8697c85ea718ca74428934a96a2163210a4656a4ea0c23ca77a8834e8da4aa4ce2042bd4a249a0c7b29ca33f81c5ea1ec8d9cd7e9517eb54dc343d64604ea05ea8320e0f6957a91e939087a92e25c9da750d1b4e283938349ea8328cfe1233910321099204d329041379391cd0349c34a192194a1a954db7582fb256048902dd29c947d1071b51895a74222734d9ed090719187b3ea128513a276363d936995f838a742d92edd13b1b01a52e714e83d6329d26d296ec8c1ed2b256f54e836907254ac244a84a92cc61256e9b53699041bd50a4a8146461fd026d6ea9d82b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x20005800000080000000000000000000, 0x209b6b81d2482000000000000000000000) :=
  check 8 10 15 0x2bc579f493a744ea4c1e606126af83a4e7b24e8f093579ca4e9233f891c85034566a122af15491a74a5938204ab2707d499027104ec8ca624f253e9fe562bd3f2467f081908ae3fc9e0ea321a0fb0d03ea0c9e9d919020a7409e448c9e139a3c9c7aa2e13735c9e464f388f5204fe9d8192708f3ec8447c0c1f62a529e41f40e27f9087d40a6b2740c9e9d518518830419447d91c9cd671115919fd5e4841de4281a042064e8bc340fe539088ba05470a3c5d06a593a75a6cb1262644da461a0e54d9a691398389fc830e250d3688c0c949170d29b90b4d0245c2226994a0c0e28193a3cea039a4ccb3fabd03129a1c9c29ce61c502206399c48149a6c25f21949222461ad34a832c24e06f51ea7fa1c841ce42484fe08340c5c419fd9620420d02f5245472703ba04933487f24d2a41b4d3ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x20001800000080000000000000000000, 0x209b6bc1d2482000000000000000000000) :=
  check 9 10 17 0x11b10d49c1e4e819cc9709d47840c9e0e0713d92e8106b3ea9546c70fe1fc11b3fa74a28393893a76061fd4e0835788163c9c1e58e3f8494d64f1fd3b033d91b01333d94c8c9386c9e0e0f72703eb1cf28d98d4acb117103098d8bf6382fe06952953624c1bcc71b2368f106c7246b518e90a965a0833fc9c049b2ce33b48e4f2108f3888b9272748d0618f3b65c64204931270793813673969bc818d883c9c41ea29b90a548c85fc6646035c64e28340ad61a2d4bf035934819d490a15065f85a97f252ac64638de4981cd06812564a0c796a561207351a064ba041ee7e93073419460e68325cbf408de1067b49c9e42081d0e364794646cd61acf6830a193e4ecb08325cf6938c9c40ea07590944e22c93d060b28324d2a7f4eb0408541b1c20d0ac134822ed38db1c69926bf0a541828729919cc123233997f1b205363f89186b052a46c84b1d422743f84e9ccaf49c1c14a7f418a50fe9d83a8d72e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x101800000080000000000000000000, 0x20bb6b81d2482000000000000000000000) :=
  check 9 11 17 0x12d3ab560852ae4fe63a0c12a73276364b80dec13fc6e2e4cacc4983ab74418929066ecfd669d6096a0c149a7485638305ba3753a4d65897214c70734a92252b040fab96e96aa3041a958223e830fa6f08f378faa5429ba51b2cc61f412f294e9cabf1ea23d3ac70f5428dd4a88f4eb0412ef5418434fadd25d725a8102f541a74dd60a8c375464b81bc974e90a539a44953b096086d03796d024c9269d25c855facc1b50d429466e9172647d0833e932dd4eb2ce213a5294c7713a972841f5460faa54e94e72b742472594b1c3e818e6d919f52a2467d6e93acb3f820cfa9537408f9294c99395ba0da8308dc8ce67d23d6abf12207b86a45ba1266d3752a1071b2054a11b529b56ac14d814a834290904143a94da09b28d241c5366d294fb1b084c6cda2471b26c4a9367b3e9cc26e221444d9f53b3d89b0961c53649cf67d91c3448cfa0de6909a254d27d3d813d9d9b47529a0d4a9d1261c4532d88124d439581233d26a141f62a21646b50839f88148d669d8d84cb741c4e64550643ad536bf0409bd4a2d4a521214e8752c6c81368494d2b58684da44039c952234cd51936c35ba1027124c2062e0f64d37acc374958b8de912d416a8b94cda043ad517209b4818ca953ac112618283029c8cfa4a9ec4192b294eb1c205ba10243c6d4a21add1f4fe037a9cb38da947d4350a638252694cd1c811ba27a7b919027d22e1ec833e966a54eb2da703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0x1800000080000000000000000000, 0x20bb7b81d2482000000000000000000000) :=
  check 8 9 17 0x10d5fa54a137442546b90b516abf4d8b30bf4aa6e1a49c7110d539329b6eb04092b1d02714184dc6c09337a56561bd218db05664ec4ed060909e54a4991d231259da46833e933276589d1368f2142468526d671b0fa0e27d518a35292ec7086a15434963a4a8716e89712e0e26f4794b254e815502b53740e69d09d40ad4e2835190d0bf4aa3a22e1031b5f9349506f92b753a555985f848d7e4d374e69521246e3a4661ab54db048688bc76323e8599f4fe03ec8cfe5295c8f07f59a8cc711d4350ac103ac8ce23fa7506434599f475038a664640a7418e633ea94f21bc1f502a31fc2964a22e711fcfa1fd329d6eb2e06f5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1800000080000000000000000000, 0x20830a81c2082000000000000000000000) :=
  (branch 100 (branch 117 (branch 78 block0 (branch 71 (branch 139 block1 (branch 151 block2 block3)) (branch 64 (branch 90 block4 block5) (branch 57 (branch 141 (branch 139 block6 (branch 145 block7 (branch 151 block8 block9))) (branch 148 block10 block11)) (branch 141 (branch 43 (branch 145 block12 block13) block14) block15))))) (branch 125 (branch 112 (branch 96 block16 (branch 82 block17 (branch 131 block18 block19))) (branch 118 (branch 139 block20 (branch 145 block21 (branch 151 block22 block23))) (branch 110 (branch 124 block24 (branch 130 block25 (branch 136 block26 block27))) (branch 119 block28 (branch 122 (branch 124 block29 (branch 130 block30 (branch 139 block31 block32))) (branch 130 block33 block34)))))) (branch 129 (branch 119 block35 (branch 122 (branch 99 block36 (branch 64 block37 block38)) (branch 123 (branch 145 block39 block40) block41))) (branch 119 (branch 101 block42 (branch 105 (branch 126 block43 (branch 136 block44 block45)) block46)) (branch 123 (branch 105 (branch 69 block47 block48) (branch 89 (branch 141 block49 block50) block51)) (branch 101 block52 block53)))))) (branch 94 (branch 105 (branch 117 (branch 78 block54 (branch 134 block55 (branch 141 block56 block57))) (branch 119 (branch 118 block58 (branch 124 block59 (branch 136 block60 block61))) (branch 123 (branch 71 (branch 151 block62 block63) (branch 99 block64 (branch 78 block65 (branch 134 block66 block67)))) (branch 125 (branch 112 block68 (branch 118 block69 block70)) block71)))) (branch 89 (branch 117 block72 (branch 129 block73 (branch 123 block74 block75))) (branch 117 (branch 92 block76 (branch 78 block77 (branch 134 (branch 57 (branch 61 block78 block79) (branch 43 block80 (branch 36 block81 block82))) (branch 57 (branch 141 block83 block84) block85)))) (branch 125 (branch 77 (branch 99 block86 (branch 57 block87 (branch 71 block88 block89))) (branch 73 (branch 87 block90 (branch 75 block91 (branch 69 block92 block93))) (branch 69 (branch 112 block94 (branch 118 block95 (branch 110 block96 block97))) (branch 99 block98 block99)))) (branch 77 (branch 112 block100 (branch 124 block101 block102)) (branch 73 (branch 110 block103 block104) (branch 112 block105 (branch 124 block106 (branch 114 block107 block108))))))))) (branch 112 (branch 125 (branch 101 (branch 92 block109 (branch 96 block110 block111)) (branch 98 (branch 81 block112 (branch 73 block113 block114)) (branch 96 (branch 139 (branch 73 block115 block116) (branch 151 block117 (branch 157 block118 (branch 163 block119 block120)))) (branch 95 (branch 105 block121 (branch 81 block122 block123)) (branch 92 (branch 81 block124 block125) block126))))) (branch 129 (branch 105 block127 (branch 90 block128 (branch 130 block129 block130))) (branch 101 block131 (branch 105 block132 (branch 89 block133 block134))))) (branch 118 (branch 101 (branch 117 (branch 92 block135 (branch 88 block136 block137)) (branch 119 block138 (branch 125 (branch 92 block139 (branch 88 block140 block141)) block142))) (branch 99 (branch 125 (branch 139 block143 (branch 145 block144 (branch 163 block145 block146))) block147) (branch 95 (branch 117 (branch 145 block148 (branch 151 block149 (branch 163 block150 block151))) (branch 125 (branch 105 block152 (branch 81 block153 block154)) block155)) (branch 92 (branch 117 (branch 86 block156 (branch 81 block157 block158)) (branch 89 block159 (branch 125 (branch 81 block160 block161) block162))) (branch 125 block163 block164))))) (branch 124 (branch 101 (branch 99 block165 (branch 71 block166 (branch 64 block167 block168))) (branch 99 (branch 105 block169 (branch 125 block170 block171)) (branch 98 (branch 105 block172 (branch 125 block173 block174)) (branch 96 (branch 117 block175 (branch 105 block176 (branch 125 block177 block178))) (branch 117 block179 (branch 125 block180 block181)))))) (branch 117 (branch 96 (branch 110 block182 block183) (branch 101 block184 block185)) (branch 123 (branch 105 block186 block187) (branch 125 (branch 110 block188 block189) (branch 116 block190 block191)))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = false) (h91 : c 91 = false) (h103 : c 103 = false)
    (h115 : c 115 = false) (h127 : c 127 = false) (h133 : c 133 = false)
    (h79 : c 79 = true) : Goal 196 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 196, (0x1800000080000000000000000000 : Nat).testBit i.val = true →
        i.val = 79 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h79
    · exact h107
    · exact h108
  · intro x hx h
    have bits : ∀ i : Fin 196, (0x20830a81c2082000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 115 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 127 ∨ i.val = 133 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h127
    · exact h133

end OMA.APpair31a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair31a

def c (i : ℕ) : Bool := (0x8400c02001004220011801400086801080240118108001 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = false ∧ c 91 = false ∧ c 103 = false ∧
    c 115 = false ∧ c 127 = false ∧ c 133 = false ∧ c 79 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 195 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 195 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 195) (d : Fin 98),
      0 < d.val → a.val + 2*d.val < 195 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 195) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 195 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair31a

namespace OMA.APpair31b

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 200 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 200 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 200 c → Valid 200 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 200)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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
    (hl : Clash (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Clash (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Clash (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Clash (0x81a14000000000000000000000000, 0x30281c2082000000000000000000000) :=
  check 9 8 16 0x41a644ca74244de3e9164ca3c3fe66045cccde5d266099bfcde638583798dd707479033bc81a2c23b0b83c0532a90fd3bd1e81913089c44f6ef2a4bd7f888bbcbd11381a222231f77a2e1aad13a242f947932185fa10f478614c9dc8b10142a55525083f57a81c9411731819e55a0ee133214abfc434953c91590a2303087a3cee4a83fd2b2140e0e88c056a9b08907d88aa4445fe77ad51e1843dad44bc053223c1f4997fc6c45e027c9fe112991844cc5c4cbfdfabd027647258083be364dc45feb543885a3c3fe2b1b4a95a9f07921cda11643cbd42043c6e626d2230104acde9522e2601a4baa936cac8b29622f921a21af987850be4444da45a95defd47892c0440dfa80a5ca54c88dc448682361b0f89a2303038a4d1608fa0984f2fd56a9c435f28096a11554bacbd3e50d1013e57a869ee0e22283c045e8476571122725309131139ec1c5ec94fa0899b6571153be45e8a71232586a0211b89a9d21494b588bbd1e2f41ee22ef42d5a0ef5295b1108ba24d6812848aa1a2444361ef9127174089b20e959bd175ecbdfaaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Clash (0x81814000020000000000000000000, 0x30283c2082000000000000000000000) :=
  check 8 7 14 0x10d3bc1c486230f0b590c6c132b58697a15e5ecc6420752f4ee27d5f2183a23013f408b5ebf6360fafd22d5ebf0674181e4e70d04f9cd7efd2b64e13222abd2a4ceff04abfe56265167f11591829d027f4392a41c29cf69539a7c1edfa07b39a7e4a2a52abf8d85ecfc1c307868245fabf5e849a053e7b04fc8cd6ad57bec1fc9d5e8404fe9f10d8da9d324284ca2c9d5a83fa644281fe0e774cad4a5037a2e62ad3c870ad4a503fad4aa33c4446d7a5aa142957a445ba1baa71013d912b519c8b2a61a994a88b1f26e9297daa47f8e609d40c9431a2d420fefb1f5528507f22d42216dd41d52995fc0c07d47aa60e1529325624e0e2f55afb43d0b15b038a8475524596a2d4bd92a642bd1e10aa940cbd4ec1e0211622e1e81ab5f2eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Clash (0x81814000000000000000000000000, 0x30283c2082020000000000000000000) :=
  check 9 9 17 0x17636850859cc814b8f644a640a589877cacdd4ac44f60fe7b092c3cc63dc4d5aa709d4c830a14244e6717e840c6c9b86794a2e1cd3e4cbf54211d8ac440ff0d88a642533345e2a2648dc5dbafd5484953f150998889d933948ce6f8a86319df26500d4be992a40ca992fc46630d0ce9d56afc4a90723c0893ec4e225055aef579fa0fd45abd7e254070a5517113d840a5ca91ed322530f56a9c0653f8e6717ea0e099959fc7e82c8db298a9f21133186a2c45a755abf81a4c274e621d523f84c84cbbe063f9954e0449ae36ef1129f044a053a4f942fd1c55e264819ec0f7213f899112ad294d71b10e97913095c851388c0cf602193ccb331118a91352c6c7b05e9c4f30356a9c1126b8d8f622b1b0734f88b9bc9981bf5422360679489f8d9c48da14194e2917ec55522070d0da3d849652fd4463671274206a18a9f31356afc89854cbc3a8bf5e9ba7320dfa0a52999422ea58897a7cc4d0d56abd162b44c8f62b4436067b45a9c3f80da91949c5fa4c83b8e27f214434a63d93a8b56afc4a62a21a9f3e43e502869c4a98390d45c45cbc7b11545917779e444afdfa4442753e4462a6b10d45afca956abd26fb0899264ec5df2038c5d2681092c8626bd8382268b8dbec319260d69322e2624d3af9568f9202275f28f11b4a9ec49602819f28b03ed0f073993241aa441cf947abc17afb45810344e72659b93a8b7cab57eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Clash (0x81811020000000000000000000000, 0x30281c6082000000000000000000000) :=
  check 9 8 18 0xfb25040cce6f459030ef438f98aa2d2a1a68b08b7ca068751ab426481869a1dd60ead345a56122124291681a55f2bd028e3249616eb84888a1c29e32254e212b1177a2c3a88b5f8d6a381b744d546579091b53210e40d468b568995ebf4698264eeb581856b4dfa1baef0bd77abd2734c8c97f0385821e0e9526442d2abd08ba6616dd7583ec940a392c0d160bf42d232d61217f0b34d07444a38ac0d2aad099040d0e3d9264a9584af4116998589521642d2b0977b7481811745cac8add4c92250bf4cb2909526292c2411345b4c92c2e12ef09592892a7e5303038c4c27e2ed33bcba22e9525cfa85877a1c9f26443932530a33a8991d516899bc056a23245e1613f332bddf091324d6268b91985c044893227e16fd1193f4ef3585fc4d034591912f89c0503758ef1bc4292a9f85cdc8b81b6260cb3349d2a50c251177842d332b7eca5ba0658984aa5e161ba9909f85a269575c248cbf41f5220d38acacef22610e6b699de08729e5f1345ccb254abe408769cbc8ba066f216ef4a832a5477a16dd0573e92a1a68b44c0444bf53211245abd0353848e066b12b0b4fcdc09532c4cd31ba10f2f27d2aeb8483be4b09455198181e4e3257eca57a73012e41d2a7d92c25155a80877789770c24fb251fa818779f52e48c6405989bbc7585b0b26732a0f2584a557a21451c64484d627d7f0b0b14b87322c9710f35c2e12ef141859273bd0b10b2aafe1229ca327e33030979788aa44f2456064394685bf5ba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Clash (0x81a11000000000000000000000000, 0x30281c60a2000000000000000000000) :=
  check 9 8 16 0x17b13116a11254557a957c9fa116bd3f4232fd45516a122a957f8119979adfa8b4ea94b1054c76224f2bd7e8fd4e889858cc5138a9fb0311589847dfa5262b3342441e129544cd61e4454fda4c7d1944d16bd7fab427423e2a895e96a06d90c043fd12bd3f4a50bd7f877bfc92a3dfa88ab4f211e7b13a214e223d12bd2d50e1fe6f047c96127fab427602236ff2068bbe43d91f01378734953210b8a9cc9111b9e95a7f84af43991b7f8fe45cef207150b3250ef8da4a7f84837a3c8708b9fce61fd3b3d1fe1ed3a3f9de02b54a83fc3ae7a3bc256a950779fc858d9fead58a7c8d84eab5fa16a9d8084aa944552a22a8b03ca7e763fd329580ad6420ad5ac242553b0108aa25022042033f3f825d14a58fd2c5681fd4a43cdcca4098422280cdcca40c5516fd8b892a9427542fd7ca8c23715142035917379ea562af93bd4a12b1b22c22cca4ec0d5a2427d08ba5a36952b4888955693a1f4ad8e8ad224958ac0c23e7609d36bbc7784496e769509d518a68b4388b10e45a748f4fc056a1022868739c5c09932cf4d61438b9cd0eef27d0308911e9f22cf251ab48b822e2e6d4391b081a1d3a47a2c2751b77a07193e845d168da1d421167956a95faa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Clash (0x81811000200000000000000000000, 0x30283c60a2000000000000000000000) :=
  check 9 8 17 0x2242764aad0ad9182752ab537602eb013a9f41c0423df6955289a9c28b04cc06262224ee2b3d275f6955a81294a9fce70912a44d1653c0413f094552a1129f23606541ce74394820e55a19ce2280a2a953fbedbb2116a1198eab61211556a7c1fc52c555a4e8ad4f903257ea021274ec0488ab42c66207f8da5411b2e9fe7a46ad44793d4c5294aab64f1507f468ad52cea1c2ad928529948f46cc215aa52362a1252ca7449d1e2b53a934f88aa3502fd7dc5c11e11afb4ac554a25c4ec941099ba2d1b1549c4e909075319168f24e9d92bac3f81d46931a3c15e2e84a764e23c19cfe4793f278a9fefb569faf915a1d49929d2a1224395c3f4e2a74591924ab51164690ead9480caad45a9e3624ab511b2b9194551d449094a84ee327e9954edd409190e1838a58c83bad6031d2120a748c9632dd08929dba1bafb264ee233471126b10ea745bf53a15ab54645244acc51a14945ab6331513745bf4234fd15b193a91313146d162054f19048a2e6efd8a84c6228aa352add7f90108144b749282ac95ba9d294b50ee16a8d8a89d04ea266efb0d6996ea548aa3a11da1cc4fd465fe12a6b0892a9dc3f64a5a9a53aad4f87c8809951624c9924a9f07580a322864a8b4ebf47d871465164e9fa4484a92444a753e266671097f9ac8b4683ecaa7749ab40813aa449d928234d7372751b8489f3fc8123463048a748d2053e6b13a3aa4d163f43f4ea92a44954cb757f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Clash (0x281811000000000000000000000000, 0x30283c60a2200000000000000000000) :=
  check 8 7 14 0x2ca0d3b0102c4c29322d1e22c5890e4ac253aad11a0ab254a84966a81a5418d1e4eab61242c398c69540e02b502373d1dcfb84a5501398496424388544c040e7093fa16123849fd0b80a553abd1160958bc253a0823bc257a50895129839bcfb58b7411af9479090fe46be49f56889a2d6a10141a26424c28b6e84c9f4ad133013e57aaf13e7c842c2489be442443a749f92c0d162540839aa76330304ec0d16ad2bdbabf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Clash (0x81811000000000000000000000000, 0x32283c60a2200000000000000000000) :=
  check 9 9 18 0x47492945170a64acef28bfc42a755a44d2c2029d449ba50c8410e464dd40c3c508b540a7cef1198a8877e88cc55baff298630ad43bf5191138cbfc17b21318877ea329f043c84956e96a14a88a1dfaef8d85697b1314a870ad4a9218da26454fd375ff113da9c101494ca9d7e88591a7ea844a8418a9fb290da4a87e9b4cb1b13e12a1c53e468eb0b213198a885c5485a55ba22aa17ebfc6e84fc261624b1d1f43e9d5fa9d56afc2754a13ebf7e843dba811cc29dba162dd40870a542155ab122d3a9f041e56737e826f2b39b75620fa13efd8396d5abf81a4c3f881c45ba7e8376424284e9052a735e82953e04253a659e91258b74a5778274cb2527d7b1b058c653e112dd3f5df03538295defd0a78d88d1d6127e88d4fb741c28f5388f52838512a727e420e68f053a06331537626bd578fd14aef0a556c6c1fa895e96a6e903569e45a97a6ec845293370a064053a294811c499b857a09f3bcc33346c2530977c0d5a0fea511238af62a46c90890996124abbdba097c651b7797b3320d032668d88dc5c56af62a1ed1b819e5faa71de3857a3bdba1218c94e2a2842362ab51fa2054e3f5123eaf48b88dc4517425de3891add3988bb7445e2aa511a70af4385155e83abbdbb21419091f2ad232bd0714857a7cc540a2ca63692a23097797add89abc12b2b40cf911785a068cc555a2b439c5c8a8929f55b037eafd1615e8f07f7c893be57e9d12a15e8f56c5415ead4f813f0157a34f240c8b2069d08b92ab4af5fbf42c6064590353844cf68b57b7526fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Clash (0x81810820000000000000000000000, 0x30281c7082000000000000000000000) :=
  check 9 7 17 0x25410b5ec960626c22caf5ec2dda9920602ba6e230348888c0d32a30265d6674588b10eeb28e122a445a8df224c0758aa126785a2ca303ac5516a981ab419e164cc17b2792c2d5e51849c441429a9f24ca2ca3568ad5ec940a693569365490b44532dd81bf4568ad7ea0e858264e24aaf6062f476a5441dda425ba4aa64255daa37580c2bd4c947090848da4dc4e66e6785a2c0ea8b8aaa55b0309b9784da8e0eed0bd92822b2b49abca322e4ce1626a5ec96068b5683d856a4d5f2b6ebf4cb290958489b0eaa90eb51a560e0757ca12a307b2ba54b12a5ba5e9272bc142751ae8a0f29f22c87116a96e88510a9b5ec0d077e9cc10a8b142af8589508ac4c50c94eaf95184fa14215d694884a6d2aa324a42c9b50952af83875826e1638c0e132504da6602266120eb8c8574d917034240854dc0e129992a8dba09b42bac3dabc217036e92a374186168b24aaf7684aa14af80a657a810fd9384dd2254a6c888574da162230b548670444cb256e97b0b2a480a22fd45a64494778587e99485a649588828b1145c2d5258ab6060123254dc1d7a7b09b6e90b7ea0e425da991133a842dc2fd4c91225685cc4fd184e149ab55e137090e13da641d53292b7444ab42b49584a42ed0384f6994252a1093dc9ca97c8a976c4c09b2bc94ea02b994d69b4c9522652a56c0d470d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Clash (0x281810800000000000000000000000, 0x30281c70a2000000000000000000000) :=
  check 8 7 15 0x13e7c84f844d1f358abed0b084cdc9d89be410f398aa122853b03458236a98a91b84cd422a7532c0c22a7545a12117133ed1e2853af951ab404ec9d1ea1909522744ac86124845089d13a9f0fea9518a91529d56c645692192c55f61431324a256124e84c48b3acbe26a309d5188f276128aab5f20b139a3c2349b42a7c2752a13a858ca3a8aaa60eed08380e663252813fc24ed51c852a15b0b4042756251c1d3e0275da1f643194292a08f57ca62b071320e7332660f015492524a849094ca8c49546839cc2333b2469992a04232858380d71945933255190956a7606dd01ccfb094f842aa49f10980a744f9ec0813dabe524293e212838d93a9b838af030a6d5edd25437442ccb25579524ebb412392abe6e23b074953b014c899c2d030c30911613e6184c6d5abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Clash (0x20081810800200000000000000000000, 0x32281c70a2000000000000000000000) :=
  check 9 7 17 0x8391208989965029283e516654893509340c9c7cc96021cc4ebe48092246cea7b0f6222738d93a891352051a06324a7b8acfc44a47034d94b1fe246368904893c733aa127b7095c18d1a26d3245492c9c8b26413cae40b8427870c6e4e8a9544d63631a4e7326cf67f103319014451a213252664e0f67349dc2934ac341ed3e8187507550a75f215f351352a4832922e23d3e0f7354a89f54c6cff8a81dc8b9888b709d49d0639391a549038883b9ec8970c4c224fe0ff099395240e2209315cb27b24e892a5c29586ab44355a4e838ab48d0ad4793a8915a7b4588f1128d11ead069809229d4f84fc5438ab48d54bf4103274c84f8853fd1554c64e24e81c5f21a5028d2149d44885115a288945c5c15e8f26e8a7f915468194ff254ebe43a91aa95088a925868f68b24a38a7c4551e86aa41270d9381de1b27898e2f95684a64e90c4c92849cbe430d24f15094aa49b8ac1d2aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Clash (0x81810800200000000000000000000, 0x232281c70a2000000000000000000000) :=
  check 9 9 14 0x15ae108d48c561a4d444a350d1229d023e2a449ae2e10b0770ab53e2843a91783ab48d10d4cb7552fd045a1222e229586884c352122dba0e13dc35fe2a41170d84cbd25277077681d42b4e223d53171dcb74b063848634ec77769ec496961db15469153b5528b7cc4c26440c1c8b132891298489324e9944a561a404509328949507050c760e8d3e4112994f9f206b4fa25169d7e8770ee9301553e6b989420ee6549a2c215fa27cc284c1c7ea4a116a14e9fef906b7fa255a0ea772043a8499541d4ae9b4093e24d5a4ec942228d464d60958898c254c6814da37090fd1faff3a93e4649f4e9020814da34232ad7f902092cee32514ea7cd62368101055b1b4348d989d4fe0ee0a7373f994810d63a8ee9d49a2c3f47f1ae3624afd45827dfa6b23692a2d2208512384c951b409ac10b2384a1a8e88d99552109a8c8d2a574da65bb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Clash (0x81810800020000000000000000000, 0x32281c70a2200000000000000000000) :=
  check 8 10 12 0x6ec04fd2f4458132dd41aa49f7ec6c045a664aed2761a41c83bb5522469911576c1d1b09983a2afd5eabc1524fbf423cfd959fe4e09554c341c552fd0489ece610d52bd8d847a747e916ed0a915299918479ace6bd57bec2a57a8483e53a8b1018a9f2194876eaa408d8e9ad1622d420dd85d3d52717e822516fd03aa2cfb7e8911fa8b6eaa422cff8d8e60dd45d04fb54af50a1ba9f080a1abd2560e3f50d6eaa53303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Clash (0x20081810800000000000000000000000, 0x32281c70a2220000000000000000000) :=
  check 8 8 14 0x23c464e31b224123153588f44a16fd025667257690b0e71704ea36852188da74ff037ea845e82157b1b046a850199846d7a431fe06fd8a9f2a90e61528f12589a65da08948a3c7b2167e952995eabc3f44d6367f8bd92c54892229599824b3f33c543f47ea6b15224e31b4349d0989b4fe958182a63735434f92370311b8a89d81ccc1ed5f0b89ab411e7f22dda1fc3983d9cd1a8b275fa1da850f993a3d6220e9d06d7c84367e7b4a90d086a54db07819fc8ba060f73f8693a8b56886ab411a8f24a49e1a9976a04435fa22b0d56a2d5e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Clash (0x81810800000000000000000000000, 0x232281c70a2220000000000000000000) :=
  check 9 9 17 0x448e31b04886d8c9ac89404e2fd07f10133c54f923611a592031d8a919405128507c9bc8733a75faa111510b42b76362664057a26f014650b15133ab9418d84353265234c222f014e89d22e65264fedd7eaa426a9dc551306f548dd4cc4444662235314962b292230d328fd037c55527eccc4ee3222a6ecddfa6b7f81fdf2a14e91124a89c5517043a862a889fa22efd455116e9f33703fcec9b89992a230b44e630d07ecdcd69991126f153f44ce22dd85bfca649417e4b3121622add889fa17add454953e64b370276872f9fc512246b98c34222a9999377ea3208950c54454dd9bc4486bf616ff07c9bd429d3391504ccfe563764afd424224dd7e87fa32929c53e4e9ac21d4245c3292a4ea1c992f9174249d3691209930d051d088cd52a65275ba7f092c250d98813f2984cc498c5c0a93a93e4b4448d98a8a2f613378a88bc550913b25464469323793b376ec2e36ad125769fa37516099c1d1e41d32ed056c561a8b5781cdfa7126416c6e91729c2d0702560f2b9fa130d3f8991117ea1c7f1353f62b29092d2e2a2525f1ba3f4da7f9b94c4441fccb0b466630d4581faf950a2c24a7f7c9fa1fdbb430b7074eab60693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Clash (0x4000081810024000000000000000000000, 0x30281c7882000000000000000000000) :=
  check 8 8 18 0x28c0d38bbbe26519f27695445e2622d46769949387d9484490f13779dab5025caf89c9df22169925c15e964ba54870af3d92612c6145884a2d0b4bc4dde04bc8da66b24c3cc2c949de49a6b1313ea381c942548b25da60549173576c3d097c9131364b92ad377cbc4a421d364b9e69613b8f93ed351bf40eaa945889c266a0af3dc4d2b93834d2b0b2266995e4ca0f0976835926711170b12e2a52a4fb4c0e33535912a312792c4e07310fd8ba0e4a92715e1a72f4dbbe4685a061ec2bcf645bbc22ddf0389c4421c93c4c9542d2e578af1160e2754b88b51912d321d0b7e848d2b0709584a8d1381b84329033b546075168d27921c95010ef99a9de7134e960ea79255370907143bb52eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Clash (0x4000081810020000000000000000000000, 0x30281c7886000000000000000000000) :=
  check 9 8 18 0x15e571160be3791377a2e0695113938698d34dc8606b521e8484b9bd0f698122889f494b4cd649c9491c260620691136af5e89713b37a6c9f5a90904aaa6570f42dda2bc2055e20522bd027dc27d81837c0c81a45a676a546988793f032bd36b53dc1c14f0f25e5e13b92a1e068588754837887c0d4e57a2c9708bb4eb212e8b206a770a242bd160d34fc5c8b38a457afd012a5f809ee5e1130189a5613f0185809b93cbd6b013bc3bcf71304d9ae463f656738783be270f45888b743bdba3bcfabd1de858445fb2b1273bc4dba752162a488c2e022241ad131342ddeb54b826e4a32a0489a44030996172192a0e750f6222fd4065e1257799626dd107328184cb212029b1c52707b32936ef929fabd216026e5f23224f72707b92c2e021166526c90a271177ad55e1de858ef98c9423a88a2e4a8712577953130ca2169724e85d14fd92af44d89b10ba292170a2e2283a544f89b04394ce24a8ca6b77a4e25413701a5a42798589547422ddf138884aaa60eb581a640459c5230997a0e092c8d23093f4538fd4c96303093c8df2819fa26d033f53224ef9589d5ba49441dc29392f0334ca703b537092a4ea708709ec9b4c8a93854e212e11332789812275205f26729da72f08354892c9e26405a71f24e213078191269a7d2a26c8ab4c4c952264449c49aa6ca93a8a949e264742be5b1388a4a13e579e41d65b1169c0507044513353882066a714f9524dc0d6aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Clash (0x81810020000010000000000000000, 0x40030281c7882000000000000000000000) :=
  check 9 8 15 0x9b42a55a6ed1367792edd0895a83ad368525dbb010404ba718e86509b75a54ef07d256c29e8954dc057a0e33f23a85c0c10a7325c8b40ec2ef285ba15f330973ec849576c9411370cbc1c3259e9131d80a121a69510b19013725a2a132f509254292af97683ae432f27c8f893a132f8993ef9075848a926d3253c05036ea8c42e4a3863a216970deeb2bc3864a1d6958aca57a09f4accc3acaf879469b10b99889a147175c64f927a226eb8cc240e2972863228d522a65609595c3ca34d884a5cb512a92a6427d2a5796aa375ca5db070489170f1169709750b4e5e09b50c7d461298782a4ba5f458a1465a72f12e873e85188728d53190d3a98519c5522cc0412ed32991609b29c0c9922d0e12f1f51a850a12925e1f2f22c2530f4c9e44cc2c871324953743c0ca36e857b8434d364b94f1940404b459c64a8088b10142a6c91265a6871e57afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Clash (0x81810020000000200000000000000, 0x40030281c7882000010000000000000000) :=
  check 9 9 15 0x13e3e87d4ac0c3e8ef4d93e4aa1417b2585a2612a2557a53dbb2581854c7496a5475b76021bb2344c5e8d32bc34caf2ea86430b76a6492821e26eb1d69f2be02848136759789b84a85da226f909989c0435a7caf6ea8c0a1699f62e8581ada699c5c27ca5ccd0e51c0d0b4293d4bc0794fc5e9651c0c80c2dba027cf29121c4fa14e3255ebf449d3380a1626e0609581a45ba12a25616ef40c88888a263a2564b011254a84dabc2bcfa12a8b215372580af4116958184dcbc137254fc0c25616ef848eb09b81c4602dd14226c25662d33be12ed4c89504d9d69921e5e4fc05030af4d9d6dd5184bd5e09935d2c57cada71708b43c0c4fc2ca37ecdc0fb255a8dd12a24a955e84daf417b2585bbdbb090eb6993677bb53212a44dda3adbb095184d9f41113ec952d389c2951339589f0a93e92a992d42553ea375bb60e07d87cbc2572f50b4c0459dcf208b3b9e522439c64abd04587d87a2285a64a995b75fb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Clash (0x81810020000000000000000000000, 0x40030281c7882000010200000000000000) :=
  check 9 7 17 0xf909b6ec0cd3081c44ed8582f5dad33acb523b110955a8615ec96129923a088a267b157ca0621c89854c4e3ef91094664a88c0caf6ea8c1bd166995e12a8b77826516d309b22e5eaf04c9e5161328b69bbc8f95e12b0b92a2e4d422ca32be3215ea369c5e5eeb84821e6a09342ac62251c94589258492588946dd08719ca39f88599c8b37c56061bc23e8724d0aeb04f43a8c848819bc755493677a2df2ad037623335781bd0f174441ba878aa8d198182641434b27cbd16419360bd84c94ad3c8a751c7c4190e1de8735a5627a674bca345c5c45e970369a16fd0dd99842dba4aa64899a6ad1a614697d2d5aed04dabdba7692a5a88aa544ab7546eb84826e222557b2528e060df030929f522455522657a02f64b2f38a1d6a04f43946b522a0de7154bb52aeb83828d4248b4c1034cc952257af47d0af95b7445d160ea8b1e5a64394685ab5fa444465114591357ab412545b74d34c8950756991330a2c26cf2af568710b569a645182d516d397ab5da09b45b74953b469ad4255da8e8996ea8dd709088947255a816b1370c740d39fcc6231512a2734b10e4ecce3dc4d160e2952656a465472556c0c12aa98aa4a5189295a8724a9911181843ab62a955a881a6c955e828dd7190959595e9b76c1c92848b4d423e93240d7a08ba2c6d2a5332b6e8264f21327969a168185ec950e8b0dd889c2264f2af2a440d16a356bf4cb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Clash (0x81810008200000000000000000000, 0x30281c78a2000000000000000000000) :=
  check 9 8 15 0x41dda8f26c29cf623da6759368d111468769d51ead026e0f0d224ca3f5093ec34e2641be54220f1714e11b8aa25078bb4c0f67f0f6a786942fb1398c82abed128382ea85f20c67b09ccd62e893e61aed468a1093cf5017da24d3069a0d42ed026e4a3aa85daf90f92c87d965363e54e46c34dfa7dc5c24efd2294ee144c353a1157da2492a0e475130107134cca1954e0719a83d9c64efb44a0f0d5aa041c55a5a88d7c88acc51910d5691a529bafd3ae3610d8dbb486a226ec041c55a22aad4694af989820c43522dd3a90d136895a888c540feeb8b89b7cc94dd568405ba70c854a3308d508fe07170c355a0895ac850d539ec295124355a3748ba34a51f286ab62a937da2c7c9da1cdba3ec41cb30d3b441df6dd4e8dd528fb3b4831f6070a0df6453587dbf4dd52a7512116fb4241fd1a1267b38c34890435f66970a755a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Clash (0x81a10008000000000000000000000, 0x30281c78a2200000000000000000000) :=
  check 9 8 16 0x12b7e9cc7b056a5c91266121c50d0f6897eaf4a90737e81f54a86a4a5b4788109d4490747af4f6f909d10d83ad50252847a7425dfaa51da223015a94a997795a2131b12380a644cab43e662409c208f9992e9d80c1d7a4647ec34408814e94af9086a3c26cf647ab5178482248f8ac6dfa4344495a972743f4eb95a6c959254c96a8f83af65e6b16a0894e94a4daf4f98387ca847c9529d0757c9dea5131295deb511213b2580898c6ddabd47841e02b512e10b479372580912bd26207b4fc9616ed4cc845a852be44344ea24f6bd8384ebe4b514e12186c6dda222895abbc77a121f4b592a0ebd478778915ec944dc04ed4c88888970a028d10192a7445512a5014e9b46a0484af61a92cbdfa1fc7ec349d02cc94f625dfa1ec5ac461aef03dc2dda0cb3184a0e235fabd569e45a8a52d4488812744ea247d3daf60e0a17693af907d529daa903ac95da5a853cec2d6631b4461aef2121de97295154244e94af9928b548492be60ebd47877ad43be12ed1218481ed1eb580af53222b0712e25c98a3dda83af425c3dc461aef56c4cb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Clash (0x281810008000000000000000000000, 0x30283c78a2200000000000000000000) :=
  check 8 7 13 0x484f908bc55524557a5a85aa0441a74468fe3b50185936bd3dc1c21646af4f609d5ec0490bb5121da6ea2d422429f10b91af4a94da64091929f4b51268d1fdda3ec7db75152d4a542c4c87f52c8516116a526c8d275f2058c55f622f1583b749d0838085d223018a880a0c936ea95528f17a46d1613a7f24c630bd3ea6c1f3334589b5ecbcd60c71713af910945636bd3c82851a8f1094caf4a905ec265e1352a5f6bd8d9f20758b98ca947a2e26ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Clash (0x81810008000000000000000000000, 0x32283c78a2200000000000000000000) :=
  check 9 9 17 0x1324444cbbd4a839211de8f1158bc1dda2a486a46ef1ad5a7e88da2c76a7c1ed5a2d41ed332539bbc4464624d1e09f5a97b2341d321f477a7441e0248ddeb53cc840fa811255abbd1eb14dc2c0a78dbbc9f6e88aa7ca90d61c26b22b0b909ee0e45c8d0f652bbc9f2a5fa0a75e9524b44c1d5f21da7e944e1548468ea4f226a95ed4c29dda046b74ca3754ab144d527c8495c254c846b44d7b17054b754a3a8152bd86cc43f552dd328bd2745e846962a72a5ba650dd939faa59e81db135ecc489a94fd8cbbd1e132811195e852bbc3eaa64235a3c1fb1b242a12a5321116e94a8a9941c2bd2a4ef9ec6d5a05292cc2ef2a51e5303f54e793d8dd10b5a97a7e9ba894c854af41adba44a641c2b553a367b479cc115529ac5e83fc554a54c851e830a78d85a94aef14ea91177795c236bd2d4e246ca1295de7b47877ad4bd06536b74a92943bdbaa111177a253225e2a51e331bc495ba7cc24436764364b150dd54853a35191baa95e81d5ba52ccca777c6d5b134588b08db751640a646e85ead445b7532571ba9f04cc857a0bd4cc6dde2641f56a1cd7b1b2b53f230b52b4ea4688d2750211e4c9cd161ba9904c9ace6b5234ad4f9e48688aaa5ba1cd1eb14d84e94a8f374112812a5da2a5ba9924e42d161db41445de0de8b54ab47e8409f5321941fa6d77a65ba23c3bd32479cd3a26477a3c9d52815e2a4365e8b13a9f569ac6e8384f69f2060e4948a9b4814788122d320ea8d29422c9f6e912839cd157e9e44a62a11793c944562e88aa48147ac526fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Clash (0x81810400020000000000000000000, 0x30281c78aa000000000000000000000) :=
  check 9 10 15 0xff6e8265de8939c6c97097c250b4ca0e56bac10d5abbc3ea7ca71fe364250127c25e12ad42dd7230dd3f846e4a6e9fc9f8389bc042d64a8094f0d4cc0c08b7fb86327c9fa264ef3f512038bbe1a81c6c1d737809da990de3f8894ea528691f075a846dd7090feff0de0e2674288f3fd2f2f56b4c07f98d0a3599ca929e361bb090dd84818d6a54cde029908aaa4b594837613438d93b070ed42636ad75871089868851d6b52964a99092c6d0a3293a24b1b52c1c1ece24484f94b2580bf449444ad4fe4584ea5c46d124e9fcf60e32508b4e903010a98db750a27c204de3887114a89374c27f11b6ea2d3250ca9085219c44360e5292ee156d2c202b53f93e0e18d9f46542892c04839530d4cc86060709f63647a148b08f83932405d64baa440c819eceb2263611f01225322749924a38a0254c0c868e211d7f90ceb276027783ad41077cc94fa1fa4c9fcb544a95a68708941870c55095a840cd240dc280ad481a7c8181262ad313e3fc0d6a489c47f8495c276c6d6a4ea160e03b636eb2a8555394a7f22c20863071449cc8da0f0386875c250d0ca4290d38c6d07768759cc215d638c950780ad53208b7fa5c34ced2a87598d0a459c43ee4a40c34d032ca5c8b86b855a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Clash (0x81810400000000000000000000000, 0x30281c78aa020000000000000000000) :=
  check 9 8 15 0x1c28f00f6459749192be51e9504ca0e0ea93f47688fbf5c20ed2f9ad3b1139784bcbf154492a8b21606f1dcbc83a55133582fcbd1325516e17f817cd622a41295164342fbfddb3106b255137fb851ead0708389ae3642cfd385fead226961253e9331b9084c9ac4e91b4c90a7e9cc0dd2b4d725478f620c8f11e11f15295123e80e2638accc38c0d5a6b8da2df60957da1283c941c4c6ad0e20778584aa426ec2e1280c9532730495070780885c1d2a9d75848490c25013e92a730954364e2544552aed296168f04acf3253e9124ac894a8246127d1d695225321f49512b0b2241ee12ef22a486324a9deff47c6c2261a0898ba37331fd0efd11e1ec8f45842c24ed4367a1ec89112711fee14aab5a69f1298681ed1a529950e0f6fd0653890d70a1c389c295070c34ff87a371356844a741129d4cc0c23287388894fa5e1ba634544665efd2a412a7139a2a0e3158c92f7e8dd54c6d1e1531b1199784a98d1e2a44c62a5498e37330f997854a3cff8dc4c0639fc6c9f0356a2df6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Clash (0x4000081810040200000000000000000000, 0x30281c7caa000000000000000000000) :=
  check 9 7 16 0x13e14e4a95e2a1027b93c244792746c7722e5e49c45a4f2f80815a979c93945a22a97fc4c4f897c24f64481ce5e7b1314e67e22d1e4fc6c11253a062e2c44e4c68f27e37159a83f8f61fe2b3f125255014243fe0f159f9dc0a77f91f3b46e2a8b4d81fd371b29c2c421d371b3895b1501fd373f8a92a8dc1d521253b9fc2049f8da3c4a8950574a936202992b6124ecbcee24a4da54fe13aad4f9ec11e3fcd4e222e7f4a83acbcee8993bec22d5a10ead3d82b63a712352e445122c64e1253a8874593a4c911123589f71b0e28b54a6c1019a9952a13f164e28b56909404994d9ec41c5492a9b152ad0714a9370920e819fa5c1031b4466a4d88b80a24fe08945a6c26d16a909b9f92e54c45fe2027741c1ac924eab53f030f60ae7b939132c42bc6e2a10f1527c7b25448e5b1180a0e1128b22a4563e23e3fc56767123f1309b548574591e4acbd1104a83a9fd3671a5c1dfed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Clash (0x81810040200000000000000000000, 0x40030281c7caa000000000000000000000) :=
  check 9 9 16 0x15a49636eb0889dd2a10e8f2755afb1117d84ec952b010ed8994e11553bb5f613b251a69f8087f1367325c535a7151c24540fee192974f64493afb07dc96761a72d4cc0410b1b3d842c6dfe08598c6df6ed4ac845691113e46cc426e4acc62a428e2ad75840a3c22b314a9031b11e2232d4552a4088aa05a6eb838eb11a11b3111b1141d2a92846a55351319ac455b15384206422048dc85150a745637314a883ca55aed7d852ccc454a592bec4954e44b4e03171f6454ed83915038c763647bb483883c5d1b4d447c462afb115038a7e2ad39882233312b0798c55f6ff5688aa2c4fe3aeb4b4fb1f63ed4a4b88ea3dd71101d4877fa6da675c1e02a908b0fe93c252a204254fe4dc053a1d61fe22652755a0ff44cc4226ff8889d70ab426cfe137254e93f018e87fc75254040e183a37314a90780a3412a7f329317fab62b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Clash (0x81810040020000000000000000000, 0x30281c7caa200000000000000000000) :=
  check 9 9 17 0x87c04435de80c8c27e3609f8dc8dde49443e4b0104cc6e46ef909e4384993d81c27b8d99c8b11186a5cc61013dc44386370713e21a8d3b5073d838cb490bb5129939a548d9250ed39c351e77ac41253b4e6992b64e10e3592aef2a44f854c351125476a7e467f22c3b5de2427d4f9520b193a7ca909944bbe1a10d4ca249f09f1fce2709ed2a738dbec1be0e0854a91556cd421cb19aa3c2152a5891506b4aa4b07959cd3e20e80a1c1ce2a9554bac1cd3e46e2a3863a0fe9f2341f6a93fa1c1f4d63f90e44a544252e4f80f4eaa90d2988fa8493e5107784a5cfeb18689f0739283cc961a9513e27d0e3c84053b2510e3ec352b073d80e72188a37251258d9ff1d42844a031d08b32a0213f071ecf2054c1c7b389127f4382a60e3f9cc8b2252b0d4c871077329ff1511b98c343888ea6b318a8971524f8ef3186854c1dc28710e538fe86812c767f21a973887b3ac97889c29556c0c2951e22301133033bcee425013ad0345886a3cad107378878ff07819de771014c886c555a4546f47a2c49d1e1c27d1df0d266361d6214fb3d88877bfd09081c6e6288c355a9f3c87d40421f073d91f0d3bc405328b1017fa1a10d3ec6d1e9f020657839c61a0fa12d4767eff8390e02a94383c8849d4fe46c341d421a1e1aa9588ed077c265a22477c25da9903f9c4f6ad206152ff809c2087a360729242ff8a83dca43f87b9490eff86c1d2ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Clash (0x81810040000000000000000000000, 0x30281c7caa220000000000000000000) :=
  check 8 10 15 0x7b0456033335a3c11f1599ab44050a0a92fcc471274e156c0c89854c54296660fa9f3986b44c9531c6d1e2241ff1b23e2b331fe479df135684ab851321a07198cd4ef4380bf1b438f6714aa227088ac3ce110eef89ab606a70399c50b9291111d81c04b13e840c8d03275070714051e058a3e6b094ae3626b1708d9e962fb42d0140e223b445c5f35a350b839cd2a15263087254c68f2755aeb0438a942cf4b18880db099e81ee7aed4cc6d2a14aef1d70b1de2964243c4486813241386129509576c367a95c6d1e071869ec446123bdff3d03d9fe6270a555a454222730878da261aef2230108da562a45846e230d77836a54891132561a8d22c9f81ab54ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Clash (0x81810010200000000000000000000, 0x30281c7cea000000000000000000000) :=
  check 9 8 16 0x8489b0758c9dc9f7dc1c1370932be417552a51d61097ca761a11ef941c115839a55240c6410740c261a8d38810b3d84bacfb075c2502102d34250a3b826cef254ebe542ed021c9f3f7d8929541fe23098a80ca8726e7efb8690907f1d48584bec44ddaeb478275a638bb411f258aa0e4dbec1c6961e40fe5592a75151370d1c44dbfdf6f910e136973f89b7fc0cee07f839d611e77529a43ad2e0d386a5cc2790f98a89d1f28f92a143fd0d24ca20d70d4b9c53ead1fe28a791273cc9406332a3c9d3fe6693bb5f20ed11932a9c9b7faa63646488bfc3b9029389d0529dcc29b46cff2511b4089b204235531b3f832aa5fea727e06758a722a9b24e4d9e44da751b0514d90e49cf220e9b3a8914e9dc8d87786a220754dc3491a6a92a04ff0302b4ff1144d0d9b91e41d0d10748c95027f849cf28f1033aa74ff3bbe481a268d81fd3653cfc4fe531b8a8870831fccaa723d1a0c28752aa44787f4e87956a7df6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Clash (0x81810010000000000000000000000, 0x30281c7cea200000000000000000000) :=
  check 9 8 16 0x339094b8fe9b152043d2d0335c252ed304bbad2a1524ac6c973ad36ed12d4a87d255264183ac0c3ecea8127c9509576a5c2528dce62a0aafb3e48abb52aa94db74768ff0848838c9cdd646477bfc2566a778fa3be33096987f12e9322a45e32eb83bb53e8513a13aa98d822a7f6e94b1b5387d93a9f498a9232107177da1608327c5e0eed04ea54a583b75d620f0d09377b7413f279289dc1e36ed03ba4cfe03199552738dbec0934560edd3b5527cbad368f03692e4a9fc8ba3c4a52e22ef920f0d0eedd8191975a753e46c8d86ebfcea5287795c77c6df646dd7231f675a4c0ca9322a1960e753b8791f53e46c11b929952a4fc554a7583a91b7d9f253a549f6ec0c938fb3b92a1df0f3ad2619c086c24ff25838fb6e9dc869ba9581a7449dda0c6ed4a92377895758779d4950cf0929c2561a2562aff09583841e4a9584a7606974d8a511f48dfe4542764a263254261b07819de770a53f9da9511a26c52840cc66d29636953fa9c223037f8a71292281d5370784892915da7720624a3a9653684bbc256859264a07583bfced3580ea49848de6706f468ea594da561a97098c5c92c0e2a0da9526212a5f318da851e6120da7f1039da1649a5e1a14a7f7f88196c42e2eed4ea7da6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Clash (0x81810000280000000000000000000, 0x30281c7cfa000000000000000000000) :=
  check 8 8 15 0x1178abac7682a5d67f1ae2f070fe26315424ed9a8eb04aa94ff158bbec849354662b031da1fa8b254f68a86b1fc20e7128c547e891a4e9321ce20e25544493a36e11e52a7b7d83dc6d2369884a5c1e482081a2d26512129738cc483b84d324c34388fe22a6ebec8b428e113b8a92ad348e1a2a5f21bb09053055389aca254a2e06ff20e22e8898435a95077e9fe06b84c5d2709f077584ccd31b3fda610e42a2e6912a3e50b0922c435fa797da3c20e4a9a4215fa435f645a25c29d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Clash (0x81810001200000000000000000000, 0x30281c7cfa080000000000000000000) :=
  check 8 8 14 0x7cbac022dbb298aa1a8b904cafb034becfe3ba3c70810aa16e92c75a5cfe8d07c9f64f076b74a728bfce2468690474bb1b2784f45829cae4f028a9e6250bfcaa4b9c62a46c1c41c4feff23e2a7ebec1358c9bb1b3e4e211938c6d42ed02b9ddfe8b42a1c4bcfd8a883becfd40e5211641cfd4393c769f622b07759fe360fefd40c12b07278329c4e13fbeced86813381cc4a28688ac4df28b010e5d98cfd0d8abec25ce250bb5fe75 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Clash (0x10081810000200000000000000000000, 0x30281c7cfb080000000000000000000) :=
  check 8 9 15 0x7529c445039a9fa870ce22eeb3ed172f087458d64543aa2c1d516877594f1f09b6e9160eb09444284ea5292a38c540ea43c9612dd7d87508745a84951c5d67f11a49c84c7ce288824cef27012b092bcbc25471929fe4f31445f70d01f649c94dd3a90e551097da069b092994fe8b50a741428d49c8b3188524b15042cd4c73313608550c24c65292b277d91124a495db174248b09d1430926e4a22e2a88bec494ed4552731c4dd68f11381884b75f62068b034a54ea10398cec33becc622a4298d0e711157d8fb45a851a4548ec0d234d9faff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Clash (0x81810000200000000000000000000, 0x130281c7cfb080000000000000000000) :=
  check 9 11 19 0x3fc1c275358ff1feed3d8929da754db4c3860e22f1529707084a1e5e7b928224932bc9e26fb08921e1a112e121d3a374eb1d693294fe287097fc0c1318acbe6e8987088547a94222a53293ad37e843a9c14f358a9377595c8d93a24d4a449fc14a75a2a413aa3df60899dc8d1d9d44bd0e712741c2fd8d9fe0e230c6df67f02749efb3d8713aa247f81fcf6ff69a360514da333902bcfe6b1b7dc561a13543a9c23add9a9090ce285399f93f8dc94a724aeb049a22619ba944d62a1c632106221d42ca1e36dd3281d64a00cc9f3f439c25527e753891127e713294e7b8683accaa14e9fc465138889ca6c2cc662a7086b1fca77e83f9ed15868446629b44cfd03a99cfe358871ed4f196ebfe068b069c56623891508938bb51183846e62ed10746e6223c46e7b3588c55f62526512e710ff23671a6b744d4e315024b07949eca53f9157fa2711819c21fc1fd157d8449fe0735018cfe7b7da07271fed30499ee067f8ed40d2e13c126551d6527f0a72ba247f876bfda681a5e627109a9ee069392f1120e07f848389fe4e26cae4e9ec2764e897d92e1293d9fc0b27f3d912fb3fc4e91b44a2ca781b861a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Clash (0x81810000020000000000000000000, 0x30281c7cfa200000000000000000000) :=
  check 9 9 16 0x7fa5da68b049a3c9d75be414f1b3fa7d0303a9fc37b4c8f3d8979d52e06f4b9f2750673291e7b9287fc44fd528eb318eb14a4cc8c1c4de235de4cb4c19532528df033b90d0a53f92e46cdf031de0feef7f91e11a3aa5e1ad34584c61a22c7d144997fc0ceb0fd4787ebbd157f840e4a46e2b3186b4c4588f7588f0fd52bfd0969a1b3d4f9e40a914a9f919fc6322e36038a16131b1ba76a2aa911626efb4790f4ebe5d613a771fc7f88ebfc284867d3acfe9f25c538455f6853f8455f64325e1a1bb1b7f87d0dd8dbeca74eaa41ac861fca60a17e9c2a5376368b81a1c264a93f8a74b88b1d6973181edf67f3ad261ec1fe36dd25c7fbe446e171512e83c36061948184fc0e53151feed04a4b27b3fc35a62367598c93212d310724e55086c0df66515cfe7b0c641e0620677a0e596980d68d2cb4c6340dfe973891525c27dd64592e0ce75bee7a631f675a4c48cf60f67f41e2a46dba116dd7f87b25e1b038887dc242655209340c7a4e9fcf645883c0d0b4bc35c295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Clash (0x81810000000000000000000000000, 0x30281c7cfa220000000000000000000) :=
  check 9 9 16 0x2744963612535cf431a3e66042a1e6a495f68598c31a3c9d759310faff05f1c4d71b1ec17d152a81c27d2f90c1c5f66b8d87ec551d23a8a94c7b1df1b7f877b853a8781a2c275d60f67f2752a9304667b392a6363bc1c49e7fa1c8a877a1c454929f8d91e639992f23c295de54c6e2621a5d2347b0a215429994e221afd70a1c036c35158da1c7b388dd3bca9889c29508d868f64e82362b19385fe0f69724aa577c4e0610f030a9778438be3dc3cef1c217c6d438f61c27b4ac36068b25d26a7109978ed4a84ad3c42ce2ed98889c962225efd255c204bd170989845c252a7522622a717692b3112f7eb849222c0d68b97845cbd078aa2622c0ea6b979c422e5ee14ac348681ae3b418992b031fa14a3a9e5133d83ac4c4492f44cea3f54b1f25516ef7f812a6f8aaa412f45bfe2a44c89b84ea3852b0d0434869f4ea5290cf6143093f516ef4780f71376a840eb0d3590d89b84954e892c34991de8f27442cf642d1e8b1de23dfa4e87ea95fe86cf41ecf24488dbb5030f6ff3f876bfc0f71b3f92f0d388ff70a553e2631712a7f1268b25c25c44e371186bbc27d1625c0ff318dc549491b0d3852a2770d14a4bbbc9d89c0c12e8d14a49c5d03458454a5a09841dea54549f4367b113cbf54ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Clash (0x81804201010000000000000000000, 0x30281d2082000000000000000000000) :=
  check 9 8 17 0x17c3e66669ab41ccca22cde2b87107132a2d5a9308690d0a44448cf937a147d39a9c0debd4590d404f91fd4e3ec205f31141820f0d4588b5a9c43e465214e63fa9cbb212023f4e211797be54e0de630fd529f67a41821e29df32f446467d9fa51202eb0617f8459bd02a54d87fc351121a06386c8c86a4dfe5f0518685f04997cd2538e2517fbe4eb5680ff31a6c9b5b0e63e5f64b496c34ff88848e3a7c95b5126711729c47f9014d872be4395f25138b4c34810d394be4f9190c459cce21fed34dad60e872820ff11090cb6227ebfd4a7587fbe4a56991143434d1611172974e70721aeb5aa540df0b7e8837f82bc44ff11d3286f5aa2c7f8188dc7440bec136ff97a360be8326c3f9071b81c3425e634390d41c064646d0d48c81028a04ff434c687080c0dfa88a1a8b0ff0613fc352a7ea029b83883c35d61bc8ea1a43481339fc75886bae46870ff43622830fb11d40c0cca86a2df2bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Clash (0x81804240010000000000000000000, 0x30281d2083000000000000000000000) :=
  check 9 8 15 0x6b4297c8192f7f8ca970ef3792334c739082fc8d034b83fc2e90d569c48921c8c80b4c1d72f47ce27343847e467f3ac7b2421ecca9704dc864613723808de8882772f329c4ad26c46e465f7fa1cc6e520e1c2e543a0a4b8839de80c8481afc72a1c46e064048f9c60e3ac7fb950e40c21e4ae54b9763a05fc46468391440e3a1adde82a24710eb39813df711080cbdff1d3ae468701d68791c750544a5e1a8110d0ff8dc8e7a17c2e84f8689193dca25a33959ce0e08d969cc8144838c44728959ce0e88a06ff206813d89ea5b114145f903170eb2e90146b94448890f6319fc85918389ec1c48127a24e70d438444e62b8d37f9fc07330c451a0e683bfc19c920c66739c461a8910191bad369515a1f66b4b889112ef404fb0f70739897039c8622fb08d8392f0199832c044089594c1cef225a621b2546c29a37110bf1fe368910131a5c2260a2fa424a9ec1fc5f9ea0223b114364207140c45015fc1e068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Clash (0x81804204010000000000000000000, 0x30281d20c3000000000000000000000) :=
  check 8 7 14 0x4b8f32f13610f3d3f4ca097c8e1e75cc5113861a20f3f19c790f247421d3679878ce19dfb2f206bf7fbe43f83fc5cde46ce17f8448f63ea5e5e1fef93c80f97fa5c8723439251fe32a5c7f1e422e8dd05fa509c23861b3d07b538930ec890f9389e46543895a470d1952f2f31b947281948afd12ee520613340ce2653782f9947da1c8eafd26f994852bf5118d84bc947126270a221bd115fc0c0cafb438655fa4e1a8b08da94ff048bfcc6877e81e54e650de22c79329c441cfd98bfdf21517d90455244107439e47f38883c3c96bfceb989232307998c0e1abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Clash (0x81804200810000000000000000000, 0x30281d20c7000000000000000000000) :=
  check 9 7 17 0x40dfe79023622e17fa1a97090bfc7337b0447c399bc46c8e528881e6470f868609fa7b11a438e621d824c447e671d434f32f7fbe43988708732a0c7f041bf582869f2732e90310394be480a1a81bac40cca39b04de23690b049721e22257111063f606ff0fd7f8979cc1965eff2e91af90fd4bdfe86a5c8b88d91b7d97481a36ff21897bfc7337b04c6e51fe10a5188881b04e18281fc4bdf6878ba234524282b85f20519ec44203214bb944f607053e899b9412ee59e9c30303cc962e888979825d94847e46793943dc44c17fbe426e5e40e230102ecf6361ff2b819f3058e843c6c38c4409b90c8e7e728ef8d9944b9d64fc4bc46068dc143e61e48490c06467d9ca24303053398ab2b12340dd69b929238d9e61a0634b8d6529832f034ccb17529828708dc5d4a7c983057ea04304ae1e4f6438319ec86a0a7c88dbf50550877b0523699cc8d881a84f66990e1faef182e510f698d37e8f6f9399067a0429e60631881699ac134821ac633f90a7b0d31e68618d828d9d6284f6739583ca350d3f43588169a94eb4da542630f485fe8b933018cc3231cdff2d8084bd4c474ca4c61e4850196c8e1a27f210f931bee0a3fd013edca1ca71121829cd0110140dca12f3f23a529e60a8107995a0608741bad370d9284bdf7230c20fe0ca7941a072121d4b053963625c4366212e6f294ff96a06296366111b52bec3fdf24bb95fabd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Clash (0x81804200010000000000000000000, 0x30281d20c7800000000000000000000) :=
  check 9 9 19 0x20e2fc0be8b839cc1ccf224a55385020e1215023c97d2e4a860955061032f9072904190a05173d7c8732044487ca068125526113173e50345954819f2e18297421e73415f280a34e51c241c304de1cc609bc9b49ca497bfdf2137909f27311a242389bc40d219e8e2937cca440dc31b4590309738845c0d7e3cbe41068982841cbe9291641975217ccf440c1c64af9a2a521033fb86372740819ceaff3e50720e7ca064991f09742936637f9e48d72c7433867408814b86f1312266eef22ef94591b23b0311d81a0e8104a63e5540be60a1fcff07b8da2d7e728495cb072fc20c9333849c1d032fbe4214ae24ce6409ec1cd163f85d20cff8fb052afd23a3060a45d1d7e8d30876990541bf57a2070521e8f936fd0898884da3e8382c8440d360839e8fa4940e0a20c9b40dfa9525e34c838f821f252bb4d0e24b2104a98536573f88b20c47e0a7f0ca41a1dfabd8d89b0673c9fa9310549818643051034dbf4fe43b4c7e80fb2140ccf113f5368323a1368780890b4e0e8d9210fb41c6d0341e0a0d34392b31244837eaf5fe10135880984ca50883c6cff82c7441506328328ff82c0d2e7d0558e84ab4c8304d69a0649507391032f9068982af44d90620e0a4a845c15420838ba1c21e026528426e4a959039b9a7059c84f6225106541a1c9507f99d063e97a4ac14a144bf502a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Clash (0x81804600000000000000000000000, 0x30281d2082010000000000000000000) :=
  check 9 8 16 0x7da1c4a8254f6255df3d4860622aef7da1e10398c55fea70d38a834e0a4f1ba10ed3829fe360dd103869ca80995165d07fa45a60ff3ea6c8b42a1d5208169a549110224a7d48869c6d4a7b57c1c2244090107338cc5524054a6545840a9ca54b840a444ba9c9b2943790226c9722d4ad33589b044a0666399bc224e28308145a9c9704597da6418833da950e022e16974093648abc08332c6e824881a6871068b9c8834499d027fa960a34c30a04ff1167b083106fb2c9164dabc428f62052ea74abf40717c995160e17fa252e2241f2a734cc429e1a6114e23265819f2869fee10ff3ee3209796bed1b86883bfc65998a704b94ee12461afb41c21a454b8435c33f53bfe46236a512eff69cbcd60717ca06631f2a50a23d8fa8d2241237ca0731868a77fa5c34e1a913c8389c2294ca29c539c47da44119348ee5ee17fc8c25df6538435f27da9c97328ae23e6f115488869f32f70bec389c2a77f98d0ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Clash (0x81805200400000000000000000000, 0x30281d2482010000000000000000000) :=
  check 9 8 16 0x6f4187ea0dde6d03ee2b211fa1199fce6070533a5e8b21c1dd062232103bc46424646525a570ff17829fa83082cd62a414bf0345820ad33f916410d33fc1c418889dd0741606574a845df68334d033847d83ba0d16488834ac444bcd620cd34abf5df1b0da4689aa34797ca328ea2a438444fa8e9fa4693c1dd0669a1c4b907699069518811981c5d17211f2870419bcda4dc0df038ca0d1a8ec167212b171114a93737a1f0341c8384552a8d8b8ea43a3af991840e3240c8da2c87419b4207194590e7d1033e4d611b8ba0d0382a35c28107d4b88ca060a1014394f351074391a817c897a9c8a888b4e5e40895c44fb2064297778889f7213bcf90fd4160620a6749cac4ac4860afb499a67cc1d2aff0f2222fd4383852e6b0709e61e3850236c843f64a0fd92a3270a5d027dc160634c0fa6b1e4a227b0370a5dde206499067d0fe4b906fb03e9de9a0fb2196c04818ef06169c5e5a50bf4175a60f23fa4c837dc152ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Clash (0x81804200400000000000000000000, 0x30281d3482010000000000000000000) :=
  check 8 8 15 0x222b90512c9f28908ccec2dc5d128108b6983bae4753fd2625c8b116d326cd72f0b95481bcca44a0c8cb4d0234c1066599bfcdd7ca1c0898b90f11419a610e7d7f820e22dd285021de4462f2d2857295081699160a141cdc17289419a69511f2bd0610eb92548369a062e34df20da12add8d8223376e8de894084aceedd5c9fcff81c143592a48c48e071734e0e7e845d0669c141028d53c0c255a61431581c1c495a64182252a830954be2e92b4dde9584abbc8981bf63613b7ebbc415022571181890c0c9334c3abf51b779f446c959f43ebf60691a9dfe12b053fc85a3669bbc70a0a1fe2e1029753c0c6983ea4cd34a859222dd81c1c0de8308340b4c938b895044a04ff058184a92650c5ca777bf5727b1a63f6061e5de0f622270cd4ff030513cbbc878d9f23f51138421d267d94ef908a8f29722a9397bbdfead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Clash (0x81804204002000000000000000000, 0x30281d2482410000000000000000000) :=
  check 7 8 13 0x7d877845c54e2657cca4469f248e62396230d0ef8a915999113e90d445f6ff0f93ec7283ee5e717c9965221f233ac0f9ab9c491979073fbee1a0673e55286899cc5ca6f06f889157c8e172bedfe872061c2fb1f62845091a718ba0ef91033f5163f5ca22c1cb2b8b9157da0e717c996524dc48a2cfb4961a07097d0ae53e5febf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Clash (0x81804200002000000000000000000, 0x30281d2486410000000000000000000) :=
  check 9 9 17 0x11a3943957f1702fafd028b8e890bec3fa04103039291d6eca4ff7c894c0c1f26d2026e97281254ff1704091a7f42e5207323cad7e8b3fcf620422e2e22e3aef022aef9599cde22e839c51620e7169be407738a2c7594a541de3a10345a2e717cafc4581d46ea04953f839b74de551171d12a81ae4ff33c15fa11d909748a87dafc6f81a340da557da3a83be41ee4682a1611a1fcbf82a54243074565246be5f6252f913782bed0b1075fa351673038cadf212b3a91abf72890c14f91f272a35f6ff22e1fa46bed2a72ae582a10de1f6ff0d337ae5121f6b926d0e1752a21c951296e9033fa2c4381bb3f40974958684a9d4484ba43c36220a2c865286b75f2fb05c974950959e9ba86be5f619516858382e5126f222fb1ba172851c4de7db94224713285f12b38be5428b0f9394de458339bc8b858375027121b117da1c5c896c45f67c81c438a865286be51145a55faa90897c8b982a160817cc8d0b22d7e08d40972631117d8a97c97c0dd7daa652889f3210637c9e43e4e611611e561f6dd7c9ce52111468ea40becf986a5418d1a2350211590a2e7cbee52bf0fa172e50e24487119d7216cfa818b8389125fcad167b838409c4dd102b9028c44e2a91372e62f05106073349125cc44817d85903a912fb4ae224adf2dd38a544461a1f2734a922bf7e87c9c40e25d208829f7435fa54910fb0e21f6839c57e44b951a222fd04a6660719498e564783a2c20f15469f20473ecac8b3a87ecdc2ec84f982bed2a73051388b24484497438afc9509146905255fa457d85f9c5162344451a9505f22a8cb965212a5988afcfa81089469063e8f2252fb41dca1e4205fa809f416c679586744894a0a5b2360efb4aae582af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Clash (0x81804200000000000000000000000, 0x30281d2482412000000000000000000) :=
  check 9 8 17 0xe50c145a9c9b0a7728244db3f2fc48c8c8986891a5ca77f848e1e7fca50d7cab42fe061157d89b81afd4222c488ff3be7623aef40e2e6b1027921d4e20a40d2a813fcb9040afd22af09581a0a20d037295e256e57c916a705ccbc8721a9b5a87b22c1a4b92043e5a72f8b9c26b1f2875397e858881ad052990d4dad4036ca5f6253337c9cd2a1f2633ed2e45c8b3d936af045a0b1d2e4ba262f9073459ecb94a87cbec809ec12a919ee2e7f26c25263388f68b5fa860e0d32e496950c6bf041636839cd2a05339be4e52457efb05cc0c9582a0c34e3a103489945d20c7382882c6c3e652829cd2a236489947da0a3edf2735fa2c22c2e4e279102bf8b8632e52e20ef9041c5d1705266116737c87c9f67372afd420812e6567f2668b0889f5de7c87cc1d1b45a0a20e5b12b88a2a6720a7cd2c4465672a0add7d9cc31a0d2aaf60888bbcf90f93bcca0914bbbdff330a7458e10f2a77c9de1de771167d1f2af10d4587f9f69722dca1f653a5c8b7c9ac1caff8a91d868259c4c17c9e65e3ec306761f69797b948b1820a787c8ceb868ae0e138bec3da9cc17fbe50e1f2af3fd7e6302d5363b3c81e5167f98d4e7789108a9f26550a2d7f0310d445de14f03358207318ec54207318e9230d3cb4d5a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Clash (0x81a04000084000000000000000000, 0x30281d2282000000000000000000000) :=
  check 8 7 13 0x40d0542cb512b8a88294aa724e06132bd414a585a3c265fe040a52b547c0c2156aff8a84697b350bd42bbe1a454204f6992960b1b25645c2053a1271742cadf24d9325287c9f46f578244ee7b122434ff428e66126c23e2a8fa2e6f0f644a657afd0f92367f30816d228f3fcde11e5b08f2d8fd0a592c16373d1420e699205fa40c23d43157c8489cc52a3c8182cad4e131252ff3bd0b4051b1501fe4ec84ba41206b20f72740d212ac156ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Clash (0x81a04000080000000000000000000, 0x30281d2282004000000000000000000) :=
  check 9 8 16 0xb5052c2c4556b1181a36445fe8f03dad4a788885af602445f29923a14e47cae22445fe266021b495a949d7cb042056a52881be4bd095bbd5221695c556b111525aa6252c6d1e1f2a92f4a1236b54c8ff274116a120606294a17ca9c818818883ba6602b56097408ba9cfe858d91e1235aa644e88347af4216775a937112162351e1dc4ca9d3ac180829e2ac14449b053a758288c5df213b170a1458834e8304e64094a531cb1910a9b8da9d0b0429c491ac8838ba1623d4abd7e88c9f442c419367d47c443e6229908acc66621446d0b98a65fabd3040bf358a89e9fdde0711ca8f98c6d0b26e224443fbbc1dc3ba366a88c0582b57fa1c8b87711f7f9f56a5288d9158bcac48a9c7f88b4e922bd09ea762e0a592c6c1dce248a757a7b7e87ea7414b259da2c48c6c1c41bcf691928fa09192c2d16bd01f657118aad51e26c7fa2240ad40fa979288303bc94f69d23cde8d91b7faf53224b1b22c45a744ad161213694c1b6428ea6b0b085c6c6f3693a45c0e4a8f0959cc83a1841a762e4788f11e9d294256692051e8b81911106a526412ce68125613240cf4e68c9069d8da9c40ca60da8d0fe8122e5609d204e32b127a5a067b09d3f902264812363e9e84b92c6cee1bc90a641be17011214c8e2469032b4784594c4591e0826d9e838a3c7f206569d53ad58305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Clash (0x81a04008000000000000000000000, 0x30281d2282080000000000000000000) :=
  check 9 8 17 0xb505aa061a225de11b53c4d0588a3c82820b0b454be7b8b889ccdf227422f4527c4dca10b5a9cc3e4fa5aa3c9b4ac1c07b88c4ddead046a044552b0d20ab913a809727b8387ccbd05204868814ac55fa1ad5a45c2e49d13a6b7289d4a82e4ea5d5481adcb173dc1c4e812e6b95cbdca216734abf4ad3781f29d2e60b2b42c20495a293a39573071ca2e48aa062e485de7b09d82905408c60c675728797782fc14f94aa3c35ab4fa1154a9732b04abf44abe4a91021fa952a5f2ef959d68f1faad53a4c256360fa831bc974088387ec641acfa27627078ba04103177ebbcf61f28284ac14d63d98403fcacb649c14fd4a830a54a920e81445f21213dbe5de7d08d9272b82913227057c84abf5dea74795aa506f4a8959ad3a096d2cd69d0818a87c9bcd6958b8e53e40e59cd05021214048127a5d727d030c1482c0437a45725293613d3b250414c2b91ad221442fa4491c04102489ac7fa59d66f4ec5cf620a52a4412ba0c6d4a8a8a57c9de8083e6563f1f22a4ba9288642d334098c4b840a5c9e319ec40a6e0e7d47847a944154a4ec5c951258293619d2a0b9829364bcae0e0b982a444ae0a9d256958b9bdfa22f0d0918987b8bbbc4dc7135bf55abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Clash (0x81a04000800000000000000000000, 0x30281d228a080000000000000000000) :=
  check 9 9 18 0xca6136cc48983ccee3a8bc0c12b7ca06256f997c5cd620228b337ca071789889a2c4f4daef086d6ccaf943c4406d43cd6620b59ac3418d6b15819d612aeb828429a418e0682c6c44e0625e0a0d68512e7d7ccae228f08b4b88aa1a79094c3e624bc4e0675ab445d0f3bd0e0d70350c0f994c3e0b2b07cc5e86857e82b6095a2571712a40840cac8b7cb04ad27e26c1ce52409732b22e1efd21a04bc55112e4e32b7e95aef97854c440c1369446335877d5e57033ac3e4ef99911222206a994c550510a54be42530335a0a4ab065612af9204a975c3d1e930810498de8ac3d1b95a560a1ac950918da1c8b77845c4d0f08187c14877c921254121284ba6d11695929fb3b087c96a62426d206365cc16063bc8891347a37035684e93c0369962f2f4e91e8b12b47a541bd1e4088da0412b27d165e8b8b843c6c8a8185159ec6d0e6b0974e91e8b77bf4254d62226d4793a4591b0f2fd9d812afd3696c8b8b88ca3c11719419029d04a9026b9fc6cb982c0c1fe260369acca8725c0ca8729a2d0222c45a5454e5689c1477a1d1e20c20e066d0899660a43a2c814ebe582a5081378814b8971fd1e20682a5c82a06c112177823e623ecbc3eb94fd87a0a81be4e60fd3cbbd0f07ebbe2282a1f2f06f3c8778a987be4e68f4980e68118e0a7789518dfac1296363f47e8914ba3c32847a5c7f95be51b11d4460680888c4c4747d889272b7cb9427b1181840e5705206fd5290f04ecbe7b1313a428858892f43d11415fb2b7c814a3ecf51d95be5113f5828107ea05f2103051e47d3f582953583f41e46f3fc0d4a80a04a922250e062a41f4fd95a061ef94d91b09347887cad1b39a54414e62831f72903012a445d2a8983ea551d60be5d699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Clash (0x81a04000000000000000000000000, 0x30281d228a880000000000000000000) :=
  check 9 8 18 0x4e8ff275fa20e0f2514e883bfdf26b20c262ff35bf53210b45c1c1acde9107d1964241dfa1166f242651ac909065d82a651e3f447cfa7b0d69d216077a3ca6991f4f6810613581f6426b7f90241a5423e4f3bcfa07d7cbbc25a752047d90c1d03121828fd81c2d1e3bc266260d6874960ef924a89907054ea2d82a50468839447e85183c057a6f4e83ebbc1d7210fb0707b37b052a24a8fa17211213e9028f5ec141054ac9481819337783c87b30cc4815ebf54ab910e0de5d4588b08118c809bd16bd4783ac8b89be4515d67f93301bccb1d38a2df24741ce5a4751675c843951e7fc4e0307077d04ba1ff138590e08f5293c2951e4f4ca5d45c4532a909d83a221ca7b7f903072a64bd47c94ff08191b074994a434ff5e97c09975b9408a6f7eaf60e0fa4cb95ff2f35822e0677c7472a6477a9445606081cc69b25869fa7f8ff1fe8f1ee16bd3c83be528b1dea5081a3c77bfe229907fc2e2a86af626ad0a0984fe10521e4a7f274f6458459ac45a252120e7ea051e1841fe409852afd07fa54c20256432b239126140c1410782a04c211ef9416068b4c837a3c8b010e3a613b916990e51ff014ca55525084ca2c819fabd0ff7e9342948b819ca20ee54c9e55a111269dd01080c74f282c0c2230143b949511d80a0a11181c1ceb4583fc9a46c152a0778ec0552223033fc9511b0172a656a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Clash (0x281804000020000000000000000000, 0x30283d2282000000000000000000000) :=
  check 8 7 15 0x39526af0deb529425d0352af446d6a53822e0e08b6ec1d7ea95e92685092a4d5e2066f5a95224d4a8f0852568b8e88310528a0441e068b5283f9e43784a9bce63950abd082a461e378299233c9ca610953d9cc378793dc0cfe81043c3e0b1b53812707869446f22c1ba72c1cde9508b6e84a5036ec1e1a7cafd5225e4050e10ea95fc8c41dca18483883a560a7348e1a10f4a9075fc3505406066f5aa642f4d24c922132f92690315ebd23493539033e4869f2991f2a53c88abe421b0f7ccc447831c8dca3b91654a850ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Clash (0x200081804000020000000000000000000, 0x32283d2282000000000000000000000) :=
  check 9 8 17 0x48a3d3f253f40fa9f47ad41fea52f5fa08d9cd3e379fd32a704f933115a85a93252c448192898902a51114cad5ba1fc1027f5ea2249a1446cb608d2891b5ecc488b84c24eab4408dd236869fe4957a29502513fa654e1fc1bd168f10145a64478514ca7c1ee362367f4ca9c1170d475014cad642133211324948b47a441028f929257ea9411f11468894cad43f8145027f4ca9e0a6b0a57e83783760a90934a51ba52890984f71b3f4fe814c870a3c80c1c3fc7f3b8dd45a656a0ee45cc4910fe1f26f45a642663614f317fa955a790fb528ea4157a1fc3fa7c374fe0de3ca043ca5c9d7ea9c4451ab53d8a716a2d5c27c9029f0fb2d9ba25cdd53af50a0de24a6f4154a6e9fc8b1ba46c1ecd6791ba154f66f3fa9c3f54a069185fb31405baa9054c34e6404e13d90d448394e645c45bab54ca547d85ac6d110858859d517113fc92408e69f07392881839fabd24d0a4445086f26a37a7d7a8b0499cc1ba8b1166f42d22bd4f93b250509d48d4fad51e0831f62242dba7daa4409525e90723a812f4a9379267f08f5a80eb0d6ead53e09f6ec2c7f4088f11e890ce4791185b741fe770737a2d32bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Clash (0x81804000020000000000000000000, 0x2032283d2282000000000000000000000) :=
  check 9 9 16 0x8795e49cc4972942961e9915e5fc441e51e1235ec855f070e5121919de0e06ea64674ac461e294ad10a548a939a64728909ca670f648532734a9bab58dbfc2a45ec3c5ea5c8b4383fc6f4c94aa927caf4a83fd7b1b17aaf5fbf414a959582d4e71b17a971fa203074fabcf608b57c34236a15aa7c102af3e84b9cd1652af51e11641cdeb52f4a54cc1410a6b5f86741891cbc24d7e4c89f5ebf48684352aa97e8529e55a7f938a508d5a9fa0defd5e9ec2356a5ea1417aa7918a53c90ead4b8035a561a995a97a7304c90a955a8ad5e906548395214a8e553a6442af4a939bfc12335ad532429522645a9ed4e16a992b48345a7c41cce07097a854fc949539afc2d52a548a94097e918951bab52b46eaa5fe11154a647b2b54a43840a1c5395a204a74392b2312a830f64c89512a992156a549cd3e7f8d8152399a6229539437af45388139507498fd5e8bf040afdca7c90d6e94e931ba205fabd9588dc8c0a13fc6ca6498409fc9339c153e7b072848c357b2b22c9f35ab55efb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Clash (0x281804800000000000000000000000, 0x30283d2282020000000000000000000) :=
  check 8 8 15 0x10147901609cc23b3339813ae58ea0b07105819037291f475037cb0516a1045b950d83883a02e50fb89a3af960abc86840df2a14591ead060a3df23e55a08147c356a4850b1296e880c2d6a1855b0d11d54ccc2363a0e2f95690a24a42c356a2370d47553130673295a4e882a84b5318a12d450a14202b58eb750204150d21ad6ae8f0cec108d8e83fcee1b0737c0d1641a6443425315406660de9d434404ca8142c1c3760286a369945906054c6c8138a2d5e07c9955205d4ccc61a8b2455abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Clash (0x281804008000000000000000000000, 0x30283d2a82020000000000000000000) :=
  check 8 8 14 0x2b4f32321a2b5f216a630f998975cb130f220a99c1c20f17829f2254c2c131872c2c4a62e7b07b9a9f2ad080a449e1951b6eb06268b22e123051bae53e5824aa0c89844c9f0541806140c4cf68f2b5f24a95245c7cab44dd1b829f226f173e4c2c10533a93706d829943e6568d9ee260cb1b305068f45a940c721253135492a12e529f41725b23502121299f46b4b84b9bd3a2431b2754b133d80c297246270d23686886cd6268b56906bd0a53691540422f152da9d2a40812b1746a0454840bee430d1ca0f28d2762e54c744b811b2b86a5d1621a4ed2d2b050436965f8b840c75ca08d94a050d10d46a5d167b08d0fea98b82362a9523ae53ea3e0e08d86a2ce511728854c5d3a8688d12528a3c9d89be55a08ba4a8f7c9b41f27d4781be57055ca544685291af947973392058293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Clash (0x281804000000000000000000000000, 0x30283d2a8a020000000000000000000) :=
  check 9 10 15 0xf2950934a82e53a4b9ec93256067c81ee0641c5d0109d8984195e070545a947ca061f22460a42c350223f014144167f035e88bbe447879408735e92b010952f61e1ba812f447a7607050e612e48c35021f32109e102869e606975e94e9e2470f23c25c9d256063ec12b234094b033f895479ec23d029395a644ae1a073959fd7a4a81fcf6811cc455068b47848d32831ec4c9fdf71b0c21325297a7b3c88bc945ec3e260713d9fdf624c49854a4c8b47a1b3112624c07b32a2e73138693a717cab422e2e2045c9ee06415033782150206ec152981a0572538787327a10e853e843a14d2f93943ca04954785346c8f1bc90a26831ac275f21ce0a6ea3a81103414e63d8359ec8185d829ba7395a553222c23e428c85ca766a8ec0c0da8309bce6268b24e2e257134a822e7f37045c85190939bce4da8ea3c11f194188f45a74b981c1445836a0c4148729a2d0225487a260939bc962e10737829b4484958b86d82a2d1e20c8b4ebe54ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Clash (0x20081804008002000000000000000000, 0x32283d2282020000000000000000000) :=
  check 9 8 16 0x256f90b989a56ef2268b02fe53159189f48d2e45cfc2551a2542a4eb218690d21a37573212a44b5521025b234e69507345845a3502bf8892911a810dd9287d90a750d7c8a1840c344fae49da58275f26d13f95a7c8b4bc851582886b944f8909b53a448a5cad2a2528d4351673086a2440a764299a5dc207cc1502385cb2b0dda2a2c3e5ca384204e29d1054f9cab920a7081753f055c94a979090d8ad2c435ca4a438a062a929720f28d08190a750513e72ae5254bcfcf7071524a81ccd69d12786a2f2f25502102670730ea978681961a71549bb2f07544a2a0ea736ea541cd2a86afe221117792a675284ba04b9040ae4f7271156ea4e950254819fae64e8ac5e0afd09d7ca1a8884953e6909d09d289b5f21c5172f3587caa41f339869ca7114a9126711898e10e207d4e9c5f21c5c2e509194a2d7ead08d7283c9ed162fd154a82fd160709c57e8b7293e8d20e1bdf28881e4df45047249f4ea1fb370eb21107a5be60a2fca7088a36566711a94c1dc29539882a34246527d1f28b8bf2541c57e4aa3653151ca3f47d4a83ea54829c2f90712565270b951a731053851a20cf29740844c148b8894ae4e8387d107378cf2b39a5441d2a6e9fa0532ec847ea433f2423f4f72782a7c3f5024a89570b9572c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Clash (0x20081804000002000000000000000000, 0x32283d228a020000000000000000000) :=
  check 8 9 15 0x10d9fca516dd38c1c1fc9729805b9f9cb212ea5d03838274ff050374a6553f8e14153b03083c153a973dae4257054b8485c26b0978387720cf7054e895a32530e1414f69d0950de50c1449e0a4ac0cf6839cc284909427b8292a7f0e52e93a2533f52c142dd2e93b211221425d274f70382a5d72c10c192ab411a851ecc19784be2286cfdde4f83850a4cbbc1c33f86844656ef398414e69f60816e530508182a7c2571170bbd167b818a9394111819cd327ebbc1be1a1ac22d824297e7e04ca04baa9132f93be672f1fe0812ec44ad05c90e2256c0c99779ed2ea7091838f611a7710537a7c0da9194a0f0360882bf49d2640814e9fb07264e3033f87eca412194c1ce27310208d8aca460932f983c0d161230d1829d071728e18693a1b4f913aa2c1e067f08d388838da7c9c60644e1a428f94ea2d5abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Clash (0x200081804000002000000000000000000, 0x232283d2282020000000000000000000) :=
  check 9 8 17 0x1c29d12e60ae48b04e9bc7d2f89d45ab422d2b8385495483a757212536a951722d832108f3792e458959ec1d522c112e07b4ec95fa479f5175cc140fe7d5ca542e488bfc44642ef42905608950a14aaa4793051e1de73304294de534b825e0a71252ad04fca67a7f86d27ca656b04469c214a6d1c295609528f1157082460a717e84fae44651d3c85c9e60a4bbfd8256825582e14a4b912a12b11548f20a57f9b470a55830f47cacb6214304de3693e0e148b94879de7fcad2e5312a14a6d2558213e4ab04e68f358951e4b912a1fe954c9cc10b2b12ae57f89f5c91e1ff13050ae5294f85b12ae527dff2b39b0407d95b95fe1c3131fa79095c4cfa5cb95de973d8194e2fd0caad13e20a717e80e32987c4d5a09140c3c9f6094c183298287e95b2b1134ae22e177840c153e7b45a9c028b051e7311e999589f13f8b88ba36522572927f177cc1c2e9fa9908d8387cc1d3a4cb051604ad3f1134a147c8f960a749107ca748f0ee99959fc08ea6529378fe657c8da1fb311230d2987ca64a10da7c9c423aa17ca750d83a2d5abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Clash (0x81804000002000000000000000000, 0x2232283d2282020000000000000000000) :=
  check 8 8 15 0x4aa0a0a14960b2b60ae441d528b022d52718390a41c224deb9608928226826f608fa7eae60a56a5c2b60ebf43c03dae69b052fdfa4548e91ab905ccae4efd405824b42060a46ce4fd21b151faa98384e88bc153e7295204eae48982a7cf7070e525572125959cc95ae5170449751d235729f82b04ad14a2742e656c111255e0e9f8297efd3787ec54c1111838fd256a52fc3182fd2e2e95c1d1e1158bbf582950fd22e1cd73051ae0e040c1d7292c14f656a7c12b1180b948a817341909746b256220e5446525956bbcfa12afd17e11b05609de568bf7e9ec2462e5490520b210ea469c2e53985fa34a93f48b9c2829ec4552182b050209590a730586c1d16af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Clash (0x20081804000000200000000000000000, 0x32283d2282022000000000000000000) :=
  check 9 9 16 0x306431742c2b6067b02a6433fa982d642710909f56a54a046ea766609d8ba64c109d0dd88ad4c13586eaa4ff2181c1c7787b41cc12940f7035ac14873f820ce25d1294160eb52948a8252819fc0e0a11b0520d4a88b0431a06ad35c6c0ca17a439955a639f9de11399ab42f4c6973042228508170b06665f0ad89bbe5e19441873439153757a852942f4da17b1340d4aad10a142738290241889c150352b0636077a94bd8dc4c12a8d31895090c5e364ea94fe11170a95de46445d8228633052b53f033da9c3883faa49f2b61a1327f4084f9acab82862a8d264ff138d8ad0ad285ca8d2a4276424a496c452154a64464a0c550b7e93222a8c974898386556af4408c139816b11909ca810709c49e732760e9f9983fa8448ab43f63686886c1c3e4caad15a1960e60ad6224e82256a7f4087ec1c15b0788c3442a04c619c444ca21b115688150c1cde992520fd94cce0e8d89a9c49156af40c140cfd1710216535199052d62f1b09d37902888444e2815ac1cd69f81afc398730e640c557a17a6520438666284e1217054f9ce0e0af0b29c20aa58dc4cf61195e91a6527c435f28a91b528971358dc54a53e57b135682051b375113dc4c4a8de8312e254ae3d84ae0e953be16730829031b4184ae0f0b1ace69f25e242832266120b158d8416363dc4c8340a9582af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Clash (0x20081804000000000000000000000000, 0x32283d2282022200000000000000000) :=
  check 8 8 15 0x1331b0dd4ca1c4b93a0894aa16360858a9cc82a75fabd29425c224fe4bc14957eae44e89d4b8fe12e8129440c976ea2414393c5cfe4ba061fa81486321022169740e42dd44c14955cb0446d1a4b93e046cb30382a7d82054bfd323bdfa14a295de72cfd82970428ff3d9f84c8ff3f7e982132429297e888a429960cf5df0307d4c982304998281ba992f67b0321dde7f8a53fc6ccaa714e12e815286b4f83d8de1edbb05254102952a41ad3e7b8b819622225024e8f73d77a9414e812449f94a434548a9be0abd7e882a845ca541224b995de7c92aa502e5bb053f82960aa1234818c92a3847e8de810976e87f42e0a7292ab944a7d82af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Clash (0x81804800000000000000000000000, 0x232283d2282022000000000000000000) :=
  check 9 9 16 0x41cdec107f838731228e9bc13b0518cce8dc2d82a104e51b50c55113e4ca86ab4285fa82a021fdf22d582071839942a438be50d32ab40ea8f434862b51247582b58882aad4a10715aa2450be4c140846e632b23a812441948d9a6222ead5ba23d0d2d41fa713282a4e265568530aa8f5ac443050a222b56ea04c62533316b0d07156a2250be45ab742b5126e9826703b5687112b31be45ab048895491218c133a3c8892216a43479422a45096a810868f38886a232b908dd202b519cad2453b0737a644562e11989cc4dd18d01129338913f8c6810993f9174a6666f83822e839c5012e99519072ca6663fa2e6f7e84c9f33107554cd4911fa8ea0e0614ccc61a4886b479bd5abd0fa2d6224194220ac14053a05acdcc711080904ba6d09127860ad6227504d20a182b588cdcc66f47818ce6fd2b4990718882d62271305025e9174a53b0714c4460e17b35445ba25281044c64babd2d84495263111569d41112098cde99048c95ba8caf4868f9988d1d410536c55028f081103114360e2031d11d408d247c45ba990829c4e6478992ae47c153a107279cc829a502c1082bf53a398dd107234de9d46d320756ec94829ba4497422491219bd1ebd0bd2f8994456a46ab4d618288a04264839282054282c962f1b1195e9028282eaf5ba3762212c694549160a361116ead4bd3042851209988ad5ba2d5833705eb764a7e831ad5831727a3e169f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Clash (0x81804000000000000000000000000, 0x232283d2a82022000000000000000000) :=
  check 9 10 15 0x8970a3c610be1c2409bb1d08eb75028691b114cad44648d70888a6440a349d5ab045a9821f41bdc29d23cbead04ec06322030707f8bb751954841e029d1078086b7ca3c41d131908f83b757a264385831b20436870c462a1d49960a3c2a6222225d4c9820f7110d6c1265022a74f22a889113749f0b0e1409ad1e5312b8e81adc27d40517408dd88c1d6b2100de611ad1e4093b25ac8486168f4f420617198b813a6b378e20de911c51f2504894a5392a32fd5e83da64508718aa3c2651e8d8409ad0b2984cc94a10469aca67195b056b051318b9130fa7b25622122650f27b56808297cef9fc6caec106b4081f4ca811fa88982698283ea05c20fa0ca81419430506560b845093d1b58288834cf53b0f2ba3c26a538d93a040c14959fc6c9d3f888b851b77827450a545b3b11128637050ada2b851e7b528829ba691e43766e0a590c65060fadd4ba044183750663294204f232a2e7b47c6c21a95174a5204f21848ba060afd11a0e25d0f6a53c846ccb3138626ad5e84196a8f0e1528692053ac11f4119529f3172f45ec6d1e0f6b5376223848ca74a12946e96a8160c84408a10b588a049d3d84ad6a4194d190838d8f69d1cd82222409bb254dc204a55096a0296434f9dc94a611b2e9848d98239ad45b95d641c56a6e9f414a5b1425307d2067a14e9e4f92852c96331747c153ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Clash (0x81801810000000000000000000000, 0x30281d6082000000000000000000000) :=
  check 9 8 15 0x816e881c1472ad4dd081b9481b762284872becfe8f4a83e5112d5ca8490982a542328f378b583a0add4f88189f8cc249911ae51331f6420e5839be0a4151907d8ca7606dd41bac4a8955793e095a741553a958288aa55ca0ad7c8ad7289492d2a8f3fc9c7285b4941ce2e7093111ee194b952a3eabdf61f47f838bed3b050ad38b941f5fe087929f53add07f9b5ba5694c0e54fab50a0717da7d3a8f027ce29d06d92892a748d7da560a1279590723df6957283ea2e71105abcadba7381a4c27e56204206160d6734f926550359cd3e499c427b054a89556ca4244ee49824d2b2512540ba4339bc9982833c2c24cde01aa0ce3253ec6485867379224cc15ba9d81883b95192b40fa9d8ca222169927e0add75acc6e8e106f32a1cff1fd5a059a4653152523e436bfd5ae54141ca6d8285308c9f64b1741d0524a7721e06dd4993210e0ee3f996132946d111263f88d9fdf71507ca341fe36fb2a8934c881bee1223640c9c24c826d92c140eb3146896c95f28288112d92be50593898a34828939ce36839fc90a2a82a0e7fa4df6e52222371510607d439065940c46061540ff1b39a049124c39c851182b752abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Clash (0x81801a00002000000000000000000, 0x30281d6092000000000000000000000) :=
  check 9 7 19 0x3e480845bfe0622f2b7ca84b928c2255e0af033e4b950c14399f68597208b266561467f7dcf50b049d5f2b404fb8ba0684ae4ba4a4ff368fb0b98b9f64a612a105cc5e567dabd1a0fa610e2a3264af4d47ca2f0920e1ec1668b0795884a35057d8165292360f2b22efb5788382362b457dc5d467320695bfc399093ee0a256730848fb1739a851ab97ea5485018cbefd1f4ea20f2b1ec95468999b41b4eafd1358a8989c63a8d7f81033c8e6638e9d572081ae4ee752541de067f9f44a87ea548d398fa1f422f4b39a565222a8d7f87ea543f917709f572fb51811594bed078ca02712467d8fb4140e28d2bcbc8ba0b073983fcf48d40a54891023ecfa3f5054aae55e59b94829054084087d72c1c4252a244ee3e8810538c9d5055cc0d460448e28d7292f4a9cc82ae4256524143f52b29959055cc1d2357b743f5667d81c6328abedca213251c2385ca8abedf244411737299470311d959f6f91358a842cc49588b95fe07538a8c911fa95038cad257eb9572ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Clash (0x200081801800002000000000000000000, 0x30281d6292000000000000000000000) :=
  check 8 8 15 0x42dba75082bed3e3ea742550209597cfa37bf5054eacc1f26d394d21f492851465fb1d04962f417ebe53a1231147572ad0fd4a8fa1fa614242569d47895235fa72bed3e1298aa5446b95050952748d479bc7c91a7d04a86147a0f297e88d72895274274ea36a3c8d82bed4273044dca094a34bf3744d5a85bfca62344651d08eab4a250c9450a55fa6e91a9d2060e8b09f569250fb1d72840b949d0eadd9a856873274ea9f2540ea9592be5fa13a1cb0746a045c8fd4e9dc5689d236129f23c2e4ea4e87d424e54687d07d8e9f3257e9334b358749ba8d0394dd299c51a9f0829740a2f92664a829ac8e4648b87d1a4919fbf4ee9d3fd161f2e520a8d075388a18287e9f51972943286e53f52a11af92555b291f224f29265fa4943ba84592129582a74222ad929fa0734f8ae9d82ae5f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Clash (0x81801800002000000000000000000, 0x2030281d6292000000000000000000000) :=
  check 9 8 18 0x1fa20a9511a0de9d2360a72a3d3e09546bf423d3a0b93a9646f4ac1446a0a1157ca346d47972e5508568ad3851e9509d08d39846c14fd47a544686d2351e5cb954211ee123423dc2e50daf956becfe59c9c13aad8384551b330e57fab5f6080a16669d59a2c3a64e1275ca030513223e2afd4a916045c04e25cc142128d0e72797a0e47837915839cc8f06f93c5dfa950f908b984fe8f0ea7eae52a45ab4388fa11b2f4a807b9497d16711278b840697174165e2672b4860e95224e60385163e9c51b1920a890709767a95409214651301cd1b1938a4a243074552b2b0969b5c246a02071b0954611fc2524b4a9123e9ce4f174783f60a3f50570a54815cb95f6070d2caf2959abc728950fae52b42e52a773d8f91f2ad374e51f2385ff154583989993a748a83fa549f7e95e12a810fd30ae49d9f89d0774e9254555a82a7c08d385fa7322a7e91e9682a564f1704a67a5d10950a028d0e693a760a49c57c54ff56be415dfa22f0725a8d7c815e7b94c5cff44dc21c2ff05c9c5c2ad2367208b5692b29094ccd1f198a87d0fae13f48d0e12362eaf0c62327122a954f8ef3339b95f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Clash (0x81801800280000000000000000000, 0x30281d6092002000000000000000000) :=
  check 9 9 16 0x2d42653b0113a56be48c91a01ad1a424e3155684563ead3a4b95acd41c55a2b4951cd6ae57f8b923e3860e4ca5412ae183932b509ac9caa0735ac851722ce29d1ca8ba360a41498a24e92e49491605147c95c2ad099b864a4ce12950951d47392b95177ec6c0813896d1e2745c8b511d92ae4739a91d7f9d416b3b38a051101d4819a9c441bf4b6298c68b99844a028ca2cb9040ced22245163f532dd21204f48a05164ca349288d08a0ff279d522fd0fd34c151611add225329d11e309094684eb7516ad0d2137389d51e1094e9bb25409350ad9a9d482a049993813a4b9a9c41ce2ae92b51ab535c0c40872ae4c61c2e53d812b0993c1420e9d92ab446d15a5823d22409c447ae4953a912e5a387fa2ab5252888ad8a9117ec0c08ca44e2752347e91a952b65246cb9204ff70b9666225013e43fe0a9d11192a2a22df2ad1c240892c9e06b5040ae4ad7085cbf4242ff83b8696e535bec172ad256062e423a9d5ac04fb3e49ea3a23ab52653a6ec144455a4c9ba2643aa3d6a63938425ba8113a5682064b0941d015ac7440dca84be423b1b02453b3535c0e4a24e5d7da0f053886e9228b3ec8487d9166b82a742e622ad8c84a9cc9d0812784252ab539c7c7da1205acd51e7107338a76020714093b054495a265096e9ad1aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Clash (0x81801800080000000000000000000, 0x30281d6092202000000000000000000) :=
  check 9 9 17 0xe60e138942b52b4568ff8da0ee59987cb94394e63fe168d08d3783748735888b749bc551d8594c1d48d35a171b7f88e9d53a0ea6312d1ead08f5694211e750dd4093a6b388476027113a275d2569ad1a26edd0455ba7598bfc102539b9ff1b27474856c74ea28532204968f85ad6068b07b8084163e7b9592b16a4aca44a9ba8142c219432d5072d8389fa3f0997ec1cd650e169d81acc20cb3036c964e389ce8e20cb38581f2a1a39cc834686f06f4792a4251a389cc42e122660eb34e845a3c8d093a160a3ec4cd1e476326f3a88da2d33469cc254c2b310325a758ca02119379d60ab972872c6420e4f0542c4960709040c7d0b8493210b82c24994eacc8b6e80c68f276661f28f81a2cb92cd5a2168f1025cc8c42cc607531899d3e168f81a2c1d51e408950754291f273190723a23b259ac2501040c96864acd705388e509d23e6a729c480882cacc29506b829014166a81ae51a730e21c50a4452a41d0285820f25389ba814eacd6aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Clash (0x81801800010000000000000000000, 0x30281d6092082000000000000000000) :=
  check 8 7 15 0x1470111b177033fd16518329748f7ca84205463e43ae4eb380a4a9d22611eeb0f975c4d168181b6068b5d83e6268b579061038d840d773740cf422265418f67fa340fb939fe12af51827a831767b939c2650a30cebb2be4e8159a54819f210382a2ca30ff5dbe5421f2819dc5190110b419166f81acd3a21703088c5cc6bb20c1767d95d0123f118b9fe7ca8c2630385a564c5760bb818989961759085a066598c4652b34abf4042e2717386723848d42bec08184a23254161703458275167f38449c92c6e0a1424ac15017dc5c458ef03518255030540d0108b81840a560a80c2ce159ad401032546e121a6230385a2d6a2044aa3412b1b889fefd518106eb28ccb051d648c22e129d446070b404098c45172b2164c623033287d4ebf566dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Clash (0x81801800200400000000000000000, 0x30281d6092092000000000000000000) :=
  check 8 8 16 0xb513a213138c89b9fdd305105050c14fd25c6cfe9987b7da2c13194bee2a24f133ee0a0571b9cc45c6cfb7ea540d2653588485dc248b8c9f645c8b74c140d68b9a84d66e631339acee2a26f0982b74b54083f5f73312c0e6b58d9d67d875b7535285058495c374fa37505286127d88295d06bb4ac0c0eb89c248b252fb01fdd709899f603fbae267dc25174a8274966545a843ad162bdf70182845cd41170989889ca48f7dc555a7ebe43d9318d856c6440e3218e025694d760bb31ccc8ea228c888ccdbb033ac8b911819113fd763fd42fd3e4fa37456be5074046ea04ff4cc3dc6c15a2860b1340507aebac1a4d703458951fb314041c63645899c5505405fe2e82bcae7140d848d8ff399022051e458525fb1b44d173dd2df618c8f935116ad23e9598c4505088955121552a38c056ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Clash (0x81801800000400000000000000000, 0x30281d6092292000000000000000000) :=
  check 9 8 18 0x22efd23705394f95089998c8dc4d5a0a13fc4c7357885ba426b297e9fe4e91506d7493b0585a848e88894c4452a12b317e81bd233372ca51b328129a494e3288a36245317e8916ea3b0b1adfead81a2c6e85ca860a20222687828b5459066ea74ad8184a88b0fb42496379fd43057c85711341a22951038888f7cab447837a3ce6233054751b45a85caeb08b2062e084c16871710924a2c2232b8b9157da1222c7d10799c24fb7e845bf44260a252fd83c5dba20f172227d20e8b115a5bedca73012332c5e1249204c6834a8f90a68b0f93ee522668b7f9721fe8d86343a2e069556809ac16364b39a4717014df6849ce0a7ebe414e6e4aa02202737db943f4e648c236849860a3e9cd2a1079987ecdc91c046f8b837c15f67372abd0307f0e599bfcc612a2466b2904f2986333bfd1b1be0610132c5c319358b9f2950454c69595884a55f705045e6e6f3fe56203057d91d08e269be66e539a2d42bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Clash (0x81801800000000000000000000000, 0x30281d6092092400000000000000000) :=
  check 3 7 6 0x42c0cafd5dab4b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Clash (0x81801300000000000000000000000, 0x30281d6882000000000000000000000) :=
  check 9 8 19 0x2061ff3353846e4a7d51b9446d0b7e8395471981ab411785abcb334c1430f2be2e20eaf285f65d1093ee0a20b2b10982acca340bf52a10550c0c43887c0c6342884837c2e0a75508fd4155eb36e81f63b0342c859bc3fc256dd8b9f7051f4953aa844150775890c1d197d883c851d7fa8c385f683881828fd1f7054aabdca1d30f0ea951463ee3285b955a9320a049c5e1220e7f19cfb291f684c152a24c0448ca499a9cc631fc838b833c5c77c6d0b849f6950654190f4990109395bed094ac14dd5789ac3c2125d6ebbc45e121172ac45129556a340d33fa34a3828830fa3286734ca370a1dfa0fd50a0c0790859fa9e7a83b4c8d8e84cd35a7829e2f359e9d30f3fdfa871254767e1053da5c1f51a24a3ec5c20a7ba1a66617ea1d21879dc29da60a72fcf48d23a46c3cff82841da670a1c977ea06060fefb0519a72d07f69975018b828cff2d2228d7dc140a1a1e1f03929057d8fa19c4051f32a8c930c20c30f6992641a1c8083eb4ca38f9fe2efd4a8405469503b859999f4813eca2977787fc0c1dcbe4aa4c24e424643ba4e0a7787e9fe872027fa4e666f049c75193c8fd4654610377a5ca320e7f9fe7621707207193bc49c74ea049c75ff0b40440d338ebf50e256ff40c85bf5c27d0809011f4f27ea0a835081fd067d4a81fcea7703bc14de7928c954983a9dc465fa809f4952321fa6737a0d0f1712a20a4aa85061fa7799d4610b3cc84fd28c95a0e7ec1441cbe951fd260953f9fb051192fb852efb0f21e5054183f6368327e7fc0d0e20c21633034ba9dcaa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Clash (0x80081801204000000000000000000000, 0x30281d6982000000000000000000000) :=
  check 9 9 15 0x25e22e3e83be42230934ca74a88b146fb7c83e4f28b03e6925d849f6a301c6127d99e669508d116d33c92a8183fbed46a512a3ed2e3789751ac5df1508b4980ea43a948d98a542568211b45d054ae9819070934acad037c88912918e129522c233037487d51a95defd051bbc27bee521272f21d164a810f354592a8d1f70b2060fefb51bbd4a10b43964ef252fb2556247c8d8a37090328e528d24c7090328e36a57e91f11628df7157c8255272b40c4cd265394a3f4e11272f459633188b9469820f234698c1628da4a0ed34a8244df3310b20efd4a8df0943810e8d99c543f5d2232fd8188ea2a8ccbda6a51098d82f9948d9986781897a0f2d109948339d48d8fbf43c91b1569a551621c439ac34e667910934cd68d099a2e0e959d27d2128a9fa0b275116790ea52926924d1fa70885c1d2f3188ccd60603ad248b2f212b16997c212d34ce5e22b33425623f51974bbc44833a0e6321642e2ad3459157d8fd13141cc6076751ada72d07533a0e40d0e8d84a552e3ec256131b39412eef748fb0897e9df1b31ccc10e6397874a5c878c81bc634b90f2f70c8c7e88dbf51974c0d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Clash (0x80081801200000000000000000000000, 0x30281d6986000000000000000000000) :=
  check 9 8 17 0x4ba25de7cbf4031a64fb46c0512e50f20cae53f5324b84cbbd031077c929445323eb950546a5444448d1b3f926fb264035cb5a7078484b485ba6124c9951506b69c1d0e1d283c24fb4baf5054aac40e151c54fd8184ba8cfb10351bf5de08b96b857a146ef216e54741fe46bd80899af41474181bf5d20ef729e52d2f451bf47cb4c7288d07e3da5e063f499415272b1f60bd69a2ca317a997e81fd7b23416027499442dca02665b21405cb0b234fd49882a348dbf54610530af4f969c1d2aa51ca28c44602e541532077ba4a7332541fb058c821e62fd4a820632fd74c0d4a23a709fd19044c5662257058cc0c3c822607058ca02113337494c044c1632fb43c779cea6112e93ec224c6455df01998389944b50131a247dc648cb86472f021dfa6522a77a121df337ea2662135414de8974807d35944871e50252a2c1f502898cc6d7aa7095be413585ca4c2849d5fa12af9095959f628e627572828e3e0f71f98a0a236ef41e12fd0859f642828257213cc2e3a0fb1d7eb95323e4465dea323e47d4620f093fa547c88ea64fb11d4c9fd46e510172a0684c151a03fb94dea725c72872a9e06265a67b115396427488ac84fd26ae911b058184abf51569a2c0fd4cbe4e9242e5414da203211197eba4e506f8e9fa9926e80a0705458fd2422360a1edfb2b1fb074aa4d4aa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Clash (0x85801200000010000000000000000, 0x830281d6982000000000000000000000) :=
  check 8 8 14 0x10e611f443e160ca950a7c95297492b0b77a069720610f2987a4c25c3f503339297db941f71104194e132924bbd1aa30ca08c9172121e3663032a24da25c22636631ce867f8288c88b0ba878d8be4661e63819f6254890838dc0d0f031cbd2e0c6974ac240974acce12b377a9c59907878fe12265105349843bcd2fb037837d3e4aef85a06b34b891206b33ec4643bbbe06839f5460ef8a8469ce0a0732ac14c248c5c1562207f85c1c77c6e2a8288dc550548bec888469dc19d1b078a9f52ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Clash (0x181801200000010000000000000000, 0x8302c1d6982000000000000000000000) :=
  check 8 8 15 0x2124260afd025e06459ded33e86982ace4db0382a3a01950f0f9286f9ba370303acdd161d52aef7ea941cd0617d66112835786507f20cca8391b113054955e08393cd52559c24c23e83098c7ea0e23277c252522c7d85a0c42e0a42c2ea466384824a659aa0b094aac42530f0c245abe1642c44bf507057c2d23a9c24c621681c951909a99e4e26b2585a070977acd2e1dc06519c6b3985a2c551bc819f4955293508908941cd4c68c9192250f05112464894192efd011309494c73f9a87d154a58c90f7e894a5c8977c0d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Clash (0x81801200000010000000000000000, 0x8312c1d6982000000000000000000000) :=
  check 9 8 17 0x10509ba0e2e77a8c2427d7089932837a9c9382b9484869c152e212654148d57877c54e50a1cacff0553af45e9fa1fb411fae10a3319c2578fd32b944384c98c84b84ca58af4fb25045e76a308fa8c2163f32abd0705468930fa0ca8907b8f9f4fb46926a30faa772828cb181a34154da162af1bd1a2766d53840e7a8370c14fd11d45cb146846e071569821e6f03045d0e51cf60646df6e5709fa7d528b1014d626522d063e87087ea0e4b438829df09589947d59a5c3c8d31217db84fd4590e23622e37cf5c3033bcfaa521e12370abd2f425f617c0cb2f90becfd358485f6e13c94346c8dbf50e07b45c242a91ba2ce42068d98e128982a9d7b1908ba343e883c2c8d5794ebd8a9354248d844af459a5f2b9a8af0bd57c6e2a948f423f298387d425355788bcd54a5ea35fa1a6a72342c606779f44242be6efb08344a6415e5d4c962639385d264fe14a6129c21eb32ea65a6055424b1294c31710930962fb46c148ba3621e593291a2123ed5e8d8a857bec2c8554255e34d4a61093955095995e3fa640559acacc6a782af40af9bbec99829f205f7dac4c612e32974fe1155893294beddee5082bed5e5982faccc222206595a125582a25323e88b9177c985091f446e127dabd1a26a8d22e43933414151152bf67a0ab0514e82a9499083a4dca7d0af418af8282bc3fa8e2e77a0741529321055796ce6fd0af29df63c9070af778fe16657c2c7f9199612253090ee73295fa3f47f077849227382af64a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Clash (0x200000081801200000000200000000000000, 0x830281d6982000010000000000000000) :=
  check 8 9 15 0x9e379751aa129c4165e0fd9ac5cfe1f7055187d2226ebec88884c1d357e8186873d4260b17578175431f2bc4264b21444445099ec5c0a72ea863e15f098bbf53222e15f2b88a42fb1ba0fb46abe560ca95b75251099ec462f0558a5406345cd4ca4d5121314acd54222444a554645c8bc45090774aa847da8dba4444a67a42622951bd32ef020add7d9fc465f63ed464aa851a090c1d2a449fc3bdf6224957ea9c7ea4a3ec474db053f4de91a85321f6a313220a7f7da5562e5047d0e1331f3fc152a22422a92d661205d48e4f157d8849254598c7d9ba8d0ba99828494cb0908b924ca44a2c44a65fa9557832a549915e226320de89112993fc141be322129577932fb0439946f448ef4d421e67254abf54ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Clash (0x200000081801200000000004000000000000, 0x830281d6982000010200000000000000) :=
  check 9 8 17 0x40c8281092ecd5fa4260a3f4e2634a8819df351fa81881a2caf206fd2070994a54e156811684cd52afd3943943fa54c681c15420fd3e8fd1056ebecfee53bd468d14210ea728caf4a8509b457857a2cba957e810e95225faa708d829faa172a6406f31bbd5a0eeef10ee5519320fb8a9fc0ef8bbee2add121242837da06e54152ab109a8e145c0c08b56943417da6a70a16ef0ef9683bd06fb40c34e067dcc62e958a8469c26d046c650650a2c2e9a6242d328e5a46a560a20c3f821cbb410fed38ba55031467492a146ad3a519228419ac49676e928ca08834ca2e959bbbdfaa5081a1c839fe1221e8b1fdfa103438ef3fc2505588dd084bf48e8b09a8bb093a91a31a0d23578951054492aaf4c90334c37a0c1fa82c64414fd3fa16e94195a81a2c9907f0fed340e0a1fc3a5165d7ea554a037bedca77c6422e06255df0906d448425ba89254fe272a52263305081a2c8352843cc5124c83bc96634abf54ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Clash (0x200000081801200000000000080000000000, 0x830281d6982000010204000000000000) :=
  check 9 8 16 0x4760aa506e94f1131842cfd5291aa1375071701067f96c94dd828234a53fc5423810e8d9f93c529627f4183bcf547052120fe8328d1a21e8352bf62e950b12352a29c70a2c950b1469c27706d8c843a9da67097d4a20aa10834aac4a76ec0c235424c8ad284c612a8d12ab111604f37c1479508754aa950626492932fd09531899234ba2554afb51858b7519095439464c8a5538a714ea52fc0c53838ac48d295063746ea8c951429908a9750656ac4106853b8834aa94fefb9f88ca8c296322e9c2fd0b199a4623546fb97b944a83f66a955081e6226334d5a084a55fb3d4c83b820bec90b7506952640c70948ab56208b7d85892b4145c4ac2d0669827a5da6cfe0670c5456a3216295284ad12f70c65f68884ac551981b941166b3e95a12529e7691028cde768b748419dcad4abf54aef10326a1dcba834a87d9f55e24b0911545bec1a66b97bf41173523a555a1faad13531a544aa654e1c2fb3bc2067d3c8af10b1fe0a7ea0d0345ba41dc7f41a543a66669ab54abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Clash (0x200000081801200000000000000000000000, 0x830281d6982000010204080000000000) :=
  check 9 9 15 0x10308392cfe0ba8b439090fd23a2c425123760a835782bd17053bce50da48cfe1058398d5e95508fb0956ebbc83882b75f63eb943ea1d468d2067785d05d519fc872bc42622106a129cbafd4a81be4a7d077a9cf2829fa46a5491885c8505234dea172a643748d10943ab54602e98cfe43a340bb3d235ca0ba616ea0d2ab108323a82a1c1ace97ebbcda2068720a264f208b9bc9e8348cfe53a842330343ab5ca0fd779c2af29c415d23bcfd3e836c1474bbd5e0da3bdd24137a0c2b5c21c27d2b4e929ddf0345817df6175de08bc55f73d728d31760a20c41532a17e9040fed38a857c5ce540dfa0e57ea0c8d0834cb4e0b0703fc5c878a9faad4aa9404b7ec1cfe11a8b43846a1d622467f5782c60a7ea547d4c87f206872063f50343ab4990fd0fd414d67f1eda657a554a22495072a248b31bed0f06344bf41a4c60896e98d0e1d2890f69577c0d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Clash (0x10000000081801200000000200000000000000, 0x2000830281d6982000010000000000000000) :=
  check 9 7 16 0x1f55e3bd151f6a341542fd0d321223ef94c9767a162fb494a7264da45425efb84be51a3e4839fc838fa38abca30f9388fe22e7d11735217093ec4c60e71578839f509069c5caa84cd484a4d428d21616653b4d0b257118f9260938bcf5312cc1a73d2ea22ef84a65fa9503e9f719518fd42d325888aa34978fd067999fb2b46abcb329c296fb9e8937e849bf61688a0a9912509397bee2e88a1682ac52ae50109839fceaa120a1fa673aabd2a3944adfa8289199515445f6454fd0497ec5e0e9520c213334a88abedcaa31de22b0508b9abf441e120f6937ec5c1f67d8aa12ef4a946a14683edcaa304ce567d45e0e4bc8aa0a88abc7f057cae2a96a0a1f643077da5562dd1094c8234ce3e50543c7d2f1fc45e5e0e27b105859fa870ce7907e838f8338264f66769c25153e484c2ddeb30999687da1657a187ebee5e11a4b10982cd4849277ca172333abd2a4243190e424195fa779765e0653fbe5053f4ef3da554ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Clash (0x800000000081801200000000200000000000000, 0x102000830281d6982000010000000000000000) :=
  check 8 8 16 0x405092ea841755e3f9461270b27a5d1b5321d30b3ec97cad620af1d66707f7da8e7b1746a5423305508445f6a32bdde1fc4be2eaf13533877bed4611735414194cf1757a34405058b917444872ce3e02be673d2ea231720247e8e28e22ef84a652afd07f0fd3a92b1760aaf28d2a14c24cce20afb1262566324ccf1757946951fa0fb88a555e3ed46ef4696621675882cbdf69558b745188898c06f8b9157d93e0aa103fc04fd3be2e22f057d90ea346892bec92892a5616fd444255f607dcbcda6f50c141426f8ba3e4ce4614e651217d865859be0a13ca788c05323743ee5e33a5562e508b8f8632f9de3bc4c52afd24b051234a8319bd13014c897a3e21e0a3f9f6955883786f809f4404de8907ebed2397841974ce955783888498d2a42c8c425c27ebec0fe893794d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Clash (0x81801200000000200000000000000, 0x8102000830281d6982000010000000000000000) :=
  check 9 8 15 0x22c12780beceb7ca8447e12116a12bc425a6938a71668328602993a4ba0af49a1288c5c578af7da0ef91157ca2ea10fb34e2f0146a544160e3e92b0fef9509461662862f2f1fc267078b9670904f62f592ea231f4c80ef7c996663fa543e8267094d62e889252aaf0ef7c8f951a0a06530a133521305093839def94aa851afd1421177e92b82a548283f62e8b085c062f054aa84a34688a895cd60a9558b740611f4b6af05192afd1f4eaa149842cb38ec9485888c7d063f850cbc88c7dfa9512642df6888eb42e021472525501445fa7d4c8dd04f533072e9ba955883762e4ca54263174151125a2c623074a906af091bac445d67d9f49e4143fc1d2aa30dd979230e2eb1173ecfe7798d464aa851ae5010991c95f24ae0a7ecbc1a67b2660a26a657ec7c1fa84b4cf6ef4a847e163f91a0ff17425f21d3092660a955881def93f6660f2757da1616c4ca46791fa8aa0a8d10b7e9f28298e56216fd1fa24aef859217da470908d7da170532a555e10e0cb0941491a1e5e3ac0caf9414ff3d3da541f6fd4aa654ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Clash (0x10000000081801200000000004000000000000, 0x2000830281d6982000010200000000000000) :=
  check 9 7 19 0x42dca9a84264b237ca06ad20a22c459233fc243f51671022cbafd41492834a87d87db74fae5038bf4968a9ca0fb84bbdba955189a9f25d07f2a909116d328d0398a54424fb4ac154228c40d0e51bf43ee2a22ea377be440d0e1df0322a8cbecf951b941fadd7d8d345881c1c69bf40fea377b76120973abf4c220677a2c2064b98bf4af3e433a060eaef48d4640d0e57c24e29556a340b341975254a93124a8486b0b34190f312ea55fa092c8d2b1742d0572a64213354a81f282cf4da262fb2e91a957287db94b3041bbe16839f697041bee2a82a55ba10e3e46f3bc942124898c7c9f7233f881c250e9507db951a26b091f50ea3070bbd03849ba2622072392c24e94a8fb1222872384c94e17c8929f67cc55ca9756ac41fb0f40cc63d87d8c21a68759891c64f246ac451e5e1a67f58837bf5d23bc7f3e842e66ef4683e64b233cab52e1c43f4e21ec4962e87bf50769d3c20efb318ef81884accb16991c15f05248e27488fcc5fa5d1161a7250d3569668b8394e7da060771fdfad31d6af1eca70f6b30259d5a641984b140e13471164960a53834d1a10fa7a1d66610c2a77e82174330cc42b61681c96133513128adda188795f0b1fcd392883cf4698ff257c9d3234a8246674182ea46830f9919fa871ed661e54e57a5532bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Clash (0x10000000081801200000000000000000000000, 0x2000830281d6982000010204000000000000) :=
  check 8 8 15 0x40cf92e88cc0e0a77a847d1119e877929d2484b38383e62e3ece98297449849c953d84a644260e21277213075095e8d7ea540859e56653a64fa5880fa413ca64770777d86741ac48d4ab945983ed43054a88c9f41f60fe937ea562ea128d1a1f6a32cc45e0e0ef2f049c84fe41c1df69558b7443dfa84a163ec7d8fb51a542328aa8df685b944a8aac55f6f903ee2295318fd69bbd1a21c0dd7d9fcaf46a54e11fab32161464aa35f6e509a9c32392884a54a37dbe5260feef0489e64a83be418d2328cfe45446b949549bed62ad02be4a7d043bf4aa2c64a0794590f338aab52210f81819dde5d41ac43ec8ead0ef8190b4595e4382f9750741acd2a0f2ad0872d8f63ca554ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Clash (0x81801200000000000000000000000, 0x102000830281d6982000010200000000000000) :=
  check 9 8 15 0x24442d5e34d035688ac050327a80845a554251bf62e069c062efd848ad70831a542031772a8c22e8b31a061fd46a182a34285162bc48602849752a28422eef84a3e95385fa49410e6f92bf501070c5d12041459bd421066f28e030572a64374425de59ab52234c4d60a8aa0c4260a81a1d2a40c3fbbc2328781b75050ef81a0ae551ac4117357e85f0d3339fc81a46878484699c2e9fc246eb84a068758833a0c47cba184be87598419170cf093a8cc246494be126357824b0941a5449612255fa4960ab31257ea16af4c83fa5442646829fa3f5672f08b0d2579bc634495a4c94d4ebd1221bd060ce4f1bd0e0749b5fa8328dde03a66b3d81a16485f71510e0eb1546517778469bc3a62aef81bf48588ccfe07054583f60a147053f974282fb8aa0a116ef40dfa7508b818459326741841875984ff1740d46570838ba0a11546cfe06874a84850580a0c34cfe2bc15cce9941a547e83f5d30b216fb41837bf6060fe9569a2c216eb92917699068284f63282cfc6f81a1d7aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Clash (0x81801120000000000000000000000, 0x30281d6a82000000000000000000000) :=
  check 9 9 16 0xef8187e9de83d2e169714ea30395df0b3e9035194eb51ca48503828e522f0312585a0ed37ea5410929e0b431ec12a61958f667095a32858290e9781881b744288cc5c833392797c15d648c384fa4ec2c6e82ea5420e4e9d09d928ea8582bacde10b379740de83338959bce285a7442c758e893a166f82b948581d5cb1d21711818a194c6f4244bc2e0add12a12e9d13b0342e0a12b33a5502fd87880a0a750fd3eb7425b0b8281bd126b42e4e30a555e9300df2b399eceb1d6a393837976167081cdd3050f20af37c5d0982a04216613c895c2e4a0c23d9cca38bb85fa28c9506f3d884c2d2e5184963b090893da9e0620c39a9c41a8d071bdd7054e881b8410ea192882abceb379d43f5c282a54a77289106b3ace61e48bc44e921c3a62e3ad4e43cd60681394146eb84842c7b39c9ceb28e0a11984a04930730e66b42d023a5054892653819d475881a0c9314eeb25ca382a75ba2163d85d03964b1d859d5421dd464ba1c358859ee0a2066d275c295081c44da1ec49e56af28c97042cd651d3ca63b8929c6568381ecf282caca370c0e3a42c40ceb359273bd47096ea056a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Clash (0x81801420040000000000000000000, 0x30281d6b82000000000000000000000) :=
  check 9 8 16 0x20e22e2608b69c1cd641d62f90b51d7078e90709e41d6a8b16285349230507b14e37c150a1ec43e0e34cf66f0f6a7418fd1033a8df0924289b8516125829fad316282c0c81a9c44e061fad340e0a8b38c64226ef848418280df0370cd48504192c8181a4e389a7058ca2404bb4e0ef996834e5a89087a2f419aa5b2b06f4ba13077e820626ef3ac165a6f907b5a8de0eb43e0e6f0f64fa0eb569c167a1c43da4e44dde25c11707a29bc9f69be41ecde40bf41d5169103a964b132a0f0992a540f7232d66a7e892944475a677ad5190694b92775cbcd62d41d677464de5a82066f69c1d3546516712320ded31c56a8990891c745a8b5448538f684d0e1e1279e9765f358987b16b0f25c93a1f0b05ac9caa44844ad4a738bac2d499a18de06f938b5389dd191164c96a37a24f64742d6431f43c759be0ed3828a72d4419641d69f82837b4df3070b52422d50769c14fdac88b48a252b010f64acde8590620a895a84f21491a9c3d87b9587b8599e1e16b2b19519247090f62046f426322d61627c2256a0673295471379ee4f050f61413d954de9294efd8184acde53bf4b506b5396a37bbd2e21f07213030bf0b06f3986f2052e81bf516e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Clash (0x81801030040000000000000000000, 0x30281d6f82000000000000000000000) :=
  check 7 6 12 0x12f0b077ca4cb030ca4252e77946f90934a82da05d242c1066575c643ae7a85a544961689a32e9848d320c42da707033b850620d2538c6424caa12781c961270a5442e4e4b834a12678188bc1d2f69ba4de4cc142652e24c1a4ce6f24424cde3bc389de85c94fb19818931dc20e4e1dc932a83ba04d26f0de49a660add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Clash (0x81801020040000000000000000000, 0x30281d6f92000000000000000000000) :=
  check 9 9 17 0x24eeb1161fb293852a4ac84c649589592e32708ee494953da2e0b0303e4fa9789856905426328511982c9dd67ecbc1f48b7580957ecf6068b3d88b3ba0e1743f6068eba42864e4ae17050fd358f64151d3750b091f242e0a6e871095d3e0a41041829f2102fd24b059497e068b33822cce5f4bc3c255d645812a4733917033d8859c282a5c8b216eb8392303bc9c8541e0aeb3f65e1f274c744ae0e0953ecadf2fd3741dcf619dd685a5683c161e6f01f32f699bc9335877ad41bcda15503054492f28c2aad4f91121126f85841caa6f06f34a25a649c160214637902ef0411947237903054049e8918290251bf5ba9916a06f9597c952d4f60968315741d06489ac2b489378e15a8349ac70a65092d67a37441512254e9569bc809ba9915ab5939ec0ea932294e2326b1f856c744a93337bf60e2d4930411a54e5acf45a9dcf65b26653848c05073592909743959050bea71c4f6414e90dd28cac37c66167381816e069587317c82a64b5858fc20c5f8582060b0b4c895a056b43041502b5388254966f265fa216fd2d50570c1d2e0b5839ac409f29516a14e71213198189185837c6438c2e0f0575874c0c4cc04f9216256738b8379d5d2fd036a0e76125398ee4b958b57584668f0324e4f50113289a59194f4899dc7c47d128cc2cf705698fd40c7492b0502255a6ec0c8a0e27375c2469869c1602928ef6ea641dcad3d883c2441e0a95132dd40ad5469f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Clash (0x81801020000010000000000000000, 0x30281d6b82040000000000000000000) :=
  check 9 8 16 0x7b378af4c8839bca7265a611557cac53932d340dc2073709ac214736992ea72e885b4d03082c3ce1424ce0e13c8fb150798ac2d5e9301e4e64bd0c399ee5616c47da6a325d121265b085b852e519850912941616819be0e9f2560f60e3c81c26b82cf512997ea5422c8185395453b860a88a551d1f67a2167d1d62568194c7741e0a51a7c952664ab522a2c4589bc1de5358c243f4ea70a2c8984661725779f48488798e0a459fa89037ccdde1fa8398e564584b0af3be8a349844961e1955e0538ccd5df091258795e8b85ba52e1fa10e5f2be0a7110a1c303328fb1910981ba40fd95916658c9d29707325e0a9b8f675a254e0ef92a0b093f532084a247a3c83cca50983bf4708358f68abbceb093a5e6b779d6b584a0e0af5a94f130550aab5426872741c838449ec972d5098fb4e0b3d21282848c1414eaf70922fd95842dc2fd05b1fa9740c7e3d870c2d033accf09329051034192efd12ee183c9420cce41d033bc45e0a45dfa553794e21697216672147b1278284b95f130732bcd7379aa428941e12e94aaf41326585a320f6bd24a25d7a65464116998781624b06158c6666671094c84652525ba5210c64957ab19994d2f0b77822ce31f04bca66a939330f04cc7e4e09923c961f130929ed3e4c827e4f091bc994b91622a672869787c2c8593e518195229928c9f9385f1324a9bc51a7ce603b9ccc69929c9f42bae0a29c8ca4c41532539bc28e32119859cc5aa8cd69f05b4f9321ad4645bbe0603099e1e9525c3d82996e062552e51a7c147413a92b4aa65fadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Clash (0x10000000081801020000000200000000000000, 0x30281d6b82040010000000000000000) :=
  check 8 7 15 0x1c432837a3e657ea54b506f3a813582975426ea1d6a48851b943bceadd08bc0dc28291f75cf407988bf4b5376861c2b53dcac3f55e1fa37abe16818b575c1d2a9f1de1b485c156a7e892c4475895975a685c143be063be1682b941ec4c4bb0bac847e573188bf52a0e582c2c88bbc5787d2541bdca6524f114ae16fd6ea644f41d6a725899379b48989f81a0ae54a853d2c4453253badbab104ccf4132af3dc16260e14bc8c47e46957c9fa0829fa4d3d88735a55a61d24aa7c3e8654a9d2ef8191f091389154152af911f4abf43a4954fc0e56244828fd40e560af4592cb511f7e9de74881bbd0e6132a541f474a549977c8e16048a7ce325085a660add16a11f96b4d3532889c95f26e84ad3f430df2f82a55d6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Clash (0x800000000081801020000000200000000000000, 0x100000030281d6b82040010000000000000000) :=
  check 8 8 16 0x3f5130b0eb1ac95b841be4b0b11f69a0647c384c2939bc80c4616fd4a8256952ea466b1037ea2c37bac8e8870fd32a564a2228980c2dca072c2d0e15e37c2cef45a8440c70c15012e837994da95082c2ceb8e8870c66f36a256a3ac21c22c8f0537a3f0b206105239bd1f85bf484892c46167ebbdba991a61177ea0a91216561a634e56578fd4320b1908ead4dd508a120a414a13ab75220e581a1c2654238c150a5385a7c8590b8192f7590310575a162166f81a55ca28c1bd0e48bac4a92b0754392b0b4fc0dbab1081a2c37bac57c2c1a687759173d02d616631166f57cac2bc7e3bc48ddf0b22ceb43833bac8b379941d4879a86337a252a1de57a5480842e62fd415014a90542dba5d0ef2be1723256759bd322570306f95916af0beeb538d30a78ba072b05894458b4caf1fa861622c5224c94487162d329c2d3ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Clash (0x81801020000000200000000000000, 0x8100000030281d6b82040010000000000000000) :=
  check 9 8 16 0x2d434e7a10797b4d1f7ea5408792a331d50842e2f274284520ee110b8b8d353974444ba1c3073794ee523e14e9ac5d0b416562bc22eaf70c2e0efd14edd4a8429344063a7538495069a17018884f602851018592e75a8449e027490b83a560a5d3756a9f12b22e7a216a120a2168b378e12030b41a540a157c4d117c901859f5ca40525088c152a2544ac2c4ab4e025d5a8508fb0b10b8f9424ac7b105958ca1018b9760f0b37a22957e82bc1420a95394de80c2c4c505105939be16fd48dba99089a0ef942c0839bda6859ec147d4a86f06f29e6a956eac419e2a8c88aa555e10e9706b4ab4c3a52a0ca9557c2c4c81ad6ad342c25f3598a4a654a9baeb8482270997b4c27d0a48c6449e3e4248b266268584cc4ca727dd6dd09557895c9e16e98283ca4452e3e4c43a55e8f9961624b1708b85a2a8bcd656957e88ba7c911224b9320de99699f48ba461a709328d377877c241a67b22e5e1f5df3d898fd34c1ada675cbc82a2e9f07ecce2e89a0aaf95a55f2bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Clash (0x10000000081801020000000000000000000000, 0x30281d6b82040010200000000000000) :=
  check 9 9 17 0x70abd5af90715183e532ef0937cab55f130fd5696ad30e126434d32772f42557a4c9265f9f8fd1324aaf5df0320e11556be507898bd2b5a60bd8c94783cfc4657a7ebbe073b0fd83872a65de2f91981a4e1331f69849a55192b4bd57c2c5897a1324996b253e93110558882c9d7b3d17a82c1d2a1174cc2c0a7a1af52a49841c9d33056ebac46522037ccd161be0642d0341da6fd4a891216246068b08fc4d0b45895359ca975684264a20610e5d69cf4849b60a34c1ecce19c7b6995e0eb31425166f085c7e6284c45fa951de7e83bcfd2ecf46d4ab94025e266393b952b8284a888c9617097784bc7d0f1ca1169588c2dfadd4c81bd061bc1a64137a22873681c2f941a0b3d4b5ca950fa1ac7ca06772168748827c0d2a0e287212f904ccce871e61612a7181a0e424e17cc9410eef3850392b952ead10621c6f1752e4c8a721699226a313931a5e0add589090699bc6143853c64f20d66f1a67e86f709ba8b061919e55a5a885889be50940dc2ad3ea5c1bd0634d0e033cd496751bd160de1f282b4d233d9d6672be4e0871ee1215cde6720a7908b9ecbe29e1e37a2e061a65d10b918339d5165aa1c830c6791bd2e0af418672bd167507c91f7e9c5166f0677c9fa0cf0941d033589719c84c8e163e5d60cf35083ccce26f45a1cc2951de49434e4af907b067208aa3cb4e7b050185a6819be62fd4a80f2eb82c9d0b6ea657a65 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Clash (0x81801020000000000000000000000, 0x100000030281d6b82040010200000000000000) :=
  check 8 9 15 0x15b0b216d3075a0caf206e142c4c63e0cf0320a8b37a1210b33c0e22fd4a90311196c256a1c30540cfd20a47dfaa10958587ca067d88c95ca27a7ec252539422d0b7784c52a72c0dfb11081a1e1642c44523037ec15ba99034ccf033ad2a0ef92a6437532444d667033a54deeb34d0e12a6e93c8cbacd35383e5d60faad0ef81b74d69120c8751ac4318579d4c23acde0ef699ac1624f4286f33bad0e02b93cba872bc7ea066f4590b084bbcd6671f2d306f92bac3bd0b818424d72f3bda6872bc24afd4a8fd699ba8b4c889c1482bacfd13548e7e10a6b37c0d4ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Clash (0x881a01000200000000000000000000, 0x30281d6aa2000000000000000000000) :=
  check 8 8 14 0x8f3ec9422d1b3e92aff0b111e3bcce364cc4ce3e898fa8d07f2e8f64fa951611f1104de366322e6a12e754aa3445636b184ab49d0ad8d810f312b53f99c6c4cd1a52a2e2a0ff45a64b1044a648d35c9c10234a241a4eaad46a221027d58c561209546cd602b504bc24f60952e4813dca4a5a58236534b13599a049d45847c328994e9fe967b13e0a51da74813f94e0e940a531599a2cb98b84f8a14c8529f62b4b0309fe9613e43cdd1f0ad21d4a4fcce2a88a328b7f84251a1ad4b490773d8810f69527a64102951d53e1fea14684391f251d54a07546847ab4b952d245292a99a5984205064cd5a4d450c5c7d46845d2a7f12a56a7c266593e91e8752c5636fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Clash (0x81a01000200000000000000000000, 0x38281d6aa2000000000000000000000) :=
  check 9 8 17 0x11b074a349d4191f4952b050894584aba414a4ac94c284a3e364ebf412ab54ec04274b580822cea468ed5a4048dc2482a2ab54abfc2244183fd324f80a2cb929c41d264c972958282271d74a2c2540ff1f9d9074a9f62aff04ca564a5cc154a40505080c7c4160e808476024aa64a57fd2c2972d7fc4c9e1f474a962a8b0757f88abfd054aa7d6b2108314ab982814a679dc7dfa09bc54cf1f29d2a09d8c9197e8fd132832e60e20d1616a890a556a2e5e57045a750e5892aa70448f6679d9d604cc1432972fd33ceceb4a9292042d62240a641fa7d40a95171f278b50fd4151a29d6a8914ab90c6328814c87e9754a2e44c852c95fa83a131b20aeb308409ec295fa83c6e2a951d646412b3d3a6269d82a023ac12b074ec1501052994264a51da7481a5bf67e13b072b4650d29905692b4b7e9d682a963e20ead02b4af2929444a0696fd414c205694a577ecdc44a043f66f3b8aa2cfe092a54a53fc140834692ae94660a2769502251b1f418894aba5197ea040419552a77132385068982882a2471255fa9d4fc5c50824d1620e4f91e8b29e03051f4a14e83fa743aa3d4a1253291f3d049c962e03fa04bb3d2762609da5cb60f050a5328812748f83a2a7fbf52af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Clash (0x2c1801000200000000000000000000, 0x30283d6aa2000000000000000000000) :=
  check 9 7 16 0x82a03351055a9f69f035a551e40a343760a8084154a478c82c48edd03aa94999ba0ca13f835a3c889f247e026541cad11782a0e7d943191013e5051f282ca5113287d1f6dd40cfc80a320d6b51f4fb47a532d4688bcd456ac415d0e3585ac4d1747a36964f057a3499328a55c8b12948d22e931625291aaf29d1e0ad469945891a52a3c1f54ab93f82b5622b53e710ad4994b1911e40a34465029497222f372e63e4a41f64a1f632812e55e3e45aac4a52351e671e88915a2b562711625287d4c8a52b66a1f2ad294990ad5893252d0c6e95b352a9fc37447c460e2528d91edd8289bab5f20b547c4d2347e028d0810fb0123a6ec14fb4688111721e0e7d52c649f391015a8b5083c15015aa7c933882e53e751f63213283132a113e142dd4c94e951947d8834c9f4fe41c8ca3e58935829f317088c151d6e88707f89a3f3780a648882265e4f27c8f80ad46e88db75012c4fe4793e8cbed1a73117464ba2c48d4665223add06b46c6525409722942d56263117499c41124f5a8a62d4d649a351e45c2352a448896ea048ba3c828ad8cae53f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Clash (0x281801000200000000000000000000, 0x30683d6aa2000000000000000000000) :=
  check 9 8 15 0x40cf904ebe50392c041f7170a743c0c1f695528794fae62245c0c651939375290e8f27c3f9034fa75f208f4fc250322e89850c0d3af98eab415b25918a52548d80809f8fa34e7093ee2e202a5094c253a56a7c2948d478a194c7606b50ba4b53207f3a9332d0425f65d264fe834f84a9174793f3d4742068132840cf5728ec6422e8f3281ee2e652365d4a830a543ecba9f5c9fd4a46c2e84abee4f170b19e9724f4b94fc0d6a3e424cee45a3c408833b91223c22cd6838c88ca2cb5040ad4ee449ec9138a7c2864a0a53bbe4950a541a7df64c8264eef925426ab928a7ce67f4e89a847c5d028313e08f2ba0d0271047995f3010639b90642632498426328f818fb09d41c65014fa2424e2e07f3298df2a1025f379ec25f28b8102579bcf5f64be02084c5e6f3d44a0e9546c1412ab5808284fe73107224fe8c805d828b988d0e0e7f49df69f22e422468c9744441233553c656246a04b91359b8485f6651f4b55889524efb1f51a8f0953582232735ad48b24d1e20a770b59a88b829c47309980a1220a8b8c9ad3a08a90c4449df7055ca7e06dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Clash (0x200c1801000200000000000000000000, 0x32283d6aa2000000000000000000000) :=
  check 9 8 18 0x57c044c51f072847eab41fd5a0fa415424495b13073224c677c55fe2e815ce2831f503610ff89877bfd1e0f65d57d2c3988b1fe1fe36ef8a845ca420e531b4560add0ff405de224405de16b3d70a54ba4f429e2e285feef123399027fb841032570be5013e8a112f4b62691c051a0654ac6c1dd2a80974817e848c140653b93cef1fc818dbf5ba9920211eb55c875133478e135c1d2a4547e9c26b56840a3c5a902b907fb84e21ad1aad226c211a8103abf5c21de83a362a2542e4ea4ab84ad23637470e1908254ad94bbcf98accc5c9297791a1c4892e5020998d91aef242e17f9ae9612577ca49903fa0643056ea7c3e90722e4fabc7f398ad08ca04fa5692aaf1fe523e456ca48d12a3a91a73252253338ca2f150fa569314688ca343eab6530347875057a04fb192b440c7f464ea7ec14254ba7e881a3c973e9170e24fc655ae15c8568e190a0b070dd829f256856be505468fe254b909790a24ad70c4c1c653157fa4c0ea3f934fd2351e0a23aa3c811038db848bc04ff3e87f0ea8f3fc40dfa4b9dc41427e36fd2da2a12ee190c1d2a27c7f0f93b9160d27f24cfa8f028bbcf98abfd5a2366b06b77a3c3e9033920a7ea330327e2428ca061ad3f3b709de7ea5d72a5024d1f2111b3992e2367382a2a7f25223e2a8d25208d94831a454e479943fe62489d62aef6e88f0774891a234fe2951eef0fe3848d2465211aa547870c4d157fbe55ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Clash (0x20881801000200000000000000000000, 0x32683d6aa2000000000000000000000) :=
  check 9 7 17 0x10948d1112e2235d4793a42523445f2b110388881c444bb849f47a36a504aa649f8484ba9425d0944a649f88827503090589f4959e95b1192ad43f8af4a88f11a88a5414c1a666ff445253abe53e46c8f232ff4443fd2e469113fc9f47be5620feaf15a9f1113eac56a25446bfc34a3c7f8ff80845abc8f07f1ddfe1a51f4d3e88b5694411f01a68254977f91f014943b8a6d04b21656240c64fa1dcf91ec164ca8f0ce9525d5a7511e204950ad8da7c569ecff1752c544a88f56a322550223709172ad8889f1ec286125d204578449d61311469492040bb2984a3646c49e8f0939a2240a55320671fd2b370752ca3c77204b9032c6cee23c0ad3acdcca47c550303ac5666194ad254ff1ba084a95b370ff1b2e6223312a1d55a5ca2e9f04c996364e9727b52bf42052a49cff26681848730479d4811cc6b9bc0e220ffae8654083fce6654a95f0908b4084905d7ea5481328fd56c549483fc6d060734a93e7f57c451a2528103f6528da54b52e93a035c9cea4ad050212b297fc24224ea4256a16a894089b904185123b897bf54e359cc27e6e53c0d2b114c89c92f2111b2056a92c0c23c8146c40c8d11319fe48c3fe6223cfb4107d2ca63113a88d4848f11e23cfa8194c5562dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Clash (0x30081801000200000000000000000000, 0x3a683d6aa2000000000000000000000) :=
  check 7 7 12 0x49a7c12f29849fc4982851e9327d3a52a6f271262c44ba949347b840773ec964e272ff1fc3f95e8b13d99a549f0234fe659b84994b2511a9f47c9d5b150839388f09f47a340a541964ee0fea5234ca9d808939fc2129331a35420fea50849fc8f4be7a8d097ca41029f9ea76127712596c1d2b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Clash (0x220081801000200000000000000000000, 0x13a683d6aa2000000000000000000000) :=
  check 8 8 15 0x40bf4223092bc1422622dd12a97044a560a2368d2049d6e853a5480a4a9d1058da22dd7ea642455a5a9ba2744ead488a2add40ac48286e98e220d3052d43ea551908982b750213b0544449d6a1212ac15156ea05623f4384ea950e17e91a811dc2e60a115a7ced11415fa8c893a36fd70964454fa56ac54a142ad3749d22a24afd235ba81105709021c23abf4dd3c94246a55268f052c9d3a11949c255a224ad15b198a82053b191060d6814ea242946b24e7a95049c2632b98289d236952b5112948ca22b9040a35128094a0ea8f5683da95722f1298c85692b292962a88ccc5c93a13a69244b940a225688da549d2b49dae54a6b05294d1e1c29d56839cdc8f2752a384a5445055ca4dfa1128116224e0a236222228d254b5398459d5228f2825881274340c260a9d093c852582ae5ba9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Clash (0x20081801000200000000000000000000, 0x213a683d6aa2000000000000000000000) :=
  check 9 8 15 0xa15aa640ff158ca94dd0733b8478ff4b8395e0a13f95e736ea2a4b48287396ad53207f1de2b273854a9520205c976867f96847c9c93a3296c14e1529191078cbfca51067f20e934e852c047093a13ae13591120a3fe12771fe88a47073fa54111839fce196883cb49d82ae56a0ea41e0a58a4c5c881448af105409295ccfe0e50e467f0206867584841a060b276ea7c112b58a82da34234fe9d20f250b1468a72253b192e60a4140f6a53ec944694b192e5fa0e13f4ae9911a236224083ea349d49846d5a5724d4a7f23c7084455a57468709fa8f15a7b5288149abd1624c7090114efd4c846c1413d323fbf5022bc1d55e8f0ee22a651e4612b88ac6cb93d9fd4a3f439a2b071dcad0234e655184762b4b68f083a362a23c38a260aaf49d2c3f4f215b2747870bf55e0832ba3c1e4aeaf529652a08d82a247122a12ab9829fa13d829fa952e50256830a547752d2c2d49d40a461078295a958896456ac446896c1c5ca0e9d2345c92aaf8282964e8f2240a523cfe0e938ee957e849d1e4ebf51124f1556a4d3f17 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Clash (0x200081801000280000000000000000000, 0x232283d6aa2000000000000000000000) :=
  check 9 8 18 0x88ab4a511a4955a4e9ba374ad274f709040ae52e4dd1e1e42c4e28705ca04ee41d1e5b8d870ab44a83ac94e2102719391d70ae4f6b502549d41c6e0a569ba2329d2b493b74f61124a9ba7b4c87711a5323c0b98ea2ae183c6d3b0388923aae4ee1fe97569ed6a14a8310620c8cc14b5388d29d3fd174705c91e7131847912790b530962714384a985061722e5ba4ec25173fc2248f234a615b4330821d1f3d11ead5adbc7e86ea25fe5687eca48eb84875ca5c1c2b927430a3eb60b538a5c8f2984a985073b2d8dd0ea9d2943fcea890a60a6ff388f2ad15a3a94a8f45ccc2b62a23b3b7e8691d481928475ba891ba9d2948d14aad4584c63689375114c846ba4711023ba5488ab4828389c28f8e8dd88ae56a42447b742667689040c95ba1c46ea260a9d2e44957245a944ba4a08f8aa4a39972fd4150930932950816e8e224a4b4a84e9c44166a205bb27384ef5cad6b208152ba49d040a653add00b15ad3d3b352064a08b7e91aa513546ad5d2077a44a6752744d56288902b56ea3c408fd061205fb25529ca4e93d0ea9d374709de8125d6ab90f21e4754791a1c28f2356a0dd9a90516ad28822dba26a614692a22a8ea356a23277934164a2fd2d48d52a3c465fa8e8dd4c84d4ea8f5aa745a88cced1d52a22b9809ac172791c48e47808d8495512750dd1bab9234ea569c4a61198aab4f93f4568ad2e5fa14a5cbf447ab4c3250951d28d82847a355a0449548a8d6ec24d6056ae44aa748f171ac4653a3fc9d569bb093d8ff0754eab51693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Clash (0x200881801000200000000000000000000, 0x232283d6aa2080000000000000000000) :=
  check 8 8 14 0x25c91a527b10f1b021e36ad8ac2409acfe2a88a1e364bad40ca990a54e9fe8b16cb13bd1c205622050e3b844a0456ac4e14b8226659492c949fe990ff9aa944e88abfd4a770ce8f0569d65228419e2aad7f852c953a8745ccc3ea1258911252e53f532424445ba7ea65253d9160794a9221ba9d588fc7b1257ea02849621ff094943e913116ea64ee1843966ab5046984756e82047525b748d5a93ab104e9dd6aa54783fcfa5a9d40eadd2351eb116a38572a5264468469f5fe5c9ed2e6b0949f422e32ad72892892bf5098db749d12588892bf636e54c88f11e7fa1c23d6a204ff6e9ac21c815a8910b53c902871f4996e8a49fe8756c6d62a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Clash (0x280081801000200000000000000000000, 0x23a283d6aa2080000000000000000000) :=
  check 8 8 14 0x9d917150569ba750e556ac4e210ead222424b58aa548884ac456a8ab951a25446e22e52b5c20993b88d2953345c740b6951aca79984a95a8d12aa50ee43a4d17150dd4c94f1b7ecc41ba46c142554afd8da42e9047421e7274cd6973322a829ba1bb355aac4e206b9d99c23aa172931475ba992524552a2b49cc567622a4d55a6745ccc46d1eb546895131568468934594ead7ca2ae5415c31314a0ad84ac4a58d8e1252fd1418ab751d10537637090b16ea9d021ac23e6e455c23866aa521ca724d1719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Clash (0x200081801000200000000000000000000, 0xa3a283d6aa2080000000000000000000) :=
  check 9 8 19 0x385622e52e4696c6718c4093a1c2b9529ec7e8a53e8475c2b93d8386827d11a70c2636870dd4e841a74810f6b9529621727b16d2f4722e12a9d2e4f609ba352a418ed161ba29572265068107ea0c894c8385723b5ab948b4385cbf40837eae54a296967b1c28b06ebf5325889504ca54bafd3854b1b3b95c1cb373293a5c8265fb5b234389c246ced0211a9129516102fd0fab104e994e17e96a132952b8f6a53b86307d70ae52e6b04ec651606ec44d6fd4c841b9435a0562a707d5685291a6111a529f5024a83f4caa51bab52340b5839c51a952b82620b574c4e528b92d2a8d1cab10b5588196524b46a044a9024dd1a3b9c2a50415d26ea34e54087d22e8d3e4a54143962656a0ee14aa4c1f55a0dd3096a4b08d3ea952a11a52ccc5288b92ca5469c26103a62a4a9bafd469622354a7d08d374aeb540cecb62b42b4c672ac440a9470c243852a2b5623749aa54f91f3094689309546a04e152984232dd5892aa70729d4816e93a7084eb854a1013ab94456769546ad4d60fa56ad517095308ad20a81848fa20415e7a83a556a8d107568fa4e9275a90914eb514e3e9115ab7502016b372b98dbb3516a8d385cab103aa55fa0b6958b8d60eeb95a8faa58d91914f92a329d00ca8c93e9f3b2bcdd1b05b2bb85168f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Clash (0x20010081801000200000000000000000000, 0x2232283d6aa2000000000000000000000) :=
  check 8 7 15 0x4688b0e146a552524e2968777816e4a8f3fdc27d8aa945888f1168d2760222c3d83f9951683a354215e0ef274c94a45c3193222f4b49d153295f0946cf484a752b05082b852a4963a20e7104552b3d40824e4b4b478fe7fb84fa08b1163f996c222e0ea10993e8aea2f3908f319173332823e2e4c9173983c051ae50ef9c897848162632dccce147a4e11e933bd3a25cff8e852a543fa2c29e764d5162668b4252313b31ac4cb290879a91a8f08d3e852ce4ef099cd4ba8d45bfe2a02be2f4b2bca453bfc45e9645a3c21ce27086523c8d22c0e335458eeff9cccc08d1c6673545a4a53c55caad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Clash (0x20000081801000200000000000000000000, 0x2332283d6aa2000000000000000000000) :=
  check 9 9 15 0xa514b0122aff23208f3fa94998081e63a1e5c2a5074d2d35454fe70ad5fe8b23a2760284870a2446ba412652d4535a5a543a40ff3da1c7cafa5c2403bcbe7a894e9720ee4f1727f2752b2782c5c29cb59d8f60a55cad4993f91e11281089409fc8f458b913d5aa2e45a3e9622f4b0b15a9326b1192e62e7b050a34a52d67226f1929e2a8b578255c299047b847f9ead6361160832ea2d1782a228d016b3546abe967314e4146b46a224588b9fc8d52a3c5396a3eae60202b517334996a7111612ab52853207b5a8fb3b4ba2a0a14c9cd158d9fc8884ce6b1508799ce51611b31b741ccca9523aa10d28e83e8d64f3da25320638ea6a890fa4a93b1ed130107f45ab56a8d08aa366214e4156b2d5c8236728b56b85fee5097065949128d08a98e36b156823d2a8d22c9908dab66a88c948d88146d62255c3155a85095a45038d64ca1955a9507d32a7a81094cf52b110958d85d206522051b88a65ba0998dc448d84b4b54cc6e22dd044b84999688b12d4cc6e22e5025d1add2b42c5ba5095a7d15aa72d6961f421e5270a34254ad3da95160a5a0d242c51e529c214b494394f338dc55feef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Clash (0x881801000200000000000000000000, 0x202232283d6aa2000000000000000000000) :=
  check 9 9 15 0x16209f949fd2756cd4254ba102b13e83e8af4acf41fe2e1a622894691108945c0bb498b9fe6a23c23e2eaf4aa344fac55b1511e0958aabc8188812a6b93ad49d4cb744c6221124a8a72d49996852ae4285331f3ec84ad7284d632b14ccaa8a725f1f7296a274b584a65ba2971f0ad4f9ba07f45ab54a2b6122b54f49038a7c8713f43ac55a6e83951b5998a5e2c43aa7ca708d2c6b2878fcce2aff0ad969337f88911994a74109419de521fe2e954081d612952b62208f27e6a610ca27d5a4a91317444256221d2892b66b0912a08f9998c1fe4e4ac266aa115a4dc32a1c56a7c3f84acf4ca56c5e2a8b4688b1193a4fa0772e93f15999d52503aab4b9a483ec94c241a6606545ab4e908a11cb222d027d8aa1c1dd7204b3a917159995e93856972611d24aa0c0cb2593abcff17528a714a395ba04f9ace71122ca52052b3d284103253e80d73122994814a83aa042634d4a696ff0739ec45ba7710208b8fa13114a91172a2532fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Clash (0x81801000200000000000000000000, 0x20223a283d6aa2000000000000000000000) :=
  check 9 11 15 0x131099a2d0956c54989d25cad42349d4584662a8d24e9d8480fee946c25252d4b957c148a8414c2b90a5384b6952741d51e0ea8f30ab64a23c8909d92a2a46ab5161128d2e40c33d3981fe4e774191a9523a93ab612fd1d204ca54e6ff5a9ba083a3ab95aa7c529c2107929c44956ab94fa741fe5a4e892c1c70a64e6953760b2103fa968608d41a0452a54a1052cf42967ae13fae42053e20470c1d6a0833f9c2954754a11f2727c258954094a7f4ec9413a5a9fd3e107351069f0899ba549393d5789ba24953fa051a1068d0b9409fc9552ba60a12a990952b4fe9f03852a5722d1e116955793e065408eeb90f2ad0ca953fa94456921fc57a9684a3445a652a13f2508f2b93e3f87f92a54b94083852a8f1027f2bc9f09f5688f1c3331fd2b1552c1c1372bcd62a42484cd52a08334cd51d22d020b94a95a4e85ca549d409fd3e1164a9fc0fe53409168f0feaf0833fa7d4ae97ec5c5396a4c91a4f41fd72b52644e67ae12360e2648d6e8469ba8b8c8388feb503f9cd6a53cd45c91256b845686e9ce0a20b150a1399bab529e6b1f0dd2d60a8ea2b077f83bc7c13277a094eff11a8f0954ca2e9f0993b892c7cff29d0e12a992e5174fcfc0fa56c1d4a4f83ecfc5692a9f9289295e2e1fea1224194ee9524add4c86b5393c2553e469173e94e1fea125288c7c8f844cde2240875285fedd4c9cdfae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Clash (0x81a01000c00000000000000000000, 0x30281d6aa2200000000000000000000) :=
  check 8 9 14 0x22d6a8f10eb913b0d6b922cda21d3a2748f0da4ea7c46d0e6b13a8b9eba427eb92b6371d13e018682709f67b3b24d1e0d68109f9ad0eef11e4388f419029f8dc540e145c551e4e88706f21e7a8f2052a45c1b63a8f50be42570336836a3c9791e9d4592107f95827cda8722e4a8f2052a0b71b0818d845c3d3b1711947834a2c9ea326d4e82767e275020b68f2053f3d8dc0dd206b43c7573051724e8b995810e959bc5c8ba7c4651e1d23ecf53a475195cc0c40d1e4e9732b2d84ae1e950b92569a43bbc17e6e47a5649836a1d055cc0cd607f1962e20a4b35a545688723e2a285069f12a2450e4c821cd67f8a8c24ebbc0ba5b4390616d1e0874796d2a4084e9f43a53a4ed0e837780b66d29ba4952b53f038d843c0c2972f2bc5c3e821e6e5374a040e9a593e5e9d21e81a3d16fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Clash (0x81a01000800000000000000000000, 0x30281d6aa2600000000000000000000) :=
  check 9 11 17 0xde8d9cd3e4081d291398fe38ac65a25e1fd3e4388ba7e02749cc812e84798c5d20447a4c424c21aceb46cba734c84950eb1089a1e7a733a4958449553209ac24833d085206879e995631b1012aa3cda22b030cb1711739840c3d1e9322e8d80ff17a1a367323c1c34939a0656205129f10f498ef10f030760ef84cf4c6738d8931059e994d6997ea542073d2e626405324ac20c8925c849dc5ceb05d3688f45a57030a223a852584a9033d464e60e3190ba8941c6d3e03bce66d9ea641174acac8b0814a9d2416331b39820a89464ba409c33d81a7dfa9d1164a83c9a44eb853e08a98e36ef035a449732c0d62ad0b989882a54b9818810ad3863a40c0cef4450110a04592ca32b4e808194cacbb3d4a87322ceb23e0224b0345c0289ccda852767b1b74c153e212082904db1b74a148108acf63646c1de7d8dc5606759d22361b42126f26a14819e9d27382a5562b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Clash (0x81a01004080000000000000000000, 0x30281d6aa2a00000000000000000000) :=
  check 7 8 13 0x97497e9fc2c4fe0e9256927f7ec5402fd262a8d5ac0c7e83f62e1fe128ea35d258874c0cfd046984fe5ac252a630de1bc8b7ea220df030932f94a2166d37bf4b511a7097b094a884916fd0b54694a22dfb0374a3c3a6064a434ba48b7e9629d0b53d8266ef1da2dfa236bd1de0bd4ccc7313be365ac544ccc63d82f6631b47e12fd4a962ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Clash (0x81a01400080000000000000000000, 0x30281d6aa6a00000000000000000000) :=
  check 8 9 16 0x82a143ba745a84ec14de8f09d458de09d45c151f1921624a711164cc14874e84cc0c4653b0b08b7fc14214b28747c04849038a9fa1c60a0b7012162dc249908292e428b7f88504f62e4cc04f68da33054e88b0b6459bc2d87941516ff47a243f4fe0c2fd4162a81892c1503132fd1153fc24c6424992d4f61de1edd70940d0540475a0a80c2ca588bc2505405d60b175ad48d0849064b0540e373d01064a6110585a647e3f494c1503a181d663a3c944cbf4ef40e372b10909795c7e8616b2523eef0b52e9063f9330504264a61a388d3fbf636773980b63f899399de631b7f882c9492c041dc8924b058d871224833d9bc23e209767a164710ee7b809c2b54e83dc9c2dd1c214c62dccc1e46f2d880d1ce63d8829c53ab52651e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Clash (0x81a01000080000000000000000000, 0x30281d6ea6a00000000000000000000) :=
  check 9 10 17 0x1d245c991024d6371f10b84837cf42124b2566f399b6361226f4ec9436848cac48a131b3bba52b05040cdb3d928234fe538b88b8754594d0222d3a1fa21c6d0310593c2c818757e88cc2c49cac2171b9293b03829bc4adfa4d52b82a2d1e20420b1b3f91e23d266102171b829b51e7f9bd2a22b0303f9b4a6fd03a9b47b10e619287b45a3c11b153f516ff50a9409d90c14de11a7926487242039c9e426f85c160208504d429b4de26a959bceb0520a9aa34046cb65136c94751ee061d493a37031172b82a95d227492a3c0eba1933018283ae9b0941562730827089294377c6c7b22eeb84a0210936c6c1b6371f2361627f4e9031740e0b3d08dc5606093c7ce74323c23cda1328f31896d1c949c31f39c6c2a87f5889ec6dc32528ae982cac213294688d709323843863647c14c2074c6c7b2ec153a4ac4960625a256732764a74d1e0b1b3fd6211582c6c16e0a7581d32b82c9e36730154bb054e932409ee3e1157f84ccf52582c6cfe774a822d4b03133094041fe5d52c54389317f89aa1e121dc3bc8410b9094c77399fe9980c7542b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Clash (0x81a01000000000000000000000000, 0x30281d6aa2a80000000000000000000) :=
  check 9 10 16 0x1de4abf4092a4307378419ae129582ac4a107d7f9190b93e975fa00bf1943cec967d1193a4fa4c9ed0218441e2a82bfc11f0b7eae442e0e830f93be2a81a0a1fe410eafd3e9ed2a3f420b0732a74ef11d749de7e821e0ef940cef4e9f49528444dde9083f66283c55054a843c547c9de4abf542ff067998e135841dd33310740dd24a9acde3d90512a88c84fd053a3a570385a3d16a5052c2c897e8e911e6b04ec94d6b10e14e9fe930a58a85ca964a1feb184a54849137f925226ff528e949a2e0607145bfc8f1298aa22fd1163f5fe5ca9484ac5dead06b458f609e8b4180f64f7cc850b2060439adc28b7fc64fa1ec1bcf63587b45a3c2433321e0e0df310f2308df0719516ff4a840c2441d2594835b85f282881206829cc455c26b3794b08da4bfc730ffa7c2c8184a55621df091c285bf41ac4a8d66f1f48b12b0b819030f30b7ea3c1138acee663f42251a17e630944d192064256289c2cd623f1512d849098ea2b2f06b0650d66722bf63e20f0b8aa551925a4e62b1345bfd5abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Clash (0x281801008000000000000000000000, 0x30283d6aa2200000000000000000000) :=
  check 9 8 15 0x24a8111a5e93f290954788ba541732d83b94ad8584f86f4aa0245d7305202e52b51a93045a54ad5e93e06b5ca7c83a96322846304aaf60e20e630e582a942060ebd89a2c116a527e0a11ea52c5ca10792a057a838582e55a63083c4e162ba2c26f17829015e87d22dca834689f1cb0b2e48da593c2c51a1066514a5884c9ac83ac4c68f2e5ca1268d2d53e0993295a7b5e92f11247c1452902236525ea37131723e49f529ba2e440a948d2c5ca2057a8304fae5192c60a6e94a1f4448fa8115a52a3c82ae4b172a4c7a4585ec6d0b23288a1680c8c224b982856a35f21128110b4688d52a3cb97291b2057b130889ca6583a0a4788bc2c4152253af4990ae8d89a2c45842d164fc14f952846a7dba14b1922429d4a46a3c652e5ca2942260a815ea0c9f39095a3cb98288d2657a4093e4bd1b2e47c9e646234a511af90814c94a23446a05350a13f91aa547972e50894c91abd89827cbd848af1b2048f05ec6e6a45ce514b2f8ca17331ca0baa1236954687291f0b20a56847a54ad9a9fc4d4a68d528236a784a033508183c2d7b134584b6164f0feb12361944fc2e2e7ca340b69546b74252dd1bd2a25480a0a85a0eb94f84c51a85a5562e507f44819cde7f0de8d092c2c8d84a052a4faf5060f67d29c11a44a0f3d4a895225ca8108d13588a13174a84ac15f2071959ac41cad46a55ca8f042e125d4a87d255ca56ae52661 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Clash (0x281801000800000000000000000000, 0x30283d6aaa200000000000000000000) :=
  check 9 8 15 0x10372a0a9510372a0a11b428ba40c16569f1018f91d257054053ebd0ad3963a395f202ea54812d4e72b2260a2743997c4ace681a7d7a7b05ca260a2041f7054ea7d7a58a0c44e022526d72a3a56856c250115af913a23c958b98190241a764a80c153e20a955880819ee570f07395a7eb20e68515c8334c1410e34995124a827d0a7313e8322c1ec73a1a253b015ecd423e0a126dd58820ccb05474b95280f66d2e60aa5047a4e0a07b8bc3c8f12647ac606dd40817dba20a4f5291d1611d819f6a52c4041a1caa2e64281102b181a02dd041a151e087409628f2e606144289021071b45ce2730245ba5105d41ae66a112389ed03034e82e6368309d4288ba3d2613ab9819554b054f8478172851ee7b0f10e8f81a0447a521028f2e50b05044973034089491f031431b153478838da160a56a7c45df610ab92060a2145084fced73033ec1b5424dd73051271d07b0793dae606ad2aa95cb191022644ca15ca08982cad7a0f98ea94dd06584a02bd0dd40880cd57a1012ea753e204a65ca16462530f10af909297305a5a57178981950e5323c20b179c8952b66a61125408653d88ec1636bd4584790558b948b019517054049e42825a3c4ee0282ae5caa508091b82a95721753a9f089274cabd4183d88c9c6369f0a1a186f58a26285329516241482cad174a9112031f2222563e404fb919ed3edd04a942f941656404508df0544832d0c46d1782b75622031f45d3ee524a11b32a543763689a3e4fd0e1208b92e268911727ce32522edd8291347c9f80af4e67f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Clash (0x281801000000000000000000000000, 0x30283d6aaaa00000000000000000000) :=
  check 9 10 20 0x24abd849ca12b3d225198298c2d44654a8382c9c1d5ba10b429323bb75015e88dbed070f94167a4152d83b94222fba1849c151183b740c26398a7a6e893cf60a388630e583c2d3220b2b2522234582c1d1a20e8758ad43b86e9dcfe1ba558591a11b0940df21f7432172502d66b4392a571b82a02bd4a88720285a640bb4340e8e24b0785c1542731196e90507337b7446a952a448425ba469cd6a811055e90316408b3890642838a1c9d078290ebd809196e885080c750941c151220e245f684c1442cb63f885c24fb0fe6f39841cde7f42cfb41af440cee42c38c0458902404e30539ad52a1170310ef924c952c55a9d0de0e6634a81f65b969cc837284882c9cceb190758cc1c83bec88a65ba06d37a0c416024aa4c8b528819840be5b30a4c8b5681c4772b4d70342c10b819c50182a2c20a9d9aa2204ae22955890f333184d4a30538872c1c84a2272882cad0735a551a41482a7472c1e16735aa3c0ea958884091b3d24e2227946902955a92107590c248493508984a0e7d9d6425ac45ba2332907f20e8cbed0b90a0620c8cbec7f2d602a572893b747da54b50916e96a21319494fb4ec0c9582d64e6b2330b47a360888f67f7dcad1b02766b198496b0ba185b12240b740ea8f2aa7485a3606234164dd7d8de7f1214e9baa1c2e0e7303fa9406f2a904e69512b8b9f6dd10384884c65f637a74f624b270de9d3748d47895c5c8ba431908ba4a6f3fc2e0e930f2528359093fa5445cfea52e881c2d2745c41ce66f6e8379d48b9fd1a26b0b0dd9387b81bec83817683174864e6f4ea0e0ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Clash (0x20081801000002000000000000000000, 0x32283d6aa2200000000000000000000) :=
  check 9 9 19 0x1bd3a7289509d20c14e50954eac51e20ab915a20a9d294952b5727b3fc9c20aa152a2c4cd0629495c14e55c842e9699bfc2360ab92981c60a729bab920cad3d86e973434ac13a46c14795c95a58cfc2e54a5684eca4e158cce0e9713a2747c9c21bd1e95568e60e1568e26ea3c04acae0a9d47a0e7309d2b4e26ea5d6224a72a552104ecad1e12a4653b3f374f70512a0be9d254f60d246a74dd1851e839cc9086e907431ee0a975cc0c285fa3f4f67087b7f93e22c4284a9cc56ae4f69f1bc14b190829b4d2fd1fae1b78368e18bb944c8994abf44cb74e68f818396327ecbc396863dbfd2ea702fae48982a2a22b1711a7320516252dd008d70cdd299ec450b39bf44465a93c1441e52829054087eca50547c5420e0df25369cd1582811e7f588ea736ec84858809bb0590823ebe8d8a9fa10539c54b91053f68b2b224ad93c5d2a0c32b1ba0469c652dd99c1c448fd06182c1d2a812b43a9116e9fa4843f52795a349592583a560ab94f917011f379388f70cf424a8f93cac70c1d2b0522a11a9547ab5f208d459f4711f27088b35ab430a54264fa11b1742c4168633ca450ce19092599c1d2a449cc8c87106b94c64fa08329dc31944816e7a7e91b074aa04448a52b4448e32b358dd5887e8989c2614692c3864a90a2b0711aad4aa3c3f5024a95a1fa95708910379d65a7ea548182ae5caaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Clash (0x81801000002000000000000000000, 0x232283d6aa2200000000000000000000) :=
  check 9 9 16 0x2751e0f65d12520a748d082c5dd2fd3957214a46ae4495721ee0b2b0f6ad3fc9c56a2c4e86f509123a41297eba66aff3955a14b210fd52ba493893a42a59288d84c157297043e527d8a935089228c2e94660a4541d28325a84a4eb98bc153e4589f5694a2b40a4cce2b074062e1e411735958b923c8a8e7298ba34a574bf4496862026d9089b9728911396c1e2e25a7e9cc3f46f3cc9c37915468da879fa52ba447ae657054a92504ca3cd65cc04b108d44916226024a81bcbb1708937a55730572abc4a84a9fe6d2751e13a8309d6ea3d622240e534c9495589d2850e92c48a9d568753f420add3a94a56c949d1056e8254eb0b2346b4ec25722741ba8f2da543d85f081415fa72a54c20f69d1d28d10b1ecbe35b7612b93984eac4a106e9ad2b298f606b839bd3aad0f22b4a592846c1612b94b83d97c275d2ad225161fa8f095a1bfc14a797ea5ce121e226897f93d2e4ad4f81e53e87ae43963a375623752a14b1917d0f82bfe5639441656dd2944fae4a639456882a1d4afd2c45295a898fd2b52ae1095709720fae529431ab452bf4e187cad1e5b0b91fe9727ca620afd254ad46442b84428a536856b84a54ac3c3f4e5959cd1e6b02b4db0f478851c2a51bae50dd7e836cadca957f842965720ff82a2e1b5fadd085828f2e52560fae1478386232b7fa54e61727110a814b9ec3750212a56ca61e20494b946ea14a52b53e0f3311ca20b118c812add82cad193a5fa2947d25489ab5c27b7fa2d4f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Clash (0x20081801000000200000000000000000, 0x32283d6aa2202000000000000000000) :=
  check 9 9 16 0x224ad0889055b1b0e15e96a408455df0152a3c17b2b41d1e4a444902529ae060a55090356c6c7b070ad4ad35a3e7a790ef4787f50877b7471384528fea15a844b84225fe5289d0ff72a24a5709ac11eff99c2d7b210295073f08caf4e31ba98204e28f2260620cfe85c142d4ad1029d818419037e840d3b473fe3305444ad8d841c14810ad7c903333841c2ad2d4858885a93d03034783fa0d3340c4188f46e06fd11340e322272f09f35a3d0346ca28bbbc1df199787791e7fa5e2641872a3c9d81b854a0f70511b31cbc20a8931a3c4291b82a7c2427d8d82260b09978651f43ea251e81025f5339c15158dbfc41a9446e060c7032f91997818ce64bccc8312b0347882a24a52b53efd0f608184cfc04492a978498e665f9788ccb5fe4f87fc4c45d1372c0d1ee15ea9c395124642250237c1d7a5284cc1c77a3c839026f358285325d1fa70af490c449f1de15a6b486363bd1ea5298509ec1ed02a720212b4f8384aa0b299591f0b21620f0b4a8fa1ca20e95709ac8d04abf60e47c2d32236951026b08dc6502a742d7a4fd4c1e4395c295468954c8224f24a92d7a11aa11fa41d1a7097a95378469f48940820e8d95a549f3e6233339883c2c45e3642c396166f83a5423446a060e8da7c0ba9525eb206f4491b593991e0e32514e1c28f13b70a5e424249182c6502bd0909960a12aef4848292a8f2062a0e182a3d2ea54188894c42505949f246e22409ec4252a42c8d5a9de12a5d72888bbce56ea6411f0b09e4bc715392f1940af47297a01a6427f8aa3e162231b23dde2167f1ca395de5e91a859843be3647c54ae1053fc640bd45e764347c2cef3da9626af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Clash (0x20081801008000000000000000000000, 0x32283d6aa2202200000000000000000) :=
  check 9 9 17 0x1f2e508cb961705111779011122250785bf48391240b94f9378ef02dca60e77917449fdba95045cff3d4a88388acc5078b9fc23695329291174ac6e22ef6e86ea5c9122a042e2a6f1fcdd053291e839029572ac413e2e0b98da250b05c9bcfe85c1c46d025c8859be0efd4a88d083c154242d2a09599c1d020bb2106d70a55726f02171520a54e6b17292108d2c4fe53082a23213a91ab96ea7c3bdfa12e591de217170eaef8a9171df158da54ca2c4968fae53f444dca829b43a8779947d1d5629547893c14fd0d67d0ef9e827d2f0b83a5502a511b538610ea52921379ac4964652c2d2a216255c2b14b81bd4e891ba9f23448dde7e833be67a1761606f33984ca1bd1295398972260e13be161cb21538fa654b91b1924a3f42cc2e0e9524246c7b5382362a82c252a89408a722658897097329c3195392a810ce414958b8709ad1377a951ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Clash (0x20081801000000000000000000000000, 0x32283d6aaa202200000000000000000) :=
  check 9 8 16 0x395bb2128685c141ae7a1ba9909677a18999bd1ebd020b439eb852a10abd3742f5bae538ac44f52a394ef1621dd2abd998bd254b935c6c529724a5154a890ae49d41c8f998bd12a50573051116e82fc9d7a7291147a0f333989e2f420e6f5ea0a9d124810dd44ae41753a4a91952962234952f4c25b1ba2657a5c9ccd703070a541852a58af4e652870c148487b1fb074a9c244af442a953a1034a93b05394dd5ca5c2660e13a52c1d720a1cf52a20b436e852c153ab10dd90852d0e0ab993846a844e9154149d2424ec1d2a8cac4708e17291a4e94a2747e91a4e9bd0982ae6367f06f0b18ca7c508dd39532102919ac94c4d7aef032c55625287d1bab108550a95ca2943960a2154a58c642760a4ca253e7f8d8bd0c68f3947f0630815e93252a3e66ef4b881232b1264295fa13b5e94afd384ca12ea504ba049d189c2bd8ca3c890852f47e84fe127182a7420a414e962529725b13a5e84f8b9ce3205cc14ba5e96d129f0e52f53258923446022231b6e94a2c44451558b74fd27424b3d8da26bd294ca3942129d3584ba049d8983ec5562bd3f4a58c82f62b1b274e544bbe06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Clash (0x81801000800000000000000000000, 0x232283d6aa2202000000000000000000) :=
  check 9 10 16 0x3fd5a53089d2e52395de056cc6233f44dfe7b0890f647b749ead4da56905092c14dab520a9d2b4e223705047c14c6dd0389460a9d2b632444813fc8c88144b94a10699ea74ad7e856c6d290919da04e921dde11944a74b509d43ab5c29f04fceca60832b8814fced1e03c94d0e194790a1194a65d2fcfc27f3d8ba7e3646432942871d27d7f89f95c72bfc9d1570f2fd8d9fe1138c95b1b72cec465fe13d7e9ca5acecff03d9766a0799e975fa5aa4b3f8da1dde09d8c8fa56d4c1ed2a4163212ee556bfdc2a510616b13109329ff31256dd20ae911f01449014a95a09527481ac84e904d3052b49295ae50b59090544ba40be652987b4e89d2548947c04e21fe4fc6c46d0e4c51d4f9c46313e194408fa8f27c456121f4814793f1b3194b3d044a7d0f318712530f8991d2960ae58c895294224e98295a4a9e497040ba68216e0a328d40812964b174067e254ad878734f8569d2537f9848c90544a0245d5a52b95fa11d94cf40b6ad2551e7fc4c1ed2a2b5fe3fc3da54ad2951f3106527a52c85139aa2a4ec2061f1372c65c2bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Clash (0x81801000000000000000000000000, 0x232283d6aa2a02000000000000000000) :=
  check 9 11 17 0x165fa46841cd6fd23502e920e20efd74a74115779fa5107e9b67b1935824a6d28a2efd74a0a8f1de8591a0de510e93694dfe0dae94151ea104e9ace209aa56518290414e430109d3a82d9b54ae937616090a967b013741b4a2e9779c21743a656ef1c44788acdc8f2984760b293fe570b50ad4890212e99bc2ca64641098cc2d0ae98d91b41c83c04e94e84d1c4216dd29bfc1c4e94289b9071b1c60a9d44810b1938c2cdd224224c606f3fce29d0ea89296426b092b9485389196e9e40de6b09d28c6489388246326324b0b6ec14448fd13a752d4a535816a75209128510aff01b47528c9482a585ba51ebd05f1aca23bc52a3a517fa2e12542e3afd3bd1e1ac3866a17c6b52944053859c6620a58abbca2ff45c3bdc27ca750e1ac3c8d65145c2f4f252a3c70a767a253153f41adfa8aa943f4a2ff0a20757ea2a5152a2e8f275d2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Clash (0x81800c20000000000000000000000, 0x30281d7082000000000000000000000) :=
  check 9 8 16 0xf71702256a9b9185ac8d3ae904ebb5fa0ce4b04a5db1f33bf47b3860e13a670e2275fa70c1c10b769952a1da1da6140c2d328799a2c2161c516ad10e07343ccd16fd4a833c9c205230b03286b40a161687099a1d02094c1cde85985fa8b4c885a140ba917e9cd3e2172320426516488405166b40848d0b2586c1c04399d170b9a8defd08733819cd72342e124c8732256a2040a68135a16871bd16e94d8831067122c04b389bc12ce28b8c80de8b2d64a714d93307042cce71458475125108322c964d899a2c9b8c899a6e51809c4de06735a0d32fd07342899117829c4fd0ce93c2d060b580a24814d84b10542496671bc405fb0745ba53b031054a8812741da8322d2a4fa16164a476a749106f22aed94a02b508498e1a2170d7686321d02854d893c4d094044c61280a6c19d028687684e90e0b433890d1056e9749d0429dc872987d20a7118cce81038a1d164ebb6162448490b40d165a99440d16216ed429230d05345a05372512a22c2153a4961a5d13a19d168121a4ebb61608b769841bd16810c21170b928670aeb542c37a2d2b0d4dc1d3203b5332585a2c0f3254f86145c349156bac03d35a0536488358b54d89e6f4e84490d2041be972335a169b3d80e695274e31704ea0e670b7e82126185a04216714d873409069d7481be0e751fa915681ad0286c9c16b0141502435db0b3f41027b85a2c10c61838205db0924f0141e4607b86d1c4861aed24204a984c70775a4e8185a6d32af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Clash (0x281800c00000000000000000000000, 0x30281d70a2000000000000000000000) :=
  check 9 8 17 0x2566a91c541ae470d07dac53a1cd360e24ad1ca0a0cfb4fc142544aa0d621070b4f9312241ccfa4a9129f2053709040c54e59989d7684aabc9d04862add94aa51613efb2d441a066f24a81115549625a93aed4d818e169f089c56364e88ea760240e1aa92164050b4e846a169d4f9150456365cb96766f3b50d54a0c4f841a7e1a4e843a2d025a820e630d275da9b42846a0c1f705a1ae441a7c20485a0d5e5aa6cf7070ed8591a11b86c8d3e2041848d3188d95c4c3ee4a8dc8d5e374448e29d037c351382837c14ed04f9db4785c360eb106e8cb0d4060ea941840cde8d09f83a3620e9d1bb1b4344360e8dd1cba20f1308927a06b5408af12540a1b0776c2c2d420e0f0d328e27681961a80c1dbaa9458476027cc8c0ce8522e0222d5f250b582903378a92d5da092c1e7242646af212b52a4cb29091ad50a13e8382c6c4250a4583dc8d5e1bc42c8d035a81fd630509f7dc8e3615e37d1c22e56ed091588ed54a0d0383c34808329bb078682a895309526357a0536990899852384a2a085a7e4a4acc491122256913b55f13868929caaf5c8e52670b08d30c250308d84a2a23b0711b0989c6c2a47f42c9ac0c234c244d524c9966248c3516ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Clash (0x81800c00020000000000000000000, 0x32281d70a2000000000000000000000) :=
  check 9 8 18 0x8308399c4c825ac4fe831d93e0e29f1fd171b076c85d220a813b60e8a8ed93883bb64618c1171b929c47b41abca391509576a7dfa09d91ad498a2a3d87b48c479ad3e732563608535827cd7318dd4d1615c1530795c8c1da8f359cd5efb08f236ff3ecb62142365b3588685a3d07265220710e29137425a251f350e9ab8838d91eff1bd162172503395e4add3e50720a3fdba86a6441d1e01bd0e67929b5d29d06f9486540a460cb251f51e08c9bdba83d040ea6f4181f63282ca4213238ca0a32c6cda08d9bc62369f4756ec95d2434389ba4aa4e6f4c9fd623e413e8985a2c42dfa226022428c95c10b0d338534591f0b6eba4246464089ba2406f2bcde2a1be328eb751e4c89907f479328148e0e115378854191580a25197e842a25072470112b3e90a11e65215020853e8df454d63248e02dd74d04fb5481f5164e8dd589328f48c2562a22d121fe4621637613317f885a6b15042cd66e26b1538a241cd62116a92266add3fd1e127379fd331b08f2652337c1c80a4a4c811731909c41bc42cd662038ac6367f91c95053688dc8447c05128390d10749e364588b9d9bd0b03fc96368691b08b38aa48947cd4194733fc8c26612ff6eba56b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Clash (0x81800c00000000000000000000000, 0x32281d70a2020000000000000000000) :=
  check 9 9 21 0x4355263a98a902da3c995693a0ad8ad1d531b8984fc1c4fc6caf35a1619c216995793a0e71b4f8488de61569b412218e169f0718cc6d1e09147894c6552579c4957e81f55248a3cff56c544655a09ac062a8f7e81bd5a4fb8415a6f1c4861ca8f4d626a98da244891508f768dead7e93a7087f8e2478cc9488f1c51232871569bd5207147bb4878584cabc23e32a91fe47a7ca642c10b0b27a3c4c51e455fead1157f83e9c52147876c6616a931c1e6641c7485d0dd74bfd330b4d405d39813a5dab9cc6f359fe859c4897e84ace611a732993a6b42dd204ecd5fa6b06b98ba47d0494d6fd38c5438a2636038bf4d71b0710e26b8c8448e26f1254c8e26b7ea760e2428906ec94e9359c4129839ba5d4d6661c441cdd38a443a4c68935c640df072689144824b0726c047c84f48932710e28935bf4449ba24a749b4dd0e931a266a113373a4dd7fc2d1e9f1193e841a7c1fd0237a3d124c86f07f348de8f216996e823e33334550d22a869197296a7f08bccdca46dba868fe10c7f8c9bc454ce1ca692026e9c4993fa060e23c0839acdca315042a0e831b07dca4de0df33449ff1908985c3420f194de8285872ccc44cd62e8ec05fa1ccff3f411b32a0e621027d8688dcc5fa89046e63417ec1c1fd1e4089aa05018687f07338cd4436163fa0642071219547f87d44902851fe32dd74aa484a322a43761654cc49147885cc61a184949c41ac95989230d1321f233a361c60e997e88d90c7f5499435a3cde22aa90712f83f4bf3154994911314486b48a3e6a22a7cce5294643a66a0e26b8c82666e479ac8eccd1b7e85f23a993744250e4fc6c17c713755211a874c99c28a3e173111a379320539bc54f97e8998d8359bd1e917fab6068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Clash (0x81800a14000000000000000000000, 0x30281d7482000000000000000000000) :=
  check 8 8 15 0x10d2ba44425ca0fb3aa54e591805f92c3532f93941943ae12b9a1836c34b93392383a54c622a6d3741b5424a9942128d4a9230d0435f6eb1b52ab9819fc1ddf2172771be065986506f929b41961670acd320ed3ecff3f1ba36c0c3b43fc243fc1d0b2f98c213353b4ca8681da4b3299e16b34aa1c59874ace120fe5381891a0e84be48a9094a909455cafb2061f72d7c9d241c385223fc961211736c8c84a2afb0772590f03729965206d9292a59c0c06536c5d0b7d859cdc1fe53258194c0faed919f72f01b64a08d425ca631952a7fa892d85c1e1a1c2f9095c2e0e9506d9a9c2e57f8495bb030819da7f21e0e95032c24c209197e0e7f4a817cff0742b957293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Clash (0x81800a10000000000000000000000, 0x30281d7486000000000000000000000) :=
  check 9 10 18 0x3985f1b51143a54a10959cc874a854c46069b021d6b1b4a926508935c91b05aa1ce624dfe952e65a1f26d09b24e128aa851ae508192845d1ae52cc45e1292a05420e591a1c4f4adfe1ca935cbb412d8b9fc1ce2e873b52a08d7c8734a84395503451cab949840c0c7cbb4889da72a06b54db740b536c0c4141bce6fb36b95424890520a36a0c874a84356672a4c910fb1e8635aa0a19c2e4c68321dd60879bc2476a0482c35669588881831ae5ca76a849122e12172ae428ee539a170d3186d204ed10d759cc2a61ab34384261a57174ed0c70b1ca76aa50695091c252a2cc9510b3292b0d76827f094acb9869fc8d72a4e0e85111338af8382146da8a17230ce3ad2d54accff4383ae0667063339f419cda7fa1c0da5740c67919fd363e4049cc34591be4ce81c443e8919672d40c81c94ce40d2384c1d1b4190307d4dcbc3682b9b4614d87dcb61707498f90fe0fb0d418eb1d68340c1f536b3889fe03fbee5b293fc7d1073f8fb0d49a560a043c34db031118684261a88c8d0e019e470d36a1c40cda7f4da556a0db0b42419e1684acc213074a952ff03ec2d665486d1f411a7f0fa9b31891c450741885c856667033c45073fabc1372f91c252b0d76a64085849f5264c84362a429f55243485a84a9083a04aa08185cd6129359808dc950e86a64378533f90e11b8a9f4e29b36c0c3b50e10d369327f12d8d9fe714daa56a081c5666a90b385a0e0b9489025581a4c8d8810ed8aa1b0754a0a415660919ac945aaa41053e99e4a548549f4755ac341f4236579fc94a68181a6dbae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Clash (0x81800830000000000000000000000, 0x30281d7682000000000000000000000) :=
  check 8 6 18 0xe902229b33994033a6e1a9b94e4a8b824e170d4cba5ba72843c2d5a12a1ad0e498e539cdc8109585c350a20e26e1a951178aa1add549272860ba7733c2c729524dc1c03b99d330b26cca106670de0e283338e68124e0a067409266f1224989382a65bae905ba18991f4ce1bc6b4f87d49ab53b032124252a7284abb484909465da9d242425ca8aa1a2329d21682a542053ea176a160e27454833a152b0d054c350a2a53aed01d4ce9b88b75321222544ca461a872755aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Clash (0x81800810020000000000000000000, 0x30281d76a2000000000000000000000) :=
  check 9 8 15 0x2d4918409ff2b39bec1021cd2b052d41cc934eb95f6af088a470913f88c556a3e5151094ec95117287cd153b24688ad5bb030ed395f6394205ca8abec548a118dcaed3993e04695e564f9cc94c0d6aeb1ba24eed5493e02a49f95c1e36731520e540a4e56af7d83eaa43e83b5ca54c1d5e434dd5a98c0ea6b4f8de319cdd60fe434a94eb948d0fa1f5521531183886c45d6b50444ea83a448ca742a636206227da087507d2d8379d53e912764a44472883c44ff42cf29f04c62a718daa56add81a3c41407536a461a82a22dd8196a1422363ec35bb03076b756aa90838d87cc140aeb536c3419e22222571be36dd81a54fe10776a5421af93683fa4d2afb57816aa140cde88c1427d424abb415e8d8296a07f41c6c6718d031522a50644607074ac34237114a93e549da0c60ce7f2bd2b1111b41a070786b75d69906ebb4fe21b1b13aaf5493e0829b61a9d45406f299b4fe4691e1f40e67d299b48f92848e4a07f2195c734262a7d2349d38ad449c82c6e4a1278dc950223620b1b33c9482a642a81fca71b92a041b4b69f48842d0e24e0b250de814e842cfb19265155489d4d44d6361fd1b86aa49f5ab7606e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Clash (0x81800810000000000000000000000, 0x30281d76a2020000000000000000000) :=
  check 9 8 16 0x768b51b4dd3b52a5488f89588ad5190dd40aa53e1caa12a41fd524160e88a5412176cccfa1db190e58da84e239482c6c3b663074aa7d0a26ae54342a61a8a895c9dca4fbec0e29f2566b050389ac3b4e25c8b56eccd3e3f886ad4e525553110ed3f88d03f98e26ed1bd420c74312b769f67f4a82d6221bb038cccd3e1da728e51bced6eccc7f54c1d1e07d3fa649f09f8282652a8d86891a15cb0910d4f9ca21a634a854a7c84c6d331273fc4c395520fa8521aa931c0c255ba24f0d76c2d1e04f9527d7686707d8d8ce7f236a94ac3421681c352add4cc4440dba2a5ca08f11e9f90854c551181b7454915445ba5cb966609d5cb950d849190952a51942c348f8416868f4a8e247d72e5769053b446c46d0a819fd2a47c4ebb5530d4cc1d06eb10d22ef901dca70d255da03bc4e1a5cab42b4ee4092a1329d25425532ad7ca3df67f9388f08ac5dda4ec1c47886a966111f1583a5495892a74b972a2a2e416cfa8105b0ae2d9c4811f4737ca551e1f43f91e954cbed5e00812ac2ca6916eba42146d2997207d7cc94dd4eab48ca160554fc943eb74e94ea3c274414e2dd74824add38a74172e5255f635a160e0e528c547282130538c95f29d3751e73095929d215add3941ba9d7483e98c6d3755a254e5838414faf941d1f2521a6ea665613add01f4ca6d56832903376e94c4a95a12b372622764b176ea3e1606536ab499092b96568b87292b2524a4cab5f28f08c9b484c54b956840a7446a561a22b4117225498ab61b231317cc5dcb077d9fe0693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Clash (0x281800804080000000000000000000, 0x30281d7492000000000000000000000) :=
  check 7 7 13 0x424e50b30b3439163b0999388b4547b85c9418e4e838b385a566210b230634a8d6a32cd0b88c348590b06b85c0c4489996e328598ca94581273a8bcc63bd6c318891da799391a6b51a3c8e9f20853bacc22cd6a338a749189abed070dd4491f03519522544663e0c30d445f62325498e0ea37691ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Clash (0x281800800280000000000000000000, 0x30281d7496000000000000000000000) :=
  check 9 8 16 0x434ed107052641db271053e9bb0335c6420b27a38ed22cd68f83a8ba4c9ad227106b86886a3529266125043ba14730e69182c6c39840d026b8c84a606489ac7346c1c398614a91e2068f25421a829cd02206029d03ba06021030d82acc1e52a2229507b889e61a4798e4e41c0958f9ce122048f83a0ae540c1ba81276021116e9ae067dc9c4a86b478809016e9da6b40903415014ecd4e218c4a8e27307d4587d20283a54e71f041c967180a1a6b46ad440d1f4a85ac4492bb44847696b118683764a7d21aed41c14222ed4485a9db114a98e4e1bb090ea26a815ac442069d3766a9384d5cb1b49c9d7da0f0521282a0eed38849dda6b47c48c88c0cd68f892ca5ca44420f1f38b95da7d0fb828e576a7632b921a10b277d84097241cfe0e0c6891c44348da3bec23c8144972ed129488815c90688919389f5ca264a0863769330740dba22c81040b94e6205167d0868f222389dd6aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Clash (0x281800800080000000000000000000, 0x30281d7496200000000000000000000) :=
  check 9 8 16 0x42c7b07b6e92a9b1065993645a040712ec9c0ee83a1c2d669d0e63e5ca4587da168576873081c164e3ec82c9ce69d5c826e4e63105939cc1c48b2066a0e26b8590b4d8829ce4f035aa3c11a853993320c4680e2879a9cd6a8516a99848484e50959aa1ab52768e01c56a9d236a66b479ce0b1b1162568b47881c351b08d8087d0838c88d80cce068da3dca06ea3ce6915c932031a6cf30d1024ad2786899c0e127322c254e71b0819bc630851e53685ace1a409169911f474e610b0b0e23e9031d093b749586a66467b21649c93a17432173331823693c34f26b06eb960224a80cd4957dccce611a6b06e9e471235ca4a9533307593a569b0e2216dd4047199a2e068f5ac4440c8fa16328585988d39a5441438a34e61bd1e1cc8fa2d02e511e136794650939895a3c466667345bb5421ca82872bb53a0ed94a751e731ed7220a2e4dd88a3a8f9cc043a54e599a3c275724560680931729c4e68d06f959ca0d71181a6d0b04f4c839a153611147ce74342ce2b35a89d1da8f2641113b49e854798c4788cb751523e67030dd0eda1a3cc69b1ca474815a830a2c5ab95da4e86ecad0d09998d161434d728ea4f428a6b94dd17272bb51e731324748d265ba1031d06347a1b11728318eae50dd4c90b3f76a0d5307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Clash (0x20081800800280000000000000000000, 0x32281d7492000000000000000000000) :=
  check 9 8 15 0xad25a3e53a769c44564e8396a20a72a25726315a088ab51248cd5727b21a4543d84aa247e9ed724ecfe0e0613dc349d0ee8f056c26525c93a39030c3443512b92a93aed938246921ca8f8394409d7fa3cb689086ab4e52d4ea3fd07829327b8d89a884cd55a72ae4ff13a13af938972731075687509d38a25078d88dcd4274e2424ed31a241230d4e95af993a3c225ca0489c49ee53e8715a9323fc1866a72ae55a7b17d1c5c87d398ee08d808fab503eca4ea2068f88ab62a22c5ac847ec0c2329d232b93a8b9172ff205c2e50fa40d5a5c93a173037e83e95a5cb85ca51838ff15a1da72aa5fe39488bb5726310a384ed7288f5692a1ca7698d724e96c3b51e8b44ccc468711f5ca938414b3193f60e20b011f4918939233592a0e717c89ccd421a72cd5059c933014484351a3e93c2064e2127346c54445c286c1c868384fa71409ed6a49ce10ed3c8e54d493be51e3e8f72523489046a67353e5fe22d3a7156872a443856a7287d4895a7b0ea0ff3ac6dca7e83b493054e90d030b861a76cd43fdc2e556a25726b0819adca122712066b83838c044264f2511b077c85b0aa41d1e3e53a6902dbe489348ff3d8ee951f20e528ccdfe3d9c55a1f43aab49d0953c8818bcea1c34131c1c838ed3fd2a8495a1db41318729247535a2416e7e08e951d4768c2ad939ed7293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Clash (0x81800800280000000000000000000, 0x232281d7492000000000000000000000) :=
  check 9 8 17 0x112ad09ac7d6a7b274406320eaed264e22056a569ac2a51756846ca56a1334262aad0958a8f6262839c4e190ad40d68d3855a5c9335a9114c484a3515041a2e2aa98f854c740e6b590a2ae183b95fe055a0c648d11a20c418d6812464e4283a64f0938a243e8e14a870c5d094491f1cae11c32545e0eb91320e640c94b93a4e223a814d5c23a62a1d2731ec255027fa348a8e51ad027fb860eb5828e91c47d0e20c28f3fceaad254424e57f870a54ad5c9327b0ee4588aa3d5a4192a4c810b0523499849c4914e882c24e145d7289056c94d613a891f49520ab92e80ad70d050527b950da38a093370a0a4f7fc1dfb1b0274a2b538882ae4c62245a8b51bab91ce6a7f9d416a8f9da05110808fab53f416d1ead2893a15a8f3fc4ca751216c7f9022b5122653a710889c48d27906299d4636ea2e661ba750b97eab49d1ba0fd3894d5a8b4989a912753f4475ca08192c74889030510592c64fd3eb743764a414dd3e932101729ba8108b6e9670503ea4b3b46cb38295632167091f28b0495f33545b94990752064e15482c65164cb74e21d317109869236ea6424438b960e415ba8b46824b4b374a212675489f4375fe990a09549105d488fa479f83fe0a7c9328941cdd27a2dfa9d0469851e45805528a2d093e662ff0f945a74e204f2aa2c445168f275ba23a888756ea4c2223a9166a3e9ca895cab423c2760227566495ba813884e9d411d66445ba812664e088c35159b9312b4e21097493b35446025146ad4d703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Clash (0x81800800080000000000000000000, 0x32281d7492200000000000000000000) :=
  check 9 10 17 0x4ea4c2a5da0f6b949bf40da85729fa1253a9ed2311e6b5a92a54c6c7487ca75fa05aa6dd23dc0646b310749841d6a6b0ff5688539872a84ad0ed508a12230b2a56a0db2556c543fc9e89478ad0a92b51e1f470a84e621670ad6421255a9c489274a12b5ca4f0c73f83ccc8384ecfd5a937da2c41c83a748f03764b114783e4e30723d3aad0444fadd13a257436eba48f41d7273498930fa7daa4991d246c88a36ff4291e0ea3751e469ace64cad53609b39a845686b081359cce2246734da16b5216394f9099358b52d9c55a06f94c64b526493c2dd21267d42c6f216997e8e50ad394d7190ad7c9264cbf60e9d5984ad26e9047c161610a731157fc2c3e882bfce29346bf47c8938390742a364cd1ee508ba36857288ec1dba11b0146411f11728996ec1c2146ebfc53276ae1298ca760e4449947bf66623647bf423c8129b7616a911e46c3aa3c994d8445fe850fa8f26552040b751f3508f80901839baa99988108a9cdd24ca344790723e229aa6cd646c4cba408136cdcff8d83ac9482ba413cfa74c451f151024de227488107d99c44e92651edd85ad42164997e6204cbf4d6859be364643f62a88a333708abf663330267298acddfa11b3b8c85f046ce66f1511138b7616531099aa32859fa046c24e3318ac6dfe20ef91d41131b35828be526714e83f4ea4ca1689075075318aa8941e220eb1d4c847657353f5f24d0f222a613a9f25093245617250aa1e41d6669ba165588932dd47ab51703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Clash (0x81800860010000000000000000000, 0x30281d7492080000000000000000000) :=
  check 9 9 15 0x1362229585bb4116ad8889ec25256ec0c2132342cbb3d842dba4abac3a4ba368ed56833c45090f6ed4aaed0e0bb84bac2841c6229592c0c45d760f64d9c60eed32ca49381ed42e1368146a12264f3d8282ed11759c281c941d6bb22612176850f66d82a843d9031467511651aed423843851750c9491c466f018e850aec50c2ca976842a4f09054cbdd645c0488c0dba8112b05f3daec3390151bacc608745c0c938671bc554588fc854b40d0ebb28e0cb251db074450e10a446063945bac444de1da80d2cf6af85883abceb22c21e068095f2308ea24938c2677592110b93c04615791640c90ba48908982c05766f12342e4212b0775bb42560e93893a8c49e02bb91a161015d99c0af3f4ac1d1f04ac1ccb0b75843cfc8b42e07114d83b50133a6c205d67715741dd610a6f0c2809b4815da1c76a0240443c1c6f75843c2e068b54c34033a05d6a322ce23ac41cde8b2be169d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Clash (0x81800840210000000000000000000, 0x30281d74b2080000000000000000000) :=
  check 8 8 15 0x1070ff4dbed1b38441c5d844aed372d2684d9ecff76a548d882a24ed176416367b4a93a41c0d68982a748d93380c740feaf508bb1ed2aed40c5c0f6951dc8d95e221d3217687b11180a248db75021d6690fb769fc8d8bb46c404c6eb8887d9772f76a5407b9198cca111809f72344827512557587598dba8193875912444f6954688505d9e4c6338573f87f2021d72788cfc633da55370d092c2479318893744750d44a0e1adba813f8eb044c24dd35889374ff273b91602b8fe89889fe954dc0c1f67726c7f8688105d95ce223a8695ced4d9fc12b0d7da068b8389bc044a9113b9370d75844d1d45c044290232c3440cfe42a6dbaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Clash (0x81800840010000000000000000000, 0x30281d74b2280000000000000000000) :=
  check 9 8 15 0x42d0e47c51e2292c2d2789c344484464a76c842b60ea999876876abe1a8bcc626088c7e2610a5309cd1e2292c4e170d1018e856a3dda42c2730b88a371386aa5d6223070869027f8390d405baa91373190e23a86cc43fc4ac451d98a4add8d8890aa633746f47c2e068b0677588d9fcaf15e41410b2313f30c44cf0d7598d2a10d85c8c46e467f22c6ea0225446d0f2386bad520509b61288ca43592b83c348f0859b4de8895223723444869baa92b91e7f1fe06ecdd0f1b0de8f85a2e069b103548c618d2a224089338f6634ac8c0bea9569124ac0e1a084bee7e6321a3b4f610976a552531c8c214a615e0f03408e121a2170d448e2632161da65204205123dc5cff075c8e3e42a130d31a541d2ff38a1a1fe749c48682bcbcda75a54c6a9086ab552858a92222250343318d7034385721c46e166f236ff11b3f92321a80cbc86a0a894448281b6472586bacc611b2ba1ca198e06951d2808ed101256470d33881c6c46cae46e070d3f87fba50109536c3486901434e93690d7598c41d1b86c0d0ea94d840c84204ce8908190842cca6d22448662ff31ccc2060e0749bc86bfcdb3185c0d16bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Clash (0x81800824010000000000000000000, 0x30281d74d2080000000000000000000) :=
  check 8 7 18 0x1fa859ec7c89584a2254a161d4957eaec3f4f940cfa1fa81aed0e75833c0ced25619e164451781bf4444e21f28199cdea94583f4d6910678187c90727842d07499149530cac2631119a160919c94d074992b037e819d0737bf4f954a2c44493c2dfa76abc1da6149ce24761654898aa4f912aed09174a4a41cda05f95a2df21852a937eaee5265095a2275be4c6088aed0e45bad270794381bccb2b4dc9345923038582455e494955da4c4ac441ed5e1312452688ca5770b049c96624884599623037e889bac488bb4aa1caf033a2665254de444ea8b5484965a93abc10f2392aec459174989588849a22bb49e16fd70c341128b7e83aa4c2a61683a127ca068b38849dfa933ac819037ea2d229d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Clash (0x81800804010000000000000000000, 0x30281d74f2080000000000000000000) :=
  check 9 8 17 0x22244df28f15e10e7f42c46abe270d10d2183b49595aa66611b3fa170d3e62611ef903fd4cc70d113088c4ddb0b869841f3138e9ba254196728dc4e1aa975886aa42373184a1a4950d43c2c275f2262f92371d6e9d292812b3ba6a533186846e6309436161bb1713798c6c0fb92cce0f2942c8bbe48d8f946c75fa6f12a12b2b83a1624a877591d43486aa418c864e5f2255bafd0ce255ba75c2cca0952a98c1fe1aa91f26ebf4155126ec2d1f1112b8ea1a4ac256630d23a25622dd8591d22208d9bc865f328713a833c2d2b3108f95be410b3acc622dd7ebfe068b25a0f68f4a87b12a92be5f60e245e167fa1a61459070c30d10d76a5449e4a2170d458424c25714b83a4e6f4abed5e1314ac1c142632aa3c9d0a13689d6ec2c2751e1b61afb038c1d3a4dcff436160ff88be50d3748e91d23a6d9889bc95f245dba532747c84c4cb254340c32532a46528ec1dfa8b81a4c10b869fa5f498309230d086ca662fd378769d407f939747992c34653fc328fd929037f81c29348e6325869b5f20f986870c347b41c86be4ca630fd1b4f98b91d7f89bbf4e11fa70bec1966283a4b0b86a4c0de798684260f1d4684464a06592a373786cc616041cbe4332a4c17c95a3643989f2ff0658691d3687fcadf2449bdfb0345837c0c3798c3b4e23e8c6871940e2f941cc61fef920f0d07c9bccafd81a2d5204351198c2cba7fc0c40d161337fbf50d4463e1233d892c8df3293fd03076c8e630d8498c76a127e841e070906194bb445c7cc2652fd32888bf5fe0611ec7a0c2751eccb310fe3a8c31186a4d2abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Clash (0x81800800050000000000000000000, 0x30281d74d6080000000000000000000) :=
  check 8 10 16 0x717d8d681090c360e41c475fb011c486ba437820cdf0342b7516a9048be489829ba038bb5f2fb02ec0e4aeb10d2095c3ea4cfe43446e06dd3e5fa11f7599c1d6f9338ee2b926711ac389120e24499dd6075388ecae359267f408374e2813b4154e29312601c4d647838916ea4e068dbf48d45a8c06ea0616673583f4cf2728648c102dd0defd3a4672733c2d064984be4e6b20f0b57880922fd51851c140a340c960624b05939c40e23390c49c82a45ba20612832be4b0b1013baa5d641c83bad0306f24e7242842c1e161012acf4a381bf4206e9869fa6e842e070d3f4dd37aa516b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Clash (0x81800801010000000000000000000, 0x30281d74d60c0000000000000000000) :=
  check 9 8 16 0x459277caccfb0809b47cc8cc65190159aec2467f70c6c0c2f998851cfb20ca6420637da6c8da8cb370c1c7d841c8c855d82ecc6fb24695c0ca383891aecfb7c881c2c4590785a426110b98a4f01758339015d95f234ad0b0af1e8caeb0ce106671f5768591632c0d67111165d946041e165f37a2ca30da7caecca04588b599962213141995c30d21681845cc488ace1b01040cbf1b98859a2c98c6cff8eba50a088a163fc0cbe8b0404df0336a6c4583fcce6336826e527f98e0e41826cc72b7caeca301761620c8b88cc4ca4445da2c1f62303129988af7082ee4e6788c2e1ab34abf411357bae22908af2224081028326e17230814368b073a8512050abb042c2d02b374841cf97f91f2d043cf6228d4abb486821a8333c0d664795e40c819f40ff858f9436470333a0c814d8fd43480bac15d0640a6d4618c55e06599bc3fce24185193d0211d819d701204712cd0b3793448840e1659d04f937985160a38dc1cff40c47c1bd164dc6e622364dcc522fd051c6e067e833a6c8da8ceb22c1471b81c74a22375140846dd68328d230d1461469b3ae1a7f84353640c0cce10d269bc3a63a813fd17014291b2065791b51851974fefd0338fe9b0fea32b9c442c0bb038d89b2ce17417e87eacd037c9da611d63fe0e45c47a1b0b7ec052add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Clash (0x81800800010000000000000000000, 0x30281d74d70c0000000000000000000) :=
  check 9 9 15 0x11b05198d1275c0c459761171340cdef91663d83da8cbb3f881708a3045a3caaf911eeb0a393a06b32e88b1fc93081c2d163d9670912659b84da1744257657a36571c2ff02a8c7273854657a04fa08b94bac7faec1f5f2a340d1a9506f468850ca46d0a47885225764d9bc11d42a2c9b36bfc938184a45dbfd318ec0df2598253073e57618c6f03f9bcaa6d81a2c7b1f2a320610781a1665458fb5182f8f984ca4ff5da4c98833a2cde0de8b499c210945a4e52b34abf407f93bec8551893c9499c1d761020a392a6ce990a15162169310b7d91f44dd68b1279292983a0abb0309fd260e32951822c93949b4426467b5dc5c5d8fb93875a048f92c852a21238a427b0fe07f40a8e4e83bec9b11e1c43fa05465791625612eb10922ce2037a064f173f5073a84962e83ca4ff3f52abb7c8af26c3f4f641d090dafd3eaec8584ac2c9b4589b57826e470941498a1274c2d764c43e92aa31faaf0fd3d9163eaee5265041e168b3ad0a5786712645c2c849169b5da0566ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Clash (0x81800a04002000000000000000000, 0x30281d7492090000000000000000000) :=
  check 9 9 16 0x50dbb1712a2bd670b2564acdd8bbf445dfb0324a3f62a061768717c91442cbb15598fb0feaf3b411a4938876c5cc3094a80e269385f32b42426271385f32312a4ac494db19424e28abedca22afb24a235bafd1ba99c1c1bb0720f177e9071316ec5dda9509ac25da20e8b116839842be2eed1258bb85fab3038c8e120db17425f6e5041d222fbf51672915424ed0dd84c1e460e2e54b492c549792f92c2484c1df6f91f23a895be4244e23e4fe2f94c1fd1a0713f8bf2b7ec1d161f3250718ea4b078484c50938be5cb0332ca40fd83995168c95e2551a41cfb15f0b7683a8fab30fa3ac9483966958882cc7b859f6fd708f9385124943864a771253d8f93b8fab305d0bae19291a6548c341b5f2184435f72d1f281c252a4448382f94d07859c27dc341ed0795be42345308d8aa3b33abc0d164443ee2a2672b889c44a87dc544ad171141ce28d09991b313e622fd044cce2291b85caff1097681d4fe4894c496223aa8e0603ac1dda6103ba254620684c1c2a9ecfe42c452a11983a127d4c41ee127f9f614663839c41464498df67fb85cab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Clash (0x200081800804002000000000000000000, 0x30281d7692090000000000000000000) :=
  check 8 9 15 0xb308720f0d1ba8f2e4e534c441f3290da8732a441f48e0fda09220fafd7ccfe0e47a747c848a743e5ca7e9f4184b9889f21cb110954e9caf99486113a8f3ac96561b40aab93b94c9d0309d4da212616ea3e161f26d0da284e57c93a8f04aca4ea4684253ae57cc1df67f122374512cce23fe321259491d4e9ff3501226f92946521159b9449d43bf5f21c4318a2f93751a1d51721c92884c94e99a88ec95377e898cde167dca40413aca51130c34043653377ec551d44d0ba5bfca60e2454be378fe8d49438a4a4a93f4adf2fd08d95898cfe228ec344748ebe4ea4952250a760e8b0e21d52a0b92398c0aa451f4a2309224e9dcd64a447b942352b070b988a2423c9d929caf97d87111b0d11738a748c83fca2553a84ecfd177c9dc235421c5ba869fd16a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Clash (0x81800804002000000000000000000, 0x2030281d7692090000000000000000000) :=
  check 9 9 15 0x3b51507eae4f69502e52a7baf90d09d508e2f91ca4961ae136bec3852a07b41dfb1707ecc4e315070a54c28ac349d7d88bc1c72841e2ae57f93afb1fa85822a959591e0e12f41ce2ed4eace668b0e9838ed22e92c1e1a0e31522a0ca618bbb52a10d93c95150fe4891a22a4eca4e27083ebb57224e510e2e136b949f81ed1a70985ca2166122b133861a8b0717c830d2c86c548f0f947c9e2e099c2e0e614548f3a85c885c34b930c1c41cc28f70a55f63f50b1c222af995a163b445493c2ce2fd32ca424f23a5870a4ef90ea70bf656122fd3b6170d039525389077ebe4ed3ea7566af070a55f21ca7f1f2773d82a9c27708abe5073293a7f4587e8718a93b291fa8a893ae4f644a5448891458c622a8b899721da46cc442c4415cb6e14ac342561a0712dabe4e09194cd62af911a41caf1dc15ef92c8ef393888bbe4ed508b944c3da545c9ff397081c4a31907f9c6728d244f98a87112534828a74e2ed24412b3f869fe388fd46572e142b95f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Clash (0x81800900002000000000000000000, 0x30281d7496090000000000000000000) :=
  check 9 9 14 0x39423d2a07b4abf5f620ee520efd819fc038c2503177683a9fc3a884d0d19769c5ca2544ab95fa74aec3f83bb744adcb0781a7483841d1a7b3a4234f647c35da0b6611cd2a11e0f67d8c8e211f0d70c1c384b2fd0813d87d7e92abb72abc0fee50829da4793a5476a0a773d80ea818ea52e53f41259ac8cfd7293a1059a9fb250fa756e9ae061da952020958b91e0e7fb94dd0868fa817687b08b9fcf6ed2252a084d0d19839feed405cb2310d3f52a0ea0a67f40c1c3ba2505728194c63ea04444aa204e53f9d44948cc250272c15bb035d8224eb2708bc14ed3f4fe27f0d3f5c21c2851fa242553864f1727e572427f3d89acb44164e31c344366aed09ac5e22829c2fd44a543b4fa8193a45c409c2853d84b4e2436327ec1439bb4e144828b3f90d0d1908cce5021fb173983f9f450a5576ed117a584862f4b3981ee7f0d22efd0f27d42b850383b95f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Clash (0x81800800102000000000000000000, 0x30281d7596090000000000000000000) :=
  check 9 9 18 0x117a4bec4260a26cdf032262746d7d822ef936b94424a29d819fc1cae11da5443b66719384e2fb42d1602064a9b4ae8a475177c83e5f64d9fd1ee581807592a04ffa2c7418dca4588a9cc7f4081962e59ccc26e568cc565209b31b952b7fbb42168b4a885c55da1da731173fc8c95bfdca7b5dc1c23c3d88f08b9ece6e53f93afb2ce4e0df071150e5839cc9d38bed0b4584da4441d3a274ea7f22a298253254e94413b2992c1df20a247266117476725f244ca3e94c19498a56527cc1d1a8b09b7c87da34469ca613fa3e060da8d25411a658487c8ed41d2a48cc51729394257173965e7c846b94f92544ce2e255f329839cc0da8b8192b7c90710345a673172bfc4a85f45808d3991c7f83a2e527f822d2b29859ed76fd083a2e1622a8b5d81966a8b0849fc4de568b8ac14253077ea7606e9093a05da729093b84eb943fdda610f9768e172c543f51a0c6e54093a2242767e8bbe4ee2128d09d46c1c1553a4dc494a29d7ebe4ff034580ae7b41cba2533f24f0922d0746815e0693be53b05047c1d2a4e845a349d81bf415d2a0ee71116949fc9d07d4092a4ecfc1132f40c9e2e0e31713f276932741d157cbb43e9330ff070713e91af91ece63b439a34954781f4e2ed0632ba35fe1dc1dc7f2c9cc574eb95f61010fe84be5f7050f607f849c60e41d2503c9fceafb7cbb41fb158ba060aafb10784bb4fd7c883ca4f695071404a21f717838f6107929d41cce24a9013fa347d408398f68d7fb9576a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Clash (0x81800800002000000000000000000, 0x30281d7596190000000000000000000) :=
  check 8 9 13 0x244e27d22ee90579fc1c74a1683807ca527523bf4e30781889cbc394e2102729c5da1a4de82c1d0a8b085c9d667d91d2161ca7d599057dce422ee512b057d9ce0e10b93acdd20e21cd2a8b8494e66d039c14e2957cbed0b47abc1da717c882c1cdd1ba771ba854589521a7488d6e9ac23dca255fa2327e91cd67d0914683891d133f844e6a7124afd075414e2770144e33592a027f7c820a4738c951903abe505389fdba8b8183ec34948711f502e50e21f4414ed8c9c5020ca10542c94e24745838bb4fd4ac1c2be4e15c828a28122ce2075929c5054a93f089c166a3fb9527808810e68d03ac04ee244fa4a882a055f2786be5f6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Clash (0x81800801200400000000000000000, 0x30281d7492092000000000000000000) :=
  check 8 7 14 0x80ad42b62e089729fd6b033b41db157c9ba4043fbe4ff3181962e7f81a2c6e8dd7ea0e458112e522afd3f92e2e224398893fc0c4ac1c8b5ac6c3384f1133339824e814788f3e844954e5398bc144202a147a245f332722560e1cca213c1f45f0d449fcc6fb1f21da57508b5448ca1f2694a876a84dd02d4fb808bcc6894083fd039ba2440d02633e8ed076a852af9030bf4ed3ed42511015a9f63f491bee2e3f48092afb31a24768fadd3987ea3717088bf5013e62e6e8557695d0608172c0cfd40420606b53b44a92d7c841b94a241dda2556a6e95cfb095768e5819122550114251225f66e98cfebb03fc341cc8ae57d831a042066afb0ad2abe50d0812848ae576826e89254aa26f0d72a02735a889a364f0757c88110d8396a769024f31c7c4de1a0fa5331a367d9fd16eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Clash (0x81800840200400000000000000000, 0x30281d7493092000000000000000000) :=
  check 8 8 15 0x24e7f035c151d44512478bb107849cc2babce3011f44d6030326e1012bbad074790a444fa1ec3ae0a8ea230144c341c5024e846e2240c7c569fc6b86809a638a94480bae068b10540871768631767d9cd1207f409770707376ca44160f1b3d82bbac0e30946e228922305818ed0fead1279d891a2b2f3ac15cbb9483dbae0b0724a05011020ae732ec2ec92813d87311b3d9d65d8558f881bfc399ed364944c461a9507fbb55a80a1a22270c050d11388ab60e1025911b5d82ec930d40a547d2b4136577d9028d845caefb46ce61071cc9eed40576713d80c67b3895c2264a9647d4085da56230d079888e2ad0849c66a88c05d627256c4c3fcc60ed98c5c2ee5e6384a0a7112a8109207b8b8c6494a8ea5455a44c5da3675c7c1a52a9b86c44039c24e32f4e66a82c0512e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Clash (0x81800804200400000000000000000, 0x30281d74d3092000000000000000000) :=
  check 9 9 17 0xf709272424dd5dbb40fb939763184889a84691097f9c45576cd42247d2bce22127d95543152060fb319448d9ec1c4c7030d63fbe4ca4cc35be5fe0613dc6c3acc288cdc47cc21d6613fc4c9186a2c3b61a0c67f449ba4a43ac7faee12177091a5daf9075c7c968b1da459ece20eadd3e43b4ce1f6ff31a243b62e455162a9f27b888fb03ec7a57448c30d70a540bb94bb4967d8893e86ea148911b3ac7fbec451feed2b9c4d60d6851f51e0d6893f87d976ff07cc8ceb44e1212938522717d9131c5da573d84b1ec8d88f1fe063d92923df31711e40d22508358f6711133da46521037c9ac7f1f27b8b86b1fe7b3e5c30903fc5d0389828851359d609e913d95ce2fb2c85d9c4e10e2fb1ec1ece2ed4a82a8fa7b083c447135c0c23d428890d76bac4483d9950d8b87fc44890ff91b8440d237fa861224675cc519435dabb045112e1286264a8328f97f9126938becc60f6a11c4910e26b2bc509fd16e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Clash (0x81800800200400000000000000000, 0x30281d74d7092000000000000000000) :=
  check 9 9 16 0x891d26b035a161a2371782839a24429d30d0e98290add22c2410a519a9f2225134047182bec7d8eb27282a24e9868dd7cbb42461a13c48c9edd06b27a4475c04214927c894c3442b748a8184839884a250727922710eb48c344e4850eb829f281979fb017d8fb1d60e7194e5128176b943f9017c9396e88b9c63675a068b07b0f620e733fc6c8d92746cfefb1f6bb8281fcf70713383aec3ebedda46c1fe268dc1c2bcfe7b4591b11598bb4fd11b41e0a1f509769ed2a07f45bf49a91d07125c6c38a6ee94081f6727493512205d70581815f0949ceb89845c4d177d822e6e3893b1311749e8a9493afb9ca0f0502e99c730ae818985d4a9164e889c9c89c5449e2675c24e21293dc4e0eed22efd7c81f71ba6c242ecfba6c042edff1d3b480a0626afb2721f73939aec8b7f838c0c8b4140e24b8c9c30926afb8dc5445880a464b2062e48c46636e18487ed241fee1319c5f61171321424709388717faeddb0709b08195ccefb22c2929895df60637d9cd7645944e245dfaf904093a4b1fd1625f053e42ee0a8148e121768148df62744ec7cbb1312ece24ea322048f31c1ddaeb1f60813e9da4b338fe2267d176405f6ff1d6ed015c9b3740492813984dc0c425da8ea72eb1337fbec3f47ec25179b845602fb7faecc6891173e85d9d663769090fe117392ece319405021c2fd1358a9764750305039cd49e13938c14e19f916fb45e3607093e370944c22b1b2bbec8b7f9edcaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Clash (0x81800a00000400000000000000000, 0x30281d7492292000000000000000000) :=
  check 9 8 18 0x3ee229507372a062030d42ad40db038a8f61167326c7b72839bb4042a04f7438d9090e6af2560e67199a2ddb173e5030811094aa027348ceda29fe4050a11d81a2c3fcc69b08ba47457c84dd15da7338b960e0ca3fe0e3db94f920e1b47f1ed2a22441e66ff3edca0e2ed7c98c0c66d1ece22522bcda711167b4a91b06337a246d2543863e8d846cda71404ca4acc44ae3645dda4cdff077291711672bb48b9da957c9cc8d9721bd0a252fb4d84a418e6280c54f99a9946f08a98e66ff45c0dfaa11c212a630deaf1113780cb3137a24dd72a0e662542e4cae11038ac45f61f44dd5e89222953a9da1733542c5cbb4318384de8941ce6af509f219432a8483099bfced31c1c25656f908fa37354a4c24cd0b80b75160dd4895c1bb1b41cae7314209a6ec5ced7298c39a1c2866e809073b5ba8b1ca6e8fd3762e1bd1676a0d0aa903f5baa93e4fe45838a2cff022b338fbfd1657b943f83c9d46122e220928938a5421a3b5727526ea13842d57289374fe1dc889c289438444957fc1c4abe4dd45aa4c64a4838755cc44a1053549bc172a9226225098c5c88e8c6a904a8ea4b18d126eae62238922870ee0e33518d42889224460e11d7fcc4fb41df211b1319bbf51d9a9f2656ea2e06ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Clash (0x81800800000400000000000000000, 0x30281d7692292000000000000000000) :=
  check 9 7 19 0x4e84ccc639c1c1fcc639bf54218c7310185a155210d83871256666307f5788dc34e58a9f3135687107f8388488da6e6703791cce7f8ac15d2253351bc8abfd072741354a66e9599e2a8d93b0b041d37329bc9d339fdfaa10c617d0e4e84465715858439445f274dd998142fd85c54dd41d0a16b1509112261858813fb743ec45d2a90de05f9a98483c4491868f9083ca4be6e83fca5f26f11d3f899a84912264de16122873f97e2a23afd7c898ba53908b9466efd474f96ecd40d6114be6ea1d22319330539ba37153e50754c44ca0de6113711da7894cddfa4ce226716b1b858d71508898475858d6dd3e5fead81a2c7d818ce64595ee51093681d3053f4da5748874c1436bed3a48c82a0463398256677ea371545c0d421cc46cf6950e64150d83b940e2e9214ae46c3588dc2cdae9223074591f035aa6c0ff055096a54882cac4d93a54c34266735a839c1542e5478950868226027b7298c0ae891c4e6954dad421d1621ae5808ca5c83950e81ccc729da43a0d1ea98882555eb904051e734e80e295959167309588c0d36b50fb07345bb5034a889c642147f45c1498a2a8e899c4e32ed72a84444217138ea85163f9113b5060e5a693b33040c35da81a0d1ea9838488634ac344792af911386889abc7f47b94237330f9438878dc4d03328319844a9078191b89aa49186a2d5aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Clash (0x81800800000000000000000000000, 0x30281d7492092400000000000000000) :=
  check 6 8 12 0x9f92a674dc6c3f4729fa851cc7e8a12560e7caa49b26613372a850a0e599c1d52ad7d87ec2d668b07d039bf4b5808fa5ca15523e4b303dacc8a48cca7fa455abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Clash (0x80081800604000000000000000000000, 0x30281d7882000000000000000000000) :=
  check 9 8 17 0x53be4971c30f1d30b03bcdb2d8cbec1330944c6c528e92f899328f24688b1fa709ac793a54e3850b0e9858e97e91f70d2498a9c8a88aa15623c9d2ef4b8489bce92549784abf4a9989c24897c15283a2e62709222649136824a34911e5128707ecc6361131f70a9c4384a99e163bc954888fc2421e3efd70a5cc7330fe20e7f3852e5388d897769fca71224b94f190914394e0a79fcbd2ee13583a4b13794e7d1d258a0e3b6567f0da4ba1d36264910394e29985922790ca9b0761626721d3611f84d25c297089388718c95214a7d2148770887cc636a7218992a43ca9c9b21e3b5098d8718c876a66e985cc49a854a1c979792a9102fa5c25d1a44a9e5e1194365efb044a5c9197c24a743b84c723084c6e9a4391b708849331b4a9151154bccc72a6484c6d6222c43d1945a36fd4243690d233094bac5d30310758858c1c892452a14a952c5da04a98e0f093b4fd4c8e10913197c434766f1c21c2671be5e6b0a52f8294bf31839e44481948d7e99c17ce24361707989229545845b8491116710529fe0e950da22b033bc83a34ce4886d3fac53612a7920f0b08a859de91021a8c9ac8a5f97b844650a4650d10a2448537cbc4367f072290385ac52ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Clash (0x4000081800604000000000000000000000, 0x830281d7882000000000000000000000) :=
  check 9 8 18 0xa73ec99097bb61e12584cbdf6f9092ac5f206f7e86f779332f7d833c94ed85a5c938184914aa5e4aeb096be64a1325f21270a9c11a677ca0e9b0ed8491958892be5c297978fe0e196a12f946ce93ad0787810af99789b2350e1126321c8d4a9c426e3625d5e11b2f7cb842128d318708f3252548d08d849db494b8512353625532b141c9226a589fc3f95f0b216990eb3f8de43a6c588859ed3242858b849b4b90c5483dc9d0b2a4514c821cf29926c14e792fa54e23eca9709d243c4ccbce946c85c1d626332c8c13f8da9e622a5c2838759c47e9471753283cc4914a9d20fa6f1d6871fd0710f19cca214997792a83a5d6303076833bb56287328f20c24d50b2bce2654583aa54e108b7c9da22d2a21eed2066f439c401d9d6466f0ed328ef379f4ce4aac53610a0ca754a83ae12633c9133112f30b8448df281a0e24e70be483c0ceb84842e0e8576ac52e12f2a94b4bcca21c8b0f6794a9c422ca23c9371c421ce297c94ca216871ec3d9e4fd4acc43e837a6d0eb14c83f55f1715f0b0be83bacef48acc12b313867a125378fe9b06792a5d622249109b709226f11b3088d1ece212e8d9a922957e8167174a936710f29107d119599bc774d8fe27610b3b93a07254bac5de0af30a5c3be5e9126c30845e52ef38922950953f8454ce7d2447f4d83fc2cef4bac5dad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Clash (0x200000081800604000000000000000000000, 0x40830281d7882000000000000000000000) :=
  check 9 9 17 0x40e2a74a254e0fae94d8dd04c9ac89319fb3340d16113090dd849da7e9ac7e84dbf54a0c7096ea541fa83c74a220f1d28b096eba4c243d04246fb9786d224dd41ced40d0e22a894a9c40877d9b53613d8ca254a46b84425326e895438379f71511b0938536b103dc24fb1fa1fd36e90feb10fd538fd0fd288f2af45ccca61fcaf1337ea4a53a121166d375f73520e22e2a1078795e473c874c24953ec10e58c3d36030cf612474ad0c57ccdbaed31852bb483ac40f70b769fa46abc1c5fa83a6da65707ea64d61ba9b0fd4c9ba8b7484aa9c9b0fd42cc681a2c3790f859fa81a1c358991039b9ba8b74946620fd52cdc459e46e8dd4d90a22d32e90fd52a5448d033f8de57848e12fb3f474c0e6e0573f95e9509b6e92ae985cc4c20f61da7b4c9e44d87d9b4c681a1c07f7e9edda9538821cda9b295c210341c77bee3220e7d1ba7f76a129b2556265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Clash (0x81800604000000000000000000000, 0x2040830281d7882000000000000000000000) :=
  check 9 8 17 0x3ac0fe53a58871fd62578b18cc2c384494dab1116e98cc0d1d20626a2c532ed9189b09b3a91a6109b97ac5d63b41da953a92346985ba216872bc34d169920625eb17788b57a6d670921669a061d30b40cda2540c2d34a9d28b21d4a0ea379d21bce94c8e28b0459da95264e538a1d66fd1fa26df68584abec1d30b4668735087cac8eed3183ca9c3ca2c709da63998ed09595bf50908c9e667073bd0b5988a966ef122fd42d076981dad3459e4a90b37e95269876a2c973c92529c93a54f612a9b3f50e99081ba4ea40c1d28b4caccde20f099183ea6c9576813d163b8f637d3c26cea49532206753b4d34a91a4729609584a0eaf769d323989841ecf208b769ca794c93646883a6c3b4f241d167d98c3b6463f4e54cacd034392d069984be45c155173559bf4dd21e83859c5d077ebb52a71212207394bcd60e52fa5ca7246859f6819c50ee105d3f96628685c8d324d4599a67721c7f0873fc8c43e067d81f56725849bd361f677b847d8e5778ef97a0e50c6710440cba919f6952643f98442cd3919e64b0910f41e6243dc21234dc94e584be4e94bac4cb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Clash (0x181800600800000000000000000000, 0x30281d7886000000000000000000000) :=
  check 9 9 15 0x205df091162247ea949726add40c041df5340c3c202ef2991d1faa505363eef3f4a697084ad4c622d527e816a634bc7dde8997bfc25e854da32213352124266a6ea6ca911223a899a95210997c7d370d4de021072d05a98d120c689549098c84c98c3b6a30f25d372f7fc8c4d84dc3d324a82ccae710fa45a132109b9289991c061a08327cfcef1de849234240ae4342c65299f8fc8682ce830f92a1226c26dba599544b897599ba86a1426f3f9c88b44a963214a7f43e425324291a324952148e1a0fa9922c95949ed0208391a52908fdff030813f9fa548a53bd3200fedd4094b352a4a68b0da20685548f6528a577a667a0f6790813687b98821caa81215ba1fc3ea047952a2e3210f42c2427aed90a32ff1064856a0874296aff9185aaa4264877f9fa85989b47e81450aff90890bfc6d4c8ff1068740a9452852c8502087bb612819de692a440e428142b75361fa86bbc4367e77a6b0304cc0d0e20685254e207990cf4fd46492ff06f7e93343c8b7f95391a0a0c3056e9cc13f418de6ecdcc64d8819bd4a4aa05131b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Clash (0x200000181800600020000000000000000000, 0x30281d7886800000000000000000000) :=
  check 9 8 15 0x12324707087bf437bbd12102838383bc779be330341dbb4100fb219ea0dfe20e0e7781de712061a550fe879de856ebb43b532152dd0a96ea0e7d20e8131837a24828a976b74e6116890ed5498c22d126f20506af0993887f9c4994182471981c9426aff91bb5053692310d769c5032543383fc35328490f2bdda838387510740ca67d0fb0521621e0a1067f135779be07251250a1d4d5f053e902858774acef33843ce70b065a28fb0d38bb5bab100899e915bb038c841a32657ea0a1fc8cbbe1607f41a2c77bb43fa6419532459da879881dd069188981d041fcd24c8264ca15334cf632837fbb6421ba7f106ff0953fc0c194ff0b082955328740a9427e573f87f9db0b4140cf0d7792a892120e2ed0e26f77b74c61fe76c2d090899a871243091de87c2ddadd398375db0942c0429b5da7198a0eff91895089779bc12e628394a15dba0fc438e2579f884cd46f2950d778897f9fe06b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Clash (0x181800600020000000000000000000, 0x2000030281d7886800000000000000000000) :=
  check 9 8 16 0x81376530743c3b61e25cdd829de25dfe103050ed94c1d0fa198c7f833bfd0d44858c15ba7314a2be0a7690586a5212a76ca50d83acc12a9997a1e1332f43e1a212852646f13243c21d2a2151240c2437a65661098f99c549126f2144d4e2449528710905133c9eb2995ac36021fc90a050f0b590a1287c360e058c3521a8a6416252d461e83a32ed10790a1a41d2a41c566a30d0db3580ad44c9014d56b097fc8c8f9de578fd0496870f59c248b032a6566af07f8491620c1cd32b325d5e77d15021165aa54458599c55e8148e52106973f50748c2c506919fc19d664b8ed83abcef868486ae6306745867768ed22dfa84a1e8312e87a1216a6333a0f237fc2c45837a1d3226410cda4b89a8de91994cf2558892cfc38a2d6a07f4c8de848fc4c8ef43d2e2b8de53045bf4ff074083794c87091a1c8645c94264fe4b91637ad4599124c84fdbab13f929163250b192a13277799c22e1e84c1e1a1214c85345a462470d4856b57045c65234869e12b234a5214c8978499dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Clash (0x181800600004000000000000000000, 0x30281d7886820000000000000000000) :=
  check 8 8 14 0x103434ff2f903839127f20e0e6ff448f6870d2184fe77833984c6970878d84960676c6cff3f823e8333a6482bfe020ce831de7d1033f87941a6502a51161fdba1952e102fd0653fd0e0e1332b071349328921e416560ba76984718db74e61025d0fe890ca12931c2d030741abc76a1212b86bfd0991820e0a769fc436370b838779035a87d76a0f0d11b76c15ba0d32520a86bb43f86731a06b50ef1fe06318414c6813ba0f094bac420b3f2f83f61a5f87840bf55e20a1da52cadfb0f0265063dc9cbe3f47ec361f0303dca61e0ce970ba8322d5f0b09ac9e1249c8499c849ec97818398f72585bbcca1232799c26616af019ddf099aa0a8105ac8e12578e30d4481da71a1ca50d076c3e522128186bf60eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Clash (0x181800600400000000000000000000, 0x30281d7886824000000000000000000) :=
  check 9 8 14 0x8b6e845932ed98c2c22c4d6168328820d5f0b59bf5210fd4191611719496621bc4d516449fe430310e458579fc81a2d122a419d5289081bbd272a4ce459fa9941c041fd160533fa06dd1fa654486721482a6419caa224995499506464879df0b132870579a6165491d3f5321fa9943994116a97ea266220c92c3caf1061434651222c7754d05bb071ba92c0e431b04b90f237693380a0640c2192181a1c0bea981a2d123f499a3a8b077cf63a99043c6e32ed0289128b9a83f994792a425c8b3381be368b42c65db21044c76670141bfc40d164388cbb5052068b2bd2e06d92a32a29fe97778809bd032068b265522060d6514c9167f037a1c7f3382fa065345aa51241c9c94c11f33ce6168b21c32a0e990768768d63247e166745885c8ca0c14ed3f5014c95443d1607d9ea1c7f87f8df392b837995128b33820e7fc8e7b1d3f532a941887a2c45abc43caf45932fd2060af85a1f1d0be20ccb1945a46083a0c15013f532550834cbbd6681 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Clash (0x181800600000000000000000000000, 0x30281d7886c24000000000000000000) :=
  check 9 10 15 0x5accc203412e9da40b74378650fe7511f338e2812160e10aed085819bc23e5f858e2816ea0c1c4ce10d2fa14b511b8e90b80a0735039ad4ce2f906ff31886841cdc718dbf499839c6d06ff083033780cf3332c747d40a240c665107828cb0b03fe16319950a06133c2c19cd214c678498d02b1419120533f984ff202ef20e09097c99c04c73542c1019998e3eef7fa256a0deb110b12331a16779850a2030916aef4490906592883c8e128558c344261e5783788587a2caf7e9010429be5f2342c9f886a16130f0612eabcc612584a03270538ca1a233332332594c0c21f250c7092990904492cc2465db3333c2dde8159a5c1078490782945620cab1438f64b89707ba1c1d090f64bc941ecc639c155e0857fcf43fca228aff11d8689fd15fe8197ccb2321a1031d0ff919968a3fc654350b070977795224b312991b26231c2c49662ef1c4a932827a8554c35092170583ac5060de710e705212808ef405fe0e280d643f9df0986a0ab54485ac1d0542c40cef84a0a17caf8584ae1efd10f7ec0d0542e5265043d06ef99901918af1de579742f9deed48d0f859cc112b59190f81880c0dfa4952977876abcef85c3483a064941561b0342403d8cf3d2fa0e070593843a530f0ed2a892bb4ca0ca7b2570f4248982abe1649d01055829347122449e8a22682657e88ec348690d8ea1440e7b2577a056699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Clash (0x81800600014000000000000000000, 0x31281d7886000000000000000000000) :=
  check 9 9 16 0x52c5c08d34ce7493082d48d39d25630914a1ccb57fc043e62e7f80cab369936b50b369bbe12ed040ad5127c9017584dbace61015aa6d6614a7fc7c1ce1eaf21da7050ff242b33e6560be18cb311a9b57c8e4e225df0d1d6418f652894be43494b05059c256a69c067a103052942154eed085c8d5e598fb0d1277ca0ad30fe3dad6560f2832bc1f279399163d9c420cbe20d4a3d852c1445bb5095981f9cc6357c2c29506539f210aed4350959bbc3d877be505425665295ed3328849a7230875a95eeb081a16467782131f86a1f232050e1026557acc40a953725071769021de792354e25e1cd5e1065d77a070d065908136698f6930940c15121373121619536136ff69c843ee422040d67f1867f2169a070552c6c3b4614386307d58a0cb53f857c8cff46811aafa198c4361f0314a14a573f9fe83040c7e8706340abcca86acd3626c32875a6d5e630fe7d8eb1956283057c34ed30ace16162ff2461624dc8dfef94045884d843a6d4a612c63610f1b0c321405021631b485ff0569c1c1cc7fa247b989f240d1a22483a050107344a6d5e4941070b39a1a0d34290645904cb3121b0110b98bb4416122a30d328610be42cc30941a056608781cc481404809f640a0c21cca26c21ccb313086140b4d4afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Clash (0x81800600010100000000000000000, 0x31281d7886004000000000000000000) :=
  check 8 8 17 0xfb424020d16a54d8fe698e741829cb1b01cb1b43a6c3954ad390bfc77843bfd031f620e0e5ac840c29b34cca3bd6b09728b30a78d9fc41eba29dca36a6c21d0659b4e0a81096a95f2043d565e65043984caa57ecc418c533ae5e1d6396472f398eb27ae5057bad370504d9954a72bf50740821d6a1ac874dd4425e3eef022d6b218593669c1dff01083a1c7a7e8fa2cc85c85010ca6b42881a9c2060eb3828970de8290e9b3ecef2061fdde2060a48d032050f1b02cd0e7185c1d6b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Clash (0x81800600010004000000000000000, 0x31281d7886004100000000000000000) :=
  check 8 11 14 0x41d0b57bec39481908579e5220733ca45630947429ce22cc104ca8dc84792441a6b332ac616162b32370b83bb424eeb20834e7e838c63610b75966af106734890724e85a52b358875acc4256657c2c2cce636a6d03050b397a0e9c879928650b32a875966554d84babe17052a50248c24f2b2f92eb32a5223ec850ca9385142a6c96883c14414ed2e903255790b0b09b20ca732aa6422472d076c2e8a04f41c1ceb549941db0b8390b26d67050eb3f91f0b332a1e1620e65549de8558c34318e591872c8c37bace61dea72bca90eb4dc151d4087294aa923aef7f82a50b2386837acd2306f57994a509709b2bcd6439b4ca216672be0a8109b8284dacd0b0d92841a960f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Clash (0x81800600010000000000000000000, 0x31281d7886004104000000000000000) :=
  check 9 8 16 0xb3040e62b34399459837cbc48e0636ac652f90539ce5a58890841bbdf67ec5d0f087c2e420bf310fd8ba174543acc26c7ca0cc23cac4caed2d442cfd41cb54387da9e5e1d6fb41cf99082ccca36a1cb51e47c8ca3ca0d62e505f8383197cff3bc08585c950720ea9339042163683c25623ac45881579de6b0e61848f9fe7799d06b121d360835490a77cc410efd9898475921549de7ea054e48c75882abd1f85885984814d9df250242eb929861707030a1e6240bf5661e43cacc4392353840bf527598f32f23a1fa30acd0e06159a1c8358883846c1d628321caf04f90873438f2a712797830a1dfab3a299425b2b378b32c453857cad07598f6792281f26141ac41cd0e908f2a70989850e2e817e4e579df313c83b4c28758a3ab332c940fe37ac6467591640c19e4aeb4390742cef59ad4e30d107528495059ea056606f43a942bd2220c6f52c144960a05999cde615ac3448d4a34e0aff4d83be4a7e952a514a14a8b37923578831d6af41e0a1b420e6e7fa950e9b0e5909337fa1a395f2988870469adff1d436460eb0ef81a466b40906206611b50e9b92843662877ea9cca2d5070653950246a9c1cd6a9b0a77283fa9cb326e4a8383fa6d075ac840e72f2a85989b2ce1a459284dcb445caaa72cdca030c8d2f86869c1dfe9b5aa1ce301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Clash (0x40081800600000000000000000000000, 0x31281d7886010000000000000000000) :=
  check 9 9 17 0x8b202972942ce1a809014ba9c8d8d37f94e5985494e818082cd2eaf2a4a786a2413745b4d4a4b8379c415cced32153640519538489c48940425e972b040a254a20f2b4d8854bb4d666b1121a6650809863f2f083c34ca854090d0de810618683298502854d9220b340c04404196026f33a24855280e26d319069b09b3781cd1b2f0dea533a25520838da248d21a203031ccca8513605f459950a20d522326d468ff1313e4b39699440dfe8db95127153a1c1079ca044084099d5e0ca11f41b4d0267214915294e898cc148d9028288920505418890839fc3fa1e367f9843fa05a60ef488ca40c6cf60ca8b2367b1121f66597a361f72f46d0a0e32b3d9cc3d8434e30f3fd1642844bfc0f67132bbe37035388910d44c0420f096987d96d0541a04195160ca5f053cd49689399a671578911c408b52d04c2052912871d4ce61216057cd5174f4cca73b65271989940ce873287b21da621e85cc43dcac29e62652e88ba02859842254e21731329c44590e919a91742c77a16879c443a45da7324a21e871ec438878ba4a716995915424a53d2ce242913314044ace6912e89299c0ae6122caf329c5012250910a3da466b0d044c2cce57857c15da4b86510d32869c252e4199cc20c26553a056695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Clash (0x800081800600000000000000000000000, 0x431281d7886010000000000000000000) :=
  check 9 9 16 0x20631863338495f26169903032be64a2045f5ab4ced3f88bbe55e458ed069be4ca25e48e1ed386902872bd66950d30fe03297d0220dfefb31c85161035a9a68b20d0e58aa41fd6a08b599a6815780ee8d5a9f2d318d030194eb0d2055eb34a83ee4283087bb48b32acc7f10386a0210f59a55da116d37fad50e3fcaf095309020ff0341c9420d5e7fbec3f83fc8e1a7284b6470d7fad48690d87886a0d233f92b7fbb5629b04aa051a08190c2c3388f99c9186902d35980d38498d068103b60b0d235253ea0291578dd2541f632d31fc11c41c2c9e8795e2d481b7481a54fe1fc3e8834492b0569c6d4a7b038a6e3248dba10931ac44163eb334d2a2044d94a7721c37525465da9082a4c61632569cfd0f0f12243837606874d814dba69a6c832254a0d35a906b14a9fe3613141966b110f989223e5095896a40b4c18c425a6955893910947c7ed346566972061fda61f40ed1f99476ad50e7108498d2e34c0ce61328ed5a9c48143a55669b0d345871090c8dba69a6d0e4189158aa61a116a929422d524ba2418d0e9b2542c67e91a1607d529533f42c54a2cae31a0c1014d8feb51f67e848c608799aa4a51cb0b45b4dfe85 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Clash (0x81800600000000000000000000000, 0x8431281d7886010000000000000000000) :=
  check 8 9 13 0x24a0893a99c7f07f91b74d61cc0e2ed31b752a103414db2543495086bb50391b750e9b076b7516086ad53671018e46b54db750e0a215d228358aa41a7051a67f3bcc2708379fe779044950ee18c87f0b54dbbc83448a91034da1c7f0a616b034d8ee26c914195c816ea942326f7d93110f197f844d343fc150d3b4ff2989b1fc1bc409fc9b6ec14fb2624a8879166d8cbfc1ed12102dd1ed2aef39861044946327907344937210de07f32cfc3f936dd90c15061061028d358dd06d4dc950e4a9fc13654cf5124a88910315243058cbfc11d448893d8d6419e4959ebbe06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Clash (0x81800424000000000000000000000, 0x30281d7a82000000000000000000000) :=
  check 9 8 17 0x19c84bad629543a14af103528fd103379453240c2be1669c2481847cf2a52f90337bf4c210e33a649538a2c0defd122e199849e26f93f55e8581e5fa76a64769fa588f2916987ea540ed91a72993dabc0f679209c21da671077e91f339bcc22068715e1a70743d0337985361039e83a4957e9bced30cc47c8617e87e985da714ca2c4c8f2074c8e1625536699d42069b34d166f30884b4c216ef9198c7c8396470b77820f093a9246d4da1c775887d1093f4ea610819bc9543ac5c29732ca41c4614a80de6758a1c1ace93390e9b0839bcb612a55216793b5097587b07930a544edde819dab169a7d0a1a61a66f3c913310be43a1e43c8fb4cde7120640cc244b844389506b69a067137a6c37894c0dfa85a65160329ed324482b9e4894a869c1c12a8b32bb4c33107e9bcf648d364493e1073ca7c3f4de8b4a9c44487ea2d2ae1578145161d49510720e851d49530c94254d675c24f24c92f132fd0d3978f32521225f096993285c4c26c41d0a6f308d29532cc424b133a8379952a12d929f495348ef44b840d637c24ed1de993289b084a6c926f3a8424ea5f1ac4c8d33bd0b92994f23b834bbd031a7070d3359d709077c3d0732a32ed42ac52e0793bbac8b0f63bda6459d73507924ad33d8794597457843c951575830c25a64abb5230d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Clash (0x200181800420000000000000000000000, 0x30281d7a86000000000000000000000) :=
  check 9 8 17 0x2c419cc2870673590b43a643f53277936099859364329c12e17094f824a9985bbc16229c26169f29e6e73042d4a3799d0e20a874c87b5393681085a7e561de3499d3641841bbc1edde9f0814066a9b84893d15254850910977ac53222426646ef3f51953c347783dc24610ce874a94eb91250aea7264a50954adfa0a281102a58c97c9b9f88bbf440a9499090c34ce9b3786f0fd37a648586f4d91953a042054f0d2961e8b06b4c97216d021326b3386b3c90510329458206530f095264e65ca7e1626653d0c0f32386909339ac1299994e4a435320cf1984c2dde0c26721b0922c339bd36970954d8484e2794f885c25de42c85a2c5394305385c253e459ce6e22c4d88b38c95059482469927cf61166f48d364ae172110a254e2247594c89190477c25130186ad4458939a4ca5c8959730f27e16404b177848516429c420e823894e8112b37a12b18c88b07b2b9bc974d8692324dc2485a328b129358a2954f60cb23163254a5de13f2785a642251977a9c27e421c484a2602b5868991064c9bca707b2f80f72b2fc9d3207133c9cde53a044f91942d0619d02b18282333b267290ab17259bca0a4b0128a8287b26caa1ec9b52833887c2e0a4b4592b2253253a05fa9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Clash (0x181800420000000000000000000000, 0x2030281d7a86000000000000000000000) :=
  check 9 9 18 0x41a5442e123da7c3bcc63d8b14fa642267b979de07b919bd36212851367b4fad43d826cdf239783dc2d234f8869372377a7442d2a4c94e4d81127b2469b3392b5b02a9ee46a78681ee4e7ea16955c90542c13d4dc06463994f0d5a8406667720c7b1122331308980a14f6a704351242c0536998295fa4b10a9b1ee560e285404b120440a0c429ec215da9b8599c044c8cf6a74cd2ba593640426e821ed328109c9c4b93b8b1112b520cce286673dbb616734ec3c20f190defd42e6610799a7429486fd26c25299295020895ac040e285424ceed2053b0b29e1e8b0939fb0533a662041bd3687a54b983893c242c4d627449e1a6b80bbd2b0677785b13a3790e678784750b0141c6fa3816b012c61aef35a6e4608993cbc83cac9a8216132f52cd6ef89813a851e4298b98493276bf6969f09b9284acd4123339852a5a932733b44968a8e945494f20e663089338a64b84a042161276ae49d99bbc2029d2e64a1368e9732520a20b43929415cc249d26482a2d0209d3391984d4c40ae5db0f85a5c0b993d062e2942e4e2133379327340c5dfa4cc25d024a972fd8382572746683053bc20441d066f4e820512734a916710811de894ad073591699112112ef1de4965644c9d32528404819397255035d2e0a77a0e5c9c53a7b899194843b5060c2ed408fc4091208a65225074312945dfa90c1c116694a93a26b172d53e409c4424be838329e47ea2cba20e8b7694a0449ace6328fc43c7e9b41c8b40a6426d120e68903198506ed4a93a4c80c66141a54254f2990213337792cca4252a19532974094a6713a1853211707388614d82049da3a6e122e61e224a52744dad47e86d4260a1554a99939ee16af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Clash (0x40081a00420000000000000000000000, 0x31281d7a86000000000000000000000) :=
  check 9 8 17 0x4e93248c94378894b87b4fc3410a6f4e91d42d2eb90a50ef2ba3e9d3d92e4942bc650d09d9289786a331f4582e54a09e399bd3a4c9ec97089529328b3c9360894e93241d1622d366f132970853781bea71945ccc338672960e5ca2f2b35cbc2052e09b32a64852449f38852c5d1544907070c5d1d3ca94915c86f3bc3da7c2649b2b82033f92bbc6f35c0c45e1a5cc1c045ce23d299cc894fc2e9622c41e4a99020ee1929ed7232916a50714094a21a85879de9b97a1c388529e494985c20cf0b40c3893225e83a2c384ce87264c276ca6624ac21e9695c5c76826cdf2f06f259ee963b6571f07b19e6243caf47cca959130b398859cc47cde849323d20e3d9e44d62e8ac05021bc3d8948657099c7b41cdf1f42c214c247c8f9c50b06f388f6797089b48c941166f1014292287a581ed07459bc19d16214f73b4ac9f8f88727e17170989ae0e1298f92cf7098684fbb40aa8b279bc1bce2709020ed8fa0e8bd2c92c0c967b25c0de7186a02854e821a9737847d2e4b30cec86a128b9ac24a1ad0f3130a1240841a0e610d681404de850e13c8818484949f1f10b3b379ed72951221da718f8714e833c2c4cc1c1127b26ce64bc7d0213673039bb5224a91d2453a71928818834b936650813b5364f881c5c40cd68b11748bb53a718c88513510aa52be2e8125c42d2e0a67b8b9022328184a457305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Clash (0x40081800420000000000000000000000, 0x31283d7a86000000000000000000000) :=
  check 9 8 17 0xb9116a525c1db1f4b8e5135868735cc5d5e173294342e5027924a13a7b5ca1aa787cbc19e1a0ce9722aaf8381ed027699c19d2e45ccc86a9d1f8787b0f61ee1e7307b87a2c67115869721ce1e99a4eaf8ba5445d5e0a78aabd024b88b488949da910879cc9d489c64a0714594f3f06f2be2f278c8af0a75788f94e4b4ba040d725299291029776a45730503bc9ce6224b94b84bc35025282061e8b11608129c95095ca02224ed4ca5d0e02e4ca7b0ca8719e1e4f9cc06132ca61e8b05ca1c86a049f42a5d2a57825d024253a4a6570f09b8484dc3d27488af0e64ea44e32509d8793e2052e1da849ed5eb982c2c06f4ca2c72a74919281131598cec98923298689d10aa71229f25d72032a644f936852464a712249d81bd163ccee4a196530d092ced2e5294eb90a526616538b94889127ce61e4308815393665092a64f20c32532c350145830c343964ab920244a652f4b43820e6198a026f2740c34592a0445a9494ae445d3a1de61264ce45c8b843a146f32886c9d174499c21e671e4c24c84ed3d0f37c1e762e4779bc9929cf61298aa2f3f0f70f10d4969e6f4583853a6f26435a2d37590c20f25b4e94e20e871bd161168722e45c2c6f29d0a1164f4c88b13a21d168b92cb93dd2d2a20426d2213a4d89d8ed444da44e213e4894ca75cc941169d26c22cca5ca967e4f83891d4ea6f4f3782e5033f27ce553c660b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Clash (0x800081800420010000000000000000000, 0x431281d7a86000000000000000000000) :=
  check 8 7 14 0x15e7b1ca13b013b840502b54393e57bac13f214cc634b89d07721e961de430d404e50979684b9dd3a9f758919da6b101434409c696729ec1137691cc23da2c435011ca5d5f0b012b2b86c7e1e10e6521a9127c6f06f44894bb4a54390ab57580df2b8fc3d1621a206170503b61a40c2d2a6157a6c40df21f3254152a27a12f2180c1502091829dcaf03d945f2e540c21f41829f28904b84f3d9d645c7c75c3cee09e7b57872a26829a425cd6af37c053ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Clash (0x800081800420000000000000000000000, 0x431281d7a86010000000000000000000) :=
  check 9 8 18 0x1d66708135a16d35a8385f261206095bae3e6f21da60eb8f93e170d45a54087309963e414818195a66140e1a9520681378eb1032ba5421eed33887bb50e06b45c0c6712381a0ad337c356a489151235a8458df15409ac1bc1bdd661869022050b8aa555e9b2e426d6a12a35a6ce108375c2d5e819051ca42e0aaf40d729f09f758409dc9f5a83acd69b0b1136892547ad33790b34d162d46f26c44d064d8895aabc40844a6c4f37906d308788f92da66f27a2e722d43861a4d901276405a68cc945a90f69a3270c349611725465ca6f81a741372b8789f0879bd214e9224fc644a52a5283e63a9d22ca53793ee10de9b818274e52e6271926c396262732b4d886a034b709ac5c876a449d89876c34225da202895aa7412313288f2b9a5c2d5e41430ae48fa1642d0e2048f86592a1eb523e8b2e4de9508b8c892c0c6f5ca9440881c356a04492240c36966b57a6c4163e1128fa2c9e04f44ad55e81815e494492a92d2c0955c913139e824a957c9ad1f9193c0e26ba7c0cde9d699ec438414ed1da5c34d0e718c84dbac4264a9734c718085aa1c3ae16971bc4060ad34a81173975c2c22c216873090958c94ca3eb4c8187d85a7c910652d50e19c3e885994b538a1c9f92a6c1126722ceb8f8d64f89f8584265e3acf91f2b11c481379ad1f69a561a043cb137c0c979d81da7137ccc1be2690c0d171908ca5dda45c2c40d2a758951c5da45a6c8081a6023893d1620471404b106b254e2589542c52a448e2808891c5ca69294ded34e810f03266979dc649289d09d92a5dd70b0f61ecde42d0e2c420a712c4ee3d9bd3a0c2e552882cac37a3e216979864aeb4bb4d7285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Clash (0x4000000081800420000000000000000000000, 0x8431281d7a86000000000000000000000) :=
  check 9 9 17 0x2bcd63dc4c13f059590d204eeeb082abd033d82761f0512b829cb03405d627c2bcf67599420c67759de4e7112e0916ea5d3e394769c43950e40d6240d0f82b769e12f2709094c6776bac12e63408e2af24e3b5d627529878204e3053b55f4f3282768e40a5c4ec3c25e4e25d3e87c0413f334b89d87bb4103093b450e8e52c8450ddb138f81c4e7434fa1eeb3b848d3f0d13e578a587c142753e2761e45bb6570b0af80832a5e1a12f4b8e6658983750b0d424102792761a849960611353c3c80a1a21a6518c7189abc06535a161a4ec0cf603950e73109409da97a5b741030386843a5d0f76884c0cb50769850e976e99616ef10542cee9583b4fa83109979de872bc21cc228a3696a872bce32932880a0a0e54394caf10e6510585a3e459dcba08735be5019182272d85b9465415da71058a431f2bdda3ae120798ba26eb1ec0a25d3b55e6b0d6b17c81f25d3b4d6af2569f9b9f42c46b95835962f94150932a54e61227711608b349bcca4f81cdd63f091829ecee714eb4c42cc281881b4c0951f984ce852068b116af10336837a2caf06f425169530ca4b132869c250b27d03216ed0ca2b8de1bcc2952c4e610e8510a730de8b0e642c6b828849852aaf4081cd62359443bcca1950e19d2a8524610a9539847d0e6f75ad48f88f99cde8b216204ed48cd6204458e6309bcb54aabe1a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Clash (0x81800420000000000000000000000, 0x40008431281d7a86000000000000000000000) :=
  check 7 10 13 0x2055e7b09d80a1e82844c050543ce6eb08ea760286886a5e264341ce1b0109d15caa0de550de891955f133d84a60b1305aa74ef0175c9c117058785ac3c1bce626e80c250d35abe46037c7e129537443dbb0511d9bc05d69b06f4d8890b596c342761286c4d2eef04c5dab5052cc5daf939444d0305448ef0ca082732156aed02133145995daf90769c4b139819e3e6f21caf40c152ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Clash (0x81a00410020000000000000000000, 0x30281d7aa2000000000000000000000) :=
  check 7 7 13 0x1bc86abc19606195053083a9855e3687f4ec941ff154a89cc15159284e6a7054a487c8c47c1de3f214c696ff86ad4105369fc41e0ab50ca2127cc8ce67d928121839fdfe3508dcc6128387382bad2a9908cc35de819fe10d4ac0c7183881c5422b1941dfe27dde32c24da0434c31b41c7709759070ff9ba4a7795d221df090ef3f9222470325eef8489576c3421a7523e1d65e83a54e584bfd2ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Clash (0x81a00400024000000000000000000, 0x30281d7ab2000000000000000000000) :=
  check 8 8 16 0x44904308e68309f758f6b503f83acff0d274df4b4564a1ff1507e57a34871fc2627f868ca44881c35014e9bd6a1027f0711bd3a4fc48ce3033fad4f60fe91c6c43bfd0b071033fdf211b84c34733d8414c31b08b989c2ff1027b5293a0ea468de6757bf420cc21238d984ed1bcff3f810790984deff06b4088290f4110790bfc47c5760f2182a04c27f5287fc8492c04379017fc141ce1282842662893ae36ed5a8449ac6f20421281309fc959de25f0943cfd7c9cd5e99013efd52d04c203fa9497988e207f5292f2570bf412e611ee622069770c24ca1ac48e5a4687f32841d1f7ea5dc2611d6712461a3841840cafd309fe62a5244424c208b86985c248a5dfead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Clash (0x81a00400020000000000000000000, 0x30281d7ab2004000000000000000000) :=
  check 9 9 16 0x12380a642947b30902294504ed26f093fdde894785aa25331b09d409322664a13ab580c1c1bc659291a213033fd32ad0ff4795e3f419d5f0d1f499075a2e122448b25dfa22c917fab49a09157c34839f42be1220e654348f7eab64a0aefd08b33bfc22af9102fd95abcb538827636ff09d44bf409919e631b44806f98a26368f86ad5df2f08da964a8095e2744053ab53fc81388a508129657071fe2d6071b47892c1d0940d01123809dab54cc840fe6f3e87fa45fa1158d94b1914a16a7f2be7e3bc1cf6236912741ece237ad49715e57081579194954a7f478a5047ad4e22bdda52c9443d1f014c82251e4ed048106f478894053283ad42951e0e32543438a1ab5246367fa7c0ff41c651243414a8f37c94ff1ff015a892c6d5e57106236fd09f42a0c4f9c6320af4e92b47c1c4783dcfceb5781f4e61c50aeb2953f1b92823a995ac1e03470814184599d129286f454434d28511280a656a1120e32742c6d3f1f2083ec9441c3ad0a23f4b839c61a0de7d090a7307379c4a59288fa0f2580ad42d4998d8869c437c9656af35c140479664a431c50a099448fa38c6c0e31b42844c6d32ff3f8070a163661929f4102ef7ea0e3b53a895281bd1e07142c6444c35da4cc6c479fe08fa09f43fe02992bc1d52020b4130c94fa20b25434eb3881fe438a8f67106d988869c5de8947c6c82876cc51223e02990f610d309c3253e91243c449bc8f03b90e1aff38813321036d2ce242c767e91bfc9d80c1d6a87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Clash (0x200181800440020000000000000000000, 0x30283d7aa2000000000000000000000) :=
  check 9 7 15 0x9f02254f3b8d9bc7f9239fa0e8710d778415fe92c6cde4f9c421dfe2428710e1133584a1aef08724a7e3685044a764295a4a849312950713b90a12dd49636294988e258c6c40513092764e8f1218486f3d808984bbd013acd6623bc928e24a895406129f051d0a9f1bcff8d8f6a791891a9c2426d9a842e832577c6cff08da4f4137a16265ff096e9cc4053a8d83d9b46f0de992964a08953cf42648986c0405725c6e4a71123435259f9351de653fe3661438194f68913a929c42a889374c2994a8778ef38c6c1c61a99092ca4a64e82467d38933258d9b44ac1c1df234d6362467fcfe1add589fc26b018690d7f890bfc3750193891c061a7fa2449d1eb184877a028f4ea5c07f43d0e4fcec730d63fcac1ba9f9a94a375fe53ab8a58384954a3a95c6f10b9283751238cd4225ba92a94ff90cec92cad1e0a529a6a859327f0893766a528de4a60e8f038a3e6223d4a83a7c23c719882266a4ccc61282bfe368b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Clash (0x200181800400020000000000000000000, 0x30283d7ae2000000000000000000000) :=
  check 9 8 18 0x46e4a8f07d479fe242ff4c99c1ba6184ab43083fdba839a612478145324310b9a89ac2e461ff0b6ec24e69f28613f91bbc9abfe3646c48502dd028a4b1b1ed3e87c8ce6a720a3fd321ba4cc6c4cc94265ba814054a56884c8c2953e264df1b14a40cfcff5383750a5b07b1bcda0c2dd4ca9c3fd1219502a52b50e073a0c6c374e7091baad0996e8f6a71320ca7b409fea54a8514eb254241cc399d465298e28324a990419d6121946f040d5e3232c6e4a29c83829b5070ea9a90f4651b82a1a21a48e369f9f4811d64add589fc1fe41502a53e881037a54ceb19287fa14890831f8f73f5392509fcd502869ff230ef93a4692821b277799cea4aac41baff9888cbfc254cf0d58ab6129712546d0b4285141d1b44883374e6044c2d0b351baff1125b1bd1e25c30b755a0734f87f40d5c13f249b53e0879f91335375ff1b53885c94113196e90b4864b3b4ac01069edd29cd31948662ff1250a247a7cd244c6c1950e10e7f8d8de8389cc944ee428da4add47a054a8b1258089740823c83252028920516048c6f8499e4a6d41d6212552c044ba0411a5b449c41fcaa7b53a741d52e839012430d515ba10f7ecc49388599e470d4853242c9ac04338379fe4795c11e812bc2e328093513e47c2e42dd4583793e830999388b8c813e8b41a263613a6509f8da2d012654afd07f40a361022254b3d4788902ba0448cceb1a29f44f88d95d0b478fe8b8c89ac9e02dda083fe6a3fc4d5023eb763280a1a5507fa7ca23fd1b3691b2369f39a154ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Clash (0x200081800410020000000000000000000, 0x31283d7aa2000000000000000000000) :=
  check 8 8 16 0x1bc22add3eaa4b511b276b21ba6f40a4628e91c35155a9fc5a87f21aef3e81fe1ab538833a443a9f451d52fb07f8a81f4b65786ad5ba084ad491ac9027d122f92741024e904ca9703295ca607d2d8673795d224b81fceb1b5ab764a4a43f9c4488653f837902654b96b2507f25cb5908e546e4add83a3c07f5ac36463ec3fc15ba03fad5530d3760e0733ea44414fa4a9fc6e8f9434fe5a9df2392a644348f2d89a9fe690fa873293241c46e32329b448e3629dfedd3783fa3c6718c6f488f91c30939403599d0e65928378fe9583c3441cde3fa3c23309a1bfd2ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Clash (0x200081800400024000000000000000000, 0x31283d7ab2000000000000000000000) :=
  check 7 8 14 0xb513e414fe202eb5ac248b19c489020f6a71069f448ff1843fa04425fe3fad5ba48c810814296b0d41416b3d82a247786f3f9095ab753252c6c40502129389c24c9bd6a1fd3f070fe1ece67f8404e242a24970fb3992e7b538194ce4ccc5250225326598a028b0ce9752bf427cc2539fe0a532d04e114b070329ee4a710dd30a64fe0971b18c8d9c42950e1c4fd37a65161d70919c42870c360e614b922ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Clash (0x200081800400020000000000000000000, 0x31283d7ab2004000000000000000000) :=
  check 9 9 17 0x5394b0f27c7c85a9f54a8f1197f820c8653a2c539cc44a653e1374590a3890d5aa2423337448b592a951f1b1f220438a9c8f8cbf405b4ec054a26e8b4086120484c05321baa70f6528a7295de7f9842754e81022d126ed044e916fb52845682515aa3c4085aa242154edd84a6e113312061a998d8405c26f13a24b1b0b53da74fe0de5b1c280a751ea523610144a2d1e4ca7e0e11e7f94414a5145a644f837c24ca869fe61116538d24bb855a14a5a9fc9f04e9c56a04c9b49d2d4cb01102dd52a3c4c8a73d94a6e8868714494ab5052a256add4787110d91a653e465ff1b0e1378f91238cb7501528529fc992368f4fc1e42102529fc9f037a453e528375229f08b6ea94a233a3c16a52902295327f9f9fe1032524ab508b4494a9f3fd1f1b122112389463253bf60a6b0812d865040a9dba529fc1bd4a8b07f9191637ad5321c27d03895e7e7fad41215a9c64a11a71204a98c9b4194fe7b0612da9452923408e216a611c454a04a5778ef0b598c25fedd08aaa49d42448512b59b9fe0a51be82a933a3c435523fc9f45844a946d2a411281538a5414dedd0dd2b9feb53fa66361fc1ba99a091e813ec6f0993f880b8646b511a1fe4647a7c16d1e27c2da3cd6264465ba2064a4cc6c404f69d3fa960e4551b06f479fea925c2054f2502a54e898a90a224cb0d11a4dc4554e52cee4a8ec04378a5194fe4b86f92854a247b25e1a26b0d081538459949d5292f2514f1d80d2c2054e29c53a0633057e86e8ca8514a9906d2694e6eaa41fcca379c429cff3f8da378ff4b836a2ce220e3696c9754b855a87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Clash (0x281800400020000000000000000000, 0x2030283d7aa2000000000000000000000) :=
  check 9 8 16 0x3754a4fc842553efb23e3f891c3448d4edd4382d49f209027320d2b091ba20cfe2833d24221d4a5ac9453c361e29c22ce6ed2953f0507f1daaf43dba808971527f4fd0e15e3fb756222c40abc21ab17daa43b53e85076c155e5893f4331885abc9d27c57840abc4f95efb1ba98bb562439c44aa1442d5e4e93e3ed0520aed3889542d0d070705a85ac7ddb090b539c152a43c0e6b5919f7096e82d63e82a3a2131d91cde0221e6f0ed85abc9f0fe1bd3e1bd6a7307f5395e102af1fe6e42e52214b54384fa0caf2d52b4302161ab51fd0e061419fc650caaf2121cd0d80ad52b23928671fcaf0a9328578df4704fa2e56ed8681860a4aabd0263162548a94084f9fc8522c58aa61a8383890c1c163478589f2bdf70d1258392185885c842bcca2bd6a9512a5aac61aed0dd92898bb50d4a8dd13e5aa544aa1ab13983ea1cdd1065aa550b090439c67228e4addb396e821d6b253748b24a6e8ed588d6af09f09f86ad6a72713e85318a510d9ca4b0f27d063744356206fa9cad4f0f041c35da9f39c1636990e246d6205793f098da1a4ba548688a90a4fc6c4bc36133515e10e58c3c4aabc5799636254b186bb4c606142c247d832a16131b032cc50a4b83f95e650c2974a922087cc50a54a1c27caf31a54424feb18dc3646ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Clash (0x20081800400020000000000000000000, 0x2032283d7aa2000000000000000000000) :=
  check 8 8 17 0x2c4928768374ef0d91cbd6a5493e990954fbf421c2550a09542a2aff3b56a631de832b88507742bfc2d50aef3595212f76ad4ff27c3b81dc33bbc7e4fad4a74cc8c27cff8ac141dc6ebfc0e29935bbc9f5a8990dd7f93e8553a540a29f1bca7918254df0d415ba51c6b47ac4e71b054a641ae43077f89f06ea1c8f7f93e852a44f82254e6e95c374ae9909935a3c6f27ea67306f27e0a838da2c5a8379ba7349d6214320dff3f838a508f29e5f4320dfa2c429cef0d643bfe7e631de0ef9fcbd07868a77fc8d5a970575888d9ec21b1b93a640a72552f0d27cd6ad9186b0b192bb4243538688b8485387cc85db532052392837612951da27e466b4141df532ba463da9e36991024560a0de204e253a163b5314ca252afd39816307388f70b29d06af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Clash (0x81800400020020000000000000000, 0x2232283d7aa2000000000000000000000) :=
  check 8 7 17 0x43c3d9320991ce367f4f95e9512a1db1b1ba734f846cce3dc1d5f050434fa7f275da4955e07f984a98d9fc6513e0eeed3fc9f6e9cd32b1025d531f1f86e9cd3e1da6710d7694a2643b60e6ea46b1294ee2a5167f21214a8b07f52c853576bfc4e4fe0572099d4a23b412769cbb552ef0a9153075894a3fd162128510aed1c4ff1fe09294662852a4db2339a7e361238ebbcfd3fc4650aed20a12f0546525768ed48ddeb11217f87f4c88d9fd1604c9fd531b275dea58783bdda3199c46dde4f9ed5ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Clash (0x2000000081800400020000000000000000000, 0x2232283d7aa2000020000000000000000) :=
  check 8 9 14 0x2326ebb43fd2e57c1c5a8424ed98a42ff099869da3b5feef3f8374ef8da143b4ef8d95a7f4861e0ed549df4b4ba1c5289f033cc61a112b52bcdd76a663625c1fe37090ce3f92eed264af56890abc86c6e0e9504fbb6360a977c35090c61fe4fc6ce62370d4949511b86b74fe12a7357bb53243c3b5fe1b4dd7793f1b0ed868ed7fa5c9156ac4275fe1fc4abfd01849de2129f93812ab539bb412b358481ba6d98cd56a4c44d5bb1909998c85daff098ad53e52c0e725a5cc4a5bfcfe33bbe362522c6365a93aef424132ef8da124ec741258dcc5de4251d7fb744e825c2d52a67a9cae4212b4184bb61ee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Clash (0x81800400020000000000000000000, 0x20002232283d7aa2000020000000000000000) :=
  check 9 9 17 0x8d11e7fad43fd079c9d23b5051da7fba56a0e2ff0b583ac53e7f0ff989056e83fba6570f0e93f843d4e1e970ff74841d0aad1d2a90ff3b5d2212ff414548854abb512b58d8950dd5aa1c3fdd282a3c74874a160e549129f047ba56a3fc54a3dbb0f4582d5d33505aba5052c5da8f085408e97f876ac422cd284ba51f0f4b83b51e8dba4b1092c6cc254845a3c30952994089287d589d3392a5db070b13a9029757876a25070b582890aa48576a3c4d5da4256aff076ab4242dd76aa63620a23cdd76c6c548dd5abfccf0f1022d5fe9708dba4b19888f0953a502990958dbb60e23c814babe866312776848a5e0a374375224ebb5620b128bb4814c81331f989baed03b9de575a8ed13176a24425dadd4ca546e8495dadd4cac42be2a4cc163609757a55fa0939c56aed23477811f0f5a9c45aa55da809fe89101084a153e5496b1b22c4056a45abe6a1630908984ad47ec3dfe0339c51e1168926444bbc958dad4b11273bd254c92aaf76cc43a90908182c9476a55622028f203353bc90bfd0f04aac461a4bb56a2d411a8f5a917351ec92a0423c7b1d92a77bb55e970b593886bbe361630f3bd0206d9ac6c144ee16d3e3fc9c2c6570f7684ae870f16a133092134398a531b7fb75d273 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Clash (0x81a00408000000000000000000000, 0x30281d7aa2020000000000000000000) :=
  check 9 9 17 0x1bc1ca6b8ba74b50818a8de2042765a449258a8c26f35a5408d9be4b054888dce53a83085a052182886984101969862612531a2e61828f2b94891a1948109093e1a7d09793dca06f249f60a085c14867d92ae52e44c85ae46b20c1c49e1064f5c912072c8d126b1fe2e6f14ab54e9ec2949d3d92e0e69d0f6975c82764a7103da762e456368912e07b2e94c6f2169748ae60a42c3786f40c543b4d67310b849da970224ff0d379c52afd112414415725d29709489525288588acccc70707b4b82d8f7077c9de1ec632a5225d0958a85498c4cd058596c10d2e7b83a042d844c1d259090740a56495f277a94fa19444cb2a5216952627907c98cfa4aa444951987bf420aa532882a94913e92a0294d6579b909899023d93c4262652bbd131b76838bbc112a582a12435df1b4044ae0a14b0535844a94f7075aa3c1ae0e0c635cadf210731c2c6b80849e1227c489ee0b1b1f209ea5244f68f0b176a0a0779aca74b04fc5c792e8de82cadf27308147c04fa3b4202738b8fd778b519481072c4dda732b84f379ac7790711f011ad3a42489c14fd8d9ed12081839fc8f3e4212818d8a5479ac2c46b9587ea366b449cd2a991178697212a4b9e4890e54b93213231a541ed729727e626105d3084bb95255c92a9184846cc27f13e7b127394c71308f44844a3c9f3c8950654a93244cc4c209747b944ba5523097681fd3e3d9c4224b6247133da4426a8aa26364b8e525d2309779151ac7691b35a3c9722e1c62a41d0b4ba55faad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Clash (0x81a00400080000000000000000000, 0x30281d7aaa020000000000000000000) :=
  check 9 8 18 0x23eeb0eb3fa16212eb42cf28283b61723589f48b87f75a163da541dce29d04a9ed2b93813af9294de2184164e9e93a413d9175b8184acd4484952e85aa552198c051510a1f64248bb50508b3ea96168f1319e80da7358c54eb38838c1439ac43ae0a2c56a4dd3d849db0d01dce67918682489c220c4260645c9bc0d098a9cd63253e813a5b1edde41cf47687690507054489d058cf612eb4ac3b5092d8de1ff153b66641a252a13a076ac64605195c15d6733ec943f84c616ed1092164b0575a5425482a14924ea25323b42561216a7d256067784ac2421c0d0b989ec0859ccf27d2892a1d4e21198496a4ac0dc3150a93ea94769270ef379ff0909143a0a9088538bb4b63b44260a779da91264769329d3da251f1b095a2d123b8244a676a3c7f881a762e1da8f22b0d8d83ca3d0d27696894383b67f193e411e911c69241a260a2748f11e414b6f92949708ac2cbe3f92e7301fe2f4395a1647a3625c9112e9d3d9dc4061225a7b0838d9bced4ea252afd098bb61642d1e38842cf70d2168f4588f1120de7b22d1f032630d116ff9e8212eb3b852bf4ff1b23c10b4bc961a04124a26364798c3c8769c4fe40d1e7b4a81e607150da75c240519294c45ca31b3ac8aa3681a127598d0a1de81c952f0d3fd62ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Clash (0x81a00400000000000000000000000, 0x30281d7aaa0a0000000000000000000) :=
  check 9 10 18 0x459f4a21db0b11703908ed4880d651a0c1572a500f6f990a94fa44a6413c7792870a3c1ed3223c0f70b47a06327d020643054551e9507d85889890984813ea7e03093a3ba5c864b0540ce13dae54a42c3491242cc62250137a2c0f989a3a6580a655210d85881c942070d319bc75c252a41484a1aeb21292a0d728558c1c41e022047693145885a451e40a540c31d464d62160f70b41cc33104ad2616e192ae54afd077c24e1818617e8fd859da070c7d2a85a2cef13f8183fa54f67581a52b3120ee124419606b12281e5624ac0cefa680c27ba59fd1f44cb185c9422691c960609581cc481b84ef244f640d162268fc95d70909530865125329e4378ef42cc68558922ed86881a266b22683913125289bc52a647d819ec83a068b02e9e696768869dce589c2d1e5344566676c2c17c7632840e125f0a5c36129544dc243448c4a6470d4b6128cc1ced4bd624c45f20e95115999db1304899cee2660e81ac6166b047cde359765e3c83cd352a8989523c4367313858212674ac7d0b44c0d66f97907899fa4aa24a970a2dfe3fd033f4819fb2b42405f99cbc12a7722c7e12eb11e212eb8990758c2c819d647c2fc0c4261a72bfc47e5efd229090b144dfe532268f859ac0d719434fa44c95122e5052c2cf24abf4eb9280ba7972a4a610899fdd6254ee0fa8f81a44ef849ed72ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Clash (0x281800400000000000000000000000, 0x30283d7aa2020000000000000000000) :=
  check 9 9 16 0x18cf7252249503fc152192890a74b1414b54a9cc5483c9c4ee58885952411c4b139912425212c53a8324220ce24a9034165621c485053e87f4ad0cee1dc10c1ace279398f7270831ecf24587b3bc2e1a08297482714e81fce705093c14e69509d92814642733e83fa0c388b5309cd2a770854e92a898da642430386885c3481a751212a2553a1f684882a45da635cd0cf6162a9045d3e8e1633176c2c80901486162642253276c2d2e46a062c5529d082962819fce24b952b941c1c0c2639e8710389fcf210e634bc8cb140e1a0394c6613c9fc955cab43744a93e2544f27ce616323419fe12087299fc92827e4b470da8ec3cfe730a58784492cfe4953e8382886a0c0fe7b298435129ec3c9f3988d089259fc6f27d0f41c145c96207344cf641cf412d063992a893fc266a20c868b141a7d522067b23e2f93e730e220687d0e567f10a10a6e9ca89039b750d2989bb7513053f886a0d531b4c80f26142a340ba6186846e83095c9fc10e717ca1211d468309fc8d3dc4e1a42423613138da2d5aa713e11599c8437c4d524a842e7305085c14b15ca7c9d04f3789d58aa50627c9d1da06ec1522615c9fc8d076c157210c2e53e46dda92a2f05419290a5c9522b92949d89c2cf620446ca30b20e8d25c434c212b89c14fe46a244088694c893f91aa71138586e9852a4b9528b4c84d627094e51512e12f3542c8da34494fb2d91a9189c34226e54889708d7dc4e1a0e589a44489fc8d84ae42561a216612a6364243ee6a54a171b4be6611b0922a11b1584c6c4d50b9288ac26370d89a2d5aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Clash (0x20081800400000200000000000000000, 0x32283d7aa2020000000000000000000) :=
  check 9 10 17 0x1132183bfc495fa26b250ff54c1e428f21c2b64a10544bf4038924c7159984d1c606ad8d83fe671513b030897ea6421d2e3fe6629606ad83839d4c8d89d0a592a0f218c9fb330e245e365688dcd4a58c852c1dc2113057ec0d1e6b12101fe5342a96430799c2c3750681912098d4e3254c4c204a92590e737fa5e115389527306d2963244a0d3e4044ba04959c44a49dc0e2a4b94b19226e110513d126e92a09532881975135713ce24c40da7140c8598a241451240894c4cff38c54a58c8ff0e50e54549f13484c64fa2476b75531b478970549c5131b13a21a6381822602633d97c8ca372f10544a329f03cc551b466664182253e79416068f7e821e132f08754c6c8f030c265e15263479152a40bb3f3fe2a21d52638dccc2a6367c80c6439c6631b7f84d636632a4e147c4c21a26a638d93e7e1e4a93851f0356a9c12f19569320dead132818385492f19072a060e92c846b4781c636892322a6368aab40ad9ec56324b9528f2984ab84254a934c6c7b10b4a95244a6444a664560a21697224714abf4e645427ca986903071021212a9fb338a9c2374e65484a94b0b29d1b2a441caa7e8e254ccc968f4191922a2955238c6c548a98da4a44a648487cca66622b0d9288acd51914ea98dab626af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Clash (0x20081800400000000000000000000000, 0x32283d7aa2020200000000000000000) :=
  check 9 9 14 0x42e668520afd0ff07d54c5523998d71b0a94781c63224f234c9fa479ac8c84aa1636448717e847cf60e5b4e88f1ac35c6c8cbf4e703058b74e64e884a14225c254a744eae60e1126b20e2750a950c3057ea5c14a9d7788c9c43e4e29d478819ec4c933275de70a3d2e0b90b99f89794c660b037e92322427cdd9289fbbe4644a1482891bbc92a7d0a1ed1e5b13e10edd225321baa94784f9c4b109f3686f6e889bbd13510b14f9fa22b1377c950a738da9c6e9158c8296175349dc21ba6506599a4eb10653594e2124bac51599cf42766615f85cce27197788cd4c9a8a59bbbc27838c6465779ad170dd5488bc564aa78d84fc2c2749727e428db848d0818a885a7c4eac552712162172108d25c9e1cab154ccd1ba982c52a86c551b8ba3e0e11b44ccc2348199c246f2128f20e41d2a44825d3a6b0e2a78c829d033f25c35a16915cc15faaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Clash (0x81800400800000000000000000000, 0x232283d7aa2020000000000000000000) :=
  check 9 10 18 0x1376ea0490880a9490a04fe4a84acc4e33513a1ca830fedd25d020f66952c64416320e25343889aa4548449bb5384c64328389ad138ca1dfe20c20b19369c4a90fa414e23c952894f83498c3742d626828ba89254c612a6511398a24e27fcd4204c6528892b8414e2514f9fe27c13ea53486e98d033d0c652b95071902d5127fc4c82a947c6c9284495e1a0ff469c410b0d2f8f65299519438f903dcfd0319828ff0a53cc551b11a650e23d94b252250d11b014abf407b23e7a812943890aa99a88f7e838a340be510ff31b749740846e62694047106d9ba051a52cd409f3991f319a88508f2aa05baa90812964a8d8831e4972a4c24a51b46bf4a629423e42414b58d9052d4e220cff350b59a83eb760286aa446e0afd4483da049d3fc1bb31479031744c10e819f86ec3d1f3313d4790d15220d0a8f9a93a37487a3dfe10e531172a883478f65150add4083f9446e9e4890839c9128152cec15ca23e89a9ba529b4fe0c7374780e2859a9b428a953e08798b7505044cc4dda9c25ff1b8cba43f4f24a874a7c871fc1c4a218d1a43c347b046e2731388f6549941b5128f9a87f1c41e47199c643e8e2a911ee12e8610fe1853f1b23ce15291b052946320e3198d9fa548792a51f31119288a947b85fead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Clash (0x81800400000000000000000000000, 0x232283d7aa2820000000000000000000) :=
  check 8 8 15 0x1c4a624319079a38710e285708bb0d83924730a9ac921529217f86b0dd7fc2ce6e92161fa4ddd30b2991910542c563641c4960e7c9c41c632214a583ba53a83038a127b7484850b1d83842d0a4ccdc718d836ba43a61241c6dfe086d6e0a1ca7135812cde85265071b10d90c1c7ea0ae94ea2420e79389c23867a7488d0e2790c2235c33d09ae98d8a903e4d6fd28953313844391b70a6e6ecf4e97fab4495fa233259089598ca9384808224df075493248490b84fd3c921828a9405d3571121073b8c841a75fa485c24f2181d5d289091399c4ad0e54493a3c883a24a5908893760a0ea7174c641fe79224e256a0211269112a574bf4484e21fefd2951b4495ae135838a2498ab52521a2964a24a7198a2a6e91321041c5636529fb05112989ba0da852b42025141482899a842a2441b75fe0831c9a4a952ba6168f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Clash (0x81800314000000000000000000000, 0x30281d7c82000000000000000000000) :=
  check 8 8 14 0x25e1283bb4851220f2fb1298890e86c952e1b443a949325c0cb294bc244250a3aa4b0d12e43892c5c753fa1e1263fc5e2274b74ef0309740df62467f848eb40c3f8fb05d96c24c681a5c0eaff96b4c42434e127f83883c252e8d8682f98c86a1c43a2e1072aa345f25cc621ea53ac213172ac1d267f76a5440c3850a4abed2e22f1121a0fb9a98ca58ca229776881c648b9f645d4a3ac45baef123858919467f838851e41da5191851839d63ed0a931da1f72d3f8385f6451bd0e4950a40c83c2cef34cf29722e0b67f21df676a561a03fc1cc685041cee5f3285f1c43ae6a6542a4c2527f1e841e46634281a74d2797440e8e2164b919237698c873ca5c48d2e1848186131a5cee438186468d8ff6997c48ddaeb0d394818647433190e973fa5612e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Clash (0x80081800214000000000000000000000, 0x30281d7d82000000000000000000000) :=
  check 8 8 14 0x88cccdf033ec43936385f64cc3446dda1f426e3624c7f28cfa28d1b7d9a7290a33e92e758a919099ca4fa3a8937dc54daef2360cf0d858972130d818a501d6130d97a5c25307849da7f6981f665949fc41d361b61a81a1c8d49a54424be133118584d9e43854a6f1da1c4957ca5d1a0e1499b4a342846da63bcceed069c6c978484ba8df729236e10869b4978184ac1c6d698839b526993f83ee2a8491b41e1609986cbd1b70c8c1b4be1bced107385326d3890b4aa4c10d9bbeced22a8c0e146c764d8db31379234cc0d0ee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Clash (0x4000081800214000000004000000000000, 0x830281d7d82000000000000000000000) :=
  check 9 7 16 0x1f3073ac41cc6ed09393a647d9320eb48d32871fca372834e5eed40c19d0e51ba56737033c5df21dc6d395f604290df6577687089ac249991be4d313621dca3bbee5e0a3729445f1326d8d84d92e3ecdaf9145769f61db314a6127722e91b94246ed3bc643bc2cb334e0e71084cfe4621307498935192f0da85ca44c891a5e634b926e172843c1c25cfe9387f859a6e5216b3768378244df5191cc436cd4084a4d2e7f4d67e4fe1f2981842c8c0fea37dc9c091a1c3b8da9338d665a24c3bc8cb384b85f3250977d842acc9334dda4c89311f0ed87a6ea28722e48c937d9da7f34c82126993a68a40c3965e24ee52471b3fbec4560e41dca8d9a6ed076a1c93338da999881fdf3173ec8d9a6ed4884d8ed49c41cc6499fcbf233eceb40c8390781a5c043c94ce7141c9b919d6b320676b4e129506334d3612f7dca4e14986d1099a9294d4ed69a6c3f8eea32524a6068b9a61cb397da4e2a28c519272f12992a12d31259d834d2691426530342d2e12593842c265e9309720a8df20f272c544d926424934b893214df0303a9f4ce24481c24ed4bb4d66ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Clash (0x4000081800214000000000000000000000, 0x830281d7d82000000004000000000000) :=
  check 9 8 22 0x26a8cbed2507f34e3221d36929327d132e112342a1210b319a81d64b2d43dc2085a8cc41272596b84daf906192830a6c5f3881364b9d484a34797c9d32346d0b11b84a4b03a48fb24a9b0513ea4cda0ed8798c3f90f4dc0c3fa8c0e236c662a9321248d3607f3ec5526d3839dc067819bd3610b40cce6f0de790f2a32650e42821606979bc5f4983b48a424ea369328724a3a8de4c9e46982fbb46f43ce21a67992a152eb3041c7a7f3890a10f3f1fd1a22aed24b0320e759fc5f858253254b9e48d25e2570b4b91a4dbb5a64244993248c10e9996c952efb70b948587699c3b50e1fd0f31a5e4613685a5d66498ed699093ec1fcc61d3093ed2f232cc9334e5a1dc24cd3839fc8707f91909818ed69a5d1a951f211a3fc55465981be0669c548190f42cdeb31f28d0d3369fd364547c8a38abec394369dca6518ff0334d2624ae524a94c0cd343d0b4bbbc2548a87f21d2a711b446ce57da141260ff0b43bb4e24c90a3ad1425df67cb8412e633f895095499fc1f69792a0e873882471538a5c749664d5a6953a9321f2411a70742c26aa21c4c4877d8de42dda41c83a147521e12970fe0ee970ea43accde9b0e52f90e993c83b9c407791a5e134907f7d8712561224e1669c1c109389094a98d2e3ec3b5ca7151a1c9920e1f32f1a7078483798d329b469240e58a92a5991974c8c34dca4ac6ceb7687f149255da8d0eda4c6497b4e0e4bc6d10e1fd464d891a1ca31fc9338870cb47992b941fe4649a55f6076cd65f2345484851a347f3a9098a87da4d0a710993a870a4c8726491968f3250ce1fd2609b3199d1a59a55f21f208d93be493c549fcbd26fb01d6369b8ab4c48acdde57 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Clash (0x81800214000000000000000000000, 0x40830281d7d82000000000000000000000) :=
  check 9 9 19 0x8a9fc37acc0be871fe4ae506ecce4a1174999ce51fe2aef0e58589309c9fdcaa38abec09399843c94dadd8c93310ae51b4466768b89539683250fae98ac0c5184997d2a11a9b0eba19fc877281326792bbc214de33a4c75885bb4265db23384ce8712343a8d6709166455257792d127154246ea2aef03fa8e2ae57d821c95279230912383877a4e2edd1c24bd260f32523612e5049c5e56266ef92a12494ef7dc55f23bc41c49bbc8a07d22bbd6612381a5c43acd2b0920610e91d75330fe48926439dc999223f92e9511f91a06b384a2ef90937d810f253ec8c74cd4d30934b869a4cda7f43c6f8187f12f84a546f1b41a72b9ccd41b495859031467e4961269a4dde0b3378519c5f739099bbd2691c95f3150937d824e333324afb3a50f77892c1c4ac5df2dd11a5664a12725818249c498c95f60ff0308597d2eef1f72f0709852e21699c55de59891a5c48e7eb381c961224b151c21ba5549c5c47eaa9e88fd552a3ee5e48d1f2aa952644d9e64b097cb94cb290c60da092dd4698c8bb4cfe4d80fb198a888bedba870a5087329b4958a87dc541b6328aa2e656e9fe061099aa1c848653688bc55ba529fc02960651c5cfe43c567e97bec11b354393620e5f0d38aa94feed72892a2a509b422e8d29925699c2a51223b4194ba95244c6222fb49606dd0fb6e81f6519aa2339386061379cc0da69b1094687db74fe1bb333ba8ddf1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Clash (0x185800210000000000000000000000, 0x30281d7c86000000000000000000000) :=
  check 9 9 16 0x1031114a4de2aa9049cccde87acd1b01f62b4f33a370d22a4456a7691b15e051cee7f1b205db155490b2160a39dc6d0b8a91b4552aed0519f41b5daa94d81f50f234aad61b07073938737692609b3e947271260faa38da1607f51c6d0f40bb4958690f59c140ed299f5360514faed9da229b2450622275518498b987d45150959488cd15294089ba05298aa1a670a614aa11949112b0d4190f1da834dc6e16ef08ccfd025c840a5c772869b9260814d9225c9d453687059f9fc9d833a6ceaef0fe1fcea24448c34a10a34888350ae44883fae4b34b8a199536819f88ca8c415364890e7f1353abbe366192848c342054a4b9424d99c50936127a0a6c9177c6cde1727f092c454621a9b102a343828ca5929941de4ab93fcfc2544fe46874083a877c45231be4a9b2561a20aa15c99c12a7f829de0a38c9233fcfc06337a6e76ef92c6cfa12a0753f90e9b2561b3f03b9f428cee7f4d8136a9254e27f43c6d6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Clash (0x581800210000000000000000000000, 0x302c1d7c86000000000000000000000) :=
  check 8 9 15 0xd33fcdcb9173073fc8d88e4b96a1ff073991b6985c9fd0f3fd270509782869a4c92a8c2be1626c2e946631468732842d070782a04fa5a843a5c15f0b41eb209743cd6126512219d2e46e0f0522a20e4dc8c7334e12b54ac341366fa7869cdc69c34af46e2a52881021c8acee32832d67f1b042d0a4ac6d0607f43ce24aa6d6b0d8381071b42841c6d4b197faa426e879a81b4ca6f85a0e8788708737c2d05143070e292c3d020d3859bd2f41c48e130f4161a19d0d10986c1c5f42c848d34261a5cc3d2a03799d030b41cb952acc8a88ca5ca543c9b86757c55025c89526c5ac54992963625e63264454ba8110b4aae40b52566b15264c71b84857a2a6d25c33c2d0f12a0b5a2cd62a4cc6e1a1312963719435feef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Clash (0x181800210000000000000000000000, 0x342c1d7c86000000000000000000000) :=
  check 9 9 16 0x6d085496567d424b30ca69869cb60e4449359a64195de829055c888c15073e848d2e9b41c1c5a72d2464bd2334d2d4d4ea34c69a5c81acd0e6584891a1296a23070ef2470959a0e36995330d08146e061030346cde0caa9102ef09b0699bd0e6728d023be37033e89ec0c43e4a43d666f02e4fe7f99c28cfe27f2533a3669ce6067d82a941f4a3494714d81259ec6d0a7fa8469a1c9708dc352524a86a64fe4388723634e1a7f3fce29b07d4d92e24a1f5367f8d838a6e1a778181326d3f92ea11fe0a34b9a6369d61a0eb151b422b0328cd3258de88c34ff3ea6dde0ff4394aa3081c6e2a7f9de1b428e467d11183a2a368871d4fa710fe1f62aef86a6d5221b0334c4541fe5795c1ce607186c1c2130d83a6463919076997c868570e6868ca633fe56174ee455294150d839b48390706b83b4e1a086c3cef033fc43606399a70736a1c82830a661a40c6986581a1c630d37790e3f9fe670869fcff43a64da9b1fe968674249b10791a068786a5d2ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Clash (0x81800210200008000000000000000, 0x31281d7c86000000000000000000000) :=
  check 8 7 16 0x1d681019637093b838a04ef50883a851a5c81461a7708d86aa4eb3ebb476832a5c1525732a148d0eb25df6849329b8691b20483a349750887086925849752e853b572e50265370d1d886a6c54a64e20ff7781d4773b4e24caa4ef4dc343b5de72a84a200fcb30d3aa6d2eb50a9043bfd527d2063240c77a0410717909dae55ca9421aed7c840a6c0faa99fc1c0b940bb61b058d883bb5d6175110838289b3a85cc141dc9b988875c9d48292340840c6572a530824cee652e4fb250e550815d4a774dad60610572ae4484a9499373704d9e61b271ca0fa63469371b081a84b9408ee54826e2b3772d7c729028884960ef9246e594935273054444c5424db947689b1f62aa98d8105029b0499dcca7d8690503a94b2182b950d5ccfc12992cde2a07d3cc94e58684dcde2228420536330fa638dbbdf6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Clash (0x81800210200000000000000000000, 0x31281d7c86000008000000000000000) :=
  check 9 8 17 0x2a4fa991ba0c6813e81f62e810812ab95428d041a9420b251d632dd489dc285f211af98385c98df6172633848d81a5c20ee54694a232549026114a46bb5ba083ad4ed549c232c34435178c96a5284356aeb06ead4e2fb54a04fa0ed86c1c246652327d6e94b035982ce32ed033cd4446327d819da395f6dd03ec0dc2a55ca1c08d204cea10b382ae4dd75886c16360c70d1521029708132875489de1add0ed374eea1070b952eb97d821add40883a04dd039bb6626eb95428d0a96e94a7705a98d023b91a970374cb194090d37552394395f6dd25ca55c83a94af90b97694b0759a1c9f2f046a85ca86818d1a81142869365cb9421ab38496a9716a6e9ca5645ac461a878385ac1c2d60e529bae582828502e529499b746ec35f31f043a960603ea1ce24151aed2d61a21c21e0e0eafb3b4b54ba6ce10ed23e83be51a5a84dbb52ea1086a5dc276ae5ca14a8320e529f40308ceb54dc34e220c83ad419e2aa53ea1d52ff0ed598a57c97202899543157f9ba0b53ea6c3b54241a344da941da634db763623424a7d8aa9424c839289b137113eb76063b4214b58ac34205daa12e41d43aa05361d522dd08510d42ad449df61435b8dbb62a1db0d07d818929f5f6810ed3285b3aa45ba630fb24a27f2581b74fa52a4cee21276a04b91daff3744241034986c9d362157210a52ae526fb0a15a92944486a53257284d98c9287593c34b96ec0d2eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Clash (0x81800210014000000000000000000, 0x31281d7c86200000000000000000000) :=
  check 9 10 15 0x256fb3fc469cc39c949e8eb96c2416b078d834e57073996608d95c1ceb2ce22194329b47d07d758da1a72d3ac3e65a3eca60e73498d311a4d9a70740dff0503ab4df23e4aa1fe83106659e873091c260e8301cda707418735a8cb25039ad4fe1097c967252423fc7f69c1d073d2e8a11421425ad260a889546936896891c1df284d24eb46b944c61282821e2efb08733c2e4a166670b333c441524dc85f684cbce60feb51cc8310b909de654ac4c5361de7f21c2ba6df6829b445e4a849cb078d877c250f13141826e632136c6c39821e5a84be647077fbb426d061b442d0eb37295e21c7c966832d47e26c47caf85903778611b536652d4ce0be8709b369fc21c7f20b94af0f995a168190b598fc1f28d9583fc8d0b3ac75ad4823e44c51a6d2cd36678881f267549de9321c1daf94d9311091b53643be4e68d04d9b50eb5978af08732c8c15331424ca83077cc51a262af32840e465715f311f5366d8d818cdaaf0da870c62626d3ace618c17dfe753b48d41a067f24c1fcda1d67f41865499661237f99c1da6346abc0dab52b9fea29b0e5759f63a9da2427596872a4c59a0caf328870da759cd0307d3f90e83468438da769367340d6aa900c6674190eeb8f841a1c2fa56937f8630989b51a7324c3b63672a5a4edd6833f84c4e68d57c2e0f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Clash (0x81800210010000000000000000000, 0x31281d7c86204000000000000000000) :=
  check 8 9 14 0x11b7dcb496ad4ed08dbbdda04298d2f250a2c2c830772820ef9319de8d2d415f25839d6e54d8ef2463b4ef424e192a7226ca983b95661b418d2e3f828a1d1a54820d5275079909b53612e7521d66e50da778511b41849a36a1d52b538c341270d21642c42cde9b0ded33990b3be1ab32a5da7d0496066d2ce0a10a631261366d8d9feef0da10f4dc14e61a67342acdda4841ff1b3f88dcf5c3050eb379fe12383d56128d08dc167a0b385a151b9280e28da29ff0784bb5caa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Clash (0x81800210000040000000000000000, 0x31281d7c86210000000000000000000) :=
  check 9 9 17 0xed7787727aed72818c811cdcaed2f80e315819deb51deed098c96067fa0a26315485f61ff3176b94daa107d03b32bb4fb2d4c68281dce65734c2d6562e4ca6336a54206d320a119829b4414db25818ff081cdcdb39385ca53508e55ca9424b0307782ae54a134434a93bad43b5ca1095abb61ad3034cc30d0d33bbb4ca6d4aa1c2329176892bb42e47698e7a24639bb48d3bb95423ec42da654bb42121bbb4ca634140d22e8fe7a6d4a87783b632ff37a84b908d3b4e520ab9509dca952a0c598b37683b5670d3fd2e4680699ccbe638c8b349bb40ff82c650ea53e8610815992eed24a7dc3412f2b10d4b9dcc645495bac86a5cff050da0632fc6ce68180a93bc6cbe631cd0e0ed40c252eb54a86712e08146ce47d52895bac86a5d2b055cc44284284fa9582892be4a9769154140ff2550bb48d40876c3c90869cfdca5f15242c82b4c3b4dab54aa1c08376c65521155ac0c3b5063b6166991ae55081b607150fb36b94484fb05018e2f3184a0a92bb52a7f8d820ddb1909720dcaa1072aa50520ad39e891c2505455da957f88d072c2cb322e71418fa93048a4c4898cca42487bb566971238491b829da10efb45c3890e49472cc4da4bbb4ca4256a2766713b418e6499fc5f3fc9db961607f32beced0ceb554845e62610cb091f44150eb569a561a010b299fe2e8d4087d598242a13f9f50d21ed34ac140e2a11e5f645e7a34c3fda73d2861282869c14212d33ca5c9586b957307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Clash (0x81800210000000000000000000000, 0x31281d7c86210040000000000000000) :=
  check 9 9 18 0x424425262bd5285bec3f90e499b421cc2b31037d818df69b84a5c15f23849f61b4e619c36a127dabd268d0b34395e3e64a12398966618b896c5c97bfc12e4f3a90e28a8d14b258ee3097c94a5df259c8d1b40e12d31fe40e4a0ff9687d81a2e95206120889b53646c0ca90da758a926e061023fd372945c7fa1da6958a80da732b81ccdb2340c7fb4d0e4ba543fe4648da604ba3a46549fe069b86ad45a8a10399756a50a56360fb4b9b57246c16b4539843bec88ad4937fa5418d2eb99680d343bfcda4bcc48a824ca2678495ea146808769c8dff0904b9d44ba344a91a6da8bec48e128b84d9e4952124da35f648c247033fa6d6b4d034d2343a6d315aa2f1186b941157fa866225b0b0fea15c87fa0c26e1eb32a4fa4340ff91d15f240c24b908ba4c9786c5421d3624c9b50b951a0439532386a6d6a4fc2626d399fc0658ab94f943bfc0e5a8c942366da891b85cc4ca10e7322e934693111b98a12735ac352aed0a9395d61174a9372d495f23e44a8fa5ac851940885a840973395e4f9088b96b4d0afa6bee564cc7da2e57a4e2a95039a541fc39abdf6938aaa426691c5d25a2be65209b94c55192568bbb6360653f8fb4b8ea410918e62bd267f7d96a236ed3ee16091cb6b2fb2d4ed54a5440c2073facbeca2ad4ed3fa1e09395bed5e9b102087549fcaf4d91a0ae7340c81a1c87a6caf24d2a7d86888c0d0d39472a8413f88c0e4a485ca76a5d72dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Clash (0x81800304400000000000000000000, 0x30281d7c92000000000000000000000) :=
  check 7 8 13 0x1fce103c9fe2270a1ce90dd46887a1dfa3f9c20fe70cfd46749dc085954fd92bb4c207f92bec2352651bb622950dd09785c76823ec819a60fae94994e5194428dfb17051965264492a75889c2ef028cef414b83b9f46d4391234c1e683031f72f3088dcf48510efb3bd0b70810e518da333112e24d03438fb51b85fae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Clash (0x81800300600000000000000000000, 0x30281d7c96000000000000000000000) :=
  check 9 8 16 0x76c66370512e6e8ed2364651d9da1ceb54c1c2368cb95c26ec0c9284756b23809da3b5fa10f17095224ce43b9421c8933aa5f612144872bf4a943c04eb1c23b5177e92b1b0e50e5438ef177e8890b53e966871dceb54c1c9f2f22e475521cb1908ececce1cb3b43aa6023960a045cfa4099c96054a049e613948b9ca7d43ccdfb1f08ca0606236ed24210efb8db85ca20c1d56a3e9f641a24930675a9f60eaed4188c9d4889018ea06405cab50ce833ea1d52ff24a49893c95172d51b9084747e6521c792d4ed24a23a8925e6a7d90a5a9232243aad5bb0340890c945d08996bec45c96499f422e619abf41e69aed4a8349f420d1f8ba247506ead4fb44a04112b53b47e3b47d498b53a9dc174fa769fa957286e9840fa837289dc0dfb17106445177e8fd6ebec1f5ba41bb40ce30c1d0e3b88b99c6544ad5527f02028924dff1d46517338ee0898b99c777e82163a7d0ceb53b4029a2503518b9dafd8d8671dc3e85aba41dd6b116e9ca75386060e53f5526e8cc3aa5476876aa4ea93033548894a895499fc6b25df6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Clash (0x181800300400000000000000000000, 0x30281d7c96200000000000000000000) :=
  check 8 8 14 0x7f069c467a32a1c97085c960229d42fd085c147f6e9fa0936e90a7f142fd3e84b9fd6a770fe4b8fd20ad33e869c148dbf54e8116a5393334c3ebf4b53b52e01e6430b88b74fd0879e4a63a8ce7749bbc0ef88bb4ea0837fc74fd06ec1d027d206b5222ed43aa482882c2cfd3b8339bcb516ad329cf63f50510b769dd074183cc3c1e5ba7e895c2e0a6f10f549faed4983756a7910333bf47e8fd768ed5aaa432829e3a92c3e0a205fa83b4d0eb303f60669cae0a03f4f72b50c9531043d267f9595277c45da95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Clash (0x81800300400040000000000000000, 0x31281d7c96200000000000000000000) :=
  check 8 8 16 0x81b74225f621ca17f82054f033ee320ef21e7b0314243bfe3ae51213f91d11ab538502106a1041a86827711d9ca05cb0521642c21cff038e82a48143c0dba0776ec85012328e88bc75a67909334cb3308b334cfa7da1dca34c45c8ea04fe14277419261031769b94859a6b382c1c1a7031a6b343869bbcb30ef3796a75049bfd5216640cf42a4ee46c7908240952d39ead5211f606878e85ac8487095a4d3d2cbbc81acc8b90e816e9251f492ad445cb59e9ba810495079ea1da6b382c44117509bab3338dd72a36262a1444e1395a611b394da4656640cec29e0221e8d2ce2240c5c4b88ba9da634d672f3590f11769850c5dc28123e379a6b313950885ce5c2e58281ada649c5c22240b4cdd8bacc0fa672d91a8d86138453a044453187acda7030a7819663860a26681c7632184816eb950efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Clash (0x81800300400000000000000000000, 0x31281d7c96200040000000000000000) :=
  check 9 9 15 0x34d027f20c1027f8b9de8d0ef289c2446069700fa5d77b4d2e1bc3bc5d272f06f4190769847e2e8324d5211f466a611999cf62e830838ba32d324dca0dd839fc1027f3fcc21fe593ecf60641c1c283278de1c31732c7c2326f8bb4d0359a1c20dda7d847d061438f92da67f2cc184fe50a5e938b87d1173b5119e859b951783cb48911b8183fc062e769944450669a350e9511f418876989287da4b35375027f8182062e8324c769f71134d2a1033f9a7390833e92aa109ece62ee1728a13848f843b4cdf173b5670508d1d5de8182354f034381dd0e07936a1e3b03070c050eb35a8468fe77c0dba7685ab848d43c25c53b74b51f60646a040ff2b76a5421e8769a06b382846c9e8334c4684bc85a649843e472b20dda9523a2347f6ec0c8f855858484cf0569acc04f8fa0c878b92f76827a5c10eb38fad5173b616206892842d512811b4953f820a9727966612840838fc848182c5c2ce0a2cc474be36966614390250ad5a6e583869a5c2ce222cd431708972b843860622eef3950369a5e0d330c5d666b09ac3c0caa71866b3d3686ec0c8cb4dca1ca6d19c0c30f8b88bb84fad359a1c1a70b20c9294f0340834d2f390613ea8447e2ee17292b0d3439427d3b56705081c451a80892a843962f010678bc44fa3944460a933bc414ceb376a55fa7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Clash (0x800c1800200400000000000000000000, 0x30281d7d92000000000000000000000) :=
  check 9 7 18 0x265360a3289e5de69c6c43899698ff0790822e370507977a8c8fbf5c216b0708b3ca1422aef07577ad4ce43a8cfd9885a87d51ce43bcf628cfa991058fbf50289102205da4589b030d04ed43cc4810c240c7dfa0ba7e90ed32043385714126c92ef42c8f9234dc1c8141813b8fa0c0f741779fc879ec6c414da124fa48c279168719e7b0769c85328883cbb4ef3f41f4ed4d81126741c6ddf2103ca664282a051151a54116e199820d0f0b13f3e885a4c8345a160e24644c7c041a2e67218589391c1c38667114c83bd2a991c27d04f3e9128704dce5c20d351385324e5075ac8c13f2ccd4a98abed4701020cceed1f4f2123499fc3ac2c3ab4c4d845a0d013ca160e0a4c6e072b47c8f9161a71b3da55fa08ec1e1677a0c47d0646dded30e108b8fbf63604dd25c31b81927051c269877c74859a677c863623b0b0fad3839e447e0a41c42e0e9320e0f71f33b4e42954ca8428e3e42c12a9921e8247dc298c6dfa28c41c8fa2da61173d779e434d379d84d9e50f312862a1c3334ac45b4e22ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Clash (0x80081800201400000000000000000000, 0x30681d7d92000000000000000000000) :=
  check 8 9 17 0xea93222041c6e073d44a1c10e8b98820d0343cf622950d30ce0eb2f379f6931fd121270143a140fa445071d8088b032cf66283106ed4aa641fa6110140ad5124d875384fa12380a64ed1f50604063a832549b91cb43f4ed4a8fa44c6c328ed4a8fa4d5f60832241da83a9a6c7f1b24dde1f606673f833a6c2033340d6a7da248184fe468196c91a0e3227e67809f50ea3032a4d16101919269922d3608b339bc4cd239ea64a34189ec8c439234ca0c3387543a8cfa20c0cb1d98a647d0fa4c9128109da0c9ba0851a24fa26ca320d331b00ce5f28a252609b33c6410f3da0c6e061f5068b7e84850f2328c06742946427e828c6c123429447d908874099c33a8e3283a0c42c19ea645a0e4242d1b77a6c957696ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Clash (0x80881800200400000000000000000000, 0x30681d7d93000000000000000000000) :=
  check 8 7 18 0x44c06671d04f683338aa32ad00e180a243aa54932b62a8e99e66a3069cbd3d0f2ad254204ea225c2204fea38a8a10830d350cc6429912aad28cb576c6c519210ad69c6d0b28c15a519442b48995a667a90c0e3a08db841e516854492b3d4041c33d3e91b1d4977da8c079459467aad8ac4485851a66360519894280a2c8112624d321b41f48a36a6208533d7e42831214495a931214195a99459033d28e6610a98ccca308f190458cf3b4182663683256939e84cc6d472176a06e90513e86f2040d340e6e5133a2c40a65121159eccc127332229944a3222a8b50b4e5e56820e36ed29c4455a7504dcc6364b622994a81f62a6707d264cf030fa76898a5532204ff1b51899c74284ce22422cdb374ae0640c64769325389922c6dd2fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Clash (0x80081800200400000000000000000000, 0x38681d7d93000000000000000000000) :=
  check 9 9 17 0x3b5d220285509130b2641f70503c91e324dbb636838405f7053b53206785898a6d0b27b198dbb5d2831d21dae9406163f9c2085c1cbe7491d1221699085a65dae950a4c828a14ca22d30888a14cbf43d8459ec993a623054991107d4da8cd30a38da0e1074048e51a653623625a6183a65a7053a46983ccc426e5ad38d846e629b5189304999cf29b1fca374bb6429504c87b40a267a9891934c34d323ca2d5a12b1109aa1e7aad28c2b49894240a9e3646d47198a84ca2c525c24d94ea12544180a28b2369a43ce54f1907f3d9320fa7b40829e6a7b4a9354ac2569ba2cfa858cc44a38280de8b44c451b14e4dd1643d1b1418dcf5430521e2931b828b1a37052662295022d0ead2867a09143a2c46d0ea7236994acc40c2a72867a105339127d0faa74080cf419dcdc19e6e8746c285159ba560cf3744c1517197e8117353fc4408ba094f350b536a6e7b1b11607b9fa3645ce54f1908b9e850a9c4382892250d5c4199e6e95a2c818ca1625610f3d4594628d2b4107d9da9e36fd74c0c4593310388ab48943840a2448d03369169b04599e5ed34c8404fb43c44459117dab62a26496c1c83a8428536ad34dda08fa0cce0bb2d45cf449a8422e0608397d273343ab4a304ca4e566984ccad0388a0e8a82a66751917338fa55faf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Clash (0x200000081800200400010000000000000000, 0x830281d7d92000000000000000000000) :=
  check 9 8 17 0x46b4cfe419ae6e8588340c45d0681cdc3762f0b82834e5f1740d0e8908723e834490320d42e108b7e90781a427783b67e57c1c0fe9544bf62e2331170857a0c474dd83c848b883c5ce54191769a070b829ec1224597c2a5064d8fe6f083aa5da81ce67682853c0c538fe8b08b2f8fe20c8b3aaa5122842a51243a0a8312140d0e579f45090541a2c4192b4860e0a28b20c877eccc285fa1167527e8781a0b2508b90841a2d523f5deed33842dde1defd112dd81a0b3b3dba477881ce54e10f4d90c77ad5ba27a8194c27b033fad4e11a63bcd35a936709e440e72e950a147e9c277882b84da077c46071d08335bf40df1741843cfe0669c1512090cf4f2ed4144467afd4a83ee42e5077c2e4a1defb90bb4fd042b94fe4d887c5c9b384384fa76b95061129f9367f81c15421de495db0b40c27aef92bf4485db234141fe7a26eef8e882d05fa8974a6423a76ba4dd5491a3848d828e1236061fb1924243a3221d056ebee5e0b572c14a911172bf63e24703206e910e223237da0a76b7411b05308ca24efb6ea242362e7e88bc8df641d2376932953f8374b5909d48ea641ba334492a4c8893f8eefb0997483ba6dba4dc08b519ec5c9944bf5dea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Clash (0x800000000081800200400010000000000000000, 0x2000830281d7d92000000000000000000000) :=
  check 9 9 17 0x117170ef4588b9d8d38ba2422e7f44b84225a72f20640d161f66f112b33950341c1469841a260a3aa5404337cf6020433791972a0cd30e137c0cfa6e83fc0cd34a899c7c464fa464ca6e9bd6620cd3083378ff032cd128710e1524dcf5665388710529a9c42ddeb36e859a1c1bc7f9ca84dd7ea1422cd3979152163bda6fd40429cfe375df0308b449d40a79f9fe0705298299bc34d2aed081c146f3bc5350912831197683bd66dd81a021668197c95a06ef21669cedfa3bc195deb307ed05de893a90382a2c07d91aa6027e8374deb38581bab3a79bc2f8de699f6068733ba423e8726c3960282843b4dfb2f0b91f10b40da67f26c1fae58fa9c3c8ef419d20e942a84fe5395c5484dacd03828d6748414e1929d2a13b4f21faa1405ca6f2987e881c94e95094c9506f195d21de37bf5123a485a0aed20623ab340dd2fd50a2c112fd8f8405533f3f4be2b8fd77870953213f43f48977ba4de831031232facdd2124384a927a0c359066534cfa1fa8334d2a207050ff1d037c5d0669a0659bf5128733a644a88d1c24967e1524692e3e4ce2f010449d62efd40c9e3a40ca46c5c96fd0fb030fd8a8fd37622fb778a90e105a9f4dd33aa6020eb177ea064f2cc9b4386508ec5ce5809de6e92c1bab525a1c494fd308577d932951de81880c75327e8ef7da6cfea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Clash (0x40000000000081800200400010000000000000000, 0x8002000830281d7d92000000000000000000000) :=
  check 8 8 17 0x41415e8382bf441a8c15f058c89082350669abe0b193d81cafd33c7d464c9f43f882acd0a395464c851a6c72aa4fa103729ac3967682a8d1a10345acce5097d04ce8c8ca10665395328704d676678f83ec7dca3fa8dfb011060d33eb953226c4056641c1c0af41c5d03a4a3214f2b41d66fd82a8423b0769883085c76430740495bf552116af0de0ed3dc155f0b5994f81ba44952a395033b60e3750a26c0699e60ef98e885a0e7976a84954c847e327d0f93ee2a953b41fe0607f90a1e0edd51869acc1331d90c1c4fe2229c0ce6fa7a1dbb0374c8c1254da8c72a0a26d468d266025088196659081a64ca8728c14eb32be567da16a17eb8421dba10585c1cd31ca202875483aa5ddea33e94e20a3c9fcd30d33ca1441dda80a6542b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Clash (0x81800200400010000000000000000, 0x408002000830281d7d92000000000000000000000) :=
  check 9 9 16 0x809de890979660224a6f47c97c64fa22e8fcf441966819f63ec0512871032cd421430310eb39291222e93abc5088969c7d0705069c7c9647c8715d060b3359848344a54539054682bc8c53136414a64644d8fe8741606a70794dacdba0b343c04dd7ea143c859a15218082263290a9c449d448c8b878de858183be329094443e321de7922e4a757693508b44c644050b0f08b29859c9492abd1f33c2dfa06f8c842d433992c0c3792b06f9594e1eb382ba43284dc0c1d26f59b4ce113d27a4acfe1bd3725509d26d040d0e6725dc2579363a495699f60a1211179ec0511979f5ca4450520aa11de4d8b320d2a21e7f07f9092b0b26d0550c9409ba4c9426cde91c8616e97693923e20b1f419de20c8ba3e894452b3d10344ba406543cf62e8f92788c040de832549b819f21071709b748ca5092a82c0e1621c8306750a2caf59c95fa991da3b491b76223bc4691f48cfae512191b76021de8cc5c80a2210f354651144c7dfa8281ba7f9283fc64958bc142660a9286e8fa8791c05d607d80b84dd23412b2582844a1dfa46891c95ba7f1d24947e9bb2788bbe06a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Clash (0x200000081800200400000004000000000000, 0x830281d7d92000010000000000000000) :=
  check 9 7 17 0x43bf5053a410ead8a89b828a12b5d33f0ad3a50e4d9463a448546573f8de770dd7ea0e41d0b9089908ec1dd32141874c64e11c25f13511319495ba8ea0a10e70ab43bba67e7f81a2c265fa828a30d35689907f56b4ca392bb44954669c143f87f69a1e57906fd8b829da64dc544c9d30502b66a69cc62a20e897e9d27f81834d32518a36ec1434e0a1369985bb642950a30919282433d45ced25a0ba5ba282758aa3a22a8cab521048c552a1d4eea37da1e106ed12aad1164cc837695a08192d16516e84966add0ef1d0b59092aed3a92547532e985826d4248932e928c4ca546f0992244a94661a089aba525464a3489140619e99cd64d5d251841947413b441947170c250a652b377ebbc077cc49981a55fa07d99d123ee6248c543be326e9031fe6248bf546051245128326c41d0345440e82fd44a2c7d08b6ead4262ef09b2168ba0bf4b5289227508383885cc5fa48a65d2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Clash (0x200000081800200400000000080000000000, 0x830281d7d92000010004000000000000) :=
  check 9 7 16 0x7097c375faaf1f67e81fdf683a84dd828a9c3c859369911d83ba6428309b768265170f01260a754c9ba7f03bc3cf64cc5d06107469fb171113c93530826ddafb1323cc16427f51a54246e990851b74950a36e848c65da50cd328e3a474a1cfcfe106874861ee983828d3641ba47490e51b7445d46957eaa43c8ee25482a147da65062a47720e4d9ba95518fd415a6142832540a1369fc465da83a1885698dd51c1410f19429c20ba3c94c4ca0c4a9baa33fbee7e34c15ad398a568cbf491946fb97b945485d4296a7093220b3d0a9418fafd7484ddf70507d7490a3cad5420617ecd52a0f274a0c9b0e93aa5487079245063e88d3b97422d36508eeb56e84c9055092a7b28c29da6e9146dd0994a8dd7484a952831528b9b841da6709f4951119e8a96eba50e5f1d2508749f4a14283eba43ea54a14d8a91364452a54a8c4a95245ba5ba7f9fc0c0ad748f27f29c0b5749443761721384244f20917e945d270ab51609135a148b53ccca61191dcf28514299132951da11145c646e9dc9b3a854936ed4cba4e102e9333d4292afb1320a9264833d26d2a4c48ca44a126c2866e750a99ea65d2fd418889ac1427f9bba5a60fd9d93270cf42d45ac850a7eb74a103abf4ba4ca5426c98d05357e848c649b1412e9d5ba1113aa2ca70ea1213aa2ca96ea6c995aba606ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Clash (0x200000081800201400000000000000000000, 0x830281d7d92000010004080000000000) :=
  check 7 8 13 0x214a30da1bc873aba44287e9d46d74a6c465460fb8cbb44388eba4de34b7461908a316ae9889c27d08340d0e2068b42819cff0303abbe2a6ebed46107071218386f06f77c8606dd075087419bca2fd0dd83a3a08328d05fb33222b574a24106ed9083a62a76a0e2208933a0dfa95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Clash (0x200000081800200400000000000000000000, 0x830281d7d93000010004080000000000) :=
  check 9 9 18 0x13d5095ae13a422250c54e19e8e109b4ca860a10ea741443ad5d33f040ce96ea2a7ed04ed20822682dd3b4c207b53a14fd50841a349b00fb45e9a679ec550657814e85909474d13d41c5dba8988828e07157084c915709f470ab41da993ca422b49b74a84daef1420ea892b5de15aef3a55e2b4225dee929c962642860a769f67f2bc26d321bafd74bbc4c87da260a4f4829f68911d829da999083f676ef749bd062b421e0ae129c44856a1dc25f23a112993a60a4d4414f674a25ba0ad9acf44cc14dd1059b90ee99f9fc7e8569e4a23f5320a71bd0add9087ea24b50fd4496a75749c2ef81a2c3d8184be8b429460a37da0f410a376c164248e22214a370843bf43f5c228e631711f70a64a7082c4632989033f50510a51bedc2590fa7e81c2999e97482bf5061de3bdc282cf6068b4488fc14894bc4162220d0343890a0b11448893bd167b099bf503539061de8340d1685089444b2a36e8ef0ed2f84597d0a339c23ec1fe071d3b532793f404d3749e7b3f84489b4c90a7f8191623e4c93c1f97c1b47e7f10a4c83ea663e6f41c15420a3a0c0d0b08998a1c28e067db8445853c0cfb98943150e14be6e40d0efd56b9434d5a26479769ba08b41a2445b74997e8d31258f9369928c1f60a7db94e9256ed0fe1d5d21fc8951b764228c43a34137053b5321367f10383a1c8910343933317eb4cc24143cc0c3762efd0f23f62e3f532ef03ecf27f518e53f5329b4ac033a8d07159e83eccea34681325d234ce3d84dddf4198a0dfa74903067459f6830837da8dba898882e8698bb413d87ea0c339ed324104cb4cf64582e99c72a6447cce7b41c1d4295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Clash (0x81800200400000000000000000000, 0x2000830281d7d92000010000000000000000) :=
  check 9 8 15 0x8d08babe6a70a246983ee2e6f4988acacfb45cbc37566819128708ac0d0e093778fe1fd43410894188949c062e950dd142958b86f81849d430b40d6705075c76023ae0a143050794dbbc4d876c8426e0a769b5428b1da12d859b41368b1e4daa182acc15e932384dc140ceef98c2dda9592925057a867240e02207054581be0701439b459aa497880a1e3e4da55fa99054cec4c4a25099c989273ac549977813f41c7532a908fa663aef80a0a12727048cadfaa90375fa6737841526672655eb30dd1da6e9d49999bbe161527d1bc4d642243358aa2c37643430a1c2e4a82a644587ea0c8b265de122dd37822cb59a8df3b117053f94c1163fa860a24b0b45449617010ea4d516828fea17e8a915245a24956e99e06e910e11595c952a1bcaf5988aa544751599ba5de26295049d064b157d848a4cd322e48a544983ac55d2ef0339852a15f1711585ba445cc248a55163e91743acdfa18419e4b1504392b419ebf4122dd8c8a18aba4e181ab42249927881c140fd309d606fb030c1501929fa20a7e98527173f84ec41a66024f0b581a2e7d9261178199dfa7f548fd10f035992523a4c82a4ea4b8bbf41124a92675266830303ad062a8bbec25526255f68b9fddea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Clash (0x81800260010000000000000000000, 0x30281d7c92400000000000000000000) :=
  check 9 9 15 0xe9474ed2464942b516e53a4de1d28b21ce576c24444da0f66f09b83a16717488197c9b50884bb55a0439c5db0742d0507b76c249b4a856c249186d81a16e925e13695839a6ed32ca420aa1223018e8729d28747c2f9112852a74c1434e7a0e32f83c04ba107439c45f7691f0e232a1644a1c496127492f8289b25e89809bc5f14604d95d2a67859a6ef9b848dd30712a22c42d166d50c1484a0e1370774895c1445d0f074abb6527312a0ef384bb3d80a120e19589569cf60a20695a0f2506f44c0425e020bf010de1c33d2fc95073c90324b2782849e3e7799d46a18e8ef41c41cef97a85da810404a656954de1d32b40c652b4be202892052e51891c7c20f0f91a228715c44849e23019184063e8775a066f4d891ba47488175a1c10f2388c0443d0e51917035487494c7b24274bb443893c460290840c1e0b1f858952232125ce906f4583a67f112052e51c0ddf0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Clash (0x81800240030000000000000000000, 0x30281d7cb2400000000000000000000) :=
  check 9 8 16 0x11186a54405ca548eb4061a3ac435d6469cc3a52a548fe231f088a54c612aa30e54aa1a459ccd344bbc2548b8381c52a1da959198cd33681544b636efa99cc414ea48c728494aa34e66344bfc36869934818cae9459053a421aef749b420a8098ea63be0669a2d126f0e91cce215c3982b4ed1f8ecc235891a06a31ccae951113b4c221a255da57388d2a92061fe434ed749c552518381112ac34e69544805177bb4d398a4610d7292b2b839cc2170348c760ff988ec69bbdd2829bc50891c3438c6dd210719c8cff02a9c636734a95cda7f071194da0feed047698aeff1fe894a87f87fcc491a22893ad2a6328e1a111839da572464063a698ed1dae940642ff07fcc4da0de6d10c134712898ceb9183fce2513ad470d54815ce2ff1fe1bc7f236ff91a0e3fc8b699b418e3eeb06f194c6897290d0839b4ae7f0458d33692a573fc44236d3ab9bc868e9434da1b49544bfe0687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Clash (0x81800244010000000000000000000, 0x30281d7cb2420000000000000000000) :=
  check 8 7 13 0x212e53bc31a544482f9ac17dda6391891c246f81c34729de3bdd254844c24889ed2aff07f9b4aa2245f0de3fd123bc1c55277bfcbe639982fb84a93bc0bf0938a22953a60620676ca429883b94ef3c9074abfda68b0475deff4581f72772a070d3584cdfeef40dd29701ecff0d0ff7091a85b94395fe8683ec9f0d262ff38aa646212ed3ec0e3094a89585c341b5f62464326288c35fe75aa421aeb848e17d886c4471038c7e12e17fb94c6247093fc3861288a1b3d3a60687 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Clash (0x81800240110000000000000000000, 0x30281d7cb6420000000000000000000) :=
  check 8 9 13 0x1c28b0974092a1a70710297459744582aca5d24b9b47f89712f0b384ba1178f9fc0df3d81b84db051fe20e7f8281ec979ec15c2e50818080c65f409077f9b4f21ca49606813fe0a41482b94ef4b83fe5eef40427ae13fe36839df032421013cc1cfed34588920a808fe202389fe062028977a0448ce68d881a0f25409fee551c747784ac1cfe379163bc424c6425ca779fc8b2f83687fcc656951dee91094a90972c1c1fce20c27f3ad2a77a8c11d7fa12ef42e6283a2ce6ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Clash (0x81800240010000000000000000000, 0x30281d7cb6520000000000000000000) :=
  check 9 8 18 0x749bc3783a4de8b28dde82880cbd11729cc0749b4ff1177a0a3a485c143be7a74c45163bdcb1b2021c51d7281952e4398c4050e829d26d10377a168b3788710b43b948b11b8187d99d46ef23a3a51628ce9779ce230d107445010e7050e6e9459014450d018d2f332988b3990386ba446888bee1a8ea8dde051bbe3b2104ad1d399c60e88888a1e161f6a377c34414aa84c05caff1018287f0d651bbc3be5e485fe83c063a2471d3ed052230122217c889fe0a10997c044e6027f25d4727043a0f1d38c2c23b033591d1f68d9fc9751bbe1a810c60e663448f61cc4ce5e3fe366302e9ccaea92f8178ca7b25a03dc6e22731caff4685510947c7f27074c4636ef86a254603fddaef434e681c6c33a367fc8c0ed7fc6e626d06d399ec3ecff39a0643467918889544465a15c8576cc4da0737f97cf72b1a62041c47657518d611786a0420b1735974468728d72334c9e10305444ed48e2e3f038bb62e5739869a2c21ae9389014450d3b66273368408cc43481199ccbe1465734c40cbe8101c4bf2334c9e39656733dc1c80872a0b1b0c2728ab0d8882f9ec4163688a0e223097d8e941e02737f816d650742502893f82366391a060692098d521118dc142b869cc4e6ff36886a3480b4cf73d0fb768236ed989b4eb858ed3fd011da7b6999442cf6234a981876c5ce503963e712a9b48b0ff808e27b39905116ff4a4469ca22dfe7b69c1c969098683da349691a72838d461a7388847e227f408e521648d0b868fb729a6730e53691a3a50b8698d037fa250e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Clash (0x80081800204010000000000000000000, 0x30281d7cd2400000000000000000000) :=
  check 8 7 15 0x14ef926e8b085a068b86891038bf5268b11d4594e3f486b865e637ca1c2530d4588e9b50d77ba4266fd10d45b85f20949b54288bbd0d749d4115fa1fa70a4c1c33d95c0e1a17c76a1a9329c475da10b88cb61a8704ae3a7697e462826583ba55345077cbce23ec74c0c938883acc43d9128d02f9d6629340c77b4dfa2341fa5f49871468f33134dda95043646e134d2e1f5263842f9bc498de71458d33f41f31f7e85f8db849981be3f330c6971eca770883a2da72f35883be42f9161df2f38899833d35a67cc7c69c8d430943469c44f2109379f2e10fda091b4ce229191b2361f4678fc251105f919f70d7098c91911839f62232f38a4d034384a50d3d9f271085c347ca34c649c452ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Clash (0x4000081800204010000000000000000000, 0x830281d7cd2400000000000000000000) :=
  check 9 7 17 0x12afb3843bceb3e4e21f327988870f94692f2f7097492838b95092452e7791210997bedf26f06f7d92e759f277877a6c871f6973e65e7489b25ef93acaf1110f9589b75885abd2eed038a54d60fef90653ca55360de871fd524ae1606b7d9b4a9708e126c8712f8892f21dc2e51361bc889c2e543aa48612d25b2570cbc41dd243aa44be2225e8726c7f70b9454888c7d0e3f95e01955e4198a22791c4874d92707b3c9c46184a54c72307b4686f549311fae13bcca246e172875875cc6467920e48e6329137114a80eaa92568b11245d3030fb728329d5520db25395de217110e137954a92444bc7e9c26d7c825df6fd42d166525e0a359889172072370b950e20e8b097889d4ef045ca522657480c25f3a8673d90f310aa3bceb2f8f6714aa4c3e6461d63b1da222fd7293651358714452d103474ed28954a8891a17598884b616fd70b950e1da9111d889d5d24a804783a54c6af21c6f0f9318255f2634d8f7270eb83c2c888e981bbcf2076c2cef9287cc8e5e094b969687081c265276a56a27110ba281d74b3c9c52f928fd10f939faf9216ed4acc4979d24387921df242cef76a4477892c8ce540d0e35b84cab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Clash (0x81800204010000000000000000000, 0x40830281d7cd2400000000000000000000) :=
  check 9 8 14 0x438ef4c52a3be3b0b40c1c287216e52a415e9585bb42562e15e953a6169359bf43f525599de2cc45e62ed4a8a107ea1d66e13b5cb0907ed2566548f90f92a65eed3f4458fd77ba4ea3f43dbbc285fa76a12b32121f691c24f222c3ed23849e542f992859c24f910991bb438a352a1fa495f3170b37783edf2599e4e30910b779fb11728ef077a4e061de7159a54919261bd361f70977be4425de81849d55257c9531d057a2d2a10ef92a4de1037c8db2503aacc8ae9059bbcce40c750be61131849c48e9549bf422ef90f6246791ee1261a0859bf4b086f27e9307b2cd2b5192c24e2e512343d0e3f64a1278b9fa48d1722e6184cc420f0f20f0921f252a82cea3257e9c52a12538c5dcaed32ca4778386068b1b63a5492a10e6f7e82fa55da0dea1112e120efd3b5ca18c3a4f6ef0d38388ec1dda7eaa41df0931a547783cbbe12425f67e8fd2860ee52b88b11d819de6d077c264a7483be126334dda9508b749077eaa424b2341ca1848a176b94cb1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Clash (0x81800201010000000000000000000, 0x30281d7cd6400000000000000000000) :=
  check 8 9 16 0x338ea0ff85c8490c463e5550b0703a95cf9839d69b1317d90f4b5f21f671184116711865af983a36749941b491c065e838959b421d0b3990620dd651a070788a3429ca33281c2652e9470d1162cc8d439470114e4d92b4760e0818ea2d66e94284988da14459c4ba65073469b41292e97c8d237034366280c1c1fe3fe1b3111b113382fcc5114595ef904285f4995f3132a22b34abf40eb88a1ca32342354675484853e84b67f070da1c60e0de8106f87c352d599d41078da461a1370b41e2290a15d23fc1ff071f29b96a0c20e5588a352aed24641d235994e2524be221fab37091a7d4383ae52650ed3e9c410e3aa0cfb11385462347d025ad383bfc59b848d444fa870813e87ca9cca46a8e022cc710e30d10741c44f903e4ca5d48ce61f208345cccd309321c8326cd32383cb5fe8689b88c052ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Clash (0xc1800200010000000000000000000, 0x30281d7cd7400000000000000000000) :=
  check 9 9 19 0x4f51c8c8b1de2bd3653bb4057cadfab3829bc24e0e34c8596707769fa06f7cacc59a8c0d327be6425983ec9f2185bb4fd92892bb42470b34cfd1c90976c1c0ed92c850585bac495da1fca326dd61472548c933b4499e49b8398c21709414fd37a0e9190b41d0576accfa20c3f9238fa8d0146883c15210f946c8c3f5273e845e0f093fa4d2a0fb41bf409b3c9bc1fe16ed92946eb21608ec94fa7912b7ec14de24b0b76acc495f63ac8ec94ed84828cfb254be03239b9cc385f2828858a375c9449612e1053b865f053e842e4a7d425da23e2564af925d0b7e83e50940d468590b7e8a310b75c85da751da1db258590769883abc97085c060e738292304997c154beaf839d6734a820eed12efd279c49b519f68a47420c7f26e4a47547232021fb3d1fa45e724d9f60a90a3a89051c7485bb64aeb9ba041f60a7e84963a469417e9fe0e212fb9184861681a12469fa21444a3429d126d82d34de05f70c147793d38427ae133a8e1229c4d9c33f41e0a7d07f29c5f1379fc152f9e9df1d047512a341612fd40885c949ec25db1b084c6d078e8769fcda106ef41c3be364760ed33e822636e1136ed03ea263627a8925e3e2828383bf447c235071ba9a064f82812f098fb85214744252ed31364acef3da471b095c761612380cf40c67d1b6931d69c1cf227f2148c1f4ed1df093da4682c6cf90f98fbf42831b82846d1649ccd2f1a723848808fa6d90c1d2a0e197c241f2fd0c6a799c7c709de22431c1dfb1b1de46ddb211078da4681c7546ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Clash (0x481800200010000000000000000000, 0x30681d7cd7400000000000000000000) :=
  check 9 9 15 0xff233ac0f2519d485a2a0b0706f2bc7f7590b8387928c42dd7214293f0fd5199c29cdeaf3ec944260a43c21f2585c84e942a2c51839936a31e409b84d1663211fe6d0a3388fb90a04ea051c5c37a2e4a53869a9c1fe2f2540d14699faff42be4097858cb253e89746c26f3f8eba437890be5024d8db253a8e903ecbb1b98c84f920442cc63a4da25d027cc950aef0af858a308192c84ca4941bcaf39a6c95bf60a2128b9ed071f43a612828937c9948294610b92abca39090b34cef3d907419cc838672be4a20e92c2c9b8287799c9b1b4977487799d46813a8909bc3a5fa3bd0b908d328df2731097483998dfa495de212e9699368142acc2670742cff988fa051bbcd37f8f983a2f2900ff31399b47f9ee361fdd32103d99415f0b41c8e41cfe7336c945a04ae36ff9490b92a0a83d641de579961646e0f310fe3d9462cc2b9b469bf4e67da581ce0b3d1232b8411f5078d903250658590b41c77bf63627b1b3f5ff314284a5fa8dcc4e901de5f42c6c7cbf662575d2652367e95e1fb297c8fd59c1e1295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Clash (0x81800200010000000000000000000, 0x34681d7cd7400000000000000000000) :=
  check 8 10 16 0x8397426cdb0307341cbaf928c4ae3e0ba830aa932f895be55e0ff9e93448493839d67f9f4fe0e959cac2525d24c8190a3707859030da758399f4838397481bfd1a9501093abfd463298df236826cdb0341c94be60a05f459ccff23ae900d392ace5e7f9ccba82be49b88b34d6624b073e49b82724d45cae7a53a4ab38287b1f27f25d4641c43d25426823be3ab374a050a4f410a8b2e840e9a857f9272b1299584ccc72b40dfe499b41de959cd264ad3d425fe10994d1c9591b81bfe627b11b204ff3185f0d3a39fe7f2bce64988124e2e206070720a20b2f2bd1f3989497d2610b2524f0905194f1f2eca4214be2571f33a1257c1502b30b32be2e1167194843cbe7302fcc6521fda709499090e25521420849cacaa579a61667512983b4e12734092b04194629b3d31c26671f7fbe52afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Clash (0x81800304002000000000000000000, 0x30281d7c92410000000000000000000) :=
  check 8 7 15 0x12b2ecbc1452220f113aba4a30329c5461bb1174c0c376128ea1a4d4699f73f25cdd8884bc25173fc1c2678e870c34fa6e8374ca7584c0c0ea89338ed3852efb518889d40faed32a5c222ed48887a130b40ceadd74bbc147192888385110791a5d0f2f0fb779fea33883ecce6f2461f719779fea3175c2e50448af3abee1a0ee8d111289d5da728728869cb237fa166f0dd428ea72bec2fa1e728e5839baed438750637da1c650751ca7744bbc1d4ca7f5182abb405f7f9be3a10d888c323769d48574aa44340ef2f9d4caed3082bcd2fb0fe3dbb4750593fa1e3aa362295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Clash (0x80081800204002000000000000000000, 0x30281d7d92410000000000000000000) :=
  check 8 8 17 0xfb22ae521a8abe4378be445cad308aa2c891d4de067769d4394e28b2faa48a9117d9a695bbc40d36458fa2a499a2ced3881f7337c9c40fb7cccd0b38a2c22e2222cbf3d338109989226321aa93966a8cc8c5483a9f23e6130d21ae538bee5e3f419df6a9038c55da88b94222e53e6668b83a1c3a884c8d0327efb3882346384923869238388acd4e17d9c5ca142ed071438cefb548fb152750e5468ea891ec819fc818091a49c62a6399a5ddea31119584c5fa75818449bc0c645cd52b8e9d43383f6565f83bb5522844cd112863a893b42869a23b3385a5ddee9083984be13143507459f6717c83f9d43bd319790b839c4690729fce27b7683d9c40ef7e97ccaed69a220249c4c6891ec309fd1a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Clash (0x81800204002000000000000000000, 0x830281d7d92410000000000000000000) :=
  check 9 8 18 0x22a28612549d5d251bbc0ef9a9d5d251bf43be121baef5188ab752a8d1ba42422d421098ca2b0b6eba5de11743c24ef0284ceef1bc872bdd30b599150718abf43be6617dfa1c62b0b048e827530931454e3094abb41bd66e1071839f63edca0ef95be4d341c3755e77bee2e41c3e60f0f394152716e9fd0e3e420edd7cbed4615e91050c55da22a6985bbdd20c23d9fc870fb38887348690b6717c8348e25520e84984153152e8d25b76b7438a352a099bbdcb090e584a0efb0fb939155488aa132577be4384fa1b41b5fab307ecce5ef940c3ee5ee5389071dab340c3f65ef948a1c3f4599076e85f375fa753941deb33761287a0e3bbb4c23483ee628b0ef30833bbd663d9156ec24309ba69a0efd0670ceaf6ea3407b229fe1234a620bb2f45be42cdfa7d8ef1defd48d313ee2a24afd87891cc426b4399bbe1245c91c24b326cdd83bb4e2951f237483a12f945ce57d9372544b9c606212973748bbe43a9193b8fe13338c55ba1c42ec25194bbec254f63b83b99ce54bc0ddea304a837acd0f7ecac45841cfe8791dfb030953086150bbcea045a462a59bbc4ac1ddae932ca49a81c4a93abb646395a6778710e2a92343e4e3271179aa4eaf0573889188bbdf63ad2340c448be1117cc8c2cddb0b0fefb3887d9b470a267a670a9758195d6919de1e25ce5116912a4ff07021331388a948cd5f21da7cd5df72f4385480fd5999652750579d4caed30cc420e6584833a0e65598f60eafb07745907919d67d995f22cc456b29885797898d460e657684255e89469c40ff2b2e8ea768f60fe3d95c164fe3aabd1b114a88d12a7b07738a5c92a2270a120f93299c49d2f31a5df6ef5183a895c0d171104ac2e2211585cdcef48bb5d30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Clash (0x81800300002000000000000000000, 0x30281d7c96410000000000000000000) :=
  check 9 8 16 0xe3033bd0503ebbe1a76a5420a8d409ba1dedd59abca902cdda5d046c5d021f421e7f95bb52a598752161d4ff0509f9fdda95729ed4210e25a8776d1421a8ca1ddae52555239420a2362eed05d82b95021da7d599ec9557c1c1f65a7282251a4299c80b95521528d3746eacce5578dd0dd779528d34d421ca7d10940a14204e172aa50e212dd11b030fae504ae2f0740abc117579f4f6428552128585a06b38288bc1c252d384845ccf2b769ec28444c44ed33aa44ac82c5e0e0d384c5d12af0a182884a144255e185de674081428121e666776acd2afd084a05660a1212b37ea05110a183967054a84264b0511d424eaef0faaf0779e4439850212b82c2cfd3bd0a24a849554257acca96e867216425ba4b84b9bb3357bbd0d0ee4360e12d88c1ca14a9baa92124150b48884a4426b238499c4466696aa4ea10e107075797477a0e674aacddae90e580876c1484c8c222953960b170ee3b5ca4a9520e554a0b631534b8bc1dd625c75bb49fb7441cea42aa42b8578b81f54da1c848bbb60ee5023c860e957d80cb05758f6950e19f8e10538e9d4709f4e21072c9450ee520a2427d3b9521dc4fe0a5326e4948294e7f090ca83888cde4291bed02dd8180fe7586bb481883c8cfb3fa548383b60e4b8fa3b918fd81891a2497153077db95fe0777292a893b4dd094c352a0858ea327e9f5ca2228ea0423b09889d5bb03013329cbd02756e92a194fe3b44365288b74e54bbeddea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Clash (0x81800201002000000000000000000, 0x30281d7d96410000000000000000000) :=
  check 9 8 16 0xe221aed4da1c8921a76a544341171d86a1c10eff97bb4ea03ed03298a9b5ba00be6594cc4eb0d3741765a25a5d8691710e8bc844cd164ae2e0fe657dca50d6ebe41153991dba252dd869fe37542ed4a83761a8906ebb5368721a0fedd435f2435da9542c1c1fe899e929285ba0ef8ba06021c42162edd08897d16475ca469ba8908d374cea19591123445a85f64541f719434e2751da1170d599ba8543822ccb312842bdf7110394af95b762e07f83994a145a06f9142ed0435baf9459da85095bfe220eab33e47cb7437469779862e0e7110dd7791157a35f60ca0ca45d42412ebe4751a43bcee83a35160e67fcb48d285da674abf4065599ff1d4586701fe6a5132a2c876e92a06785a0485c340beb3408ff05f40acc9b31869c3c878deb343a1441dfe869374350e952323bd368392a107474a2419c469a8502087d44aa489444566e9ac661a08e944e3231238ea8483255fe7576ba43eced3383abb4e53740a715468fb72a2422ef9999f66ea541f6e5142ed3a8956e9ddde0e583bac4a5f209f9c6530776b7412add7d87d99dda48c91bb40e2752568b1772a84fea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Clash (0x81800200002000000000000000000, 0x30281d7d97410000000000000000000) :=
  check 9 9 15 0x17c217212fb74ff1ba3e4e5769e44691703fc2e2a84ca5ba1fc3ec3d094544551a85bfdda950e6859a608d40c1439a54fe10b45a548c9192f895a8695414feed21e20a8b3e43b4eb8b916953fb76521f2ed0ed4aa0ae57f9ec07192a2a8b425021dc5f12f091f2d33a81ecde8b292f911223b3132894cae2aef4681dd1a213297c9cc1f7093992e33a05ba17c409fee51fe8d08d398fe3ec849fc8b40b744bcbe22f2b6e843dbab340e5240dfe7b8280fe757cc1c41dda408ea10739d1419613293bcbc1db2b39877a56ed3f817dda1fd1b29043d665f949ff05459ec266ff31a2e1fe3fd1a4c5db15256699db170f992877c96528bc265e020994ea1fd025f3fe0a674abf408d32be4455da2067d95e0e7ea56521078b8eb84a54a1a46e53982131d9287348dda40d0748dba75072ce62a7c8fd6ea028d03ae52dd3f6123f47eb75f61d70976a550212a3b495374e64099c8b8f90754665f09769ca6e9dc12a617e81d63a94c94fd40c0c0aa651156e9f2449ccce0fd28c5497374fe22eed3846e8fa729fa810219948a9f49576848667096eca4eefb7783bdda811fa225ca4260611599cbcfd77a34414fd849da7da543edca12afb839fa7f03ea0444a0ee53aa5dfea307d4089293545cac4262a59c0e0a2cc41c095338f72985a12ef3a9cc2ce124143f6528b4261e2070922cfe10b849f42572933a2dde816e843e167f9f41de120dd45915699f6569520e0ce6f43c84a54ca1170f40acc45894c3c2528b3bc56564543dc3da611593cce122332b7f81ee2a7d1fe37686254ce630973c83bc24e23fcf60dd319cc6e966813fcce7585bbddae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Clash (0x81800204200400000000000000000, 0x30281d7c92412000000000000000000) :=
  check 9 9 17 0x1094543edbafd1531d1f21baed8381c4c6f908738b95f612a7cc1c255f2375cafb97850be4a9254fe053a5e12713741ece26ea54254dd33aa40539450e4b93ce254b9425c913885499d42ef32ca4394285ca4a9bb071da1c2875481f5426312318c928772bec445ba26a70925cb031ca0dd7295c957e843aa421dba44b95f72f47c9e1ba6108970831a24dd50b941c303448a16eaa4fe12406338c5542708ca0ed259c5116e99c7091d6e9fc7b77c6c4d5093882124b21dda88884c0dc271728889844d4ea714a937254a754821271136a73192af941c12a757ec6c708a77c92a2560efb9784454e84be483a22eb8f84dc969514e4a8ea7cc44549f2e13f870a247b0919aa3a88c0cfb77c341fd4245470c8c43646ed40c48e2a86bece21c49110d4267e96cd47904d9e4e21e523155387b0709fe9233c0cfb4cc0914b9c4a18aa3a112889c2671fc7b8d83fa247b14e5aa1297818142678accdf6637785acdc3ca9cfd10d3d92e47df20ce4b1ec15d4e8708acd4a2252a73b67647df263989c447d4f1112984923869f288b844c4e2384fa224fea17287509b4b98c571ec4b87514e16a694b98c571ece33121a09b4b94e637cc452a0957c8ec449f41f5420635392d127f0a72c85a94e4b44a1d52ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Clash (0x81800204000400000000000000000, 0x30281d7c92612000000000000000000) :=
  check 9 9 19 0x5c9ec7701549177a9cde3b84bbfc5745ccc375ca459ac48a225a857729f211548bbc245fef93966679029dfe697c9161167ccc443dde22e1a7cc44f254844c243e55e1cae191c341c52e3d916ff0af1bd161c26f1dd524b87ca2c97489942442d61286a2297778af54ae45c883ccd1614e25c9191c34651360e191a66714b838a448b53bfdf241c374c24ba9dca6b0ae12eed14e8b86886a4425ceb117790d13d7fa1b157c8711da888893e9fea7729e65e0ca911ec48e1e3ed170d0ce41e46083a46667d93422a97999074cdf67129dfef90518a8770b988a24eb3856a42aa45388dcd5fe0fe5708999bfe22225c2e50dd459720ff45becf953845c3443c8b29ca2a9053ccdfef92e62216aa922cf970cf414e4f28843e4677868fb0989c4910a7aab86470d09729e3e10d4c4e248cd6469d870c35f6ff7c834964122ed879dc1f2ff889c28954891beced0ed3fcf21fe3b4b9c44cd167cc441f67caa4a24492ee172cbd0e22c41d0b86a5c8915e0b54b913337f8ae5cc44092874487692476a222124f07dc1ced1fa6c41e12af91c349989b8383f5f33388816a69998766710991a6e5eff4b9c52a63043a9c868a95cc3c19d161f28746d4e5cbfc54986620ef4ba2c14f2b7c821e1a7c9e4a945bfc10f352d61eb9888871167c8a72e50e65172b57094221a7eca424697949c422b337f8fd5cc452b030e53d81bd524b89772a2dfe21291434a1445de05392f2f31a2c41cff4bb94d623b030ff8891176a3aef0e25c823a977fcbc1c5ff0745881c449177c344b84bbfc7f92eed9889788b94f23f43f5072be1a7fa5c0ff33c243f55e630ff4dbb52e3d9c52ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Clash (0x81800240000400000000000000000, 0x30281d7c96412000000000000000000) :=
  check 9 8 15 0x1e41dcf2206699450e710713691640a9ca9036a054eb903b9c52a434435054267f035c901095c163621b019198c8b095b85fe1033d2561e829170353879087868870ea3fd2f43c3536710ef84887548414a6812a49eb4d4eb942c441ad0529901246698877281dc7e734aa06714d88754c1c1df1b3ac552c8454a63ae0a45d2370966021017fa5c46e1a12781c352eef4d8549de83a04549df1107b8184bb85de548eb25ca63bd3612e3da04ff2a60f013e8a947c10933cd51198bbc1c63a476221f4444fa8754829e364b2071177c340fb98a03351f71133844612247498091f3be1a4f7281fe6e77bed070c301549cc80899cc50d404c607131c744ccc7111238ec3444667017288ecc501099cdcef398fa3ac4552ff07dc5d033f8f64748ec45de45c8bbbd3b41477a5c7f23a4149bc7511318e2a786891c247fccc3ec450720f052224461a7fc76028144820a8124c34415029707186a6ceb22a49e1a7f8a4c5481c36361031b82820602818637fcce2289276038bae1b29111a8901445cb059f81c4d63d9162e040c34964f40d2e1ed4d3fc1d2aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Clash (0x81800300000400000000000000000, 0x30281d7cd6412000000000000000000) :=
  check 7 7 13 0x20b0940c75baa72a4415023bc21e06dd41407b95c150277a154e4a9531105d07f76a562e81802ea862f051e4f6815795307034d2e812e8ed10540c1c22e837da2431a5d2a1fe1c5a66ea1c829054b86b213056ea0425d0a3d845d0b3334cd6ef5383da9c2730b0833387f8190add40c1420dda1fc834160e1027f0849ccfeed1f4f6955088711144a0e07376c1d42950dd43a1552fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Clash (0x81800201000400000000000000000, 0x30281d7dd6412000000000000000000) :=
  check 9 8 16 0x6e8af509cc7707fc1d060419bc9a6ea5e49448ea87037496fb3f88745911404a122c869dc893187da24143071a8ef6ea2c7c9120faa16eabce608930cc43fd42809da0d27788cf506950de22c45b4cdd538ee34d0e8508cb94ca3ec7dbb47d9dafd50841c5ced0ed50a023b52a638381ff0741a850100c2fd999f6739e8613eced83a55f21de610ed3ecc67786340a841defb1fa0c03b49e2f31ced020818398d427d6e8259944dcaadd08110132c74e17e88abbdcb1708db75113862a3a840c7c3ac443fe1a77b85ca7d0ff2d9173bce6039cd4e19b93c70bfcc6fb4487d083a84a21431b449f2fd1315081fb1d25cdd12e512339872870b95124a9cc2c9ba7d31bec3e92a2326ec6c1f4c70750bb4fe0fb2c9ba7693cff1ba7d0dd7d812dca7d18517868fd222fb184e61f43eb95fe89438395126e9f43b4d21fe375225b1f27f9fa5732a0c195ba768ed969fa1f42851240dbb1d20e3610e1fe4b1f51263729fd4ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Clash (0x81800200200400000000000000000, 0x30281d7dd7412000000000000000000) :=
  check 9 9 18 0x41c46cfa7dc54119979c49eed13741a028fc1426e83829bb030730e6713765242426d0738bb5017f822c5d0911f84bf41fa5584b7483bb502f900ff7e98e66737c8fa22e7b329053b48311f6e9fe829177ebe50383a540551f67281071768812a8811027b20add3ec6c2033307cccd07a2c24dd398289ba714dd021058c9bb0945ced1126ebee372f278fd040c25d71d3e5058f83869280a244048ebf5079991f41e3681c243891b48c9b83bb441c44c6cc64d4e14c646fb7fb9411b44cd4f939889455024a87fa25151193d87fa6d131b0cafb979192327b26c97841bfc818da061027fc74fa3fc455fe4098df68972897c548cbec9b07b8c9371b769090fb9a9cc848fa810ed39a6dbaef1074a81d63b3391502237357e89188e92d1337728205bb033bc448779ec653743fca2409c2892489ac64779ecdd42b947c93172a53071317f919225de8bbf6121df1b1cb23204ff0dd9195c3e820a6ea2692839548c8ca3b06ecde92534088393148d12e57f98df620c9537412322c24858b891c25cb07083256363960e7cbf5da7f0e21fa6e9848187fbedca6e8375f6813fdfa39415502dd1ba20a5540a24375ca77c7636633f9090cae50ff17081448caef044a331b779f4f6a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Clash (0x81800200000400000000000000000, 0x30281d7dd7612000000000000000000) :=
  check 8 11 16 0x13184c5c45c1c83b741cd5e22a7134d166e834e626507b31a9cdd778538ef330a77f86e9c5026312b779ba730715794ed37cbf41ed0236884c5dba106ed28611657a04e539820d5f438dc5c45a160e083abd066ea043848141847e768383846e3e836eb94f940c1cb0b398e540e367f848c5d036e81f5030b40d067b02bd0643c6f2bce68b020e6e672562be0f0ba484263e8329dba818b90f3fe065d7ec141f2af398ee03960a8334cce7d1cc1ba72c24e67f3d87f9da631cc0af3ec1502425da69c5d032521fe76ca6626d1da1fe8327ad384916f91177c84588b399de6a1fd02dd0fa09665458ee539c41cc2367f39bb66222c8586322e653f9ce12538ff1a68b204733e9edfa95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Clash (0x81800200000000000000000000000, 0x30281d7c92412400000000000000000) :=
  check 9 9 15 0x137011f4434fa137011f50a448a707fa0512599f546e512e0fa9707dc35253fc4ba148a05d44a073f1257da5c25cb27f0f6236fb4492eff2ccfaa372ae44b87d0fa4dc04b94282a5360b340c74e3011f61239e94481a5c7712372bfe027d0ff38816681c46027d9e88193ceeb951ad44c426e631b25d0b319175191f0658f8e50678fc34de88c2d6643c14332c264b2326a19485538a347c8fa442cd2e5186548c264b0d7c8494489de1a14e5cc355225dcb2310d7c9ca549725388925cfe122f9394a912244a9c1b6363e4e5999be5e630919dc3aaa61a5a8f925c897287ec6c5382bc445d27c34153354492eb9978973fa8df625c7e87d86aa48da243f8e55396ab91118685a9cb35445721235ca5cfea38186d1330978fbe4c6518a381bf4045c465a637d89ac24a723ea91b50f91836c46070d04dc6cfb07ca2d533331847d2f093e646436060fb91c35110fa97222b551b95fead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Clash (0x181800120000000000000000000000, 0x30281d7e82000000000000000000000) :=
  check 9 9 15 0x3b5524ec8c1daa93be46959bca706ebbced2a64613b272a427440a160a275dafd9599c13b2902767b278b94f0587888b74fd29ddf031da2061de798594d0254884a0442dde12587c2d0e4ac87bf484c2e0add42877bb41c4de1c5db054ea5c4ad2210785a0c76a052a10b808e3053b53aaf127578af8381032757c5dfa1de6b0ed4a8875aa5c5a9de4a89716b010ed2d61aef35a8e4620add0f69d2d40e3054e96a4aa5c49e0a3f5273b52a2556aaf859070918888b8ef84a44eadd02ea460a9d06ec2c86a5497888712760ab581a7c4ea5a12b939091bda667040d27271c61219c83c2c41d0ad337a760a21c4acc685a5c4988309338a5e16519de9d76812e9d92c3c86a1eef13a24437c4e4e85c141de9f299054b8154eb255194e4ec0dbab1076c1d52829fa13b0508142bf4b51faef05a92e663f526a933a16216dd079808a750902fd3bc539fa9d2a43d90b4393e4ead6060fd27e073f1fa8190eef5184d4859ea1c10e6f83c74111819e44ee2e92a3a85439464ec143c814e35c5d0a8728d0211d3ca1ca750bf5a6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Clash (0x81800120200000000000000000000, 0x31281d7e82000000000000000000000) :=
  check 9 8 17 0x538a781a467d12f3e8ee83ad4828a98382164b1907d8e83da1d0592a22fd2d43f622e1819a60ceeb1a7130395c2b54964675c0435bf4087a4b4c889c2b53b6262d42a4fa4cceb1c2e55ac4e027e8d30573bbae0e4f97804099d12ed8cbac2256a0b59d96ceb54c05053f45a87b49c1ec9eb58287b07d44cedfad38f89507e891fa819ec89a068fa1ddea501bb3592a226b20e1254890edd276333b8191309789c15079791906393853b949d69c15078f8850754890a2152e6b778222dd4890b0341c3941ccea76c1507488ed4bcbc3b5ca888769ca5299e0f1f75ac41edde839111dea50753191177ad4e580841cfa30ccc2d4a599a1c25475246660e539a552e3b85aa5e765b16a1762292841d3a72944376230918438ad68e7b070c5d4a20a9d2943763277b94fa2056a1054acf4425023e9c47707d0713eb74a52767719928b53743bcfa3bd6a709e41d56a82c262209112a81a5840d2d4b2522e22e555293a1cae14a505294fb3b7e9ae0646488c2424a14b398c9ae0b1716a274244c6418e27d2d60b270889cc83a38294ab270ef254445293b928a588c64d7031121da5a93e3e3b476b94978cc1dd69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Clash (0x40081800120000000000000000000000, 0x31281d7e82200000000000000000000) :=
  check 9 9 16 0x10b4b9f4a912e9508515295042c45356e92a8109712e9d9792aed0a73889d2144e90b173b4ce1ca339ad2f058789507b4eb848122e87826a7b4ec5e4e0cf0f4bc155e0395054acfa429c4a66f02166a72a1d0529c3c12b939ed0782abe1613a6715242a54870975084e9ee2e16d4f0510a4a91109743a147d10e9540825cfb4f0714b90a4e86750c960b0f0a79490eef81a4c3e81dae537616974393a40c1db0725693858d697216af0933e9da53876cae0e9d8284163f2b0fa1f52a7289110553a2ee14ec0c1ac49891272934ec1656af3da7c20a85050c5e5e3c911828955493a679583d9e48bb844452a8baa40f71741888c5cf20c28594e4f13f3963a33a850e24c9ca848182a160604498666870284e1279850e4a88724b0342d1f8b9eca723e9d22e8288ba24a13d8a105b449bc6b5388ba333306f408c250a9c82a326b0a1309ed070a192a0f0b43a15a6a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Clash (0x81800120000000000000000000000, 0x431281d7e82200000000000000000000) :=
  check 9 8 15 0x3cc1482c0ce69f082885c2606734f94a87ad42260a11343c156ad310b4f891122936e96aaf10349833c9e0a848ef0496070b44d0e75881c660a976e96a414ef01ee3a794388754c0c37526eb00815a9ae7b1d81853a2414e832e8409ad0f3d1f60ad352a1424cea7087558824e970b384d325c3789749839a0d627d82854a4c548195629d41616970974e87554885a4448a753e10541a7562eb7684ad0b76820b192ebb5d62170557a4c4b5da7083ae730b1d6ed82a7c424ed4b825dd66f12e1d70b41506ed4eac5ca25c7081d70b26a5e0a3c83b5cb0b43a7d6a2a443e0a04ecbe3305759bc11775c650b4e813b0b37a5cd3085a4cde4bbae0a099c85d70b4242760a09737c250575b4dcab111d11972aa52b878276170507d3b92609d23d044149f0b282a937b95d62168369a950a4643854a243194f92687c0c13b0b8296a76870a743e98526af1035085aa1c2242172144ad495278e54293b0552b4cf707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Clash (0xc1800110200000000000000000000, 0x30281d7ea2000000000000000000000) :=
  check 8 7 16 0x14f053fc4e525a596c2154e212ef3865e929ac2529753a4a035c955a9741e1303097868a5829fe83b4c849fe426061db05528414caa76e87fc244c612ed09d769033b612909fc4162ee11fed383c6c3b60a8495a4144e95b0915aed09d8494e76a0656cd4e24350511718e7a0c6851c55a8693b090858491b40a9c12f095693aed3f824d5e3f852927074360a53c5c1429729d0a1e431a155b0969bac84825e5eef8681fe3993f4382a1add3ac848e186a1425e5a6e84f9fe0a76a94a613aeb25c9ca4a5793913597c843fc6e0add3b4ca10a93057a4e4296c15093b421b033a90a49448e1a5927d3a0a19cc6c12751a68932960b21426867f03ca768246d2182a4a48cff0f28513e9d86b860e25d070279a4e22529777812f29439c485708f30d0f21e5d607f31c8d29129328f3254bc255afb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Clash (0x81800110200000000000000000000, 0x30681d7ea2000000000000000000000) :=
  check 9 9 15 0x6e8ff4b09735b4c3b5058384ebb5bb1b12e6e849a5c0fead2764a70a943e8634644b93a7f92b74d604ec960aa54348c88720e8f127829fe4a7fb7637031f60718cc15d69281c5d719868699f43ed0eed5290a119388c7050fb31a323f9d424a639a88d96ceb3ee4e10e99c9492c6ceb8c829e37197f82ac9441c14184aa388fa752951e06143a0b1b0533291b82a0e86beca73fc0dba810871d4848857da5d5a1359cc644d5f6971117da95097690d1d218c7535c0c29e3206543a9e06768ed86c6c08732ce443c0c972be221d61afb6ebbc1d7453ca4a1231b12509292cfb05232ed8d84163270c34ed7dc1c8290d414e60e7053b60eeb4e8496067dc34929253b63612586945f7070f29707f3a87976bad5a08dcd63281bec0613c9fcfa0d61a5064e60e7f20ee18b89d0464c24b1acfe7d81846c9d4f4fb1975811e4d3a94c1acf20c3213fcfe7d1258ca75f7050694191177bb54a0fe1ae773f041cce32105929dc2747992c64d67d11181a1a07f82c8447e73198393576bac1c62208124caa24d5f05434494fa1cd033ac44a6206791d55a41440cea07582c86867f83bedba9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Clash (0x20081800100600000000000000000000, 0x30281d7eb2000000000000000000000) :=
  check 9 9 19 0x1c26b020dfa579da3c0f68921e761fa92ce511465da429fc21c445058db74ff0308f8b86b09710e4b9f67eff2b420e2e8f70819e72e101fe77398cbb4dd2149a83dce632fd40b9415ae135890a5dfe20e56c0d1e29a8083e9e62e81c14ed3f420d0344832bf55b353fa544fe2201f56a97969ba7693324ccf3f7f8931ba7ec0d1e0657f8ff8d9ca3b442c651b24293222879f8ec1ca7ecdced1fa421f50f1712746d197e8fd6ec0cfea90f21a4653f8e10e5709fc8f103338c287198429e48dc643292d5492b11248214f31b1da3b55319054c65cb0106776887242811fdbb113abbc418fe16cf21074196cea1fc8104eb966b1922270ab4d61a412b1b309fc8720c5b08176a0220c7f72921405192d9d4103499d4832a840907177e8fd26b192b6366b1c86908920cd224a79309ba7f11b3f883348611fc729272a8fe833a94c13b353741c289164aa4e9ca54a4c873a90212727464f25b0909564e415c24d632232e51070508f2a92d274ad709d6361db19206ef888938818c9c3612228c9c2ad929ae8220c395c33324c0fb053b4c27f0309d5c2076a265a755496c1c305466721fc758d9adfe24ae10c210541c0c612a9de23d1c23a4c11d127f030a25192b4f20e1248ab2740d065a82b4b2794b9acf69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Clash (0x281800100600000000000000000000, 0x230281d7eb2000000000000000000000) :=
  check 8 7 14 0x2324993eed04aab64a20447d3f1911f8caa5db174841d5024e84667242c5e42e50ad8b8494fe7501fd024e9d49f92c64a96e8374a34172c0c4660e3a95227c3aaa56b010818ed4acfc9e20495478834f89d07d3b62e810813e91e205dae502e8c27749830c849d3582062eed2aa7e322429f11b28b949f841cfb214a902127819f53f2513a465ca1852a0fb1920d074f903171278891972bb4fe1f41fe429504f2892140b95a705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Clash (0x200000081800100600000000000000000000, 0x232281d7eb2000000000000000000000) :=
  check 9 9 17 0x1fc10b173fc744950210f197287f3744ee7e40c6552ed043ba4475de8cb7441dc241e3ae50e98e810ed39cc85cb333e820443b847f3bdcb21374e91de0b73d54869ce423c8998902a972c756a03a67e878eaa454854a1e3aef76bfc24243cfc9e1ad1e07b83c74ed3f8d31c20309fdc296c960e7d08392c7b3fa5e47907174a830c8418632769542764a26a5123a81445078b8184f32545c0c27da1ad6427f0832421ad067d9284ec860ee14f8ed08727b4c7f16b21083bb6728121441d3d10b173e83fc1d6ae172c143bcc221c232819d985113855220a619283f81e50b517788510e11e3f93e539aa3b3b748214873f10e7f0613f8d69f92a0441447a0d0792b85118b841ea28144430aa2ef10ee50878c85b88aa5dafd09f708385fe775a91920a8ca7c4c64afd0775abbc27a7d829fa8bb84d623b4b2141aca2dd24220a614a821e46dd3f50213a6b082984d67920d3f2504494d0e3953a254ca1053f64a90a3b4b3c87ecd47d41c5c4e93582a22728770bae54441030529a163a08788a04a96ead4ff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Clash (0x81800100600000000000000000000, 0x2000232281d7eb2000000000000000000000) :=
  check 9 9 18 0x7f809da828ed07f93c15014ac5c2433b0875a8b590a2f1d8083e9215a9db4b7faa48c812f3ece56ae182810ee1999f49c899cbc9ca3dc20fb3b54ad6020ef33083a1e961fcf6b57fb94a5bbc1ca877e9c219c9d4783f4c2870d2834f823a67548f31727c23c95929840c2879fa423f5524e92a728a9429f43960e2151247ad4fe01e4c287928fb1d05ac767e48c10e771d56b1d3f5caa941491a42e101e50f3f3088f119729fae10fd7faa4fa1ca9727c8f5acecb6384fd1014164a61246928e542911205ba7d07f27cf21252cc04e14e9cab504ece62e5a874c5c4ec14ad92905709de0fe13b0192c5d057ed2c3f4792d4fe0ad3fc94fd4a8202fd3e96a7f3fdca1c33104ec5e6b192028c89d13b192b4ff2520ae924a4e841cde2e8cbf53f3b358970ca7f23a1adfa56a7c7e8359e53e328ff1709f80a2211143995de4648cb94833f5c27d13e1ba8127cfe1dc48d1780b95c2b53dc0c9084bd0e3f87f3dcec6b7ea0e107928359862f050619d870984fefd4a8ff54816b073ed2c4fcfb1d07f9d890c7c25cf70744c4bd0e3fa0f173e88bc4c089a593cf7075ac142333b08c99e7717409c2fd728729ec3dbf5ded3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Clash (0x281800100280000000000000000000, 0x30281d7eb2400000000000000000000) :=
  check 8 7 14 0x10712224e0e9d14f4664a465f6e507792b74b50f20719a95283c35015a84f6127d85ace61b297288fc24fb0fa5ac1dba8107f7d8fa2bd0740c11f8cc1cfa12e3c965f70d56824f214a4fb25081c660e107909fe12143839fd357d9d5ba07b4a83aa04e33549c408eaa95ac4441e223ec92c0c0eafb90c1cfe3ec20cef25484848409dd6a449f71b0815a87f4190d27513179a845e22890fe2229537512832d64e10749a127d081c4493127073eb7446c22c0e4a11781a4f2549a76330523e1ca798da2e8884fe2241c34102752766a7282d4c33557c6c11193c3506494838c96b17829110973ea6a3ac648689cc16368ca22891358c81ed6b358683fabd118bab5f647c2972546e1a1e62e47e867f13982a4a0733aa0a837292f190e58fa523a81c4ee815aaa60eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Clash (0x20081800100280000000000000000000, 0x32281d7eb2400000000000000000000) :=
  check 9 9 17 0x1cb19222ad02a4ea5acfe1a071969f5210917ea42950feb5829474fc1527572ccc9fa4c7f12a20ab53f85b49d2dda3f42d4fe8121a2672172bfc2427d3c90d3f52a1d53a56a4dc221ae10e186c142a6223f47fc35c2ad11154a0a415c213a5921b092227d3fad42465a20a86c6c7ec951970a12e528c1c24d2a43511768729c4849f42a882ce42367340cb67110335a0e6a1039f9447184a76322043f606213191da82bf49f472bc094c948f039fa4c3b484a74e15a8f208139ad52a7f8382d66b2502d6630992c351903acfc9e81c4420eb51e4e2888c2ed040c8e551193896d265a92a3fb855a7b20a24b0348c416071912570a469da0b07728495fa0e1908ecff074a881086a22a938824f3b38c14e1444fa531333e894bb511549c2043676712567e4f1da1cae1444fa4094cff075a93326681c9426b1999a0eed0b59692a40d0772b855a970f63fc578af12f113fdc3354255a1270722296cd5094a81ecd295049d5ead2566ae1205fa093c3517a5a55191177e88708799ab48d9d63335445da4349a919939d4244e1a68e18388192f35889117ea5438840ce25b08dc266a7691cf6439060849ecba473f93b1359cbfced35a760a3f43fe3690b844c636ed1052a49e819192428ba3705236e111b45e0b034e91904f8ca2ee15692f35081c6e0b0972a2456a0e3f4928499533f83ca5020559aab412ead388fa2067f40ad439a6a77891c34a1c8606758888324e910444ff21a1a4a0fe83939f415f273ea249d03ac868707829111130d415dadd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Clash (0x200081800100280000000000000000000, 0x232281d7eb2400000000000000000000) :=
  check 9 8 16 0x1c35b3e8bcb50ad2d4c641820dca7d2d5021ca891e47293a8370ccc0f2953084bc14e51074a9cae13e8275c3070e529a5d6a7f1fa2b46109d8ea0afd92841dca6e9d4ad252ef84821e465123add12a40a5d6a0893c8749e55a613949d37410192c750799ad6765b0811193a8fb2572888a4a77a056a1d2754455a1053ea74ad0ad84c4426b1d23a8bb85059dbf51209294ce33b0929f60a445c29511d1e4d2709caad0889fce14a81c613273bcfab54b8475ca75089464ea3bd270924a1d62224b1120492c64fd829f41fd02204569d622b56e9ac434848fb1d728495026b0d6775a95a16ae10e584823e3ae12a56b470e58e96a1cb172d5c27f839051ca7ea0b17072c74ea8884ea0e0b0944c6c3a83f52a484e14e95a0d6ad2742548e79499162e1255684ec960a5d07f92a048e8916e93a2748693a6ed1c932d95a0c6890fead1126b274f21acdd419d61212239503054441d5de7093a4143bceb410717293b09a38e94942226ec948f434982aa4c23305386922450986a7423270d267e918779c2498eb944667693b74d6510415ba718492a2831d414e172a5c385078ca0cfa2544a9fc47602e10384fa4a9035b1784052a40c9ce1358ea77038a1cea26b251d622475c2ad0473f81fd031d70c1d6a7b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Clash (0x81800100280000000000000000000, 0x2232281d7eb2400000000000000000000) :=
  check 8 9 14 0x2d407f9ead5caff4450907f5a8e51c2b53e87d2d52a42410309769fe952086b073729f424f093fe0a7087920dda9d8c8145df0d2d445d07053f4418815a9fa613b85aa540fa513b5fa7f93c61569ec3944d4c2fd446668284b66a728309eddf0d10270a23058b872a051d23a4d60a7ec9e1208756854a1dca5b20c45cc29504a985de2a952388a0cd488c14e52e9247790921a8cc164e549d5da891da0e2ed10590d0cfe4151713172bb5fa0fe2427fa392c0f6959296a811caff709054641fce220aed8c88bc15c2e5043c14833e8e576a74465da70ab4748f61c4288e29d184829da813f82768e408f70570ad67213a3856b053f4ed212e51db33125828415063db95db1f0e14e902123729f4384a29d419da4144abb4e15a9fce615a16d0d3abb4fd0e13e88c9d4ad76b940ff1d7f847a047176ad55307 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Clash (0x281800100202000000000000000000, 0x30281d7eb2480000000000000000000) :=
  check 8 8 15 0x9d819dc2433f86c1c92892ca5ca21a4360f296ea0410b0d25475568fb0fa3ec5340c0dbb1113f819034e80e33f81c95074083ec5d13204a10374858ccfe430772925222651dcd322f074ac140fb077290732809554d4e7f0749cee3948392738a04630a1a693a952a62eed03ec164e206dd206ad2729384de06756ea0410983c651334e5e15a3ed0471274a78bb94a9288e510d3aa0415d2b270ee710ed409ca4a9fc1f64ed33c8276330503ab949584a4e54bb5428f047984ea4d441e1a0929acc31782b4ced4a9051da40ce5caaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Clash (0x81800100202000000000000000000, 0x32281d7eb2480000000000000000000) :=
  check 9 8 17 0x20e8f0fa1baa95392e1c3072a41fa7d40b751f032bc49dda395ba8083962f23254dd578e17f83a5da5792f2729c09193bb4e5978ed4b8428eb2f6ec25de1023bce4fd15a7284de0b251d5ba8f07d7293a4b823b09889d5ba7ebbe060afa5b94ad0ff569053f52a25f05215ca890ff7295a97699ac869093b5ca20a49dda9539440abe2e3b82b49dad874cd5db2729c948673a84c4ea4abb49d2b64f093fdde102a73f414295186127f0599f8e54b888ca41bb113a4ee3f9d612232e12b54eef818309fc72abc93a2e0939d63a7d91bbda67b04ba0e653f83acfc448af3ec5dda2527f27efd1422126132a0e0f31113782c951f036e850c150d3b482bf408f3ec860a27eff86b847e84b62e7313b038395a7b032c5d0d3f55e894a84ba0e6309896481839ba20a65428485c282c1d2f3f24a8b87b25e325692383c0c919ba3850a12150a042b6467f0214f24bc1e4291b867e2b4dd070c1d0e8512383a5cc6ff133214dd3182b4c6a722f0720add81a3c20a8ba04711024ab860e27281449ba1078bd2ce6af7285392e5b076a24ea2150e2052e2b54e6312e0eaad10d3ab94852560e12983a05ba7f0374e581a14952d9428f5484cdbb2f02252b2f86894a5c897e825e532f6ea041e4f6247035692e14f3f7e8429642b4fe2150e75205ba0eadd2555f11091c0d5a578464fa4e95b3972b84445524be4e99893a54af3d8939d41d5529ab94434ce954484d633334b812f2f99c4d116ebb5defb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Clash (0x81800100200000000000000000000, 0x30281d7eb2482000000000000000000) :=
  check 8 8 15 0x21aef2250720e1cb073f5124bc0c40453bfc7f3bdca3b8ff0829f65e3f9fe09e7d1fe7709f075ab95a60b5276b73f07556bbc20eb59f9fe8b8fe08c976733f53b96067b0495027fc1c8645d334e91710d3aa4a7d5681424f9f9de1073f9d4ad29c5c1fe067f85093c3f666ff23c233419ca4a999460e0476b73f27975233fcf605d96aa503449f5ca0ef8ec0c47890b95ff0703fc0dca7b5ac6c219035a80a2752249712e8586ab49d778144ea42ab44452eb5548ad15b031cca90c623d3f40a4613a3ea1b2148dfe1393e92f86a04ff1ff2328c1c2766a1c5032155a838ad20e56cbc539fc29e32ef2e8ad7f9ec77856bfc8387d50cfcfe970a97f905242811058dbfd23218ff04f8cab4759aa25cafb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Clash (0x81a00108000000000000000000000, 0x30281d7ea2200000000000000000000) :=
  check 8 7 15 0x143073a43ad4e83c1483917112a782c34b50895a9130f222f1b88c355a7e8424f623c7325dfb35262b574bbc748ef56aa440870c6d6a4043f91780c14b5748a1097998fe6723dfa25d5a95082c1cba749070eb88a0f0586815aa79590f74a2efd435de3a474ab55204ae426182bac09597e967d82c1c14b96c160ee91c21032b3860e44bf4469c2ad4a8eb12a2162969518d1e389f41ccc62965f3d92b1782c1c11941d03053e87d4abf44aab5ca9322e09727506eb24dca08dc5d0983a5445e0e127074ac15d2b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Clash (0x81a00100000000000000000000000, 0x30281d7eaa200000000000000000000) :=
  check 9 9 19 0x3a43fd1f77bf47e835ab5625283855a9302527956c34e981a0ab10d61c2fd4aa94c3251de3bd4a0a590c1e0a042a4d3a588859ed4a56c1dca3bd012160a57fc751977bf6662b48507e9ad4a41d62951c258b964a6f0f60a1839ed3a54821ddf1d10738c14e101be0a9d3d8e9569dc81498445de54ab51a07b90c147ea227090b20a7e9d27b40895c152b031d2a91fe0938ca85117ebbc284e14286140c30a84f65055a38433a85fae5529f449410a91869de8d568435d29511f42b940ff819ae52091cbdcaeb40cef31ab5630912606d4892e654688bac44256252bbc4351a528729b41ae3aa543c0c8e84750258a95cb0500b71b8ec0d4a02366d35a1e06a5087549de20a8135a356b1106b0c2a543825e5b36a342226d24cd6a577882a4c232873083ca0b2b25e82c7dc250a95ca0ef43a949740bf50a1ac112fd42a4c0879ac3404398e7b033bcda152ef40d122a5d7115a897828214db03224214a6ef7ea3487a42408416568dc3dfa10f439adde08736c6c8c91b7296c2d6227e8a68c82150e81828fd709266b81a951e25c045d0a1063fcfe0735299b4977e844602ef27a10a4460621d525391c356a82a34b102a70587a14d6484a144450bf410b0535a060608135bf5dea5748a91df1138443e224887491177c35528d1173588f04796c6d8cb9493819dea522e0d69709386b960610f3692f0d77ac55aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Clash (0x281800100080000000000000000000, 0x30283d7ea2200000000000000000000) :=
  check 9 7 18 0x1629d2432504b93ab176b94b502e9627d3f91a1cb3905acb5cb4385c1442e2208bbb4da4eb95622324f01fcfaaf9c8279f52f0b82a0c446423b490b95621cc94c64972ae48c2e0a930294f3031f645e4a224ea3ed4b216e9da5a8969543aa2e859e4112fb3fa16ed21631ad52a24c2952639c5d430579f4b59cc6c1fd2641c9c3e9f68487f528711dd6a0a73f955096e907038284bc14396431f1033c89340d2a222dd1ba50c149c8e6ed186867f1ca40d4a4e84b8ff41908731399fa4e0b191261cc39906974a89320c48c3415f1796b960a294126e557882a0c934b9f44990717496430b839ec0e585c1522216951bb0520a29cb63ca74958eeb50fa1e4775a94f1141e061218c95429c7d2ac0c711058cc6d0714aa91e5060ee107053b64e1f60642ca983a75260859d4c7051624260add050ceb1b82962e510941dda1dd0785a5413528d0501117539c60a24f057682c5da141424ed9ac652b82d5c20e0a85c9e3626685d5e0e9d11a23446bb5113c8632128590b88a0eed2028d4a8511745384a656a72e9c46304066a38d3e4a25aed83c2c85a360ab52a4e68f0a581824b4b91bb5110529fe23033c81e43ca5cb53191781c452a12f0303dc44fe3093a950fe4bac526ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Clash (0x281800100000000000000000000000, 0x30283d7ea2280000000000000000000) :=
  check 8 8 15 0x49a04e51060e7174288bc8420cfe11990a0c8142c1443442506829fd0ab172c6ca909ab751a5286ea4c25d068f1ba0dd3fc0d4a214971e47f469ed023b553111ca11ea94991a58ab420a8112aa94788325cf65689c92ee509c9f5da21a1db0d8398d2a0c67f096a54c30b72a3d6211986885c5dda42c13f3dc650305216b1729115492b0705b3e8630589f6731776810cc65d0633ea04b1729051631706383a56614a88d0613fa55528f0fe1f4c622222275769755208d76c44614aab526af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Clash (0x20081800100002000000000000000000, 0x32283d7ea2200000000000000000000) :=
  check 8 9 16 0x1051ec568dd47a0e9d2a41034ebf4f61ba9d47a0e730a5254f61c27b568ad1622c5ba3a9ca2c55b070a55093a5692a7b819fc072a44fa538284e9e4b10e14eb940f27da593b0583870c1c3960e52c84374e520e9d38c14f60e30756a5c6e8ef3d8811ca56aa51e1ecef20a494e51de634165efd1332e8855892f549caad4ba9c898ed4093e1054fa74444b14153edd102275c210d2ca7562e51da09d829db4b4f84eb84154712f842e434b4fc15ca7b2560e07d234f66e964a925476816e565d2c51772839c84e50e10e1399e642999cb2b45d2a374e522e70a5553074788ba348385d40b9422e65469baa91e4103079486f70a5407b72cfc973e888a252a02063273939ec5341d3f057e86ebb50d44413189975dae50754492e22e6f769ba7287522e3aa2497394dd89aa49f07eb84fe1530d3a8549d4184cee144a555aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Clash (0x81800100002000000000000000000, 0x232283d7ea2200000000000000000000) :=
  check 9 8 16 0x23ae520e3a4ad2991f2506e9d505748749d55a47c24255fa1d2dd23c950714bab49d928144e27f2b441cfe2c55a9d23cfb2b1d207d74b74e60e538696ad3a52e479ac8287507d95c15ba041cad2d9d6128b9153a1073a92a2555b0906ea84ea5694cfe274a504ec9652708ad274e5389f52e7b1de0f6e570a0a1621d2dd7796474a7d2208734ab4fd395520877ea141530f3bd0a2a51e21f053db74e616c2a4b60e542bf494ab656530797e9ba20afd728ad39456b85de7f9ed2ea708f01e5d29d209ec14c1d5daad528a51257e9db2b0749d5daad3d9fe4e3a48d15a9d2a413b0d749fa4786b50c276567b23dba7320a1dc1d5ba5294dd2234425d2dd56852a849d212ad254f67f8192513a13b0395c144164a76a67070e583907908a1c84e50dd81a0efd829ec0a32b3e850d072e9274a51a7905d1ee4e81a760a0f2fd1273e84e9fe4b053b54ae900f4fee50e13ba74a558ab52e13a768236569f82a5c415025485497d2b0704ea7e0a09d4f95272a5c897e9050a5c5e0a3f50505f589d27d4ea7ca903a9631782b960e7107eb94fa46905095c160ee51078b9de8d40882bb44ac1bcaa38c1e0a749f421305748418e66f3b47d25e0e9d4f9ec058c165b074a931152890951d50572861254a98bc1dda2244cdda22f4b2c45f4a8950ba45e5a95c15cb073ea3c495ca9183da5d2377a0e23c266a976c1c1be0e894a83ec74548fd9a92a8d097434c677846cd62eed74ab55f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Clash (0x81800100000000000000000000000, 0x32283d7ea2202000000000000000000) :=
  check 8 8 14 0xf6fd214a90a93950a295fa0a53fc6c1b54a98c0d1f190295cb057e8f68912e0e529a5c4ea260a09f031ca2760a7682760a72ce5623741ba758692372ac6067f13340dba7684e9fe0a0ff4167e7f72a5e0e4142546b9fa06973d843aa5070dd41d3b0347a7c07b82a9d021173fa2484a3d2a06d5088b9bd3ae511a0738b87325e1b074a84092d4e62e99c1dca8f5888593c445ba72892b74204da4e9c2e55890b82c1c09d8292f073f527859ed3eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Clash (0x81800004080000000000000000000, 0x30281d7f82000000000000000000000) :=
  check 8 8 15 0x3fc1d6069b23637150de132e53bdfe03da660672a851f09023607318ec347f81c61a7b8dbb48884ca85118489902fa34b64d8f61ed328f276062343be36631ca77a649d7fcf43fe620fe9984a1a11f091157f93186842a9c53bac7b84c6dda3fdc29501dca31b9196604aa1b1b8abb4b30429dc7b8d91eeb8490d11145899bbc718dc548e9edfea3222237118682365214436c44752851f158188dc4447888c349d3d9670b0ef45e3686c25dae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Clash (0x181800000080000000000000000000, 0x30281d7f86000000000000000000000) :=
  check 9 8 18 0x11509ec44b18a8954f5db0904da841b50ab19e838a347d13d3d8438f62194f3f4d9b62b030389dd36111439f4ed3d84dc443b52ab18a9112229b2c54b050853e87f13bb3bbd3610a6329cbe10980a344dac48d946ed8a81bd11829f40de88c7e0a0713ac7d2376a6cf622e9194e4da16855981d60a2cca7769c484847e7f2782c0453881a2c874d807181a6eb68fcfd0b3d81d4f67d08753a3e77a6e461ec0b64d8f703ad94e8559c440e25306d38a6d0e0da7726d2ab124c3413303425424a84360b1f4d89512a46d366d11180cb429c22f3d8d9b47b2369b84bb6620b14a83ec2cda1178dac4999ec0d0112a2343aa6ca788a524a50b12a4d94e6d58c34348a985836c6d0b1ec3a9329b84bb64607d58a0b1b162768b1414870e28d8d94c4060a2469b769ec216ed40ca612b293d8828b1284ef4b13d4294c2560a77cac3a87b829de9b8d9b48687f4aa165084ae0b1b4dabe2a10191882a149981d1c76876a850e958ee0e30d029cde12ed4292b0b29d667304dd6e4e284778584ae5b112020ee4d9b64a991321327b85bb6624ac9a92b82a1b1b0959b4b64d8f613c8605f2da350553c0c1b51a888549b44352b4de927326e8776a0b0b8a87506d98822ca26d1d54288c0d0552a3c1db1b9181ee4e711663bc861603e9667952c841f4859dd2ab11630d8185987b2ccee589c4a582847d0b93c16029d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Clash (0x10000081800000080000000000000000000, 0x31281d7f86000000000000000000000) :=
  check 8 8 15 0x10586a14991339e9d685a3c4c606918265d72782a6c26d622170390a0a2570526c4ac9ba6c8451b951e39482cb51d0da3960a9b808b320a4151e59cac1d7059388785851a163e3f962770a723d0e0a775966851ee0a58a6e1a7110b429053bc1d62a52c0d1e26c0865393934c6dd659c144add614eeb39ac413f34c0d0e09b9386d8d9035b47e0a7b036c6dd68f077758b3779fea38688f0f623a857f881c551e40a1c26c4348f4dbae4e8bc1423a773d847d027775a8e027d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Clash (0x81800000080000000000000000000, 0x100031281d7f86000000000000000000000) :=
  check 9 10 19 0xfb277587b7f9df0d1173fe0a455c226b154789d1d623eeb3b93a3da0567011ca1629b368ba40c369212ec242e8db015089b1dc80acc369eceb4a8714e8202b3919d43bc14b111f0712e9de0a0eb3bc149980a75461325280c66f86c1533455d727070cc6020939be1aeb2960a414474e18090d07586bae0b273ba570b0a193821d425385820327859be628a80da5150c554b0347c9477847a644dac49d476060f69b23c21656eb8280a240c74f251a14408409e63a76885a060a8f105958871db054d88707575c141060b0b29d1e519c61a3bc529630342c4844d9c4e14fcf6505d60874da3ca352c143be4275842c967b3ac28dd6818290912377a0aa358c34fa0f6990ed479464c9850524a22b317fa06e10eb2626d2650ab1082985da408eb1b5621d681084c0e2e43a0a20a8bc25d6b139898bb4e12051e4c94641047c56060da852644c90a53bae0b2b10a3994628c7b4c8d20e66d3acc2147053853a0b62567336a15620b172bb4ef07b4cbfd0d0a38a84c934f7058f8eb1ec184b198831a161a424e192c9e163f9dc3692570a1a7681da7f3995476c15030729fcf6ff4ca6d2a0958ba4331092a643bd3287262e18e931053a966277c749ba3e2b0304da962a70843a143dc84e57694d09590bb4e58f88ecc421e631508f266629b77bfc1dae5438ff22e2c62a759cc3b4e68f26422e857687f8e6634c83fa1ca67b9e87fa147f23c3f915589d61b4eb4c91e73095369ecee0ed479d436a643fa1c1b4feb14dc25431b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Clash (0x81800020000000000000000000000, 0x30281d7f82080000000000000000000) :=
  check 8 9 17 0x7d3892f509524dc1c40a8c57888bbc12a854395eed84911819090bb1d06f818714460a579dae91d276a8476ab4222eb838870953964a8ec3c445ca749be064bdda6594848d4238c741caeb22d0e22e3e254de5797444dca908426272f2bdd2ed0ef4d877a6e02858758d6ed116ef42d0e10b76a255f37131444da48442d5e0ca6f4590e6d222ed748e9242ed50896ba5094143a60aed4aca4e61074acf48383be5f09405431d035a544f52a1d6459cc8550c265e88bb5021c48909ec84aa224e70740c3964a3b55a073839db2174871226027b0909a64a3855a0f7073b4878de71748811165d03ac8b2bc1e3e731be0277112216893990711274c1448c3960a709c60e41513013dabd3a9920613543c0dd2518829f483a850228c08137a6489a8e0a8908bc951644ba53aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Clash (0x81800008000000000000000000000, 0x30281d7fa2080000000000000000000) :=
  check 9 11 16 0x28c274f653c14993b42167b75a848a8892860e88c045381ecfe53a254613aa358c3474821671a4c1ce982810538a030b39ba40ff0740a8cad8b8ed20b0707f44a0ea31daad1053884266a89809dae986814742e0e7337c142e83b4d68f0ed3592b2570726cfe73368379cc8144c84107859b489399462127303f3f9b48111b19a24d675c5d3204e9bd364088139c140de730feed369d6990719589b11595c14da45c6f087cacde9b0a3a166f95a1a7383ba562950eb26c8947889038c14e69526e0e23c0f6ed47c4c76a555a15a7b2270509b22e38a26730113613b013d9d70751809d83a060a88a24a1528409cc434fe9b28450936a35883d9118992a8f2744be0e23e4a56c2415b233ae12ed04e9ed0205d23ce640c1c893ad2b0525a2548f468894ec0532e501131798bb4444819e85192d124455b158d84a8eb1b4d8204f22054638c6cad3a41d2a726ca38dc461a13b8691e4dba5118091d44436a6c26e2211b4791b4dba4a17683692aed2048da6d13094c8e909b93c6c0958bc6dd240c542362562a7f1f5d30d5894aef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Clash (0x81800000800000000000000000000, 0x30281d7faa080000000000000000000) :=
  check 9 8 17 0xbe8b10335a3c08b8b94602a309b1de415026b21c22c82cac9b38c461a0fa1bc6344cac4ae26eb01acb33d20b2b8682f9d72b4a82b8de3196d131b4784d826ce331445de82c343bd0d8a89b88c0408d9ac8f2cc347129bac3bce246cfe222ef0638da3cb623dd64da254622210e5177831c0d531b01a4da45c560621236c6dde0d2ef2031510580a226d8694c4351608777c6c30a2238c349d36a6c1470d438ae4e837c4c80a742994647c344442a6230d77a0a11f3508f2bc46071b2d88190e6d255368974844c443951e11545bb4ef0eb7295ce270c2437817e37310bf118681ac639897d1e44c0d5a8d1022251e748284da40c6c117114486d50a3c092cc536889431b23cda1128f45ba606a50eb4688d28440d42812a4109369950e3f875995053583ae7b1706d8ac150339a563614a8703f96e36052c560654c6c23709779530d29a349520a0af0f0a67f11b43aa4958183e91b030438af153884694c7d36c35de9b74886a040fe638d8a907d4683ec6d0e2a5371586bbd050e58fbad46b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Clash (0x81800000200000000000000000000, 0x30281d7faa880000000000000000000) :=
  check 9 10 19 0x27b1550bfc3f87fa6d523d8a59234dc1c91883c4c9b7f9edcb0122a2260a12a818382bc54a6c1507868224eb40c5c808812790154b9483a020eb2bc0507889097683ae0e1d7374493d030d8f825a24203159d89b4ee3f0d0f64487b20e8b2782da2552e57f845a6c10925926364da25de10d7295249092080ccdfe4e93dca0af0d0faff54a249b438117118694412e0e950613dab412a809ac80c3502202810ae4e93dca77a24fe0fe551d6951023eaa41ff078d8d64d8a9223074051375b94089438ff158d8d64dbbd1e8d0ff77846c05ca0877fc05522049686b7683b9ae2e7282abfcfe7b11f8b88fcb4ed3bbad2a0779761280c9483880a062e77840c1c89bfcef72c741d6818b92a7283950e7b7f9deed508ff07b7fbb50141420e88bfe5a20a7fc7d1376a2c4e884bb502274425da813fc5c26dfe8d93a10b1b136ff76bbc1fcf64d8485fe84bb48d2029d27b951299046c35de2a429323869feef2062a10254c6e0e20e877581c5da7f3fc870939de1a21a7f1fe0ea7f21e1a778abbc1ff0786b9441cef8680aeff38c34e943aa536076a6dde75c250708d945fe84b9542b108f7482764a7d829fe11f153941f62a2273d549da1171308746c45ca0fe43a6ddeff10246dca74c1512a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Clash (0x81800010000000000000000000000, 0x30281d7faaa80000000000000000000) :=
  check 8 11 15 0x8f9bc47e96ff21a2468895cfe09d3fc940eb113f8df0d3bc0c368819b50e0eb0d1033ba74284ae6d3fb94252874461aa91fe234ee438fe07f7fc3486a744690eeb37a540ff033bcda0ed2b9b5425488d1da03fe3e3b8d9dc733791a1da6b3fc671fd0e6d10eeb4aa649183a9fc8d38a4a048e1a7143c3c28492c6d0d2984b21ce27f24a43c2746d259fce2778183a9c438c0c81891c0c573b61a8754837c349d06b439050778ac34872a4ce40c1fce6554c9b52a04c9b67b2510e0da758ac2423711388770ee7d234a911a3e819eb27d236763a82baa50e6d91836cbc0cf2f43c6d030339fc2a46d2b9f495a685490c234ce6d43c8e2b0d275dee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Clash (0x81800000000000000000000000000, 0x30281d7fbaa80000000000000000000) :=
  check 9 11 18 0x4950120223b3181a1422b01819ca8f0714a847c55520389ddff1b48dca0e587c8c80c460707071729de22cad378ee202e510588880c15123d9b477478779642067145838663072b5ca779bc088c363f070e57fab49a4e9dc3ae228381acf66d818368d66f0712c9edca77a3cf220b1108577a070d08dc0d1e890f21078690181846e1a2b4295ce2770e28b43822cd2889c44464647d17010c210f94cc4e20899ac3603031da3b42a7118d91e573b8ed449160e30906186c048690308533c6d0e3ac44daef7486f0379863e359c420729414e28081be3e891ae1ae90c270ab52a8d24606f98ca5d28087126e94a1c48d3123e52e92b62208f3cc6c6f0e2873fe3a494534e2e98282b4d66f08f1c4da56c443fe36142873da031d0da0e26d74c14ee11d81c6c7fa0242423c879bc451b92909404ff0ff80a1e3a1119e888ba4a198c6c43bfdda6d778710ed449118095a6b10135823ce27b819e488880bbd0338888c0512870ae4b48d8087f1da8750828612889e55a7772885023cdf2598c0c0d6749fe6d256e53990f81c1c3a65a25703242ff828959cdda893ad1641439606849c280871769944051a368ee041cc31b239b48d378448749fce24860a55185da731054065a0738dcc5da225de8188f9131b2461c63e406430772bfd2a2220ee437fc1c729da952b415b0796ba552990439ec8f8188f7781362283a2c3eaa419d524c50a2a419d528f88932ef44877bfd070ca875084d41ed428f4464a8293a050cecae8f45c0c1f606a913243854a1cfa46850c951e4ebbdd2a5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x81800000000000000000000000000, 0x30281c2082000000000000000000000) :=
  (branch 100 (branch 98 (branch 105 block0 (branch 77 block1 block2)) (branch 96 (branch 89 block3 (branch 105 block4 (branch 81 block5 (branch 117 block6 block7)))) (branch 95 (branch 89 block8 (branch 117 block9 (branch 81 (branch 125 block10 block11) (branch 77 block12 (branch 125 block13 block14))))) (branch 89 (branch 134 (branch 86 block15 block16) (branch 64 block17 (branch 57 block18 block19))) (branch 87 (branch 81 block20 (branch 105 block21 (branch 117 block22 block23))) (branch 94 (branch 77 block24 block25) (branch 90 (branch 81 (branch 134 block26 block27) (branch 77 block28 block29)) (branch 88 (branch 81 block30 block31) (branch 81 (branch 79 block32 (branch 84 block33 (branch 124 block34 block35))) (branch 77 block36 block37)))))))))) (branch 98 (branch 93 (branch 76 (branch 84 block38 (branch 90 block39 (branch 86 block40 (branch 83 block41 block42)))) (branch 94 block43 (branch 82 (branch 96 block44 block45) (branch 73 (branch 86 block46 block47) block48)))) (branch 105 (branch 79 (branch 74 block49 block50) (branch 87 block51 (branch 83 block52 block53))) (branch 77 (branch 117 block54 (branch 129 block55 block56)) (branch 117 (branch 95 block57 (branch 87 block58 block59)) (branch 73 (branch 125 (branch 87 block60 block61) (branch 129 block62 block63)) (branch 125 (branch 69 block64 block65) (branch 95 block66 block67))))))) (branch 96 (branch 95 (branch 88 block68 (branch 73 (branch 93 block69 (branch 129 block70 block71)) (branch 79 (branch 81 block72 block73) (branch 76 block74 (branch 70 (branch 81 block75 block76) block77))))) (branch 93 (branch 92 block78 (branch 127 (branch 86 block79 block80) (branch 64 (branch 110 block81 (branch 116 block82 block83)) (branch 141 (branch 57 block84 (branch 50 block85 (branch 43 block86 block87))) (branch 57 (branch 148 block88 (branch 155 block89 block90)) (branch 148 (branch 50 block91 block92) block93)))))) (branch 89 (branch 92 block94 (branch 78 (branch 94 block95 (branch 88 block96 block97)) (branch 64 block98 (branch 57 (branch 148 block99 (branch 155 block100 block101)) (branch 148 block102 block103))))) (branch 81 (branch 105 (branch 119 block104 block105) (branch 117 (branch 114 block106 block107) (branch 125 (branch 114 block108 (branch 119 block109 (branch 124 block110 (branch 129 block111 block112)))) (branch 129 (branch 79 block113 (branch 119 block114 (branch 127 block115 block116))) (branch 137 (branch 124 block117 block118) (branch 119 block119 block120)))))) (branch 105 (branch 83 (branch 82 block121 block122) (branch 79 (branch 86 block123 (branch 94 block124 block125)) block126)) (branch 117 (branch 87 block127 (branch 83 block128 block129)) (branch 73 (branch 125 block130 block131) (branch 125 (branch 69 block132 (branch 87 block133 block134)) (branch 83 block135 block136))))))))) (branch 95 (branch 94 (branch 89 block137 (branch 117 block138 (branch 77 block139 block140))) (branch 88 (branch 93 (branch 86 block141 block142) (branch 89 block143 (branch 77 block144 block145))) (branch 79 (branch 117 (branch 86 block146 (branch 81 block147 block148)) (branch 81 (branch 125 block149 block150) block151)) (branch 76 (branch 90 (branch 89 block152 (branch 81 block153 block154)) (branch 86 (branch 89 block155 block156) (branch 78 block157 (branch 84 block158 block159)))) (branch 73 (branch 86 (branch 93 block160 (branch 129 block161 block162)) (branch 92 block163 (branch 80 block164 block165))) (branch 70 (branch 81 (branch 84 block166 (branch 90 block167 (branch 86 block168 block169))) (branch 93 block170 block171)) block172)))))) (branch 94 (branch 93 (branch 86 (branch 127 block173 (branch 134 block174 (branch 141 block175 block176))) (branch 116 (branch 83 block177 (branch 77 (branch 141 block178 block179) (branch 74 block180 (branch 82 block181 block182)))) (branch 76 (branch 74 block183 (branch 68 block184 (branch 62 block185 block186))) (branch 126 block187 (branch 131 block188 block189))))) (branch 89 (branch 86 block190 (branch 116 (branch 129 block191 block192) (branch 126 (branch 105 block193 block194) (branch 131 (branch 76 block195 block196) (branch 146 block197 block198))))) (branch 77 (branch 105 (branch 88 block199 (branch 74 block200 block201)) (branch 129 (branch 116 (branch 90 block202 block203) (branch 88 block204 (branch 74 block205 block206))) (branch 117 block207 (branch 125 block208 (branch 65 block209 (branch 145 block210 block211)))))) (branch 105 (branch 87 block212 (branch 79 block213 block214)) (branch 117 block215 (branch 125 (branch 69 block216 block217) (branch 83 block218 block219))))))) (branch 93 (branch 88 (branch 86 (branch 92 block220 (branch 127 block221 (branch 134 (branch 50 block222 block223) block224))) (branch 116 (branch 110 block225 (branch 118 block226 block227)) (branch 81 (branch 63 block228 block229) (branch 76 (branch 74 block230 block231) (branch 66 block232 block233))))) (branch 82 (branch 92 (branch 86 block234 (branch 81 block235 (branch 116 block236 (branch 66 block237 block238)))) (branch 127 (branch 114 block239 (branch 84 block240 (branch 119 block241 block242))) (branch 64 (branch 141 block243 (branch 155 block244 (branch 162 block245 block246))) (branch 141 (branch 50 block247 (branch 43 block248 (branch 84 block249 block250))) block251)))) (branch 76 (branch 90 (branch 89 block252 (branch 77 block253 (branch 86 block254 (branch 80 block255 block256)))) (branch 86 (branch 127 block257 (branch 134 block258 block259)) (branch 84 block260 (branch 114 block261 (branch 118 block262 block263))))) (branch 73 (branch 86 (branch 92 block264 (branch 127 block265 block266)) (branch 92 block267 (branch 84 block268 block269))) (branch 70 (branch 86 (branch 81 block270 block271) (branch 90 block272 (branch 92 block273 (branch 84 block274 (branch 81 block275 block276))))) block277))))) (branch 92 (branch 89 (branch 116 block278 (branch 81 block279 (branch 126 block280 block281))) (branch 81 (branch 88 (branch 114 block282 block283) (branch 82 (branch 125 block284 (branch 117 block285 (branch 141 block286 block287))) (branch 79 (branch 117 block288 (branch 125 block289 (branch 129 block290 block291))) (branch 73 (branch 117 block292 block293) block294)))) (branch 105 (branch 87 block295 block296) (branch 117 (branch 79 block297 block298) (branch 73 (branch 125 block299 block300) block301))))) (branch 79 (branch 86 block302 (branch 116 block303 (branch 136 block304 block305))) (branch 89 block306 (branch 87 block307 (branch 83 block308 (branch 81 block309 (branch 88 block310 block311)))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = false) (h91 : c 91 = false) (h103 : c 103 = false)
    (h115 : c 115 = true) : Goal 200 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 200, (0x81800000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 107 ∨ i.val = 108 ∨ i.val = 115 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h107
    · exact h108
    · exact h115
  · intro x hx h
    have bits : ∀ i : Fin 200, (0x30281c2082000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 91 ∨ i.val = 97 ∨ i.val = 102 ∨ i.val = 103 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h85
    · exact h91
    · exact h97
    · exact h102
    · exact h103
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121

end OMA.APpair31b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair31b

def c (i : ℕ) : Bool := (0x418003204022030801818004100200084010300261000c0 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = false ∧ c 91 = false ∧ c 103 = false ∧
    c 115 = true ∧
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

end Tightpair31b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H2_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127 h133 h79 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair31a.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 h127 h133 h79
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair31b.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h91 h103 h115
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
