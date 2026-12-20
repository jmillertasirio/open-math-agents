import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H4_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 201 positions. The second does so in 191. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair48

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

end OMA.Sharedpair48

open OMA.Sharedpair48

namespace OMA.APpair48a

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

def Clash (s : State) : Prop :=
  ∀ c, ¬ Goal 201 c → Valid 201 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 201)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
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
private theorem block0 : Offset 85 0x8048c01000 0x78140a0001 :=
  check 9 8 19 0xa310e20f3f5184ad6e8f82a8421c28e6efb47e12459a643e0e19e12b81cdd45539375996236cf58211e43c4ad0ad383ac61a1c44f656d347d0903dca5164bacc45afc69840cfc8f83a4e8186994681c5d0f47d4e20e8b1298fa5d0359b040bf4cc360e9490d51aa5fa951294a833cfaa380912079368479952a8aa5b25588539471713225d4e5b840a65467d0f60738aa273d818fe8784151f2729b0343c975880f7139eca44163e733f5660814b8f23ba0a7ecf5469560b94041c9df6975890302550b0f8691e81ac4a983886a9c21f313c881a2c9759a54bf2a5fa12ea72668191e8789da5c8b1ed0740d66041eaa8532c95629560af42041213ca053723d0d4ca9cbf2f64a20c19c23cf25f9fd073593607123cf2419744d415132fd0d458474f281435055da6447626125228e2795da856ec51ca27b170b39ec7d0909ecad2a0f71f40d6651952a10599ae7a439470d7e91340c51889a1f2b47e0aa13945992347dcb01043e0b4d95a4689c342430f95844e567f03fc4d2195a0a869130f26c243051e49b95c0cda09326e1f4340844cca80ce48945b156e01bccb0558cf5820939e840d6654947294abf5010a15b96259a4280c141a72b7e8415633b4ae1f0d082a270f12b47a7e87c0d335bb160e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Offset 85 0x10048c01100 0xf8140a0001 :=
  check 7 7 13 0x1068d86aa421cfe67a6c11aa76285ca5d6a54c4408742aa4da508222a72ecbd2e82825e8543aa59efd0a18296a27a86b14fd40843bf55226c0fec520cbe4dc8c4854e58a5c8972a6491881a5d6a82854ad4fd02927d5ca5c9e53886aa512e5978448515c9325892e92b942e52eb53f4fea30778288da6440a24127493eae47713d08940c64fd40cfaa72c5ca12f4088144a9d7ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Offset 85 0x110048c01000 0xf8140a0101 :=
  check 9 7 19 0x82a74955c9625aa2220ab52c441e1a8cae4954b840b94fd040ad4ee9543412e857e96a82a323593a4aae54613d51b040c6c18ca1a7ea229721d4e1ec0bb5b5c96a9d264a913a12333a1d5260a4c10743bf4c19496a4aa3282a5c2325b1f849b94953da9cbf3f0255268554890c1d05589bc0b98ccfdca1728ca140994ac35525aa6c2e5ca2e4f610d5cb950544992a33163608528c9717c7b4ac3417d2ab513612b3f53b162212b86a741362752a6d29e7e4b946a90875494e4ba1a8b946b97e9fc19416251d7e528ca428dc1d11868426228dad4b12e40469ce6e4ecf5214a8da8cb060a093a5a54b7a2ea72842054221d2a3e91a18283a553a5e94eb97e84156a51c6c46d725ea2efd2c482a3222f1946d05519325a962c172a3c4a89509542a1c975484ca1c48d0f0725d6253842858a565ca54a147c6ca704aa751e4b94ec18281966a95022e8f9ea56525ca62a7039a54b941e3694aa5facf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Offset 85 0x10048c01000 0x10f8140a0101 :=
  check 9 8 18 0x2fc2d4f61ac84832c657a72a2eb12e582449428f0da22eb92fdfa58872845dca82a556a4ea3cb93f5827f017ee54d98a4e942b52b82d5028f0429f5fa5aaa59e03b2fd2a3b886a54892d5528703952a8c972c143489a3845c4c4cb0d58827643055a9fa95679428f39827a3c8511295098a3cc52e4c17284ea3c9b04c9b53647afd2ab5023d9e60c1448d7e20a46b3d1e419370d4a84da64bf23cc172ac4728511948d042a1cfa998684aa6c4d92a4ccc412a4dcfcbf438ee8bb3dfa44906a93fc6c09547c352139823e1361278434fe6793e2604da064b090a75e9031933ca913219e9b242995397258c3412aa78684abf55311018b499ecbe1a09553c34a988a3203da9e12bd395832309558825563095e95210e43079f8395070d4650941442692b510111eb17289d54a6426552fd20a415192e5ca1095ad257ac1314a193a5c40411f075c94efd05c9ed077ec350208d9ec979e8fa83c850101827f9f95e36479724ea0e07f8dc9417e9383ae48930449a7643050bf17e115724e9ee7e0f34b41d82fd03fa241cd1209f9fc9b0907f8d9d48d4ecf6bf6483fa5c4489fc14f6bf275730d4a85fc1ca71fc97088ae52eb502e50a4a93e7e338954b8fefd54860c6c9d43425cc13ba546092eb929c14ea986853063538d689255195c8e60eb0d236c12d49d11b3ba546092eb90714b8e6a727cbc05960c6caba24b126c9724ede2e444aa4b13043063244a344167254ad4790b98698284a5e7e7f0089c94ba6397a5eae8ba360fd2ba05828f10d4480ba574a91a82a02409ed6a1f41e50a1239295c7f46d2a7b10d428e63e952895cafdcaa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Offset 85 0x20048c01200 0x1f8140a0001 :=
  check 8 9 16 0x21ea70975991e4da0e1766b959a68d952053cfe528dc0ca934d0e1078daa57f0d13a25d4e5d91e4d859a04912750e5497f0129e32a56978e621f2f40d2e10e8d5496610a72c7c2574d3da0e0ba7b4b9672f0971ee9e8fa360ca5d83a1d3ab90978f84d63e379ed2b94a028693303da6e1a9490d95a66a1c3c8a93626e1a80a2e95c0d4e1d40cb0d4ec0c41d0d47c7b38a2c97041cdf334ad1622c22e670749d2e81b056695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Offset 78 0x1002460080001 0xfc0a05010080 :=
  check 8 8 19 0x40c2062e13d20c14651e49b2163e84a06a7020a979dc7d2ba490281acca9082c0d6e5390511717598255a73f25c20a7b4592e8496eb38f825e3e8ea0a4996eb3042a2e5e4aaa4a383a8410e8554836a7a6994f3f0829ee769772897598047e7a7f5b926511bc653db94094a4ce74d3d982952a481ace56414524e6037914f27b304a32865242a544392aa91b60eb9069d6ccf49d0743d1b328853957208f8dae507a4a568484be3e879f49b016e4f9e9edcab929c9385c94606b335854cbd2d4a407b8da073d7290a83ae4654382e65e51234c94b5275182e4827b23ca341ca94ac049e6ab31cd6529388d208b9ab3d52654ac348fa060a9a9c7d274cc4ce3b034f52e11f999a7178382771f83ccd2740d6701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Offset 78 0x1002460080000 0xfc0a05010081 :=
  check 9 8 17 0x5914e08b2fc6d7e6586aa421d0264822e973141e0604d439365bc6c8141ca320ca754a841e44790ea129ccf0cf53a0e88c350202849f074092ea329d2b416060872ea8451943071b4cf54ae44cc34e3e81c352b45d4e20428d03014ad070a35dc0d4217703086a165e3ca9d720bb50a2ca7081c062a0ceb929d0a4ca1c1ccb906786a0c4b8d886a15492650145afc4062a2054e5f845c1d42a3549828d01a74595a14be5192e08547c6c9307b398e23691e8b0f6a35f84a4f64ca2c975988d03fc6cf269c953d11b678754791a1649723e0f032763d91e03d8eccb298184ca3c810d38b9fc097174548f69a067324656a720683a3e12f0745d034f4ca20e4ae3f3340ce6206730652da5d02b36083ba8c7f19467883a3f334c8234659fa069986a522fd464ba2c17ca143843a84654590626c8b86819f45acc342351621e652362331525414c88bafc20f412348b5fb3d471b54810398a3c7b20d0a5492ea104acbf0327e9760acc11b98c0cbf434f611f036088d964854950d24e0ea35ca540a3539068d085538835f9945190e1499796c2665a17e8da493688c6c51c0d9e08b95c7d667d8684bd9e8140d2743cbf2cc08d2ecbe770d8080cb0d2ecc422e3e11f459366567a649700eb315fc6d1767a8d2a21e0ef1b5192e08ab72053259c940f31b45c823b899a574510f1cca54e2231f59a55820794990e8fb0449847c6d82a32a4b30d38f91d81a4e3ca0a970959ed2620b1f40d2e8b83c9ed4654a146d0d207f3dc6d172fc97518c159a5572e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Offset 85 0x80048c01000 0x3f8140a0001 :=
  check 9 7 19 0xbb62a9c49e06b514e59ae40bd4ea2c9b25d6a59a0622ed305cc767691a1f033d953070629034e9ec6b5c887c954e4d822e071111587a6ca12742057a4541c6771d4e607075a97e8f04cd163d93682cbd6a1672710f92a0a5997684a66b508b43d6a53976c58b809da2ad60f1d8184aa9c9722c22d2aa92fc62aec22d2b2540c12aa781a4e59c461a09759a7433e1e12e813dad4a904eace6687a2c48d6a53aec8788fc8ccf2cd0943c8f5ac944b846a2c9b54847a346d2549b2cccf5756b1172a6417327022e5e55549a69282fe132344d1140cd364a0b0d4a848d4f0d4e82ea5ccf2540fe8123e2a11540cf59e3da0e0a140c547b2e48f08d474a993a1245b3d075f9a71708f458b913b47c1d098e93b035a82ee1a4d9f4752551505fc4502b51dc9d04ece632b934c07d5a91b394091e869724ea1245422d525cafe6669c5c0cf5fad67233d1e11e7d5ca1a4e83d91647d5c9d97c4c16acf8ba324ea468a83eb3c26d1ab588c0dcaa30113274091659cbcd340e1a09b8a93a1431589947035a88ac3cbb26423b074093b036284ea2c2ce7705166bf26c2a62a98c3c51c0c1469e518fe8f89126d7e59a0687c8dcab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Offset 85 0x100048c01800 0xbf8140a0001 :=
  check 8 7 15 0x1354790e839b42773d89a0e9703ea051e98a8d720e620e8123546439664b8b10589860e8d98a562ab502de268b2cd3a05733d1f1b13a23e3659a229bcad174a81273759a7632067c4d2b3d2344848216d669d29d730516a44c5391e3991659a54978aa3a14e09747ac4b329c734ac566202267ab333a751329d17047a9cfb1547632bd07d11798c75114148d05d9be6e47a9cb34488dcac89851d66368b927054a44ceae1468d1b4a788cc5494a84f4fab510f89a62a746c46d1ea308da567b055c8b91135c9763796e8884b91f3d5e92242a0aa71720cf5dd7423d229e9028e964fa46a8e32e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Offset 85 0x500048c01000 0xbf8140a0801 :=
  check 8 7 18 0x226b3090a153a54ae42527902051f67288fa67a8c21d1e1474767a1f135088987b43966a125c12d1ea32349d5cad4059a067b4546c22d9ea3073589028892e8f2152a12b4a895d351e519025ba733d11d9491f135082373d3d898ac51e95224a95ec542a4b12ccca519720a32c4774912b909627111ab9194ea484a32c4b942923257214f42468543ae42528f21d3a5492eb15e8378116cf389bd3a5c9226492e4cacc25ce212f3b4289b46932b128c0b28b3290e4d81666595a2d1b26d3251aa52b0d0216271d03dc750d5e92a49a75720974ad846f26c142794793a45c37a74a125d164dc74226a1459368d84e67aa125d1f155a84797c474b94ec8423b0f1bd171326d6ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Offset 85 0x100048c01000 0x4bf8140a0801 :=
  check 9 8 19 0x9d13ab54c4102cf8c84f6333f23d72e50994a98a5c828d370d314958a89b254b93d89b08d728795c93a64a8c9944810d54a55052ecbe8b23a0a94ad861a9ba328716a13a5a9350e4352a9b062ad4f22860a84848cfa8722cc51ec9b8691299013a5172ae4f650a2a4a89d0f6b9265152a4c9234b52543951a10ae55c9326493a893fa8e7e0f69d2849b0b58aa8c671cc23ab52c66217a5adbe2a4495c26d6213ab9448be368f612b3128c9b4acb95a9fc434784756a4acc42e53a135acd6d2b54c3513032aa4bb869125a94299050a553a0653fa54770ed6256d151724ac4c0a4a85170545521aba4e5ccad6a8f10d72a0a152589f420626a102bc55055aa1a959e815726c75caa9448b18ca8d9f1b0a309faccf65183da8d7267a361171b16f33e36990a73fa8d5247c35154a846a8c46a5433e2622d2a8e833e369544d3233ca726d470d72844cf64ca124d94628c7b2a46921407726c767b28e9a28c9b46a2e30952e598a541ed464691e4bae56a11611a8f2547b4da264ac8d44c854749b4cad407b9f9ae7a8983d9552a09746a55caa762c440898dcf65609fc6d133d4584e6333f5982254687a564d9928b2a4b32c41133526eb28ea929089fd251607b2f94f3f59c14117054483d9f4a92e46d2c45f26e7f1b868899131373ca3cb126d0f2a62a047c54ae5dcae0a51a12a15a807b279f49b9f967190b1414e25480f7053ecfc47ac4a98dc340853f9ed4658a1a02f9ec9f3f4e95287966b9444b572889044a2e9a9d24ca74549b23a0e53894f29516569ba324593208ca74999ecfc8f26e3679087c546d9ca231302ba3d0f4d889a3d3f43d19475421371b1273893648c352144c2be7ba6a7e8b4e97253c158ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Offset 85 0x48c01000 0x1bf8140a0001 :=
  check 9 9 19 0x3fa6449ac4b925ca309987826d0a8f1ce3611b38add3a16a0895b975331b25c46d6e9d62810f5d99f598d91ea111e41d8a0fb1b51819f2bacc6c8f50ad419ea15aa32839269d8b8890bb44a64215120e64b3893289a761a8b0c1698127253fc4e4e0995a9a7612c442a74c12e61e1627f34c994448a90a9b28429a7b8a90a143152156a4ea2e3617e8503d99e85a6a0eb528cc1026aa392ad443ac4c58da8a731074c91b58946539828f10751962b9146049cace64bd260e1272b6090a9d90812f41e7ad3a29cc4585fc954628c992356a07360943259aa231b222284b16782c63651cf58283a3c2156220e7d46d4687982b90858d9218392608da1d6251cd4931464392687a42b960a762e10f62a9c20d1e43c10a87acc6d3b25e0e093afc9c0f75ba4c6d46b901fd1f1b6791b10ad38392e4cac61a95060a563e10727a751644c1214ecee3ec1445074bacc2cd3a22aa304ad9e8f5a962429331b24c39893589664591b5194e4bb05114a89fadd1b10a46b063221ea7038c6cfa4d94e4593222d66b710a07f26e7e6d5b926b14461a11912b43e9a8f20cf69d25e25e978980bba49761b3f0bba4a2636a314607f95a331b4e926b72cc29c10b352ea5cb78fa2e5d9464b53943e268db0572e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Offset 85 0x10008c09000 0x78540a0001 :=
  check 9 10 19 0x3f43153e479fa499cced19c092c9c93a6489629de1a08d38a144347346e0ec54f80fe738d91f3d046ca415ce71b95a2e90b1483bb44967e04397cfd259380ae4d3dc9493c1e128883f8ae7b23c5f0ae49e8ea593e98a5e479ce370d4a81ae0a9d06b1fc93039a66364e9263bc5e7a07b208d62541c771fc20e4f4ace60fe89938ef1742407b81cfcbe107398d72b34d3e3f93a3ba4c9b86a5582a3028e6b2f448fa0aa329edfa2741ee4ecb76a4a40c3f88ccfe06cb43d8a23432e6a11e4ca260a76a74fd3153e12951c8d0d27410f95c9503405113f81fd3ac50fe9b519ec0cb4ea6f3d93a0610590b2dda10388a8c9134c9d86a240e6a31599593a3d8de3cc9d399e925102d343c7f40c0b66f4e9468b8e628d263fa2413ad31fe96819469b86b052aa713a518a38193621e0e7256991a3fa640ac20f1b2e9cc4f0ba1744f82a02d343c8d4ca3d0321e818ed328c14ea6c103292781e53a6b1dc732f845e369927481234ed3f876a051ea34a8ed02748f82a54c59f9b44ae4e2372508d94a36c51c4ed51a070703c8369fc57829033d2349d4aa32c14fad441e7a1f46529c4f54e4fb2c46ce63f80933bcfe463b009e759f97cbf1dc1ca71fd461470765a561a1429d2141961a0bf50c6e4a94c1dfa2142370d51c8c2151b9292a8688dc9446ce69551c1ddaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Offset 85 0x10008c11080 0x78540a8001 :=
  check 8 8 16 0x2349710a5884bcbc8d4a9470720693a362029713593a4d3a04b9751e9d13a6515590a3681a2413f2193a3667c1d2b05045d4281429520de36a852a08ba1502a127428d054ea7c33c9789aa4a625c11743cd52981a7426a9d13a954baa4ca8686793e37a1e859269508b93e7e2553e93a8d0583bf40cf969fe3602cc1d2e4f2c47f09f4e9471b86bb48190d08393e0a954e897518415127f28c1132d90a1a81838d1c7f1f4934ea5d3ec504fdda798c9120e63f9944d49e3691f0320d0e0e68f13d1943d0b1fc218fe7b24289a8e86a3285a1d2e4991909560a7e81a327f1058589f97c7f8ca0686926972253e3f44a83f9bcfa4492640a5c834349f54827e325f0fa4ab048904fec27d2991281a3244d19629fa86a5d46e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Offset 85 0x10008c11000 0x78540a8081 :=
  check 9 8 19 0x2253e8d0449e44fc0cf99e852c724990279235fa0863fa5e1a9504fc0e363991e4088103f93cfb0d4648f4b82461a534651ae504b9952a1179ec0c9f7e9da047c0ca325e7a1258b995fa49d1786a5404cd85230d3f4ca45d121f44be330d4280fe9927c8f1bc833d0829767a894352ae560850bf425e330d2240209cd9f03304414829728c7f9e88bc1512950f220a7981a7c13f31388fa4a8ca1944aa0432a648d4b81324b40a5c7927c8d44b953a12f39a649d086a5d3a50a0457d2f398f22b87f4ea549123404b8ff3f81cf52f21c794080999f9eec30d404f97293a650fe0fe7b81a4287889c0d214b83fa7427e5f408b248a4a9772c649f62a9c3a81fe2665538d64f90649a420889967e9724d2543c9d21e27e434b9064e9470746ca74a84999525014e6b33a361a33c234ca3aa5c9345d3a8dc4c2151aa310d4b9265182ea5c934ea36957e8234ee4197c651f427eb651a62892544a41de4f0b40d2a5182467d2253b1328e0212f4c9942025d32a9c40897d1ca704125a753742e2607529e7e5b519f4328757ea1e46a4a9520e1a970819967a13f4bc4ca343cfa85be5caa915221f0720e8d10e08f8db3d293e4c1398b63fa4a6529d2a0933ba341829386a2e08f9a9cd238d83fa1ccf45c45e6a8f81a560a1cc0653f9ed0786883c36369528ddab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Offset 85 0x10008c03000 0x78540b8001 :=
  check 9 8 18 0x12a040cf52d21a133f4bad42542565e979fa9c4e93e13a5093f478c844af49d8489d27e1a12a12e8da556a5d97281d341cd3e10f32a5cbb40d1953af48d0958197290c362285040c95f287a368ca0a10a90c3413b3f86a5d1b5e9050242854b926bd2550586a744852e81a7d7207b4ba1e40c848da4e9f12f0345c675ac1c4952e0793fbe41fcf7034bd0f0817c913087c34c640a4a80a432f72a2281a5d4e021ccee5204f639c6d0327c27ce64e9030743c27502274814f84050232974408f69d4b5ca5fa5d6a43410b0d4b9127ca36e507ca84242e54bad51b194892e8fa86a0576990bf39a1a04c9ed6a44c6c7325d074044a57ef94b44bd22237110939393f4ba1242a648da24f95fc34ee0a739a364f4349d2e420e7b5a83dad53a8682b8d649c150d5c85a9aca79797c0f6b52e8ea4e91a499fc1e446c25014151139820b172bcf47d1d48d8d88d96c4b841d263b938399ed0748e3705109399268d2461abf4a82557224ab94b9f24e91a8d8232b54ece4247258cae5094340ef235d82b9ed6a46c6cbf3f03bc8d7653844aed1a1195c93b3f03b9ecbe4389f235a838aec0fb194348943ae4734bcbc5d84e93c955a91a4ba9e4491902f3dad41f572973e412e7d5cc950d08d11a8917d762327b5ac6cba0975c96495499fc9784d1f48d9481267f2f2461a086cbd179f9747312f4d5092ea24234e22354d4947d2547942c8e36bf72824a8397c72888b2309f41ca973e93a4a90a0b99fc1e229aad423526072a452e733e6520ae898d89722412e771ae7f111074891288a42469ca9386afd3ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Offset 85 0x10008c01a00 0x78540ba001 :=
  check 9 11 19 0x1f6226b69a368192a9b0838992910b8ca23131845d3e90f4aa5c119419e46b3f50b43486c0c9b4bc0b541927253cb4ce21cb0334d1207939c9d0946c97049d2da611f0934cee25e0e4dbf420f033783d69a368b91a4bc352a9f2ec1ad1e4d847a0d2e3c81e52e651cc4465608b92761a3c9d218ca128f27c137219287103cc5e8e87a3d218cb944bc38a6d2b908ba2ca2606f174572f3293f0d4286f06f4280ba9715cbccb0d4e89710f889e4b4a32850bb8ba1e0933ca3c8143e32e5448448ca6f1e425e89868f292c3c0f70f948879ec8f86c0c88884c951140d0f32a928683d9953640912974aa9c253471551bcca3e9d404b9953a8f26e8eb524e3216b091bd0f2132946437c6c06f4aa15194b4b59393f0f9328b2954b92607142a4c97425768f9282ed0a9326dca093a3e5e87a747d12d48c9445e6220c515450b48d2e12f254654e2068f10f2da4d1b34cbb3886906f2ece269a4c913ea1420e931e84bc1d1b555173289746a561ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Offset 85 0x30008c01200 0x78540ba801 :=
  check 8 8 15 0x2373142a0e9f2ec539368393e0989950aa725c42aa49d4382749fa5cbb53953611de260be8513f43cce8daa57f0d026d4e9d13a8daa662226a711197aa49f4bc0410b69a0e5f9889d4b895a750d14d399ec9b0f61027b4d91e9753a5407995c3c2361e819ec5850a468f2975384ac340e6a724e5681c3c2da79728ca6d08f8d847a4d3581896cd4931946f6984adcb3108595cbc49a551321e1e7b12911f0b40e9e3286f093a5ca52d4be1e0659fd8626971314286f2150d4ac1d3a12f2f21c93046a1cbe4197e36a1552b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Offset 85 0x10008c01200 0x278540ba801 :=
  check 9 8 20 0xbf4aa1d627b1b4891193b56a4192a5da6c2551217f194250d255a639a7c2026140c21a5d6a1730f40c9b20d4e2375b237190879954eb905ca5e4209753a04734c4a911953ae61e4fc9421e4b8caa72a4d392a62ed05399d7613641aa49f8d80f657539373f0d3aca7e070d42c442d4f606f48a129f14eb1255f20933dac4a787810b0b3682134739a4493212854fdf28ca7da60849950af90717ca9c9b2d57607984a55014350f2e410285a4c6429b193e92a808da41844e327d40576b526c085cc4f94248396c344261a851e4ca0f272a1572488148ca43424b54aac52e0ed98a1c0a7315ca7484a0276a7c17e735889e8cb5b15c2e66a465da37b4d3a7b01ce8f2f13842a6c634f976898d810a871ee4a809b441a5c9503ccc4898184be6271244892fda69f2e43b5120f28944e06089c0d0b315d8f603dd4cf22b18cb921e8340d2ea788a3c10b1169a361192567e87a052e2140b584a3d2a97589722e5524f88f125255a6b1045e7e9320da64453e4da141133f4f89790c32a4d3b48c065218967e8f127329728ca0687a4291a1649a156297095428e243c42e43191448d25572214b925412a4349936d310687a064d9195c8654aa5d629d09097e061272746da687aa61a23292ae4a92d49f42c07b97cfd625493f0d10f1b13a172934b8b654c3ddb07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Offset 85 0x10028c01020 0x78540ba201 :=
  check 8 7 15 0x2129527d35204bb03dcbc0739ecbd2ab12e4ba9a827a632ed5c7713c2fcfe5d9b48340a5c3b52a4f8406625d1314abb4813688b9fc1fe7e9b0fe255da81a6a9d204f71b04dc250b25e9a053ce32f47a5d1b26e020733b9b47b26c652052a9911e232b94949508d9ca4a8dc04ba25e8dc65da1727f13c8d202bf1dc8d93a0ee691fc8d4a84acad722368d5f97e460954c84ea6c811f48cae49e1195cc1415cbf1b266073f08121c99178ee4acbc8d8ae5c9020af3d1f48d204ed4bd2abf3d87b0fa81076cbcea1f502819628f03fafd2a05d27a1c7b27cfa40ae4994ba8c12e813e843d365725c9f23c814a80fb0b4b9474f5c825e5e7326c9f23c2eae60a1028d028e612593c5d3e90f40a0a20a5c1028d38a7c4f6464fa6e32c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Offset 85 0x10008c01020 0x78740ba201 :=
  check 9 8 22 0x5cc659e732029926aa30a38cb044c4da679824bc443283e9731151aa45d82fd9f011f54240441d1e7d5189b1279f983091f407367c6d0f80c5c408a1cf49b2fe6a8588f13d41e7e97a6e60a5c083ae49e5fa04731ea8c9b88c852a2132145d014d43065690a2f1b202255824299e3ea225c9027f050a053242982970968fa4b8e68e10a8493e2280a6aa3047c0485424da07f4ac2511608fad34f8146b92050b5d4b4990cf8b891c5d470154c94246a31174790e9188f6793aa18da22609720bf17e7b1e67aa3092a6c4d9ec5f28e7e2fe46809827f33c45d0e2f92e146773052b3fa0240d1b6780fea326c6d2725cd35f9cc207392ea429a81627f28e573721c44488b047b4c94251c0c979e8121a6cd4da60a649741c7d28cb14464a80a3c26cf623d620b14799e3f8d31b0d2a31e67a60a029d015d47079084e64f250a35fa0f214450140cfa273494e98246ae52a067cacdb1b23c11e7192895a3572c1092cfd328d9a651cd43f8172c127a3d1b819468392e05747cfda7114fc14a383d95d464d9a63f99e039a851f2987a4e08f9ec6c137119ea0a98a8e4246c20f198da423f99e4ba1419e398d8509b5a68f035a3cbe4b88dc1c974a88d97c975ca8d3e040a865208783a23292557290a8d52ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Offset 85 0x10028c01800 0x78540ba221 :=
  check 8 7 20 0x37c352a8c912b909f4489924cfa1fb4724c772248126d2a0224bb97974931fd4786a522324f5c9027d07f3d93e40a548f4b8205364988f2051b3e913192550502e93cfa449024a8814dc351aa300e72f86c9c4365f0f40c8f378869bc9344837a249713ca324d7228f0d23c934c89720c6528d020598c9f4f94144bd052ca32102651bcd68b8989952b4649e4fa070d42840df2828812e932498df3d43c0791bdf33d20936409f42065282936fd105378829bd364bd2910317414cb0d4aa9c0fe9b36840d229b08f26265414a74b9224c9268509997836a4c970bb8d9269b38a361a20a6d029cde7316c9b20c9a3f9262ecf4974c48d01368da693e0628f3f49d0f4952e3f91b8ba460e67749c352ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Offset 85 0x10028c01080 0x78540baa21 :=
  check 8 8 18 0x21abf032cd54727a74a901a52ebf4a8f23a83dc654e4f83dac42182e9fced1ccf210d36974894d5a641a74bb8da3c0655392b0f46d0a4bc2a495a5c3d0d4e81e50f44e62206674393e9d3681ca1421e651e493416c21313ca3e5653a74f608794a7482885ca52720c3c9b47b24c9f4e9525329c4a53a07f21d472a6c33f1bd2f898263133f92685a5e9d22697a9e1e65152bf4bbf415e568c892cad199182764676904f64f87698c9f44824c7a852547909d9f9ec12a5d4292640952896989308ba4c7a851e4ed07d04a8f67e8546c752a4be39c8c039c8c932cc14794a87e9e505429ec435523983c98d0a4f92a2929527c818da257e1195d8ff3f25e872247b29c792a49f021c650e0935fc14b224d3e44953490246599cc1525484fa2432f8681e483137e912850fe0ed89a1a7e90d7e44a552ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Offset 85 0x10028c01000 0x78540baaa1 :=
  check 9 9 17 0x2252f0d194d34042624f3892a12a5f1ee5ea301c5a66589a568781db31389949b1013ca04993d80de711e4ca4f26c2625d38902954bbf402fe8e5191d2410769236b22ee473186846a9cbf095a4906852ec0b67d2354e4990e8597e977e88d20c2354e091a7481adc0424b3b89a4610f3f2272743c7397c34fa970872562e89be5320bf3ebe48d3f480c4c8904488d91d24d320602769331b02354e5f9745fc8c992f8b0cb4524924091b1b4480432d8ecba4ccfd4b02ecb4fa4ac941032f89a5249bf52f0d51aa40ca6d4c9465397e10b7ccb45852eed47a5210951cad3d018cca3ba645943d2e3da3cbf12e26c0ca4b12a5c91479461473f918de053a64bf4ba46989950a36c942fd0a4794613a8f2fc9b45cf61069928cbf91c6e1a06f48cda3dafc0ca7f3d9f20e2655050b4b86507f5f9da419ed0d4146f8d91a8f07f4191a549f21ecf969a652ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Offset 85 0x10208c01000 0x78740ba221 :=
  check 8 8 15 0x494eabf51c9d1b041d0a8f21946215a646846a6e36b1274112d35184954f0f20ea334d0b46d424843f82fe4a7f244f617f214ba3c10b0f28f1b4784150a4ec9d0f0196b24393a5e1b0734d6207f95a74a102848dc1d31959cd3a5f84ec1d2e8f1fa8d8fe888fd46d4220efd5f85fc161aa35ca5407eb4e56bf5087f25d35083c9e5e67a3c49d12049c1e56bf3e92e4352a8893a8da8d729f0979f827f254d6929497e7550821d2f255c850bf434c8d8bf67a4673a0839c1c102cf41d0e4ac6cd350c951126a23721514bf2888dd151a92c350a17313435212551b029da646cbe1a4b6228904965281a492a12ab988892c9e1a9712b9483f542810eab92543f57294a372b92a460b64f27c91c6e1a88c1d46a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Offset 85 0x30008c01000 0x7a740ba221 :=
  check 9 9 22 0xbf83d043e867a9c9b2fcca41c3483898aee0606d69a0e4bafd3e0a383a0459e0e0a35fcd6631b54a8404b9c526650f220f0d4b8f6a312f838f60f7358192ea14085fd248305190d4249c1c33b3c6d54ae44f842afc8128cbb5085d8679954e4ba1a81088c147940d824ba7d720c406f97a9c832868a27e4f898735f84b9bc933a99ca30cf5397e217315081959f1321cbf5ca15528d1420e20f703509363ca9d0210517a9c24d358290e3c946b94f8b90978988d53a5e11a49c4d724d9423e99421d2e21c9741d424d9d412e8332880c4cfa43a6414313329724390f8387d10e53ae49b67a15529d045c42a7e37074d47b21d0f24ce624c9f0219cc9395a3c7b6992e0939f95c1d51e9488f1cd27074c49709988820e93959cd3e3b8fe1d51e4093609384c1d1a4e87f09d9ec5d1342531495a64b8102434b8f44da361ac15190f0a32f8de8791e7b21e970cf8b84b9a421f0189a530307b67c5cca06f97c3c4c4e63f9ee560fe7b33d369d08693a654a67a022906527910323d0f1fedea2a52651254a62e87a062061ad395898ca440c45251251ec350941536c15382fd46878ff0d042a1c9b369460e717838264e68767c6c21f312860e2266567a1a9d25d5207b47cfc8db3ca322294b044a61a54a2297049b3d3a5092e04d4ff4f4ec0c933d9826505091a6d479461461473f508ca37904f60813ca8c9f60cac4b84bcde7b4153a4f811b2c93c9739a069f6095224b1708195a068f20c930a143aa4974350a22f05262929e445d2640a84974354707083a1d0a4b839c6d524f849a1416d26348f30710d21a5c7f2de3f9260f2458ba1a7b51afd7295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Offset 85 0x210008c01000 0x27a740ba221 :=
  check 9 10 21 0x306a32703fa66471b09b9b51e0a126e471b23c935894e519730311b50a225388f117aea1a81a22c15ca7c1034db04998681a69338b044b9270469ce569360a369a946b94fa7410e438d9074b847c9c45caf1b08d9ec9909988a3493174d31269d9e811f0769a4d234461a4bb054612f2528c1fcf62b8ba9d4351100fe6593a06519262bcdc207119ba3c45d129d9e892c9c34d268926e1ac153849a748d81bd269d6990d4b9ec2430d93817f4da480cf399945b34c83514846f868fa878da141f21269d83c9c9a82767b3541d9f1b3987ca4cfe41d2e8f11b399a62368334c8d3fa64486068d833d2f4391846a3c1dd06469fc2351f0316c20f2140e1ad349b056205f90a74a146ccf0435632593841cbe92942878da068507f0bf3fb3e366992e274acc6c90a5ca4b4e0e8f4444b8839e51a3f80ead3498df214e53ac1182060c84bed325d120d32f9740e7214793e9348c9783827f07498fe88a464b9f43f92692a230d15d7e80a8d7295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Offset 85 0x10008c01000 0x227a740ba221 :=
  check 9 9 18 0x2c4a91255ca22a31c49904ba8cfa58b0446d468192e13143c6c4bd7e94a46a35c94e2242ba9ca34451724c9920d82264073439c44ba149983ac49f29cb90ea25e91c85724ca06a3112081698e75f5384bc1d2f29d2126d621029727c9351932c1aa8f41336997931889f294892c9cd38b842e0e932fca70a739a655221ec10bf4798212e69a161225ec12fc9987c94878c18184ee172728f0343d2e087359273f4f4c145d0b69c1c087a150f315f842a1cbf1fcc191c6d6265085c1c99588889641b69658a64d35481ce0e810a4a7d0248e12a326c3f84792e81a4e8d984de4c8ba91a2e077369c526b160a34225020ea971cd525881ea549f51895043a7c9547946b920412a831e91a32891a0d32a98d810a6f0713790ad325d4748eaa950894a91a58a32b90b13e8329748d4bc9b27d2142aa60e1218c9367122423512a3024cd624d47452aa7c6504ba9d02084ac483294ec8910f94a4240cbc126d325d624093f07aa80ed635545cca951b5829d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Offset 85 0x400208c05000 0x178540a0001 :=
  check 8 8 18 0x10bafac4a909597a8c8326c16671859365494625425e9d86ac4a928e4e1364ac361297028d03254b847a7d7a4e90a46842a3d152e42cc8f46d159da0c2e63e456169758c6408fa6d06528684da155224c1b50a13a8525515478274cb19454274de0b949a752e478870d3dcec2164a8aa1b2b46d630f1fa10f9da4c46e320714ec9c4ec6d2b86a3c9384acdf2516b92c3d1949a3609391a35467d2760852764e878d66f2349747811f2b2a93a6f20d3f49a54b3455620f20b2794f96651827f4992bf50f4ba728a9f4434e60e2794b8479e48b25d3e8d08b5992e234859e48346c8b25d1e2e84964e7e9e54695027cad2387a368ca4e2469707b8ca17274ae1a51a7573050853e849c944949e8da8d2a084a6e5e711264b8e63782371f3693c6f1ccf6952a566c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Offset 85 0x400208c01200 0x178540a4001 :=
  check 8 7 16 0x831bd63190bf5482e50e9d16a21aa95fa6c930a98d82753649d4e3284a2a09b99926832a61a5cac4ce4ac3c10b131530f41843ce29d27c09d3d9a682955a94110aa92cd092d519049573193890a86ccc2556a869730f5fa2c4e91e13a83224952e4771e50926cb391841ad40df3b3da16b127cb326e320c29509dcfd2a3cac49f2241153d9e562b92a4b35f93b09540a150d089c64ca2471f4a8fa0ca790f29d22d727b23e1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Offset 85 0x400208c01000 0x178540a4201 :=
  check 9 11 21 0x82ac61e9d020b0b4e9bc4256abf46e4e142931ac509254e51b82a2a84ac61e8f10f3984567e7b4790a4e44557e29b151ccfd2361ea123687a3ccb5c885082b3d3a2851e2e90a2e57e6f1159f8b907167a3e89ca4854e50945511879ec8d5aa2c93893c2482c5533444b946d6a49c8aa667e8424e7555a93613684c559245ca41e484ad4cf49c960c715215928f24a115509ec691d47349e0a3cae57e91a8c28f1b378a9ad57e2e48dc1420a7150897c157242afd162e417341afad40eeb523b240851dc95094a82f9cd6a2542562a93c14795cafd469f0854982fd7341325465b82fd02a33583aae413a855092a5c96f0f10a146a11448d2d572bf4584950e4ac3e364a51b2e40e69551a36c910a05bd54e7332e5164d8359cc09b929f4a1aaa0445ae546bf092a6cce5b89510aa12d4892e45cadd170f48e56a905b93cb6102a12a57e037cbd6a0e67150922499365bc6405baa657293996a8c902bf99892b2424b2f33a12459721024e97292cbcb18c93e5f9c49188121cea369134e9125c8c94ab2c05cc963333414e22fc186322d57e7145812a9f64a04b9275973f4b85ba2c23e73829926f20d238dacc8ca0a46d6e87946033ea33327a568da8c2350b0f026725519f47a4692a0a34dcce4608b2891a8587a16bf5482756654a1f1b2462a57e8c882c7e362672b46e1e7328c13333c2c9b3b8276770f10b21afd0948d2a54a5d6204ea364e7b22a5892b0f02fd2e51d362b190954b93a8c8ee2469d8791624e9d254a38dc157227c3981f484a548997ccd2eb32fc9d08dc94faa90be1279fced2b45440c24cb26d1b4a8e24ea8d930d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Offset 85 0x1000208c01000 0x4178540a0001 :=
  check 8 8 18 0x955a9933149412aa927da62763244b9413ed35e843b4d524aa0a1054aa1d630d2840f27d699195fa424a8535a62a28d24c9b1f49591c35524656b1100e53cc550a48b4cc718eb94f834d7e955080bf5e9cb5f95a428698f1518e7290d2e57a065a890d2a975899225f310b98cb942c506275a682c34c943ca18d863890b4c5a5a6bf5ea7c8c972b588a3c1a65f97e56047d2a9f6997d7a050b4cb997834d425e9368f5f99282cae2a728c713a20a9d7297ab92eca92852e09b3aa0a275ca4a97a97020b1f5ca5cc938b1d1b2fd66fd07f4d90548d2a047dcb554360a7f02260a9f2c4ff1b4cc4e84aa7d1f72a5ca15c889ae4a1225212749519407582a0d3e1fb054e9222559250c6d66cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Offset 85 0x208c01000 0x14178540a0001 :=
  check 9 8 18 0x29c2ed6a2cd6e13ae52f4b38d82043aacd2e9d2c59719040ad5462cd1128c103114b966b52c67a951235197e69a2a095458389d4954b99ecb59a841444ab4cbf97a36022d7f2f4aa8cb727412eb34a9464eb2d925ec342e64a8891132e120d347cfccf28e368a84fea3254444fd3a519929299e5da231b86809d44d263ecb2dc50845d2d9688a5f1b5989505a93e7e9d2c427eb52c4bfa4ae45994658c6c12f0953847d2eb349ca35cb2d1172c14095c6d66c92f64a095a9d3ad34a97e2fc47b4d1b22d150974ea36a900934b9967f614e8a904f4bf4b9fa5e54a2c9d8d97eb35080dabd4e994292379668fcbd1d3eb9426a6559a848d029e92939f49d4b81ee7e8b0939f9969759a2a67c1429697072cfd273da2a50a5546050d264a8a9f48d255525eafd72fd09b07347ac4f6919766791250807f9fb94f671284895ba222d4032a55630d28636852360bf4aac4a72864a12ab129c9d8691b44812ab12e64a4e9ed111b4a19f9134ba2a8f02e65622685448da9d8684fd3b2103ca74f645ae5cab782819e4b9c53a54a9c31d7a09b4b97e649f5532525211b3f5fa2a09fc957f2912e9d2551b54a8408b5fccca12555253863a5c4fcf60834aa0a7b4b99e9d284a9142bf8f93505493b614bb94952f412e8b54afe262929d2aa79116a12fc3953a509533f14d5098e44cbf5496f1595ae5fb0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Offset 85 0x4008008c01000 0x17a540a0001 :=
  check 9 8 18 0x13b89b144a823a859da0c0854993b3b3d8654da56bd13398838ca5a639a9aa4a556262c3495a3a24618f1d50a5749086c8d2ba4a429558c1443426b41988f61bc478f66526ce22568f488f2952048983ca750d26d2abd5389d02766a658997e41d2b0d54823e26bb2a444d7654b1c216564ae521172b42c253539aa3c995f952950f60653d91f314aa0a6389aa15529d50bf44a5fa5e93a095a560a2f444cca4da55faa704a69e41aa9362de958284aa6d2b2750583ac61ac112b048cd51efd4542044dc35154152e3cb052a72809789a066e86a65050853c89b4b942956292904ba2d2b0d404a15488f0679952b60a1283c3562cb045ec28f44d42405ca0b2cae26a122658c35011e4126b13e9234ad138691312d69c051705045c1602e54e865a2cbb43423e0a1168f205318e8fa2242735332c749b1970d1f5061132b23a86a2d7e9905dc54f2272bb32e265fa0aa108945852c9e40a02e5414f208f9ac1416e968150a758ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Offset 85 0x408008c01000 0x4017a540a0001 :=
  check 8 8 19 0x2a6669521ca331c04db05630d99a0663952bd31481946a112e13afd314a151812f0d60823cfa499cd6211e7951a54c5012695589be568593e09f80c2c7b2dd2333d661bc8f8a0c0616b34b89f51a764e23e27a09335a0c710838facc9f9d94685c3485c064e90a758f0509ea3e4e09782c9e1a09311e8b95a84141a3cfe56a325d0b7e83aa3c93ac4b32a57a08995adca1023cda4f9032750a5c0fa8f4a52a44a3a82823b2145a3e269da464c824d2b2786a8d8abf2260974787b2567312685a3d42fd2c440842ccb33126a32fd522673f0214ef2325c4bc9d05a7a12959bcbf58c352a16e51da411ea32a6d25a52b27042a847d5bbf4126b112b5891e5198e859070d2264e90a03054e88703eb1c952fe4a13f49a143da16972a4bf2449d86ac57ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Offset 85 0x108008c01000 0x4417a540a0001 :=
  check 8 8 16 0x13f12a0958fa058acb3049d2f448c1033d9ba3a51b2c32d4e4d91e4f94628e46b72ed8a7ea841166f8f84f63e6f25d1702b9e4f6b310acb264a304393258c7c9f659461faa72c51e09c8e4deb14eb052a27e4592e8f31d1f095a3dfa1093ca9c8b65962950639767a1359ea541ee4e15f9e9ee3e8bacc937e88e9f48f91f4d8e649873479133d0918f91249acd6e9d5082551ea107f137a6a3e5627b4d48447a7c8b4ea26b705b9ccfe5185bcdd1747b2d8b0507d72806f58a760a23d7b3d6084ae268ba542565689895a273f27d175ba84bb2f5fad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Offset 85 0x8008c01000 0x4517a540a0001 :=
  check 9 9 22 0x63b9407d40b94c59fa8c539760a3a59773f1dcfe09558b947b29cbb2750d8fb046087f02067f3d3ea3aa92cdca2558acb02059612a8f518caa7252bb22d8a7ea8425d825b821d428512e30425d82fd53962951b47d2dc49ea66596ec54793f86807b3fa5450ace4e25d824ccf48b2dc89404c509550a8d0d4e8bb0a77e9829d3958f050b77e8102c151a54bd048e566b538439b48b5b92e5497a9d143538e52543e9424aa754627428e1a1c53a951f4812f582105358f69d5b9765f9f853a74e5264bd1dc2c4bd9293a7d04eac5828b9322754695404fe040a8d2ac12ecb73942033953905434855ba74bd47912d312962805ed2e4e7b4ba3d6259952044a05caa90126433ea551d2251e86932c55184351651a64a15b81464592f6138a840d29554c35fabf0bf2547949d210794aa4da6212c550812732a5d7ebd395620699fd27050b19684aac5a6e52845db15320a5a7da6bd2a41228f24eb326ca95eafd0508fb1c8faed2723e0a699521a6930776992e8f5f902a17e8fd026dcb23599622c60a5d81e50a0f32b4a831c967f58af4bb69c942574582a66969fa0969fd7a8293ab127da70d60886acd970b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Offset 80 0x80400118020001 0x3f4a81400020 :=
  check 9 9 26 0x2e429e7e811b6968297f250bb89822b2b4c4768bd850747811343a0a3945cd4b7025d159aa3a6789a3e8141d73031160bf4597c6d5c817e8726c8b2ee6b3141e36a911543810e812fa2c8f25d72079379025f538494ba89a2d1b5db1c8a92b063c54baa71d4bb41c93898b9049c1d72c71b4a78285550aa931d0e4d845b24935fa3411382d24b95b81962682cd51653847626854d4874089da5c20e49c16920ba9712e8724e6ab96392b12e83a1c06f458ea5f20ca721cb7988458fa654b880ced1d83c4d528ba743d92b00963919527b7cd6624c6069f9ec974ea528ba2a438949ecd325d0140932498454df2b16c8124d8e4681165f2e9bc26a974e9168db2d5207b459bc10b98a74ba8720c31d1e12e8545a024184b9950e34c40cca8b4ac8f081cc4ca40d0e4191e9d1b4973dcd404bb1cb687428f647a568120e08d378c51665802e9ce574b41c5e7b1547d32d3a3c952935c85c8d347811cf72b45cd441d160b939a2cf62e93247a4c972a57e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Offset 80 0x80400118021000 0x3f4a81400021 :=
  check 9 9 22 0x1fda68b0da207054a8e2971e4b71554b50f0d0e52552f011355e89ac0d1346d0b63804bd3e97293ca5f3144d35435ca8294c98832e0a5bc7c0db3132e6a8e91a49a0b134a51623e98a1403b4bc7d01208f2499ec0db1f4bb2d2a2540f68549e6a8192731081cd52d43b041171349a1608d1f90e5b22c369ed0b8fa0297638a7c7c0f68b698f243a6a418db3108f9318ea52874ed01a784d50b1f1fd334a84c6be379ee2697a16975e8161a8a5e27354a50107b4585bd3d0e9782f4fe7b17d2f3c8b0c0c24c460ba719aa3b134bd2e4acc5ca8b99410a6f45897b956e8291a498950e5254f282a4c12f98b94f2b74d4f64d505255832b012f1334cec04b9e6b249af4c73d99695983294e50d4a89cb1e0b07092c5c47b4c6f4362a67889c0d2e0cf81c4d171e51a1ec95b040792c9ed2609f134bc7940d2e8512e9d7283da4c8f0f603d99676e54ba2a69a140be8525cca8d013cd23796d2e20a8f20d820f3314141bed72b4050d3da758e098c4d2e2f96c1319dd2cf213a0825d1e52e41dcc87234ca7b0073af97d0a63cbc9344cf32b5ea9c1a52a4384aa2e2a25493274878380939fc4ccacf21c11d49c4c8733825685979ac8732d1715116954682e9cb13013cca9d2f6667299e8b0499953a8e91a13b37b949d4ab2d2e2222ea34e506746898a351641a6a852dd7ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Offset 80 0x80400118020000 0x3f4a81401021 :=
  check 9 10 21 0xff254c9f5820429f51640821e0e7d23d4d3059272c340ca8b205073dc053ab7080a061a257174bd1d12d89a5f0d1319da0a8b81e4f66523c8724c394f24bc95499489115f4ccca3ea5e1a24c40e627b1ac9b0434de7b2067689a5d8e956081ad1b0d11a09b379c4cb4b9321370d6792240502e5025cde97c4c7b26cc98684da5c7b80a0ac710331c8223c065c34966526e6a97414cf3490e488f2047cc656d31ed051e4cf0973d9829b37902954e88110d46a1c63c4d2b1e431cf60c73d90cc11e52e081a752e9f837a5c7b6391b314950d32824c0f6451db1c9d989e65609d3d8408f73b60a06974da557aa710231e0e368948855f8dee567a2a12f074ac4ca9c9b16e19e9d12ee5495153ea6a42a1c09d53cb5153299208a92e83326b2659aa5697809767cb677593ec4c1cab72899225e8b042cd52facc6d334a52b09922d0ab726cc9328123493390b2f4a4194dab7324fabf8689b09aa2a5d22d073284ea5d372f32c08363a1b3132825a65469f59e20e0e8ac4c0ce8d4593672819e8b32936678dafcb78084ea4c8b1160ff3108b32b3d078dafc8d88b1360858d99516cf41c6d5f8e66391a72a6411707678da4e8650858e652e5094cd4ca839369d4bb2d2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Offset 85 0x120008c01000 0x401fa540a0001 :=
  check 9 9 22 0x2467b1f4ac7945c4d8379ccf248acca30f22d92e0792b932c75386f0798f8dec75993ac1019cfd6e5162a63a1618e7d09fd263a8da7a9d27d665d8b703dade964b84d67ab329c8d28c972fa742de7e4ba3c6f8988992c14f9aacca73d84d9b56e4c98e46cf41bc0deb34e98f3db5826cda9d5b8952366380de953ddbd3ab3214979ad25158fa8408d8a8f660a4d352dc7949ebe22c6b2765b23a9709d46a2249d2e5ba6a7f08d6089ec9d2e8aa3c25d3a59b3e26059a366592d2b3d027e7b4598e414e9664fcd4b703da5566678cf09dabcd53f4bd263eb902ea567e12a6f4b89ac341134e98f6b1faaea39328ba3e4da5582045c4e7e41e024054e20f013ea756e5d84053626d2a3ca7d7a12b2b44c97236bb05f3ca7a22685478e653926438ee4fadd4223f2945c2629724d7a3694711d98a3eb75650142c9372a2e839e41cb1d4a53d4d46b9891d8398286aaa870877281966a8ba3e8e832a2d6f3f3d822d3b9fcc41fc7d2e0aacfccb3560a0f130d225c2ea1c7f24c1fe2e26a8b8f9267b46cca478499ec8f3ca5401ee3761accd51d9f80ca8b3dcd4b78fa570508142831d3a652150e16e7d45c1ed169d2344bc7c19d0a46a3e261179fa1c17d1f44c779a90249a0e469ec1ee6a51e3651e1645a268f4aa844edca08f9fa3e5f2de2a44d2e23d82a75cb4c29e5214e5951a26032a6e972926b1328d3a55411fa4a156f0541c454274bf079fa8c41e360f6b711d83aa46d4148b4e98e8ac4cb35088fc4ca324e99a9c44d2e53a0e9d2ce02c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Offset 85 0x420008c01000 0x411fa540a0001 :=
  check 9 10 22 0x22e0f2931c5156393a8d8c718e712441be3611f9eced0b46d2b45d154bd8e4eb05669502658e7db59260c74ba4f6b24e9332d3a2569f5b946a102764e6f28e569f92e0de8b24e9733c9311b3e8526367325cc14a96e9d59892c6d0b04192e4f23cf6469425d0a4d6c9f9da5612b4593a8dd261689a5e6f022ab3aecec4e52a4ecaebe42c1bc569d28d1e9f85851a4ecec13937a3ca3306bf2b4953e9363ae410a39d1c7b23e8206f2dd0b1b02ca1682829268b4f882c6c10b058d8e249a668b08f49a528da8d0b047a2c7327c8707351a4c7ba0c5d2a073269268b5992e28c24e5609ccfe569351a5428e5685a7c975c92b095a4c351d1290e6951f50199a4e9f96e09920c750b0de0738ec954542d0aa140402c9d62e735190e4c9068593637a54b38dd04b954838a2c0ca954592eb306f80aa4b95eafc06d42a85011f4974357e4e882cac20a854fc6c2853aa35b8639942fe364b9466393d146c74a49350c541763631c026df4862fc957f1b50a1410135b1c97aaa755259b242351e126731168f28d1b5093a10249a3c1bd1e49a74c11153c85f8294297a8d7209339a2d0b46c40a8c9d07b50a02b70814282051a4d24c951ed165b8205428b46c4148a955184297c7314743926951b53ab98b806542a2d6e4aa740934a8fa4ea2ec12e4bf95a36a38687d04798516416564da364ba549d085a3c97409262045724d461bc4ae0a50a542d70b378ba3d926970a2994a14152a49a3a86a153ab96384392b4507b4aa5c21e2e8da260df2f8e92686a157ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Offset 85 0x1020008c01000 0x451fa540a0001 :=
  check 8 8 19 0xbd3b9d423f134e818f3b32c4c875493e929765cc342661a033e931393c352921d526397a06599477599527d5c976e508fc4d8e4ad6697a2e4ba8413623697b1d8295599150ca95926063d24de4992d3ab35091f11f4eacccf04fb3d25ac860a549f599428ac5c196b32148d2ee732b23e32c18f2b47ce29d255664f982e55cc1425e95959063b84ae5e5f10a2561a25f130df1f24d017284751f9c9958e970652568a82b0408124d1e959588708f8aa05171749363a85725db4c092a865f15274b354b240938aa3da634e2e4b842824da72b4593ea125d728680a5a5e5b274cd1a42c34b90101aa8ee5e64c34888deb999a2c08b8aa164a11622e2b4b868cf1b5481531b4ca2c9759838886c546d22d01699225c8469652e9f088a5d158688d5caa42d695444e286acd7abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Offset 85 0x20008c01400 0x551fa540a0001 :=
  check 7 9 14 0x7b459952a4caccb728cc908b9aa8e809464fc4967f1506743b3d2b2f4b3a0828dcacf284b396aa40699b49738a55425ea3c5e85b0c995a8c11acf2ce5a9fa8f1b25c8889559a8e8a9924b84b69288ccd1b97a2e8b54c3407b42a2e2e0933da5c1cb053da2a852844b872c147945cf650a554607f469425bc6ca325c2368528cb78aa2d52b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Offset 85 0x20008c01000 0x551fa540a0401 :=
  check 9 8 20 0x4cacca32ec8d3eb9432cca059996773f52c8772aa454af53503ea65825eb1c8f0ea4d4aa8116999ed665e02eacc6594ea9aca0243983619ac353132a740c1638cb2346f1755236a7413f9ad853abd494ca0bb29e5e49a3a14f2f47566389f5cab92aa0a74b8dac70ea57e569eacc1beaa06533d852b3a96ea94ea4aa104b98e24e79599473d0996391e4b89e9e54e0fe8313b8da5ec75993ac14a82ec8d4fc932d90e4eb1d170658f91b4bd8e4b92706f9ca4f2b08b3788da2cf73d32d3ab32dd424fc28e2a28d824ba549684fe4f6147c8b1dd2e60b9428c861358f995274bca314c7714642aed114b820cca38a748d60b1ccf0659bc931c52e46c37a2c7903ec7cfe45b2cc703dc7d063cb052a0834906f63ce4026a492deb25db0994fe8da572713d37a5d3ab35cc143e807b351dc347f08138a3c47a6a4093208d959ac8b9792e8bb1d2a11732c34c72654e5d816d8ea75096e07b4598e4f10e8f47cb72ec9707b4b83db951731d2b4281427b304ee4b93c8f1fd2aa30714b982a75c97a1cb1f072a3d725b97a45823dcab9284952f4f73f06586847cd58e82832ae4a34a9025eb042852a7282e93d1948b728439957ab92dcf739038a54e51e54e5b9420872dd7250994f68501359fa3f3b7284ee7e655e9ec23cda1354fcc7a8c7d2f21cc132a2d7253a5d3ad304061b155385b99463a84a34053a428931411970d46a4a80c5422b0d469429754966c9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Offset 85 0x100008c11000 0x3fa540a0001 :=
  check 8 9 16 0x253195bd2c95040a76524aa02a7265110895996e2dc32acc8927e324f50d023ea71d9bc9f28e7a956084ae827d15d4f56691a369d5c9330520a8c81463fcfe3280a041e6628a91387b14952650553840a250d2544352a23b131fd4f0f54a344651e918e63ea1a2029912987a3a8123420b0d1947d23c79428a4c3d2ac12321379fc66265192ac55390512b0d464404f2869121d4389e48b27c898c9320ea7f099a68fb1f26a9f82a75660ff0d11186a549d2528e891c35114ac3d521f41f63f054546d43d191233e90a465021f53e3d95287c741ed0e0f32380a5227e7f08998a1c9f1e50b48e324a89ac7d234e48f44e0a9d4357297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Offset 85 0x100008c01800 0x3fa540b0001 :=
  check 8 9 16 0x8ec6407d4d93eae8892aa7264b10b30588ee5691926954667a02ce4e8f8ed2b3d13793a4695c451986805393657594acf49eae5113cc14112793884460b0d4c5190714385dc651e9b51803799d3612b33a6c95879c69b0d415628d04a63eb328e4629d1e40a0a2173703e9c54e4fa040f6a7204fa4697a8f19632262712240cf519c64682a34137193e89982a27112561a44c439260f6a728c93047d4e968fce63a7d08fa54bb0548d0f27d0d5ca5c088a3e26409f446823e3a751ac8d3ea8c46843af48d46cfa9b27e3211b4d037a3e568fc152a2267d03a9034b3ea6aa327c15d4611f439752b0522603d976326111f9ea331323cfa08dd2e7e870fa8f25d46205194fc7572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Offset 85 0x100008c01000 0x3fa540b0801 :=
  check 9 10 18 0x20632a72a4b110191849849d2c851a49f1ecfa62ae63294a5c13b231ec3dae65624667c5e0294817e971353c9b8e82e67a5d08f2ca340c59a97ccf8ba024d9029d1721fc2caec9b4b8f609d99d851d48d9e7d8cad42a4b14393611554a249b5190a6297a11ebb8c826cde11e6f4aac49ea3a91ae4b38282e63a80a0a6d08b105459bc7f4ea0258b3c7b27a2463b8292362848cb34a9364ecf48d80a641de6203fa75733513b232f826e473f3d91e404202919067a8e9f44f60295a559ea35a80f6b94e886a54b9549768ca1c54a6c4657a9f05aa54f6919129910e07b218fe85975725d82e63b3f131464927b4045f5aa3da71b23a25d2a11e246449248f46aed464f8a714f0108fa3c4d7a12a044a369e7f33d47232140fa8543b4d5259a0a21e7b26c6523d3705183ea5d1e59c4eba5ec6425e721332325d1a3684d9ec715ec0412ba6a3c7b4aa3a27f234649723d46c55ac4422ac5a6807f3cace6f1b059cde370d0429c69ab127a8eae499828329ed311e49f22d010f2a7027c14f620b39919f42ed4ea902da9e720b68710e51c46505279fe7e91a3e54c6c8b4eae407f36a7572b1265a60f61e407b27cfe72459f53a28d364fc6426d3a0a33ece64688c046d0da09b36c6d3a4c8459fc9927d46c52c56ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Offset 85 0x8c01000 0x13fa540a0001 :=
  check 9 9 19 0x49d6a8146c2a6714dd764c53a2f54e8f012e8982acd3a2ec45a5cb334d5213ac533c2ee5e096994dabb67a3c951fc772cc598ee41c6cd35aa6422f3d9c9378d83cae4c52d497478bb13a54a342ee46b52761024791a84ad4c55d98e979789707d4091eb567846a048f4dc0eb335c91a47cbcc54344ce1a47c444342d65b2f2d8e282a6f1b5fa8c28d526291511b59a749929e0a0fa8701bd728951c818f91e67d2c47c7f5991111186c8d52628478cd2f31573274bb2c26d6a039a7637314549729d13478c508b4b84b9f49567936a908dd3d0e1959e4dad532027a5e5f6114d40a740cb0d46846a9c8b20489899368d906a92261269709791cd41ed1331435194eae59607b5ca9cb51961951926cf69d264a95bc3c1194eae4bb8d812b25adad4b94b88b0fa972548d67825ca705047e46cf469a6086c46267d4b936a93140ca3bd6d2e23677598469c4776792ab54c88c9130525c25b134ba1ea907d82820e32b32253a54827d272d1054ec3d0d4bae5970b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Offset 85 0x10020c05800 0x781c0a0001 :=
  check 9 7 19 0x10b6ec84ea06e94d227582a324484d891c15218ca0271047c5e423ca0add10b3fe429ea32895ea7c4e421a163fc15171ad1e3c843e4289c2c1327f464fd1e52e4d8d7013e8fd20a8d45c42cde9f087c2e563ba0a9ea5c2d825e4279235fe7e825cff3d82a6d2a1fb052541e52a8c91e9f03eca53b18c8f256161197e9060a975ca9450c8d02362b49436570b414834a84149a4c51a95071234df0d2f4f947ac41ccf25894a23d1a448375fa9505ca5dfa4d91aa548e0a1367d295f23e4434d644a344684a68f15265058da424ba469b7fa8c05f3d7e91290a1a328869756213e47d1d7a1fa651e432912dd2e41068f5ec650208791c833d4654a1276ea646ea54b903f4f69525cb9245193f93e5d24255c0713dd7cba9523cbd25c9f939fa8d9bc4783f4824d92f3d4a97242a960a1033d26ca32c49f1bc0a59bcf51e8793e12d1e4fa32cf4fe38852c3d052f49f4dc05f23e42c6860b186d4656449fc242794148e32809790c3c8e79529055e9027ca6dfea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Offset 85 0x30020c05000 0x781c0a0801 :=
  check 8 9 15 0x4ace2990dd1ee4e42a0535233050519c45a4a91982bb413eed9f825dda82a9c9f8c847c2e02bd094a3c9528e2e2268f21c9f13f0b5e829d3a5d8284153a4f9473f0439453b3142c051d46333f3e8f229ca3408c298a5ddab90538bf051e434d32953084ac5c1dd322649526c8f24f0b25cc30528dba0614ac6e620ce6b28c8ba540f329b081e6c6358c92ab922e1ec8f264a394b750201ee1e415393e47b741369544e5a9ac2e02a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Offset 85 0x10020c05000 0x2781c0a0801 :=
  check 9 9 18 0x4a9ec8d1128f04ca24e24dbfc8113c2029b3e92a26dba4481027d8c9ba5146825a4e9051944cc4990fa14519449324f91e6ec843fe268169a944f85da947d3b4c66e88cc1448d2eed4a4dd38835a94242891f4852054aff090a94ff3e8f68b90e42c15a6b907fcc51a0e28527422f054550a43902d35cac44f5f213e812751913eed5c83d974408484f7173e4e2a725cd326c21d223c8e24da7d7a01c4ca953e4ba5e93a9ac5c274953f8e23197a27b271c61e43bb41da65958399c4632f52e7cc2d620699f67b17194256714249b538107172b94c9b4253e87af41961a0e297859f2b14c8959c42568f38ac51927c464f2021cbe7d9f93f19435da69ae49b51c943c9ba17cdd08f6ea94a72247b3f94602d9fd6252a54a38a8a50bb5297a992e4a38085c9949f234dd12d37507219a852a54992750d2f4264fe4551eb19393f040a556208358a154e7f13210a875e946112a352a7d0f6982c50e7f0296327b5397691853ae4136776e972a522eb1090a952a4e845d4ea56ea64ff3f08aa467d8c92a2f532519729f0b9172a728cb12ee7e2e4b128ca78a8b9274a76e82325fa0a3454c8653b4c6f52a3e0a4141e5122427126d0553af4bb02254f194c4f2a52542569a5e90eb109f9082268e9f07192a9d7a29c49d3a4fc157212a5cc154a07f5cc55274356287a3c162d38aa32173195d94e14a589a73f27cae46a8dda113352540b18b9fd4e4f9371509d9a9a64fc14176421a6a52ed2a09b82a9dba272a71431e6969b2ecd380a643d8194c735215724c97652844a751a1ec405ba5d91aa54d96204c62a892ba94b969a8dff1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Offset 85 0x40020d05000 0x1781c0a0001 :=
  check 8 7 19 0x889e5051116e844c6e02993f42271126512040bf4fe994c52a08fc4d131112e05d89c45124da6495226116994a842c6d36fd6ea942652ab10126715ecc4102419e88f9ed0b4b926a57eae40be4e417ddb15989f28887ca228b46e268903ccf69a1e4899892689916408d648a54409054a8216271144a6225d36dd52824cfa145123896249082a956298a1529204205ba52cbc2fbf40289dc8924ce479a5a5e279ec5b089288204fb394c501434dd8a8712050a8b0752c481244ee448f622ab129489205058fa031b25d72a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Offset 85 0x40022c05000 0x1781c1a0001 :=
  check 9 8 17 0x46cc73512e11b94d2c44cea971cc994abf448e1a8aa3a1293acac99414934a83ac547325d128d11d7494b4ca0a1ad334692e9b25625dfa2660284a1a989227c82569a8b895bf60a5d1297ea3a4d8c68aa0446e0a0a591ec72b7e8c6998416370128d2b4da6582a7044a665e035a170197a2582224113393690a9b749114147911b828f24da644492b828f2c111d4d82151a3796e36e953af41e54e4d92a2792e09b9890285c742171344a0a4dc450a0f6a7097889fc4588b4a8fa4bc2c116958d882c448542d233ca6d32088a548995a344e60298a224ba6d464c40f71f539368525f0b022e2f0542e824094607994c3d11414612650b4d845d0a4e9ac9914d98a2279223055383ca8c7f22c971ed2b2b04cc452a7ca63137ea9411b31a7335518fe07548cd47f27dd2858475132f3a50507f40a9c236639aa8d821294989751916812149f2740f30f44e6209795ca5028590a82a95fab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Offset 85 0x40020c05000 0x1781e1a0001 :=
  check 9 8 16 0x454842e5d30d0a7869d31108d948a528d261d28d3f54e0a72fa8e56458b91468d1fc4c97afd5dc4c113014c81e53626d2aa52c50d09494d4ab960c2c4a822546956093a58932024d2b4d51b061a5e844c749b0c18eaf40f6951dd26b17483bc2cb12342ed363b5724c962a307f5c80f68d4a97a4196c07b3fd461a7158936e90759a895434890a33ea4d1a1727b3f9f21734917a89196164a425501a8a94f92f536c14bc8c0499e662bd3b5fa09945a54262477eae5012241ec266970127a6c3043da6c8b45d134aa3449a1612985a26b9216952429b609329752842d2e41a54b9588434e32b0f60f29b2350b1b09b4a91b80963111f2099a591d360b138cad2e37b044a81c4f2b9434990795292e4ea565646c98af46389bf54f0f1359792f017a6952a5d37012e58210ab9049a551a3f972b12f44f5064aaec468835e9769b748c122260bf5350912c67a12d7ed2d82e90a596c06361d2608714b93a51ae402c54ea39cc3425d62e9afa348d93960a2274a6c0a34bae4e252852ae58288bf656032aedd2b1294c1074a0d625394a5da349d4f441848d06b1305d217ae928cc15ccd43a4b938853ba58288bf62705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Offset 85 0x1000020c05000 0x5781c0a0001 :=
  check 9 9 17 0x4bae4dd24e9c92717b114649b6e8bd4ba94bb0424ba2b22d124793610f4994d665d887a6c9322c7f44429a5c1413e94c8fb091225f2d26c798d825d1f132547924cb326e22dd52a6425443835a24876ea0a47af53e12a4c9e43aa5c136993692add1f5195984b536794647d2f48c8795c88caf4fa1e47d4d92a9752b041c490b747925d7a23d625d847ac4a5112023e4e999ac4d4add8889b07d5283ea940fa8f52a5c9f4d8cb0160be45d9625994a08ad04faa52ecb38c807187c952e469a6b1464a58885c92152c64bb2c50f0a58cc447c82565ab126d2f2547bb44d8dd1099289b82a1a15c4ba4c994d5ba7140494a2212647049cacfa97414174fa105164a92619d3643b7532c15997612b87b043052a0f29b87c0487927828a89f4852565e12f118f88104bcb533118993e25408f4aa267796a6a994bc672ed1780b754a3b412b47b4d0280a949f024cbb0538823da7131e4954154a08fc16c2715993e9708f52a0add089cac25e570f4154a59b0572fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Offset 85 0x4000020c05000 0x105781c0a0001 :=
  check 9 9 20 0x4350b1b494116c15294e8d9130454974dd3646c146e0a25426e4e8a92e82a94a734d1b88c040a58fcee425883ca6c57cfab313626cf2a544582f9046d44e212b6e91a699ac7944cf940a020dd8d92c7b4c92a82808176995118c9e50144cf94157a1c425e0a951f44a8411f5ba86a02899f28ea65820dd3c944425ba09b9db75f249519769c5010558287909382a549712b88b750d40532c1598952a2ed4748523225eed2530544ce280a74047cac932151fb09c60a0ed3c8d6478b4252dd4990669c5d13408989e5134157aa75c911030516791176090276a9c183519dc4d018c9f411360c14ed9ea0288a6208b25e83053b4814453120ab39584b8fc574da540c1498f64591cf212f8eced134152e0f2814c5132550569a02b901ee57294048f4080a7cf48279989033b045ace7b137ca0a264264f242a9c8f0534f24294e570513695a550188b754afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Offset 85 0x20c05000 0x505781c0a0001 :=
  check 9 9 21 0x18ca73f069a8c9729d22b912b9783fc9d2a8c81273946a3c9551847a4d4ec1033c8d769d9263793925d1a1324892e9591f2d034a15065c94ebd06548a1295a351f9a82461a6d1d44be2a9fa464c98259a3606f9ba0d1e8fa226524697a364c91e7705323edf2b9393514e4ac55234ac5ca5da6b10e9699ba52847852af57697119232b32f582045a64fe9a9473925d272ed4add34e22074a2e6b370a72734c2334b2ed1546e6e0a5369acbb938ee8f08da953212ea52cd236093a519a68bc7c0e2974597648c6f23c97938bb1771b49e332f82c044e85ca054a09523e02a56e9828c92b05ecc656d3043ae42054ebd4b84fea281262a8ae54a05b9fd1d8259c663a11a4ab04a502ecfd7a52c6452b4c2552e12e99598990852dacc8f52976dd8884683794535175665189fa3e6e8e5724c97a710a8a6a47b754b110832f859a64a52548e0b959ba5192e91ec182bf452cbb8f91251849ede8fb060a044d2e7e6b4ec8b045a254a53a3da611f7ea74225a605eaecfe5191e11e8b69a4e892ce2222c2663eb32047d7ea95baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Offset 81 0x10020c110001 0x781c0a40010 :=
  check 8 7 16 0x5a93c5f27c2f98a9323c2d5124f8195fa8ca3c9f6095281044cc4560573f48ca9306328da02112b562a3410d2fcfe465393e60a642e6822329f7e81ad1e2b4685c8e56aa504b9fd726e857eae7f4649d27d1752e4212f194348913e243494ba46b929cdd3882e6471b02753335909218ca1a91a372f04ec649f2e499a591b17808376b3433f51911b3f8dd4fa2f230752648da5a4c465723b92aa560c145295220422b3732aa4730e6c52948f2e824e267f08ba067e80aa4246653fb149f294fa48481a95baf91194483ba54890578dc654a22444c14123a8cfcff0d04e6c357448273352fcfd1b1cd4b25d2d38c656a45410297296c24c513130b5b0c6d0d25e17c4bd1e449ac9704bc4d6a7f9f9264e8499e53f1915d72ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Offset 81 0x10020c110000 0x781c0a40011 :=
  check 9 8 18 0x20e331707f91893cbc7f4b91e8c92a44c143f87f06d32a1c838d882c2c7f3f5132246d04649f3b3d926829c52eed0c18284abb5211012889560c14fe4a493893d04714e92a44c144164ea5a1a4aa32ed40d2e9f0fd4a9ba3593a172c12760a7c80ae5990c5c0432ea14c190a260916ec5e068d9da0776e97341404c182a3cce2328f2e449d269f1b47725411d723f52aed01d69e831dd3f0b43cf94ba9412a8d8a91240a7e91932529f21fd3e01333593c050d2ecbc10d329d65252a5421f293e892cfd0f40852ca4751f52af94baa43f846c5e060ff034fcc542d3211b17113050658d89eed038c062e1830593880a2438b74c10893dc14202dd304970b234e61133bc2c891ecfe9924ea54783b09989a424a9dc8929409f21256cf0f21c0733ba4671226b607797c050d85a3204193e9f273fc1443519978369dc1d4ee8f20c1d4ee7f9390e21c4a8953f8ea4391b0d0b9a4c667eed4bad449c9a823e1a90b048993a64a93994a374245ba9d224952a4c106b2da346ea642767a4486b04eb767a449e48d3392aa58784053a62a325b23c2269a6ea6462a524c8e644a324658254a041293c905fa9a91a3f632a58182036b2ed15191f49f37423d2e8193ea50ca06ea7ca25556489429214a80fe5d208aa49c9d327e84ba554ac182818b254cc4d090252653fc4d179e81531740cf58a6094b0314a0c58bcf4892966e04ba658a54cf6530f7c88cc6c10f198da247b10544a329712a44a95daa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Offset 85 0x100020c51020 0x1781c0a4001 :=
  check 8 7 15 0x224404e63fa4b352b30b08940a624aa740e2879a89ac153a1018ca247d5292a2523526488a55528b02027132a648d198de11982a949d458fe8f054a2d4a07f93a1643c452a4041cd0f0b12aa949d3220b35086c151d939fc8b4650b4eacc1c5322a438a3d291949d8e851e1add88888a052943440a247d42d0e22260c35198294910d36c440e34946a2234c152a97081868dd091c05ba7123420317a5a224ba4682a266a48d11295050236c3354a51d388ca92a2317021e474f47dba8b91b018c88ea2444a2c1c5161cd124c97c25499236467f0653e9120e2813f93539a5d52a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Offset 85 0x100020c11020 0x1781c0e4001 :=
  check 9 9 21 0x2745b91a09d9a93d324aa1c22681234b7112a9062d2cbe99074c64bea52563e04ccce7a5297e1e8b119294c5278a0a7411b19388fa5c9121731952c7cbea308cca4ea1025751852dba9ea4a334dc9d202c549d0f3048d2dd32060ba66f1943d4a8f24a1234b967413760286a52608dd132c12352a05664add4c94a51234236996e8fa4697286c047108d4b9195292ac174c2c1ce720b79ec7d1943848d72449bb1f08d54c6546116a52a49921642d323a93a3e96e469368ca1c12ea95c9ba4da32a3a0a264950d48c1132351b150f464b7025ce353448549661a0a3289c46162a341534da5a1e8c844aa572a5376621669923c11b599aa331326c0896ea666a85886a35368ca1c102631c4dd9a87d4d9258ca8d831d03ea3527b5a6a8b96e2570b4d459839c2d1f2e52e23c972351b49cb3529464dba4954668226c2ea542262f1904ba34df0d086a5ca526cde2249b25d0d2563e1468d1b41368b3691aa54351ee903ac65460c73d5292a86ae5830512a1374b9368dc2d194391982828d1a5f21c9b11940a3618a992349526e1a95c8c18b478685f21d02974de7e06f6ed1c448224a29926dba5b953371322549ba1c1dc9540a649b92a0a2333746cc545d3c4650e9496e08cd1e269728c952dd033f3f89909b3e92ac129489051c95353293652852cd51974a164ab74414e9529bc081459c45e4d91a0ef25204fe3a6169747826e624ad8a54966859ba0db253753145e6e82a561f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Offset 85 0x100022c11000 0x1781c0a4021 :=
  check 9 8 18 0x11b449d423e36998d68f88fcae1a8d04da648d21e7e035d4d1a2bcdd1e0d640a353f110754aa3a47c8fc751a4cc1401233d7e91d0335265058b81b5033509f98d19439471d26e27c8f1bc9743d2a0994bcfc8f4dd1951c440ca89214ba09f9bd65327ec1582202991471d07d3f9220639b92e9951c445467a88888a64814abe58aa721609cc8ea27182887c443786f4a9328f94f0548c9f01be225d4a9331b09ca160a8e9330d60acc5993608fc151da79bc5f059c660a88a2e9ab3d16202891f47726d464883a5224b946fd025dd335a2a46519f28dc041374292f4174a36679467ec641374d51a268dc749514f37867a8c8b4ac8d29e364b822e9a9f9ba1f1140819ca3191bc7709b99e32813e48926c8c89988a2e7ca447e8a8c660a88a3a8783a6674f44c8c830c660a7c9373743cde8b11a1128d889f282922a32321a4614d94e67932974788981e54f3d465fb1742c11efd34c153aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Offset 75 0x40008304400001 0x5e07829008400 :=
  check 8 7 20 0x26cfa46b0412af99ea228098a8eaa4216b3234cf27d822227d254379dd3d4749b11d44499929d26554c34a511f4d91a67a1a26c46ba4954f54a33c1fe3f0d26c894042350d85ba55262a042556652a745283f8519fd0b43a063a74ae45c87f0819faa4c5304b9294a789813e811ccea53a1a62aa40818f9c51ac12e4a551828d8b298888108d20546c125221a7551902a929511679d285c64528a57ca4659a228598a5c854a048d29414ab98fa7e67a1b1d07d94a6ef989886aa49d234a503f3494a409724eca40fd949cd525291e4ea1a75027a7334aa6524e94acf4ac3c07591acd3538826dd28ca3d4a29421ca52893f0b49d350fa715c89508e9bd0aa7095208d28e912b32648d11aa527c10a39858e28fae58305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Offset 75 0x40008304400000 0x5e07829008401 :=
  check 9 8 19 0x9ea641ee529d132889f2b30255fa4eca511b58a5a64f94c519255118ba9c3e812b4595dfa9594a6e8aa228c912a508b52966b90e9a087e9844ddd3112dd160e2952244650a4aa9c9b11e08b9e95c216328da3d2974a958216e71027e6e59a171b265d24a846d3ee98893aa50275665108b30a9682b9036cdca54a5d25c829cba852545c84a4b6fd4a90a4da967a4cb04f305074c6d012d8869255209f54ba56e4e90e080a7512a546c87434652547f0cf86a021d34d4492aa926d4662845d4e8e96c8b112a5314c12a413a8f5285b0b71d26f1129416d3a548decf53c4c4d4812c9370818ea255223a5152848e3b1f4d46529582628a5224c122e91a6a2255252a02cf067d4cb2081289c58252952a2a1b1d3169608ea74bf3f0a78b90288a3c1c53a4794a7e9528d902cf89a8c2062e859222631f6084d94e459464fa0422e8528cce88a3cfd52ba63226c950cf4aaa48f04acc66f13acfb584653a5b8ba9cb78780cecf53a46449467108cb3d16428f24493aa523e4f91e67a322263a4a93209ae952b060a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Offset 85 0x4000020c11000 0x11781c0a4001 :=
  check 9 8 22 0x4343753a047cd65e9d46d0d4680f28f9eadc23e6ab5314a948cc14c97212140a2c020a0e8721b091a8f0999384ca0d528ca7460a9a548c15aae54b17047adcb52a4b33981e4a5b0a7452ae4894b825d66992d4b90275bb359392ea590c2c05a99686dd4ca2e0e7558dc45130dd4c90d5991a1368b01856e44d85164b9368f5289eb04294c2399371b1614b9824cc356a1bab72d48926c1d56a242dd5b9f46901a4bb3d3f83e932795b8e20d27f44acc27b272e9164c84da2d2ea54e8225667d12e25c1065d9e912b322cfe082b31ed6e9d03ea5c9e5993a4491622a8b5ba95730508ca9d3a04f5164d93ca725cf2dd52952039a9dbb0104eae414e814eb7602a54a4029dbab733e9693a74c12e6520b74e9168dc044ce53194b54a798ba2614ab98ea16888a512b52c2c2354e52812b599d4de52d9e1612ea702374d9895d16a52cd9f2909da2d4a2a6363991e166528fe568fc452a01e4aec19ea949d26a11b8fc454a252b360b740b685906a56093ab982bf4958c104bb14f26ea646344d05538414de4bd7c25e030b52847840c4d524ca240814dcf54e26d4a0a59ea0d52952dc26d0a4ca224ba16113459bd1edd0574c8c68b8206673d4856e07539902971ad52c59b82054e08b2b91efd4b54a0f46554a543f5029083eadc52e62fd264c209540bf52edd03ea5c1f4f235add3208189a5c6b54b1652f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Offset 85 0x1000020c11000 0x411781c0a4001 :=
  check 9 8 18 0x4e84ca756606ea3ccf2de8a99275215a81d28f2cd6a991ba5999e9d829da126954343a8892543052a44a0d3eb904fa2572107015999e9d26c99123202b71a60a408414ea95245824cb748d2a443646609662741ccee992048d2e48f18cb38092376ad4fe0b3a094147a1ab50b3a0ae409b52d9d1e13e52d9d72328e61267f27c751cd66c11525288f899722e6462272d3a496ae49d4349b5a89d04d65e99a2a1a88ad4133454091e4da95ba274869364491a4ead427d3aa505d4ea5a3c9d260a1a44ae60b01033d1a955482b5298a5ca3e4f8609d433d1e9493aa56e80eaa574b049d041a9582b982bf4033afa5e8fc356a10940ad49f544a54e4fd2570549572ed4bc9c09b44a3d6a26c20a8380a6e4dc8374a3d4a5995221c8f67847a7411e831bcc133e0276ad4b92a4105609bd2a2424053a489524cc7d06678eeb339848eb28723221a9526d6aed3f42466ed0602e90ee1d2c1485665b9230fd405069bacd3a08c93d061d29521582b304e92a831e5668a98244ae53e4dc14ff1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Offset 85 0x20c11000 0x511781c0a4001 :=
  check 9 9 16 0x67bf5051bc82a9d272a50105aacc8f29e222d5da94860a9cb50516bec1445d227301375234e94eb38284ead43060aa72a41ba751bd2a2027696d3a48952b323e367f0446330109d47a3efd23eb36e952052d1edd9a8a52a623015a84645aaa4df0116aed4745a8c10fe43c7c994bc6f5988d464fd52c16368b05cbf62e3b9190953fb062a428183338cc5d1146c13acf5391efd43480845d2d1b609324e94e42c151a1398c91b013e42062247a0afd11b80811b359bba52f3f49982b05ba47c52dda57d8288c14a9021b1199dce5e11799a965b48e3e20b1b6791f015aa8c1731976847ba4b93b47782823aa9919fc8f375f21da7c8f947d1c11e777e9f216e6ecf043be4ed4149d2982754afd234f6182951f43b56a549f2650f95498a8945923060c15724ebf47caa5671fa5821d725a9fc2e6332f5851117213b98ae5da18b0d8889d102a531423d4ab92cca9043c750311024d66714e82cce29d5cbb63221c47a94c52cdbafd0950474a2c549502a92964647be67e21a2048f88c04498979c5115a94e464b97ea1aed04aae4cf274775283b2e48f47c7b5a94e1014e9722d9fd6640446859c053ab529ca523cda182b5294b34cc164e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Offset 85 0x28020c03000 0x781c0b4001 :=
  check 8 8 16 0x12b311c48147d134751102054f2b4c4f2b710b439318992a4d84acc4814748ec4c9b4ba22a9020d330f475115b80f29d40cf4208fa95475312f54e47c4e9fe949329554b9c5d827d3a4c9267111743d1395a04614454ed31591114091e9528c3fcc288946995380ffa0cacd73d21ca3081879ce0a7313ca16439469d5ba26dd01fe7998904d21ba5d1d4e240c1296ec3ca340e56b727cd344cbd206113478f24a9174b3749f045d3e93288d303519c53a257112744ad2e4f91f4a5164a90eaa9c54112a0fa45d2e0689a8d52bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Offset 85 0x20020c03000 0xf81c0b4001 :=
  check 9 8 19 0xf4795fa8ca7103038a163abf4650f254833a88505d4aa5ee70869a5161a41450a874a636bf88aa4b9274738ff4f8206bf38a2c9344d521271d0a0aa63a87afd194eaf417e9b0e74e8439954e4f83ca9d72819f92a09553b9cd388887089bfd11879cea726c4b62e88a7c6981231b5fa7c5389f6991b5fa74bb26dfe0dea773cc57a6d17624c132659f9065e8b6a70654ca8df608ba4c8f21d7ab928da60e686822e858d9a66988a3aa35f875028a056e21d7a9d2ec9913142888a1c793f81e5033f2f5314460625576a7739ec04ac7e0669a3b297f885a1c43522a317e4ad0b7fa1a7115994844e5a7397e4dcc5ff1d549760f2a72e42170f33aa49f0898b676119b899d525d82a6323cdc49f5cc750214671043b9cbf389468caa4850405192ecbc38a1d524a976818880ca4f969c44362643829a1d2b4f5138781c6572f73805d3ecbe830b7daa43fc175ff0f34d03274719582063b133fd763c8f6086cacff2ecbc7b739f6a74c90f0a787a3ee73ed110b980a4a69c2c7f840dce7b3fcfb53a167912f0b9a5c3e767d84cd2e168703fe62b94e87fa648ec3c88c64fb53c4c7f88890d52bf5ea5c1c54625c104ce4b8f243a748f01f61f4b4bcff27897a7a86a326b21ce6b72ec22cd611e7f2ec973fd4eb9408958464d72f03e8bcf64391e9540a9cb728e2211b9e8cb4113b014250d43d29122a08c2ff10187a363090d43d2e8188dd0522e712251810e91399a72f1a6a332881a8d2e41c44222ff95a1a40880c3d3a12ba094481102206167fa364393e9d398a0cacfe205014451651add32dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Offset 85 0x8020c03000 0x2781c0b4001 :=
  check 9 7 19 0x2430b4faf413ae7958f66e9764aa9c812fc10143a429f5e8bb1771702ed03619e89ac86124da02fb0dd9ec0c34e57134754e05dc5d06fb10b4fb4d1354a648f81fd32a76987109d8b9a4a94a4631ed7e1125d265ba0995499410134a74a91f4ca4a93eaaafc11f5f98ce24cb7606115399f53d226dd045d7e4f32a82909ba9d7d87107998a75291316ea021f41f4e6a91ba3ca757f03027e6f15424dd398908e33f10134afc9f4ebee4a7fa8c0d392c2e425f87d37426e655557e12b81a269dafdba89265460e3211020ff3d91e816ea551328cd30fa4ad7a8e90312b8eb4cbb2f626518ff6e92a995391308143b4c8343cff2541a76d2aabd89a64bf226132ff6983ea3b0344d7ea354c4421e3e13d909750122d1d3c83cc75254051104d9f61e889768ec85ce20421e713ca2c3fd0f358f33d0e280a22a36e84ad26714dd3d29c40a6c654041f51d87a0692a02e704964327859fe20410b3d98902809e429a79a1c848787838c25469cb74494d624c1a4a59c52126c8b2069b0f39e56494144e2409e46526d0122e0643afd3ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Offset 85 0x40020c03040 0x2f81c0b4001 :=
  check 8 8 16 0x4ad3a792ec9f26c4c61a8aa028d884cacf62f936a30d614d4e9ac994689d12ba5a347540480a651d3cc3c4881ee5e8d2e54e23b4d1220e671408d32940d3a0fe6b10197aed0346c9b4cb9c23b1b9081ece7214e820d77214c936038c251e8d20440cf69b0be80a64f22642f8f68d080a36467d1dc9b51ad410b1b454ce0a6ca5225a9b6069187508d98a023aa4447e62b51364550d44522137315ac0d3e0389445f1e491398ce8d2049b4e81ecea91274454d68d92638a02888ce039a7e626b2f93604f91964f68d51afc29c13b3194a3a7926c13a4f4dafe362631d4543ca624ecf442d1e099479cd3a04ca16566718d4f2f0755a80e29395ca53abf8780e2855c9d4094c8c9f2b04f948ea8da3ebf194e28d04fcce6e8d81de83094750191a6546dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Offset 85 0x8040020c03000 0x2f81c0b4041 :=
  check 8 8 17 0x44a15a64bcbc4063635898c6cdd4292ebf095c3c5ea5cba0974cb9d76488959ae4211a4cb9cbb899362ec9908d2069a8b93206146a648525dbb2b0973d8dd4ca6d2aa704d98dce13f2f6991b2629f06344a6d7e2270b4caa417e494d9760bf81a7c095a6974bb38912095a6cad0344cbf40a5d1e8b952216970e786a569bc84176894785f4b8f7130bb3888691abb4484f9cc616ea5532b5099958be08999aed1b27d0326c26c4acce3f91e34aeca944cdc0ce562fa06975a840c95a5cc69912a09b3fcdc7b4cad5ba081a3689a6b75372a410a7ba6a1a819221370d4b5123e9a409bb76a303a692e374894da2e3d82f912730be7b26c6711248b752d40c0d29539a2b2945e368d5f91300bf3142d350144d295f84f97c8954c6c1534d5f9325aa6da6a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Offset 85 0x40020c03000 0x802f81c0b4041 :=
  check 9 9 19 0xdd0bd84a3a80a9ca90ba0773a8bf21234891ed6a5494e3c87b29c5d021b212fc24ba89bec799f842616b524cbd14d90a6a94a1a07931c2501434737da9c8987a5c486160dd47c2c7b5a952d3080a048991340a168f1ed2e4492a43410d32becbe9753952bb0dd12e1f697549724a96a6ec347d0b52e642112dd21442afc972ec0dd44db6a286a62b52a4e31d3a8bb0176892fea25138c742fe0315434848989c63a89a1a75048c3515a684bc353134cbf47cdd2ba1f6974c4d33761a8ec24e3294682972334d6a7b2a425dba5a8f624cac4a45ac84912a5018684367ea784bec7d824e4665063448f689a02b52f94e2427d1ec17df6632d4894baed32a3022e5d8aa9d1a9083ac8426cf253a425fcc53d44e3a01c63abf4f93653cc44d94e4fc84912a5155e89f13e2634b469ba4aa2680902b52ec739ba21e67254bb46a9c0ea225a696cc53e0dd33a14732751553976bd478536420b95ac84448214e2892a57e6e8f33134d138ea0275053964f217e699891210a48d768f94f313881c57f094888bc544f1ccbb1d6028d518dd02554edd48e824897b0904aad5760e6a707a4ead5233d84ead4bd1749544c845d80ef0b4fd2cbb26e46051a97612fd04bd6ec05331b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Offset 85 0x10020c03000 0x6f81c0b4001 :=
  check 8 8 15 0x9f5e91b410a727d7b2143415319484bf9a89d11aa72fc9b5eb9c1fd4e5d84ea25235a853c3c44aeca946e1a12f53b75232f4a92ee0212e9f2d49b2ec0774ba4e731ca4601de4f5b80a5d521a72140469a7c0ca87388ba44a26975a82052e44ad5772f85810291a1d6a53c5c45e5f0140c04093e5e9740c9b46d4e121a6c8c815a9530d73a644364a8da4223701434282518dc542fce2489ec894684056b3524c2d64227e0248c8c13ab590a2532a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Offset 85 0x100020c03000 0x7f81c0b4001 :=
  check 9 9 20 0x8f9a97e028d1310bf31b74b548c6ea64e31d048b76320e2b52e412ee7538975a936812765209740ae4b58e84ec4c792fc2054e2457e4ea1f1701e4fe4ba05314054ee742d7a091ae50d07154afc9b98c754601cd471d4b9a7512548bad4dd1e4bd0738a76ec76a2810dd86a44274f251c0533252121175fce45fc650d26502518dd16f8997ee742c9528d234882266ea309f5faf52904dafd524d54e5a92ae709f53848e7651518f67391e1362b3235191e3f27d4b1ccea13f4fafc7929d7a94a2f1d988699ba9508d5faf4a380c6c13a8cc5c9b39e9611b318e9328091d11d9f8fe4f9372302363a711466280932b551813f3746c550943d1948c21a9122cb536849937234eb9c0e33148ce72fc757eb711e2244a6567f1948e88e995ba86a3d321a6855487b1769da5c10d989b51a4092e4cb4ce75380971edcf2b2ed1a1028508dcdcfe9923dbaa7044a15cea903fa5c899f818d022ea5c6145d1e1ec890713d9130d1742f93e3f91e84b7532b54a82266e53cfc0feb79f93f230993991d08d8c9764cc367e4793e9723209ba6cdd1208d3f91f3727d2e3d84ca6c1324f86a368c8cb3f27e46b511e16b4d4a88f4490d089a6aed3b27d1a434254ff374049106b3b9120e6513f8f680ad532dd51839c6c245164d831a2c9144a2a8f0718e825d02dd2348926e9a73a528bad4112635e8d2408894d88696c8b15598a331b4faa446c9b22d3eb7095c351222aa911547a24954ed0d4f80809652251256462773748c95449370d1f4d208dc069f4d04ac3473a6c8c112731ae9a3191edd464358fe08b329fc6b2f82c99dba8a92e22f1b26c23cfe399ad133708ba2cbe3591e11e6b4484fcddba4ba367146a8d7f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Offset 85 0x20c03000 0x17f81c0b4001 :=
  check 8 9 16 0x2640e6a74892e2656a5e9532f26c0b56eadd3654afc34d3253a5a97a660d33148c971ec8d5182056a539528dcbe322a454822d52693741c6728d9d8a247a8cbd5fc4c48d460a39bcc4dd88888c6c17f359da3688adc5b897cd5ba992a61f1702057b4b92810e8188ad4bd6e810d5a9dce69f2eca913a0e2871f488c4c775497628b4f1dd0d44d6a3ca5c22d1e0359ce8a86c9d0f2131b26d115ab7532223270b54caed0f13e9089090f354e813e8f39823e4e735acbd323cb756f0b0d35e87b08f4da268bad4a9888bb13a54c8c0875a9ee3e918b55d91e48a1e972662226b22c9b5a97add4c84861e5da4e3acd5112649d888a05324d8ee5cc8d6ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Offset 85 0x20060c41000 0x781c0b6001 :=
  check 9 8 21 0x3b4814b96d5252c649d2567ea34bd2752cb304aa957612a53c0525465463f82054ea322d3a86c5c5491625f194ea5208154ca61b0f019ec30f22ea32d82bb0f97982479465fc6525092a453a40808d9c9c57e9d51c7d16095549471f5dccc1193a9cc854951d11a4653d3e80ea5798a4a4c9952ac15181962f2504c9ce4ac14c49b2f519538bb0772ea5428d2a5391e4d847c9e32dd52a1a25a0bf2ec448d296629ea5411b2f438252bd459c4752357e4d94e0813e9c4a751c644c52747d2f466230d54c6c4689911b194f4fa24b1b45d2a8082663694c95014654e23280a9d7a296f947449c650d051a05ba3892a2061a0fa3b8ca9c24f052fe324aa1ab34e91b1358db744f64f0127446e7a82840a8c8da3ca72cdba80c654a2370d405190718ca021f24696d4ea31760cb5b8da1e24f114a61a80a2e9501f4b73f1353aa8e3680966223191298cc6d174050d45afd5303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Offset 85 0x8060c41000 0x2781c0b6001 :=
  check 7 6 14 0x809f41c5ba4da74b111649c276a35fc849138936089d1ce2995e81953b130bd32c0cbb45c0e68f9392e5da541471345cd62da565db749b58c944de624097e8984de564d9769512b9b936dd58c441ec9ea548fa1a6a05da6a3a5e9c54e2f409b98ccb3d4b64e1b4bb3fa5562c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Offset 85 0x60c41000 0x2f81c0b6001 :=
  check 9 8 18 0x91c653143513051c653a28d6a5dc6d1108f5896a10f53994a560822672a3095ac4a53f84bcf5824e9672743e2629c07b5dcaca33f8e24f53693a542d44451eb193c3408d51cd53a0d29d2449b19c0ca579aa8d620ee9b29c8b0793f8cea3045a249b9ba3d4add01a6729d5189cbb51503e99cb245a8cc15294f198dc1449e3e176712a48b1fc9b2a60fa998ba8d028685ecbc5667284a8c3f8abd4d175da4e59cdc24f114cc364647826a819ca8c1ed2e23d4a549672721b0f89c04116bf4e96214b019a886a9c4056abf21a98a0252a251a3e84d6028123a8a94f0d1cd5223a8d047476bf9d8f69d07d4091ea58c88109aa04bd38ad493a2e9aac4084cd57e711f5028e884a056a4d5624aa8c4a81027f5aa3c9744cb324e4e9992858c2411aa52f48517b0998a24162a32966289a4add05894d322949d01d4e24b4e8256929d5894a7f1cd1f270915284a6c2a0a8e3b44c13a7f6e91a89a95471905fcc63a4a891ac61a49d328c9312271d4a4294fa46c650d264b151aa6361bb194041473546636479fc528529028f51a0a5f81ee26972cd05025dba7189a0a8f2fe4eb5047c9e4a4144b899479665fc9e1a9a811f2735c34263612497f1b2edbab104fe3b318d9029493244cbf0d29529c812c44fe365da8c24d2a5190e5994e45a661aa98883ea8ca70a51171780a564d62a04baf54f618ca3a88a3c3e9194d54625719539325890507347ac4bb29ca31c52b29008aa38ecc5122248d0aea72963293c6d8303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Offset 85 0x400a0c41000 0x785c0b6001 :=
  check 9 8 20 0x2263a1fd82113014ad0d54962a326c12b0d4466e1378e9d5524da42089519625391f4b058cfcfebb89821a8d2953614a9b5dcfd0b077a1826e1ab12967eab83b14a9b2c546202a52c49520c895dd442025d9689b58a1a52a4285a12338254fe9b5189520ca314658a6c895d9d64645a5c46cba048a548996a3a7511346c9b319164aa354646d7a4ac406469b3f42873f958c1405367ea8c10160a6e4695a6a449fabb22c1128b26d014e4a72dc6d4a29c8f25495895a3c955d9468d9fc5381c4ea7b16d2e0d68da3d4641a3408d4367f2338813d1a7129d46254835d82ecdf2d8da6d630512e11e1019ca6cff1b041cf62e137318e8476168588a3e03b9749f4b16c262fd28a2285902858da2c09b2bbf48f2369626c7d23d0a9ca8c26e568590245a72975287f0959ca6ca701d536714de562da16974cc46d1e0813291a4f1d536a358b7412384a5d6211a06f9b944718e81be6ebd206228687112d8892d8093417b4b98a824c51a48bf6368b25697045d04a20fb114084de3a512450146a8d52bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Offset 85 0x40020c41800 0x78dc0b6001 :=
  check 8 7 15 0x254484fe9b22c4c5fa4d912a72f4b113606f529fc07f919bc95529469b4d60305082936021027726cbb4a87f11f86c149b518a31055d9369558a344a4f951896c848d3f51352850cba46cb56244838a8d0f2ec8d0b1909137ea22959889b089a35051eea248d367ea8c12abb89a5681a4687ac48b86813723abaec77022626bb26ea631a8d0f29e029711d235464452a5281f52f3f08b4a84ae7f394b84aa2c7b2c5468d2070b8682964289a0a4ac6c1ed1a8591617a6587a229711b3fa6a46a8e02b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Offset 85 0x40020c41000 0x78dc0b6801 :=
  check 9 8 19 0x5d917809da8926c0b2b186a03050bb81812a9b91a5686aa5052143e92aa5a89f29711a23a7f2349b4154a38846a6c8f58b7423a829c61a808176b1206a30d404dd47821b4d4c90410329869da82cac7b4a80e2bb4694b3113276c35052040f48d9aa0b0148512b5023b3345d0c8d3882567127a2d360e2814146908986a028d5a89543423647014c51d54afc14e133215acd5432fca909b8795211a9d022ce233a5a46a35a846a8cbd2a57f314482c51b050589c60abf43c7f48c14b052fd469b046c5546a92650b4a885ad4a72fc8285aaa54352a8c7b0a5a961e5e9592f48f5aa660220a9b136a742c21ea580a525ea3a58a2691a64bf1095a882a751a2a91631a024d8fe85a3c1627119852c064611a9d5f8a7224bf038a752223d6305455239a8458cc8096c82afd2345536a36ec6c26a54c4d6a878b5028a2d52bd5f90f26e28d3617e5754cb52a26c28a7f4ac14bf081a8d7ea942c163375d92b1324a91240aee26058cde5645a8d52044aed332d85ad61a11396c2c20a5fdb5365aa864ca171b8088500fcf27f4c8959fd1b42e264ad1f2068da3e0a2567f25c2d92e9b46d46a502fe1e7b42d2e0d29525d3212f2b09ca66bf38a6f4314a295124ccd546b511e131879ed2e51840cf69746ca33f88da068f85807995a661e7f216974cc0ca9795a36a34dac5bb1101a5171f44c9b4a845c7d1b2364da34936ea1a43531235170f70511f81a2e4aa1a82b754e2261231f82a6287a541370f99828d36792563612e459e4954140f33d4aa8e3e1319acf47d2550b0479ae0685a668d9de26dd5290b04ba550d329370f08d12d348ea46cc53d44d2a4461abf5497afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Offset 85 0x100020c41800 0x4785c0b6001 :=
  check 8 8 17 0x294b128c297018da520934ad361a8d11e2267d52838a3d1b081a0a3a94c7d46063468eaa32f4a52049f4bc64255021029758a1a257290b1869029753c3ca882531f7ea94b14a84688d519223792e8f23aa72963210f37c9c43d0ab127ca311f519628d86c14858651cc8149d0b4b83a91a52903195188b16b86a5c4351a2063280a22a34493e48d0523e2927b4bc9cac8fa4fc2d2a13f9a94a80a4a89a1a93a168ba223314a6f2328288e8fa6f204e21624a8ed1a51a5d1eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Offset 85 0x120020c41000 0x4785c0b6801 :=
  check 8 8 17 0x28c2754e54854902a71f54652ca5130bd2a4ca3e94b1d404086a8e76459f47b23cbb2f6520faa92944c62643a75118ea5c2533d3e82050e2ea5d014344ba55525e819d3a8692f3b0174da4a9c44a8fa814e9ed4e1298c92a85a74a559c3c1bd2223d4a11a6f071288ba3294eb328c093c4d6647a749f22ce288af42b91e4ea9633050a34681e62e7b40a6212789a4a8fbe41f4e24892705598a2c5c4660a85a3c23f0545a7653a169d44444e2208cd3cdf2782a6a8bc6d4add0753993e08d9a8cc4c63a829d45f8d88dc741bb3527c7c1234192a33174588c9c426a758dc152911f45be56601bccf2545a36829c48d80e647d2d226b46c5341511214e29f25d7a26b1747511021d7a7123495a5ca50d27410d8799ca399837a74a38fa2e8b08caf6524c63a08c926d73149e229ac6d52bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Offset 85 0x8100020c41000 0x6785c0b6801 :=
  check 8 7 16 0x4cc8c5e84ac2e4a8ca2680ad40fab540afd05085b756252885a556a5d87d092c9cf65db75054650b0798ed152e22e8b09ccd6b695a0a4aad44aac57e8f159368a30a39994ab5246329888797f25052ad49f47c657b2903eaa57e5a80e28f4fafd051eca75e93236a3a28f134acbf0a589a0295a465fc9c2fe6b192650b6ec6c5f82564e695160a25c1c64e85932952ccbf29ca36e8990734a9161035551a32bf54851b74464b151aa411edd4ca330b05fa3d6212a829626d4b84b91edd4c9524fc9d6b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Offset 85 0x100020c41000 0x806785c0b6801 :=
  check 9 8 16 0x131435010449455207b2fa9d3a80c64b10466768191a1a47a0a58a5c264714e846a3d62dd08bc066a8681f503014a50d5482762e8d2027d23c38c74dd435058cad4204fa10313449ba11add0819aa0a45c65293892a232811a426b613890286a028d5a869234448e28154afc4e853af41bd3a1771d42d2eb16e88ba2c50656b15f8949027125d1d42c950dd38a1a0fe594e92ab15a82ee4687256a71dc8f0814784ae6a40d2d2338891c352ab50a0ad51e09d899c56627452c97858f68f5894edd4c825323474fa4aaa40977ca3d62dd23a0718ea2f354792ab50f93f9024644665291a0469296f93884066a814756a4a838c742ebe4854d45aa1a3e4fa42a0552bf51c942a6024d5464285283ea4541405474942cbd8c84d54e712448f09f29e32bd09d37844a454642a952312786a7ab18288b27ca50829c53a529bc2c64a4aa022825ec050d2c646991058c90544882a247d1053ec65172c501a592a0a71908132a249591a8d6a28c28d4a9ac151742c9f813aa352946328b93b4d6174b029493054764e052c660a49e174f51d132ed1e6f10b4c84164e851dd35465665d8294fa82c6547236e92523a82a824091a9d2540e69d59ac421b2322e2a13f98d2d418eaa412ce62342366a379c40e2bd39a7d012056a10d2c92a9d58a3c2351210325374e2020652679fc8d1f13f47ce2a0c163226271234dd04d60b6138a4698a8220a03195a81f632812342268998c750d4051f54a8d7f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Offset 85 0x1000020c41000 0x14785c0b6001 :=
  check 9 8 20 0x7311b1b22c974faf40dd5dd0e46286bb4d84dc9d094d48310d4a9069a97ac114c8519c031c9cde75234c2a597a4aa3d2eb104f9fd824592208559a2c8d0ee912c49526c4db04898d818e4e1626098c6b469fc6ea2c831360c72b14d1326e4e45a5d1ea51160c6970630c28b19c9182849e925d52c956ec6d4a5d82231ba09cc113058da94952ec4451646912318ee86a5d6a12f2f0876ec6c814851323c3b8ca223134baa4bb02f66f0f4091e49d0f22c97c6dbaa52223751e4352a12f4792f272f452d1e43c6d0f424ca25e286738dd2cee59839acd1b1fc7725cbb22c9544ad532044aa64e86a7ca509f9ba5cb32ec4d53e2f4224fe4b9228f52977050974f81766790d149903d136972464e8f05782a431b52b75d223d1b09b82822f273f9170504d98e4e9747a942f4e64782553e5e89f3f8cf4f2241132da28fa5e94a979385ea5e1e116a52249508b47a7e36b560c0449492936c1589523061e0c63ba2e5eac49d01fe8ab12e902990166999bc9d0f5893e5dc45ba82be48984365e899f5524a9825e97604a9cd532509b529670187852c7c11a9f5e8bb095489824dc6c93a3d4ae9828414ea712449944c9f081748e95992a41a0208f4bc051f44c20d1abb43ca61295da048f08b8fa5f1b4ccee4a42066b014da95bafd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Offset 85 0x4000020c41000 0x114785c0b6001 :=
  check 8 10 20 0x3ccf4a942c6d2509b5e84dd6a6e91a4ba1b2f04dd4d03231cc0a545c5c9b4468612ab554c6d134c89b1132d90586a36a708b8d92e86ad58301090a15ba0e6dd589528080a6a732cdd2960be48d85ea1a4aca51b6082628d38cec10b179d9ec911cc1027b42886c5ce637a331b1023790e3da6d3a0bf929c5010122754594e4d88c96cf64cd2c671fc9e09999d646f3b5052fce606f3c9cc5d2650a86a756611c29e7a12a574da331b0f246e024aa3e89a04165949e5056ea754a21c11997ceccea74049504367e7d09d2ea1a8b26676972cc9b00e2ed8ca4a98a228b13a9b9988e97412d2ea566280c448d4d63686afd52fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Offset 85 0x20c41000 0x514785c0b6001 :=
  check 9 10 18 0x10542a74a52d4a902c53a8f3790553c9d2f088bf552bf14a1bab121a4e8b65aacc993d8222b1295d30520a6ebe6561faa9264b12fc03051a5a98e0aa52766e58a3c3d82fe7f117ea121bc05b2b975d242a944664e9d829da5aace367f08d5896a3e5021f27b4793a7682da95fa54895895ba61a08ca965653ba4bd2d51e4ec14023d7f2538cd54318cc158952f90516326ececb60814ece50d3d97efd9f808f58ba60a20a6e92df32b076c657a4aa5a4c93a095c95ba82be5624056a7b93a5c415d213afd404f929c29cd71f2fc9e13574cdced2a6564b426a819cc0454be50905fa4d3a47bf62e09d8ccbc21a4acbce2529224ac4ad1eb12544d51e9194a86b05d3051ba1398ca9d3a609528686ec35192952e2757e47bf42c60a1359ca86713f41f502a95f982f99f80a74ec64bf2dbf52b3e66616aed3f446602dd0892d842bf5358f826add2bba5159b96a8ea5f05105445fa5aafe36a3222222977e88908d9ba560a7c81471b74cdc5b00fee944a05ba8292e46c0440841a05ba4ba0a4abf54a047cae6e2d90e519fc0652f52e8f255baf95885ec05522544aa8d1b294a91174c852e2e82ce51b519170f72747d194dd1b88c056abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Offset 85 0x10060c01800 0x781c0f6001 :=
  check 9 9 17 0x44a0411abd1fe26069449049982a5c0d7031fd1e23c2048fa0c648d3e87fa5c9323c7f4a905105959fc23e36fd46572a512e040c9d2e469332946c24b1544c994b9268f6e8972ec2d435926734792e5dc9c11b939cc978aa3411540c9dba20b3f4b8abc551720a9091b1b5d9267f4aac4416364ba2644845c252dd2e4bf058dd0c2368b86c4b18e86379027fa2abb3f8265764f4fc7f082a94814a97248a4a02fd04ba40b75254ca625ec6dfa44c2ec140792c9f682a510213d1e52847d252ebd8ca9c1ba953b92e5381c52a5740882a44975c9621fb1b232b94dd2929c46a0a236fd4c93cb124c819783760a7cc4d1b0898aa0a4aa35fe06ec14f97fc4d1746c8112d3ac64a504054a75288ca4ba4afd1298aa0a8da2e44a328d4781f32131c4d234dc09e46ce62e4ba2a8ccfc7301f48da1ce49e094d1dfb6f3fce71b12e4c91a53844c14b208d7ec6d152249348dba58aecfea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Offset 85 0x18020c01800 0x785c0f6001 :=
  check 8 8 15 0x2f626a726ca30814d838a3c7f1be4e227278184ca4c81519f50b2c45883c9f62a9c94b1597f91e52c3c2ecb14dc2e5a8982c4a3959fc9b4fc9f14e519628f4a481928218399bca52054e6326e4b90690ac4bb1324085d519375893e52a524a411e7d5396296a1e4fcde4e7f21e081934ae4194a8a9ba2a51a6e7a950e20994790449ce67f2f40958ac9cde1f5325e994ff0879966e9b5381f52a7f12da1936ff27d46051d0cf32d2f497049ccf0f4183ea6d2742d2e81a3d4b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Offset 85 0x210020c01800 0xf85c0f6001 :=
  check 9 8 21 0x9549a3c4c85e99cde22e4b24d2b47a9cb502651f5924e7a0df010479567a3bb74fd5e8955c96a9f086a6536478264d248c344db756210a6f024602652ea549b2249945c9f23d4e11e95528b5080a44ba52a9c9325414a6f299ba9f5c9fc3fd620aebd254b94f84f9746f3fd4e0954ca6c2730d12191a72dd4dac44d88f137014aa94b913610152a6d2a388466825d3f5724490a9f0852e8b9529624c86ea64374daff2fa9cff1b0b54d94a5c8529265f53844af4913f499086a4e4eb126cb52e4a54785c9126b24c08d498df274dce68f1195396a529125cc6d3f030295729f859193f54e4d86eac41e54ab9079529ba5ea9e7e3f51926c4553f0b0869ba1bb433f5727fba87fb74b9294fd4654f3f02ecfd4f0349c820b153cfc58854e773f5c8e67f0a53fa168f16a1274b3757286a7d060ff58c3417a8f3fd0d20a244992753a164fb74a54ca5c1fed67e8468892e4ff3f9191e5389b11348e7e8ab75012e4b57f8465fab95286ea4c7b434ff26c1fd2a3496252ce4172fdb79cc8d27a0aa7f235ba52973151dc252fd49c0ebe13f46d23a1cb4fd02e9fd19a188dca5fa7926d0d086bfd1e09b86bfd122e92ab512a44822636552e4fe499227e936dd2b89b11a4da24236fda580ca7780bfc7f4da54358ee7e9261fe9b48b7532a303aa243fd1247a349306e9d48d3f9fa1fd322b9364ba5477518137595ea24950fe47a1a4d886a6dfe2f9fa995389311e4d92a1292aa3d26dd435621367f09b7fc05190c64a92b9689a429fa8cae54abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Offset 85 0x10020c01800 0x20f85c0f6001 :=
  check 9 9 21 0x232a3119278409e4955c848995192554e0e49304aa3cca172952d4ae3ea0408f5d8fe65afa354729044a0c653750107d418f2959fc29b414a50127bf54e07f90a5465225015a84aad42261a8d125a0a5280bf5469911a08cc0cf28f2253e4850127c8907920d024f9131926411f1940bf54ebd0a34790249cfd0bd5a91a8f80810f2b96e7afd4c5272ec7f4a89f2544114c8503cd36428992a25576830a347ad572a5093c542352d8acc436c94b54a83fa4c950242953faeca743d37a188f27aa793c54996e84aaed0f09cd44a398a3424e5e0caa724c833f841a4d235d96b2786ac4252435625ea649347811f214050d20d3d3e0955ca7c9b089a3d724a9364fa944a52a09b8aa3dba08d4792a4dd361ab13f820d72408a64497a9f097d144be530d2e5015a92b276b92052f528a085ea3dbb154a412a7323e9b0d58852a54b917a8914d3f274b8465032912a12995a551e40a9424b154a823d3681195bab104aa3c2e92a9716d014654ab9878227199481e4de93094cacbe970979092a7f5ca94047a3693154a869094a54fe4992e41849c5d1f156ea1ab15dc2c02ed4b2b85d2425d4a58817699a49e4b18d902859469b2d52a049a5b4d5293f0b5c9125e89b058a34ee21ea507724a353626c4da3529989129514609f859465352902b905e94e79a5808da5cfe872951a2613725ca74304b994fe9529c77017a5ba1ca67e3ba6d0b58b762a0dd46936a343d2f2ec11a4da8e8a950132ddb3cfd4689a42878950caa325d0f2d53612ab5027e6b2eea22b38a628992a4ca92a346a5e0954fa5e17290375366924652b18680bb4da554e09b9ca34754b5468584869f0b06947a34a712a87a6d4b4d089858a529e2635a2a2932d07d27a6d1b90af602ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Offset 81 0x40022c018001 0x1781c0f60010 :=
  check 9 11 18 0x3aa5c9340c7726a94a1afd126b722427f293e84f9d50544a34a72c412989d84474ea82932894683bccc23e6b1339dfa1573bccd6e6b0774487f012eb938cd4ee2fd2e2626b1d135b99131f11b238196e7b0891b81f51a9a91e88994772262a0d68d4d48f3f47f264474e2770264ca5d9ca262626b154751f1dc8981a2c50d1e5b82de3f43458ee898f604163e77a5bf54329c6311545adcb604fa19fe464a446bf5152dca723e47d6e9a905899dc3f88f469023a9328973c6c02b9fce61a8e90520b0d476060e2752643586b4a9168d2c40ea6b7e9dc19a9c071949f46653932b71ee96086d44c61ad2a44a34710444d67d4699ca706b4c916b71fe6e1dc09eb7359053f8cf3f47c1128d33c0d399182551a3194f4d0a71f4fe20440a251a5c894c3505445fa899141ee5217239828c63f962714dd2f2b08988886d2d159492e8e84784498ccf33071278792056e479ac974682aa04910919ad3394a34b558832c3416e633e9023c96a3fcdd1b1498ea5280a3686c8d329b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Offset 81 0x40022c018000 0x1781c0f60011 :=
  check 9 8 17 0x1c60b353f6063f92e2241372382a228ea3f031fc975ea7c45847cbc8b4153213c1ac8e4f92b4ca2c43d1612695c3c1b6368b46c14e94dadc0fe9545880d151d2251e05385c0c8b4f8256225d3a4a38959ecfe8fc4d0308f44888a561e819d30b4b8808309fc8b4aa64bd08b8dba536b5052c8a4b2f96314d88a0a8552c132457e8fe4d97a27f1182a5e1e1365b998851027484ae225d0e795a648f245fa08f828f2995b9cc9b06d889321332b16d1f8282257a5b749fe3610f95c1486848c14991f47995a2e98bf421f2b4360a4a90274a6e06a70e63f8879ec4b16d031033ac2d2e13742d1b031fd1b0819eebe2b8d68da664c96e65038a36063f92e774782626188c3c39e868bc6c2051e49add4e22aa5a1a95c3c4ae368aa6e869d23b9fc1033f43e569707748881a447f368e224c0e2679fa6e3c91f0346c97468879fc9740c774352b05085cad37476063fa369912e123388499be1e672447725d1a12f373a5024c84cc6d1525c913faf536b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Offset 85 0x40020c01820 0x1781e0f6001 :=
  check 9 8 20 0x17a9711a2363a90a8c1374d4b6229503ea5c5b9f8710ff054bc888634491e3fa8c9927cb101c4899597d464793e4ba063ea551a12a8f089255328b022e534f22513a5a5c7f8584449aa32656e07d0c68d9ba8c47d1a81c1482ac499099c465a48cf60ca9951a55370d06d1128d2966a25a469748925c9b29426f459990f858f652a36998888f0a59691aa316f89c3c514a596c6e0a03ece54a4ca3c890459f4898591a4c8ee3fa5c4c89cc6e0a9b5ec042dcfa0aa8904ce56a33e8954d91e368ee3fca54146842cfa4dc854a0fa4493f391cc4d6269711b5284b4ff1b4d890c2c8d4bc057a5892b0714bc4d0d46c478434ae69235468907f5892e51912951124689cc6e028182aac49f4aa6e0ae90959b54a8e91222c03e9d47b6d113053a686a3105a1a5ce2022c56a5256731b09ea343c408653d8b6973f8458fe8f08138a7c2527d5290232a5c8925616b9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Offset 85 0x40060c01800 0x1781e0f6021 :=
  check 7 7 13 0x12d252147298fbf513454894840793fd657a11b9aa354616321235290a33191b3a91a2972d11ba09d54afd4552b3103ea361e5da6652cbb5383e52a448fa711165d9fc414ca47a6a18d128d5182427752a2c93116a314b2350ca75bc040fb219481125b388fe5b9d63a0eb1382a020539591232a6a42a054e0b71b1ecbb13982a424bcac46e5a25f2b4c63a9aa0afd10547add4ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Offset 75 0x10008300600001 0x5e1783d808400 :=
  check 9 7 18 0xfd5c91a3e97a5880e68da4a8cbd2e5d31d434990fe23afd9591608d51c7c932948f2e4a707749a3e539325ebf6962029911a9529cb94a48908d3e9d244af48b5dc4c27ca64493611e954044054a9b1941f4a6b9225770b01d63a80d0d465881ed4658cac2554a51aecfe10152d440994494ea23da8d352f43d9fc4f94a58a4c12aa32c43a44aed1a23b2b25695206b940497ac4992242e495a5a7e161e43ca946902c5d28d86a2a40ca4f90e94054abd4dc8c225761768f27c9546811a6781d453645823546539374b07b1fea631aec9f22e024ac8d12a1460696c7c28d121630d234bd4dc8c2ed1e4a9fa23d4a21a8f58823c825353c4c2251a3f54a5d962235364f94f1d749130bb2f9fc8b12952bf4715cc1404d9e4fe85a544ad2a98a0a89a3c810959fc933d9162432b85ae54a04aceb4996a1a955890307ec4d724aa1a3f9ec8921a4aa6c1630d429fa3e9323183f6be394a97b2b4054f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Offset 75 0x10008300600000 0x5e1783d808401 :=
  check 9 9 20 0x2029b096be4fa03091e568b0949bc5a319329b4aa9409b4ad4a4c91d2a1152398d172654b80a9c8923a0fd29a4c95a2d1d29d4ab92f4b11760a78fa46e90a596ae66a05c94f1f8d976e97e81014fba50f44af481a1eb12ec2ed0f91916237014add2a54d85d9b48d8715194a14a5dc6ca343d362956f2d027d2a52cb51d3f8519d445a95035b9fab905ba7d1e538fd4a88b09f94a56fd1fd4a5e90a5d847dfa8ea953644ba4f3050b13b93628e62aa8519f49f26dd208fa249b5196f4d09b0409f56e4f8fea32c6528eba61a04daf53e5bc6c52aec12aa5a684da54651f532a3808404fa9904d93602094d25fb2b4052aa52f44550d4aac489878445365d92ab101768fa5d452b2567291a3e97a225882299d36a308b2ed368789c9c4bb47e0691adc044af53f1b2ecda5b94609527d124da8cb724533010890fea52c49b8d89f1629b294252a54a8e26d2260603329a3c891394d89f449fa8dc749551ba60a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Offset 85 0x100060c01800 0x5781c0f6001 :=
  check 8 8 17 0x518464d7255392e4a891a4440a5cb123499131469fa95948a505dadc87234faa32c44f6624a632a78d82625d8dbf41fa774082d64a814b90a5296f1d2cc5283763a8129546488b782a53195c833a1c2656e7ea6a8cca45b846512bb16d4e5292b1b20a1771910b055396a4a94a20a9721c952cdfa5bae4bf3f0a78c88ca9c959b9bc19cd64596e0b73e94f2505993cf6954665208727a9c476a29725412ea53c90e4aa0a59bf5730f04bc4cb1928889cc4f4dd2a8c94a16a4b8bc715c813146a55622f24cb72e4a5258dd0889cd1a0ef11415ba5eac4b9038bf49e43a329ba9c9b9727ea941c5ba113154a51d4691d7ea32a33580b79b8ed4e730578baae46a8ea310e360b55293ca712a0e30f5394a9721cf61c4224b5408d2a3264fd29452add168f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Offset 85 0x100020c01820 0x5785c0f6001 :=
  check 9 8 18 0xbd2c4950295168f9a846a64a55e92a5cc0447847ba54a1d2a52351f4a54719112465464c93e136dd09b878de871314d9128c9c51e1368cc944d828d033b1ae327d94807d2dcfd17a5a472509ecd696891460de8f4da4edd8d89904a5367146a325ba1c0e28946a325ba8c1476f468da40ac5138694a0dd31a04a50389f44962e815192e52c65275cc7444d121469b08d97e2689205ba4686ea7c9b06e93d1eb144c4ca5cb393847a9414a7d374819fa2e4fa8e32132b11f43ea8c9f5bc444d846cba58c9d2a09b1c9c632028c74e28d264898683ba548926c4f9364ac6c97089254df0d2dca505537ab24d89b5b82de6e6d2354a8f7484793e4bcf48bc6535435730514f43829c34814a52e5284e63651d162792f4f4d96e04a93d3258a1cb729416ca640525416368687490e82a2d6e9b2e413265aba1a45972978f82dd1687254b1414a4825e4a7d8cca4252874bae61e0953c9164111d20ae4a51015cc640798ec944a80874c6e1a82a6d3e12b466530f2b22250d254dd2dd3211ae91c4dd2e4992553e731324d89b264b98294a1729f095c14da3ea95d24aa2c869722352a11b05405252f494a9535464b9749594741c63b0d204a558a5d1f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Offset 85 0x100022c01800 0x5785c0f6021 :=
  check 9 9 19 0xb10938ca3e5da9c7d44c26d6289c4517022a9cde7b12e1c5198e8894fa8c0770b5994e4c84bac442d3e1cd2e3e90eb32ec25d62112bb25e0a8b8e6a72984151187a347906b4d92e1054b934790de73858ae91accbb14f9d82a30f9da326582a2ea733808d9a954be919370527c8151cdc45976282b18582f523192c513829460bd4dc94519627106b9fa1e870b187c5cac9268ba1e37c14988970654dc95628092a829128ca2651c46a62ec1493a69f1558c2ca710b5894e5d885ac4a737c14a3028d1663236b6132b18594e2241ad1aa32c57611b5321ca3ac50b27d37119ba3c4891123f0b49c9b4a88fc2c9b4c847d0e95099a5a225d8de8f046aecde9ba6d6208e9d4b6919765882363a9b1d505438c60af11474bb2fcfc8cc7c1371da5a3d4601593c2229b3f5352796cbb43cfc444b14da327e88c93e0a929bc233479b82f576553f50537a3d1f53c6c13695588136b34648da5a1c4c83882068f514491f4d071a3927394c51aa31320933bd3539024d4447ce4e28da6d1ab18e8262fd2e932a704c9317e93d192267e2333747a264f810f19224fa40cfc137332ee6e8f0898ea7d1aa32cc236464b8859768737899cdd1d25c9947926b188811b239f84fea29b04fced0a46c9e2274d3453888a9d0a4451a44c6404f9a64f11ad9262766f04da9e7e938e92b3982c3416d3e3292e518127258ca8c1b4a64654e4b8053abd44e231c654681214b38e827ceb1910f2e88cd7c0b6e99aa7cb33aa440e29759a160ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Offset 75 0x40008300600001 0x15e1783d808400 :=
  check 8 7 17 0x1035112509546c34e9196a2bb025c2d665282c616652053607d5993652cdc43562bb51c93a79bcb921a102869f5369a892ca50d2e6171f0519c4952e4b6224b9436169f1725297a47852cddd221a5d88811ea33890e4fa04136a34694b29047c8946a8cb39c94f0d00f74b38a8cfa1134298d0b52ae63b19085a2258cdd7a9e91a7e84dac4a78680de7b8ea9ca5255024a44aac43da9d1e12aa529d730f085acdd24a9468c91a0915992a8fba519949320fd8facca753c9f28c8d2651d398bd23a52c649505eac4c65194a4d91ae92651e42c9c89cc74911a4e2b327cbb29c9b11d58912499768d2561a12a8593e5d1a4fd08ecfc9f3a4c64a5191e5faa51c57305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Offset 75 0x40008300600000 0x15e1783d808401 :=
  check 9 9 16 0x5ec443e67ab705e9964653ca4a502f632a732a041024f53a3c43829e9efd2dd4a59a52b92c48f81f27393cac23d4afd4a88e9c48ea249b0714f94e91296320913892b2704faf4e224f3b5392a95c6c4ae364647142e4e8f031a167a4a82de3ea72248f42c9536838a141c50aa708b47a94b15ecddd21366913613b9ea56b72249b53a442dd3e08f8e922512c4244cab72254e85048ac476958687e92952a544750a48824ce28f2cc4750a88a9d7a4d94b1909b34808f9ea7cdb29465224a827e363f52a5726d4a44ba424d4a4a846d4b414a63a08cca51f2da95fab93cc143a54a16f1f5181d31743ac4a34a846e930d2624aa027496e6f101436171f4d91211b51a242030b8da6c77044a8e1a811cd3e08f3e9e4e904daf4e245dd244a7c08b9bba5133ea02a52ec8ba3a1379fc4517449d20e640c7440a24e98f8204e31d06388a3c653a5014da8e3210143a6c8f09547a94bd21ab187828d1f1d194b7244a5012669a59368f8ac47d124dc74915180e67749a471d58826a6c2369ca6c9f8e9c56f0d047cd2bd4f9624a84fd7c4ad268f26c872dd4609f26a3d4a48894a1a951c48936ba60a8d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Offset 85 0x8020c01800 0x15781c0f6001 :=
  check 8 8 15 0x1c407391d2d6658c2c2ed4e4b9460fd4bacc4ba9c16e6b4ca8cfae724e092cde564dcb6160b1329fcbb28cfd23e0a0fd2bca4970b33f891ca4f6a191f3d87889c950f082d367a1029743c8f1cc4ae8a94aee867f08f3f92d4141cd1e6b4ec40a52bb58839a5d6727040c3c87a94bb2ce564a63e88bf5ce95132041676919697b0f44d4e12d73c7d46858b72cc0a3a5cde66e7398295170f01f52f395297651c4c13982a94b741a5a4d85ec15132552e3c8ca5dc2d1f01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Offset 85 0x20020c01800 0x15f81c0f6001 :=
  check 9 9 19 0x27e9986c44b90a3a5c8d4091e106812348f88c6425c0ff3f96c353346c8f12b86ace22dd05194e52d85d28ca5e28c22cf2a52557247c1412b3a9cd0d444bd59844e56a55c93e4ac12b294ad664d91a47a365e9765c89504fd2e871b44c8f4ac23e9e959764aae54ae982892ae41ac8374822cbba79bc9f4d8a79064f9cc23e368b4ac7f4cadc21a972e8ea29b0d237050959f652754a820a838fc6d27094c7d0d44493a7a569727c9b4c972b36ec2c4a65e439662957240a2682a1a08f4aa9c23d2aa52f50144cb3082c2d4a59ae423d4a0dd8b94c4b18c6f20d4e59895a9cb34dc6d0d3f84156e9b294952cc2dd4a5980f2952ba94bd53c6c24d4a59ae50d03ec2d054d84cadc0a325406171b475665c8571bd0120411935adcf2418beb92348f52a1a1294cb75191bab3254bd2e40ba9540636408239e57247a950d30a2e9602454f199da172f173054351312b1730b445294a88f2e60a86a267f938254ea4caccbd12a2554e5ea168104aa969e8f20a082d3e771d082d3e5680c2d4a59ae50d4bc3c146772cc8b2f49599a0a233114085ba8c29e56bb2cd2752e52095ca503192550108cced2e82a957211e954040fe955dae42225d08132a64bd294b95da9c49519232b9406763991ea38b84aa94045d3dbab74c94b25d4e4aca49584f656954c5195285552f2b53a3c25d020979ec044ae62968da2563f4ad3535475194154a59ae61e0459de3e95b744582ecae5d4a87f5c91ea50955297a14b313f820ab72ea4427a651f5ba992222971f4c90292a54e6111264ba40a54a51bd76a709aa3b311052ec7c9e9791e08147499b7c952f4c4264ee439725396f1f39846c648b9fc10f492783aa54ef1f5da8e36e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Offset 85 0x80020c01800 0x17f81c0f6001 :=
  check 9 7 19 0x1168f5aa6452d275aa32a529d0d0b58da4e5d92e1199b994bb46e5e4ed1b046c351b51a4e59b75238f822d6a6e9324b97653cdc8347c4493937435768d845cb41468d96c35152cc93c6ca52e63e021d6cf727086cb6de9394a0951dcbaa55caec4b63e106b329ca593a331b3f85ea0c972543a92ea30bd4b91aa50529fe363d90e388d651ad51f05023e6a6149d0d4c84aa3c2dd279ea2a3ea32b92354a09797cb5254d51509545a3c9792b1b88822d3205d4894c9919d174bcb753cec0a59adad6a8f04cc9c9b9d844c9c975996a5b91b0d0a1acc4ec9e45a94a73fa1a116a55bae4294c29e96622d360419fcf33d5bc6e0b0f047a7d6e5a89b10f25d124dacc4688d4f9668992a329124dad4bb88826d1a1132d048a24ba955ca7c23d1a4a9162248d4ba3215536b512e095419fc8b1cc3aa5cb5448914da32b32ee0a0e647ad42347d4456a9b24c08fa79ce6e22c414d28d246365aa7d7a23422d1edd25c21e9b4690608ba2c152f6e8fab705bc16364b8734fa5e87acc1e51332888b746d2350d4850547822d0e654a9661670f46c8b4d846e0a2321e969bb1148cbd44ad5322d42f63217b4f4660a8793274a0c9504ca0cb59092a9b25a24f054652d52ce94183f934e94688daf47d4b519444995a889c9d0f4bc8d046d149b0509ba5ba52e4aa3c087a0c95a79752da6a323eae54b0b04ce3ea75d845677054453322d469393d16e03f51aee229ac7cbd09551c8ce614652a2c55d2f445463f82d54b27077a5a5cf60eaa32f487a949945c4d1e03fa556a970fea3464b729cbb05dc9caa0f68f21e9724d2328c771179daecfe5ba9572e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Offset 85 0x20c01800 0x1ff81c0f6001 :=
  check 9 10 22 0xa317a6e91b1b25c3766a52ae50d116295761733f2ed2e53cbc112a32d51b2e4a73894a28c952951b1f08d4a83ba4c434ca3ba549128d1b588236bd2ba0c77528272dd2e9269525d665a84ad2ab312aa329572539fca2846ac4a30dd235468912eb59a82364eb128d262568ccdc8d0fe4a51a3aad54a8f08d9494a5c83794b378ea468984a4cab32949f1bab923e2a8f849ac423d6e09ba3d1ab7299264aa7c11a41a4d6212ab912a2c56a41a3d4a0b759d3c2356f0d2551f2253e08386a4d367f09bb39664f9720a55c9fc8f8e8afae4730634aebe4aa3d2f19a3e23a8f20c47ad4374e6b327ca53aa5e4e10620d665c9940e2b3428419351a5c9224aa7c252b12e69e106a58b8a1a6d6631a3e1bc5149a8926c4da54b908d5296a5857a4aa1a5ca0d3e7f0374ba955988d136bd224b94f88ca3c9b254b952a2e3603aa0d2e4d86ea4d2ab1119419368f822a5fa6cad72a5225770b13208f899fd4e599468f8959ccbb29429cba589265189a23d4a7f4a87308946a8cb7014636552451d42a9ca58c816f4332c7d0f0a78782de4e5dd14e69bcac8f0b39491e08f9ca249551c4c47889a3c872ed6208b4792a57264b75192b10f48cd4449231916207f9ba3e734c946b753c6dba2542d4fea5225192dc85012f2795d052a12614395c3cbb46cfe598c741224b728d1308da9ca54292651c667a5d049d2ab54b89cc4d465b80ba9595a267f5294f2d232232a7428895a96e046cba7f95d043bc652152c741c50a0918d92e879754e1131f46d465bb7572e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Offset 85 0x3000a0c01200 0x781c0f6801 :=
  check 8 8 18 0x46c6e96699ac92e5c94e8c82ccd2853792749a3e13e4595c264fe3796a42a3c257273f916b93f54a14e5ca5c1333d47d4edd27cc3411320dd8fd5c8f4f88d539c4133292fcfe4b9165d94e8b8b6a24a53740e2894f9665394b1b4a66a11e8946d3b194972fe4e37425d375297f354a656099a2c9c0b53fa254a2354e4b967358984dd135106ec9d1214a799495e33110b92fd26478dd0daa72d49b25d1a16a9b29c1951e972cc34b7532b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Offset 85 0x1000a0c01200 0x20781c0f6801 :=
  check 9 8 20 0x2020cf31549328926c1f4a75493f190446d3378581fe16b31f4a527d011012eae4bb26cff04de5711a89520529f4b39bd5d2927cff04fc969e7fae6168c94c0bb37d3e227f972671ee4697044aa5358d871135808e2990fea52c51e03ea5e4a4c91e5294407592a3d2eb11c412e7d3291e52859c94a58dc051985842d2e4cd5c2329b27cfa48d324696252ca41254b9f499226d63d9cc0e29b296aa101529329aa247d26cfe2327d4041aa6d3f1b2b680812ebb93d4d179b89f294978ca168f88829c445890b88a528f1f49b7fad4049ae4feb14c66a13e53c9e1226ab527c26eb59a91a8f1f4a780846a14a51fcb51c6324d42e63e0fa993f84b9327f95825d1eb14dd0422447a94b52ce6f0105991e992151f2e68240a4b09023ca281528479c53e4b96b1985951204b942cb57f86f2121fd4a10a97265663e819d769da054f3704dcc49993a1602254f6f9b9fe6b1b27c0ff1b0573fa94b127edaa988cc5d0b4583fa057621422516a52d49f08ba9a6cb1234de49d254649b4ba3c1372ba68a74c48b2d40cf4f4089bc5d12a59abfe22dd11e13538c6c12ce249a3cb93f53e1131b5483749749ac4202b33f92e1ba71046c6ce2892c56a42a6c47a360dd44a3c734296a8c8f24ed1b2ba4e4ba7c0459ce63372f80e68b33cdc4dcae80c6c814492ea98884c53e499ba8d2469b2e422d3e1532b45d1227dba5892f110236854f9b49798bf5febf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Offset 85 0x400a0c01200 0x10781c0f6801 :=
  check 9 8 21 0x8d7ec74328144c7318e83799451206228945d520714ca24388444df0118d12a909ba593580a52888cea55a8389114dad49c83b9561622240c75014da95ba8b03e9127f42d3e1234f94e6d038a02493f9064fd4e8907f80a94fd82848cfa4681c6727f22d364c9b423c4b602a945882ce54b2a42a516968ff0148d3689047c067248d5288a956a0989c5019c99c11b31368469ccb911e8945a7cb1098c752d44512a95f8a5a2c85842cee4f21516a52c42865b3fa9c4454a135889856a1dc25b6f30ac4a5214a74acfe13980a6288a95169b6ec6c23d625a8a57e889a2c5b54a4223f234d94e014b01234a739224a9484eea7937234dc8b07323e4208f9ac85392960258ad4fd85844c4c1628f9ba432b2469b9fa5c2254e4d8412168308152a6c899191b2463291e9591253a367f05b529629b3f60a23c42d16478fe8903fa2cfa14c8941a940226428f89cfc23e6f2b18cfe1072113532c04b14448f85a5c4f506071378ca288ea52a2d12a904c9b64202266a6f8dc849726467445068288d99c48d124b9bc5708f44a644c912a580a6d6abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Offset 85 0xa0c01200 0x14781c0f6801 :=
  check 8 8 16 0x11e8b044c9dba96a360895492e6517624f354c90e8d8e28f5a96653c44b9047e5b318ebf447859ca4b93d8529265615c5ca9cb309bc464e42a96362cc22622a545894acc4de5645a3c1f602b94b8264a529e4e550a1c6d4a4b94e1119fcdd1e32926919fcfd5dc1446c44aa49b13e0eea91553ba94b31f572972ec24a973ea1252825e9784cd5129996608f44a947d425118dad4132975282a2899ac9d092ce6e48636dd8089bac44a65e9ba3e2ea027303bc054a42962b920258a3c5988f4f9261ba8f24cb34dcb9202a527cfe08fad4e63f4bd010a0d7cba58ae4671ba58a3d2f270dd589668092747d360e3354f850d16478ff4f46493822517179ca930152c6c0895aa649726d1b919ba0ef0152aee0b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Offset 85 0x20020c01200 0x789c0f6801 :=
  check 9 9 21 0x131539ce9d27cd32640f996b4c794f926539763e55240a1c39d6698cbc2edf669c4c09d8ec0ced36812679a5a75f213f1b4a403ccc63b03a5897c761e73a75660949be06f954afc2a40ed4e904f27391aa7989024d8274f2a72a52e445661ce7f020ca552429031f6ed4e89d3d9373113e05d819ce57489265391321e4c57e9301feca458e62705022cde39b5b9c42845afe5e94a0aed4eacce252c6429ca53d8a511989a1e8f34cbf0b38789f5f976549a652c6e220fb52a3c991c6160a540d4cbf053cbd2e52a32598915fa75cf0117e17f0f21d3a5393e024cca9d2a4e2bf024cb74b4e94e45c3d1f7f9da7d9ce098a3e067dafc20d0aa703ca7c83488fe0ff699f68f22c8327c7119422e0608b28bfc793b51e339f687afc8798a029d36841cfc79082ca6c29322c1e65620b030bb194ace79fab6914043c90344e329590e236fb76cc42050a4c41da7941652712153aa73d82e9843ca05014140f27b89a064997e23c47afcd37f8464f7133fdda08f995192eb9e029d03ecba9397a0610d7e53aa49f4b84bcc418cc2e742d0502ea152b829da7390e9127c09776a0e26081a4e62793b4974061e12f2f245ce05b5511f8c873cad1f1be5265076c66aa4fa460a9d5996d0465a66b25c6a3bcbc1db191a90a408f3134154ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Offset 76 0x4580240001 0x4f1381ed00200 :=
  check 9 9 19 0x59b9c212b54794efb02168744c056a49966949628e91a53c3c5391343df69584156280a9c9f46844c242261e4fa4f01184932c4b385a5c2d5f610eb544852bee0a8e962d3026d0ea7408e28984d56a8f588205364184842d6a817d8389f4122d31c4ba8f26d2910b488e2b324d1329c0f2651c45a34e3a3688f48ac5f325041a0a26226b17f83f9e4870819ff6150502b52cc918480fe519ba16a52cc0ba8f2cd4a4da12911c469883235365994e478cab182825eb396c2ca7294ff44c2469159847a2c859fd0f4e4ff2cd4a69c16031b1238d92e14a53cbc52c14b387820d1e4092ea52ce260ba8f026e1f378e922b17c8d304d9066e40a772547411b23eab2709b23d23359bc14136919b825e3b252451eb140410e7f4492e5882bb475ab4c974796713818112a587c2d1b29c8d27c6b04bcde168db4c47da61359bcad4e8d840d0f29cad1b34d4b0507f4b88e41a161128f25da68d84bc2d1b07f479128b5ac4c4193343d0385a369588e9fd4e1378e9227f1dc834dac5ff11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Offset 76 0x4180240001 0x4f13c1ed00200 :=
  check 9 8 17 0x8d8439947d9feb5276128116a44da64d87fa1ed326df7213e5050d358823da74b0b54d91e91966b18e8d248834e2e7b7d82ee8b612c407f89a07452eb9d11047d2c9b4fa265d84449e8358b4c917c8699ac871e40d332d650f1110b4bbec42df613e912a606478fe0caa91fc8f4b8216773ca4288a7da6f93ec940c6835a9521532546cff08da1d6a9b91889aa5f25384da9c16a9b194aa489524ec8c1a68f2446539c9d92be42d6364eacce208d3f9a61cd2f5523c43844dfe434baa4bb29c44d522048f4b9cea504f66e7348acc09747c848792be4fa166e70cabb22c2960a7f823e6ea53fe16918e2b5043dff357d9161fe694246523c7d2ee1697021f098ba4735139fe8d17607f7fa168313ad32e834cba409770b4381feb520916399663e9775b0434e96a5dc8c5a8b53f91630976a582c6c12e9f2ccbb3e905023cd739288c2b552c451301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Offset 71 0x20000083004800001 0x9e2703da004020 :=
  check 8 7 19 0x2265fbe49a89ba6c9744d7e16b1308b4fafda687c0c25e261172f2d49b69a5a8788b037459369f25d135fbfc1f27d8583e57e9f136b129c9744e0684c945467e08544a9616069cdd12a50a52d4a79fc1497045a7d12bf81c6412169a2626176971230b45d0f4cc9b5893e5384da040bb8cd445dc5d1546e6f0511212e9bd4d1b52c4c4581232735a2e9b91a69d6c18d0a5a9229b4f92ebf42c3c92217e7f26c91928194fe5da6e6e5aa264bac60622f03034c6e9f5fa2c16a8b2450f214975fa0682a6c5293e40d630b03593646afd3e1229b46d625a94b3110b4b81fd128b08969c2d1b52c4dfedd019662895fa0a0813f91b1342d2e262bf4141a7057f8456af331a7035fa44b52350b4f882c6c0fa8d449ba38aed4e06ea44c65d0464ff3720dba0fe36cdc835a885c9d2f13044c9e270526d4b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Offset 71 0x83004800001 0x2009e2703da004020 :=
  check 9 10 19 0x43d2eb127cd32749989b85a2f0100bf3fa4d729d2884e9ec34cbf4e9365d94e934d4e207fa7a9c9b40826e1e7b093408f2dd58852d7e879626ecd5192eca702edbb3d9b92622d7e879fe2e136dd34c9712e0814b8ca5a923416eac6161014e9629707b388374d6813fa9c23a715aa2a9b73c0c3b53e05cbb54e85a041dab9488ea3296ab12152e17f0f17f0319d3f14ee72ed2905f9ce1eed4650b374e210b38ad49f4d8730489ddba42d1576a7c9b2d5a6fb038904f2909362071545cd342d22226715381a7034fa267142c7f26d3a227272ec9b42c103169fcf24da162165d48b7562f9023b25a0a63033fcfb6e8484fb294141be02208e2298c62566f234754046333837afd163fa241fdbab15a82fe621ff21405a685ae47101631d5a8e77d9db2538a020e73f9e46f05d829ced320d727b1fe08b8ec0cfb11d4693669bfe6282845bfd17416028c8459bc07326afe42691b45d04b5f8f27f42c1767e40dfe399ce85b4d72894e85cc742fcd380bfced0389727398a06fb4150b09b488fb0ff5fa0a85a4501234fa404534aa915cc5409b48c560a4c4404929d0ed7d9fe81a447969a253e11940b7421ce6419c4205ba8d2c40ed39cba829ece63384f46a745891a44902818f23d8812925d464ff20c8d2067907f92dbab1739fc21c8d7d838bedda8e9fe82aed4e1fed322cb509ca0e1617331405fe232857d96a76c8446606465da94a3a9082e53a7f0fe2253ad3375fe80c4c0ff37274d2112ed1f6dd0419fc6242ae6422d4419fc13dba3796a8aa2d0f8082165d41c05032141070b2e90add48c154b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Offset 71 0x83004800000 0x9e2703da004021 :=
  check 9 9 19 0x5dc6c538a529e265f8464df130873fa9c9b2fe370142409b589bdba82858a6da61a72544c9741405dd163a8189a53199f83ea332987c0cf90894e82e5199f9ecdd1bd152354e4888b2249b2454a588a727429cba3c9a6890fa90897b4c21e6790a0e330b071484112a59093a38b9d1324633057684fc544953e54afc8d374a704fd2da66ec2c2354e1ec29d726ea1cb11c489464fe2a48aa6c8b5fb9c0a73ed047148cb38c82cd629d2957208b26d4b411c5bb0506eafc7909f3e97325a0859ae56210e7f044973699aafcdd01cd7e7192972d3236631d81839cfe4d952698329747934c9f26c45552bf98a0a89037a750b2a516054cacde89539a658922b913620b4353b75fe1528729421d525da6c0e31792a325290512298b4d129f04da94dd908374debb1cc9f24a621da9f9285d1e42963292936ed45e1e58a9df62265f96303043e5f25858d324289b75257ca0a07f0c29b32a1c878224ce8b26d7e46aa4272dd82a262e91239a9ca527cb181cdc8c84fafc14b472bc642cc9b5290e4ed19539165fb76071b052c4da64b91b022e3a511c6d2a95f813745ccc5629a2e8fafd2f42c225a625c8b42e264d84da24d382902a50f25460aa76ebfe2285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Offset 85 0x60c010c0 0x781c0f6a01 :=
  check 8 7 18 0x1fcbf9fa041ac773ab75052c41fe754096282a9408525c6c7b3fa066983fcd6d3058cad1b289067f52a3c1cd4e2c481a8ca907353accb6081c367e7f93d1f11b82a12809fabf3da441ba1fe7d51a04ed2ce525890a058c0d66851fca334e0a548819dc7f256a92ccea9302c6064b3f90502d0e67920cac0d67f288f3191551e6566d194f64fd2b1ec1b64a435628e8f7039184ad630d03ec6cfe49838c841fe568693cea2280ea598d8d67f24d63053f5ba8080f70520c841ff218da0680a4e5196235a1e2c4da7f041656d335a063da3ca95286f06b2567b1bc6724e0a84a030f017d2653cfe0a8e94a58c0d669d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Offset 85 0x40020c010c0 0x785c0f6a01 :=
  check 9 8 19 0x913690aa729642a069d22d010484d69d958a6a5080c6d4e4595249a1683058a154681a361d43ea7c9329cb12162a10aa329c95a74e922cf605d2793e9d03bc6e9e4fa2d4a29423e7f52962429231b41c14338408815294f0f3f84150a47c3c10542c3c9e9c8da7f4e93e1e44e60a9d040c750f9984a5fb313c840c750b7483ac7e0aa545848ce30d454214e31d4d413b1ba0c144e4a2a502529f8ea567ea363d22e968a80ee632d8cb1d42a042788a9e52640ac546dd049c74ea24d62768145020da811f4ea76a2c08ec6c6b21a2d0f40cea3eaa4b18a88aa0471126415164fa74856ea463d88505be374d428fa7b1d208ea4cbf4b35a0a20a853da3723010d1648ccd03214ea829023d82465a751f63715004f3ed2ea2718ea1a0e31b8281e941428c65461a8dccc42c550940b7546bf03dc7cdd404ea404809ed1f22cdd8289ea4c8b5481dcd74b1014590a8dc5423a8148d0a4e91604eca4a34b8684568705809ec829054e9264283aa1427a2a8fa2d1b40b753151822e6ba5a3698a14455ba9326240c8693d173f879498da4897e9d588054d5cd6474851651c7c27662530da10461428fa40906107314788ba141ae3efd4850545cf54ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Offset 85 0x20c010c0 0x4785c0f6a01 :=
  check 9 9 17 0x8b4193aa50459ec49e76b346d3a8a8455173b46d4a5fc1407b94cfc1fe52dd5388ca028b2754a5343ca94b32a49d21cbf8e92b09d8face0afd059a2a912c54e01634d9593cf2459ec979fa8d962b32fd3a03cd053a45c154a54bb40ddda0b141bb5011661fb4f4590a2428b41a95238781274e4df014f962510e94fc548b0236791bcfa7f4f84064e399fc1c4ca8b24d3a42acc485010404a67d93a748f3f887d05014e51642a960a116fd083828fd4590aa524cb1275ba1160e995a05faa5275012a5a70b11d4e91d589169591d1012ea95fa2c27d214712c442a75231051d1270774fc7d0f4ad66fd1153e94ae982843d0ea941448d0e0719f9ee0a8ea629d01253f9b63a654ac934353a53a2ab107f4e84e6568f22e0a408204fa8b74962a56981b51681274b108ccc4e213e5f408194fe9d58c741632b1d8244a27d214b18ac157f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Offset 85 0xa0c01080 0x781c0f6a41 :=
  check 9 9 17 0x29412e6540c75fad32d4dd48c0ee7d80812e5d4aa4501599234d491a447124d465394a11e950839cc34a54742152e04b9c4ff2b9194ad34d426a75519260774b91e69528e2dd58c1404a64e6d29b753e03c84fca48f6ed8502fd528ea8e9625a87d434254852452e8dacc1c52212edd4552311b3aa44a64a82ccdd2e9fc2fa5c8f1c4913ba7c0593ad7e4e1dcfa1e48b24e9720cd347e3a08f939fdba1765d46e02a50a7a152e49824e72851d61a0934894c711d5bab182c2c0a945cf54a06d9aa04b15f88da9c952a42c62aa569847a7c34d4eb1295ba11f011624a5a65ac34fd02991e975894add85823e972e9268591f046cb67d69cf54a59827cba27a8f28d4a49944856ea6b410933e93b13d3ea7c24cfe4facc7b2e9464590d12611f9a974934f966dd4a4d33aa442953b42825d0a4ac8cb386824d226504e51e7f0ee9734cd2a51c5bab182c0c8e91d16214abb1ecfe2131d436165494485881ac61a96ca6463191612eb10715182154a838d9fc2450a529633509748bf60a2467d04b9467f1c687052a48d845cfe859a412f233fa166d1e47d9095211b3f9533d80a956a09f3aa4481010a818ea8e868283aa8d625a9c412f3f518750654894a2d8e28fc150981881a948f28e367f23681a130b04ba9cda2c29722ca31965209f2ea460a4a44b808e8ba593c9794a054afd6e885058c752e8d810add40c750551837502751b4851054bac4b59a9c411b51a460afd04fc8c978eaa57eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Offset 85 0x20020c01080 0x789c0f6a41 :=
  check 9 9 25 0x1dd0ae79f832a15a68c8fa0fe7923ad33ece70519950a478de419ed4e4f95208fb9d468504aa8dce87a1654a3329032a8da6878e792a568984a67ea3051d46771339c1035da8ca9b4a1c10ea3a8a3e87a16331d4b843c3d1342c216873889702f36a3c67538959f41f63684a1ae751ca5ba811464b88cacd3a3c887025e7693519667d0fa0ca67598b8cf440d271949dba9d02574d9ec3d034e87d126a72549f42cfb4ba320934b8f273cec1ee5696a3685a3e4392b0f27c49d2f39d1f9d93f195988ca4c2c33b8ca8d0901272b87a167a1bc938c9f6a74d49f6e975230512909f8cbed3a089c9d1efb048cc439b9e36a727c045c4cfb28cc53abf2ed0f368bb012a5b27cfdce3c97e98a8c2373197a2643a0a5192a145051f49520c7908398c652245a74f6548fb0f21747940a9c872fc0871ec6927c64ff4750f42d1317479144a938822651c745b3b051c4cfb8ca1e85a1c51408930baa32a46f27d0b489f428c9f4890295043afd1922c5923e267f8fb1f67927e117318ca1f1302e9ec73050464d32b458b68293e13e49ca5057dafce29d4b80ff199fa0c07f49cfcba97021cca2b4bc2c05d44d054b9527d1160ba934b8e654a74e212e872747b4892b0f25600f71f4ec16c2549c44ad263da449587b9d66ed01fc9d35a3c29a77739a6a320c34d164e94d2751e6d094c0d260ee934b83fa5c9322d467904bc4dda979fe8ea5242894bfdba0bb1d3b4e71dc3ba5cdd27cf24a98662097949297d9ce1471d44d2928da422f0f3ed0bb09e418caa10b4b9e49f23ca394b745184fcb67d8e9ce4787b0f2970fe8f1134b91ea327dda429bb1940812721d64f30f09596c2c3b84b69b3b879f6818a3049c87593ccf62ee74d51980a0aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Offset 81 0x40020c010801 0x2789c0f6a410 :=
  check 9 8 18 0x8132974ed37424698d2c8b3763a44c13d3ab182858c74ed058c4ede76c166a71091c060a20a9d588e2408fb2ec98a46651ddce0e3050164e3054eac5ba48414b372fa264093e90beca88634150abb1ed2e0a892e7f2b14a81a2c76a0a86a0240bec25d02448fa4aaed6a7f0869c5da25c4750d19976b51948b4548540a628083b9441dcb67da5c224818ea02b552aa4449ba528202933bc14b1294920a544c5cbf2f813a57808e290c144eac481294973d8b620a89080c14fa86c5531374474dd2091544a0aa54583ea9481224529018296294c4c2261a4e97e2fc89204ae3ec5df6d3073aee66203217d9ba95894c2413e5a84c1408297d26979584792c1de471f4c4a7a5916376671d2128e847b747b0895a9cebb214bf3a889dbd1f82cd4e225c0b599a963f011db0d040bb5295fc540a75db9c1135140a62bfb481332d9dceb4b4acbb5aa5b1d54821a8f27d2c67089a5882c7e2a89a624c4894851f4154a8b25c5f94b90829693058992149a8efb69cbc73829e632d8e9f629e0a8488ec14b142a4623ab51f413dce5aa62809ba9d23a853fa2a0893aa0a529dca70898ea2add0edb0844c7529738989d5296ea0a6507f8e8895dad43d9ba8290542a06bf9a805198a263ae71013b8a5a95162631d4492ab507d94822ca3311128127e3a80afd5214b21454892742c65a113156e94a4ea42fb44c4883750b05454ea13a852456211e3f94c894854b4912189a625892211f40885589dcb625ccc588714291e4c4b1899031d405a71b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Offset 81 0x10020c010801 0x6789c0f6a410 :=
  check 9 9 20 0x48d7e8c849c953a3eca40ff2b698cab109d4483fa76328aa94868276c2d3589354649693ad352886a042567f698cab19295d1b00dd2ca74727f0fe9323c9118c952a45fa329291b495ba3ea06520dd3aa1a531956212a549fc1fd531952b9c91812f619fafc8f1229f2c5268d8274b25d214dd2c417e9d374b29318c1133731a949f0897397f1b3f844c0491214712d40712c4ea52936932d09f9191252a029d0244cb5fada2a5284fe529d2949158b766a049a7e972f48d1b1230d0892953e9d8c82552652c85410a542926b11631340426a7b2e915529264ac5c52c6c0d653dacbaa49621626b5284fe428b965272f69c144ee7e17f4b868812c62a1055acd6460bf95aa42a57f0d17e04b9c6567d0ae815467e739224793a4fc641194b9750d9f9ce91826a5d9fced234a57f132c64a0979a97e54a5244c4d0d00d2713ea5c899f94a40a62247394fe6b1997832c550d09d2448f296521229d454bb2d50e53c6636ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Offset 81 0x20c010801 0x7789c0f6a410 :=
  check 9 8 18 0x17e176b51d6332f058c54972ee5f054942754a097ad4bf159a73946e0b0109791a665d812a753d91248962414763614ad31199c83fc651f69c5c09748b4cdd97869a94dd58c4c6986ed049139a725da42588255767f34d4a14b218ec6e0a06995e730548c0ee5b5492e0ae8925c7d4cc932048f9ca9602e7252204a5274bf8ea020dd58c7529454814ad019a82d5123d9ce42829ce27d214bb4b9171d26213b175a92e13a7f23dcea50127653eb7683058c84054a7d43422412f19b8ad515434a52150298c75520bf4eca4b108c9fcf6010e973f97e6e9767b35435020bb849fd6247b9c07ba8d0421d6aa92883db9c12b742525f5f9ce6ecc4e20f6e704fa4ca78c9523fa5c3a821e7a7f42a6a3e94edd07b3f8c65497e10e7f24c8529d2e0c7190bb439fdbb414087f03fa1cea3cb75631d9282d6125d2fc17f4984a740febf328712056a58c74294898e8b182a4a40b744d5299f8815f94e0dd52dd41bb1f2ea447148e0b1909f1fcbb0febf8e84494a7f73aa63703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Offset 81 0x20c010800 0x2789c0f6a411 :=
  check 9 8 22 0x3ca9429e3a528f258a4e8cb9c0b14e92b3f4381628727a7489244953fa3ed3081549624aafc17f41908fa6ea1a0a758d34872fca94647d3750d73bec53885c848b52a120d39ec5d626e8539fc8118c52902a942cd32c63aff02fe470d2cc833fd6208ca1cfe459667fa172109a9ed0e59ac53a0ff6e966912254e1bb390634496645a17212c54b0512e16add25c4c53a22b1739d032916a071a5cfcbf4e83c92ea727d031d04ec2d2e13a975f9ce275ba4aac60604aa4cfe69a7406d4bcd4e75a873cad4e8109d1d642094a750d4bc2ce79581fcf7175fac5f602c4a30f4e8c69727c09797c64fa2a30f44d1912e0d26d5f9fd0b4e8bf25c13cfe9d21cbb5893efb7688307b5f9fcbb42c374e60f67920add0e6bf20c9e859123686e9d40d335ada170508982bb5160464f25d27c1495037682512fe0a691063b5f682a1e739fe429165f83fe0a4b6ea027504197e62073259d47b6eac4fe1fe7da027505d9ea32122ff1bdba4492b0569a745f87dcc4e65a8464f241c14b508938afd169f09d379fe3882450add2748927cba1c410e7336a447f03c9ece29d27dda40c31b750f464e71213c9fc7db4d014087dc5562a70419541ff3331ad4ce1219a98d0503ec04ed3760a4a8ef0b4593a0ef05464117059ba1e7db744060a255f673a160dd4ebfc10b2122eb1b0beced42d012983b4c6414048b8ca0c0fb319852740cba121404ea5d0899ca2e0a3b902b53f839e27032260815a8fb39276428aa16ff09e03fb767253bed1990a170569a96368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Offset 85 0x400a0c01020 0x781c0f6a81 :=
  check 9 8 19 0x9e1b42dc8fa583391c1dd06b718ce6dd4c815cd321080adcfa4c936222b742c9b4a5ba4691e4f52845e82a50a5a6a5a44c4499435528b01dd3612d3a9329b414ff6f3089ec841014dcf48d22e87053767204a6169ab7516990712347fa18414ff439193285a7ce64b408b9f54b3d4b48da0c05531b12d2fc86075a3cad361330d5491a105959cc116bf3892a3b9124ca3480aa41c4ca9b4863e1630d044c7d3258c240a34d8f847a661a80c8616033c36563d90c9b48c26e460fa0825f4792c7b959fe7e970255013bd0c9fa58829f48d4353f3753603bd1d2e1123b9c4f74b0dd52a228291a4ca2c8f8984a61a714c52126cb12a4162dd1997e4f0ea37536469524ca5c0953bb74974d844c347d5491a5b8265125723c8d1d47d12a7b075265ba9b2dcff3f9588d0dd889629894a90a125bcac23662528f24c912222529347d435528b01f54b1f80a128692917f1148d096e92a9b99844a95112c5052349914b26923469323e8264e23fd0dba7325a0ea4c91b4180aa636a30452347504dadd0b34ca56202662e8f28d047126a9b92aa0a629eac61208fadca24b8ee5f9364ad040fe972951746d1e5f817e6d3887536b182846d04152449369a17e999351a4ca364d8ca04cd5516891378ba95316ecd4479365fadc13752d04dd95a370b88c0c242b728a2280911295054b95220aa513532a16970b752a4638a16548f6994180859f6530d484ea82a6a971e44187525a42d16418f6711b52e992dd1e1593f95299095cb4fe54ac4694152a1470503fa550522e1a1fcda992a4a54482527558847a65130d0833aa222532144505529127d0a52c5064ca224aa0a03fc8d3377809b536bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Offset 85 0xa0c01020 0x4781c0f6a81 :=
  check 9 9 19 0x4dd1f3512f9682cd532f47e3609997cb61a5289bc5ca2a5a9947c4422d4a5994647c8fc9c2667ea322d1b2ec9188fc8d1151b4c7f868d3086c44aa9a91a4aa12992c411195cdcfe3188c9f4e284a5c12f37588fa88a951f0503b9f6da59839cdd0d0e60de7f8691e4da3e898516470d09b37a3d2f27036a7e46d3388c211a869b410e953991e46a5c1651b47a956212782a5ca502968f1fc892964f354cb7448c3ea25092951a08f4496735425bb3720a22252d551a598a2d05bb1b08d967454c849e8a892cc1d5666f25f232de0b0d80c2c1352f9ad1a58858afd6e528b12349929495948152a580cf5252c4954a63616d9ba526e96252a333549c13258c24dd9ac6cb702973780cd5329497e8ca2c7b47828a3449447b748d28a649b254a5044cd66e11fa2832cde6a47b75320dd44a3d4a92a1b01086a6d1b3681ded69509ccde1a84a3d2e23c2548facc35ba52ac6160a54c90b5997e0ae47a94973e89b03dc7eb69730d0421d2a10d4692a3b4d886a6d173d8a24782fc8f8691a75264954b823689d251a8f52ac60a045afc95a2885a5c7b2951e13f232dcd307f9496e449cc174f2136714c91252a3cdb4d08f529124b9f426e160a395a54894cd1b035a8e668d93e4bafd193985bcc4a5224bf1f49511252ccc26ce2309126d1094492a9947a3428e4a4c8a33982fe629b0899da94254fe9928c22e5f9f97f358d8ada7c4dd3545a945352ab1097938fe4d81ae4f092951b4d5a69942d1edd097939a64fc9fa6c9f0f6954dd332fd1b28cb7349521a4225524b9bc3e894c8d2a80a6d1a07b34a54a95887f28a8d8dd26d3f0b23cb74fc2c52e3d9125993627e4fa6e4607fa6d65bb274cc362303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Offset 85 0x20c01060 0x789c0f6a81 :=
  check 9 8 20 0x1f53a1ed36589c499013f479c4f69d04da74f6e72a53186bb50b09b438274f69b589461631d23c8b26d115f823a46cc57e7104ea6c767b8c85da649f2c44447123e9fa0a73a1eb11d84149e8d03893e3ab1444f69b23a48d0282821c766d2a56288afe1a52840a749b051a6ce2309027b10e11d2fa049f8c93686a0a28c9f10f3da6e232304e60a61a0a22a53ec0cdd08323cbb0bb4793614b819a67182906038aed1a9b5881c51a45a6c8f27e626d1362ed063f8bf97963230fa1c5362069b5884d9c5465f9067b86804f999d57e8b42c22d02a326c61051a046123e96a54e43c9469910f4d88f26d3269946b111e21e9b11b41936995880e64d99827d173346d36692c57e03ecde729b204732fd4711004da8e5271a193e5669a3e9884189ea0d324e9e4a3026a2d3e4eafce7090ea0e2994d91108b4f93a815f93334c9b28d630d6ebfc05b115051a111414e24085fc0cff54a343fd1a1fe85a34fa41a7c09e9e4a27d82a6a9d2649b0bf468415fe86a353626d3a7b918486165f845bfd464ea0446d0b97888c3d2f1c5094391b518f2996e8206722e965112a499081908f25da3688a5e51b7422dce7f9465d8798282ecd6819c845c142a51641bfc20b0b3fa3cba04dc165aff23c81889f54b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Offset 81 0x40020c010201 0x789c0f6ac10 :=
  check 9 8 19 0x13a990d38d869c6e269bc85050d38d85d4ca522135140a0a952c413b4d528424e71b44dda1133f94407ba5ce4be8d3b47503d3a873469c63a046c5e5aa6ccd1d88818ce269936691128d25c7b4acc4256717688d589761f6951f49b4c46993f4da3a46a625d8fa712c4f607da651d38d441c537212a503105234ed95a3a698ed54846a65055da073f1132884acaddb314481a53646a0a71082a6ce2b12641ece27d9327f08e93271a8aed2e0eb314a4b1296459f6d3978132979fcdcbf13733082aee7f1326e22e895d9ce4593658932a911345936d388c3408946cc62240a0a4c89ac5c2352a388ee4da5a86a64234aa3ea5e8fc1646045d164bd0552469f413a3ece4fe46a9644552892224ca6d4b0110223c204f68926622808225332f095d447b979168da631d2c50105fa04c647a524f92e25d3258c44a8a620829980a521026326623353881c52a992c439d164de57114243d9f605531d0ce71b40cfe2630322244512a51013284a9dc8b1fce23ca640fe714c93a3c8eab14d84c6371d404435f6266224f1624c91b44e02202991f418d4a892fe2286ce5a6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Offset 81 0x10020c010201 0x4789c0f6ac10 :=
  check 8 7 16 0x14511b014853d4c51b49417e7b8c8254ae7b40a4298ca448e4240a021030d4049d44a6486ac480834e431b2051247a941329543462132469298ca1a8dc8d353894a133352365dc8c112578d93e47a94d380963051053e844c15292652113582902469324f2c4a59793648452c05313749b4a523434162594d92a40c9411299376428683ea6e06091c25059fd0d355d8e654c6cfe10d6eac48d4a51b1948908d95dba4ba05172951e21a9d07f2469b94a6a0e6712051a7b1314066a895fb9c04ecfe932b8284acfc894161a0e305089a05123292e1c6525da63190226419fb4d1998952408a5b4e430d2c65e10d4647a54a249b2c53125411ebb388bb4a95e36ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Offset 81 0x20c010201 0x5789c0f6ac10 :=
  check 9 7 19 0x464f64657669cbd1102129527cbce288c1423e969ba4669869c8ca500c689469465e9bd240aa4944a660a1233e9bb394b4a91baa5254bf23422e89469025290d6eccc7b25c48e1a34dba9694a9988c0410d919cc9744e5e8d97605fcbce2889027b2229734d2a00d376c7e5e71a4a541a71b44dda46e230d2960a12a4f1dc3aafc7f0bf9ca5e4788f152a54c4bf48e66849a717149266721133925e5e2728913cdd25cd34784ce2f354157f13123a5a66698295028926d259a89d82a1a34c9ba8a52ccd0d88c7e02e70819a8bb0894e91ea54c6029482966b172770d7380e30d46cc42330d38a044d89b6eac63a26a712c60a23281264b10949c4dd9882fe6add1f4a94093225c376b29a93a9b58c743751e1019aa467f2fd36e79286e94ab113144811a7198a24b10bf40a6258b763a82cd41235f829696511c5124fcc5418e962a926b194063614f2966e4ba3a919ce7f01fd1a9525c5a4dafc9f23a0bf9b9764a45e0214a8926c8111d40afd016ecd4038936268d195019aa1a0cb374053627e6311ea52044091e4f912876ec662303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Offset 76 0x4180204001 0xf1381ed58220 :=
  check 9 9 17 0x2cc44c4ace65da54715464f0d4f4a5073cf4a0963054aa3a23a8109b36a46b18683fcac2c64f0d03fc751742ede9fa468fc25ba04143d050d08693cbb438fe5481452e7113542c7126d0f8eb751e12373a2e6d4aac64a0d389a3cb302a6467726e9a95058a3e4e8584d963272a45f27ce208f938ec59aa52b0d2241064a86884a3c9b2cc0ff5723e6e95c2d2a21e3fa6caca3d620ff3725c4dd1e4bc9c2bb4747b4e26dd88c0c1a69d8980fe9b369125dc6c9f17c8b2a52a0a59c52e44c2c086979f82268a951c51d5d82c6073785953118682c6571b2248fa8223c9797c250d0f222c22516832160ba53528f2ac9128f8988910fac9fc1b4fe9b1850312b87a068dc2d2a42c1de3a8f25419e569b8186570f40cfe41a6cd358c45baff16210ba6a04ff38871038c9dce85c24a52c5ba227090939ee9a7fc340e66ba6a6a69b7512162dd1ec8908f6e9130f1059e9ba2426d3751e4fb4c448be1ad1ebb4a84d50f2105dc8e867f894bfda6136e7084d24da2f95247cf56240a5412373ac505939530d136049e52e7b0a3c9b84b7636252b1090c5c84ca53542d1e08f739b5367101fe4277a680da7f73aec8f589526993685a542a2e747a2e4d82932725d652358a6add92bec10f2585a0a7f8105099a9c50323505478fb13b0b3fc11ebb22c7325c7f2582352b1b7fc141273d9ff4586811f13a298d1a36c451209d449fc4eb4c9f26c495119b9542253a86c26461169d5281de5a732230d1050920a0da8b4da549d10b4b8971cc9d8f83d99c9787a25660fb31a3cb339c14a8f2ce6b0f042cba634790e59a5c6984aa3e1697834d1e45a55fe9194b1b06535916859363c8ba25c205060d48947c4c792cc9b52c45bb01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Offset 76 0x4180204000 0xf1381ed58221 :=
  check 9 8 19 0x86bb43fc0c1ff2b5d90e81ac50111976a4e4061e203234adce058c352a6d818162774a9b51d20cbf7fa5c8d834e3705405ce087699b4971627f1bd0f15e0612f431a687afc34e1a8fc140dd698fc69c14e2b1485fe9b0769e51204dc6e0aff80913163034a41fd2e4dbfdbaa5025cdf2938a8213a717da020716ec0c4a5f680884ca50173a3a974089d0e237a6a409769705fa5cea43902dd21ae710d9ba968781e5371d6ec2d17040a5642105091c535204830aadd8584db7421a4f93a064da5640a5dcefb588ed3fd172eca485fa1f433f9767b42c3ee1add0f217e7d6e8da0e3053fcdd3b512808404b26d1da1c501368b289468bf03ac0cff3bb75629b07fb74ea809da4692a05d3692a7b0ea0a23abedda8bcc4ff404dd38885a2c1da5998a028d448ff21add0653d83b4ff989bb432fcfe85a55629d1fe11b3108d36a5475698fa45a0240a7c808232753193e7d0778ea028cb74ba1da21e458d49d80c15124082046a7f58a963629b094350305a2ab750542c0fa80b4cf6101829b512017e4fa6c0dba7958a6c1192fc6c8b2fe624da164088b069afe06809e4951ac7f95d81a049b6e9da9f02c61b3f43dfe76893c147f82566e7f82aec8b89845b742ee1aed406164144a52a82912409b4bf2c4a6c760697099b76027f8375ff3742d01898ed2370182a4258a96228f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Offset 85 0x400a0c01008 0x781c0f6aa1 :=
  check 8 8 17 0x2069328c8187151a6ca502d9de96256565d8234e2771b4a94c9369481ecee712a50b01dcf70d3aa5412b2d1684b4fe3b9c4ea9b91a5c1373d8d8a70a73d9370311d9ca1a7f469460369fcde1c5469b2ec3f84c92a6526d7683918830bb8e9fc9128cb706d3f92242a354a03da563e49cb51d29d0d40c4b51e368369952a8e94e3b9fc0f6a54a82cd2d4e49a3411a3b196a24a8ea06da8a541dcb62c9d4a738a6d2f05040d3723489522f8f6095c74e22d91f5f4a50d01c6571f24c7e4d8ce47c0d2ebf1053388da9c8f08d96e7e9b81820e7ea742c123a1c167296a224ca6c479354c8a2a647547e1a46ca8a9c9524d2b02da964688a369b82c0cfe0bf390754dcfc9909a9dd3f4ae971342c9585fc7e0a88a63034b88da3c7f1ed2b2dc16e81244ca13238a0a4f46843606773aa6d46dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Offset 85 0x1000a0c01008 0x4781c0f6aa1 :=
  check 9 7 18 0xfe73033c2cda3ac353d2542129738845cf68d94a7f25d2a8d11b4384991b3fa3e6d03b37a3e97296160869b4e33f4d87f1ad1f021a4f29cfd1b1153b4c11a872cd2216e6d21526479364bafc328aca454e3b9265f8d3069c6cfea72fc938a8751238da6c93264133454dd17328a2498de8f47c4de6b150634d92a5da361769b2551b3f937091b68d25dc9d1546d1e8fc36160d398c6c9704ad36470d0a5488bb4392e6f137438c64c843a6ca7264ce29ea78b9267f0de04cd6cd737328f63b93642d2e5da3c46840ced1721d224bafe22dd11e23d4a329665f96e17e252914d92652cf4252bf4b93407337a44939e92e4c936a744c71254da1231112a2229b24da67b2fc0db494d92b2309534a8a9b94e26d7eb310b26cd3488bf4284d9bc7f23d2b47cbf3a92a978683da544d21465137398ca47a5691c250d00df232dd2924e92888ee1a1b4ca8a93291028cb33947a951a0673faccbf0993285f99e6e49946730919e8a5378a78f83aa6ca7254fe4ad7f1b11fa492a9580bf46d244e91256462362234a7249c343a826617374e49b2fe362173712a3a94a912ec9b25cbf93a3dbb05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Offset 85 0xa0c01008 0x14781c0f6aa1 :=
  check 8 8 17 0x2949325c21da6a702165e678d9464b9768f07f4b9766991a4c828cd6dd1ec972ed1e25c1bcc68b9fc7108737b4c8d4252a024ebf274a9fc97599940ca479ed2e3f9461067f34ca38d886a54932951b28c8f21d767701ee4e654b9761c5a68d857cff2725d6611b394353f2951f2b095379062cc8f20d228f816d3667042ace1a46a5639a4d172942951a4ddba86a3cfe166992941bd364a9669d94a910a559831a951e8f86ec351f4d9fe3621b2f4dc830ee8f44d1f4249b07f3287f1bd6637423a8d259bc3769ea520d1e4a937274b8950934aa3f290934ba470d46da61371f4bc26e3b1523c11f2fa0cca4351e4aa5ca508f21a9b294ea4ab75770b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Offset 85 0x22c01048 0x789c0f6aa1 :=
  check 7 8 15 0x10f3f9272b28cbb09d4783b97e4dd251a369764c9062088323c9b52c6c2662204a662653ca4c992949b05f9fc879889b5291e9d8783294a7f047a6cca52aec21e7f598a54d8ca69a7616f9026e630f388f647a724c85751aa723c0b6a71dd15989329593b1b3f845696790fe992949d6988112b9ca349908a9dd023da0a4ca6d46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Offset 81 0x22c010081 0x789c0f6ae10 :=
  check 8 8 16 0xa5a4c6c3f81d4fe975d8c6f922613346b9e363b8feff1ce1d576075359768290e659a84e99488a0abb46d1b031034b9021052a994e2226f90ae8124c79274ff41539102a53f8529fcafc340599c9566e43c551346bec25cba0f981a225d48a0a1ec3e4fb9490e813f932127056991b11e1ee3640a1a2570d4dc994c4871e47b88c0c12f73c351b32bec4e488c1451174b2ff46a9c23e36086c8c9738a3477244aca04204409d4992949daca367f0d611b113e66e0813ac95114b840c94234c71b1ddce8f8190508d9dd0373a0a7f0818a8a582a1a7ca3df60829c53a20a71468aa4f294b08e20e31d3a9320fefb82c6c86a564ae0a34d329bc45fe9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Offset 81 0x22c010080 0x789c0f6ae11 :=
  check 9 9 17 0x8baec8ba770f34c1bcd343cff0304dc3cd33f8b64b8ee26b0f2fd0334e2e23f1b4e49743d0304e52a7f38cad0d82bfc24e9bc354185a6a8b80c682810813f8a68e35b42d2e758e886c9c9d4d40aa489949db08634dc2c274fe21b2744d2e43606e77d82aa3a3110b4d8ba5392e790fb5393691091858831230b475034ba2e752062065326e168ba75f20e69d29c7f44c950fea503fb9d364a89b8684ec9d0b09139cd54103fd3e6ea58281d4eebb8ec0c0ba654aa6a4e8e653a0614e73136a1a6a869fdce2ec9b1fc9112a3ba960afb03ee0a2f26d03454fe4f4bf26d3a85bfe360574a9364694b1b08bccd228992ef90389fe3685a66ff2ec0aee78da169b8a54da4a3d8319aca51fc7b42c9b4890e087414de8d5d92f0388a3c136d33f84db9d1d8683fc8c49d1e8fa6e91c2c1e5365991e3281267136c34504ba8f4d4d34bc764a11a4dc34d3021d663f32c3c1c4da7f021a9b8590e91328e23fa3c9588825ce29ba16699371d13603c9c4db1d104693f89ba6c8323d0d1fc4148895c3d0334d2f117f88f048a3e4e819cc09147c2e4e45e36949fc4785664e8f8592653a5d0f3fdf608d53a441c5fe49a5cb334c2451e8f8fe6988b9fc917d93607f81a6cb3919ce04da0cea4694e7f274d37fc6c03b9ed2e6534843cd41de069b34cff0d31a9b429cca8d48c449582823ce24d9a63f8b423d2e12e8f81c7444c104ca59976d23693a49a44388256ff4dd3b8ea5c92a44ca4ac45f299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Offset 74 0x10600804001 0x3c4f07b550800 :=
  check 9 8 19 0x87c0c8bbfced10f819db254142360612eff49c8d8297e76c3421d171fda634d7e3d82fe874d04fd4e439065fcf62a86c5df605397e833d7f966041d0cf73d2cd2b1dc3ed0931a4a5390e65768869bc53b4c0e74d76a4659d0c1a6ff9ec5c48d0e599febf82811b93c0e634d021e9785c95092fe6e8dbb4ff4142473b8189107f5f9272782a170d88a1406393cac31a0c771da1db374a62a252bb275037ca62657d81964ef943d037382067d90e4e7307b8b81eccb277c9ce7f5f886bed1340ce71137c8fb76a52819c48181d4ca5d7c848bedda7f048cb5da2125dcadf681c2d2e076cc4e67101ece25f3291a9b97e7f01c4f6fb2b906738829fd4b2714b0b8d80ff0393d3425dfe8d3b48725a85a1e12f0b76c94bb41425e0a5f9ce43a170d88a3c42df61f2599cd5242c21b0b7da1c7b23d7610b5d89ec25f25d43454acc9b1ed060ef1b08dc8d0e8891ebb2a51a1ff3f09ec167f1b07da1c9b8da4a7b06d3fbe5a699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Offset 56 0x40000418020100000001 0xf13c1ed5420040000 :=
  check 8 8 19 0xa346bece70256ed51becff46a9c932a4771a611a9b4c809d82c0cbb34d1a419db1d1ce4dc256e8885b8206655ba227da354e8526c9d989b41331b2896e7f810f27a3606b73fc7f4d947230699b5360d349a35763994e4ac1f67f93ca7468fe9b1dd461f68f1465b92669a6d3a7b09b73a1676823dcefb415233fca9274834c881a6c1fe5b3ed4e40c82bfc8f3ed36439761da69a9e5e84a340c68d47926852a54609b73c1420b3fa89a685bfc4751a4c90b032a48f88a5c1ceb784827f1191887215ce658182069388a3a8509d73a644753a4d93287ade0ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Offset 56 0x40000418020100000000 0xf13c1ed5420040001 :=
  check 9 12 18 0x20cbf49a44dab723c3fd3607781d2414f039fa468dc44bf5b828d6e9b25cea081c8d7e4891eb728d3b05040e76911fc492ee0a0be3da9c7daec8ea5c9d4787dcac1fe06829f63da9c11f91c0cff3da6d4639c13b1d36869c5d294bd0f1d66291bfd0b04e63a3fd76888673d9223b4d843a4428e0a7b5391f035ba3413a7f2f8ff4d869cc51d4147d816becf623a5d204994ba2a8d538ee20aed17e0be3da34a3275a653a0a85bfc5f93623b05262e726d4f035b814f274bbecff2a5232cc7d842bece70fb42aa442902d3538eea3085ce60a20aa72fc3db4c9948d0b2edfeb7978d313621c99918a3097479469b0489b4b39da624eadcd394b9c26e464785993a4dadd7e13abf69c742168f8a842cba854b8f691a0636a1e698859d448eaa9913aa31ecd394bec07f47cfd0b25d234ed317d96eed92891afc2dd7e4db4c1228d28e764c91ee742c0d32ecc50a4793202fa362ea923c9b21dcefb11d5bc140e6d343a4e8ea469d96e85842ace0a87bb6362373f25c6993982bb412f0539e7e12e7b26da685bfc1367f4b8de04bcde76855f89b2fda614e0b6915b9b497046937519fa64a323cbf73848a349904ca5d22a723c852fc244dab382c0e2265 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Offset 74 0x10600804000 0x1003c4f07b550801 :=
  check 8 10 15 0x48cb387a14b734c04cca4ee4dc24da20411e974dc3c1238da64b73690ad30204da935b89b47a22bf8e823d7e879a71d049add7e4d8da3d92e479940b794afdce1294dc3cd300fd266d5b91ebf8e9e53b0303cc5d0ba683c9b423d7e4da761217e9d12f0f48c6d42ddafb05d4c8519751e4080bb3cca526b70f20733fb4e3a5da5a993683b546a72cc931f68f4285994c939035bafc2532b08f5f8bf69c0e3a1f72b2fe128b9948485a51a3a699234d82ec24094c76564b26e06b75f9e53af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Offset 84 0x41802081 0xf0381ed552 :=
  check 8 8 17 0x4054a7c9f5fa929264287d43c3ce907f9962a074c0e168d9dd2b28c28ce90ca74a9d15819db192f8ff051c650f409fe1038cc5dd27d52a3421e06405fe5d874a7d0d3fca38a88728df213f033e4ff28d4a07d29672ff0f987a1ce94181f62a235d303206f93b54ed30a78ca1a1f5fe13aa52648d48e021019d932a504350a651f62aa751b9c3291123a9d27c8707f32a3606222850d68d46c9d7f847c7703046c04e94352b20cbeff9188d046e026546a7a94a1a444813ea3b031062368d808faff8a9da0ed87922754443e81337ea2dcf293a8bb03405664c445c048704093b61246be8e9f5f2bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Offset 84 0x141802001 0xf0381ed5d2 :=
  check 8 8 18 0x1234c51b2951a4bc4486844954912951a2222227d408e686a5c2366a3e93e8969c2cbf11989bf40456b66b91a8c8729e6e7e9168d823499294a71b19da64f415f9acdd468da357e04c94a5da6c8c1359bc051591a1a8d02360289a68fa86b4cfd8587d13e21a59448a252827eda891f6324ba342354e4b81bd128d03ea249b8694aa695c4ba653ed323211b26d0f2325cb386a9a1123ecdc3982cd35464551695ccc9746afe23031018d8529f444ca240a25468181c63b4b1378ea1a8991638cac9b089cb6021d41d4932d936858e24094b4b2644dcfe3b2340d2e2069f0be28a049713114151ccc27e624c5124dc6d2d8e9d4a08458d7311350d46cfd20cbe10135a36a320d122065d4ba357eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Offset 81 0x60c010009 0x789c0f6ae90 :=
  check 8 8 20 0x2563686bf4289f24bbec48c7e8aa1a4c94a46dfa76876a241da409333f86a2697295f72f0bb39825d4a7d40916868102bb99a24a525e22040a1b199fa5d1b22dfa08744ce5110a79bc05f31f02261a98cfd76459364650d7d9da7c94a3e84692e52dbe0244c22627014342ed12529364bc0ced888040a6ccb3f4bc0cbb45ca57e851086c451a2890a8926c224a24693286beced3f6367f06300ef1b28c74ea29a3acb51152829cc67f1d51b3144814a7c9d4ee5b1fcd31fa889f6972352a0e2894c44e5da53a532f264fd444898fd4d9f64ca22978683ba948d07ca54d24698c22677459f675026e726525df252a6602ff02a26591c34ed28a020e2ff1f68d3b511045c0e3286a3e236024d8ae3fa051212b117c9fabf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Offset 81 0x20c010009 0x78dc0f6ae90 :=
  check 9 8 19 0x29432a548693f8890201ce9a5f8ecc5fe26a88cce0276a24528a780912032cc4bea72942063a0873fc34732049f88a251b819db190fd3e4ca047df32321cfa4f40a523f83f4ea888fe4f9360fa9f1fc8d4094b1d0818e92a8080fe65868e71d2564a498494b31d88c8e0602021ba1c8cef1f24d0329c1fc7d259023b8ea7e8e281cac12b2344501349023aa6dfe9702251a5f25e22205f2768224be4c8a246ce43e6020772dbe48d2952a47c4b6227c9da868ea5107533995128b046c062a52a6240513222773b49f44c6c4a4993b8ea5288f9dd2e44a6dfed301dcd295888ea435fa7680fa81b0a23254c501474fd7c844a04203419ca34fd0174fda5a325198a82089a6cc51a10a710389d64a970719ca251540c743e81fc6b4297cd24a92e1c44da2497408203172f9234492f4d0329ae76958429ad2b226664bcdd1b1112a4a5fa9ea3a07fafc94953ebe606063408389d4035d2cbf1d28a34f998a2408b8b97446e527598a927691a95098a2a40a274b40d510fa7a06b46cc63a04495e061f88a4676c340ae999a52a8d8449ad1122c9746c05febf1299c83eca48d2963203e97f5f3ac953986a028d852c05327e8132659b9025d09f809f52901fd2b372e84fc04710993297e8134cfb257c809739c64fa4aca440c6c38812a3b4bcfcbf928465233f2052397a370d76896cc47c89bcf48d8bc048092a98c55293b40e29794c348081c52f2986cbc208a2408992960276c6dfefb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Offset 81 0x20c010008 0x789c0f6ae91 :=
  check 9 9 19 0xe70699d63a46a1c86846c363a8b8fa44afc9502754b1d9892aff11952a4a46a1afb087255a64682552238a1df6409feed044cbc876992a46889a1c1131b86a5421e26d323519125a691b8e91a1a4512248d07f599364f9133b06997cb24aa1c8186afe0611d98cddf20ca89044afe9b0d7fc442cd1199a522fc3fd7e43a349d2040e72ccc4bf11868186222fd2e8d08d4ea94818083aa050d3fc3eeb653a17134a4206878f5024ea1c087a06268d20d164b822cd681276024da9444c878783b4ba75444874b8436068773accf908602ec650e61245667cafcfa0ca53622e7032c451643afca7043c452947dce12981a2c870244a643d2e07255fbe4223198990d06f45a1c9d06588849ca4ea76a55ce11f7cc0d0f043c44bb1b3b428821e658ecc4e73b4ea9d404735facc2063a76a227fa1a4444d92f1367dc64fa811cd0e0a2d1e32808ea7d040c663a205da7ca74ff4362608cc753a5d1194ebb501444ff5f84b662f9444274ca690657f896cc5f2769d52a97388444e31b11b73c34ff2549889ea55cef91195f8ea144712fc754ea1ab32950afd13a275f27d9fa3ec4189f69be4b310e087a0c2dfa88844647137c93d13e97c2d0343df6973e8222b373c0cff3ec12f7da072989a2243812797bee16739fe7eca40e32d7ea0643c44fa9786809d41cd626970eeb326cf94f44121ca505994b3d4183f4e7979752e6991a2769739c5283fda70b4b9ce59c4c9b888811a71352ce77c9f602097c8cbe93097a4c97a2d1b2fb9ca707ed04c23e94a1771b1dc8b1cc65434fd2ce02831f2d32352a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Offset 82 0x200506008001 0x3c0e07b554c :=
  check 8 8 19 0x810813e92b0b01d617213c9029b40c113312882550244ce51b80a528d0fd8ea3e27a2dd4e3bc7e06a181dd165b0fd9ea0cbb23ca78d826b13aecfc0898ba34979aa3694c0e2204f91aec27246d0cb71b25e02091d452e8dcfc7522c4792a44d2e42aa2fd2dc3f51e5392a0ee7b4ad2e3c96e4d51b0348c1409b2da16851014d8204b69b4291e859fe36044c062e949a410283339324796e10b28a3c958a0a063a85ade964f2624090b26e227ea14204be4d91e03fc1602699c898bf4814448d42d0b1b4581e5364aa0247847bf5232dc9b1f4992793e44d2c82ce51105b4d8fe4691e855184dcac14394c2d054ae969fbf5394b840923350b71742c29e6240c7d1308d8fa361272308da9e7b1f44d174ac8d48c14022e2e5b236268953c979aa164d844a8d0b25c224de9b22c9595c4606dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Offset 82 0x506008001 0x23c0e07b554c :=
  check 9 9 18 0x8b8b92e5da36dd11e232818ea36fd0bb8881bb6f2ecd5294541128d2485dcd5296ec444e5bb018d825d3244c9c0dd29d85192e8630fe8d1bc8da2d133747c145351a44427e4e0ea4cc9d2e5b83fa249522c9b136b75da0420c8d3f89b4584c8eb274ba3dba0d24ca3c18e8a8da3e4c93e8112b3484ad364ad3d274bc8f27d1f40ca41ba9147a360798fa0c506727d25502d37e83f523272ec0853ba2cae8c842d25665d859b752222edd80c6c3762e1fad3958ee8c89b907271ba8b132978080fe318ce4e9714f4b90a8cb4c8b46c12e41c9d1b9ab75228f82c2c7e829d6e51a7d228884fa9da608c8a67d29ca3410d3449368c820b414d4d244a33756ec4459853cf52288848cf429d2288c650b122fd48c9f3c844a7c2153ea72229b69820ab3459a40feb328c9529e0a9127b014c407f2734ca717c6f42c89aa84feaa7f9ac45ba578d93311f99c646d1194488ccdd4e4fb740ce7d4596e1ad4e4ab4c6e812e673eb76324a80ce896ecd51b809230b0fa1199fccd1a08b4f9f49b235a613e6f25cd31165193e46819d12bb538fa4acdc26e760a3c5c993fa249b9aa331b6ec450226a88cdd1b4a485a5c26e8b888a6cf4952dcfd48844546429a51a10b48a223d9753922c8d26d2f0507ea2e9611a7f8092226f27045a0683193f61626e7f22d3928c12f279a8afcdd358ca2e918281fe4e8946446d463fa341374f42d166f25e22dd08d448dd8ca568da260998dd1e6e458b1c651544d1b8284881ad133788c9d1b4552909ab74ea94c64fd85b4d1f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Offset 82 0x116008201 0x3c4e07b554c :=
  check 8 7 17 0x82a751b4447f48c0d72b94927808478882163647c460afd2661fa9b1f4834dd011fd1140845b4d1e0f6a71f48f26c93bf4854ebe41a69d8285dc463e13b2111790a048f445f22370511b3ba2c792cc9b047c153a90937270205071b45936bb80c2c47e2213d87a328123c131429765e888889f5471b7e8459843f63ebb4840b33d9370f939469d23e020b7c861e459469d08b2088fa2c9b23cc21071f9081fe575b47e231b82b9c19c41c5d1f4581172b7ea6c8f20c7f48d018788111e851fc9d6983d99cd323d1110187a765e21e9b20c9d144576528134d0110f53cbc26f619489b09b8e8a28b3e49d29cd398d2cf216f95c3c4ad16469064ae22479364e820d164791a4d93b3980c6c8db4e0a2228d9441331da5a04794049592b88a0a8da6280a6d46ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Offset 71 0x8008b004000801 0x1e2703daba6000 :=
  check 7 7 14 0x1111fe7da8c34e1e1ce8bcf4a3416067f8a5916612446f4051789846c5d0f7d8bc3fd222069588a36207110839ea5f1725e0206b298ee4ac5d1b34c9728df74d019e83057d89ac9d2d898133053fc9c2652b011164bc4cee4dc2c1a652d1b8ca634144cd203f944d26b80946040e8319289d41ad0659489369d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Offset 71 0x8008b004000800 0x1e2703daba6001 :=
  check 9 8 20 0x10b30c14794449522226c8b85a7a59a64a303fa6cbb8292a59a1612b2b9882ce0a8b10aa720c9b2544c859cad294d49982a267f04ac14babb88842e02989674d444266d296c4c9b081a2d2242c40e9a8b2cd325da544282d93c634892a2231f458fe4da524440ee5b48a23035997685c1405f8189e3f9774d4aa8caf1b053c5c2ed0713b2846e07115184a5367b2651107f4ca551312abb05b73a267c8fa948cea31884b9f43ecf2a71fc7703ca5c911fe1e899ce8b9167b0ea252795387f4d8ee898a74b83a9fd2a3ea641f34b3b8fe4b9f6a323888a8d3e8126612f69d0d4b87a0614681a544892aa7051d0606a590a9b8d84d8cc10533c0d4e4d9bc505169894e40b9c1ee971710208b179ed2a0994a902949fc40a5c854154e13d98d35370f105338fe5189714f0526c4da8ca71109797c2e5640c123034aa2c8334c1f60669902970a798a221233d82902850215071b45a0669885a45112052e9913988896cc41dc752d8f29126488a05394aa8e3e0519ecee8d91695a17112040b642a2e7a49a160858da2c97204ee830f9488c2409322731118531204f9264ee95a169589bfc4c88c9a60228c9f25d023c83c835a04794ccf5052447b0f942d054b94c1230573a271927d064141f3312ca06829e47d1013ca647b21407f8bc9c8e03fc5e0241464f23e90a8127d4e11973c0407b82cf4f23a93e91215315981297fc3cf331464a304ae530f3d9468ca050b415369d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Offset 81 0x22c010003 0x2789c0f6ae98 :=
  check 8 7 17 0x1771b23c2b9323fa3f05069a751226a6991e8188be48981fe4245a249113c992549b8d822e267f7c83fa748f1d49926cbb80b9c047be513394be2610191a752904fa75132102ba24d3908ee80936479231b82bec07f73a253a1ce6b046a249b3fcdc4c66e4ba3e22088a34ce8911e3fa0a9b4041d5ce11e914460a80c64998dc0c02d4c9fc8d26e028ea6225c1131d44e7e99a343d9127db4e5e50434e629b23c890fe234d348c14264fe1324f4dc0636206890226728b46ca24b9fc20689a6a0a47a3431a5244932a1a0a80a369b11e04298c8b9cc4d1f44840933374db4e22ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Offset 81 0x22c010002 0x2789c0f6ae99 :=
  check 9 8 19 0x5398c8f0792054e12d3ec0616970245f7054792653b4c8b826e62791314da2669bfd0b8ea3222c3facc8314e4d9840ee893f93685c840de5753a460a217013fc0ee7f7da162174d80a328197485a5409f4f148117192ecdcc2045cc64ace4fe42bee422241199bce4c64a89e939067f2328593641a2e0207f2e98c40d128b2541130337a32a590a87c2cd320c9d48c151e50413a5f538ee599168581174a91cff3742cd3214c20fea723c9d34d0b2cd230503ca6e969ca0693a5e4ea2624e9113785a728b025682579b89393d3a859fe0b014cc6c2561e08987cedf224e958183fc7d1349d1926c2766f89c044069b038da5220a61025536499c82d985163c9231b25c13545a26264ac0c082d0caf1344936d37f9274648d26c3f829e836f82c0c45df28111245c45d12d32350b89a9a4dd2b47c27c9b3f9a65720e0aff4281fe9a7934c1fe270126e1164d9fdce8996680a1e9a9a7054bc25e2607d4bc4df214f2f1fc9526e02814a41a67d4b92604d8c4f27f4a895a5c8b135a6a6e81aa27f12995a069b34e0a044c2e668b25d030e720d164ba167f09699d123eb4e26ff4c89b845cdd123bc4c06b69cde5e0132d328cdd163da247704bcb5a70b46e26ff04ca247789a2e8592af909948937089288ba9aa651720e261bc974ac049b11981a3609b93a6f6b08b37c6d292b92e25c1131b44ca27f26cd34c90690c151f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Offset 74 0x10600800101 0x3c4f07b554c00 :=
  check 9 8 18 0x9b81cc50f3b420b158da5681976ff4a481122081a2d225726e360e7458fe5d92f3105d45a45fe07dc3d1723ca42ee2f0140bf4124be01f60b1b90c7c176411ec04fb3f90206123bf40af01185218d902103014f5fa7f0404ae7f42e367f83fcff1b4d902bb3c807d24aee431b2043f502a769a643edfa0829f7215d84460a73c0dfa4d9e4455f6d32363640c26cfefb06b3f92ed339d150977e8fe3cc048d40847d22fd03e9dd3611182c0dfa76976791020b63b7e83f682811e5114da5c2260240a343f4f244896a248d9e505266420d67f25d0248b4dfea30fd458fe10185916fd4b9461166f13da61fc97044cde8b1fc821f70f4ba3651bf411317cc5fa8a932909f25190282812f5b7f90ca73e5051fdf6d39e82732d82bf428e628d085a2dfa10b45bf5223491a4088d51b4c1f313698fe236228584450b1798410b20c14ba91205fa97266561fa6f07ebe4c618d223491a40a5cee8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Offset 74 0x40010600800100 0x3c4f07b554c01 :=
  check 9 9 19 0x4cc2c0fe991ec7727e2e5ba32449e513444a3127898915b8b302ec54fe85a4e891b4990ba2ed327d3c845c7c1eadc7b43cbb41c1445d4e469163b84bd768d25cfa1cf1314e4b936223133ebf4f61363f52e7d4c887b9c8d20c045c7e766b738f2bb2447f40d6e0894fc0c4ca5cfb3e41fa41264673e91a4484d3fb9c7951a0411b135da1e4d85d10b26d762052e7c9f5320f27f05d9fdce3ca244b4f24692e449023a9329b5183a9f408b3c923154e49982c6c1167d3ca0a7389ea2c9b8ac3c22dce468e723536a304dc8c998289eccc8d29c9b73a16bb5bbfc21e594648d21f0b3381f62e8c99dce04773bf4fb48d050797e9fcf92cc3fa25324e49907f73bf41fd024f827dff3940d174151a45a2411aff33a6d4628c8fb9d050599fe0a2473b42c9b8781ecfa4dc3dcf27048e1f3d3c91b035ba7440cfe7e8979d5f65b881a7481adc7f44c5545844a449b0274d70f40e668984561e612760a8b37811b89c9c5d1acb29107d9f64e8d9fc0b773cce7a8d91b82a224c9154150b274fd8ca2d0622440e228d8226c31b2de0a7f0e7a682b82a2ea34687ec2c991357e899889f3132230526d2107e9d4f97da8d2e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Offset 74 0x10600800100 0x43c4f07b554c01 :=
  check 9 8 17 0x46c1f69d9d8eaed0215da798dc144de0a8992e51882cdd0b478b7042c15da7ec6ca33cc4404f904ae8528e3641481a8c81adcfb44cfd4e842e231307f9b90689c14b703fc0e6e20b1189a8d1e22c45853c0d0f39d6e10b4f95cbb28ca742876c150b90822e0a859250344ca388c6c5b820da71b2dd0a0972f9069f7e85ba16429d3c9445b84be22fd40cfb4a41a576428854f82dd1a2b5251705043d16853c9a64d834d3e8502fa14f28b2ee0a8995e3607fbb97442c9e8d085a148b4dca2d310588a5d1e6122604bcfcf711819f623e4793e8dc0d465b85ba2c25ee720c9e81a749f08796d1612e670f6ed4e97647c4c4bcb6a37ea046988ec0cff04e946430511d9889d8c9222329182974474ed8a93a8c8416325dbecff42e4279232063699ec1a65190bec8b464ba85921045a44c66f029e429d2147f8cb4c8d829028f0d34d41dcbafb90a6636047a35a6739f276c4c1768d9f8165da468eee740c26f03a8a368f82a171988809182c65f6819ff1b4449b13a2049bc451b8c89d7f9da0b3317da0a8d1313f8177498cc6c2051a2dc0c22b318da32fb1368891aff2689d046bec8b8ca3d1f3fc22e368190a7f89b9c0ed88c4e321059cc4df20ff21242ed4650509f909f282a749104298dda489f28f045cfe3d89a05f645405d2fce4a2968f321214914144469a44cafc551b222853184ea1489bec99c6e2f317fb4d4689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Offset 82 0x116008200 0x3c0e07b554d :=
  check 9 10 19 0x14e123eca54f6105f9ce6a8da4f01093ced2309939a4e4d9f60305040a6e6609b40cf410a9b2bc841c4aebf4149995a0245c0a795d34a6329324d9e41c6123e9370502bcae9a82afe860b3b7d3411753cf656817ebe41a70595897ca4a5a6d020414e6517ea42a19265304864b2739827ca72569a1e45a3c07182c9cfe49a66a5916b3043a052187a6df21368714182a5e7e81963705485334bd1e465667312f478fe7e9663c9f24dc9e030b1321f41e54f0f4250d47d1949c9b215021372307d94813669a6cae4284c3df222c3ec6d0908553926478fa4dc8412b8d9f6529a88d9f5094c9f24683e9ec8f2fc9310d3e9d49b90aa2718282664f91a8c730ff2708b39859cec9b3f64e84a330f80b9c0e2815065212920944404ca994ae0a7c8f210f9e9ad0546c4e637014785912b3c895a2e80904d68127d4e09193cb70f22c234e30509e1d5023ca8d360564d3317e822e1246c22e1286ccd3943c6d989a51a06b4591f317c94426b3946c050508087345937331b51a09b91d460a14d87cacd34e5017c90a7104f94822e2f3580884cacd37ca1a42a057eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Offset 82 0x106008200 0x3c0f07b554d :=
  check 9 10 17 0x1360a3095f8f303121859037389f85145a564d903035fbe4988739a60685a0a1da206a782a16b34882cdce7512759c150b03da9d4617c093739d652b34c51b5f84a67e7b0bf3aacc5182c0ce31904283cb9d668ec3d0b205fa0bf3aca440c7606256791411c49127ca632c2c45d2240a82bf39df2414026d46e73ac9417f2540c7448c1607233b403f5cf293aafe0676a1624ee709f9d4e242853a45fa9cc0e0ab38c9f429c17e918fb9d0b9481fcf604dcfcda9117cb35fca41368d3885fa350259c750b819230f61469b266461367b81916e70194eb294790246b4c08da6a733794afdfe06d87cfd310a348a624dd7e90bfcb342dda2cc25e8b236c2026cda8da889b8da5f3f242b35363a0eb030da21f2f59b9d2300f64f909467ed33e9c43e8535364797e3e9334949d51368378b669916713d84ae1ee7535669182c340f3175f81193c9c5392893305046b9cd687a06bf26e460e7478ca8d08da3d1926c9f0529cf639c0f31b26e16099938e68d9e411b4597522bf39c9b87c156612204c9f60b0b2669b195034f4f30f08b99a06e70f22430b39e4a51a721174382845c3c90a0b0b4794ed310f4d849516438ca9cc7d1781afdf301 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Offset 82 0x106008080 0x3c0e07b574d :=
  check 8 9 18 0x7107fa0c14075209c45d25506ed01bb2f8792f05809131356ec150f81889be50d40d01225ce10541c050d0449c60281a5c0933cbe64a9791b80b761699021f096ebe505288425ba95103a2a1e84b9c1370f09892651a59cebf9284ba0610395afd2642d445d8cc7428b293a847ca30344d2727e2533f81a4e93176322075127e87a06934d5bb0503aafce747d0f1f6c2094c0c7543e96bf98881afd0543c2fd13a8a4c10f40d7f3598a1221f05254bf499d5baf908ec961e1174b11d92c3ce75f909828042ccea2755fc3d0546c1d51617e9329d2e42c4e32ed3882fd26e71194f6d64ac13e799fc0ce749a6a10f2fe56936ec1410538a54ba6e87d095b761e43d7e4f9cf0349be429dce82a26ed48a0207185c9424ce23eb9d05404103359c5269a81071f43e0a899f335488f280b7532fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Offset 82 0x106008002 0x3c0e07b57cd :=
  check 9 9 19 0x71013e513fa264238c140d32b97e621c45144bb46ea04226e7484e20fb37c4d01698d307b21d0d44ca2fb7681b5bad33fc7f04a9fe869388969a325d05139826251389b4fe22421ce6fb69bb40dd3ccc482c04a6389063da36368f0449cdf67387dc052e1b4809ba97468dd6987d92c102f99e8fadd4040f30f8b8819f32b73a3a4f9c46507181a02226711f5f26eb4e4a039ce2fb34d1d9fc9505404106699fd059e8e2082d32360289049cff093c9a60db3582b76369903cb4c7f26cb201949e71224bf311013cb749146834cfe711f43ee0a699cedd4c8f6020a712ed0cca4dbec174fe4db9cdd4a83fcf2fb0713fb9c206e73b47328a24d306991339288f2f913640c40cd67f2349b7391b7f9a6dd40a8c254f601966b176ea66022544c64a82be51d0256632b1c83cc940fd051ca55193d8fb4fbb4474ff989033da0a0fb2791f194052e8d051c3501a8a64e211b27046c353282c0c226fb76cc5010ce12a3b958e74c90e4f936f9036cad19828795181ce6a4f0ff358e6439b532dd4888d12a1c51a379067b0f2f908c9ee264c8f24aa5c0ac904ce4ccf5192393d4390a4684261f293c92a02661e41959ac792550d26dfe0d62d1032391aa301f682471e49720a64857380b4a39e94c9521c84a6c997cb7502fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Offset 82 0x106008000 0x3c0e07b57cf :=
  check 9 9 20 0x206718e9fe86a02750434ca7e944d21038bc64e28d0757e86509f3a9c4517d886b4c8d3f5feed04165e8d34e020e68d069c16027f214ca08540cfe69244813e88e9db2520a28b1d46d058190304fa8c14ed7dc64d33fc15e73013883fc04232fb76a0a7d194951a63f91a791097684665317416062026b46dfe03ac967f293fd1b2527fa0680a37057d9c4bf231238c826cd3011c51a10d4093e8d00d65928cc51a4dbfe3a22c1c4a2ff44cfb76812b21868ba428e20d32bce60269080bfce222da646a7e0a8904aa067a22f4b0449fcd23890228a0a44c3ee27176995d4980a6252c4591e49c4c9f244534a309474812d33540503013df645c4ce28087181a3a3c8fa8b9fc21265348f240a6c4986948479246268eb4e4a00ea4f328f34b39ce2a0c9481905899ce84a2e0819d5165d1cc9f48a55faf909fa4c75389223f415e72937c902139a88ea849c43883acad1f7ea4424cfe13f3ac4dfa4093684be606082c4cb23fa46510821fa4f22d22752a27e905849058081ac9e45cd5228d0717c8e68d9350717cc960642a05ce12b4981c53efd34df251038c163613189c0c7347c6b27c8b34c9b504857ea1a75073949f246da64da04091a0c7e9a2444d9171b44dfa129359cd1b26c8b40c8584a1a11f45d45414051b82a35fedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Offset 85 0x40c0b000 0x783c0a0001 :=
  check 9 8 19 0x11b4a9cd0326c20699809f2454f919c8f46c991edfa8b04ec5e7a088a5d2a1faf940ceaff22c9d3d8fd242196021229d7ea2c14d819fe22954c8446671744c20cd6fd22211720a2e02839a6950fd3692a0f66d2552e4e8753f401a4d73d32cce2292c5d16f947a940718da54a53f87b27af940dfa11a7f25c4ae3645e0295013a6b95c3dfa888276266b3f53b698f6f94783edfadd04e8476a349405fb4b3cc0d2110187a0646c9d6e8534b91e3dc3426c374e64dc44a5404fe954ca9c20e9b819f647847643031360fa9b8192e0f697214997fa548f8889b136952248b21c2544aa5cf643c1c88a3c44d2e07f4ac6df64584bc4c6b26c1ed169581a661a21c4461a8ba3c9d09b81a2f070773d88197d1621b252229b4be461dc43e1a81a2d2e2071d4b60e9980ad4378ff05b3aa552f4b97e439f68d92b086c7d2e52a2ca7043d369d22e7680a1a419f6083d06b33f22b2f43e3620f1b22c7725ce28702867f1b4381f6070720c7f4d9167c883a448b38afdfa47450becff11d4e9fe0954dc6e2a8cc1c4551649843c6df60e2737c89b7fa0f1103b96c713e48b26d193ed0e0718da1c8b20c6d5fbf50a136bf08197e625292eff2c2fb12e097898ee5d254bf26e061fc26e7f1b4bd277d81c52e3b21c9b83c34818979dd2e5293a5f869c1d367dc040ee8b4b94e0718d92f074388da6d7efd4caa44e9320475329d19cb5358b63da049b46c6e88da649b455fa8b86887a2c26e1ea129c14d28cae1e86a02839365fa46899169d7c84c536539449908b12bafa749329cfe0a18acacf941d312261e1425393b4d46c9b7fc8413a8b879fe53c4c1fc44e1a8b4c88103b95a4c1fd127ca2d3a12548a048b4dafe06b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Offset 85 0x40c09020 0x783c0a2001 :=
  check 9 7 19 0x26e127181c9404ccde7aff4588b20645a8c9726e2a59844dff2176a242649b25d4d95a421f417546fb41e4a26c3067a839364e90714660a760659c96122370708dcc51ac1215114940fe8f424c15882062f3d0fe8d2a5464dbec2166220f3d908c181bfe2a21321034e632123dfe1628584a2b1b0974d91a5490a849470776a5425d2a479168a893a548b4563626d6e04acac67b09630f28c5bc6d0948e0e07b083cb68e971fe7f2b44d0f113878a5c8d46b712a0a73925f132552341d4644c22e2aa32c4a95ba22d37f82da6c9712e212974da36b1087a6e0e136710fb112052a899ec20f5f43854a1c9b22d2a899fe990713b84dd37397f822d365109f916514daa4fea300ff9593cfb214e9324d8274fe7d5888b02048b3fd2c9b28a2546b78184caa53504aa64fe7fa6c92845cfe958d93a4da3c83821e6a93ce51249c22335268e289264264fe7f91e9b3b81c4ca7f54844cbd1b445072a48f4aa8df70d1258a9124c821e9d9da264f2247325d8225c13a819da8d0712341e5a990265a74b96a767d93a13b3b92a5e83b052a26c1ff2f4da8d072dd521171d10f34d16c141c408929fd2aa30fb93a1e8a892a04952748d51a0e52a3e2e11d45cbc91b05111ec9b43d075988ec44294973e9372541d0f20e03da2da6c126c4dadc7f264a392a760609b35c3c426467d95251e4e90a2aa31f609f272a5464b916073989ae1e9908aa3d364a92e09559c9d0f2dd2325d3224e812749940c23e773da2a4ba6d472524613723938519fe067dc461b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Offset 85 0x42c09010 0x783c0a2021 :=
  check 7 9 13 0x4cc451648d8252c0449d0a0e6a15bbe49983ca04874b88b8b84ca2c37a5c10992a2c9721d332904d92e53a46770d8794afd040a1cbf7e8136855f8df110a78ca4ec19b84950efd1257ea4e8992a992c61b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Offset 85 0x8042c09000 0x783c0a2031 :=
  check 7 8 15 0x2870f7fa54a109587a3c4e89b479fe2748f7ea94bf08226c41d36971cc712747f47ac41fb3b18d0321d0218d2a2543f4c2488b24492a75528488f28f24c87048a3e4a751549d2943fe4683a06243074350231a6d6213681040e63534364a7e9d441d02499fa9d11181a9693a557ea310a2564da147f22c28cf64d8d64291f43d13458da9d48ca2256a126cc6b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Offset 85 0x42c09000 0xf83c0a2031 :=
  check 9 8 22 0x3044ad820878dbf501264fea72fc20e9758893c4c1ed7e993ec25b014c9227da0e7ea12755188091a4d9ff2f41d1b0993992e90835a349b2644dc947dbf422a8d264771b51a9c4c88099446dfa80a354626428d365fa4284a36754953ab714609b9fa36a37d88f28d1b2de0eb140c342758252911099933479ae7aa5285fa769fe0734ec043581acb2bf519261fa814053a44889bfd0f46c73405330d5ba2c25dfe11f1780846dfe809fc1179ec6cfe4ba3c111a1bee3680a6423e8613b0f4ce027fb054e5f83ecfe4e92e8f0115959fe231b7db05621371b0754d8fe31c0431936478425828124c75295013fbed0704d9ac7b1ce5e8d82664f013fd0746d7f0d51a5412a9d46c2251a8c92aff0435fa6b3fe961373f42442536991191d499424d69d0913a9331b08d8d88ca2a92a3b3b3593239813b3b23a7e6b4d92707408930812a936750289ad02136671fcea44a74630ff998fe98a3a9ca764093a49a368d10a081434d69b9292699a36495fa89a65160574c9fc7345448d1b070fe4253249c452abf518fd09b8ca267ea8c1218cc6d0a4ca027e8464ee9b06b2889b9449946d36809fc4f51a2c0991fe374d45e229552843bf5112640657ec95320ff3594c7b3ed8211a3b10e4c9fc7ebfd468103fcd5460fe7b07f3fe9aa388844cfd82955392b03fc954e4da0e7f80eb25444ca8394a9b3ba8c21e6e46e2a7f814e49a064a7d8cb056303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Offset 85 0x240c09000 0x783e0a2021 :=
  check 8 8 19 0xe6465528722c7c84880c72b34e9a8a9cd2b1b3e54e084cc52b1b0fef925d628f22a04bceebf0f46c9d8689b7c81629b33a44730814da5d6621a9710d4ba550f043c763685455525fc1c116bf50842c1d151154b94e13f339d48ca150e1fe8b5fa85520fa24b298ca453d025e1f5340812e9b879d48543a84bf59bf43fd4246c2fe26fb13197bfd2a23a8396238a349d2268b1dc24e7b4849b454973fc9134e5e92a0e95868b11093893693916699faa14348929c4482fc8e8150a741275fc4d1541e4a957c842cfc8dc34f92268d84d95cff4888cc1d21454f942a848d1361f6ff4360e8da5552a31464d88911211291519094ec34fd458a728c9b27447e120853bc962683a1e8a94448895a1542519164d98df203ac352242c3d66237074544583a9f52290a2a58c3446d2b8a9157f8937c96683a8552b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Offset 85 0x20040c09000 0x7a3e0a2021 :=
  check 8 9 16 0x102b328c16681928e31901c57f4559a368a946a92642a4b3a0a728489b2331b40c733ec26d0281acd0e20e7107781952b725cff23d461c42a4ba39c6c81bfd2523d7e41a8406d5fa85162031553829cbf38a8c146a72fe8b01029d033f5184a62a8dcad19405075fa86060a322d364c8dab700da653f9ac1fcf6a340a9e1a146650839952288c340fb5f99ca38a8fa83c041cd46538da4990680916a154a3410f03539035080e67d28e1a02ecfe06a350a02b714610335c94fa03da8c6b2550a02a740881be428582a30f9358f95f9464dadd161164ba841f5420bea14293287083a6c8b50a02bf54a741068b8b9468181831b8ba2c88aa4f923cfa00ca5d53c7fa5a3d038ba2ca98088f50966a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Offset 85 0x40c09000 0x27a3e0a2021 :=
  check 9 9 20 0x25d039a83e5a72546d1e57d3223ed311196a3683a3d6205b4bc1c8b26566256d309395c0c4dc6d0f24e1668b3ee5e1f66d8d90383a65521f33534c47c7f9a994234d397a36890fb3fe5e88a363f8809fe069b07dc1cee20e2da0275234734b92645a363faa426e7e8d84da4f25445f224f2f4449b12792936f946d07092c9d159f8939d4998d824f0126d1c2664a7f3e49384becff3d89d9f2470f64c9fc8d1d46341c8b055319163fa6d12bf5181617ca025fc95074a9168f04b9d46554a6410735afd251f2a72c88744899136f94585f9a4698ff174a47541d2aa3029a753eb4ca341e42489128796232809b5fc1ceb61224112a345902089459373744d255fa4441cea09b5fc8d073ea4a44c8449836a4cfa4dac60653525205f209e811139ac3c2a69ad30bf919130380add3b0d090a2498a65fe30423e671725c26d32a920e60c0e02183370895189d6095283c5cff7c966080a251627b114a9fc147014594e81b0422e2e898269fdf626e7f34d39445177ca0e8f01068f28e2e7f4a84aa2c9b28c28d2a539367f81c6c051a24a2d345a028c88081165d90d352aa3548c10a3a6c64954c6067cbfe2aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Offset 85 0x8040c03040 0x783c0a8001 :=
  check 8 7 16 0x6311e2263cc0cf64da8421e6b285023b9034da648681ccfb0f024cf3254f4fa2ac0ca590826d1e55508179ec9b10353a0e4997e4d8f3290879ace681a65029d112111a8a040f26395c3c7320d324990d02fce23c92ca540e563dc841fa51358b6818f244828cacbf4ca053a7f09fa1e639582fce681090c0ce3054e848607372754a03bc7d7f392143c8252679e9ad056ea430f013b3d3593e1e47ccc0274d6653393e1e8f8fe5fc4c3c8474e26526e1e23a79478fe05d21a3c9d194675fc0d328b14a4ac329068121e8b4c87fa6414eff22cf45b3c92328a12340e8a5d4c8da81294126429074d5080428ee9a5d31cf5114c94aff4a6420654cca60abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Offset 85 0x40c03040 0xf83c0a8001 :=
  check 9 9 18 0x6ecd4374c24c8f28aa951d06e98502bb04494a8f47cdd133294de562ec8ea740e3072ea640f27727a3e3f90647a9637051075d846d6a7326c911fd3227701039bfcd67ea3a2dc3c7b26c12397cfd117f9fa33aed1b4090508d82a2a80a44b52148902349e712260a9d1115d84861e176438d97f054ec852260e808445fabf23b052d4856ea65170d036a849d408755288d9768122d32116a5474295162857629c04ff434ba1031d48446e6290902a528427536459770114d9494a0a152c752992a2a11699284a726e6209d40ca422e62a59ea02fd3c894c55111598aa94b5274498afa3cff444514a5073da042d53283a2a10747c054a88a2e2601c64246d34f72b242894f44fd2212691468baa70ea3d80e6b595d351e2ed124682362a9fcac8948a840ff339067e3d8de4491e46a6c0feff538a74893a13a7b478fa908bb4da9414a7f04999d223fbfe561ec5ca949926c6f938bb244236bb2e4f67fa84b52645aa6e7e770469c53a4c87f1bc9b23c7d4449124d1344a2a044a45119fc6d370fa8f1bd0f52a2e0a1272b11d21a228692641419c7f9bc35128b049cfe0a405021fc2660a890fd94a770745a7416b058a912839020ed2633a840672b91e912d4ea468329b515445020da8f45a6d7f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Offset 84 0x40081806001 0xf078150082 :=
  check 8 8 18 0x8a9963673042ae47733a7e9308124e7e038a04873f275f625a5c80817e0e4ba22713294aa093a405428b1198693a809420a71d9730f2ecde22f454342663e971b4464fa509368088b5d8e3073e50213d33cec3e5424f53a948e64c8e2888ee8b117339165caee6600e30794c35199fa5d1545c7f7d89d2647128422f0794a3a5e8da81028a05319f81b6d33f868e65ca33118da1c1265f8392e0d27122d1525e2210d42c1c50a75f25284da94f94ca547d84a9a49917a4c84c97e22878da56818256ff4463667264f90993f848a224d33a0e4ea03034d80992ecfe6206732a33311bca181a2e5f0433a81c4ca5d4c861404949c50d26d7b0705d8384e9fca181be516bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Offset 83 0x8010300c001 0x1e0f02a0106 :=
  check 9 7 17 0xa13c9ee7aa51225088d9ec9d52c1423cd613a798d835a9515698dd294a15d81768794b74d34549786812e6ed2d323194a7981a041fe11e7f2ecd34c98ca52744e869a6536259763584e9e4f68691e819e850a74992960af923e10ed32ee2e7f8929ecbb8181771750c946e8a5508c240c0c2665b0d05d95e36698814e9264780e63b8dcc52541440933298184a6067b2ecff7c9067a031954de5d92f11087cc4a19ea1a8ba2240be40fe793d87906b1ec8e7f6e9a69903fc6c820fe4b8fd1e408bb1fd32a512e34d1e39a22446369481ba7350c6d110979f9bb0f7f927059589720421a5b34a141ada66ea6536950714c83d9c52b1cd3a8a88a9ed2e46c29532bb1e49d07dc053a0f6b93ecf297978184ba8527423e2a81438819ed1743c96aec4b0797ca368a87b3f94a0f6811852e5dcac4292e309329b4a81733f4e932712ec972960abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Offset 83 0x8010300c000 0x1e0f02a0107 :=
  check 8 8 16 0x4a8466368f069a1e7281c1d3f0652e92a975eae44b8ada5cdd81a2e254871e50224c1fe7b1de064c917050913a88b8290a4c8991328b20420eff2f8eed37ca5576046d1f2b4a9cc22a91828937ca3b032149913a127037ca3a8d817e365d24d328b5fa842863a080ae4f69710147a2cbb5e819d3a2751e8b2ecb90479dcb93f9164093b030d3479414e9767fbe410f4e9951609d47b4c275a637a2cb95ecbcd60289b4813e6068bcf4bd0ea8b8835e9027b22c8d97a0989fd171b06b26cee5ebfd01228bd4ea64f209e9d05da85112ec6cd304467add7f892b751e5d84ba857246d1624b1b2752b3fd1136c0c50be40974784c9fd3a5d8f251a081066d92a751b3fd225caf60a1425d07f2ec97959f2ff0fe2567f5d97a142d34bae481081a2cbe08b8d974813fa641a74f488a6b4d2e0d669264a145a3d2aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Offset 76 0x1000008180600001 0x4f07815008200 :=
  check 9 8 18 0x90c0c486067da5c9103da5c833751e8da2c0259ea5cfa1366b4863a6ea0408f829f32722cfe1367f5da069505d7f8ca47a1a3e9360657ca065d8a2082973ecf444d212889590c9b2ed217cc741c4a21952e808f67cc3411b439449742b75020a56e88d818e6429fcbb4aa9c0fe9b2291b40c374fe9b3fc3ee0a9721e1a237034140e71b25cbb8288297c7f81c351646c23d2f0341c553fc216071d040e4a80d868a44842c0d0147e3b0d23623645c76068b90e7db75020fb8d8838f7613751e7305fbee3646c7b479fe958ff4d9fc0e6891ec8543845e7b1b155054b49b3faec1012fc0d7682a2d2ab507d9cd4e3280b540bec8b3b97c5aa54a7b084a9cca6bfc8521c659883e452313e82fe471b2ec25c83909072952a5fbfd0196810b3f2e97f3109b5fc0d01116137035fa7a5dbe5218e853c847cc9c4d80b59f9c50f0726c837da027caec8b44c16a813f9765fc6c25e2641d2a22d075fc0e1aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Offset 76 0x8180600001 0x1004f07815008200 :=
  check 9 9 21 0x4aa9c2fe46b5484409ba0baa72551e9fa464d8b548d7f1b0952fd522528123b214c56a6ec1c242952fd6a539032064bad424e420874bcfe0e91aa40b54392aa98392ebb94812f2f2fd1bb0a42a911b4865e81a4a4da9d7afb07dad64204ba9c772b26e1e06b87a5aa7254b513d761742f6424aaee0eff026e367f25d4a04865e9786bfd6a083aee3647a8423d2eb5434dd17693044c3e2e03dc0e9aa125d1e3293a0bb8f974a8a3c35a7642a545847d1707374142bb3da9c45826e0e3d954697fad422cae4781dd0631184083aee5a3d7f9e6424f4dd50a952a0c2908ff6e8f6a701fcae0fe6e3cc6c9ba3c49cd69da0841a2c20e6e8f07b479069d4881371b2764a45d4c774acff030a54fe14e41d849b224ae113534e9ff3f0d325cbb8fc1cfb90a957b051054a92e13b1f459027d82057687a95318b9ba12ea708b8ead412e5d9da46bb4b61a10f45a94a7090bee966ea268fa663e91647a1e7fa5c7f84b61a659193698832a047b52952bb5e97e105399031f3ec48e9e3b9a65fc5c1172ea3c9da682fd3a818ec0c2554e2071d5ac3425a970f69d1fcfb26d4e03d2769e8f2049b529a65faf64a0a596a3a7f9455d93a82c840dd40a2e664d84dcb5525daf423add26c95529215a9520866ea2c9b48c935f9770383c0410390a047325505206bf23cdd508256068108190a269188ea047323d21819267920690a7423d2ad35380453ca86badd134bb255211f44b890af5a605d50c0d1345a3c282dd4091680a754a86824e064942064b2112695415766ea8444d2e4a90e17e65459764d84dafd214046544cff8e89586aa49e86ed152e5da3a4d86ea5d1e05da551390cf51d7f832a5c3292e8b24ca94ea960ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Offset 71 0x10300c000001 0x9e0f02a0104020 :=
  check 9 9 19 0x256970913f8e66988b9ba69a957a3bc9d2105ea9cb995895a549b14290a2d4a6ec3c2333387c044cc50b4c8b2744854e50cacbf89be48a8176564d9169d7c84e9ec4eb75315c8242814b9428b34c9d0a1b0a1a1435b4bc15155a97a172970369fcf2699264e8de4a9ac4b810253a7a5cf229f3b45d194ad3a7b53820a7f2894351067258f64da5c1d5425c922d3020496bd1d5050da913782272126ea69b95d3350a2c0bd93c152280a754b030f25f937081469425aa547908ea0542bf8a823536b52f40ddb0d1edea78693529b151153f891529364eaf52b485fe0914a9ecdd09d458ee8a92ab513a458474f65d1d56a469726ea847f8509cd2a1215e9fc956ea2a489a6a706105ea24a321244fe01b61f212ba8465459a624448a2c34922448cabd4ea960b1b04152a81cac2528181a0a8b0289b60645a6d6a0ff3f92e95069a14dd46922378f64b8699ad029083dc6d2b03404f95389711248c0c8b4040dd32ccd1626e657c826e6bad9fd1b4849125607171259a8911ec9b46cd325d21368469fc974a9150cb1b44cd3025625a7cdcdf0325d170552c4412b058d84abe48d2048b4cc9381825e0a9540cdd043cde5d4a88dc150116181a36379ed7a9d5c809787d04bb050ff959368dc848dc5c22c9525d1b82c342052e5088b10140a84978e89b8893b035a833c0c2f60ad346c7c848c150113d7a9d087c053a09d9c9a4829843e53a374ea1226b43d7b03378207176ec04f9237054549b50a2c143217ca2a27695d1cde0f9484bd99a2c7b6ea0a4da5d4b07 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Offset 71 0x100010300c000000 0x9e0f02a0104021 :=
  check 9 9 15 0x8b081459f72107545c0cb9095468ea8ea1e819161171d2e60b0d046c144363a2360a975a9269d17627606046afe368b43c978280a29d49c0c23a8127822dbb454a8f27faedf25ca841728722e221768111345c4461176ff08749ae5292751b8e822d6b21069a4cea2e9165aa54bd088cb67e8d97a873e61aa902f6365d04ab4d7a9740c934e80df053887d4090e44a2c2550369a6c888957f90217240c35f6a1a7620b0d2557606f4ed1cbb81a5d6a08d94c5446d16173055d9a717080c75020974eae4476368b82c8417e3a37c0c0f28106d4a91f6ea4a81c85055dbe5421370304aa6cf24097ad32448f816c9e7d4e817e3f058d9268b0be04867e4f82c6d16bb095115a2af50234c4867ebd40d7223e5da55fe97529ec27f2146c1522a57e7525c9d86a2a2265faa49b08bc862aa127503038e826e06409164aad4255368b82fd028698d167d84367e5f43aa6222745d8899047145936a93757a1217faec15387a2e2611399a1e8b34cbb43936868087509ccff274bb3d4aaa5f285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Offset 71 0x10300c000000 0x109e0f02a0104021 :=
  check 8 10 15 0x125869163290e4a88d254894dad44082aa052a4393640c1fd1a2da55764ba9c11a6b7f8405727f244974a84abecbb22c14535cf67ea7c0e2e26c22576951dc910b6468ca2fa3289a2c9584ad76489552a3bbfc4b85d9552ab9829f2a50a75ea3a4d8950484baa72549bb7c35193f821abd475525a91a6ea6d7e136bd11fa6c55217f80bf43cf50227410e652367e5f8ea5aa061b351258a8a72332f2fe1abd7d83ee1a8191617e4a90e694dad4348910d29523445d02bb25df605534a548d0469ecd64ac5c5144e06a73e4116694aa260ce8b205171fd7e17e9b2eca71748924dfe0959f9fc7720cbf10d9f85fa549b8da2a87225f622e9311333a2cfb2ec9b0d29505139902877caa62285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Offset 85 0x40c41a00 0x783c0aa001 :=
  check 8 7 17 0x45a3e028e8378899fd120ab3d4ac14fb4e845a249592b82a023da54773ec11f13829fc4152a3ea028d4bad405af9081c6ce63fc651e0fb4198c8d11ae94b9224c8fa08dcc5139ac0c1fd2e5d8e6479f68ba0683be4e907f21caa2365574a4a419221f6731fc9737c152ab1082c9c80a3caa0573291e954648311649d1f013f8e920a1173346dd28f14d4588b4792e40a55faa50e28c8464df53928a4c65f60658ba33617e84f60b353f61e08b9c64a44c15094048288dc253a3c94a47a3b19038a1e4a23623673929f6654a8b680bf6060fb4490319404e925443c40e0b1932a0274bf52ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Offset 85 0x40c41800 0x783c0aa201 :=
  check 9 8 18 0x80883c0606047cee2e3bc04fb4640959aa2c8f46c0e2aa50a1528a5077468c6a12263611ea108b4791253a74b90a34482ea94a35091b5ca36060589b4e3257c823673589b52b2242374d5c8ca0979e9954e5197428cba5888da565ccb45d1b4c652907270732e858c953a7112d328bb28c27a658bc6d211f695a36b923d4a0fd1b4ad6246c1ce6ab112b3aae4894e9fc8d9075183a66a555897211b36cd420d764dd165191f1740d4a8d4ac1411a7d5194e0ff1b16cfb2ed4a2740ff1b3e91e4ea02a54581072ec6d161728322c7f5da94494caa711b14f2b91ee94f4ca1294094a5d95e0e80a8d2a20426a81444ae9491a26a8d2051e82a5412932c950246d3280a0aa72e43384650325194fa1d52a20b254654e11a6d5ca744669a04545a547d28c8f8d87d4e9021e42ed2e479dc6d29c815ca960610745a8d05045ce70309d2e8e71f05da04af0751845e07254cd0f53a55f2fd16209a9c64b1b11f0141c8d4582c6371109988c0426a93ae6428894622e730829721d620a32acf4b946c152a0f68d91651a541725d82a848923d01051c6ceb1d02c53b2582a3a809c44a90288825cba9582a3b270978084a4fa98a55018a837a244aae4fb82a3606b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Offset 81 0x40c414001 0x783c0aa8010 :=
  check 8 9 19 0x9ac6c46d03a29222a90a3ea4e49a549b1137ca0a83bb48d81c4b625c0c8d9cc931fc896e93b769424d83a8174d2731fe0b1b26d2a04abf6667ca1a4f23c7f1194d405d92d6e2efd27c6c07548bf48d0ea2e9ba8393246902712849e434811c5193f844c84912042366a409c47d284ce49c0d169d27611b152770d48602213254351104264b5b35c9c8d08f3891a3fc6d0781824b358bd2c42c6ced4cc101389d427612494dd86a02819ac0d16040cd5113d9170105d1a5078dc14445162ae731fc8b8da0f034aad446cfe40d1b458e610d81a2c9b045a349974a328683a9cc9b04c48a6527a2d2b1b3e5fa1079dbe4fd1cdda1078dc541fe364590288c351313240a1a83a0646a23013b56aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Offset 81 0x40c414000 0x783c0aa8011 :=
  check 9 9 20 0x1230a15484aaa49d398fd1faa92067e3b893c5c774349383ec416328687edb5f693af507a98ece69d264a1479371b04452ab1478b54c8f6749fa4993654824f2b25a3c0b15e92d1e9d26c08acac96952056220411595ac496955a810b0d4aa0b2b4d90efb3a447936fd8d9fc3a6560464bea98bbf4398216d69d7e859bb5425a84653a94bf4142818a88ad263288bb553079984349a38aa41cd1e0e94691f35465424dc142361a8c97a11b4917c7d264917493a17ae9464e227e710ba86a64752352afd8da2c374ce1115a9194e9431d375164992911601bccf2541d16b338a369d07104a9c4e71b16c9d438196628d2745552a5e9c50145aa5fa0a1298549fa9d2da1c9304a8feb12842562a12b1b4461a13f9ac6dfa50aa49343bec0476a3254ea1afd59882a35424c4892740cf2b83a370d23481285528b1ad0a017a7f2149d25646b1a89527e9668724c27566236fd2024aa230d27552499428b4c807d9d48d9a8e636499cc4b1593480fd92a323baba4f1b39af41ae4e06f3897305435072648d4ead44e8056ce31b2ec1481ab9bc9945a841c53a48849519aba0e3b12a12a8d46636fb1ace603aa752a4b1cc631ac8112b110ae105ab92d2a4c8ef1b3fac51f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Offset 85 0xc0c41200 0x783c0aac01 :=
  check 8 8 15 0x1faa5058a360ea90f62a4414fd42a9c8f8d9cc0658ba94b926d1e039a3c9b4aac44da94528a94dbf509266367f1077e821503174c9362333922420cd2242854dc1c598858d91efd4054a13138c6c7e8409f49b09b9d9c48d8dc1d0154a2c53896ac416e4f138283dc4c9b80a667ea5c4152a105434c3071fd364b838a1b1b03ba6e47013b41950276848cee714053643c1d5207ea66022432383a050509b4651611737828457ec6d4abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Offset 85 0x20040c41200 0x78bc0aac01 :=
  check 8 8 18 0x25ccaa7294772cc911160ba7b0464bf3b2ea2c6b599524b825cf3194946b4054e08f48a74274e6a72a43c8465f67b5391e548ee4ea5c6b5c9365dcbc1328b245662cca72a63206545a073b02063665aca9c7f2ec10aa798aa4972761a022d6681879773b40ca723e022340ee9142aa4b325c9d5ca1c23c0d361329369d538206a738a74a5246320554790a3f9065988cc0d1b41d229d25ca55cc1424e7b8184ebed2e06f3dacd165d825d1e45a944e838a14fb398f21e49d4ba9c21c7b4c606081c348252d652d45d2545accca12e8f3b84ea1c4781be1f0d274911e50159a2cbb83820eb345ced1b1fc8daed3695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Offset 85 0x40c41200 0x278bc0aac01 :=
  check 9 8 20 0x9b29c588256b73f438f604f8696c474a6871cc7b53917030b95493a152872242a61a8aa12929cc7b538874dbec1cd0e2254a4e8589cc870de8d1ed4e458a729537051135296a588c6275f280a124d8163054ecac58a6c634b8e645a662567da5c6722c5384acd41226f1966b053e5194e9c4a506e97321529624a85ca94909745ca5428ac4914e9fe061169d26c0a4c9656714e94924a8c9729d1174ea9c531dce6090d5e4a1373742a7224b41244b193a2b2b044ae4b14e89552c5c773f889151464d2a5245170514a1044162e8ca7455ce28ca9c7739bec12720cf4e69584967a8cae4b501c64a5cd5e6a8c81c64ab52e64f050416a27193a327dc353a0714ecd54e414159fc8b52c0e368f08d6e840c9d23047ac4a72a6a20e68f93c6e1a2468d09b5d89899427f5146a1c771ec8f26e3692c35f61529705aa1e6ebb43c2a4ca5d8424f65dc9ca95ac3449e0696a767da12458bb22d37258084ec9c5d9fdf299047c65da0993eaa49d2242153a4c9628f09cc153654a2e362327b08d4e91b548c6589668710e9b14a1325721d36468869f501225528b87847a0490823d6290c35254ec640e258c350111ab92250ea98188508746a649122d1929421b2f2e8429327d43aa421b1b5888da950a11687295329b1ed7707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Offset 85 0x40c41080 0x783c0aae01 :=
  check 9 7 16 0x7127a04954bad46ea9c475ba11a9d2d4958696252858c346ea9c877d89a9de0a05496cfea51094b96625552b50409fd4a53b74b115210d36a5d6a529436ebec46d62528715994f0588a1412a6b256971ce4e7d89d02d4fe46d252b0514a10a953f8e6fb8da662843ea5c851fc3fa94252814bad4950f6049cae0a953f8e28ca7420a855093a0fb36a74e620aa50869b48244a329d3f94f1b08ca9dba25d4a49c8da94955ac46068f12a3b552434954784ace2b3254a94061e13b0d2d4a54041ed3b1905aa1c958694aa98181ba818ba06a129421dda5a92aa95dc1c10a1e54b1725d024a93a11b42a1c7903593d0a4ba0441d229d4149510a2ed264b91e828974a93aa58187d99c4d4ce971dca746c9d11a091888f48d42a1c9554808733a44a5256770f048a9c2329192c14a92e894a54a9408a5a4c7752c0d66fd2461da122677eaa4a11428f152a7296362361fb1b52a3c9309ec6dfaa93f825b2b4ac1521424a93f52e03fc6e0a839fa9514a25a93768fe0249fe37357eaa576e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Offset 85 0x40c41020 0x783c0aae81 :=
  check 9 8 21 0x98c6d2a1058ba2d428502acf4778d84ae0a2060680a2d4226695c0d2e8f2261429582a2e808376364584264b3d50a04485029510d40a2606a32cc3384c88dc0d014a9cd1e5d844e230d03b2bc0ced046e1b0344444c14ed2ba554625440d2e39a3c213254450d1f489819da11f034148925d2aa32ccc7272020769ce364bbec484ba889db054052a27566076a2d424352e85020a9d45d5e062070d040d3a8b95c151d424898da22045c0cc639902411ed2e8f01cd1309868445130d274a140606065318ce8f21d1606ec350127606813b52aa32ce6a05d3da5d1b2ecb123602bcd49986a8c978084262258a5c4464a1127b86a02a381a040ca7347847c6c79274265bb01414ed51a540e69588ace4e7124e14b11088b75023b9169900ab3986c051b40880cd60682a8d1210d40bec20b1b8ba944ee0246d1682a8c9d25c0e2a34094a49602a3a224f4892c41c48945a8c774462e4951b11b258d6812764f034784ae4f031330104eac51f0545486899151869310859ac3477478e24cac529485f67685166ab128e0b1b11e206813b5055190a0eebb086c6e0a07d9ea631b7d8d68f5885dc8c44c0c0e6b15d91e81bec8b4cc452a7f1464c50128e0645813a8f36c0c7725c8b1f408da266a94a7276d24a8c1d02a386896c05050b181840a8c99162fb8681cd628f829db1b162162fb22ca386a02829db074aa3445858c5487043ac52a44a4f0d44e3610d4a91276c6c254a18da1df6085398ed5091246a1c8a92a88843a842230d42a548976a2e0e80840e028b05dbee22027c450e599cc81a2e1a954c92e25444845a8446a562a444454653f8919f50f1b0fe43a2c9786c0c0fe659b8459f50223b3b44d0386c0546a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Offset 82 0x206208001 0x3c1e0557508 :=
  check 9 8 18 0x49c45c14ed2cc1173faa602a3264fb0853b8a1539461fa9b22e81936a329d2a1627d254454fa769fa05381aecfea31d24a9469b548a8898c7491485528cba409e8aba5078ba424283750a894da330515207f4488c7d5193303040e323b494e926cfa3a40ff113291a5d4abf5171b08b8183ed15174441672729c05d245c2352a3ec044684051a673ec0d4613645c851110afb088a24955193303089c851774a0e4ca1e81a23016e811b74c551195c1dda06ba2a368b25422c8d3ea8c771fca7046cfa5b748459f6022faa403a96cce7d518f2538d7030ce2066b459365490a153177492ab37ea042260a1124dc154602cd226732c64817e93211253c0c06990a14918283fa249b519328b08c9e5fab36ea74376027d9fa2a29b4640dd74a6e3699c1d01095c14fe10a9d7e9431745825c5c95a5d1b04166e658ba8c46cfe8b4a851a04951021125d2740a31b909224e946408cadd4751719116022dbb39a9c15014552b9292788836946367f1468d93a8d1320929ddba8cc5d1b82848a754646c8da8c8b25d2a40bf6068f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Offset 82 0x206208040 0x3c1e0557509 :=
  check 8 8 19 0x83235763f9f29923e5a818bb046aa50e04298d1e65234fe539360994d8fe8ba6a655dbec939523f8479cd1b038d83fa3c8716ca32cc8d09b8391e51be423e062543fa3c9b8dbed3b0d0439cd2a508f902453b25234e6954351e09795a363991a5da55d21dc95052636734a8ee8f0958dc1c1367f25d2ae9378286858d9cc1950e7f43d272cc9b25d2d41cbb20e2251c14051cb51b4daee1a8b85dc6c26e36077a4c6d1e839769582810e1abb13a22e9526cfe8f25c08d3fc6e1a997d9660a72561a990fb4b8fe4c91a8393a21a1f6653f9231b41c974aa3c0ca4694e1a24f654d4a78c942046d14fb194552183886a326527409d238c7658c9f4a192823cd66588a8cb38184a83cc8536bb0fb4b8fe3ee223c93a4da0e8f07f369664d92a99040cca8f244d62da3e5094e839764da8df2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Offset 82 0x206208000 0x3c1e0557549 :=
  check 9 10 18 0x9938a5c20a73488f686a430308c9ce3608539a1c797e9360fd1d9cc3984715e06429ec9b1a47951a041034b9468f2e84b9472576a1a4091b4d823705929c49b3ed0d03ee6a419e8974da4a813b5fa9503dc0e4e11376c660e829361193cc3c8b01da5f329c5169541407538be481374794aa320919a9c52950427f493dc653d82933037eacc13b032552e4c9d222637606808968ba04808469ee0a769f2955190728c1471b2e91a94a54f91360e995c15072352a253077cbb44acf641c9aa2c9b8d89b2424a8f2429164dc1c25d2a24f0347df246936a310142642e940b757603d99e1f073a4136ed41503839ba4ca2d66a1022e0e5da364294614642994d3111460e30f83be43e511458ea42a6413301979d283a342264a90f03206360894392b03839f29d86886ca51d06f98a02409f6a7032be48102fc6d4e598fb112361a22e81099539371b41d0d235d28507d43a743ecca26c8ba8c7f25ce949d1f43e5a0f98391a4bccc107a7a07313292e46ca4a3098c3e0e46a029781327132ca6070d458489bc0779fa1b314f4ca969a41c5163ba647520e8d8d8f94ea55fa11b8ea1a7508b50a54256222371d8380db1b88da48d86a148a8714abf48891b08dc54fb197ea2612b3d838544958dc1d1329e1aa30bb11d45c6e5608bb092b1b86945115464fa53851a9c959ac6d077eba5daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Offset 83 0x103006801 0x1e0f03a8004 :=
  check 9 7 20 0x74a5c4b85d8e6479b60a212971ccca89102065478958ddff1b25703404e6212811ec734ba54274f63a4e621e1ce027da54e95d844aec44c0c1960687a560419ce368974c1410e693283fcb6734a834c3d3b019a9c4a1812a8974a2b1b31a560babb43d1b4547923c13b0f47d1723c7345499afa5426a8f9581646239d7d2b25121a1844cd46f3fe36dd045c8a42a24b1294958d92ee9828bb12ba2a1289a2a3e94a7f91e4ca55f22741ed3b0f246bb3fe027f17607f4794a9fa0cbb2263689a2e0895dcdc8f1ee0204b6ea5c3f874a25052148f39a2b1b12f91a36bb7f84751e5511b2ecab531ec9718c0ca9d23cae5d8793188e4ba3b3d1c6060891bbfd2f0899fc0c41a5c0de7944aedf71923225dd24144ba068dba5015290e2ab0504bc14ca40a0719404874e9322068796cbb1ec0de361e4fe5d82ec3d154bcac2568f398879ed2e8097640846d03238e7313082ee372b7d9952afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Offset 82 0x20600d001 0x3c1e075000a :=
  check 8 8 20 0x8abfd012022ec4065a9721499455fe7f01fe8b81c662ad30fd8d9fe46c8dbf4ff3e5013284d60a74c6c7b057194e92e91b2ed0343d153a5fefd06f0df077fb4d16454fd1152d8751bda63fbfd2e9507f5d81bcfebb215d2878fa7d80d31b3fce445cfe06f3fc6d1f82a1e839f6699f27e8b6bb25cca232fb0bb4abf4d34081652f0507f4bc053a8313d0ce90ba43a50242c64958184592e954643fcea5352e36916e97e8e91ac06993ba6730504ac9e4af90ca2328b8792e748d60973d8d64f1dc8b89c04fd3f84e4a305113242f9929fe7d081a5cf617d1648a0a20e911fcd637a55a68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Offset 82 0x20600d000 0x3c1e075000b :=
  check 9 7 18 0x1ada65d40c8d1ed2a409010677f90e278fed3235160e6950d381a0419517014141581b6430169a0646a567dbfd1e06f80b4c7f016d1b0380a0a8714582a123f8892050e95081a267a9281351a69a240d337c74e325828731ecac8de711072260687a34fb3fc8b089939fc9a93d8e95987a0a839337fa26d380a3d3a20495a541d495195162da2447a1f2704aa767a748e60f68f8083a5123ea024ad2d0f7f9fc3fcfa4482265b7fa247d748959848905b22e663fbfc8f0c2814aa352eb5041df2d349c8d08315ce6247297c874cadfe7f4a834d3a8303fc3e0a818d340cd63b90283811b1f399a63f88f904de83c15038d887c0c4bce681a1e8fc14f95da550e0399966a05b277c82bc6c11b471ace63fc26329d2447d3a40ca57258d61ac20b15959f70307f8be8f1b45ce61059592c813fc16aff25a131b3fa551e07dc64ca7498c73274d30967d9324890a3284ce631941509468fe8f08f818bb7d9d289a0a8391302d7ca0b2b4ec1faecfe20f050ff5d8b69491e74c251a06f1fc9623f3582a072b048df2829965241dfebb69a552eb103f4b67b8180ae553dc9c87398829940f74f40d2b41e52fd4583199c083399752afd4c8256572920440dd222a7341c814252a4893280bf52e10701042606459960a80c6422cca8388f92e324492a06f93c95f222c1a5126f1cc5f809c49708c97507458f610337c660a1cc9722d092448140d014abf53ab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Offset 85 0x40c01810 0x783c0ea201 :=
  check 9 7 19 0x714ba1e5ca0623e9740e4e8387b0653d85cc3d264499c1729305f5c9427b226064b9171904ae4a80cd4938781eccb251271981824cce6f9394e4b90712637a322ec841d656329063da32448bb355c9c42152602da1572508bc4f3da9644892c3d194051639803dc6482932f9173f09327ab922c899c895a4c7b22e4b0f81add3b051054b874a027509aae52e4592a8189722d3b05204e2264414e60993b93e067b0e29793ad413590a5e3e89812a552de3e7344e4e1324acad13022e564b3882525120d656e4ba7444d2b1ac7b38821656675b94eb98784663e97ccc11793cf60a9d80806737c153a7b037a066a49c22c7b9a8de49a7413b6f9aae60a8ea12809c45381264b3ac144bac53a12e8121c7b27475445731981b748fa0e22f3595a2212f2506f4592e752640df33959ce521cc256738fa1e9740a0608781a1e4bc448b90e815c84ae3e9912622e87cd4b724cea88825622651cd1724d3329094c3c731dd2797a7a1cc8fa5d2a43a3274a05030444ca9740a0ab96e8101a28d4eb1d2642dd160de4ca2c95c9e1e83849a6481819ac2574b9a9264ac25e56dd408329ec6f1f4712842126592a0e75244817ca5449e1e1078fa2d2e05b9ccf72721e8b11fa2972388e6979590f09187a3b252e51981c153afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Offset 85 0x8040c01800 0x783c0ea211 :=
  check 8 7 15 0x949374a48f51871129969326512b5d9a6819cc8f53847cb43681be4efb44cbb34e12a2cf562133290932fbfc398097a59ddff338f894c7cff8391ea309d9771747e4a7f84f4fa48ca5453fe56a77ea540ba7b5b909069a4e8ab128ca14a8839095b9628f29c094cae06b736a841a6a722a0e093939225542562959281752a6541c930699b6767da9cb780840cfaa711741c733e94ea30fa84a064890220b1f45d4683a549e9035190e1469522c652e8eaa17ea740ead32de2a4093a20e9d0654e88b478fe8fa8c797e817683829b411e658297620a6545890a3cee7f105459fe4ea065dade0203fc967a96c9c47b4d11028c8f3d3f890b4d1f053fc265fe40a4a23eff28d3d23a0a2ebf52a22c08b69c4e3a13736c9e0a4a8957ea3c1a7134863a22a957ebfd42a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Offset 85 0x100042c01800 0xf83c0ea211 :=
  check 9 8 20 0x11e892045c851e271b7f844c144456a44a051ea322222f1b4491e0f6ff43d2a0a388994971bd2143cff4752b40a9c256ff539765c844cee44a2e95c15013aa8408127cfd4e0b540922a32547325d1eb103bac64a0771ca8c126479552ab182a3a809c44e8815c976588415f71b035ae64a7da049d5190511b3ed02a32549d1bc1cd2a409f6b11a47b0ea08974a2281255464c8889ac991f53b254fb5892544440962889f6a31cc975aa1e6303bac5d208dac4ca50cd46f82a027147c9c0819aa0ab91160af1b1ac8b3b92e49bfc1c5160c68b46c6b14502439264ea3d4610abb1ed1b08f3e93a7fa8d213a54e1fe479f446d1e14e4994647d943fc8f51927153ea05631908ea0ab950897099a2cce4abfc0ab359b81033d35a362f41d2a8f21d4611b9ac6423d464bc546d414124e64b89acc6221b60a9558a3420ab95086b081264ba2850e46c6c4669e9d22282ae40eb1546e62ff0953a8714691640a3d464d446e4a95c144adfe3fe0a2631b4ca540e98ba37254ae6a7da324ca054efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Offset 85 0x120040c01800 0xf83e0ea211 :=
  check 8 8 14 0x40452d013ea8cb905cba66a439761fea34585cba4bb36a843282ea1d725b942094c956ea18282b8d609675479fea34585187fa8e327d40a742028cd351e9288ca8c11ea3459027d29d054e822cae7d29c519d28f8d898d2d0520a29e32e97f845dd28f1fe26b638b846ba519829dc51a0572a50bb0ff5dc15292654227b1b257052743ecca95a041ce367fa654e2225d12e812349929d292743a91a4cbfc41e520e335469028f5185ca4d1b1dc27a3c1951ea341c22f4d4781ae1f2b7f88ba8cd316cbb25d3b5cd3c26a573b94e07d95c6d15445fe11780cf5493a50746d315c9754a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Offset 85 0x100040c01800 0x2f83e0ea211 :=
  check 9 8 22 0x1ff4d3e8b72342dd1eb980902050a34be8b2549328c255a651a325b8699f5167da3c458176a32c49e7d5ba6a5392a698458c51f1b14d121a6902a09a67d29e3298bfe2aa50369ec1ccda9326ebb2e48750962518771fe11a770234cf399b9b51ee909336847a4c465768b1dd1346847cdd21089bfc8f3d9dd6ea10b74792e4991ab9528a716e8900739e9451e469ec0be67486569329c895ba844656e5188cadd121c5428b2e53a0f62373d5397439ac48f28c10f36a1325588ba712e4a5024ce6b12951e11f3d275464b9772709908fa0a94b14a4939e91b23c8d91e529d2a7369fe10e49c941ed264b91e35ae4a74eb4c95836ac4a329499444899e8212b1284db354a4a3749728d4ac144f5425892e4097246c44a3c8b368a305d51ae48ba85018e85d0425623ac960a9d475013883884163a714bcfd0f02e64b213692a409623ea3a0f66d4e87dc84e94144ca54773983a94b4d23a81274955181f7094167a32a236f4ac999cc475024aa8cc64b86f1054eac475204e28f9382e6029d14a08393d3ab9224da319028f1029728c8b047a5cee4081cd1eb125d0703a69a4b3ea13294453146d2a7fc5428d127492a13252a3cb92748b28cd7054681ee029d284950fa20a952053a4c9ac1fe4e912573d850ca49d83a2c28482a94ff276364088909936a841d2b936a9421e029d3d83ccdd0f4592a075459bc80a64121929b5d2a52051535a3da621e7fa2c7fa8c9d1054e8e951a240577fa14f6a101f53a7b36895bfc9d528c6589024c850c6c1b5427b2049d698e680a6620a890404ae7d90a0a15390c951574a9440505929129d45a3d6eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Offset 74 0x20000020600c00001 0x87c1e075108800 :=
  check 9 7 20 0x1a7152d411edd8d97611ea308da94b13f858a942354aa31ccdd47c9e2afb0fe0fe8d2851e133459f7115a82ed4f11235ba5c93b010b79ce36879160e6a71dd7689887a7428e5ae9494dd029ce71b9aac4e21428f0479f677274aea343cbb93846d728704e9eebea749d1124c0b99d95ccaa320ce907b3284e99546750b539873202b528cbb20e2249a640578dd05ba4e90e9ea127491b08f48b75258883768b4349ac425a5751816a6a58cf4e98d819482bb28c611e57247a94fe4bca303fbed76519cc1d2b1294fe222fb5d91295a1e51a0f1b07d9fd6241d465094a8f06552a0e3c96ab94682667aa72c414b255d839c94e95396a51a0f1b07b0a329eb3012e962256b149a740be873da56839061fd468d9760412e9fd4a46ae5a7050bb08b5da3475047a357293265422672f08169c7c933ec4c8405a65d46cfb1ccca1d31b3ecee7f074a033524cea0e26546a228f5189a9ece90329ee7a80c44930398fe3d91e5621cca3ca04374c6498f60dd8dc44d32049339846eb25d20576995381fd465dd143a5465385d8fefb256e943d072ec6c235463fa3c0f6933f8329fc6124c8f51827a8c610192ea0a7f5dae54afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Offset 74 0x20600c00001 0x20087c1e075108800 :=
  check 9 11 19 0x29e360858d9fc9711b3f92eb17fa0e12edd2e44bbed075a94b1112969847c9df7152521d31f3fc444da2226d5d91f1b04ed86be3188f888da499ba7fc3cfe14abb3fc0fea72ecda1d26e9b5fe52a5f1b00f6973fa74ddafa2205dc44fe2f274da96c3e6a0992aac4a1142b94dc13732a94b59e9731102e69697afa8649ba51a0f67f1320939ed0562749725094a8f074a3cb918c771cec29721e2371124c9ba36a53faee4e2941754ab9052a3e7a9941c1ac83a4c7f3a92e20e935896a4594e9d053a76368aca42e6ba0e69724d625aba5a7050934681d60a4ca4c415167720a975d823cfe1ed774d0bb25dfe09787d3d1e45902750fe25b1f459269908f2e67a23e8ad85d292c154a4e8414f6415ff110919aa040bb1b3fe9a4460aa52527fa3634c3765e0f6378f91e3fc6ce607f2ec7ca53fc81445769953bf40faff698fe2c499444133275192e0fb1549409996c268658c44ff3fbece94056a204204e65a8a698d2988a2afb405ba24b1b058a4c374eea37da1e5d92f2703ba8ca7399fe4e88f25cea0933bb750941d627105dd0e3e162dd7d9fe5ca020975194e5d4485aae49d374564da4994b434b499959fc83959424a58d93a05aa74bb5941cff8088fa0f2d07f95a0ea52d43d839cad263f8d641a369d5cb4e0b21 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Offset 74 0x20600c00000 0x87c1e075108801 :=
  check 8 8 17 0x47c6d46a511b6e844a8ca72962a8cbed090874891e23d464c834d4f193753a1ec8c972a30b95191ee92754afd11b479072254611305044c153a40a8ca16e976069a27453ac740f2b7749428cbfc13b3eadd352862a4b9770111980c154a0da6ea244a4ea34902509c40a380c4d1b4ad1e449fd07013c9675478ff405461fee911d3ec0505529323fc80a649d41512b7052ba60e10f47c151d454a11ce0226441e3a82c05317fb4d6a09ac151a4f0fe0758087b50a32698fa4093d3aa31121129d27aa19aa224c844cd5112849980a0e1113ec0505285a646ad434e2a226a30a332a34bb4660206551a3c4d636e903fba5013293a8d464d382817636e911b5184be971b74a32309767d4049d26687a3630a3ca17ea962e8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Offset 81 0x40c014009 0x783c0ea8010 :=
  check 8 6 16 0x1ff2912788be43ed1a89023b4950a34a22548d023a5d8d93cca8b3ec673fc9b839f2fd046c9df608d508fb4944c958a83aae4227153e889a2ce926cfb3a91a4abfd12038a2cfb40a1a5ccfe0e1427d14286a54717cbb474844606653a4ff86972468434ed289f674a02754443b542812548d8a88d081c550d8d9cc9b11b749fe899424aa02819028b8382e61a808e22e50d769d40e3014463a0fb7fae5134561a2e50d48471445da8123a1cc677da3512b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Offset 81 0x40c014201 0x783c0ea8018 :=
  check 8 8 16 0x44c3763f014151b027a756f071133883b663135ba0e4dbfc212799480e689416224d1feed274d2222ed375014951b41d021ff2d4ca541fe3623c9d80a0e08d9ecff1113246c050902e4ba7b264fe8fa0f054cd2a13d4aa4b151274484264e5d2362a83c0503170fe0633d8eb271fd121fd32479fe223053fd234056e09980d2d070ef1b3fd154592101f7119aa24c60f6474d9a47f02ba6c633d8ee3fa640e689888c23f91e8d4a87f08b46c54dd1bab7091c7603274453f41d1b24e31a7e13f31d25252e4d62b9012e44e62a89094c264a7b3fbed030d0194fe74c364e4d83fa6c1027d1951646a1a50936b78a88ed7c0759293d16b78383ecd305444444c68b93a388ea8106b4c83fc35023a9d32726a8e89d9fd2a8d11649d323a91a9b0319fc7745936b74492726a277358d88b88a0e8126c111409ac9b93a65bb03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Offset 81 0x40c014001 0x783c0ea8218 :=
  check 9 9 18 0x93023e4a5d7c91a237173e4ff3da5446841d26fb46d2a23445c1e067cbf47fa263fd2a22a93c94b73f5f2ed08d93e3a09b929f60e24b277c91241c49e4a86be48976833cbd0746c0b71348e4a838e64dbe421b358d9f24c8910e2838fa93be499435099290b036e88510542c6d014ec216370d44ced20a07d5bc96268b9fe839367ebe42666b2891a20281092c4e968d9fb0d09941e26f927882c850add2242061a5b9262640675bd24ff05205120917e890c14e325285017c8ff0718ca34f92647c883be51992a364ca041f2514148e936ec0d161037e9db290692064a113389423ac95da1073ac95fa82be40e269398fe891da1c4389fc8f1949b15cea0ea731fc9b40b752a9d03da04204ea8923e4e048d2637053fc425da7fa04636e9fa03ad6cd68d80e70d485192a9d446e1a8cc750744502dd81a2e4e8ed0fb8887d98e0a3f92776a244465a1272e9550946d07829277682860b177e9ed2ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Offset 81 0x100040c014200 0x783c0ea8011 :=
  check 8 7 15 0x1169b2a5110116a138c6cb39a91a08aac52a46c6c0bd8d90d118aa1a8b54821ccb112221232c95cfe45c6cff4da1410307afa4e27a6421a8b46843917355080e68d8da1c99044af48d9aa1a4ca2d522230720e93c6cff0839ad0e37a2c2981964a82af53d8d9ba869fd014dba41fc08b8aba4c6a1038af5129d4466a264284e68903fc6d2a4cb764e8380e2759aaf4092a23579590cc63f8de4ca2d368f04e93e568d8224e71b0b125a748f264fe2d8406670708ed6c8699a2531094cce0e47505265129d08ed6c863f88e9d48d3b8e23e84cceb1d44512a9458989626306d47a2d36b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Offset 81 0x100040c014000 0x783c0ea8211 :=
  check 9 9 20 0xee2a932641229b24cdaa122c892e40da599363b04597e2a59c147fa64b9508233338891b509225d1c4b91a474a655205ca3cda4984d68a733fc41ce29346d16a12361725f1f465404fe0404e64d8aa0f4d02c924be7f45aa51afd043c4552839365987f22d324788da148b08ac6cdab1444b32e60a09147966498469330723d1b45a84838264da9b8d8e65984ca2333234f945aa5fa95026e46858d96647854a148d2e48f2542e51a54936b183819d365716226512919fc0b1329b507959074d91e89a020b13296d665ca4d6e03ece6551c5f2468934c9b48b214b92cc0713f92c734851b95a762d912058ce64a869f48f234894d890be411e4b3fa24992448d45811337378ea42922672268b04fcae9b2da4c7359ade0a086a6d6e9108d4d926a1080aa532093509d499036c952250952b72e65204d9d4da45a85414063b07282094c147525cac45894c765693c953d50a2e54be40cf3f35a6611651028693255ba6a80a1a754d85f27b2b4353349c9949a2eb37ea744340cf05265fab34e82270525c6c9b2562366d1d53646ba446d363591e318ee3aa6445c3fa6c1053e8d48d3699c5d23dd211a445669b1fd324aa4424d324d81fe0b1b479669d58b7447823e325d83a7e9181fcd699255074641329d7c9ba02b92cfedd8d84353a67839d28f014d1e7f9f475086c1d1e9d3a4ce2badd3e44aa6420a6d3889fc348f46dbae93fa6d6207183883a54129379c46a9d7e9d28b04fcd73b83813b0735c8cfd12c6f3393205621e0e7e932379ad169b59841dfa86a2b1b17c890fd2dbec119436625f7e9120fd9897d1b749f21d280bf5154348183a2c077154288095e0e1c5017e8485199a9c50d74a6d52bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Offset 69 0x40c014000001 0x10783c0ea8011000 :=
  check 9 8 17 0x5bc863e97c142dcb526cd611940c7d291acb78ac1c3f5425a818cfe86aa4b55b83b5fa431ad1f0a98fa04242b54c81d5329554c34142857e82067a6b1c56e0a18ea1a1b54a749b24e0f2b045ce6fd4a85e8749b56e995a805e9c483a9bb60e05ecbd293b60e8bd4dfab3234376027691307183bb440532fd59add3a2d45260e7f91aed26410a9918c9d0874a49376ace0e10746a4e2e7fbf54208144add113a474af48d255172745e84b57b1d23a485da4eadd1144931057e03355aade2aff222106b716eff4a4678a93a09d5bc7d66fd2221d5fe117a2c462a948405157fcb57a4e8990b795ca4ff1014e9febd7e894d2495050c55d238a2243a52810a17ea2aff0389d6328991a9d76c1d533320e21b0737499224854f60a7f84356e851fc23e7382a74e90bd7fa0a0e93aa262a1114396d0a9b5a88abfc137218fc15190e220e71828614c93a085829762efd5085065a8eaf44a6223a93290907748215064760e8c8e2e95e93aff0ca2650a21c994aa1a03097e623e9064896e8d444952f62a095949d416e7347c9594a34215d29909b20c7174af50d83bf5531b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Offset 69 0x40c014000000 0x10783c0ea8011001 :=
  check 9 8 19 0x28493748b37e9f247d2c4e9264aa221629d13ab7445f20f6a109549a74a97e9db2b142126953e4bd0da5ea7450bf51efb20c2dd0221447ad5271ecfd1fa41d1e1fb3341a7423e0a1ff074e9d208974a4a4adfe83d6c2167e7f8c295a6e8a95d6a9b5e811a537ecfc08d83ba57a018cfd1b332746d2f5fa833ec918243535eba5157f93a21a9d24483454857e9f69b54843a148f07eae50a8390212a854382c4e30711abd47a743f4999628f2048d4aa84b71157f89d10d288be8d2f46d25412a6d41c768ba1dfa7daa4e71b0dd7e844e027d9026ea643ee569b5a89b3ec848bd0e29d26c957c9ba8f25611edd7c9db112564157a409bae958895a6d5212b4c9dc9d1056e810d8292cdb2b48d3af903aa7496a95b80be9926d6a0da870ee8ba3c9926c6f58a5422a57958854e80e2956e8db353a5624caf4b70bd5c82e56e8690e083749728d2649b434db310915e82c8cb3146a224ac5552fd20a09936a547758843532811320f705444894545f1ce564389905f58a1489455272762e3ba556a7e83ac542e4954450e26d330d0954ca52468e64e972fd54bee367f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Offset 85 0x40d01200 0x783c0eac01 :=
  check 9 8 17 0x232b14150643aec95274494919da870f6955a95252a6c05d819ed2e2069b5a849cd25cc4c04eae4a34182a628a92303528890e3053fc21ab544a7495121768958181129b4e9449182a96368f1120bb2e9fc0da7d47a949d7c87fad423e821253fa56424893aa52c60a09b91ad60299037c0d3a1768705d86a02438de8b275522ec8dbfd232548702a8de7206b82a03390d7035a9221dd526f4d82075b23974406b697081a2d2a2466b25536b52ec8d89d2e513244bb22e0a7ca94f646c21f2398a729fc350904acce2a26e1aff038c953a2470f86be43fd4a4e972236875892f0542821d6a950894e89892b2d7fbe43fd6a1126752963050834e82ed16b52a5ff014c84f11346e0a819ed2b105434e24484acd66f51c874d884a54849034d8d63dc04894c902b504adf3214c49192a3202ec551642a249510a819e9215ca951f0711920640d1e41c1d3f04d64a953da5c854e881035d4d224c8c240a54428184f24acc4814b93a82ae54afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Offset 85 0x100040d01020 0x783c0eae01 :=
  check 9 7 18 0xe9102a50814aa6410d5497e7e0d695274a140421f234e9ed134260e8881bd6295162a11fdd20f6951dc6b4147f22532870e92f8de0a194ba5112250d274f60a13b8142858e94b3d4a4952fcfc6f088ca64a86a3a89c3d1783a2c2a70d83a2212b1b7f80b14ac8cd707444ff37858994ff43432865588ea909ff1b05892e7e7f9dc4ca548b274fe9b11283a024680ee7b2ec74ff06d3da048b3a542111369ec891253a64250857458ee7f9d4080c3e226b36a353626f11223072747b10784907809ff1d2240a31144a4a4ac14814c8484eaa12e5051119ba9a908758aa0ae9042a862a81082c45125081fcbb3b44d35415117493a8b52a3c3a54a10538a2c812c53a3a454916a5274991fe1f53a52c151207fc4d0b15404e950874d1c2760a898f240c6ca520e1018e8b4733a5420ff279b54a7b20a1d307224275127f4c83a512572046f52a2d1eb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Offset 85 0x40d01020 0x10783c0eae01 :=
  check 9 7 18 0x1fd471504460b1b42810a4374c7cf63391e06e6f48e0e7f82ed1a3f9c562040647114d91e3a96e7d038bb4ea888f63e8ff5896e5ca147f81667e5741e0a76a2546112b71122227f23e0252dfe83a8cb140c3450826e3e9d829d28988ea0b158084a62a8897639ba50583828d368925e83a8441e67011159ca0f137f8147254ec14204fe2fa1e3993b018b83d912b724b07404082818a8405031544a0ea320a20b1183a027f85d9d469455129b86a2c3fd3203fa8c993dc164a7685d821d368528e1a95bb409958a433f3684d9c4993d8a326513058d82c6b30d23ca108fa6d1b012560ed589b47b4061a3997247933057482c643292642ee428b891ca61ae94040712c4d65dcaed69090d7fa2f0583a5422c46ae65a08758c461a8d822d6e434b974cd40df2183c741128b26e3f11809da11d50c1d11224952640ed8d9dd2a9b13545a628684595d365c8a5116892856e0ed448fa889425cc6c2ba2c4aa029b3ba8dfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Offset 82 0x206808001 0x3c1e0757108 :=
  check 9 9 22 0x20b2110547c44fd1072dc8f25cfd8aa8449826e2a7f17c6f4463682850c551b245214450547ba405b98ced17185117eae40f353188998889d58844d1f2541cfd50be42e435a9c832edfa2be1139dadc9b23e362427583a2e8881fd363e9125091e90cec8dc5d111d5d3150b93c91b4add24ebf60676888c540bb5b936998e9da7ea85f28112b8aa264c825e3e9d41e0a052e9a899ea6222a89285da8ca2251265057f8146817e8fe7d224a13a5378b84151f211118aa0a83a2531044e0e998e9da7ea85f22429d0416423b2c90a958f22ea4a9bc6417d02e907fa14fa74a6c1fdd23fd6e3da0e44e0a4ea240e928c54fd409fea104cba6764da0a8789dc84e94949d41626958445d24ea0a653f829a51414ba36c549d474fd35a3e068b11b818508a17ca0f253fd1b47841ceaff51847cbc5096246e2e3aa9a90c0dd2236a311ef943ce976835a3cff46c0898fa64fe2371f7f83b64a83d3d1e04baecf7075cc84e914606b95d351e7fa44b182822cbe7b1168f28c1fe2e458409fd322e546472061ff038aa5610348a3c9987a3e8bd3c58d1e11e6123e99989d228c92a368f3fd225c84b9ec9320c8b50975fa950a3a682ed724da3721749f20ea8145c03a9f5d3454092a8dc0c88be41be9a022cba51a6a24204b13a9f4838ca624abfe2a04da8c8b909624283aa8d124abfddaa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Offset 82 0x206808000 0x3c1e0757109 :=
  check 9 10 21 0x5152e48a365b9764289714ee91f4b981ac453840a9dd23c90e5196e29c53a8cbb21df20a340a9cbb22d1a08781c44519421766321d2e838a10fea324c87147074462e8141449976111429c4912850145c1c4a61c52e8153a3572fd10794827f03098c8e5af938c1c80ba51b2155223e971269b1ac04b93e07293fe7e17cff25e468fa2e97aed1b10e0d72345e0e979fe8503ba366a378bb4ba529188bcb53f0d329039a5e2a4393696cbe0ee958846d1283c841fe773aa450107fa6d2e0b949c1c6d40d0925cff02373524e7e6da892f0d3e50a1fc83bfd32b182823df28a9cca325c9321c8d0970a738a365212e71409fe4c80e3292fc3d2545df2bb01fe2ea321d0282ae5fa950bb073539264bbf4ff4a814e9587bf4a32268791e94addf21368d414971468508d98e128110586846e0a4da470d74a542467f869fe244935b839c9429c31add1132c341febb5ba850a4abe56226c4d87750a1a3888dc4c7126d124a8774ba8c20c8d24c8b8a8a326689a2d12b710d8a850c4c28c350a3a92af93a552ed107589520818e9f5072e4895b8102a39ccd5258082050b1b08f8dae4a92c43888d5c826e1f234fd630723a1267d58a26b781858a8c38895cb56251c1c4962658a9a5190244addf20f992c0c44a641fd32b11624950786a42448b79f4a70a79fc348981add0103fa4ca23d93d47828d230d4647d26521405128b089be51e5191f24c0df0725e4248a3c3da8c855c88da1562958284ae1f0d4651311e51a54b10a35882270544a2d6eff089c95464344a64b132a4ff2256ef97689292a869c48689b81a5c12b25a54e25090251be41f4f6838415226d204a781811f0792a44811073da85f2b7025e6a8d36ae5fa9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Offset 85 0xc0c01300 0x783c1eac01 :=
  check 9 8 20 0x20a7fcad2a7f22c30812b21405ff35448299f489264fe970ed83a0a3740ae873fc0c44c15078da02207211c4067a79c52f2664681c050786820e4b8dc8490c344ba55017fa6c82a0e7f88398d2e26b0341509031974ca3ba0a9741d2a2540de7d6e92f051db0707d8686d015cea67188da82b749725499204ff030ce11928c8d073883f8cd064a9034bbfd36b1019646ff23646e1a7ea43074050647c408ff5a90a0ff9997c7741c1c5a90d81a362060e214b511d9a90a6717d2f41dfe8945846637033f50705ac05122432383c34378a8904b1096c75126f2048b0962c4da30912459fce21167f19d0680bfd36a908b8192740e0201bd06287373f8ee4dc15073f6825111f83c863608b549374508926c7f8c84a9fc9b46e43031160ff03338f683c040fe2fb1bf50211b8ea242a6428089ec750144a2c97254fd0474cf33265523f9fa1528cc84818da0c08c99c7f41c863695a064aa029b415fea502266753809fa26c2a482449370191842a6c30c14294defd8d92d1531d424fd04ca565a0b63726c9797c8c53042aa4a23f92a7e8f224a3241c6dfe07b8ccfc5467f0d4a49b46c0da618d8146366d2a519409fc3f636948f282a428cbfe06a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Offset 75 0x30300480001 0x1e0f07ab40400 :=
  check 8 7 17 0x29c23a53189fc10d032994ea92349f8ee44a0606142a9c892c51a7ec24b310799a0608d819fe4a865629083fce67d549fa528f21075a9632d40c549fa40cfe428ef3f0b95296a8690358d342f85aaa5fe83c8479040bf4beb325cac10132ae48f3f89523d6a07f81a032344cfd18d4e7b0812d889a428fa2480a356a41d66133839fa8140c8922681c341218f9d4a52d4ba06533cd4b544a0641932ff54a2c1ed2a3fdba54a4a59829d032f02ceb72f29c7f47e1b0102dcfd4e3f8ee8f8ceff41e4614e6f0a633bfd070a3a125ad7c7f93a3e069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Offset 69 0xc0c012000001 0x783c1ead010040 :=
  check 8 8 14 0x41d1aff01baff2ba151f1bc7f8d84c9fc6f086b7501449328f41e069b0be3781c61a55424797e8206565f4c8674dacc07f9fe367ea3ca2808485033907f8da66ff4150123647a0240bf49e1e4810475baff416369b020dff3123c8240bf50a0d68f2044792afd0de15c671bc90c6d2b47a6c415124d91e26c2656a8f3fe421948ca24fd26d02809fe06a50339966619c378ff033b433886a3a514650a4088e99d1b214419a86746d135abfd1201fe368981cd4ed037a0e36fd1213e9360b53ecce5e26681a248326d013386523e3fc64b547636ff5281c506fd4850304ae3e5f9fc34040cfe42831945b21c7127c6c3f66611f4dbf5214748d2d63680bfe0ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Offset 69 0xc0c012000000 0x783c1ead010041 :=
  check 9 7 16 0xb1132b320ca90fd05723dba41a6cb92054a58852a3c44852a3e0a83a7e1519cc1509485fe9b5a9070de0ea4851d449323e9627120dfe9b548a70a754bf50d374588368ec633754eff414e71b0ba07780d454a5880f70d95c7d3609558a6c2151e4492aa7025cfd362a2dd4fd4e22e8f26c991e48513d4a13735076a6cfa23d2a4cb75630509b29e6208c937439fa9cf60a94d9454afd01073d90a94565844d5052e92a634654e04c8f69642d44105589b4953885a9c5ba42cac4a9020719c96ab1254c2075918cd52429dd36ff8d9fc1637e99d4a4c86f21a1852a52bf5191c5661ba8f4d88d96c2368f2ac641726b23ca6414dd435192da3445d1b2988d8cbf49b538163354aa1d272940dd2ec9d3252a3c7fa6d6a46c086a16a26f21d3f2da9c33848e1a369fa717fa6d5216a990b6a91ec8288da55625c80da6b28d44b51ff1b19d4a8f0856e9320a55cd44172a52888dce523469b4872a47fa667a265128ca9c2d61a40932479fe1b481528810a616a6d3767f1b19d011ed0e09953b74a51ed2a4949900cb2538cfd238da126d25426a91c6e4a0ae758c92a0ff3a92d274d49586902dd58a6cff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Offset 85 0x20040c01200 0x78bc1eac01 :=
  check 9 9 19 0x14e9d2448b23c166714e84e92e85234815383fa5d4ab906580886a028b10186a8a48a5ca504bc1e0248a75665d9520654294a54cc425e1b0153839a741ed1e91204a91099883dd2d0f4ce02975c81325f1dc6f295664da2c80884cc5152948153aecb935837acc071a999566236fb53c640f6978f91e0b3429c4612054e35ae4f32f09b538204ca9b2348f24497276321029b2748d2448f09b408814c81be62615393a6508c97d4e0df3b599063d91a7186825ceab30a72cca6166674d8ee4c8ca3dc341d5529d23e0229c09aa5e4a5d23e029d2a41dd222354e5992e4ea15728711b538476068d92cfb2453a4c89d20610337a74a759a0e718c8b3081cfcf68382ccd6878e2479ed0748a7497295730501fd1e839ec83832a5d0745cf7012153a1fcbb424fb0fe819772b2744281e50b2b194e613117cac653f865234815d9ec0853cc3d0940e620d29d38be4379024d81e65241136813d818cd2412051e975385da441e6928102371f7fa2c7f9890299404b9101458fe20e8325d2240a3d4a1f30d0a7399e5090819ec9693a0e079959cd0740906809365ca74184194be991ee62043984ca5f083c3e3e6f38a028b2444593a3ca5d6695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Offset 85 0x400040c01200 0x278bc1eac01 :=
  check 9 8 16 0x1629d9c90a5999c25562bb12280833a3c87202819169d0894388f4aa0a975a82751e5c9068799c10e9941aec082a14975f959f65da5d628d27e40df6458f65d843e367da3c9711f3d84349f0343d1e2c52eb922c080cf67638c0cf6037d4ddb2f21f13485054592eb34e89105cc0cf6b30486365d91cf67fa2c43e363d9f63582425734b74236696ec0d152148145a3c9752c6409fc14ae0ed3fe728a95d631b338037c95629d2451e6743e06294255fe43a768540c1863e6f033a94d68f4581028f3feb64304aad61e2470f42c7d2e3b52346ca5042bb50f0f20410d95ac50522d013392a91bfd769b0bb5891206f41a2c26c8b37a1c5dac4ea10e0c2b14d8874593b0d3b68a0be350448fd0e9b5a97219c21f035ca1c242511197f93a32c4d123e8ed43487389028b26d0a4b82268b26d4a5ac0421d064d83fd364bac4ca24283428875ac3532a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Offset 76 0x8180240001 0x84f1783d580200 :=
  check 9 8 18 0x254dd46c7d3110f21ea995a270d1274a85aa5dba4d8b502c56a549264e53a5c16b2154a4e4baee1afb12738858cad215448b44dfe047cf5126ea6d4b0501ba8f1ed6a5493b27399361533345845aa41128d7d91654ad5052952e053aa4bf371525a9367da0a4bbfc2d5529392f0d5dc0412e47bed032e839a3d6a1cc9759880c3cfb0374ba735a877599772722ce2058be5ba5da124a9238093a81cf43764e122bb27aa582811ea52eebf2748df32b22c22727359dcfe22c436030f42423d4a4096a16aa5204ff033ec0ca8180a0a7ca1abb4dc941951a1baa71f4892d4953f8206a33b4795229cbb13693cbc0e6b5939368f7d8a711d449fc4a9128f13604993cbc9586becff13612aff3f8255fe7f12a9b5ab7612176893744f51208f26cfeb16ebfc1852125422e6e90a24911dcfe04a9fe6e8791e5ad044ac85364ea960b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Offset 76 0x8180240000 0x84f1783d580201 :=
  check 9 9 18 0x2541953aa7374892d40dd43c361e8f8fe9b053d6d0e45854a1c892540f70d469124a94a6e8e6a708143a6c1bb0d4d93a54a2a8c87d4a84ac546d58cfcff0301ed2a43cfd154d93a5c9ba0953f91a4d9ec20c73348de1065d3fa248cc5443d364a91a30b754e22c8902ed4e6e8fd129b2454b050548bca74389d2a415a6c21aa939a323d936a797bec044c4d52774588a912a90a944a95064a9ba02ed066ea2483051fd365c854c0d190a944aec22576830a94492a7326c20d122e5624a9fd4eff1ba1f673033c0e5651df687a5d62212815391607981a9c12a4139816c9df29d3748b38858c142c89114af995a860b1ad8e305035ac53af989c9c8b013a97b4cae0a80c3c0b95892d2e065358f2811754e0b92d45e329ec35be53a4582e4d682d44196028c9229d2321014e9a4ca8b254b552c0cfe12721ac458c3c8b14a14a9d05752a2d0919cd6086cd4ce849d47ca74813ed151f56243c0d3610d82a248aa2cdd40c7f12b7da064d882ae443a6c415727124519235129d02d4fe7d4d84167a3b9fe7f2441dd034883fc7f033fa6dbab10c61ba85044c35f67fa0a7118ce610a8a8f2512c42e844c84636ea1e8ac141ecf24a9622ea3303087974963c92aff3fa9c2063219d725a9224a815d16894d9192424abfc22c8c9729d11944c84a2117374896b053fa96368f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Offset 85 0x40c01090 0x783c1eae01 :=
  check 8 8 18 0x1424ac14de7b95c7d2314e0a99599c7321e0e0539cc4accea52449342812142a9cb73b2c641c1425d25a9c6b39cad3b050673d94e41c3d87b4894249c15132c53a54bb56e26a5b21c0f69d3583da541bcf69d2a416e809747b4ea9cb73b079274434ba35cbc4e90b054984a60a9d2441031742922a72a4e72b7ec3c16e931dc7b03da84871ad0a0851ee0a934e99c5093a4a85ba941195ba460a3c94a83a74b520a953d8215faa14393e7e41495c1c04ecf4ba7b049a867b2b4ee0a08739a14672a50210549a149d52bf48284996c19d267b4ed3a52ade1f03009d8c975da829c40ceed2e8216767182bf440d0518a127eba5112d854ba4174f23e90a18c8fa147d3b49540bf65697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Offset 84 0x81802101 0xf0783d5c22 :=
  check 8 8 17 0x12104865aa32ea2e88c048d895a5c932351b7fa02e90877d83bc6c08707438fe4a91252bed4607744a960210743a5425e0283a34757488703bbfc639eaaaa325c242972ea2281c063ab50499d4e280820e872ec448d4a91b0819091174a5c852ec950893f80b73b4ba0475279131299fbed030893aaedfe74a8d6b0d0971b4bb2748109da5cce0da4bcd5d26541d1a28421d02142e921d1a349b450c1c9d429461428d28d2a0bb8ba4c11a514063a8ba36e925422e7f32840cecfb4b9264296ea32754afd049dc4978e83fa24a53a56e09774c751311944c6d1f2550d5180fe715aa5ca52541fcff31a24a77d91d43c954640875aa8e525ba331b08ca8e5afb0b5518255d251cce2287a3a8caec1fee95d816b2d748ed2e5bcac16a878d92a51a230d83825d228d12983a1e88a5411d74945024aa95faed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Offset 74 0x20600840001 0x3c1e0f5708c00 :=
  check 8 8 16 0x5f1b42627350a3c83058a0cbe3daec2edd2206bb3ee12972241ff090752d90276a24ee10d409db094ba8c43d264050540d462951e0769b4e68f02ee3e8940d1b23ceea32c41ecbb4ae3e979f63791e9731c9c05d975270552820b1b86ac4b5428b509d82890cad033d9f69720c16a7b4b9063c9f7110b53d94b1b4788298509096cae1a4b60ab101e4af112c60aa574832c1481434ed086a05053b67a971dc2d50276a240ca792251b1860aa5519fc3681772b87a12818c60e21311479097482ee0e1e6030552831a5c4154a06386cb52e8f2ed6250a34095a074982975221767b2361ed768191f4bd250901f52e9d1c9265dbb43b5764ba048d509050855083f98d0234a227b08186a5ced51811a8f2e9fc971e4a305d95e5625d423094705040e225d3f91f0ca7f13c8f51c5d4afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Offset 74 0x80020600840000 0x3c1e0f5708c01 :=
  check 9 9 20 0x16e7516e8d2c5070ca40443a44792ec854692e13d9aa353a50bf40914e9428ecd50941d1a1fb1721c910e948a34518883f9254b9427fba562dd0318fe754790e468e90e946c249d41d2eb5011ee93fad64a8887f087a9d1a4b91f01184a108f809425d92ee9445faa51265d8234f7052ec4ba8dfa86962082aecfee923c11b057491e9711d4683fcf6e946c10e368f8296217d76a10bb9f823e4a713fc7f41cea1257ecfd134d52711b478fe7f9d60a11f1b16cff52c7f07d3f90e3aaed62a36e8479d40713dba67e478fe082974a30946a5c1c4f66e9123481d50a50cfd1b2248f938f2a35a90124ae90a38ebf4b703fa3c859284851e50926dd74a0e5b9d40b142946bb1acfe0ff1b234a31ed1e2fc5c09fcf5ff2b0fd5dc643fc6d17b1a3a89a4a1d27f3f4b71848d12e3a51ab12d87f90c154a7701ecfe4bcfd4e0fea70772da8c8708f51c1c4754251a5d0a1465108bba44ba8ca19c91e3cbf475528444fea521c2032541e129704766b1192a1a8384363689295074784252f3508792a271d09e448f70d294fe7fa8d6a1e44bac4a12d4a508f38824cfebb4ec8f8ca8d0912b8e88ca1a16a87214ff3f26aff51844c74b123485284a51d4873fd1e8bc6c8488f11742a9446d1eb143e330726a232854d5465a88f0b54790aa508f9aa9e2e23c21577190a728d0a7f43d0f1108dc950d93a1288847c6d3f0933f91e4bc8410f253294e2f91a8d94b110871d56251c366ae9045ec6a725dd2438ca21d462573d127464c6a38888f52bf5ba81 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Offset 74 0x20600840000 0x83c1e0f5708c01 :=
  check 8 8 20 0x74c0411f2580ad424abb7db7410f1d4288d08d3f9220fe7b5db754e2848dc1d111e5460fe5da3447a8ca152bf422705939da3f83a4fe4f41cbb468bb11382a346d2dd1b1d4855884242264f3dadd1928a440b15bc1e367d25c3a411374cb696ff494ea4297683a0a0855b8bb050fa48bb5118db7480888bb4691d43abfc8f1fd1242ad4fd5181f711a8a7e7693cff4248741c1d2976e91a42ac43a52e0bb2aa35da44823d0efd0b195c6d09224553a5216ea9c25e2246408d9d3093bc8ca27541c977685b9fb250897d9d28396e7faba751fe08d9dcc65b88a15ba3b43ee43114e525044cbc7b496133511d80a3611f4f7da229190b2741d6aa34093b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Offset 85 0x40c01030 0x783c1eae81 :=
  check 7 8 13 0x12786c15332a44b9164dc0d0f2941127149d2a4d9ec4461e4b9165281de5e8b1ec9b0d64593686c3e0212f2726e06992563d886c0c254d68f8414e2ed40d238683392e714ec3d360ea6120687a6d2b08692aed2781c666ed40cde338ae8b54c1c37850c5c2233383aa49b45841e5e7326c52e46959169fa0f0d4b845e2250cfc6f0264f73f27c9c11186cfcbea926e06e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Offset 84 0x81802041 0xf0783d5d22 :=
  check 9 8 22 0x133210bb58a46132bb88c351b14607140a2d42449d21033d454e92c63611d38a8494a54b1236e92de56095b09c48128d15048c76874dac51186bb4226a344843a14e928c2ed07378fe07d32cdd469487d5ba2c5d828662870fae94596e0615190e890b142a541667a3991ae93fc6d0f8a81bd37073a410307444be5b93651851825a2257748c423512b73fcfc2657604acc50a5b9b440a249914603a9c536e928d628e9325b9124091b3f3fc6c12a859a8254e329475118388951828d02895ba2e1b0304c532952267a1f4892850726c23689254fe83a22a38a820e9539cf47120e8aa849b7683aa5c9b3b405f5da1d2a46a1420e875d8654d92e990974a51548d2708d4ba549e3b4813fa8e1afb129968b711d31a848d44446a54b144d038a8a3083a2ca34296ea1034a163683a55da4c80319fa565a9ad0c11a3acdd4646d4211aa34ac566225412a8b9584aa2d770704b60e8b1fd2a99044a2cb13eadc4be4296a0e4bc0ee95a38ff3f48c1329b339124aaedf68982063a894449781a8e1a50411a21a6c44752c44488989a6e5b9764d92aed026d335958a224ac5165691bb51190828d2a9923491ac6070d74bfc0eaa548e6a11a2356e74cd44de727f9d2a5028e2e8b21e66919f67fa5a5bc462a4c840d0307454a54444ec8b5ba233726c99083c85164d97688932ff8e8811171d0475472f44adce92648193125d328bc461b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Offset 74 0x20600810009 0x3c1e0f5748c00 :=
  check 7 7 15 0x22c2a30f8fa5c21b113fced1faec909078181fe0b2b4249fc0e3625243c8c76aec8b40c0fb1b589fe1a07e7f22cbb0de5891a977fba446e4e0714e9a47f4b91a7b02f369ba22d2e018e1ebb1fe3645a1c7b1e5da8507b34841103318b6ff03fce30d2da347b4b8fea306d4291f061246dd1ee7eff49d035184461a81aed0e0154da388e50395a023b807e372b40dfe4595cfe99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Offset 70 0x206008100011 0x3c1e0f5748c080 :=
  check 7 8 17 0x71479b533224116711ec8195820b2d2da1276916712051186a030702f98656818f645ba4039a1e0f0938839c1c262611c65a81a5d1eb102a2ff3eeab2b88a022c42ee0e44a7e81c448b1113da7e44ba5494060a21f23083c6ce687a063ba3c2231f43c226227fa8aec2ece280a2e1a9920607dcfd2f0d40e0e101399035140d3b0812d8c639a5d12a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Offset 70 0x206008100010 0x3c1e0f5748c081 :=
  check 9 8 17 0x2040819eac61203baecbe36a1e3644a1430884bb46d3747b2ed420ed84a156244ba400f65d269ce36ed508974084ccbe732129758a3c284f64081db3f2ba666ec6dfe206554782ecee47c252e45a8c37502224813d9421771b1cc1db1b86c7cc68183ca64812c49d0264da63a38d673076c3503444c6a347840d767dc248f4bc9c3b61e2752e5d851ba51105192e47c45f6dd49421d76112a321e1287bb411facd364a76c15019090100ee7b2ed2eb3050879cd0edd8b858a1c212b13689786a5a6ec441daa12e88db7562408b12752e8f1da1da86aed2e1bb030b6974ad1b58912e902b93c3d9ba811a4ee1a48107f98d77091cc8f4ba8e6a0aa99204b12741adba3d9cc08dc35da2ec7d033ed2f23ceea32ec28cd2408f610d1faecfb1ec8f848b14ea5e4e7111e21a0879ec252e2fcd49d408435f64ea5d6207784bed0123c811ed054c80fb8b9ecdd40a8c11340d0d4686bb40ca5b2f83e97d7610a634acff1038aa1add47ac42470d7d9fe162ff82a66361093d9c48f2248108b768224f65740a8c25c7e414ed073439b5158d884cc47db749740d271ad1eb123625655424da424f611b39c14854052d4490d6e88da570504967f3d90a5647bed01a183dcac2127b44a8c1ee0a20a7344aee4e998881c65705044c264282a1aed086c6d76479ba1466b3b8f6212dd43412d95aec8ba8bfd12991036e92e3680e7053fe36bb12e8f95820a618daec25a3c993bac5d27f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Offset 74 0x80020600830000 0x3c1e0f5748c01 :=
  check 8 9 16 0xbc8da848d2644e8829ce3652820f095094a4f1fc793da3c0f25b7f8de47a6c8907f518529fd12469324d886a6c368f6449c45f44c2d9fd337f8de1293d93c7f479dc1fe5b5191e20e7d22a08fa3c863a9aa26a11fe3fa023ea8ca53d812542c85427b0ff3d8fe80a8d7681083ca61a828ff1fd461dcff444814054a3a4202573b9fd0f04ccf60a9d07f37889bfceea52261dcfea344890a25074040db3d82a1a2422d83a629920203ea062a8e93a41266260de89828ba2427d15f92a645974a951e052891c44c5fe3791e79055cc73b478dee928d368b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Offset 74 0x80020600810000 0x3c1e0f5768c01 :=
  check 9 8 18 0x224102b128e1b0740412e8f58a02e9080c35d21175d9fd4a4e8389dc8084ea3674c5c63459fd4605d31a2c4164a2271b7fa8c045d84c65d82887589466e94ae9508234e29d3a410c449d4c6a144450a9408d4b9ecfb8494a0a31dd1cff8d9dc49612071449baa38da041c5423743a512a325d013aa221c424b13374c6a14444561a202656ea8d0204da6a250152a2d1f35040a254a0889fe1a40cfc9d4b82a9dc8d18c6b2020e67d3b9fd461d42aa643da74276567da0a8d9cca50996ea6288899529127f09ec24f67da5c3f835a64a33c80a392d36b66b25c82bee120a51da8c2c5f67f8d9dc4961211d51a26363c88da94a11118da12a325dba8147c9c21d0a0b16ebfdd24c8f607fba4a6389335715c15cff289ec43852c84b1375d2889331b274fe14a1fe793a8266026b3d8ae7f4781fdba4683f9d4a12347921cbb428f64cc6c49e220a542932dd25c7f7fa8d0708894add938dd1fe9907fb756282946750ff8da94fe1fd2e8f3b84c9fc6f02b9ddfe3f9331b0df0704c95dba0ae693746ea64870962ba02a5444fea30d60aea308ecc636ff1bc6b03b38a03353a8ff4c89906d50c151b1012ba8c0af21456768da6a82ba54a88a3d169b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Offset 69 0x40c010200001 0x10783c1eae918020 :=
  check 8 8 16 0x3bc4d2b04ccadfebb098904e20ba77205015083fd2ee944501020602638aa8c9d2950544cd42763e23c23d4a88c14ed0713c9d2ff958ff4141bb0f2b9073fd0547a144c9d28386f7faee369b20a202ff2750546d4611d40c04dd274693a54a07b3749e4b026251399c60e99083c0502a547874bfd011157f91d376024ca941ddfea32750544874bfc8f414414ae7fc6d3b4049d4dadc14a4f478147111c49a4ea241eca52ea866a46887a3c23b151ec9d519d28894b352360283c5c3a874a251b1dd3213d46226e9205110729d03fc550222a8f1fd123da8e6a3e874a5d1a20e6ec3c444714060a1cdd26ea2689039bb51e4481fc967182a029d0224fe27c4e9683a36a35b828e0b211055bc3c12e6f38c1c1fedd495d226f114950f047a5e969f8fe7182cac0dd519d309176429c4b7445da21e85112bb82c6d370d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Offset 69 0x40c010200000 0x10783c1eae918021 :=
  check 9 9 17 0x2ee4b2108f0faa32ec7f3194a46c54089c44fea54781fd1f2507f47b75324ea0e295074548d23a7f088d8e2a1fc8d52a0e8f51c0423b05404fb3fd1e4381d32795a26891d207347d1e4e9fa3e3d97671093bed1e299764c9fc1d2b11c51e44a352e2228946cbb058c550a13f76cc4349da711fd0144513351f4163359790144e223a91b089c265e74a3688a24b176c9c213132ed2341d2f3fd12b751804383bfd119fa4e9720ebb4949780ff2751a648d2ee020425ba7fa5a8dfe83c8c23c49d1eb14b851dfe889da47cbc7f11e76c9d075182165ea341d76fb03a57642c7e0a7680f7113ec14ed23419e56b12649a1f6b14151f28c8f0de47c1c871ece217611e857693288a6afb3a5071bdbb1b4d846a5c03767f297d93e4e3fd15375075b8ee8da8c870b74e823a7f5d9ac874c849cbb3bc042b339476028d9da389fc29897cd5117da26ff51a24222dd3f812984d2df725445074ba360878dbb53b0c625e4f6e9121351dc6d258aa22fb3fd0751a3d030d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Offset 78 0x2060080011 0x3c1e0f575080 :=
  check 9 8 17 0x5947a449b0b748accb12a413349599da0977c91651a37053ed039082726b7e944f940826e0640d66b723ca3205620414fd9ca2cd2591661fea92cddb2124e40d469e8fd28dda8105baa5dab18c9f44081ff1b9ec0c41ea651c8487843d16515b932b32460a21eb310545967212448128dda8907f4c83fa05465995209945aa4a35ba0e0fe9911ea30753f91e4cadc23e769091a4da47078181f68f93c9448546879325b8f9899128b0243275ba0f3b22e1eb3828a307f51813e66879a51e41a2cfb49c059479a5164081370fa78ba6d3c80ea5934a3d4703081978f2a593209b3cc3e06b32a5fb010853d80ff234d94e44c6426cf2fd819da0f2fd28c3390a752dd170839ad6e7ea65f2047bf62f012043f51e339f2929030321481881a6e0e277015ba3676c84107a0c0cff8ca027c901202f93fd6e46c4c1660611e9b1fc46d0a892de427e9322de0246820efd46d1947d4c8d48c141f2b73e91e4489b035a6d127ea3c24339449fc9923606a34588f89910533a44812161e20a914046f20606fd1020b66b4d94e13b809f282c3d1f45add66dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Offset 78 0x2002060080050 0x3c1e0f575081 :=
  check 8 9 18 0xbb2104d99d2e26c895da06e92544d880a6d1b3e90a4a8eea313605bc85132ec54ed033a6d165ba262272176a22a344846a2c9083b895168926d1b11b41bf44ae662571944e428dbb5d2511164841194065b4d26840c64fa12280d04512c4bb153e41f707534bb26c51a4bb4855182062a76c640858a94516892c4835b840a8c0ba5b9892e957e81de828b2ed2b0504a3719fc6c14b46ca277a0c851913f8e81471d44906514664248bb44182f9065b4092a48bf5d27508326e022573309b20e8321748888459951b98a923fa544d9064aba5fa99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Offset 78 0x2002060080010 0x3c1e0f5750c1 :=
  check 9 8 19 0x2247483eba636a594280a6c998405327974a22b74d4044a0d773352d6e4da3315026d0a51c6e9a1138c9375f74810b2b8c9f4e944d6e10689a24958ee8c912e93abb408942db63641c2a88fd25369ac6d4280c1425e9a2230f07b88a0ebb25ce905dd366a4dc6d378280ba7b26e970f04460a508eb4d27a2c45a5c116a1828ea1266122c7f4ca224b9d2bb7e82eddb1b3a40bb8dbb501455460c2794ca2274a6e42950465165f29d121139ea253246c22ca22474d8d889c6c9b07540aed2129d6f19255314462a74829a8b2884c49151d363640819d272b46c9b05928a6a8b14528a05d3191364781e637195184b9372b74811319519d2454587d4a92b4e48903cd36569ba6d33116e846e7b190a38d91b4ae3246495a369b23d1640b74a127a11f312831b13d3d83ca6d331195a2a9512b9a804597caf41289225929c818cba5fa21e27f1d7ea3604d99e7ab73f67290cac137358884d96e36e909b8c84d96c059b395e731944e36908fd0dd2869b1b3a416e8526c979ec451346521959dc2271ba084d56e4dcae22027f3d5dc6d0fa6a6e90cad4217c0854d966225bcdd1305bce69290a271b3f52b8c84d6967ec6c536b72b4ddd2061b5c641373d88922509d20aa46a4c7f3dcac4adfa15d363f91b1b6ea2c23dfa02ca2d3f2ecf4e926e2202dcd4ba3b26c898da2a90a560b031239086ea8c4ae1e95455fa11280c443ea029b2840f4484ba8b1dd12266bb808bb26d42b709ec3d0325cfb88810b3d959f71148d074d87f136a304dc3c1119bd44d7339e946042a24cf3389a2d6edd02a3113ccad1f41dba50887cc440cbb9ec4481284a34abf532f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Offset 71 0x103004000801 0x11e0f07aba84080 :=
  check 9 8 20 0x2a3273fc051b41cfd0a89ae0211b637d832c05faa3048c5dd22a3254847f49d138289b1ac44602749fc919ba3a082a6d0a6729c1ec9b749fe3654c194d6959fd4f2dc4f2244883a5629b3ec6b234fe2426b51954089a89469a12255236562c63f91b174ad277d897105a9c9d074d99c1fede8ca3a51a4a8987f90c6cee09b88b741d2dd4748d2c4fe0754db7546553f42233725844a3474b7525474d67e9f667028d373b1d66e0a344ba511265ba8e9fb1b40c0c7e8dd1113f6a250c0c974ccce1fca3968222dd40d466e0434b8de9b2dc21f2d4b9fe42f90f611182a352e1ba58dfa65235460653d8963120c49e2e25dfa1ac7b48888bed0f3b50558cb40fb9b994778ba5690c6c993fa54285fa082c3e9a7f4cd0704069339216a61199dc3d0619d42fd46e2e11b8aa028cba42334910f8bbf4b71b6a68d820f196e9fb5320a0dd8295522368ea44ba51b254de1372503b975fa4d8dae946c955092f4d819f2041c6e2e44df2809fc9b2dc4896e0da9b06b4d8fea33a440676b744ca20aeb71fc9b3aa2e22a5d0ae358da50a369b0aeb711b30a22489fe0a048ba44b3b2967f11b12a6dbb039b80e99ec0d0743e2a5d03a4de44947034167683a36dd4b4ed10f8c843d13518188cc3d067f092c3e0a20b1b83a0211d809ac571fd0f3a4224d651b741d2672b9bc375d2a125e069b1119b901829da2370f44c8dc1dba206e9028c55052e9da891b421e6180844c6e0a7c9d2dd3781f62b013e51b4149941ade428b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Offset 64 0x8180200040001 0x8f0783d5d4204080 :=
  check 9 8 17 0x206b11039ca353d3e4748b705999e6ae9819f67ccdc0fe8d4f519506071b23625d465b88ca9cb726cb374b740fe9b29ca1748f2518e91370117d520b6dd285f221e459e52f3a566fd1137c88caa49b83a1e8d88caa4a12cd0f29d1b7ebb422d66818375168920cb37481670341e72e91e50a2ec59c050f40c1170f1fe82fd5b80896ea3b41819fa7f5188ec5451820d1b3f106fd74a42a9087c1c0f2b73090afd4dd16b30850b7a2ba4a39e8235164dba51b28dba0df4546c971fca37e826d46314e428e7f1b8ec0e765111b08dc9c9a7f9e8fa1f44f4cae92146d54881c1c236893fa8c851462467f0893fc6c7b81a0ee946854c0c28dd283c04f98e829d0a2edf683c451d40410b07459192341ecfea781966e93e5ba1762f28c1ed4e418d65d9464a9140819acce8b3e9065d96c12f9997d1681acdfb1708b3583ca6cb33f50a0a990a2cb325c9b09722ccf0107f0fe9b25c592cdbb03059a2c973390afd7482a69e77016d2ea93e93c405ba13481a02dd3b5154d9fa7f2254608b9fc740a3589f51d8ac0cdd099a4ee940e3a2cdbb01087a6c83374a1188206e92868a3143c6b59bf56e752364d84da260614645976b72a49b1fdf249c8fbe47f4850726d232cd0380a1e222951e4e91114a822c8f178080ff1b8b91dd2450a13a51681acdfa0a78b89b06b4d92a74c451d404898189e9e440e22a344c9525df27f08fa8d0f1fc9b7cadc09ec6ec64188a4a21e8b59bf5ba99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Offset 64 0x8180200040000 0x8f0783d5d4204081 :=
  check 9 9 19 0x2faec8b08acd55245e0a769661766f0de23517414ce4ca2c112674592a7f2a606e907f459765988b089549167f26e06b708b5b8e910588c0d2d3e52503e62f393a62aa90e98b83e62b4b89936136672245781a2cfea31363a429dd258a6c8d3f816cf6b728c028a6cae3f9f922469127f1bcee4743b42dd767d26c7f8c84da149950887adc7f16e830835b8aa3fa245da6ca16e821f255b9367d09b42932a11fc216324d83b49e7d21e9b1fc835b94251b74af0510f02466ae9418fa87a567f8284962b3f21511184bb4bc2fa85fb1703c944b23762211a455082ba147b0393ebf48d2f936037cd482890dd25a6cfd1113e93665234ff0345822e2f35050a35164194f0541c0fe6548bf420682882a6d13113f4913f8206892462e7f41c1425d2b8fefd4587f09092623053b5070be3fbf5767b03b975fa17d760af030dd44a563ca221129b2ecaf05106fd3fa640aa4f9fa3e041686792b984753f41127b8b9948d3fa8d2a4c40ae85459464dba40a39dd667e1118bba42c4fa13798a26a34488d4a82362e8b2ec7526dd27f81808d24a8e2e7f7dc5413f74a2c9b28c9583bb48888ca0c3fa4531749460aea301fe6265519d25d4abf5531b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Offset 78 0x2060080801 0x3c1e0f575090 :=
  check 9 8 19 0x105499ac7b2ac9c9722ca904ce333f45810d42ceddb190769d4d69b2a493878a9071878589c63254c0c54826d63391cc8510aa987bb50537889bb41be060953e9d5daa90589bce233a6d2f0704aa84de232256565f05f4c880c7d1905d37c1e5e1bd2b334588083b696754a8f2350f92ea72868378e5024da142ea6422e564ac8b1c438a5499406664dc1d2e03fa196c264839332f256a6a5a2c0f76138a024890254a0e4d8409ac37a6c7b414ce0ed509bc752640aa6f8fa328ea148faa51620a71264812a49b0869f63e951e4a74bcec1db2f38a828ca7a6e9429484ba4c25ce24080f705a792c8519d428cbb4793e824e6b8299d232b87822d265103db748e8109597cf614240c95019ea32790f60e67b4087507b3aa8481245f29514e1298ea853d026ea24b38893489329e81bdf22c8da6526d432508b3789597d274992319338126652f9c415c960654597c6f465269aa84911ba143413e64a4aa3327264a73dc1606fd082c7cde1273304360a8553cec06f35cec7a9b08292cfd1ed262140961f958d658a4c434d99c13333538dd04360a85258d64ca9e567387813cae041388ba4b49962539373f09389a320ce93589320fb25465017e803f2b33a4c2d8e6a782c3e064acfd48410938bb49997a43334049ec0d13099927032390a548202dd899fb330a20ed28d4d0134880b74654c9ac9f0f47c109a99c4dd769fa41e02409121da5d044c8471404bb1f0169a475279027ea02829ae1e819bd16b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Offset 78 0x2060080041 0x3c1e0f575890 :=
  check 7 8 12 0x2066a58c8c12f2f539069907cd852a4ca5e081beceb294764212a9740d0f5548d58c1c2065b46d133e83a9f51609939a063f9751353926b7053bfe4614e8786825542588d52d46412a58c363687a160e08b449751311345c1cb13e56eed0814b847526752154207d509d423b07508fa852650e02865275a4a027c9c52afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Offset 78 0x2060080001 0x3c1e0f5758d0 :=
  check 9 10 20 0x13312250bf4508494e2809ecfe468449fd324d8871bb011c4a111a7dc15fb0308d868ed6e8e24d80f2dd3d9fd3210b1b1324287b7c9cc265ba0dd3f9e4f703026e07253ca5dfa07192a5f0d02a9fce23e9427b21a89086a153650912f901fc824f9290a465032654f4bc8939b754681026cd3218286f06e90643054ec8121dda5084b850d34973d8de7147889035b745a81040a15368183cc14dd3b4fe509ed46050cd4f71707dc0cf64b85542542489bb050509ccf643d2eed14681a1e4b93628d222125d50902f97ea5426df20fe934c89726ced0a1338fe083a849e671fc40cfe9b6ea8c854083b50e8525c828736e8dd01964af946c4e2f9cc7da5ce2194425f682a06971071b3fa3c9b4aac401ae267d23e567f48e4e1434d2c409cb7562509f49195c161e4d87ca84136ff0a77f9f30f09c9edfe538e647c6d274dd2110f7cc4d4224c3e51ea10939f8fe90a1e53cac8791e9b92c143881367b2891a71013e567b9394e44a44998290504999e1e37a6c7f58a270d81851a84146a13cc1c81841cf6a350be44ad079293620e7b16c6b29c9b9490a07d929ad32dd0399d6528e93206e9ac7b94a3a8c93d1f5196210f7c9454e40c35a8d36469130d4082bc4c41cdd2088135bfca308e0147033ad86530d3b5052460e13351a4289a0b077c8ff11394be4fd40465415ba4f1fc038c849e412884865621f058dc341461b03838414fa908de80c950d7c804b38c4d0199be51b099be60e82c85ba8f20a11e6b4294628e069b080a64ca05d47944994281c4e62e92d3d28c37884d0521154a23e9f248c0d0182a2516b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Offset 78 0x2160080408 0x3c1e0f575091 :=
  check 8 9 16 0x8747a441234d8fe5bcb5077f9d45d082c64bb31893264fe22aff444ed495272ed36136ff1371b44d6e7d04a5d31926cb73e91e26dfe11f2726cff1fd1109b3ec6c8d7da0424536438e24c84d6368f09aa6e3286a2aff3a87f23c1fe9123e371908f929429b3e80cb0d47d94e901f4a79d93e7e19c26b15468cb1b4851e8898c23cfa873fc4364e8c84dc550d7f8911f51e3f9d503030798990283a22206812dc992454e08f3c9dc44606812653611f0d415130ff4dc1cea139839c427f2586a2289a3e82c9c0773ca64d6b71037f91e23d0231a6cfaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Offset 78 0x2160080400 0x3c1e0f575099 :=
  check 9 8 20 0x11b00fab782c9c4784460b3f3b63691a6cee4994f0d43cff08f829f61171f6c28f4ac9b08bdbe7a4dbecff8d8478774ac9b8da2b0574a547d825623274c81cd327d29c8f5bbe40ea774d94e3e81e5f6578892a0738ba541d4653ba6e3606d7c8ea3cc9495414ff06b0f29b93c453211e9321c0cb1b4792695a541028d9ea32a70328c4fa1057f91e553a888c35053fd35368934088d9c52a9b74c0c039d846b9a994773184452a7c994773fa0e8c90308399e360573fc6e06772053603fa6e370d08d9fd1e952cc2054e4a832a551e3387f1057f82dbfcee3199c0bcee8f2553659c0dd21366523475047a6cfa3a91a438a726cdb030ea444c636836c348f194634dbe443d36b34ca44102434d9f63c91a4a824ef92050392a0efb1073a883becee0ea4340a6d1e234127479de1a10d93c95073fdf2fb2cd32254b31fe1ff2d4a9672b1fe1ff3f23c678192a59a6dd2970be1e52e252f95087d9dd3604a50ef9444ab4326d2a8f8444e30701f4ce9b8d891a371983c344b840a6ca13792a8d821a753393f1353ac6cda46d029b07e8da54973fc0dd220e1bd36771020de814d882a0f2950be56ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Offset 78 0x2060080400 0x3c1f0f575091 :=
  check 9 9 21 0x12ea90da990bb8383ed5273041d06a92f8dabb4c8445f69743cff41d1e38cb421d0a4c84c9fd1a097a1e7b55053aa4ca990fe8f1c48d26df6054a0c9b5dcfd0f23e0f1b17611afb8d92e4da4a07f4dc0dd2599f22ec1fe37a5ce29b83c2426e362452e938da8981d9094bd243285baed42388970977fa9c7f285d26d8184da5c8d9097ca0e0eb452446918c3fc24714ba3c7c9070fe933fc5f5da641118d9b5152ceca074c0e126d256b33e4e64461a8392e854ac1407f7da8e7e05bc1d465d8ff258da262f82eca332a6c51829d4663244878ac64714084d9fd0f41ca114523d079293f8696e899fea37c9660b72ec8728e0e7c9ff1554823d2e5bd7d1b2ec25e4f0521c1c60e2ec539471b4ad138a9f68100872fc6cbb8a9f60e539f6a946884a0c3288398cb744e363597638a122d92ea323441d464b838a1d4e81021e22839c64a093a8c8647a2283a12658684260e7149c3fd7647946b750be420e0e409fe029d472338923192361a9e846d0707749f2a914e1135ba4ca986942257194252eb34289709fa1e367faec1763fcdd0d88843bed0941414f2b82942419fe849b5078d95285109869367f952839664b50926d2e41c4163683c34a93fd76e903197caa8480c7318d9f25f3f922107959f72d4ba3d2aed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Offset 78 0x12060080040 0x3c1e0f575491 :=
  check 9 9 21 0x1769b22dd251c1cb33e4113a0a431907353906a15b90e11f839fe91a5e7e96e45a668da2719043bf50239a5e1366722dfe83a85464fc21d42811cc0811ad1542fd44521435d3151461fe89116e92de6a889fa014e5531a2546810147074d6e31b43502e921c44d6e0893e94f3f5188ea6b1b74a85118aa3410f8cc4eaa22a08ed24ba8d936672ed432f7ea1a08b7fc4c0cf0f2ed260599f62b19458fe5d5b83edff15040cfeaa7144c46dfe8912e8382062b61484fa25f211c491449f30d0bb839f21157ea26839767c93d0239826e5e6746cfd47d073e5fea15181432b4fe2b4508cc551d9fc6c11f9dcfe370d051a8422e2a8e9465dc1e8a8c88ccfd3550636fd23612b99d052d46e3a226972ec9b46e420a126c8c1dc9b8e922972428d93645a5a48a254d9aa1aff749d411b28c85fe3982db4d90c6c8b257073ec3fd6ef93f542166839c4256fd8a91228e0f1b4dc44d160a10a2a7a6975138d9fa839760758da241131b53a27213f5074fd46ff8c843853a8d0f46d131d48748903691214496d225213896610ebb43d1b53a6e41c6488a361a27e8b2ec10ea120c899fc6c7309da44818dc34116a127f072ce8a8c8143358fa3295c546d8dbf422666095c6e3a8cc1c8931a1a90a461372323286c1c28ee2893abfdd2850fa46c8b5081f61e50d25fa7ca4288a1a12d3ebf40e2758da26ff4348d445d22233d03f66b3d4594e5da850d429070e93a926ff4a50d07583a848d1fc062751a65a86a5d4695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Offset 78 0x2060080040 0x3d1e0f575491 :=
  check 9 8 17 0x8b81a43750499a67e5dc441768b43e5af946c0ca5d3e62285011a878191640e0e7f97622e90328918c4eb294b9121232d9dc7f25df225c83c450146a8c236772f81d65abb43d1b83966083a4d768197c223072ccf92fa2d1b26ca329cca13b2fcc5232ec186230729ca346a6413549a85113393246d4e0973e942674384d040cecce971073390e80a84a751820d02539431d3fc475028094214f1b204a14050d3692f357482226586a32b302facd16a104c9cca18da9c236718c89a817e0e814593745039a36628ca0f1b50845be45993653c44994648d86a1c2050d8a843be43e49e8b1fd1b38823ef986a325090d4ea30ba14e912062354e3b93638942819a84ae0e8b26283bfc4ae829893653c6cb38eba50a111329c4a328499234434176692fc45353881f2bba58fe4d87cb34c92e0f98ba3e8887d472d1322349921441538ee41841a65115d8858a81bd0e5f26e0e1a423622991c4a11d4e9369471b04912e65049accba4bc44e27491a5192905dc34e250c1c10d2d8d4eea37c8041c7e6288914ca12b8fcc51a4297c4bccab34ca2d2afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Offset 78 0x2160080000 0x3c1e0f5754d1 :=
  check 8 9 18 0xa34ac6c1cd2a813b41b418d02a3246068d3e404f60b1b424ba4092e7328d2a07fcae36950da8d098a152a990a39aa06061e487254a3425f2fd053c3cf64d8899ed46b7095388957e890c1dd25196e13721051a349f03045925fa21f0541dda17cea1167746a54b78d887c5c046dfa5f2ecae0a26a5f76a2e3b88b46a541be8a369463abe4e620e9b04bc1ce249dda2aa6a46dfa46a02951438384a9c5fb170454aae99aa4e4d9faafa2e87c0cb70ea094cfd1f43ce34383810b2bafc84a35b851a131f1bd0f7ebe502bb2660eafd2dc29d1fa29ed0f03b974997ea2ce6097031ed092dc9b43c4acba40dd24ca5c1fa9333a2d02b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Offset 78 0x2060080000 0x3c1f0f5754d1 :=
  check 9 10 20 0x8393c0997faec8f8d848bfca724c0f6ff1bd0f4a4dabb23c735b94703074a44a32e83a4f65d1b5764596604b975763798c933e49923e4e0e92ea9c9928ce283822ceebb46a5408d9cd4f1541d0252c11eb72f8e292a7e4b9170529c99043a9e8221e3a3996e818190508f82adc9b2ec4263e29dfe47a8c8b21df2083be5173349ca7125a281038e9f25fa2c9509464f218c134de2fa2ca7438819bdd281598147075da0412b7faee922f8ff538e20dab774883a054643c0d1a115399467c92f0507b5190e4ba04103a0cc4f93981f9ed469923401f4bb05234f640c6d4e3b84c9c51611b3b9ec38a049924e2e4b81171b7f97c7725e0623e5f083bfcba8b13d8fa4e929168b9263bc25f2bb099a3e8b2e9320be8b25e52079959cd02b34abf40e24dc6d0a03dc6e567109125ce6fd4248d08dba60a7da0e4683e9ec1dce28b25dfa20b1b43c3a612713fe42bb4a96e45412b2b4b946fd087a6c95838878ff84902957eaec26d468782ecf2899463ba12ff4dc8f42addf22149b107049c1cce42bf65608540a1ce94da5c13c6f8392a09493e5f33043ccce71f09594c3dfa8b4dd66ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Offset 85 0x40082c05000 0x787c0a0001 :=
  check 8 8 18 0x2068d04cbf60a4a90a02e9bc5f3d469031b08c9949540882cd484bf48d8ba9fb3582a5a80a12a11f489474ea1d423a55449fa2566b4cc8925d37351f43a818682757ea1a2470d46e529511f50a0e8da128ec151a11b8e9fa84a52810435363f96d0a4892b0553b0425cea20f2b26d2a0c14acae1214b8fd5e061124660646a674b0850853fa3483254b71b0fa40d024692e448264c27f4a90610534c6d0a9b53af440820667258ae37cac9749a3610549a348125d16142469b4436063f9167522e14e0684a47054f88da0410349c8c91434e2751f48508da04ca42bf54608a812347f25c9107f468fb05046c6cfe7ea154eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Offset 85 0x40080c05000 0x787e0a0001 :=
  check 9 7 19 0x20e7b95ac4b93051300f6773a9c4a95887108f9d6124cac41f65245d624f972c146c8c04197e0e995085c9532b0a98383a9274b6094ea14688e91d54a1632fd07eaa5358fa425889502565b2b3aaa49b2c443552215625393629e528d9182365141a1442ac632ed0a92d880aa4b13a8959fc20e9f95b048b26d2a4c86710d42656b112a20e95608e242a7c25512a710a4354e94a129b02556244cb4b65d94e42a4204ab06569f424b929d1a1213acad5210aa74da5e46085539524dd2c9f41c8b4ad1b053c4e962269326d7645847d128504f9fce2a92ecb129e36831620a790b048b42a5e32bd1320a89be372346a324a92e29a24c5352b2b46e0efd5d822695d15fa05f508d7354342aa551aa3215820fa9328c9714247d2e5389746cbb4ac7b3fa0e95095a4e46838f64a9065392e609190714b9472b84829cf73d12a970f6c1818028c852d97c5f239ea9e368d5883b56295081b05074980f703216bf2307b84a5d1b5888dcad3e53a3412e5da548d5081164595a7c0fe9f2ea5582fd5c82e622609361069b4ad079184d94e061c41b6028cc8c80c1d111074ab06369f226095379fc8d0ce9b46483918532152e0de4b9368560a9c4a82331b91a34993054e0cf2b2ec8308d4ab05074988d264854bac57b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Offset 85 0x40080c01120 0x787c0a4001 :=
  check 9 8 16 0x12e8f224a52841428f2260ab742c9b0ea1d5365088f0832eadd3526d320678ca940cea58da1695a6c26ca294a85da1194b93311232a126e060e2753b41c4ea76a5c1099a93d2e5b909448f64d8da9986a2c1465ccad0776a220ca242ed4153681a5cd2859050fe9b1950742d620d26d0894590622c1ed468dcacfe478ca12d3683cb411e8b3fa1691a0e1ec28ce68923c0ff239584fd472d4048b20d133541cbf0d4ca5458901051cacfe83a542c60e834c883ac40da9b91a0e1459197d0645a661a528295168328c48e1a9094a9b2e49576aa419c228e6992a51206339a252a20e950579f8c6991d50604d4492b351fc8c80ceed909a499415060933544a945288504132a646f1d4714184198c388829694a6f1fc428de5299d12a94583f97c1b4899ba651e13795a0689254654040c721444834494a4291e58c642268920ca6429324a8752651e7f0674051247844a2d063fa0624667111448c3214e4b140e1a22c1da548f76c2d2e23c5741c113333396c06796a2e6695a066f03fad9624c9120ce89378ff23071378ae4b8389bc973aa0e4c8ce0e26d034c64ce42a9497225168312e950549bca53e825e6663449063fa1608f448e24ccb5354150b45c0536bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Offset 85 0x40080c01100 0x787c0a4021 :=
  check 9 7 18 0x46ea66787508da147520642a541d0d4d55258bb4fd0ea2254e4980ce893890a83a6c208329bc752051d4486783a2c9354827b1b4fccf76c84fd045c6d2333a051152af42c5da076cb5723aa8c19e7f25a9b41d0b86ac4a74a91629c1369590bb51d528424d29b0494dc65373f41a5363191e9505f9f84b4fe81c651e0ca7f4a8479d4954dac44ad9e1831d41d0b4d8fe8183b4d3213f43b6427ea0423a852054e3eb05118ca957a97107045ce54b034d4a97e88ca1410a518ca94424fd46d2195a54136754d4954651b91895cb5192560e08ecad19498fa489d426e46852559ea976a841420a74d8ff3d91a261762260a361425d46cb74653726c8945a96060a396a5c0ea3b4bc0d1b01632d95cd52e44932419fc8f8c108f3a9263d94a4ba865641bf412f2b5296241a6d2a06d9fc8cfd04da25828892a4c91e7e8f28cc0c8346c4491b4a51926e0609b42a9c951e51b60a02a50fa047c0d0a9312e9912e953f8679f4834dac57b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Offset 85 0x160082c01000 0x787c0a4101 :=
  check 8 6 15 0x11b1b829b426b0536c7c95204126913a8256758fa1a8dcd519468465232b46e0a10536cd54ec12fc25d4e5083048b17468ca023543498fa573d0c12851b3582ae41163ba447d25429c953c917312063e23e5111e53a4432e7a9fa06322631345c10a8b2894d40c64a32650ba084c9dc2d822e2e5b42ca3a092e8100ee5ba09748145a844b9160ee5b89a168d822e7b498ba466a29b2b09ec6d179aa7295a4412246cf66a05d9aa2c9729c958fa7289a860aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Offset 85 0x80140082c01000 0x2787c0a4101 :=
  check 8 8 17 0x48848d7d1b351353a89f46c1482a9c1364f9a4c68bad413e9b29c85348146215164f98c8da0964a2095d769a8b95c51a6e197374c48d459649709b458ee4b94e13e125165196a414491b358882ad7c11f0545810a512b8ca890779fa3c973191a5929d22035a2ca39ba574102aa2ca725c7d28c9ba0825e569b98c45c5e22410793181165fa6d2d1b07b4528815516cb23d3f8b8fa5740a940911dcd4ea25c9b1c60a8b81d4fe9b24c4792249a8c732d4ae04bd8e6a7540ac42228b5281f56a58c2d2e222713053e12b459acc12c4b524d36072c11360ea9b3f96a4bac4a5af94e3043a85f91e855aa6c40814662694d8fa4483f9f49b0679aa5649a253188a941f4fe11685cc53747a7c0e6c1a593633a9caebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Offset 85 0x140082c01000 0x8002787c0a4101 :=
  check 9 8 20 0x2f6175509f5e828e7937d34994dca6af495529620544df4d2653729a9426596b52e4b122e172b44d170973b828d02b912e26e4115d3333a94953189723611b5f92d16b529cb14c812eb92254a58cac8f06f529624a93253c6d7a047cfcfe8d97f5b32c9102fd32b509996d1247a96b68d9728b8bcd408d60cd49951832e17115a8b527d7a0954b936bd26475444227513a97a60cd5620c19caf4b10815c97a58983358f8204ea4ccd4488197619fcd4ea4a808d9f9dea335255325a982b109faa25c99cfe5a93e60af6470d08fb069a8b8850459430ba6ad532256b545e221115391e5f9124ad4423e62099a2cc56a889730b0a9cc63691a1a47a6d7b09162196a30bd2c4cb28cf63e12aa5048cf54e29526b191a220a14593f5b044516a529ca12feb7170df1b5442568ddc52214e3b45d425e97f1f08b23d7a091acb05461593ab054212e951d46d2f5627114e888755c94608b8b9a48946c991174592e4993e5392a915284899d171d4994aca325d62659fe6a033ac4a128d272344c143415297e5e96260c7c14f3da984aac4a1050a447f3697aa72fca327d093064632c2854a58a36519165f97b3d4363f5102c4febd28eea2941c5424fae4bf2f51602aa9516a12440a53f923633bac692245320694fa22bd284245264bac4db354693f27f3501fe7eb1a88a550828cc1a8cfe1b230284b19c99c951fcbdaf94a163358694d88a128dcad3705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Offset 85 0x340080c01200 0x787e0a4101 :=
  check 7 8 13 0x237234fc8d2fc961b54e459c427d1a5a88dcfc8f236a7045a666ab54482fe6ab529d2e5c89ba642666a8d9fc29e3645c6446cb69b2e54b1114e0fe9b214264fea72e49591853a34952652eb10bfd2e6e0da8d2541b51b37296522944a61a8c94e9b06d4f92a5aa34979c849a24950ce42a9c42ac41a516a5089214829704b4789b4491b23d2ab5039a3d3e23e694d92e4aa366ac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Offset 82 0x1a00406008001 0x3c3f0521808 :=
  check 9 8 20 0xa12d433846a5cf6358fe65d8c284abc7d17a492b48d974d46c0c14b8e5fa3191a3f81e4fe8d5b847c77494d96c5a822f5d9aad6224b9424888bc44c12844de224f5423f92289983190b5a0982b72e847c23d6ab7a5a325926f1125ca13e832c1bc9aa10ed2449b0459444b52451a2571901d6586f6092e48c7d1b44c09350c5e6a197358d8cb29ec12463e5b7ea2c2532b4696e7e93603c944c1a8966320b7351f422d6ab726c7925c7f2083cbf4b70755b8fe4988bb2cb97ecd49b1f41ad16518c15a8de4d964ae059469fa5b05b96d1b53a44b91fa07e91b3d8d96d0a3e91e4993645d1b23c9b4596e4ba86929f2221627d3f936077509551a2af5112932e3e89a8453e6a47e52c126c997ea5427e7a22e9529dfa5b8b74691b47d2304cb2e3e1969b29cb791d442373d7e808b2dc6d172dc4b3d06365a365b9371f44ea246cd412665918a78da6a7ea2739026a9191cf56e47dfa246934692e4dca542254a703e96e468da6c48adc26d6a4a92e4292250a35621171f11f329428da34632dd23534a726c536563b937391fa26f1347cb546a464dca5822d414f3d2da9f3525c024d175dad9be6b2b022d1e4acd4b7ad99695cde226d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Offset 82 0x1a00406008000 0x3c3f0521809 :=
  check 9 7 21 0x4fa9c45ae4990849b54e0499de47490498ec7147d0991a7e8da2616d4e6d489464581fd3f2325ca75c807b49a467a42c8c23f4984a5c25d36358ee4d4e2899512dc7b26c971c54e509966d58832cbea32e4069659c5465085ba2d724da7c25689a4d1f18542449594da1232d626d60a341292ba8d8202da84bafd235724c826d826f25c1ee7e0ee936092e8d58a5425ca322cfe12b414f47d1c4b98f93f30422f374792a3d9428d826517174492b5fd6c2c34d50c7c045936b68f9769a1451dcad235651f869c426f111c5324f92e3aa1a589fc2fd3e1c425e26c12c63e11b3091658c5cfe8d9a9351299ac7c23eb68f9170d08fa5c9245a1a235824fa223da540fe89306561627f9181f4de794a4c18f91ecb4d93f21ac12c49f0575192e4f9fc09b2bcd4e230460a849b25d1625cc14fc7e3208d2dca47f22d1345ca11424d9ec1967f4c8f64d9460575194438a229945a2407727e9b1f5088d58a7e86c8c4688b4f8895096248c8d4db056eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Offset 85 0x140080c01000 0x20787e0a4101 :=
  check 9 9 18 0x5393426d631944426cce216959361214a8f2a49b29e329708905f11e7126e6291a153e46c10b1944a2c9b54962242a9464b94248527c9b4bafc09744c2c23e8b4fce29bab85f8715494a8925422d7e9f03f8de71458ea9b8d8466563b45c3054a1fd324a92e8b42c9b0e226d122652e58afd1eb50c15894e519520a740d84b113558b057a10ab18c81d56265234c102424d9199d52589724a94e4d91ebd4b845953372e403eaa6166722c9f9b9729726d7e14d45884c8c9722445ca5372fd3209bada257b2113f09aadd124b9468b32e6e0a99ba24cb25e331116e03ac8d967f1ed364291a4a91e0954dd2d372a48d265194b8919dcbd26a952fc9b84ac403ea8d164fcac26d2a611dc6d94912077254fb2958809585dac7e9727c1047d4b93e8f26d7ac15ac34131549834146853a5d7a09f2fa849712e4697aa70948acd627b414a54254b2d4a4641169954842a7ca95e9471b4cd1f05ec2e522163e8ca5d7efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Offset 81 0x40080c010009 0x10787c0a41010 :=
  check 8 7 20 0x1014da560fb1b46c8c2032346c3453852cac9b2552e0858ec1d420cf26c6c1469299083cccd650a34b95fbf41028967867c74fd528ea4292a04389cfc25a313a9dc9f019f3f1d9f4ea5c890cb52a46cac4b63a86a3240a6d2e0cf8da564d88909ac4c5a8fcad070e29b244b946e5a7501d60efd96a54850913a90748d0b19508408cf469541432b8ea1a033e5b4b26c750d9a972750cf86a32839fa855fbb425d621233bb2c95154974c822e73998fe4cc4501468444aa3ea340e290d16464ba6411b2d91a0eb186890a24a1232909c42264286c4cb1234952e5dab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Offset 79 0x1002030040005 0x41e1f02904060 :=
  check 8 8 16 0x172934644aa34b72943a92a12a8d212dd60932529ac2552e5f9ba20a4aa3582429320ae7317c972dc132952e6a27f5a8424eadd2543c88f4692ac11faa5264d60849d572dd2347ea94850fa09e715c91e2bad4994584bbf425d2a12b05464a525d1a20e954e4976eb042565a7e8849d4a56e84a9fd2eb9264918dd8c932057266a24b3f91a8396eb59fcac30425582fd4269646405f22a1b4b8292a52b04994691f08cbf51d424ea46b04996eb2c1834b1cd2a4294a0b71f10782a46c12651a1da9523c7d2349941c2e4a7235a82360e91ad57f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Offset 79 0x1002030040004 0x41e1f02904061 :=
  check 9 9 20 0x2fd72ed026d3248ac4ca2444d84c93648d2c979696eb13a90add4141840f64dd1c86972de5632e4648c12b84a15da94a5a752dc69042c8c973a8f6b13047d06e830cb53f65a12399fe464b96e99a58224b1389325bcd44448a9b99ad414a8d7e85cbb40651d5373f2345bae66684844a3465252fd425824c90add86a0410aa17687517e99284c114a16cbf42a7294a36ed5a817d7ea106598582172bf42bf41fa8d82a942969926a8d285112780b64f268fb4b0af1b2fe0ab58b9ba41c081244bf27d2cea42b75051220ce9b468fac12647691a1332d982889f49904cb747599afc9e242ed267114150ab586a2c7684854aed0fe09b94a35830d4b90710960a34990fd5cbb5421ed2341d1b12ea523405f7ed2d07236be8db04990425fa9ab047d3a9325288dc1c9946c5c60c360a1234b25d3748c046c6ceb4b25d4d425fa1097e9d60a07d99ca40612acce528d4161ac129dba11f9195c9b25c3092e09098e6a82bb4e224707065768fa974d9a4184fe08b9ba241ecff2341e1a2230913599a130d46dba9908b1ec9a1013d9164d838213238f9ed1213395b051e0a6cae66634a5074152e404613fa356a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Offset 69 0x100040080c010000001 0x10787c0a41011000 :=
  check 9 9 18 0xc182842e0e9aa0cc111a418479e430a0c4d405124060e0479c4de89235825cc140e28d3997207142d6d120697ea0a8583afd7a9f07ea55da10a0bf1767a3f053b49f3751a4084e59f17082c5d0afd5fa842057a90a6a07e9767a8c9365ecd52f47c7b8280ff3d9a84a4fe6796dfa80a57171012e91e1033540616bd6e8102bd41bb40833f91e9604b17182bd2547b2dc14112154ff438b84dc057a8cb767204fcc68390bb4909358f935859fa88af44648d41819f17509833508988af4b92dc147e89b088c64ae44a0d0b52c8123c6f5ea56dd42a9402123d124faf5054d942242ed3740fec12269641af4cb5291a0ee710dd85a0c8d0719aa3285a842650638838a858283a7ce602da953611e9b38a26412540ae5ba5b0409b28d06423881c53e4d3a92a2428309f38c65132557aed1320832fea69b2650b5ea2edd14209b508e3354f8712352b8b98208f449c5132649541c27ce24ab048d5ec150ab5095678cf0294ff3f419422859e83bb4042cd66220a2409ebb4ae8528a2240a9506bd8c841d0a9945c2666a4d4912e51acf09a23b2d8382434b9a9342153598bf50167af57e0832144444632a52fc07590c1d325657a9aa232d071a2857528a58ca0e96bb56aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Offset 69 0x100040080c010000000 0x10787c0a41011001 :=
  check 9 8 21 0x29d0add037656bf11220f5b82a5a7683ec160252919405bb394d891846afd231239fb756a9b026dba3b45c3aa742906bd0b54c833ddb1948c41af54e10b8ca47712c4992fc10b8ca5a715a906bd29d36a90bd46820a8d42d6222e8d4d52b2656a7ea551e3f433ddaa92550504496cf2465ba54906bd5380e2855eafc20dda4c830a34631c4da28ad429ca950817e8d17a175b5a82345e6d0858ea6b0b152a72557b230428855493dfa20a1f5a9db0712a0a74292b054657a12a20e9546cb42351ebd5ab053e7312b8286ec2cb95282e54a4ca32bd4185881bce2b16ecac1bd62375323d90ab50754192a47485a0511405ba06d4192a60c14948304b68593d2b1c477065408ea4cc8e960b60df2b388ee4195c491446923e72dd588389b4831320eab1254993091e5290a77046696716e92a4c90b2b5aaf4112575e876a953f5aaa5362342468d254b64181cd128c96cc6bd0b6234234b6bd8284aa6b434f45b04496e86bd1014145b2f687236e907174854e2941d4aebd3f4106754d4892544ab04b95e9da0bd9aa0e328d04aa9d8208338d2c1e4e211a6d4b49b80a33230793892a4c90a5390680a242566f4491a26d2a8ca02c15e8b908d9a97a26d82404913067217a8329d0a5b52c14416025c80ed4a95c674b106252b97695996cc42e49525a025e83b8a633419321329540537233683b572831f49b4054a046cd52b96c140614aa02574daf47560ad53e7f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Offset 75 0x40000010020300400001 0x40041e1f029040440 :=
  check 9 9 20 0x2944fd3288833a24a126ca510b3794a8f4bddab5084cb5da22c94ac4c16e841dbb1110b47bb4b15a84d842d1e4d9bd2f76ad642950955393f057ccf0b4ac9b3b88d2529b20c8f4b471474eadd04ad1a7533e5a8384a65a714da1695588234ce47cac11e0e404445291a6c6dd48ccf0b11f8488d8081d4fb296e9069b2e206194b0509469da58a540d3212552976880a2251468890ed4a4ee3e9c5013a81a4ee714041c4ee20c2d092353260a2d6b0d0cf5891a02dcb4ce4c92a8d7e826e3f8ecac1366791c344d838c4e5a8588699c714b57f354844be4283a1a957682430b4fccf1d52822e2205d90a228b4c936589db2d02fd169919e8a5c91a3ec34a55aaa419c8f45886b0423d82889559092a8b16d6a0eda89dc446028981e5726395a9245b746e84299e1a8e92a48e1260ac40c1479ce565f90626e4b444ed458a6afd31445093044062694a22dd31ad616304424e612a7324e6f2b2125f9830b13702c6a2673066f0d41e5691a3e13260935162570908f6096280a230d85ad51a7e82fe169590c26b232699d3f0fa449321322b41c675fa2c2425196880984813e858c74fd485011f57e419d4059339de16a5007d86cdcce4b2fe5609a9de466785841a647d19c6f294ed45ad552538296028899cb50634a8d24694ac10a53e87d3a9123297e419165391d48ca52050a16a770a79fc8d1d22c6f33d825b0182a58ea0f55919525f8448fb01254615ac8416252d24ce11f015a811b015aafd163192a60a5616b294452f4251d6ec2d36bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Offset 75 0x10020300400001 0x40040041e1f029040440 :=
  check 9 9 18 0xff0509ac15012daa6bd03fd44a6418469dcf6538b54dc340609c4f677082b063e1dcfe47ad4a72a61a2a41131f5aa2c775ec4c2e51a05c9dce27b1fd6a4d826a8d5cc15194f9da08d3d8e26093647c152a2334344cb94dcb126d7a54cac2d616038ac4f6459430520a1058fa2d6a7692a3aa7c9b95826b5138ad4c12e42556207f3b96c7b255195a94e4dc8e1a0939796c478435628f9ba864dcac0b15fc7dda8e86508980962b52e4952328f26e6b0b29d7b0904acb4ea8294a27cbd2558213eb92a4953882daa44654abd434a78990d02e6629f5e92f54942bf85bf45c842d832352822d0abf096d149544ceaa908b8c8fe4d92a54a95da08342c2d2b25aa92e49526c475823c83066b578c91ea529d7a1fc7b2542daa42561260c2c9b135849164248b08b8fbb50d85a32609cc08b4cd361a05d259fc9b5e92a8f2e56b210b904ac15620c14f9636584a32bd2a686254f6058a34a55e92a54d2d4e6780a73dac4a986a54a50a54a8b1679520da5b53af4b54d8077224ff6f96a32bd020a9596c36967e9ec7e9528b8984a97ab529496aa417b1d96bf519076c856a6e8a97e8fd4641ba9b86826cef0d5a97241d527115225483aa4ed5aa3321a3a6e4305ead4759692a58a1290842562bd2049547858a54f606da6a540da955896a7123d367f046a54bd26d625085e99d372655209b5eac4a18494a0a176aa4b90a176936a52547b90b3e573f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Offset 75 0x10020300400000 0x40041e1f029040441 :=
  check 9 10 19 0xa93f9fa0ef176786ea94a12d44650d5a942a90dd8ea3211aa9658549dd6e9081bac182a7c4a5baa5254a14846ead45aa32a919d2c285722356a10530a7d6e04a98d6a895494b3795842ad4215da8e847af456e2f0503ba462edd7ea943f656a102950650bb63221a99242ed234a52f5195aaa62642c54bf419e85255075494aed142282990328ad9e83a355208942a84063428eb1d44a1a4682154290c750d67aa5da06b42831a1535033d6cde968c6651248144822335a197c6f1fa676791183aa57abf11a0854699d075092a4c97a044c056e469fa41841c1c11d3ea0696b719c8f2782063a88a350b1727223b354ae16041a649e9cc7444c45074daf54add044af61a8fa024689ac0476c84c1529422342b82fe6234cb533072844d85bc85daa5099047a94c6508cf3511e23d4ab78b80ea8338a22993b61a42c06380afce29902b9953234a6d7add278b70715e8da41a2507018c8e8938886ca61621a45d061f23d6edd23485838c5d214ca84e611390d2c2649b84b745e898a6ca54de42ed242374bf445370d4290100e2752ac85da0899bc57574fc8ba1a888de675ea241334d0bda2c45013b65b07080d2d7aa554ad6668b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Offset 85 0x300080c01a00 0x4787c0a0001 :=
  check 8 7 15 0x20a3c8901c51f594281ecde574a9129b0428e4822253609b3796c8b1cc974aacc11e8d4984dd95354a8da23412649a0a4a951b4b38488234ac42328f0f27126c974286f4a88f46c23cc6dd1e4972ec9b435127ea9c29c4a93646b1eae0714d8de59a148d08b8ba24958d85acdc24cda39a34891e442838a1516399264d9126f2551e9f025e535f328952154e25c46cde8b24ca72153604d9056a6d25426e6d5a8de851ed1ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Offset 85 0x300080c01200 0x4787c0a0801 :=
  check 9 8 23 0x18e9b4291a4796611e9f2cc9b44811edd4f91259cdd325c827ebe8909f5994e42d1e4dd8e32a64b92e89707f4f87f5396a8526c1fd3e49d195396a4da24de0fa972248c91aa726c99172b349855031a153e1ba852ed364c87e9bc9f4581fa6c0fca65996a891e44da64a73fc6c22caa237373f9fa5a9364b93226e85116b526e971fe168f2160af273f916b952853856e6a9f26ca78d92632a2447e161fa4153a564d96a9713546d1f53b74c3410379fe3606f3fc6d8e2b8e65f91647818e6b8c9e48b435ba232449e41b58e8d53885a2c932fc9f10a15d2a4d97e4f93327599c49186501e53e5d94e47d14fe892fc8b9ba2e27f13043a9e368b845cfe8952927379aa4a091b74bfa8c3536958237094498c1ba89a894a53a4a3ea6c4f82d51e89529671949c8208d9e53e53a241168f4f811f272aa14952254edd0714a81bd3e7f26cbf2d5125cacc29cf226e8b29c8f2e4c637845acc9512b93ae48d80fb1ba8c4e6e893f936a52b814f1b44cf47131d2901131b9ba3d4e8d0529e64a4694e44c9c08f4f96653a261252cd44fd239e8e292a6cda11ea50919e49726a9c14b1b6ea24044a9e373728a34bf2cc063cf5bb4f91892a147f5fa6c4fcc64d91a3f9264f823d12b52cc715fa2f3512e176b529c9b31cfe0dd9d92f374796618e9b23d2b224974f91727d7f274cc442fc5fa6cda5391e12a8729c6d26c1f49543ad407b949f5264a88fca4bb4d9bc195261327f4d8e65cafe461134992a8559892a6c1551e9307d499728d02a95ce247a368ba544a8733e8d247a6447848e1a6723d3623d2abb6e80ca8d849b4952e441033c2d7e10b32cd51e53a652eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Offset 85 0x2300080c01020 0x4787c0a0201 :=
  check 7 7 17 0x1ea167ed32dd3e09f9b6b67132d364b97226b1b0d38d9254d92e51a3294cfc9509b2567e6993e8d92f273489f04acfd364f9b51a09bafcd3350950d3352149b9f9458dc9d331109b9192e8f97e3f90a468e207f3da6c97368434a836c44bf17e2ed36469464ac8e360e26d10e3f9ecbf23409b3dc8cfa9569ac413735254b94690a28a465b912c1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Offset 85 0x300080c01020 0x204787c0a0201 :=
  check 9 8 21 0xb26905334845a849b2c54a16ea11163fa6d2721cbf9e9b41631f3684664a65a6e4608b85cdd198a88b0cb45a843dac511529f4112610a5458ee4f8ba4aa8471027cb70b9b88ad244d5a66d8fa328db685d2529bc5413f0b2c84dd254226d62a507f4491f5093e5997e28c9f07d589667f1ecc19387d2fc9f2cccb28e324fc176b136c951949c8fb2d360873ea7ca512792a3e9b225a73d2bc6c08b36c2d42468974aa32698fa09543a6411a958da8cb325cfe0da8908ba096260a5c3ea8c4382ecd5165196e0559aa2cb736a842529737860c6cee69a2e44a563e46c42ca28b96ea1234950a1a492a36816f3731a84d38a92e7d4f88b0b7959168da2a59a7c0e3094f92e44a8cb123646516439124b9465ba857e7305bc24a21119aa24792dc974c822e6e6334c08bcd6b64345a254a12b458c477464bf16408b9ac45320e28b508f24f8b32502acad424ca544b87f1dc874c8f20f2b718c8b465422ccf4ba10938a6a448d34d48925e7a4da52ae94b1101173990e6a8592e3a98c552e828c248b2169b2ec551d4de1773f217091e4755b845e7a6326c45c2d1b2dd4aa1127252b742d423c82de4aa13a92a0638ba2cd344c7726d1b52b04da042e36a5458b7308f24f92b4109eb4ca252c44444b714b9fa94ee3dac4fa12a61089608c2389b4b1058a649b28caa26f274652b2c495848b13054a6b088c25325194a0972969277589fc304b1294979ba330b46a3c05d34a9622175426085994a5903ca7cc6c110aa1939a62169745414327318fea548d11222d33e8257094b83c92e459654a510454fb04954451ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Offset 82 0x1800406008401 0x23c3e0501108 :=
  check 7 7 19 0x23616dd1f43c816e773cdb4fa42cd36e91a5909b9fc634f5236e96e22d1a4a92e69c444a5164b8f2126234dd8587418d2e05f249f4794594e4791a5d966fda4811a7b4592e65033935162ecee208aa8527c759a87e91a7b23c751749f4a96ea10853e825c853bd251a59842d2e0ca9325c8d3fa3e518ae776e9a6b1042cd5423c9a60be8b27d1a11a9508dac9dc9f1e5fac1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Offset 82 0x1800406008001 0x23c3e0501508 :=
  check 9 8 20 0x10b4b8ce659664996e3f9b41627f2dcfa0d67f599820deb719ccb3051651cf406f509835d45850a2c971fcda8d042cfe678b8216313f9164c99ccb59851a44b14ab7434d2216e9f07b5b936a11e4d302cca748adcd326c934de4603b96d22b74f8ff3d36832d327926c8b25404d926726d255766593ea13e80a195c54d34fcfd0b1960514fd8d0b609231f7e80fe6785cdd3d4951300fe4699cb79ba4a4d9b4779ec8c458c107d2f9363796e8b8f91acb32ca42841b6169b4648908b5092a4d9128d304b3b692b12b45a84c12540c69f218fe9b464bb7e8524feb32ec45e22085936252591b41509664aa2ca36e8216165907f9bc4465ac44d892a6cda5d92aa10912a87d4d82cc9d193c89b9374f98cb30459b44a5d9829b4654227da73d02c945661f4952d8b31668b1ec22f4f3b8954f96d420a7608459373b25477858fe285672509b6096727135858ff1f37885a7da6fd0854d94623f3716c09b85d3dfa6f1fd162168b1227f26d660ff174ac7d26d2a69b74ae03798d1659936468fe4c88b1fc8d0ae37a6cda69cf429ea1037c7e163fa545f32d1606f658ff4f4d89fa2c7f1bd6651bf40de9142d11459460914593c22622489fc6f2349947e6a08f8fc76574ab74cb1b09ecfd1744e4a2269734d199381a73f8acad2744e8a60822da69f32e52011711699424bcfe4b5313f8acac0d314e9728e2325a9a5660c9d17a6a36050c6cc646895b05964999c7f1ac3051a9f0b13f92e2368d3046f28656952dc06d5087e2e0af178c8fe5ba2e6e03f5166f34e9e3e9632b03ba44b1141a7b064b1b4a45894211b44a84b16e82869e6d13937b051b3749f938a12c4c146cde168f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Offset 82 0x1800416008000 0x23c3e0501109 :=
  check 9 9 20 0x11e55939fb1b489bc932648523465a7c11a6fa7824727234df4f47e364fb1c950429170b9b92a091a44af3f127b5a466f45e36093a9c33a4c9721c95a79bd8e4facc0da6f8f93647d8e0299764e6d2169b98e751ed1e49aec1bd161365147811e8b27d1202aa1c9124e6ac750848cd4fd4a9d411e559a80d695afb1d0d8f884a7d2648a354623c27a639381be36732d84fe362f43a449b08d974932b976399368910e043a45099e8d31b435a626d3e1264793ed32469b4649163a14955380a74893c958682866a5729e373f0714b8214932aab24dd3d421272b4dc9b4a9bc10acb86a7d66c11260e69724d7e538a7659765081327314d2246a9cbf01fe7b234467e27e915fa5665a6ca18d81fd36690d34981fe473f53cbf4d94e7d234c108d538a79bd360ce871bc935fa461a1267d07f5197669a3e3780b67f91cfd368b97f1b11151824e6785a5d7e5d99606fafc9c1952251832c44fa3a91b3f4d9270d05fc451742c7592826d229929e752848d9a8de0cba6a16991be4e8f3b8489776f2371734c7d0bb86a6ca724c26f4549a361ccfa489fc093329566a8892237a3c974a87721c970ce255826f2162169726d2249afc24d220f69346d2a7f59ac44683fc5d263a817cb71b1ec42a5c9313546e928f508126913295c7f1f4853f54604b17a34930937ea8c974594e11f273f410d34b4cfd4291aa71350773aa8cbb29c978f89ac6cbb49c7747a858e09aa84e27ecfc4b849a5d0a3c8ea7f59845c3426ac185a8541051a4d1693a463c8d2a0a227d084a44c725eae478536091688a353eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Offset 82 0x1800406008000 0x23c3f0501109 :=
  check 9 9 20 0x16b067488fa4c9b413e7323cc73a99689976538ca9c85d48cd4021d664bdc66aa12eae427e7a46d8e045a4a6a2aafc9129c21632c723e2a22cf61266508f8489b4896e2a92606f328e661458cebf31c46d8ea73691204fb2ce24d91335025cd51610ea148d8f1f0c71c51e93048ca438a269b926a1368246526d0da8f2249b4353e51916b7608499cd0d26c8f1fc1cd2297042d25228491e99304425324da528692e53846c47cde9b1dcbf1a84bafcca3b1cd22509b410f238f8da3f92e09b4f47d4e60909126c11ec9747b1d6223c31e6a1171f60a7e91a16a121a1425f8a84349a498d72b14d829f29c18e215433d9194e4f8a712624d354593e638a2a107f26ec74990a53ac62a1c406312b4cee478ceb1244a74bd25728d09498e6a93a168d9260aa5d47a461297e994c746d1727c935991a5385d0b32ea4425e4e09f39acc977e824cf68b46a46a1445723f4043ae66a5d7ea9aa11592e656899969b93e8d9128b82458f4d3aacca304f8564bf1f23c1ad3e93518aebe8d29c9b60823e6f94a12888d3498fe8bd740f697698179bd268bb1c9b46c304d337893b4d264bc34194fe07b2ab1c3fa4ca726cda0492a9b5824ba3426cf6137158d83d9dd420f72314ec71ccb924da6469f56295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Offset 85 0x1100082c01080 0x24787c0a0001 :=
  check 7 6 15 0x5f085529fc21e225297a45a7c3f85da4c4bafd1f455625a81cd273515743a77110e2bd4f8fc0bb58a4c0f2bd4991aa53f8456225ec2429e5b1cc979ab04b52953e49d7e530878f8234ff4f529225fc6c1b4812c4bda782ed428897a5adb4b12966e102a16992e08aa4c97a4ac4b508b9292ea527cee08b3aa7c972d57e8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Offset 85 0x3100082c01000 0x24787c0a0081 :=
  check 7 7 16 0x8f0bf9ba2c2248534b044f8236952b9fc29a7c0cf4f40a0290a4ebf4457ab32ec1354d88b4c8534f92e659a62211f211019aa42c126422cfb115ead41a697a7853d36599b481338a68d99608ccdcce69d7d1b4ad3553c46d2a09a9d4cf4f4d92ebb3f8699829525e3e0fe87059a44ce9b24cd329e1273bb4cce4da5d7e095b6c9d25115488ca5d92e3799c4de6a88a331b05a9f57a4ab051eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Offset 85 0x1100082c01000 0x224787c0a0081 :=
  check 9 8 20 0x25426b1f80a4692ad413265928fa8a92ab10a0a66ae8490e458ce49af40d35295ed65e85ec24d32fd32095a24fea5284b121c80c9cce166872650965a0409929a5c4aac412a6f15a940ea9737852a4cfeb302663e3f1bd6a12e4d58812b1137d3d661e42547d8894284a028cad4c104188888ace128098236a6a45af53e7309737884accfe25c3fa94c14fa06ae08d508972856208940a2c93529bc0818ca228923493048a2c6a93a0288acd4a4c9fc42502205321029758afcce182b12d511264671115994a4ca5c16a994392e7f111529829f65cdc6090a12b15045ccf339ac65275894206995e8f211354ce8e0b14bd1d7a5fa771949409f014954a589255e814b254c93c81699fb27a288baf41a68952963110c1284b59aa231502baf53e0c140ccd6217b1102aa251669a04912c54b1911612ebd06f2a8fe8b08988a32d35297614a8122ac1589a66e8f0166a5286833b458b1111528bb58942909fa6091b3b4d898a6c4aac4c12848d438a7a6c0aebd4d8a3a469aa224595d32b5222033cc69ebb4da324cac448e6204c5012baf6cb4f9b9a63791aa53f8a5044d04952854a5d97a8b142465625da1e3e040ac4458fea52d69f414d5474ec4068e9b102232811f4751fd4a4a9620654591a3fa94d33709b5896a24426e768b1dd4a4a8a5349bc232815296ad34784da147f088af69e222574c91eb52a222e8f11e9b2048792a328aac57f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Offset 85 0x1120080c01000 0x24787e0a0001 :=
  check 7 8 12 0x59d05531b08b86a828a82a4da4bcd57250a3404fc9e6b553683391f4f4ba2e13f1b08ba2e36869269959a3ebd013f358aa3e8110a2e5156097e8d5093208b5cc7c8f827e4a8f2ee3626b3b45d734f047d025cda68a94cad4ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Offset 85 0x1100080c01200 0x26787e0a0001 :=
  check 9 8 17 0xc14fcde028cc8c5993e215095c9364a9163391e970b5a1d8245a3611f8daa4732cc9545cfe254b345ca94053e26ec1264891c4974051eb5028b11424b133cdcca47c2aab34b9526740843a2cb1262a923e9b27e361c50109b5aa24b101fac66e80a5d1e09f22e62a92c4424ca975cafc0b384983372051faba521fd360533cd3d095c8ce03054b33478fe5493e59cde3226d1b14a4a92e4c93626c2cd16a548c99256367f0973982ca51959cd195992a4d839c8c8cacc95123a7a6d278da7c183379a8459752e097318ae358da27b054a88a3d6a0cf3702e64f55047a2d3e589533747e6a0feb1499b44082a6374f4d9264fc8c33945252675896a22c673e8be4d8425023a90ab12e51e970ce0849952e679ba2e93887081a7a6c9f8dacd7f2509f6083e972a93049b1358da7d3391827e46c119c8f4b89b03f91f5b8da24405118dacc971199a83ed1d1e9184d9a53ec15a833aa4b511216a514d9264fc8c075a299d5208f9b99d624f96a9708888b408ea3f96a429634f92a021a434a5c7f24c9f9bacd7f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Offset 85 0x1100080c01000 0x26787e0a0201 :=
  check 9 9 21 0x54982cb087549628d00fe8db5d3d3747d624fb4c08f459834fa692b94a36589120222979bd3c9f2dd034d9182c542608ef4d4a494850a2cb1025d1f5f40b047946d359ba3632444097259353e111a6cdd29479b4952e4116814f87f58a426091e08fa6cde2223d727d023d733ba79120a61451e4fd3caf91e892de6e94827681a6a5288cdcb995a35a6a508b4b96613c1dd32a547827d327323d3944414aa1306b29ca1254cac15932d7532bf0774a92e43916609368b805738afd3258cc4a5304a15b91e88ca51b2e4da2532330411e9560ac40db1b1953609b8fadd1b45822e52574f92e25c8b5c87716e18d162792e94972c12c51e54a94fa162951e4a1095588f28f08f529628497e11e774ac9b2fcb1256528d9726d0c19b8153372ed362223c23e9b112e4117294fa845cb051b5283699460a3ca9589f41353e5fa5288869aa49722d290774aa7ce609598a7c9729429636b104a49a9f0eb051e0b6a9511424cb2a4a331256c15ca362a2dc4484d5729f2549b4047d60a341c880add168da6413e872666e95a529980ff23a797f1b22cb734c8f44817e999ba4690a331b5992f1109ba5821e6f4f91a320774a97e876980fb2336a6d824bac61ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Offset 85 0x8100082c01080 0x124787c0a0001 :=
  check 7 8 17 0x242a50279e54a5890abd09da94859ea3428c979f82ed2651cdc973f84bac57e4793e146650339fccab1175225a825cce6345d4a12f33266a51b411b9b9fc9136a664ba9c9f46cd44ae765e91e1ec4962e5ea9cb51252d4d69f36a665fa0f270872454e10ebb4b8ee4596a0bb36a9c9308b8ba94b53f811b55368204a66d5d8d6a7090a067aa51dd1e08149ac57ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Offset 85 0x8100082c01200 0x124787c0a0081 :=
  check 8 7 17 0x1669529414a558ca9c970429b54e8d05ac6d4a4344f56a40a1b1b2c5769b07d4b88cc8c8b8d84dc94b5235194d61a22431a9cb52cc9925c8d2fcfc294b52c4ca0ca7d86937638e61f4202b38d8f644a544084ac6d663e912a5026377a7c6d2737a6cc72b8bb166972244d6362248546d7635a9c4f6469a88163a7e9b3682556351236a72d52703da9ea29aa2431e469b4c9fc93846ce6b52ed621fc554a2854949553844a2c429fc5552840a149508945a949b2c421a812a8895296a1128b4d91a38963533788b07f4cad48d29cb116abb065589129b4ba3c25723ab81167d8390e1a1cc2966a8b1e48d26d1e12b094c484a6d194d58e9f11e22c38a6d1942a6a1369713545a647f1363fa1a85598266633508192a5d624648ca7cb14d41951623cfe4b8479ac7f93a643e81c6671949d1e0fe3684a6d6abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Offset 85 0x8100082c01000 0x124787c0a0281 :=
  check 9 8 18 0x49431a5c11721289bcd3045a6ca269a7c4660e08b31ccc994b89f14d2b9328b25d07485a651a3c25517264cb9aa4a598468bb539666725c6334ca314f909764c833aed4e4692a7f32c28cfe69a7d021124f9ac02bb4cb251485179d9328b13f31812c65163392ecb47cdc1359b9a6579f81169b234df4f17d35031a2ca32366e69a3cb39d80a73fd1e6e989a7358b848e7b512053507953b4cb34cc6c4964614735454bb34e364b834e4b234d519868255233b06d5d92e8737814e91209326b25421d2a489464cb2cbb0b326d0e0959a9262e3ec6c0fb3f4a8ca0d39fc8d352452792a368cc34fe0332b9949912a6f1dcbb04da969a9747840a6c9911b3b9361329b59a44264ca975fac41fd625cc045d4d1f3f928b18dafd0145d3205f9fa549727c08b4f8ff3713786afc97baa64d20ff1b26e9903fc5d0145a24b152832ea6734ec0994b8c5379f85fa64f225425cda9945e128f05a4634d4ecbf4d49f9fc340953fcc5322966a86c6e4e1354d93e692148f11e8da94b11f412f4d34c36322fc4c4f6318e6928fe35a3c8b09947a94434fe5f8194496ba6d22ea69947a6c1f61a459360714da64a547a7da6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Offset 85 0x8100080c01200 0x124787e0a0001 :=
  check 8 8 17 0x20e14e552e47f2649b27c7d91c3404cd3cf67f18e9b2eea213337d444cc99236a33f255078693e0ce19e7e24b3747a0e598f3338ca5c26f3f9383ea7ca926c8f25cb11ee3284849cdf1b025d6280d4cde9fa2e8f04daa49f3891e4ba4b190654a91e4487f52859a7c22ea68f1fd325892e54cde6a1131b0573f897478de4fc9d35022d3e71224b13e966479364bc661ab50a2a2c45a5d525884b9fc9b5989f0435491e8925cb1049994e23f8e6b312eb94289dcdc12e4c9966e11b1ea642cd168d91337464e29ecc411e6b4c963094056a2a80b954a2e624997c48ce65c9169f23cb126c153379591e498fe4da5c116993892e8c93e4d84da648194ace4a095a5e4b4f46d3f2e425cb3338aa9fa373741c12ea927d1b2c4b39b8ab19023d45194392e0a99299d364fa0e49c8e1abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Offset 85 0x8100080c01000 0x124787e0a0201 :=
  check 9 9 18 0x58d440dea92aa341369f5b822e6f3b08dd1e6f174a426e89409524b93636a525c84dd034d91cfd0711ba38812628b1ae6e9497283a3c07d9b95c9b4fd178d96e07f29a252b26ca74084ee364da151e9f69a942fe1245a3269895b4d372fd1947801c67e994dd4d1ed30b7479664a95269cdcda242691c4972c48b071a69b458aa495404fa5c869c5c588d23e953191525cc8c0b352a649a8485ca94b390821299479733f11e4c916a52cc97369622649722c598fa7307d4fae553379e8254892a413f17349175296254cf4425125ca366b3748c4a64608b52a249f13e7d2fc4248b39a366eb706d9fa0e23c23e6e8b45c8d225075281075ccfd0e8d2949b548296367d14a8f2fd172353ed38a822e4a99234b90bf9f96680a8a0bf94cfd1b9389acfc552cc8b2e48754847a6422d3254a249f5bcdc0a695652a2cfd1b2fc6f27e4e1969b28c9390ea927d6f2307d4b9520fa9f2668d23cb32c66e27e8d65c64163259f97e839168091b17e9b224b722d521233e936694fb4e1ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Offset 85 0x100082c01000 0x924787c0a0001 :=
  check 9 8 18 0x27c1fa4736a9c23d3eb918e08f9ea2d7253a841164548da44c753cd572122055b0cf51f5c821e2ab97ecd501425428d2d424b2753a6a08dafe6a69cc4a108f9ac042fd1e8dc256a7ea6491916698f63b899a2d1e006520cd5035b3f99c4fb2c464409fcb50f8ae995210154a33d35a663f96b19285168f9b891c94022cb659d3e8325a5bf537484d38d88dcd507041204fe1427b69a4f25034d173540bf572a50ce479960febf8d824cca5f9fd7217f5346e4e06d8da64a124ca5698499fc1fe364dd1e598234933f23d4e5f92650cd40ff1b4a94249b4e2a54c3f8489accb47a3e812ccbf2d632b113d84817e8b4c963372e4c709940893265627f020512a523c93254fe4f97f21234294ce1169f29ca5478a763c066a1327b05a83fa657e6b1eeb68f2cc496831b938c120e16a6b22d1e9f11a3050a92a9c1fd1e11e5540a62a52ce32bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Offset 85 0x100080c01000 0x924787e0a0001 :=
  check 9 9 18 0xa7ceccb053cf66b1b09ac04feb94a41b53e478ce5381025b368ce47cd427d0a48c8d1a2448f5ba840a67f27e76a58224fe9f8d85b9ec6b2765ba2ca746d7294a0ed30284db4ba688f1293b82dd1e8b1ad215fa026d46c2a4aa34a4259a4e94cf5320d32fd326d039a667b23152a323c5d0a123d0e4cadd621fc6596e18cb713c7f34e528b2149f0599fc9f9ec6c5181973734e6a6d2a516b900feb7458d651cf430517199ba3d4a0a136d34236d321232d7247c066a113351dcd323d828d0a98d93911b9e91a80a9b354a66e11b54cf48d304b79184ed7294a2c9f69a942850e51850a1e524a818d0e7f8d8494ef4b47ac62ab504fc24b929c9a948a92c4c127e3246458c6ca927c3886d4c9120ff375292a588f68f5a84253e4c96294c6c4484051a6d4f97258a3d7e14a0e67d4f9324ac6d1909f2666a52a3c0feb123d272cd32042cd63647972714f821cdb1b54afe4abd05ea3cea0cba9d2d4a63842832e528b52a04a9509350a0aa63647894c55728ca34b308f36926265668caf57e10a9aa52a125422a4d4688d94846e6a8d53ae412a7b9482da7e3614b2ba2ca724c7f5ca95a6fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Offset 85 0x400080c41000 0x14787c0a0001 :=
  check 9 8 19 0xb30167397ea2a835295250c6445d720ae6705c93cae44ce442e428b9fa8552b74548a1088cacb3338e2429fa8caa5da4c8ae90a102714d926b32323b51186888cb572a95e9babf09f082b053f0b4ce1a598f7270216465fa3552508a1478ee3d94a1daa117abf5989f0c13788d4f837a556705464bf058a1d1aa9264dd3984d9530d45c2962ea1484508485367ea154add038a556610abd4ac42e424da56dd2354a548295bb0b235192a5426f15213f054351a409321029b21442a7cb90fd85a3aa95e9babf45c6c8d87ea55821db0d29408fafa965686963050958b9022044ab04b186937234682352b052054220a88a5413f2740a3642c848f11b91ac4a16e8ed11504dd26670d1cddaa9264dd5fa8c52851936216b186a5424eb141a36bd8288dcb408f93c16be91a548ec854211d230955088b1168146cb952c841029b1064da548f58c344188d9c53647826c8b85c841028b33ca51b52af5babb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Offset 85 0x400280c05000 0x14787c0e0001 :=
  check 7 6 13 0x1ba714a9e49722c23705308e2889ba8512e20a415fa1fb051d49546cac47e0b1b4f846d3f27082bf4fa97065a282791e9125c9f93b7546b909327cbd4288acec24cb7234ad1a1d4115256d6311dcac26ceb234652ea906f4891e10a41944632a52d454954681de568d2f4a9464854b8256932a9bc9718ca30839da37191724a84a9f4972465a28e368aa360ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Offset 85 0x400280c01200 0x14787c0e4001 :=
  check 8 8 16 0x5aa6c42d4a8f0fd4f889c654a17efd54852cfc8f0aa3888c9bc834d952b509fc649b52b74204e22156a222b9435192d55249afe6616a9f038ad536529fa95871549666f042a967e1527137a1647838c7d0b4f966838da2c17313205fa8c858a6c18eb7130a55c97e5aa8a86847cc76382cac3e89f3cc2e4e14d88c9cfd2cc4788cacdfa5a852a04b954a2c376220588fd2f5f966a791e67869fb0b0b18686ea050a2d4b14792a9b99a5c152a5255064b840a9413d36b51e48b2167e858c34814d8fa972a65e086aa5064b84aa5cb597ccd093f4be25c1c50610b0b4bac51ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Offset 85 0x400280c01000 0x14787c0e4201 :=
  check 9 8 18 0x2168f037ae54252a0a9fa2c05ca851e33afaed2307eae52946e3e2d51ea31153f6525892d212b52eca3284fd2951e8585898c2c51a7ec14b548c1170547c2d7297047a2c735f847c14dd52a3623d2946c94a364594a84a3422d1e949bab726d0b5a820b1b48a166f2fc23f3f38a165ba2c93a460389160a8a9027d5f96aa309520afd9f85160a968ecdd2864e975ca7c14a9727d1608b8cccd155f97608b9d887081aaced535045b1c4fd27d07198d82356b1102550e391d49f23497b0a3f2d46d722372d1278ea228aa5abf48c23425cba951547546cbb968952356a03acb4fa8b25cb52357eb995aa4252b5216bfa4850bf471464872dc10aa940afe7e04a56a8b97936102a12a4b55fd241025c9532f99845ae48195cfd2e020a672ba0c9f3f8dacc123513a8489d51a42976046d128d2fdb42171540a2213fa89450a838c810719236668108342c457e152752549708da7c51a54752364e59c1442e4e458910452064e3aa2a7d51b757206949d2e4d93ea28a326c9f46843b752a5c84394552711721464ba1c8d549669492a12e54a0e3211689255ba0b946d4482a5425cdea927e4f115a854afc4ac15193744251a1267b09582a22a8a132b0dda2a722560a91a5f0b938255ba5aa13552171948c0cf0b8ca468799a5c27f2b6e88527edd48d025a89b54a8c23e3223c82a552e136a92556a12f3f19c12e678aa0425e7e952d5babb05aa1c9b5491e093c1672952cce60a99fa0d7651c6d630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Offset 85 0x600080c05000 0x147a7c0e0001 :=
  check 8 8 15 0x12b24cba4ca3645a541065d24caa123979d5364ac8b46c6ea26937ea32bb234284ea28469a4d2327d1a049bf68a75154914a812e7137824e5645a37457e9369559b041bc24e5aa12e9461d43ea7c85285ba12b8fa548fc8c8f4449369839b04089a5e5a95214ba8da85fa2360399163f5960934256733c81cd2b2d4552760a4d11093a7e3e7e812b37c551648d7c7349d26a146ae423d260e28f03d9f4aa93379064b847cf625cb41ecde9320c6b46da608fc8d1195a5c6b11f91a8c83097938aa954d34a51319cde214a31cc7b47a4d1ab10968937e8c68c9374104da4d1a42b041332993c444b51a3892a4282558238d7d2688cac25c4dc9d2621a3e8cc8c13b42c7d0610a5737a471b4f808f49ce65a8d00de6b42b052d499761762f4bc9d62bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Offset 85 0x600080c01000 0x147a7c0e4001 :=
  check 9 10 20 0x1ba9758b4cfd49ca3069a4ca5b18de05da86c660a946f7e8e3290459bca58fc6c2c65e5286f0fd60a94b54581dda67ec7d464b44b5828d2ec52962d314afd44d11060a95fb0b4bae40755caeca35091a5a8e2588b13782a75b38c9c60c2cbb3f52e8d81d522a52d5a68f05a812b5924e8a9cc2d8296a366f9385aa3c2dd6a469fabf14b1b458b523e1828d1f4711e4294f30b245112864eb94b818327a29cca50c18a97e8f24e0fd528ed2e5b83f5167d5f96a91ae51b51a7c4ed1e0bfb0cec1fb1f41ae51606e9321c47e5611f95a171552a2da61168d3f50b045c2cfd28eb2b934cdd2c4b504fc2d165191e919a6a58dc5c2dc1368b5bad4bf2e4b19f816ec12c6bf3f95a460b55c92b635142e51a2e40bf1fb18dea7ac4b54ac8da610b4b90b69ac4c14ac176b9519320a33e923451b53958b7425cd38597695895c4572b5035ad65a518a30b751cac9705ba36730b26c854ed829f14625a9f34cc12ed0b5c84b647115450b305394ecbb5a84ad1e6f20d232469723e47aec1823337a3ed34fd3b58a564e28c0c146a7d22b92644f8fa4aad60c14fd6cbb91ad410b439bd2a11f4d9bcbf698ce5d946b18dc34020d4a572dc9e6b45825ce69f2fc3790b4b81ccdf0b4447b4ec9b5a97f0d4fca5938a522cb52fc045a963a4a9bc276b52e4b137c3517a78b55fc2e36b305295e76058c8d7e47a6c47a956a50c88a6d1f0c1529665cbf411785a946f9c820d3e478de5997e21a3e23e9f30d0409b4fa0cdd254ae3291e37b050b1b45821e275b47c2c7534349b3d888d8c58a3c65294933744454a58ae49b172b39584fae4c113960c352985c9d2e0ae47a641069988a6d1911b8f8be97a9448e524790d2168f47e4e8dac576bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Offset 85 0x1400080c01000 0x347a7c0e0001 :=
  check 9 9 18 0x1832746c53c22d02152755ca36949be428ba3ed346449d2e0adc8ccf1b5fa32bd011a8fafa54b947423e9a0b93c94247d7d11459532111717465a60b7949b405137c854a4a52a1734d54b4d195ac54152713052e8d806f939c52e3b9064981d523593287146982b169828ac197a3e4fa5c515622a636909664fc6409b91a1408393ac6c697444ce13354a9281445165cafd7a22c20d36222834bc64163113b9165496ebb49d1b00cf29a88675f98297976979992f27c0fabf4bc9a51582972ee4e49e3723037a5562d35ac3445e364ba5286819532429534123d0d5e97209394aec4a5822e51e49932a5042a049550817d1f94a2c9352c5d0d69bf41dd76094b4d625acbe2a88a4e1831d4453e9980ea9b94ad411d72a104b9bd1f9497242a3647a94097409c48f116b594869831b4d2e8f52a544456a4090a4a8811d5114b94a9f9080b9a6dbd068f1474797f1b0a12c4952d490a965211597a3e5aa84a55cb4e2e04ca2e520bf459a62260ad4b90c14f826622b54b937270975aaed1b34c94824e534f2fd2f4b860a3d2f5d8c1023d2f3bd8ccebb22e1734597a56d38a84aa5cbb05365e772fec66709594b04106bf0e6952e52ed393a36b18685aafc23d4a5150d2e4296768ca431b428c24fa2c1de8a4a847b056a11f2f529724582d4a5b199c9f102c193a5c12e8f4d9168fa360be47c351920c25e3e47c9c47c6d624bc12a7922d032149d1b52aed7add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Offset 85 0x8400080c01000 0x1347a7c0e0001 :=
  check 9 10 20 0x10e45977331555492f47d2e4193f230a99092b29a4cc8454c551769a32a51274292a2ec2670d31c45c7c6f41aa4b327ca58c886c9d431e40bb22d073386c644d854c4d169591e0bb31c9c9b4acb52e0b996aa519054cb68b3309b99a565991949c9b42a5d7ebd0d32e81324da0d76bd25cd304d9b47d3497a69c851744e52242992569f04bcad1a9551444d2e162835da66bd4784ee572734c4ed0e4baa44b86f54a35724ac45e529584ad528ba35732d24252845ae552d38a817ea354cec9785ec8c8f02a57b3f9da467d96972bb04ca3d768f8de4f97e0bb9d97b2d95827d466b4bcbb91c9c1092e5d8b125c831468d145512fcb91bc99548452349928d6e046a563ea325cbf2e42f4eebb9189708b468bb4d8bb4b91e8328e33330469dd0610a8b5181f50e9b0873088b5ca3552d386ad412e955889712ebd45c9f34c48d464292e12e8b699132152a1205145a942956f172c49f14a02254a8b9ecce32136979391abd4784552e9522e08b5da4e5725cd3127aa9a6919235d8aa8190a9434d320e669908992949749d3e49c90a6c9f12eb1265174aad416b3327852d3c52ad49f4b93f08f4d92eb509793936a55daf65225c2669b08f93aec732352ab104666696a2c1ecee4d93f27116d334894c9cb734d2d09b4aac45113311ebb4d92a4f916bd28cfab58688b069c350aa312b4592e51a7d172f4b100af4d27a2e2e09745b4d2724e42589765ea957249c23e855191ab926c952658edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Offset 85 0x400080c01000 0x9347a7c0e0001 :=
  check 9 10 20 0x134ea51a0c6cb95faa40994fcad7e6396669a844581be3755455526097269915232a909369ae58e8d0750eab9215460bb699375f5082532b3a90ac11218aae4994f869a1411ea327d02c1264176754d91a4c92e608878da72b18688123c13f978fcea27a6c2be8d8a85b1f489205213ab04176a125d024f915095d7e2a93a36a125d1a21447a052324c49824d1b15458b68da85a6b92658edd023aed624c820516bf548f226c1c6364b84da5d1963a1aa92ec31e5a2fe3686966b108b4b845a5cbf549362fc25cb6a926d02389ba13297019d0e9b6e92e4c952bb31d634532847a6c60a7cb32fc47e32091a6c8b33c6d7e63aa4469fa4d9522130d204c123e4e1028323d764f858a34fd26ca93758e973a863a4e4da3431c24e4e9fa0d139d92e91a131902f9732b4b83f4dea926c8151c9f8dafc090b064ec725d3edd42af42cd425491a04a5173b7ecfe3203cadd4616f3f459768dc842ec97318216368b102bb25d368caf5ba25689d1489a3c89976b926529046cac5f3e9069fa264fe362632b2ec8b103215caa5a6a50815e83765a7ea326b06ec34b97ec7d0616f2d5f816f2141a3cb989a860834cadca12f423e760457ea425ba0294a0c5b6ea2aa524c1fb59428a95aa2abf998238b6fd4341528d99afd2308aca65a08f9497f338697252ad54625ab5052bf5065e96a58b744353f2305ebf50a4356a8a9babf8d80a94aa4d42fd024d3f194292a54af51508d8a8952157a0afc55168d3f542dd63818e99a6ccc294be0958a82554b153f572869525f49852ca45296ab9434c703f52a813b843646b53f42d572a52fa8e3e116b524cdd2c57f2b1ec10afd2550d454a92d4a59f8a95fc6da717 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Offset 85 0x3000280c01000 0x54787c0a0001 :=
  check 9 8 19 0x22d1b0bf29e17f2f45aa24aa5e6607f4db75058daccbb08b4b811edd48c9c82c6d3e5bae4234de4a81a50a46a6cb38d86d12add25e4e5c816d146922d2f32cb323c4be369f071a2a5c2ce3645848cce734ba242ce366591e9534e420d2dd08b6ea24cb234bb017f3759ccd0e5e822e8b334491a97048e36872f50a9f2e44cd27a6a5622b503a934ce244814451a083919671b07548a5d1d2ee3211b599bcb927c9702b9468a12733a374591a332112f99a364f8da908aa4d9764a91a8cc456a102672425151d5997244a2c1f5161213ad147d23481474ce975f91b07d3a90e9f2449524c22641a06c211ab5216224a8752d49590a241123d1448d4851920cea2352a29a5c4687d90c55a6a90bf9389507d4a92e5fc9dba91966031a14812357e37a5e4d826e9e772f51e8988506f3eb74b52a4835dccc4685f9de469ba0a0ee8f07795906bf26d2e0ee7f08d3b97a976ec9cce16a8d046a1c7625f2326add23cee9504be0a6f919065992f037cee5ebb26a7f23cb56e91a8fa6e3624e774bcbf2148f885115214c6815fa5c16a87469264baa40fb153f8de938970692452e499965e8fa55a6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Offset 85 0x801000280c01000 0x254787c0a0001 :=
  check 8 7 15 0x20d2eb52cc112756988920d6aa91434f8526ae4d19d525b9769790e59a84029d2cead32fe824282fd66973757a44c48d7693b7422c9f3e906d352845cbc6eaed2704bc9aa93a9ba27d4a5da26d35099681045a94a18ca4e0cea504f9c57b2717abb22dba06ea7d6b4525427e22a569a3c07f4db7566246d32cd5247c9db4d23053d367f5e92a47916dd5284fd0d1909f26acc8f47c176773aa9542464294fe5493e4ad3c466c71f11f54848e5e37a1c7520d420c6b34f9cc17a678ca3d6b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Offset 85 0x1000280c01000 0x80254787c0a0001 :=
  check 9 9 18 0x84a045309582ae49b02e65e973b845a84dd5f937330b14b884c9d3e549fa4a82672359c25254086ec9513414fd2951e116dd27ca93f505047a95053b9fa5fa5d72bd08b0ea0da8547b4d7e39a3617169c55094642626ecdda68f143368256866d4da331b5a85fc24dd0955a9ba4690e82a5c2d523368bf1b22d72097996133710982ae4bf2044b84265e975c97f33044cdd2a09b439b5194ce5e043a146d1dd424a9cc286324dad53f1b59893d1416169cdd4258c552546425e4e09b378aa4a8ca040a18ea266e8ca4a5984662a91a7c8ccbd0e9da3f1b01dd425f9d646459664b92a5aae4fd54889c24fd27c338bb093afd6259a329727e133705dc4e121624fcde4e7ea4a8f2a43764e1ba81414bf2a52eb90b34a83facc6d48c952e53e47952084a6c8331184a92c56a2c4b791e9b6ec6d7b350dd0b56eb4d2325d421a715494fd5496212f275ea666596651c4257abb49c5292707d50c555258a12d33f5020974aaec4552a0974aa354ad32fc0915296b2769892a4e975ed151e050acc8f1d4a9af9bcbd06f54afc11532a54812cc1d4e60b1329124b5999c0ea651cd6652b2cde22aa129abd4780ceb31f9948f5fa5c4994a2844156b091e52e2942d6123ca5d7a01dc256a12e9523d7a73204bf4f9532706e9fd7a22d420565f4a8455425aa551ebb02f8fe3f425625a94a09193a94b54786eadc1d57f1518d0912747a943a9094794a4aad53e11a22b4d2dd4238a7d2f27649d3e06333c5418cce9727d7e8154b4e6e1428f2dcb306f23cbd9b9ba5f99697052613378a9ba1631513eb52f41f53edd2fca93f81f66e7315f6e9964260a5a97e9f105848f252af4a94bc9c1fa8f50a465a9235494a6eaed732b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Offset 85 0x1020080c01000 0x547a7c0a0001 :=
  check 9 11 19 0x50c969641a944ad824b849a3d292e4995d80a192d2d171b09747996182b95dcad4a4da540349fd829b1dc0832bd0cff178d8e64b8a511d95b04cf0cf489356094b1b12a10735608f29722d729f09b4a820d2a52ae52993802ca2d4b4b2e473a798241c942e52a50820d227f22d4a67c5d2f8dacc0e2cf9a893136951e58224ec11c48509f41c6d665d841c6c1173fc6d064ba5625d1ec152972bd019e4ab327e364b88b95c22e65a0a9248a65522a5728688da2c20a974fae499097488b75c8172cf48943354050d8daa51a02e53e4dc6e6aa39266d02e4e3354f824a5ccc4718da1b3554b3c4d8084c5e6b1b4349332a6516938feb30262939499532429522a57247a5d7abf01d51e734f92727c75093cd4ca12b939960a4d84a6367f25d0940a55665d81d4815dcad17084a052e45822d023accd27948414df4f8dacd4205332a0485040c6d1608b9aa0566a120a03fa366a8294d828490510560a346d4252e45a7d7210ab3047c5caa26329414f220c1234b8ba4eb38d9fc8d92908fa7c6e2e9593e8f86f20b1727d2b42a2c458cb95a4e972ed4add043426a3ca68d4f88d2040c6b94091a8f22c990246528d2656e4292a8d9029f02453eb794897a1cbf24cb75c8ce4cc5d420dd50c7c8f2352508b6084165ec15c8fe40824e9f6107d31a0ab9478284a68123d3f2b05093d16116a120d022b88b045656533f88a9fd1650add728dc5d4ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Offset 85 0x101200080c01000 0x567a7c0a0001 :=
  check 9 8 18 0x1634f0429be82142cf2e4a59b82850a739797edd1014c85f9333753d294964603fd3c9b19d3728d054abd02eb3d722854a5a84d9b489465824c814315b097f370cf9297f276e89f0bf4fb3cdd022d6a892ce6e4da3e679ba7108526d2a0b3429cc8f2ecb54cac4a509b478fe8f84d9fc955299e234a1a6cb32548901fd4a69174712b8c24a912834fb057b350cf05d45a8495264c14688adb56a5982859eb92d4b108acdec24497edd04fd05121829f264dd47af66a23c8306094d7a469123b80ee7d5ed0c4e4af01106c12453e17a41d0cdd2c491599fc5a9426e8fe59a728a880c74bd20cdd3281fd666797247d2c833b842d0501285128b34d4b1710a49d2a0fe182654ab74bf17e995e891a649b47c8f13226e4612a6f59c0422d36c15a9760bf3fb740bfaa8e50f232ec37867c9c6f47cfe4696a60828a7797b74b55da6c11748cd6c291a8a097cd5bb6133c6f3b93695589721228d08b38a02bd0369c6a297839c0566b501373542912835e823e9e4da156a4a9225cb053f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Offset 85 0x1200080c01000 0x100567a7c0a0001 :=
  check 9 8 20 0x5cb0418335a797258a5eb3023d9ea12c4c197972bb45c6e846a7ca6a54dd95a261832b58b4c5982c66eb3060cdcb1a1926bd3982f6c3495c91e24c47c6092e951828f26ccf58af5760dda29732b69a2f091320e6b132cb533cbb9b9a608d4b8ff5f244b134d720699b582a52d4b112e0d336b04a1529765a9634d514994793618244d627f19e6094ab934e2e25c730bf9bc241fd4a6e836a3c47c8d419967f14a97299124db0408d47add8252a4ad308a8b5608f337375424a860ad438848a952a92b4d1e11d2cd048e865d352e5a8e6c1424dd5ccac6e9250dd92b04bf4ad095c9a7174f806f3f8e75d32c65a7c52b3cb72fe6e6d0674b94a295228084892a7f25c8360b745284ab05096ea3a1fc9f39cad1712e107356ea3a5292ab959852ae5290595284bafc935893e59d4418cb32fe6e9299c9b85fcdccf26c952656309031aed06449664fa5e4d89b2c49727d1ec109f3c833d04b1033994fe4fb066e55d095c858cd49329424aa5af93e8ea8ac147cac0c1529fd2b494bf2d51f175e89726423cb34c93623d2e17a6704d99d124caccb748e02b51352789728add2f4ee32cb759a2e0d2b50b53f97f230a2cd6a29496edd12e48acc58d324699e28b5191847d4526bd33ac49f2e44056a24c0bfb592cee972dd62d3022506bd4b893020d268f4292abd1b5625c81275f37a5c26d0a5e962489264a9fd665b859a1416f1d47a349732cbd25434d1e5c96e8ecac8308d5b97a4ba249b4fb061b27 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Offset 85 0x1000080c01000 0x767a7c0a0001 :=
  check 9 10 17 0xd346aa4c12640cf90ae51b919668ba941a73536a2212e60ae5590ce48c972ce4e5d91699045845afd664bd15331186ad446cfe21b1b49c9f549365c8044a7cb3abcde4e99cd52103eaa4ce4f9730d4b97608f1fc9f52d4412e8f4bd1309077047a654a60c5d238da6b250918c14b944fa4a93e48e229a9329cc356a43426aa48f26c262b54c9365983ba64592345563a92aa6367f0b38691e5c833e1b652d48d475118da2c49e6a03accd663299cb5868a95c807f98a666eb547a5d7ebd04fcd56a2540f2bb49e4259a95023282d4e61829727d7a1cd672745c2d62e5f8cb099b8c1036a656a48b4c0a5b0a2e671709aa5d4a05fad4c73793a124f976bd1425e88b17a45a5d4a5d96b2147817eb54cacc16645d174b529825dc745285da6e4208b2669633d76a58eaf5118d88d24e03d3aa044ba54c159af4bb05b9de4e4584ce427d4d57a88ad61add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Offset 85 0x20080c01000 0x154787c0a0001 :=
  check 8 9 16 0xc16391e651de6a54a34b30a54798e2a663a0d7b19018e9559a04b79a8c74c8b915347850cd5722da2d4add00fe814ab045ca84a79a81824545cd5252554a4cb4c285521432b63816d52655e82f67e4f2cc152852f67f450a38b94a8f05ed1d2e59982c78c80a59c995033f3052b0a15c94ec769c745e848accbd2a412e9554966a15ca36045cfd02a10b39599e091508fa6794a46cfe36a923c116475295223d2ebd8c847a95a6ed14252849cfe5d04199e7ea12641436f454ba19e6793a5ea529ccb5981fd829508fd2d16a52eca75e93f04ba945e53a54870c153af51e28ca5095a95825090e9509713f9aa850a04bb04fe5d0de4bcad2a28853c6d4ab32f57212ebd01065d32acca34ab0499126256973743ba34515c92f5d81bd272f5994e8ca858f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Offset 85 0x80080c01000 0x156787c0a0001 :=
  check 9 8 18 0x3ec356aa9374c7060c152e639526784360a7f2a63690a128baf45a88eb75058b8dd0835496a938fe8bcdc1ed2e45ae57a09582a8c24f114c8eab533c132b52f64e99976459a68aa3aa9868146c11b60a889ba952f58e05aa5e22679830d054c8d2e25c4baa4951850946cbb3056abd049d4b358b99e26493a94bb5e98edd4540952bb05463741fc9793af54b05b099423552699824c890c754a03dc8e965da5d7a093c8cc19ac3411ebd969232ce1b114556a12146d4a609431d21a14abb22c3fc6c8d2057a63c4423d1669c5dba2ed1b04c9470d96a2a1a6a363c7d1707f5ea2e659768d82467f2ed2eb50dd2ba8c4cace1a176a114695264bd63c9e0a77024f2346c3411f4b86a6e69ad4c7284295166994263b766a11a25a8d48cb35ac3424f355a811e973ead5352565abd03eaf56a26b275294663b7622176a102a4eb2d4baf40a12966e8b908a163a1a5ea36dd8e814a7f25d1e5d8ca59af5170214a91a25c254fe4baccbb5e82ee4e9728c21eb6609468f5ac351582905374bd01ba57519ad2a548975e9672717a9094254c6c294ee54aed9e89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Offset 85 0x200080c05000 0x15e787c0a0001 :=
  check 8 10 18 0x5f049cd51e8fb04047a4e6ac150ae4991064c91e51a3a6092e08f3f92c6b4749349c6d9583fc6d2b1ac933b829e7e838cac412f11588162831b6c27f284a39a8c1049a148f3fac49928ca11c64e212b12e51a02d8d72d43ac5a60c19ba3c1728daecbc1b51f274fc58982d39585705d9764e46a849907f5d91e4acbb4b9261266d20d8291ac4ee9508d4751e4bc2367f3a926954656621423e7569a4ea35c9320ae49a3e5dcd420d762ba3e95c9d42dd0993f846cfe322648fa5e5d90b231094692a25576438b642a5c24d2a8d8954b847a4c9546b0562bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Offset 85 0x200080c01200 0x15e787c0a4001 :=
  check 8 8 17 0x5cd0c08938d2d1e539ac0895a982528cd1e59cac1235994b5f328da8c9124c94e479ec4dd1e10ab149cc103d2ba252b5996a0b519a3d320146ef3fa898c10a5149d12b352814ab9b094c8953c6c4780fe8938a55665c852ca2608b73f4bd1f52a2c23d16091cfcb74b4acfe0fec10655cac4a71e48b4682ce564596b3709acad6259ae61250c04b529966e04c9fc5e4b4797259cac1828d1febe4c846562651dcb67b93a5c0caa54991e4c94e23c1952645a94b525c4bac6322129927ea725205788a2ccf8da9423c1552a65466c22544ba3d1b1ee561829524c8f3bac4febb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Offset 85 0x200080c01000 0x15e787c0a4201 :=
  check 9 9 18 0x8593ae5baa311e0e3495198208d8fd2c3063e47a7e2d8de91a5e95c9cbb4bad41a6a33d82d9fd1f2ed2e12e4cad40fe4ba34edaf97697c9e461228d608196573fa649105d896de97051986c25dc6dba67ac408d51b04899b9ba69846b04dd5c830636a322203bcfc9f2d51911304bb4bad61a52a2c4254652c52a2ca3479a61a6b128c51b04cf295721a64b897349761827f182d325d22b11820fe711064cc44bb34cb93056a1828f08d3da5d1b0838daec21c973da36d3589dc25d6a8929e1a0b98a847cdd2f3f096c8d82479da4994aa324a0c196dbd76978304fe14aa367a5e5dcde37350a55ca1a678369323056a3c8cd1e182a507f5ac343054a52d6a3ca2a8f0c13dae48887f589426794a3c9b52e0c19ba3c0b124d7cd6499fc975d82e4a59b9fc1827f65a3d0d0a56795c9951c9c14ac1478c12c65e8b83fb04b122823582a32c4e2d395a541830d4a9425281ed2a7f2dd721bc48cb645cfd2e14f2f4fcb5086974934a821a7b32cca9558849895cddba655296a0792448396a54dd295727f93821d6ca746437b3c4bce28b048cb4dd9aa1a49e564496a2540cf3f9ab751d49d4a539fe36b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Offset 85 0x80c01000 0x17e787c0a0001 :=
  check 8 8 17 0x137a0ad4205421534b846a5ca15a94626f2d5c9026ed7c034e5f5f219463daed427595a5446825d1a772541de2a91a56d3589ba1fc0634a9175fa89c4224ee4aa8c9586998d2a51ac56b0d33c067c666aa0a842d52a7f8d81c5425c8ee8745919043ad4ca8697231cfcb152d2eb30a79a83fac56a6e916204464f627f2b49d6a4594e632ecb304acad624794e0dab129cf61630d137588f28f20576599fd2ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Offset 85 0x10200c11000 0x78fc0a0001 :=
  check 8 8 17 0xfec907f438dd51ad4a514606951ca47f3fd1b5a99210f1b589dc6e84e9fc736492e0813fd5c7b3fd6a52a240894a9b6364153a8c844a55055c90b01c50e4aa34624eae52e031a24953c9baa551a7c01c4a33f3fc853542d6a53897c841295a92f513f84656a778acfcb941c8d27d460a74b8fc12ab5244ee49890ad52e242974ecbc4a89ea8d6a4e8146dda893a43589728f11a06528a8d6a4e9725889dcf4934aa4a0aa33a8c255ba1baa324d239fac4ee7f04ea9cfe51a7e4e2540fe874aac49f02c4ca6d275024aa9c374ae071209940e26542902b53b92a8393ea38dc3408550a2a3fcfc08590cfd1e7fac5075194af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Offset 81 0x10200c050001 0x78fc0b00010 :=
  check 9 9 19 0xd6d3466420953594ed32a62a14a54c851506542ac47b92a86152b929c54a54dd2362211aa9294262a588a54529054a93ab9325fa4544451a22b19234f64ba9c2e4e254aee4617287053a24953d9764395d238d81e5fa952248d0f611aa92c4d64bcecbb8397c3262a8ca1a9684a622494ec754146ba780f285589924e94a40c6419e728d1055382947e95358a6408ee88b4c14b114aa3240bf67e4850d21ad32742960a34e2a4ea1b250c98abf41a67d5293a6497229f3f34e2a09d58ce61b4993894a94b92ec79324a78d824ab97e87793a875b29e3293a11a71589926b071af83cd7d72bb46e0e8f1021a4611e4fa1158398d1134c7548d1b448468f26b25cd34a852c644665a9708c98e8ed311b3e8e23aa0e35a25520815293b194450708993a5615e0e88b74071969f45e9746d7264a7cb7976255923291a6e890a2a33953494a4571cc9b095469365397238aee464a4466824096298c550d082d5ea32350d2b8392107b4a8fa529732902da74915386ea6d4a699625709b5dc1e36ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Offset 81 0x10200c010009 0x78fc0b40010 :=
  check 9 7 17 0x7d8a91287294285199fc1c2862a22aa14948521e0e48ca5a4f150bf7cc1d214465209594a42418d9cc5087cc54fa4494a5a890c4c5f87ec65213e91a5aa5ca52244ae32089bf49f3f5091269c569223297038d867ea126c8913f8a90a7cafe0e8111b90890c551311b41cc73d4a85ac6d1323721253153e54208aa264683ce52f46c115a494e7d1c4b59fa6b29050cb60e90a36758cbfc1633b4ba4613b9f93cbf8391208528a24972551113f4492a91a22b5494c99080a79d9f4959f9932b0b13ec9448963078a8448fa0fa44d1e0e53a1e370d03fa0e6909f2062a3892b290818aa1cfa254889f433a054a0ce091c948b1543cfc4564a8d9154960e751269550849e0e96a24103151550d4488aa04611c52e509f4284ea955f8222713fa5c752842373f48d11434e20bf474554287055632a4d85354092b88a1a892556ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Offset 79 0x408030040005 0x1e3f02d00060 :=
  check 8 7 16 0x21526718c97c10a759fc1c891262427144a0f0509d4484364f21204714ab241249d3c9020be9d184ff46c816991a11997a228db4c8d4480ef2b8a9157fd2c15e571b4450723d2a08990c14814442260a47a4ed3234ff6ea9409d9fafcd346cbe8395986886cbd076e88d0839ae7e8aa364297d271fc3fc629734c90a221a70d41ce241d02dd4aad452a4644a2283a3693820a71a4a0e409f4954b8828eb1941d1544481255275f888cb51b41c9549d6a22a7f22b276e8488978ccb42ac55253f51b9a91546d0701f4ab514c64edd25e1ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Offset 79 0x408030040004 0x1e3f02d00061 :=
  check 9 7 20 0x4dc6d3f0712190e8534cca1519290446e2add464829fed33eac41a6dd23611f1b34cea711ec46ce2b12fd0a2631b097c867f271fc93b4d074451944ad42253a10e7d23d620e689454dd5a888ad51b5c82754e8925cb12e47d2141464e64c95233fc0fab193823d6b211f4ff2fda606ea9cb52797f214e9732fa4838a9cb92fc5896a2d573150fe5f9727b3fc19c88ae56a4e94e890a79a9a61732546cfe2231346d1e7fb74ae0b99391b3f042ac4b92196a3393d8da3d1509b93afcff83a040584ba7547a5325508508fb3f06542893994dd41cfa4dc35621216ea3c9b22483bfd4a04557e8f4a50726e4aa1050c567e214454ca6e9f471869157fac411f253e847c1d113fdbaa53b9350a7a2c9c4e84ec95625fc34ff0929f56226d424494a69c54242b19fc441630d4797f0740be47f811ebb7ea4e42c960e09b94bf62209fa96224097f63244929faa114298922c9098d2d112edfa938feb98a83769e3f49d254bc29682753fc1e57264a7a50976529a6a79153fdbb294c4375153268e8280eb436e9fca1a78939ed1529452bf4893747f9f8399ecbb26c3ca942056a52b74244a1a1c152d7f95c3b842aec434785aa6c8d7fc1e361126ec1404bd24e32f82852b749b4be2250a272904f3f83760a571ba7f18e7eaba2669a5f1b04e89369cbd2b82898cd4793249b224a534c7d8da2aff9082454a24e9d89c9409b7fc8e5a9f91f07445f20bf90a6269224912051b0912065625e934481ee5e254d89d04ea264f210c64853a9fa057ec908d9f91e8da0a4e8be698fe139468ae88a3731018cbf313b8f64492e69416b22426923424e5534e7283a05115fad40899cad5054949793a3683ae61a95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Offset 81 0x30200c010000 0x78fc0b00011 :=
  check 9 9 19 0x4148784c6ae738d825d3a7d4c5155f883ca51b12f98a2a4b9028f21576a103ca5e528d939216971fd1ea521e13b074b97e25c17705a490298a52a12fc49d1b82a751eb904bd0b69a14975093a20b1b25d7222a6d0a153a0f1b0324e31b539fca50a1528414f27314c635ca5c23e2a85842a849d0a1989b54e4b84d9e49552b4e569f04bcad224393a094a9c874093b3f8c97e88813b1340c95352fc43d2627f0709d3eafd131dd2e8da325d9367550825d0243cfc29d22050afd13b0cfd2b8aa3444626a5275720975f825d031321c9f3267e4a4514ec9404bc4cbf4a67e95c96c202ea769294a5cbf509227512950a5511388256bba299c20d07a0a2295c6c14197c3d1b9292a4959e9a94a9d42aa41a70b9899e0739ac6d0f4ad4e839764a5520829767ea70f25d92ea503c9ccf643cbb8387324aa92449f2ed9e718c8679cc970814b82832b92a1636a70814b9220869747976a504c656a72fce66992e9d4a83da74a913a5488f5390633c1e51e5390682a74a921ce71b091067a55225f9cd274e925454a52fd530f0633c91e24a5d2fc792953a539520cf3ca94a9409224fa5d72bd20a09f9fc6d7a25d5264a1e83882a744c54e0e2a78290e40af4bb07b5391e494a782a94a98c824f1982a740973cd2481a093e4794ea50a5408e2a93e905027f0f3da2a4bcac9b53898c1d1525c9b4fa22bd222a9115889021024334d2e0d3859848147a952a053c64f6972349f036c6d3e468ca4ea1c44483a3cbb529524fa544f92e0ca971ed3a5e84ae7e8d025e7f6195a32a588c1572c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Offset 71 0x1040803004000001 0x9e3f02c0004400 :=
  check 8 7 16 0x295f30f093a749b8290e26ca587af48d90f0a0c153a8dc9c8d4a810585a55621229f173052fcb14ec9c13d3e4aa4f1b8682564e4eac5f27312f8c807197ac49d2f61b5b17206397d257a275f217e4eac4bd2d46786c2e4e87a5c0b9859d481235420e34d5881c5364aad48d8a89dd3693a0a4aa1646ac61a4f496a4eb17c89b12b254f985a4e86887a3685388974dac57abb09f8acd685813616122858e3274e53a4bc157201564e912346d5367a6b095374d624b2b37495526168dc154a5d82773f3e49d0276be7121c351b4564ea1d6c123274a90d1c5252f4952153a3c9ac254e24151a8caec2f65604e60b5f95c9492be4273054ec364e8ac2d62c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Offset 71 0x20040803004000001 0x109e3f02c0004400 :=
  check 8 9 18 0x3e52a7f0449acc62453ed301219bb4d0b35b76ea3690b4ab1c970974a93e02353f2b4aa0a53d658eb904319d2e454369216eb4d3e52ad45a8778d92e09dc3cbba9a1a8d9216e97217f21a19fc04bced730f95a1b0b2352a2764edba43a170f0974aaed0d7c90b4645d52a52a366f09521a5c8ca0d432347963ac413e83398836383cac57614e730a533c3c29d0658b1c53aec978c85dad4c70975c84120d7625d8eb127e162330f16abb25cc704399e1e12eb15d98edd4949f4d88510a48a3649841636851e49144a7c23285448fa6ea94bb25da6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Offset 71 0x400040803004000001 0x2109e3f02c0004400 :=
  check 8 7 18 0x6e8194fa5a95d626493a9b29c07f64a9cb59e93a528d31cc3fac4a53b8b501ec827d93a6a468cab134ca78682ae7ba6d1c18e628aa9c8d020a71369954e18c1ee86c9235625c822a9895cc6b15a8f27f07f8a8da3a91a67aec8a91522a9fb254e1fd4a5a93ad395a5408aad6b62f3689d5388aad47929d9e11550a1a6d12aa50a54890a4e8e6a769a7c5c89098d4a19e8520c79538574d92b232b148428f35218b94f99e5398c16b751b69a1e4b54659e989066e9c4e61c4204da6ea9d1906f58a6ccf5d88712b39a74951053e838a14632747944a7c10544a333f4ac829092aa52eda6bd1155894a2c4a5254fe0feb12349527485538b92c57644814e4e9ee7f392ec2c61a5ca331526c12169ce49f82a2a58a95274c48217359038a9ca53da54790959c54e5d94b053685c963472ec4fa9d06c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Offset 71 0x40803004000001 0x42109e3f02c0004400 :=
  check 9 9 19 0x15182a1a8cc851508cc857a04566f2b4ac2d19509360973ba152d1f505087858fe82a547912f4b83cc84e224536bd58aec0b19dc86322433f8a9368284d49b2964305137159b84a82f6576f3e56282cb52185b1c31cf92fe16898972ed7a03e4e72b4ea9c4de72a52ec2ee268593ea19083ca5421482a532427e42104a5255372fc797ca862ad329a162b98a80c6975890a69dbd7e9e8ee2431542c5394a82b4d3e8982968b21254bf051d424ed14bb1300babb5094ad3a296217e58cac9f4ec2df28c896c543e6570b4642c6162c57e9e8ee4d85c98c9b369068ca5c256b19baec0bf7c94a6ec2d194553e5db4d7a0a5589f4afc840c9af90e424d9a715115959a64d81e53ebd2941e656b1326430b15f9f848cd61609b6ed7e43056388509b6eb4c6725cbb0c74fae4c920a2e57e489369d1218a8954b976859f26e93625c4ace6bd26cc74eac61b27162284a50194babb5089fa84c94554e0a13d92f4d5892952cac22a412e54209393c9da4d3562bf4a87113f3890242a9cbb26c18e2a6e9364e8ac9724320c794bac4d32957a274b909548a94c920414aa73e9724a9762b2432766a2f42e57a97274a585ac58f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Offset 71 0x1040803004000000 0x9e3f02c0004401 :=
  check 9 8 18 0x7fa4cb18caa42b2b954a565e93658929464b17faec4157a495525d8379fe9758b1c5f85ac34f9082c3572dd4f9064944c65e2d52a09d4090d630d06f58be52b094be47ebf09d829523c92b5f9f24aa7d2e12b0d2f49b5d86f12e20a6ea457a54a7cbb63c9c50816aa95dcfccf43831d2aff4346f2c53617b05254b52a4cf4fc6c097c350ea90bd8cac4bf376aa2c493af426d7e1272b244bd33cbb97a22a931e4a0c986aa51b2841532b3997a2a4b15da4c2c576970c75488dac5765f92667a6d2a2a4a10bd33a6c730955da5c835ac3c0bd4d99e362c426d6a58c3424d624d97ef91274e9365f962bd8788785f98d7b19254f926c04a90d625ac36b6162811dcbd49c9d2e0de971ad8e7b21a1fe950a986ac5055d827cab3f638f92a4bd20a254a927cbd929ba8ca74bb09f488935896a2fc4aac49d1bc9f4b8975dc341367909598922bd2a53e9f976c79385fa4c9b09b5e8b1d047354897c9458af6327ca7426d6a049a46763b1ccbb274813e5525e825ce327234a958c340494cea59e9acbb4d9624bb1e1e1479faa4879fe256563799ea9af49f0ae152835db1c20abd4f93a0bba3a1d5221ebb58c363685 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Offset 66 0x400810060080000001 0x213c7e05800088020 :=
  check 8 8 14 0x4dcdd2a3e826d4a5aa05ba12e4d99e1abb06eaf4a5a18a1a95365048954a16c70859524dcdd760ff376981a69f6e92abd2a4b163c542d52a1c4dd2549b5e952272d304d994a9aba548105ed8d6219e735493652c9426d6a294a75eb766e106a92940f2dd5290e9b02267b2b466761528926d7aa725d8f0f11982882b758e4099e21e95036b4ce23fa7ca55a882b1c063906873d4c4fe952956216a9504696b3f369362d59e44c34834655219f0d3747934d191ecb10c7538a710544c353e5d92a4909b2567a5aa3252c3d7b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Offset 66 0x810060080000001 0x4213c7e05800088020 :=
  check 9 9 19 0x2f88a99ea15497a870a1678cf5e96a8c94a9f2546992b5493a5898e6e97a388a50b19f9fec721ca98c8a12a4bd17a791229544a9c5490e4a93e1babd2a4c92958e9b0b14a8a902f9956254886b3d155a8de6ea540cf298ef254647354a850e2841dd7a892944954a7f07939b3d3e02f5fe4369d1c1956a549fc2a4fecf063c154a5a8ca50aed36089549bca11a70512b8a9364f86997a7d528e2152671cc9f26d9e91a4f2504daf495a094240a42dd0a57f87d6393f54c654e989040d34ea9d021fc194feb128439a9c4381a5361f33d6a3c942bb4a8cf08c97ce669ad48912582a953e24b05082a9cf2a5254c90f61ed2a488829bd4e5d94ab16389d1255292a6796a9f2ec1f632073a1b3ce2a70cf5386ec3d6a4f9123a94a9b5e95c439424aa56639364f8136959acc4dd234a92862a1635114e256955894b25224dd2860a0ce9b04aa1d2240aa41a61159caa56a82a1d2a087b09952b534a953ac61a29c9f13e539fc40843d2a6e95d6a50a6ca504350e952256a50a4a64aa6426d07f0319b61ab1274a14a8255a63fad4a508ca94fe86942294a153c153e13627cff82a9cbb639520a54fa1e5709b4fa1e379fe8694a6e9122e95289962a7058c3d224aaed7a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Offset 66 0x810060080000000 0x213c7e05800088021 :=
  check 7 8 15 0x16b5104352ba8ac4a54a9360734aa1d6a48c6c1ba7f5892e9484bb756a6787f5c825d4a5a9fc1295a94b533f92edd4964204bc867b3b7c82c52e52c64a70a52d6528da6d7b0f050e7e7f1ccca418254fe6d20d2e0a1cfd627f04bc657a469ba8ac3d4e4d812a6da192ea701e52b4f3fa6d4ac717a02d65edd40af41f6430d31d6210f63a6c931f54ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Offset 85 0x40200c11000 0x178fc0a0001 :=
  check 8 9 15 0x23446489649ba9d0794f92ab9067c669641840a15428aad44851d95849a84b53762641a940e71920a9b112112858c936a15a810a51828f3190852c819c9e851e536a11f54a4142d4ae9b1055288d5a99250a2c0c29b3f91e0fd52c14dd07150ad4c9459bc1433539810a6f9aa2c7f5a96252c852a46416e899592ac9105448dab9044cad920c6a102169b1f50c1482a33214fd4a464286568aa0f055ca2d3f1b090c648d3f4a1958485132b12a4fa347c916a1050a554e7c93e52b741cd2a3b9164f9f2c908b7c81dd368c93f218da1a09b459264095c5f192112b52c495388434af6f4d9dc0fd1e9e54a9f958ce9613ef906ea362a90a327ec4c12ab5414c94649f90c6cb60215f35f28ac4b929419eb5868b50b58694285184b984a728da04142a738936212811d4933fa5420b1952a7e46a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Offset 85 0x40200c01040 0x178fc0b0001 :=
  check 9 8 22 0x7f03ac26961bab5224b1326664887b69a26a3089a8c834488905a9ce32429c53a11330b4c79028a1506895280dd98afe665dad491113488711ba38a248d5a83eb7572a3041c9eb521444b4ce210738a35722564a57e8fccd0f44d07415ba9d86a2c28e6286929021512d33881127b518d65f945ba8b4e8214d39cc34dd23c9d5884ae1e8910a113134747930a1687962dd5284850a9aa532b37444cf685b4c44da6bb2941ba8528a2a5fa269491342da67709b99a425f94e22a5f9f485519a610b0f34d766350be4020cbe754a51550cc50701b60a4b95844c85065a9fe364dc9ba34243399bb24b502154a796e8dd5a91a3084a5ba9d01c657316ead4890619aa1ab95f92333089418e24e82266b055c96b1b45802f8cd122751b2ba5c1410519d2ce2dd122c92d4243573590d485160e275045ccceab93248d2d45a81d6971d464e2dd3e65682afd460489b61a6e8e20e2dd454f95f882a949d3747544a2c1d54229444c65311cc9d90c6c17e859a886b756a4e94b0b69a7c8d8855f889c85a60a344ca531c856a468bb0234c25f2c62a0c683051a3682612c54a7d0419454a3e889946a51f475908e28e9220d6a50838d98c9f24d0b0a348a42389065f9d5a6898c827ea3959a6894545b41c95a0ebb014f0f90c6cbb28cd311333be4bf3f50742889a8c835a91a94cf420a3a858fa46e0e11328c9a911135da3685a527d8ac65420756496b6144c116899794e41a26910275925acfcda041a2d0a4e8ea979451944c84106719cac61a0d71304fe33411d4a28d28c0faa38aa5683a8426b414494283afd72a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Offset 85 0x60200c01000 0x178fc0b0041 :=
  check 9 11 19 0x146815297e6488522614b134690a6492e051a5d02a5959f4bf5488a842a0b2b4ea9c20e2aa90a483c964a33088341204fa0f28153a958e2743ca26a5215051074f99e5d952715ec6496885a3d13528116a9152bf3ecb479414d303cbe4aabd23509388294f32b046a963ed34081472b8dc144e44165a913dc3cd344c1229751aa67a089a8e3ea52f489a168a8208e28f26c855e9764eb4c0cf899c6964d9a63c8715eafe629500c70fa69ece61024b1ed2e0f69752842c1c44cf683a8d0f039a74793aa5d7e039a9cf652c6d0b00c68b9e9ec97a6c3d760254c68569a66bf4144a8854597e20ebf42d3f4bcad3e08d51a5408b5fc4e2a95827f2da2a2a5f9d451a552e051a54632b83d2425f159fc655210f34cb6a507b8f89708f1ee12bb2a4a522e1e8a9a69514e5da2a69a8c8ea562630b1333aaeca31dda6649531307122d29455092740e2758e84e9d6268aa8e9604dcb4fa84cae1e2631369afdf2a11222ec9718d4220b13122509165dc3d1b47913227054a50946d464080bf51c7e672b42d1946c147192565696ca51501473f38a5d1b29657054f852cac2571352c652d284bf12a255425297ea31c5520e32b0c6081468f32b52a2b1901e6568152a6a8a92b0f045a5c29d2e8d959470563845a5c4eafd1b41405fa2c9ecf1b5074e902549c446e0a454a587887a757e21681274914ba3d7ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Offset 81 0x100040200c010001 0x378fc0b00410 :=
  check 8 8 17 0x548fd6a33284dd06ecad2a9093e7508cb262a529bb2908b509bacf09b638956494211940a85524f962136b52848b08127ccf26d6a5494a95052a5656dd1995c13e5492b5cad46623592638c96ec747b2960a12b99f4b324a78c810632a10cf89867906324553eb5414dd9a931089a25521525f4a93eb5152c941411250aa4ae538fa4fc664205295e3238936dd12ac92c4a9235076396c0c94da56420956ea6d352358e172b5214a51d48d01293da75ba8295d4ec727e3283c8c2254a14d90a631f4aa26031a26431f4fc122a13b8ce3e93719549ba464374b68926c3da540c6718c92aa92c58ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Offset 81 0x40200c010001 0x1000378fc0b00410 :=
  check 9 8 22 0x31c0fd29908294fa5f255293758e4fd2c1f2dd1c4b98ea420a964be521524b94d63e5d81628d6e9526482567aa92c5a66b0a964863145a65c9ba4499e22b31484812e4635fa2c262b53882a5a64597e694c49d31c814a99e5883257e8d6ea6cbb86ccc06ec7df20a56ea6cb963d7ca267a42949768292103ea9cbba687d5c8e214e7d1c59ea929a295365da0ac78cc8c13f389632d918a50dd52a5c65324b527cbf0859f82a59e715a9925fc863216a58ccc4484d95321649f24689b235bb4b01374b21d466664a0a8ca5c4a9551022059e4ba6295152b908d98b7666bf86cac0a54b97e852d632028d2cee1925563c641a52a14b49638f650a6c10aa78c829cbb20c662a8fa5aa927e46063a2e32869440e2a98ca1b4b27c6369884b1d21091aa642488e23184aa047125c89245a65c9bb0d999090775a94264a249fb74a50a98c9424a9926ea5cbf121a59ba243153761b33242455218c84ac54534249b3761ad302eeeb6d8c86b06b38a7c814849531ca91493b8976397e33a6c524b98c93663aed2b91851e92a58be6ec64a5c35a62434b10940838d2c952fe4248c36674d44cea0dd86ccc8685ab74b94349584a728ccac117338690d6393e12a5f0974db1cbf27e96d39490d048ae4dd9aa4286a7c6e84bcd5723ea1a53b1c908156424dc658e1c4a10224f2a5286324ac84b12fe5686813e8952c6495434c92c5a689d260b2f08caa62631ca895191845ad4c96e9620ef2347df2095649dc0433aa54ee869ba9763ccd360a996c74375264343261a9b25aa999a0a970a8c3471aaa828995296afd230b96e884a4e4625aa525aa9424b14bb1e5605ac4cb6a9256c73e50d46409546cacf9b1a6607d28a35052e51963c8d7707 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Offset 81 0x440200c010000 0x378fc0b00411 :=
  check 8 9 15 0x4789697b7b2d93b13424830a93885ec4d3d4356a252f94251527d0d6e8949942d5bb0d02e61731478e254af57f331520b154cb6563da324342e65aa904b552714a82561a5ead4a95f9629b1132fd1e44df2959231bab132410b156ea5e91afe1b0b99a5c4651609b2a682b54b4b132505958b11629b294852a48286ec1536082c7d0b538ca1654a5a8b5ec6c25d1a91a1612ab52c61a12d85a84b17c826d0a971c42552e12e8f1c63216a714dac4a55e88da1409596d24e28ca844a88c9c5164dad48d54aec12dba8c84fc15725d80774dca592955484152a5ccb4834cd1b5884aa0ab909548837a2e364ba2aa511ba8ac4c93d84bcb191c3425f19859bb1541413f52c64f25888fa94952ecb182c6d0ac7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Offset 81 0x40200c010000 0x4378fc0b00411 :=
  check 9 9 18 0x4ad3669a9426e42bd0b590aa4c90f20cf54936695a8b1648bd849a62d4b129cbd33e0a91a5408d37cad3e33d5244c295069b05d44812a6f5aa2c9b6793e64aa52390a8426c4d6829f48d6a6984dad57a639922f409b91c869a67a2a6988b5ead4a73252a58cc416a792b8699f4a92053e5d9620bd5aa6c5ea7c9d2a4b13880c657b88775ea0a8b8980e65154a843c84e97d8e58943050a587af48d538890893c882a52741e54a53a7c14b2127aa44154e54b1cb113e539365487909f4587944c850552a468a92258af5071918e828102a7919e54a5096a18c09b98c6516a509b40a9d7add0de10a8944c83119388c64da0a89a856a0a127a15055293534c69cc43985da84b9046aeea242cfc46a961f2b3752a214242a103bb4cc6951e66252ad50529cb94ad3e0b982cac4db75132ec16acf2b88997241458b55d8e71920a1218cce54a3990b6e9768aa0c2556a4182d47990a2495428e614a53963196e9770f0e20ee898ca264a9ba0838cce5134554a5db4d7a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Offset 81 0x400200c050001 0x578fc0a00010 :=
  check 8 8 17 0x9f3ea94b123c2369f939fab926c5d852553151c49d03eaa4b120692a5216764fa3602f9852aa52c50d23c4454a58cad1b8291f17c9f24cbb91a342464f2569f09d4088897d128293f191022052a4f83097c9f448f25d90a48a3440a6c8f5282128128d142793e47c9c11f3dce5159d9764991e4fa37195cb7448c16cea4991a9554b243255211a54cae3e5897620b2b26ca53251e4ac12a9b54962091aea94c92e41ed2a5ccecb19682e577338493c7e83accd765293664a768f9781c6be5f0a92fae4894ccc924d3e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Offset 81 0x400200c050080 0x578fc0a00011 :=
  check 9 8 19 0x23f1b4eacc3c812cae46cacbb20e1e11a9d2f50524e7937a4c20ab9049a757259c2d091d83ba557697006759a44faa92550601c4f27d2bc3c1c4fa5292a549bc8d20d2609585a74632352e8503264f2b2b81b53a710c946a5425b1f4a87101dc3d059dae4773251b2b4b96611941acc47e4e8c9069727821a4993a4c1ad660429ac7f0f042cf61e96c644367a10a4ea547d464a5879723cc9d273b08682748e95494b993a4cb387cad1b378be7b17a13b939c4bd2352a7c80563b379773b18c071499acbb9da3683046ced760a5a4ccd1585a5e3212e63020577194282ed7b3392a364ed2a7c9c42ecfa388bb5c8974aa361e139adc9c8d20d0f055d3a3c9464e8aa5a6b06b46aec2229539a1a9c80e35f49ae49525cbb46cac219771b1395c824a73244866f2349d4a97a8c82752b5186a370b8283c881428ca469c442a5c910414b26f8590a9d052672869be0a20a73214e246a55928f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Offset 81 0x400200c050000 0x578fc0a00091 :=
  check 9 8 20 0x8508d3250aa92f49f374081a4cee320674d9168508ca451245a728f27cbb6ea940f993a157a010a931acbb1fc448187b741375d6e826c8add42a4e893f4088a4c7e65224f6b91f54a649e42050a08938b748b23d7a48cdd0dd0e29d4bc94755c99210a8d2cc25a7d2764a975497607b529124ed2471042c961e0489c526b3038cce1e9b455524fb24444e2244204bd48a3c16cce4ea154a5db74d611edd0329c52e4791a09d4bc948d1d53eb92ec4981849749a3f6316c8b2ecf6125a09f407540a6ea25eb750aa5324f32f09147936549fa06f92a52888d2a938823f29529ec25a911a55247cbb3d838a750a979181e536a52e4a902ecf27b5293a5995212c9b172529531f14abb4b8fc830a54784d893cb5525da5ce27502edfa4d9ed4a4eaf61e12b42cd69105f2aa149705d92f113c9164888d42d1ea5275ba0b6122754d8878df2b499c4236914280db2f94a7286a13611364b38acd92950c64d819a451e7e84ae22852749127edd3889b25c1ed2a418e291095a166f389229d598244ba97025cfafd159a4c2d23b0a4e8d84464f2b46c8b4882349395871246166f20d1e9f075858aa46a7205da4a5cbd574e223285ce42f52642d1e4181e4de933dc9d229d5c976047b74d25c94911b3e936dd232b925409537a2d1e429bb0b30d0410f5e8b23cced2b6e88f11e8d4ac9b4a8095a3462973dc9d7259c4425435a16dd25d1e59a454b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Offset 85 0x400200c01300 0x578fc0a4001 :=
  check 7 7 13 0x8132c650612efd4a887c9dba7b0cf8da142f90e33aa425636115a2a050f6e8f24b84261e932550b26c194e24a922dd09da0d2b31a164da5e1a077488f2dd07938a0c4d89b408f24292a9747ac40dd47c2d2e548e206ec3d0e47a1487ac50529536086c2d0e4192eb1086a1ce234a6d2ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Offset 85 0x400200c01200 0x578fc0a4101 :=
  check 9 8 21 0x2a67a8704fe6719419ba1195a9ba6f47a16b104dd4cde041c9cde9d26d1e8c895a7437acd0d21d9e85c1413abf0bf9fa4c6f9d90e122a5042a0caa9d3d8a927413abf54966854d82e6327b0b94991ea5082ae4aa08f38c9c20e765ca5e5fc65627ea741629d43926a90dd0715a9524eafe564382fd532946d0d2741062228354c94e221a715a9bab12466682813a6f82cad269b33c3c1baa547838ad4dd3f49f2a4b6094d85fb0513b8c952929bb1350c9f41889a4d1f09d4a89d5ca82fd4653b02265b5ccb4e242a1a40aa57e23c4ee7f130989c52a9c90a54a1a0892051e652a41bc54c4c874a6c288a62419c632b5042cf6324a8e225536dd0fd388262b58c9c47ea324c45ac64932e4e240ce40de718c9fa854e9192628f274b93f40752d4729d23c9e3090a714f808c9a49eb34ea22309027104e99c8759a149f037ad512349028f4d8275128509296b5324a9d8ca5a0eb4513b195c9c552bf9985aa7ccf105389050dd9ea15158c892a15fa54a266f2720dea526c9d04e9c60a9f428ce10a9d42d1e54a0e362742e4aa1267908189a146723d4b19037a556622719244b95297efd0813884eaccb5428bf47a1a48a6c16a858990e033ea71938a0438ae50d5f922a987a2c40895a448722cbf2057223eb10832397e3e89389a471912a1194ecc4915cbf44e84e8cb275894aa3a6cf608c93645accca6ed4cb5044acd0b08cc24cab122cdd3182561245acd274dc342c4ca0d2b14a9129d4289512d4a90ab1052ae53afd0812756282a6c374b5a384d8c74758a260fa8326c5898c675f821a675898c205629b44e5e20418e1ab1294b91e41628327a569d93c2d1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Offset 85 0x408200c01000 0x578fc0a4201 :=
  check 9 8 18 0x49666a923d0b2c42556243a7423e9b5284fa8c9d54807185a1e9f3349d62899772307528cb13994a4ed339484aac4b32a42cd2a0599452f6f5896e22d47254a53a085c9c9f388f6659368fa5c26d62a32ee46a111e1c40949e50247cf4f6a50974793ab12a52a12aa92dc2765da0d0a0714d9952ab186812afd5996e045c4eaa9eced231ce3b53058c750a5052a9d14a16f558990e2ec045a94bb239ee7afd2a52b2950c3c39a4e4b8939cc819288f08649a3e4fc9c9491e49502a343cea3f50f4b50915c43ce2227317ea5a8f2050b4a886c9d0b58849ce640c950d43c388a321e811cd4244a1a7508b0a13ea8e52955485496f4103acadfa97047d054527e56081a2c2d1f24c9f4bc9c22d4224671284819293612d38a4f2b22c9b4aa8d0d05892d4a4e240d252b0f4eafc1252ac9d0209594a5a3ad44e228cbf08ba2a4a7143c875b8095a19c49b2bca44a59e27a1e4aa050b10994a8a8f03ca3c87429469493ab7508a1094c9cf665a048f21618e4e5da1e8ec4c4e65247a544b93b47a3e4e93e949295b936a352811e95a6a742951e275363896f0f10d2763e47a8c13b3b3d90f127478df3321d3624a8f025a63a2a3cca4ac9c8729616970be24a652552786893d1496a547747aed62dd0675997e4d81ed63272a4928ea42a6ccb4b8215631f24abf255460989d57ea107a12b0f25d0b42a5ab127c12b273f49b5f90aa3478285467ec94850973eaa4b71b426d4642c9b589529527d3a09d4aac4a9095ac4a94ac3c1632792826e124ea16b12a52a9706eade664964e65a8e1ac9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Offset 85 0x2400200c01008 0x5f8fc0a4201 :=
  check 9 8 18 0x13a571365490a489bc5f1068f059a152602fd37559cacd3a4696a05aa6c9e715491f0f02fd3a9310a42d3a84a3ccb4a82fd066b549020425275f97a0b2b87885b240868f9cc152343c23ce24690e9d2dc2450a4a8956496a46aa63673064a3c0718f98e12338ee9993a8d9582fc832e6333b48c2789cc14dd2fd0f9584acbc8f4144ac7cbf24e77273d95209d9790c8fcad2309d8fc3c234ce21295494b587a3e3786f4e884a34b52751f334d82550f4f0b39797e0c68147952670b34291e43a740dd479949b4aebe5f8544c6811dd0533823d2a3f4153b2785a5c247274cc716e8cb5a99249c4265e4ea7e4f2e40ca974acc643a3d021f5528da8c10a9524cb72440b943a06324692a82a5e7e05aa1ccf3349c1ba9b9992a918be95a0a85a5e5e21695105339194092a84a5d1e10f25454852d48d06d46884a3e4e952dc22ab74190a5aaa61ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Offset 85 0x2400200c09000 0x5f8fc0a4209 :=
  check 7 8 16 0x212971094b92a255464fa365bad428d0e36a460cf3f87825677398daa424aa9b08b0a5c9d2348f27ca95a8cb0425968dd851f8c9c48d25422a8d6e84ecab714fc9d4aa4abf2a54681031a548d519660e2972552713e4aa8d6b31028d36713a87709734a8c5d4aa2a19c32e7e84a5c26cf70f59887c14a921c9d09f44a8d6e91 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Offset 85 0x2400200c01000 0x5f8fc0ac209 :=
  check 9 9 18 0x12b23093c94fa075ae91a338e73349dba44a0443d2a464256cf9cc3d3f25e0a233315f922b308d518de10aa343c9dc151b0cb46a4531459665fadc8f813d46752549d4b9061513a93a97939768d90a09146936a32dd1b25f15214838c8586ab3b115496c32f4f446a561e0269f54681022e771942a4a4a818cec9b42e4f115faa4152bf28848c9c972ed1a12f48c949587898c563227c4a8734fc6d0f085c6d3a8328c13f273ea5cbb234255471182882a44102bf459224ba5e43a7c1d49e4783ad45114093a4f81771193c15158c824e224f93a7d1d4895ba8dbab9016d164f92aa30b726e1e8cc148781ad3a5dcbc45a8e3209d97acca322d366712951845c6422cd643c3d1b232a334aa44a5ba19f0f5491a0cb9f99e4793f330974293e9492add46c4ad3e67c8d4648c214ee4ac9c13b3927c9548cd2a2c6e0b513884fa14256124e8ce59a364f9769b1279793e4a9c4438afa2c9f5187109b43acc7711545a8cce166615fc6662043d3a7132e5e8b27c8f2ec274ce1c55285a1c33e4e85a5447ccf388ee549724f80ca89339c497827cfd2f38b2ca907584ae6324a523016d736738867a4697ccd0949ccb46ccf196e92aa3042d1e8b4f88b06747a34471ed2e4e95206946a12951198fae44ee32dd51afd0219e954bcbf0954d994894c4b90a340854cbce25f819ca9439464f5c9131905ca05464a834a5ca35fb7412e812a67627c9b2fc4ecb6919360d7515fa8caa2fc2532f2fd02a326c5f946a933c9e22b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Offset 85 0x4000000400200c01010 0x205f8fc0a4201 :=
  check 8 10 15 0xa527476570126b91fced6e02c47e6b4190e21d7250ced2b02e49d418fca19da4ccf0f20a1733344d1b08295d4a832790e16a6b24c1c552021637339d93c7b50a1e1e5b810a8754a04fd2dc12c26251388cab72849e9d5fa2c2e4812742d5724e833a057e8b081274b997b2ce209565865a1d1325502a10959d4cb254815095338a741971392a2a256459c60a978934e92ab97e850a74870873eae4bf02797e5b9d81150eb906740afc95459c55297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Offset 85 0x400200c01010 0x400000205f8fc0a4201 :=
  check 9 8 19 0xcf08797832d2a52cbc214a597c64de41843c659ea109b8f81727127cbd138ca168aad40eb290e2815492911942a05424a84650a5bd4c752047108c9d4b53890acf4eafc07527972a15065e2757e4d82c46a8127c4a65a8c9628593e9d04ecbe320878ccbd6a58a46b92fce25141d5367e85fcee329d428871135aae43264a8c90e968e30b10b9699289bf59697097c4d16050c162652cbd1d050bf66652a6d3a398023439c4b727ccd72544548a1050bf4ce38aa51616abf4b9623dc65392545a92e388295fa6754ca44b838a149789849a14b55f83da156219e712c52a23a852a4b525505026cfa6f388f7292dd429d0b754809a8738a2d6a07127c7e0a5892a8aae6770f0cf0b967ad4de050c9652858e6712dc89a525b92b414b4054b3ce25bc950baaa2696a757e2231f09d3890a498c6408e64fafd2e19e8b19eb504f5fb538fc146727cc98d8810409d55221420a471951649afc974e9228884dac44592ea9038a5c9e5896e6782a4ea712c4932057e9d3e94b2504ba74812a485454fa52a1210b5126649bf4cf0cf3eaa64a1094ea4d33126a933e265ba84142fd2a40cf4d93ce254a7516408252cf278f68b5f838a74811024e89d42a6ca91cd2e950415166725ce211f45926a104099cfa4aa5dfa13a8b5bae61f2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Offset 84 0x800401802001 0x40bf1f8148422 :=
  check 9 9 18 0x10ea305a9c52e17e7d0978f97ea1519264191242a045292a142714ba744462a4a81228733bf4b5254bf4b847e327d2542fa3ea102f9d50e40ad447d2ebf51ae43896e5f84ea4c874a4ce27810b3b5f91289a05466b0b55092a02d5f825e4a5291b533ec6416b0f8ca248523a10f254a4fa1c56a0bfa9c750aa1408225071321c13ce244afc95021d0a672e912a12353a0879dd842764a3a81a53a3ac957e10f22a5c83144755a9c421d1a1c47d20c8d5fadc950408ea2d5a812a69204fa3a93e5b0ea38ad4a15fa8d728b020caf3b1424aa7ab54e65244c12aa324cb687a8421d1617d464aad48d5caec16e8b9d824a4f89c64b50e2b12dd1f27c954185baec7ea4a8ea528b0955ca320b15ac64b9254859da7a8787c6c46e3a13a97033eaa9dab9921cd0a36afc899462228b2047e9469b1bc852c57e12f2fd3e7326d927d9284bb24122c92b96a46a8c929471b04bcb4e29d4a82561e919925f846afc9528ce6310bb26c8b38867a6cb522d4642a0412b2938833a6c8b92a5a5b90a9d096a54949294a96b0f4593651c6d4212f0f0de276fd4a61ea0a466796f130399c52e0449d65a43d6a710899691ab745afc9511f12a3ea5e5a123408ecbb22d6a00c69f3e96a4a912332865a8b5fa8d732b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Offset 79 0x10008030040001 0x817e3f02908460 :=
  check 8 8 16 0x2e4b782a7a6f098add3a4a84153a6ed4d7264942bf06498e7a2dc8f82c6c15c8f948b511f5c91250c163699847a8446a7414727a3479388635bae494838ca4cf5a8446e6dd01c5ba7d2749e37adc8f5c943335fa2c42c4aa94c94093a0ea829c56a094a4e4abf04ec967e88a170524682b2d729708123ebe9192e415294552d42449d9e3ab756a023652955f9c527204fd2dd921ba8d246b5324fd2dc0ddb08c5310fd828ea67a4e9538811e867123502bf4e822305246b5a19c4fd1ba54c48bf60a9496a972dc478319e52a6e96a3a96e408499f47318c8f204b52549622a7d2d49d20516bf5ca36a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Offset 79 0x10008030040000 0x817e3f02908461 :=
  check 9 9 18 0x5881052bc3d42715f8be9d079489050829bc72fd42c8d082c9c754eafd42143052356a1430f088d444e60a9d244b5426a68dc9c8d42d628f043ce68d9491e1052ea3c43ce7297ea1646c4e6530f374137296ea0acb23d0b52867a0a9d20a46d9642a6d0b2356a1635fa846f142cb21e00bf948e61e733d996a182bf4b542d728b04098c96458424e63ebf4f604d9eec72923d0b52864c2417f27a9a168f049e164d9a64a84a7562030a34372942d055a91f24620a735896a8d01753a2f2fd4248bf409d2ea84a57e91a09d93d052d85a3c1cc82bf50b8fa5e37b2d729710f7e83751a7e92ea1389360fd2fa2e365881f8a17ea4e31a5c5f33d7243c1030b21a5c21665828969752e08d94a4a7187a84415728da52878e267ad51ebb0a12360a5aa126ea3e23d724da4e4a49d1339493acf4bc8e2c70933e462d40bf3f46a3e7eca4295fa468c68f050c15fab94b822b31424968f046c26ae99a472908d47833cd33394a12b5097939272351e115209e4039d5e8e4731c25234e53f94b2412782d0ce2495360a1829c5317ea129d12e0733dc15fab95fa36a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Offset 85 0x1000200c11000 0x4578fc0a0001 :=
  check 8 9 16 0x137047a544f3abe49f4bd212742792b4352ab52324661a95ae407132a54226b54399d2d4850937841a54874f844c4d1927416ab94393aa6cd5214365e7eacc137499fc8f9581fcc7374156a528454e68f29a975c82052e0956ea467f58973511540dd959fd2a09782a556a5c96e9d8685b20ab932443441a547912b50c15723aa5d3f2709541572266a11422251941c7c2c46a13782a7458a548124572649fc7719d66059c169e44a549d098ad49d2c52a2753e479fc672964208f3bac41193facc87aa91e9d0ee8ca7c0eeb13fa6e1b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Offset 85 0x1000200c01040 0x4578fc0b0001 :=
  check 9 8 18 0x2fe9ed319c37420a6d8d8ce5aac48f5da6c0df1b4782330f3ca0c4149227976dd0de6e96a899068f52992294214e28911216a4f1ce1e43d7e89b753a02fcea859990e5d91a8fad49108f5a9a65f8399c4bf44d1212542afc82c6cd34851f6ea761a8b01dda67f21abf23d268783b858a151e5f90f4d508bf05fa4c8f4864ad312169a2d0f2141626d3297e874e99252be41dd065096a4497e09d2ea24832c4a52e4494854e972bf2882fcff4d048c64832e69a8b0b186846c44a15cc540feb9958fa41a96761dc1c521a6a2c912851b0869ad122457250906142b95fc544e972a53a8d302e4ef199a869c84b186c543e93af943aa44e83cb748f08db4cf2a11313c91e8dad4a990847ad41f27149a74a15f886ae4909218c8a6a11f52b047a74a12e69edd03ca0e427f2fc2d65e0e29d0719aae50d4dd7e4894a90886a43198da2c050a24dd9aa565d97821a8fa79123cc9d1b1de4213750c541172b38a74a92250d5fb4cea042656a14291a5cb740dadd4e96a5297248a5a499fc287158ca4a04ec954a50d36423261b1b04851f193754a17e8914590b753a5a824edd3899248a74b586b4e0a9f0a98687d1211c46a9d3257e099a1e5ea11424eb749f32413a4f9cc8b9b842c649d8fc145289b275ba8299250c842c5521624e9be0a1195ca75ba415930d8d810a9b2699c8b0999be56a50b1418212878fa566e93542730a98c9ba13725464dd50841a96431b0710389d493aaafe4a10a9b5094a0711a9fc38a2ca124c856ea742254a22439b753a5488750824a87509d41126f829429d9a86ea941fb0539a74912a4a195ae61eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Offset 85 0x1020200c01000 0x4578fc0b0041 :=
  check 8 9 17 0x81529226484ae5e4399d525f82567d87c1425afc9707c90ad3988bf43d66bd3243245eafd0f21ec2a92ece3250bf2582fd3e87a4e9d31d7a097a4cb5525d9050d36393a3c97e1029d59af45faa4bb4294a20c4961e4c513495a69693e20b3963a36a5274bf2ed1e9528a05fc753a9754976226a92fc34d7e14a9724410cbabb22c734aa3c93844cbf3a99d529d95852d2e73025d2d2e20a5fd2423b353aa0b250755fa0b2b87a7492a3f1b5981a68792a274b2fc2eda60515db4e2612ed322d7e8f1a621eb34a8f24380fa6723d2e879d46f22c875fa75f2a108b5f895c152513aa90369965a5360a3bb1d2e09787cbc872f42992f09395c3d1331d1f27d3a5ea37055993114a9893e12e9d5faf420b6192b1c143674a9152944554252a561e03950a5c9f2960a24e9722d0f4549f5fcad1eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Offset 71 0x24000803004000001 0x11de3f02c0104000 :=
  check 8 7 14 0x24edd2fc040a5d2ab9958d30d32053edd2242057e89a5e2fe4e90a5e1ab5037503259090f24b2108b6e91369a1ef90232dd44cbcd64ab1cb59da941baf99983ba5cb5434bf4a8976390610a970973b97e9529452b1d093182662d33a5d1b0b525e56869ba5fa5410da8a5dba96a6e87be42951a232634bb1e7637412b1b6ec3487be446b1d0eb10dd02157e8b31a24232891b45a972556a20c4357e90a2cc70b5868f29590d3e57e90b4d3e4ac6ec8445818e4e89485a64192f13065aba54b95281e5730f464b5039ad666419265d8eedd31c04a9dc76730bb27a0c72212851092e459216664192295318256672fc5a849373340a5d62bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Offset 71 0x4000803004000001 0x211de3f02c0104000 :=
  check 9 10 19 0xdd0bf389228b232c701e5f2694a8fa2143c90af91f2dd17cc722ce21279ab74f948b4d3ebd22a908484c715458ce4e898a552e2740ea799392ed322df21dc3882462b2b3aa0a40a5425448495b09d5a696be576a11a60d3a8a44a11dc9f4a84aa0491122d320cdd5e82268b07d45c3c96969bb6149d4527cd39084b52a90ccc9d1420b3274aa42d37c890b7495020b3932a56569163a940cadd3b837502651f4ce4e84b666770a5a8818ea2974566f2b17f0d17e5502fe9a3f4152e9d4a81dccadd214952743e94a1cc26e3f95a752a2c9023bc9c6eaec877c85f9bb270bf8ac3c20a7920d264aaec1315fc34ca0ca790ba916e80d29d5fa563b8e4bb2452a975e83e53a12b153e676878c6c94142940de91296563ba5481218f24284a9bc791c53a9763ac413add93850a2c2c57e11715508f209d37a8407fa6cb4bab11a4811e52e959582fd3f151cc6e97f2705893cbf3f9164ec3c414955285d0e69d2047958a5d7a0b14ea5c8b12e4e8b12764edd414bb8682760a6f08ac653e4eb7412a6f4e90225a5290c9d1e471435629763ae41a66d98825f198a8da3b92a735c9122628d3749b324d363843a242253ed343c83041a5562dd5e84e4de4188792dba69a632504dad512125829bcb534c835297617ab52c4a56ec66420ce8712a232c7255725ea74d302556b3139836ad48969992829169f1374a9368280ee6f9996a9b1cc7f20c9d6eac61b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Offset 71 0x4000803004000000 0x11de3f02c0104001 :=
  check 9 10 18 0x4dad53e59942952c421d664f97b2f47c21e464f97a8283bc1443e3a2460a58a849559c9427e6e142a926eb32f4bb438a1accbb2d60a07331a84a958c643b912059a557ab50979cd424499323017aa527c8d1da7a3edd98820a7c8b09f31c79529ba9b03e9b63e53d4a4a8a7a849b6e9de4a23f312d427cf20ee7927d0658a944be6623e7741acc09fa7a0c8793ea11e54b2548c2f4b54d82263e87a5f4d2cc6108f95d7a5998f0552b76332112a1334d906dd2740ff05419129f5e97610e7f4bc2cd0e9f10e0dad34f8de3f912955a82329f9792ad31214aad48d54859a741fd762ee0a10e775a96695235630d0c711608fd35125163a4b213e5ba98a328987c9c499c648908ca2d7e21c91afd133e5a70d254c7235520bf8784cd2e4d93eb36e92b2b05da6c2ce769733814d9bafccf334583f843cc52a658d8891069f69c356a0933ec950d4651b31c9288dc356a95294456560b399c652786a427ca1f3b0b54a97e3ea32167192d49516b1b4848d86a1d6202c52e5fd4479295159285fd35256e892ac5137ccdd210449e48b6ea32698d31360f28990b75255297654962c746c3382a517370cf275fa321162ce365da4f3748d515a88b0674bd2e4be36b349c9797e90a7dba4649797ea92d41f57e43a369f69c357b11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block360 : Offset 85 0x4020200c01080 0x14578fc0a0001 :=
  check 8 9 17 0x1764ba942952e46a84bf01795e2211a8b0e47927439ca50950c144885d8e48d50a221e42747246a84a54460a8f089cfd1a04ec665250d864a464a1095a268bb0a3411b2b36ade2a2dc235029799e3792b5ba2c9d24c975292aa912e01bc9f4b679940f32b495193d99e9125d3a1119799cbf5481fe8625d1e33a0412a7b3cc450552af44b8444caa5274f612ea71521e4f64b91ea54563202a4ba718fcfcbb08fa7a963627e9d0f220a8d9f88d8aa9c8b1161ed1a47a724e8f2a50389e4a54254e4a83ccfd3a54a5e56c7095a74e208b40a94912f49d14a2371f82852d46264392a65014b3b35cf4fa5e93a13b25454a589c650616c8b12b2ea4c8121c0fa8799889a2d059d849a2c819599c954b89490f2507b43c54911cc95c1425e260833793c5d8292654a7424cce37a9413a398fa5542b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block361 : Offset 85 0x4020200c01000 0x14578fc0a0081 :=
  check 9 9 19 0x1229d32410e9d40b1c25d929591b4a5225faa40cf5ed467e0c99ad85525d812e753ec15350754141b696cf2790a4bd448117ea92f491599c444c44cfa538e2c948825cb3130679d6a2bf12e812453a03ea054e9d03ea9d1a928539ecf2a56382464a750916497e8513a09496d163799d020b099ccf236a643a0425d13325029d087419931b9f8326526b097598975290a8ac4c45652bf95821d92b325ca5639f55211b31d02a70973c91ea526c9d0639ed0615541955664897688952715ec640814d9c53a5297e54845a76262cc37824d7e4b598b35e976549c4a50bd274f28195829b2995966234792cd020f229d2e9c977116392b47a967a0bf54d8454b3c05fc14729d3eaccbb12e07b5ea9cf28116612d959ed4a6791b54847a949b2757a9192a5446c9d2e9026991a84822cf6498ba7d4248d5f82365d9e8814ba4e8ad357609eca48123e9a7b52845a5c95839afe2a9a92b2912609f9f666499d4954ba751b5485bd2c1ce520f691094d2ce30922d765494a4ea540b78aca4fa84afc14a974a90e5396e4e8212974a9ecb75fc7c474e24d442b2487479354753b137c89299c22cdf1310a9509599d22389164a8f68c845a1d022dc2448b3392a389025ba132b39ca444c1be264aa2cb70b2a14959fa4a39a1c9b9980914acf4e7294663e26ab701ce0a852467b2f21d4f1b119a089a9d4116a9339264ba132b03aaa5264294f193e6260a7d24fa5bc7ca7174932460a1bc3d9d4a724c81174914a89584299d3675256931cc8b5fa7566a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block362 : Offset 85 0x4000200c01040 0x14778fc0a0001 :=
  check 8 9 18 0x46dbb090898c8042cfeb32b46e0a4b6ea744e40ae85449371b0c28f275baa5012b90d350a894556a488104e23e8ca7b038a160a89010b3f95c84b982b753b0d0715f843a8424d429d3a80878c9ba44c6d2b509cd0d11ba6a750a089da61a7d2146d21a139868b33d445224d9bab1048a24dd32a943989299421335369069fc6d0aa11115292612b44c4549458e6508114eaa12c50d48ae424626089539cc931268b09345c4c960e7491356ea927106f388ca39ac4910f6a124d729d82acca901e54a639b99243a260a78acac9b029ce65dcad0a8f1669d4a54213a91069c54a2649154d55549e72b144e1a1f44dd0aa1085908f28990e58a741173747895c86524ea95baf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block363 : Offset 71 0x10000803004000001 0x51de3f0280104000 :=
  check 8 8 16 0x6996a4da24bb284c725417a6d5396a58858c352b1d4bd46422d42b55dcfc90834d2aa7274a131e5e94b74256bd5382f536dd5a9631109b2eea617add2953f8998e090c9ea695434c726c69cfc03fd064e9526c8ba6a5c2564212e955891648942a59586b2ec8b089529632117b2514da19a624eb112aa5928294fe5724ebd22cc75ccae220b94ec344ae6aa197669a545db1c1ecfe0fe8334d7a4598e0bd36a9cb52c50a0b95396a7b285773f02427d34ce4b1929424d96a5ca942254a5c90d4a83fa9ca52e4bb1c42ed629b34d7a09d6991a5da9d8edd8dc140c2bf5894a295a64d89509b9d9a65897aa529dbaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block364 : Offset 71 0x10000803004000000 0x51de3f0280104001 :=
  check 9 11 19 0xa6cf6871b0b91216e97259af52a0895eb75292e4cf5acacd3166958529229b49cd35e96a0376a72b4a8294ae7f5e9674334c9b8d87f106b301c6567f2b9061fc9793af48d5c813d3693a545452734d4add01e65693244aeb92cd8f05025dba950bb4a87d6ea967614add63be51913608789acc59a6c8d34d4203fad4c928627355345aa6cd34a821d42b508953936bd0714e838a1ca75093644ace3209b0a726d02bd3249da8942a6a7e90cbd1d6e86ea042569a67acc4bdba1bb21539a64eaf4bb0819a838a1d36b513d4a94e469a691ac61a07331a84b5294b104dc2682bd31c4be126781633f84d0cfe192914d98e9c89fa46b12d5a6a8a5454d621669150867acc2f59e59a46a721ce21669d058a0d665d94e64a54fe52889ac491a9ca569848c8d2133cb3285372505a9a5360c72ba9c33ea2bd07f4dad4e2309221222742ccde952f4fe38d44087209f52a4eb4c8d485630d04353652a45664e94e508b3122bd326120295227f5994f4f9c813b535997653d0cc928431d3a509765e94a9b90b760a0bf4d9a6bd294a931c257058d9f29b895c256a4144ae36bd484f920536639529504d9c54e1a6c75894b2503ec6cfe425367c89b07f26d030931cf91e54e0a9cf4aebd2cc1a73d9b88d34c24d7a9b2ce0ac72054a1027f13d95a5c9597a9b34d6add4662285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block365 : Offset 85 0x20200c01000 0x54578fc0a0001 :=
  check 9 10 18 0x166a507d4b9766791aa928c04599e4a7d214a35494ec934c0a293e7e4ad168cb25526994a0771968ac959a849513f50810a835094a65cfc4154a21c42cbc572131f50a2c7f5980c93e90ab3234a59fc642572f5980858aa2c9e51cfe328fa849533d52294529414ac14a934d7b1b069cc47225d4a5f84383a97448a1da6658519d592a1295f20419fe324a92ea75ea3c06559c14d328ca905492ec29899e51afc08b5f9c4a925d66408505172b040d0656c90b3a0afdf2659f64a09738cfc05fa2e973f38871549020712ecfd2eb3041c6ce210a71459526992ebd8c8b30959c52732ca392c1420b2b25d4ed32a40a322c9e71a590a4b952bf4a83da5c5192ebf34ccb2040bf389d4954baa41a73b53952049cacea9728c8710e8b5fbe420e7e0cb3b17e852542167f05458499952f1bc23a5d9fc6416ceabf2052eb350a742765a13a97454a532e0a0952ea5c0276cf4b974fb259f84752c6422a2a4692a8899ebf54823f4b28a2c8f84aa1c932759633a5e9704bc764a8a94a13c6f46e5e67c6419d4213b098da2225f3f32d2f055983facca51eccf049e32914e94e5283dacca545c1422d3abf0654e94a409225f89d47a5d7ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block366 : Offset 85 0x8200c01000 0x54778fc0a0001 :=
  check 8 8 17 0x58aee7e45cd47f2fd150276bf2b649ba35977271274e94a01de42755d9749d21ca72954264b4c21b3f54827e7550cd4276bf2722dba07540aa44a94f1f17c8f49c9d6491549c242719f9168aa843f83fcae4e45a741167540a1aa95f829ec22553b3f4a452a3c49d3a54a52bf69a8c34d0e94a9623c225ba9d4a5152fca9458375428f5d8286be8f4a410f21a5a4e9d0874e89d51a2a9391ec90bb50895cfe1a5293a054a76c33f22cbb4350e94b4c54807f93caebe514e9423da52bf92adc4950d9f85e9533f49d7e095908959396eb1037a251e40a95096e893c341465f9f97eb10dd4092147a4ea510a10a8f52952bd69c4412eb309532a56a13888f91e715894a11f295b8fecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block367 : Offset 85 0x200c01000 0x547f8fc0a0001 :=
  check 9 9 21 0x69a3cc6949735f02632b46cfebe19f233764e4589510a93ad4912c5a70d05dac5292f4dd4a818da664a54cf2f54e4e82056a7f10e1ed6a64ac419edd599929d0bd8ca9c1668b34d0e67a850a09564cfc50cfedd49c8d2848f4bd294ad1912f86a42d333d471b008ab9959baa321ca72c52a16a855999e6981ed2a970dd2b8da16a95224a73751e16b3d16add224a7429fcd35ec442fcb95185f9730d17e08986b748d3250a5ca751609d428dd3fa3f1b0ea8b59adc6e80dd47d050a9493b5f5a81ba633fa6b3728d3f4bc6492e0dd40d7d23274875a963211d52a12a9d04ba9d2a4eb24dd08b4e82c64f2f5192eb096eb586810eb509496dba9d244fe5094e64c6c254ea0e2955a9920938ca567150a228b12f0b98ca1d2929c953881fcfc873fa3e9759b2c0a151c265e213378da4a88a7e0a9d04af1b07f84a36cb2829fc464e05dc94b547d8436c6d2969817e6e9dd63252b61775348cb59f8da97a6f1105ba740fa8549c714aac67e67a6e538a329e231b86885042afd3ab745447d969701c66e7fa5a5e0839f9fc48c54a15ba221bc2767b37adc6346483050c7ce25b93a8b0654a858a0d3a5a94a7f42c6d6610d9f9fc52b4cb94642ecae6e9725a97e419a61b52e44c9cb301268b0d93834d0e7b0feb306f59a7422d12a5044a0c6d3f8f258a9e36850b15d8506567f34cbb938126bb9b9fc52b4d1906e9b4833f8a569867cdd77278889d0792d4564586d374a5419fc22aa79baec2d53ad38da3d7b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block368 : Offset 85 0x8000c11008 0x7afc0a0001 :=
  check 8 8 17 0x19ea712d4790659c2d0d12a075339b5fe4091e86a6c4a89bc454e44d1e8784aa1c8f85837a050f222ff23d37030738283ec1532479221f68f09c9f60a93328ea4dd0d4ac791d4328ea814d84d9f4910f473099416a29342c8f8649b4911c465253233ed439c8c32d04d6523f1f65607d94cad36049ca65685a468990566479552a4d50521c20b513ea64167593fc864391e9501e4ce6d1253aa066e09ad861f3f445fe2051e9b819fc8983b91e912849921e060cf819d43ed0344cca8f24c991e47d38810d91bfcef2d44c414c640932474ea11e679ac0cfe838cf03ab2656ff0813f8aecdd1e445fe83c0d36a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block369 : Offset 82 0x40006088001 0x3d7e0500048 :=
  check 9 8 18 0x4e54e49bfd0b11e13f478f2675092208f9099c9b409668508bc96420814f9e5132cd057e848502794153615f9a98d171fe22eff53889cfd1e59bf49948c0c9582f96e81064c94ca9b9428f89895c440b66398a2f13475fe11f3b4e4851d48f91e37adc1bc1bcd6813089e94811730cdcca649ac9513d1ec501bea73d4a4fd40a2707998257399ec44910a1428f2888de8113327a4248502248ca25533059d2cf24aa0afd1024cd363596632adcc3290a1628379ac95284c2489364288908937b14b720c9b9084f20a9b049aeb14853f5928f12b5b9263f52a3593909cca4999badcfd89936ff87840cad3d2251109ec5e8a4951747895c4d3d297177fbf424a753ca424c91e23e0a9b2220f7253f4899d42853e2f91283a1e3cc5c994095d0309aeba6f43c20a4acf45e4da851ec581a2c42e5225622809227e883a1e9b12ac51453cbf403ca6cc5aed849242dfb29092b14fd8985b4aa3a7502f9f419652809e58a9940864832a2c7b628bc770434592a7ec3c20a2f4858a4dc0c4850543d2d2589e41a270b3ed1e970899c823e4a653fd113260647c1929747a3f13027ebf2540c1c0fb038f81de625b89a0e94bfd057e81029747c0c81881cde2283a46ff4d889ca422d120674b986068f41c257139f844c45312647981bfd8aa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block370 : Offset 82 0x40006088000 0x3d7e0500049 :=
  check 9 9 17 0xa3042bfe1e92a3e12e9521502fd09509bc2cde8fc0c38896cde16a19fb0f3981ce16117457ea3a8510f848477e8e29740acc45d4e0c6797f91eb70206067fa8c6d1fd0f3283ebf54221e81a441bc813ee1e1f6063c92e43a0a7f21a4084869a81819fe9b4a84d4fda5a270303aa5e6f0f42c11639c0d0f25ce243488c0cfe07539a5c6527d0d1fe16951378190b87a2e4383f4ba43a1443c8e97408aea1598ff23d6ec90f21e50a3293e23e0a4381e4fb035192e08bc0d0247c8443d1e485029728c8727d422644ba046d21416d0a4b8ff3f02434d8fa0b030934c8c640c3ca345c8207f7fc3d214d9e4088cdce71f4a4829083fc825d185171e5420e70f07f87a06ff435179584b90b0f40d37094a80fb2b2253d0f28120d320814d94e8b91ea109598e7a89a650d42c3c415364cc11e4f99c4c19652185312167a26f4382842cdd2989a230f4ca2d6ec5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block371 : Offset 85 0x1008000c01040 0x7afc0b0001 :=
  check 9 10 18 0xfd7fa94136ff9493e9932517083ca54a4a53a64c842962e4c8aba949d215ff1313222e4c9e44966ea2c151f5084cc146b0a5d35171e485908405327d23d4182a7d3a5883e9b425240d2cf282a4258a0288a94c901332b45ca67d92864933052943ca253e4094f0929e4af3745d231bd6608192c5d294141ad02995fa74ff2708bcdd6220aa12650a94882cac1e542fd4e82254a4c9fcc5284257352169a7e90e9d26d02294992844150a3e9021fa6b3f93239a75661319ba527e9028890a99098986968090a90a22a532431521aea5252a0a7ea5612982994e64850a9d45c3c4a4c21e4e6869fe24e7943c834c81329f399f48f00ba732053f4b3c91e1dd0e85508449fc8512194a7cb1414103173e830c15072651e41a228b52892ac443a84bf23d0109f22c81484b107196a1e7e916bf2849e49847c4d0a398d40ff2536a0e7f93e13f4d4483f838d75167fa0e87a564f5f9424b098a664a0de7d22492932bf4fc9d3ad31059590f1028f08137a1e9b58844d020b137d3d0f36ca48501758b4b3b840ca5a696a0a58a3d4207f43ec27eca54abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block372 : Offset 85 0x10008000c01040 0x1007afc0b0001 :=
  check 9 9 20 0x1f61eb14c94a090c964e7d087ce4fabf17cd33f4894e9fc498815f8fa7f87f9fc96a32cc2650a12740b146d21483044b149920e4e7e966a50958c50daf93236a6e9191e0817e9674b879129d3f87f0ce0ff3e98cfe0ed1ea50813f90e9d6981e4ca40a6449d3240ac44c8a29d06311c79405054849d52a24c90859fb15466b0219bd3a4784e50b2b16620a8f4ac894e8632cd4a7f8781deae93c7cff2fd4611e7fa841fc8faf9fe87a943fc9e8b8fe44a1e9d699ec2230d0439966e23c406a70f10f47a1a40afc9e2968108ec3cca2e9068f30810735c761e2f42a658a17f17044d04ca262fd9294445e670141418a994a5434161e8b83162e6941411d0f34e669921cca0a2692046f1c60e31427b258ba1e6907134a650519c6f5f93c408838ca7d2cc8928a153a1253eb4c6f43d21065a19fa205328291f4b174225fe9091e0897f91f334fe2e23f3334c8f2630f4fd074c8de82a520d3a1a65214a505a59840fd32c45218ba5237a02243174483b994834ca0a22e43cfa628ff37484b323c6f1a41966e59a650530ce403ca648230915fe37a0a4e9028552a2c10f4090f47a4d621b4a28629c65242a2e8106d6288e9750a879a69484a4db07214e258a3d0550888a24a120c4e517294154abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block373 : Offset 85 0x48000c01040 0x11007afc0b0001 :=
  check 8 9 19 0xa58882262e9d0478ba3a88906428b6a59988891709b4dcc68b9073d99a94f25fa2c1174b18d1799842a648880993298622894590aa5324425029d958136c59bd34a550c252a54598b31045cde661318e93a91ccd3602249bb79848a4ea9436902c52843f6124594e52a226493a8595cf4f226208139cad8a80a757e194a50999aa749b58c3c14b399698a7e822e869926a1029d7ec344c9424e81367762a6481324a17ec269613f1d09d949324dc250d41e460ee4f9265b139214198f24c8e69f25cac41d3a1ac2962285185128b48c132a5324a127413b0da5a46813149e09e98c99a1c749bc4467424c2222630a1318b6528f31d1332342a6e66a30798b94686a5247a1e2032d43d7e0a3429ed4209d329ec9913935ccd1143d62047c1cd63da049f08f9e93d8ba222254687a2d4ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block374 : Offset 85 0x408000c01040 0x11047afc0b0001 :=
  check 8 9 15 0x1dcacde9d0204df2b4ea7c8323c1ece62469b20a08162afd2658caca54ec3c27d7e4342067a99090a067a82a9408540cf4d64860a1324f2057e9d8794523d17087a6502a510187a744f8b9c5d254a53a2049cca48f20d4b2199a2c102bf24607d3593d3f3350c7bad9369f818a9f9fd7c21b3f6284fc9c8b4eafd2395a8c2470d5191e0f2830818791e9b28d62105959543c87949a0a518f644b148524258a3d4245c21e814d8f627321459472952aec1ac1cd7e932ecf220546058ca4db251172da148728d4210e23cf62d9275b4ac1bcf65fa0485121414fa378a29ad05479460d321265012057e38a2d3a13a8f094a7485409ec21e7b40aeca34ac4090544906132814a61e41441c849d47a2d4ad3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block375 : Offset 85 0x8000c01040 0x11447afc0b0001 :=
  check 9 9 19 0x31a166e991022040fd40a64c2319948545976a532414a8b8090253a744c5293289e1667345c04f52d4c8f32a2c11699329024ea4e9b16140aee7a7909b5286529576b10bb5089b4c96252a2e14b3d1394dc051f4ea5286c8c031d0d0aa1296429aa225f9620c5a6c462e07952a133d2fd321395094aa708152852a0532589267f26c10a631029962809932984859ec454a39a2e6e08b98bf41e502a107d9cac407da5bf52145976a59482057e9901f533393fac4853f61a099a6cfa4f1054d86b408f2448f72724c908286733d4856686a1405f4b2781a5034d1054ca425894a214c5295034b35885042d24d632acc71224f67f0715f9623d83e9c4b182a420d6852fc348fa4cb14b1408264f2850feb1484a4933052fd667318a242c52944ca147335894c860a2044c902c54142058a829cd7e8b4ecac318486873510e85020c8935cce7a82a95161f420512a505fa04d69d07336820a6d39afd3a4490a932840fe6b52832a656290a0a86814b3d35a05054ea9c5fa0a90803fc466e612167a894154a8b9588108f42962a104a6428195a9576d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block376 : Offset 82 0x140006008001 0x3d7e0580208 :=
  check 9 9 23 0x95a3f3334c49c8fb1d2920676698265027f22c8506740accc903dacc9b22c9e42a74bb9591f0f11e22c852ecd343c9f4084ca2cbb045976668f27c7748c1c23cba4f8699ec8f31a3e1fe8b2cc9d4c8a596d0f34d118bc0c23ec7274ea879fe8b80bb318fc0c25e564ed2998c3cf696898c0c18eb3276530f031c96972ce3e1fe8b1dc4db1c9d98c2d320c94b9172b47c45c5cc734c1333145e3e1332b88c0c598969373b6393a07b6393a94966428bb3b40e3e69a2e7f84b93a47244930c94b9264893a1228127566459ec1368b2048a19566992145d286570f13334d0630942639361432987a07079e9e412e810652048f0f4e65288a0604f25c8b0f0978fa2f0334d077f90f01e6570f34dfe07a7b40a167f085984a1a5834cf64f7fa0688a2d3240c13e433b849cbb2d83c2d1e95094a4f0b8390b047a0c792ca752207b87a164ca2c42e0e81a3c06145976670bb92a3e8523e0e0858bc947981813e53b1c94185279da3f0785b1d430504dcad1f31c99319a61932b1021391da547d7fa0a63c7e0611f5f12e91102489fe62c7cd383a8c598b34c8c68b82dcfc4745c991fe8a3aa3e0672e9acafb4c2072545cca8b25c15f92a2e6620f2569a2e93c2c9f8244cb3b1848525c7745a1e51a4ec94789906f188d23aa3ca31313facc25c8e1f4f6628a6429464ca053a34c42a2c6b0ef0b43d39097819171f03ece5932b2560d66324c951e41dd2f0b22c854ac9d989d413a7b22d2e518194f6d307b5190a3c92e12b794591469c2c9d9894218a9d42e5683a64041c44ce83a2c8f99a3f177f8a0a0442e6292a0e9393a8f045c3cce1170f4ca224eacc059a14994592e649067a5da1647847c83052648b3b842d1f2583a858f13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block377 : Offset 82 0x140006008000 0x3d7e0580209 :=
  check 9 9 18 0x7189a0e819d4104ca82a9c2161624b49409132fd274447b86acc08f83a2671052e06ff8fa228991e86afd4607b3c8c240a1a9487951bfd0f21d0523d4e045996270d34d032528f81ee3f4b4450d95bfc0f2637fa524293e4383f9a7312050d4452a256ff51a0aa74cb14434ea0ca3aa6420b134351f28ce415f28c4e7e7f8ff8fc0d1603aa461aff49c4883fcd6912548b8fc0cd34f84bcac04a9a6c32b9e90e4cc3ca323f034944a84c99495879a69383799c992049528c28d2aff5149b81a454e24f0905fd3cca9943c27ea244c98afc794ccde263032152609acc4ca4f24a9ac141367f98a12950be8792e49afcea0bf49994754c9c45f881995324aa2619e24a7f3c936358995f93e95c0d269121e06f3dc96063993642932388ea08794e564dc24913c84d9c489a067b4aa05669d0c9879170a6208fa51c0cf612e2553a64c3c274424f6959e89751992ff95812b2745e16254264ea3e8f30b45e52a99cc44d2e8192a05d92d150f42a0420b2b4b91649c20b3d3dc7d1724e064da26097498f72b47d1326c4aa04512161e9d08598845e3e98a4e5b26e0602ed2e3e7726e161de26c759887c149510b948754a9467309e20f134141de266f11744d2a368ce69a4cba5190510b4ba26379a67705d84922953aa3c26a92974aa989134294608fc16c6554c51314189c252d3ab1c08f33c24ea9a98aa290a20e8b34c42d0a92c24ba1548523c8791e3ac252a23c8490947c1d0351a0576a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block378 : Offset 85 0x408000c01008 0x27afc0b0041 :=
  check 9 8 19 0x1f52a7303aa84c6a3049994f24ea5c1e5064a92607533a049547a1ebb0e619e715d81f673a698ca53246707d954e69d10212d309c52a5e922bb478252798f9ecfb2ec13b1f3d81ed1e3f204675d9c52e1331f03da8502cf25c08199d02bb1aebe12990a1a4ed7df667a3d47270828e52203a98c9e418ce528de4ea3c256569494aff276145958fc815f8de1d4952fca51253290d4a97a9489e52cb49d47c9d2e25a9523e9724c0e297328ea509220aa93d7cfb434834aa0a8f5dc2c1d65a3684f4ea5252892a3c246679294a8791e4aa760607f9dd2a4320c811069d1e4a39ec1c5024888590d333a83b9d48152a0a4ea3d2e0814b90e652949d01d666973eceeff24e13f9998d2e3b89f98c777da064ea3c40b3d2351886d1d1109786c3c10329368f2cf020487a39952e2059ea3085995f612f4514275408755ea3d769b05fca5264d9fe09b9f93c9317c49821ce75986902a2a557642c3ecfa0e681cad0b5f8de930953785fc86069ca6d3a093c352a9290418cca10d2f9dc6f26d2a41a0a4990e7fd1451d3610327cfd771d4b8818276063bd7d364192e899bc13b43498279ac9350cbd20536247295dc3c45d3a4bbfc878814d843c8d224ba268bafcf643c9d12624c974e93609749a46655e8c6bf096a5cee4d97a9cbfc954c821d2e814344b97d2727404b9d666774dbfd46d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block379 : Offset 82 0x2040006008001 0x13d7e0580248 :=
  check 9 9 22 0x31d3e8502f68b033384e9bc7dc85134158e8f05b3b880a24949dc9d4f89e3ed1ea30a32b82263ea325d023793e1057d99c122657da8c974780f2a14f976851ec06bafa253e278eea30415f69128c5e99a3d8e630614794f3fd0a4f88e0ba515ff131bc9f10547a3e4f841a053b274b4954b9760a14f89f09d93a474150e4299a1513127afa525ea2e25e2649e0a27a3d8f0b08588a02479024053a06387b1c10f9dc44a1639024ea14126c7879fe9925cf21f6c725c3a81acc65ec3c18cf29f6393a8501dd0ba3a5c9e37a3e422652a11e9708f87a2c7927443d3247a7207993a7f2112785a850a4e92ec782976102970c788a4648e66ff04b985924e9028f51a6c09cc861e7b28cae037a1f2945e43610b68544487a64a3408a304ca0e5251a04914e83ee427b264a30f64b5214594689042c3d16a103c8d73d24d0587a6d0b63851ca42228b2767a06322d123ec45464ba172d475fe133459941331192a3b1312548a22a3285052661029b13f31ebefb519111334b92a94984a12050326cbd2250528c6b45c844149e04ca2e726b48a749684a69e6190a4a7da0a1054290250a424a82798d2e4493b670164c7412e89e35a5ac793c2d1ed3045c8542050c5c9f211ac951e50209493c5a814e9fe136d320619d29878ee69a2c4990b3fe268293a974c850822543219ca1613331882a55423ac85173092111d32a426b0cc5d256068b08b99820475a393e4222d2a4ca0a1ff130bd99a5321415278593a9747825e43611a6894048b09f829329d222ff4a546c5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block380 : Offset 82 0x2040006008000 0x13d7e0580249 :=
  check 9 10 17 0x4093d1721424730799184ad9e670ea6b4092a47c9c0f30349d024aa6c1324f4590293b4c4b52a09540d7c9d1cc7123e4e10d4ba5424a9d81a424a92e93a047b4db2425cc64fa7293a469da063982768f24cc928a7d3a09dae92f091f50324d32024d3e73958f75734c5152f094e447ce62d93a47c9c3993b034ab1449df618b33121628aa82ce50b06f62a86859fe852ba112bf62c0d1626485a442658aff4a52e10193a3c0aefb42c9b42c849901c6b291939264cc158ebd28410f1f8691e10d3acfc7312e8f4a8126a31ecbe3399e0c587a4ca339ca42544ba147928e7e10b2140d274259e212950c5908974a9c40ab434aa8e528104ba5482b14d32e83152b091542a834df6778497439243293a80eb212eb4c34e3a859b43ece21d5a6628da3ca54a349828cab25069c85253aa2f090853887962936698aa2129534c214a28bb14ba44d14484ea2a9460ab4f4aca5028f085c4c1764251a3a4d8f28540a0a12e47c249121e10671478ae91c9c102a34151e9b1218fc2ceac75097abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block381 : Offset 85 0x8008000c01008 0x427afc0b0041 :=
  check 8 9 18 0x1569b5134cae63095939a717067a564f0d025ce32b45c53c0d9e69bfc25a9529cfe488f210b3c9f653a5c4b46d26e6a3ca447d254ca07b93a5c67819e674b994bd1f64e4ac2d173ee1a069834ccf0b3ed2e3d936771ccca3fcd410e1e957fa644fdf68189bc0c67bfd1f44c8189bbec21d03039f90367a3f253289b52a8c085c9cfe519f64a038a652f1d1547f089a6e6b42e4e96a442064b9f73fb4a6e04cc9cc63bc2e5b2532812e599ea44a326c05a9728e763fa04775287310b4c9fc972ec858fb3f87da169b9fe434b8775dcb43ecfe5d9552a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block382 : Offset 82 0x40040006008001 0x213d7e0580248 :=
  check 9 10 19 0x969e47d2541032a932639fa3e9da8c18a6f47d1334d271689ba5d463390a0feb303cc8cfe879a67b8b9250809fcc534c8b0301aea24592e459ec3d332cc3ecfe4b83fa9c9b42cdd3281064c9517085a5d325e99327899f60d3448bb1314669bee4205d31c853142d272661e12f130bd89a4a99a769392aa79470345c3ed2e6990612efb22d1320e761bd7a8bc8421f3b3198a8b8fe519f6c9a98242d32bbec40c8544a2d0b0c53f8245a63fa257a40a2e4f93b243034e50b45cbd215164c9ac122653f98a2a8819fd0b3149745a549d89d9960606531b4d037da8e6e8f091a8843d368b1f67f215034c98a089a8a6cc55ea2e0c28f042cde667da644de5a42af517698089959fe1e7b01372b3fd4e1e99a069945cbd099a0e3ad33c84ae726322e8f40cbd0431e61e0c32d45a652a22c13747cf48945b4cc542c8e91d6989762842a5c22c8ad34c834d1f5b4ad7a8bc0e2607fa1cfc475a64ba5a0c5308f33d4d9233312ba888ea258a64923030819947f9b83eceec54b81126396cdd1369a6546ff03b9a830a3c854da2e29c9b0bd9ba3c7b6983ee5a7b0859d8879ee067fa5a7d848ea27f9152d2cd329b0215329b224fb8784cbec4fa469b22606d33c87da1ea72cc87a6c9322cd31f62f6169394e13e7913d368ea147d8a7cdd0b3ee761757a8ba3e4207f44c850349cd309aa2d1299085cccc65e92e9f8fe819f64c89e8ba4e06b9ea14992048b0ba3599490a25a68f898819f68f11d4dbfc9f47c2069f3186b3ed1e3ed3693a3f3b0653193f4da6546c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block383 : Offset 82 0x40040006008000 0x213d7e0580249 :=
  check 8 8 14 0x24a8f26ccaa711342acc40e9a9d92604bcae1eff0329b4c68f0ff3da8d4e0e68559a540999bafc8f21c13f3708b47a54995fc0c4ac192891f65703a8bfcfb518215027b28c6123d171a43fd0a5191f0908106540a149525e7a04bbfeea6351a654ec5206858fb868212974ad0c537f869bec8b42c9b21d8e3fcc71e4869fe95081b15febf4c81c522bf48421da69393685a142fe069508942932c547895143428614aa4e929fc0d6c7434ff42884a147b4aa4a9b0879ba1a081994514292f3d4c8f647b154e207252549e86b1fca7264e68ea268524f0d1ed66bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block384 : Offset 81 0x2000008000c010001 0x8427afc0b00410 :=
  check 8 8 15 0x31cf23109747a04914c42c34b4ed2b34e7e4eac41c52e4fc25d9e47c9d435094a62aec458714c9021024c93d3949d3abf0d3b087f1619f93a8f31e4e62834cee8f31c3240ef5f9398aa524edf2148e0a204077969748134c9d93ac4c93161a142c521410a7f40a7424e4d9d4c550aec9f84bec2c2819f9160aed86273f4797e63840899204e2bf29ca54e840d842063ab1504a10818ecd40815f94b5f90a473731d36058c768a5d13d4b9f625d4a48a3c9f2fd3717e0814798ebb509330909b3f87b67835a657e8f8e61f40794c9c4d62dafcfb4f84da958e9d9385da84a501333f4f9c57e3c94e50a758b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block385 : Offset 76 0x400001000180200001 0x1084f5f816008220 :=
  check 9 9 16 0x97529624ecd450b142851ed333c7f2fc1a6a52c49d47858a74589a63f99e5f9ecbd4b96663c9c14a8f98a820eed358886c7d3733c1269d58b4d7e17a9f23c1dd4b1333c07747d1d3524d2eb199817ec598af414723d2d2e63ace1208f5fa0abd04bc14a68997e3399e63acc0fb5da389d698ce3980cf31b5cb4d32e936b10c798922829424149d47a964f0b024d62529fc9f8b8263473bd2e1624408f69a867a91a9e1213db59745062e5093582a1aa70b0cf4fe11e3f89a0a50a16a5086a3d2e0a72ec348f3fa6a6993ab193beca298e079399f49b2fe4628245da69d315315389112324cf29d31c2fd1609f3ca27611274f8ce4992ebf4e9c49b5991312e810c78284ecf51e3b9669152823a813cb14d331c1dcea42936b323c0973cb1502699364151ea55082cd360cf0b698c6bf07d3f99e73085974ca498fa3aa3c25c0fda64ba4d7e25c9359a756303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block386 : Offset 76 0x400001000180200000 0x1084f5f816008221 :=
  check 9 9 16 0x2058a0972e9a63c9c4eea10919398a0a19998d926993a0b0cfe96310f645974c51ae42a52fc083529fc50e8a2a94248aecbf9fac434ce23c82fe8ed322cc748869d84414de6991324d053a902770639d4f282a6d424e8770a169c9d2d04592f6134845a5d0269840a2cd3508d721528750674d8c66785e9dc1d4f29b20ccf2457652ccc0634bafe4e998e65d825cea52d24ef2d275630b109939a60d342a8481529924e97a09793cfc9d5884081027f8bcfd632734cca05894b21426867f1024154a4e962294910c752a8448ac48131863a742752240a9440ac4bb3fc9c4882ecbb0929542d39e8214e72709fa125d93893c261612e7569a84c9020a579f9fe4e63a944352e0f331154915d8e6b13b8122bd84a1b2705ecb61ab13249d29410da3cb49fa5858cb49d27e4e90c2d36fb027d8a6f4e838884a165d488f29f5e813ac53d9a642cf43144c69e75214cf90a269ca0a3144c4da4298b210fb8ba7f0544cbabb5089d22c7734c9b09727a0413b0b8293d89a629108511740a2c7534e42123353150b26cc782a854a0674d82052e4997b6185a2f4f1fc19cca4b97e176973ec55294bf9385f92f534da6f3f2756303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block387 : Offset 85 0x8000c01000 0x2008427afc0b0041 :=
  check 8 10 20 0x94a2d3b2ec132891de6a62c7c31b3c252a53f9625d98e112a52547721cbf9a822d1e4ecfda608f9da52a52fd8b21016271a89ee528691e4e98e18a7f23ccf5dc9c27b3f94a6e4e98e4f84e852a3c9d27d1269a524d98e3bd7c5d9621a68f2754a6395c2754a5db16422772113f2764e7f01de0b272ba3e260912eac49524c9d31c9f3261afb21a08b42cc44cc35368984da944c517134352969a3e3887f063b4d4b1d2aa9aa3e69c365aff07dcde269183ea95fe8f81fd4a4f91e58cdd1d14a58bfc14b278985fa3e3a8fcfd212a831e0b2314a3fe6a9398a63c4d213391f0c93fbfc9b4848f11e7f932bf45847ca29084ae0b3f23d214f92abf31c405124c922a52c53b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block388 : Offset 85 0xc05080 0xfafc0a0001 :=
  check 9 9 18 0x21d1e608c14f94f15274a544c0794fca421d02a129e96898949e54afd41c8497a5285ec360e226a1226a527d2b41dfa050c564289ca5830b28c25281518a386a12ff121479fa6088ba154e8984bc2d3534c83a3c9f0853f88547c4d4a27e7f994fd0857f91e8127c8192e10a5f23dfa085359033f06396bfda65da95471110e0defd5094a4f83aa3d3f48c24e859d51e43a844452e10b2ed251ea53fc47852c4da67ea4e43a8c286161ad4613a717e823e427560a225ea7c09138a7cff2b82951e9d07560a7c973fd3ca61fa874944ba941832734d353f6c2a723691a4e52a8cca0a53f976859fe9707fc6d0a0dea17e8911224eb4c7b3f4a13fd82a727c25cbe0e2914f8f67fa8e56027e5d3a91b2707593c2cfd2751b508859a68552a3c2ed1e42c2427947c9cde959fe97091699fa52831a951e4ba8c29676107272b83cd1549504a585a7e0f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block389 : Offset 82 0x6028001 0x7d7e0500408 :=
  check 9 9 20 0x4aa3e2e04dd2e86997fc6c69a4e4f91a919367f8bd01ae2f2734d0b47a440ee912151ea1049e1653479372192827e570b14606b9fc951e914a423e7e3ca84bb01468f2a9ac9daf89f4d84e64e8f26c9769857ec69f13a69a3e165dc860e09ea9c9b4a4ff3f28c07f53cd532429a651bfc1a69932a5290942808ee4da0e8f8dc142544092a993f82552e139489ac952350325d1f7515c13b46e7281a24c6a30ff4494e192a725cfe992ee6a23c850bb8381fc7a814c93e791353491a428f280c1425c7f328ae2a8819e5329520e0653d8d646ce48525dfea34d88f11f0f09dc3d0a3f93f218583191310b1b7f93ea308503f914f6429e5219e833c6d465ea0a4fa6c13e7943d059e8829fd3290a9c11337484d6829054c896cfe0e8f69c444a846a0461030ca501409e4139809fcf6952854e4f813b012067a6b2551e1369909947c4c9f0809fd1e9585817d324690a79085878810a787a64f29b27c8f07f4cc4c47a8c3c92e27d464789b079539fc7723ca34c9769588847964a326c25cbe3f90a22e938bd1e4c883a8c8f4a9366125226c9595a26256a723d1b8bc444c82368f27cbb491e49b428859e52e5da860afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block390 : Offset 82 0x6029000 0x7d7e0500409 :=
  check 8 8 15 0x34d0b29936912122125326e0a99079909a68a8d34482168e87084d0cae95415323581549a8725420691224794566e9f9ad0b47c442462a9082c68f358af2726e0a91a128884bc4488c85154161707026cd7119e90b44442d2e3ca26427f835c1c35a6c2351135a3d0b82844c2c9b12b224913a8e23c9374323c1c64e1ad3646835c351541617074ab044d810182cdcca44a3d0f10542bfe3611e8126427cd61ec994a832d460a8d08dbfd0f27d0a3da6e2212b1543412a6f47a7e4fc1489085358974a86b7f84adfe4fa147b82a6d82a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block391 : Offset 82 0x6028000 0x7d7e0501409 :=
  check 9 9 21 0x9f08f409321031546847d1c9f91e4fbf49b4ac442f80e69f93d651b405214a84ca5483a347b888950868f1dc9913afd1ac9b1ed9291c148484ae126b468436132b4540cb119ca2a82c6d364442870794a63154050542452e9288a0b1b69a46ff01e67a4a93e817ea1a90880c6dfe1fe9906f28c941327f23e7e37842d45ff1b3f60a1128f21411e957ea648d040a8d1aff01326d92c9cba08517975fa5188da3c9f264a34684cbf4214de8d27e570550a221174ad244f4657ea020c25353695215fe99121a19321326d2047fa8d214d8204f28549515132a3485a67e84dc8e992041ee560ca454c902fd03c984654ca6d2b111321bc8f27c99086954de9f9952b065378329bd174e92e4a82f105324793e7f9385349d9ec9c4ecac9f495fa05b32a14afa753d254237173f91e9927da67f80ccd21b495405327f06d3492a868f6ff27d37056083f47ea3c99508939cd223dc14791fc0dac12460a1e445d83054e5fa9d0794c82cc9d822ea548d12a20a732220ba414a8f27f4c890c140f7051ad3a073a1a0a414a8fa7f0829fd3a3e902fd6083dbfd472b11a09d7ec5d252051e3d9fe6088bc04fd444f20ff110fec11ec994a84cbfc8f51839a440f73b37845c9e914051f270489a51e4343da54378f69d609fc8488f4cbf60a6508abfd464783c92b1704cd55174a8f27f28d820914a9fc8d1a52188a240794a9ee22434204ca791fc8d2553220a6909182902992427d07b829fe9d2249f081358ca1fe6543cf64ca558211b3c832924f64a8d6ff51a6d92a71fa12afd485014789b083a54962524f42502378ba226fd468f28f85a46429461bc0db272e83bc9d0746d3f485373a9360eefd28c2ec1d3726d3946a3e0abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block392 : Offset 85 0xc01a00 0xfafc0a4001 :=
  check 9 10 17 0x50c2570b15c7ea1a540ee4d25a3c41d2a11b1109b88c146f2547924d1e44c0c2551a1cc7fa547fa250785a5c0a70b04062f374a526951dce613644cbc534861a4bc97a2424e5e9b1dc537f8449e42b92f888448cd267fa17052551ed310f8590912f39c450b6982267d23c9e31a564488120c8f41d2b1f52b0b4b90b4bc8f12a9740c85879478ee8b9fe4ab4d3e07d47c4425e47a65a66b3fc083889fe634b93e69a5536b52ec2351e17c8f4990f0634b9265a8e68f8593609b4b8e743097838974da2e3ea36d342dfe0be9323c910950933e922d396a1eff0955d848aed1e4d8a7a0cff204934bc2e1a05298d0c12f2b5da430b21e21a911b4815d96a478418f66520e8d244814ba6c2050d1ccff498814b96a22a8d2d416aff3b9f4814d922d388840cd33fd2606f36a3536550ff4c9a41cc95a084d9062291926869fe9182ac44a93d8aa4280847a1412197d7ce65da548310d4ace65d85d1bd123d90681a366382840a5c1032f318debb2c50304f1bd2a58c3c4467e1130912a42aed1b40ccb050b1878318de952c52eff27d36a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block393 : Offset 85 0x400000c01200 0xfafc0a4801 :=
  check 8 8 14 0x23e228b9722130d24d0b2e52e9f04ba658a42a1610ab93fc42a3c8308f90a069726da65d89b04fc2e4e49a5c08f9fd064e0979ed7297909fed32ee0aa5042e1a9925d02204a59082169b4394abb43d032060f64ca3d0d3fd362428f43cff52b4e22b51362068aa4c3fd364cad488a0a9149da616b2143c2233f3ec351b10f3c9368f5d84d9a67b04865ed33dc150b3fc0819f8f3438885dc35212e6167fa3d2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block394 : Offset 85 0x8000000c01200 0x40fafc0a4801 :=
  check 9 10 19 0x43d1a4dac4a50e243d3652ad4a709ba781954e6d09aac4b536ca453ae61e62a5c08a97b795390a125a90e8d8329124da4c8787b4c11263204212951acc68d82bcc419c823e9c50e9b5a80ff33cae170f2ed0346c172798789b8d9024bb4d4a12186c0cff105869317fb4d3e05dd0cdb2327c448894b902819768793e9b097c8e367fa1a0debb40c26ca232955021212ecad724fb154e850b58da1e52a065d87909744a9c9527d1a26f0f8588503cd1d129f25da608742ad49f25c9112eb14d810f0f5aa6ca704893d365ac0c2e64a89a364141762682a949b4888510aa527d6a3cb4c10ab54d94ebb2b85d07b0968e452873e85da068744a6c1229b2791a0af032252d4547342d2124c7969a7cb904498d2e5da9cda067cfcc669a5c9327c5392e859a652995068f09b3154e4790e0e2b529ce60894296a4dcbc8704ae62714d56a539ce1e21409193e7ea742a6c710e626d22528cf3513f53a128d8ce52b160625e7fa4c1cd0e4dac48f0c53988f81a7e96a7c21e8340d0e13d0f27cff4d94a06bb7d4c4264a1e47126e629ac0ca547ad5a60eea510ec50ff4198a4f91247b4c3fda63154e5ac240859ea9d8a8590b438f2468419cc8f1947958c3c24a7d52858cd4c55396a4f99e44c0d2e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block395 : Offset 85 0xc01200 0x840fafc0a4801 :=
  check 8 8 16 0x16a9b0874690d4258a908ff4d9125452182a9c0e69f2e4b129e0a27ce20328e57693d843ca7cb5296161c42125d8290e911e49310b48a94972d5a625c122b1162bb3ba124fc2c122d34f92e52c15361052c6c7174dc122a5829fe5398c10abb19c792254e8d1c4d30bb5896a9b8da3c0bb0b5a84256a468f26b4f94e43444884c2d1eb526ca52c61e042cbaff96c3d270ff9f82d6030b3149133e5b0d10ba8c144058a08744c2d6a10162cdd4f094b843e930b085a949f93c15a602d5630b939cc13e58c9e169726d03095ad49185c24069a3cba9f488e2539621229f29cb109134ec24da3e0705928174ce39a9cb1047a45624d90a1854f0540406786a1ce24d823e12ff69ad63699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block396 : Offset 79 0x34040001 0x3ebf02908040 :=
  check 7 9 16 0x4be52ff11e498ae4e9ff0507f6081cd0e4be56fd4c82665e85244206853ca42c18881128f9aa7412b1711742cbc9139a1a44849a251e4eb049b82a9c48847a254610548a3c484fa3ca8e221032b2570b40c4ec5dfaa5040a8c7f83ba547940946c19487fc253252823e424d214571fc48506479367914781a5e86a2e0994d8fb593fa1290a16871214798a7f8ee86a8e22b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block397 : Offset 79 0x30040001 0x3ebf06908040 :=
  check 9 10 19 0x3ba058247ca44e820e958593e1a95a1299048c15fa9190206f82a74791acb54782064235ca421a5137886a46470560ae4064b065e2851e4290317424c548e7aa721682895c5c4d60ab97e81ce2f431298bad45324208990a1b231be0ab96081932182a750d6594a7f1020f281415967f87f885a05832910b86a027fa6421271409fe608ff112956a062c1657091e42125d6291a7e82764286c2e4f072224687f049c1d0d95a360ac15ca5c2727e9febe257214548d1fd0d9b8c5038a4d7252c84fd4365e12997a2a659830d7f82362a86b0442820f5194993094d4c18682066b298abfc173093f815d6a7105aa64b9959fc8723e8686845502b50226732d31a948d324999a815d7260cac997e87103f9252eff4340be973e8a54490e48ae48562c442765607f44a747923c8590a464b9fe444224fe3ac849145415cb735022a6b3ea4c971fe56fd0456466b448ea4884552288caca22125d4bb15720c93f9269d0909c4eab9234ff23d0d60c167e0869fd2a8ab0490848c8caa48d3a3ca122e412b159091a48c8c03bc8caf214352ac9608112c59dc852352c164ea304ea9d968385652a8d196a72959249c06b53a74c180b2d0749413acb5294efd1fe2e102cb23c12ecb23d02a527e1550962ad4544c59b87eb061aa308f909fa60829452b167e60ced2121d514d546b9888222717eae4284e619e735c94a8f053c84713053a47b2c31435a454132cfd4e8488c448ca29d29509088b14fd454fa3a8e2444f24bcac2e94a1239fb1622895c821a9191c9cfd44499324950ae9360a8e0b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block398 : Offset 74 0x600810001 0x7d7e052100820 :=
  check 9 8 16 0x2a30d049cfb0733d2e5180e6a325ce2ff84a2a0979587d869c51545d832940410f7fa369a9ece26082ecfa851ec33e868599686a065da5cd2084d0ce30718c2aa7d90a2a81b14c11fccf0fe0667f4d5032ba023ea0ea340c4433e1e62a4e60898c5c94b04cb3f92951a060136713f8e74b23cd394bfe1225b2f808959fd353149b4241ad1e0852ba6cc54d48f424ff0f11b989361fd8b0301fec53bcfcae2131b4fc9b184fe358c586a6a212c581a8d0b88a644d845cff1b4789ca36631fd961027f2b30b48cd326cff608237358ba467fa164da0699047c86168b84d9ec25c87349767126653070819dd1e83b2c48e1625dfe69902c18690d4ac972ec45d2b2a846d1f172ed213fd0c4a61e95a425d88188f8d9065dc5e62039994772ecc68725cd33525612138c1d770b03dca415e1e9921cfe0653fc3d0742d2e4357681a6e22b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block399 : Offset 74 0x600804001 0x7d7e052110820 :=
  check 9 10 20 0x1fe91026f31329fc918b88dc5d0383a3c073539762e40cfecb041e532b85a36819fe0a78d883bfda681976732169111e102bb0caff23d37a18b8d3d3d8d9fe2ec1021f1b8ba56639a9362069308d93e069b42d821829b09b6483eca5823899e4ccac6093d4790e4c9063bc5c154f60b2ce67b1b4dd2112d4fd37329328dcd62e2b32918d1733ca748410b96d548e9904d996728aa1649902c1959970f043b2e6e47a628aa5667a2e1367d8dc0cfe1298390cff4fc2170790a3c41d0b95a42c14b821f2baa92147c1c2eb2b484c64781cc832b9484dc827f8bb0577112361371b25cf61371b4c8122ff8dd0d0b34d2724d820c19bc54304c638a568391a23c7b2648321c773f911222c15d8a53fda71b8b8126d349c974e977072362169746cbb83a3c6791b3fb2c8899249b064209fc5e6a8f09369a4e4db044788f6088f4eb2c69843d3c9b34cfa14f9cc9d3533e2f1b81c141267f25cbb42e2210f37a4c96a5282a5d1b07f49893a5cf65da5e8dcad8265847c0c1ee5a1171ccc51e5da0ac1081d6d1e49b2c9910346c9188845d1e5da5288cc49da45824cd3c8d917111baa5c98a9d824ccacca03d91f51819771103f91a8f2669f1b10311a7f47926cb34c11b20c443ea34713fea2177174164e24c49c14ff69b04ee0194f71b3f92e5dc444bdfe0bb88cc4919680bb2b904e230cc526088c6cae7f0febb40c7b34c9d3ea0ac14d826617271658899f030ff2186d85a0a9743c21667a6d272181cd1a7d4792244449c151760aec4152613f8ba1c5f5d890c2cff4b8237519cc15173d88b9f49160b4e0f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block400 : Offset 74 0x600800101 0x7d7e052114820 :=
  check 8 9 20 0x3140ae9b4c89b0c68f3244793699246721fe8911b2e9364491b309063c9029923e1e46c2ba3c29d8a9933e067f13f3281fd93674bc0929b3f8ee62986360ae3fc6c819091e314478ff1b1e606a32561ff2d5191e8399e65862cfe0685a5c04098cff4d8d80f25f8d9032b94aec0fea332e060bb88c865269869869c1d463fc8517479fe11e911360af414c877479fccb2ec3fcfe3b8ea2067f1de224891e0eec534c449fc7526e42a38dc144e42053249d1e62c6c62853a648f8dc0d213f92e5d8316370503fc6e23033fd470116fb1830832ca5464b914bb8889b85807f93dbe831b0809fc9123ccf2ee371181853b4c446363290203aa4481b19951e7f2ee2efd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block401 : Offset 74 0x600800201 0x7d7e052114920 :=
  check 9 10 20 0x7f0fe085409558a60c44cf10e3d840c9c252fd509930f3fce611b64a649d0c94cb04853f8438fe855d87ea6505275a667c5c1fa9932d158b832e1e9fa3684b162213f93c6c9d82c0c182d3949fe09960d6662ad87ea7499324102c18d9fa4e9fc4d5929391a4c9fa4ec3c26582d39e97622e88cc413305445833d33e06869941fe811849151884a053203fc550264c5cff608279cc971bd422531714d7e89712e8528d8b1100de7f34ce6c1314fd2e93b0500e67fb79fe87c4481238f21373f92446dfa45cfe7f9cd8227aa349d0f40cd350a643983162282c6d32039d0cf64c9fd036081097f9ee867f050c24f63ca2ac549c9351b24cf2087e83fcde0a0ff519ec854c902c10879fcf622a41099468ff114154648837c1425282d0cf640a2e7f60b24cb2b1056594603dc9cd382974698fe88a658207365a4449e5ea3274ff1053fe364159681a2e8892245413b21a2c14ff434266371744491609fd92890858284b88742c45052343ca8c204c20c67d1e546429a6996281f61b292248881acc3114141fb11979ff0d40d468780926123cacfe69a6582103889ec8682049f3f818329ecff41481264fec1046cf63f979157f8a1ca505264fea36499e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block402 : Offset 74 0x600800001 0x7d7e052114b20 :=
  check 8 11 16 0x4a5375924c3a9271cc934561280a3624e1a7f096c35fa09395a1a319fd920ee4798d0283886cc48941d29468949ac3f4e67f24c8103d8d8617e9930d06493c8d9fc0d3311035cfd012792608d83912699ac430fd3991a4c8ae4ea4cc92f84860e930e2c94787516fa1cad0d24c498ea5710995a64fe4bc14099889fe360834326446ce6c912604cc6cbf433fa0a8d286124b88490946933291014db25114161aff03f98d0220e9723d1a2f83fcdd2946d034348f15d110ae8391a934060a0613fa344488d8d8892461a94c158a1cc3f62e8f28c41d2e20e974790a51a041cd820c1154e60e6fd83c5d1e51a3411a77498ae0ea773f48d5192e6781dd1a3a923174851e42c1542bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block403 : Offset 74 0x80000600800000 0x7d7e052100821 :=
  check 9 11 19 0xb129c2751a3fb2c8541c14ecb30562c90cb8a844d7250a028d7ea4a9096a14ecb58843e2a7ea9d9317010f0d4d9a42262e80846e7e87043c4e624f51392a6a8f69a656a26412547a667ad33f417535908cab90919eb14c953893264117658e6911ed4e4b927352d44c8c14fe1a8da6c609320b58da64fe378b987b4d631101be36938bcc124d254851e3149d13a6483fb249d4c90a11b4293c9360cfc27e7e9754260834e22c132818cbaa1305128f025d1f3550b3d4e1371b0878d93a1367d3fa6409d499bd36c10cf5393acb58c148490545c163114d8fd105529629b0b54c962242a582a8cff4f1fa16a870b13fa6c224be26aa52d4c54c90e58a8e2229421d62991c4fd3045ad352b9323f98a0fe57528244af4d1c48791a8e0b3f050a350e7eb3e361221958264cfc7f09b13f9aa64d333e22b507f64824e6a69cfd4f41c69ad6220c993ce41371b4c83f9f54669cfd3533ccb82ac61a05ac6e6ab1264fd019691929adfa9094258a9434c4fe26236929b5a686a656a44d4a49535264b529563110ea14d93849dfa5d469368aa2667a42bb5085162e2f29321444975293226a26d351d4a592a2b3f4841399fd866b17135294af2758c151e7715914f0d4d525519628a843a8c24d46b13f8be1331b0589fd0ecb41d9e050ac66a6098b1b4941135290f4192849d3b6146cb99a992fd0d34c89d09db0cd51b7e8a513aa765c062e13534e4243c2267ad33f5824c809165933371ecd335cf58aa708f848c54bad425e7e8d867256d33f4b948507314d61325ab4cfd3ca94468fd5c93246c2466543ae4993f814b1b2895d2521d1e5aa8c27e8733e4a5281fd1e3d9771728d1b9a96a1370f0a787b047169ac62281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block404 : Offset 74 0x1000000600800000 0x87d7e052100821 :=
  check 9 8 20 0x7548c143e820aff10593b25367e99532c1034d371134827f2d49d2e8dc4c872620413fcd5291c425f4b94c25fea34cad48384dd7ca39381fc915d87fc1d2e8f1173fa651132c4d87fa6c8723cea8296a24f053ea224ca8e7e039ad47547a64217073a82d6233549c0b5a4cbd1141d1e7fc2ccf4ca5c4d84d6267f0b597a2283a6dfe91a4ea300eb25a4c2d174451e2d546bb96893ad45a9fc1fe22a32349183ea3d765a94603f96ce43eaec8d88a6e364145a8993e8ba369267f0ff5a8ca195220997fa8d1b2ecfa4ba6c49e0a2527d2462a8d1c58204b9d67e244973dc1c24e9182a2e7fa2a9496ac11113fcfa48a8da6b104ee1618b3f88894b2c3167f11306264440e2cf9fb2c8543a5c21f354251b8984d6371742c974250e88a656a4d91132446e232b0bb25e8a890c13261e12729446562ed36939ac49d8212eb92262267c8446d324797265a1d4e0923ac9c4d54f3f53c213674e91a3a9fc1fa87429256080ccff214d56b11095b24aa8d35a9832945612ff5186d2744894609b60aec7349d1b244973687349c974ec9404bb3e530f929224a582519a68da22650a33e83e946432764e6789b8d972879a67fa2e7524e45e366984ba3cd328e0e0e71712e147073eca4c92452160c540d2834b83ec45468bad56281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block405 : Offset 74 0x600800000 0x1087d7e052100821 :=
  check 8 9 16 0x1a7070be478fec108da1d212c51e11a8f214c983a849e8489948960a3642a9c5281127f2fcf4cb1cd4e1fc11e7f8aac4a514a1215c9626d3fa9c3f865a9c8f589325a94b35027b3f2ea14cb5394ac587823e1f4303c9fc8da188d62a36a72d4a55d81fcf660ac4a50b16089b99caecbd352c48987a428da9da71121e294a78d9762d4a52ed158882953a5ac3c1cd4e5ac6d97010c59484d51f2f5d832d1e6b1e54a4c93a069d2d0fa1a4b614bc672ec43e524ec2765288b4d1b2ee5f2b2360e63f8f642a7433b4cbb194d60286523d5298b4d07394a746506b3f93a488e6c93c831652a28ca9932c8f43cf54efd (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x1802000000000000000000000000, 0xf028140002000000000000000000000) :=
  (branch 112 (branch 115 (branch 124 block0 (branch 125 (branch 93 block1 (branch 129 block2 block3)) (branch 126 (branch 94 block4 (branch 78 block5 block6)) (branch 128 block7 (branch 129 (branch 96 block8 (branch 131 block9 block10)) block11))))) (branch 125 (branch 100 block12 (branch 101 (branch 92 block13 block14) (branch 98 block15 (branch 94 (branch 96 block16 (branch 126 block17 block18)) (branch 90 (branch 114 block19 block20) (branch 114 (branch 96 block21 (branch 92 block22 block23)) (branch 118 block24 (branch 126 block25 (branch 130 block26 block27))))))))) (branch 118 (branch 131 (branch 99 block28 (branch 94 block29 block30)) (branch 133 block31 block32)) (branch 124 (branch 135 block33 (branch 131 block34 (branch 129 block35 block36))) (branch 126 (branch 135 (branch 80 block37 (branch 92 block38 block39)) (branch 129 block40 (branch 131 block41 (branch 133 block42 (branch 95 block43 block44))))) (branch 129 (branch 101 block45 (branch 96 block46 block47)) block48)))))) (branch 114 (branch 99 (branch 125 (branch 96 block49 (branch 126 block50 block51)) (branch 127 (branch 105 block52 (branch 110 block53 block54)) (branch 133 block55 (branch 135 block56 block57)))) (branch 101 (branch 125 (branch 81 block58 block59) (branch 129 (branch 90 (branch 103 block60 block61) (branch 110 block62 (branch 75 block63 block64))) (branch 135 block65 (branch 133 block66 block67)))) (branch 98 (branch 126 (branch 124 block68 block69) (branch 124 block70 (branch 127 (branch 91 block71 (branch 136 block72 block73)) (branch 125 block74 (branch 129 block75 block76))))) (branch 103 (branch 115 (branch 126 block77 (branch 124 block78 block79)) (branch 127 (branch 116 block80 (branch 96 block81 block82)) (branch 129 (branch 96 block83 (branch 126 block84 (branch 136 block85 block86))) (branch 133 block87 (branch 135 block88 block89))))) (branch 96 (branch 125 (branch 115 block90 (branch 124 block91 (branch 130 block92 block93))) (branch 127 (branch 110 (branch 81 block94 block95) (branch 90 block96 (branch 115 block97 (branch 75 block98 block99)))) (branch 129 (branch 115 block100 (branch 90 block101 (branch 110 block102 (branch 75 block103 block104)))) (branch 124 block105 (branch 126 block106 (branch 128 block107 block108)))))) (branch 94 (branch 116 (branch 129 (branch 130 block109 block110) (branch 127 block111 block112)) (branch 126 block113 (branch 76 (branch 110 block114 block115) (branch 71 (branch 136 block116 block117) block118)))) (branch 92 (branch 91 (branch 115 block119 (branch 127 block120 block121)) (branch 116 block122 (branch 126 block123 (branch 81 (branch 127 block124 (branch 125 block125 block126)) block127)))) (branch 90 (branch 116 (branch 127 block128 block129) (branch 91 block130 (branch 81 (branch 127 block131 (branch 125 block132 block133)) (branch 76 block134 block135)))) (branch 88 (branch 116 (branch 127 block136 (branch 129 block137 block138)) (branch 110 (branch 91 block139 (branch 81 block140 block141)) (branch 74 block142 (branch 134 (branch 56 block143 block144) block145)))) (branch 84 (branch 91 block146 (branch 116 block147 (branch 81 (branch 115 block148 block149) block150))) (branch 82 (branch 116 (branch 127 block151 block152) (branch 110 (branch 91 block153 (branch 126 (branch 71 block154 block155) (branch 81 block156 block157))) (branch 74 block158 (branch 128 block159 block160)))) (branch 91 (branch 110 block161 block162) (branch 89 block163 (branch 83 block164 block165)))))))))))))) (branch 115 (branch 100 (branch 98 block166 (branch 90 block167 (branch 110 (branch 89 block168 (branch 124 block169 block170)) (branch 118 block171 (branch 126 block172 block173))))) (branch 98 (branch 91 (branch 124 block174 block175) (branch 126 (branch 84 block176 (branch 83 block177 block178)) (branch 76 (branch 136 block179 block180) (branch 71 block181 (branch 131 block182 block183))))) (branch 103 (branch 96 (branch 94 block184 block185) (branch 95 (branch 81 block186 block187) (branch 94 (branch 116 block188 (branch 126 block189 block190)) (branch 92 block191 (branch 90 block192 (branch 82 block193 (branch 88 block194 block195))))))) (branch 96 (branch 94 (branch 83 block196 (branch 82 block197 block198)) (branch 89 block199 (branch 124 block200 (branch 129 (branch 110 block201 (branch 126 block202 block203)) (branch 74 (branch 139 block204 block205) block206))))) (branch 95 (branch 81 (branch 84 block207 (branch 90 block208 block209)) (branch 129 (branch 90 block210 block211) (branch 69 block212 block213))) (branch 105 (branch 94 block214 (branch 90 (branch 129 block215 block216) (branch 82 block217 block218))) (branch 94 (branch 116 (branch 93 block219 (branch 75 block220 (branch 69 block221 block222))) (branch 126 block223 (branch 131 block224 (branch 76 block225 block226)))) (branch 92 (branch 89 block227 (branch 84 block228 (branch 74 block229 (branch 129 block230 block231)))) (branch 90 (branch 89 block232 (branch 84 block233 (branch 74 (branch 77 block234 (branch 70 block235 block236)) (branch 129 (branch 91 block237 block238) (branch 69 block239 block240))))) (branch 82 (branch 78 block241 (branch 127 (branch 84 block242 block243) (branch 71 block244 (branch 64 block245 block246)))) (branch 78 (branch 89 block247 (branch 84 block248 block249)) (branch 88 (branch 110 (branch 81 block250 block251) block252) (branch 84 (branch 118 block253 block254) (branch 110 block255 block256)))))))))))))) (branch 116 (branch 127 (branch 99 (branch 110 block257 block258) (branch 93 (branch 90 block259 block260) (branch 129 (branch 110 (branch 126 block261 (branch 140 block262 block263)) (branch 130 (branch 94 block264 (branch 82 block265 block266)) block267)) (branch 81 (branch 84 block268 (branch 79 block269 block270)) (branch 141 (branch 69 block271 block272) (branch 75 (branch 153 block273 block274) block275)))))) (branch 129 (branch 130 (branch 94 (branch 96 block276 block277) (branch 90 (branch 134 block278 block279) (branch 82 (branch 92 block280 block281) (branch 110 block282 block283)))) (branch 133 (branch 110 (branch 92 block284 (branch 134 block285 block286)) (branch 126 block287 (branch 94 block288 block289))) (branch 136 (branch 110 (branch 92 block290 (branch 94 block291 block292)) (branch 94 block293 block294)) (branch 110 block295 block296)))) (branch 131 (branch 103 block297 (branch 118 (branch 99 block298 (branch 94 block299 block300)) (branch 130 (branch 99 block301 block302) (branch 133 block303 (branch 136 block304 block305))))) (branch 133 (branch 118 (branch 134 block306 (branch 144 block307 block308)) (branch 126 block309 (branch 130 (branch 141 block310 block311) block312))) (branch 126 block313 (branch 128 block314 (branch 130 (branch 99 block315 (branch 94 block316 block317)) block318))))))) (branch 118 (branch 125 (branch 101 block319 (branch 81 (branch 99 block320 (branch 84 block321 (branch 79 block322 block323))) (branch 126 block324 (branch 71 (branch 131 block325 (branch 136 block326 (branch 141 block327 block328))) (branch 131 block329 (branch 66 (branch 136 block330 block331) block332)))))) (branch 127 (branch 101 block333 (branch 91 block334 (branch 126 block335 (branch 81 (branch 141 block336 block337) (branch 131 block338 block339))))) (branch 131 (branch 99 (branch 81 block340 (branch 88 block341 block342)) (branch 94 (branch 93 block343 block344) (branch 124 block345 (branch 134 (branch 88 block346 (branch 100 block347 block348)) (branch 89 (branch 159 block349 block350) (branch 84 block351 (branch 79 block352 block353))))))) (branch 133 (branch 101 block354 (branch 91 block355 (branch 126 block356 (branch 71 (branch 136 block357 block358) block359)))) (branch 135 (branch 126 (branch 92 block360 block361) (branch 91 block362 (branch 71 block363 block364))) (branch 126 block365 (branch 124 block366 block367))))))) (branch 124 (branch 101 (branch 88 block368 (branch 82 block369 block370)) (branch 91 (branch 133 block371 (branch 137 block372 (branch 127 block373 (branch 131 block374 block375)))) (branch 126 (branch 82 block376 block377) (branch 131 (branch 88 block378 (branch 82 block379 block380)) (branch 136 (branch 88 block381 (branch 82 block382 block383)) (branch 146 (branch 81 block384 (branch 76 block385 block386)) block387)))))) (branch 99 (branch 92 block388 (branch 82 block389 (branch 94 block390 block391))) (branch 94 (branch 96 block392 (branch 131 block393 (branch 136 block394 block395))) (branch 79 (branch 105 block396 block397) (branch 74 (branch 90 block398 (branch 88 block399 (branch 82 block400 (branch 83 block401 block402)))) (branch 129 block403 (branch 134 block404 block405))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = false)
    (h97 : c 97 = true) (h123 : c 123 = false) (h122 : c 122 = false) : Goal 201 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 201, (0x1802000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 97 ∨ i.val = 107 ∨ i.val = 108 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl
    · exact h97
    · exact h107
    · exact h108
  · intro x hx h
    have bits : ∀ i : Fin 201, (0xf028140002000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 122 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h85
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121
    · exact h122
    · exact h123

end OMA.APpair48a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair48a

def c (i : ℕ) : Bool := (0x800121100085008082400118021000480820440010b0800200 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = false ∧ c 97 = true ∧ c 123 = false ∧ c 122 = false ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 200 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 200 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 200) (d : Fin 100),
      0 < d.val → a.val + 2*d.val < 200 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 200) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 200 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair48a

namespace OMA.APpair48b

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

lemma unpack_cover {c} (h code : Nat) (s : State) (hs : Valid 191 c 0 s) :
    let z := unpack h code s
    ∃ j < z.size, Valid 191 c j (z.red, z.blue) := by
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
  ∀ c, ¬ Goal 191 c → Valid 191 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 191)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma check (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Clash s := by
  intro c hn hs
  have hN : 191 ≤ 218 := by decide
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
    have hvm : ValidM 191 c g j
        (Nat.land (unpack height code s).red (tiles g (low 191)),
         Nat.land (unpack height code s).blue (tiles g (low 191))) :=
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
private theorem block0 : Offset 85 0x180c40401 0x218140a0000 :=
  check 7 7 14 0x38c74e69d1322153a5c91a234414e69d264b940820d029d45c3442562116b946842d0b0d4e823546429730956a7c4ce3aa913608192aa60282844a341228346ac45b84696e773990a4da749bab61211a8b15a0beb12b49d4689d4dc24a911154c0636142f511a0775b9cd3a54a2c08d3ba74ad21647098781bd369d285014453521a80a22a92b48d10f8ea2250a2deee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Offset 85 0x180c00401 0x218140e0000 :=
  check 9 8 19 0x8b172ad434dd11b4d848d373343d1b1bd0a00ea4338c94a69b184b9235520e5a0aa410e8d99a371f43cb32dd1611220c374f6419848142a6c2bdca42a34b7848b3038ccc7345a128d084a7c572347b42a6c0854f9be3a2a9722671b4591aa97baf421aad4593a22c45b747513386a755209945ab42063a0eb0154a7566047a15ea6e9bc0999abd50a4ea7c046c74cb356e81c8de997aaa4106dd4882661a832844fab50a20c3388699cdef5375094eacd62222f711b80aa442880a1552348f21363d4096e43a742150637425f23444ce439d4491eea92bd36106411a44d4651c90213599c85ee88a6c5caa4af9298487823b354683a902b9104873751d5494e6626b39495214cc9f43d064dc0aa0caa9408ce8889ca7332749f7b9668b11a0c28d578f292840c953a24a7725e9f194dd0ce9b091c951d4d50f4d98c90848507254f9125c916792350b095ec2c22c45a34a35c90a0b739c94123256eae4b1020e369d428c25da661a08da650958a1409b4090645d0e928c82053638d0c46d0f33850c94ef0b4296e9d59840a741628d97859c65352e49b8d88d23ab12ecb937427ce68ca764709021c3eb68b7282c6130b1c443d62889028d0e20411a47301444c212520e2261849029b07b40842e866146abc5b9125891a38842d6309404711bd0a9d09d234b7ad8711068d08330a04892dc9d85a2d7b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Offset 85 0x1000080c00501 0x219140a0000 :=
  check 6 7 13 0xdd1492e5fead033b75023a9220376233376922429d5724c849bb43b62a44a2d5b0d115868830b928a2c8728419d3211128962558aa15da08b9a99411f374590eed2c5baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Offset 85 0x1000080c00405 0x219140a0100 :=
  check 6 7 15 0x498184f68323c9358943150879ecc649a2c0b976ac62b0d22405f3b88699d0645bb62a44aa410d2ea0d129d133809261ee8d204136eda6962833d87683dc0506498c26544a0abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Offset 85 0x1004080c00401 0x219140a0104 :=
  check 9 9 19 0x30c9562dd1ba9f2b40993d906b16e9eab30094bfca675a5b75720dd0aab324dda869848d244b95680d27b319268901fe40a34a733278814995add30c3bacd7a8b0dd6791207740a42489360554092333485294193c09e774091a1633941932cf2261a9597a01025541bb47a0baed2f5173901c562834c8a64497a45822ccf557693d669d1120dd999555a4c9425c9866780ee5529a0499ae491264106b14e95a6eb3e1a006a7b4da85da3b55a469ba4ec8c0cf29c8486ac4824da0c4ddeac34f815f33ccd36208ee45bb448e3a40890a6445a05da9d23a13e61285daad13243431a7c86a749124ca17a89bc255a0994199c7b27c7118c93284c376ac56630c30cee19c1ecc288c94c31c53603193d367b1dd3e4e9265c9132306e3b51e959164f827eab2322c40a3c9b2986909099c5343536612e4485367103093d363391647a04c61163191c1c4868f49b743891b0633d8d23893c48cc238a22674d818cf64f4f9261029d45acd7a850812c4755991249426562102c38e8994eacc8d7a8830ee445368526441a34b910a890269dc63278214ee3ac74f5459020e28b0411c4b12a9369d102020d049a51465164d93250838a6ca131a14ceb37681869f4291b1d2e4ed08b61a257a040a2e8299859cad1b86a4205340886bb5063b8102cf2993516554681028f2366608f408e33345a46555ecd4246660b3459363b91f35435321c48d8ce9906141a4441a3c27683acc352b58832ac4ed04347eed2cc8b2a932814e820573335ec9411d59a64814859e8690d2a21029d22c8f929544ce8290c75da0b99294c44a2d7a48a15baa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Offset 69 0x1000080c004010001 0x259140a01040000 :=
  check 9 9 22 0x2cc0898e99662598a246af48b8102e79a994855498611d4695244cd41a502855ea22dd11208167a761a2869591e895e82765248a3a4f4446104061b1da582dcee933084761a8d23d0abd1022dca0a03352150d8eaa5baff059a863a1431533d1a04a4a6811bd1d27840d256686b3d3a56bd4187153396e0b940a22dd4561a23289112308ea61926dd5e811d5b955525097a2f93c3750c8708550825686944a126a15525e82a502352853a67598958836e8be09d8c8ea98c852b5999c0595999c8f959194c5095ecddce20411b155493a0e2a92f5ba5093cb31dc374ca3ba6e0c6a12b62a5f2120f2ad2862ab921c23498ae4a10509e4bead2162a0853b8dc715987515238a14ad0408e24f5495a4e95413a83328ee3897c102931c62a3095286ae5ba4394c15ab99b88ad35121152e97244955ba8f0611c4b99a823552569562a43ade2e08390a251d10211aa98ea12dd7fbb47f87abfccf11d02059e3d9bb4946ae40e28167a749982c5c25247215babd484a91ea11aff45ca96ea2a67ccca61731520a13d7a890bd82842c162e54844c7423666bd7fb7506021a2e8cf49679bb3546c14f52a49880ff9a99cc28d11e85225babd6186eaa421a4f0a140a0238a160a9d2b4bd59c6c56889115268bead275da02684d5c9325bd0c8324e0a8d08144803490c9a53a18414a681474b77a93d9e49a74ad15a24285415120938ea8450ae62aed8b8f50a14688742a5622a3ad0cb744bb4cf5484382695408bc750f253d49a8554bb505081429523a8388154e23ad256e4f24c81828408dc20632a9285da9d1320852699c4e9325f21ddaad59813a5f98c94ed41449a9a4195298a2417d024490a03aadc9e711a4814eacd7b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Offset 69 0x1000080c004010000 0x259140a01040001 :=
  check 8 8 19 0x41a748d264c302759e6e94c83429dcad02449a05f3bb0c8346c8d15275ea0998ebfd0d6eaa409b80946460d28d30c9b3fc1868d29906776e87fb75523c93abd17a0813b94238936852453a0416928558935ea569052f49d9b854b7448ab4a12f405d26a153237a765eb30794293a6782250aed274cf5495a24c1da7142952891ed7a2420a2558abb4f50b1054a644da847e43bb50a08776a8499568050c9646551c6924da14b74e4215025496e4d922f52b40a6714084ce46411c5069096e4dbb53ab320a031bb505309fe8e8e323031985da82acd3610a9b548f21da84c8c097c14a7233b50a418ba5bacd3a47af4cf0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Offset 85 0x4080c01401 0x10219140a0000 :=
  check 8 9 16 0x162b301dd532333e3a86bfd0921a54a3413e1c438a6eb327d1f84a148d5097211967cd41166799c3408e99d9e51bfcb19a9ea8d4444ce2286826f217fa1b336788c99c86a6c89285660e6a126ca32249f23a928e259c46468554bb413526c750d7fa222228d4881468d944b18ea1aff4041413abfe3a08da2e3a5d889628526210b378882ca8d1226f1d23b0d4659e8d54972e50892cc733880ff58c74a323468444f63893f230309ee468d8435db334451b3393eb3224ff4d9722251b2cd1607188a14398ee5ca3422c9a1cc8b38a2552bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Offset 85 0x4080c00401 0x10219140a1000 :=
  check 9 7 20 0x2b49d1099a9263dc7409d33cce55a0854c64650814d953250815e96221552dd86826a631f8f68522c9d84bb4426a29284fd332248d8ec6509030acc7192a129b4289b13e892048d5480eaa942b949d13a5490242b7407346af66a1377295aa12749b8ea1f3312154846cd454c75ba56a6409d4fb765690a6a3740779aa348927c9b2891d6e8f287a149d5ec25fe0dd2b48a15b3526d0b094446e858c653a508dd56acc1331d7faa413a534d84d50b1d10b1154a325691ae56784e9d4374e23191a853d456867a84ad4293b094442c41c56219c731dc7b508930942a1eb301c5627fa4e324250f44536167194eaf484858cd440c450f01c4a2b19ac251a42488a12bd265360dd5693a58a15258cb1c051b1eab1d234ea0909467b1d4950a5e820cea1252ba6cb1429548d042ac566f547489878b2a6b19046944893a8892844f6424848108939a866a4d3750a4ec740a19ea148d8e962f52e5fea976c8c22ce60854f9be4622d6610f3d66626af54cc8c0a941c75019981c5018eccd7a4c95a89047c7519378475caa94d44688d5493a5ca8d16025a2d531d4cb75fe046a763b0d0809630d8e81468b8ecd5fe94b744a5118c8dd1669d214a14053610d8e903253fd111fe39a02889bc046bfe824d8e84fa16228b54b959f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Offset 85 0x40080c00501 0x10259140a0000 :=
  check 6 8 13 0xcf50916449326302671d72a0a633b5425ca1417c224998ec8d3b639ca95a1aad03dac50a4dd5b1908eb3d165184190f2322ce77686304599e752063a58b9428ca122962ed39d0aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Offset 85 0x40080c01401 0x10259140a0100 :=
  check 8 8 16 0x44bb446810a4d86a348f6e9cab902aa05ba4281449498469204ce38b751abd264468750713292f378eebd3b5123380ce85768eb1d4450d67aa40ea91588e508f27a56dd5e833cee4197a4d5483744750a41b951a50ac49f0dd46af44284682c63a8d6793e44935ca1128d5e9cea9399391cc0cf8ea224d54b940cf3d8e28d23e2edd05b388e74c4855491e0429de668f90638a35196eaf4f545c6c13945a362e0e2750e2dd5c84751a4288c9c51222496a3438a150d67972ed011741204a2758ea2208e946466b02c945012fa24099cdcbf318ea02cf46b9552a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Offset 85 0x100040080c00401 0x10259140a1100 :=
  check 9 8 20 0x22e9d058cd4be0c74e963494d5ea01626539c5c61426865f20dca8d4649b2a4bd1174e84da746122c106818ea22a97293518e9b2a40d28b1848d389cc10e718b90f638de4f80738e93e667145a0d7a5682353ae5264a910f8e834a2d1739a6a3960226c4b62e712a506bd98a241dc3baf50a4e877548999bc17b09999dc11ae52b4bd84a7c5e93a13a9f09d4fbd4ad286e52f51a10af540553173980e53593d1b170ad46a7c77464265eaa95185490c475352357a72ccd8f2308b0e60389733929d0c2fa8d168d82811665398a63b94743023ab139c5c518e68b2b68684a565f404050a35163788f58a224d8e88d80aa49b72b3c19f054e8a1ae44144288567ae4992b6861352045e67d0ce641a351601cd1709309129499f4308139ac42c49182a744ad3a9b2e5ca046a3e666739d170e24d40c343328ee389cc83038ce4a60ca4199c771c4e73346a2d7a20a8d4649b04ccc242a8d1aad116bd63820d1a8b0854c91b0139cb126a23cde0679cca34694471028c852293666814051602048a4d9a994854cc7552dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Offset 85 0x40080c00401 0x1010259140a1100 :=
  check 9 8 16 0x678ddca5ed46124c9da266bd4d8e28508d318d6a90ed5e9051630d4ac33d3a5696215b2b848c2e50852992b848c244af51a0855e9ca4f4ad362b403893d02cf8b9ca9d5b90d05ec04c2e5214f505f7a91267bb55273080add3a56841a742751aed414235da848b75c9330d40813b293aadc0cf2993e66405428d414ad1054e95a101409229d0449ce6649a851a5cc25ca133572af092420a676d451a0c28d569325c9ad3e050bd62e450753584291b336ea4299090c74b941902339ea23a55429ba23b333d51aed54a8c1329f26d0a244475da26b2b84a345697a46a2454612dd39826d3b392c48eaa4ad26486089519426305ecc50d3990e3b9068d086b75da08d339cced21c9d5e93250a6c3b4dd8e8266031d0cab1244a32361a8baa666275052f42b4f638a02829ba75124a1080b74bd9aa2e768bd13548a351d2c4ed86ccc113455e94256c263e058a35ca429442c66a4688d8b9da84af4992741a48d9c8469c499a157a4cb7526c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Offset 85 0x80c00401 0x10659140a0000 :=
  check 9 9 19 0x54c8d1acf1ca26289548e22756e59854b94234a929c8cb32de22bd04753a5094d092c4992ee46f508191a1a26c0e2b32f6a3232ed19428c708d8b846cb411a5fa1a74969620d6b34e9424699cbb54c8deaed04953acf24ce22f4408e6389229d2656e1daa1050c9458bb50939a74910bd84820d0272c5d092e42762ebd399320f6ed4249963a343d41d4ce679269d265661cc1ed0aed185095e9ca13ab363a6c0e681468bd048b3e4a1c612732653ab7918102cf4588e962cf599329d08145af4081a1c5ce61ca73264bd246c73d9125791601028539a74b12e51d8bd0d9e8d0424ceb331d3a4680c2813dc957a729329b8d9770503daf51654847602dd5d8047af6670145b0e2e1628d0dd9289d09d678a151a34af8ba04048cd542cf46a328b0cf3881029d39946cf2251a4da7c102af30c8b035abd06899f8619c481073408ba61a14b16eaf636e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Offset 85 0x1004280c00201 0x218140a0400 :=
  check 8 8 17 0x1ba4ad1e5993a578930616e92e478f69b04da14c2b3778224c35b2cc25c4ba7e572311e27d12568c240b764216737040a5c733296a08f3b9c4814849f42962dd8684292e578f325025e4aef599133724a09f25ca73726ddf2388d1419d3612b2b11191bbcaf23cf62a40999c51f35548ea5690b190214cf2b7f8b54aa424582064353464126773892140aa51f0d6e8268712d4ef8cc3d66550899a8ad4f86ea3e267786eccd371de15f3740a4258cd6320654aacc205baff1fe136399128522dba599dc374769f0637f93e7790f4da5c8f95c2413e8b23d096e9664a8f20ca810c69521d2e57ae448c1dd0a4b8f63cbbcb9a080eedd42aa489059a1467208374873344d1e459fe147a9a3d5e61a0632054c65baa0a3d0f25405799b751e7f92a3c95e779082a66f1910f92c852310a25c859ba761268f1ec7992bbe22a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Offset 85 0x4280c00201 0x10218140a0400 :=
  check 9 8 20 0x1c404131cd61a8ca7c10a5158844aa4ef494275de7b3fcb92c61e136021e7641a2cf5254292eef46412e5377936b12a40750b320a147639bbe8a54a7e2212d4fcac5393e6e90258c64186568c90212b0f58a6e1323054c450da99fe214a9088a248154a324298c7b3bcff52809b99a1473204b12881c4aa575495f0d6e854a7cb1111779530f162ff496462470f03bd4e891b94a409ecb12329f04a6335387a743083bd366129c714293a4aad48b59c6c03aa25165796a33a092a4285392f1f23caf3d88503ba5e129529d625984a91e399ec8515cb33881ed4e14187a7493599ba479540f6894284bcfcdd2cc7b9089bcd5020b387a149d5895f090ad3c8569e50a5792e2467b2bd02a58c8a524c8f11e971cca0853d05264395e02255e5da09852a5293a45049cad2510944abdba24a855293a5995c14b114491e4a93a4b84aa74972bc892cd02388c27b03da14af274b32d83da1caf2e48f4bac5de102dd111aca2497294b106b5a840954856e88522c6f2054a4b89758a3d531310a0ef132cd2e4593e09590cb512166772428938852a249f1c4215125292ea78c8389d53b4950d06f448f616663428ce5894ab508533a3e3da5d36294970a592a6c7108252a2552c3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Offset 85 0x44082c00201 0x21a140a0400 :=
  check 7 8 14 0x4a666772e61b0b23516021d525586c2c9f5a9c40979790a418ca1a54824ce73526c8ca1499aa4978e8970853ac24a90155728f9992633a2e1646a0423f339a884a6d0a475524256a0a554b951d8d84752e54cd48d023e6a898e91a8b2d62701086c2c43536a999844d1e439530d48d6ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Offset 85 0x44080c00201 0x21a160a0400 :=
  check 9 9 21 0x9313549833a14b546a9c77102186715491a5a9012030910980ad4a71018498653c750a9b394b90619bc7729e4689a164589aa3323010a8f4596b1348cc79a8a72d4854d9a42154e9f1235a92684c2ca91164350a3c9365a952c32085391e6930c14e4b1dd0d23cd206996a55867126e5aa470b0202a739b1c9d91a164798610b2342cc35aa6c0e7116381de13014456a72a3420aa6660514794e8b04f47aa49d12d4590a12d45c4ce249889c8e1614f234b53626e91995532110a0e59bd3616042a3d166194f3f89a371111600d26547a2ca79fcd626026ca724ccd0a54cd6468dc063a891358080ada6e5e499ac05372a4b98e84d9531d2c4de26e6313546ab411a8514cc69fa6c046c04c735308f2952e61209b31a551d2c519538692028d464b104a9a642236022556272a6ca95a896a3c25a8b2d512539a49502d67f219a823e228b8ec64b10658eaa429d5a08eb954e459733f0d2b52981e4639fa9d1e8d8987548c23e6e09a994a7378e9724ac2410a539b83b498e689a2c08f3a905123b8694a936111a28d33386847c4dcab58584294e44a345caa4194ce9b053268855c94e4a88529c954053672c8c0c6898c81f96d1a459531321a1d9724d9ca44c3bae49b2995233c2d8697018d2ea72368b10a44ad4d22271911388ad61603b42a9c2155280a24956184ad7247aa49b09388889119889728f2b6268da028b0c64662699a360c7234da9c102494b9160774494e511164da050ac38e85ac8cc31139b83bae5862256b0b0c3809029b1112891140586222895aaa5caa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Offset 85 0x1004080c00221 0x61a140a0400 :=
  check 8 9 16 0x1856675a140d26342a5c30d3659a4254a1caf0716ea3c0e3456e8a2b76328481dd1e973acdd30c0c7414f8694b93ab3929740b334c9489a081a6970d389528c812a69929bb4122427d0b192a64215f3306e9dc853190e3da2661a540319d4825d4b83a955ba8f58cd40eb3bc952a8c91206933877879de95069424ce778ee9b242388c2588ee7581068b412c64a9f428308d34109f3491287c841dcd24384264a4f3bd36b14b9532302256719ae886a2426e82eb0ef3081e50e414f9164492ab342844c824aa140ce8f3a90d4aac44bdd6894b875aa4aa167370b377a6b2584c44186774d91e11947c4c2a49b25166045aa6268947b74e59083bd0a75a252510a11335a3d12a925e22a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Offset 85 0x1004080c00201 0x61a140a0420 :=
  check 9 8 18 0xa28508599a5c7b01c61e673191e21d3a588205cadd3ad520d29d08e9947675a04a94ba6c23a3d1e5021e421e7133a6c2c50e318d64da5c7716238a7d0a11d42ac42147e77a04934eacc10a8f27dba75966054c3cca3b91e81031ac46b1e65e47a149f4bae40d2973a810a534bc761e26eeb5780797794d26870339945d1d50204349a1d0a970374eea92bd26043994a681031d065e854bae4a0833a5ceb3481da5ceb5ca540ef88c8cf61de53408694a87b578499d48154819e232309e3b8d634acc33a4c7b01dddf2388a4248511599263720423b0f3bc9f5988ec46463bdba4998d0a9b92984254f60c267599127588777812a7b1dc8c28a32b33ad3e4780ea415265e082614f98c42a3d2e44d214655e15b230972cd3e8795e44cdc23d0210a6323d2687827c9729cdd66ef043ca697428eab98e826a9b42844536854fa1e5cc8c09b42a4e1e9193e4ebac0ca9533a323b84ce5e633bd360c2594f832ac53ab323c0779e566654093a4d91e1e4438d2b344c9b23d0a04ac84f30f48cb92c51330a5e4a031a7e4689494932e4126efa098423aef3b89bc751e33a4a810216432f27cc647826cc2851d5254092a976ec248c895044a5e6e8cc449d051929ca44a9566097889cc204e6e505ca052e52ccc21c6752a220eea5728e2b387941425111ca08529cbd2e205ba08c93cea3290c853754b3308915d4a18c57174716e92f134780eb11449ba5c98cad4f92610f38baca5038a4e5e89a36892e47b0c618d4a3d91289a3d5e8b089468951235c9dc8908898d0a44acca94b80714da156604142a6cb92554a10421323a4a66549dd1910a348ee9b4bc950d2788515222ce24aa244a82a4ba4d44a5c4a83ca1c3a9cc224a230a826342acd3ec3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Offset 85 0x8004180c00201 0x1061a140a0400 :=
  check 8 7 19 0x409624994a5ad0427cee95037c4ca20b34f974534b84f9351324ca52551610aa525d6a890e62bd2a5896a7102bd12539a82be5b132e6120569866b2d43c4aabc8527d16226e52548524d4e42484a24771c4951556a8d1251024f22682246a74961e0c2b329c734f80f6859292a612c43d9626f29d2e0e33357887acd2d25d233944d4e23792e428f6892c50d5aa6c13eb3b1814e899ac76269d8a744cb38da3e0b1a6e8b2546c47e3a046984f6389371d9f92639a36a791829446e4649966a74267b1d4961e47c0f66fa9c8c040c96469b2b4b920a3a59892cb6132f4b91347d1b57826ca54492a46d741bca63aa5c7908989a465994a855abbc10b3552810e5337d04a0a2e3a86848e665343c58875389ca6f0aab529536116428e29192e4fc9572a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Offset 85 0x8004080c01201 0x1061b140a0400 :=
  check 8 7 15 0x2268559a5c1dd2e4296652a548b16a0df134b8e642a241565a0b530cb5127111d3d97227aa71dc954b8919cc89a5c9f1e5128d072a5c8528a2639444813f453891b1d91a14a5031a054a42a5d4e10a4f22471092c8d0a5aa7d6719095ae94a448c70a75288ec656613f8ec66464f22423b2338a7d0a053c665e85029e324f9f9cb234ba6c529024b84dd2e65294855c806f4bcdc25e6ee52983793e7142c7442a9512a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Offset 85 0x8004080c00201 0x1061b140a1400 :=
  check 9 9 19 0x72a6c9327c950f629d125692aef2c48d4244f829ca27b405363896210e0e2514f92a58927457786318e9b136224de049a1e8a4912533cfd4f1909344853155a2a6c771be4a8784390c9b2cc07b3c96c7324a3e0b75f92d154eef4863a4cc13e614d9df25235ca8505aaccc607b4289a811e4892d54e029d0b1da9d7d193951a03a8c23299d6240c94358ce3da9d0103da048592b95214d826e6529c7495294e504a9363dd165e26cde0cab311d59a147929c940f6a50f6852564a0514294b2f1e4ad2363aa70a79791a4294ab577a5c21f552946726e3a72808942a94e537c752d9984fae4a59282aa6ca55aaa422d524d84d9bc8b27c4129cc61528b0ef42a9c871bce603bd0a9f396824a9bc28b3d42a9c22552b591877a24ad2e491a9c8b2d40854498cb926c878e84dd1f334589bcd56aa9529190202893dbbc715392a4d96a58816a4128d151d4fa15671b0a74684655a4f4591e5a8234e6512a43794e45c743bcc204f468cd5e3991608b47c74b554cb42764f458236664f5a827a3c4725463428214ee8b2d5533f4480a3a3cc6899a95277d04ad08746884a351d22d12359623bd725382dbbc22d1aad1dc953d8204c6a72d4242632a4b929d1c8b3bd1f3f4b842ad4a722c4b89a93d163c96b190874287b4b95eef08f9a88f06f42a2e3a2baa54a09737c651f08937aa47305889fa154f1d494b5234a611a511195395a5290e973dbbe460a742c649525c14e7b2c50a4bbbd6713 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Offset 85 0x4080c00201 0x9061a140a0400 :=
  check 7 8 15 0x2826142acc22cf642a24409c4b1029567133ca468f82152ea7294b340897acd623893f1908f9ed0a44829c9230a1489394754b9168d091a9d258484967e318df094352e63a6c408116a55c99c7180a2621418f2337c4c9f071328713a92e52c0512a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Offset 75 0x10020300480401 0x9605028100000 :=
  check 8 9 15 0x12b2b0c206b111a5124752123a90a24a71dd13738445125c9025d2028f29dbb330222bb9bcad134485298d4f190b9868670518696a8f3b85a98d122163e072c4cf233a662d8d33f5398e8d1013a9023b9ca20810cce815caa49f92a638a714e6f194751dc679191e1d4088b76123396c779f8c640a14375125290a409628f99a6c2d5163c8224bf2308f40c7529029a248e4dc85ca204772d475214950e5469e4404ee8f26e12256952241168121489869da8f10d2094a348e633ad49b019e02868ecef230ea4761208d3a90a34a6c813385ca348f45b76661372998c0c73397a5486a3d770b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Offset 75 0x100203000c0401 0x9605028500000 :=
  check 7 7 14 0x3484a9ac7529d120ca9505f8e86b0ca532d60253a24ad73ccc215125389996a8519c44a9cd32311329876c8d1356821646691e4815391f190b53483950253318f204733cad131952a0b599c351e1313c8e48523c1a4c21da7922485849ca6321c224ea0a631cccf28b56c2c11d4494e12023d6a892dcb626ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Offset 75 0x10020300080401 0x9605028540000 :=
  check 9 9 19 0x952b48912a4355a35a3408d3288d3acd6020d30d43d2a9b0b933aa43384a9a536588b1549bc2e50a5685690a893492a1ad3e26aad2e4254c214e1a9598f1f0b9298c26b0e54490a3295a934683098c06b9a994a606b4694c2d98d0b010873395a951bd368cc2430877ab4b925562ed1334492a030a14c68910d77a429b3484061289080c36664ec7d1a09b21a55624fad4205361368ca04792163a7788108c99d023c98c215363192ac716aef34877a15620d7012c48117c16e0a5696a6324c42b1cef46a9c1214acb412a795690a8d3088f5493a23423a898c832ae51a932a48f02991e654494a4292a568b6214888c2ad1d49546823cca892e553334588b11ea9464ef1339f93ab176873c8447aa425b359995277c7d6a4b40173219acfca6a53950220a811ccad4492a3c98c16e667290f8c83c98d126380e531cc4f245cdd5a8d03991a5b2765aef53c4c5a844e6a8e9dcb939422e7298bb40a9899dd124d92a30ad64226b1d4641e48610ab92b4b53b92a4dc8c0ef2f916892995a730ad3746e2031d485169323e120867503bc8cdd3a89b42ab41a61a6ea5407791c34be790095469de47019aa56475bb09033cc692077328eb4586a2621a950959894a47b9e42ed0893a8d2398a198d3614b014ac80c34ed03ac352b33b75133bad44263a254479728586829a248f4456a0e6670ad8e9da90a025309a8ce268f73847912811cc751841ccc25c9028d08f8ea1aa96ea2e660499dc5f23d174907790a32ed09590e2280a424851d84888935015ab961f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Offset 75 0x100203000c0400 0x9605028100001 :=
  check 9 9 20 0x339bc58ab42130b568f2548c3186b1029e26b742cf249ab42d622a94789a994792d4ef4b4834a84256ead0e2133328f2618596a41a54a79197c45896b95052d54e4981852661ccc2158ea723c23d86738d253ad4065348c65a289ce5390a0539a6664b4456a8b38844d171d08563916114c6a723c5a88b6182268b429454e2571d499c63242430a4c0ca7129a2c7910a5aa3c8785817e569320d1b23c25b2f47ad4b19190f21a506378e72d89a9dde13c44e5eb52020753492e26848868b0ca045399067541612032cb63a7145a4c1031d39e0a0e66302694ce2398c68b21cef5aa9d6e0ea0be637298e9310b89ad4c30ba3941068528a5a32c745d0106273115a5611920cc636c3378096813290a37c4d1e126734cc8f104835ba2d52890ca2430b768795a8a66190b101466162a94ca9061aa50a6f028cd505394d220a8c8d5023299c1cf3333add16030e6b374151931a2cef2a4931161171d30d01318145171d01cb1345d5e6e8da46c32d552779bc870f20a6267358993c8345add1208985a2ced4a82326f28a2c0ba5f21d1918d16379de791a55a1132346cc3031a248b8da2661c6411636ef00de666918d16438d633add4ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Offset 75 0x10020301080400 0x9605028140001 :=
  check 9 8 18 0x77a74539c41cd1a4aab4a914e0e72b4a93e54b0c0e6a720d0a15a6130ca7465094682a48a6f0309150a4091aa749884a340eac338aa4ad031a0c714066602cc361e67539da854d83bd3a54a0ca70c211f399855a3898653a341dc8139812b8299e2e1331b99e12619cd1a4e9de952fc8c023a2e6253209de469365490e0854d91a54c3e6610a9b4d4ef464a904e94ca99690a9f2350602a63b3130c3c2163317039cb4e2476328b11d1a53596a3220d1aa78984a9c48d0e58ba127694e9d084a6cca1e52a3a9ca46830a3495569cc27cea9a91a8eaa4228d226a712a62e4d829a0c6f1cc79539da85918469e412a46ccce2730e2a926c2166a20d52469372305497cca034cd4831b22d0b1961a2409b809866a11b334b62e25481539da234469368122501544958482548d9a9843968717898226869527c33a35861c480a24ad05398e6a0718d99cad469840ad468ae26339cd1644488a3a8d071919018ea229b0a1cc4c240823a889067ec34da0277b944451d99a2e298de09b2494c8b2354e76853a3495040c75054467e44a6d871b428404c32f2148d08546c5c9f3b552dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Offset 69 0x40080c002012001 0x258140a45000040 :=
  check 8 7 18 0x43464774193a618de690d212719378ee8923246d3303766240c7451445013b666b74662608eb961e6ea6b431214066a26b01475ca889da23a80d2d116ecce162e44e4c60c6dd2d4b985a3c5d1e5864f20a14e484c3445071b44c938c820d125c9dc672041726918c5d2d4ea145128f85a141046742902216815b821663269ce42d068ca26814788e9945f1dc8f21440b75015c8729ba771bc1866f41a026ea140bf3328a3210f88cccca16cee428de8f04ce6a6e93c4720e263badd12a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Offset 69 0x40080c002010001 0x258140a45002040 :=
  check 9 11 21 0xb58f91f2d3b4e54d495090bb6670b0861c46723e6685b0c98827c9a4acd41e4e630a9d0131898a7c770299446f42ccc08a611454e3b8de8318c21410a18506319054e8fa7c77a19ce4b014d4e278be863791e418ee692660698ba6a2f539cce20e24b50f1bd0147ccc731dc9f1313793e1bc6542a0d5205ac16364ccb54851d38cd421e8f1be3a39d6aa90a593c8399a0a39a3eb721e0515492b2d43e66034c166a6101a9a4e28517d4f3f14e0e78dcd4934ccc6232690ea07953d0d0b1d3b42154e073a1482b58dcd4e211ba5c741ceb53890a8c9dc5f042c76668f5488fa3b2d1d4ed4d56f318982634b27ad444c5318c828f17c0ef215b8a69ab9c042a7e33359891e72c6c0953ba4e4208f8ea424298dcb0f8583b9a40ca5d388215062b3793f3baa49f10605a9ca5120cc55225a7108596c7398aa4ee23e712142a4859aa0d0b4fc6c388859c50a8ca3d8689226112a915a8d1a4950429c51a1268d299dc6f038a24ad27880a25523a9ce8f038aa4ad17873aa4752b414572548e28d3b96a0d2892b4e72d47547adc2e4ad469124992a15b2910d4450124d1a4494ca93b82228d1dc85569847112930871498c641a54812a4ce0e6ad2a48920c13d1a4491347552775b88ea0495444b9088c363a85262a947c2c06939934613381c5023a93c214ee4197244c2d1ec3998388889c4694a95a40cd41ce6133a02173494790e72c2d1905b21cad2566aa7038a0c9a5692a4086510b8ea12ad1c485a0cc330888ae47111f5c9d4ee1c4b944c614380c2674290e5318d4e8d00e2ed9aa0e329697212d28cc5018eaa636dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Offset 69 0x40080c002010000 0x258140a45000041 :=
  check 9 9 21 0x549067729cb51520eb3f42a6c1094ad26168c94e0e2751848329d1746848e666127291b0ced29d36034a0cc2950d221280a233f39d364194e8b91e855a820e3b17184b5464ed10a216431856a99a3a9b54b74232814e811d6ecc4834da166904da9c75349444dc05110376765947a04b942809b91cce3a6f216ed0739050ab5106c354a94071539064da7d0a40815a754296b0b1ad1a27411f38cb4ed2556a548ed42a3a7282756a713bc492a4852029520e46770184ee349c4ef5a93a8726cad0b5a18349ceb50d273a140f32342c74ad20dde4d8c6a74484099c77bb4c31dd172246f043a051177a9c2262e3b9da37aa4445de31873a146f20c772c536438710839ac4509405173bd2ab56e9cc0a98eccc235cab5898549dc8329c20ca7338de0eee554a4cb50ce1cc808404c70d849da3899ca742897c3421b3333a356a9b01ca73849de1638820e668d5a972080a0e66e52d5525395a5f918770a738a3c53a6c6f021666713b90e1bd369d01ca9399c74de309daa90de53822f014694c236692362e769c429e0ab74e88ba14b73b5520d2b703193d6e9b0769c4c6a72a416f0d349ca405114351a73a1676ccc549365b94e46a0d6a73448a714e9b44c931da29d3685a142172176a2ea9040c2d064d8729e56a1db0b14e9b2e50a1238e9bcb5041c2e42ed5499d4b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Offset 85 0x200180c00241 0x658140a0400 :=
  check 7 8 15 0x59a96161c405788a248152cbc6f8993c0654090d4a3c8e246824c86a72e4c224d132cc6f234e70f11a1ec774080eeb32fcbd0108b9165329ce2216b31dc891bd1724d030f39a74234e230838a353652887d0c14b2f20c4c42c832344ad41e4088c8d0e799fa254e49aec09b224a6578782b99410930a349d3d8a5274ee4e516898997608b44902612ed26af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Offset 77 0x200180c0020101 0x658140a044000 :=
  check 8 8 16 0x37a7485097a1c2407b27a5c7797880cbcde418714f90ab50714ea4c04fc467b434067e085388d33f0733890a848d29f5a92e4ea9c1bcae06f349c40e5231bd2ab14bd012956a1626f0632ccde3b94e05738a553eb539829481a9c9523022c968641a9c1030924cbc444c2444e2598ee398d29f42c6c004f409268b4984d0e468da4a4241cce2348c2b54f84bcc70924c7104bd2a639aad55f0b052a14ce14ab54387337839a349fa147721c8924aa51bcae1dd2614a671bc9d25c0cea55a8deb302aad489a9889528de570b34295e9397a4600d28527a1ca7431bc0409a4864f4285a93cde39c8c9353810e8148c93a9a14af2549d123496870939406938d44b191ad6170f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Offset 77 0x200180c0020100 0x658140a044001 :=
  check 9 10 18 0x44ad67ebb10616aaf4a91237842a24952c53f1b0ee0be378bc930952fa2e5e294955792f130854e92a13f5b4588b0b2429dc5320c2bd2a892c56a07b8788b4f96241042d4d1d2791648d3e895388dcbd3f112a727c4481748520a254e4992a8b1174a815e26951129337893458a6af08b4f83495d2a04d34a9caf44ad66a7104d4f6af1cd1d4497216a9520c21e735a91658a2e13fa1c6d0f41858c248b8992c1139fc5d062d4e2226b920cb558a0335087418ee448e22128522d73112b84291657474830894b8c206138c4c798babd2627620d165a889a2cbe4ecfc1068e903439e8e30f03892d6a4b8f249a249f53a34404212654b91a4292ab91c424a8184a2e1094ba04714596ab308b38818cc289c25028094a49889a044d49e8b45d255c849a744ba04a5215667701366a8b899171412ea06128da0238844d26614051b294ae899781c5024952e52acc9505ac8ce209392d050214ab314ab52e4e522e027722e22f4140a46809ca52a261e2cc214c20f2614056a849dc083a0985012ea253e08d3892e3c84b9ec715c88da2d1d434093a8cdcce3da27172ed254199484830c242ead52a0614b9ec184e29522c9d8994a04a9868f35419dc0a09ee265d92e8124e123889f2949325d165aa255f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Offset 85 0x4200080c00201 0x659140a0400 :=
  check 9 8 23 0x27445822cef494a9065c95e7b041c8ce64595e0ba6996897a2e3a88a24095c8cce854982c65a410694749e89538eeb3029e7281a18889cc41abca744825d4e84a2429d1281899269585cd2483058a0c972548944687091120833992e44d463eb5058c767a0b9a194d2e4490663a9e468d057a0413a6f39a7e20d5e8902250a69809025aa940e267428de0e2675aace3614f3d14a12e9d092cfc8263a9cd3010539ece62d8ce429667104a9ccf612a694b90649ac406380906611c4ce0d2a5538ee0814394c40962ed052cbc9ea74e80c23f3d99c7721ca55a8309a51d294b10c3092544256288a0252ad427612a74bd0e469b0849da774e812f84d252b2e4bb58a03254a5393d876a74394be8b2d49cc8caf4484ea6c952e41131d00c66739a54c22991e57cacb9a084e9ce4b0923a1957247a2c1372b84bb48e88d214795ca4c031c2536b1404b992a3a9cc8d2e02e69e4129d0c4493683013669429764ed4e4a10239458635a973015281dd0249ce483424274e2b51e41a4e20c741404954250206f090aaed58a140ce9b38962045588a64d8e2671623b50949485409dcb53953a8090e73042a4ce20e28517d028b027537412989576972458ed58a029759c2c05da3cef2f89853a3438873538ee9d20cb92ee461044764685a7509086c4e3a84a2c4bcaeaf080c4d1e8696a0f33f11d86c8d0953aed1220c48e2289a249d2e41bd36225163c94e41a2657844d128b494a748d76815282949e39a248107727839c05123c87704dd252b0f8ee8ba02379cd0249a7566b7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Offset 85 0x2000c0c00201 0x40659140a0400 :=
  check 7 7 15 0x4fe86c32de3f2b047a352f1306ea352e00e681a5ac64a9711f4baed178598709053408e209d35abc852ed061c58627c4f9c48f2044fc2d1930c1ad06af040a9cc6bb1cd121364799c1ce3a810a7408e2102678f842a051e8b0426171f4bcc34aa32bb2c409b4ad04c21da9558abdba05793d073921408b57ce5070b26d4b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Offset 85 0x200080c00201 0x40659540a0400 :=
  check 9 10 18 0xa796a249529485029d02899b8b65992a42a5c0819ca2c8544885529ba59c6c25c23d2e959f88152abc12ea740b1c113110959aabe7e6384ed0c0a78fa2e6a23c88abc9d29d019fa242bd2add06945accc78d9c409d9f9ecb340a226e90a4480a7408e28b176afa9cfe8609724cbb29e5f411128f0bb9fa0c25c8eaf09731e5e5d95e47ac612123a2cfc2d5764592e892bc2755e6392e5d91649a3a0474ba94c72ed4e8172c642d5120775c93c851841850e2b9262fb75160f72d14e8f006aa729d0e92162e58ecfd2e0a72f9c497638651627118430c441868e8108ba127b3081ecc3098889ac250289109a3a5c0b14791288c5dca14332c461238b755e8d0599132d059c24f238a9c9e08495e5a8d27452cd630a3e1849d849168900e68da098512dd2955e047b747b40c24106a730815edda09851184a3a80a24a55dadc2c53e30d1e4da02978b5044a0516a55792f23d7625e24a8c9672f089984ee459131f26d0247824e5e4f8dc8f5884bcc68103098d2a671ec8f57a5c11f408c3494a88105d2f90e57a552e4785bc7c0ef1f4a96e8ca3a4751e41a4a816eaee122d44a8e29f2ec274031d0482614fa0240a2eb65d95e8912397861c8c813390e2051e09530cd48108540a028f4580ee6741c7d010b161a3d76dd045c7cd244a2e08931a2d1e5a889578339771f021a0d168f11611fa9bb506af48d02a5027a74ee07142a6c953394a295164081c562851e49d4face370b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Offset 85 0x800c0c00201 0x2658140a0400 :=
  check 8 8 16 0x89042a252e6e94e694743b92d22d122f9c4a5012a94852d516a9045ad4a544adc0b544adea70f01525ca5ca59a8e25d99808b38ccd2a52cd445aa50925d76059ad66b2f23e2ec311d4d49e112b32965e4d56e4dc22496a918c71478692e422cd25ca3c530449bb359993a8d04766b3344972a94b890a24b305aced130d8788d0574693a4592a4799454814667174692a0c2459950252890ccd0f2956e8957c4c0812dc9edd16e54a945f4785a93a459cd1323cb310224b4347d1d399ba899670904947285194a923444ad414aa91a4a689a2d1f334b80be8d44c4c254b530c85394cca5095399372508d9894a0a522ccd09449371d4355e0a58fa2c05baa516652d66a40820e428b52a24116dd3481de4b358494a955d81de97a0a128104d9a50a22d3a5796a5ca961f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Offset 85 0x1080082c00201 0x2658540a0400 :=
  check 8 7 16 0x18c812794a5b8a554a3c2240ba9f4491ec37291f458112e590d351d8484a82547a5a99cee428a588a272f04099e428e91d84a26102a945a3e669702d54a4b927354365e0858ea2ce52d51e12b2f04acc66ab501765ee54491e3892ac318629441cd4c3434b78fa2e4213344c8423e3a8501c924ee952d612bb0394d335978152618fc85165a84fa144bcee952348909b90b94b584bac2d66288869869ca52a3a0b552a23331528b30c395865a95245aed1f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Offset 85 0x10800a0c00201 0x2658560a0400 :=
  check 8 7 15 0x1254d91e59845bac9746859add3a4489b12ec30af4d847a2cc34b9942bd124ba350269027e4735a084d994d2478af2469b1dc8b25c8f468b74e83bd3aeb234bb1214ba4a5ba3d2315e24b0f24aaf7591e14132904af4ba6d025a84bc3c4de2e9092f4de473544c242255e8789a9dc3aaa48108531a251605f2ea2c8f25d864d80ee8b28a22895aa942bd26104af23d2143d2e50461a429752826a7792baca509723c7a0b745bac972bcca87a0552047c94a69722ceb43c1e82ccc297116a523e82771d60c649cbcef4b9950ab9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Offset 85 0x1080080c00201 0x2658760a0400 :=
  check 9 9 22 0xb5044a2d6a0950892e4832f91a263708989a3d373be1223c0cec32e64688a272f99a5c047a26263992e49a426584a6608f4491a52d2d335aabc23e6e91848d2b0922caf23c0a5289dd6b214465e77a3ebb0256472f338266852ecb3a087757c4c0ca972165e9bc8e12057a66258980ef334e49f135c9672f042ae4a5a18294a7434195f1f15f3748516015e45d049eb744cbc0ef092965e77c8d1147d6aeb020623331c84461e5accd4a388f64982055e43985111a4a54a884a5c1ac751c9528f3acaf2540815bbad161172f43ca92bd2e4392652995720afa7a3f353bc408116478f88577a0c6330d4a59c6c3ad094f97604bae6132f47e6a46ddf230b94b85cc45525b926153414e81050aa91a54a01d483094095257a5c1de818497288a54b7099a3c9729a943ad523896e9d1e81850940a5c8b11e52a14a20612061257a54a92e51123ca52745b92652a2ccb0f038a548f25c22dd6a92dcaf9882ca154a4ea12b53b814b41246ef4293a57c6c48d3e46d524b93a97813f23a7c6d097795eeb30d334840611cc8c9d2dcd210aeb04133aa49752849d0c9d84830cbd3925e9313ab70caa52ce42043c8d0a52c6c97424af24c9d77c3c021e9f1b77c8d352de620ce855295e4ea12b54dc9426e11132a254f45a3c0b752c5e82af48e662cc2353e1d51e4985f99a5c23e6aaf044a149babc8b9a8ea9296e4fa468fbac42877a147b4491e5baee1227492803a9cddf3128c95412250a549869f19cbb1df1104dbbdd64496647a0411f252995e44854a3d1659a464d986a58dc7488822caf44d563a89a2e59840bacb38da7227c24a6997ccd210674b976c39196b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Offset 85 0x40080080c00201 0x12658540a0400 :=
  check 8 8 19 0x3dd3c4f6a2225ca5c9268d0e539846912735aadc0a572cf48922a1aa904acfcf65984f6470d4680679295d065c912a5435531b0b59085f469522de1a8e89ac85ba4d41418e9951216b355297286aa40a95296735a0adc8d1861dd1a478a0c748d54811e69a091b352d56edd9982668945cd44eaa58e2827b009384984a647921549375b8e2659a85b85bc251a37cd56a08f9ba35ca89032cd552a5034a54b59a8184cb355b802f3994c6132cd41a66a98b951a528e511d529ca891c552dd57c4c0e53da253a4a9265394a2466f15c7729c8f0b99192a394b5214954482256a9d25566539cc2964a86abe36ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Offset 85 0x80080c00201 0x412658540a0400 :=
  check 9 9 24 0x25ca9234a511f4694a548712a5128b06ecd56a02a56b3f22c8530d4a2bd726391a5989ba2452adc8d8ed050d3940754595f1d2966a112af22d1a14abb1cd6edd998b90b908b5ca5e7e39877579ca5aa34c72ec4c4be5caa40a72ccfcb798808b29986673f4dca09d4bb8e96a899693f13faa96a869ca8d03ac76aa4296a27f1d52aa6360f6e54744765ac7072a14e65d84aaec14139c764698a14b32954e0a0a24a9234e72d434a55a95f1b77812f44a956a14a5c95ca747d17130a789c74e54942363e5b815e7797c4c9f5a94edd23e0a54d94d525d824a9b3d90c5baed4e112851c4a95ac8c2a4855288b5c96608552a6ca98f91a0a71f8ea7a7287108538a352f057c74a59a91d469161171d5b967136e8a8c9414aa92167f1d39421ab5214ce8d91ccc4cea62248d11ab94b9768e845c74b911d4492b2f2d6272d046cc5ba8e92f0044d9caf5396bbe6286ad4e62473f39413e49a99ca9b4347288ec8ce55396aef42837d040612b94e62e5434b954c6dd60a93291a8b04b9bc61989164da54276eb48ddeb505aa965e16aa54c44b92a4c4a54d89fa6cce5c9ee4612a07133d64a54d88554d4c116812a6a6b720caf04a94a42d4c8657bbdd72504b4c29b3d9522d51a09b53a148b2d4a52242d512a90732a6632d8d80a740d0e4a979135904dc6d0a10a9b5496605aaa6ab1b449273125ea575b961f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Offset 85 0x1800480c00201 0x2e58140a0400 :=
  check 9 8 19 0x2250a0ea8927dda92cc4254813b91add02d4f2852753eb31264c50a2627b05aa1cb79ba62891254aa624dacce70f1023752a44936162ad2549b43841974236379a9cb1111197b74b14953e1e41ca799ba048eac53a0f2449dc1128d26ca626d6e6e93e4a9ccb10774f92a4d912855abac21566255ce9791e89839c65130cb254081ee631f465da1664d92a0a74d4092725088a24b92b66e14388d765647b9423e568cbb61e0b19bc74b51452e4831300ad899d6c6599732f9aa3a0c32587892a3a61225bb1100c2dda2c4d1f97a4a8e966089b948259cbc2266f1d21f2529a04112538e80ca6120cd40c34589b753797a1e92a4dd69705b91f13a581369d41d2c611cc72a34f611f989020e53d93d0621d2c3961e1da833da368e96e6104d984ca2748d5a9264a9ca734481ee264996c831e4235ca3293698a4a4a985d6031a54ee3c8ac395727b0895a9da4aa3d2eaf07728aad308f21ba611e42dcc2af43d125890a106731e41d65d43d2521493309623d9dc0eeeb22686af4a84ac4c1274d299e455214b50409a50add4781e47b20c44692042d4394852996a89a18f612f6ec4417e22eb43d5a7698c8f282082dd40a6a76c4c1ca534490a57a4d2ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Offset 85 0x1000480c00201 0xae58140a0400 :=
  check 9 9 18 0x34a156240a5c05134a7c38a74a93748139c6c136e54b83ca5d4a1ecb329426cb3219269742824e46e52955206a3bcc53b0f010a3c90647314e9261cd664b838aa49700ea29aa906629d4dbac0d2b3429764a87b05ba05364abac9757875a7c21d0ab32040939ca15d63988794d2e5b95e9b72812a7775976852bca920403da7e473121dd61c55257a6e366102cd3f354293a1ecb32dca905ba76628d96259c7444b94a58784a9dc2b50e4094a4493f1d1630d02cd6f312c61e9d1418e846e3a869ba8794c7124d065caa5d621e931ec3da94529cab7086a26364996e72844cf68324dd66123d5f17015d36dd2250a4e89d439661669d1e4a94f8dd1ba8f2957613a4d5124acc423e7b41a955e0a92bc79a0a9413ab32a8a79123c96741529631909b3a92e2ec974a90a92825d274f20cb32148948d4b1187bb48c842888bb4e5435120e2850e295225ba7700d24392a221f4284d8e28520c95465669f014d4a41a248f3baec2227344abe3625c091a7c4f45208d20af389752a4b9dca50859a829a0c97254859194a9b2dc14e8e9a91248d6e4388304b94e6a9b58c3411f4f9dd064b8854d96e2bd120a53ca0c9513644b950d91809b209d4c24494b354340619aa54a53bb74af8dc45d604ba96569ba3258c4458844952a588bb408da549b989ddd6598209a52e1e62226d6e478af2ec97444a952c961eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Offset 85 0x800480c00201 0x12e58140a0400 :=
  check 9 9 21 0x1374498e5e531ecaf1124b9ba3da548f12a2bd1d4489794d2e1ca89255ba9301627b374af114a92e47bb4087a9c9b2e50a739885b274735798e5d8e701ad06ed39e96af057a0d2a47aecc71379786f76887274af29e2e0ea14e514295e5d8f6a1cd4214eaed989cd1208d254c2af0834a91ebb0438225364576d052f476a6262958b84d92b411364aa048d739cdba4c410b2f9a9ba8ea1e26a857693a10a9513a4aa7c8e9e4dd2b62e7359c6c05d2de5b412051202c5765fa3cc446ce64282d4a2335da2458eb69712eb30e60959f96d5e5a84a9ec0f6952d6bea996e895d95f018d5a5daf9ecb509357a3408f35a247b1e4b92eca72d67f2f4b9672d03aa5c0775797633308f6952e4c796a4a4091add8882d52a4e8b3879cc2749598820d2a5d2dc9d449023d91eaf08f4a9622041e67e953d89591b4aa5a616eaec5984a96d1e298879bcf60598d4ad43c96852749558a5dda03b5131b989ba4a9024e9cc2565a0b115d2dda40844a9e6a97a5c448814a91e46962076ad5125c96c44a54b798a4a4eabdcf1302ddcb31399620229ecc249a347927c9d2555e028c4d124a9ccb320cb15a859cf41663729e829bcd51d24c2c55a41912599024e926750939891b8ea1b0f42889013eb3abcd67a04dd6e6b313aa14af041967351bc5c0ad3aa350a15b2f4b95e5a825cba330215274598d1d17545131347c2dd6a04bab4c25396a438cc8d89cb449811a899ead65a8e80ee95a19365ad4e4a8da3f0f15e2b52a3a90a8ea7a9293d495025a82165eb50b589cb51d395125cb7622eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Offset 85 0x480c00201 0x1ae58140a0400 :=
  check 8 10 17 0x25214e7b2358f1101532d38d44b6040a74952a9ecb176a3b0f117388950bb97ad52545e221673b02c55b4991a52ed4761f13136053a7c69a8a1481234e63b58e232ed09d8b98e10b173b54e35c8ce72bcf609a934e657d440399a56b35389028bb9c10502ed47402d68a71a9cb52fad8b58c83d91a7391a3b114484750a51176b504a9c4b19a902e72a426b112a4af1c4e71709a9cd362469b54a2e539625792a88972ed6e8474de9d2549b0214829f5a84d945da8ea5e4e842a541c50a9f21c812750f8b9cd671b047d0b3f91a5a12e3ca545524a022676618e9067b1c4b19f82dc763646dba8553813e712365b1b47cb10a92a91b4f84d94e535896f235a84a8950a6734e8f2548106a734a24951e4a95a97271042c8e36810dd4b637110f64293a05aaa4854195ca748e3656ac62eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Offset 85 0x5000280c00201 0x2e5c140a0400 :=
  check 8 8 15 0x67a7a142a506598c691a0479a0a940afa7aa6822bd62b9058ad44e838a15028b96a58accaa03c91353a6847d4cb340d054b19033cac0b538d34ee7b17c103194296a4aaccaa09a32c94b32b489081268ca2bd123c93683254a7883448ca4d90a4a84dd35232cd027752c842ec53e8299c8caa0f6599cc3292a9715211f334bcad720a94792e5798c48e4a4989a4a99c2d5764490a928339d4855495c1167554976b709b92849916752148154829ccd2e2b5772b0799285d9e4a926c652cc859d854857a25073b08945a545f0f254c952346e832152c4423295d95374280c69795a6e449e41e69a958b32249717c4accab12bcc61666106131a5c9d2bce74dd052a1ec485068925c4bac56b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Offset 85 0x1000280c00201 0x42e5c140a0400 :=
  check 9 8 19 0x1e4214822f9528900bf192193d02548ee5ca22a50e2408811c50a14a772e52554b74374ee010a9b1e49da0d4e627b0a9d15064da950d33822552dd4c444815353739ddba5c90e6182155240a0cb92254a4f4581dce240a2e8520c083a9964ad4296aa5038b750a5c8f644831a0471225528b4784290418d0a16a4ed0ce23a8c25cacc56875215128b2a53f1b02b5174930e3e1853e3c84a80be8928d162673c7c1e6469f24c9b84815a513c9365c819d2a775894a5486e99412a6718ea63ba22a52e4175864492a5c8bf091e5028f99a5c03cc4cf69bcc489821663196196a9707792a3205ad1e6b192a846486712048b90861a146722c838d88ca433384b751ebb0f2077588f2654a96e0bb479e49b05541a74f620411e5c8dc6119d024e994a92d4408c60633391f413b9369524d2e0953bd0c30a6d1724cb523c145998c24ecc4ca13b1320d6ab72a5120bb8ca0d172a4054a0ea6818ca4a4aa3c20d1247a2eb7095047d1e3288a0c89a9c6c328651dc0c64d19477478f71952ce74096a1528f1dc9320c7b44c854aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Offset 85 0x280c00201 0x12e5c140a0400 :=
  check 7 8 16 0x113215ad0410b41099cad2ab325ea620412a671f90e53a14c72d49705a98d2ab191a6c5aadc254859f8955796a3984b67f3329c934b9669188b43c29e7e598c34b8e6578225165d92f3f2cd025685558cd40e68930cbb2092e4284ba1562b58c81ed6a7924c9d0af4994e3093a895bc4c8780955dcfcc60a28b2bd122a91f353741ce3e374895791e87a6e368b8af4ccb3022517314795f1911e4eade26e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Offset 85 0x1000080c00201 0x2e5e140a0400 :=
  check 9 10 20 0x1165f498b9919364a96a48e6e09798856d0d731146d4900eb49a2a5e87232d42b64737318770469ccbe8b2d42e5021d55a5a8144ea412d51246a5c28261ae8214cb5d2355a409725acdc07744a5ec72389825cea63226892d40ca6191a6e89a55772f07b3990620c954295a5992146cb90b5a1c8cc69f01ee265b25c2391261063236828b3285ba249520d6aaf08e10f328e56615e474a96e2dc1e53e097a151b1ca23314a9264e9032305120692418a1a5576040d0d3a83254f20574ad0d2f3189d5bc3cee0ea970614ba54063289866214940c8498c461e85274b54dc940af9ad050fa182252640a15359b92392c74058cdc72972dc9310a24c92a152e58ae40cb4540a2290a240892f98cf21114597d1a42926ad978599364108b3c90a4dab483224b54f832a0c41a74b9041cdcca3b936812ec9ba255e1498ec8c5f2e42b68337040a6c9da19729bc961ee51451214dc947510206198d152590a22898175125c9268898d250eab372a5c394d2b510a242e544921185114aaee5e08556903212e42069a9545c8d8f84b96a42cc410b311b9165a98d3edd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Offset 85 0x80c00201 0x12e5e140a0400 :=
  check 8 9 19 0x19e6ab9459cc7b14e850ce3d90a07b569064f089ab4959fa2c19d06af1ce6a61014e8b9a90b3727682810853295e2bd7221d5a5392a5aac413a77224ea5694e5784761e5337429e7340a74af7288d00be8d9b944e6891dc9d5aadc428af10a08558ccd2e5a858a5c6f2d47b1de5a57cbd3f89819516612e4b5214b110f48dca5ad349500ad99c5ca71bcd6826ea1e12f2d4d473376621ba950a78db9535a1830abc9722cb529c25e672d48ce5376265b09ead51253872a9c95224c2254ad58a1d1a0834a902469844a91a1ed12b509591966319ba53a3e97039a9c97b763623f1d27f254864613fa7913534bc83255232d61e854d810f2aa054e0614693d5a44a2c44ad42250f49aed6f11 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Offset 85 0x40480c00101 0x218140a0600 :=
  check 9 8 20 0x72a642dd5a04bab5334117250c75ca0a95090acf25cb9254a531dda47a4c12ec7568679d458ab408933ceaa18ea65ca015a6344a5cd311294b15a8509532d214a50a19694a56c6412ec75692a5aa625c91e5bc25daa304cab59e232ed2d40bb41908549be3a27f214a5daa54c5063b415b097294a20c95264a9295da0a976a5a835a97c23acf769ca0b19897d6a8f51c6c4351216b0d086c8676e54651b12152a62ed418116a58e92b21056a5e12ed15a4acad52b95270b13208b9a94f3f05ccac89adc6d4a05c946b68b097ad81d66a428e637d6d16679265bc850b0a0cfccf8e92b2d56815b114ad75ca8c867a1408b4b9d4a1214cfa0ab41e59ea5264952a4242ad214a223d9e94a620ad45906515292a33c1ec8ea52b4a92c6331b095508a92429567a624bcb5da0d32d2c483056cfe5a868256632d4350b4ca24132754481bd132d4341a65a86a65162c92a42dda58a5c90a956b13 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Offset 85 0x1000680c00101 0x618140a0600 :=
  check 9 9 20 0x236b1328f29512a3b81cd2b0f569625c9060915ca56625790a7b15a0889e4bead459023b832a2c771e52a4296a0b956a441e55a428ee57a84b5050cacae3ba54e647816a8f2468f198984de32a9284952d46511d87a8e5a9dd060f2a108f3cae4772ae851373990a378eead2544ad721dcb74591e2fc3caf49c542b61e16b15484af89822e2aad49a5c4a95a1428b1e531214b53b88ca22830f2ad28450e967702d4f2539895a95ae62a204045966232b48686ad254b92d48ea325aa428304194cad1dc62938782e4ee8b24412b37a1a328796a6309894d225092a17d322648e4284c9bd6a838da9411eb5256a1075214c2ad254284eea5458811728f1cc832dc3d96e0ad2fcd525a182e4a65bd5e5615a5f1ce3796e939ba2e2a05745d0c26aad4886f508ee122ad4a9cc8f0a2a194a294b58c94254a0e36048ab6374324c2556b31484254f65b88510aa125c952455a5a81034f29a4c454b2912d4a15ccae12dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Offset 85 0x1000480c00101 0x61a140a0600 :=
  check 9 8 21 0x14c24a833c9264a849b9d428b077418b14a8f244972e5090a95064b97247ad444849bac23cde5bb3d1b45542041a648f6798497589720835091ecf25cb9047ac506a18e64b973374650a023689a0a159e5492e499bc1e50689926319529901dca23294d12077a1c85373950f07787add2546d068981e56e89256931ce9ba1e8fa4a8da0d132e9728b52c7419e8b549322644cac4894a9721214ca2411eb1a2bacb94556b0d19e042a5d62eb43e1212eb14c94a242790eb9ac24ee145449d44456ea525d161d6b546c8b86873c44899264892ab12840e7113c83ca95225c9428b0e6b58a82ea9499212445328ca26cf132075cbe831146e1294a1a8aac4b572ab446cc61cb2146d064ba2649848854c551e4bac446d22a50309dd1d3a88552962a19288fa0c09740d0d725485322401a513432997c7715a0d4a47b3d1324c23a75568283112a4cf29a24041128c4d233c774495292a0d4ab70102b967d0c0aa755697293a7a4a50c54111abd0506044a94bf431dc8f494a167c6d161154bb9c014cee6904f3ba246545c856ea502e9dd2a47ac56a24c24e42ad204127213aa844784bb9d0a48a2a0774ab9d6a0697296a8905aade42752449556c4612dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Offset 85 0x480c40101 0x10618140a0600 :=
  check 8 8 16 0x2c52a990ed5495a1daad4ca3a479621628f2b49551c6c11d54bb4b16e93256c4c16e8324cee518c648851cad13429530e71b10d47923135c84fd42146a18dc75ca14649cac408ee226246569b9450aed042c451d498889ce361da812848589ae5ba7580633aa5c7b889daa3010b2122d05da8ea4c12f1d51bac0ed48942631dc8facc6c72890b754176963132655b09044c6d2a0f2077a1d04a38dc74e5529cf01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Offset 85 0x480c00101 0x10618140e0600 :=
  check 9 10 21 0x1d600c31d6e9d526489332b44e1287ab42655a6e8ad37626758eb86a1e80ad4a50489455a090cee1e7b121549625cb762625412189cee1e2448f69946ad2e42457258823ce2409233b5492add456364b80715a8ea57888955896e908256634304295b3f2568e5ba8c7343cf60855096a4596e3d95c5196a42a22b1047a85a65192663c762a0a32f8f6ad2d42455ab92552e28c3b803991ca31d209dd0a459474a922a1075498774a9165b8f64b847526755087b48ab440915475265082c95d224596ab96ecac05094633359f84c52a509028e9234f6ec6c588953da1e0b52e51e5692a96d7d2e9093f09340ae44ad21afa84b72d5ba0eeb1042ac4a3150ea14677255629702f9d485254adaf8ad09598ac52e244b92bcad3dcfe6a0a395b74b125c0f72d4a8b15a90a56a422b4b56ecfe2212ab112a02aa14a277255631548412150972512567e1433f8ca2a4c5a67b0b5988ad03d9050a772dc6f95b768f1384bb4568a7132b52a51210651cd62a09554bb525224a72e5ba028cef3f07b3ba15425c80f677a1a2a51cfd2a87bb40eeed4a90a4c912b50244a19ad0cf645a2aad03ba85022544f54eb5244b928d15888b9284ad76b761212eb12040ee958d8f64b94eed0774a9123a9624cad411b48bb4be4996a5392e254910b14a9dca725a9724c8b84ab4a569a56e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Offset 84 0x101800203 0x43828140c00 :=
  check 9 9 18 0x21f2b28a4d1921c832640ee8337a14b525487822ca6515c817da6932454243c244dea103ba1c91289428f4285ca852a13795c44b12556a57c5406722d1b20922a14280911c4df5386a149508129843a548569926772e51e2fb744ee1e0ea8b5c95e4c83bc452a48a9402fccceec31848b2452a42829f1d01171d41cce3ee733ccadd4084ab9427b112fad53243c87b3d1b30ce70256174d7296a5d08722c99268187234ca0cca2e8999866f0454624d9aa2d3f44c7401de428b44add1b3961602fa24a63381dcb32185a2dce75b754b010284ea8303bad52a3a9425f0a18e92a2d5624895f15012342944b58da0e42a57684ae62c339408f72a0d0ab11221d71f042bacde4ca3caf58c34a7a1e0dea108f5894287a14912d4958a94aed85bd403299e3ab9285264588b449464c8f52320be9320dea12d8ca4d9ea12e5da045a24eb1d2c403aa8682519184de832b67819e47c7667374582e9bd864cb942c4ce04d2099d421866f0ce8f4359eed4281123accc8b26622265eb2d0619751219ec35881850665039ac4c332b3d330d0a37aa1aed4a8254ba0f541b0d3247823c8326cb56204b48a58994ed4c92a7aa0cb99197c39d4638885cce1a72a256a3d44fe66619165b81050a517a80a25f9e96e31a648b32a331d088975ca05131a149bb94093289751320cde040996664d5ba2c0a33f5184450ae5090c6c9a8b37b0e3a890419bd0e32926518499066f22dca5aae495048c6e3219c2081bd1641338d6852dc2f8cea390845a05724abb54aff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Offset 84 0x101808202 0x43828140c01 :=
  check 7 7 14 0x1bb0504b61295097245eaad265db0f09ec8dca1d412f1d8fa1a8921428e831b4ec213214b9424882f9ec911cd494c8910ba8925d4f235680ca0ce3dc25db234a9eab13881ed06b108ec8d4e89ab632ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Offset 84 0x141800202 0x43828148c01 :=
  check 9 9 19 0x14e112c329c815296a3742954e5882665a7b2c56a10f112c5873f01168996ad62208b428a75292a4cd75020c3869ba9558cbda705080a256a4c852c4c86ad6322c4ad051c8e3a4154a2955b1967815acf50a4c875bbac589724a88319e58a84992263a285ba44c31a6405fa1cbcc6b15682dcc391a22a50954cc345a81dd02a12548911b458cec32d54add808132cf8ea944cd4aad00c685679d45a08567cdd5aa107541891c24b54a850a3c8325c1bd4247a163a0c32d4ca9523e1a212852648f46d152855ab17a85ace5154d44ca12af3740b589bad1537458b0cb72a8950dd80a948f0214c6eb37916089279bc8f6ea859e045a863aa52650957cdc808b505ace52a5cac4818691b10222a755092b09023cde755894ac36ecbe0b0b045378991ea95a671d224ea5387b1234ba157208990c6c415725391228974f51324088153828d02515c9120831e99c8550c754a0992ea944060a4dd2b88a256a014ccf4152c852d0732f9170907b4ca67115689502cbd488a24b92566610644c8c9590a944192a7aad423d6207b4cc8c424be8924c8f1064491ecf509164b81ea673188b6791247a84972c50a292830c33c916891324191249916a152c7430e4612b99b3d620419091299444b15ac340c6cf9b80cf3397e2230cac998144f25f22495919266302ad04be4aa2d3203da6656955883ca248725c18cf64b912992841e68250a2d4aad85824e5612663678f71d0319168329cf2b50040c8d32412863b3d116f541833c754ea5053a2d4a116794cab56eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Offset 74 0x40600080801 0x10e1a052300400 :=
  check 9 8 22 0x2d4b19fc1407b61cae0a9982b4bf3f0673b81ee5ac322cb53b65644c1636e713176a3e809ea0a18fc141edda5ac24f518633dda5696a7a94b1b95833e22610ed56a448186bfc10f899ed1b37491cac22b3b508919ee4258bd5da75a020a12d4ee12f3747bb4cf07b84a1a58b9cf5017e46658480b11ecbe4bc8e1299a3667cad2176867ac5ea44888cac113334cc3423cbe3dbb56aff3ae6a711860ee8b265424093343caf087a2cc350a0acf7a9fe0c3009123d64bb458fc254258d25ba09958bd55a00e62fd266a6784bfc0b9a1c8c8b2f8794b94a07aa12732f94b4325c22309a8c8cf70f0f20e2c344c754b8f60f311414a12d443c7649ae62a8f375da033d16a56ec04ff0b5308e24c82fc8c47b753125cff03a97cc2ad2be121e4509ba3c9dcff2b49952bb6420aa4891733097479fe90bb4eb3d467857c542bc8e9176a0a7588abb4cf26475c15eab10611c4722367b3ad3246c46c6743a3d2f3fd62b525e478f621433e370539c7b22cb53b845bfc30ad4eb1e55ab986c2c47858c8caf8693214a91204b105a9ee930d879ba12ba3a3c08fa4cfe5705084c35627a8ad52a2a08b909dcf70f768425bb0521e25d1547bb4af1ba0dd5090e56a3caf43ca5769732108a8f66ea3c3babdda80a0a97c361626416315958f644c14a52b4578296570587895c3c30abc7b85bb5ced3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Offset 74 0x40600080800 0x10e1a052300401 :=
  check 9 9 21 0xd24d12cce3a08798ce77fc761607fa0cca3b94f1d3d56e8c9a6a51ce0113889a513352696f2d7fa16b516a39c2d63e2f98630d9f0b52b7402963a7ad06664ae166307b3a93244d4a499eab7465fead03fcc6cf454dd1bb0b428c3119879ff0b3d419532b711c7fa9c7702148eff8c8378ef0f3fe16a152861a3c970539ee127aa2a14eb734d0b529e48587b42d1e995a86eadc8d8f55b829d4af569c3c14b2ba4a2b0b26e227418c8899ed6e85bfd5aed20a085c54cf4797269a156211f82a248539c414ea972c48780c3849c5da853acea5b8f212eed58a3d6a10b58bd411f0b2de425885bc262612647c2d72ed2255a0710714ba151eed0739448ac2c8d82368f769561638a12dd214ea69ae4994080456168f489ba67cadda7512d11942d2e449d4999118596e997f85ca440a75b9461e8ca16739727b0d342e4288a5ddaad010b47cbd192dc8339d123dc44b90ff47c15093a821e8f3d9e41ea7b3c9ba4b9c5da8080f661cfe5a84bfced01bd1288934832b69b0b013522ccdfe8293c6f97a16569ceb74cad5170d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Offset 85 0x4080c01021 0x218140a0700 :=
  check 9 8 18 0x4b9a408528a654aa91e4d31374666a1728725485549a65d0464bb3359844d664fcd4d3308898254bb3359cd49b27d2e4680774a9172f999744aa6458a3483225532d025cc7351e4959681dd2a5d5493611b9acbc8326c4ba7d1ae511334e7e1a654984852651226d192a5664f82366b2d09799cd3192a410e898fc4d2f0d04ba7c8b2544c92a5494ab32c64a09f8889758c952172826e227a96252b951a1166f13e09fa8cdd458888ca6d6290a5c466222641a622851853eb386c2c012a9789cfd1b48c9f9a9372109aa55212647526d2e1d51241aa65a23411699234ee890ea4c83ba24712e51a5883b9d5362543ba34a91d4992c62611737119a8a3475265212c616978694a11aa51233da6cb905d529123d9bc20841c2c9526c9e1327b224c2162f514b1144d0b435527727c034a366a898984ca2495859729772bfc25d12226711a6890712ea5d2a0d39f9dc8b028a8cee4aa241c51a448b94596232d2a978689b03d4e251234ee1ea8b2545337a24095226670d7a80de7799c45723aa5c0ef1f88813d378ee41459464da147590a9552232972948888789a46a959811a774ac8c388869d44da329192e71429065cacd3eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Offset 82 0x20406008009 0x10c0a0503900 :=
  check 9 9 19 0x659e52e51bb407a99cc73534e3a12a5093c044956831342e328533c9776a2c34d72448ee08d41936671dc106679bcc4a092e817f83b9648921420e6f1926cd38880ee4d20a0c23267418ee2ca145d08b378ee28e2280a247523426cd63a8a344832a648528c97268772251a819a809b338de3bd050a0de4dd55020eea3448f40ce4d4183aa0d368986b2467701fe858d87e4326906659bd126994642081247218ebfc8d7a8464ce3bc8c122838c8ef1312a449233b9071100acce413d4774283b8ce854d92e51808337946368b0eea34492b2176aa408550c649b2780cb114ca324d8ea8093d525382ca4410a8b33aa5da859ea112142772428b226168c936033944ee8511b3b92185a028b54c74898459dd524dbb59eb322208988974f5548f585a264da3211b7fd0408926ccd0a4b82050a6f12ecf89c6432cee338de085449bc7719c81458cb4bc2c0a742bfd0ba0a6c33e329e972067459464b94420c8928bfe6220c134de3b906892662210a5192e4d3d502a98e88105b8c8ee13353c665e44c450142c224a72148b1ae3a8581363af540846cef418883bc4d1b80922ff10a10a45944ee4b9364a91b8092244b3d1ae5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Offset 82 0x20406008008 0x10c0a0503901 :=
  check 9 9 19 0x9b4880f735329372d4b90a85ac4d311a08b4c8ef112359e59818f3396a2419566b148972a900cf31ace163d913358ea12638994a85188567a463dcd51a09786827d0335469670b024250a24ea40c750a204a146bfd520cf4a8ee8c89585a5ca30954baa44350a48d9eb3042bfcf6c758bd41ccc685834e127b4a848dff3510acf42d3e052ceb139aa450b1193887103b31c2d3e0ce9193e4dcd59e855984ab4c06681468d34aa5c428419ea8d12242a54a33db1c2131942a1ab358825d1b0d5c8244ceb325c21d124bc7c0a6899a9bc19d224bb3c08344a7e6a59c2c485124b890a25a65987a9c5350a6838cc3426d9e10250c74911c51915512418484e289146977abfc7a84de32756792e055409423acd4c7435113d483449728d0ff338de3b80ceff26c7525509ea4d883071519dca114148dfe88a2663a1a6f09bc2d42488e29f4481be220df1d508d63b9347149424277224a350c4d0d6780ee7120e3250ccc21ccf1304964699a6e5188a26cf59a14226220a15c9dc9121af51fa261113fe5a46a2490a1acf8d888a24f5435469554bb40ca994282ce3a9921a9121a1eb0d4aa3a978581ff1d91a5d3642c1ea83429227b0f585a3a86a2653a5c3383da552e48b3d1a5184365eb310d58a3a975c8589dc2c5fe80cb41670b58c3519020e46512cccf85865a5ca311241bfe6232c8920cb944d4140a1a25cb3264cf58c7402650659c2e82067a2d665d889441413b99566b12063a059a666f11106b12061a85032cdc1126f21cb54199839b3d323a8444bb2d09748c35629509f9949e4f844662954b80ee731fcbca30614ba7d014481030b659dc4752e8093e892c49167a3552e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Offset 85 0x40080c05001 0x258140a0700 :=
  check 8 10 15 0x2131f39a3428d1af5008b4c9dd2a48cd5093881059f8be36854d91f0819a840cce564d8ee44c74a72440953a9ce563b9364494f0946b740f71b4283dc8c0ef0d3d4ed9aa5c854a9ca14eed0255db0919c3952a41c8ce65f1098f94e7b01c61b338487b539ca9746ac44cd2e2a92238932146992348924521918142a396a34857a847ca2832544aa5c0aa5f2e8e24292a0755197c831c4464e241a14f525a958da25daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Offset 81 0x40080c010011 0x258140a47000 :=
  check 9 8 23 0x1170ed679ba3b8ea950810814b8f6ed4152a6e8eab9007720935124ac44d21dc4592a89214b976a0a0e5208c245a24954cad42d50a6592e1023d8e92a12240912e546dbaa5021512a545a1a0c6775a9624fc6409740ac48b429724f8058cb61b355c92e7521499285ba01ee4639cacbe47bb484a0add4a80b18cd2e5747069449624cccc23d0a6e8ce279328b03997c8f25cc6256731127722d3234a541ba8fa39729f5a9c43d51e08195ccd2a09a8111195a540404b3332f9ac7b1ea25ca4588682c9d424a05ca8f589320973a81ccc7014449744b940f26195810938a02889ce663d81c48a734c97d129522d6a2728b23c1237680ab4339c7e0b2b08bb3c72f52fa55428d2220779197d322368502fcdd16b90ea0116599997e8235a3e51204e7405193ba24972354a28432a6497204091cb51b3997d428d040c75212691aa52c5ea08691a994a97c9709746a24b92956a00be971cc9a358ef318e9d4444d60d7233ba940e74b1579bc45012f92e8d13252844a34a5889ea48a5452822a04858ea5a86ae5ca1dc0a25b8e88fc4c47c44e3e7728a943b9d4739097c9f2320aa7ac84ea0a28b055289dc975a902710774483997d1a2250aa108b5296ab91ea2361a52a55daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Offset 75 0x10020300400401 0x96050291c0040 :=
  check 9 9 17 0x2c51b238f9dc19eb1828589c48d86a540ee8d5ca7c91a2667a1aa90954f8955a93258811a51a39368fcaca786c24071769d5521da950a98e9da8b5283b612770a942d32529da8b27c955ac8444d1d4256212ab5234b13753610d9599e899755203a91ca98e82c63b3946a1a1330d2356a7712a44a7c254ba4c91e8b3761653b941ca4aad5365489f0955a94a6e8ce9b08133aa4861ba9b2349bac4991c44751ab90249dc7ea967886a542e4958689b255ca294e526c9554b3e4604154a5346b94950959694a14a67549ba1dc14d1e4492a4ca3433aa5cacf89cfc19f0b5281127196cd4a52e56a7a83d4dd2fa3c9b01c4ea8f6e8dd4690a77222b9075979360e28d0e275184992c4ce121849d50b4781dd1ab9264172719aa228f45ad61a2222351f2b26c1756a58852c850947bb41623f88a12dd3d416271a882233f38a16319165c90b3526e5e077589c4b93d4374770b2351f0d4a8f512d12d3bac4b93b61a7a916950184ee5d4a9123a962b5234a500b28d8ea9446ad572672655333 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Offset 75 0x10020300400400 0x96050291c0041 :=
  check 9 10 21 0x53a354a6ea1413675588468219ed365c91e612956a03aa6dba2690653a94b942b9448ccb2c51a4c83d56a5f215063792201c4ee8523542ed67936016cba4d3ba343aa6c9152aa43d52a17d3e3b829e2e856e91208d7292a8558842cee0ee4ca251a4fb9412b76ccce285822e719883d662b14c9063d97c8b81bc5ce54c90622276a6b31394ee8946877224692c44d4e285a64836ea556a09a95085a0c9526a34e70394bf0b13ea1244b52549b2311a4083ba356a06337a145f769ca89222485da8e996cf549cc09f3a886cbd532b23eb62868c93c15341465da829ba6723d9e052aa49a991e461152a11c42656a069419754a892e406ea25cb0b529225c8e22d444bb4f5395526f0f5395525a93211a9539ca11ca8ea149952cbc10add08eb952185a94cf268c223442bb40ed26c850aa502acd4811dd1a52b75420eaed2d44685049b1d4851154a950d02949b351d4858b82161a4d469cadd5c99c1ba812799e448c23a8294ba7696b4142844932b52e4cf3885cb3c892d490872a57418e96a485daa517211d2ac4dca41b76168f9984a80851799c77a4c5d9e8d04499e859093eed01560b354a81ce6a07133c749142438a56562f1dd1a85912dd3d4272cf4689f769ca0ea0912693d1a40942479ca42c5d0b6eae4448134be951da89077348254be894c9da3ab746727ce63b4dd2549f2350ab506ecccc6859da468077a0c75cb0b3b4091729749a8d12a12a5d3b487392788906eb96168c91a8303b64255858a1469dc04d50cd4c6769ba8ca3d0aa51ca889ea8e972394952d42a81dcbb41428415a92a7aa5a8cbb5122229505c99e828c8e24abb59e23408eb9268ba1579999e85945120ee8973c74f54641123bd0481429724aa16ed52aa6368b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Offset 85 0xc0c01001 0x658140a0700 :=
  check 8 8 17 0x711ba951d42151e112714a936b50d389812b3f5a9dc812e4dd474cf8d9170d2cc0895ab4e7e6782163eb52c458b3e3607144cd48d047a256a528910779a906a1264b546a3269c5d164544d65697023d6b2d89a8d0912b39a2a449165a96222edd21aa322ce219e8b28d1a4dc6c1227b2c515a494ad34a89759c144261a549165982351f1708f5a99e12a8f4694a22d53135193647c8f065235161668b8e906a90234ee8b50b744d4e222d1a5280b388cd65a9ecbc46c7d52b59982e61a95088c3626224235528ba1a778fad5a701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Offset 85 0x1000080d01001 0x658540a0700 :=
  check 8 8 15 0x71244b11173761295454a50b11096ea4517255724c96a52b949f17220b0d4a9055a823e670d0895ab951a8e84aa2c0ee8f27d32b56ec040475174d47d05ca0e52569b2b5aa1a11a895484a62b2b224a550bd40ee2364d1e52b2952b4f37829636a922c48552a125d0907190a36958f8dd0439d6369091aa912154804d3a90d52538a89baa51208529c25216ea853e3384fa1c42a2490b748d12aa501d4c29f2183ba55ba5291245ad51eed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Offset 85 0x1000080c01001 0x658541a0700 :=
  check 9 8 17 0x4bd670d4748d15226e5d72a4a5aa942781de2e4f478e6dd067a666ea09028a88103959e409433731966a52a63a2061a102832851af50285672b3389cc545cc351eed0a547826edd58c55ca1156ecbd6633c678cf7290276a3c83041c15caa528448542099589430597845dbaa167acd0a0ed6e94a8f1bc2153652acd6a11ae50cf8ea940b191a661a5292f46bd42ce1a52bb552059bd61a33ce5469da0cf8bc352ab104162e9f8a9176e91206376cd52145d66a109ab942c4a16eacc832560a1729f12a4f9670d769129108d72842a7c0eab34cc3489284951239a93e18d4298883255628d7a886acc1198aa84869f47ddaa906e974ee0956e9de3e338dd3b4de07182a22b345425566ed2353eb539845d42f50f559a42202395ea32906634781334154c059ea50419bd6a4159e152b52e4853d5668ac340817aa7d2f8a82f8ef2f47d4a1025f0a52860a774659e8d047ae4952666a07742a85353954a0659da942d4de889cc6180b748a91211147ad61a54844a7c9a83ba85ba9887752c842a5130d8f966ed45c6c2ccb92a50d23d16116dd1e4b508b5a92a52bb642374ed0dd3b4ee5c91ab52c6120912eae417ca6479323a8deb129446846a94994084a9dcb326ca958bd4109a6976468691e8984d5baa52d64301728b9242a5091cd61ab50b34c88b52a3add08b46845a35521625d5988108ca3cb333ac61af5053d623f2a4b922c5281c50ab115238ad49b5999c07142acc891dd6a52b2cde0454ef4f339162d57248c34196221372d4772b848308e32b458f29547bb66697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Offset 85 0x80c01001 0x10658540a0700 :=
  check 9 10 18 0x297354cd1b374d30b19a9a681071508113219acfd1f5aa228b12d8a90a266b14b96a246a12c411e5f58a5cdd38912284b52c46e899cad2e8f2251f468375428f0b590c7da69509aa4450a2c952d41c56a972c67eb316226ab11194797253a45ca07167a8414b392b9196794e91265665a823d12b529414b19509725701865a7b8bc7c959124c8b30e58ca94992b8234f6858fc6d1619ee525477464b302454acf7296623f0d3892a116990775894a48b952b46cfd2e08f47c975a9bb0d234434ae5091f8d82867f2d46ce206144ad4a133d1aa1a55190ae4c81133f6ea95220579aa3d62e55183ba3423f159ab74b329d190974a81dd2a9746ac58e22e7292a4bae4a501c4d6955a94e5297c5a8a5122b9728994a82fa2487132953598e048a949729912e52554f2f077869ca394445ca45a245f255155a94a8f1160469ecee8b5c9224c9620469c4a396a128a9da37532772252a12a976394b1f69c1416b119682962e8b25d1d285ba6384b4ee950dd889052cd2e11199c7d468dad4e20dd45ccc4cd2e52d0946d6a67c346782256a8f519168db951a3941662cdca869332d1cb1b294c797c4523045e6665225168dc7412ee5a58cecf54845886c15724c98e44952046aa48b2fa24b91ba436224560a775ac7c061a3b962282a3da701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Offset 85 0x80c40083 0x218140a1700 :=
  check 6 6 14 0x1d56285076a5dfe7b91a951da9f1260b186a3c7b1ddd639818e125f162eb12af74882162675a2b0908586814a633c8f73f89891c35d6a72547b83ba3c79898f6ed4bbbcb7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Offset 82 0x406200409 0x10c0a050b810 :=
  check 8 8 16 0x82a34dd216b3049c75ee53bbc76810a8f8ebdc0c71d91a9c44deeed3adde971055b9de0f795c2c29f158d9eeef07585ade3a09c94e3687c5c77c54085d0ca6418af3924e2f053dd1a04094d1a59c6dda00cea7428eb437f9ef1b0a60b377c8531495114150a5bc2dba8b22e2031746803bbdd1f4120a14751ee1ef01428ca1267746a2c978e81bd668b10aff21611f0b408ca7f91af76e80f78ea4c11e5b7fa3511a0944445ee81255daa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Offset 82 0x406200408 0x10c0a050b811 :=
  check 9 9 18 0x162af43ceb12e029a84ce03899e86852de1f490f61272b04f4182a97c67398f2771948aaf8ba04292ff1ce86284910c639a042130f39ade16418205062bcdcb77592621675906812dc9386a2c1cd5e1093bcd415e7739a052b20e1665a46425d69f00772eabcc32d8ba4a1398babe164586702a9266ab1404931e41ccce2e9268aa041065550a2d1a15f0515f0b3dc58a3488aa407357c6e0a73a1e15f010f74b95f0b309522c44150a57c2c85aa479379de0f68d459de1a950734f826aef399167fc6d0f3dc23dde8148822e1b1b43c08eace565145895c9489a571d4352648bdd520e6af01dce71b32d5f053fd151057f8e68b0ea05584cd5030d01cd5ee78d9969f212213153dd2e8d916ef012735289d63a8aaa51a1de8b3dc8d063469de9703dd42673a91e46aa407373c5e0a142af25d1a599ee09789bddde651137791a11789c155e53552459dd2aed05099e0a77842ce68d23d522cca910b216b382810a4188c25de549cd2210a0142a722d0ca739468ea2355211a5f214234be53a8673081428eab377c6c2161a2344dcbe811bc50acd0d08d2f8ee598deef2a477bfe370b45854bfc22b093290aef41410aff458ef8496282c2d2e20b1357886966850cab14a42cd16113a0a4d0a58922ef1daa90434e68b3a82a5431d42a35eedd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Offset 85 0x2080c40009 0x218140a1780 :=
  check 9 7 20 0x4ebdd17214266661334195ae55189d041a650972a1a4a94e8d053ab52e3993a9b8789b09b72c3d190ad9a856cd567097bc8c15f430994e90b0d00dd1b175790a4ea54b38784282765a774cc34b3495097b93ecb13215aa103bab4e68d729024a82cd5a4688d72d35220419ccde4cc5c4d8254ca508e64a4689b8eb94125728e50a032a147b2546e4c8e4e64dacd3a2542cce6ad23409b419bcb3032ace96994249f2784a52526d1d378ee4fb94b30b320dca8693e99424e69d072ccd3a10c0c68f8e9424a95ae537840a761246a1a10d32942b33949527d32857b8276669504e95a4a9be670d424848254ce6f14e46a1846ab532e54b8848a10cb41c5d0d408c6452641cc2525d475ca86a0c97379329d019ce68d435051c5021430f092c3cba82a74cb434de235329557c2c04550abc9129c851cd1a011a5f9994ce6832153a15f174244cd1e46a14750974da0a9d8688323c8526c42a6505136a72341ce5a2630f4cd058591b174a82b6132347519414a747c4d6124da1653c34254c613a8310aad29c8f84a2b174f92310aad23c09e832866e11da193d325380a39bab66b094362e8d04ad1e46133238794e9b04e94e6e87823a8599a3c9d10d4e91e4da0c21a6599a54a137808f4294e2e97cdd0f09f5684ecdd064b9372384842a0ca123cad254af274974cc2dcaeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Offset 85 0x200080c40009 0x238140a1780 :=
  check 8 8 16 0x859369d234478a306741a445514f1ce1248996af46821e57914e6770858495ea1122834e845e169d2361a8102062e834ea7c10d9181ba140eb4f298ee7340c2d192449b01032b8499d1785a870f4eacc86833a749702066b13958e641abc913acde0e65707385c3c2466aeb23411a732a88d18d02888de3749d234e2039c6d030b44d96af8b89753a54215d66e80c72342c74912bc4190a42484a84dd2550212b57c251725d1b43cde9d43616246834740a38e94c61204aaa12544753541923226a346ceb20445502af20d430912ea74682ce127b2128323cdd2548da9d36e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Offset 85 0x4080c40009 0x2238140a1780 :=
  check 9 8 19 0x1bccb37041c2cd2af214a943c4ae6e216254d242a3b333bca9378959d71d84843d663ba5a6510a8d4ca74246997783be128559823626770738591a954649f28cef09f4b9de4aa661aad1521235092e4fc2c859670d44d0a4d889bbc348ea19d022ec2d3a0a131c750d23456a449b10d46abc4790d4a96648aa491831923509065992e4fa14a98e9360a94a91e419df374b61b253084b815542418ee4d25ca9428831069b2a53b1d254898899063bc750d254474e69d2bc918584ea0c954d80c7378ea3c536229524553330c6226854792e4181de46a921b0b4a93643d1312aa909b418f64292226c83244733289b509530b4ec94de0122b32e9946f859529d4b44d8837f9de06541ca4b321454a3ca18581cd1a7708799d66a93be271d01133baa4ef32a1432a0c8f8ea5a4b52a0ef4bc4d5a4dc442550a4188e9cd1a12aa92365a23a8d166a92561f0d4cb9423d523989d2a61a4b840aa410d599cc9b25ca946ca120d029d8583aacc2363aa9254408a94692e2a52a11d85a5ceb0d08f2a88cc4d2238a1a08f85a450d136973ac94c2226972452304e92e7792806799a749e3092f2585b94ff055031cce3a8f11e91274caa925411e754b95220d3a136694a88f03aa3e66971cc832bc41a764b0d3784bbbca91664f9de1bd3a4b859a45530b04b9dd0b72826d1e655493e59c740738593d3a308614b92a51889a3c9554c3532dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Offset 85 0x80c40009 0x2278140a1780 :=
  check 9 8 17 0x26c1493a9ec8556a7c0c2915690604b9ccc64093a41cde1610222e4f4194289994538633d8329145718453264e6ad46841c8d1b2bd0b27536e504ec755a23b1722ea92449d09b91a65ca106e5032a0cad46dca89a1472a7612040a3e6ee51069527c8d09b91aa426e4641a761a05372c949908eb75cb1314eeb0eb379330b04dbacc60eaeb0e72ec4d5a4ec252e075a3dcb37274e727d1910699494085319028f20d1372827cea8f2444f234045d1f378698cea444f6eb44d5a65c2546ef146048ce6653b90a4aa744b52aa902362677ab4ee409522464310f56a9c734aa5c3bd3aa3868950254753b91a40c36669728c12f1328d1e4d8e6488774693a4aaa4ef6e89d08ea14a68d085ccd1ea904dcb4dd8891a8e94e73039c455a8e81dd067302126539a0cee9d29c914683b9cd3621a9554c3c15b0926646a194e10b479dc77a9e269709593e3a5684195b23848a5c5c8525c50a65de54a8dcaff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Offset 85 0x80c40041 0x218140a1788 :=
  check 9 8 22 0x20c468835293203b33bfc9929d5ae511576865cf4ed52839bd55ab308694cee3d9220de0778bcae0a86a0566021bd56686a04ce0e26706791a6689a041de6691b941da7b48912b3278f5414ed027b2e86918265125329dea0ab053d61a8113653845e0a4ca052124596e501972144c74813b5ea03bc5ca797a5289a1a37a4a8114e848ea76a26914760ab339a74468234993bb2c91285ca86849b94a57f8a576aa40ea9110538bb4994a409aed7aa949e3095227420dca54a948d0a944906dd10122a091205eb154062e834ace52a413dea72a2a3d63a80952b35281c4a71710920820a460a9080825da4a3a3a9cb05264e6b32a53b0f85a2c143053d62e11b17083a5a8473728612655204ca95073f45dde09d82c5c76876a86124ca1aef1da14a0a18ecb53f0aa8d374a576bfd0144aa626a301ea8d275031701dd4a838b932548c6e5a1a5699822e8182a74a523a8baa62603bb9506a1021a2c22d1a2ea02e54850689952a50132cb8ba04264eee5484e6899529d85abc23a4ca8ca95080cea357a0428cf64d91e498eee508f7791639aa51a06f4090ca31dc388132f5a0c5d020de4d459de1dc48e16ef43d054d83d4d28b3940f717829de812654e7321aa94e88f1eaaf1e49d28c14ef52791e82a2c29e8611e912748b29dea42d2380946e509d22e1651bbc11701a0a668b889c051ea952809939cd4a544522e508cb96120ef1d4ebbd5aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Offset 85 0x4080c40011 0x218140a17c8 :=
  check 9 9 17 0x25409ac64ea7b20c44cf70943c9f76a441070b019cab0b3bcea4db963a4081de470b26c06791c748299205ba13e6306ec265691a6cef76a14338033a848f1d3bc2c6ebb4ef4284e6331b09089097542779563a7a8266374b0ee856ec2d16a51361378ec2e127794a13e9b7689b0779ce164da643bce61135095cf642bb4a548ab41c4a18e94a03a8e4e2449224f1161ed022c912489cc9f76891c2446ce61031b1eceeed295363b404a93e969f9edda529071332d23778143099191638c74389223943d4e5374823899e469909908b6e87a9ba414c99ce642a040ce4893d060dd4c9224f214107392099c8145a96169d112244225da953749d264e61da9d014e224d728194bb1d528476231b7693a7545840bb46e9da912540ca37428ea4e9023892a99026713309d5ca4e9ba5282154a6ec8ca0a3b134c81c6470f434a53744d482266758cc4c9576a4c4761a02b9ce22e5274dd0ea4292aed2043292a6ea96362142564d8e93ae54340ca5d4c88152b76168b3391d0142853394c2aa2c9b3a888a148b275014cb9448c0e71d2e9030b2748ec35014cb74374d605142c744762640a02dd3381112e9450192c7414616dd45a94116573a8995290a11b458ce5093675132a537419ca2458e21d542858ebb4eea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Offset 85 0x80c40011 0x258140a17c8 :=
  check 9 8 19 0x8ac641c50a3b53a4a94e52c150d404a904ec260b2f0264eea50ee28697c1542dd4350a4884364a28440943258ba4697a14914e92a56c2c488444d29f04cc24be917788e8ae132852061648a26ef10d889028ec0552232014e4a67a7a5f4903bc945f4250237c5ce585c1424a811d41be3a6ea6616848a945c8bc251376bbd3a731da0395eaa18e99e16076c6d425696d365383b5eb1902b62e39a134d33c2c9b4883d5027304142840955420a142904196851bc724ca051d7a9220752fa04286928e445d251cbd48940c14ad474e539c2c050a061749474a65384adcf05475da710733880e2811e8e65b2547b37a6d3a06f0ea99214a572a1b0154c3c041829c4f52a61e1254ea3b051caa946445dda12b110714e8eaed21481548dd0769ce3a9d84844b94112852a63a72a9602ef8d83d52a5d05542b743281d63aef43dca202996eaa424a1e47750a62908e4a987837c14112a93a8890439baa515378beef1eb0f4ce3a10a215de8080cb1d37bbc7754c6dbaa50254bea12460a77815543053bc732a475264de02ec5cbf19007c72412f8e23782999d0a41c14993bca9408205ea392a410b1d9b9baef52a76168b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Offset 85 0x80c40001 0x218140a17d8 :=
  check 7 9 13 0x13e40a349aa164693e41a5409172c5d1a01cc892eb96229508ea64e68d205eea908d3888d415ca4a93e0394e70944e17054095203cbd50286c2c8d102a927d3246423626812549f76a7443dea76885c14f5234ed4a887a34dd08aa348922bd4a34140dd8ba0d224b92a449bc22626997281be2e4cc4c264ee44bdd52a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Offset 85 0x1000280c00081 0x218140e1700 :=
  check 9 8 21 0x4577ab4752cc0ca759aa7288a4a868dd569053320c255de3787b2cd3eb502853e872669120ce73a91f3bc9f468e24aaa4455de0933a89323d4a4a8ee555481ed6a9516a2d62a84a3aef077c451d496464aaa416e434885a9ed2ab339c3c56898bbc95c34ad6e84384fc35114950f298ba755992a6591e0b384d2d6a5288ecac5ab7413e56a500875529a1cea5292ab354bdc24d1a08141c5c7b2a4a53bcb33a84561e8fc5c7b838a45ba8a91a2f96a52a1e087a1c6cf65bbbc9532829bfc1d4b50a9408eaa59ba3cb30b53982451b392d46f02ba54be379cc5ba4e2a0a18bc54952a4935282a4eab717c952d5670f03ab74a6f795814e1e8d96e47c5421e8d299ec16b0f3aacc3a839c6d2b4cca94551a5ab7421f174ac9523cef2781e5426f4c62a2228d11146adc9523d52a53b88bccc16a73879ec23aef4d4b53a92288b74a503751f338b90f09587bbe2206f32c5c5543c87a349548a1b1556a2c9883dbbd1616a4aacc16a5398bbc938480c66f569ff0d2cc0b5869526fa794c16a3937b2c254f21411e65737374b545a128f9982051e3da4654a545324c4aacc4988acac0f2939bc748b2a4a65992a14b1d454f647bbe1e08740bbc46ad52502633321cac772d52a23b2b528a68f0e614b1d77a1a59b2dee970a13d9154a96a4081431539a3479204b50733d92a65a5dde26b3141408b3dd0e2e77c550d04ce268f1752e950455de51468f2b53b882af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Offset 85 0x280c00081 0x10218140e1700 :=
  check 9 9 20 0x1174590225c4cd2e8f1bcaf4a967130579ee2e869660e71b2cdce5ac144a86ec6d334349f4583da54dd27cb51d54607730902952b4b54bbfc12eb34088a83d455468101ba419abfd460f71345a2a879ee913a8458f68ac5d6a71053c161e115829ed5e7f8a511d20e72ff2bc7301d48f337f82b9ee121096eabce7134551607333a8407b91ac612829ee972d40f6a145a2a7f96b174a80739192eb538d444152eb10ff9a894a5d6a0eadd48a2282a2a8b162951094a86e93c974566a7ba0a818681ad2eff2bcf7374cb4fa344682365b17038bfd0546b751529516084c3e569159996b70ea1172b2568d0878d9168782dc6d1e1ba8b1d54681528752469128c8186a5a09795c8c166773a92b5292e6ec4d1b27c146770929de1eb33a81272b7fa274152c742d67a13e75234ee2464b9667789c448e8b56e83395d670d7baa42356208a9ee52910b18aa5c732d61e0f70f15187962ad899961529504a9cd5a3aa448f2c48b030a448f22d5a5a9666e902589524101dd53113ac740ef1f4692aaf8d812b4b89a5c143353a96a4aa8c2b475234b56ea62529520619a9d4ad29414a8f35c75471b435fe08ba588728a9129c8f2848d2d5ba04fcd4e7172d56698a2a0b56ed4c5a92aa357c6c0af46cb66a4fc1cceaa30caaf2b50f454f60579fa2c434ea4095aa322aaf2d5ba0f68d2b4a0a229545421e6b4692ab54b967131155195e4b823cbe795ab2e122cd230b3296364bc74b5057488812552e0575a94ca55488d09f39acca58dc44475bb0d4244752e59b2c0ca53488ad5196a0b2ad1469504394d1ab54b80a34bc7502489943988ea8d02489d4a92d50d6e82ba1d661dc114d6a3194ad52c4deeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Offset 75 0x10020300020401 0x86850385c0000 :=
  check 8 7 16 0x4084f92a6b24d1b091bc254dea91c4ef0a577a9c1c60a01de030d9994e7b9351ab512a548950a58eaa4e53bcde1213ba9446ab44461a77b75053940a554994856e95a0299c50b0d469de93458e508d4589fc85dead53812a6999cd4ef2a444488c35353b95a8d294e54143bd1a528e272a9c615ac4c4f9de031aa4852692646a2cef5282b666958684750a52a2c4ce1af7424ef6e887c74ad40410fa0934938ea1a56a2c21f1d4292a6ec25ca26612945a233346c34a53956b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Offset 75 0x10020300020400 0x86850385c0001 :=
  check 9 8 22 0x12ab5050a94ad7292a8537406e94d0a818ba34710a104391475a09cea58e8204dea5234a1185ba11788cb4dd5aaa44352a10b0b7294a0be24d4ae54355253814a854096a8d2dc95394106b52f849c5c37926e52d54a86aa4cf0f21a0a0a154ae5434047d06671d728a55a93e48b76160ce12621721429034119446e820499d4a3414c63ae5529bc1428137b750d14a6ead552f704ce5a8d3963608eb948d268236631d5696b1b20a72a1a53843d1b1d2d52d47d0b3955b133d82155277b94139a098e3610a0859ed6d5341047aa6569aa430b9983baa4b711cef89c744cca98da1e7b815233a09de26021e2f1b29a154e2a48549853c6e0a5aa342347527837bbd0a215caad52840ca495823cb7a7a054172a1b1d44495824e3a3bd3d2b86a12f70214e22151a671bc8f272b720431b942851a40aa442c44b5027a34ce5b9525a81c51b513b91f0d99810aa53baa4236530d7ba0b131434cce253810e85538eb4320d1a28456c2c8572811d42a1e16530811ec8729a9c8ec4dde1428523d131dc7120c6154c6dba8b09c952e52b6360b7729528e9d424ddead20ab5216460eae5434085349ae2ead12ab522c48d0a4591b48d5a4abbc712dcf61237796e54a0a5ab9410a63269de215528289c98c3dc47a0682a9214b745c742163a116e52152377ab54a11d7796f092a4a501ef4140aa4ef8ea228282161a14133a05527795b1d21a7b8993e8b0a5444eab52c5baa3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Offset 85 0x200080c000c1 0x61a140e1700 :=
  check 7 7 14 0x45423e1e91284a306548942eb044d1e7523ea340b743acf23ac23e5f43da67580732fc2e2a758ca4557c5d0222a2f0918ac2c5729c1031789b741271757bad168d023502d33c880a34dd08e994a7269ba1d6a77288e9362a59a0516a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Offset 85 0x200080d00081 0x61a140e1740 :=
  check 9 8 19 0x10e85a440e7879ad0aa52bc14cbe21e853b8e2077429eca53763a026c2cee329155e53a34a30ea034a9d0b2790a81528126672cc3c889027b102a53ad1a227090a79fbadba8b0214a6eb408812c4ee9583594c123879ed0a7581ed02589155e7711e4ba9c2227b969d68b4682168f75a14214e21e6028d2220e285235d68b5ac34454ea12e814694a1398692e30a040c32b4bac4ee0b58797c49509234b139e56970469962eeb57a54236eb1ec974292a08dbae7a85256025283da1445b745d4345050985a2653a5c04d42a949322e1e329464b9ba22f0d4ae171d21aaf40842c3445e1a7508498c11eeb9ea146129c972095e5d0af212753191625c854094edd48827f354262e53a449325c1271d3ae2e4ba1a10e8153a128511796a5562e5042a9502589ca5a94e4a889a2c952449739e7e071205ba8514e212216737594e536ea448b2d48a829a050a5a91d45a949597817522e510209cd063a8142837a05165aa9458a561eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Offset 85 0x200080c00081 0x61a141e1740 :=
  check 9 10 21 0x75a2695b740ef3f2bd2a5a8146773d92e958694a2bc2ce4b1b25d156e8205ba4ac6cb373858a4420516a51d4852d411f1b45844d22dd2142154649cf62e3aa125ab941ba9325e5eb32549f4342bd2a42823d473f27caf2b8a3499ddd63ac2cd020eb92a8c913ab74e335091c24b587829d030f043a961e8b0813d9baaf8b93e7592b01dc9f3f3d9ba8aa2ca4a5c0a64f8b90d4b9ba8aabc3755e0d7172d63653b9c9f0a78da460a68b1dc116a7214779fa0c0ee4f2b829c5526af8b83895d3eeb9aa344a96a17d1a8e81bd42810b35894f40a45ba031a94b38e92a5a9340bf1727c9a8d02ccdf4f8b88f52a6a8fb751611b091096e96ab34341bb0922e5e4f8955a91ee54b812e95294b5a69745a8454be811260819c94c9352a2e2e8d87895294b50206368b7296a0a7c6e73013bc344351626b01204a13ba346506f23c93a0a2a11b509bd661438dd05ca8684963684c5d0d2cd224f820612e54b8295671b086954a68f27d16dd7581be9a5d080c34833bbad1521ab547407bb197e2a0f71524d165aa120eb898e6450e28b202b520cee32a355f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Offset 85 0x80c00081 0x261a140e1700 :=
  check 8 10 18 0x95012e659798dca4fab48d032c95ba075ab666953748d8684a5230d2bc97095b74de4f91e4350a037a45ba6523a8523d2e57c94ad72a12f70246972cdca858e90d03ab7486912b472abe2e12f1d10a8a895b948d255154bab4af84bbc51840c251a3288b06545a2e519de659d6a95288a9d411386a2aeb45bbd5a052c75ca56bbc08f037aa566ef26c754a1493ac54a556a1a6ea2cd301099997502529d5ca0417791e8129422d4aa96e8ef00e71190b75de87a1a8b3955aeb2be16b721628d4a6982ce272d43426b1396a1e8ba168d2956a046a5c8588c2480a944fe1253810ab184ab52e59c34010a7740c2ce71b8b88891a8521697039c44ea4b626a32be12dd0b31669523e5a0af89cb52e08da8c9790a15ba088cb6269734d1a52ad5dee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Offset 85 0x280c04003 0x218140e1780 :=
  check 9 9 20 0x5887b265370f2920973ca6d2a2141ee8a79264a59664b94f0f16248c5407b3cd1429cf651a14999096248844c84918a945de8b84f92f5b47ca337491050531244be6ec24e60b186cd666048cd4c651cce3e8d0753c8c21227b4a9096ea6d193bc0879ecaa89254b13993a4892e0a3214291aa77f815492ff4442561e0513a963357fa224f821c76ff4449f51a3426b1d7f89ec849187a3288a6c3d858a14738ea524893703da6c91a291a8528c9588a32ef7bc8c59809ac65232322ca3a5945de2cc3a92af709b59bd61e8b81de91484f644a324594c3763aa3090a266a4e9228c9317a858a352b397fa2212ab304895c37a9cb1234b328e46ef04dddf2388a1e1de3759bdd173740ef9198489245193183bcdf23539625182363a596e92aff42a128ac6c436463d912046a24b3a09841bac4914a891053d064248a2425512b3475157a846cde45848acc9c92a42c3c43eb31f3d94f3b0c28893a46915589221ec88a143da248d05392d0ab10a715e369128c8c2563e8e9ba59a2a0576e9127322ca31e49747e568dc25de1ec484ea07b9d93f4542c8d3308d27c95449670d02468edd2ce5691c24111429464627e3b088a14b2909224852a84c8cf627a7b042cf4b191a664599c7759c3deed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Offset 85 0x280c04009 0x218140e1782 :=
  check 8 8 17 0x91a8c6c8ebdc548f78c90f86bfc69c54f509f53906699ec1ee910136366b7a8eea90439946b48b4c718782a5231b06541a1a659a643bdc9377acc9720a4c4ca3b9527a90a8a82fbfcef1ec7f87bc663a0be73848869ef3b43c22a672297d226505f849de460f5418e2511ed4e4b9a6247150a78d8115463d184732fbfd053dc0ff42cfdee8a9ed968d1fe10d32a34ef919ea123419023bbfd09659a654882a050d194850ef9f905409ea42c6c425fe34deecb3d92e04fd0a558c88cbd49fa1499174591c5521230569c3c46e1a10642995194ee1eef59a740ae91398e209969c150a04150917c8ce65f468f610e4bcfc20a849ccbe4ba3439839c25668a8f609eb37bb4c42636488871eda6919261ef230834890b1b5992eef328286ff39c8c48e3ed32a421ef747c99699067b1a6973b8469ec2cacd1525dea95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Offset 85 0x280c04001 0x218140e178a :=
  check 9 10 16 0x46deab303d6871b3da46711053d485419268d029c2491226467a84aa049119c7159a6c09191a6cf65047b59840a34244819cacc857ab4c245a634d120f6914849f235ba599231232790ad30f569a464a90a890102852ad4e32918489eda6b387a12f721210d90a15058c8465224090a832251a10e8925c09e833890a8d032ce4867b94e299ed362321ed36530a7a19368ca0c243313749527a8c3d5124087ad0ce2414f54692a0dd99cad373904dc84812092a38840c15ba858d8849ec3881c6626ea0c38a8d23278204aa411c50b190dd1ee46112871c4811dc851d50649a6c1acf74182f9c481519261368142a3596ff0e2409222551207b53c8cd35981228d9db4c11a912147604c9dcf68e8ec9790c8d1b86840c76120f7210e24092290822519a58ca83519322051a8e88142c6c20c77224be4a90a0898ecb519234853d926cb7fbbc4a8484ea4e9c4854748d44833a6c2063a8c8d6852429d24c955992e4842365137471919a6854549502ceab1b88911429ba4ec7412388c6d064aa35de1dc10a772c93251c74412448e80ef1bd061f2542a6c4a9ea69846b4e1a11b29cdc476468523446a56228904aa46362451a8e93edd0494ea4ac8dde2a69192b41043a4ca64c8ce0ce814e822536499451942c761eb37b89f89ecd4a38ed041ad07193d4712552d018d46891dcaa11b19429364e92add23a0f78c9540dd2ec7682892451a4d8a31329b051d063a86922891c4ea1bb190869464240c7423add7ba7c8d4288d4ac8dfea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Offset 85 0x40080c14001 0x21a140e1780 :=
  check 7 8 12 0x42c8c419520ca990858b88553c8cf684a7458853c653a026c9f23a8a74f70522421e7b02365a4544aa49d24e2e2754ef5042a7ce2073849d536053a063a85244734691b11b91a9d0903d93ce2994e823b1b37a040652f9160246846cbe652163a4fa6552dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Offset 85 0x10040080c04001 0x21a140f1780 :=
  check 8 8 19 0x8ba847711f4ca2e1de73539ca7ba32ad11626a734693a0a758cb5ca09990ab49d11a07782a34a94d4ef4cc7c5692a46a9ce59197c11a955491122e0309a5464c94e39cd4c6099a8cf72848b354680858d98eb7414b52377c755a48c2b65aef2742863a888a1445328d72a240a796a54e526562242ef11ae5415192a4b14e80a3a0cfe3b3521a43a344b5162554e72bbd5a97111568890ea02fc466a67399227290a4bab51a3881431d46a03352555210aa12549d11d8daa40cea92b66b3337848ab4338022d04c333339cd5a8d1c49d4641131d4349599aa62e232832248e91d23a774692a4ea0244a848e88fc75de13530c74913dd1a8cab51601848a48ab4c73511d8da5a869264ebbc07372c455a4292a8293a86a340774ad06028eaa532dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Offset 85 0x40080c04001 0x10021a140f1780 :=
  check 9 9 20 0x8d252049cd612734682d2455277ac40ea9b8e9de2451a548910a790bbca94c80cea93bd194197c8525d629d252212a1009158a66a25f96c7d1925c8ca9c93469360245071729d1a84a33514ec14488937793609b3a93a77c74136752547a77a65051333dd3204999e1f4384a0a8d50819cbe7328c49a0c951ec97132ef58b940994fa6ce648884cad2a7780679fa65371d4150a1333949b21cc253c7413351a0c252946848c3485405054253a0858eccc142f730a3408d99994be2153611b0d4aa6552dd1de155124d8f204867e534da9c633bd0a1094492f1d042b763a4aa6cef3a8750e52f9ba891ca9118477284484ea72a5c0a7879ec91434a139a6c4854e8f92a72bbd321ef1958848c3458c251d3dc214739a817d233343e1a8c81352f9bb5b179ee8f9ce12610ea0ea44a1230cd4a1b9484b7426a6184a54ef399ee9929d1aad028d1a458b9165384ed2dca13951a35195693909b53a6685274990a74692b050854ccf79a93677b94a991828e3aef0873d50653a347114e26dca91a0a8c853c8c4db94f59c840a6c8d11ab12650a77a7410aa79890972842a9cf7466467a80d73546d24953bd46ad3d81554642cd429d0a51bbc43ca9484a38ea32f5056c864614e9b3bc28d1a4d9de96a863a88b95121c44e4778e9228d4049b3bc26e0a0c6132634d9124194f4313653bbe3a8542407b1ac6730a8d1a349228880c2efa091422a84474b272c451942932ad084a3499a082154e1428541946674060a77a742f8050a8cc33346cd4851bc41a663a8caa5bb1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Offset 85 0x80c04001 0x61a140e1780 :=
  check 8 10 16 0xaf19a3c56124593253a351d11972acc72a2a0854c9167746b742641ea565a053a165eb30772665a9569a3208fcb62e849a665c8ca714e974695eb123e142849ddba5892e5392208540922dd0245ca47978e284acc29dca978c853cfc46d96dd2024bdca58a5c1ca852448122e5eb369a74073869962e3ba12538247094c94eb1244f53d87aa9c954b88d1662cc4ba9d09919269d2653645ca70ee102774a9367b023a6f409363b8f6724c80d26f409ac8b26471029a047137916a742acc2341de469521c9129cbe1dc3ba546b3d886a444ca540694765e851ecde3ba756649ac5a70f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Offset 85 0x80c10041 0x218140e5780 :=
  check 9 7 22 0xb333bd6167f9dea513211546a3b0b7280ce8d88c051d3bcff2654aa900779c8f4a65b91a26010527a04d7238b94c04f35c5d02a726cef2454a0414ce7729c7a81599324492609e810a97aa24103414c899728711322644247e77858d653a047b82acce69d08a9dc3954a7aaa51a2228d02aaa6227a93282a247b39ad40c32d3756a2d5da1669d2d60a08d72ad4468052a267a3b93e2e8114ae512f398f63bacd3a08f3db956b058782029d2962e8111e50839a75ba16a8f52a468ab942454a769ba3d50522403ba060a7ac3ce6993b53ab31ca11f336e96a5991208d4c96b31244e5205eaa985b4c2028d266261ed3a87803cc169b0b4e84cc150152c5d02294284a53da2b053d41a69d2d4f61a7174ccb52654b0b72844a74396164461e4ea9437932f53755202d51b0f45e03112750d4ac4481e4ee4ea256a50952729023d8a53b4294b2b541c2ddeaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Offset 85 0x80c10009 0x218140e57c0 :=
  check 9 9 19 0x41ad62a3dabc2642765eb32d61a01de4a732d65f0d077398c2b323c24e4a8683b841a64919296a65254de0993bcd44dad48d2551ea96ebdc4363291845cf69508ac5d1a4eaa4a48994e9224aace1e07395a5443c264ba40a74933b90eb37b89aaa4811529d2d49557bd40d38693f232f92a10b42a0408d9199c6f42c9d5a90a9508ec3e1a143879dc9f092c2cee9544e2ed308d204b5a6abcf65182be1a8bc6ca36e827e1b0b09985c3cd30204ef2f8d8092914cf093b9330b04cc8ceed38793e9d59c1409387c5c44e5a11a47cb54687ad49d5493e011a5f41c5deaa92541029d2f96a0937a96a675492b0f0236f546aa49f2f9dea3919ee10d276468104199d6a4890a85a5409146c3626f73d89d08388a5411eb58ca2e4caa407754994759684caa56aa30519dc4184da0d2a51ad61a21a9908386ad4955490253bddbaff0f79f91e7f95e4e838a748d214ff48cf6216611cc5d07babcff20a748d6e89d0ff8db747b2141197ba748d3d8699ee3fcf7519941a67322a75bb0d4088f106af34c0cf131ce5606f3bd25a67b1318b9361230d69869985ee4e9fe828f757b752a22a852741ed3aaf1baff4f824cee9d23485048c8e1b1520409128c6e463d88aa14b517e12d3069a362a274b510b4a895489431541885a34f640abc4650669bddde3dc34dde4fa5404092b17a79bc9f8581949a9504c69f1726a7c1ae3627e12ef69885bbdee89a1417cce09f429dc7b3dda639a7566ed (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Offset 85 0x280c10001 0x218140e57c8 :=
  check 9 10 21 0x1378ac2dde4fa3495132495053d489c5d022172120440a5d0d3752a164811e4974f834e1a7b2249525c039c6e6e83448f64bc2dde9d04652282ce5218583bc2c20b394547734e17174a84de2a6346c42d0651bdddea50465030b698ef7ba0a3bc21c4566e73464a537c2c9f0874f9ded31def750869c5c17c9f8da670b44c44d0b27bdc69844e7e4f7b9eaa54892e02947e3dbde3269cfc10b1b69a7c13f1b6992e859eeef4eacc10a4cb75ee09d69c4cf67f8714686ebfcd325c215ba8a92e8f0994babe161129b10b91a5cf723c0e69b4494a4b91e46abc0754da248584a1a4351a4e94ad302fa65124d885d4dee046c6dfe890f746a3d460ae8f234f71bda611a8323d5e63099015e631ba98215a68d95e2e893dd1584a1a4b94a919fe11b4115ea54549748e167777844deed33fcef42c85c549703d8e4f24cc447f91a77a2e8aa223bc699bb21117439df1585839a6443616dd2a9844850e399de28dfe1131342c87445ee34c1fe453b91e3db748911e992a84b9cc870f731a6ca307b1cc9e991744584843676f722a4ba3c22532ff7a9c52a01de263f7b92e69cfc0734a9320e2874bd3c21c734a8215eb31445214cb4e166f04495ea6133096992e7b81326f39c6c9785bbd66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Offset 85 0x80c10001 0x21a140e57c8 :=
  check 9 11 21 0x4f903171069512add0a12e834e17171a6994084761ee501328139b4c8387c5d12085a061e994249527d2e1ddba9d087a647a1425d2352a0a18ec2c08da5c4e7234e1f1712e9972a9400e526d3ca6dd859bc2168197a74a527e36044a9c963ba742854a02697d027308502ac5ca61fa4a7325c991c502809dce54ec2e1e43c11d87a646737a1409f3bc2e3672853017e171740a027707135902a787a75a6b312e0d335c8e1e8da1612e8d00e6af44c3c974351a9ac44868f51ea971ed1a4e825b2b2361f434d49b889c52a14a4b823cbad304aa6cc28d87c450b0974c8f221e754491a15f3943c9752c05ca0990f88693b136992f2f03ba6497254894ad0d388274a520a241ccde42a649569c3d66b504d5bb137b94609905930a352396a8dde0a344a34dd222235126e94677a0c468776e8f6086837b86951a652a02171327bddba2f946992241bc26af728e83016ea941014197c8f1dcf7969ea52a3552ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Offset 85 0x1000080c00041 0x218140f5780 :=
  check 9 9 19 0x454242ed44a741a48ba02af448485da80a0a3ad3d1e8fad4095c3e0a9d202a18ba04899ba0e3210425331737b756a86887bb44ae1f053d53a43c0893b9e49927889528ea8aad51e23c0e7139089bc5e1e22b0d47bb4f556a2c11540934dd4592208d4c8c2eb2944cb756a2740f53d914995793a8d374a5508265173714248932f556b945a9357aa2a6e8dd14a0ae8b08b37a963f214540e73795837c44e27aa430f115398d64e8eeaf7682350eb53944696a38bd46ea2a05d438aa710388ee5590a1e7a89a8a87746a24995a8899ba8908b449bd4aed4786ec0421e753d62a4e88ad14f54492247bb48150aa41baa91e53213c76aa47952844bb4f53953a08aa054a72c14ad0396534575a2a84bd65e23aa908708cc74de8b3d49924552ed1da05926c741449126bb516088934ea48bb5523ca940de614c8ed1ca7a9cc89488f2ad14a829da488f610595a241a5ea90a0a809ca8b2781de02994744e6568b9ca80c149ba2eed398a5081a4bd525404e554a761eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Offset 85 0x80c00041 0x10218140f5780 :=
  check 8 9 17 0x23552868f6b505ac7c8f45a2a59bb44fd160e28b1ac7b1dd171bc9959822e2280c356a52c1411b315a853ad448acc22a5294f212451607147815e427144ced5201ed224d9da3a50d6c6b29d66f57680a797904af4ad0208b4090457234ed29e1a89041408ee2470127922037c8e3a97a05012447b39acc1e41d51695a2523869cab502872f9da049149523094a049ee5538810ed88a2c992743da456647a960b0f1ca07559cbd0f22e87b955a23429dca11b3154ad6025290d08137acca739445d163b9ca1231714f0f15d667309d4088a9e49d2454e2042062a8b274915991ea521e4342362ea71dc8f4592f0a53ca9c7772ad60aeb052e428b5a89159942044aa48b46932b580813d1653889c05115aa241ac8b87889048bb48b9c8a1d2477434e70f4eace0ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Offset 85 0xc0c00001 0x218140f57c0 :=
  check 9 9 21 0xe30f95c44132953b8c203dd34e31f23d132bd1244d4a2548ba7d6721090a1d528692a08ba1e63494f89557a1e58c549a83c97c7b22a8f43c14677278be4351e89458265134d216089a69ce2e869c4854548aac52a0e6a72c41c6971542c4d4ea7b4f842ce29f053cb4e70f44d670903b4e2872149558a42054d663711023caa5190a2289a2e8abb51211390bb56616295044ce28bcc5da0ee8d2149558a231525a046caf318acd51a869325348514628f131532bc6d1728caf2892a4ccc4538774c8775191f2104862f652566271445da890090c3ce74353a24957695a4cace12ef2b222eef2551254843cbb2d4c844cd444e5a46912a93bd254362301022271404ae899f844e2280a240af2d3b5130d458235632b04dc06927b0469c49957a252a12a4797c7912aaf1a50b0854d92a579328b9ed3e2563144d0d013b0f3492d113b509a89c443e5a92c056705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Offset 85 0x680c00001 0x218540f57c0 :=
  check 8 11 18 0x2ce8b114491b4793a5712390842acd238da7c4d92ab123422c2824515c8d3b8de45a245f2cc9e0ae992347928214e59234632cc95a3a221324acc5214462e8939844d041364529c8f435125994426c8a4f92a869c48d4450a588a3a2e11e51a251729d1a053d251a5112db2c5ce33110a2bd2a3b93651ac5118ac24029c8289a094c2351252a3cb127886c45194844390d4a9364c91edd10eb330a462631901371f44e82892cca244ce30948ca52c51142825a8988d640ae46c45211c512163136e9135995423e4211e5788a2646a9552f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Offset 85 0x280c00001 0x21c540f57c0 :=
  check 9 9 18 0x58c5c10b5f8f91e8b2822627b23ce2086c7cee5f58a54b30e20b13d9dd15264892bd2a868889ed67050e2589114581632395a1a554a94a1331159822e9944a2d2307b0772fac499919129507122acc86a2e0e24559a16125487111b1eea6548144a94494e8b52820d05668a81ece6952cc99454570892baa647217ac3c4e81326f28c850d4580ea8b8f9dc44521528e26f5495e0f321052cae428b10e9f24210e4d154f544d152228d448077869551321455196e822a5126c44899bb2152aa51e22b130993982151e5145d12485ba8aa2c0c27b374e69f568264f64f047e6add2664210f152248d2666261061909324481de1e6e89e631748d27c7b398989848d439c41154c62e773da5627dba57a1ab14a92122a9099c0f6895284c50a4d1c47b375320aa611c52b4f1098ba4209a77029935094588b4a99e567ac3c438444e24d4293a04a9c6a2734ca7d670b166868469ec890f5449ba19d4a3748986a2c10f139891258a544adba9f03d935122e8b222688cfd0b43c9b38acc1627722e1a4356622c7b4fd2c9e2248f121435ba951234da7c4a826cf69921c95878992553eb330844e233f11f88a2cb1084b76569513609b959c5ba58a229f294868466172b48d0d87843c2d094fa22b34280e2774592a469ea51848616a090a2691a513d51e891334781de17214a806b478ee512ac85194493242b7421c7e42c42cab214b523435113d61eb32329082166b47c84478df114491a4da9552f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Offset 85 0x80c00001 0x21a540f57c0 :=
  check 9 9 18 0x3b9a61a84a56f70067589dd2f91d252a4591e01563eb12652a77464f606f8fc8c0d241869328b0af46a024ea1a9504ca350d4246f2be222360253b95121327b46c265124ea332f5994a01c4ab493ba544a891c05ca8ba128909d06f4e92a42a7e3684a5eb3295158581c51a37a248f2c4139379c51144a2a52a2c468869a5093882525f95c8c7b4356280a541366911134a2495a96ba12a7b05f88a028929ce6e512d7293292a2a4281bd124c92a428ee6942434c450b38821a4e916464180ace1e0e2a742c13a713ba545785f9181c51247d4e1e11a718b88f85885a3c9d29c8d459620b137abd2b0d14e468ee4a858a14992548d8d88d8580eb4fad8399bd114dd4c05b4da14af2311b37a4658c2e1a0e2958ba7c26d1a4c82354e53022e864d9693f86a2477466220e68913a991e48d808a723691a547558b9421a792154e3b93621e5344844cb53243c2264196a64591e60227409e6f449324a9a47542446d3e87c045d09f869331138acdd705 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Clash (0x101800002000000000000000000000, 0x43028140000000000000000000000000) :=
  (branch 95 (branch 117 (branch 103 block0 block1) (branch 133 (branch 93 block2 (branch 87 block3 (branch 123 block4 (branch 69 block5 block6)))) (branch 123 (branch 97 block7 block8) (branch 127 (branch 93 block9 (branch 97 block10 (branch 141 block11 block12))) block13)))) (branch 94 (branch 123 (branch 118 (branch 133 block14 block15) (branch 127 (branch 110 block16 block17) (branch 133 (branch 90 block18 block19) (branch 136 (branch 117 block20 (branch 97 block21 block22)) block23)))) (branch 127 (branch 75 (branch 97 block24 (branch 93 block25 block26)) (branch 93 block27 (branch 99 block28 (branch 69 (branch 82 block29 block30) block31)))) (branch 130 (branch 117 (branch 91 block32 (branch 77 block33 block34)) (branch 135 block35 (branch 115 block36 block37))) (branch 128 (branch 115 block38 (branch 133 (branch 110 block39 (branch 114 block40 block41)) (branch 139 block42 block43))) (branch 119 (branch 133 (branch 132 block44 block45) (branch 132 block46 block47)) (branch 118 (branch 133 (branch 135 block48 block49) block50) (branch 133 block51 block52))))))) (branch 93 (branch 119 (branch 127 block53 (branch 133 (branch 118 block54 block55) (branch 103 block56 block57))) (branch 84 block58 (branch 99 block59 (branch 114 block60 (branch 74 block61 block62))))) (branch 97 (branch 123 (branch 90 block63 (branch 82 block64 block65)) (branch 127 (branch 99 block66 (branch 81 block67 (branch 75 block68 block69))) (branch 115 block70 (branch 133 (branch 105 block71 block72) block73)))) (branch 103 (branch 92 (branch 86 block74 (branch 82 block75 block76)) (branch 88 (branch 122 block77 (branch 130 block78 (branch 123 block79 block80))) (branch 91 block81 (branch 89 (branch 123 block82 block83) block84)))) (branch 92 (branch 118 (branch 133 block85 block86) (branch 127 (branch 75 block87 block88) (branch 130 (branch 91 block89 (branch 105 block90 block91)) block92))) (branch 99 (branch 118 (branch 86 block93 (branch 88 block94 block95)) (branch 127 (branch 101 block96 (branch 137 block97 block98)) block99)) (branch 101 (branch 91 block100 (branch 88 block101 (branch 118 block102 block103))) (branch 91 (branch 133 block104 block105) (branch 115 block106 (branch 118 (branch 119 block107 block108) block109)))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = true) (h121 : c 121 = false) (h85 : c 85 = true)
    (h126 : c 126 = false) (h116 : c 116 = true) : Goal 191 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 191, (0x101800002000000000000000000000 : Nat).testBit i.val = true →
        i.val = 85 ∨ i.val = 107 ∨ i.val = 108 ∨ i.val = 116 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h85
    · exact h107
    · exact h108
    · exact h116
  · intro x hx h
    have bits : ∀ i : Fin 191, (0x43028140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 ∨ i.val = 121 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h111
    · exact h113
    · exact h120
    · exact h121
    · exact h126

end OMA.APpair48b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair48b

def c (i : ℕ) : Bool := (0x8002c00201002100185800403400b00800428002051000 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = true ∧ c 121 = false ∧
    c 85 = true ∧ c 126 = false ∧ c 116 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 190 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 190 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 190) (d : Fin 95),
      0 < d.val → a.val + 2*d.val < 190 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 190) (d : Fin 14),
      0 < d.val → a.val + 14*d.val < 190 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair48b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H3_R9_H4_R9.H2 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair48a.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h97 h123 h122
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 h116 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair48b.forced c h102 h113 h104 h111 h107 h120 h108 h121 h85 h126 h116
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
