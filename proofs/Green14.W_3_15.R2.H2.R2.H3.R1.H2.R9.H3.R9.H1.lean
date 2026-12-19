import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9

/-! # Sharp prefix lengths for both clauses

The first assignment forces a red triple or a blue progression of length
fifteen in 199 positions. The second does so in 201. Each witness
below avoids both patterns on one fewer position. The two search trees
share the propagation argument. Each has its own certificate and bound.

Credit goes to @jmillertasirio for the searches, prefix results, witnesses
and packed certificates. The decoder adapts my work in PR #324363.
The bit-parallel propagation and splitting proofs are adapted from
@elisemory's related proof (PR #230059).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3eeae9a7a4eb5f07e19c20f89a7eb32b0c3d8257/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2.lean

namespace OMA.Sharedpair39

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

end OMA.Sharedpair39

open OMA.Sharedpair39

namespace OMA.APpair39a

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

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 199 c → Valid 199 c 0 s → False

def verify (g rounds height code : Nat) (s : State) : Bool :=
  let z := unpack height code s
  let M := tiles g (low 199)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => closed g z.size M (advance M rounds (Nat.land z.red M, Nat.land z.blue M))

lemma checkBlock (g rounds height code : Nat) {s : State}
    (h : verify g rounds height code s = true) : Impossible s := by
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

lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

set_option maxHeartbeats 0 in
private theorem block0 : Impossible (0x8004831000800000000000000000000, 0x55169140000000000000000000000000) :=
  checkBlock 9 7 17 0xa322a939a91b06d58a4d278298ca916623b05024cda812660abd094c15020db054c922b38c88154cbc8e80e68ace4d3435e88f99443cc71b10fa1cad66868b141426e98c14da2042066e6351c0c1cea6bd03f9d66e1ec0f66d23c15320b118d0ea348ace320ca8f0fe8790d4c87358a5552ff1032f4b38f87f0973faccbd40c23e9525e4e28495274b13fc860a12f4a97b271294a9667f9fc163293faa62a04bc7cff2b095328275023fcd43fc541fd629595aa61a13a58d140b136cad2f2fc141bd124396218c4c4db0540923030319b4974c8b110e3f9947548acc4983aa5d020da6f3fc3d9fd1208939995054caf40814c92e499aaa632f309aa74aa26491328276428c9b4514be7f82882a64911053aa048abfe0624e8a98c3f8de7f9cc9308ad0cc679926568454de6310579cbd0f24e5624c1bce647d0d2f7dc840f6f31cccb0d22a18d42265ff034a88f0ca0de6d3f8731326f25d031943c3fe5610f9598d0324e1295086c84f20e7293ccff1554850e567312e21a4b3f8e6f304b9fd2f7987f3991e819ec40840c15153f83fc14e63fc7f43d3216c1ce52ff3ed0f4a87f0ff8ad0c734798c25cbe25e1e1cd1e935e81d4e66312f23286bfce69921a07346cc67f3fc3f9fe7b9ba549304caa4c63d9270f0408814997c7397a1e3fa5d670b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Impossible (0x8004811020800000000000000000000, 0x55169160000000000000000000000000) :=
  checkBlock 9 8 16 0x17a32b8424d030d26f05094c7c48abcbd82881102875488131c13f094aaf4af70905119829ee372f03faf5033585ecbcef8d8a90952db1d261cc4be0a8aa0612abd3987f409ac1ccc6409051025e9acff2b4f8930af3a8da990e6a10af988ef0e636abc94af60a650a10bd39a56020daaf2723bd2ac72045e942738283aa847097a3fa562b3d21e5784153e733f83fc7c3aa12af70cac40c935891f27cef0c677af44150328cca0c665638e6af4cc64f72320612351c0ca13d84a89f1ed425e8509ee0b431221d6064c882a657b1928a1331f2f6122660ae1142a99591f2570510ea940421e0621d7b198dbfc102634b90e08149cbc82894c8e571f22a8690d17b1995bfcd616291095229627f08358aa43f897579274657a244a134962630698183f9a542878d88c9c32f47c4647fb860650a8c237234cabc2f52a589027f3dbcc1853214339cdd274f9e603594cda4a8754ba0412a7b0ea8c99ca997b1c9f4989318e750ea075909ce5263a540ba733d8fe07f31b1cff3ac541294fcbce68dc154221e5307f799331198dc3c0aa531d9fcc649897a1f2b1fd1990a5c075319fc934ba849f1450f60e6633ec6494c24ca1df090da7323a0e72f84a060a990ef399fe0ce425de732067a869150ff319e69703fa7e464b8a125cfa739592912794c14e1094924e64a4ff0932a557b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Impossible (0x8004811000800000000000000000000, 0x55169160020000000000000000000000) :=
  checkBlock 9 10 18 0xaf2849cb1c1b5429f22a27d520274b67b4fc16061ed5e65085c35023542430b435239da07057798e0f64ec0ca13553e890978583ec663e2640fa99378997f95e6d8181bcdb2704f62a41988faa14a8309947308133c84184ca399fc2a88aa050d33885924e6384fe950329f6320faaf318fe991278092b86a32055379247f3988aa547f4151940a5d7a0c66906d3d84d6326d8588282aa06331b8f8588f71b57c0c274a1132659a81be169d8a90d195aaa941bcc638c73d88698f0508131cd6a913e4ac1126f95c74112af95c558ee19d82a53e8103ac7c7e4fb1e46354454f32b102ad054c3d2a48c23e46ad8483991e950ad39a7e0ae17d815335819b4bd254054c650d369232b3781b57a54cad5e7312e0f64bcae3e2564725cbe8112a08195c3552d57981b6332f04a933295e9521d43193d0eb4f4bcfb90a54a937817d2a509ec914f9cc122991b4be17a978793e8112f398549bcc612a6d0a9569cd3e8f12b908484de479cd2a12b869b552d52320fb0d41482c64c21192a99e2a1e5520794a921454eb3d13b9ba251911930a2a54cbcde19c1d4a633b542562a6f8790f0da3ec643aa2a399aa894784ee1b35143050795486d44af4819033c8e6954fb1e169312f4a846532af638a9438a9152c77f83fa8439856a048f54a1a937d89307b0f60e73582cad4270a540fe97958ad1aa1b61b2b4991550aa4af79831d5e930c73d84cc6c232708fcf6c75790f23080c6c414f646c7b408bf19162a98f8419ed5ef3087a081d6466d4760a23b0523a99244c60f70508182c64254f715708476371554bfe06a3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Impossible (0x28004811000080000000000000000000, 0x55169140000800000000000000000000) :=
  checkBlock 9 8 16 0x18ebd18e2161217a892845e98e0b2317b13050aa60282877a557a730c7818475aa771aa42a84fe1ab2f22a849c28518f034e854994415de548fe7710d354e248dde54c0d620ef38513212a411a54ca4fe589cc2032744889469530d0a99d88aa264682b1d5e8306ac25524542762b0b40c0d66d4082acac82b853a47ab41078aca4ae454234712f8f28547af4b610d6aa2a5eaa4b11033880be8d389dd7a951aa12a82cbd7aa1041dc31d4165620b23818a1c1446c248eb857a2171541542ad39850ab441542731420a7296a93a56aa4853f91524211a3339ab50d20d5e9310a4990327a9d1fc9311d8492931e2b07418d5508254e69310b0309496d268193b63c544e5293698e1cdde01ed029d226430304ecacb69370c155a4743f88377a170d0d5918939d9270ad90a4e531558886a4c7091540cf6650993db1c4a4e6a1094a24938a8852260aad57b6c0d5449561a8a90d13a4ac54fe1b5527086aa04329026a91eb10449ee0a40a7444893c860ae103c9956247aa67620ae120e41c773852a1b705569cc0bedb4152a2b4fe0e625343919ab2b36d1b150811cd5a3c86d6aaa52608d8480aa893188354ce62b2324e22a8d6384e513276ac742450d122474aad50914495ab10f6418ee9d938511124dc226bb3b4ec851d70c16062348aa0a0a1ce653150f61ece23fc14ca2358e89070a34e61272b22445512db9488d63ab55ea3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Impossible (0x28004811000000000000000000000000, 0x55169140000880000000000000000000) :=
  checkBlock 9 9 17 0x86ac44352a050e430531a257a14390a1a6354c2c224e642c3ba55622424a62a6554b6c19d1e0bf0b06d82a24e60898ac2c256170d0e642c1fd2b298ab6d621bc46a16bd0e613b0f8ab6c7f5684760e87c242b61620f296d841e771d86a544784ec850d8583fa748f6dc555293216216731238aab49d2125e90a1239d9a4bd8aaa5b6c704e8274892acee1a4a5c2779788909d7084ae3a7f2362a8688d0154ee7f23d43233850d39a5470c0c41d1e2048f56894cbc2725f266530d03998e0e3ba3d2a0fea11dc2c8f2956aaa5261130d15aa938448449c56520d550c9ce182854c0470838a84932a6526ac2413246cee4f0d9797c8e8204c31d70a2a1029354c3c2548ea34be162cb23a1ce2a6aa4d524887523a548e69370a3c23a958a915939c228e5f12b8e91a234e61072fca552954991d0369d6528e91d2823dca52b0923a24e733d8254e7236ac154224e6545424e9584a2b4110f49e2a86ac493c148d12794a0a47a1f1d659fdb6a30225470d0990a39395b1b368eb11e0ca47ce485759b5de1de655e88aa444c91e7f28c419468d091265d6ef63c8cf6434253155691ea908d2b817ce28915246ab4e13984165e8547af526056a3d2651c3c4a61e2349daa63b010e14c92208fa6c8c0daef4cca4ea2349188d1d4e64cd268f42c240a393cbe8b0d07b11a739b89ba347f2a51e2341fd22890fe469528f638a911ac708d63af63a03fa3d6256a8ca908fa1a4e5315143449421227b24c91a3c1ed4648c9ce214227aa1224f64c857a1c8c2665286c9cfe484194f615d1f23123479124c9cdde093569cc112931d6422141d55a7b266468f70c15b6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Impossible (0x408004811000010000000000000000000, 0x75169140000800000000000000000000) :=
  checkBlock 9 8 18 0x871cc6d49836a4c39a5c3fc8f2f8e67f658c70773f9cd3ebd0f38f92617c79afe0624d8e1127b6d823a6d97c913bcec1099b97d2a8c9fe224355023a92d7f030db93a84879fecb3187f9cd274744989379a370d039a4d2a25d965081cd43093d893c7c3aa85aadb27cfe0954993edb13a246957f906224954fc0dc2a306b0bd44a4c9f8187b03da84c7030f6bd7986a9fc23c7f9183f9b526c72f41124124646ef75873065709ec399260e1a18e71b04e68f1984c8cf61df236aa3c9f1093d8d51cdde448399ecd52128507331e126d3fa85b603f9cc8f3db6d0d65abc4b8329cc7fa14970851ce46819b43da8c0f72f5e97e7f95e214c6918c842a5e1608525e3291778910ff818e66d255c20bd3385e9cdd63c946651b495046cff9cc0cdae1216ba4f427e5f0b1378c8eb94bbc3687b5792a81b8612216eb31c32cae147191b70f3d8bf25e17310ca36c8d98e32910989b4f62630b3fe063b8466363292f639ed5ee12069498e77881997197f8cb0ef949edb61cc87b2cc740e17093a842cdb0d0754882fc3c912fe1612b85c3cbf318911b5c2811c217e57b84f67588585b1d26b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Impossible (0x1008004811000010000000000000000000, 0x475169140000800000000000000000000) :=
  checkBlock 8 7 15 0x1c2b3040c2d66cb0ff0e70b2166159af41193dc8d1a246b370abc4bc1fe3e8318ea16da06207230ef39870cbc8cc8d1e08f98a34e163b6d5e12e9336c858509b4e6329032924685b1d667509f5497e32c36cfa508db3f9cd5e13f3d10b3fcea730ee08edb42e7a035c3e165fcf52625c9321c197198798c6dbbcc21b70b3aa05668519618f0b498234d6732153e1b693049c3d1ecb5497e143399fc285b665c9ce107f9d51a1d5c3031017f8868da7f49aa5464041df0b2a67a80a143bc9f85af4cb1fe0733dc2d42659d4bf0ea1ecda429529359a541b71f7590308ea3cda4ea4d8e0469ed8eeb094c9cfe4680caa91d663234351edb5789d11b031dc548a94988fa0323476069512b1ee467fafd46d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Impossible (0x108004811000010000000000000000000, 0x1475169140000800000000000000000000) :=
  checkBlock 8 8 15 0x10adb32c253353a8c742acca3036e1f4594839a06752f441ce6819f531918207236aa8cb33accb8e82cd5ea33ac8191d75a7c2bd7a46d666abce4e079accdb3a97b355143d9d66d82bcea5731d667d0579667331d0b1d8c98c0fa952157a0449ed8f2321af327ccb2622153e0e6751f4856ab6d5e24f0d09f4a88f86191d74976ab6d467f0da11f4fbac2bce6b313a28d665ebcc15f199b93adb9a8508ef314a90a2060ef1f46db6af02fcda4acd63e86a8daa06aa8d3e2bdb65997b3502bd7f359ba367f836b6dab3106ac7e6a7d17a0b342c0cbd8d9ff1da8865abc51a7c1b5964a88f11b6a90a7f08f1ccca8957b6c19673142612548a42ace8a8d0579968f368579966d468cb3e898bac2357e57bcccb0cb418af3eb6cca18e2ccfa6dd343fd664998e75c750a1e6bf0eb3ba8cb30ae07763bac6b2ce3a6da4d2aa9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Impossible (0x8004811000010000000000000000000, 0x1575169140000800000000000000000000) :=
  checkBlock 9 9 17 0x47c2d2aa911231c4fc0c17cbf89a4d2aa307d8182fd8e934aacc13acb4751e3e80ee5f5f881a7c81b85126d13e6390370a75460399dccb3584097d266d08d3b9f5661297facc87843b6c7f90b4a6867598566cb0f389abc36d5e09e6d1cd66bd0a38382a506a30f330ace060db3bacca36584f83e9b5031cd666b5e840cf723206db063b84f636d1e611d66590f6d9468957cd4ca2fc46d7ef33fce110341846994819ce6adb0933ce064d447a5c0f6651ce6b036dabc09335c2e7a8190b226af15ecb24c385266586385a043ac4bb2d0385d766a7faccea0db4f9961e67d5faa417af33d8384f68932cca0bd79a066d9b4e6126eb21edb63abc2bc7d3fc87246a28785f39843995020ce471d6858f6c73081850f1d244bf01ed5e5fc74b23eb1d2624448a051b3fceab342c640931856644c64da3e8db4e88e9b48923412689579f67207d979fe98a345e95e65c6427d7b0b05e985660a95fa8c1527730a52b302ccc28d5f952af7992914559984af08d3ea249d6dcd4ca126216933cccb5493f31027db67f5183faa5965997a0daa30cb42c7a474daa949ca407349a07351b67f23546894a90b03b9ede61b40d677949f5b6af27c1b6521b51223a899391d1273ba54fe40caf46881a0c7754a8dab0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Impossible (0x1008004811020002000000000000000000, 0x75169140000810000000000000000000) :=
  checkBlock 7 7 14 0x22a8d2542b52aa90569fc61a19528aa84456330d1034f91f042b6cb64ba7cbe10ea9878ea19618db69712ee12a4ee25e5f43c4a4cf0b22a4547542a067117a8d06d818c2e108742aa41d62a5490b4a996439fd5a252a192f2b21f232070b5fa0415e759181d55e1d5153f90f4308d57b841c28d8aaa6562a5d60c254cbd0f2fe16c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Impossible (0x1008004811020000000000000000000000, 0x75169140000812000000000000000000) :=
  checkBlock 9 7 15 0x42e2a0cb29043c8e2b0336c17e86c54f6af51a3465838a34ad0db46a8e2a17aff42a5c4384391a7d5e82a6528d11abd8a90aa1043c0e2a18c87428639ed220f7190e13da3546122429a40fabd40c857f8e68d12243c912aa0a42a1d2e36c0858597cf62a52e43cac6d887bbc553d81edff036390e650974683897d0f3d90ead4a828ce270a04970818f97a8d0979581557a86a44812494d3e6b0952a4d606357a8c5fa1e9508539a84f61425e9ec5e8bd94cdc97105329034711982bac10b2b578949957a4ac2b60aaf12a2349139af49204ad1a53a19cd43234f87b0bd8c9c213ebd414415427ba1812a7b50d0ce1286bd94cac0955e98c2ba1c7ba1952cb7f812a8d073aba7e52a10738e8214e73d4f9fe24442a7c9708d948fa95a1af44a8733d8194ff9ba1e95244975eb2e16077a54975e9196592485a84428a66591d19705384bd268c210f4aa14970cb4b98409f8fc1523a1c568a810bd4b83ea1c7b5093e07b27ce6a10734090ecb093924ca3e942bd4aca41debd32d2a2563b0d0bd23e9f284b64648eaa61e50c23343958eebd28d2eff6d9fc2542f52a48b86561f50e254878db2b31c8f828d1a7357895c7c28d1aaf948ad122af057d551595b858e7b91843cc717a7f22a540fa7b4a9060da7b1159b9de7f254e663a8440a5e1620a3ba5c9507d11595b2d1f4a8871849512b859de7350ca5b60a143a8c911b69710e4ad033d92e25db68d0509ecbd9590f45596455b67f04898f4398c2c0a34a9230325e825eb842068d2454642cdb4bc65fe75 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Impossible (0x1008004811000200000000000000000000, 0x75169140020810000000000000000000) :=
  checkBlock 8 9 15 0x5fcac12ae195a7c3d84f97e932be5723093870a760a9f2721ab27579c24fa3323021d1a8cce63eff3d8af12e31c70a74d582a7c1270556887549aa70c8c103055f88cd0cea17e8d12ae13553aff95c0c0e69f9582567f1de5215b2347a544f836a5526d554bac047a55531d4990d0439d63e274918cc0ca97fb2c31cea0ef151853a4888d548234c24ec7c469c29f818e11c28d1d4811192327522ae146abca94787507f4191e9d126a96588d107272a449e6303106cb1071c28396cbe930ee41448e4e9d81893ca44152e12f43949d4a9658253152fd0c87aa526454a94324e0f7279491a7f849cff299e9d4a9094914fe10f54ca5264683fd1b3124f293aa547fa562573925cfe47c1ecfe9d93c1542db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Impossible (0x1008004811000000000000000000000000, 0x75169140020a10000000000000000000) :=
  checkBlock 9 8 16 0x95abc434d52fa7ca122a1029f31c9d8c82569d4fab5c3050c74f863c6454a0cad5797f2322a08d39827656e14a4b75756854ab42da3c975e823ca6bd0e6478399fe0aad2554225611e750c27f29a840bd95a862a1fd2aa96397f0b07f8588708e95652438876aa4d525690b5f83bd3a852471f02b5265f42873089a0e7741a4d1f6aaa424d5aa110542e7a1233f9cc4a91aa12a652126a107346a16952a58ebd4f803aab51ec7919ec4286a98e7f41a7c1aaa99097a1aa8d2a58e9357bac10f23e5e8d49a161cc91af43f8734788ea0e958781445736ca48750a4d5207597cde9309e91ac78a848e0649c1daa1aa5f42a0ca14f82f4ea911aa3aa529705ea347197a52931198e854a4c979781273342c75054be1e08a9acea3dc64808638caa6468f06111e8582848e868f286c73aa855edb08f6d9fe4982f9cc7f0fe1f5b649a5cff23e161213d9cc0509fd7a733dc2c43e162040da5f1fce62564740c2d7a933fd5a12b2117a85bfc4a90f3283fa1e858cb6c1cd2a9708f5e8a14aa2a17b3d10f9595a95456160bd4797c87a5529455b6935482148f5095248b6d5ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Impossible (0x8004811000000004000000000000000, 0x1075169140000810000000000000000000) :=
  checkBlock 9 8 15 0x2f4ff071134b843cac5f4aacc49843a14bd08541afc97548c709391bac03aa46367b5e894a3552f3126237354766612285049b1cc2588ea8dcd606db578c71627703fbccc2af079d149a9d63663a44081a44ab354088543d8e931fe308498d68d9488112635ca66a1138d885a4cf340cd4ea42a5d67190693292a2526512a09d29ccde697658a90514a9527728243d2a9305b4a9aa232f31034a9216ac2d26bf5884ecbd9aa4c58a6a6a8894b89aaf4d549832cca8d54bcc8c846a4d124886311e89244b14a66a0f38ca42b13282aa3448522b14a5aadb5780af30954b19aaa41b6799843fac66a9306d9e61b733949566a97085af6565f9964990f07f5fa4d0332d629559c341cc839fdb611d42b6d5212e750730e6936dac413a97215b679aa5961d6930bd4983ae6a8d54bcc21e8f9a90a1ec8ea341cd1a895085e9cd2e43c2148d309ec1850a10d2acd51abd49b6d5e0e23fb6c5eaa41528f6d89aaf526cb09363842a4cb1234d56d832e528d3283ad1a42a4c4d51a21a8d464894992edb5eabc0e6776d886a4ca12557a0db4b952777face6701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Impossible (0x8004811000000000080000000000000, 0x1075169140000810004000000000000000) :=
  checkBlock 9 9 15 0x20e95549122255f03085126955495edb0db21cf332cbd08ec1dd6216eb63a155213a9336c49b2d6232cf326a044b6e3735488db63c0d5f1901ae0e3b97ec79d82a51a9f09d20ea125552c78584ec0d2125446d5246d7aaf798830b23892a9340c478479945970a5224d629f091a19e649849a0737638e6af6d849c741b68f4aac4419299083cce67fa84fea91522369125db6af65c5495a7627c20e2a4aaa6161fc32a2a9d25420d224980931b46a0d52af798408e2b111a0c746c5526af6d81851a9301fccadb48abc0654697a698a92aa965c342753b9a90a4a80ff0d46c6d5e2bc9091e284e65e846abde70142dd609563cec63a76e13544ad5ef309f31e3212b3b09563aa61b0b0c785818f355490b1d80bad2617aad0bd318e6a90772a90f08f29c05195493a931de206b180a3210d4650b58952932865209d819fead70a7c21a9125cd60e231ceb351193858e8549849c3c4991d81c655a2368e9cc7750abdb61dc8c8b16d8eea92843985e9cd5a0aa6b0fe9554a5c112ad3991e11f0f54839af411b299aaa60208d87a5443e520ab3b4aaa61a930869948554a064a42368d08d39a2542112734bc05031230d6dabd9733 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Impossible (0x8004811000000000000000000000000, 0x1075169140000810004080000000000000) :=
  checkBlock 9 9 16 0x4692e42b6c4d672112af42a4c659664b8a3032abd1aa97982bd5a8f2cc1551a3a83ba050a970e14691e449023a93581a8db60e6db204c72740bf85d165279818eaf948cc31d7e9d2a82bd8e47b6d0b87cd41469d11edb9a9667502aacd026393a21e36dc2c757a15271901b6a33cd26892cd1a11af33fd3a043e729351a248e81e72b51966930225b739499e6afa2a341128d51a74152bf063a4d466da24b346823546f336d3a559a81b65540a8c9d0a336cb32a819db67fa8e8a8d32847aa497046d068d79825d52f336d26af13b469528e847ac4890a92aa36722c48d2a652a36ac344688d214a1598235463555f03083194a19aaa457af5e611f3503acd52ebd35432cca18cf35796640ca10a12268aaf21ab39a840d12a3285aa8d6d859a3423d5250847912af2fc36ce6869551a28ca94ecd44798e4e9d418f1d57a1417e57cd6062248f11aaf6db545991d5095242af52701 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Impossible (0x108006c01000000000000000000000000, 0x55169150000000000000000000000000) :=
  checkBlock 9 8 20 0x9d857976690a346a266b1f05ec1c9ba198a17aa12c66b21025d12a304ba8d12a12c66a0b1979dc3d962a34d84dac58b1d04b9fe36142979082bca3249431f0892a87f4bc3e6a097979dca34dca43f87f27244a3546086ca48232a54852f4a157849a447f0558ea6c23ce60c70308924af536b109c964fe388f24688d5083c924a123536af3789b046c0c97498a294a8c26d2611a7948a523284d9a5295eabc3c844cd423d8b035182be073b4dac4fb331232890e9484484496d1a1fe53225264da07432463fd1d48e3e47606c55197a1227f123489f48fa544c63e256468d1260216434d4f944124d6bd236468ea529b57c240c2933f9054d92e20c0ee732463ec505ecce1a9b24c9758830c3c4180da9f398c24ec7cff3b92e21e95498256368f97c7321d427f10d4f89550a3491a6c424ee818a4a44a4cc44be6248c3498a85038d81427fa79649521287a46829de3ec551825cd70f21e1bc519de3e28f518d87d1424acf42f6a277426467f0e618c955091e262951b5093a8f3414a6c6c1847317c8cfe8d07399a121b4349fc085a49dcd7094d5032c6469b57a6412f1d4d88aa3ac508f9981dd3b2f493498a87922529454bd8ea6d6211d99a4c256468ea8412aa191a345086321ab12851e9b04fc143bc564627c81ac4a18eb1546fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Impossible (0x108004c09000000000000000000000000, 0x5516b150000000000000000000000000) :=
  checkBlock 6 7 11 0x1c4538112a1919fd3efb31448e0613e7b0a73d9233fd331b041c8d3efb62a8c2bcf64c841ccc0794ca4d5e5f81967a992d53f238189925211f038e84550b4940c318f61ed4ebd91a7df69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Impossible (0x108004c01400000000000000000000000, 0x5516b158000000000000000000000000) :=
  checkBlock 8 8 14 0x244fe9916a4cabc3f857c8d1b31a9c8484c91b235783eabca714e8907f57a65e6252424894692e9f7da4c08f499f4b5448934ccb54ca120995096a6f0b1498de8f04292cf616a7b5893b49abc4485ac75324851d84a7e462061cd2f28450c0cdf2311540d420eea14794e9305ac0e8e97842ad48ea13039188d40d152142071d3691548a24b64348ea1b092648490948c8ce69f7d80ce57ac4a13e885539a4508476066f0feb19993e09f1b25c7fc35355389791525dfe631fc7b22a23a8a93e6a868456b249819bd6a8905893f0540d3591891a6e1be1b491221be1a81ce63625e4705a9ae932313593cde3a9979a6c1967612494936937d893048a349509137a6e470957821e89319372321d4ebb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Impossible (0x108004c01000000000000000000000000, 0x5516b158400000000000000000000000) :=
  checkBlock 9 7 16 0x1468703fd6b3551c4c28d26fb06f579461fe8da6c46d623fabc4b88343a8d32f308f4d932276b1264132af9da6d2620e4ca6cbb15e1f66f090ced6a84abd365d9ec15e4ccecc615f354251a1f73b15e994da4e461239f93c08358a6d6abf1332d4998f82466e992d57ea30932649606fa79f4993d82c64e7d13b8ead449a6536af7984dad49904ccd56251a4c0998dabd3615e8d5d8b54244249957a8cfb2ecf6136b1284a349c8c2455e518bf17ea3284af4cbccef030b199824e46bb848de032cecc612536f310ebb538315ff130a329d26fb0a79d9f6bb0c54c93931449a6546136932c46f09b9aa655e22428cc69b53bce1a26c4c8af4da4c1bd365d9461369909b4cc750949c8c4883da8cfa588579467d4cbce06951234c84c9ccf69d81e56a62932a30994ee6602dcecf20e27958943475aa6c8480f26b93ad4c5109469224758a26e633da769951841d5e58ccc05147cec4ee2ab13cad42d63a1b612994dc8e060491e55e9b206274ee21a77284af40cf6206b110d3fabd36990633147f3d886a1536a707f13b350999a9ad060e283284bf3d81bd420ff27588d6791038ea1a994dad5e62768318aa316a85039ac53646a4c0aa9b18aa32d62a04c9dd46c50a6ced629b8ec0df69f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Impossible (0x1008006c01008000000000000000000000, 0x155169150000000000000000000000000) :=
  checkBlock 8 8 14 0x16a7b0753e8855c82160ab929a4c9485e93e6591a667f075489461ac436527f4c87f06b998de919050eb293fa657210b33244a328648d467f1c52b27125388ea0ea5d9cc8f08f3aa8cca0bd499465b958ee0734cae495053399471f0f651cae46264a2a72989847522ab923e0a8d0fe1851a4a52612b42a4c2ecca8d5c84c9941fd324991b2547aa410b2f4a48f9981cd1e991ec910f72b13254c964606f82d0c06d4c9cc92aa6533313e1b5320e69906d5e93ea992c8cfe12b2906d92a35269b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Impossible (0x1008006c01000200000000000000000000, 0x155169150008000000000000000000000) :=
  checkBlock 8 8 14 0xc69140cbc44a7c246fba09fc264fe9b1fe1d4952253e3fd0e09d979cc973fd32c508d959320fe995c82a5327f242654190522a4164e7f073829328d11a4faa51210f2b0a09860a3aa24bb09f91a3a256ff4382263b2b243434c54182b14b609fa09fc1d6467f941828754153e27289283053fd0e2732f504ff48c874cb14ef1f11f2387f0ea9514c8f0ea47e0a97a251a11a9523c10e812391a8954a4c3153e03aa44996287544a7df64e492a72c52a63e47c9f041a263e7daa49b0eac58e827d320ee9f4ece4234ca4dcfc4fc9b50e4a8e889112272892549d6291a9f93bec44827e8289468651dc8962c7e0a3143152e12ec52a49b99c9515105448b611d2dccd8a54c7dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Impossible (0x1008006c01000000000000000000000000, 0x155169150008200000000000000000000) :=
  checkBlock 9 9 16 0xfb39af4991323fc93c1c36bed7a3308f275024388f1fc994983f9a424d0e194fe6d0479b47f0479ac7a4db290b8aa057b252169180cb337d9ac475f6895e87da3c2167f928969188f7daf53620e8322417a898a9848d05341d064dc9430899c763e4690723a895ec3d26c70133233bd2443843a5cde495ff030fa24691378496466921a9124e993f90a21a9709795833a5e6681a464b03193d2e338ff270631ac7b24bed12bd4dad4b9083224be11ec509983a0c8926d0a41c20d0f1d3fc09d41936629441b4d699919ff2581883a0c890fefb235260fe8540c40d3242a6d6a1cc3f91539a341d5222449939b142183a932c52a44758a3a8629364707398b520e772a5071f01d489299ae4e2251a21d52246246fb489aca924a4960a3ba0e8e9cd8b030389d522257054688d54a4d729f0c541862a0e468581126fa190521d8a838f88f1024a85392887a56570b2352612182c7d25818871295c93a9331492a0e8f1074191e10f4b4ad0b112bd49c3c4691f4391e5e841c1c8f0bd30c7441cbd0b49bad52bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Impossible (0x1008004c01200000000000000000000000, 0x15516b150000000000000000000000000) :=
  checkBlock 8 8 13 0x955e9032f60a8d0bd92a6c12ea3146812f606e110a09fc74bf0775946a91023155251840a54a98f887aa49b5e8c510a26d7a8f906a928dd605791b2b4ad0c4ad5e9b17210aaf879460895ea570f7d88310721043c94df2b136bd75aa5272f17e0c551c7e562430f10f57a349b4984e9373741c0de934e8959ed5e4aa442551a1dd1e5fa8e064850f1d68d097bace119847a354647c70cad2187a4d52112eb43c26dd60de8f87a4c408a94491e087a0512e13da9c23431a45365383ba44f625448a6c8f41d26af5ec8c526565384ad0b215481064dc944164b2140a7495aa60621e8906987a3c2928997817e869726c4761e7b4091e43a9d7b0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Impossible (0x1008204c01000000000000000000000000, 0x15516b150200000000000000000000000) :=
  checkBlock 8 8 14 0x63986528d12b578949126d107579125f8ea4aa9043d46639dc855496a5e8639368d11f3b936224225465f2f483c3e3a10e4ca566d0eebd2764aa949cbc10aa931c8faf54e578264eea90a9978929288d57af53610f42a9c62862a449b1368d5796ac708953853abc7f4daf4f60c757a6c6382258f5f378a33f89b5789906d4daf49d9281548d9fa8d212f421656af87aa527230832249e428e61135ea25073f8891238fae485256af08949af51a15e8313357a4c24d5e23a495ea4b2f09353863a355e252a19132b095244993991242bed7b234d82241ce0e6f4995e0de4195e932f68e5f041d1cda4c8214be6f44c7424e3a47c2f5f641c74be146fb50e4b2f12b4e9122529309b63abc8eaf4662349d13a99126bd0bd95d0e4b2354a7c126a95383faa42a7373d926a75e93712537aa42a53653af58f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Impossible (0x1008004c01000200000000000000000000, 0x15536b150200000000000000000000000) :=
  checkBlock 8 10 17 0x955fcac386569f18e0997093f2b49895a7cc757c8c24f2b095629c254cbc132c595c8d3e1129f246e12530d039a247f238919fc38692899baa526fb0fb54857cadc2035a5d125509744aa40da892562573344bee8ee107db85123a932c50c590893a263e1431ee4efb0934a81dd2a48c858a9391b2ba3c153e4e44e4eec5062cad2246836a340a27d62a44994dabc23d520ea8f70a4cbf17e448329d49ca24b57d84e43ac9df6894688ac9552958890995fc94496727b09f94cb603aa4643474944acfc92ce60a125a4924730d69d4ccac1ecee4193f248ea2566b0919f9de4afb62a7e4609ca251b1f0874b97e47444a1c995484ace5c213f4f9331d0774f87d4686b1dc974cc958b2b082a241b4ae8d2048f1ee4609999c761a18b0d4744995831a347b2a4468bf4090e3ba749912e31d1a23532c592a6dff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Impossible (0x1008004c01000000000000000000000000, 0x15536b150200200000000000000000000) :=
  checkBlock 9 8 16 0xa723a918a93b98e11f1d0da26483b1d525ac8e069f2561ed5e9297e25dfe1fe24a8182836a257a9f256af4683aa544ae3a8911f41e9641c24323839d656af7090715e6d0af3792e27caf918c77fcad52075958389032b46d0c7f0839ce6620e833faa44b8224b64bc75c24888954af448dc223c43e5ea927d12a77d84551a892541292fcbcff21656073958a6449bc975486321e970973194cfb2a689149514429324497e5e12f4587830d144b953257fcad7a1231522b2b2a40b7375ea258ea72fe16931254984ca15525a81271d44849c762b49044a9e8b2b09bb1d234550218e573f90e1328f2467f5a9261fc134fe8124c638a91cc9731bfd4f255e82653e27d522a50b4904296d3e09f95b84992561c27f21a6f36c955293089378399bd266382251f0b5a9430ce0e68124c89979bd4e06d4492653089a18a73992549cbc398734696a4a952488a9498264e67b53848c9d15214a944c8d3ebd7d895870cad8aaf17f0b18e2467b2f56aff22a0de9144883c54475324394d5057a890878aa756a09148d3ec55792408d35af53e24d5e4e89f08336a4c9d5484152254abc9962893aa41bcd64384e9b4bd5aa3cbf8581326b10e9d314da1032363aa4b57fc96069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Impossible (0x408004c01000800000000000000000000, 0x1155169150000000000000000000000000) :=
  checkBlock 9 8 16 0x2149398ab918b211c262824e167b9481bd269b42ce144894c2c3fe7657a6cc51f6e14c862a849312729908224e64da14af01b53244c75369386a5438526508628fe7b0893f8734da1495a8493798a11269b1fdd69f24642c13f2341a14a17d94608141cec418379cd4242c2ca311e11e6d2040d3434c52b9ca42853d84f8f72b508852655f2375bbc3ad3e49808f39c2d2695276520429ee46fb0853dbac4c52923e1693348c504294c1d52a36ca49b08537b85270b0853d8a14fa16fb2160955095e6f032abd2b778fe629ec9b9189b49bad32c72561b5362370d3f8132ef4acdf2321c3fbcc1e70d31cfe27c5787f4cc8dde7b24c1df274c877c9d1224f2b79a6dd607b93a1426e4643a257613942c54812c64204f9b512fb0369ed320ce39bec7f44c8c1ce164f826d32509bc27d3689077985121fc7da6d327b91bac1ec8721e43e470b44aec27d124a83da6439a246d85a4e52bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Impossible (0x408004c01000010000000000000000000, 0x1155169150000800000000000000000000) :=
  checkBlock 9 9 17 0x4984749a890de09b23349fc734d836c7448a3af31258e922eb4faf43fde6225d61ed7e4981233b3bc349f3bc276891131d0ca9136c0c24a6d8e8449b437bacd248af536b1091926247375ea443d91ec74d89b09b8e9230d798650c2a112a9312b7992b4992b08d3dbbcb191a6dd60469854213731984934aa1a410bd1b49a509a443536916dabc07995a5542136770894dc0cc70af4d8fe951034aa1ac58e81dd8b0d27410358abd366d48a8c12362a8e06246a37783b8b2650114c68530abc9f6d830a141353ec586ae4469de0db91abc2bddeb14d8c75f836e3e7724c3be3e4990a62ae5021b44da3e6da8c26d6293048ce6db3ecc2a121419443cc6479846d6d9d6af4a8b106d588172616db15467713610b5fac4da932144992b798a5c9492c9db6af86cc4051a841a4f6af91badde1d6519d58e1d6af28c890af28e4e0eb91abca377a1675275b618f1d09b093478eec7759e64f89b6dabcda1bceb09b6dabca30d25ca3493079a4d361b68f26d5e11f799f67f12657a6d0b8e9b61a24ef3077b6d2398a8c10b5fc34c73f936931b68ea8421a9f136933bdd61272b79895d143bcc232a8a36cc5b6af4a83f923095a5646734fbacaf0fe1fca2a555edb02574544c8cce3987586da84fe6395f230656d8de733481bd626936a6d7b2920631c2546d57c0cfb49891bbc9524c4a81f73791a3b3936c0c4f6468eabd360937d9dcaf095a892b0ee4dbbc3692aaf9c8af3fe3613efb8ec0d46e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Impossible (0x428004c01000000000000000000000000, 0x1155169150000810000000000000000000) :=
  checkBlock 8 9 16 0x142256934fae4037c0d629b28c40c0db591227781a8cf6ef31e460224ff2350844c0d1aa36d86d84a9b68946a8c11f03255629b4984ba24952748e922c508aa251a9306da3d224a8953c91a0559383db6d8a9107993c7513030a39188ea8c37a460603d9e4da9b49ac4a110d4691d0559385562a8c7787362a448d81862cad42b94fce404f9b70d93a8cee5c89b0519b6869f42c1fd625c95151c3451b6d2611a931fc9584a9edb6a331d421130b04999c73448e212333a25d60eb449cc6d58a6cc7093a24f64681d72791a24469cd361153c96c41e2a8d3ac9b49a7d7b2909351893c753e5d92377816d473b01552689519729ca7c23c919c88f0ee9d5d9720ef3d49d370ee44a3d472346e06e1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Impossible (0x408004c01000000000000000000000000, 0x1175169150000810000000000000000000) :=
  checkBlock 9 9 19 0x950eb2ed22b10db5da744ad3ea117a4bc9f75a3609326d2a4fabde609557a849d6dca48192f25e235e6a15e9b62448aa6c95bcc10b1d5ebacdb4f97e126b118adb5da2411adb57890cac0eaa190bac3cce64188d4988aa455e122c523542db4fae4778a109b5da76420b10b157a4e06759773b077a6d630b0519d542db15ee13c87f90ea324c08f81a7c875197649a74bd0aaa1246245fe083589b526126af7588d5d862a7457a85b66911a498910bd46a4cdb57843b15420933fe066d3bcbd589e6721430b0a157946eb2ec588a16393e142795ea4c1b546126bd27542db94831606a32bc5092731546db11a242c55189dc84484eaa10c59ca35b69f5c8316067797a077b6cd2af468499ff0331c103479a57649b6d3a36c1269d2ca8cbd50ce412350a8dde284a36397a11ebb08aa12bcbd6dca41274098adb40d4657ae4c22bc1b6bb4e95f210c557875508246070b588bb709e49581a5626d162bd1623cbfd362841e646af75817e9d09d2bcda9181c8d7612181a74af0695ea85b739063a1aeb578bb5888d508918d29b0d246a84b15eca4243434f8939d43aa34398735091ac510d46abcbb6dae4df25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Impossible (0x1004008004c01000000000000000000000000, 0x1555169150000000000000000000000000) :=
  checkBlock 9 8 17 0xbf043bbcd25eaa4b912a42824d3662cad1b548316732f48862a7c10a935d89379aa5721d6799366da5262a7c2e449bcea29498aaf079a7d0662849d5e9f1e6bd4d879abd26a913620e9f75818e069b858c524e818815ea6db6b1998c50b12e502db043aa6070b929bc36c3fa1c3bd72811b69351825d0adb0f38aa52bd1294d9729357885d241b727040cf749368cf3b217254d9a44393b0df0b3cc04f9dd24d23b8a318cef1bcf357b6d36488494ee9b06f5d97f0b499e5627d0af2f5e65da16077ac5d60ef31c2c8a962f34d9a418abb9782f4c69b2ee164f88328c266695e90a9b79aa42ed0a8fae5020de4bcac4eca6eb047d3ca70b0af34811d5e37bcd0b54a6d26a712e40cef5185e9e67d063c2d033cc96794a53647426858c0cf33ca529b3782e52f0b103589e6a34085ea5c1dd729f03ce527d214d22bc79a7cf29b0d228c9f5ca2a798f227c3ea6c97949fc1de9f41813b7799c57ca4fa69077cecd20c6a3146f35784fcee06794dac5b6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Impossible (0x10004008004c01000002000000000000000000, 0x1001555169150000000000000000000000000) :=
  checkBlock 8 8 17 0xa309f4a8fa31d32eb132f32e4578af15eb13c9724c44b9f4b94cb6c29d2a4543eac4bd1c49f29d121a47d0f35f8bf3f9b533350aa07375883a5df655455722547da247d31d4612af30bd2a82fcac23e76c72f4c2eb0929e57abb57a344793e8a8e62f446abdd60eeb127c4fa9de612aaf0fe262737da2ab16d81e55f2b3ed769b0994a8aa3ac759e66f468bb3ac759f6952e4a7014cde8d5ccac7d897a76fb3ca6c5193b3cca3759365d8eb1d73b2f5f6899b8bd25623c4a8c741a56af2f5d689a4a2f5766102aaf412a5e9868f3343dd6799bc9d8759e48a9753e5d89b0aaeb43d7afb3880de6d92aec990de3fa760da954cbaca7037a9ea2f343aa417e634c9761fc92aedb61d6bb5e84cdf66f12b36aec7f25c3f91e0a68f928694c899bacdec754972017e666331d124dcbc2a4d64a9726f0bd29a3d4f0b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Impossible (0x10004008004c01000000000000000000000000, 0x1001555169150000002000000000000000000) :=
  checkBlock 9 7 15 0xf34d84d952a33ccef3b051a9d0e4f9e71f073538a929d7609f99a9cfb4daf45e839bad3e26de6859bc11328e76772f50e2bc2d6921533b519362a57afb09941a4e8991316a8328d5e44d7aeb4f84bc7f1bd36519dc468264eeb14d8eb1629b54abde74710f9c82d61ea331dd649454a9d764d84cced1f2d420ebd9986d4c8bd538af5abad3e0f60a777ccd3614e8f5daf6160ee9b0993ba8c8fa9c4a82a4aa8d9983dd2d322554eaf2d5e735012f337791eb14d8ef16a5355351c9c089112999a98d464d851a253e03ecd5466327cef1e651a6d633b3b88e8995c83fa0d6a9f13e04c9cd273bd4cfe093d44ee9977a8e3e12e25cfe9b12e03d7785aa252f334dac57a3bc37a6c99ad41ed2e2f49384acc6a31dcf33cac5367d03c9bc7d5e962950774a8fa0d7339387d12b2747c1ccee6d0dab53f9270fa5c8318e66547ccc254c23f87d2e666a377893ccc939fcf328c4ce4e3b9e60cb3113b939f546b14da655edb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Impossible (0x100004008004c01000000000000000000000000, 0x11001555169150000000000000000000000000) :=
  checkBlock 9 8 15 0x3cc10eeb3cd4e5fa0cdb0a7408859b68dbbd06235e69b026d632f7d8632644d84ca5cfb51c9db6798bb17618a992d546db0a3102c52c5325fbce360db29a0c48902a3051a6d6228d52fb1de4d972b53cc548a95196a08ab510ea93bcc21de54a7ca307993ca93296a9b5884892eb12a4eb12e41824672db32a8d8a999d9dc5393e13b53c2dd62a48710621733408637fa65362e4758a743aa57603b9069b4caa40993dcac9a4da9de68511508aaed630b2fe9222b0b10a9b22a0e66d40a72b13481fc8e9509b4292aa709b3b81fe16bf26d2ab14c84bc2c256f3379f68d5c81bd62bb0fb42ea29503ed0a839d81d68fa7a9cc78589f7994c266a25886f3ed7242cf353cac3ae4a4edf67993224abb28d0e77079cccfe0da9f42d061f6216993cc9a6d254de9b54a4c265d626c1b4a64daa5620ee4dbad3e628bb97837a54b9139469394a88d5c96a6310f49d1b3185c8ee6323c28d6249a6e5e996d846b6c2a6565ca4c54854a36369585cb6c8326cc512b62a7c93999bc4989354a9c538652346f215362a32b09b378b96dc6cc64d49389a65e6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Impossible (0x4088004c01000000000000000000000000, 0x111001555169150000000000000000000000000) :=
  checkBlock 8 8 13 0x87cec95aa49288e86f44b1d525c97e5892517f2b24a3e87d4ca2a2567d265128d044a5d3730aa546132a32a42654654a249d92eb10549633328ea31d45407b9d9e5460da6f54848a5d63254dc0c4d54e13b53cd47f08953aa52605fa647d4686b54cec81881a647d4684ccdd532b518a30995184ca8d12265630313599932bd0a39985494e5e92d1258c75154dbcc1731f0b63b89149a35354f825d12611129921e8f9fc265124aa3546132a3081af4de0db254cac536db (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Impossible (0x4008004c01000000000000000000000000, 0x1110015d5169150000000000000000000000000) :=
  checkBlock 9 8 15 0x29f0f03b9b54629d76a90a34c94ec502da3e069b2267d81dc954c97ab14d84da6489cdc26626873ed5214e892c42be069b09b4c8b11464da64a743aa6769305fcd5321366f06d25899d1d369981836aa41467736a64b1099af499378419554e89759270a7429473b041a24992158a548b14dc0c2c53654a4df69f0224ba7d3b94e0a38e9dc4acec27d4e10a995491a937d8518a34d9f4c5044af66a2f55262a9ca089b7da4d772f13b4488d5797a5884aabc3491b2242549b93ccd22b137a4a047a6d62690771064dac4af328da47a45322c444972a30b93197a15f1b15f332fa1e6f041a6c93588489dd46fb0770b14dabcd20772bccab148851bbc44a341353ec55ca665e49c36a6c1dc6351b14bd09b57a14b901367b7da8caf2f6a21e58a58a542c49f3790f1629b16251c9c2067b5192e4fb15f6898eb6c4a88ea549a91a935795211f549544a8bf2568d44952932c5460914493612341041c7db6c55ca7c418bd4daa43152218a8d5c9520a93fd4420cbf46926611d64db1666af378418f617a5b2fd2658abc0ee892566a46a8c46893579121518dd1c57a4d629b3e88909344a8c4babc44857b6cbd8d8938e82fd466d9a9fc0fa7b36d5e5c9121b5468d08dabca30a335c76a228d122fc5797f1b36d2f475629b0af4a88ed441a68eb14daa41dcdb0fe37aa53623e7f244854f83bcd448972db51b153228c4fa6c2150e4fb14136eb1fd7a8f8be6f0875493e08999a6c4a93244bad7b350979589f06f439732b037cadd6895482aabc9f4da4d4ef3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Impossible (0x40008014c01000000000000000000000000, 0x5555169150000000000000000000000000) :=
  checkBlock 8 7 14 0x225529b04dabd3e46c44a6d5206b4fa257af312123e57af646054a0e3f2381aec10e7744a72037a4c83a6cef030894890f3c8894daf5625c82dc4c7fa041129389824d128f3fe06c73bd467d0a917a2f5529b85811ac72a527132bd4610f46cad211360f2933e89b57842e428f54af577250ff9d83be52891fe43aa57a12b42c8443e56bd25244952c74984ae3e6f10a87042ce689958204de9b12b3d8de8991af5765182764295c7c8502bd3649d5e6a13e83057cac969b90946a9242474af48656bd79a9c2fc2770340a6a834f97a15f2b1de81c84246bd85ca53613eaf25615f2b90827e42790ae41a3a815cc0d46b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Impossible (0x1040008004c01000000000000000000000000, 0x5555179150000000000000000000000000) :=
  checkBlock 9 8 16 0xbd09b2fcb98197a81206db0bd3f97e5ca4d0f1234d84f8f64dd6de624e5cc8d76062a757657965290e24de3aa90f34f92624d5eb96d85d97b2b054a75270b40e4a6f043d7abb95825d36bd3be161b69d0db5d85d877b6cbb589269157862cecf32ec77b6d46590db18a77a1c935195eb9a081073b588795e8935cb6c8189340d625e9425cc2e4a7d10a1fd7a379de0ea6908342942a92e4bd4986308585a1c18c1bd029b3486f0de8554af576518256a131964b9057cacd2bd08532849a04854d89f8f88121656a979a9c9ea565f89e9729f4181e67f3c93a40a7c40d3eef518a114221d8e1fd7a2745798e06042abe5749799a443858c2dde163230d6f34f9e5360fe790d69712ea3274c70f33f8e21233cbbd464ba5263a0c2f41dd62244855790f3b10b3ea07253483ce4e6b0f33fa7c8720607d94d253b3b89ba447f3bd2557ac4f29b0fe0f2812453e57ae5b6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Impossible (0x10040008004c01000000000000000000000000, 0x1005555179150000000000000000000000000) :=
  checkBlock 9 7 18 0x7dd16469b0274897d95e4591a8c77a6a4ac1e55e5cad5e6050d725b4996b4528c2254626d42ef7da7c09799d62b54d84fcd416b2f5893e9b1721f43f81a4fe7d4dc94fb5881627d2764a0ef3cac4897d915462467f09b3ca7d6b493b81c5769d27c51ae4146897d89b4e81e60e7f0eebb28d353eac526256146750794d9467d58c94079589f536b557b6c13e899181dcf64fad4a74d811275508faa74995e07f2bd364fad5b626c2750ea11de29e6a8923546c7063a4db65d85d84d9fdb6af10f5d9426d90f31d269d28c24d464ad768d928c71430b0895187f50a7cdb08d3f895a2495a34db5193a937d849a2450a746553aa42254e025c792da353f457d88d0933f91e639f4a907f44a9c9a88f91ad4ef0715083bce72324c9f4490b27d6a1129f0779ec9f44c8d8efb4d857c8c9311224ab14d9f444a9c3c885bed4e2241e5267d58d144964615e7d3ed270f5d8fb089639bc44844b1d5257a4c1f55e972ae0971fcd2b53e88e9f66f31c7d06f338feb544a6db6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Impossible (0x40008004c01000000000000000000000000, 0x11005555179150000000000000000000000000) :=
  checkBlock 9 10 15 0x9111a54972db01ed3e549dde6246061e69f274a92bdb71f136ef057a363e89850a1dde0b2af0876284ee827b2344d6828744a8d8e046bccf61fc8d49abca10899b9de9b5e9f413e914698e7793a28c2bcfe41b6cbb09351ced522bc3eaeca136c1fc9134a6d7a44c2f4a9468a951848af47931ca32a5370308d3b8792a536db7fc943fcf623eef438a325e136449be46bd5d84888754cac95af5e6a7051844a8d3f3b818225473b6d81ddde29d8e7b0794d972db0772c9729f0235469f818fe27c50a8ca7778ef6398c1469b4784d8b691044ac58aa331d3f3b09f24e7e01e5124581a7c44a4ca12354628c26d4242a7d8ea991bec29de614f0b639de23db608da6e930b018df6b10b148ad5365db6c0c611e75499f70b53826cdb3d90f4344d6ac73487db6ca73bc77966720f33ee569f046922f3379f620d6a0ee1dcfe77926815197624a8d57b6d720932bcfe2bd8edb2ec11b51936c70a34db6cc61b6c728c31d1e899769d1768d43c9424cdb9d8639b66385bec215264f820c939d946813181072f42cd2bb24ca3438285466379a9d5331 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Impossible (0x8004c01000000000000000000000000, 0x45555169150000000000000000000000000) :=
  checkBlock 9 8 14 0x579f6a3054c8e4a539f6bb054a4d7a0b612e4296d7a9320d3e16a9f4842426fa09329325615e734c8fa2156a9b79c1c2642d6829f79824abd589f6935d86393f3913ea92ec13ea9959767d89ca549f15231d1e9093e791219cafe769351c4c2fe564ad4e026d028553c840853ce62a790a4d522140fe47d5cf22666f43d4e936388911e53c8f53a4c21e8923d261f68f54844a5c47c8d4ebb07d246a72d6922432347a569b5ec2c2bd2624d464b827caf4a96448d628904d98e494492aa903cd3e8915227d129b95cccde11e1bc8f4d92ab1047a4e26a33e83da7c12aaf21d0b63a4c4f86f0de9f588919155e21d4131e0e9b08e075a0a7e26a34c80f3074fa0c21c9f5c84093258a7e26a31320d2991e5629b5a84cd366f0a93782d85b51ced2347a4c0755c96cb59da660839b5625496b474d86d20e08358a26769c9729996d2606d4a953510f236ce44492b0752aceea28108912b448f25cd1cb69351a7df703 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Impossible (0x8006809408000000000000000000000, 0x55169550000000000000000000000000) :=
  checkBlock 8 8 15 0x1cc3a80de85999dcd642519026c856a425c23fa24ad3da44429290ca5a90a7b44a643788d03b9fe527d0ff0139a0695070a44f631831c6c2a6128281f5526323482a663212a54c249980c8cfe099328fc468ca7b16d12153373ecd68f0929f4a64688d3984c8c72f3b88d129929234ae0a99027c1532428fa56cdc713d823e6e7dccc0fb829ee6e9d91f0335816a9924467331ec04cd0c8f19c04d2244993dc8cfe2467f40c531cc8f0b53f8e6990e68d10f2b91e1cd1a3ec1a49e30c8c91c0d6a359ed129b05b46a6a475352989906a8511584a3632434416073716d0f02163aa92983ca14fa41533194783c9c484b8421b33308fa4c8e184cad2a21410a41244de71080a151537a12a9081c74de1d51584b848a91e84a35121f4990851f46e3f984476560c27d1ce5e8791c3e86d1847384a353693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Impossible (0x8006809008000000000000000000000, 0x55169550400000000000000000000000) :=
  checkBlock 9 8 16 0x7d42a6c42aa4226024262a0b9299fe3a7508ca3d0a5c9094ac144292510b1910b1530a0a11981a2a89095c151d2250ab937836a24a90ae9584b843ee52215529a909051bed1222527151425ca127f3a92b11942c95093ec91923848214fe7b7da6e0a214496569984ce3289819bc12a6b81ad4488454b675195125a80e2759596d2b0970a7c465265191203ea6cc26386895456121373b0c7094648991818e1b394948a8611f4c7199a8434c27d92698cec4664a50877378fa8498c849d63a2627911d28c64286363d89ca85966f1233685195a4d9e4399fe725cbeca9892a6e4687a5609b479b633098288ec3c0e6a98aa0a0db191e537250a98aa321cc935c8ee24d2a6f10f448ea11fa2984892a41ce568cd76468e828e565b0894d8494c6711d54723a392547c3d849a55472b82c25c28d16a136612266a9488f136e12e41b66a5aa2493818a94641f50a27d2b2309f4aca44c61e0f6618ccd60214323087a553729246e1131a190f0eb2370c9450e4a8c9521129b1fe521cc26cfe954940eb989951a752d6474d848b503191d2680a6c8d1263e8eb24d1e80cd424c3c9f64a07930a6d354a89b5aca61a0f71912b3b885348424da4d1314248a653da6c031bae467b4d91e1ed4639a34e111b3483194675a4b314686d709d447ce60e6a107b308e68f09f1ecda9b256467f043cda534790d08794cf66d255365ca4e0a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Impossible (0x8006809000200000000000000000000, 0x55169550008000000000000000000000) :=
  checkBlock 9 8 18 0x8eb848f087b863a8108ec0dc24d447a4ccb26f1d86a3415a4ea1c3153a9f18a75829c209394c544660b032a5020c54e89d49c14e11054d85c9b41531d4dab6321153b9d5c28109b273053c95211e7fc0c40e3a3fc95c760acb8c90770a34c325071316021272911210eb949a3e153258ec65021ec87c74734541158ca1d1e7fc0c20687a3e3a9370830a1c23e462250f0324c46515479fe47526e1469f4658a162827d3b430499b64aa9206041a1cdb2554c75020897fa1c48e2a4ac0c93039c8d0ea12461d5424988cc0d151033190ea92a831aa5031d4682049b1f030a354281a6c103929851a48c64145424e891cad250a3034f88727d252629cc0c1cd3695a851ac58287fcad230fa254e68109f95a4a8391e2544aaa61e9326691c0dc3090a984832d528f8ea0a028a449582912c52a53e2129f08a98d1e1d4c54f823d5339659431d062c0e7213f034ae130546bec4a9190cb6288f0d09d708cb284e162c24ee2467708d5099687022d4cee1f552415031428702732f33c3509073a08f705af853607190f7014264677628fe3e4bc4988d439063d8c54641c309958c54d8c548cbc4a9ecef3909333aa61e4bc5084dcbc7b3b89b65ce465aa5fe15265254415424aa3446850a3612809d42323d98ce19a92a197194251a890f67f854c3e363fc20d0f9a9fecb40e320419cd963bc643bc0427e73a9a364c60684c14ff8fb14be15283026a0d1a708650ca419ec910ea7362c0d3e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Impossible (0x8006809000080000000000000000000, 0x55169550008200000000000000000000) :=
  checkBlock 8 8 17 0x7da1448d0ec50424da939286b109368f29b20c8910392a2a7db163a811064248ca0ca12890e8d22a4948513a04dcd7034e99525479131537840cdf154949b1438fa068384b84194854191e40c851039ac05254258a9920646426e470523a82873429426f9280d29b8295303285f6ad23e4dc47cb70910562952fb81894a0a2dc241d63a1f7371d4c5829c2474e1549330311d3a84cd058a0ea348a2c52360aa13987d9326905494e3a10962a3e0a7089d4cc0c3a91d62891b160aa14184153a75038b844161a54a36823a88a9d41548283a364a6f05b11f0520c6f4688aa070b234eb0949ae48a88ac1d0611556915919ec133193860e848a1b84818aa0e3e0e192a6c4c9c2834294215a254812158a8c9371d10a26cc584a1a9923e26c8f9463a106b94262a09b20e86c58cb8606b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Impossible (0x8006809000020000000000000000000, 0x55169550008280000000000000000000) :=
  checkBlock 9 8 17 0x1290e63087f1cc6192c24398734992212b8486d4ca4c4c90f233fc14143099190606b92a15c24242164a4549584b8526047cbd0b49c247d12715119269096587fc0cfa20e2a3ed0a23c10f1929a146932d8b1d1038aa4a4750ae14087f0c547c0c4c4da930ca428654c58acb0954998a4290f34c041fd9649887c2d2a62c25320fe20265284fa4ccd43082066b239f51d8c84c9fc1f66b319f4871232781849e3f996162ba3a8184c943e81ae3b251f4898c85543c6580a143ed0a358fe3487f98c6b1fc7340cfa2464f4250f3fd0208540b8448e17090d6fb28c557aa925223a4760665a0481af42f50510382c750247442c14bd469864a10382939468f65ea3d0f7dab48181fe468540dc22150f2970310f4183fcc70ba1a06cb25225e611d6833b90a65a070d4253207d8aa1b291159b8619184665e6321e1e435197fa246b08924b1941d0910b332990907b92c54454a73f919fd7ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Impossible (0x8006809000000000000000000000000, 0x551695500082a0000000000000000000) :=
  checkBlock 9 8 18 0x20c1f70335a349908d4750e0eb294c84c94d0708a90932c5828069849b4c6424e67512331891a64e67f5ea8418a7d424a609d4294c897083298b15037c74c685042becd624ac54190970c0c10a62c663acb40883a0c40df60fa690cacb22503a098c44a1c2066b3790f1903ee671d48e070907d8a83089ecc62b412470981a4a42b851a232849c24953a1a50b4258b032364a612424424cac58cb2d3208094d1931c8ccb03e994123229f46f3ed1b15214c61f4329bc8739a248e92f37a124742061709455f66b5eaa41ad7a10542a065ec2c2f50335aa41be06184e68d928a9035aa642bd41410598c560639a35f6ad0979d61221315252186129908acdcde1093aa4a5347a1f0585883c1482c251a13b34c5499708486527523a8d20e4ac90c950785c140f303929294c84765244ccc3fa66023fc879257fa3a8291247a340e68795c2e12bd50885885b852b1d4644ae3a23a857093a142413857a2748ca34bd08f8ab84c32522a06383d040aa8323e4b19468850719aa4a8f2241c66b0111a8ea4b155e887a141130f99a552509dc1c89a0a5715709bc4e90620dc214241c748f4688d10746a1ea11ac815e895b852911ebd11a5ec962a099c7d2b70c3d2b0908cc951e429094aa655293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Impossible (0x108006821000000000000000000000000, 0x55169558000000000000000000000000) :=
  checkBlock 8 8 15 0x3fc9d2a4af21e43d7b2146c9a826cdea924c975e843d364f1cc21f219aaa563290c558890cd4c53484697b510ffa5cd51210abd3148d54a531d232142b310aa98e88f2750f43415353478a98da1b1d46846a4c94a6c818e65491aaf1299a862a3c9a98a54a8c86a1e9b32935485227d5891d4a41bd528511e0e68f54894a1a9b24ca12cc973ecd57b33042a4c15e858c9d63a46410f32a3c9b42aa4a15ec2411e8d10aa93163a829290654551ea95e88e9d48eb151558bec13b0d9a90d17b054d952106509fc87a8c50abc2a4e641547072cc518af46a263e034ce60b4306982a1a8d2a407358a3c0733ba5ca997a8e9a82b16360e64a55f3531423446abe6a26caf5898b45028cea5eca6ba21e7b07f9ad1ab328c328e6b1a29043d91a2356646c51bfc8f2cd625ea4410b4d97c263299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Impossible (0x1008006821000000000000000000000000, 0x155169558000000000000000000000000) :=
  checkBlock 9 9 19 0x12e9504ea4c4192e87a55670b49c243434b8e60ea952764e0ff2710f07fa2a5e570b12e2564e0e67f0e69785a75660fea30a32ccfe0389d65e2f85544a0c7f2ce4e25e50d064307f95acd2585a5d6a143228ca0faa3978fb12612f4f99c3e172554a0440d3612f0b5984bb15461ff0b10aa928d2612b2710e12f0b4a946b324e166751fc21d123ac644965287c2d2e21c438ea9707f94c9d46b50fa09b289fd0a94aa5031d142315fe18aff4a42858a9d8f91949810e973fd0c0fe61a1c7c0e6fb12a973fc9d0f40811fa19fd2b293fc274ffa1a32930fe2872b4a88fc9d434ea056657c140b5a9a050d8c8894d823e4b3328d5218a9d0b58c8a362c348fa083152e9d06592a3c1069d4bad4a121e0b54ecbd0f4b90eb385892aa487acca37f90b07f40a16752a4146654d81fd3a3e9a55208f99841a3d3a3f8faa985c948fa8a7da1e86847a1ea9858f6950af0fb3fa8e4e11232a050d4b936b594805f4b9f7273f8c51fe3e7fa1e450a1a565247abc18cff8c84bc3e164eace0a99061498224be3f8a2cbc7f4952f0b1053785792a6ce612b39c2c10b499fe569b7f820a897dc2c9b4781fc6b85ca486c0c097949fe6681a6d6a22a8903fc96529703fa5c819281fd03254ad0f7fa6c475f61f72f1f70b21eff10f85ca64a8aa3d52032c7d2a4bca4ff12f4b92a318ff270474ea815a89712e934c9ff1907fa4c7f87808797c7fa2cac9a810484bf2f0e67f43e57294bc2d66bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Impossible (0x100008006821040000000000000000000000, 0x1155169558000000000000000000000000) :=
  checkBlock 8 7 13 0x32883a2a4551ca44dcea2073f439e620ef3085c3cce8321e8e90f3a8873face5241c1fea65504199cc2870ce19d2e40d0f1d51922810633b88119c8aa06630652f95e75518195230d22441851c3d13290ae7fbcd36b10891ad03999e610b409fc47502329d56605d58a4419dfe3f8de4b8ca87a2536bd043cd52210ea325caf8da522069b28dfe4d41ac979ac0c2452e43c2c85ca4519668104f214a34d966ffac81473732cd426cde3fc2c0f685a6d0e378fe51bfe8699 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Impossible (0x100008006821000000000000000000000000, 0x1155169558040000000000000000000000) :=
  checkBlock 9 8 15 0xad14609b42c755a54a044750d798ea8d0c579a523aac48d840c3c2c5ff034d82f8a93fa042348595bfd260fe811d42b5263f906b112b8ea06829058d821e6e87cad1513756c0dfe8d5188108151c14103295891b4501cd5a932c4ea11f3720aff46843d2eb326c43d26ad0ff958ff81a8d0254c74c3250c52163a1fe9323d1a454226527fa4c8a8858e8aa8f07f3690244a2a9b5e840d7b330bd469527325282a6c44882c9529244e61b49c8bd2361f2b42dfe935690f1292f6662f62a1526d0aa8d2b64a93099af4e615b358783c91a5511aad0bd90a064a9b5887f1227507f86bcc4353705031995224950f40d36b1579bc18aa92cce61ad2e578579d4bd314fe25e1e2061cd6654cd440d5e0ca7959c94da09e8f1cc9321aaf087c2cff92887a5caf252610e6b132ace8a25d0f28c43cd658ca4850c5548ea429cc4d88d5196642a1eff065112ff468398cb054355e5e810a7b42c8dac9ac935984a4c2651cd63452081cd628d023cfeaf28d1b050835195e4783bbfc732056675135435360eb351cd461cc3fa6c8323d52c598887acc1ccda868a31dc39a348f26e6ab10b340840d1eaf28c4b8e67face6a7508325d0f12e931d5668503b92f2f328e67f91a0e67721a9b0399966a1961a8f58b152299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Impossible (0x408006821000000000000000000000000, 0x101155169558000000000000000000000000) :=
  checkBlock 8 7 14 0x4ad36469cc12b2b39a367f095a2672af08d9b90f4e90b909fe0df37206ff4345095b213c84ea8cad23a037934daad34a4c0f28e9b4309a54256af411ea15e8a19855e1ccaf5984dabc21a614d91ea32b4f28d9c8146933aa844b90f4d946ad040a8d3621eb385a765325073499214787308d39a4d5a04e9ce4e7f0fe9304364e7f1128f9ca35461b4818898ece50d57bec09d87cac13b2b46c6e8a92887a3c4e89d87acc0e67f8da1eaf34824e82a342c43c57a6c7f3d843d7b4585904478e624e7f43d5e4e9666994839a848313b0f43447a1aaf21621f0b3a9264e84ba747346ace6299 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Impossible (0x8006821000000000000000000000000, 0x101555169558000000000000000000000000) :=
  checkBlock 9 9 17 0xfe8d12134a3a3faf4319e6af09197848a4c832bc8f9d854996520e69323d7ab1051cdca2bcd6224f375e8389526126c93c8423d52a3085a4ca926d625ec1e527d0ad8593946859277210757fd2448676859fea94e407f59c2d3a21f0b1e52610b229f4ad21641a1e9d4d94608330a7423c9b3f9467d54ca5622341e43fa6cfa3a91ab103aca61646ab411a9325d5a4782872923a6c973eaa57b25044a3d625e89da162728954a3e3a21ead10f4991ebd2bca300e73754c850f4787309587a167f49844c9c41e4ea1c841f5121f51ea951ac652fb07f4b9461fe9b25ca38e894a5420e76798276920e29d98a0e83106f394a6c948319e5360639b9072944a8d620674d92f295ead40f28d2d42d4f2c509d5896a494b53ca6c4557a62883c9451ad448b1440d6a8aa3a314b53ca6d6321a4813592a3566690234f29730af4254b20f34511ac50954995e4d9be6626a9d1e64a1472712b1d7dac67226c24efb1f52a0fa955981952a6124ea312f858fe975aa041f52a194858fe3ea5c37a6d6abd010f3f9e62a9a9f526329352160ef35498711dc65599a53a5a857becb54a871266952041c52b1d01ccc29d928de22b2122a7f43cfa0af1fe8e419f56a6904dea285c94fa21e7f1941de8e7d5a9e536b1948488369fd364a842a447fa349d5984ea45473913a0735793a599464bd8cff928b11fd2a7d4c4274fe1ff0b599360db3909d3b8bd274c21373139c94478e69558a4d330d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Impossible (0x1008006801200000000000000000000000, 0x55169578000000000000000000000000) :=
  checkBlock 9 8 16 0x17275091a8d1e28d3ae115224b0507741b853a4a41d6330551c7c1d447a760a548752429d2a5c3030b69089d1212567aa1858b90b959c2e3a1215c9d44a91e11f43509670b8295211e8911eaf2cca914390a75c29301de5b2f9ec878f9260e13bd252e0de0de8377a4f1f42c3b90f858b377c140ea77216928189e9ec4190e3ad0c2268a8acbe3ee14e82ac643aa4ae1082c640f745a1bbc8ea1cb60eb1d0839792582bbd273bc7c23a758c92b70a4c8c849cef53828e202e4eb3f82c6491b851f03519252144990b0f12623d0aeb08ec0cfaa354a042768a62a2a8689d23e16918499427315250ae50d31842d3a4ac8d0e12b3d081599425792b40ca386857d1572630a15c9d423d4654972878e9234644b88f51a0495a3e50839abd1f2852a25c49a8d03451de257458fa4a0eeb30a38fa252540a742241de3e75a741de82a1ae902b982881a8caf2a449903519528f01dd8a59d26562465998b4908acbd0541a1e812a63e9d70a341cc8a3e89ed14ce42d2642d0e1de1de8d24e5e87c340ef2fcbcb6878384ce5f3bcfa814b89305585a4e779cc495de46a3c9750840a4c9289387a3d521c293234286ef4a92654ca410b2f8c88acbd27469de4ac3416d260ea8587a060eae111aa991a3d5ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Impossible (0x4000008006801200000000000000000000000, 0x1055169578000000000000000000000000) :=
  checkBlock 9 9 16 0x172af9c88354a3482905468f63a90358823f0546a4e7759a749493b8282d854b851a850ae9baf61608ca0a8d36cdc469628381a3c3be5210f70ae4a947877a0c2a6068f58877c7ca146a8c3842e5425193b0f3b84f4b654a050d087a055a54942b92f854cec28d1a2f5530338416c56cdcaba0e870b08d384a9a5c3d1e4348293587a3c22a694288ab8470c74ea20687c743ac151ab957a4c1292a4b9a5a4d23878b1102ad11e8525e17c5895a8f8582b652479ec4bd6642d732b87a4caf11a051cfd02b98e963038c8276172905998b393ca34476721b49d94ac410a798eaf61a2b44e856b8526126a15e82bd1e5095b3711e569e51b39049c3e1615a51a05df290ad8188d3855f190c54e8e111e70a8d0250851a043ad0f47c2c4e55a57b8526b9829843be3643e462f4e68188aa32830469cc834288781843e4639c55035ea3d52578770ef291031dd1eb1272949730d0779485698a8734847ce68723d73054e82f422ae51b9ca354228486893a870b18cc590c0d2e2a4234ee9d20a4683ba74bd5888ec650f54a3c8591aa120a709314688d508eb43d524150b1dd3ab910b3d82362a82cace620b0b40d0f47894c14b14e8e12430543d155cab5266f03aa3c34a76b254883aa4975e8930e2b90499c53a812a44e8ee24d462bd52b110f5492ebd948bd1de24d625c8935eca61a047a0440a4d0351ae4a9103519522e4a957a34479035188120f2949ac446838a3c735896640859a348f2052e040c0c6f29a4639a3d52bd8c890ac4a91521727751c3c23cf217a8f5492e2573b51c55c27d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Impossible (0x8006801200000000000000000000000, 0x4001055169578000000000000000000000000) :=
  checkBlock 9 9 16 0x39a24112bd8ca3440c9344a5c5e8bd4b91a385260e131882a251a935cabc2250a173218c883039bbd7a81a3c5c8215732f47c862aa909385a064ec9397846a1c46d06e10a2a34b14190f3b8f84a616b10928d8690b103439273713790870cee368f1c21c2892e5060b946a0c3ba4e771f82a740918dce51a9091f23cef5ea8423d524b946106a928e1e112850b19a8ef08f57af4b14aca61a214932f4087af68a5547ac44ac1d502ef23c58c7cee08747cd60649a8c242bd9a90aa904d61e86d352f46a520c70f1d56226a49047c866b030514aa93a9a370f5eabe3221c15f458ca1a40c5b514a111ea38ea35292aa4866a047cd526519551b87ac410f37a4d624b869252710779ac644d5128ca355e21c4d60639a3d52bd80862c2c57893518815c88d28c5195eb93289707354a349d08d5493ab928d12043a8d13372e4548a98d843aa4935cb863e1c31f2bc25d46772f41cd524b94689778b904bc84a3979432a51f2983c541630b448950955e94658bbe525c91b0d1020ab155e90a4982f68a489543b88d48c55621231543448a9ab14a49087b2352e1241566a42c348f48af55e1624557a46a3d52204b10813b90e2fc7c25673589074551e93087236e12c66b0351c66827d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Impossible (0x8006801060000000000000000000000, 0x55169578200000000000000000000000) :=
  checkBlock 9 9 16 0x42a6ca123e508b910aa125e3a7511f3bb843c821613253f8ff12725d430915f1522a8488525dfe1c428cf27f5cc74ea27497ae43c83fa56525cabc1292d87741c7d3a57c250b3fdc29f12e1d48aca64e1d48a9154f83a99c7d4bca632275c22121a4fe8ca7c974282549d86985090429fd2a1072724e1fd0b194fc74ef0a99fe3d8492f23a7fa7c958ab863e810205225cd261e216b947d0a0ca5ccbd5e24e772bc9721447e32579199a831936772be52610ee9d86815f23939dd1f06310f0b3bd0242d72850949dd0225dfe020e4e63979de4fd350b5c9d4083338eee18fa761299081958ee1f53619c42e5e970693ea6c998684b937157084565f0d2528f8456526743a544a443c2e322468584a64425159483dcdc43bbc1a4fa3dabc8586a6c4662a10aef24b0932884a140849265e9b3e90a6910a992368786a5cd611557a443bc94a04ff8a81df2f3e9243e922ff0e1474b23ea063212fa9a042164a18d3f8cbfe12973a8215e70d22a24f0d456520f72b0ffa18f65f1df0f84a5493a840d2653e9420c28721e1e6333e90a698684743dfe9b10e10d34c25193290d125a1c24e10632cc65fe0598d8ec424d221295196174340a5cfebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Impossible (0x8006801020010000000000000000000, 0x55169578240000000000000000000000) :=
  checkBlock 9 8 19 0x5ec94244c612f57cdccb352e5290489ccb99e90f3a8c219c3a984a92149708342ae5262154509742a4c3d92e1232f39ac57b0b162494ea3e8929d5261234d4282fa4e3e11a3ec95290ee1dc914bac57aff0589f51f3b87d579264e53a4d44987325cfa4e973292f44e66a0b9359dcaf4689ace53a3e97a09799946791264e4d21ccfa5c9b4bd09785a7652459282749126a6a8d46409b929f4d6af08da281f68ab18ca52bd3283e9ac1ce72bd102934a82365e6b2747f9d6489df410c2bd10b17293a889991cc31942c343849a06d94a1a9b464e157894c8c8ca5c4d90b438e63b8f6469857a1de9d4650b097c65d648ae423e9d97b845785ca8616285df293a88c97c8cc2cff48c27ab98ca4c4b841bad727f9d443e3e91a740831b984932f9424ed0401661f0b49a067a13628b0f85a464ba04ff30af50a48c3ad0a8143410f40a3ebd3868a86984933fc7f9d44d881043984ce655e87d579060c27350ca52a1d6b94f44f50a930774b8af06397bad0f28d72751fe21654a0c2347332a7c97429263ba749eaf42173da2b8425f4b49942266bd43d1f42ca177a872992c248f88fcdd0f25dfe08d8ca3e7723eaf398774e9191338c91f465ff35274ea1d64509e2fa3448d1abd122751529d4282f51b1b039abcbd94a6d2b0124a09f9b907277087727c46e02734681dc85488e65310a12e652e4ee39c6c9f036a14ca7b5783fde7190ff9cc24690ef2be6eeb0e619d2e2168284a457a0cf0f13ee1244a30911b49e518ee8d09f7588528d72a11013486b709291c28ca3694cd451a54ca28d7239abcea1cc1cc83279469f03d8834fc25319ebbc1b53e1074b338e6e14e89b12584a1448a5d1f12585a744890b4293a70ae52705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Impossible (0x1008006801420000000000000000000000, 0x55169578240010000000000000000000) :=
  checkBlock 8 8 14 0x12f4a984284979fa1c489ec48850a44fe30a3423a613a847e7a654aa0a43c3f89798e1625e5f70cac2467f308f66510e0aa428853294c309ecfe9b14308d2da1f2f30a5e8a810154653094c7b3f8e60fe751546509b959de7d4b8871273d90e7f12e7d0fa8a9d43a8fe1d6870fe9716ce60ae4f616873298421e6195870cacb610b33984ca087cbcc30b4ba052a26ca191f828ea4aa4a7f1253f877a1c97349cd43290234814bbbc9a24c185370f077a048d214c249a5cc612f27465018e88abbc4ae2a9594c341c2952d843c2c184ee27a6c7f8783f9f44164a8a83acae334312a4291a1228d10b469c28c9d4810aa933e887a6c24c2ce130cbd2eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Impossible (0x1008006801020000000000000000000000, 0x55169578640010000000000000000000) :=
  checkBlock 9 10 16 0x2166125d269d2bc0fe9d49822a653fa7d5e9509392f55a1a1613f0b92885a1c935c9dea10839389f0619ea549d7789d5486107f4eaa44f854a74953fa6d263ba0494849ca5528a84dc344f9cd0a2570b1334ae16ff0933e892c2d42b93a823e754fae4950615492a9323212f192e67a24c9b25cc60ff1907f4d93e5319c9743810e7f298b64ba7c933aa15031d0ca4a90a185152570d0533f9268aae4ff31891c7c772850e10a5ca048cc048697213701126a92e69a6321628cda4a86d1ad72399d41ccee26c971cca92e50a21eff2e542878ea3404f8fe8d8a92f43031a6c974097319958929fc50d069f25c95c3e160a346c9c85a4e04ba4e62779fd3a2468d12922a42755c9ff43075949fe5cc95420ee831471948c10f42a06a628d7214b4fcf53aef1df251fe8ca524a4ff2981ed0a951fe5ca84a28a1948655c9fe9f3f87f973150ff4fa15261de8110a0a63295cff46885499fc11a6541859298244e27b053918b67f95a7d3b438f80eb434a92f291de8d24c2152602d9c5263fd751ab957c143e892bfc81468aa9d53a3fc3f8f64a4ea95122125399fc39ca495bfcb641a7c2525b3d9063f86522a77468206965b20d3e4542dc15233fd293aa763e25425492aa4973f8234ff1525d3e1154f94e3e81046c567e52d3e4a63e9d09ccad25464b64652eff498184a28d0934aca55ee1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Impossible (0x8006801020000004000000000000000, 0x1055169578240010000000000000000000) :=
  checkBlock 8 7 16 0x8109d79ac4bd21642d7b252e44d8ca2f5de1629b03b9e5625ca4caf12e4daf64b2904baf51d0b18e9e6925c812e9b42cef4e972810929fc87a6cd21e4184fe3bc5526b12bc22a935883c9551526d2a136814baf6530d0b93f826d7a5ccdc5c9531f252137295e9525ca3f258ab841cd621850e0e68d21e918f2b14d8814b81de8d2f8ee43a8e3e1fc3cd1a9710d07f2abfc813083fcff258aac4b94982a66a03fc6de7418a83bcc74186a355e4282362a3ac6c2362a9303fac4ca1ccaf46a6c4d4ea928469fc6b1d50e11a6b2168a9d5de975ec641d63a23a9b4651a1dc932a56224c952848d25c214d29b4657b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Impossible (0x8006801020000000000000000000000, 0x1055169578240010004000000000000000) :=
  checkBlock 9 9 16 0x24c9aa3a1631b9481d485409729385c64ff024e33418f88108dbad5e49a344aac4c6162959482c4f29726c9512b295ec341d4852a63a10d9a8e4ff4688d26ca14a4954757b0113e27c07f43a34758ea142a4fe2153e7581ee3a81878384b19cd0dfe93054cd51aaf04297d5a5788508d2168aef1030f0feff4daf6321fca30fe870674083a8b69d2b52657ca44e91a3fe3e0ef2949ac4579262a485a4ca30a93fabd1ae121e1fdfe859c25783fa0457a3536bd8a81de85a76528112621f1d4d6728d08d274ee0d29d23526b10853c83fa048d4daf61a3842b9724ece44663a5ca1413a699c8790da699487f0fe8d24c855ca844866e1fea1234933c9c20fe871422053a7394c7c1a50a0755ca15260798c9d451c6c1a6730d0eab946abc85a46204fe10f9cc754210a9cc7526bd828812a4b912e25d5a0ff4bc750a12b3acfe978a2cac7b87a0442e3a28a8e9c32b10b0ba4bfcb94988d57c641fd2646d5e2a50e27426ca94e8ad2e4ea932be52054a76529347d6208a792148d21e21536469a57a0eebd08d5ea6c8584dd0dfe5ca4c2bc933faa4a370c544084da4c26e3a9ace51a0f33958842c7421536695e81a4553bd3a811261a53a32ac4bd94c34c325 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Impossible (0x8006801108000000000000000000000, 0x55169578220000000000000000000000) :=
  checkBlock 8 8 14 0x1092331d318b2750909d4e24763256c14a9099cdc909bc2068794e3a59428214eb0f5682261e4962a8554b84146fb3a85494c3a9d654c8d030e13fa8d123ec16ce23edc28911d1f705388fb40dc2ad2a5269f084a84ee1531d1521531d84a0b233f88aaa445454b8450c14a68d8c6479fc753982261af30f386c740bf2b84a1b0523a4960a4651d84879c6442c7505868426574520a918a98c2462a3981bd23151ccbe08937a2a5b07148c0c7f29a7c20687a163a216121c30f8aaa5268d07346a5e4f82872731a320fe4d0a3a1a32465d6750453ea26474d0ef22ca6120933188d79a15291deb586846a1407332a2485778a3708734691411aeb42c360a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Impossible (0x8006801008010800000000000000000, 0x55169578320000000000000000000000) :=
  checkBlock 8 9 14 0x1267b07549cbc24a3e9d4061329ecdb359bc0c15335919262a2750655491a958d81ecd63091a122399f5633511a08d29cd4fa489d633012864bc1edde54c3e528c89b384235c294c941c2732a4ca3e9123a8449951b4d91c242251a1627d1369392858c9412e7d998e681a0335328779948d4ac344b8359ec4dcf7190738d83994c89466467f026eeb9c9a491918e6ef23291926e11f84b98c1c2699c880d74bd4d83f9a41feba849b42349ebd3d82f4d27f244c72303acdd230324e8f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Impossible (0x8006801008000800000000000000000, 0x55169578320010000000000000000000) :=
  checkBlock 9 8 16 0x26c1019d94536851f4892b44495a04294e0333495093ee3a7510f4287f10a9b7da13050214a930c961e12a1465181c75090ad0da85254a98ec3df6e107d8aa124661a0fb9dc54464c7099181133b86a02614640ee752a4898ca2a7d9a8952a4425524aa4c26681c051212a79202895184d9e422a2480aa5273b10f3f834c951930899c04fa2330d8498c2671b80a128c9d63a2073707f214c224c22984f3391352aa3b190a2d0c36c664709092a3b37147232ba12fb8282a4ff230a38dc1424e970f07b8e9192a62a06d348f339829841cc87a8e5e0a3a6e4b4591c2428e6e044d16464bcbe1281a1e21e12a613cce4892a49189797c25038ebedc28d0951961a1192b8f679048cb31543d467504dc54e13c95221ee18ca364a0a39bca40caa91de7728e532523a26a53137a3a6c24a6199bbe530d25e1233724b2381a1e0ef1522b0d0c6a994c64819464d4b62a61e48c112732470311aa99a99481a4667013e8519d4950a98ea1f0108d3be4a24d2b0d246153379d9430573ca8ca91464d9df0f48e53157dac41a50a10a59105469e5260d29b384384ea8d56824e3b0f24287c5552254a908554a331d049c950d22cbc26c464a931c752f9981d4858ec64e12a529415270f0850ca7f5491a1127b1128d1d6320ea4292a54d8603238489721e931622c55221a9b3bca98487524c91952b18c8d429816e2b23318e67722a81a1e4963a146469782ac749ac650d4560216c97063a3c8d0f0892d8e64bcbe128d3e89b1de4dc54a90918a8a90853591b1d99a1e3bce10f2a926e46531233d95241490a3a89425370310970832ac5522a49b12570953094365e73044c251a05742c24894d80d72f42c248ec55520a987a071d70a4df6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Impossible (0x4008006801008000000000000000000000, 0x55169578320000800000000000000000) :=
  checkBlock 9 7 17 0x1a4ef13397c24c60d301505e68d0f33be328488c9acef4b8794243cc9a4262b1949a52bd0658c8fb0772cad4207353192f5e9152d5e719489290d3352351949ac41fc0da6b94962732290a07336ca41039ac64c694ac4ca9920a0795aa45035e8b54c848c14bd2642569fa096a20a8d4cbccf61f41f7013ba341626d3ea64e6101829e63ea348a81ee52653e83f9ed6ab112932a0a5aa65462f4414855e9624cc643c89f7997a3ee0a20aa339a352689044bed3e0fb3510f3ba4e3adde498733f9143fa7d3206f21ccc1fd32733cc49e6610199933398d837ce4997998c44a4d7a2023eca4224e2931279992613395cd5278d9e6633bd62087cacc281c6c124fe58bcc20299424c63c9cc4acc613f2b194fea30bd3ca4c498e6147053ccbd3ca251a950185632903e994b594a641fcc21bce65a90abd9989901f64ab12549f948892023e8379f48d999257a7318c4288a92b2918d620ae31cec73468fb424244ae895e9329397a061b47f08d378893e9332b0369f652fb01dcacde24b05469f69324a1228d829f6273354164f033d88482a9e63a9a98c494f30520a890630653d9dc733087b1ccfe9905aa241e4ba7d9489288ad1cef3e8655a9e4c61f418c6e1f4ee65494b54cac546475212d45aa5c0899dc5424c8937af4b1a09194c858c54589f56b2f20a5151a4892a11a6f25cfa06f8caf44bac56a4ccac588b1504bd8c9322d44d6321563a8d0489a67239af4993785e963014bccde69b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Impossible (0x8006801008000000200000000000000, 0x4055169578320000800000000000000000) :=
  checkBlock 9 9 15 0x934484864e8fbce323844d8fb239284daf5f71512331818646634ca3a13397a469b09b91c64ef5e8496569b25428d3644cbd2370c2411a4ccd632475352663e2669ac7447666b12665f0123244919226560a126d4c4d92a499132b050cad372384826c9524e121466124cf244cac08d95a6e123cc8df622484c8c51c7d274cc1421451c941627b4dcd6322472517afb0fa8184dc8df692c841e4891d51a07d31a6c932256270a8e2a47c8ccbd150a322afb5897a07d51c6533231338cc76022845ea24950694291a2b52128d2725049ce442927213484993e9b2b449a54bd3c828d1a70a4cbd44bec48e020c74536849cc4e151a660b37030ab64a0fe3b22a80aa4de153150a3013e854c642a6028aa242a62a80a55620e13086f448ef3ea5c378fa955e83ea8c3fc141ae5e466462351982c05331b08ca2413651ac632779f42b5261529b3f947250b15183f9469b2a4ef9587d2a64693bee2a0533fa6c3ea643857a8904da257a24a7d225326509950912709d40ea474c9c21fc4c9f4571c2935e87f24d3e958487d03b9f5622a57a7d9540a39aa249b58828cfb190bd8ca6ca94c9941467d8c9d448e6a4da56020bd56a5c1bd7a80a54891354644664aad958953ccad8fa4c0ca7b3681fc9ba6ebb234651b80836a6c9549a660b29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Impossible (0x200008006801008000000000000000000000, 0x4055169578320000800200000000000000) :=
  checkBlock 8 7 14 0x54a24319462245aa640ea5a9f57a709ec2b4899aa360719048af5122328d9284684d70a5289255330503d9f6a20974accd7a58a0a5144a4fe8cc14a94cc043e84ac54913f850d05253d82b64a615188087507b81ad481bcd158ca4440d6a3e875c654654a244a4ee955887b055514858ca2a7d049e2a819f632b50809dcc6952a57a5703bac52240532202b11fc58a64b54a90312b05404133054a831c0d2ebd35879ab40da6b2c6322f45ec150144a64f60db194040f27b44922b141440cfa405193ba654665 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Impossible (0x8006801008000000000000000000000, 0x204055169578320000800200000000000000) :=
  checkBlock 9 8 18 0x4bca312e5187b234b14d95a44827cd69b092a6c995aa427b0633da8e4703028ca261a09031228d11b252d5c224a7dc8c4493624492a6cc62429b70c640fa634daa5631503d83dc0d467d22afb5887dc8d355e81ed1b1f11a518b12351228e35cd52f4dc65330111a1034d935124a84651a6113e232614692ead928429ac1d53e5eab49520213f393864626c0aa3c9eca3a1a7e42897d8709eca314695048dc26d3d84f9e44946e7b1230335848d1a4f9bc7b44a6d33050775a8da48c1fdf6a34f9525097a10537a24b501c62ab51bd121f70101ec9f432a646319e7153eac424e633e9120fa1856a5399af5361e644a6c3844164e70becb53ba8c06f44a6e2a80ac41dc9b31af52a20226d198a9f4154da5e89b09ba1af51982a247d9194151544ab4112bd808fb82844d0ca926e124dd0f8aa552622aa91e6ad0fe798fb05b849d5469510525ca9a08a32863d87f51c14e17d826ca74307f26e0b231153fa8e12891c23f8939fcc6212634b8f6092c24fa979ac1a4fa40509549fc05494cdf094668289212246614495a7b4daf44d94612e54a6c519f6027d87d83e91546892544d422677212981523327cfe31d0c3789f3f94c9aa427b9181ee56b579921225469b8aac43194626b0f1e61e66da2c66022626106128cee26d3e950d2898284a9121846d51bbc095d14959dd250eea33d984184d68922a6ca984a64cb29 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Impossible (0x8006801000300000000000000000000, 0x55169578228000000000000000000000) :=
  checkBlock 8 8 12 0x7b778978ea1c7f822b150e18a54a1e3a8d03ad8a73a29fe1732726c24d724b9148794a644d52625c44cd4c58e8448a93ec7c15512255531d468951378fa1f354cc04308b912f29484ea11d3aca4792e5264681cd725d0c29d10325e861cc97629d43f8ea44a4c48e7243d23478750399fe8a6d4e823e066d43dfe8d84811f0390d0c20e6d2467f3988ea250947a35f6043c3cc24bbfc10f093d875cc50921d1a7304562ae53305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Impossible (0x8006801000202000000000000000000, 0x55169578228100000000000000000000) :=
  checkBlock 9 8 17 0x5cc3c23e5e5c82e5e67581c644a8a94648946c044a843d1e5511295469630d08d3c8456869dbfc46a3254c0e6e2a61e105456527123423672476071911a40aa55a04ece60a1524540ab41c25b23b034f9d5722c48d13a4696c466670f043cee813aae42a652046a3e3a751fe8e963298c8712360a43c3fceb191395ca330570ab4c3250399fd6208958d0441d7221eb13fa6b298a91a11212a7946c7529103454aab180847a2445652b908aae48e4551e4392e067454963a81073289024788f3a9e68d22a4542aa2b2940cf37f8470da5f08e7f399020ff8aca51eb18c89711e3992f072e447c0c588b1478e60f71d3a83feba6125e4b19016632ff9b85c97c8f8382cac490ae64b15709f405b3ac1d2b4092e1033aae41d63e898283aae409f2da05721d513058c95217c4563231bfc40c75a684abfd531d2324ac409ff1f44c151a04fc1e52495ff5f094cfcbe40d1e11319495fe5b0813fcfa9702048f8ec1d33a9a4a2a6570f70c243fc2f9ce32495c23f88cb847f4b8384ea97448829fc753857221b371030f4aa641030910747816d7281484b14fc565212183a3c9082e66f218a847a24ad818f24ba7e0a0994ac35090f250cb94090d58c545c895c5502455631d13e173434852b83c14973f88691d4fa5421b1d29a3c4363a4760a8911d4168b094684752a569cc5889dc751a8f2e5520f70f15a4492b2670f424a92e64a1132909f81a1eb923cea0719c90f4dd1e4098427e0e732a5034ac740eab9838819ec4b89ba24ad81a7e4207395d15372420e69f2055ab98ec15c2fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Impossible (0x208006801000280000000000000000000, 0x55169578228102000000000000000000) :=
  checkBlock 8 7 18 0x28ae53b0513a2327547ac42a817343389d63254a044de3254a343fd3a21c1fe8d8c972752a4c58e820ceab922413f44a048f3fe871909d3b91223c9fa2525a180b74340ae4205727f91e898c9c423d124e8897fa342364a13b259ea8e98a720b6ff2e48f046a74a62757283a1b160a23a751068f274ff70c24153155883156246c34314eab98e884a7440a24b90b94082e4ea652124897229a24ad90a4a2e456a742b8be3ba264e71086a267284a344682e4ea912764208941ae612c5828172ad2260b211075c9531d70bec2f89d4192a1065cc65c25484ea0c9b89a7b1092461a5c842501249953a77083588ea0ca832567e7362a644096208cab63a75232b138856a041378aa3a5b43906b9041ae62a9d2c5c22644a8774c9ec3853a86a0d8ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Impossible (0x208006801000200000000000000000000, 0x55169578228182000000000000000000) :=
  checkBlock 9 8 17 0x105082a25321330546c644660a23ab570844c1532b91724260a5484568282cdc79a3a82c351a21b255891d20b192a40c579cdcfab11524158a4161a4193a5ca647e2130520b1908a415350654e9ed8a9911b3a9e615420e6a8eb147eb13b8829324143da6512205053ac6444aa48d43884c1419c732281f63686a1cb68d044cde3286820e6b19435e6224b90489ee3284b148d82a64bf1f0e64cd0949429a34ce1c2b1464ee2b404c91b3133a6e4b0d38416325989c3150fa1ed3223415a3e9551b250319351a1cd623da64ce5a88943c666e08cc260a670ee3db8426e99b14e620b1f18b191c2204fa8933a3426f193e9313bac42331d5a93a0a0c556ae15c83d91a7d102b544a1cb626c4a936810ad2f8fa4da349905aab662496122d63275046c761a10226ae14c9151d04c934be8d8ca24929193e9254ce120e63d9148d4cb140798acee4a0ef194c89b2248d9dd6ab14bbfc4189d1124ec260a13a451d48ea47097087da2444a6c2475384a83191120b992cfd338c91554c7448e127d85cbec951f5158eb850218418a4e99466530fb1f512308ea6308ec64a992870a0a3ad4e1248d1d7d95c1127d8c831537254652eff20a1e4be0c32320c8aaa49608ebee0a89314611392a5f684c54c607998c151d0ca86c240f3394260a8e9c2fb2b87d0fa096674ce12977f9348708ab851d3c83ea1ce18c84660a70bfe121253a0e6611fe7d0fa87212e105f7dc1512125989c2611c28c9f424b057fc258a5b4691923216e3a918464eb377f818b159d8ea54cc51d464c325384406760ee533a8a0c8cc6202a90a980b14112759ac647e7f822b418ec1c48e8319709f41de2a22a9b2a63a70bed628f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Impossible (0x800008006801000200000800000000000000, 0x255169578228102000000000000000000) :=
  checkBlock 8 7 15 0x2884552a514fc24474fa4762a4a44148393c244ead53e75094a54c2398a0c244c6130523a82a12839380bd132923a7524f0545413f079483ae528730a2ab58c8496127349c13a7384c151577a0420c1d62a9d928628754e9647908a91d02893e88e9294761b2703aa7479a487d4491b8cc556ab110624eb54151258a1e0c2b52743e81ce470904acae530d4147e7f9141273e914b586a02b10b920e4e12a8339a7cfe4e44a4fa5ca4f0d24e073a6ca52a9296b0924a29b53849220e74d5cc15de43420e0b27404162651f466107014f90d254f27310f8da127f8849f5724510f1e4ca39a1c87832a7c7b80a4a8482cc250182a758a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Impossible (0x8006801000200000800000000000000, 0x800255169578228102000000000000000000) :=
  checkBlock 9 10 16 0x115949545cb144a6321fc254897d96b298a92e9f0fa5a8879f4898e843dff2b48e122548916b19122448973ac253ee103dd14fa03ea1cc2b99282574530c3d6a107a8a54b90b925e321f64eb58680fb1b8ca4e77d04275de7f9ec3f883955f65aa7e2a10f7dc54970614aa6c8492b3f8891094a8b95a9fd3f270f3a28ad92827e472709595652975ac663a0fb4fcac0f72f25cc30f0fa3fc3aab64a1ed6b19091d14ff3089d254e65a8489d4894bc25c28101f52f358da524e5722d5412460e18a6107d2047322a5dfe11b39a549d097bfe3225e36c58082d5123aa0410675a6ae470887b858a5aa74514b540892934b54e81d4b58cd3573231254ad2eff8484a66a4509f0faef92a741fe611ecc624e94914fe951124e9319a887bac504c2b994ad4ab8f64893a4cdfe1d71b42682282632466ac586a6425c8f3a8399f5121842d52e8123c504fa9289395d6b072360b6613e92e4cbfe3207394c949487d4ca741f71d3c93226522c50fa0f29b26299308892052eb58687d1d42443c9f4e64b83e9cd32c58091b48c3be36878949542a9d41029b8c9f6467fc940ea8f9181f5372309b83cad2794bec226364093a0f2449fc9f94ad62ab1062984ea43411597897c3c977f91e6194a6c3ec5ac54ae9784be1e93984974563ae140843cff629363fd0f829145258a1fe9b04bd367280b161a70cbd3227410d948276729582bee4e172755a9c4127839d49d7da2a03aa0d724ac556ae1264112fb8285cad4fb7084c49b0540532c54f90f20f1b097838fa8f0b51f66a112413889d0b5319e47fa65360634d92279224244ca9962c3447820d8a994bc0483894cbc4bbfc9f9284a61e9b315f609b94a0c7d0ff4d9e4895ac55633b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Impossible (0x8006801000200000000000000000000, 0x255169578228102000800000000000000) :=
  checkBlock 8 8 16 0x6d0ea4356a54a2425673229068d0469851218aa941972990399c58a568ff548c503cd8a738ca1a3a9f52510d44ad5620fb0d112b924a5a8449ee0aef2343e906c5106a94c99c21f094482865f22c14289f483468ea18aa913a2756a46a2454a0cb94c9fc132892b4f620ab93985a9ee6e13289314265120cb092d5727f03aae612569ce464a4a90714693a1cc9d2a42a653430c5399532329c244261a4093a9912993ad5069f0f61ec3dad51218a73044bfe861ff094a9ed1a11a077d0d027fc16129296a232f308144ad52558c54ce22416b290e71d44a048a9d44151210982d0cf6ef0a1c260a3e96ac51437f93a8687fc24fa5681ff0544c24da8d43882a1c3153a83234474226867fc14758a84a972750ea4ae0ac539c242e5062c5de62ad53e5b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Impossible (0x8006801040080000000000000000000, 0x55169578228200000000000000000000) :=
  checkBlock 9 8 15 0x8fc9c20e779381725b439d442cc5aba5e818ac8c1c2b93162a3161a11993c1c8c840ae5c23fc563ef30464b63ca050d8e820632c52e50d4c8792129d4dcb926e4e91d46572f370c0c22aad4263e4244eb143150285102316131f918ad1294a91556c7de6508992c4e11197f9024eab4a10e1349321fee18486b8cb16067b18a48cf33f886c0c7710943522c51fd320c58ca52651fc0ef032158aff708329fe7b0ff819dc7f58a6c26c3a87f26d6277948949d41953a5ca661231426e5279ac61a47c0c58ecf63f094350b1233b9421631910b0922b238f9ec708137159da3f290b99da3ee13b90b0708547e2a0e1204871f83bcc761c25b1c23857258c0c8513a1072d9c6525c8792041e5731f2740f2752757303215c31505ca84813a840a5c7f2753206d8fa752970c268642c21329212b93a9195896c21a5c9c63e4f21b27215d683 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Impossible (0x8006801100080000000000000000000, 0x55169578268200000000000000000000) :=
  checkBlock 9 9 16 0x10d424ee5494c1e4862643f91a62c240ff299291d84c54ee12f37c54a98fc8c2d85b468ee4092218b0d9990d0c548c1532f30ea0c52dc153a548246462d944a98489294c273056291d7096df613a911b53303046c56464761227532014cd709289e68d38447a658a079c151546922652661358a5f046d2ca2144de5482325146cbe6622b1923a82b1446baca991c2407f949dcd64e909628919ddd6998f835c55250ea13d409d6127dc749908598b2584862c24fb48c14e1109439e670aa6060479b65275028a3682c509fc84ea1d4692345162c154273046c55053b8735081dd3a8d1d42166296d214ec16061cc7f18aa11dc18a813493a2427523543253794310d4751a40a0a949dc1950e0a2758e848ca2a194e0b0308d1758a3681b63a510db293aa86120709b42760a709532129c0c1d60a414829d60ea17d84268ac5216eb03160b25819d69d1293b9428593a7f4ca0c1298a9c48aa070b4e88d1d4a93f846b844e8b6488ff1507386846ced3b051d44687f4e88d3862a11aa10593aab44cd5a8f39870955532537871094a74e2398418a69d24616042e525b40c54fe752a412f8ad0475288959143f8e68182a3612454908918a89181c1420a9d1ec2c8e90b4762a8d11d81b844265e13a4696c82a460e11b0545503569cc3a94322a539582534341c5473839fdf693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Impossible (0x8006801000080000000000000000000, 0x55169578368200000000000000000000) :=
  checkBlock 9 8 17 0x94c943cd2685099bccde7da12c513a4963e07dc24db25499032530907da4d3685079c5485379f6c58ea0449827606730e69347892a4d4209336a3c1d709a0a75068d1079289b23c8942820683329129d1123fa34850fe23527258a9154942364a931123fd364193a8584b844951981813b1f759940cb2584a1506039996066b4d9032148fa330149442c258a990a9858949c2930f38e9c3038c8930938587fc7607190eb1504a647572884996d0a2041cdde75252479fe9336890a14930e6ef4ec1494836c74553a8778a885a4c12e754990b197089d08d509cc10a711cc9babc8c1ae728cc0c2d84b9ddc24d91a93829be4a054c2ce64ba4c4851e54c0c4841274390ca67681c544d8469ac9b918e609dc84d2272697091a5b0e1484d27349823e3a6d0a21024e9ee8624d364ec1ee868970c8607057dab41d51e24cfe26c1527381a3c7f32839a3cad0734091e772d88c9b41ce527503499652a9081c34b2949529d4188a9945525441865489154e9294a94441d034a90323ec58c81073b3293a691dc4ea4c4891e153314e92b038ab845683aa3cad8187740d360734d91e5525270a55273303fc54d28f88aa74a949881a3c9313641bbc2751ead289191dcea0a941ced1f12e9370c94de1bc22b212da0c253152d92e122c5254e1398979d9dc1ce0e2744a4e69586a02243294ec918aa4c047a453654c56461c254a3c254c59cc363b037d8730f37f8e71f0893683acd523030c526b038c8418833b9fc3fcee41b163f011060e641ce44ec9480b14d21370107f22862c7e027325cee18a315225181c3532b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Impossible (0x8006801410000000000000000000000, 0x55169578228280000000000000000000) :=
  checkBlock 8 8 17 0x44a548f2d4398931ce5e2251e0a74340e0e23dde0ce93c849106f4086f47c1cef3e88f0819bcce3fc8f548e67d204ad2364a0de87881a5c7347c85f60671fe7f25e87295ac5420f5f23cefa089ace61e0ca4f1cd0f20e998a987cd411e9111e7f1cc67153e885a1e654c804fa195d124cca43cea2ff43d6a0fe7107f32a041c4ce8d03299c7341d1a47502475526f1de11e513f83795c7323c81195527d03fd1e8a778548da6523c733ea64264ca7fad64b1907f9566a1230f4a87f8479bd520ce8f328693b91b35255153e84dccb354c894a5450d1f157dc041f677488950c293194b53ccfe11948c548c9948aa550246444889348693f92339778929bcfb0c20923b378196026f47844849399bccf3302460e63378224d2489bd1f033cc19d124aad52f0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Impossible (0x8006801010000000000000000000000, 0x55169578628280000000000000000000) :=
  checkBlock 9 10 17 0x22a3be461f7150fb9092287c8d1e7993c2d61e0c59992e0211e419bc41a43250484fa57278de3cdfe41ad62a3cc6f20c23cf241cc40fb33929215abbe1a671153190603cc9e6332a256a37a5c25277c9d0fb1887c640ef349f4952765225f41244c60e68f19cb53bd330d99819e2a63384990e1348c639a3c9d0958080fe691e48a43d3a5696b258aca6461cc3e932869fc4651522bfde610f4bc0419dde0b54bbbc234c54ba3cc70d08aad61e7790f47c8c1295aa4b15474318ce4cc365e12f0f1be0e8310625dfef39d9dc455253381ccd3154e80e6a79f6320913398c709a62b37048a5c9dc1cc64c5330d37848d327b18c7da5c4cd25919f65709bc55c24c834d0462a5e76232632664a6f47825e733b06f98a6416ae13ce631524b19475ff03092a74ce1cc9927607936cdd0f92886a5532677f854a744cc2562aff708692a53a670aa1327d2b48d1b64a4a9ccde1e4a90774e8929e43798c774699c15a51948de319320de7dc84aa73478790ff22aa49906d9287da64e63ec478737da1f293cc959de2a7d10d039ca5f715348145f71554a748a87daa49987a54fe93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Impossible (0x8006801040000000000000000000000, 0x55169578238280000000000000000000) :=
  checkBlock 7 10 13 0xf3090d3cde87c344c606ff13a3fd0a4251d46606e106f0779aa4aff81850a0692bfe12106670633383dbad06773cc84a150386a6419d321f512878a3a24839fc37a1f330893f92383a1e107939ac3f93d938a198d2e898499652044c25de3799c1126333a5c19cd24c9fc4752f0311207d359bc7f8cbce1a0fe4483f818d12674bc36672924a11285033c35129799a070910a04b85d0cf344c65febd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Impossible (0x8006801000000000000000000000000, 0x55169578278280000000000000000000) :=
  checkBlock 9 10 16 0x2533323a107369fc619484c9b469234ff92c241fe8612137cac49bec0f661224df3704c9127b3781c64a4c9b4553f9df293980577d9326d2449e39a2414e4643d264b8e67f47884c750f7fc1479892a132347849606617f83ec543f93a85708a10ab251f6850999f7294a91e11e85252953fe1210f4a9bd258ab85260924f25d0f042d3a7f23e120697d9fe2a930d20e27f0713fa3d261ff033e87dc0e2a11f036288710f47c24fb42c7424e4a127258a891c548a87f4e9ff0911efb42b85021f44c4da93047cce17031194989ac3cd301026c95266290a2072543c937fc25320d21f6326507d8c81adf66d12f32cf6132507f8483187f349964612f35c2501225f6850379c47d2290a2468525cff150938790f0999ecd423e0647527258c92146442c76020c2e10fb0e66f06f9e9f68fa0a5f2143e2b37012e7d85c666a1f412f0b41cfa8ec641bdd6878fe0fe351041f68f358fe65368ef41d430992887a1c425021ccfa7f07da3cce3f90249cfb399bc07322a26423fa5e2b29099c7602266324643ec750a06f498933fa1f19085d7cda126613f89787c264a0fe87c962aff5eaa45e854a54de40c40cc28d0818791e9308f87af6323fd0f21e23270a143690246af51f2311e455197fc0c06933a1e0a9d0ff234ce21e6747a4c818bd4b840d0f054e8e60694e9b47117a8d082cf4da469cd266f023d27298c80e66d3ae726946422a3424e5211f038ca060a214692a442a3423d0a93708429a44760b2926e94b857a61928850934aca44088f42aa487848c939dca50246847aa41ccde7791e87ca57b1512a04391ced034091504799e4639ca57a26e730399b4d28f49c15f6ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Impossible (0x608014801000000000000000000000000, 0x5516b550000000000000000000000000) :=
  checkBlock 9 8 18 0x4ec4889563a36af0bb4792b9d88f1d49f8c813e9b32a3c8d25485c6c4f92aff44ac414d24a6cb328e6e2322be727b63840ab477accc78580819ba6e324e656a334c959158f851a74758cacdfe2427713a20576ad12313b2b7fa8c244a6638ff3a976b34387facc1ecdaaf28c9589d5988f48d0b3fcda3fc8f40ab4166bb9b89d958bb2ce160db2b7f97c1ff2b519760da9d5995e754988f3fc85a3a10b4093a47cf4da4ae429326ca18f6af143409434e848cde1647c36cadfeb303dcdd0209363a865b18aff95a8d3f09084ab5361ed5e236af51826d5e3791e7b58815e6d0daa3479721bc4dcb951a3c4aabe433b17616223aad274b15dd5c469625ca8c7b47812aa339cdcb957c8d2628c1b4a3479731d0975689d24f390899b844cdd1e2253a2569320d73439dc853efb047dfed34f89a9243ec7fc6e7298a3a8c9b536047a4c9f9b9b55e04f9edfe4da174324685c6c102751e89ec248ca6aff1fea1c6cda07f9ae728c9b4814ea45665c84a84a9e5369309d49ae423e2131f3be467b20d3a48c3dabd0b47d268dacd8e0639ec26e9ed7cf66777c8c8e82249591cdd5e93025d030993a329f09ccad1b26e322568cce53108926cce8d91bfd469918e1de673d8274df3d0b377b1e160f6c70206327b3ca8cb37f8b30de8f166ff58858a452128c28e7eef0b334e9f0b09951922ff43847c7485a44ff28c7faccad0859bce65191e7fa543791e8589b09b3391e691fe5788ccdcc27b42d0a24637c750b4ab1d2603dc7d8e90a4cd323a5c91d6393a4889b98e6f1a631d36811062251e26d8e5ca4e433b095d5da64ec69a45434dc69b1d0223b2b0c78ccdd270b0f2136994887b63bfd3ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Impossible (0x408014801000000000000000000000000, 0x25516b550000000000000000000000000) :=
  checkBlock 9 8 15 0x102243234dbec4952185aec256a769b1c9b98e48490a0c637d8891feb1091478916393aa769a7c6380b177ce6469b1061132151a7df63fc26d46c70ff9292b7d9329f699767713e21c9f0734a81cd030b4f98ea74d843d0ea70994e8fb425029f2e442c133592587340a7d4ec76984d95b0b5da142645f88197a7c8717eff04bbfd331b03d98e9d2561221d4e11963a567b07b339cd33235984d484c8d66909ec63bfc2666a1430a7a2cbe57094083da644d67695a9c814e897cad3b6389dcd5fe9f69c7c21ea74093a0ff1d7d90b13247612812c49d698d32170928c85887c2d029b91ea707591844a1676fb90829ce66f4540ad3993a4dabc244ecde2e47353a4b210894a8ff92828d032b8490b0be39a048f53b4c519720e7458e89d0a69721642fb4f89294e4c84a8db094e8a7265721b5ff2b115919fe4b9771f5981ce4a9f26e9189b4ae1e11d42932534783ca54910798ca153ea72fc496728aacca310790891c244aa65464d93e23f2b24243c6f95cec9b07995a7c8793e47c2d4ed363a4c4852a08f36899639772313246c1d58e8ac2436a86194c75fa6646b33d82c6572322a48411a5b959361d48d3db1e46b32ed2612c931721cc83378839cc25d732149bed3eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Impossible (0x1088014801000000000000000000000000, 0x45516b550000000000000000000000000) :=
  checkBlock 9 10 16 0x54c948c85398c21e635495a6127e4a4a915246a4c95336382b4c34308931a149994f50e532595af45382153656aa64a286752551509b92aa58e039a548595d1425685a2c65151362048792399d254353c957a930112a7aac7d0a3a8a929e2a0493091b2322b194ad3604a99d1a43c8c9c9154dc652b51c0c06146ab64a5f8952b57a0ad469324e897c94ea4ad24933d81864b49043cbcee3faf5364bc308615fc9412a61a28ea123a49864a54a4c246732fca9a1a731f07f3084aa7c8d3984651b3709b46a5f2392af65650c2fe93250fea9454958abc8e4ac725c12f94cae8a516321cc3989b3f94f2325e4a8aaf6160754a96b371330c2952d68212a5a9ee9b1f13b1909b9c85717b398c84e4ae7b8fc5606b3091a6c7b9281d5324f92a7b8f8466a62b497599526b08cd266e12eb327e4b0b232126a92cc9f12f54966619292a9b5e807591acd1a7742c12f43aa49f23536bd17a5a8bd85c640754c9ed671f6389ca2a9b15a8a96b19044d36828a8ad9cc7e06d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Impossible (0x3008014801000000000000000000000000, 0x4d516b550000000000000000000000000) :=
  checkBlock 9 9 16 0x953989540a7cbf0634a88a98b254fa6cbb04ea1d365dc844f92108199c950f20d362b4a95dbbc9482161e8123d4e5f89d1252a8ea11b574a9cc0ea952149139a9c2555a2249d4282b52b573aa4b214f842a7c2364a42a048aa742530f4aa4b21548136873f8954f82ac95152557e810fe25d3e9d5982464a7525448a7c8f43c24a612557eb30894688d9292b4aaa58e93081122bb24c4d88aa05769d31cde16b3d0b5938102d39ead4c58c82bd062b3747849899a9d8f3d0de27ad324d8f2b1660759ead4c58ca562833d8acdd3e09d4dad459ccc2cd8f214ac5066f1577c0c152d34b8639fcef4d81f56b19266699672505acde060a944a7da610ead5da3c8aa0640d6a548870a94492a9f69b1e8e29cb30fe87a4a9b12a549365154e26cfe73043aa4549fcb543d36c7043c96875d88916a872b47b4da3e4625c478fe25c23cd63f9948718f1522a855487784bccc959798c7f0c73f9de7b53a6c1a70f4790e0ef92a3c875692e121a1a5d1d087a5caa429ec8753aec10e9729c950874b92a4897e5e0ce873f894a540f6513fa6ca7033cccc69777acd020fabb2cc9f1360ad3a92a374f9cc24b4f2a4fe10aad4949512ea787a04137255484a94e754fb1c27c428daa929842aa5361128545495494b609b4666e9f22a92aa48946a3d26bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Impossible (0x2001008014801000000000000000000000000, 0x24d516b550000000000000000000000000) :=
  checkBlock 9 8 15 0xaf094c957a4a9372be069b12b5388f1295696a47af5034d98ed32060979968a8aa9c91095cbd1246929928af8aa6c87a3d7abb146122af2b4a38189d03bcad3a4ac7c1467395abd0359826d5ea301b6569d8f91f5f81d5475d57acd8e28c5394657c0c2d53a28b2b8fa061d55e5facc2063e1d55e5f89c9dda60ea9531606c74c812537a3d5a07342a2a8953aec2bd221d52ab309563842abc7f16a8f3587da9d020309968a4d4a55a9b5e9ec0bb40c3c8f69831ceb2f5989b2ed0a11548932264a93bace3e26ebb04ea6cbb95cfc136b58ca3d070bb0eac759c7e0616a21f2923da69b044d146f4790f5492222a8908ecfc968f53aec254c22549139a522549b40acd7a870bf59847ab57a1468123e5f95eb31434087f4eb1c34863c0d1a57aa431d4e4d97640d5e59af62a2ec2748f5d9a623d7a8531c3d831e728d69a3a95878274ef0311a2351e4ea54811121cd0328c81abe56c70bd9b8fb479662072b6387da3cc783c74256a32bd2a4088159881abcb35e9430b38ea872b63c54ea2b495a351d04ac9b9f9fc5d8aabf40acc204c24de3a0eaad11eaf2cd1abd15217ea32a51a17e57accf6057c55668d4db1e4a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Impossible (0x1008014801000000000000000000000000, 0x20024d516b550000000000000000000000000) :=
  checkBlock 9 8 17 0x3fa7566548c707f2dacca946cac92a6c12546b1d66af0bb3ecbe102b310254c951a3aaf45e895976b309b599467d9fc4ad66bf40937479030bf5994681cad8f1d0978f8bd5a83dc4c3db4d0214ed33ec15e5ebec7a950ad29ce64b9d526054b4cb349d5c12e937d832c4d6618e2dcac4acca47bec4551249a6da6bda381672b69c7cfb2143d9f7032a4254d615253cada65989087395a665f1d5f69311549893a3c1464996e56c78181d4932a5032b08f49a6da610a54a4c2d4a347c0c54d0347af5f7478ea7c11553af4878a7152539cd1d5ea1ca30bd4f84a4f64e90f4b2582d9771f1224d92abd0254c28a8e66b2ed7a3ba1c2525b8fa7d02b39583bd4653d245688131af4af029d0273042c84e64e9028324e4b952a3a4892d0c735ea7df605f598096a739cac7b4fa04bb0894f94e5da1423cc74d92e12a5f598c7063c953647aa497090a5d0248936b34386391e7508f4a831bec7b26d126f4faf5a72f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Impossible (0x40008014801040000000000000000000000, 0x145516b550000000000000000000000000) :=
  checkBlock 8 8 16 0xef419669f28c77a065ea3c5e8a331606ff0a303ca0cd2d33cd3e059a56569f57895d0c46d0b4b90b4a885cdd2b4dacc0f2954f91e0e2874db4d7b290b38f851936ff23607d4d946577f9e74111e1464d95dfe799ec6993659c2e0611e1353ec6dfea326c40d36ef588f31e695c7c13691214816298e26c275670b3cc1e5363d96651bfe8703024656b33ccca63abd3e14ef30f6216ff2052e3fd3eb30e21de25cde6b249254283fcf4772c5229b5ec6429da62168159840c6d4609dc7c85c0d032103aa74811ae0657a8c3cd2b40826283a1c2cf33fe0657acd3eb9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Impossible (0x40008014801000800000000000000000000, 0x145516b550040000000000000000000000) :=
  checkBlock 9 7 15 0x47c21ebb3ccd342aa4ef2cc77a6e3bc8f28d7226e5cd3e160a94ec7de60f6a37fc0c1213284192d0a9b85841aa49d2447f89da7440ae64295c7c20e428579840b1c4bd8e85090a0e76959e71f6989bc2cff26c152c74d818e9b40d5e164849179cf420566b981a7c4887d54843c8c9bb4cf33fe3e28c4fb142a546ff23e0612154bcca357ac44487f9731959851a249163919085cf58e40a2413e8990827cf395c746b0e70b40ae4ea5481e61640d1e7f9029f08f87895c750b2170f5c9fea90b95791e0eb1f9193e48c5b27da67f8494971909b4aca2a92247f91e37ae616c74283eb1c7b1cc42dfe0af39ca6560b67320536791461bd8e479fe1cd62a91460f6a31d48fac4e613e3dc0d0b63902894aa4c1533b9b842aa48915f2327d8e7f863a7cff039a155235858409246904aca482894744750218d2ea9077c8d0b2769f639027fc0d360499650a1e52a4491d409ff457983fd2e7303ccace69512b8ea056621442dde8921c859298ea0481a3a57a3d76bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Impossible (0x4040008014801000000000000000000000000, 0x145516b550040800000000000000000000) :=
  checkBlock 8 8 14 0x4ac1732149c2c1fe7558b4c42d7651bbc46834cea46a4d464d95ec70ff4b8b908191a5663a34103233fe7e9098e7d4981e4f649a355eb3077589021468fac4fa5792609b5d9a68710b9b89b63841c2d721766937a4d0a34ca3126bb024d5f0f5d9a6599472b0af59976ef07fc7c935991f2169369946c746aa42153e08d3589095d3e4ba3cb16982c8f27d21e10b8795d1ea925caf5d8b111a4283ea456319093428faa90a98582a50e379f64607d58c64a949aec0d27d5890a0fac748552d34d82048d4d95f2327c205de1d477a36330b08d91bfc7f92b0af46a6c97949847f891bfc3fd228d4d87f9fc914b9f566bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Impossible (0x40008014801000000000000000000000000, 0x400145516b550040800000000000000000000) :=
  checkBlock 9 8 15 0x20e63ae64293107217213fc914f844a0f3b42d8e2f42c53aa94644e562236bd4895290ced37030319fd52126a92524e8af13a935ca7e4209d4da42a98189b1371b5ebcc11e9f5e95213f1f11e94af64281849a749790b83aa58ed31238d823616b1778112874e841c6d1b033bc4dd624288549c855224c49a2449844c851ea92bc1cc8f449222bd1a9b5eaec232ff5184e5fe79c0c95598831e6b328cbb1515d8ff5198f03548f323679c7c9098e51859946f326f0b2485da74971197fa8ceb0343842e1e51aa48d9ff1f1fe254a99d84dddf0b5d848bfcf35988cbfcf351c0d62484519629d089519728113b4ad2951a543fc1de763db4d46c710b5f84e9a4b93aacd261fe7987f37a1640cd34ba6c47847c850f43aec79849a07377f841e770347824e06575dac41e52a09146925364bc48bfd1b4bacd7a26cbb1761729759c7c838775d9664dc48d7659ae642136a912ab3638172ef8cc8c4da36ff51c0c12351937192e6064a841b1ca30bb438bb77c7c46cb95d8895183bacca363c0d528d05d85dc650751936778193b1070bf41cb68f9da8c9b638912344e9a45908cc2e42b925566930a3236465363fc8d8eb1922546778192a1fea324c7f83da760613b35485261fea32cc65291264d9a5661293bc84a313a1dd470354ac4488225231b10b1bcce48a3c734d82426f47aecc71211fd0e3792923e0e7798e9b5489b10b4d9272925c1fcaf1b59af6827d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Impossible (0x100008014801400000000000000000000000, 0x4145516b550000000000000000000000000) :=
  checkBlock 8 8 15 0x24c215a69f2bc2167fa7da623c77c2d76ad043bfc9f69839a34850734f976428bb77ab425d1a48ac6169b04d9cc973f8934f81948da2a6c9f25dde2341fc8d4f922730651e5624891b3923685a5dfeb312b13e9b9a9fe1264dc0cff798ad2569f09732832ab64a9b698122af91c0d766f01251a9b92879924ea091aecff2acd492a6d627d0e624c9b1367f798102551d6473526ef33fe068780b6939e9d424de61265525d025684bbcd1203992d263da250b451024288f0f24ba057610297599272585a9c08153bccf648c0ff3a9e50e9f29c1e6493a81fcc63ac6d2246c0ca753190e3fc2d029759849646249ff0b092bfd6224b4cf32169740c87a1425cfe25cfa38a0642a4536b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Impossible (0x100208014801000000000000000000000000, 0x4145516b550400000000000000000000000) :=
  checkBlock 9 9 18 0x99d2c4cc6c8d859a6448a9e6e27c0e6a74fa4c5cace670b085a65021264fa0572839e71d3fc31d4e13e4ea9c89264be0da8f15e53ae4578bec78ea140ff59ac424d664fa76820ff58cacbb538166b14e93f412565da9c3bd665895e2bde64fa64ca08f3fc2da74bb18546599f410289246467f93aa713a18eb31e6af274ca990a74c95a18eaf29d1211ea7065899ed2b4ea7c920514e9f453accd307b59a643184eacca34c95ef30b3274fa4ae662054e9311207b5999532568d30f6f353a7cbe0935d95e4fa666f13a0ee9d08144a4d4608f1dcb2a3589f41771f23e46a192b7f828e566b13e7b79a9c0fb1b519a6122a72bca39b827d62d324ca34e81ed3a9327c8dbfcf359a64eb3505ca653e2168310b41a7c915381bc3dbfc48a7d32a7235360a757bcc58846d2e774c94eff2569f51976c510b0c253a046d1e67a1b43691489a053a09d36cd425cc2b334c205fe59bccbe1ac1fe5f23e360af1b408f60b93ec8ceea325c44e36859fe5c87fa8ceeb33a89b2cc57bcd35059936779abfca680ca9da69ec9aa6dfe1664dcdc2cd3a62d36161366d0beb32bde75914631536598b325caf7983fd8e9b2ce17434c82748f91825e36777fa8cd326d621ff3527a9b09ecdd2b858712044db14a77fd3409b37cdcca25dfe5cbcc40889a04e2328912058a25627546ff2f83da042cd730b31e7a0c769cac8328c28dfe799ec2458a9b9ad0d3eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Impossible (0x100008014801000000000000000000000000, 0x4165516b550400000000000000000000000) :=
  checkBlock 8 8 17 0x5696a9b136ff44e6a2d4147454c848a4c855396aff95bcc52dfed3029d3a44b4c9ba2826d02f3908234df454940f34553a1410aa7a28972164b2149c2c0ca8108da664ab52b492aee1689bbc9a84fcad4e5a85066a3a83096256a6c11b291d4b19f84cd157f2b03ea64a35f92f1b9293511b9aa6425e36b58fbfcee1ff3529c4f89f5c82fd322ed1a234aa8107f3eae6162c40f74530cad1342c977fc9427d7205f984979985cd264a814849d859fe754995eb304e636ff0ff62a65465a823653255982369d4cacca727e3e032a064a39a6427c0c66d3098a9992ad443d3610f4dad485a9d3207353c2cff4fb4d0a2cd5e12b42e66611f4a701dd7e995993e5785ccac9b42c993e830c4d0b46c9443e160f24ce1e92c2d4e57a1526c7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Impossible (0x2008014801000000000000000000000000, 0x14145516b550000000000000000000000000) :=
  checkBlock 8 9 15 0xd31722fd03210bf69b1ca9056b4d3e14e99053b4cf3a4a7c69aa5022ed720817da7c4faa4b99080bf4cad4a9a4c8c2fd3e54840a7d4ed363a143f97e0bfa4a144a9725155a1fc5cd15337d8851d4950f65b539cd3e25c22552851d43ed5a5388f54a56424843a94b4a82668b492a64a8103fd24a62ec7f3aae5660bf49696b31cc851258793e0f69f23ce62821664b4910f23ca644ae50aa7095a9ea24487f23c6f4aa4aa963a4c5a8c72d4314b54dc6d1e16b474f814e930b553b4d8e9f95c0c5982a53e9b638fb2d44b26d1e29cc72a42a5368f43e464a43ed1ebb094a54973facc4bad495a425a812eb32c9127f2470f23e9251425566671f4b594a9c42aa50214ec714f45053a7e56909e429d0a17c9f4aa243eca73c85395b2b41cea061a9d2c5693e539cd2a92ca412b53d448942aa526bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Impossible (0x8014801000000000000000000000000, 0x14345516b550000000000000000000000000) :=
  checkBlock 9 9 16 0x79afc4ada69f2ec266561f68f1fd520b9929322ed7e8159828d7f2b6393e9311e095a096abf7998e054c94fb519768f02658ea34aafd26102f312e54a6a2a502a309a92e69214ead312e54842a55f6934fcec40835bcc49aed521255dc8cf326f35598b363c7c4957646d664f98e27c1f721aa89f92a4e5213ed33cc24e4a7daed52bd0c7998bd13951936c712198a6ea96982250a54a540cea72a5022a51ebd7d97617afb0bd7db4c69a1e5e11f43cd409347a1e6b251a6037a6e37255daf52112544d460939da8cb529c21e629b69b1e470f04c92b12e4ed8e54c94994996b135189097a9b2425791e2e55211254a6d7a93106276815197a23c4a68a10b472dcad2149a7df60bda2a6c10aa90a947a52bd4d946870fe2e6562c4b92a42e55263c944aa66467da4da6136af0c54fae4bd0a9949727d0814a9525ca64215022428326d3e5ead5e7071312f81ede649a9cbb8f82b4d6a715a83becb54f84cc4c519275a952fb17651a4c2c4a7254b65182a4df41132b529c498995a90afb4fcec0da857da0e5ac8c1f67b91889beca34f8255f67114e12aaf15f2327df72128d275347816afb242a957c8c5a82cd52992d55ef38d80a74a8eab38f91e37c8c1125b53932959520794acc495aa49937889a8c9929d1e0265373b269121cc6b1bd2b4d0ea4aacd0757a4c20e93a08a94c87b1520f75795ced4e18a515aa7d8e2562054e56a1c9904adf68128a7c20e79d44b213ec716ca34085d9f75790a4c47843a9caf79820d1e20e8957c845b08f5395ec749a144c84ca8d3e5db1423c4b946f3438514fad57303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Impossible (0x10a004801400000000000000000000000, 0x5517b550000000000000000000000000) :=
  checkBlock 9 7 14 0xb10b53da7ca709abad32044cd53f039092140e329b050a653e4641bc9f91a3b331624f935416328ea65361ec10b194753e81a6c476a6eb539cc0a9759ccde9184b8894c86f539ed5e0ba7f08cd3e2a5a9bc0c6732d64614f152d4deaf09599a0a2bd6b211425396a1559d96a6f2732357c0d3620a5712aa705795e8e91ad5671b0651bd5211b4d9a4932c55e26c1ad124aa3a9f046a247d498852553547536af0449971f9a86f42aa66616620b1b4d9523d11f0ff1da8a72854c822b1f9a9fc3e90a4989344aa418c9606937c6c99a6f1d30a6d4e29c8ea6a69a242247f9a89ac7536995ac345883f9a48dac423b494d62aa14d81ad2ed30952149aaa63a8da6e66598a8c74255364b92665967351620e6a1245364b81a6469b4f848cee6d59c153225c9f04bcfe3a9a842c75328ca6d6a06b36a4cb51fc229662256a3fb2c1cc1b4e62d52e8931a6d4eff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Impossible (0x10000a004801400000000000000000000000, 0x15517b550000000000000000000000000) :=
  checkBlock 9 8 17 0x32c8aa6c9307f3d83faa486a441fcca894da7c13e4d3d8489fc10d514924d8294532a2536af09f69893568ad07356a5d962724bc3413e7f09fa2a24cb354dccc359350909be1a504fe7fc543fac5364980c65b8a9629b226975989b0124ea42d0515488454fe915989ac55371b24c26c4da2446a4e8224d630d579f40826b1f4398ff27c97598fa4495e246af04f3b93eb30da9b25d634532886d444b84da255e3fc2fa4d674542825c9f5895e8909a21a4d3f9120da39a255e224489b4369cc6558a6c7f93e215261e5623fd4f3688d1b485063409fe930f6b148ace0a990f209290cad030ce3998c3990a7f448248db2b0db030af91902630732063a7f4c86f2bc204aa0de553c8c607d8d9555f210a2d0e567f4b87b0972b13f0b0ea1eca2c2e7b3712b8f825e571f2fa048290b4091f2bc970d09f0759b9b656ff4987f01ac5f8299d02579fe9304098e42102633fa5c07b329e4811f411cca85a283d995052147d36a65660f63fd147f9e49a87f82a2a3d9bc0be6d4083197ce61e44b7fa4c112731b41ecf239d14ca1ff454748142839bfc224e66d0e67f82a641030d8f9352a50b9994503dc7e8a7990839a1a3dc7cfe97658514ca3992e89214810814b95e13e37398415129f3f8cc3e844c350b328449966a10d46e82890fa818a92536a7038a252246c3fa04af08131a5d4e4c83fa04378fe1352ea76593e6981f4eb1b0ce9929c0fe85329fe9f04f9050a3e83fcfa493a83ec7431a9d0b1fd02975984bc3444bfc0e27f488650fb0d3fd12434ff4cd441226f27cd64bc37a9cfa4348d87d869bc86abcff4492536b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Impossible (0xa004801400000000000000000000000, 0x10015517b550000000000000000000000000) :=
  checkBlock 9 9 15 0x44cbe7d256a71139a8a1599371b0a7d25038fbfc4766e12281a6c9f0e71d46c0734dbfe8669837c9e372b4c81fdff230df270af8dacc81837c9e368ecdd4e83c1454865aa52e0fea94d825d529b0b64ba4d5e0fe9705538a6c0fea94d8245264d95d1254412a9335a26669f0269a53626c81a4c651cca944811a5b44a4c195125492a9b99abcde1fc0e26fa0885454d29b0d32c83fc6d36b10f2b30973089b15234913352e89b13639a24de1133526c2c4f28d49abcfa152931129f037a24f649abc415122a4398fe75c163a0deaf2c6369b26a1f479215d648acd320b330d143d8cb7f832a24952ce6a7f085256cb9984490a7313e9375aa47f81fc967d549624a839c7437c6d321bc958759ce3b05031bfc7f99a5d129b53c3422aa12bcd245424e1a9f13e43536498e6af4489dc555221495126af10aa99982056289040c54d20fe9b25d1220e44837ced3657c555204da255e85256670d3e84d4ff1f07f5090212e25d027f05d32a5625503273c84fa6c7b11f4ae8a7346c1363a36a051305044937413e84492e7f042d24d29b10a8aaa50212e8923aa949c354e14e7910b34c9ba490b0653ea6cd344c356b21 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Impossible (0x88004821400800000000000000000000, 0x5717b550000000000000000000000000) :=
  checkBlock 8 7 16 0xa4ac52f4d481c7492824b1b43e866928659ac51d3f81630f95d0c224c7034dc142647f9a84ccad5218f034dc3443c87c96928e91f166b11332b31e0a42c2ce3b2b26e1b2910e2250f3196621f2502064a61454c61bd272f4744ae3b034d889049c3e8681c951511d92b1d5228b1d06343e869bc952910a21f650e72992a3b2b85c2450cc21530f948c72ce3e8e82a6a67304ca6cd297a3a5498cb38dc04102554989fa1e0604c994e65aa1ca98580f25b43c0c1666d95a4d620932f9b421ce6598c67f05324cde398c6c7a9837cac1674fa8a7f1d145a1844ce4a995ac40a99aa4a632ce8616c59a870f95c2c9719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Impossible (0x88004821400000000000000000000000, 0x5717b550000800000000000000000000) :=
  checkBlock 9 8 16 0x10316a1bd32b107346a843b8368fe733ea322c48cc95320778e9b4879fe12a9046a262a0d33bc556218e5311b05095ce4fa1133fce489c648ab4ceeb10d3429224565207542cad13077236566f8cab407994904dea9928474ff0512547aa44151995873202229fc87b4ca93bac53223a734951511d4552520b4c7f00e675214b24891e3211da9cdd2f494a14a6160959ba5e8fd4da6ad07f1dcda4090b8a8ad2250aa984a4c828ce43843e2a7d549155a90f1430926443e3284a2ab5449250998ca4ac70c730830b1d526311258925454c2469bce618f01073468469be32475532510a929258ea1623b0550877129308ee7f1bc4ae0a7358a6411e7321ec7978229bc8714237854c94fe63c765614263142c726e87cae170949892c6d1d43412d6a23a48c9563191654764a95895c751309818b50b14cc650d42416ac72b81856a5893d0f2f21251c34ca415ac797c250592a0231c18e935496b2f07f096b59fac6334302c56b01495059492518e2256a54ca5018acec12e4a09192ac63284c0da69b0809cc58c3c163199fb4d320ad46a8454c0c6739bc2cd3848fa953f818d2a216532b5424c885a649558cdc4880c3439bc2e120658cac49ac053273212032c2e125acdd2a2d4568a737509fc424ca0fb1547513495015091d0613690a3e885809ac103259b63280ac532d343909264959dc8592b44c3090f8aca4216571992856d0c26e61569430b849fd26b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Impossible (0x88004a01400000000000000000000000, 0x5717b570000000000000000000000000) :=
  checkBlock 9 8 17 0x31cad928ad8284baa492a7e1a27c639329305ac55054f96e5247c47cb5999329f80cec0ef2524a0ff1f4953740e12ad4b884884885416023f3ba64972b5666b034d264a0972ccc3334542252ab586851d6656a7c97081599627d08f5488f4f8589f4851629727d669913e47ad632010aada9d34eb1d45413eb516b2fa6a3b194a454849ab48f4f89711aad4656615a9f638234eb4d81c96130b063aa44f8429fd5a5892227cb14cc164a21f1d133598975891d54c961a0b3439a45a8a12b4b53890f31d1a13934a1e63c8e0a8ec941629719c2266aa99996b0d9482268b230ff1522b0308d87846c3e668a87f0e647a2a6b01fcd24d2290aad918610ad27eba82c8d0f4cd8e10e8f13f3781a532507f4f96a2a52f1669723430c749f12a5aca66681c36121627d27c9aa64b507d264b524cbc2d49e5998e10963a4cb5978489fc97c2412d12992d53e20a994540da3fd74fa48c94b507f9a92d63430b14f89fd441b532214fe49a7c1526d1c47d928449335d5aac4964fc47a7c1272533ac4ef2304cac69e8496a24c9fc7442a7c264fa48ac64b038c811335256665a82ce67392a61f2926f19132849425a8852a454cd416b092a4930d99c740b39ace49ac7423b15a4c248ca12b52a84f1dc1fd0eb33580feb127e873f0d33582c8e029b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Impossible (0x88004801420000000000000000000000, 0x5717b770000000000000000000000000) :=
  checkBlock 9 8 16 0x12512e772648d12e4d533012b50926a1222c54e4cd0e0a0e64bd0c0973f9f6a30d948309a41d50f4b881093509fc20a5c07f82c8ca69f2da36120fa9929c1f4b6970439ad325387f244851d53e1326b132a724ab10fe7d4b94c0e699439264f90f2d48d27cb14b84b836c94a749ac45a90a469291d4b129a7cb74307d2d52e11a7d499625383ec2448a64a735cbe332b030a1cfe2d8631fd2e26427cfe30c252908725d624fc668602d4c6878790c730b52da7c184c6979781099284cad602614393c7312239839a349184823602734c8991cd625a9269f084a4cc27f91848c551d43409192ac68719093a189326c26069b07f5381a55b439296a1339a954a8ad4a7a5f158687f1378ea7c9325c40cea1c51a9124a1fd36215254b9f425c818e64bc9485a89254a52625c8e83e9b4ca8703e9b4ca7358a645165612f459b818e1e971fe8697a9c06543a5ca73a885102972449b1f4feb58c897c542b50a5a839d5e931d4a40614b90b0f4a40c27325cc61cc9794cbe8b2b097d34eaa2a2b190979d63213e734d87f56856a161e50c1861e9b2b43ac652e21c50e467f21e1fcea85145359cc87a6643d333aa52979584bccc1d69b3781c96130b2462644d61e1629915d228ec960a1439192f250da136b14c8fe1fd4f059481fcae9b0ae991224ca5ca70574893625d6a5389150c24686b14c84b9ac7f2c4a73ea1e3220aa18998cce51d12999a324cd26031b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Impossible (0x88004801400000000000000000000000, 0x5717b770020000000000000000000000) :=
  checkBlock 9 9 18 0x50952c729c13e5392846c961b3b0b186cac0b66d5393227c16e3a58a9e57191155482251a414da48a7e3250c4693e54c96570914e9289f125256664ad8e8a912a786842a7c10b0f9b8759a88554c97a289731e8697a4aa78c8254eb1d4a5150509cc85a2cac42912454eb1949423a95515159b842d165640ca992a9c0c24ad1454943259591549632c784c2c43d4e5a81a6861024fd0e4687d264a13e126a727c8d399255494f14e634b831a5d6b3386842912b52c4a70b5494b69f13e27d323e94e469cc26ab526512631159296a1527d0899a90a10a9f2a64a9907f8a91b5490aa712b42ad49609135c951b2310a1ccfa2a53231c672147353a4e3211da290a13f1d8acdc2786b12ea73188d4f84993443d524690a6330a2b2522a043d53651ad24456932392a66c702d61e50d952908d3990a2b4a721cc32fa2849a475d21f33123a2926a1ca64b2b84811a9134c9429e468da3a4d423487309b4b11629108521e3a588b148a664b050b19982650a4acce3a9da2a13e46cd51d058cccd2970914c9630592c3427d3253882a64a710b12d12b5248730e68d08f91a444e63aad0339f4da8a98ea90489bd1a42891568fa4c8379b552932d44fe3a4fa9c3e88d9f4813696a475570b6912d67e0e29f47ac64b1922a4ae3a0895ad349208acde0b3950833ccc1bd2743093a1cfc8d0654686d5496a8f036aa4a12d4fa488a69ad021cd1a4d0850da40aa6ca61063c2e8691a7f1592c26069b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Impossible (0x408004801400080000000000000000000, 0xd717b550000000000000000000000000) :=
  checkBlock 9 8 17 0x3bd09959f692c8c14e959fe46c74340f6a79aa120ef1fcf72b4bcde7d8424de952b41fe4e85a9e864bc4a6121dd327f2b47dac4264fe428a10aa95214990a1349327f3da9e46730a724eeb9491e048c54df214ac454deb106f9092923c6f2d98df63ac29c99a1c2ce623b251194a68692a9c8a88f2368709099426560c73915e7b2120f6654c942469ce5229d8eeb084a249e50d27578634292109126c24132a7a1ca4e62440db432da2473122b14798efb91844884a2485299b45b16244abc1226b10aa7919cc7d848ac4899188ea2473378b106b2c4b66f9ba3c091589a6728cc344de127d8349f67b53b1e069b08cc8cb19ba522341cd1a489153fc8e120e72342c329eceb2463acbb2f04d9cc9125e6a0da6591ac5320794a8634c83fc8d0a65097cde564de16758b61324aa8425543210ba7f919cd4eb313611942c748d244256c7569be4a1224d12b2915a4ab1e121dc0de7391a6d320849b53743049e8697c24da3f92e65075d04df0d048a6c7b26403336a6e4e09ba1c9e5efb37a3d125043adf60ca1a46d9a92c809d7234c88ec94eb50411321a192197becdf29090bed2537c3562d309b8c88f4489111e891129b69897a25d6162712148698e91081c751e10a8f63c65290eb509e64a11f071dc216420da42c851e89073a1a0e1cd421a6774791d041e42573cc549744ca5f60b3190104e72b9482aac6327926c8953850cda8908528856a1491254b2949cc2550a2347da16a11a67d8d33ed3685a24da8f09b46885936731fd424ab1e1293 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Impossible (0x2408004801400000000000000000000000, 0xd717b550000080000000000000000000) :=
  checkBlock 9 9 18 0x1f68f49ac48e847ced26a703698d1e20447a4c915895a23b2b23c475030d53a245981b566814d95a48d424363a077aed5a8111d5894297123479de9b01cd43211420daa1a2cae5e142632ed1e937d82eb2c21e462ea6c0da9b398209cd8e4ba4c10743c8d366580fe95308da7349ac45165e04b9a4ca3992d6240926b34c88eb2c8dbac1327f398891fc449327b0bb479de879a85d9b49940d0c0e67b3388f5d90f24aef75c8c0ba875083d9e52a1ec870da759cd32474a2a643fa5d02b3063d144ae8a5f97863a2a4ba061e0e6631e4c747a4d4f292562343faccbb102b148847b2c2351e368ca9b0a8cbc40a4cb148a8ab34c8b30e72331c0fe9b2ee8a810be930efa29b49901cd9659a04fe48d1f1d53c642ece663831e5e87a6c8f9185dd4c2665e3f9cc2ed12485368f047a64e611529cdcfec7498bb03fcdea617c369fe562edde63ca4256cb4b821cff2b31cef4d95310f2b081a1bbd7654c2065e3fa1f2b49d144d89b3bcc72ecf64385dd0e8e06746aeca1a069b40865cdc43d032b23c47c0d273d568731367f43c26cf6c723c3bce64bc8f1fd0f6584bc849ec3d1d5d84f4a2cb12918cfe878eb77873252eb4c8db43063a6cfe5161e47c8c31dde47c0cf61fc1fce681b2c31aec1cca6eb43a0402dd0c2ad5e560db2b4097c40b1e5e10a4ba061e10b2126f03232c747a4d4e1d73d06d49ca4a29cc5867a1348d49821473299fd3621f254b92a10f92c754e073369232f0859ec3c92a52ef4ca056709 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Impossible (0x408004801400002000000000000000000, 0x20d717b550000080000000000000000000) :=
  checkBlock 9 10 15 0x10d08ece61a16257c65214798f0316623a65c94fe4c832cfea14958f2b0fe3ed76658b13ed0257836bed1f07022606a711e9958823d5efb40d3531ce2206af0eb32e5257c9419c3acc2af25e52fb46853b2c2851e57bec47858a3c47abdf653a2448886c760621596994d8fb1f68f20487892ce48986902b169cec1ec9b4c8494e66f0245429b46446936af39c257608939c842be52122bb84a342844a6872b3985da848ea24994251e57a6df62652515e5998e8d0b137892a12c757a6dd61217dca519030a85122b5f626d4e4a533451517d84cc352b4d8a78cc745686d4091e638030a64f72b399bcc723d37096580e66f9491efb4647d8890bb2fa065647c2411279659362643ed1210533293988ec8502252fb4961ab169cbc2c4c612325818a124a3ed432b9783db4cfe06156c24fb1362249b56859225426f5d844beceb5384a64a3fcac6340d5e0ee8d25eb31038ca9c13669ab6124c94f0f21249566589327f4084ca129b484af040d42890db092653657bec84b4c8e846ca5217d890c750f2be12bb4791f14e4781848d929ed36af0849bc24b1d236727f50895a54236124ca6d5eeb34d8f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Impossible (0x408004801400000080000000000000000, 0x20d717b550000082000000000000000000) :=
  checkBlock 8 7 15 0x928792054e09b3793cbb31d967598c8da1a639de0b1448d26f908569366f136a75dc0c4a50226e4a4ad32d316249450d024aa9c1bd5a0de63539cd7612136a6c8f0379024f36836a04955da9ca10589bc8ca9c7611ea12ecb108ca433531a9e86759cd960ce406360e6657589b92e631229f88ccdd0f25cc73558a64bb06d9a9dea75984b8329032b3bd366f1369909599c92bac94ac5325dacda72f085468915998e1d66b2ec612c4468bb1770f3acd32901c50b1d56963194d826c8d1957675ab4143153990294976b38480fec7338339948f58a6c47cef36873235220e6d358acd3206d3988ea54feb306d07b39c64814488d99536bb0f60814294d1b4d81ece64dca5deeb23d4f23 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Impossible (0x408004801400000000000000000000000, 0x20d717b550000082080000000000000000) :=
  checkBlock 9 10 17 0x31c26672ef53bac1de7f12f36a248d3991e11b290c30308f4a5a7090ef9486b84bed5a2344c92a469941132132895a24e6fb40d5e2640fe6932a24484da474fe81538246330308d32875a24913991e990399fdd63ad02a71439082bcd3213be52fb58a6c20639a3446869c7612819f6ad2c51e0e68d23c1b50247ca44750248c644dc978329cd5e58a2642236af94bec25e912bce60af32cdd294690247c25362426d0811cd0f318674da24a12148f53aec0fb4aa9ca12e84dbec242436584bd0d76a74080df210deeba1a6c2852e588284c258cacc74d8811bc464aa23cc74326d4ecb04a912a79a9023791abb39886871779f69b12931cde12f5312e4dbbcc78489b25d217dab5a6031ac4819aa644d52a4c8732ed02a75981de7f224e60917da251e0479ac619c863ca5f66906137a1e478ff0956848ce423cef94bed190953991e0ce6512f378fe731f68f9ba65629b069a066f56942bb032a25d64781226b8c98f2524b0924a4a42248d95c241bcc242a64ca1328491a6163bac0733791e89908eb06544c84ef31e5210b45121449cc8f31e12fb4dabc4887f15e918ca524bcaf1424a95ebb0ad46a4e7f8484f08fd14ca67067328e6b12bd32b3014d8e9918e73214fe132c700ff39229a53212732d0d2b205132977893a548f90f319028923d7625249e12950ef0c6af328e6995988d98eaf21e0c2af958e612522ca5de132af3bd8eeb07357a06639defb4da9e467b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Impossible (0x1008004801400000010000000000000000, 0x4d717b550000000000000000000000000) :=
  checkBlock 9 9 17 0x1965da3c0d6c7b2a6d290fb21ebb478630319b4d68f1fd364b9940c27f15c8f15536469a65d92f1517607f32c950f4da2a850476564749843c3c4a849cdd0f95892ccdde25261454a9639fc18e653f9268f4d85f0951d4ae255de81a3c875dab47782893c4bbbe5e04ad16929b28617e42049a2a6f4387a5d1d5d81fccb450bba1a072508f7da1e95658196529b09e254e642a06cb0c6bb4384d1648f07f4d91f15087c8cc24b89b0ce9925e4a651365da1426d2e3f88f3be0612e25dde4917ce6953d85f0633398e4bc3c8f49a9c243254640913599d0e3d92653cac4864a8c81ccdb3734c970679b8914ba66565f9784992f2929c4a55a4a4ea4a465b4c9795a54fe23a9726c5d9944b9d42ee8a94c940f6ad8e8b2d152995a543392e2566194976878784566f190918acbc26d0a0653fa6c972666f2507f2b87f4d94e26d2e4cca5deb30911fc50cfe3aa5d966381ee0640cc6cb538ef0fe77a1e9511594a9c1952a1fc6543a5d66b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Impossible (0x1008004801400000000000000000000000, 0x4d717b550000000010000000000000000) :=
  checkBlock 9 9 15 0x4fc9c77d1427e5677cf417c7f07f43b2d2e4d82d9fc54b4ceb4f9cc1fd0f4b87db4d3e132cb1529f12e1fce68aa6cbb95895a6c4baeddf290a9879de07d9ce569b0a994a2ad34fb1c103a6ad6324ccd309b27c8777ace4a07f92bbc5aa2b0308aa253ed30a943aec8a8a992a8a2a5764b47821d52568ad2548f22a891fc92baca94fb4c1429294c5096a4f98e8609f4490e531ec4566e8f81a6d8f471a64961e09b87ca4fe0a944a6c750ea44b4c485d654ca53e0613dacc31895accad5da1c1134531a9c4d9fc234912692b8a92509b3f9663ed4f1511511a5329d66759b81fe869b34c4dbae529f3988905131937818264e6514f83ee426326f030a98a90a9f448fe9b29c21e4b43aed1e1cc0eaad39a7c2a50e11aa1454eb23cad224a94fb4c0a9ae984c6484264c27b3f91e878549fc0c67b53952fb2353e9b63c8c2ec32cfe95a984b921464be112a128a1b652ad1455066e2646d9497e572f1424ad5a7f06b4d846aa4754a55a508284ad9b9d48553a7ce60e6a7028a148d8caa454a6c2d91a0db2950ab410f42912cb5492a2a4735398c1d6328a9334de4b031a6206752149b368f65483a91a733585b4aa7d1e075224c28acbd0f256659d64484dc5495494fe2249b47a1ea108950823ce72f2427f92a1ea9095224913a8549fc8a9d47350a7d8e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Impossible (0x100008004801400000000000000000000000, 0x14d717b550000000000000000000000000) :=
  checkBlock 9 9 16 0x2cc51d620dab14090a9b0b346a7c17642a6c97258814693ead24c1454fc8ce6126ad0854bacc3690a81a6d0209f429529b638a2c8c930db3509f99c0d1f1d13e1ac9322ab14d9961368109b40c6c1028d42d1566059964fe5d9268556a444a4ca4690f0be87aec6b1fc17c7986a4d2e2042f88a9e51e92aec4088718c8124d1e21c7f43d129b588971034b8c69b087a350e23443cf28747aed527d0934790a26cfa1fc1cc9343d1ecb14543cca07346a3c3e9964a9b5882364a08f359ccca5490a9b2253e2140e64bca4fa49522ef0399968a9f0be25c878a2cf5228540a4c4f8368f3450f2369f4cab159a6443832a249912591a148e8aa819e88d98c9f09731ccc1de81a2833bbc3da7d8e8dc8c9610e751f42864b3ea3a8903e9528747c8c43843e2a1668a5512e7da483cd14da23d0f8ea05760633fa1f454542c4ea1cc874c84b9d46544cd499825ce63190a7f23d0fa292b4ce3a816582a8758ea043c87f1de734350a9f021ce74503998c967d25cca1f427cef919cc33a050a9959819d8e2fc3d2f07515a8506e793983ca148963a7c1e4aa0e6ad3a84cc97454289f09f42a6a87b1ea68f49a9c24491a7d1e1a7030fe2051e97018cce899a84498d0340a9d960ef43a643f89142853954914087d1027f04ccd513779ad0e9707f429322467994a1a9f598599fc9f059a5e8a8abbc246060c63da468604ba268223d624b3ed1c40e6e112874b83fa44651b440cda899e88799c7f286890a7249035889711f03449f4973507f236ef10a9f32897c846b0967b1321de4f40d1241d628727d1e08727e4a7f0ce8963c8d36b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Impossible (0x8004801400000000000000000000000, 0x1014d717b550000000000000000000000000) :=
  checkBlock 9 10 14 0x1070fb0539752a8127a242c2fb8e834e0eb529c16a813193e49bed1248c8ebed528f1238e826e8669ad426d02fb448fb102a724c1a67a7da8552c7145a196629cfb089a2b1e5604bd3cfab344dde4dc4dc9bace92a71279ba0eb543e6a29cc728aef43c1f4891a5365da3c2bf45a19a69f9185ab1c2a51e154fe24a7f3bce61f4a991a6c4d84d952b13e95a11f2143df611e77a1f494754ebb091a1f494a81dea7a794d1d4b95a21e971fd36b3408073a1c85f69f1f47f1211c8d52729054a9cd212e23d524fccc478a91273340a9caa0818ea9c26ccaa99285393f332641f5664c84b9554e5f04fa6d2612eb39ad452a1f432cfa8f0974aa7c0fe9729d966984b9fd66815a8a70b3539f62056a6924c5494e4d8cb3f96a26c8d25d66639267d8a84b92c1e566449527d0fa2ccf21f512b507f5989754894acc8912ea93e847c5423e4aa97d8b3196975a8cb26cb30819f4f6599529711efb53a048aa4a23aa709f7da551544a5254a4e430d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Impossible (0xa004801050000000000000000000000, 0x5517b550400000000000000000000000) :=
  checkBlock 7 7 12 0x10697033b4e52a70d3539194b88751c7ccb086a0d7e0ff210899084ad295f92e1a9b57813a4b95ca41f6530d65a5494869a061a1d6831197f881939ec48c8141a8e3e10612f152ea1b2957a7c4ec1e5a644a061a09b5fc749d436021ff1d0975fa040cb43a9c9712ebf40820d030b28c3293a7b4f9d63303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Impossible (0xa004801010800000000000000000000, 0x5517b550440000000000000000000000) :=
  checkBlock 8 8 14 0x69b2c93069a4ccb9c824cda7592c6586d49a66530512649c69c7c69a4e0a8aa7c32dfe091a6c93abca4a38aaa40e6634d8896582f9cd261269515f155481367b40c148a81fcf70540c7c137151cd02934fc8427c32a567f22aa93484ac550512eff4985d12782a04254feff65acc6583160acb9b88aa0a818d823280a6cc72357919127050629ec9b24e0a8ea2a814f898a8c24739369375189962c1412ba5a6e91c14da126730a7cae0a629ec9b51c65ff0304aa5e3e819964f8650909b653051364fb141d745328916281d68969c84d31f0911ee321cd3f03039c658a4a52a08769cbd36cb408315464647f3dc7c9b0a33d952233374dc0c1fe0a6283faa52a0fe87489374db2dfe5784da046585f27e1615e834d82fa049f69c14698d34da55270d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Impossible (0xa004801010000000000000000000000, 0x5517b550440800000000000000000000) :=
  checkBlock 9 8 17 0x40c196818c9394a42533b9893924e3aa94a857a543f95e0af95afcc69b62c344e9fe2a6520a94ad3409b3ba165b8a89b4aca61a1158698a772547f87fb4d464199657aa60228c1dd4657c6427632b3254ea2744e63f0307fd0e72484d294acc27665ca6425984d9dd46a9048e367fc56061274502a50277a4a3e28e07155998b190af8c91226c4d97434d464dbfc4e5a646a324da4c4a519498894d9294654681049ca632b30774d8af3f91b26d46a98a8126bf69952594ac368240c4a862a8c7f236af54c041e457c64ee4e42fd3657aa52b0d999f4043b2d6657d142a4ee65b165681846d2a62c760228277119658659368d4655f47059a349b3b996ff1665784c4db3b2731d4a536127318584185f9b53620d273b54a54106770cb2e9fe8e09b3b975462069b5f93e2fc48a6ca32631d7fb161a0ee2fdff5d0e612324e8a73988698ff65a6cbf07391abc2fa4e529507f9b4ee275260ca6d27596b31224ae368e86d03d9375136a463209d49826e8f191671d2fdfe6d98c0c18b398d8cb2fe320feaf0975f88da6d5e659dcb340c962cc598599dc95468fe27cbf629ec233372fe063ba6c1fe728088d59b2dfe1962fd363f95c2fd36950cb3b9669d49c360a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Impossible (0x88004801030000000000000000000000, 0x5717b550400000000000000000000000) :=
  checkBlock 9 8 16 0x979585f92f2921e3669828a8ca925c102579490e9b30c9421d1a4881fe53192a4d34e846ca329102874d9f446e5203ea76566983d9f637199283092f193aa644051a16e324e66a17f0d17e7d17e998983b9f482a65a6252a0ce41e67228b292dc6446687059584ec6501414a705b4e9224c8244ee99254f6bf21c978dc7c0878a984fe0a925d0e4ccbc253452a86d0a936ca49d07f4d8974c83dd14308f2972a6534992c6429c994bc1656898871fc4aaa497013243ab9868a03c9f4c24b8614ed264b1912e0fa613f87d4394f1585a4c26d2b9a828d0e97928234f64da8e2a12f1b09b8ea8c1e4da2ca4423a6d07992a453669a64a78282a66f2526a26b3792a645264a22741146a743c5413995a344997e51a6d3253c16621b49f851cfe5612e750919dd468730c741dd3a2a95a328ea46c3b9e4da9103d9de4a28cea03b9e5372508d1fa8d0e7d05b4992e4888751a9c46e264748ea8c1d4f6918285fd0d3704d4ee65699f49fc151b1233e92ea3024d37053693a9192a66330310e13743a347f34d462567b1a6770f67f4e90b4983f847632331fc4668686b4d0ea308ca34f63ba743688d08d56ca4fe43a4cc22932544c28da6871d41e50e26e87c4d0b94c35013e893087a19010919aa4b19899cc0929ccdb1923820a51329cd1b3708d9c952519270f024633352333f8982068e9b49192c650543b4d32099259cc7f13723839cdc3c9d46d51814cc20c24739cdcfe8724d4ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Impossible (0x288004801010000000000000000000000, 0x5717b550420000000000000000000000) :=
  checkBlock 9 9 17 0x4bc7c2452f2547429d0e475329da54254494ee9b27d0e0771e4a29b48891a6c46cfa5387d4d996a927d47152368e8a30399a4da48a6cd34c88da451d1229f2554e34c9b0bf6989d4da4426536a313a26d2251a7c3880ee910ce879f9a414d26568ca389e5366d92c1421691314a99294e5a9a6153375188d0a33bb2cea09ba48cb489461bca354d042a546a713642cd326cf2b54388d14e25d4669936a908d92826cda46c95525aa1d390a751a16036cd66f254e52b4d836a6ca365a661a09b92c7434e760919dc34a19b53665850ca3369e54f3914e50d964984a9eccb6984fc349a89cc96468e9b4954da660b3113e15353c141854e5f89f29e172536882932bf29d224142fe0a9915950e5626b1b4ca7e1052d9dc5689182882a467e07d2aa3751244f26d2886d27e1b523052d4123053696a994fc9536044a646f2d53e7b1353a81f53243cde4b0b13248c48cda8e9e448d2305135123053696a9992a6da604396d3a772a46288113f8e8f26d036a1da6b51029192a6c0e699224224b6873692254a9d962a41ed36659dc5387d29c8f12e479c5023d8891ecee4f9d454848e364dd462a0b6773a840ab48f26c9f0773a8da610b603cc8caa77164a2549f64a0f32526c48ca6812a54e08e8d4f325135929dc4d51d2a88e955968127d6a8715191a561365748848d2626d0e6d53c1421d964d91b05792a6c3da7e460ee7b4ba654719 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Impossible (0x88004801010000000000000000000000, 0x25717b550420000000000000000000000) :=
  checkBlock 9 8 15 0xeaa710f94a4c08acd6530b49816b019dcd5460699284da64b580a2b3b05aa8e764d8379333925cf6770774da163da4da69f1259d8933f895ca51a62825d4e5fa564bd2a0a725ca53e938585f92f29026e6729454de5aa7c12a7b4b81227b9d9bc94ad53f1f00ad3e414928fa875196e7625282c7c16b154f844c4d4613b254bcecf61150f33992851c9449662b594ced334d9dc0ee7d2540f729abafe762fc9f85844a5533030c95159da667727d36936984cc4c27325098ad50f299da6c0d32cce4fa4149d4c89b21f2b25287c4c488da4eb4e4a930794d98a316564ca26227252d61e1312447d928795aceda6a3092a1d3611a4ec94a71f4519a6b594851ad4136a331656a724e32810a79c80ce8769ad65244c398fe934ca55970d012e3ec961a8a8673bb4d364ac1f63606d43c9443a647d4d9dd461120674ac3c276661bc994a891c664a6d4db4d2b09d929325384da552b27e1a13e7f8ac2d261bc2566f3fa9c8a87d26424b0d456766f69a6c11936a6c4e9de4a0679d9b54e1b48c8774ec943f8ee954ca4c236628e811a4533cecfa07f4d9030f0f293538a71f47711d3691a3ec941e4fec54ca8d96a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Impossible (0x408004801010010000000000000000000, 0xd717b550400000000000000000000000) :=
  checkBlock 9 8 15 0xaf95b2c206a334cb33b88ccad0365a1c478b340d970b12b65898c0c28e1a81b2d0e11f031038cb2e1626c834347713ad328c51abc4653a28e1b034f92c59823ce69506d39acd96578518a33b8d33b07328e5e1d6731fd2a0699cc9e6359a06cb4389b05fa46630324e398464db2f43d6681b2e164ac81a6ceb13b40cee112eb5790311f94b4cb33acd24b4fcd40e6cb4a91f778194da275a73b3ac8192acb438123314dc0c988734a91ecb8580e6af7d89117f0d1cc8f81a6c57bac85849677298fa06d34f9bc4d8256eb94b4cfb092ca5a6774f818a8f53bac0a7759a652d37780ef353da7ca310e1194e93c733dace3e04da7dd72b0954d8a306d9b9ec8f75bbd5e28c928598654dcdc9d2fcda910146679b9b64a7dcc42743d8774d97e6d48a3b1981c8c2242460659a6c7f868773988c89128e067708385acd3a0516771d43d363fc342567f238de4486f369cc42e3a81a3d2a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Impossible (0x408004801010800000000000000000000, 0xd717b550400010000000000000000000) :=
  checkBlock 8 8 15 0x44b2cb3166112956583be06699966d28e768709b9488f81894a54b365c2c12995b4e3e42e069f0794d9036991e34d9608936b2caf1a6ef9788307344b2c12269c6521369df038586523c4ee531f0910f2734d9a647c0d3e6f12213f298f844bbd5e0918c8ce51cde060875993f1f0911228dc64a30339813eeb77a068328caf47c8c0f61373b86c0c9f36827cb20f65f2bd127323d2a9303eceb34e76697795311da9c2e060f71f24ccb5983ae4e7b1a68dc7c0f64dcc6761374385c0c31662cb24e420ca6d1d6659064ec9326ceb32cda6910b95c751206d77bac4b841a24da56b4c9b11b4ad6606d95a7da71f044b4c9b1a69f1e8e619d2a27d5a930b3348898eb2e520914fb4c287312461691c0c13689418f211d5a2aa4c2ccda2cd460d3819b47f85b2e3281 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Impossible (0x428004801010000000000000000000000, 0xd717b550400810000000000000000000) :=
  checkBlock 8 7 15 0x3be16810858519549b4fceccb24d032146d01034d2e6924420d3eaf32c7788f4fc8c12f3b32cd281036a7d0247a1a4aa4e4289077b4caf378af023e76693ad3651bbc4784d9b55e15792a6cbb37c0e4609fc851f234346992e47848c3483274d26f047cec11f3b90d0cde0919ba6c3ca8e470321a435123cabd3e32c8915e24271242d34e91e9f24653c3487b69a7d3a28c27e434347c0c4a82ecee792551a2bc9d1cc4ecf70323b514d81233b3ba748ea55a70d49ce4475023bc272ef3792a40c853651890a0cd3139699de50c225a6419bca1a06420da83112d3759a4a34f851cec1fcda4ea040f29b1a6891e90b4e812e5b909a55a9f2552604e5366d77c8c106894d8fe50c256869cc843aca332bbe469f0399b53e46a4d5e09344c741dd1e579461d66949c359729 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Impossible (0x408004801010000000000000000000000, 0xf717b550400810000000000000000000) :=
  checkBlock 9 8 17 0x13a4da0c9311f49b4ccb04eb4ceb9497634e3e3ad9681048a752623a10691476330b40c0c102c569a1681840ced36ef04ed26d332cb217e810711e8eb1d10369a451295023e769d22526274124ca9b81841abc93758959129511f86b143ba3206938d0d7e4aa75a69f00aa8f81c842369b24e430b4081467786a061a69d4fcec32c26e1a21a714e91b039da4c77966036a76ae692573746e07239c89a9a73b2af0b10e85bbc24d968facc4ee3e57825e76d324cb334a7e5205da4d032b40c2ed2609336ce44f9262fd1b0b81a46320934ecec1b5264ac49c2d032908f05f9b61a93043a8d1e5797f239ca330323e40ca391828e469b06d9db4d0e2330385bbcc224c9d83ca3526cb46d0b12149b4c275264ac1a6729d4841ee730d69a7c21a1a6533b69a16ef08f036c6d365d9273b9080bb3b9a4c590a3c4693a0933ca6c8d314da126799080f26d274ef6148c351b08d9b89a9b53a11e8d9dd23239c80bb5f9b6724d42ed7e8d85a4e918cc0cdf25 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Impossible (0x100008004801010000000000000000000000, 0x4d717b550400000000000000000000000) :=
  checkBlock 9 9 16 0x8710f1509d13b2522837a762a4ae3aa913a1ccde0aa1ece66d53a7c21e2a15411b2b9294e3eca429cda3ea1d021330f10f264ce107255d97c549fc9f4eacc4a54e07d4eca566081599132921d0d23aa92666a12946a047d13e59a0c4d8972a53e0c2972a448aed669d92892d0415a8159952870894f8812743f93a7d0fa7959953298ad245d8bb7797e03e9765b2450f4129e2a0cd8a17ed35a818c731ed3f372740894bd04debb0f25daccea0de21d023da6c9924ca0a6a9113621c974f837a6cb37791a1269f234e62675d122136913c9526d1228d2d5035912226e661f4409332d6b29b244bb9ba3c4c8bb0813787943a6dde08143a6d1e5f837a642051abb2ccbf48c6ca0921a683eb4d3213e93478910fa7507d244de875da764b032663154e499765a839cd51b4342454e474914da044896a8f8184098447a644c8654491ea709962847a342651e40b1515989bc5393220c9d92887a362a93548054a36573734cfe274475029321cc3250733d926091979950e990244ca871ed3249a9d66cb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Impossible (0x8004801010000000000000000000000, 0x1004d717b550400000000000000000000000) :=
  checkBlock 9 10 17 0x4ec0ccb04f96737126bfa08ef7d8779669d928235230332e374908f658fb4944eb2e1ea913e29c7d4089565891c0c4f92a9332ca390e49aa51e13e59c94779667d2d50704fa4ccb2c8929a57749092aee061bd267d996a94ec8429da623d76484834d8485525696a9b12197b4d3e1cc1f69d9087f21e3fbeca795aa49289dc85f65392a9f03e95b499282a693254e94eb34982d60e7da244bd4e26d6a87cac29c47bee4234e1e07330a6c89234bb12131a3cde12a8f1f69d49aa420d260fea9274933e832a554eb365ca45f881090a5cca6296a9f121778995f893ad53eeb418a90ce0a94b994c54798c47a7c19c6f5f8671bd357785b4fa0d362a4044ad4c59798d02a71254bafc20c89949299a814ea997a0c531f65a9ed029f69806d409f6535108ed24a9988152a799cc4102611a9a65204098567293e82ce52548d51a0d29f2cc991332913ea94ec9411b3113aa92268204d966694e8b33ed5c5253b3ecfb2194c544a53e5f88ea2429d13292642a5761f67344899c1d7f492f831964892644daa4bb9da5526122bb29c43acc23e4a9313a4885ad34f29b04dad64e106479a64a8dafc21e4a53666a90919a82fd3b25255265aa645064a5a98a50437ad48f4549298a2d63a794d89f25426e4a8a89b6296a8124a935f899d3412eb52549741448a0c942fd2a13725256827d4c43794e29d8b1d54c8606024cd281256929b4ac9593623cfea9095499665d8794d91e08132a3c9509b6289b23d2a6f09b4aa2a9354c8423e6a379262624a9bd3513a2762a4c52a935487f0fe934d56609399c949514eb540ca5970d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Impossible (0x10004008004801000010000000000000000000, 0x5517b550410000000000000000000000) :=
  checkBlock 7 8 14 0x51966930daaf3ed443ae3e1668cc7cee11b4729c975788114e4ba759665136136af32dd659946166694688f85fa8cb34995f1d09b5794e693697208d34cd4b91270b4ec14829311f66a06f539669385a5420497658bf26c85936b334857c6572b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Impossible (0x4408004801000010000000000000000000, 0x1000005517b550410000000000000000000000) :=
  checkBlock 8 8 14 0x32a9caf0b346a749104e9be7665b142fd46146bf819722fd5f1b2362bcb32e51a0af2ba247594639d4536206a362c74172938590b30865c2d3a0a728ccf0332d8a0819b43fa14ce17e1bcbf4d9b47f49d3c51b163b312a204dd1d5e629dcb38d93509f2cea28d3163f0106510a9d5993e40c49acc9b2fc59abd410a38199649a9e62167374e41ec9b5196657d3c5163e6595e8d0a8a049f539668510351b163a093216a2b329c4d84f9954e5793459a7413aa381b1522204b30b335a341351a9d13981b157319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Impossible (0x4008004801000010000000000000000000, 0x1000045517b550410000000000000000000000) :=
  checkBlock 9 10 22 0x9f4d9673942c49844a6c1970b2fcc68a8502a65689cc4c226d129505fa8c4d9be7628e3e2a5960bf8d9dc3fd364ad4e26d7e85037a9d52cb98b14b50a38f95e27c2e51aeb1fc1bc93488fa3fd444f83597eb90b346926911fea20912e502a72bc4eaccbf454284d09a9106b4295eb95a841a049f1221fea35c9dc538a7489728504c49126bad4e54b2d8b19028d3abf08d3688d4ec7cd64b84bc7c598b33ba06bf8d89f4de0213613abf25d4627461599dc2743fd14be93073628fe4eb2e321419c9ac80baccb9f945081b148932ce42cca99784d9bd5f1b0ca30828e067d2d5126582d523031454db2d8b19404c627c2b7419cc7caf12e2629d4056657b2cb589cd4139519dd12598cb12eaf4690352c24ccb8cd140b33b9964735ce4da054afe166b0932681531949c2ea33140541197390ff46902a8a160d6b327c0de5fcaea2818cd1409b5fc66669d830a025fccc1fea726caf238a73792624d7f5198a9232e721ac2ce729b5450b0b33583797f5140c668a6d09b20c1524d40a9cbfa895e7f101548a939902eb4284ecae6107724d4657a24a29459a953014a895065bad2a43aa4b92060bf8d974ff3ba8c28cee5388165d14136879c83caa49f2a281539728562842a7c30acc1468918a8547d7e75996810b3579fe818b365c056b1d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Impossible (0x408004801000010000000000000000000, 0x405517b550410000000000000000000000) :=
  checkBlock 8 10 15 0x75c6c1a69308597ce63ad96a70e6afa285154ed342e3b29093a2929579422bc28cbe509cca2a054f311362771f3b90b5083aceb29578af2fcb93ac28c2bd36eb91851bada685ca40fe7b8f95f19069a154e51825cfe7b8f8eb5089757d06569f1fe5c8a32466e0a736a4428e6ebf8da3a034e4f0b37a3e13f0b47d22a72bcb918a958c58e93693a46a3988d3039a1dff1d10b27cd64da4448ae4af091a56ff8e86b0da9d21c9b4888d9dc3aa0572a38cc0c3ad428f91b05fc6c9e772848f848c6636af063369d65792ecb9a84a5029307b57894a1c7b6592940842c2d72a710b40972236eb25e52196652e48f95f2704b98d5f1b8c9d44b8bf32c9727d1a49a76564647fa6e5fcc4a08ff3d88dafc9f8583593a6d468934da441ee36245310d657c644186d35afd1a2fd365ca8e06b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Impossible (0x8004801000010000000000000000000, 0x445517b550410000000000000000000000) :=
  checkBlock 9 9 18 0x1cd8b453dc7c0eb53a063a852bc23eff958737589b57cd47f821ea2ff2058a08153b2c13e9d3b84e925966509d7f83fd4e4965b166aa913e0f7294740f6bf25e3665cd55e030d163a17d734926a25d7e930becb8582768a17f1f8d93625d27352d4054c7ea32b8ea1411d53d15359bb2dfeb3085988b50b35aa05724880bf3eb4c9128ea6810a74f82d57e1ed3f0b03a98b573e9225acdd02328489ec20547318d846e62a32d4912cdfe37051e56a37fa361373aa728da8d333e91b4e522639a83153e4b96a5fc2c870776296a14e852d50e26ccb4ad66ff18a2d50e598519b4c52d45aa1c46accd6106bf2669f85ae63b031451454a832cbb455a95cff4fd6608532d8b512548d8a97facc2be47038e9190a7698f646a749523e10f293fc1658a69a74ee5a8399ed4226c989234dca49757a7c11f759cc9b348539b432ce67d09b2b89b57926950419ae760a39d9acee0fa9b578a7659940879d9ae4739948a324c23ed33b895499ac24e3a9b11d4d926cb7f840cd6d3041a7ca78fbac44d1925b2c934eaa43d9366582fd5f132331f7591f5a89b2d4cb7f80973ac7cee25d968d4eace6b01 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Impossible (0x8004801000000000000000000000000, 0x5517b550410010000000000000000000) :=
  checkBlock 9 10 18 0x90ae462862ae63e2760642a0451454bfe565789181a3411a7f5495e252814764223454bfe071513b628759153290a62aa50208995a4c2458a49a6c44926eb23e13aeb5f912a913a4989da4e2a62ae51b0d0256572908995826cd244a35270d57842e8a930af41842e2a7549c8442c71498eb0972fa4d1a62c357305057a3413a8d54bae6a0aa172733a90a932a61613b35476060e6eb0ea1ce4281c740e6af08cca5d6a99aa360218a42aa4892e44a8359d6a9419a64da04215263984058a734d92e18a7324c975c81dd7e0d2bf32913351068554a361b3305936841b15424495a434809cd0a0e6931199ac052112b3fa431510a4ae2a486028186b1edfe15a735cc74ea0f72b0569cca99a90a9303da1493a4972ff09a137336283d936379ac0c3fc69a4d031b85ccc63a48490a4e531525624e320b31ee324da148c8419364d54b14898e82a527350e69545652315730d408164a28521a435d610b0b04e9a67650c9c75a16b990d7c1a512869425c902224b94ea0cc513a214a13c849bad724e426e430110e215a6628fe9d2e41270b1267b3ace6a1348419e441ca4b93141550a81926315731940d743165609b2e8419d4fe75a150324c3ae4262a4632948629cc90a1a7fa148118a9d24226d8a91348488fe652041fcf69d44875a8475a449d315734182a9c216835c895a4315948ff12eaf14212ea1275212ac0415f1334842e42835c9471510b90851cac519edfe1e4ad5cc74ea08fa74d23c9035cc548a8a71c50617f0d6986925e3f290f675889acc7b428418f63708307f9666a5c96cea628d6bf81c6502b5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x8004801000000000000000000000000, 0x55169140000000000000000000000000) :=
  (branch 100 (branch 83 (branch 101 block0 (branch 89 block1 block2)) (branch 125 (branch 79 block3 block4) (branch 76 (branch 130 block5 (branch 132 block6 (branch 128 block7 block8))) (branch 132 (branch 89 (branch 73 block9 block10) (branch 81 block11 block12)) (branch 62 block13 (branch 55 block14 block15)))))) (branch 106 (branch 128 (branch 109 block16 (branch 99 block17 (branch 94 block18 block19))) (branch 132 (branch 109 (branch 87 block20 (branch 81 block21 block22)) (branch 93 block23 (branch 117 block24 (branch 81 block25 block26)))) (branch 130 (branch 83 block27 (branch 76 block28 (branch 125 block29 block30))) (branch 134 (branch 144 block31 (branch 148 (branch 73 block32 block33) (branch 152 block34 (branch 127 block35 block36)))) (branch 138 (branch 112 block37 (branch 144 block38 (branch 148 block39 block40))) block41))))) (branch 109 (branch 99 (branch 87 (branch 94 block42 block43) (branch 81 block44 (branch 79 block45 (branch 77 block46 block47)))) (branch 101 (branch 128 block48 (branch 132 block49 (branch 140 (branch 90 block50 block51) (branch 130 block52 block53)))) (branch 93 (branch 132 block54 (branch 146 block55 block56)) (branch 89 (branch 90 block57 (branch 76 block58 (branch 132 (branch 94 block59 block60) (branch 62 block61 block62)))) (branch 87 (branch 92 block63 (branch 71 (branch 76 block64 block65) (branch 134 block66 (branch 57 block67 (branch 141 block68 block69))))) (branch 81 (branch 80 block70 (branch 73 block71 (branch 129 (branch 79 block72 block73) (branch 59 (branch 143 block74 block75) block76)))) (branch 79 (branch 90 block77 (branch 92 block78 block79)) (branch 88 (branch 94 block80 block81) (branch 90 block82 block83))))))))) (branch 112 (branch 130 (branch 129 block84 block85) (branch 132 (branch 127 block86 (branch 133 block87 (branch 145 block88 block89))) (branch 138 (branch 90 block90 (branch 83 block91 (branch 146 block92 block93))) (branch 140 (branch 94 block94 (branch 129 block95 block96)) (branch 133 block97 block98))))) (branch 94 (branch 121 (branch 128 block99 (branch 140 block100 block101)) (branch 127 (branch 101 (branch 83 block102 block103) (branch 105 block104 (branch 89 block105 block106))) (branch 130 (branch 79 block107 (branch 133 block108 (branch 73 block109 (branch 67 block110 block111)))) (branch 132 (branch 64 block112 block113) (branch 140 block114 block115))))) (branch 88 (branch 121 (branch 90 block116 (branch 83 block117 block118)) (branch 127 (branch 89 block119 (branch 129 block120 block121)) (branch 130 (branch 76 block122 (branch 83 block123 (branch 125 block124 block125))) (branch 140 block126 block127)))) (branch 76 (branch 134 (branch 148 block128 (branch 130 block129 block130)) (branch 130 block131 block132)) block133)))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = false) (h96 : c 96 = true) (h122 : c 122 = false)
    (h124 : c 124 = false) (h114 : c 114 = false) (h126 : c 126 = false)
    (h116 : c 116 = false) (h110 : c 110 = true) (h123 : c 123 = true) : Goal 199 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x8004801000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 96 ∨ i.val = 107 ∨ i.val = 110 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h96
    · exact h107
    · exact h110
    · exact h123
  · intro x hx h
    have bits : ∀ i : Fin 199, (0x55169140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 114 ∨ i.val = 116 ∨ i.val = 120 ∨ i.val = 122 ∨ i.val = 124 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h108
    · exact h111
    · exact h113
    · exact h114
    · exact h116
    · exact h120
    · exact h122
    · exact h124
    · exact h126

end OMA.APpair39a

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair39a

def c (i : ℕ) : Bool := (0x1002510228010004280048014000a01000c6028400420180 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = false ∧ c 96 = true ∧
    c 122 = false ∧ c 124 = false ∧ c 114 = false ∧ c 126 = false ∧
    c 116 = false ∧ c 110 = true ∧ c 123 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 198 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 198 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 198) (d : Fin 99),
      0 < d.val → a.val + 2*d.val < 198 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 198) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 198 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair39a

namespace OMA.APpair39b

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
private theorem block0 : Impossible (0x200400081b010000000000000000000000, 0x1029140000000000000000000000000) :=
  checkBlock 8 7 14 0x18e760799d9bc7f4455a04093c6f979e67323646cf38a9fd2aa70fe10537a156a868753990f0d61d4e6955387ca147f22b0d0fa5250a051428e34987a2ab552820632464a2851d47f0ff0d053c54ce3f88894cfb1ad0a890f90de753192a0fb199d6127356a3c115127b873111429bc414e68f1fd2a29c8f52823c3cf7081c94f2a73ea4c21e8f3187f0ba2698d12388454ea4298d0d1c43884b4ea5d1c4fe498f2a752838a1481276134c6895a842c141fde67311e7510208926a2a5291cea379533d0a937c452a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block1 : Impossible (0x200c00081b000000000000000000000000, 0x1029140010000000000000000000000) :=
  checkBlock 7 9 13 0x50c46cea031becdf1d34cfa09dce4c6611cdaa01fc9a3cd7c7f1d1521e6232f04e61e5b414df1b4aa9c59888a547d5392f22aa9139369524a90597a9cde2cc953f84752aa912aa70ea82cd61e9301c4c6a15296a03cce5158e944474f239a4c40cf246c793fad4a111b454fea54a83c90b1d0a740c6441df6113113ecd73b034e726142c155a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block2 : Impossible (0x240400081b000000000000000000000000, 0x9029140010000000000000000000000) :=
  checkBlock 7 9 12 0x1073aa5c93126a10fe1e4ea10b0f40d269521e10a9b25c1be36848f247a54feb525e0da931d52a7c88ca02479fe361d43aa3c9726c4b84ab4e7293878950d39ca4e06a5085528849cd1e5989cc6c23e8b093fab40eadd4788489c9b4f28f5682066d3ca4c27e367f0809b52f8da1e8f528479cc9708f8491f8d9fc47827e031b43cf284cf439bed2aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block3 : Impossible (0x200400081b000004000000000000000000, 0x409029140010000000000000000000000) :=
  checkBlock 9 7 19 0xf3084a2a818b84f93456a3d6a54852e2f1b4554a7f09a1cd1e3f87f4f88091b79a2e7d1178da2a7f5288a9cc8f0f326a5d02a70a72d8fe40e2e43c8f41dc29304b94f4b0a54bc0d15426ba12e2b1c49312e8f0fe143414b9741a68aa948f3f88797c4ae8280a925d23d2ea712e3cacca9047a9c9214e4f54942739683992e09e4bcc51ea76e91b0b625e5b98c550306f4792ba0a3f09569d40f24d1f4ea0ea709bc269fd260fe6f01c3571f934fe9f5a942126e11d43ccfe073429fd023cc879523fa5cea10a6f1fd264d126795981cc7544903151e71b07f0ea971ccf30f33fb8512848e103f1c9d47d549340de4f96e36790e13780dad3509cc4b3a9260e1359fc9740a3d4e1743ca9c4fa4c52e3654a2b17079538fef311649897508315487f22cba12e458c51e7552cf413e7f1be6e0df2f149a8cdcdd8a850d126f0a744a4e1e3bde64dc1bb2f95c5493079539530f70c44529313fd4e0ad399d4814793e23ca78784951e753ce12fb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block4 : Impossible (0x200400081b000000000000000000000000, 0x409029140010004000000000000000000) :=
  checkBlock 9 8 14 0x7d12d3e8a159a5c16d3e21e6759a2443c09b9dd249e971bd4a1cd025081c26f2293e5b44a9c2150f08934ad5365388510f3e90a9b27d5211f7ea2a6110f4d88a9a51e4298c3f51e4994e753cd4a10a7515a1d51e42a94b32a4428146728f52a4c33859a4e7670a6c23d26449c29f21e13c56a7d02528549d47d498184e2a52051ea7979ac428894d8369f54e0e13ea5ca70e13e90a49a6d525a85b045cecde0a2a7408733aa3ca907f5482e9fd029b56853c0422c9b80cb430837a4e067c9e7390229fd36b552853829e633b8f85a9fca74fc6c1266704498d0a975994e26c930f94d92ea7529530f07f459260ff174d93e12e2e93f495389f0fe9b5a90227ce154bf67a12e4781c5166f4485b53c6c152a79685392652c46761bb3d1c3250458d7519dc46561364994e5499c8b8bc3c4b8569cc97928b570896854c962ea52d6020ad2a54f3b88bf65e79 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block5 : Impossible (0x200c000a19000000000000000000000000, 0x1029142000000000000000000000000) :=
  checkBlock 8 9 13 0x11d4641f6bd35aa4b507dc441ae3271a3a94244853586b4a8709ad5216b490ea95569bc0bd9b9ad6a3e8bd43df6232bd41417b1d9bbecb5569ec1847d1f8fe4784752a6f27a1028f5ec255208f9ba8423b334a9bc0f68f9b81fd7b1d4a9f54a931424a84bd6a84a54f6b30934a842c740df2f5297a93998ad0299fd423d95a47af61209bced1ea52f426e7b4293b3f91ead2545ea25f610538a948c8853f91ead2556a9f1153f83a8fd1e08988cc53308a99d124a92b47c3c7083ecf52a4781f61e953592222491254e72f3783c87d358ce3f4de52cbc1532f37c3c0d620b2f2dcf52a1c46b119829b54a8f4984995f9dc751911e448ad3987349cdd2b0930a59da0a8f224b61269539cbd3ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block6 : Impossible (0x2004000a19000004000000000000000000, 0x9029142000000000000000000000000) :=
  checkBlock 9 8 16 0x41e0a2d423b255ac14f6b32a4244f649c164de73569420faa92f4ad0593e9095697a509cc7088f569ed2e3fc8f1bc96a2a0f6bd17b15415c2a54580bb013781464a7d3d93566750793786f529420f2ff4f91606b37916a52d40f6839bd1f26acc3d8216360739b8ecf64d5aa7e7a2b4176724953e47c55f67f05e8799bcbd1d4f28b5687f0459d6663984d709bcb5598bd4fa248a8204799e8fe5e03ee4a7d358fc03b26bcce7270e60e154cf4b606d2089a5f93a3c25a849f49a8a85b528136132520b1b10d99c567a0797991e7393cbc1f7399d83aa0b3d97854c6c2da3cd604b2699d670f37847e367f23c7940c4b65e4b43c9bd1e23dc2734fa9c4780f48b254f88f11d9ca1a0a3393864a09a75849bd520f3274943c8a92ccf4368fe7d01667b0f378fe8b5292704b4eb258f8999be1e6727c06b39cb64a125359341e64a5b43e7a93a3c0ea672a47e4f8a922a849d49cc167a0aa6f93cbc1d64e06b19c9a3f97bcd4e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block7 : Impossible (0x2004000a19000000000000000000000000, 0x9029142000004000000000000000000) :=
  checkBlock 9 9 16 0x9708b1ed2ead2841d6bd4f9424ba24b3070a24de4b89713e9139916a70893782057a8f2cd525a8571e65ea5c8523e87a4c0b59693430a4c929d6be0eb252d5c25ea3d4a0933ac7c6f43c3e8911f502b52a443df225c933e8da1f449bcce13087c8db2d43d22a55383a9bc15a6f45a94b52cca907b125259f48b1c22156654885569bcea970815e87d11ebd1d4f352a4c29526488889bd1e0de9122c8f14a933a89107d4892e529bdc21263f0134967d4b9226f79a9e5e6b1074282f5268f2cd5208b24cc27f5296a0fe8b1fa49d123aa5c0c27f3d8ea8f5682b5e72702a4e72737a3c24c8b2bc7d4e12e0bd3864b0749a94116eb4fa24a905ea4d525aa3c08937a152eb311e1ad224486387847a252621e8b1e69325c9f52849ebe8798c48bcc813856aa79e835a2c2b52e48acc8f02f53ead38a240ae37cf54a54a4cb50ad3996627d16097799ac5b8d82b51e23cd6599bc8b384938792509f92b84224ce4b927117ea9e5e7916a3ecb505acb68e17a71385263ac954a1bd660c2970614ba142153eb522cfb038d1cc30924a5152e755688f9fc4f61e4f8fe25ef925b0d2066d35a440969fe734743cc616d3e3aa3c708869c4f24f84f9b51e930ea3687c9b475938ca25f2787a2c5286d4348c89698ce237a951e4f50d48902b523223e7f4b91f0a9c9caf0f10930a7d160daa549c7506b4085b3c879399bc49cf29f47ab54f05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block8 : Impossible (0x2044000819020000000000000000000000, 0x1029342000000000000000000000000) :=
  checkBlock 6 7 13 0x8b50902a70579ed4e809116aa24224815a83aa5c3aa4d522029726c932265e6b0799ed120709fd6a7b4d95a548a74b88094e7d355267907b5390f21edd49bdc282ad4b9364983e9d49340542bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block9 : Impossible (0x2004000819020000001000000000000000, 0x41029342000000000000000000000000) :=
  checkBlock 8 8 15 0x2b4968530a5c912540ce952ba9c25c8b3a8a714e950dd53a2cbf2b853a449b31a0418cef0ea31c952e53ac453843d4e67112854a90d0f3779fc79aa43e8b1569a424b1b31a152e6f1121fc8911242a2c0aa6f3dc9a1bd12709273fad52a1c25f9fc828613fad4894d886a248889ecc42d6370182881bbde640dc20e19ecc4a4a5b274e47321f0326a554e7b12a2573342836a547d14e63033a564b059c901254a71ed1247458a0b2745c4947d25e971f11d414de23a853749529cce214953dc3c3e8ea8b9c27988582abc1225145ca679afe0612a7f2bc2671d4be1ea72fdee12a7f2bc82c941acfa91505d693 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block10 : Impossible (0x2004000819020000000002000000000000, 0x41029342000000001000000000000000) :=
  checkBlock 7 8 12 0x1338a9bc1be8eaf0de08537c6d2eef05acee370f08dabc8e08e9fd0aa137877c252e10a671ec9c92f1b87c1411b48a9ca124c8e236a70a799a4e1ef706aa1e8a8e68953837a24214de7d4984961e4d0a787a12d503785342c55093bcfe3bd12ad4bac44e5d67b80dd8a9866685424814b9360faa104cc9b0f9c9337ba1526bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block11 : Impossible (0x2004000819020000000000000000000000, 0x41029342000000001002000000000000) :=
  checkBlock 9 7 19 0x12b0535a9c79a5c9b09779ac41033e8d644a554e1e67d10ab1384894b9bc2c52a5a94e1624e50153a549b828a724489709ec2550a539013e81b52a894362e2548bafcaf79837a54f72fdc2931054b81e69135a9c53bdcbf4088920a9b112a73d8e110b050faf707ba15ba36a02bf49891105379e6970a73ea4d620539edfe5792647070a243be0ab14a81f6072520aaf499bc12aa740841cde6b498829bc933cd62970814b9164cc1ad0a488fb033dd26bfb58dc0f667589ee5a8812120d687cf56a7b0ea025ee13be9623b74ea6b2ba9cb148952111229d42a4bf9e839a164e1f4d60e7330fa39a1467759bc03ce5e479ea44d63f87f1cd0225ef358a1e0359fc6d9e8963f1cc1c24b3e9123999cdea7070954fe1cd62154e13e849de639cb42fe4e0b137d767a9cc161243c44c553940c1f67293a066d06f3bce1239cc127af91cbe378aa1bce67f53827cbc1549119c7320a4f978e17f91c19d4e3f8399fcb2449bc2a853cb4ad28812cda6b82c3d6a7b4a8298e67f10a17e852b4953f84aafe12448510fe0cf0f9da544ab8442857c6cff055a9ed361d41cd630343c2f9de3fbcc4090a29d2a5888520e8da541752a429acfe1d40b27d1fa54b1549bd2e01ef2f1f9ad4e751c2a90ead52248790f7b8de4b8207254d92e6b1b57e589f420b259c84164b394057e589127ba143383dc3c7f84811247339532f47d4e3e83e9b57e19c7f2a42c4f655214708fe7d37a55264d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block12 : Impossible (0x2004000819010002000000000000000000, 0x1029342020000000000000000000000) :=
  checkBlock 8 8 13 0x15e710e206f8a9c53e7ba3c18c4c64f1722a244890d3c90a27ce28b87f1ee851c437a2f0d4781360a7b1031e7158693e7153a940e72702d9cd1f0996a3a8684491e672147329445ce62a9521cd0a416024d378f70f31ea1b1540c21a71829e6732a54e9524a164958e909399ee868893dc93c1c2864781c943acfe3acf757a1e91016daaaf47a9cc610731a24f79d92f08540cb6bf1f224b35489bc529fc3e5d684a4a7309a53a02894362e07c91dd67f10d3adf2af10d81afde67d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block13 : Impossible (0x2004000819800002000000000000000000, 0x1029342030000000000000000000000) :=
  checkBlock 7 6 14 0x45a54fd1b40f73f98cfd0c671256827d06d3883a9c43f934fa20b2f3cc22b2530845cb4e2123033ece44582cc762ae10de474faf742abc9f0f21c4a11d5fa1c413727464e2632547b9d44b4b28692ae13e87b9b426cff0d1c501047c65ee938389362a6f0309c4c64a90f708ea7d99935292fd4544a9159d89182ce40e2790e2853192a25b159da0a9f07d4a9fae1929030e227e8efd43481a4437c562ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block14 : Impossible (0x2004000819000006000000000000000000, 0x1029342830000000000000000000000) :=
  checkBlock 8 10 14 0x3fa3c2030503d39c248a9f22a0b67f22e8f84887a143dcfe87934878fe7921287a3c214e71537aa4404f23381667a751c41ec7a790164ea47cae666d378bd0f26f23c23af749e727f3e81b456384cf0f08ec3d15239bc8a9fd16a51117ba0227315134445ee6d1e4a90a59a9be5e273098f8829b47903aa24da5b135979362a6228ba06670a5158829c27b3c9520b7310f3051c238a9455339be1e08e934a27b102731117ba4e979e53e0ea3e9bc144da3c9ac288408e30f25828a5f3715270c3cd66705ec54e21e4a91f67a8896d1ea7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block15 : Impossible (0x2004000819000002000000000000000000, 0x1029342830004000000000000000000) :=
  checkBlock 9 9 16 0x22442837a1440af51ea923e87831c3d364f842c95333ac9f43d1ea5083d04fa478399f4893a9c227241cfa449848b09ca6d023a922494fb095eabc17a8f9281854b254adfa8a82057a3ec9457bf5159b854af41d5523ebf63e2953987a9c29d5214e7d52854a9c1f4c21c53e0c2711f61a0fb3322aa728a967606f428faaf2a4a53a8a507d84a2aa7798610811d54ea915e892940613eabc0c27d57a6d024f83e4da731d553090a52054e448a529c8988bf44955e5493e22622eb5ecbc0c33d448384c21344fc5ce14da14bd13d2c8879842da2d7a891499c8e67c87cbad0348912809f55e25a850e187af48ba6d521fc7124a630de3f61ae11fa10d38682fd9ecac1c5d687af5010718784362e70bf4fe0472c9853e9b5281b54b39224f91124baf4a907d529ba54c04e1052b84878671ed5ebd9c9e7030819b422e1a369f51223e8791f4b5e817b2f38d044f61ae104b91e930152bf54e7904ae4a855782f4e33938487c5d4a8480f2619280c35384a04715e9aaaf03850a6b23a7992a953622e6d0a538831a2c8f11f0936af54227c70c3d0306d48b5418473268af13757c0cd60da8f508f2bd050a2e4e24b2d0f2bd4f67270838abc9f09f389e47581a954f05050bf50d52810b194766ea523a12f35a7b371c57a3aabcdd3e843cc2af14a5ea3c0e26d529115ea848c8bd11f3752848c648ea32bd579f6662327d06e9b57aa927c13e7f1cc7d256dd5ea86122766d2a418c7b9ba3c709054792b039a3d523d91250cdd7a6ea7c22a8eaf437a067b00926d54af4d631a3e6eaf01395e8d71d33d4cafaf8fd0fa8ece5150eaa937c3c8693914b112a5159d86ec544d54b113a919829114652b4ccb1a97355ecbd4ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block16 : Impossible (0x2004000819000000000000000000000000, 0x1029342020002000000000000000000) :=
  checkBlock 9 9 16 0x12a7f1051acea5f92b090715692ab1294254fe212b197ad43ec589f67d07dac4be8948abc5790d2f4f23542d62a81c34af15a3e9aa81588569e505075828f20a58a97414cc6ad589fc1e55a3e96a58838ab4811c238a94df2f056cae0618e36ef4b839c541cc9a529fc26f1b4549a4b82962a3337cbc8186f25e36ef4aa9c15b375883291d548fab1284de0c65a97b4345c4784aa2e5f5896a6f4f905092afcc6a50b118e860ff254257ead01f5439bafd1e07d5f912f340d22af08e2157e02c55a512f4b7433982d52ab1226069f3dbac43d4a5f93e23c47847a554a5395e750a52b93ebd9994306b539430f01d55a5ed1e4b0500fa8f3fc955abf3183aa5415f3d5e89f2be0b090af27cf2fd398bf13e07f4a91ea52bcde5f8a73308f528359f55e509378283aab4a15f98c03aa54f7375693e737584aab41426f8aa4ea50454e13aa952a254a5569432f29c2555a25e9752d4e508379e4538d72f2554a12ea720aad254a184bbc44847538eb07f56a943edfaa73c92b3ee0aaf79a2c0f6791f56a3bc3ec0d4a0853dad4a908f99a944954a42afcc60a542ad47382838a9445a5412eb5998e6296067d5e811d9c944aebf12a01c47d29b841862b1752afcae02e91c873d4fccc41c45df6954085a95b091095a9f6953d8bd035c9613051f60f63ed23255aa553e2451e7e9ccfe0eb35cf52f039cbd7a3ecf64fabca10ef3183c98c951034aa5ebd3dad512040af67a6b032af454b55020bd8d8f6af3bcfa1530f0ef5293f333c887a0443d5e8b8298c0a23f5c282cbc3fcce102ef2bd3397af4ae2542060aaf4bcff3bcf612a5b3ed3e730af708384f27b19d274a8879ec48a0492820663258793f1d01f9ed1710f3daf502af82c0d4e9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block17 : Impossible (0x2084000831000000000000000000000000, 0x1029148000000000000000000000000) :=
  checkBlock 8 7 14 0x1e562749fc54e628887f16639ce6a727dd297af42d51e16a8f27d111253eac4feef0853f8854794e0fe5398c4db0d520953a6468f25e07f95ce5d29b5e87daa4c32c430cfe58a6c4ae5a5697a12b3fa549b61a9df20b144a9c30d5258a55670f06f5393e1664fa249625a676784d93e892362549b918951bc9b398912548697b2333a9dd2095338f2528676196a9b09143e920914ac8d9ea727d63030a52a49e265664f88abec2f4fe9f04bc9689378feb34ab4c474399a70d4a84c96aa55e91110d30a655221e990b54a9fd66618256730d1393faf44a91d4ad1b3faa45484a98c998684666e634ad7a730c6c3091254fe97acc376622465616a48c65159bc0d4ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block18 : Impossible (0x6004000831010000000000000000000000, 0x81029148000000000000000000000000) :=
  checkBlock 7 6 13 0x2b49512f98c9c13e9123d4aaf041c5cb3378828c331892954784ab0cb512a4ccb530cde23c96a5425a634aad5073b233053f8e925b174149f57c6ca089514133a6dde5383a4c6915799e4fc0c073539f5025984cd533b13377a2aa514e185deb547848a0440ab4a549829e4e20cfb479de63187050737db3c122633bc19cc677ad506999275398624e7f49ced2af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block19 : Impossible (0x6004000831000000000000000000000000, 0x81029148010000000000000000000000) :=
  checkBlock 9 8 18 0x295ef31504f909553853a56360998caf4957bd14294bd7bbf47c91b1117bd1e622a71b49c3ed1e4b92f53952f71a62cdee74836c154a0fea75e97e720cf81a54e93f42d4de7ebde821521326d2454af7414295ef47095296ba14e9514ee9818bd7ed06ca4d22e25d669187d6187909f24d5a1269f529e6a72d5a614e61827e8ea78196a0fea72d5a7393e60a04bb3dfa81a9c4d840d7a7d23d4eb5748b5152a5139548bd52859cbc7f56a4c09c9e4dea92cd5a2a54a408b32056a4cc2ce4e7f2d4ef14a5ab3d7a9715224c49a9c7f5e8da5aa65ee610957089f5e818d1e37a54bd4c8a96182f49a99254b325caf5a86f024c8cc62553e379fc13cde4b5054ba472f0c62056a4c94aaf5383facc46e22a93a42bd3ea52d5fa0fb4a8fa12b330fb4f91f273f54a932ccb5028a5440ba51e4f8498408fa634a94a2553f6193849a948109352891408a924ce69524e2366f9d86f709e67d97a9da60204d333678de20586970673183ecda3ea55062f5a627295499862666b16abd4ba940da9924502af09aa4436a64fa0d39398c93a6434d2e93ced2a1373f98c97a4d355ea9c1332f49ebe25d6a1452fa641f4fe975e849cc51134c974aacc499114a93312f99c44fd9d8a4c441f492124fe2733706f5391efb36a54888da49a95324e57aa97bcf47d8f70fb9889ccbcaa795481fd7a9126d6a05ea9cf29717a3cbdd5a33caf0cf329e416a53af52e548a769cbc0f99ba7e928cba498849cbd7a5799ef752830e772f3ec4793e09f7db4e66931273c8f61f6711861e67a7d9bd1e34d3ea7136499d22d4a747826e6f539867d95b3b2f53e7f1f60f74b9bd5a12f335281ce669740d4e206a70a49ecb2975ab3d2b15 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block20 : Impossible (0x2004000831400000800000000000000000, 0x4081029148000000000000000000000000) :=
  checkBlock 8 7 14 0x415f6890499f4fb7b87d3eda6105699eefb1f4ce3ec9948821e7b3a9f52ea51320677d935264240cb25848fe993584ada69327e5e26443e120da51195323e98c1f6454acda408f2039966566d1e532937baa42a52e012a4928c8cff2743cf7318848994a9d2e712a256127ec9c3a4c71b3dce6054c5e6f0f04ac24f73f64e7349a9c46d06256f743cc6295a625c4bbdcd34541fcc68b8a577c6c860e67b0734a88cc6d0f8284bc65ee9919e8a92ea52c88103e98d2a40a9c4f6020734a9646d3f8f767a66120738da240fa6344ba536b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block21 : Impossible (0x2004000831000000800000000000000000, 0x4081029148400000000000000000000000) :=
  checkBlock 9 8 19 0x29ccf0f046d0f3e96ab129cc6af037bdc4e5ee9333cda4b87b0da39a644bb3d6a49c498849cc911fcc637b4cf719e938424826316cfb4507b986633f9273dce64b8931274889e368e66369cdd4e45406339c266e73c9c30cff0f0a0cde3af75884240cb3d37a4e3ac6d62539cc2160b0f8ba541bc5b95814e953a4da9352a7c073539b52a42a020fe87c247ba1edd588971254aa4c7bac43dd0f589f458887bdcfa0673798c934aa9e7607336b74424fa4f5baf70e61cdba14e7d06f98a126d9ea553206f3ecf43184bb4d0f0e606d9e9cda687a654e1e4849fc18e72d349a543e8a521e7f26e37a9cc60fd8498c43d1d4aa6526f710f3781c54e8798c879bd2a1ee6f52821e818498cfab195843d0a9346c46d4e87a54af109938a196d338d86514a42902932be1eb18baa41524acde7a18d5e0c353a2e952c420a58a14c699abe122a5150c6e9061cad4e20b3952895295526d063579520b131b0d3345d4a058b0d339b899cdd4f3d4acb44a90a4b93630d4a5884098d5207b4ba54932c425d4e58b0e5a7d878e91f620a4d14720c54979ea541ad0a0632da1e4ed273d4aaa40d6a7319154b41bd2e953a836cb60aa569be425d6a2a52a5882d60a287255898d33578970755789babd4a1b4a55acf43e87f5a93e579e4378730734cad4fe950b5048c266e7d57ac63612aa526caf2c407d3ad151b2667a414952a44cad65b23082cb5322154a51442c155e46c3e54a4a9f5626313d4c81b50b055292a0faa558b0e1e4449984ca556b1b09954867c6430a654a08ca14c633d06a52656a6d025d4a579533d889f5eeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block22 : Impossible (0x202004000831000000000000000000000000, 0x4081029148000000800000000000000000) :=
  checkBlock 9 8 19 0xc39792299075399a63183aa5ed31cd326f020cfa7509d9c33d269bc9ab0c5a837b745ac8c24eb5919ba8490969af69e15737cd61e17a7d2625ead4e142417b0f9cc45de634a9fc1de734a87311787aa4ef40d6212a27af41cc25aa9419bd2a58bbcc33fa6c3ddfa2547baa60609e7d12ab511154a944aab5de1d47f1d2811123fcd43f4eb030e13c92a2a49eef599091d21d25b87af44083ead4a55e83aaa4bd20ca54a95aef7380835293d033a8fea92d4095709bd153a4e63f66a1d606b361a5c2549939874bf52e4c62e3a482c64265024ac945a9233912a4b93248cc60625c69a46634ec5241f5ba9991a6e44af4fe187172f41a65712d4c9bd173cace5e30c1fcc6952049b2643f8c6bd029a2499053a4a5cdeb31871787a9c21eb14d89b29c4c937053989b41837a440def753a641d2913ea3a56899122b14156a7ea060613d21e63589f4ad020cf51740cfa99294975484c9cc1cd3241936630c61cc399f53256bdc1750627a7d4d94ab177810a2161e7f20e7a74a440a99e95e4618ce69925c152753852e1b453c3c21f493ccbc1950b054c9bd66af05b538d344891a0a952a44552aad04c9e67a12b0913325829d2bd3f87f1d2af29ca9404a51053f8829fd5e5481fd06af588425de7f4a8d352cf441bf44189944826d533d12584a54e93faf4ca2cc59ac49b04bbbc9a2064d8ea5420a7f29da6ad3f5029f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block23 : Impossible (0x2004000831000000010000000000000000, 0x204081029148000000800000000000000000) :=
  checkBlock 9 10 19 0x2b50a950b14f926e70bd3f8cf04aaf6729a9fe0a0fead58c9c13e6d13ead2d60a22f3d58abc2a4fe04d9f64b3d57bf41cd6219d3313c4164e15b1737a46cf5380d66d6ea9d3e2b44cad444ba424a74a44fa2456ab13f55f030fb3f85f0f6499fd660a940e9e6f2565e9667f5387ea442731d3e96a9957bdc3f81ccfe952656605aa24952469e6f0e63dd667c9fd4e0fe952a41fe0aad4fb4c1e65e24ca74f899b3cb10ad8ca4648da663025ddf254651799b9e12126ad105539267498429da6891176eac42c4de2b5266196653812b3d42acca73f826d0a136a93ecf4ad5782650ab32d47d2f4932b4a96998c22ea72567a0b2955e858a6d5a0c29b1c2dd07f25d665694ebd929f206ecc53253cacf9049a166317829e416254b747d0faad498a9152d353814d7aa72a429d2a29dd2b34bb9e1e0953facc69a9c1e5665694e930a73c92659a5c678369ba2d4993ccc56629d7b270895e8448b16eacc1cd32bd31c65ee0e959a5ca917a2f5d3270fa14ebd74c95177ed1427a952c4fe14e954f49aac64e0f991cbc9e89f56a4f050fab1578790cf5eba5fa1deaf17a7c856a14a98b84aac4a93f8a94ba4c1fd264d837cad2ec30244f2a73a4a66195e25430d2a7f2c4af4d8569632b3e51749cce1e2b4498e6a725c07d84a64c67e80e66f53a642b4fe4ba4e56a903fab5265a831d4d3353af42b632ef7b839ac45aa5c3e8636e9fa244ce122513992e06137b74bd1ac375224a99c37a5cfd87a9c0916ea9c9e9f0b5048ba64a849ee7d1e6ba1364fc155a225faaf8181fd7a43d52932123dc49c3d5209591c25197ca06a712a56a7da737 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block24 : Impossible (0x2004000831000000000000000000000000, 0x204081029148000000810000000000000000) :=
  checkBlock 9 10 19 0xdd58ccc0bab54a8588f3335497a7f02a5ba6758c0c588952c6127e86eac484af64e2c606225a69f152224911624ac3c45cf29f8190318640d124892b0f3382557a631eca927c95c3c4acbd31bdc2a4de1fb2b79986162534fcccfe10f9eaa481a443ca544a9fc1154267a9531a7da6a706f489320da7b26c465ee8787d8198dde2133d24aa54f84267a6b1629f084ac4fa9b54abc5ea56598bd39cfe166f91de1fc59bbd2ae72c6124ad173a4bd7e873caccf1baa928273acc678e71cecf4aa5ebd0b374bf64e2b4318b34c92f090d674bf55e1fc6f25c3d85f1fd2624e7f4bd4ebd3bcaf0a71fd2a2bd3225499418fd4bacdee0de971fc3d895cbc7f49af412b2b3a8ad06d37a552641aa4b5105978fe18c8aa55f20ea379f49305696cde9554a9c1fe5a7b854d3e569384c95c6f97acda61bc00de7584ccc5ebdcd32c9352a7f0f749d2ab11154a81b52a6f1114a95a7f7ba4e69aa419f154a82d52a54c244ab3e4e7e84896ab181a6c99a060fe7b077b3e66819bd2a34c254f6499fd030feef07f9988cbdddecf5e837cacef40d6a0ea3e92a6f095959fc819eeef54a5c4c895049924fd54bdc1ba912a49728c0cde10969d7ce71bc25666f91ee132f7254dea907b9eebe73af4fe0849464ebd3e59ea703ea64da2069b03a9f4c6997783ea5c0f33d3ea64b154abe6e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block25 : Impossible (0x2004000a13000000000000000000000000, 0x1029168000000000000000000000000) :=
  checkBlock 9 7 16 0x29cfa99052cbe6e8b10f9b8a78da5443cc6f716e0ff1b25b053dd4a11305036a9c7f8d9fae956852c6c8106d8da133d4aa7c4781ccdb2f3a55a5a849ab449a9c2b502795482b52631c25150fa3cd5a5a96e8110f3682155b0f455f68f4a8998fe5ac550907349893538ad14f0f3caa43f87f5396e4f879a9cb74084265ea72d41330953a7ce6273150733a933090999c90b0f47810a8f92c3c5661e15a733aa2b097da566f2b02554e6b2dc9325cb58f83a63e6d4fa1e3f42b51205b449be3e4aa9cb70ad4492a9f8d8951fa9727c2653ef77fc0c5080e69f9ea9e8781fc7e5b9e73d9b81346e1f4fe36cf51e955381f5161f4f33d16e0da6f398757f92695548951153fa2c9f043cb225c7f1b52b379e9d282a3c4abfd4af901b502895388922a7f08b49aa41fc812681fe66818a839a4d1206b329fc6d126890c623c633f8e6812a67a25ef77da9d2a1155ba556a1fa8b23c07f7492f7ba053e07ea05d2a747847dfae9276f7415266109f5393b7b84993f494e5d218c29c7f98bec934ac541d2e1415263f89529e6340d4e4b4934f853ba50547a255a115a4a72e91074a91d4add24cdee63029e5f3d4a83f4fb3d7492f14e831fdef3b012b15419bd1608a924fe9553bcc98829d3f393e4c218474c6cf79ec154b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block26 : Impossible (0x200c000813000000000000000000000000, 0x1029368000000000000000000000000) :=
  checkBlock 9 7 16 0x12f0f083529fa3f54e2941b4fd53a65aa4f21e23b3746d4e6313226e851058da94da0e705569fa9f22a8ca4621f2315b153f502262750fe2052e4493ee107e9ce5e8793e998d82469539a9c9f10f8e92f7ea5dfe18cad3f43f4c62b60a0da9f43cfd4cc6e6ab31521bd2612a1f5526f4b8832372f03fcee9e950b57e87e9f5521bc82a952a972787f16a890fe58a5427aa94c89aa64896a94a1f51b1fd2aa73182fa6697d7c25637050419865e09a445fb2f2fa6566102ad0ada29fa224c64be0a5f264b50a905a9526588a0c932265e8e85756aa2cde373b4fc3412a54c34d50e9998955aa5c126ad30836a24958da9cde0958eccc8dad4232e93a8226726d4ca9dfe11939a2aad0a14cbfc9dc344655a5381cd5a86cdd23369665ac6d3f03123464a141840a2439a5425e998cc340952667b3144646d553820ca932cdc1cd43234644291940ab45a82d6232f419123fc353eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block27 : Impossible (0x2204000813000000000000000000000000, 0x9029368000000000000000000000000) :=
  checkBlock 9 8 15 0x26c9311249a9c4c63e25c996aacc3fcd58eaa4385122254e2261a0993a912b36ac1414e8904fa24db1b3feba14a505ff257e829d127d2d61ae908d9f4ff4d8a726c894b926b106f25d164d85aa6d122a4b34989924c136693eaa4ef2cc815383ca4c2cd264b9167523626c975a9396a95a8982814e7d4494b0d07f9d54a5abf44489b99d261126d1264da0439a7d4ead7485b21a9307d32a1a7f9029b1ba97588d43c8569e4a53a45994a569fe2656e95079a55523f4673cd66973a82b5166d2d427d6e27d5a16eef5ac344b45ac6cb74a87516b192570d74bfc4d89cc15010b74592e9559b55120a5749fb1f0b795b55260812d9bc7f99c8690d8fa1e0eab30ea952a49b7fa5c935892c354de1026722dfe0a98da2cad29c932d9150758a94eff23ad5878a7059b563b01385fa5a811649ab4e66d43cb5056a251629d3f1b04bad5130d3560a040a9e327ea1a7d12eb50670be37c3526126811cd3e4d88947cff26c204e69f53ab5d2434ff0b72da04b515a9321429d025488559a5d6261 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block28 : Impossible (0xa004800813000000000000000000000000, 0x209029368000000000000000000000000) :=
  checkBlock 8 6 13 0x4c9f64b3d374ce9b08b99cb79e9ba8b0ad458955388496f3d254b12b53626c2de7a8b9ba042656a2154a2649b2b4f22643aa94a129cdd05930ab60a14a4dd2c85136ad58826d625296b250995a95b390813c85aa94dd0f2ad8291758984162515292a56a14fe08582a6c1f536b52541b4d64aa94a10449bd178292aad45a3c1ac35acca93f83ca64214fa45d2aa5284b72a5161029907f4c94b44c14a916e23cfe54a554ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block29 : Impossible (0xa004000813000000000000000000000000, 0x209829368000000000000000000000000) :=
  checkBlock 9 8 17 0xb716e8116eff0b79b85acf4b18a9fe2b50a8f02965f3d3296e2ddaa16e7f2b51e8b031d167a14e5892dfe0c6a76a8d50e22d4c72d0a53f9f51e970a71f4ad9b8996a8991360df3b26516a518d2a1031d1367d5885b9fc2c4fa17d5a8115a2732d4452a25d62ff08b4a94ed595aa458833cccc64c4f27e8a78d850cbe750f28b1ac14e3aa5c964ca540f2973aac5fe1ba630953184098d2e45c6cfd14e1fa8b4c840a5d2ad59a84bd2e4302fcbdfa0bf2f3ca2c254ea1172f4b94e3f896a5d62ff0549bcf21fa444f32f1bb050a737897cc4ea954bb5656b30b749858a4c24a6358a3cce29cad1194d926136479848556ac40ad58a053649acc12679a79c2a9054a9e3614b5396a4f4788f5b89b24b151264d8655986d5ba142de9ea99e82156e6a953310b55bc95f6953f8529d44dc24b01a5c6cd53f84cad51e7903f9e6366a8b5384894783751ead264a1236a53088f2b46ea249342c141fdaa04f549fe360fe8aa94b54796e9545c5c2145b9174d9fc22e675296e8b0b3428b14a96e811421393fa554e2147d5882727d95cdd1752a3c0c62dc6b3f92645a54a159895ced1752905031a3d2a9753952d59e82c66f570529b60b3928650c5992a7558a72ff0a75290a50845a860a097a2a732b20b430f2166751e52e1d5524284b9d5433d4ab565a0758283fe2b495899c8b08aa5656fb4455af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block30 : Impossible (0x202004000813000000000000000000000000, 0x8209029368000000000000000000000000) :=
  checkBlock 9 8 20 0x17d2a5bcbc3f65e7fa9c37a7c2f8950794aa24de7fa2c1c33d96a32918d51d29f2a48b039934639ea569e1166f7f9fc588793e87f4a8895a8464df4f27c3e92aa712342ba5021fb2f1e67f0fe4f0fd97a9daa1fb2f3a5fe970a797831c451f3f8399f5624142c52e82c7c829fc633f566109369fc89082a94fe5381866e6308f4494f0556ba423d4e0859b98cfe954fcd414e509664aa0e5e0c6b129d1e4f84a8749b4fd52831cdd5a8f09bab53e26d1e894588b0fd1532da592cb320a809627498459859aa49ea5499928851aa0a970a2c9ea54b192d2c295162cdc3054185492aa70a5309522a51541a2e6f4f05395a53409364a8ad26c4da2c959b82d5d2a507d5296a132a50fa6eac4b79ea54a741a3c28e579e8213155a94e5490a52cf44f56a5295ae99b89a8839bba49b84193c74a167a6526e0b742935067382a7cff170b54c84ee9f395291522b1747c27e471109c9454a1674b054995155296a59a2c16654cc49ab7a79118f84556e96934a54fcf5054a845d2ab50be45d2a3eab44d4969c88f97445d068f08b9a5069f9ea95d225c166d52d67305096a0b2f458263179ec54733f92d4ba542b4b51f672e94481fa993e94a9727c1fdaa528599fe330512e0fe815694ae909f2d899cbc8f47d2e1315bd3d1716e2474f98a3f3d26e4fc44fe9553817d4e88a5431a3c18d5a26d665295206354d3d1726ae9247114a9fc4b676798f3415d229e221fc3f8e295528e95aa5d630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block31 : Impossible (0x2004000813000000000000000000000000, 0x208209029368000000000000000000000000) :=
  checkBlock 8 9 15 0x957cd3c50e2e95ab43ce568bb742a4c22bb3d7c9414f62e88cdc18c9f7cbfc9e88129422e952b5f28f74895a6c539179ea55e70d05a9532b3be6e039a9ca99ecdc598ef79879cf66e2cdaa6301466ea79e9ba56a3d2a25418e6ead23d630924a2a44dacc9f4acf24344dacdd2fd1ba3a42cdba7923e9e8ba5e1f28f1d31727e6e2249bab4106e93fa9452832a94fe47a561a7f82b65e3191e6b06a9fcc62b51e95848a522a21a6f27cd5979fe6b25e27c5aa3e2e7fa567911e2b4a5869fee97ea2c29495869fe294b5458dd0ff0d59811eb13a66e79cacff09cd7e6e09559bfe5af908f5885d2c54a385230b12c902528449bc9f1fcbb3d4ac366612b2e93e95058be4ba8116a8f0175f3374a826eb17ca551e3e41d52ab325ea96acb43ab761211159c352b03abfc88b552b599e42961a59ba5fa97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block32 : Impossible (0x2004200891000020000000000000000000, 0x102916a000000000000000000000000) :=
  checkBlock 8 7 14 0x14aef3e42ddf29525e16297d75de1e6b12ddf27d3f424b015296e1068957af445d2a10a9f2555a5b820d3256a7c7d2dc895e845cfebd3e4951174aac41f5de09e99414895eade6e7304588b9355e852c67a127399bc45891bbcb145ce67eadc27b092e847de64193df2af3e839ac4589d3172543f88cac4e642be425e9f398fe3dbbd5a184298c27f24622e5e48d5345c8b828a9c9517749e6af24679848e4a6b0c2e904f929167795c9939add7a8110a2155a14a8b27e2e0735b9f41e4e642ab5f248c21646a51e4b1061589f448c733cab5de8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block33 : Impossible (0x2004000891000020000000000000000000, 0x122916a000000000000000000000000) :=
  checkBlock 9 8 17 0x45d6274ab40f340cad17568f352a542952a1e455e1aa5255629f2f44a81952f869fe793a495528294ae4f8fe5d5ea2c214ad7c8a75e892cdc914f90d8b8b12569510d41e669f45cbd3f84aadca713186a941cd2abd45c9c9b841a9453818cde3f3ce66958687987318e66a7029cf26399ab4857c899a5645cbc1025153a557a9708125f17266f99b886a7c14f2b45e5e74a055a06b22e5e812457aaf1175f84153e1337ca2e4d408e73d57899abc39a2c4bd4e27a815797e50812281939cc5147340abd62f90b199bbcfa15e9f07c9755e8112e22e813e55f05117047915027f9992eb15694b07cabd074507313f2f579ac8f12e23d425795a14e48c9c2a64d514a28babd03055ec24938e91d2af8b8e911574c5d5a0e98babc4355eb711e04bcf4f3333a61aa54593310d9391e8b0749cd5e3fab53e04c9ce9311424799ac1499ad2d020af8bd051252ba57afd1339e9fa116635e80f9a99355e14e974acf449e2e515f23a5fa7d045e0a53254fe2a6f957ab41fb490a791c14ba22c3ea4a53917453f5d24a8af29c24a615792ee9254c6bd408852669722c12b39968999fc6356be4388c61f4959fca7029cc73925ca68b74af5ff0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block34 : Impossible (0x2004000891000000000000000000000000, 0x102916a000020000000000000000000) :=
  checkBlock 9 8 16 0x295630d17a0bd92ad53e0915ed4e120b54fcbd177eabc294b54fbdc12a3b5e84099e063bc4a82f49531c9d4e8140d0d4b84caf48a84cc24975e9fa1e6068109940d4e47d2f0d5797e0a9a9ce72707e8fd5aaf4b140a1a058a066f1977a5c4b840c25f225c09a9184a2a811fb0d5eabc2656e16b055787d20abd53825e32b147d0586c0d06f311e23d4e18d2a14f2f0a73caf5fa8497e20c1378bd0d067943473c248b8436667397bf55e1ac4554e5b95e8114e5fbfe1e25409593a5ea72bce6bd12f53897ad497a955f0d12f3e826ebd93c14c673c248889aa1b2f5ebf5e6041af54e4fc14bf0bd4b93105aa264f398297f0d06b4a81c2a518cce955396e2544aa857eff81a2c22d6e418b708352af55e16a0c2995e892ad45a932bd4a89556a7ce60734cadcad0bd3187498d1681881a253256906af12a08377cf56a7e8919c449e067b56a7d0207d58a5493ab4918e6ef45c5f89117e8b2d45b31a46212850792dab448dde45ad4e611d5894a85254990e6b541a7d1eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block35 : Impossible (0x2004000811800002000000000000000000, 0x10291ea000000000000000000000000) :=
  checkBlock 9 8 16 0x109137588854887f49c3850aaf8a8712544295a2b5163f91c56b861f170ad8b96e1e5162655e07d4ce92af7b85792e7d21e1c25f1fd167b88b21245a141ac8e3f8c66157ab408b8bcce2a2dc7b0f28b0fa978787b7bb768ab3079c24fa45420a7b1e88b8ac3d5af901d30f29ab4b745827d5a8b2be6f03266848950b12b5027f15aaf15a12aad8791557b849f8b831c24319052b4fe8bc3c45d4a18c8b9b47d56abdf28f20645c81a655e07ea5cafa09343dd0326840935069159840d5e8158823ef3819b42766f3edee4ba7d4a24ee9266f707f1f4befd0feb14541b4fa3f9161c2af22a7f40cdd5a0de7dccc3ca2c45c0c16d4a1ecda8a81f51e633fbdd2b0d0b17b8528db0f7c9271430f3f43f64e3e61e8b1093690942abc97599090da4a96c294da84abc254a182a2e0609593bdc15e754148b87be43ce1243cfd4590f21287a655eb33d8af1323cd5f03434b7058c0cfa8104c97d5e50a2d22d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block36 : Impossible (0x2004000811810000000000000000000000, 0x10291ea000002000000000000000000) :=
  checkBlock 8 7 14 0x25c2be2e15f1784897256362129716e9181a0c848950c6416128f27df204798cfaa90950c68f3e93ef912b0341bacfb037a46063f81bd23034f875a7d0145d5223d0d1d62dc6f818f940c31a06f308798cbb1757a04478af23cca26683869fea93e84255f17213036a90f3ac81881a2b3386aa423dd69f52827d063dc247f0fefb04098dd60d53392283818fe6f06f40881c25aa7d4aa6c0d58799c3387d7b88175a0c3acce7983eb550a7f4a884bdc20d02eb4f80f27f98a04194fed52443d8fe9506a99c6f81881758fe7d4d86ea04d507956a7c8d84f9e4851d5fe255ab251026ac252eb3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block37 : Impossible (0x2004000811800000008000000000000000, 0x10291ea010002000000000000000000) :=
  checkBlock 9 8 15 0x9927c6c1d4ae0d68f31bac3f4dd32856b9d1e5ba2c14a4a8fa574c933799169b0202d525c6d4a0de2629a92d3232c6d52578a903eaa4ad8798d1621409937c6d0679a54a122c838a9cf636294dd378528952947d37c6d064548aa631b79aa537171337e84cabc13b37c6d4a1117eccc4c8994a84c9bd4b1b5495e837988b07ea0cde1e6994aa2aa901f499a4c6c9a1318bc6d154183ccde9926317098c6e2e7dc552aa54dc3420e4e1e71722d5e107271e6af84852a469b8784aaa4a106341a9422d5a8102960a56c8c832b830a948b152ad1f4c65ba3dd6f90955b8c624442a6cad0dd93a55d67b89512aad1b41868622a95319173cb768a1364a9bcb703ea5497269fa750f61224f184ad2a4aee13cc79837622757ecd44a92224495408ad0f2952846e92a9b3782ea54a15bc5e360b73eaa49106f9e87b1bc3ece5112682e9bc38637278a9ee958684b4639387d4950945c45cae379e63645cb71f61e950fa405faa125daab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block38 : Impossible (0x2004000811800000000000000000000000, 0x10291ea010002008000000000000000) :=
  checkBlock 8 7 16 0x116b3021eaf3daccdad513e22c8dc0ccaa90de22c19606995496e0b745c6c4253627b1b43d034cb5566851d620d526a9f22144ca0e06a504798c46e4614a6eaa5069f75842a129f2a4a10819e842c650925dba9907d4892e1342370d2049a8325c2bd027fa1404f4195e36dd4c9ad66f704a8fa56a3dd609581c6c2052ea92dc40cfaaf06d7c846dfa995495eeb4184b52b03048c6e067cabc25487be51e758339334b9faff20606ad0fd328ad409fe1337fa36ad3f60670aa51615e16eeb73a2c31a5c4d5321f43c854bad3540c9e9941821532509ed5e1026f06f4c9522656efd4592f1b04f047879ec6f081a65bafd39d1643c50dfb03099b75327c98c8b4bbfc338e74588b22efd43c8cc0d325086321e819faff4bb556675 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block39 : Impossible (0x2004000811090000000000000000000000, 0x10291ea800000000000000000000000) :=
  checkBlock 9 8 19 0x8309f3988575acc07d30abd06598375666f2bc48a7ce69b05785f2bce6813e92a930b348840b74b54d89b1d6b320d2b05077a0e06399d6232969f55ef30fa3cc79a4415eeb40d0f24ef33ea4c425031270f3ec93bccfa829ba9b4089110f3e90248a6c8506a9fcfa93599520b3399751b434dd21a6ec153e3ac4189108539a7d66236832cceb0fa2d53e734d80e6913e9ba81435271709b24493408dd215661270f0b34296aeb23a86c0d2b052360969f5071f819d60fa8157bced63709f9b9aa2d422e9ea44fa81152d55784fc5c22e7d48accf3045d027d2d49f4dabe3607b53a54204954d9265b09f4a857c9cfa9112a43439a7c41a5536b58182563b031aa1de8ba54ceb326e15f2b6aa4e1e0499f5d31715ef31d4102953d857a05261ba813bcaf4dcdc13e738b84153e6f59c6c12b3d3e83bcce57a6e2ed5759342a55e2bc734d8868fa7f0a942abc1fc5b4285b4ac3d262a413f0982c8c22e7cc150a0df31549cc4f84fa14958ba4dd68f08dbbd064990f13eeb3cd66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block40 : Impossible (0x2004100811080000000000000000000000, 0x10291ea810000000000000000000000) :=
  checkBlock 8 8 14 0xbf1710643526435e6911129b021e8b49c5dfa7c81169193c35a624c7326c8b020da68122e3e26dfe9181a9c22efd81a848e87d475d61f50d8187fc3c86917033ac9607f8ea0414293758539b5a645a3c1a739538245a70544a2a8bc364e951060ca20d36890d3869fa43cff81a9d1608b9cd36435a6a74f8226626d053c9da613993a9e070d4aad44992509f49a9d4229c830739bc751208b49a255e2468908926d5e53845cff2747a4c1fd4e4d84da2ca77face1e43c22e1ea72549b0814988923ea727ca17ecdc0fd33c7d4e15eb544c344490f3f5164dbfe0603ecbc7f5093e7325408ba25251ac9b30abd264aa05d6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block41 : Impossible (0x2004000811080004000000000000000000, 0x11291ea810000000000000000000000) :=
  checkBlock 9 8 20 0x6f5986f4da24a71260d544acc879aa93818d5132937599c8784c93e65205120fa6b5386749b4c085080c14de41a263653acc9345819d0245a4e1e10d77a1e7fa6493a9c116994144fa4512b321a6aa4e0622c459361df0559a243561e4fa4dd62cc9f29c9793f0d093539664fa044f916ff698dc24c83c341ed7a4b5aa41c2454886aa62e5e90521237a0d2314e37a7c5ec7c10d3e9bd231d82b9f46f41837a9d093dc9c5ec45671b3f8670fe29daa8ba4c065538de3ecf63625a3ebbd1724c1f62e7f6a9feb38788903e9d4f64190d53acc19e1e5a867538b69b0d5368d58793e9381844a6c3f90a26e6e8108509f5e9ec7f9186f0d69b0378fb3d87a0a7f59c6c24d361bc1f64a1962e849fc9359b55d610344a0c7f29c6b246425228e90a24424e567f9ba04488fe122b327d7a54882c7e071b0a93e93e2729f7d9155a88a9fc1bc7f1dacc930f936c141318dd3cd6f353c341d4f60f69f2ccfeff6993407dcad3254c25171056a97a1b62e3e8258b72b45cff0f4987cc245493e8ba4dd645845a9d011d45e8993f85ec2499498d613e5b24ca922d4f3d04ccacea0a73697d272701f4b6a7264750fe1f4b6931ae5609f49c9e1a24d7afb69a3c27d2641884aa51659847d7a1528377a2e3611e3f9ab2b03ab54f64c86b1019db5516b38780fef345aa479af41d5aa4facdd62367524c53a7c424ce1ec8b7facc1f68a21f5349d1e9bcac0f69122cea264b544832a7c4fc54993faf5a6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block42 : Impossible (0x2404000811080000000000000000000000, 0x11291ea810004000000000000000000) :=
  checkBlock 8 7 16 0x17a9910606d41c5d4220d322d457c3c5e96677bad368902f448acd01979ce3608986af606205a6a703750a9b059912dd9a97a997584caf5a61de85053a256a6d1de3bdd69394e69a12bd0eb3091293b75023744593d4c92244a32bd0b33f8b380c5c2f5122f54f038d822672a71130334c53853c0cd344ad61a2443ad2622f1b3bd129b087be4ef91966a76a8dc2bd2639849abc49c0d0613f0343d4e3ac40d3e40a14224b2b515e24e1e16aa71225aa260610293225d6bd4d8404e69b07f29e12b31320bd5ace5124b54f038d89ec6c24533031221370334d12b58680ef9cace1ea70e6424fb42a6daa4d07f4993620d1624c49be420526bd3bd5e10d45d12738d895c8c10a5ec25f22262e9322e1e0894cb7449c5c1266b42942f903ac94999183564a5aa6f2339bbdd610132cd440a9c8682448b93a257a42a7da68f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block43 : Impossible (0x2004000811080000000000000000000000, 0x4011291ea810004000000000000000000) :=
  checkBlock 9 9 15 0x11b59bf50645a6440566a103ecf6bd4d83ed7aaf419162050d698699d6bd0996989b759348b10d20e826abf5668904cc8c77840933235ea2f1b3982653f2717a8b418d506f7e89f26636489cc80a2d66083869f27d69a9c43d2614e4f9fc22d5253c3c22d52eb598a71a6598e6116b329d26a93a90d08b77a6de61372324c4188f49c242051f84b4c0fa81458891de1cd5e7d4d93e54c6c224112ef91abd364f952eb5e892a4c16a9b39bf4202af11eef398b508b3faf4106e739bbde6106ef27c3750a8b59c6c578a7499161168159c3c10f95a9cfa027aa636a71cc87a156606539a3d1f2cc23e4a1fe3f095eb4d323ac458a787acc8314e102d31ccb308b5994e93549d4778ef27c6e81951e7377bae4614ea94990614e7d69842c6c036a9da7498da1a4d15249837bad0f6ea1afd59a6413eb5232570ef3ea027ea64e614e4c93e7e9cd662462d62a849fa9b20c849fa9357893044bbd364993f232cdd606d47a4c832121b51e41aa4b369af65e6b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block44 : Impossible (0x2004000c11030000000000000000000000, 0x10291ea880000000000000000000000) :=
  checkBlock 7 8 15 0x339fc7b93c3c7306f399030633ea130f3383bcfa19c8537bad034183dc9c1be36732a54e03f6e9bc831df014443787d429530f03cdba658b8faeb424fe95053a561e43cfe1bd0975a4c248829bc7b3f822f0137cce063bc3f8409133137c5dd684a6c429061ff0f07f4a9127537821e4d379d64a1bc751fc3789586834a0c6f7798c27b2f9584499d1b77c3d4e09a7507f3aa561297 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block45 : Impossible (0x2004000c11020000000000000000000000, 0x10291ea890000000000000000000000) :=
  checkBlock 9 9 16 0x222a10674d837ccd2e45a243f54240a9c3ccfe5783bd126f4b94e25c8b54822c9799bbd1f131538ef80abd322668dc45fa1ec3ea5c45926a92241f50210254bbe629a93580a661e07545aa493225d607d578579be369912e4ad2610f5792e75a4c9b5484349236c6c426730f1deeb4c934293113a897448fa40843e5696c25494cbf65e6b09a3e86f1267d08537926892052e24c45a2e89205360fd3aa2c9b1255792e9354892c3ceb01b55f1d22c05327907b4d8ea12e579d66b498ef03bd165d37c5c87a5c93045ce61a06f9c9361ea7448730dd53a2e7c810a752ec5cdd75a36635088ea04206934285764aeb3ab750d0dd164ea448850f26ec0ceb49827c6d2709f0f539b533050375166f1fe6608b539b5013741166d9892f969d423f2d3aa023e9ba7f938379d4890da1fe77a664637a9c214998da891d4de53a2c05f40a9cc620a3737a5c29e620de63398fa4c63e8091f075379173111726a47017780fb493a95c53a127b09a414f65090a6f9389eb76227f8d8750458ce9945cde1d5ff3324c458405de7b24cce08e89379b4153332730537a3f2781827af90759283ece54eef3d829e7af94999c0eaff25a5c45c7d1acde24ea7424f67f11608942a2cde3f82fa2c80a64f61fc4c99d26790893d8931bca95383fd4f3945c6f0a79eaa446d4e8b97c3fd0a27a4e7d3f87fccc1d65b0911b3f902a74b98c1df25265093d83bcea3592667131959de7b458779163e9d48929d2ee7878548e66f1f41bdce8b06326d320e675036c14991b9ce8b05d45a6cde8906d19c8b2f867214de9303e934ea10f229d4c622d261cc45e5a4d0ca672a4284e685379fdd695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block46 : Impossible (0x2084000811020000000000000000000000, 0x10295ea880000000000000000000000) :=
  checkBlock 9 8 16 0x2a425b257c807d4cd0623497ea5c538751fa8b37a4625a6f222fd2452e0a4a2e5a8c9bd231194b4925a835a253e9777c6c0eaad26454bf4de5386e8f245854d25fa750445fa752f83a8fa4d3586ed6656991022b5361326b5488b958a71d5f26f4bc3c45896a22fd2452e244797c896a7c434de9744b4c1123a9bc53c8ce12f417e1e8b8d8429ec3da7da60ea0de757ca1a970753d8750eb43149969bb2f2f52f0f07b3c816a999cd64385164bd0d130325a1bc22c92973a84c9bc1b61a8796b2f41d12d325825e5f1b2629583aab4bd15a6e97a9797c3e229509792a1a15a13e539cc3aa5d7b238d87529c0ada4a6ca13097a7c9fc4a95a3f6567c8569fc8b29c1d47fa1cacf95ea5e1e116bd3f416abd2b66286a328904baf4e64a916a781ba43a93b0eaf94352e1bb3b0dd9dbbe3609b379e43a8815386e92cd63f81fceadd474ad378dd1bd2f0dead9581be672d7ca5e1e0734d93e6f29c428753993e112ad2143a4aa7537a5e06b1099879a60dd508bd4a9f443d2ab53f86b07e9cd023f4ea7d0611fa752f91d465ba992d4446920c244af4309193ab7532868954356a634b84890a4aad41852e509a644a653e12251075258c64f84fcbdbb23091af4c62c4dd3d9fc4bcbe398435023f1bb1b31a5d4ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block47 : Impossible (0x6004000811420000000000000000000000, 0x810295ea880000000000000000000000) :=
  checkBlock 8 7 14 0x811f41d31740a6c8b16a9f04f9e427cf282ad47d26a442664ed6a45cf63627ab522e2a9511b2be2e25c98a4e7f3bc40abd6a0fe9b2648ba7c4a8634b89b3fa06760fe57a0c7b45a2420e6622444a0cf222d2a0973592788cbc1163f9850225d12e97e82660a913f445ba49581a4c255d28c8414c64f9fe7615e574589725e3fa548912616a79448974abce2a0efa5ccc95414113059c92a8c9d24fa62b581941044b869222c8aa0488a6489a0cbc03fd2e92a0985024cd12e97ea9c282915a89325e975389512b15093a9d2e4aba446d2e93c45192481ed22af25c3d8af4be8a12b2a9ad22257417ea641faaf498a5abd324f8934ba9cbef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block48 : Impossible (0x6004000811060000000000000000000000, 0x810295eac80000000000000000000000) :=
  checkBlock 8 9 16 0x184af40a0c7b27c40845d273c9bd362052e3bd2a01df332695a7937a6c82a5c1224d1967a245d29f048a5e3649e2a959d89b2544892b15459fc34d02049379f52e1f43ca0a814588aa05220f67d0733d93e792444906f9d91620a6f27da67bcf43783f8de67409e648c552aa70829348da54a714ed325cde1fb2f22e82cc5020e9254de7f2646707b4ab4c4149525cc6819d853ba495264254de77c14254de7908153bf51689 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block49 : Impossible (0x6004000811020000000000000000000000, 0x810295eacc0000000000000000000000) :=
  checkBlock 9 9 19 0x2bd2532a7037a652e57a4c9d893539de8918409948cb4ba1174f70899888a925da641c69c7dfa0af449326f099224de0af83ccd2749bf444b4cf33d2764584889196ce519538708791c28937a9da624ea70af8bd041526f4b889578a76984ba64d3a0c45fb2f093a44be1265f04988a824d22532f71113f853a4606499277bac41126d818892c44cbdcce0a78d9ee3dcbc9f1bcf9398204dea7225a604bc6e7a69a2aa722a7ba4c15c8b9324e60a6f24d1689048c154e998fa13f1b8bac46e19c7304199c9720469be66625c137073ce7a4ce3669cec1033d8abe4fe6f09d9fe36499a67b9f40da8981817d263d925ee991c20e66f3f8814b9e607d3f9bd230359fcde97446360e69f47e060b12397dee09c92e76224da1ccfe6f69a9c9a04d409bc1f25d379fc8b824dd2b153c9c29cbe1dea74b822eef96cf412f3953c14ff1b1de1328325cbef706711ba79fd27379ee4f8339fc1124d93a366f0e644a7d4ed331837cf44fc54d30733793e89264f714b9384c924378f67f8d91620a6f819ee1bc9f69a9c1065f4c93b4482a4ce6f1f4fe206990f9339bc4ca7c23e5f3f8e67b539341d3273f83a4de4f9b6067ba4cf2950f33c826d026113b22cc293749ee1f3330fa7f25d622c5170b13e8fd8ba4c1d2fd49a2cbe4489f13381ac47f12ef77789987c9cc97588da0638ac9cfe40d266f01bcdb054487f3ca2d2aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block50 : Impossible (0x202004000811020080000000000000000000, 0x40810295ea880000000000000000000000) :=
  checkBlock 8 9 15 0x286469922e4744764a41c5dd27b9fc20cef9ea2482840c163a96ac48b905808998884054e7324a34d254c943230a7109329fc913ae2f059e80e66d91a64e145c8bc163a224379fc9129c0baa1539018281fe2a6f8b8a74c9ce5a950f620a8325dee2444967a951224ab853b02ecf62a036c9e7ae982c5c4b49d9767a7bbbcfe06f4ac9496a0a0df17939fc9d93b81b4d4eb5045e2a953f824a95284c670a0a7f03f9bd0a10a6f25d2ab13991245c70927829ece90613fb4d02ad0f25082d4fe81c150620a7f698951123fa843d893a54fe44c8c44b4c254fe44a0cca25c27b090971ee4ab53f8f253a549924407f30c8c9934cc67ea84e6bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block51 : Impossible (0x202004000811020000002000000000000000, 0x40810295ea880080000000000000000000) :=
  checkBlock 8 7 14 0xe6fd3aa84698e61228384a5412a4927a648b0956981cd2a8b12a3ea644c936b544873589bc214ad4141d26140af487ad5094d887c14e93bd420e1a49343297a8b0f37797b0902ea4473a7849d034915d7ab54a9fc4b4d64183bc92753e91220a5e905849fc89039d24fe8190f44ad53624ae9414831fb033bd420c212388d265e0bd77c04750ca859e9ac80c1448e062069243cbe2730f48ddef74cabc2d43c92a993783ca6415c9236a55de21eb50732f672379e68a8809cd1588837d3e4e953f879a2449caa39a640611fa129991906bd2d55e25e77a1e4752d16a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block52 : Impossible (0x202004000811020000000080000000000000, 0x40810295ea880080002000000000000000) :=
  checkBlock 9 8 16 0x4ccbc4a8d297a2ce934ca71362a52a7f07d4d94e076a74c9d2af0b12564a0e97ea5c0b3253f9d6950fd4b92aa73a89b0fa790633a94e954c82265e9512ae9709cc6994e136ad1d4a7374f224e7f1c2dd0999ec3d2a2331521e3fa9d6212a569fcfd15a4ac3dd28109575853abde60e6dd1f450a25322b489132953a444ac46e24a9520aa110a2a48525d2a29d6215b3982c3c107053a8837494eaf3182bcfa569126b7ecd412a7f4280bb3d3fa540e6834aac5ba07f6ea5449d2b057088502a4fe3f9e90a950854aac6120b13f95e9b2842d64e1bb4f3fa562a0e68507f56a4a9b13122aad3ad1d93a1e957484c9442d5120ed2a7f0793eabd4f170999288b09545a240ab3b2789569a9cda12a8b0e64ba9d6a24ae97e825b0125ae14c4f34b12d5aa6b052c63e21429cf22b5d2b53f55f0312e1cc972684b934215322667f22d365383ea652f3d358224e72d09924c0497c441d5324490a4f04b9f53244a9cf210a7310a1e51653826cca4f214fe4b8429fc759d4a739cf44c5ba0998790a54994739ea5f114a81fe7a1fd029507f99a6c3750256a5d62ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block53 : Impossible (0x202004000811020000000000000000000000, 0x40810295ea880080002080000000000000) :=
  checkBlock 9 9 19 0x22d06a72449b045a255e15aa91d23f57a6ea6c1bb178aa54fe23e8b3bc3585e91d1691abcd353a0406d539cc398834b4fa7f4a9231cc3bce669a9caf48895023a457a2a55e8b0913bce6418bd459a657a9cf20bd459a657a9cad07ba0caf398fea11d252cd35395e917e9d43ddd64883cbbc77a0c2684f66a3f8f854cbd06d30bd359a617a79778be735393645880a2c29e0abd048a6c79358e6101249ac8b5e88b5ad2c4bc3bc9e1e552a73e83c9f4e72357a644d87ed3c12aef26d2caf3f83fa54a11020feb148942a7418a720641502831fd2e02070593a5e79579de8b26c4169e53e4e7f05aa54a13f8254febd0ea2b55253932af0a797bf5174b0ea045bf4ea4f53825a7d4a942753fa0caef3024f474bac40a193c250669c142564a14e4aa05a6418539d4dd07e814b891039d267a93a0a953a41767a830b51f52a50b4c1fa4e975e8952c42c64f058bd3cfe048af54217b3505aa050b174a9fc3a4bd1f925267092666a9729e1e1fc970919cd4e1e6bd2152e4d9e4538858892e246a70919f4a7278e6429fc20506979ea5424420d0a953f829ceadd214ad4bac475899a84b53f82549135994419fc735384ca44a70a798b7426622bd4bbddde26425de6a71fc9b03ec8d025e8754b93610f77c0443cfaa74c9ac132754050a5a94e12ea74057b05026a9d02e910a2d52e1f4ea14e5aa5d7a0a7919cc9a90a974cbdd5e63 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block54 : Impossible (0x40000002004000811020000010000000000000000, 0x2040810295ea880000000000000000000000) :=
  checkBlock 9 7 19 0x2468785ebae0b3d115a490653ba42b5e61bb178790545dd6b103ed24ba1c29356843d32612c5ba0614c9127b0fa935ebdc14e589ce4e45899cf55e12a58cce122549aa9da6254e90ef8292a891e68bac5d614eef2463dabc29da69f7bdac12a673f82c5ba6f0f61ed622b5d2799fe4e0e92ecf55e03bd7a974a8ad5895f338484e6132b1092d52f4312a112bd3752e4999c30858b74bd4b95e16a7f17aa70a7374bd4b9264b24ab10975e95ae933cce1e48d15029e1e5d9e95b050ad379153f8538ff392161e950ad37ba5a622420d62495d29306537a6c498fe398338ff2779a55d629c2bd3305454415c2b5065429b48c8e67d12a4c88aa5526dd1260e65f4c9de16b151cd2a11c2bce677c8d0f5388cc1419d2b393a52ebd7b98c328595a8b14544554e9524c8aa14263178ab85ba3687f1629f22c1bcfe4fa6c415ee3aa14358829fd3e4dabd5a49492a5c185326512622a7f5a833a2b271ee735392e952b57a791e610b0f4c93e2152616b3d09932af429e62dd2b4f217a3ea5cd306ec3cce9309992d2e69a9d2a1254292a53853a5d7b0f079a2d5b157482b61e6714e1e6a76ea5c3985f4995a5493eeb58b9c5e8e121e759361d4e615b4954a2b2f3584bd7b251156eb84f2044a9cdd95a2b41385ee24c0eb33a4c54225165264a53af5d2fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block55 : Impossible (0x2004000811020000010000000000000000, 0x400002040810295ea880000000000000000000000) :=
  checkBlock 9 10 17 0x14e1d4894a8a774a0a6f27c26d5e154ce24a16b253cd2c3d8ad4d94eb12324957a53ba4c224a1fc4499d2a09524ccf1d58d042563a2f64ae99381be7a9526c27b419282b4c26722dd29305f498ad254feb10955ad450a5485a9234950b0503cd2c4950ae9a4c7422dd2126e931824cf7252d60aad1053f819c7fa5d7cf60672193657d7d2629dcebd9cc3c3782be0f4b49874ab63212a1fe4b078e8929fc494fe24d5e12a7f7799c4a80bd9c9e55e4ad2e4b079984997c2a4f2829fc4c92a23b39273254999e1e039cbe9333c3c548dd4d92a6f12a0df052560e588792c495799fc2c4de82a7e4eeb05f1232f4cea7879390bd4c8224e6bd53c65de3742152ab50912984ace4f6a73f893049c76930729c15c878fe5ac748cbbe967b5786d2d493b4d234fbdc53845c7c374b3254c826c7fa5c957a798578bd2d54e3a8f40af3d9369607f3d93672799ae0a374bd021e5f5e9ba613d90653a642f54e9324669a7dee0f73d9cc850ce1d72539849a650b3d093338fe19ce6754a845e673d24aad58c244263e1d42a55e499f4b59282d6972505ed2e4ae13c8ba2a452e6b270af4c93e4cdc31d7b8459131d05f49af5d2fd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block56 : Impossible (0x2004000811020000000000000000000000, 0x2040810295ea880000010000000000000000) :=
  checkBlock 8 9 17 0x4ac8c997b87f699ec4d86d44893c540faf94dbad626f1f25a97a5687bb74bd1a695538c2106951172ea15629f0fe0cebd2b445d5ab1374e99395e0973f91758cce120894d8fe6f7585ebbcaf374538953753e2675f7795f231ba2247f5ea5dee07d539bc12ab53d9fc0da2f56a7b3fa7da66316a2c47556870a9dba08bc9caf2f2bc9f5e842b744f9640cea76e8fa9503e966228aaf5ee3e442ab47d04597cb597af49f6984a95c6e9bc9f089378ad4fa140994195d2a4faf5d6791322f44295250cf43acde2229777a54ea748256134b4cc244a6d35383ad2a6f22e254916ea7d62e71274ad179e8831126f1eca10579ae021acea44a665e12f9ac452b7b822f2753cbc7922af76e825cf274942753dc89568539422253234cf64fcbc1325f29e228abdc0eb2529d4244ba57afd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block57 : Impossible (0x2004000811010024000000000000000000, 0x10291ea8a0000000000000000000000) :=
  checkBlock 8 8 15 0x3adde830ce5146ac2433bad1b39a1e21a15b258d8ad3e5d6734f8339cceb49c5c20cce4b845dd68d9ccde49d27050978dbcc5483da44a98183da44a97584be128d9d66f20675856c96369f044ad4eb37884bacb50f6914fc14f3399171ff0f0419bcca3bdaaeb0eb398f386892cedfe25b096ac0cce10639bcc811062070f3cd4e2070d1ccff5a9ec5a886a04d51ce066f4b934498f984a0e11240ccc40c252e49c4ec7e9716c849aa6781867758539034152e811961e19c494ce48c0c40a362d5069777821a835a9944956a7586f0fb1f99522734f98c206a721a75a0c1df033acb27d3381c54e7b4b85688aab4938693e71028c55f65388aa7e2e236a73ede65d0a9389f4fea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block58 : Impossible (0x2004000811010020000000000000000000, 0x10291ea8a0004000000000000000000) :=
  checkBlock 9 7 16 0x48c0ceb399bcaf075c9ce68f43486886a5d1ea521a47ab41be2e1ecc23cd5e10679ced2e0fb238782366aa0e7a6f7589712e37ad4d50f6ad08dced253795e2bde67d818a745c20caf3e8dd8dbad0911b088bad0f3ead51e86984374ad87844a9c2e93386a9438912b508fa4ab636970a72bcca568a4c6523868a8c643ec95ab0331bbc1bdd63ccfe13c61778a78191711eeb49c868868fd4f03041c7ccbc7f17379fe731277c9de1749bbad3343e0611d8798c6f236734362e3e47cc253d2070d79abcfa2664de2f3122e3752e86bbc1baf31bc731bb198bbac4955e4bc0c2be07096a88f11522f1b22e829ff03379cceb0de3bc86a3cc239845d4e779e4ba7f56a0488898c6e1a11e630eb318de736e86710740abc57a0e8f0551333ae4e7d9151d3783f0f975a3c47abcc673031c65e68b877cce067cc34fa04b5f2714798c19c3c8de979986f016d74e3153fc354aa90fe49e2e267373fe0645dd60653cc0c7f8466af3386841c34415158699636759fc8f5282365b81a0446cf24cd021031b2d9173e5d6730499c54a3c9fd5a434194e27f23c1d68f228731058bc6ceb039a3e2f2d40c1ccbb1d2c820e0e0ca838d9fcaf40e1a7908f1cc9a328a09fc7340d0586a456a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block59 : Impossible (0x2004100811000820000000000000000000, 0x10291ea8b0000000000000000000000) :=
  checkBlock 8 8 14 0x9abf44cd5a4484f0c681abe1e0c61f4c24baf4952b42257afd4568a81266254fe4f891be51997845ab55e50441c7c9f2bdfa24eaf17a1e65745c7d1581c3408b2983e99cc6bd8784b9ec4cd232b4c60faa52257a4a99e06ff15e43d1207f86a066114543cc2af56818cba8911723a1ead0799a4fa3ca951610f8bab51d22a44c352a0e71d0833f916a504595c832561a7ead440e0a91ab53e0713f92e45a9430a040e28b1ca547981fd6b3934831a2d021ec3da0d033cc54e1e6330a327d08798cf31ccfa7ea257b1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block60 : Impossible (0x2004000811000820000000000000000000, 0x11291ea8b0000000000000000000000) :=
  checkBlock 9 9 16 0x15e7b0bd45d024c877af4f63785ebe53e730977783995d7a3bd160bd295fa8b4fa0c4ad2e77835507175791b0f6418e69707ea062eaf5e839889212bd355fa77a0446cfaa545bcc2f4fe185321cd2208abccfe267091fd1b57af5022363bd02bd6e83f916a50fe45a447781c33329a2d522bc3f87f54c6d7a11f98c6daa813284598c733cc1529957bf4434c626e635e89198dde79a3f1b02a636af319270f3e8ef05e93e362f55e46d3e730fd43d5e931161cc8b8dbce5e6b0af1cd0345d5a0e620677ce55a6f549161fc4faa404caa55f1b43cc6459f443df20ca6327e1aa50a50a5778654fc6cfd86ad67a1179383f4e72b57ab45687322e3f5e6ad37926a922c7c84356a8345a7e5e79052d02ad354073269fd02bd5787f04d40af4ad2d4d593857a045786aa06330d10d3f91d5688cc356a9f109a296a052a2e32f38f8295168348c45d5a734f87f0fe812d4892655ebd8d8236812ba2c0aeef46d032324e1e15a5ea7c2b5df0d07b5e88b15ead272bd40c3c911198d8895e845ce53186ad607051337ca2e09f999ce5e0f937ccc2f4e69f4be6e0f93793f3349c16b31939172f86845ccdfe127799cc799053992e98cdc96b541cc4bbbe664f98e1225cff0ff3bd022464bbbcc64bcff3d8de04d37a462dc953e7308fa2c7f238de77839cbd1f4bbce361ff2f091be4ce08b2bce4973fd178d98c93878495de379ccff43c8b0ce0e69f474991030f82c9e0695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block61 : Impossible (0x2004000811000022000000000000000000, 0x10291ea8b0800000000000000000000) :=
  checkBlock 8 8 15 0x33a3c13e8f5295a54bac2060e478f9428f92a411f0999af42a5323f57b2f95839af53eaf40c206815793e15e9f11787a4e81884be50345dd6815681861e759fc1ce2eaf02655e9181881abc9f759ad7b05033c3d033ac1f68f0f9879d6813549a2072510340c3e3a3eabd0a07f86aa49f529e411e85112813e93e07d7ca3d035284fa147d07e9fcaf40d0f30a055a11ea12b4a522406175a1e8157a1a479f57ae90eb8f881b5421b153caa4ad37a1e115999d673079964e63c9aaa903cce233cce1aa53f90717a2127b3fc9c99c0c45d025ebad3e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block62 : Impossible (0x2004000811000020100000000000000000, 0x10291ea8b0802000000000000000000) :=
  checkBlock 8 8 13 0x3fc9707f328e62451f053a420b1b284fd3f9d63ac195072f0913acc7050466366541ba5169f11622f2f3a5021169908332a7d0a1cc22e612ebcc779ec9912340cba40dd30f27c41a061c5e61069f0e2e97e91e8b5eabc86881cecf33c88f4360a414c60eb47c15320f4fd0e3033bc4783cc6dde41c347ea651640c3f99449e2e7f9de73093c362a77a1e671c40e72d2693b869ec46d168783fe1e672367f26a652a0633ec6c31bac3cd323ccf72f081abe3615f1b3ace61ec630f631c3d1f050ca3988799d321fe8799cc6950eb3d88f3187f2bd061fe634aba57ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block63 : Impossible (0x2004000811000020008000000000000000, 0x10291ea8b0802100000000000000000) :=
  checkBlock 9 8 17 0x1de8132aa4a5052a65de2bc77c6ca514aeb5ec8c73038552dd3282f4e6915a94a9f0bd3291622d4af315a5a84561aa9204de3d83dc34152998d9d6ef919060deaf08b2a55ed53741065d4f91d8691eb50419753e2368b3ea967a79041cde121ad3204b636ef99a0c96bcc4362a455e68799c798ae03e95e366aa0cde995485ec54eb0734f8f337c6c43df6ff03ce66fb35927398de8156895a2e730ca338f70d266ff24b0903dcadff0f11f1ee764c873091399069f2657a0e65925a9f2f4998b8731061232539a7c9977c6d6a22c6f10d93820d3f0d3fc6f8aad43cc6f4caa4f20718d95c9f0279f4ae3d93e7dc8c454ce04f2e94409f1b3ea64de4fa0c1276a9bdd645c3be5b3d8dbcd4a95045a9422e72b58681329f22e8612e3212a4ca7e035d0732948fa985292a86ce5014fad57a27c950869953e8311d4f92a2bc4dce641a7d7b018b842abcb50ef79ab456842ab439af55e0bdab93eaf49e6e2bc27b1f2b8834f89f8baf6366a9342b5f27782d4af269ed7a8f84830a042baf40ad40d4dde5e846c9abd2561217a8f5ac8e1e0f340a1445e3647a94dd1277c857985de1de6184a2ead09f4c95a2bc1cd5b3727c578734fa2f1b268aec6d4abd75c148b82162e615681e70d5a9bc878454ca838691e7fa95162366f20422f1586a1e93a952a48c3cabca504f60ab586a4a1cc838bc6c45d0639baca1906fd4f8ad069508fa38a3cb527c1075d2796a4ba94610f61f4811c51e16b1b52c3c56827e7a4f52bac04f9864a655094a40bf57ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block64 : Impossible (0x2004000811000020000000000000000000, 0x10291ea8b0802108000000000000000) :=
  checkBlock 8 9 13 0x22c46dde11b3e9aaef11b75a66399fabd40d32af21e14b759fa42d4cf912d4ac0e4a2152d11ebd10f3392e0ceeb17a9791bbc3552b032069f99a941ff231cd325e84fa462151e8d98c879fa21ea577a640c6af3eaf67a1cc116bd39a7cf31e60e6993ce367583ec6ceb5ebbe5ea904b4a88f0f242bad0914a1d68b2ec6c4c85d399050eb4f9e4852651f2d12a7d7789e88b3bcaf759fa81cdc5792e25471458ef0c6af3e91e82c6d7ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block65 : Impossible (0x2004000c11008002000000000000000000, 0x10291ea8a0020000000000000000000) :=
  checkBlock 6 8 11 0x1226d84be45886d3781232d829b613032a4415f2109589ee6354a3c1e5f2818817b90f58840d628122cf63e4819d4b1489f44e5ee07136c15f25881fb2f958e275041a3cc6424eaf72c552a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block66 : Impossible (0x2004000811008002800000000000000000, 0x10295ea8a0020000000000000000000) :=
  checkBlock 8 7 14 0x15af7454448384a2e95682b5c2e91e50b1710929c4be1f2b829093ae2e1d28521b1740829e1e75c142b62a8790ae904d968733e94a86ac4c6f922e7084b6132b163172282c4a23ddc32b21b172654a23af756aa4102a70549b47599c267a05b53c5c4e5119b917a5a5e7cc3c88bf4f22042262e539330f1ce0a1e41e54e3e913270895688353bf5d21f63e95c3ecaf1d49c1b54e0be991f4a7288b6630752066e0d6a9282457d83ee4e39944793e8548732f945320fd849b47916d3953cadeebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block67 : Impossible (0x2004000811008002000000000000000000, 0x10295ea8a0020800000000000000000) :=
  checkBlock 9 8 17 0xfd4c8da3a92f38836bdc54dee74bf512bd1622257a459fa7d053a257a548e9318bd4ac424a75ebdce97eab4818f708b749eefd5e8fd07bcbcd63caa489538fd07b369fb030b184be4112f71e532bd3e8319d47d0718287b81826af49f40dee6d0ea2f5ee748c67f05ecac9f7b822d7a8ba25d2fd56cdc8183da651d7b835c0c17e2e897483ce06630e7175882064d849ac793a43181d67a593ca5e4260a45d257498422cea08ccadf6f73a48b70874a2ce289031bacc281850d07a9d2415cf64e6561227b818c7377b87b266878449ce32f7031a0e6aeb07ba99194e64b03749f4389121c43a4ab0f384f61d3031d2f70749accf3307b3c9ee74c3c2132b7ba5efd9b81d4d67107b7ba127da2a9d7a42887cac3f516bd3e49f09a9861e1fdd63860613e45bad0f0849ee6e19c7b92c0cd70507d94ee19583edc32b4f9438180e719239f48cbec1d6562a6070912f30830cbcfd3586d3d8e6a75ebdc18515a485e9842da1e73a2c22dc3172f845e2a8b1f4239c228636c757a4f88797d158b9866e18c8abe48e9377e9eebd07ba9c0d4ee956a040c2f37484c9ac3cd172f112e97e9620819ad02997b8970e979c0cf713e369522a5f618cfa831e60f324c0cda0e9799f516a7528529c4892447c83094ef9419e49c88b8288cbcdd3030f21e6222048974bf40e6471c4be07b9b8c73d3e8294fd9a9ed4ef75e933222fd06140829de7338188ba25157eba5050a74094a41c3f4f6a71f4fb5ebdd5b0d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block68 : Impossible (0x2004200811008000000000000000000000, 0x10291ea8a0022000000000000000000) :=
  checkBlock 8 8 14 0xad03eb5522056c24d7234793ef90750c699294fa4493ebd1ee2b45ebdc2c4fa50a161e1ef370ad3f8992850b0fa188287956a3ca10915883dcb131a44d67d0509b4bd828444fa47d7444af5ee9991bbc4c94213289408a16ac0c2f5d297839d7a778779d51e6b13e45c42c3d1e50c14e93182f60a40cdcd5818ad05ec14e9309fc8979a2c4bd1622c58bbd220faef1841d516a913e1529f1d4895e82f60a9f29458aa62e14a4893f3d3ddde658d87902d562639ea44891629f4083aa2c3e831ac62ea903ec8d1731be45296a7b8fa2143dd227d18562294f6ef4788ba3c1f4fe1027d589169107d7c916a10c63f51650aa5aa83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block69 : Impossible (0x2004000811008000000000000000000000, 0x12291ea8a0022000000000000000000) :=
  checkBlock 9 8 18 0x753ec9473af6127bd4c7392f7ec5c0b558a14e6408f98697a9f16244897538ad8a853cbdfa1327503ea5d4e44a060606358a4452a9cad285f2162811230307d5894e73c6dde0fa8d8e60cb093f51b4ca9cad2448aa068da257a3f4408793aaf46d0bd237053a4c61aaf90ef20a74c34d531a941d24f40cfa6aa054e44881a36ef10d6a9092330349cfa8158a44a904097b1b5396a424b52361d2bd409aaa731853ba47b1473dc7d278191947c233334d52dabc6dde970d5829d2a141bcc21a6f9788f1e44356a8b829e1b3397bf4e682827d7a8bcf439d7a47c244be2e5ebf5060ad379d420d4a5386f4884494e575ac6c448e12f54e7b0489d66e0913ca244ba1ea73d9aa14aa70a75297a911372254eb58dc141ed222366d4f89f244f211b9ac5c9aaf5fa1519ba2e631274ba6e878ae7b53ba6060a786c551b0194ea838da945e8974489720c86bed4efd07eaa4850fd2c8fd3297aa54191b1520c70d049208ca31c6d4a83236ad3f815e1a914482055a0ba735e840cbdfb45256419f612f7d92f41445fa81c34738e7418f71b539e40d540a9c4481b5026353af5068082f5067798c419d48d85ea4e8146cc66aa9e1220c8d8f289041a949136844ce56aa781c145684351752a0cad8d94217a7110d37a0d121f48db9c05d1c636815e86d18d4a8353ba5e68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block70 : Impossible (0x6004000a11000800000000000000000000, 0x10291ea8a8020000000000000000000) :=
  checkBlock 9 8 17 0x3ce064d369169309398c7e17c40cd641c7c8f26a047b86b4b847bdd02a91d206f7498c74a4d021e72f1d29345a244cc97c54d60ce7f07f2f9228f3183de56790f795a3d0308f4b897bdc972f8fe267157c9ac2265a1232f798a4c9dc273112123393a47e0a26d27a91478102488eccf3b7b84767299bdc99c551b26625c26c143f93be69e633781b4e66f036c0ccf1f06d9587945cbc1b4fa54a2a05b3cc14e139a3d262367f0414df393ca3c488913f9123c98c13522730791ce5e0f27347a4d3e9504f9e52a1b4711e51605b379e4549a51e0f21d26340a3c23cc62ba2c969ee0f740a3c6f998f73a5fa93045cecf20ff398288108f49ced057b840944fd24dd29f3087498c2f833a051e9327c9c893ba4c611e9f2041fcc647a56766f0fd978fef38a836a540de4798d0333a044aa7c2049f7b83f6835b748379cd2a9344ab407997bcd0511e0f27d244134fa8f194c73b4a8fd4e415e5e0fef34a8de47c546101bdee633cc0df3193c14ce894083188aa54fe4190247cec8b4fad44164e8a89108f38c55d209f2f13d31841cf60b270938c9d303368959fc07f23e765b288e2489bc0da79378124cf1546c973f86d22a714d46f1f51e630819f4da1f26f3ca4d2a22a4548aa3d05319274f15c2066d79833b84af1f24e1159e96dc21b4837983697d272f458791063f8f27b98c24e8aba4f73492a12a56cbcf2254ca20c8aa5424636e947cec988934a95a1c5d2e106941856a2c9330826c9c610df399ec153ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block71 : Impossible (0x2004000a11000800000000000000000000, 0x40010291ea8a8020000000000000000000) :=
  checkBlock 9 11 16 0x49cda48ba4184db0508982824e6d47a2445a047374ab43f902122630da9939a549792f4c8de7988b568c6479370278fcc68f06b3aab5ee46c2665e7307d16cc606d3e98d3249a3d2aa9039c9d2a0c7270a798e121478498c2d4e66f93c940e64898c9a5087349ce40e66f39c36a1e934a9eea9105568369cd2a056ce60b273dcde06d5ac142d4e636a56129f478455025d12620479478e6ad1099e887bed5aa91154265e24f4f7980e6992ecf499ab502212a949c4e47325e4a4f6127d12e0e6933790f7dab51e95a281b51e8798c2126b43e5ead15a102b584a7cf322a21f259a9c21524098c9ecbc50865285322b62a134a109a50c9436a4cea8f849e6959bcac3a63e2328e9be1e0fa912629ac7de64f824a672bd2c3aba42bc3d4f0ad15ae9294a69f9b874cc44c53ba58ad82a04a9082c964e950914192a03aa652d369aca92b891254265024a9ac8337c7c3985ac7440ab52d8287e95c7374a7e370304f8fe3f3ccc6458126f31226fa293f270ff1539884cdc49e128a975020933ac246f1261524f9cc8b13e39a4e4e6d47849cbc6f20a9f0de20a6f10539a7cda51425c9a730e6931bcea8f96833cf418e6e01a6c33582c9cda0de630e23aa544ae7292c165a8f52850cf41bcce0fe509d493a4de61bc48893a29d65e73048c265e43c93c267a811522565b05b548754890263272931353a873378734992f2d4a81d66b2774a3cfaf9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block72 : Impossible (0x2004000811000802000000000000000000, 0x10293ea8a8020000000000000000000) :=
  checkBlock 9 9 16 0x1fb2726ef71420e93e98df22b5524a9bc2541c4f2bd2b68a04ac24da7ec9c254791b4a1a29faf73da7c81836a2d3e0795e95a530be23ee93dc795e92a678791715a9f15a14b7eba47993a2c6e8fa970be17d3ef704a92e2e1526b3a479459ee045cbcbebd3e52f0fa2817def2f12e09748a6474bf6071f04ac9cf61d2ad459ee9f12f359d23c82fcbd2e15a4a97a570e945c5ccf0f9ba042a55a5e83185f36a550584874af4ad7e86309ecae728aa544ad2a56aa4bd12a102577c85295d7a1d2bd03a49675409524ab862e678787313597836c14e69f04c9ccda56a56a907d99cc6958e64bc9e9cd3ebd7ba3c074ccd5a5e9ce4e22c54916ad0f2bd4b899a5c4464e25f334b9e44b89b9cc2f6968b93ba5fa0e9369242f67226b39505d27ec7c3d88fa2c73749629f8188ccbc093033683997d2a6f0e60de671ccc63f65697a3c4bd1e48893a544aaf4e69f7bc342c436a543f552978491606d9ca2c4bcea22c754a962a906d3a86f12d549d52a08b4a9432d82be61e17c8f0e60892d9b42f9ce1a950e6162714a9093aaa5eed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block73 : Impossible (0x2004000811000800000000000000000000, 0x10293ea8a8022000000000000000000) :=
  checkBlock 9 10 16 0x589157c98c9f0de0fd97a0abd2d53e0f98681f5f2b14798c9f3fc9c0ce81378634788f4fa5ef704f89f419e50547a5e17aff27c4f89f84cbe660d65745c3e4bd84a561e1942061e7faf43be1b0511f8691f7fba42f60a1d4817e92a41441c3407d70c7dd2ff3bd4a6703ca0e3e52dfe77c6c939355297a036cd4dd40c3cef829357498c16e3e1398292a5711f74a0a818782960b0d7789721e951c2e97f9ec3d865296360a53090244d5c284895e94b1b368a54896a45c36818ce66d5e95a40cd41172ea0caf1f74a7e068b04acbcbe0fb3181ce6f0995a540634ac266e1fa994548940af4d53f86f132ef254254de3186f39c06f358eb3d4c98473779fe361128125412a6d3f66e86c7c86bbc1bdde7381802f4a2733fc266e8fcad0312f1328fa5e4903cb9c95ab9fe3681bbd2e2c411315869aa6322a3a57a2c553173bc4882b93c6f048c568b1739c9c0a5c5ca94097a4f9782a49299244a1778b10634c942bd0ab98cbd1224c9e67a2a562ef3fc6c2c5525e8d5318811522133d7382c5cf3b8f813496812f65f1b77a5c232dd4896a2d406f48994da40c141124f368b55eba63e41482c642733b276b18cc3421a969e6971b77c0d0605094d4b4b20c93829af5178d9aa0a55ec6e0a6324e7b0fd1a4a52f64e1064b8d81ee1b1b1fafb25cbf2f02d66e16ae91395aaf4f27e95e060829ece95e9fc0a9349e480bf66e1d2bd7395c39c3f4aebd2949e838dc7c255ce47e066a827a0c39d0252a5e6b0b51f65a8886ecc511739e4958dbbd16f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block74 : Impossible (0x2004000a11000080000000000000000000, 0x10291ea8a8820000000000000000000) :=
  checkBlock 8 7 15 0x2061ab50975e90aa11334b8174f65317d02ad0e28283898c524a59dc356a548b51353dcdc5f56a3c39823e618d9e56a428e90bd928bd5ac6d4a01ce12519baf48dba5420e6bd0ca4556a202759cd0d5e9ec26eb58681c4e686ad4995ec6d2a5150d17a86c6c4dc8697a7b1d9d6f70b58a89a21a8b2d4c2e90b521a5e9ec17b4f1dc6c9695569fc1ec4bcb6fb4a8fb1c2e94140e2bd8aa555a0be22a5f74839bed2aad408fb0fb97a9481039af5f6950fb9d8be0e140a2dd28287dc552aad8691d26675bdc215d21f72b4343ad0ae9256762146d70893bee0aa5070bed097b8fd7481cc8537c9c1cc6d95bed2aad05b4a9520374a9cc0a92f8ddee6d01cd52372c9e5f6bd47a4c5084798c23dd2999eee1414de1030d23ca17d85d13747902e91f70545849bdc790ff3f8da9908f3687949bec4784be1a7f9e5058fa2d7a89 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block75 : Impossible (0x2004000811000080000000000000000000, 0x10293ea8a8820000000000000000000) :=
  checkBlock 9 8 16 0x505630786c54fd0f99987ec1d053f913270fe22a455273fced4a22b315abdc4551225e894164e08cc6d0d5e8fd041994da4d5fabd215d28981a2c2d4bd3595a0e94184cd0d2abd2b4fe1f25d12d7c86f8ba0a950bead5882c4de9515a12384a4aad2d60a4c9ec3e4f622eb10a930a46ad3986eac4a941d150226492942bd11256a2c16a4cc8c44a2cca630194ff255e83792d73c5d6204aa657a7f50917414bd0bd92c8d5a7308b5296211d4f54a7f11d82a5ab18b88c9b45acb4b1778b508b994fee716ae94bc4c94a4262e1333544a03055ea0e361324149939ad49788b52aa4265ba20d4a5681b56a832b47305a9b4dd41a466b77bdc39d16890b5918848e712737a54dd2b62e5f25a56be4b539820b279ec5c1d31b8bc74dd41ac51eeb0749857a16c269ba6f03d964b60f7a28dceb3caf4a14a87b8d6710955ea2f150953f8849c50ab12862c42f62a7b3f64e1fa7b8183f4bf093edef3756823a8516c7f4aac445473ac4fe11545ba47341439cfeb193839ac4455fae9819050f6951078ba12b1116e9758398fefb425eead40899c1c1fdf6f740c970973ca0622d127baf46d037cccfe0ff3b05e9ccbe3fbedee81a544bc9599845ba5fa282fd81844af425676fb7bab61a28a852f49515a5ec244a9b4fd02156341378a92b4a10a139af6122770d2f4254ad9584a8952f8dd7a737dbdc93837a95259d856c960a25ab12b5f2041cbd0a52ac406d529be4e56ba62e54bad1e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block76 : Impossible (0x2004000811000000000000000000000000, 0x10291ea8a88a0000000000000000000) :=
  checkBlock 8 9 14 0xfd07d4887d3f916950be3f8752651e7fbdc24a7f5e82f87f4cd7a7d0de0f66f3f916958685ecbcf7255fe07f86a5448e5a12b2d1f666488414c2633fbe41f4fe1ec3f66a8b3dceabd47a9408974a0b0d498ea0378fceb2b1170d03788b1bd1f2b3ac9d2a2544987d44849e932f116953dceb4508b7f86347ccc2252621a61444f24adeefd0434f23b30a12498fa414f7959fd7aad1060ff7cc944ac6d03358109739fe7d4a8f21163e9ad7a7510d35a4e8a7b81f61a4092a6f06b459eeff0c6264bd35a3e66a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block77 : Impossible (0x2004000a0b000800000000000000000000, 0x1029150000000000000000000000000) :=
  checkBlock 8 7 15 0x4641427d8ca95090a54285698d13110694284b98d1240b84023ccb3799c552d7c893205520d2a52a41b49e8107e930289ba6942519308e188a3e5e6b11f3581ad0a811d454b84f909f3e50a40926a59e84fa149724c7eb8413e852d926215c311979e43f5033c82068f359e48942502056ce4b6498ea799e54a3f51d23e47e073d05b8a9268909612f32c544ec3cde49aa5c295047a56128d821aa542c644b92a79424938f881a542b4f24e92b81a3c4ae72384f27ca161f050933391d99870c944ac74a53f8214ff5714c2982a50a53398c649cdd3e099a24de678788cc149c9058ca942a64a8c84ec6692e106f24e7670c465ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block78 : Impossible (0x2004000a0b000000000000000000000000, 0x1029150000800000000000000000000) :=
  checkBlock 9 9 17 0x105115222633765e0ea5b49a028911b3f81e636799fcb609e9d4b3011e4e6206790309e65e731fc8f49a541cd2e27516374fd4984591e4fa243fe964f91e97a4cf24044e8eb3544433a4c23cea9f08f49a230f2672f43847c242128f3f4e611f393ca4c9d4a899cbc439129f13597a1e0e72f4fa4deea125e3c85e9e52e0df2f3e52606d97bdc388ce27cf219c9f7ba4d4203fa7c2f4c293389e44981fd26bd3cce52a1d4bd0699ca3288cbc2332f38a1e23687ce64b052729547a94404fa0a2e14a9421ac4493a3a8bd88a84958787bb8419e323caf41ee3f3ca844e54a20e79708e143a552624c8925e8713a4f41e496e13a90e52a552e444439eee10ea328e23caf421cea08898dee3aa1c93126389e57aa14faa4204fa7e887c444493abd508a1089379fe3fa75162028708cb84de9d01c60a6f4ea9481478870f23841e4c31b3ccfe1fa7f2053a950f28ca853eb509d2965e2730f4260a1d47f084c14de3a9852a0c6612f41d63a889e4374de52a4a7dc144e8ea954780f32da2c632ea249d1194e881c65098fc1417a3f3f8829fc46e5e3cd1b3f96c7330884bcc8f7da5429a5e3a83aa0485398713fbdd3ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block79 : Impossible (0x200400080b040000000000000000000000, 0x1029350000000000000000000000000) :=
  checkBlock 9 8 17 0x137050819f48b4d91ebd0793e82f6327147a941de79465421e51911140a0a43ab4358e1111309c2819acf28490e954f81a5c27d11b528691e5191c53e44428632a533a148185d3892a7783c99622870709e52a16c2ec3c294ceef428bd10e34b84fa6b4dbdc06959a1d2e0d71108788bdc7ba13054f83dcf3110f30508cbdd0a0fc0fe223ddc282984f29f2f43e869105384b65d0dd30c44f2874d847a050124a79a3647b845ece4111379749a478889348f5ec2423e3f3cd3e40847a042d8f33595a385369f309e52a0f28b0bd7b8f72370534822f497e93ce53ca6c8f529fc0ce9b7b86d08db761e285de634383386e98d2e873dc43a55020e63c8479ce228722c18d0e971113183be227f98dee4a823e066d1fc1b4c28a92f1143a6d7a8910e7b85b4aa327e84fa2c8f0b2272694592a1366d439748492e14d0e15a4ace49745836c251e6f8282682ea6dfa0fa6d9c9a43dc5da490319255c227c1a4954d942870f73f9160e28f4f8779a47f1ac8f43d1c4f912ff095438fe45a057a27a8b019e766b3e8829ee693fa6c2f4b204b81c660a8f52a744a86f088a1ce70901f63b19424de9d2022370d204318de598ca951e14a4096440c241cd1e3f837a3c871fe12950439027318e3a4552d8687f9a46f26831c443292a815ea252eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block80 : Impossible (0x200400480b000000000000000000000000, 0x1029350040000000000000000000000) :=
  checkBlock 9 8 17 0x25d0f153944b8f30303a96d2f2f112262798187323e12950255270f46e624bd1527b0144831a2427d1249a1c3aa550584a84212634b9264254222b194284d99c2293e2f4da5b01567a754b98d121cb1908aa3e5e49c24385261951e386328510f6a92d708814563284a74d6024e6303509b426e628139450826e3687ced0b11009b0f8ca050ae11033593d508396321ce225b44af4f20f2429c30f4641e519429430308f4e927098291b11e8d9d481c1481a36bd035c0c8dc14e53ac04144bd40a371111e0931fcf6064448f7eb841cd7a3a84ae5f1543dc2222e1404f289029b2f989d5176a87f25c274ea409ac930938ba227347c252aa70d63950e4a84a8f349207198ea1212b44c54fd43c43828a9c8940a543c9154f8319cd0e45416d122eced4f2f88829cf31901e5ca6b4790e0d68f0e6a727d132f10f456222232f84a557a17b1911e29c753993a506070982ab41752e4e89d1152e931445aa4bdc2fd4a882cc452e0a4389d80c3d1512f429424ce1f1139449842c3d1535824e228543d24d20e64a895829d481010f1f81c74d550c049791f4bdfa8d810e85499761f11384f20795387949a149d8c821d2a81037a1e4ba22fd4ab54126755088b1fd3a4ac1612b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block81 : Impossible (0x200c00080b000100000000000000000000, 0x102d350040000000000000000000000) :=
  checkBlock 8 8 15 0xa914a9304999e761e4a542a9c4e54a5e8a52f6324245ec660b2f23611d309e5395289312652c757a848a512644af6322141b50aa52f4938287303898d4a3a9528526c17a632fa25f69f0bd3694a4260a10aa58c8897f919085829bc2a57a0a944af4c62154b374f8299d50518c2f4fa44a6cb30ea2a5fa4486752a4c4264a9ba223549baf48531835696a97ea1e1f351053550e5282266abd7f82f66e5328e1125326e6f1b4fc0c1f49d2d82f6332f39856c144264a8caf417b432cd131143887105568875e8464c6bd355124e99d36ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block82 : Impossible (0x200400080b000100000000000000000000, 0x902d350040000000000000000000000) :=
  checkBlock 9 9 19 0x77ab5126306353825cc6a787b55093f43e89b0974fa1e5b4488b2027794e4ba24c622dfabd1352d89a97a5b11780a2d26428eaa51521fa7302a4bebd25a5cb33a94a0a54296d4e053af5fe2f51f0309c9b54a2a5aa1f5f20e3033e52529d7b0f4984fc05110a752cb480a22fd09b5291719c8f3cdf209336a94bd0f34f849a3c9f928978fbe66f0308b24d4a1aa8924d5223c80a4c19d264b91ea77c84ba9419d4e9291e935ec3e7a06316d4e449018bc6c24daa5394a3a97a12653a94d58bc3e5e7906f3c86f809260fa797c83f4de75059378d27ea75aa88854cc443ceaf94448f84d92679819fa202932261ed55988abe41e4be4550f77953115687922af94240794f9de5b207351ca1225c631e4ba1e622891de21253478ba9d06727b0347a5e84a4c7793e0f239a3d264ea2319101a5829aa45488f3f4d29d09b478c6899aa22139a5c747e8c2714949cc05270f5ea1c8a86d878bd4e839af422e715282bc3d7a9309323d4e0e6935e94a25b1d29602753c84984be82fd3aaf61201ccb4e6fd1e413a859c9113c843cc5fad554a540f2a79793e9aa0e0a54fa3f598089d8c83c9b49d079a5c040c26d2f43ca9c22d1e9d95818d1ea777ce40a5accde5a8bbe61e09f3c9e614a792765a6d03ca943caf61e09f9b8952f61e795384388734a3c854ece4174bd498934ec6414b5909ca9449af49d9ec944ec666e10a9f26e4fa3e2e053a950a1e5264394e3ef98184ea1c9314156834ce53a49839a4ca75ea3e1305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block83 : Impossible (0x200400080b000008000000000000000000, 0x102d350040100000000000000000000) :=
  checkBlock 9 8 17 0xfb0897da543fc389bd261e65e92c378fe933c845a75364789d1fc11e711fd3a9b82828964794aa9470853448e20ff8d9fd3603cc3d7a4ea24710de27a6f96a323c9027d4381f6736aa247f12d6aa1c1e4399126f3feb225afd43c1f72d37c25aa809c2752022364b1fefb3ccfe87a952aa91c21527524c80a24f2214549d4932250e153010a93783abf66284b552a4bc4bd267927632444d50934286f449e4548a949a0244a1c2a4de03c8ee365f22cea43a561e0f942a12751fc1a50a3a8fe9d82acc1368534a120c6e1448349f485224136bd4098c3e90a4d512729be1e0379aa5b529f4394c6810de2f4c6898c8852a4bd0e12a4de5e8e72f0e6fb0a53fa6cf23947ea1211e4b3ab543ca94224ea2a4549125b4acb3378728ec9b8d84947c3c7fbed2a47c05b2ea14931fc0c0d28f4ec2425669478e113796be50a254a52f4f30f82a9c2e8a4cb51b80a2a8e83788a530e29303fa1e5d2f98d0a0fe631cc7903a936861025f319270f14387bed7a039d1c6f96be4e14740c72d7c83798d1270896d25193e61a8504b5f24d474c61f285868e2a50404ea7f2587f868de032cb4be4b70a741097dd1d0f25a22021994c68940af51e1cc4b60231a241e48f96a1ef9032be5c23f8394de3fcb41f2e52fc7cff2984be926905d70a1af90e196a24b61c4389bce149a140ff2d7c88aa04791fc31c3c8e2143e5e646636729fc389e4ba0e3193e61aa51f60caa940818e221cdfe498ecf20e6931fc633ec8885b18e1e43df6a944af54e1126313479087226030f05d7c91212532cbc226930f318fe851f23cd02498ea3fa756617a8121c4c447c3ce5a0bec879f60e57f9d4811bc9a8910f3ed12438fe1d51f090de1cd0e1bc9a2230d52aa52ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block84 : Impossible (0x202400080b000000000000000000000000, 0x102d350040108000000000000000000) :=
  checkBlock 8 8 15 0xf92692a274de6b4141d64a272794252a82ab44353a39834c554a0e6ad2544152b093950f274de43cf2b121e1fdee4a83ea742a52a8288c952677b9fd4a0fe81040aa4fead0812547baa4fea53ca6c6a9192e8c658863409fa4644d92b153f54a23a295cb392a4fd3c88aa56f311d72833cf62b37052a74ce13b250448fc679cc766ef7378751522953679037a04758e97a72bde1e262677f8811a417a7584a5421a7f8aa12879120698a97a72d1d1139ac40f942cf4d645445509288c67343d626f414222fd39a1e7947a9c23e8e22aa52f440912a932847672e53c9390ca8914ae503aa3c39c1d173cbf429cbd88c252a8288eaa4bd0a52064a12a569be3a88cec8e88ea24ad29cdc0958aa96621198aa94bd92d0dee9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block85 : Impossible (0x200400080b000000000000000000000000, 0x2102d350040108000000000000000000) :=
  checkBlock 9 9 16 0x1d43a8754796643ab4b1042ab4eaa52a4202533e8bd081a1d2f1f9f4474bd70a3d620da6b25e952f55219c494ff42aa49559a4c7f8e10f9384ce932250a4a8093226925d4292b1108742be48159887568ef09798c9e6b0e29352a6c588e5708ea10a5b06d279ad2a1526f0a53788ea94529d517384bda5a565310a54840a14a53597a67498532227c881c75c26b4792f117384a69346c45e3614a4f9798c09e630a68552828a14a54999d36a7022cbb3d2c8951de8789542a2c751fd3a12643df24d2061b4d24649ec3df28f0434f98c9350a1c47c9ad1e9d04e9451e3fa554e40c87be46921e7ba4c23c9a9507f5990e40c46e32e14251e9d588232f73f87107186c6487be50aa70d28c87c98e1e2140d69d4366e713be068f528871093a9628f23212a731630395897ce5198d92c1a67213e4591e8dc363209a8b0e64fa3e1261568931194e4c24dc96887cecaf037ca9c8182d91e7508dbdd0f8e9841c31f4bc7e13739c0d1e9353883a4c7559a543e4137479ce067baf526b11ee22c7f29cba0da818614ace51921ef937ab443d162731b20e931398da069f4a8238e24fa4c56a554e0da7f095539270f0779754e4fc0c185033bcb23f881ce52af74da94f305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block86 : Impossible (0x2004000a09400000000000000000000000, 0x1029152000000000000000000000000) :=
  checkBlock 9 8 17 0x4aa241f32f3587f9fd0e3c83f9e52aa50fe0f69197a0a1d43f9ed2aad25e0897e9e452c33bfcc2873f93aa1019cf27f0f28b4a92f1ee3c90e8cbfd0f1f23c879799fcfa06ec3e12895483dcce751fc24b2f3c90e0f73888e674be1e4c4979ef257f89c9e50921c83bdcfe6101dbdca521c0ee4a6e9e4ae254793dcfe7d0f225436cbe1e25f257f8296729521cfe8b50a4c1f275438f62071f1fd260fd2cb85394a821dfe529ac2f83acbe127da25521f2ff1fc8fcf44251b3fa1c2127539a544984ccf26122c893192a43cbd42079318f72f25445a2424b4b30a0a848fa7f56a5c6e844ab4a99796a2367f828a39fc891021cca1448faa904bd6a6b8c952a57b81e44664a84bdc89889023eab449d16414f77d8595a8973ea94f60f93aa84a90e611240b74a154c24529f480833b2d4a4a8a54ead50e0fef721c144a1398359ee4544902a90fe7d49a3c49879a4c47a2cfb2d5426584364e8b3ed1216a9d11b80901152533aa84cb0a646c54c461289438ad03f5267992a8489075508a1374cb448659d50f0907150836cdc713ad1208988d2450912eb49cf243a2cb59783f515a087f9c84bd2731384f32511b3fcfeb5224fb01752e7b1d63ae8e1866a733a88d8f7473f8fd0613a9427349c252a16a84a548da12ad021cb27ca951e4aa7407930c952a47a4e0a029c75426308c9fd424e95a01f8a73943a840f2498fe729530c94111489d51e3743f8a39ccc241527254a86ec551944830c552525e28e6323e4b1150c242a5124880e6758494b4709b9cd153a9531147bec454fe1fd2a3d91947ad5ee9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block87 : Impossible (0x2004000829400000000000000000000000, 0x1029352000000000000000000000000) :=
  checkBlock 9 8 16 0x3fc0e63dcb15494a6392a4e99a3c225628292a9f11e45c30a547d0f79ca9c45ce21554e47aa4b14984fa54ad09f24d631713e10f2bc0cf34a87349a9e0a1fe47a9c7ea7df679049c3cf229c122529ac7b4fa1efb4a90e14e730a78ca4cf39782126129d3b03040a9e12f324e0a9709b9e82d92f093ec790c649cbd1282884c0c934a84b9a41ca4bcbd0310328bdc9b19039cbd368792e06b3698c9347c248d8931ce5e127197ba241cd362049384898c0c933ca554e29c53cbcf71f653a243dca60e6811ee8953c641552e4d8254c29b40827cc639cbe23095684f9126525c08f40926a7989e41cd4e1ccd625d272f126047d4ca29318d4e0fe87a6c50e4a8f11e92a1e9384bdd52dd006588a1e12955888098c24af78cc0c1950e9d528ef12a7f11e0aa954e849612953f9ec89089295de3fa1d2e0953d90e7f077a1e6621f051257bc650981a7440d0e4a81952a7b06131a1e22206f7255fe894d81ef373ed1e7f98c7285892a7b3f81e4f658d1d1e3f5fe73102529373d8571ee1e1cdff031fa12f1597bcd4eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block88 : Impossible (0x2004000809400002000000000000000000, 0x1029372000000000000000000000000) :=
  checkBlock 9 8 18 0x27a5798a5423cfa44ac445809657999848b4a91e0b63f3eabc025934a72547aa488911338f607b58c6423d53113f4aa52c9c8415499c9e9ec8f98a9c09f81c5d62072af27c4588b5793f394a811e72af1193e48e4f84e4c236d44e2a51e61e7031ce327c84f9cc3ade692abce2b1057939478e5413ced29553c147f83c91e1e3f879212a921eb14481cb191fcbcff063978f70f53a5c7c888bf46305b3a916164e69f849d612581a3d3d27c7f4bc4f4ce1f3393fa5eeb3c875a073d0456674b9c9fc224a68f08f8a9d684cbd0e07f7589ec0e727ea22792ba1d51f094a80f29faea072509f54ebb1d13999a5e92c448a95388c25ee1fc38a3c0e68f81912790fa1c44cd4e929e50172a132f01c479a3c94a6494929fc713fcfa022622631fcbc3ca7c4bcaa8f53bde321093e912a71c44d61229af99cc042071d4967222e71089a6a9d258c9f2272a74967a979e41f66e808495033e496792672f294e24647ca328aa5e710fd8bc05092e81f63b3744a1c4444ce5681ce4f223e1295088986662325553a129287d21211ea742552559abde1e2948f08f538fe45a1e21e53a4a61a09e40a68f9294e29def190f34f8539b51e0fe4953e6d7583cce61ef90f9308399b51f0982a8484825d166b088a5e132f3dd1247839c252a1163992e4d45412e3f9791e87c24790a227b31444f29523e2233d4bcf222b114bc9b1cd2a0f239d352f7ba254e49487c440eb3cccd1588a2427dee43892a5e9f43cc63f83f8e6751b443a251f0950808f84cbcda731c484a244c5c20a78ed4453cc52508f29e633d8184fa9dd6791c24044651279080d2c8a8f8b835a24a184a1c22a515381e54e92c75157083fa048f2850f84bdd52dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block89 : Impossible (0x2004000809400020000000000000000000, 0x1029372000002000000000000000000) :=
  checkBlock 9 10 16 0x4b9954a7f224dd16a224a97e85a9fd4a6109d224a55a88f6ecf454843cae871fc8f50854c943d854c953e4d08144a3dba4448aa23191498acac0fa8715c7ba39ff255abdc23ca55a8576e83dd4a5714a13aa55aa1e1e1ee577d887a1d2e16aef3ec97061529fe4f91e3fc4ec3d6a3fd0f0284c27f8aa1ea54ba1c4391e9c93e212dd112b5284873088f07f43caedd10e4fa8552f729ccc6e8dd4f9de27c152654f92e77b742bcfa11130cdd2725e02b53583eb744644b843a0612dd54836c04dd0ae99a1cef508971fe8891943e66875aa240b53e9030f224ba1196aa052ea79788dad42bd16a78282e86e95d0ea12d42d6221cadd3ecb58ca3689077a243be1e87112b53ecdd3088f087b85023e91284b7488a6aa154ccdee63012e4d84a05ba1256a4bc44ad4fb05b6e9f69f358053b75027b27c9a7f0817793eeb828ff07f06544c456a7d9ba7b03d9656a7da7d2a2bc54a7c18d123f87f4fa842064a8e8266ef1fe4a8184872ab4a727cff8cb75ee7313a12543a74a7878a78280fd8bc3cd23ea0a8711246dde7f8875289d47bdd4227c1fe408fb258c854942ef27e12f70424d73d3dd52425428912a1126312e7b07b8792e81778894f8637fa9dba20b3b115274a17ba0b1923614d8cbdd0507b8f91e57cf49250c24232f73182da3d0e8912a21e329cbfc23e0a4381c60a9d29c3e94e23d3af78ca956b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block90 : Impossible (0x2004000809400000000000000000000000, 0x1029372000022000000000000000000) :=
  checkBlock 8 10 14 0x2044554a27c9157bec1e52a4e88ca7509224fe13d3ca553e1628927d5eb51095a895102589054ac24fd5395a2d42056a952b4408fa93a9e5e1114ac24a52d53e111538fb1977a5c1de574a8a11ba3ca553e13ead102a702249f81c7d4e2249157ad47b83cc0d2a40c226063996d3e43b74f6eb13e1130f23c3fdca7308929e1f3d3c83995c7b4a8579ce0a47d2f053a7e8257ad439c1410ea1254a73f8734fb75d609bc9c50c260a7f01e66ea75a919035c6e6ea5979f628429cd229dd6a582a7c759091e5f60e62132782a5ea7224955aabde68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block91 : Impossible (0x2004000c09020000000000000000000000, 0x1029152400000000000000000000000) :=
  checkBlock 9 7 16 0x24b3d1524a9fa7512a8908b7fa4a10a6b53a4c47cff8d83acbd1f0de8927612b10f20f3394a8175273d05d7c9fa752250ea125e1e66f10149912549e50e044cbd0f3329c4b50d31ac43bc49c94f30310e58c252f1901ae4a7b4a8b112b33a54870af4aa7243c95262747cc0421d529508996a32ef09e358de102638da9c248953c8811e48754c943a8895892a3f50f094b81f2a72eccd250f29503ec043ec952644a2e7ea1d430f0b1498498ff25058cb52726c252a0ef458dc212693f87b4583d94e3d4090a4d081a4e4d84a553a24a93080926399c3253783da4c43cf70138516953c8102b13c9f32509d2565b090817c88ea04b134a9d2e1f27507992a4ca7275430503a9e5054b93628b09464077d2c8ea72b84148e70a9c7f379ad3a085889e415dfb094a887a9c2690f28b094660a9d01fe2e849650f7e8853ca54f621425cc61e5d68490926b177e9fc45d424aa12754384e9d4951e485206ff0a74293a49509829094ac3c27aa4a16224be3220a69539748f8ff81b8526dd03fa1c7b3c81e52643a55fa0274dedd4088c9e50f1b49c142634392f13add255270f9991904d9ed2a509e4142878c8a1254f30f3e44b8794383a9e49d139a1bfd27039287ca0440df26512d24efd1c2794a9ee2e25c4149a1b4611ed260ff2d58a5409b6e8e50249a7612bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block92 : Impossible (0x2004000c09000002000000000000000000, 0x1029152420000000000000000000000) :=
  checkBlock 9 9 19 0x50afcdd09552bac7c92f19cd63e50112f6298c4aa0275081c752ae15788158825a6b37cad520a98c9fe6f03e4de6b2027d5291254c3d2e06f439ef3711e0732c93b1d37a540ba6f23cb27c87d388ff808799e52aa5508434c23852a21a61529363dd62459e452879cde07191ee2067925cba0c3394ea841170f93a5a911ee2074387bfd7e12b7b84752b0f70a32a96eccc1f602206329a8bf14a2849554a1c57c16724ac1f4f25fa943eac44aaa5c217e7d1f2a12549d09d8cac4829ba5086f579cc10f0f3c8ff508958287d0a6136f94391e3ea94af5fce60625448a84dd7580959cc155e529e4206911c230a06a50fab13cafc067529e672a13741c27987850cc5baa97bc9497887bf5ba0c2951038290548afd5e0c29518a9712a464fa4e8f32e9eebf58c244252249d2a1f30f4050a424f9277193ccfd087a5f2d10b192a4de6b0ba18e1e709e6b14152e018a63415f29acbcbb0f3f49ca54978de0fb390eaa987a0af75083f6228946509070a14d2848e1549ac2161e84c14384e647e124291e1126154a5419c8f8e82a6671d70a4a1532584bddbaa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block93 : Impossible (0x2004000c09000000000000000000000000, 0x1029152420002000000000000000000) :=
  checkBlock 8 8 16 0x11b5fa5c10b175fa942957eaf1094a84164f094b8971097da5505379197795ea706f5793a11958a3c9509526bcd4e2240ce6f12a7b23ce6a7275ba50bac374d61def38283fdf6953ccf609537bcd5e5088725425e7798e6ec529c0f21adf33d2561efb04a94e6b7787c9f4fd08c9f4baa70fd37875964f93cb15427dbcd4a8b07b98df61092b8c6709ac07f36b8431c249d929f6f76e831afd5e18c1de732b811c84a5e672f0e6f731b75053ed4e08b9fdba7318aaf25cbf3d8202c53cc6cfd12d8484666b17508274a681c5c3dd3b096eaa50e1169d314a712f9984ec960653c641f279438459e58a7ba847b8c67fbec273258d8874e98a1eec53188ca144b88507f32cdca68ca1c494c6f79986d10e9d09cc653a4658a7d0408f2636290f1781afd4a9b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block94 : Impossible (0x2004000829010000000000000000000000, 0x1029552400000000000000000000000) :=
  checkBlock 9 9 16 0xb320607c9ad23032ccde3da9c25a3e9be068f08b9367a968a75293d4b58a404f93ea4c81849c3df221e958482160652a3c9346c2152614e8522e2965a8f81be49504b64a7324caf4ac249a0a526ef91a6069f2cd5a2069f24c21c9386a9410d3e4de40c0d1e49b1440d3ead3cc14152a503ec961245d52733784663a6f25a4b5f27d15227b1543cdea531909014666f73781bd2b093dd1e733fd0f3cd4e1170892a5ee84a54de479cc2962af35780e28552ccc8ba4ef306f18a6324ef39bc253efb0154de439cc20b253790303848232874150f25c0d3a3187b102488fa6302ccb50d318409644b4c70f21e0719528408fa630869c48131c641bc294814466e87a3cc626e8798c891123e82949a8f2247da6c0cf691044934e647a555e02064eaf4888cbdd2d46d1e6322e11247d2482a5612730819b94a124de4149398c479ee1e079489ac891194269a4251e63092cdd1e7b579ff03039c265e18c7b24efb57bcd4eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block95 : Impossible (0x2004000809030000000000000000000000, 0x1029572400000000000000000000000) :=
  checkBlock 8 8 14 0x9103794e4d1f50a932b429d2629c39a54ad1077ca129d37c143fd5a4e82b4f27f04b4aaa44eb84de15a254df2f15b1f848245f2631e41f24b24c8e850ff2a49a955386f2243bcca7911b4291221a6f494f284ab49d8c82331d81c94464f942a9c122ad254830982843c246f1262a4de439250de8508937ab4a731cbc14e5537892a14a72b4c71b87a5c3e90d438fe10d1369333494214de3f9f526548063889e519999843c83c98c7592ab5094b8f304091cd6931fd3a5052d22e969344983dc3c9a82c243fd0e3faa52abf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block96 : Impossible (0x2004000809010002000000000000000000, 0x1029572420000000000000000000000) :=
  checkBlock 9 8 16 0x86c6404f934832d2bdf286a9c215f21350d53a943e54ac509a950612c9257ca124952a9d11d708549bd12112a91ec2ec054e4b54a2144bcd6479122eccc18ce13391ea745d8a1c27101dbdd0e14f4d80d2422f014888f53be4fa092c76327c8810452049a86abd4e85070a3e2e204f94354ec5829e4319c21e4893e481c64239130f10d8fc14f33854e0c6709bc384f6ff43d4a26e6b0ba869c41d880cbd0735ccc96c243d8389ee3e889fe8780e66f288c72d43d0597a9d8a4ea5c2c98a4a83f964954e81e51f0d035c650a3ca9471079c64d643a74952062149d1351e8087bc6515388871fd2a6f998a48453c91e4b54a409f24d09f35823e073b414e20a4c0ce29f7ca7495929034543da2b2d119428fe9d22a1c5154e91570a1a8f1154ea562e43c43682489ee3dcdc8794d7b8ba710ff298537bc9443d152ca1a4ab8448a2a0c657c0e4af93e82047f57a548f89187848c3df222af9244ba495ee7d11e1c5f23e879d050540827d1e710fa6f21c7f4aa7612bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block97 : Impossible (0x2004000809010000000000000000000000, 0x1029572420002000000000000000000) :=
  checkBlock 8 8 16 0x2942962a14b274f90957bec2043c9fd124241038c9350a3892aa7086a162240b153e08153a249f57ad408f095a83ed3e3f9de88c255a20416aa534a322b6127f1112948143632ef53a5c4f9024a814d3f370e142cb54a10242a7c38a5c9526e4650e034964d7494b95ea55a88ba7c4bd6a25af98ba962a1229f2540958d9356a46d5a9784afc37822e85479bd3e2324b49f7c8424f99ba3d8a4a9bd4e0244a35f37a9c8712f2129529cb69f5a8ad23c40d3ea718a4a81c53a6292a77a3caf0f94792aa7819bcf323e08ca966e978e7430819bc0c49d171578ca873b818e66f47897d0c8c9bd012129520679a9d3e3cc2066b62912912949f23d5eb50b5478232b552a3c23c855aa7cc609f26c248c90a2153e5792ab579afcf6eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block98 : Impossible (0x2004010a09000400000000000000000000, 0x1029552410000000000000000000000) :=
  checkBlock 9 8 16 0x7c9d424d0f3301f3272bcbcd62670f0ff3fc950e3c83fd16870614ea141157c90e4e93e5ecb4b88f87f47cf33d0ff65a1c3ca32f7499f486812e7d92bf50da0827e0a939c81ecde9f22c339274352537927458fa933c8434de9354a5406b7ca74fd3892a32c9525cfa0be13b49379ac9545848949969643293d82be5192a44387bd752d8c8931499ecb5f24b5526d1261452a0b6931d50e7d04bc6ceafd9285908115d92a9a6d455ee1b53b195aa3c1265d8aa4e7e8631373fa1c3da5c47a0e933e83aa7c970216327f439ac455e69399813c24cd61d52afdae8fa9c9e43e84cdef5d4b4daa4c6412a8725ceaa908f1f46b498282492a67a7d8a847c549706d3ea4c09a8fa48e2524a93e9d65af992824a6d47c64928813c86d479227f5aafc43d1544440c141f49daebde322540e325ae91f04999cc3254abf45d09f938fd8fa330d3c823e4e409ac9f04898cde459273c88f12e0fa97244de4b51f3d35cbc1c65a4353d24e4e87c15f2a7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block99 : Impossible (0x2004010809000400000000000000000000, 0x1029752410000000000000000000000) :=
  checkBlock 9 8 17 0x7d8c84c4f31b4b48525b155f84666ebf2323ca9d6a09d96bbc97a9c3f88cc554eb525516f30a4ad53a5f83dcfa3fad43150ebf07f4b887a1c9f1fc975a80faa93fa1c9f5fc6c438465de7fa1e874b84f9ac2769272a1d6a232153258a87d439fc9f5f94e664cc0a39b633252333330afc1f4164fb1930ad40f27d5a92ea703e6730f25cf21193692e3cccc8ac5d7ec5318a70a762c3c043e6f41439f53a1de7b53a5c1f6320494391f194e9191e54eb581a6c3e6723f86d06138a6c7d1eea706f3da5440ce221f254d8459b52a27b0318b0d2554f053c8879bc12529a0f413c896c7d254643fa1f150a6ff3cd0e7d0e543cde8f9fea74b8fd4541b6323c9f32501433d91f1936c95ee8aa1a24a797e984185fa0f6953f9bc1fa8c9c4b2869f21e52a06b929b438a5cf60c538cb5191ef257f892ce62a7d5fa4c26cc61faa706f36a4d2a036cb4f27ca4c27e2e25af910d4f92a7953c0e0a093d24eb030de930de2a62a274314d72f8c89587ccc10f49cb4fa7ec942666f81821a6b96cbde649a9d2ecb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block100 : Impossible (0x2004010809000080000000000000000000, 0x1029552410400000000000000000000) :=
  checkBlock 8 8 16 0x1968544b4cbf06597d123dc1b4d67ba6cbf9281bd12499e4bf8bb7432df21269b0cb81926953cabc475261394a9e4f91d4c509b8a68537b2c9b81824606811ee3caa48188196dee8508e9e606950c60a93584a9bc813ccf4204f28cc14ff81b2c8b1020b637bdd0a11d819fa794aa4dba10211f315490add086be416cde79428409a4f94ec1424d1e0e6a94649a112a9204449d41e5023788f49a15ba1bd3af7206256f740cde20a8f399024ac154e64acb68f3cccb4988a9265b44a55a6a703ca54a72fc464f27ea048cc441032f3590e8b79862a1c444d24ce32f71fe11d7b98d8abf08ca23473fc9a465ba9107e9ccfe9507e98cc2476061fa6ec45033fd4e3f9e53611d8c91d3ca3c810f29503793481a487e93cf27f0f747a74204d224b197b92a1bb590fd40cb6950ca813ca9da6b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block101 : Impossible (0x2004010809000000000000000000000000, 0x1029552410480000000000000000000) :=
  checkBlock 9 11 16 0x2240693ecb6669728640c8191e9d1fe2edd2fc0ff3e9d49d4b91ed31e612ad322d3a0aec65ba464fa4a8f25253a07d3490f3c98d8b430ff1c4950ba3ebbcc22926921e79628fe4eccc3c88ca3d3b034dad406b659f5121a56a0dd3087f9fcfab54d85f83f64b2d1e4dd4b9f5521841bda65f9d41d525699baa922497812f253ad05a6445ba07f8bafd5244bf52ab311d4a87ea564a8b821e1e11e7992a5410f959e50d4a9bda64b84ea6c6f07930a546987b9fcff22a854dc9408f4ec54894388a9852b176e89504092b4b428958ce8ba54c53791610d30a149289ca4a3f41cde9522e0a7910d0d68b1bc7b9e50a1ef411257b916793f5154aafd5e1394a9bc4583fcd6913e93a82a5c8183ca54a98b895125a5bf499bdcfe254a925e3e11f7ea542a64a99bdc977fb741362a455ba1317ed24379e5154aafd6611f699ba911e6116d34298a0d337606854087b2330f7289c847513036e88ea3d1f69a1552047b4d127d314dd9e9e454854c3c42a3da621446531495fe1e51e8103592e9aa96ebdc119819e44663a207196ea041d65a86be50a62c144744c63a8f32c4e6060af81a1f398e81ec8f2acf61b053c847e067ecf46121f1110343e3a7ea2a8910f8f9968a9fa47aa5ba20b273dc54c7c1fa6737c3c3de4a8784e49a73938553f4208fb398e8083398e9e50d375528f69a554e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block102 : Impossible (0x2006000809000400000000000000000000, 0x1039552410000000000000000000000) :=
  checkBlock 9 9 17 0x613aa7c8510b0112d7cc54fd07c9fd0a07f93be5394e8853c92a07ccb64e710958a9fc9786b7c92a3c81862b2f8ca0aef4ba9c2fcaf96a3225493a7c972bcbf12a4bc45fafb12f4e92d0d225cca036ce68e9bc6cfd389fd7e0d2970797e9fc061349acfe3c90a9f2bd4eb512a1195392a6b0a1cbdf20d6a78cc55de4f86d3e48a85b4f9de870f29511b3f66e0f957c04ef3c86122aef27d0ec511933818e6e9f3c92aa75089d0f2439fc3ca841de4f9a4d68c88510b374654b3ca9d6a0a74f9e44555e957d82b35d9b9378ca029f2bc23a7f5092a5a93e5395eeb82a2c11c23abc49d5e434af27dd66f5388a8790c72f53a0a6f27d2e08cc0e662554e809e5050fd80cbc23b3743a7a4e52a829fc9b8fd1179e88198d4f2d464f20c2794a881a9e0a9f5084ec5d191191229f8bc0cfd5fa4c1f31520719359260df2f5384b66e9f8283dabc454d6222794aa0a9f7d88c8ef4ea5c4665e3ca0aa75ab2c4a9961314ac9d2612b15010b2d7c8f33d35875cf531829264ac9d4e4640619b9f6665aa1cad4149526e12b154dc22a96cf52e63539275f3f83c825e329c9f24b358cea70d64a832e2af911649997199996a24e91062a763249df20f23318d2e4e410b2d93be67a6b09536a4d4e6f979113e445926a70c54596a8707b7d94e950475273d3c84a89318c8b53ce44ecc649be60b271421193c98c8b32e665a83c8414f3274898c8b53cbd3e0a68725c0889850b371c50e6b09e9be5a9302763246496d24f98ad1d2efb09cc748cc441ae327143ad57ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block103 : Impossible (0x2014000a09000400000000000000000000, 0x3039552410000000000000000000000) :=
  checkBlock 9 9 15 0xa145b1445a9c25e5b538f6659e41254e9bd1e1f68f1f6c53dafc488a725acb2151e29c29ebf254450f3c8379f42ba848f25c4e61e12f4122e2ac50811e4de4b51e1e41e53e8b0de9723c819da9e5e04b5f7479da3c1f65ec50879e49797a4d7e6308acdc1266f9ea9c8ab2d2e1967d09129996a724e1bd968f2230f1153e94e1f4a72e847cb51565cbcd6065c954e509b4f241c20f2d389f4fb444018df67f8aa5a8f1263ed1e9fa387d0f6fb4bc957e750a196a5e32c0e2c59b8629f5971509ecbe2b2d2220e3159799719a085313987814d167d0c545a8435a3e6e5f22a2332f96897c661a711374be2acb9984f9d4cb1035f8d64b5966d0f21acce12e5f3a926283154b5967d09c964d61153096d7e2fc4dd331894c6b08f2c953393ea764a8713d04797d8a8b04fb16729ea5a0f69f23d7efb05d27eae2167222dd606f27c8f2098b2f498216be53053aba3c2c33d9ccbe1aa793823cbf9da7c1d65fd1ebb3908b12624d7e47a7e4e6d09309336afc24f3926a9e7a0de5914137b2c25cca47922bf13ea71c4eb2d0719c81c65a49ce64e978da8392705727e5a7153896a06939944b89f93a069c9c57e9d92a3305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block104 : Impossible (0x2014000809000400000000000000000000, 0x3039752410000000000000000000000) :=
  checkBlock 9 8 14 0x8707521cf28b21e0a975afca10fa32a7480b150e9b0c543a5e8b814f0f9e9d5f60f2670f3172020a67f5092e874d823c9f3a8754b9ac0754b9be1e7921d973303d9e67a15e0fa61232c550a2c07fa3ce64a93afdd608f4bcccbf04ce7297c3cf24ba9c14f3d2b61e9c88cafc972862ac54d845d370f415966313e23c47b14de07d4ba1c232bf8bb1410f3d8782669743a74c53e887c154f39082a3cff4b94221c19cae18432a327d43a749f5fc953622e9b10f3aa5c504568af53c966e29c538a796cde2f0565c0c29c3ea865e29c9389f96a32a125e65c3cf207f379750d25a1e53f255f8a718a658a732e5a9704565e972ea8440cde3eafcea25a8aa2c196a79e89ec0ce543c49d039ecb542791258183aa762abf8b827b2d9c8e5978808e30f62a5c22b2d3ea7a18b1f18b0f0614b8f271404baa10e20e3393e92f8b83152f4187a4a47c4e8791b4e25d25c92a3e06bf32d0e1c4cb04f537286a73996a9c4065f1709cabd4e629271419c93e8f13d4fa9cde27c29e724f9b542eb025e4f3d5382fd3b2709b3d91e9f92c0e0a93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block105 : Impossible (0x2004000809000400000000000000000000, 0x13039552410000000000000000000000) :=
  checkBlock 9 8 17 0xeb4b13e103251c5012d4c543819d7e4a9ee512a429a7c14c13b4130afca12c8f7202c53c95287998405118796b3301fa7187985421258cd0d6af72662329ad0dee12d7d83ec5667494058abf3183c90f4b0928875a94e5b8cbdc0c67d33a361023e94405a96e87193ea1d3a62afe069b20620608781a6e32f75a9f6cb0e5a081d63b4b53a4a6584be9b33809190a0c6692809f4a7232282e543cfa53cbd2e3dc3c8711e50e43e5e7bce45384bc3e5e475ef19508c5021cb3193ea6a7125487a2a454e24aa033314923b39445013c903071428fa1acda51053819ee1844d4da711ad0a1b4793e98c1b686878cc957e930f61f526628ea4583149323224cf261a0cec75062ab67711979390619c952931d52a233250cea1092986729524a3eb2c283259d8ad254de5aa7dee52483bed2512d629ec46e763a87ba14c624a3ed8b3b1f6753da7c1152b9f6761847d1d4f683a4d7e02fcc34149899afe2206f33a5e9317e9d9c9642fe4a86871284cb988a1889e41c4c64c5113586113abf4447d92aa44ee8225f413892f0d6bf9282d4e32f65c650ed3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block106 : Impossible (0x2004000809000000000000000000000000, 0x1039552410400000000000000000000) :=
  checkBlock 9 9 17 0xfd978fd4aa32d307b56afc2d409340b4cfb429e54e449420a15a95b37438a13ecd30f2126a76992e5aa052a24c40ad4314f681c5d075fc742154e11b3c902a72856a142ad15a50ad50e0f24256b37099c5596fb4a88482856a84b15a649cdd7f1111b2056a14f1b3ad030b52754e3194339348a708b53ad4ad1162d52a6595a10d39a14404a295539bc236939d6a79ca04039a564ed340d4e933c81032f538815ac6c0f2853154e5696b038c856b145155926a744e95b2f053cd67a2d4ad314bf0ad30a2e6f1b0315173796a7a1164bab491254a19a84e944ad4084aa9d272784c1427465aa4af7d839bec9313634d421744dbed0303aa3cf393b4d4e853c845ab418a8b56a84212c547942d3438c51e6ad09ba6d8a5385b1165d49a8423d0e0799a53a8b2049101ce4f2d25b1924c9a50a14499167953b4e5e07b4d90350a1423cde1e5e61e41c6b6931cc0da6f9bb2c9b8180e32d92d1c9e8e28083c974814580ea419ea4a4d0e68f49c9da6047c0cda936281fcdef30fe04d97c9d1647b4d3aa71f60979bc9de60cb4b94c4dd966f06f93a9e06ad82843c940e28b21cc60938ba3c47a2cda21c43b4cfb5493ac5062bed1625de681ab57ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block107 : Impossible (0x2004000825000000000000000000000000, 0x1029158000000000000000000000000) :=
  checkBlock 9 7 17 0x33d1e990e5709031c2e53e53243d0325d9ea70814892eaf2a434c69c0caf4084ba65de20687c8df204ca3ccb2354a947e8a52a49d4b9ce9f021e67a9d025d988812a44b84d9b50234e1b3152815f0d52c55f20f986a042054ae73edc279052c55de1faa54f8e10e74f848a94b577a5e360e756b94a55d852be43e4b618c4d4d24cb9d0d0daf953a7da6870e133e4e0a591c5440c3c7c8ad72820e36a5778834fb8414b157782061eb529dca0f6ad4fb3d2e106e110241be423e1e21a9125c41a7dc279a94123191cdca4f89b25c45d06791ac1f5065ab950212ee52961acf57843d26a91f69f04ea9d5215299106464da48a953ef3054926a74f8273379ec3d0d52be5a72f13209ac660669a650277829e06cf10340a9425e3610ea769884a76069f2d91708ca9d3e7cb4c2369f2bd0627427da634d1e3ca943cb3d4f0309d7989d2b59f09368037a9e728170c0c1029952bbc127399bbe61e1dee721e23c436629ca0606cf5ac14054c660686a3da6273193ec0da8f8cc0cef0ef4ba1e7dab44c83f61a810ef41b95034bad416a97052cce33034081228337c6425d02b572abd9ef721211f05818a70fa8f2b61e1f30f10348a642130f48abdde0f28cabc126ad4769228a858c8af77849a15f30f2662456a829f610aaf77bdc2456a829057c8436668343cb58cc0d024bc1f30337a3c931333e53647abc2027d24e9a040c5d5e1039b994de9b23a23a968f4fa4c8778f47d37a3c9341c3c0e6995395efb2360fa134444c68b9f4b68f24e1ee75480eaa92da0c112549d50d2068141884a0df6af39d3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block108 : Impossible (0x200c000823000000000000000000000000, 0x102915c000000000000000000000000) :=
  checkBlock 8 8 16 0x2953663086a945894a9d4dbbc2650a4eacc97821aa5999bccf8184bc7f5e9e56697126136a74b8c612653a0446cfe53bfc26636832744cdfa8da5d6613c266364eacc0cafd8d8fd2953a4dc40a7453bf426502a55e8409d484af566979a825ca73c966bd2b42a4c60fea926e974084d94e44aa413d02978dc45ca274588a50b66f9b93b4ea6ddf0f14a09531a0d660b3294c739167198688c9398d9bccf81856cdca52cc15a9b274a59bc65df0508153897a9c7ea752e0c66f33ca2cbe1a14a6f0c71972bec21e8122a9d3f83f87d10940a36bd43562633f44349e42a06992067ea750e3a4990ff338febd0319bd0f30b94495ff0322a456222f6324444bce3192661a0fe5d232a521d3aef4d84654a8112a07d9793e1abd125278bd74a32e5105294cf37c0c13283979fa21efd3facd2eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block109 : Impossible (0x2204000823000000000000000000000000, 0x902915c000000000000000000000000) :=
  checkBlock 8 8 16 0x1bc1ad62ff14e40853a54997fa6cb305899d4e4da3c4d84acdc1cd2b1b2d91e27c23eae23b4f42a9c42636ad07547a94da1360f931a951f37879232942554e7306d5393919d7a8f037ce523a781b53e3991f579bc6cf3050899b9fe21c9f5687fa7d661058ccdc70a541acce1c2829bce68f022f05384cb372d91e9f0999ad1e26c6f20a679bc3cff5383fcce43a6c4a84099e1e22495265fea71c209b33af49599826d7a672761e8f58b742548958892a541e4b62749eef091c35decf4392b1ff2309b905424de955882c963473fd327347ad40e144aa4398b6a72d45490520aa52a4b67e96b1b434de0dea726c37ad51e02a51337152812d9d42960a43a753e20aa76788f0a72e94a254de0b6954093a47cde1e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block110 : Impossible (0xa004000823000000000000000000000000, 0x20902915c000000000000000000000000) :=
  checkBlock 9 7 15 0xf91fea937a548902962e795381632d7caa4ef37a6c83083528f953883548815984993737040a4d4e8f3c82566f52a3c4e842a3d4a56bbc14e8f274939caf4b382841a5a9b13a1e502931f277a3c11e4e965de22e8f3fd7a59c542327c98d1e4989d59a142f5fe4081bccb3705ec5d2640a7506a95899c3954e4e840a7566548990dea72cc0faf97297aa93c83ca6c3742f67b394c87fa6536b50dd0def94d4e53188a98c9b95a9c328a22b91b7085b18cea4c926a90c2085409bcbd8d8812f53a17b1b031ce656a197b117facd2a2b43784cbbd6a5995a3bd3b390de2b5f25a8b57789d59a160a287450c659cb51146c4789d5984e9ff495e89ba3c9d77859bfc20d7a8f7cc545a86323df213a83599de8502254e795e8fa4eaa5627f246111409e4f9728812547d1e57a3956a1c279548a52361f4831e65e16a810eaa54a8254ea53c6c20e0a4092a9d9aaf4a2be41c275222a7296362551ee52787906f4aa6c3e4bd3c92a2556a548729525e9e437a566e810de2556a4d94a8f10221305096955e9529d958376927c9e4379069505ed24f213c549bc7f4aa0b1b03f9d52a82a756697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block111 : Impossible (0x2004000823000000000000000000000000, 0x820902915c000000000000000000000000) :=
  checkBlock 9 7 17 0x47c55deb111e0b132a548f2f53610992cdd0d092c8e7abd09d8aac5de0f3451029d59ad422b372752a13b154f9621fa8112a58a7566dd0cf5394a465525e8529944392a9d4f83fa750d4bd663e4222953a4fe17a954799f2b09d5ea7c4e8dd5e833e46bd4f89d59cbe124342554a70cb44452add3a5fa9707e9d52a4e82ccc66f106992750e21a6f06f979fe59b754e1ba37cdc45e0a10688b75195eac421d3a13274c340c7479baf562b547891906bd1caa72a44a830a551e1850611f3704ca1e6e040a3e6eb586a55622d4e55695229f373fd4e6315215a4653986cde0a9f0bd4f891a556a0709bd3da4a12956ea0ab33f874aa4bd23c23d7a54a74728950e6bd3941be46a997a9c729fa4153a3942661a5ecbd4e05b96cbc7f0bd97c65524f03f9e41fe468cb9505a790d0a2c8e224913ab597acc2a5062a499728294b72340810a83729951221a41acc4150d41af446566813f88c97c5b25a9521c20d4a3f9352957b054ea7d2f1b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block112 : Impossible (0x20040008a1040000000000000000000000, 0x102915e000000000000000000000000) :=
  checkBlock 8 8 16 0x7372a64811062c4e7272467f84660a9d3fd4a1fe9d11d434de12a6d7fa64e7030a9a94c62944e94a4cbbd063fc5296c84c1416e66a18ff92c6606f705289d41a06f73f61a1743f61a81a052a09922623672472b1ef0372813b094392b330a604b40a3c4c84be1a4e96632a541a06f7778479df1148c424fa4792a44a041093ebde663bd064784accce612f3ec25e73707ea052a4388f2565621c95779ee81a7421d4a4e519819fa207197bc357a971623f422503095ea2e72886a5420b2b849fabd3952e17b23878246819388b9bce7530b191bfc9781a9c8b839a64a572a061373fc3c18d0a0fa91266127ec5c9982c6134193a2e91895414b192c0c2b63215b192648988b9502041c65ee093114aa04b12661aaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block113 : Impossible (0x20040808a1000000000000000000000000, 0x102915e040000000000000000000000) :=
  checkBlock 7 9 13 0x4ec24950214b6ad4097a132834ea7c84829dd2fd08174c244aa7d7a9582754b152b5de971171093faf5620eb0915a811329d4f84ca0c27d3aa52b52f27029d7a9d4bc3c3988b9cd2a0ef8aa0d4a56884bbc2550e3d9092466110e9941af53abb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block114 : Impossible (0x20040008a1000000000000000000000000, 0x10a915e040000000000000000000000) :=
  checkBlock 9 9 16 0x1155eac40a537ba5caaf1ca395d21bc04ccccca3acd57b0958aec23c4ca754a1024fccc1328f14a3be4a3aa7e669d2f49158c0c4881773558bbc814e886a3c81a666d244278915da654af71365794e45c3183fccdf21fdca2be2e9b0c6a740d0205da56569b03852b032f646a77f91714abb1d21d5caaf22e0e59398d5e81a040bd4ac0d175da75070f0ef5d85da6d238782252b2b0a547936ef7b853c342ae6d53891c354a8f81812b2b7bc344dc3c4084fa3e0717015b39409b50f43606a73c887cdc7b88ca7e069d15381c5c4e84fa3c8c9769d81a1e1b42555e5dc3e2e6103e4daaf4a86d11e86c0c74c3d4a6f0815e823d62854f81fd36b123c2465b5eaed3b0941c1408157a0e1e27295232b10a557976fd12f318444929557976f786886a7c4fabc45d334aaec266815791e5dc245794f0f7c86310f5289d58a0a45d1ebb29c9f5ebec245ee106af729f220c74a94f32eca74a87d21e7ea957a1d31510999af439506af4f8bd40c4157a7285ec248cbddde81ab4af3980aabd298f639a9c0f37c92a4395841b94fd4fabc17a531cd4e05b99cace53f43953e831cd5e029c3e5677ccd233cc3f53e4cdde8352cdd021cc37c0c0d6992aaf4811360ef99c56462650681a94bb47843a549f0e942b848ca46bd232709d279832a7c438f2bd272953a666a525afd25e295761fd3253b943ec993bd060ef528ad5ec6666f704c67b3391a0a091a967b337785297b337bc0e1a12556c140c3153de32a52061fb0d1ee82c0d4a811f61f7055d9c240839a04749ed4e950958ea0a818833ed4a9f01d4a25b1fcfd4191214c93a0c254f6438eb35103439064cc8d7640874a047b1cc43e0b035384da048703a50267299328352af53a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block115 : Impossible (0x2004000821410000000000000000000000, 0x10291de000000000000000000000000) :=
  checkBlock 9 8 21 0x16a7923c16a8f77b9c16b1147937222dd48ce73f839ce6790e6dd54c9c549110938ba3dba7ca321268f7daec5a854cd523738fb11ee701f4c73747ad44793a0639ba9c20d2331a3d6a20c20505a998cb505d32a7dce7f9383bd3a3f8e621c9347a0c48cfe24e7f3985f4eb9d770905b10eff5388308ba0d0e18e227fad44c8998c843cdc83889fedd14e0b6a72466a4c96a2a7257fb9d1e07d478829953e8312347891ba50908348e4e99047d26469ba9cc6b504d94f2321dfe5984a844933234dd4f4f14e4c8a4c8c5a9328393a3cc6dd04f04f259fe7320c5489941bbc5396a4c87d2d4999398d1e2126149ca91069d24aff4fb9cfe1cc18c4ac8dba418495d224f3584a54919fe99739fc1e427a0d0e8f5dc6c07b889fe912744187d31aa51e13647c8d4e06159820e8a6149a04246b520cc654a6e1e48349a3c0283312f8e982a4c818b9de73985062469b5aa742a51e1e526ff33826a83738f61ba7d08393ad441a644c8faa931a3c8da9c46cc6b313a11f152a5ba2568f3fcf2933f83d9269d020e12638d9fe499fc22238a0cf620c7949a3d770f098bfd1e11e5396d0f82814d3e08f2764aef030c953a9f8296c91040a3e6f0f418810a71e50eff02a66e5b32a7c1531d4d525504fa1233fcb687c75335383feba911fe734ca3dba16c08731a46467f93d1d298a324b049a386b43c8c98a0443bfcb6083a0ba50146443bfce68f021ce7472051e7fa9d6b030e621a63479760995993c4365e92bec21e654c849c151153849cbd337dc64f2102932440e65f5993647a1e99073498731fea621e7fcad3325a9dba127849d249d32632128cc0c11e9598e860872da3e069b08f31a067fa9d6af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block116 : Impossible (0x2004100821400000000000000000000000, 0x10291de010000000000000000000000) :=
  checkBlock 9 8 16 0x7f08923d26a9294a71034f94a21a5145c27c8f36c0cf343d4f0513a0a9274b7034f881a7c27ceaa923c810a981a365da761211e4fc9422e9d4fc0c2253e0fe9f2ed3b09828810814d97623d26a91265da942ed6610325818309529326c8f8ba761e83049acd0246d4a27c7b10e6910f4d966814e90303cacd030f027e37235989f5493610e499025926ca94ec94c21fc10e958d91b3f50f40acc465264faa448c87acc9fa0843e46bb2a4204be9327e561529f23e069d84846e1e47a94fa48c87c0c4665ef3082d165e87a4d4e9712e48d4e598b309d3fa7e4e1527f5d8a723a972cc23d095496609d3fa0cb34fc9c2a4fe167257faedfa1094baa44081466a735393a52a3c5287f135a99cd4eff12392841cd6121fc9d4ba7e361f5090753ea9441841aee129d04798e46a70814e9feb3097409fe47cac20d1e59c5e1ee714e20c874e8b30fd086bf4f725a5e562751b20c97599fc276067b873438a731a3e8e4344788f3fa069b04a9948f224fe970971fe360673ec251ea708f3394987a3681a76460874aacc3fa9c7b844c6539818224c72b87a6dfe13738a3c0f70f3fd361b45927221e83283032b8f67147a743dd1e4b843bfd0f1ed3679a9d4ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block117 : Impossible (0x200c000821400000000000000000000000, 0x11291de010000000000000000000000) :=
  checkBlock 9 8 19 0x495feb300daffb2a064b2b3bc07992a05269715a59843acd32206a526447a4d4e1842cd270f126a7059a4e1e994bc140ff538e8ff206ad2a49d07b4e9feb323e4a21ea907faed0e4b91ea50794a8814baccfa0f639a3c43e3aa52a4b3081a74a947a1e3fc9532d304ba05521264b92d5a24c2050e9707b69a7566081b741ed4a3c976d325c9a8f039b74d343acc69a244796610e3d9268f2cda69d4c811f374aea7052064bd0f49a5c1ff2b498470632ec73478ff37a9859ccc43dfea2cac9625e8926c8f0899a87340d027b21c43d0247a4dcadd539430e73310d31cbdf628669cdd2f09d4794e4dc540f6a5204d34783966e8f26ca792c0c9987b81966975ac645483fbfd1b599764794e1df371129929c2cd270f4b8a704498d5253a3c43d26977d84c98c99a5c99a9c2192eb311e99a6d6a0be1e5522335356a4c3fa5c8c832cf53218c4cd2687bec9954893a656a8f12f4b87fa1d32b369c4440d6a1deb540d365d93553897112dd4450512b4b9baa7097b4e6ab30ad95869cd42569756a4cfe77cdce6256d31a6b32a49b0b59ba5c1fd5a0fed343d664d81ccf6dd53824e6ea72cd2e4d04cb4d0f599362064f1cc7f5398c13395c3d2e12e895a9a6fd4080ca9940b741126336a1e2248143d26d325c40d2e0db03266936ea9c49cc669848b4c4dd330325d02b54781fce6818811fd2643a5c4d84bacd0340ad53b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block118 : Impossible (0x2404000821400000000000000000000000, 0x91291de010000000000000000000000) :=
  checkBlock 9 8 17 0x1b54a95a751e5981ecda9d4fa64fb039a2420d4a9d47ad41235d9b4275a6b547827d3a4a91f2511e8148cfe09f2653b25224a79aa1a0d34ea473945ca5024a595aa3e7299808a7ce434cbb4780f2b59cd1c73a04ff25025a6492a9d3b35436331b05a9a6812751225e810614196a0d27b4ba75321314d5129d8084ea64a702cd2e69a650226434c974cd14954ecad37059a764a23e46ef46e7222f377cc3c2744ea663223c4de729d13f1703ca54892951e3753ea72d8a5040c64a69d112274bb8c9f31708f3c892c64f969a6409922632dd47847b74a50896e96d3ea736809d29e82819c9f3378784e50eef29c8782cc967213b3713b258ca3d6b0304f94e519a81ed4e13e833f99429c9f26a3e461a67349898cd42ecca29cbb47c8c47a4d320b325d2ab52b49b1ba0fe616992e9300a27fa9b74e65a91e4963616a8f8191b87a9d0225cd3176ef04bc6d0334d6a8f0875d9260fed311b34e8a97599361324ba056a4904bd155a4793e5f08b92d0224c839b8abcd63623d1b69c3d121273f84f84f9b64e24e1e375991e8309f8d9662ce1ee7079b9e6a1070f1fd6677a062ccf340d4e970973d90e21e7b40e4639c49dceb329d02b507dcde8a515de2467b87aed3b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block119 : Impossible (0x80002004000821400000000000000000000000, 0x4091291de010000000000000000000000) :=
  checkBlock 8 7 15 0x13a8f054b74c6a711e16b097d872d15ba08741c64106b34383698c874dd4edd8d9cc77824df30d23e466ea32374b327cef0a0c8d192ce9277a748f84809f7dcccb54ec2424711a2b964e112b30b57784c96aef41a948886584932266329f8d827487230be1e566548b34ea4e1e971333e8c21ed5a2543ea5d665488da2a6112a48953094f87facc9712b3285b47a7c5992e7d06327d1e4192ea94485061b330e193bed190a5478f65993e43a640a24f47ad53a2125f0dd54a3c9d10f7f91e0e67d5687d945479ad5263073479092f90f2b04ecccc284a7d26d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block120 : Impossible (0x4000002004000821400000000000000000000000, 0x800004091291de010000000000000000000000) :=
  checkBlock 9 8 16 0x13d6a3cc6339d4e0895aa7497599fc5482450651080995a649d036e92ea94c86ec9c39a5d1b40d4e4351b206dd1124c8d340a07095aa3c1329d7380c24ca0c7f28a7422606152832d8e73f9952e048a651e54c0c976ea7c08322666612068da653e25c28c54e503fa7ca31b7387f1114c94a8f091c6dce975abbc21e934b820d2e49aed4a106bb2241de7f4ca3c8791e935491b22a8db9cfb53852a5c34e1a9f29c4c836aa54e8f0a7478e77782952e69aa53e13e973ee1a651a6176a94794a7db08195323eaa4102e74b88f1f6e522ad35496a4fd140e74caa51e24aef4b82a5a6739853f1b09f9981f52733699f65ac348609f7d9cf1510d4f96ad37985994e11b26a9d52811cc24d321031b5396a8f11224c23e2a81a373154b8429e1e266364fc45ba7913a07f27cf2ef8d97614a3cbbe0627c2762a970febb13e295df1b7384bbbc29e068f04bccd02e720614a9740dde3fa6d6a14e2ed1e59c6ca784ca3d3f036e81f5664e9fc328499f54a0dadd5aa3c21289264ca9f69a1c8d841c24446128da9dba42484c9c972460835998dbb1b5a9ce07d8da12424f61f50eb3275a61f2a5424991f642439c6dce0973ac2424ce6791ac656ea9c1e4fe11b889e5ba24e7f25c1fe671127612b54781556b3904ba056b111659c89384cad173e44248498cf91771741852ce60610252a3da61baa7275273708f29cc620d2e8b8a72cca55dc6e1e2cc5988dacc47aed061f52f0f1318da2a102b384b9c2644cc3d153f879acc8710f33a6d1216647a0418e1f1184ad5de24e276368ab9c29d1f030613ecca26b094ea5c194fe4793a1f70d275264cb4d3e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block121 : Impossible (0x2004000821400000000000000000000000, 0x40800004091291de010000000000000000000000) :=
  checkBlock 8 9 16 0x1443f50fa0887a94fa27df6970732049da081ccc34170b4c12e6156a2a5d87f12e7d45d66dd059a0515274feb508f3a873246a709f699f70d7085a9bb1b1df0f888a098453aec5a84fc6d0f91c4692790d32750fa084fb9e2e21ee725d4e10f2321e69bfc0e6b32c8e2815a82cc9f45cc331454fb0733c92ea770887acc9f0dd43ccea721efb24e3be1e8dad6228907f6e89f1fda68187f8784d9fd6a04dad61e7f88a64053a3cf61fd3f2343d2e0653fc6d0f040c9666918738da5c1ee1e246a73faedce097569fc3fa7c8f69824d02671669712743c46e1e69acc932b4c60cb235d9fc98a2a1fc7325cea8f09723cea9f6e8870b34e87f25d150f69d47a1f231de3f8224c67f5383d8e73f9de9d4b91e8104891e7f8a90f3bd13115ac240ff8a9e61e0ef8a91e81c8c91c3d2e10eff1fc8f12e424618aa7da6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block122 : Impossible (0x2004000821050000000000000000000000, 0x10291de400000000000000000000000) :=
  checkBlock 9 10 14 0x81c348187bd461b1921a40c7bc36321647d084a0cbb0323220dee818fb0d48abc9d15e15e738da1e0fb37464464c6f78681f5226f0d68f089379cc3588498c6b47912af81a9c2761e7f8e63f9370c70f0e643cc7093dd4e10939c9c2127499cc70f0749f4c6f7478264e66f10f4c8479f5d210f2ecf493a1f2d8498d5e11e0e937a3ca78d9cc424c6275367494f0f043e363997424f3d84a04c613798c6c40c3d0937abe2e07ba2a93a4657d24b33124615f4149dee8dba61a11eaf21e7f95e891fe0de614786f1cd5e990fa0b72325a1f64a7b9bc81479361058d88f9698c2469a82c955f090a7434de7f8a6c541569b252830d414829414150e9d4790d1f55ee981a544349d8d8529f491a761e2940c633a0e324cc349d7b81be12950929be127d03cd36630d276062548693a21c6330bdd0943c87887999ee7982c92a652330d10e9d41c54464ca7fa1a1093e932634783291e23c8cc34b66343c0d3620c84a32117418ff3d8d8954097423c81848f27d091296624c854e6ef746e330d11999bcd5eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block123 : Impossible (0x2004004821010000000000000000000000, 0x10291de440000000000000000000000) :=
  checkBlock 9 8 14 0x4d92787d25191ee8789d5d870c54f72ed121cd3211b43d1e23d764c9640ce8f2761e8db862e9513a9f0a74a89294e65266321442554e3e98c998784ca5429c9932c65ee0e7999fcbb0635384098d36275270f13a0fe998cbde5649c1069598a031b2361f51e4086f07d2d9357387d37a3c47aed060ce9d49c3e2ea924e5d87f2ed3a7f8124de7309512a83319fe379fe3649ca90fa9d14e29d2a3fd264e9fc0fa9d2f8febb87824c9da4c94a721e99132569e454824d3a5f4ca0c13a6192891538610ea732a49d4cc65eeb308954891152a721ce629c9b4082463298a9cb38d83d8a92668137854b8445c9e815397737878e11024a9bc8721e48acc19ce187833a04b348a9dfe14e48c6445c419bce1988e14ca541cd323e829cca5b1f4c626b3306787a6b0125ae122e8792d709f420e629537aa51e4641ad1e4ed244e8319949d3aa644ccca14e654783a9e4917f9254e96d3f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block124 : Impossible (0x2004080821010000000000000000000000, 0x102d1de440000000000000000000000) :=
  checkBlock 8 8 15 0x4793aef10e274495022a5354ea7ddf0908486348a551e082a74814f91f093fc9c599fe13a83778378fea909599bbcb312577a7612bb111424fa4e89da1481082a04dead2753e093a549d9aa3e2e1069d0834a8ff568834ea7c295c214a48994de10695264febb77c6c20d265384298c265fe9309e9f52d2750625a8f2752653c5cbb4a92b0196127d9a98d1707f895cb51e5b91a9cbb10931837a542d9f49d2962e0a58bc6d76830ff9684299c7f0be834ea4d5204a8cb3d1529d8da0c1bd0a2a429b334d61288c6cfa0a5419f4994ea3dde03ea04ce9d15a07d5d97d3a7f8de9329d670f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block125 : Impossible (0x2024000821010000000000000000000000, 0x10ad1de440000000000000000000000) :=
  checkBlock 6 8 13 0x9d040abc23aa9378a940a3e8623d270f0ff8c91d04cd0b31a8c6527115a0a54991478c8999f49588aa5ef0d086a7e6e4789f5784abfc8f4cd7611e4f8254e66f27d5f378489992d4995f373fe1ef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block126 : Impossible (0x2404000821010000000000000000000000, 0x210ad1de440000000000000000000000) :=
  checkBlock 8 7 16 0x22e435ee96a1211e9f236a511b96a3a958196c15ef99ba3659859ba63b0f05b4a8b35d84050942d14266330d8d8206330d7b89b07ca3d3e3e4815283e51e414351d4a96e060f996c0cbb11e040cb6f920a3caf4a9662bd02858793470886c0c7f5151b8ca1e0e7037c81365b1fd2a599cc8184ab421ef92049a0264bef78c9f34586840d4f0d43d4a10d7ba071921ef9569e40ff0d4c88492c84abc7f4f90f096c3e2ef94347b847be4e9878fe6f04fa149a99117409268789a9cc2ed2643df29aa068f96c252a13f0301d30f9ba1b033dcce6f528ef08130c0c7f45c13e8130849c3e2ee90fe1956638849c5cef27c499852a087c5cbe4d40c241fd3e0732ee8a5f59a653a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block127 : Impossible (0x2004000821010000000000000000000000, 0x4210ad1de440000000000000000000000) :=
  checkBlock 9 8 17 0x7b86f5da640f99bcb50d2d8a90e130c3509578fe9f166730de08ea2e51999bd5207092cc25b4fa3c1029f81a360b24099c2ea44dea501328f43bbca92cdee3f843ccc1c24b30a7c9101df2543a2e70a7ca92d9228f818610be9321d769d10214e650a949a3e7a166a724c8f96826dde5d5283e62252aa4206e1549f2ff06f54a3cfa18c318a71fd36812cd5a2a411730aed5e950295526f8b80fa3f549be061154acf4444b2549f5de2064f5de6f5d87d22a12a6f29553170a51d295378fb0310931bbd5e2127d1224cacc0c66f578af10a1f4e15d9bd5259c5c4a88ccd5765484289aaed2a54c25019ebbe3665031abcc22a54a206af2a4a51520c66557a6c933ea04126953e4812962e0f942a54a9295de8181175d9bd52850637c8f90bb4994b318b8528df3781a565a0bb1d2a554837926612652b1704ccc52b038e8424af328fe25f377c98c3785284b50a5b5498e360ca631d2a94092717037cddf2748e940c0c19cde12b1b2a49624b151e4a98888bbe49908abe4a295204a99ebbcfa8f1090ef84a3d2a2ed661363a5522c902670a93087d5d8feb349a75070f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block128 : Impossible (0x2004010821000400000000000000000000, 0x10291de410000000000000000000000) :=
  checkBlock 9 9 16 0xe90409b62f0515a2b431a54c20f2ff379f6d31fa27d520faa97787d1524fcb5f249441bf5022641526f21a0610e7d41bbce58da5c3789eaa4994a8ad1197293d7e9053f6066f2650225c4162e6f26636af0214def9879224c841c0caf037cb5f281b4cda1d2973e8a0a540df038790369ba5fa8f0549b52a74874cadfe2669f4b8254c237882c3df28f12a49c2547993a7df63e8de7fc35a69304cb4c43a6e0620a74a5d020e98b9f7194f84fa5c49b4c2651e4fcbc08334d1e4352e7d32ba5529d049cdcff4a87fcb47fab5f223dca20448dd2ff08f4a90d4f896be49d15a9587c160601fa8137c0e6f0f1e6fb57879a5487be4e50534080eb23409234acdcdf034b848c350f10f33a3c3a61a0d68f43e067ea04878de1d25b244fd47a544ce320f3438c7378192d7c8214e28725497a4ee909393a2a7e9e61a9f69a9c3684b95e8326e36106af8680d346493038da1a6f3fd0e26e8dc5c20d322761eef3e60a06f41ccc86be44e91b4daa5d2bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block129 : Impossible (0x2004010821000080000000000000000000, 0x10291de410400000000000000000000) :=
  checkBlock 8 8 14 0x4a9ba65274374a995a1afd0ad2a5f62a4ad73b94152e57d854a05ba3947eb748339d2a74a0b271254cdce82c6c042a3d4e5b8283f502a73fc4e89d5493d2546f12aff5396dbb030893a8fd24d3a7483f4eb1b4341326b99a75662cc93081a149330a755a97044b74f23ec1126199a4a7da555a2b42b4c29508d9bc994aa248184a9844aa650212afd455034b5fe7506d4ca7566152dd255110fd439d21fd6649a041bcf206f8e96d0a26e5b49dba8f040cddd2978454939dba4f94a95b0d12a0e27f259661fd029d53b4c3a50a0fd3a994814b80ca6f3ac5c20c6f4483a9bd33038290d054bf50286b95f6af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block130 : Impossible (0x2004010821000000000000000000000000, 0x10291de410480000000000000000000) :=
  checkBlock 9 9 17 0x6e9f5171762065da6dba738e540c1d4e6952752ead012d7e9bcfa890918da1aad4b881c144be36dd39c19cb21f23e64a651ccde3eb4d2ab306eacce55d89507ea0431a3c9edd2ec40bfe06035a3e06812064bc91c0c7f7483fc55f2950811cd2a206816eacda6a706f59886b944d873cad2a39dd2a90dd7e93a72accfe0fd1faa93ca3c255ce7d83e93a975995a7f9383a5020dd7f91f2b45d2a7299c7c881224f91ba7f4a92ead12b1068fac9174e83cc94fb3f83f4f24188f3fa549d7492ea987872aa43955a4ea2a8707954966e941576020a7f1bcc32b4aab41d2637c87ea3c3e51f0f4aa9c4e8fb1bca74cc276570f4a886a9c47a5411f0d4a9e5d2a969a4c2068f8284bcbc1bd2e653740739fcd33ec6d03394759e9e46e83761e699e52621ed306b24e933c9fd1e95548415f25dc8c9345c25e664882049edd25d1e7f89525a415bb37274ff87c0c24f458790f0dd87a55524b412737969f4957c91d0df0f24606d30fe0794be4e732edf60e6bb43dce12681cf52ee553877a0c82aec4b4de6ea5c1f52e73b94096c6cfa4ecf52e06d4a9d49d6e85da1e0b0306e93b452783743ac0cbba7c6cde40c44a1dfed3598408c70f06387896c3e0705047cbcca05d3a9ad2ee51ca0819d6362071d87c14de07f8dc150f3ca555e99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block131 : Impossible (0x2004000821000400000000000000000000, 0x10391de410000000000000000000000) :=
  checkBlock 9 8 18 0x20672612ec2ed36a914d53c0c538a089d204a78cbde0677ad4fb11125a9f9785065b2f86a060993593a8f11d4096b0d0991f66e04ea666b194c43084ea64b58ca2b3747c0deed310e21e1a47841a3d5e0ef4b9f70d5d820e660fa8347abcbb728e9057a9c45cde8f36c1496840a7c8f828611f44faa52e09ea04f26d15e9753cdcff81812a7b32a5c45cde1e4970829be568ba0606a724c22e3ea0c974167a1174195781845e0b035388bc15273d12f4c83aa0c974a91782cb66e8f01769996a22794bd2a74bfe1e04b5330f21d4e498204b648891538da654fcdc3784164a6d81a668a83da5cfa0c725036a64d625d15184994acde5a13243820e4b3736a0b2d13735c3d2610b3720a4146781a66499b419cc6499f431816c65369354a9ac979ba0b2d53a3c18435cbe5a3e897cb53e43c25afb879232f49976ff25e25f3343a0a0d60da6143cbc9525d055397613e878ac35a6f90a73edf2232ef4353a1f69f7e83f4f70d5783a6329741420b1937a9c2bd0629e0a027d4f0536c64b59ba041ed5f0d0b511943a5dde1d2834fa76061529d099cbe1a9329e22b0d2748197a9c0f311465021bd264e84b66f0d7d827a1c3c84a922798698c9353a7da6f30e90e9959df2309d33a0c72a9c12a82a3e2e9387899bbca91f620b0f779529d1ca4953e878265119e9d5df1b4b887bfc3a5064aaa4e512e46d2a82bbd7606f49a3c8115a3a497378ff4993a10e9d24411e5b8da14935380b6a74392737053a1cc29d95a7c2652a4ac23e567d74aa5a6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block132 : Impossible (0x2004000821000000000000000000000000, 0x10391de410400000000000000000000) :=
  checkBlock 9 9 17 0xa714e5a9fc275525a966970c625cfb2d502af027a9c1058cb754e4b95337434de20a59c65de21b052d55f0312b4b92712797aa496be5035396ad322206e98d32d340d05539153f5038687da0a4d2b412a5b20ceaaf1f63a552539220a2c151126caca984b4c57822edd3693d4e035b74da4f053c14f248cdceb0308eb4d114a893c45bafd4084cb75050374b681269fb033ec7e893c16127d8b34ca5c7d87ea1ce953952d34e829cf221aad4abec0b34a9fe1a12a8184a5c1257d9378293441b9502af01b506af2b502079329b54e037a54b6a7479ff0321a7483fbfd0d5991e10e49cdc0d30521cb68f10596c354e0feff434174fe2468acf4c62466d027cf6463796c934790222b2f2061aa74ab4df29f10f25d4e3941ff1187a12938ff5d9a6955687f8ff88a544663ae9549114141070584a741d28297e1e37a5cff074a763a82aed6610ae5042a5502ad2a43a553271d2212874155a266194c654cd54f1b0748fd59d150220aad11b82c24a93ed3a97084a549d56844a544153b39056c25020749b637051d4b649a1440aa54e09d82ab4102854392a82a9e5610a3f52e7512aff29c3a4c29d59b4d3e25c5aa02e527c1de9d4b86f699cab31de444237113e9bb0f5493e5990f21eb327da621f01729e40e6a77292e14ee53bc9727e3659846d332cd4ee55d81f5027facda6871765396a11e7f9de419fe1e22493a1f2b698bb2d43bcff0f49c29e361f4374e6a727cb53f877c6d76e58888106f39c5c2d4fe5dbbe129509f9388f09740ace1e167270debb8b82053b0f77c1532e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block133 : Impossible (0x2004000885000020000000000000000000, 0x1029178000000000000000000000000) :=
  checkBlock 8 9 16 0x8c88ad251957c3cfd1278788793e32eb017e535291958ccd2e578fb0bf9bccc837b89cc142c5199993249d6e41afdd67ec34294ae13e32295427d820d5e8108153a94f224eeb4260a23c41adce15f80e12e9e48799a947dbf505029673371072782bacbf86a2c1427d974bf1425fc9d1610a8320aa12c55e08386bec3ed4abf11ea17ba7c3ed5e9394221c5888797c647fbee6627a5fc9c414e6af06acbdf7338484bac4a70dab703cabd0a20d6e0799e9747d58897abd5a810634bbfc08b41a9d025ba761e04f2be6f450b141856c65394093b0f21a2055a14f2745c834ec145696ea109922c4ec3e3293afdd6f90409bd625384fbdc872dc2bc7e5b899162f91e51940c3d060ad70902039a46925958d0422d06a74b823d5a6926542e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block134 : Impossible (0x2004000885000000000000000000000000, 0x1029178000020000000000000000000) :=
  checkBlock 9 10 16 0xe104fac62a266972320a3338894a9f7bc3413f338a818d2ea72dcaf2849d87be43e53e2845084ead4e6a70b5588b582896ad41228158c644887cc7d3a86c154e0b540ac56e3e42953a08148a94cf194744e9324fc7d7e83818b51f65aa7ca728408cc14b13550291286067c820632b141443562fb2d53e8357bcc4182055ef9434f24cd7e27497a66f98482fe670d7e91923281041a9cb7978f25fbe61e45450a1c2d65e82c9c464529e62a8483bdcf153f50e0f2a14164ea72dc426325a84654b0d3ca0aaf7981aaa596a5c87a1ab5011ee1a5a050d5383ce968122e4ce322734b87b555e7911e204465069d14f9ca330d529421e6a50d541a450f57840a7c2132d4e49a77a7440c356a43c1b54a8306d3cad44654a14b2745d225aa3c2d4ba5b9022454a9d2724c48fc654a2056b0d53c144051e1194e50247c1423c81a9a1a995a9aa20c93a3c811397ca0a6a882c9d1e7ea756ebf81a2c2d51e10e8f1e446666e708f3685bc1502b5538f911716b03408d550abc8703c9bd1e4384ec148bb9d02a7127819de1ca730a758c0d6a11f035097eb73d93743421ef99e8ef4390d246ef1274ebe60a6d08c92522438276630f09158c647cc14ce3e486c0c91bbce6810b52789911986a94b1819f2bf058b942130581b552250abd060a5509e472b9cb51e6205ce5aa1e871f249c6ac5d0623c40a6b2781829632285f33779c1421f03434f93c86aa44a597841c5cf922f0382abc2067123d3a40d4a25e9912214e5d4ec156ab704b4188f436060809964f035b823d6a7ec0d0d4e84793af950afd16eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block135 : Impossible (0x2014000805800000000000000000000000, 0x10291f8000000000000000000000000) :=
  checkBlock 8 9 15 0x13706ac651684c0cd30991d51608b032a2d02d354a7cb704091f1757ac62a15e69c545797669c8d1784d1421afb4f804ece60a8b93a7cd584841a32a52331722c2a4ad4793a2756e6ac26066d049a05161f681589422a4da0fb40ac4a503ca2d42d50fb529b67a03ee2a634d88149ac4a92062dd26459a61aa9322cbe08733a94b7032c554a81032a054a58a3c52b55073d3e93946412eff49a94b15681acfa40897c5c5da65065720a930bb8ba1c498fb1268b5d942d522e819034989310549a064c9344ca3d16b74ec3c09bd15064dc655249c4784ea1e8240e327d1528c927869034ea654a13611954a0c54c251e7d0a908354a3cfa0c254d161a9958843a9418502819329b04e64e9981a2d6eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block136 : Impossible (0x2204000805800000000000000000000000, 0x110291f8000000000000000000000000) :=
  checkBlock 8 8 16 0x11d11e205365d9269926e1030f4cc648e8d354832aa536498811198b8910cf192a4de9d1197592219d529926613e2e9b2bc1bd3a9352826d023a96c2d63a8294a1d49e830834c8214c73b5ab4d3ef3034ad4a54f93209d84c1481499d6106a542442a7c990989952212299123198ba053645c0d2b54662e3ac7426d024de3284c140deb521afd9b88dcb535808869028d9349bbf53610d2689bbf6624de026541875034cc50680994065a6cdd05939bd1e9945adc4893d4355223291081294b69f79837a128f0f215e7d8ca0526021b3132a0c8f1f66684aa4a69e621e5d8b933575158ca0536b120a42484a447d578416129b5b849e673907d35c654a10f579e5051264dc650241441522931fa4049149a8446d1943d17a191eaf1174252223cfd4eadd16d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block137 : Impossible (0x2004000805800000000000000000000000, 0x2110291f8000000000000000000000000) :=
  checkBlock 9 8 18 0x8d8b17ba6cf325c9988dccc990ad8dc25e6d31019984ce36875d8994cda606341bac2329b2748775a949f03a9f49d4c86343820e5f334253ed379820dd6a573823e327d12310932a0cfa9b58aa40c319215363ed268a826c93989e424d0b1957813a8da0d4abb26d524f899bf51b01331b4fa0d3610f4e9c526b71458790f47856a1c9f8db844187ea654257820d329d5db551717049917114c826502f3356720fd93a4cf33acd309369bfcf71fa0814fb4c9399849abe2e5a916ad1265d916699331d6b13855a8f04b924b74084ba943564e8bbf422e2f1b3ac20562f72986accc2c637232471124ce14781be32af2949d07952962a92dc9f1c28b2ca6c093579ecd3408934f8b73851645475adc49ac47eb54e14791724eeb25d153dc1d6997987fa0562a927c6a96e8b4d9341a68127cde13e7b4c8d545824d4b1512ed33ddf63f41029f69927331271722d5a5fa4816ab1919e6eb0b7758444c679986660f35bbad328ba6c931e6d302056af3699ee4da7c08f4d9a73199823a9975a6de6119408f33310e9958aa41faaf6aa2e6e04f75ad41ee75d75328ba9422e9b308de5aac4b7088cccde23aeb4c879c6cf70634cbad62a90978815a94b3b699ee5ba7c27dc21024cc6d155ba2d070d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block138 : Impossible (0x2004000805010020000000000000000000, 0x10291f8800000000000000000000000) :=
  checkBlock 8 8 17 0x23c82bad0f2bc9729414b0f266759ce6e22eaf266eb869e440c14d819e6930f4166223a6121e3ccc2eb14e097cce82972be2a245337b841985d70d21e122b743e2e8a848add0f53c0e32232af2324354e7da5c2b63303018cf33d2e8fa56c3c10d30a0e322b51982badf281089264ca8d80ff3394e5d7cc551d404f21cc3854e79224f94b83fe1e79044abd0f96844abe1ae17d88f0b2790f31d05d2930d4cc44894056ae5040de64d40845cc28157844abc4256e918284c9f27305b5babdf62bc8f2123cc0a34d86c6d034156e73020cc33b7b820c8f5bc345d39a656a9f21a0814fc0e767588bbad037c88ecc48ebdc893e414e21e366340e467ba0e1e2066f20c8c8869866e41a048910f3786f0ca43c9a6340a9d094b845d5e5b03e9bc9f264e621af35792f3311144c3df6a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block139 : Impossible (0x2004000805010000000000000000000000, 0x10291f8800020000000000000000000) :=
  checkBlock 9 8 16 0xf73965e16f373561ea71124b897549f24cd1539502af0f908cc45ee72c36661ef0d3956a9f13208139ad53e13efb11940ad55e46c5490577c0c8191b1df0340adc14e4cc64b58d807530c64b67304b64e9b9cd6eb5296069f0e72d43c91540e328148886881c35022051b2d92d73a0a6121afb23284ad53eaf41bcc4b6021ce5ad2424506399e4134e6418838b83da3e071903ca0d1ef94087d23a21c269be327385b1198bb9c6f47a0d520de8103ea0522b5020a613da9d027290f0618c8ca7d1193eb9ca75485ac6421ab531bbce5489128357823dcee510207d48a056a7b5bbac25e1e0e5339bd0f8186720623dd6878ce79081c661a879ca21b19415f29740833c7407187a3cb64bd2f23039e9a513cc9a7320640d2e75c355220c0fa9141a056e4143ea3c4662b0d044c34b2e50f207995c54e57d82e90d40d2f190633ccba4661a4641762b0d415f27953840d07193ea043e5ca8493d8787cc362a25a86a0c2aa0423b0f3e49a790f37d9ce45e1e8553aa55e02fbed0a6f089488464a986840a0df31599a5c3ed021c2971f2fb86873205ca84abc0854796d06489094bc0d3e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block140 : Impossible (0x200c000805000000000000000000000000, 0x10291f8810000000000000000000000) :=
  checkBlock 7 7 14 0x9754a1a4ce073712ea7152bb0379326340838aa576222a94fb4c2669f8e8b54ec15f199987f8f6815384566e9f5ac0c1030f3fd321e443d06995a95a5788ead5194fb9536046cc69987bbc07d4ca0e327db9576e1020b397da9caf15f034087d0284f73191a9dde5d808753c3dd64ba0c8184e4df0d7d9429b13942506106997daed52d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block141 : Impossible (0x2404000805000080000000000000000000, 0x90291f8810000000000000000000000) :=
  checkBlock 8 8 16 0x56942732bcda5a96e16a48bcc9316a0a09366f2b799f28b25d3a0937c9cd1f2722e212a114f0d2d5175b80da834594f5d06341c25390b75a840ad4518cc35e71b01a6368b528275e70923a2b3378c88ca95c25391902cc654a9d23df22dcad84a2eae21253a6c52a4c1d55a0d28f5290d274ba8b0274b234d3c7c92634a9d1752912830399bc939b86552853be51ea1368458a793ce51942439a84093939be72e10713bd164d88f50add2206f4e90247a2c0594e9749a4784cc351b23d36b70274f74f8d84ca2c835b902272992063227449d166f2364eade12f35ac0c2654e319394654a13a20413d3a8b53d4e562326d2d4a79394d6324d6131b08153845a9d4a5aa76060a748a94b514e126a747e07192261a2728ca9446636a713993cadce080cd64e9d09393a95f2d3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block142 : Impossible (0x2404000805000000000000000000000000, 0x90291f8810080000000000000000000) :=
  checkBlock 9 8 17 0x15b0f46c80840a644cb85018792d75a320ba8324c16e8396b56128b03554e57bccb709ca9caf2dde66ac64e18d84ccc40de47a9d325296f397584dd4a15e835b8a72bdaa14e2d56e2dd32f3132d58cc6c2dd1e26f190a75296f3957bace145c3448919050994f24e8434f28324e32a752820e12af6a81d662890619b8419854e5ac64285260834dc6cd557846e6e41cf52d0a1759d4274ded547c256e2648693ab7091539314db84355d64984dadd322dd6a354b705bd754a489d69916eb54182966b5d16ae10d3528b77596a6153c6419d4e5782b433c3c9749a9cb5708992d420d4e5ac3caf5b9ab394081231f538a7272434a78ca0d5ea521e0499033736ce55e50b549c875c65391124dc266e11e9d3890d1ab0f0914c94e8f21e48abd0614e812640b29d2e9342bd028f5aadc21ea541848886c7d4a835d81e51941a94d5578792630d09186a4d4ee145c0c13d4b94e0da6f47d5d4a08f50822cde6d4eadc36b5612041a2d765382763e8b5bd5c23c22e3e9d2056e5685ba2c47d16812724f53753a328ba3c29d17466b29ca754a6a9b6062dc6d13952932409ab3d10223c26d029bce54aad16e4266a9c82dd3253ce50208fcf453cd6d2a5354b726e538d52964e5bce5169d8792709945c4ecbcde505178782066faecdd1e43d7622d17578abc648788f9cc8c6989b275024dc9d878819bc0df03369173947c9d4ea5040a74a15395ed522e24ef345845c353211f03465174e82967a8f50addd6f901cc83a1a449a845d069d5291e1092666e832756f0f5d91f0e1256d5578969aa16b2d98c3d1f13b095ba2c86886c7d329682628345a64a74256ebb8192322e45c27b3940c8d4ed52ec2d6066a84e56a4c9ce468baddd6ef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block143 : Impossible (0x2004000805000000080000000000000000, 0x4090291f8810000000000000000000000) :=
  checkBlock 9 8 19 0x3bc222b50e1a2b9cfd79a7c1fe809bd36971527788b5b8833bc528ef5aa320ca810d6a526317284b5266ef73a2d3e070ad53e8b4dc6c212d5548b77285693af94b91b11b529326aaa4fd0ad37817d26ad264a77fb95cebb053b9c968bb7394b1735484be63e11773aa4b71320e6995bb9415aa19bbe51e3542d51e52adddeeb06f1328f739fe11b36a1337109a7cac102834066646c36a94815391595b9cff4f91913b15052a762a9f7cb4c22d4a4348c9422028b45e1ef904ba048b52891906e55ab843ad0245824d433722e8354b5536117498e1729df0f027a65ca8b839a0445e323bd4224dcea96a9e6eb1de1cab5708ef6a877bcdce8b1ced3538a50ad47c3cd312610f7ca4d2e24dce69a2c4e9a6126d37f845dd68d84793ca787a0daa0a798a033573aa414ee114e997392e7cb95761cabb1ca11e938b9770f3bc5282651f1d3f5caa109d409161deeb26c79a2d32b55bd2ca7847d4a22c45a95423856b3743c14aeb43e2e834d87981fb339bbcd6a1431b73a2c9710622d4a4adce08f8aaa5f2d34f8419ce9f3bc2369f7983f53ef35a845cef8dbcdce8b00354aa6973aa4f94796d270f10f45887be54a284e7131738e7509f2a96abac4c82666228622a973a1a0818aa7c11f0f8a9d6a57cb4d4e0d343df2a5045d06a93e61ed5070b954e4e8399e4d506ac5d073144552e75d88b0f950bac1368340883729de45c3cbb5bcf44e9aa0ef8ab856a1aa20d3e14a913f43bdc2b545bce36142b70ad2dca97c89d14ee12dd169b87809d99c3df222af970952142fd6aa6d2e0a922de717047a94d550a1ef90b53be4649addd62a41adfe117190274fb3987be54ea513511653a950d205e608f41ccdf25aa7da72f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block144 : Impossible (0x2004000805000000001000000000000000, 0x4090291f8810000080000000000000000) :=
  checkBlock 9 8 16 0x2eabd0317394ff10f4589cc3c914f50221a8b3e47cc3c8690f45886a450f53c0d5ee10232e570ad5360faa95d840ceb8c837c0da6810d38eaa4ef0bb77887a4c3fe1ebb34ceb5491d4f475976499f4fd72b9c126974090d13643cce3992e9ea06063fc930e743e3a21e8324e325d037a6cbb9b9fe499f5cae153a643cd163cce1779527c88321e8b206a71c29b11540d1669936ad3f502384122f35794e4bc0c25aaf798e708345abdc2ef8d8990d3379de22c7cbed5ef315e25a8b1b6068a820d7649abd2e7db861a40c43d4e9315277aec43df25492613737ccc40a9e069b7f8386073907b31be47ea042bd4215e106bb77cc5ce045d5e8b25dceef40dc31b045bed1d9c81392ecccc6266fb79c54eb7c840d5e7ca5dc30d9e82be3717139699f70d23608aabd0653c661ae13bc1179ec561e03cd4ed34666715869d6f921e0a98799d363e5a6ff97a943e5424b80a59b9be6697285527d824cdaf91033e61e8b0eb43e32435f29eaa576106810eb7ca1a1ac9b286066f0f9499f4294fa368f9464ea075a06a541c6477b9de643440d4b19119a5c3ce770a2c7ca024cc1ed06eb43c4b5d72f8cc5d5ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block145 : Impossible (0x2004000805000000000000000000000000, 0x4090291f8810000081000000000000000) :=
  checkBlock 9 8 16 0x1c243c3992e69a04ef3954e991f68c826507193ee1a0978dc650f7088abfd0d10f8c9b40c697879d64561a1269734c834ea2df277a944186f1d7193ed1621efb07ca5d029b142931f61029d8c8a550a2d4e3e47ca5d19116a157b546988cab40639ab4d4e7ea64509f62729d43436c65a6a57981b612fb13750893c25f68b10999a5c395f6107334b942af04364e4ba0e660f345a74205161e68b4eccc24e126d53b4df29f07ca84f60734fa84b54d91627d26354811f26a94252abc7e88c9b55e5aa7cef21a2be1e46d6a43df68b41adc478eb24d4e206a93bc2a5dea73e5aa2bd6e0994e91e86a944988b5393612293126a557b844d8af1270f4583aa4c9954b552e53c3f64e266f94b8e69f024df2675396e72c3c528933f43aa956e70abdf608b529377e94f2b14a132b715745a9e36ef23a126af70b95ce1034089908ac468232be54aa739ca96989b1032220ba694ca2de62049d2069970a7c5789f0f38ea061a729de1ca8b04d9ce4e9f43cef4cadd6a24e9f1caaf2dc4cd168795ea7127798385cb333f53e5b92324d5e6f013f1b53bcceb8c8751197c887c6526d527ce15796e2bc9395e22caf87be42bdc27cb95f68304cc25f227c72b84d5418458c6a54d827dfe4ea947c8464eaa754b55269709f086a6ce641add321de72a7dc2b5096aa49e24c1268399be44889345822d3a3ce1b331b44e66e4ec3df2a752b4e5e6b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block146 : Impossible (0x2004000883200000000000000000000000, 0x102917c000000000000000000000000) :=
  checkBlock 8 8 16 0x2f6867f8ba943e4fe45bfc25516d517a1fd3247884ac4f74e84ea1b151def7528b10254fe5ed0d4b171014ab54f90b15e92a45a2e9d87a0c43d2a26c81a3d5a08f81c9422e127bbbc10ebd2d81d64aef7b858af496a3ef987a0d3a25441bdc3dd069d4350352c144955a4e88f1fc1fe7f23d62f90479d55a790f95894a21ea58ba0d2a0fd32a3c2762a14a9d3561e7ea0cf75ebec419364784da1c82a0d7a106f9106874a8831ee25a7d7fb950307f3c9ee1fb0d275061a4749f536bd031b5686955280e131cdcca26dfe47b94434c621a63419433f87f47a540ff879fd2a18c43e56ff4351205d3298d061d49b1fd1ebd58a5c5e8202bd87d0d16029cae1e7baf52e25440dee74af4749ee77a6c4a9d28b7f8bd11787a548b0954b8465eeef254bd4190343d17054e81d57a779e4951d3091b415d2a82c0d1ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block147 : Impossible (0x200c000883000000000000000000000000, 0x102917c200000000000000000000000) :=
  checkBlock 8 7 15 0x106b12d47788321aef5aa069915a3bc44c244abf56a41a7418c6ac0d7a092c257a9d222d577a844e9192328352831c4452c656a0b588cbd2a0fa86a044abfc88a3a86ac4224c6224994650226e97c461a495feb57285092a55149494fa4a93c8e8791d2b12d52a5098d7a17b230a133ccc92ad60697025d4a56b950708950829a052e3faf6ce13a0f2ad8294dde9b03ca5d7a7d9061091e5deb5408a50a5828454fe42a0c2b62a42a056a50bbc4b96ae522214c5b4b83fa54e6bd9b897014327c94e3399aa0c952b4455de81ad53a2941fdf68ca0c0fe955ea5c889328cad61a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block148 : Impossible (0x2204000883000000000000000000000000, 0x902917c200000000000000000000000) :=
  checkBlock 8 7 15 0x1626753bfc12a56c8cda0da8f43c8b29d3a2544591ea5869ab0513a23c1bd1e9552882a3c2252b0d43c23d2aff53805e8ed1f2347c922da1f610718c87ca54812f64aff58a5c4157a4a90522cda2f448e0a4590e8f4e853d6c91a55fe09587a328b23c9c8639a83cc3d054589aa1c951e52e4651ebd6aa841fa87298731bd1e799392730548d192731f04a9634199a3e91bbe1a08958a5c17a4cce52a2332558a3dfeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block149 : Impossible (0xa004000883000000000000000000000000, 0x20902917c200000000000000000000000) :=
  checkBlock 9 8 17 0xbd43a6c294da5ea9c0bd52c5d367f22e45c30af5424d897c5c5e92a614554a8b14a0319063f58a548b7c831a5470932b51f21f25b41932b17282c69b194c40b6b141933350f94a8f2508834c831ad4794387f20d631107d95a957a9708b4192a2323eb9411263438894aaf52e0fe9b0e53e67a0654d92b2f5e8ce41a5d620953ca6d5a08535a64394ba7e8fa4a83199c5320d7a975383ead4b112a18c8b5a962bd1360f2a54588506341b942c4b6224950a245a0cc6bd4b94f2f04d9e54a5384cad442ab4bd4394e6e810a72c52e38516136810810994665ea5419428b8b83fa6c204a6a70ce0831fa5d2ab17c80a553cbe2e8314a7f19c19c41bf4f927a568713220a832556a50a2c25e830fe9b29ca5278fd07f4d942539064f9a9f214e4499c529fe561a516975ea7422d7a465f24ac3956a529369729c8b4a92b1433fa6c2543e52a9d0febd95a5d62ff018cba679a82572f9c99e223e4959f3390f9889fe7952d160b7372548312a419e48b08910e569a98d2e132a10f29725e4ac5d4a09d5ecd517214415f24d4f95e99c378102632ecac955e847d07057ca5d4ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block150 : Impossible (0x2004000883000000000000000000000000, 0x820902917c200000000000000000000000) :=
  checkBlock 8 8 16 0x2951e5ebbe2ab127c4c93a20c3f686799ca954f8831020c2e54ca54a517a319024a86372ac51eb509ca3d0d08699e5e74c554a1d28f3fc1e51e7faf447c25420213174ed2cce8ca0c4184466e4097a834f9173bd4207341a649f729fa7904ec55428703caf4e18a93272a556a8b05abf4ff5ea12728394fd4da944dcff23dcab545808f88ce4e94acdc23cfe16a631368b9b8232b147cde567faf44e52a1394aad453c657a7092b58852c65d30d0c604a98e6f3d3a54e4593e4642f6332b58be42c5f246427e47352d42c62a2c64608f40d06566a9f3375ec248684365f495abf66697 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block151 : Impossible (0x2204000a03040000000000000000000000, 0x10291fc000000000000000000000000) :=
  checkBlock 6 6 11 0x12b0d4ebcc2553ab71124a9fa112990b77ea761e87246404439ba99205052b51222435a0a9906f35a2c265019eaf443a553a8f0ff50821ce645a3cf72553a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block152 : Impossible (0x2244000a03000000000000000000000000, 0x10291fc040000000000000000000000) :=
  checkBlock 6 7 12 0x29d2a2555a8112a09525e9f1b3ca94bd052a3c4ac7e360b749a55fe990798e829e3e5b93f1b4cc04375762750d5389356b84568a0ab5c2075a7a3c9f25c25671254a7a7c354ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block153 : Impossible (0xa204000a03000000000000000000000000, 0x410291fc040000000000000000000000) :=
  checkBlock 7 8 15 0xa53396e8b14e5ba1c4567a4a96e8112a1d53d5095a06d82c751953810f014c9f24f502a7284ad021d4e6b24cc295918264d6a7294b704c86b499b46ea04bb5396e8703e4bea74396e959ba3c538a54788f04797e564ae7abb4385da1c4ee3a7cadc48df29ca3d2a2824adf3574e60a9d04cce4c2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block154 : Impossible (0x2204000a03000000000000000000000000, 0x80410291fc040000000000000000000000) :=
  checkBlock 9 8 17 0x17621c2ed0ea94e9166f1d21cd2a081294bf370e99ac6d2e1bd171f16e14a794b9eeff08ba58ad829d24a93a1ba5693b351ba5693a74c642960a2652b1d30a3c12aa722e3e0e98cbccb74f814b1f4aa9c4750a1cd2a1528510532a554e17a5744a7e360fa24d2ae12f445a94254e14163ea705ba9d0a528854aa7e1a27dfe0955384aa2cbb2dc46552a74e9bc12a6f4e837a551d53c7cff0a77c88b529ba3dd7a15a4a9d470a9ce611956985022b470c7440a24414e6a78d8f77f853a1c7c9197b8854a934a54ea7eae5b07b99dfe080cf4f3373fc26ea550ba40a592d3e7a6b07ccf64a385d2bb4783fd0a4494c9b9feb73cc8f1019e84ca565a4b5370e19bba4b68282866e82ba4a71b4f829ca57996f1f0897996e9f03a52a4f09aba60a4cc7d4e2540e65b4a8849d24f42a9c21d7a17a5b14cca894fc6c52a0a26aa71163ea95d20fa4aaa5c30d10d91a5629c53a94bb8d835c8c29cf31ba38133253c94a5bcf44f94e8707949a545b94d13d92a8450add4a70ba66e8f0f798bfed209d5484390574c6d4e5b9166f06f7990512b0114a82ba54f1f043c8e6a14c3990ea79284a942730bd2a50132a2412b09328953a50539a9e361c2dd1f3052953a9f099014d4ef93794a74c967695a46212e921c48d320d6bd8496e528a10b727ed275748284eaa52dc4a9d29e8f2a77cc966e2944ed4b0548c2dd2a508f33704cc04e941486bb8da3c92bfeae6d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block155 : Impossible (0x2014000a03000000000000000000000000, 0x2010291fc000000000000000000000000) :=
  checkBlock 9 8 16 0x10d04aa5e569d29c21b2b5383cd2b3752816e9526caca522d3a7f10d5293a137539014e9b50e45892cae0a0c6133399b89d132737dc942960f0d4aa3c2151e08f132b792d147984296f3d92cdd2a82a7c0995293a2dd3e61a49231bc11e6fa3bec8592bfc13f234ac11f473fe4afb4a90e53c2c84a94f373cc8f3c8bd50a7e7a14e50cf50d0a73791e7d7480e98699e9e6f074a2d4a53874a949d24a3c21de64789ea3cf34aa7c23d2aff998950329e69f4a8fa47adcbb08f2043e9e67a07d3ccf5d210d32a3cf34a9fea50e947874a3c86a95024e94f14a4cde66310d9ecad2a10ab73cd3ea73fc5429cfe16e954f85ea1c07550c967a0e250c965a2857a954783fa9c5e827d0a6d47a1c3cd4e10aa72ae73204f32dd3e1fc124e64b8fe36a9c50af51e959bc2416e7d05b9f532a50b74ca9e6e0529f657574e85ba743a932a547814e659bcad23041a4d7a2054e8f3c831a9cb70fa8109350824cda8553a3c0bb36a3e5645a750e0937f821eaf2b4e8fc257399689caed3a06f5394b2b7d81e4a18aa5b3948e7a8f13d4591506b47a1c478264ca479ae6e4ecf656b74a92b09595a9ca513d9182ecda9595a760b0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block156 : Impossible (0x6004000a03000000000000000000000000, 0x2110291fc000000000000000000000000) :=
  checkBlock 9 8 16 0x13914b79cd42573144c148f89f2a65ee10a50954e94e6f4b8e9254bb4780e94a97b4f3fa9452852a3d7a20d5210ee1414bd2ed2a9d1d24e52a54883222749b65e8fa9c9e13d3a51f37070cde7a5a454b85d28c81fd4b3982d3c17a975495a2324ba044ba950553cbcc616e91cf470ba51902d676a59ca47050b5889c25e852ce4bd3852a4744ecfea5385d3371198288ca041fe6aa574c7c2dcbd418256663b29e294be834e84ea0c4accd4f2f4fc6c54814f4d9ccce5e283394a84669e7f0d2b574841d2f44830cbe7341027d2a599c912b50276828397c657a27c25f194092a10b1974a9c14e8112a11731999bc9f32a5aa970c5497915a08a55a84e93e53a1cd22b48f84ad055a5db84b50974a828cf63e8d92f8aa95d2fd1fe1525291953cbc9e2542ec7f4ba94b5033a95024bd2aa731842810b112895319474a7374cc2d54a0ca852a489206222f410f334295a5ec45151d2fd2fcbd3ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block157 : Impossible (0x2004000a03400000000000000000000000, 0x42110291fc000000000000000000000000) :=
  checkBlock 9 8 16 0x41cbe9303aab4e65d89d4aa3c4387f9fd2e07f4ba94b54a843d32a929421d0252a75060b591a743f4b535a951e4f0814492a2051e23d5a4b887a0c44a5cff548ff0494aa5c254fe8f5298c05aa2613114665e21e5f09797bfc7f15a8f3c90e22441dfead2d4a523d2a8b0113119bc6d0624d1e1d4939788f08f44c450e2370112f2da4c1e636ff0fb3ca3c0ea510389fc96b52ca752a232ff0933c8594e9fe950733ca32ad7ba7c20e5f49839a55050ea974790f21e830834050e4aa3c46cfe12b1b12afd4b882a65194e50f47a9409d5da1d064baa420d2e4782a636479fa75152809fa9d43a849e4142952a7f3fcf7087a2542870465067515289978897f8fe970895083e92e7f52a3cc61fe6311997ce4a92ec8f05d97889232ad284bb1fe6e2851f0909d142ff4ca12fd45841c2484a249d24cfd0a112e899b8631124eaa6364051e7ea1c7e93280a724487f2468d9cc8f84a541072f8dc1428632152a1438fe153231531944bdd3f35095a3882cf65e1272f7ea2a2544bc872faa47f2d50222a2861f3d0849ce5e82bed1e11e79c2414a8f8a83ca3c4d52b094f833a2c509528724c5da3e1f3d16a1f74508f4f95a24d426d2d61204cc456a54a1c2a6120a92f9948f44a2c19d029387cbe6e08f49a1c224be3f50e4788aa3cd72f41425e7244a553b2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block158 : Impossible (0x2004000a03000000000000000000000000, 0x42110291fc400000000000000000000000) :=
  checkBlock 9 10 17 0x1bc4cc1cb70749f54a971025da9c5091d4a8fa46443d064b90e992053a2644ca0c20e1e875d8975293c8d8992050e0e941a952e0992066e15ae9256372f132132878d856c65030f5398c2965e133014a9458489784ecf4ea4c90e6b0ff529329587a2c3dd064484b50e834e810936cbd125d3a4a113a40a54424da1b52a74a3c4e83f9d4812752afd5b88726ef70a1414934b4da8f0893a91d3f50211e630fd509cd32951024044cbf4e6dd1318d84cc14950fe4188354bdc6e1a441a651e7ea754e126810898d8754e91f050a6c64ba82bdc9b8817b91e11f052047f8d9fae910220b2346d2d474c2955691f46429c4653a83233059792a284419b436aa4ad25c11e6d42a9c465027f74c6c4a84bc6dd2fd08c9d50597bdd4a9f01d55a12b1f4f9b6121f41417ecbc7f5390e9512a4f4750fd1da554e9f4c843a7c56874ab52afd455c21c25aa14ad2642661e2d5c20b787d047e95ae1415f69547874aa4798ca6ea543744f9f6a797a7a05ba161f310896e96b094aa641f70f98a2a4553e2b552e14083753288c24b52665a8fe790399b47f53a1c4255a5296ae902055b099786d294ad212e94f84ca2c093264a733cbcb73587d43a061ea907f1328f2054a0a10a9abc3e6a998485ace5c209ece5c3154b405bd5e1f35375330930811e9987a1240a2b39385f6959b8fd07e94d4e871e7050b71be7a5288ca04855392638487a9c384fa53aeca143aa41fb3540812f0743e62898284be1ea970a553b2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block159 : Impossible (0x2004004803200000000000000000000000, 0x10293fc000000000000000000000000) :=
  checkBlock 8 8 15 0x444da31a242373d5ea22a11195eab43853a568112e14ecf606445ca11b72ab53d5ea1c8b82b50f4326a8f24cb707998bbc80af61e041d16871f23c24cb72cc3c23d5a43d42538879bd3aef049d0cd544af61211d4597b570ad709b426e7998c3e070507ea3daa888ef20a81a3c4dcea49af51b40511354f2256d546c46c43d6ed58b9ca2367f5ec05123bc2de3e9189d09d4396e47c5c13b0f3abbe8640e370503ac3d3a5381fd4e7502da74ea3fade2e81b544788f398919d491c6d115393650c82c6c8f56af612951378aa1e0de834e9360ff2b0754ec3c9ac6c47c0c399038da252a1263be0687cdc28a4f3be92127451fe1e4744d9273343e068f21e106893f845cca7f4d831c3c7f4b84a93c7926b1725d0347c6d7a23647cdcac88da5c8ba06bd4487311b3287f39a248f4ac05cab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block160 : Impossible (0x2004000803200100000000000000000000, 0x102d3fc000000000000000000000000) :=
  checkBlock 9 8 15 0x43c80a3c2f68a7f9192328f4061ef909691ef942837a3e1eef047e36479b6061d55223df210336a3d1f088d151e8dc3d7b3d0233354ca3d7a1068b10a22d3aef044924e6bd84877a320de77a248b4ea361bc247379c9b51f57818294db033bc294f2bd0975ec6c2dcda06d37bbc8b569230f2931a57a8f026cba8920c41926f9368569bc934587ca4d7a9d87c1487820cda87cc4ea0994b9270f09ba6c973e926ff5e811b52ce4da6f123369371579ac657aff8187d14a4ca6ca717a9d77bdc1371b16e8f3686d123414db1b0daff5288d9fb355488f0ad7fc0df20ec8cbfd1f09accd1f090349f4937fbdc2f81365ba6a6b19495fe0938c884d36473326e919b51f033f57ae909d778c68d83993b4346d07039a663e8302f54a88cde868dc3d1647cff4980aeff87a4d6e2f54e0ff879e416dfe3193a419d40f2655e9077fa067ca952e0bf0f3bc3f57b090da7eba448c6d87be407ca757a711b47520e1e93043d3d329e4735e887a4c2dcea5f0ae8b1ccda0ea41d3c4065a737ea651e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block161 : Impossible (0x2004000803200008000000000000000000, 0x102d3fc000100000000000000000000) :=
  checkBlock 9 7 15 0x10f52b550d0e1819071f30f4d884a071f08fa0df30f828e90fd8fa1e830f93c87cc3e0a9b52a2c3e4ca207091034391616ce2f93a82071d7f9aa3f46c8f5388698c3190e7107fcacba18e1a479fc274ba7f88723e0625a8f08323a75f27558840e6e651393a6370d01c65b0f7c8f2d50e983bfd4a950f74c90a11ef94a874c7c23a75749fa7bbfd4a0ff7c9132d23e25b037fa1a5b08d98e6e4adfe868954351e7f58b948287581882b550d46cff3187f9e43f88f3fe1e3fdf6754a888a3d1b3fc46cfe3561f0510f3cbdd3211b87a6c5f10f439168321e045c3e121ff2327b0f7c91d2a5391e754e88fc0d0f01e61e82a2c8327853906633fc6c3ea2a7ec3443d069d11607d8c99dee14481a9c9b136e574bfd4a07fc3d0946cfe95018e664ccdcca0e9819363d7fa1a8921e0891766a6531a0c17caa096693f9063fc7085f1fc2ca549e8192c833aa3d62bd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block162 : Impossible (0x2024000803200000000000000000000000, 0x102d3fc000108000000000000000000) :=
  checkBlock 8 8 14 0x424256ff354f30f039a651e4d884ac4a53f8a52223fd4a6ac3cf22c44ad32fd3de1a2ae8f14e5361a7f246ff1aa2566547c24354ba1fc8f24e570f7c8495f2869fc2943fadcca4e85ba0c794792d7cc3cfd8ba541fc3e506d5878e67f893106b721ea710f7c9371ce860ea7ca0d6e7f4a845e6e7fc548b92b7f8b74ec3d0d589eea90937f83e5065f878849094e99420e1eb141445e961632b45e1e7947af4498955494e0b14d9bc132959c9fe6e1fcb1868ad041add323aa5470ac51e0894c856c9423e46266572d7ca5424a7f96ac5fee5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block163 : Impossible (0x2404000803200000000000000000000000, 0x2102d3fc000108000000000000000000) :=
  checkBlock 8 9 15 0x9b13a43c1855a53a1672136a511ead748272874e89d4d9d33713a47a9d1201b53a9b2b6af1f09b5b870a74ad47c3d1703053a760608b80a3c2748f36a9cad87be44660608b959861e43c434da89539360d29b52825ae14e5366d10f21e6d9e9628f2144e60615a47cb4479b61e8b4ebbc4784e52a4da94296031b3e4568935e91615a6f779234adf28f3561e26dee04dbbca70a70f32cdc9b83e4dead2f61e3694e8f356067904c9fc0a58c9d26f2de3e83c35160ff018b845af42dc39a3e8a12ab72f4b13fc5c11e9558936538163171be87454ebbe1213d4e86f8ca1aef7b88d98c13a9952a2c294b79b86a9fc296031b0feb723d2a1329d23cd546c49c257b170d50c74396a468fbe41fd4a14a6f5b85ea9cb14784c8ea530599e93d299bca7058c94de8f4ebbe1e83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block164 : Impossible (0x2004000803200000000000000000000000, 0x42102d3fc000108000000000000000000) :=
  checkBlock 9 8 18 0x11b12652b944785ec262e870a58688fc6d7a7c88f0ea5297b1f72ba45e837bbd3a8684953aa904cbbd17328eabd84a36b114f72819d367d2940de755893254a75def71430958b9fca726d4a2b4a9294a704da6426e02136474a952a52c4bd384fe43c5e3625414b8d9fc93a4af426d63030934a8534d94ef97f90327213d80c5cfe49a5417d162642872d7c9fc934a90ea96a8bd1233fdf28892a5eab49915a1a57ab1478a721c0fd0e4cb54465ee5888914af70fab18d87ba548921daa630631d54a3f5325ba2c09b52a2e361165293d3a27ad51aa9d045a767a9507f31ac66abd116157919164f4e89ecb52309dcf65a6309596a2daaf908b08095e7b1b08099516d55285ec6d4e478d511e5a49ec6c8f11e934eaf4b704f6631b9a96ea9438127433faa449a3c47adc0651e54a7f6a82a4cb3505ea64aea58d91e1aa5b5bcf52a2dc19452aa4fe5bc6cbd1269d07f4aa3d63170809e4f74f54a2656e5881f4bd4cac4a74788f11970bdc1369e95357378e147ac4a54ebbd070f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block165 : Impossible (0x200c800803000000000000000000000000, 0x10293fc200000000000000000000000) :=
  checkBlock 8 7 14 0x1fd4b37033a6e6e7d0494c84f97d0a1334d99d4b0d0b34c840a9dc254833ac49a1d49952a744d88729c21d0a21d5a4ca6d026a8294a933a6c54899294ce8104ccc452c954ed5125588a7709192654a9d41c3c528265073113d37c253a265aa26f2535412ab3398a29b5aa112a729414e892694a834ecc42ccad398a2cc5394e9aae19193725f0d1062c4a2a7ca530a7633050fa56853a5448cc2875e8224889e50e5b0b62f4a533a6c22261222795e82557a794f906739b829e46bd092a1d7b114c5aa0876ac950510f094ea842f532212bd508871fc1f56252932214da10e3d5e99d36115888615e96c8504aa16225297a7f4f81ad3287042c467a368709fd5a9f29502265050d24cc9515132e108a9fc8121d7a82c249284093e612f66f194e89b8106a533a6c31a1e5f19027e6f458cc461ab5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block166 : Impossible (0x220c000803000000000000000000000000, 0x18293fc200000000000000000000000) :=
  checkBlock 8 8 12 0x398e14e6369f0a7ab828a9e3614a9b24c13b1d0f3259ca9cda15a38637574f9bc0a74ad3c8da94de1f4897f8894f8495ff2327c1d2a929cde4dc5ea6dfe5999e6697026cdb0523a82c6c9d152d53785315a4e5195ea3a8284da94bd0e723414db1b4f83a57a5693b25141928999884ccc4c32314a044da4b7355e933197fa840fa634a9422321d2b1a4a3b1b4b9362365b133748998da5cb37f806f70cdd371b052cc63674a848104a9966e6b0a540a753eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block167 : Impossible (0x200c040803000000000000000000000000, 0x2018293fc200000000000000000000000) :=
  checkBlock 8 7 15 0xfe63132b306740c74888854c89f2654b0d027aa92c49e9b09b9ba660ea6f8da9ece1629b1028d9fea7318548999fca77fa8b115981fc29cce819b89b29e3663058a549988acd070f04f5894a17aa729632058d0dfeb317a5994a7fa7c5993e16686d3cbd8dc64fe7e86f17a132bd88a326311970858d36224cc6c4194d54912112634c9254dc328f2a97091d8ca04294a731897d0d66ff87a5c02f4ce815395ae19285693f258c892a64a512e09537a9c9b2c4c6273454f89c9ce3a91b866e1194753f3986bec4d89f0b197c3448cfeff27874a1c21eb32c50e992943fcfa448fe1fe673187f3fd669b04ad06227488da47113a5194da7cc21632548c3ec643863243e231b07f12a9f9ba5f0d058c95d24c912ff07ea0c953096244a052eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block168 : Impossible (0x600c000803000000000000000000000000, 0x2018693fc200000000000000000000000) :=
  checkBlock 8 7 13 0x14a630633faa4214c6b30a92f91b52a7c4c87f5493e13c9f5e817c7f99acc3f83fa9c9b40912bd3183193f3313e7f52a5c4c93b9c92f1fc9ba769f8d89f0619ba6b1b4be330502c62a6398829d526f0ce7f8e8a2c465e14a5f09983cc48ecec16e3b370892668b2f4fbec12a973784acc44183a52a3896c29502834bcbc9e4443fa64225fe37a6c3a52a4184662a4f12a6f588409bc4097aff448fe97318999fc2050609e954384098c6713240a0d2f2f5984ca3274cdc446324cccd2f099132a097b11a48a574ced3eb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block169 : Impossible (0x200c000803000000000000000000000000, 0x42018693fc200000000000000000000000) :=
  checkBlock 9 8 16 0x18cfea724c21ea727e22fb04ea051b1e61e3fc26a543fa6c87a5ea727845682813fc1aafd97a1efb464c60fe9d0fe275f6954fa5c10f8d98d2a4e8871fd360633fa5440a247d4b84e884a74fe3ca553eb509326ca71fc21d371b4084a9367f29dfe10b1b23a9d08890295266363f49188133952994ec3d063fc19c3fdd27f424a24d13e46cfe2367f7f9e42050a5057a4ec64fd17a08caf4a23cd1502044a2a85a69751d143889327d03e903111e4a28caf5fe213410499fe992f682fd4653b0f4b843e2b110febd21e4450f4b93e1029f43cff1b081040c3cce834c87ea0c9f1fdc225c3f5027f27d7a9d5aacc1d55a0ff1b2754a1365293a4f06a93a4f53994214fa2953b1903fa94ba10aa52a4105529921d3a1329d1198d8594ea960a9f0fd3981fcfd4a932650fb1948c25673058d809927d2e82fd4153ab3418ff06ac749d98a2218dfe1069d0a734bf4cb0f4640a97ea047d87814d4e4da047f1f45390f3e936264fea5278233452f9054aac4a505249f0f40a6c7f8264cb0f40912a731af41125b1fd7a7e8e903a4cb1b3a9194153a833f54a9f1050fe4f48dc761e82a1413f338c8813fe1e3faf4c60834ca749513a93222bd7eacd2e0639b9f41fe63879d21074b7e9d410b0f318872544ac45fad50975285f295263fc43e3646dfa6aa1c7326c9e1129b06aaa61e8705f29d129731af420b3d8d844a5c2250e539434b85ea5dff0f31888a649d425fab30ad8884bc6c2365b3a9cd7a0539cd0ebd0859b9066d31823275416368520d4a7ea7d4335 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block170 : Impossible (0x2204000803040000000000000000000000, 0x90293fc200000000000000000000000) :=
  checkBlock 8 8 15 0x8f10e1327347af44b88da1d2a0de779cc9b8290506d479de87254b31020e6b78292a8b10e974c846e0273021e029918ce6409368f3fc21e02975ea240594da94e1378bd29452a651e1027d11250cf41333d34bf448d3e0e66d709235ea3d0e21cfd0812c843a3e12bd3852a13237a5c4f5de4aa1ca521e4f8e111b8f9df099e86d52a2c3784a9bca5389121bc26f392c839965326d0bd77a267a2724ccdc4ca7c43672ef254c28f82a744e8378ec86a36634a8f212a0954e9fe7d11b31a24b66f08d9bcc6874d87d21c10f2374c344cbfc09d92923809babd2dd3226f4704f43c8cff125848c22c9bd2a7347880b94bd1d21bd124384969e6f3fe3679a5447d0f3fd129b06f4a852b94e2429020e94298c4a97a12b0d319cc81384960c6714da3d2eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block171 : Impossible (0x2204004803000000000000000000000000, 0x90293fc240000000000000000000000) :=
  checkBlock 9 7 17 0x1e7179ea243ca5448d324aa3cff0da3fc8f4c847a7a898091b26636a3e12a101027fc74ea8f8c8bd439c24c48dc242048eb869284984e54a85ec6424737abc250f82ab44d4439b41e5c222d32fd8d88b26c4093d5087ea1d2a1c34f47cff2330f25afd4b9d40cf2b3784cc661e8f9fe936a83f5c2d507eb54e1a4a5487c153ab31c21274b3f41267933c3c48c974aa0a105339bdde8b850a1c36c149525e1e3b00cf23b3d2d471bdde09933cc5193861e6b4788490f5e93e5b027e46792d870a74204de4153e439cc40a5ca75720a06b409e45ec161e6701b6af1f031a64da9f3992ef30205c2531acf243e0a21c950933c92abd385051ace61250f4ba3e6e0224db3d80c7491837c74e68292e8f1017e8735ea6a4260b1f8d8136818e9315e92a797fa9c47ce59a8b32f5c212e812548d92a4ec7c1029b9bbbc8c84d63b195ebfcb624c9b25ca4a329d02f4cf3720536ef0bd33bfc31917729232768bc65024749bc65173fd7a1c495091b960249398398809269e3b26cff4ba3e662644b94e24c30c65024d99c29ebd3389aaf4b38cbfc4990243a74384d62553a0bd7fc8c3e903192244dd2d72c044653177b84ce037cdcc63b031cdd129b4ba3e1eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block172 : Impossible (0x2204000803000100000000000000000000, 0x902d3fc240000000000000000000000) :=
  checkBlock 9 8 17 0x14ea5126f912e45926bd1f212c935e9328f11e1b53222d4a23d7b1b0296626d0a78eaa4ea46404b8791e534991339071499164794f315ebfc929de2cc3aaa43bcea44af6327c843e76b380b545e836a94bd12e12e4f9954e4986d47be66e294bd0bd44916479b4fd8d85497b390549d65a80be5ab3d07c9e48f3a88b1331b2a4fa46c13693224ce39a3d7a11f010bd43e4a96849c3c8eaa4bd23e3275079599525ea25aa2367d04752d87accf2d523c9d077af51d2da1e11d87accbd6a85ea74d57e91f4b3081bc9f23cf33707d3c89f5e82f6032347e364e91f6a96cfd029ccaf907549af66e1268f4e85ec744de5af92dd250b78bc05ab0f9ea1c1cc974788f498970755ea3cfd4e8799fb4135409947cc65a87a831d01cd335d368d54e839a649721e461f2f346c277318d91e4f1337991e97968b70757c932529aa8f87d643bde65b8132fd3a92c8b47814e798daae5b1b4b7152fdad8fd06f3cb549d59d2cc20852da9c8723c8b0d58f91e04c9b53f1b23e464f07c974b67e8fd47a5c1aafd5b81f2756a92c9322d1f0f9ea544657a6a82f6328f4e8bd05ea7e6ea735477a74356331d2d8224a79a98ca52122954e44a3c9b855e6a22d1f3747e131b0918de691d51e9d36825cc6a714ea52dc12aa72948b368893e48b5697a8f0f906d9bce51e9d08f5b8795e84eadcbd7cb561f0509727cb60c6bd44816ea71d5f215d7a5b4cc6d399370448eb37998969eaf429e460eb2527abd4144f54e0bd2969f253aa464499c8b9b9b4fd47836a3c9525c918952d92ea724a46448cda7ea3c16d099ba329f9aaf429d7a08f9ea7c9aa24214e647a9cdb058d86d46412e7d3abe40a724ea33792824cea4496e32bd3f5fee9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block173 : Impossible (0x2204000803000008000000000000000000, 0x902d3fc240100000000000000000000) :=
  checkBlock 9 9 16 0x92cdc0fa4b408a959d3c1526f9b8796ac7c3e8a710125936b15e92a8f09da0a6a17b2574bfc448449e5665293a5388929dd31909d4793627423e6abd58c142c4294cb1f79854a242563ea78684aac4a91528c8e982a9c44a7c2129558905529c31f8d9aa2a41d4a791a943a8fabd0bd4490ab17f87fc6c3fe9a24aff5eba487029a751b378f97fac41124da1d525294e14a5ea6ca758c642554e5e93e52844a54bd476361624f93445a953a6ac16ae5b04a9360ce9b58cdc4d93d09b9e99c4dbce6ea92cc0c6a72c66e6a9661c2b32a42a4fa3854e59c64cf4f37831ba431a9c2324b2a89521b19318812f536b14785ea24b34f87cac495354166f912d7c9d4bd23d2a26c1364b92a3d6214b4d2c4752cc538ce479664daf5d3237fccc8693e14f1b0935994ee14063e255fefd04dbfcf26a83ab54ff0fa43a752a05b26ccb3705ea6eaeff5880dea94ab54ff59837a9c53bfcd51aa8727414abd9b9ab0529826d6226d4a5387d29d02136a52c53b370a74d872a9c8958bfc49454c64f90f3015994ad53387fa547fa9c2331d274bd2a837cdcc6274bd4dac51f0f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block174 : Impossible (0x2204000803000000000000000000000000, 0x902d3fc240108000000000000000000) :=
  checkBlock 9 8 15 0x14a6732a6c136a5204caa724c8b12a255020934c9b4812f4ce08c9d63a5ed2d5a15a8110a3e93cbd58a3c0994999d3645833a6d4a04099d1e75568bd152729194753224d7a675384996c8b4a9371ca48e3a3e95a5ec9562ff006b9699e6ea92541664ab34991647b541128f5694a4e8356331d45874a548904494e579ea5b1f05ba154e22d4b0d3540f94fa1489399aa25414a8b2c92b1d4ed5cb616621b4f3bc77a3d4e851121aa895992611f74c6d4e9510d538eaa508b528a54a88dba40c3379ac255a26c33ab4d54489ac25391124593622d1eb711ea54e839a3c2253a4785690a5139cdc0a2739b84292a73749131b53d5cda254a51260db3952853ce489568569d5168f0b3989379c822cdb1f4e5234b5f29d02548f7cadd3ad587827eaf230f34aa945693e539cc1f26f56824d32bd2b4da25448e727cab4b12f61e8f08f9d8a50e94aa9c8726c48dd29c9369f2d856ba423d5a59a2412a4fa7889255d247a9cdb1b1394c92a1266787b54f305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block175 : Impossible (0xa004040803000008000000000000000000, 0x2090293fc200000000000000000000000) :=
  checkBlock 8 8 13 0x3aa542f5124a932b505ecbcba4bd2aa709929cc64d83e4a91f96d06b10e14a94e8c9662470112d54962e109ba6b4d5891711418894cc6c116a929cb141849a0c8911197a9d3223253d64a9116830a720c899788943a666e152152b1225061132f4cc4421e6a4bc874cc6636810a71ba891e429c7d4c8a929ccb01979f20ba52c4450d665294ef94a891cac7c8996ea3a12f3c8fe5f5eacd62ff1f20811bca67918d4e5a80dd9799c7f2785e8ed376703b9b85ec44e18d98c4b4bd7ccad628f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block176 : Impossible (0xa014000803000008000000000000000000, 0x2090693fc200000000000000000000000) :=
  checkBlock 8 7 14 0x1667d2464651659af4294ea5385994e85408a74787f0a996cdc142759692683405ab3d07d40824d42bd03a97cf217aa180acdaa4ea1c1521bd4a659b87d2f459cb5fe42441943598bb2d6a80c6d53fe86a5136b33f80ea835492359d5c0fe5d59d0d3a5382f4fe31a949d0fe4b4bd318dea747a5422d4a4a97a116a52f4c21bc96a9491af51e28623f43083a1c8e7a0f2bd498feb306f2151f9e847a54992865a142835ea9daa2f4b308b96a3e59a0c4057a59a653b050834a867408670ce812468f9e814afb31820cba3f4a8529c26347cdc5992aff96841c44266228f0953f8f2ff5e83a89591f494a92c91a0c40906b3102528ce2664b479061066759d0d3ab1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block177 : Impossible (0x2000a004000803000008000000000000000000, 0x2190693fc200000000000000000000000) :=
  checkBlock 8 7 16 0x37cbc24a3c224a19791e6326c23e0a44ad42c8f26aa942d53a6ea224151220b3d4dc11f4525a7612b10294f27d2c4959b87ecbcb17f83aa844ccea953f4a76a87e88b4a94ed52644dac4a54eaa421ca63385899e6645840ac450e1305132fd4e843c24424ea4ec948ca12425264eb7482a9c0de414cc9688916956a8444993c83ab749d5892b437facc465092e818d12589e47f888751fd4a089438f33d0be1e4dd2d417d6653a64c27dcbc33ac41628929cce18c224be8b97cdd020ea790a53fa54a702892e8ab1478870873a82ccbb2f2c4954094a5f23c21e8648d1e529fd3a079a4aa33146411295a8c449aa22b17f85f3746eacca2a9c8c89ea4e22790935984ca2d1150912870248f24491cbe11ea71d4c6950a13cc15aabd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block178 : Impossible (0xa004000803000008000000000000000000, 0x200002190693fc200000000000000000000000) :=
  checkBlock 9 8 17 0xa70935391e7510e7d1e40b72f4650208397a963623683237230ce1a536538754aa04a54e8a52c452a55fe4f25e14a954788ecdd1b08d9754e5acbca511e2256a8d88f52a544ce86548ce4dd1e8dac502295fe630a5152832548f3a9124d96a04da94bb2f2553a8b0bd3085ea2e2204d9e50a7e8fd3e96b1112a5883cce67a3f83fc8cc24bc9b459230ab91cbf2f88af445c6d02103111ba0eafd0853a98c2f8fa794c855e225f22d7b2f11d4292a1119797d7ab17f8fd10126af446d02212755ea545e85d418de42ac53ab3040bf4fa202fd4e850a74ff08b378e2d50653aa22a54a8224654ac6c813fc096a5419369d58833a9c8f26ca90fd509624a91e751f43fc8f508424a93a8d2a14e8fe0b6355072f5382549ba4a047f13a830fe4da3d621070508397a0b1b3fd4a4f07fcbcea26e8d91e6acbcff5395203d4196c51467a0a04a2a3c107092ec6d622028312a7512a7f5298c275063e8132fd2ecbc95528fd54a2d7a0654287f5e902b112f5e895374174ea409623d8d84b4ea852f43a9025ea55fe2243f9129521daa63040c6d32889110a9424eb1b0fed54384ed04438eb09142a94abf56735 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block179 : Impossible (0xa404000803000000200000000000000000, 0x2090293fc200008000000000000000000) :=
  checkBlock 8 7 16 0xa50793297a2b5c24f53584c5c0b535c951e6a847cf4b72953aef13d8fbe427aa52862e2647ca94bd284b54787cacca16a85bc5c952f4f90995b96a8f09977a0247df2a54e93c24cf223c47b741bd121f26f47a756e1bcbd13a47c24795682f4f2952b4a152816f3723e8a9ea6a26aa5809c31705ba763eef05ba763ef9a598446d7a0955296e2f51f3712a9d09959942d5958a1b544f49daccdc528796a91e2853b2b7c84b56a8f07959b54ad0ad2dd1e9d77ce41bad50b76a91e4ea56560f28f264894dcd516ae10832e8ad2dd1223d6b098b82dcad44a3c5bb542866a9d77824d66d523cad275f285 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block180 : Impossible (0xa004000803000000200000000000000000, 0x6090293fc200008000000000000000000) :=
  checkBlock 9 8 17 0x16e890dea526c3693d338995e8992f44cbf53559a74354a58b893274355124e99d7aa108ac5c22e8327af4ce37ad42642149d4caa454896be4a99d83e5aa4d4ca944e932dd042a666eb533896be4ef0529bddeb54781d4d2ef3e4204d53aaa42a54a42a644493723d324eb742024ecdddeb55b87ea644e8409aa63274759aaa4a508f529664dd52e51197293ab5979ac04195d4a7f052a6cfe810294ada49fd7a4cbfc5e87f92a3a2962ed5a1820d4a7faf40a9809fe4b17037aa512e58d85ea641d5f25eab4a147826cfe17aa103e9fdf2a5272285f2a96ad0c548a55e8225527f8b8a972c6c222992056a8f9e8e5152892361fea9152d595870aa4a5729bd170bd5693650a3e5e7909b5a94209b409fc931524ad42d5030a6c3a8fa5eaa4ff1b3c8b52b424d4256af46e85e9fe36202996aacc8db940bda2a06931505ea7542409aaa97ea1c17aa52a48a9526e97b1116ae50e12f5fa9d07c9323e5173c9fd4a4e9171bc875993925aef25af945c3bcf93788bc74fd3fa0c9d13aa154b54ffa185ebfc4488941942d52742a54a1d5fe7093a0db2b6a9bc275fa879784ec743fc445a87f9e4832d4febd0890eaa5264fd5497a2cdba2f54335079286998e92570826552832866a5e84049e13d98aa5067f52c5c3c82e9fe224c80de759288988aa4b570b96363e4990993e4a99ea94194ea1326109ecb4e552932a93fc6c3bcf926812dde755489c9fd4ad509942898a65fa88b744e4854cad56e05730a0c4e4feb52f43aab4099189d4b27c8bd9ca94a10b73a9c25ea751e95 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block181 : Impossible (0xa004000803010000008000000000000000, 0x2090293fc200008200000000000000000) :=
  checkBlock 8 7 14 0x54a9c3c8bd54a6cb70bd4d9327292a54854a5445cf29b32c6c5b863225196e96a11556a6cf2811663944d849af5532b1264daccf2ff2745489b408729529b8d8757f841936a94ea942952a4d5f20a55aa74989c2dd77841cd52326aff5e8e50f94a9de7d05bc6e2e72b74ad30831a0c9685e98d063cbe49bb9429df25e92a2556b2b0792d5025e92d1e5f270c5c12a4baca6e3745aa962eef8a86307ca94c672a0c4aad50a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block182 : Impossible (0xa004000803000000008000000000000000, 0x2090293fc210008200000000000000000) :=
  checkBlock 9 8 16 0xda9b0e53bd36598b3338895ba0420df27e833ced4a5b8b74ca7429c294c6837c9de8f08314e637c9662a46f77b542f51e4d83e536813556635417b19a28a56accd1b044aa6323e62b370a723d028a96612670cdd53258b845ccb373542f55a4c94e8f7781ca4097a9947966b511e2f502a70ca409aaa514a26ca5408ae2cdaaa99e9e453838503172cdfa428205129917a9d5a846e22a714e9904f8d82dab50254a6cf28725617a9d3fd360f96a9acff598b30bd2d8b53fe5605ea94cb372062e275669b09324649acca56a8ae8614e1073931af41c29b549ba29cc6e5040b750e264bd07953a042a506a54dc5c2f4c62d50e22e8116abd4dace3618c45e12dd1de791f23e422e4f3ea6506a5274ad0d60838ba56613bd394c97a4ead51e3e43e4a5264d6061479fe995a9ba49cac7c847a64d50404ca5b54a950624c830d584bf5ba20d6b170d6175bab35ba5416a52c960284852cd57a59827566d52945296a8f778b32949a8516872347e7a9d7c82871b5e93a830a59b93b2b0d5a1a6e13ab39193727656f904cad51e0dea76a95a4ebbe7208f9ccdc23c3761270c6e97173540da95538478db3752be42b4b52951e27289265aaef14a213358d9aabd3085b9948f1065a91f171098d9096aacc246d55393a272d55996a52bbc25aa529cb3418b30b341a9daa4ebe50b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block183 : Impossible (0xa004000c03000000000008000000000000, 0x2090293fc200008208000000000000000) :=
  checkBlock 8 7 13 0xa529c1e54a5088304ae5a8536c154ef91322569d2956e3740de892644ae7229a89266628536c154eef0f93a93a1393c985264ac308349553b351df112729343850a0c1df23419270553af426a40a25061125b876875087ca146b4e82849d30be43e506508f2bd2140f2856ea4b2b49844ce48510a49877a15ba6b048df33941912099989f24d42c154eb3099166f91324ebbd0606d0eab32847195a4cf2126b31173bd3a49a0c2dcfd3a85b3f53a0fd4ecd4935ea850ea9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block184 : Impossible (0xa004000803000000000008000000000000, 0x2090297fc200008208000000000000000) :=
  checkBlock 9 7 16 0x3956e3c89aa2230af542872a4a50997c8b11e5522957aa70a9588222e52f5122f4a958cce5607958974b78b87906d5b8875e95289052975063082ed2d7a22552b177a6c0875ea25320bd41ac4085729dedd20cd617a653ca654e162bd17a15afd8b87e9ad66dd132589e526810795696a5283ea0c3ea94ad24d62037c14da850a742ac4a10832469cc167a08531a0d62a512d828f28b8b1889f6ad7c852932b50de5a8f2ad1f24c86d204f2a71f23843850a832d65a06388cde3a56824e2f01455bab1729231234cac4a70714494f390755095a7c91758c54142879a94a4993609397a0a53cae72204930a1449268708340926b18acdd7a10285246a5132b50895a84cc8ce10bd408df455395a7904457a40a256a0e1204bd29a255a870892656a0b2615685ac054a106272428acde9194a6d2f54f0506f2c9ca1f28306f2c902b53e81860a6f56840856a063270d2c38531aca23156e841a05230f24196b155eac5de8f03f50699598930fd598425fa614562e835e8830997eacc0a980a0d4aef14a0812654eef2cd06f910616a9aa65672f358a112f50906bd0a97093224ab52857aef0da0419374b9a926a15ea3c5696a26c4ad42614557a4b40eb355ea8552fd43852a0c87052a0c854d90e10aa52d51e2726f0839ea3c8736bbc20c852c9f2b305a9c51e284614384d93c4d98506bd8284da1c2d5368f01749a9b0de8f0f926a969614a658aa0c20d0e52a0452d0642acc4784f09e4d0998ea2e48df26123c40c5506bd0932694a1f2b30f9a2bbca591877a1c9370aa5629d0bd4783f532790a53591110a9953926e50a706ea9cfa9b2e91ebd97850df2a906ea3cea24ca723d32e5143a58794981a4996e9f4894daf562ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block185 : Impossible (0xa004000803000000000000000000000000, 0x2090293fc200008208008000000000000) :=
  checkBlock 8 10 15 0x1d4fd4ea1c5398c539260fd4e9d4428fd4eb550ea104ea0c9353831c64539e45894edd4381aa9d4192654a9c424a90691d53aa11520ba1d5529d50bf49e29c35542a931a1e6abd056a4c9b0a6a742858c6426ca73790f2354821d3a9b20c10e9d2996ea727840a1ca731be40ff54a4c548b12a50e5ea6c548224ea6f0f244952878d854a54937fa9ece21cc6e50bd2a6362a454b5482a749e14ea15b8be02c4a541c6c9ea74d8b1020d7b4b20515978fd70a742853ab729d2629c29cb15490b351368114e5686a9c2dd4e9423848140480a8552fd089284ba499e50f17054b54814a8b11110895eb56865ba845e9526a9622856e2248330a750e2c458adc5ba04134fa40854ce50e10b053e4b15ba753610a41c148720ab702f60a43a74a6095414de8520c875bb554eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block186 : Impossible (0x202004040803000008000000000000000000, 0x82090293fc200000000000000000000000) :=
  checkBlock 7 7 14 0x44af4264ea4a97aa71663865a5e9bab10e94654a0653ea32e90a591a5552081458bd4faa512224a93a54e24b2309e106a92265a6ecbd1f3fd625b058b865a047a967b233769e294ff1d3192c453b74c6112bd29474a553e1c29f47cff13686c8c88b7519599fc0653aaa5c2529116ebf418cd22052a295d20bd31a1ce94487492547d3c08334913114966e96a027498d62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block187 : Impossible (0x202004000803000008000000000000000000, 0x82090693fc200000000000000000000000) :=
  checkBlock 9 8 17 0x4eb844bc929989b3f84fa64871fcf21324d5ac8c16a4a9cd3e404174ea58912e197a0e4bdff2d111429aa21c793e9624ec6427a459be9e04f70984d54465e445fedd16623ae97fa5e3a4274fe954f83aa54e9528255d275224b12a4a50b37f93e7f3c82ccfe790a944cbc79ac632112b3106205664e9fc14b3731a3c1652a0ba831fc874ea7d6a04098de72f3fc12a7f23cc6b522c8c94f3f9feb320214f31c44813f869478479664f7fac5babd07fc752a4253a3e88eba43a4fa7f246b12754a7e80fce643cbc136872490621323415191193ebfcb67e852bfd1f3f93c1fdba1fe0a03aa0c891fcdc9ec165e3a5fe63047a85125292f107050d28f3fd3a8b5e837692610618cccc25f193750524c7cff1fc10b194165e2332f3a5fe6304465e996ebf56602ec648eba4b6a5029553234184196d42bd2ccfd052994294cae9419053f4a54a9fc8c808e5b1fe86bd2a4ca40a242ce32968969fa834392d4a88c87552a1283254b382a753f3510520a95a78952334f54a3e09941af4a90a541a54c616a52c1416a512ca553e1d29f10648d054ad3c82c7d661026a88cba57aa91d28283fb54854186ac8d2d4aacc254ca7484aa051110e7d5ead512132a5232bd3845aa1c0819cad57a70a5413e7f529665a82f4a5419463270c153a232e9052af4ff050e982a5a48d2d999fb2f47c8c9238292d25a8ccccfd97a8e465058facd4e2542053625b334acbc1c52a5ea3c5252a5e88154882a474f47cfe4f08ad2662748e19681fd52bd294b58c84bdd2958298c12b2d4149225f194b666232633facd630d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block188 : Impossible (0x202004000803000000200000000000000000, 0x82090293fc200008000000000000000000) :=
  checkBlock 9 9 15 0xfebd11ee50a59a97a0993865a752f5ca17a9f23c27cf289276672f0529fe1a054a24b69f051529fd7ae90bd17ae93183191f378b86abf53aa111e0eae9568d223c9b52834a9489275065091f5989d0c20da8f4e91f3fa0d7a052a74be5bcbc2b4b7a294a8f0a13a66e27474a94b741a7c3a49b529c213d74932a513e61419fe2e12f1b94b390955995a6aa32893a4528e9568ad4d9667f09f5b9660daa52f49914b193853a04ca7d7b3504cd3e728ca94b73fa0e1b0514a4c90106541cf4e97284a91f37096833fd7a59888852d2d7a4f95c8f0955ec34023d37593ccb662848a574c5e2a1430506d5b87f4aa64810994a9d282af51212f5993e5d21c82870cb5054f8953fc5c26e5ece60a43c353ab503fa04ffa490172859a64a19e82b5367f2750e09e99354e10d53869284a224cacc47888ab4b33faf45b89b9fe22e54a80ff015bc5e0add (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block189 : Impossible (0x202004000803000000008000000000000000, 0x82090293fc200008200000000000000000) :=
  checkBlock 9 8 18 0xc618d7a27566b11ca2c4e186818d4a8f0e5528e554a7d7ae90c60c70914ae91d31f0bd3194a10a6374874a963e834f96618c112b79ca3274a7cb32320b74eca2a59c852af4466765ba7e6e232a52dc8cace3e838683a52a5ea94e10955b9665297a13e5997b352de1213eb32c4bd28613b86a153e5ea95d270a0e2f0508e89988cdd054a88f0b147912992944c94a835e89526e8f728bd10574912952644e94a4cadc255c24c9624dd7a2f54a9b08129452a6c732de6e1624cd1cb717aa541a3e2e385052f499072c966e6308a9e4b64720a11f30cdd235e911265cb43074b85052d881868953a5caad0f38b9ca1c3170734c84e47380cdd7a70a5b3d4a90d828384a59bc5ce50653c94abd74a0c1c3152f52a82838a95d214b17074af52a5298485329fe9b4f814e463a47941a7c13e8391a5a2f60a9505d308255cae14450537a467f90a9b59ad42033da7a3e26c790839aa3d6216a992b42c62a8f29ea728e83318524c6b10bd9e89693d6301465ca030add3295204133379a89a98502b129212abd56962e1023e7aa79b89ba556f01025af4d54aa0b098b8a5a0c6f48c4457a791318bc244267a9d1c226b17a58b17fa6d66dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block190 : Impossible (0x202004000803000000000000000000000000, 0x82090293fc200008208000000000000000) :=
  checkBlock 8 8 17 0xa707921cb14c93ab323c4e843cd421e6a708549d57b339790d74a7c0da855991e23eb30b73a84ca3d3a9f418e116613e47c266a13f095ba0e2e16e851d2952242dd0ab31d216d7a2549d265660be9d2dd3e8386c14106bd4385ecbd660749525b41af53e0d55ecbc414dab303aaa57a36a7d4e11f439064a93c1bd06b34e91206f2fa7c4fa9cc61d4224924faf51e7e80a93ca7e3a5b97a47cdc11f09a2c162ea10994784394f2f4084cac4892b51f089508ad1c5628f1239ea2218dfe8f91ea75e847ab42252a4cac41125bb38c68ba9dca0be4d542830833689a902831bdfa72a5410e9924ac41ab094a93258a7442498a224f0f65e7f82666a8352e3ea759b742f51e23e2e142875985ea3c47c5c82acc5e85ea3c652b50e2e820cb2bd204e14aa7d3a0c68b93a8704c9d23a5ca3b45d2a106918ed175ea3d62b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block191 : Impossible (0x2004000803000008000000000000000000, 0x2082090293fc200000000000000000000000) :=
  checkBlock 9 9 16 0xff12a0fe8147883106799fca952c340fe7d2c4a129906f90e147e1a047a5f494ead4a72857afd053c95fae54241fef952841be54525e7f96d52033c353abd5a8f916a8f848e9102a517ab57283fd52e543486ad4dd7ea2c13b4f7c8a7be4fe5a891be61a026d26af2f0d58f9fcb58490d7284ead407572d164b2f47486c7dfab31fe53cff58822d1f4f13a9f3fca789d599feb15e821e5a9d4640a19ea96721bab188a33379594712d319168f0b396a9e12b2d07f91a32b358a7a43a7423e967485098c8b2ae9f9e8b188cdc3a85493b2d14396984bd4a92d58a22ff7c9390bd2950653c642d512872720899cad57a4b5f270a540a742be6325aba49788ca051e53821497471195aa0412d2492d1e3fa95064665641c465414297a6359ac61a0956a9632b03cc969d959667f02f49a9d4aa7c4adf21d4635e92b7484ebe446656bd58a3c5886aa542f511799fc2d56214958c457a8f16a4452a9f95829e5a5e94248d3e9501fd3b2b96ac5f33704ead49a6e941222b5222dd4657a2474525a166878cb566b2f84884cad3512b0d04aa3e1a0e14a90f493fd0d4ead42132b4a8709e4d53fc356229559b75fb33 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block192 : Impossible (0x2004000803000000000000000000000000, 0x2082090293fc200008000000000000000000) :=
  checkBlock 9 9 16 0x23c1caa54782f54ee52a62e59ba42951e14b0d23cbd275de5981957a8f84ac420470bbd2bac89d1d31713d5e8f3589d30d9d84eaf43a66e8ccac4e5195e9377091952bbe4a0f339c5c40bbc4452a4d911081a6bbe4b371235ea740e6954c9622c42c49539a64815ea3e12212950a57493288c343a61aff7e85e94a8f2cc9f22227d021fa9b2961a099a1a54e97f84ccacef45d1e610b10b15ea4a994793e7372ad48a8e117b09395de2cc45e3a09b79a05c288c54e53c856a14274838ba228f0991ab093862efd09910aff2048f88b944457a1ff1d2f4f2708bd0f353b851208347af613154a89b0933cacc23c9d98bbc950f3a08ff88d249585ea3c81275de59c64454f24786380b9562dd0f37791e21aa52f4354d70903aa951ee59780fe8f72a94a974820d7a793a42f5fe930e944c249d2568bbf5420a5204d33d0ad409fe479e42f4f29509bc354ae904d98d7a40a24112bd2549a21b3d52a7423d123f88f4e84acae2209d8a9fd2f2224452a449d240a3d7b090749fe1afd137888ff0993391e5ecdd193f817a8f4c9366b3a49544b956a26f0945427dc28ea221feb345dfa0b547c6511729e4354f21fad5274fe13b15425de7f84257aad264a147a55ba8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block193 : Impossible (0x2004000881600000000000000000000000, 0x102917e000000000000000000000000) :=
  checkBlock 9 8 18 0x2255e730266630f4aa2c276127ea3c4389924639a555e4787d0319fcc29521c255f68f5687fc3c3ea1c878fb43d2a8b529e452813e12994389b0991f69a3aa4b0944562274a574a064c426c9958cd44a932b71328c9d2a51162665d116a53e5d207b27cd562133031ed0e9d0793e52a0f6954e9322549d2469958b561e21ea50529e5224cdf2274d58782de83497ea542561a4e91e13b3723e124461eb17d81f2d5879d61d26158a544887da24955890f5ba6c4263e93836c648906592c248b9a840e4a8791a7443d0d328144da48c64e94ea960a830fd52852c64c62c5114782c52a4d98cfd6a93a01f5fea52761ee90feb13bc0f2fb2bd2a1f70d56936639983c8fa23cfe4d8ec19c8f2dcac11e7d2d8f250c674390c869fe3a562578ff569124d98e460fd4a9943e52ad51ca1330f6aa1a47919455deb110e1368b454ef2e90f91a747e891c561a21e651d53aa5418588b191a0a5507547a4613323415069d0f78ca0b0d1019a90982a321123e99c8f1399ea0a8391b549c84cac63287bfe069716e1d30f232f70a574ccca6053449fc7da12971ec4aa327485d849ca8b3183a613230863de06751ec81883749117b8f2531033da2c394f2445237ba651e24af9023e673772a4ae952c48d2e4c936f77f83aa3c970b79284ac5e06849ec3ed2a82884c166a91a0c20a692e9fe8b4ea8410eb14c899a2d231ed4208b74bf54a254759234c9228321c3f52a9babce609543c8c21d127321e0f7093ae0a4a9094d56220a5d295d2834e90520a832548c9012652a82abc809322549975a3226418d2e8921c13b172ea468384ac5aae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block194 : Impossible (0x2004040881200000000000000000000000, 0x102917e400000000000000000000000) :=
  checkBlock 7 7 14 0x26404d3e8f34174a943f5c21332d589112943f65b030fa4cc8e1a12a3e95a4dc8dfe12b0305692b2392ac49922d1e9703ebde3216f1d1d24abe41ee1073374a226d8e9f2750ea1019e95481bdcef16e9536a651e08b7c94a48d329509991bdc11f331259c8a599c8e3a7cba5fea11fa70a322c412d80a228358a64e6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block195 : Impossible (0x2004000881200004000000000000000000, 0x106917e400000000000000000000000) :=
  checkBlock 9 8 16 0x2aef7338879fd361115fbae1b2306d3c8a5748a507952936fb057a94b199a5c092b1414a52c8f27cafe1a12efb030a5ceaa10bf25e1a3f60e77a95fe1167925c9c8973ca9409787bed1275ac5aa631d60fd4cc343fd62f915e797d857a023cc5dce730f20996a8894ed0e1e1325d758415174d262d513252bf6022c406383a94b15f9f5170a0c554a829627bbec828a0c54e94154a8b0b77e9627ba661a2dc5ba2c45cc245821cc29d22cb76ac3c9924a8b9174cbadf22942665a1d53aa111775c14e777a0c5791e1f2752c47b14399b5421d3a5b9622dc36a948f27517054188b02fa2df29d1163e4ea20c36c8d328f509393e4275f220d0e1e54a3fc96be563332720e267529f41ece2528c68b4b823e9d294c24cc3c2c8b14c8fa7c99c50cc61ff3333a5c2654a0674ca95aa0d53e50e589853a8306702f90e86874ea2c3e4e20fd30a750e3e5621b433ac4834ca3d7f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block196 : Impossible (0x2004000881200000000000000000000000, 0x106917e400004000000000000000000) :=
  checkBlock 9 8 14 0x354384385ef194e8495ef1952a0c23c52933197ba8450dc223c9d2841ee754e9ab1992c144143dc721c54b194e88ca74464de1fe6f528654c99d0e0ff43a74ad1aa154ea21d5a5082aa7533194051ebf0754196250897074ccd2e4dbfc9156895ccc4cb541f68b9d5064d90e9d10f439430ad478479bc834ec960a1254ea1c12737a464a4ca3d7f0303a53b1941892ba54213d4e9bcb724e0834ecf64b1782814f47c0c8392a757eeb36be456843507332454a31841a85d68184ea0c1c29d2950681c65ee21a4ec5416d3a06f4793a7f9655b030de1bc3fa64a52443fa3cfa1229910d9a9ee6f0fa37a953a8309d8ab9d624344e6872507ca742726f34a333792809d37be65b538bbac8684ece51992c0c4d9420912c9cd5a206b74ec260aef0e14885ba6ca142874b84285d25f906f94e87fbbc1d27d4b8505f73d41c354a0834eafc11301a19aa4e82766f4341c14122af6a85f94c8313338906974153af98783d8a1478e685041a6d6ed517e20dde107052fdf29d8487497f0d7e8879432d0a54ba1c1bc25e4a48a3d3a52850dde9d5084e9d41b48ca76ae87922a541c1425a8ca1e82c940be48cc532830ff43532fd0d58c9f2714eafe068b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block197 : Impossible (0x2004000881800020000000000000000000, 0x102917e200000000000000000000000) :=
  checkBlock 7 8 13 0x2873711952a3c4954aeb22c09d52c5452a566609f50c9d1616e8b1169d1625b815d4a5b96d068187c5c25c954084d1e69525e975293e458799fdfa3a425d4afd9389f12e4dc52a7d1e83ccdee16f271395296e2c5e73720c52a7c4e493adcb127d329522dd70d01fd62839381c54258d0c4588158a0c25d6295026adc83a1a761e0c2f3040c24fab127ca1047a2c8330a75d6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block198 : Impossible (0x2004000881000120000000000000000000, 0x102917ea00000000000000000000000) :=
  checkBlock 7 7 12 0xc69f39479adc4b8224da4f25cc6bd20a0fef74f8eb4ccf77786d10ef71fceb5ea940e93fb9666072ab4a68723a92ba61e2944cca6bd7bbfc12f057789712e8321d7a9d0224fb393ec995e8a511731be45bbbc438c6bd75b5417b33748f21e4e94580cabd92ba4794b88514a2964ae91e5d61b41b66aad04de4b1156b940694b9fc7b928e2bd02b4c319528de0dead2f49991bbdee8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block199 : Impossible (0x2004000881000028000000000000000000, 0x102917ea00100000000000000000000) :=
  checkBlock 9 9 18 0x35408ccdca7333ce2aa53f40e7338aa9c266e98a9e67ba5427666879055883cd4e58c552af92460f79bc8d4a928e621b231cc1cd2b255894ee50817b80b18c94d02650a5329fe6608496d02650e95291e7f9187b9ec103099988f1edeeb13983fbdd1d06b2685352c8c9e79af43f5aa1193a62b333f54a4cc99bdc445f6fd4a821e818a90f4cd629535499a1ead7c847ac50f07ea055e1a4e958c9439a9dca26f0f07bac50229274a04ff30c9479818666195aa81032cd5aa895895b0912a2054a7b8255031504566e6aa4533a4bdc40c3d62fb10f3d906049848e94ce1e51089232b141612d540a9d7a630bd4e874963253edfe0bd7da1eb17b95e12a18e1272d5c2c65e2733772818d1e2465f492bd7af7031abd025882c5d3257fc3e462c48cbdc1c56229cb140be40b11fbecfe10f408fcf731a54408811f5ee42447bddf60c743125749ee5387af66602f48158cde133379cac8a81d29d8accc20d3b0f7c9ca10f31a14e53555e05140c3c13d0699cbc12f7d974e999bcc8781ab19849fa87893c260a5d10f3f65e79ba502af5e90e029e7a7921c953a6661f7337ec350f03ec662a10e810d29d3fe1ebd040c3ca647b954a8b11e0465631592a3e4602ec256252cbd0612f70974951fead0878caf4ac9197991ea507cc3447a7481294bd8cac421c44ac633099988cccc2748f91814a8f2cc6666ad013a5ec64a26ac8e4a84931038a3e4b1999ac5eeef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block200 : Impossible (0x2024000881000020000000000000000000, 0x102917ea00108000000000000000000) :=
  checkBlock 8 7 13 0x1621e6a52c52a7cc543f52a0a529c556221b1583a7c3e61227c2831586a94f221a13186c1e2a4ca952a8b24617a107177c9352a27d621e6811cd0d3c8409339bbe4205060e72352d339baf61244488af5177eabc1bcc63844aa7414a8b3184be334b3f44ec5506818b829d1658ccc4598c22d6e5884a9627d408b14ea0df252c232574588b4a88aabd62835ec3c0f27f2bd021339b9953e4e9aa2564ad2a2b4a54fccc14a514fa0e1a46457cad7af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block201 : Impossible (0x2004000881000020000000000000000000, 0x2102917ea00108000000000000000000) :=
  checkBlock 9 8 16 0x22ee91e41d2a52f62a729fc07d86cbd7a048ac4fb170355165b9765e18dd2bd849caaf0993e9aa1027d3555e4e93e45ce53bc729aa77a1a4f5283e62e8108698c81274fa529aaef27d62eb0a54f80ff374cc7b3e94ab177bdc117335396245d4a0ff3307bb951756842a2d4e530e57e895579622bd4e5698d0215a7f14e56be48b0a622a7f5692358843a2d4ee57f83189545cd4386a62f49945b944288b5b9c218d62f904c94a8b3948caf4ba132a52f4e13e52a15e3fa547d2f563171192e9d27083a4deaf4a8b752837abc116b722ab148941464b1579f46d7c82c49e6309e4dcb7170a574a2caf7289128aeb0c60ca8cac4953a4fa53abc212fd2b84f089a2bf4a574a2d7a811022321b459749028b5292a1fd620b126c5c8b7c827a048711629c8b7490ea52c57a9d41c3c45816e6d398fe9d2b5f22c47cab55e08b2bd026348e1e13991bbd0d7b83e5e6a71e6b716e79abc1cd2a1e68157912246ef45d6e254ef58b5409a7b39891bbd0f49d175b8953bd629d1199ba46465de8ba95d62942be824584aabe2e8114af70a5459de036cde4ef3102ef07b9384094e4679c354e0939ce3a57d4e2eeb3c829d22f914ebd27c2457a4ea2c7f13e27ce6214b16a85b916812257aaf08b4e84f55f094e50206531c24899a85ba14bd20445a75f21f29516e85294378516124d5e94a8108b5394a9d8bc3c528a577a1af712a2f48b8279857a8107b9bc3440827a0516d557877c244bcc237c5d621ab172330d11784af4a28819bbe4459e54e232ef45c74a749c845ba64e465e70d52bad0705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block202 : Impossible (0x2004200881000000200000000000000000, 0x102917e200020000000000000000000) :=
  checkBlock 9 8 18 0x99a3c74a8413b2f8c92f08f869e486cb5195a82068a47a1ab50c63f92786a960a8304eaf5e61058bad51ee702948eaf5e642cdd0f82881a3c479aaa550839881295e73740d0f5a81ca8508172a1e668294c8f027a1d052566af373852c3c8f1ca86ad41ccba2b840c34f979881479e48185ebe43ccae479e64e3548110a570ae8f0a58685e9e5f2f39bc1411e851f29d3a89d40884a0445d03052857a4142e93f1739482c354ae94188308388ad519415de43ce721e73a543e4751030f41942e904394c7b9b84ec3e0602061b1949cdb377983a6629ac9c2049f371e5070538a9c5e9050a182c0daa05ab966e631ca16a9f295024145ea54a1295aa83978a10d58782ea84a782c0cf62844363e6f13e0a58cc7e1a4bdaa8339de6af20623c953cd3a1d2955290511221d054e94e7303f57b1d9ba4ef310f5390f4a8a1a760b035aadc23d3a08f4ac9c1f32593a76062649513e12d328318cb721a0d64d405321bc4ca3c4cbf53b035a89524f0327542bf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block203 : Impossible (0x2004200881000000020000000000000000, 0x102917e200020200000000000000000) :=
  checkBlock 9 8 18 0x9539d144ac3412ce23d8e609796ddf3548d1e22e91c260a2873573a7405f3290d1e222e573a6491882984414c29d73af4a12942c65a8ca0a0e681175de46499729255e8b107392a649788f1cdde21d0581c645ec253a4641e63282a4e8109e93a944648cc45627b9394654b3b86942b50f93a66e162b5868871d223287ba5057c94b170874790586c0c9e852c8e0a6a90eef3683bdaa9126426481a1e76531197ca06f3132465f287874ccc93c3c43562b511f058b81e6334b2470577858a3d0527606670874e912112b51f49d3391f11f86c0de673408e9040ced62890d587a64a109958a968284ec14a174c5c2730548e1b031aa0819da24a12756a0f32382bbd7a069829d258a14a51038c9278290574a744f0851628fab836b949e0b593a3c1f30593a3ef339d14295d247d2d25a1e4a58cac56a919273e60b0d4fa9c16a955e874ac5ca05ece4c613e2e910673a474b94f9318f91f2673a62e950795aa7d03408b12f481048d7a6310533a056a952943cc3dc7d6a8ba7e1a4c41b613031023ebe484af4414c237a8420abd9c84157a63205f214b3912581a2ef93787522f0f39cfa956aabc13d4a4e831ce444532b12741119da649eb54a89518df20c67d04752ab54c882c9d1f23f1952c340df4f36a1a19d624a8474db19424955aa760608586838c647cc253a13a5f4cac44264a1ef3314a4663e7bced2786ad53ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block204 : Impossible (0x2004200881000000000000000000000000, 0x102917e200020220000000000000000) :=
  checkBlock 9 10 15 0xef47adc21d3a1de5ba3d0a4484e9350211e7522e24e671628f3cdf244a152a2469f074c8cea15af340a541e6814a912bd3ca9c0959a985172651e1e57a1051054ec266a9f1531629923ca6e50892991f79a2ebd53b9c2f5fa1b443a64b14785eb9d2f3cc1c5024390d0d240c9646ad077c96460872564a86c8d3221b1112786c8d628f4f89f08faf84ce7b23869cb1111e449234f92a27421d3aad254891e4e740c141115bc35123cd114a881a1a8f3cd3e13f1172ac427d0e4e52a20443add12bd53ad411ea15b81fdf28f16a9501627d9bad50222ed550abc5f8e72fcb547a7cc608113a2750277845df2854a9bd4ea196f050de2c5ca2057a255258b853ac56ea18255cae74fad4e63544a893a1e8153824a952253a57adc2053a2241e64f3909ec9ce6f94aa9cdf0509537823e0a6d2f53a2ddaaa124e12ab747a1e29cb70915794e6f0af29e4b0f40853c9d1f2de1ab58187f0d5489ce50abc0f3274a89d8189ca5440af440a1b035a94273a9c2d81cd4f357397e0b6b511f53b9cbf40a7de67b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block205 : Impossible (0x2204000881000000200000000000000000, 0x122917e200020000000000000000000) :=
  checkBlock 9 8 15 0xd552c9d1f0af6ac3c1c31f43d024b61ab50d55281e71999a5ad55796a05aa3d068110f3dbfd4e0e193bf445daaa111f4094186ad4272af6ac3e7a7906d5283fddea54b8204a6ff0b7869fe4e42de328110aff87ad54e0f6a70ef52b549d50a1c7f8f95787fa4e634b96e0969be1a7fadc27498bfc97a5af43c932e15a87b14a5a94e972dc5a8e14b96e9d079528e125d5e5bb561e9509f06d57a94bd4183e63e92c3c3682bc7de633a0d4e0a5c5cdaa71199a96ebd0e1528a55a8102bd2d4a593a0d4f534781656a8309117a4fad4baa725c2d512b704fa0e6a378955b83e52a6f20d221bcb75aa3c16f253be329c847d071953a953a11f2da9cb714e952f43ce3e0479be4f39384daa516e12e954642de728ca0d4a1414d63e5b53d5c15e97042a0d4a5b8df279ca328fad61a12a0f94aa44ef47adc9287cc3d424b84ad6ef93852aaf6ac147c9322551e11931a3a876a93a13b4321a4e84fa051f0508f359fe408479ac47a763284a021ff317ea656a2d493c34fd095268eaff06f2046d5aa3c3487d40882c3cce37820a9137c9d1e24a997ea756ebf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block206 : Impossible (0x2004000881000000200000000000000000, 0x20122917e200020000000000000000000) :=
  checkBlock 9 8 16 0x20d4a10d83a0c8f4f88f5381070d2f54a5a98c31a9d2a5fccc418a7141868e640a0cf22670d1cd2aaf2660e6af4cdf225caf011297a4cce5f112dd7b09013e52d26ba106a52d49529d2f338891d01e68a05398cf29786cce232f0b7a595e955ea2efd15e29cc60a78cb5416ed517e9da1cc441841a9cf22657e818b8d5041cbe124292aa7106af2741026a9ad06b77c88cd2c294c6971022054e112634b9e48891552e620d54198d2e955ec3c09557bedf23e47dc44b7106464795392e815e843bbcbd254e903a632715396ef94e817b1940a9cb51195ea9412ebd4096e4bc8152abe1a1deb501ab1940cbcba738e774a9c132b57783be32831de8714ee999a5cb702866b375382460a50a9df213a53a0c2833735883102a782ad4a10142e94166f354fb9d7b2725e12741849cc6bd53c140838ca9d7ae94088ca5c49d4f056aabe1229488c34b514e21ab59784454f332bc4d54e52b9c43622b54aaf5faf3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block207 : Impossible (0x2004000881000000000000000000000000, 0x122917e200020200000000000000000) :=
  checkBlock 9 10 16 0xfd0793388ca455e204d51c245502af4ac3c9c84fc656209f88a5c88a2e97abdfa08ca0666630a5a9abc4ce320a3338892f2d54a9f7bc3412e2227f4fac66624b17578971334093eaf8486306a98e5a99a5ea70958babc9b92f4b62eb787be407cac51f1507cc265e58a1a9f9982d53e7320412527a46a64fc2443666fd578a9a2f4b06ac5d2ab722e1338cd4d028aabc0a59ba04d531a5e1ebd09ba056a16a8116a5eb9c7396a734f8205df094540a184cad3e0ad15ab19b9ab097c82866f090e7110fd4a92b53a057b274b84b8a77ca0440a7c4fc344bd27409056ac242f50d97bf55e2d45b0952760a10537ad4e6a702460a81379aa50abc4661a255aa978182d562970ef8c9f6f907dbe53e7796e0a73ca5caf40af414e9f2685a85e963338c9197ca5dde9d00b18ca048ca95de972bc3ed2e5a8fe9f99c3413b274282be5f1509f14e9d82943277c858a5c09731a049f999aaaf20a5a816a9939a7cb79b820a5acdcba9f29d3b275e89d05ead49d9984d57a2d5033710e2f563338ca229777c245295e5f911868a9ad44356b2f5ebf448a623e63e20b275a97e1331d54a6d0bf489327d0a78296ebd8c94111d5ac6413319a7afd058690d01026199ac63282877c656a9f0a55aa32424f91353696b1f2960aa71154650e08126ccd3e2041c502a5338b58fafd3a47c0b14097b3377c648fabd05119a788ca0562bf6ac0d06f3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block208 : Impossible (0x2014200801800000000000000000000000, 0x10291fe000000000000000000000000) :=
  checkBlock 9 7 15 0xfa811113ec3441896c7d669d0813a88f14524b1949d064652512f23d072769aa46984c8dc1bda72740d06488eab34ea7c22cb30f645882c3566953f8d311627c43a2da659847a6c8b81c1426e6ef30fe4940d66f9386554b4d0320a8f45861125424de8b2447d59a653ab7041a05220a932a0d3a12a910c648e068347847cb4a2a5b0d0a99ba5a21a9b206832551e7d080cd55221a8359a7532032c8cc7372049e9232470547902952b48fa4620c4cace5e79a7612b111e8683f935024f84dc0c41a7d3a1ec1d4f68f27486857632b14793a83106137034e857a3c23da67f31d04fa0fe8726c96a54a9043ce67a12d80c1431a1cfe6d12318cad3fa042b4fe819a648c2b672939fe0a439372a72740cea8f2ec34c48cd3a9cb4da549274f88306b9ba1c750839ba4f05136812a49f81a764a1527508c9fcda810a13a8929ac4067337968fa8f1e69c826de63193495309395dc3423da641a7532a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block209 : Impossible (0xa014000801800000000000000000000000, 0x12291fe000000000000000000000000) :=
  checkBlock 9 8 15 0x8109996aa4bb116464939768f3fd26ad04ccdcca2642130526a048f9e8992128f1f6ff9685d1f6ff12212254a0c40d26af8ca04213234d8af1fd268f3e81fd66813ecbb1768f56887091a0d0ebb2cc22e5b2ce5e22a7147a4d3ab111706d69a65265095209b41a047facd62132b102ccff3d268fa49a0422d2643bfc265a60d34c9b517499168f4a84b52f1b4b69306d9e9274bd028b03fc5c81a2cdb05081b4d261ac6545a648720645d0349854a64fb6990545a3d3ab711e4e84653ae969849bfc8f2548109cc0d0e3aa7682139a9a833d1a609a40c6d82d4d1e25f4950dff2d206106a95d9269d4c840ac42062a8ca0a9d4b42b5c240d3a932ee2e17743069d4d1e093a4953a1cb5fe6325f177da94206b72bd1641418df62553245a843592ea503a9ecfa1f4459ed324b497a2e12af4988b2129512a9912d4ca2ea50e24188724d1610547a4d2a9d5d89d0499f49d4ca0c4582ccf49d3ea542dd2a4c93b170a1cb52a5d8994ec2566d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block210 : Impossible (0x2014000a01800000000000000000000000, 0x80012291fe000000000000000000000000) :=
  checkBlock 8 8 16 0x9959b84a1036a4d3254adc5152d4c836932a14f8b30185328f92a46b73f849d3e6d1fc1326d47a85265da5481893a64478654c8ea8b06f928f323e2a8196c23c8396a066d106b32453e13e2544a9b41c49537a45172740c127378cbcc3586f092d1491379946b458fa3fa648720610148c9e0a10e6b0d28b0164de9145c9c48c0d328f5ba744de4a0937f91f258184de5f1941c1f470a3e5efb05dbfe9213c4192643a7537a58df2504fa4d1e27c4fa4d3a24c499054ec95d32709ba66329389389924cd68f08f9ba0a9d01d4ce8726a8f24ebaff92c0cda020ea64f92a3c08f4ace4e192cdc86c1c7d84de4a7993d2a43419c8f3ecdcc7153f89f07faecda06f4e94d3f250959d83aa5d3efb2645b8f64352608f4e9266f2eea613a934fc9c13b0521c29a7c9592832c9447a04834cc0d22a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block211 : Impossible (0x2014000801800000000000000000000000, 0x80012293fe000000000000000000000000) :=
  checkBlock 9 8 17 0xb30fb47ac424e4a7da944f96216e834587dac43ee1a930935b93e8b4884dc8c3a61a4e8952756eb304eac4a5299023ed1e45d6e933fc9c4784088f4ac5d6225a435231752abc21afb095869fead0489d64a7da75621d30d3fd4abb01069da29224d23cad5887f6a84e9aa9308b49859add3a6aa44498c64789b91e932cd6e24c4eacdaa7f93820c930c69547ac47996624f2d4149149b555e1ec20d2a59a74ad020a7f498f6952665a1069912a874eb55770903ea6d625b827d629b52858927371627d47827d265dc94499f48b7f849a841764b98e4aa56a92d096c5d4a9d14a2b6120a14666e8f13792a2e9d7481866e4ee5b257f8e957a4c3fd264384384ecb54a5792b2512643a65aabb075052c952a20aa574a4cbb47899011f5d9dc952621d76a57f927136990ff49821d328bcb576a52ddab693688ba6c9322c459768f0b708c9f5024fa6c8f588ea1625b9f527371358c83cd6e9b27c8324ca59b84ca945b91e9b14abb24c8ba984dd0647ac4a501f51e9b9badc9f045adc992691e5299e7a2dc09982a2c9b5b94b370bb588a54988b4f8829b4995bc9424b394f60ae993a742c536439264583ea4c992cc8b09952ce44d516e90b73e826d02598fa5716e6d14323a653b251abfc52841536b72953a3a879abc82a045796e8b4988f12ea51172665a4592a9d5db552303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block212 : Impossible (0x2204000801830000000000000000000000, 0x110291fe000000000000000000000000) :=
  checkBlock 7 6 13 0x2141e5fe872990697143378a6bb13a4c87d4d854c350e7b99c4396e3389325c83133016ac3c27456ba4dd4066a8ca820a613e6b21d328bc6d0d1f67a13a9f106b793a441f5063a64e8f8379063393441aed3aeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block213 : Impossible (0x2204000801810000000000000000000000, 0x110291fe020000000000000000000000) :=
  checkBlock 9 8 18 0x14b171094f92b1b35413a9f2d95e4b9090ce9d2a42a4c29f25d022327d27d4b3304e96e531f5029106384825e37370e932a9474add3e115a7cec18e6f0940ad44a884a54914084cc741526f12a9932b7415319409f448c91ba52d26818632813ecdd1e0e267011e618c96e9e93a7c9504fcf4caa94e849d32950d6b523f1903e96a812a632f304ed066e9396ae986bac27479298fa15a6e9a43ea1cc223cb78786a94c7d488714b821e8f358e2851f55e4246a830a16125b084a04851f499318deaf4a8185352550a8f08f7b8799a41599bc953b26f173dd0a8f08ac664a79a2e37a129d3fcb73313a914fa4c294c21e67b9853a08f529aa633cd2e06131a3cf35789d2944796e7d87884883749f48ca74d5488dd2742dc43c3e327d1199bccc1195b9f66f09758436668740448c5c4ead47d03560267418fa991aa4150224c2d4df25102b735506204f3266d531c252a045e3686a94b6489d6792543c87fa1c1d2a52d8f216f3186a0cca1373fcb6791c41c693252dd1eb54f823e2ea505364b373fcce14a490926f3fc4ea1d1e26f4d3ce1a2333723c23d0d274ce6f3fdee05b4790331092cdcff2da953f3303a51e67439ff0f03a51f2799bad529b11b9887510d319268308732c053211e8724c0c32543a744de4a1f52d99922d546e121330d0fa262a54e9bd1b03a4ca6f3fd1b3e874c340fb0d24e9d999bd1b41a6c4c81064d4350a3e84c99d3b330fa6e886ba64eeb37a3ca783e919748e97f99e664cdd6143308fa9d099258fa8f87a1d52bb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block214 : Impossible (0x2204000c01800000000000000000000000, 0x110291fe010000000000000000000000) :=
  checkBlock 9 9 15 0x4ec7f93b0f2440f2635283c9426f8eccc1f53a10663528a54083ea756624c30a94a12ccbb3cc943fd0f21e9d2457643d6e408489ff2543c415661e5425313ab749a2c0daaf928970da50cf2b303ecf55e912852607d92a6c8706d3c8fa4990f43a5445a1e3e9221f48da2c8f24cdaaf030cb5053694387acd762cc8b21e0da9143d77054ea645089b08f5d925126dd59a647f89921d76a522e23c875d96649a74da10e9d2942850e2054b370a541879abca54991614a579b457a066e13b518b8e66649440bfc9907fa1c4ca4d3a52aec26427adc874e95e50a2c142274996ebfe865bace1f190dd4393224406f5d9e53649a655e092a65366b09948a4c21e3641aed4a13a830309e54a09b3cabd32bb24d2a10e1228724d769d07e9bd32af1194eadd160794a9432509387ccd171163f50f27a6567011221014d9169910524f2d47d191ca4d5e1323eaec9324e20aaf499b566126b3132264875dccc93824e4e8b5da453b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block215 : Impossible (0x2204000801800000000000000000000000, 0x110295fe010000000000000000000000) :=
  checkBlock 9 9 16 0x6136d0c29843d0cc20e20da4e9c4a73b4f92a464464da09da0cee62614796c97092c6cfa4786d24b333096a23c0f7929b49fa186d4796d264943a52599cec998103438c9f4e992a1cb54ea6c0de3e9ac12e6b8da750e10e276365b4f92523643a74750610c2a99281be324d4c9ad1e2144c9ad26d310a0da8533a36185264b830a546d07e9844aa66629b0914a8db1b43aec2327537a1215a5b8b9171173aa050d0fd8b96a9d8e8eb2444ec24b58285ac6c232d39b86b152832bc978d9d50d08fabe1a9316a1a6a94191f45c3a8be9f25d6649a753216b1b1338b8af40899137989d27ec5e3610699699d415e6f2327da79329326e232749f5361f4b509cad51725c642d517acba5060fa69932871bd260be870914c96a2d46f3888cad49969a0c9b40874a1c6725c8ba6cd35491508c93d07171bc4384e69f193a50635ad53e9d52bcc13f378b84966e7fa1c2331b23e4a102a94ca0da675823b0169c6d661198eaa40ba3689b995417ecc52a9911e75a7d1620a1850286a1440a544aa8484882cdc47c5cff42a7c26f094f83e95c8323d32d30954c93e8b4987d254438eb378fa1fb1721d163f56a04962e8b26c3cb540822d1f0f28250bf4eb1d11e09bd0662fd1013a84b6363b37a3d163aca0832cc5fa8b24d669904dbac34d2637a045a9378ca1274836a6d0221e654ca2c9a4dc8bc644e66e93c241b516750751bd169947c140b5409527d438244b59ba1f3b478570b59c9d27d0e92da1c1253ec3cb6814da953ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block216 : Impossible (0x6004000801800004000000000000000000, 0x2110291fe000000000000000000000000) :=
  checkBlock 8 8 16 0x21d76ff5296e45441a46b54b5626a85da9449adc5295ed52c6222bc49dfa932c5c206d498339f47b5da947983ea74a5699d6b725a22d5e5bb567259030a4c24cfa7daec18df637a2e4552630bcd4a20c9b236d308b7ea4c9f7089b222933841167f3d926b303dbccfe4189ec45fa17641927397ba95aa791aa0c68b3cc88ad47980df1b27bcd06083378f64f18447d178d9d6f34da9445d06b73f8a098430a2cb72bc2bdaaf7498fd1331fe360c31b021cc31b36820d66617e9950598b55761fc4b662bb2828296a20c932ccbb88bdc4d4ca8296a0c242ad622eb58a644d511106b73f97613111b98a6d15445e67f0f219d0ebb5284dc6c456763f51b4da948770915042cccde2666a07f37c6dc20eb319bc993ee22654b562a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block217 : Impossible (0x6004000801800000020000000000000000, 0x2110291fe000004000000000000000000) :=
  checkBlock 8 8 14 0x34ceb4096a9d2222cc2ea7c27485279fe3621417d669d2d5d699037a2e4b0c6eb3f5153f89745422f519aaa43a5d608137c64a93a5a69f4ea9425a3caed3225a99548a927d0a46c454df17037936361f62af308569a4c0df1b8b87d4381bcfe7ec6d32bb52b842a4b33fadc3dd15a08eb5a85aa5c136af79c6c18d26f70a531bae320de9d45c0beaf31a2e5b9f5d2070c66671508ca4e661956a4cbdc464e9072999d9193a53a5284093a611d32723296842a3cf331ced6aeb4f89d1fc194fea50a54b88ba94fef31331fcdebb1177485da1423cfe7d70c5499bdc26423e32749f499a94c6133194fbad520fe9311999a7c18d3e6f2447b81c9773b759225ba64123114c9267d2320cb35548fe105759523f9bdd29d59ac4465625d85da647f59841e6299295fa26deed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block218 : Impossible (0x800006004000801800000000000000000000000, 0x2110291fe000004020000000000000000) :=
  checkBlock 8 8 17 0x2d4c68f589e6eb04ebac2329d589c26accc3ce37172c93216f390b13ca2ea0d243f88dac4b775a2a7bc649a9b12f3a5621f418cfab1265ee4ba4c48831a1c8f13a7d5296e063438f647a956ad30799f53211b70ccc6345c1fe36465d6f3528ff111308faa52751758887022f1b19e669b5291e4c5114cb844d8274768ba3c7f378e92671b3ad0eb15d87084798cfaa52dda6a90f349823d6ab1023d634137a4dee1e6a53842053ab569a7c265fa2a49d21da60997eabdaa8b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block219 : Impossible (0x6004000801800000000000000000000000, 0x8000002110291fe000004020000000000000000) :=
  checkBlock 9 7 17 0x3cc9309d43926d309352a7c6aa2c4f9353567217739444f34c99424dd216e652c53a6aa32b3052a4d3e06142ac4d50ba4ea64b55982653ab7458eb09d52b4cb50bb7d8b14e94aa916e8b4784c9ec7b9a6930f725cf65b93a9f2a46a96e69a2c2dd6a2c57627d2645852adc52b85a68f0bb7093e5b82c636816a843902b13f4eb24d4a052c6502b122d3a1ee9f5a8e1116d527cb72c40ce4bccd625da94205624994a9d0b14fad60e9b2c834d2622e7f79a94528bb24c205262054ad330b843dd2675976184184ff1b3dceb59ac55a1327b1ee69a4c162b5758a549a7ca90d35b8af6aa2c2c4f60c6f734d2625d5213ab7355167d05a98d62354b7275160749bd62a95d810ab17ba05264b45493a2754ab713e54b85a68f22a3ee3a22daa4cc3ce9a177336a84fac65f1b3acf78c92704c9e7479984ca049f91c6c295e61527d49c1e51eb558bac2667d2d562f7889190bb2b93f3345c45cfef31aafd70a6c2656e3ad623a53a7084cc6daa1d6f3037a64b18db549d4d96a23ab70fed512650562799ab111524c8997e9a6e13eacc9a1aa8b13ef308b7e9ee9313a15333152fb52b4c264f64b831bdcd349843aec9754869b85167d1a645c69a4cbb52842a4c4f893bf52d49985c21197ba4ceb2ed62ad13224d6e4b51909740935622369945c8c89ab14e82c5331b6a84e926b7232b104d4c926589a6e1354fa0c249b849691b444e13a5199983cc562eb156accbf49 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block220 : Impossible (0x82004000801a00000000000000000000000, 0x42110291fe000000000000000000000000) :=
  checkBlock 8 8 14 0x2873312a54836aa45d52c6c598b31017ea366f4191b5290e20b0941d269d1f68091e1742ec6c934c849a74a1cdc13773975071b84843a748f07f11e4e8fe833790e31d3d5221c195323f9bc10a418dcde9d59ac450cfd1fa990834c90e8f5496626405295cfe9b1628f22ca621c0ca993e9ba439bc0da3f95f3d3783a9fd0f0fa32bf4aea541aa43f83ea6d62525254cace36e1026cc6af20d323d818cda99052c6e921faa54cc04286b131831ac48741c252a2644cc24fd058a561243c4ac24e14c9942124591e4e878f20939bcdb1b24efd1070f4c9ed66d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block221 : Impossible (0x82004000801800000000000000000000000, 0x42110291fe200000000000000000000000) :=
  checkBlock 9 8 17 0x5286e953151c2872dd629b0b11e5c20fa854553a41448826d2d3a8aadc11530d148eb140a4c1c31b236f343c195ba5293ab14d9150ad42830ab49d8aac4e1079748b784c9c4664a23d6213a715bc3d2606a98d625286aa642fac49d2d452932b78da0c10a99708833cc3550679a654a58a6c1861205d84cf62a709093f4424995b856bf5c28f9383851eb12942c49947884a74bab787a4d2a14a9d0b75884b4969d528708ea4f4cc6c5283f5e683ccc134ae4a9ba3786e95c13326cf4dea52c5064c4296632d10e30cdde71b70a6d52037bf47eaa636870e93f43f4a70f4e84ec7436c1636b714341e661d3274e87d0ba9d2441f536798dac41fa65848fd50850c3c3752b09428950202452ca54858dd240dd809ec814a9622dd3b0993b55667f1022660e47884a048f93a364247487e974fe424fd59a748f1662ccfe498475034b2a420a7f269fa931053f4feb34ec3c20b0120a3f552489fc828653788e9d59c6d6e037a6636b327c5485486f7ec6d6625493ad5327f1253a55a937088c9327f136b70f21bd322dc1fa5d3dc9c3da849b3f9194253ab36aa2c06f52a0de60f71b1421fa8b4cb556626c1c31b4dbcc0e73d9531b79a940c27b79906458650fd509ed66d53f82674326af3416123f50947b9c3d85b1ed05568e98a83a55b0f0ad3f61e8aa551ee14988303a64e633ea6c0978f741879f4ba932361cf1b25ad5848849bc16a83329aa634d80c3372ec24265c28f49a540409f636f341aa562af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block222 : Impossible (0x400002004000801820000000000000000000000, 0x842110291fe000000000000000000000000) :=
  checkBlock 9 9 15 0x13a4be12eb1fa0fd4ea5e36042a7e3675037a153e9d75a6426745409761d2ff7e812a85378c29d4fb9c7e86eb4c20c8b4c952fd3a822dce751fd0226454bf4e71fad37f875bcc39cd222d528c9d4698375d6f31b90973a043ae320e749ca29584c1434d024286f0da690d6165d632a1e850374ca7593bf51649a653ab702ddba37622991ba121070937576748f70ea46d0e328fabb7f88510e37456c252a5499c214374b2952a4c67f03fe9254b74c284a5d0225cf73ac8d849cde4fa0e1212e4fa1427cca42952834ca76371194253ee706f49837a4cfa3a87d1d6e72449341aed3ab10375328b4e8f33f81fd2e8508799a549d0fa4666612d9ca3261274da995d850d26991424a8a115e9325e66126a125c959283eac49325d32632660fa971269d3483ea149d8c832a5b3909d3ec65014caee1e13a80a54106614a836a75ba50893b7602997e836a641b5323e825abb32a1cb7264934a9847ec042561e254132671fe9b233eac48d92724f2d43c0c3335da1f194ca7612d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block223 : Impossible (0x2004000801820000000000000000000000, 0x4000842110291fe000000000000000000000000) :=
  checkBlock 9 9 17 0x111098b7622991520fe1faa9459d62211d8087ea2dba8c9d532b706b4b812a57309fc977e869aa4915d8d34f820cba57037b4e5a22c7b25dba7504d2baed32e104bb85321fc7b4a86f56ac412a671321fc4c8fe8b26ade1e0e949ccc6ea6446532b5266b17b8254feb73cc2826ec464e8eac5d615f153ac1524d28adcf309f568eb13e48ab6321f5bab11250c2b5464970b592a32dd7bb868a12e990dd458953fadc1a6dd268fee110a15a793f8374c28497d2eb18da04222fd99825afd2449e751320fa6ec44498ea992692f7ec3c1b49108145c3cfd3ab4d6e0185332d92ccc1bd320d6873f52e12ead25a995dc6c25e228c825c8b6ea64ad2465a2542792e997e83aa6576d31199281ba695692b2506992a324b9f526464494c21848da5ceadd4cbddc24447086e9849943c6c3a8dd4c90f0f2820ad2fa1c7b8d87b87aec09f56c96869987d2ed2606ea661e4893cf6f758bfc1fabb4988ebf4213412a952eb4c9412328103f964de2a41fae993b9d163e9d412737bad3e1093f64e8c9651621424eeb43ce725afd2c89a8b1f4938ea656e28b190837592e3f8fa0fa9326c835dcec13cde3ad3e4b8fe7506b428fa41837a0d529958a742c50e0bb43a2c1fcfab14d81fc1fdbb113e85b93410e5d3d9febb45964494f6794a83fadc5d9d53a09e938269d55e101369ed766f0af3aa043a93a04ed3ea7454cd764bbfd3225a49e028525a952c40968b20cb29d12a1fd624e891d15324f2361bb012c64e7b849271ba7d03fc6e96384a79d64e0dd989d488a1d768b1273d9e488a4f091333aa742ec385764bbfe3612a7993a65fad5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block224 : Impossible (0x2004000801800000000000000000000000, 0x842110291fe020000000000000000000000) :=
  checkBlock 9 8 16 0x7ea764e9309d589091071b79a5c308496728c9bd264744ccb6ad1029710982a74911ba9b58bdc1b54a2328b20c41bcc79adcea7b874a14264f61bd0a3095a8f20562232038cccc3194242fa6562834ebac308ad3a93a2933349672273258c84be661ed327513908156c66664ca75e622c8d9fa2451669122e9023e4edd45a647e830a161245a4c37827a64414b21d420251939bc4f4ca3cfd459264aa756ed30ce4b887c8d337b90746c494993e891c6d0f43a6d7624a6b18c1adee8f25c2751e9f6988cbac97b4c7e88cc6c27d0680a7666a54243f52e14a7f27e361f4fd274dd7587f4d82327d4193e7512e1d5069d69a65e60653abac8d84ea7dd60838d9ff335da95ce0753e93a8b08f6e8992547d1028b06d43d0643a94ea0a53ea3c87032a668a27dd68789947a2d3ad35b83a88106140a3cc67d03e98d1e46d2add274265ba1ba99425194ea7c0eb6e9bd321fceb43d0e1f4375030f1099ba1e47bacc626450dd643ceb4798cff275ee3ad3e9b109202dd1f4993283747da99bc0faff4a90a6ea1c994789907b9bea68326c21906874eaed62a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block225 : Impossible (0x2004100a01080000000000000000000000, 0x10291fe800000000000000000000000) :=
  checkBlock 9 9 16 0x22422d1f0308908f849d6a78caa4435127e8fd30a5421e812855202cd02a5984bb7ea4e8a9d52a0254eb4137cec1b64e8acac93c353b1d0a7868049907273a9b53e8f206035a3cdaa72d64f0d4a82452a6f1664aa7c8f24c495670f0409349508175a9cb593c34255164354e8796a47d253a8a094e4d40c0d3b050514641068f21e32a9539420a740827cda8ac9d1f4d22a414a888f82a9d1593c352a10f5391ebb2068aa4ef31664a80df074a97516116712444f64693a054e92c153af9043a0c439f64a1e6831d43aa55165a8455037e9d445919415f213f3707d87827cdd3e8b81a9d02103299b449e5681a0a8b1f27f2d4053419b64e7e836a1df249c36875458b73743e06a747847672eb23291c540a2953e85123e831058fa5516bb0917990e06d28a54454fe4790e8b3587ed049cc650213e23e4d45c9c4f88b20e3f0382a9e1a0fe45cec1fd16f311540840c655243d157ca068702d4db03434a99d82565b929b50e4590308b93c960a8f0409f50e1c60a13e5b0b579a2c87416062046d0e30524ef37ca9d3aa5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block226 : Impossible (0x2404000a01080000000000000000000000, 0x11291fe800000000000000000000000) :=
  checkBlock 9 9 20 0x20c449ceb30bb134da08939e567ca1566a711f3f8376128526566264f953a7c4c8b3448838931cd332709ea9c26a544aaf533394644f842c3cfb4cc265611926a9c10a4d9ea55f28117a37424602bd4ca320919067a40a9c48c9f9ea544f64ea51014c94abd7c851e12752f4f90da2ed2a3a90699016e12733693e246f94aa1e4ca9e061ba4cc9c29d0a27b0909e45976994acac09390471369454e14e1fd333d123538874c9b52af903fa55f2958894faf68a8f1124a832a644ca2444a5516037ce51e591ce890811d68f194e644a653e0e745a252529c05d489cc8922c6e994656641c225e72743c968bd4483fa1e4d5992a08b5994f272568b39466562f411f3992836a3d4e9922427d4e116a78fc66063ec28e6d27e5a12b3792653d16591c41cc8b2ca4445bae4e24607251074588b5e88b27d33010839fc919290f04bcae59ada024d458759bc97a2d32b320687a4e4c9414e4e212728a028c99449cda4f91e71a2a9c938b0cf54e9693d7d92d9281bd1e0de4b45c9d2583a55f29d09d92820e4a1948953a7c8face3208373a7c11e9f9ea5427d0613f3d4aaf61205ad1e729f464a382054e4a934bb84a5b1f81c6c7589f2544bd3efb12f2ea9c40ad64e8189f0934fa0c23a7f4f93a950830ca9f2697645848a0d2a1fd3a20e952750224e8b5ea267214a4e9f671075a7d0338a24b32068302892e3681a9e322472d01bc8f83a553a5d845a1422c8f1bc499b4914aa74a57d8950731c4a222d3a12f27d0a514a94a12f35d5d026d013a7336d3d1e07126a14a52553eeb10a9153c9df30d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block227 : Impossible (0x2004000a01080004000000000000000000, 0x4011291fe800000000000000000000000) :=
  checkBlock 9 8 16 0x1533d044a726fa08895382454e7d3f61207f43e721fd6a6e9663a811fe329ba1ac3593c8b4787f4f821efd4387e99c7f49a041d46f458510da8735a3e562a427d06185fb350fd21e37d04dd33a047e8751ad164fbfd66131459060de8321e36650fd3396a810499766143836cc516ff08b279068f81a643fc329fe8720c7b5d8fe087869fe20c8754aeca701ad1e40cac53c0e1e75a6672a505dbec2053ab53742756b010831fcca4e859d04fa27c9d5ace4b22829d3fc6513afb07f35916b5448478cb25043a2cd64083fd12650b5439068133850bfc8f3fcc421e8332865479ff014c87b1d46b0bb4c9fc112671fe8227a4499c35ad4dd4ca04284f6408fa284ea8f84af44b5fe1170d27d261e70d1e64ca054e1ac45af53a0a73289340cf43f88b5392f25e4fc9e1a22cfb7f885245025103fc56563ac41a7e4ef32021fd029684be4b2d43dfe99045c34fe498929fdfe17449d157d9227b4eaf49a12575ce41fe61439332d204a0a4a2857a79c540da4c9966e115439ae1aa752838a4c6b06b53a0412d368dc4fbec7d498fe10f37887cacda22b477d96c8b1ad4e5101b612a94981b4eb30c941252c96e567d4e83688acbe5687a065b03096e566b53a1c06b418faa90d67f2682a50e6b22cda99050c95153f92624a8abed3abd4794f08787a7428526424a7438fb22d7a1fd328f06191bfd76f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block228 : Impossible (0x2004000a01080000080000000000000000, 0x4011291fe800004000000000000000000) :=
  checkBlock 9 8 16 0x1ba9d059cbe36819d6a71021027d4e9421424053b25050ce61ea7549671d0818781f6326ea9c8354809ea797c6c44bfd6699035bfe960f689093879432b20c3fd42b397af42262229c265124749987a750181884a84dd2060daa76e9fe99599011014490f41a643fd324e91b8490908344a665ea15ebf410f539b5f21f29d10b0921ea7548274b6a705b8e851cb6850fa9d7c932a92041ed1221f014eaf49e24c035c3d2d36a9d0a43d3af90849b438c3ca1538969a4fa142f921e994eaa40e66b07d4996e5ebd9589926ebd2a43e53a5b07ca74b6ff1ec2a5327c9024ac92cde7b0f81a3c133198e843e56a7081c96569d7c83e61ea74588b0653ea0247906995e8830934e97a14e444fa3e53a6e9a4bd2d8993e439c6c8340cda8f07d2651e44bfc14e5b47844a9d3a418fa6e84e9d4992f67b0f54aec2a4be24a8b0920c2657c932bd3f8464cb2b5d830be4459ac16cd606d54cb4eb7ca07251157c8ff54a065f4e83eaf41ac29a5602c984b72b35aa4bd92a751e23b193e49950843ceb0341822e5f19016cdb319b83ea2d030310f4be5a81840e6e6506b87a5e9d458651167d232eb40be54ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block229 : Impossible (0x2004000a01080000000000000000000000, 0x4011291fe800004080000000000000000) :=
  checkBlock 9 8 15 0x2127514e20c0ea8b20e32a74fa942454e4ad164189d1414ebf56699039a1a40a9d0a040a154e7f934a51669d4cbe47d8a1848329068b07d3da84459d69f4483e5f67b0eb44a2d3a0fa41a6427656a102ba2d12849069f49af44e853a75f211b4ca9d5229516214a70a74ca75661f20a2b35ea7422abd7ca9407d28c6d7a993f852c3499022d3b274cbe43e4da4094a13545c9cca09e992956abd4788923a888a2cad3220d4aa908b9381ccfe95a6612bd03aa2d524e97a11b538fc6f4cace3e29475265091025281034d26a9c52a3d332b10a2044b4fa9d08553906a514a8f4cbe4538a90dd5490b1b4c80de7d53a653ab38788aa944666a2327d88853c4566753e42751e4983e90a47a9c9e465163745154e47c3e560da7d043d0b3713d3e94a812791ea709688ca061e3693d4e164294692ca2d1e9d7c836a9c1f29d4586f06f6ec6d4e4d039b74ea30a564e84593d2b26bf566990ff49839a4d1e418194fa8b119375268f20d525988ca2d4a1fa8b0fd45acc9301e8ca8b93a2a7e84c9456a8f4eaf65e6b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block230 : Impossible (0x2004000a01600000000000000000000000, 0x10291fe880000000000000000000000) :=
  checkBlock 9 8 19 0x8697c06d2ba4c7645a3c12e489fc3da3e4a1253fd4cb34cc6c569421268f3fe6621aa5284ff1510d4b8731254c91b889f48f06d47a4d421165f033935268f54886a2c9724c4561a32a0c1fe36a152cf41014cc6d0909947a0c9e4587f5984d61e47c043841e5071b434faa521e2651e22dbaa907f4bace7a870994589d0f992bfcbe21af910130a7499065879feb34392e09950bfc730a54ca131b04cc95fa8486ecc44cc2636613f81fc80a66a63755a4ea4c87478067848ff4ca84a53f9064787f127398fe8f498ec0998da0e4b1398da94fe4e90904198542993edfa4f0e61cdce455fe0be9d22aff8390e3d91e8b1238f8733face9618c7b0932f9093f9cc3fc6c07f39a4d328f08747e1a32a9447cce1fc878d81f3233fd3e1ab30e63a9077d844c7d0f23d169d9ea54132838d827a952261243d331b435664790d23c9cc94fb0c246d1309569030833da5c1667b4589520d0f0f08b3d90e10e83405327d89949a3d3b050438f659a761e1672524a489fa9724c2847d224ce2249543a65fe3ec2a7113aa84889fead2a440cf2990444fa7954a1c7b0513e9527d83f4e6ad2a44490f5492a4e91921ea92848afb2327d10e1fa9539a66561326d81a4d1ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block231 : Impossible (0x2004000a01420000000000000000000000, 0x10291fea80000000000000000000000) :=
  checkBlock 9 7 17 0x21c1eea148895284973e87ca54974589709727d22f721c22cca50a5612751274a932106578fa243dd225089f21c289ee121424ac256a758fa7f0fe043bdcc30f4c90f019e1f093a97c1e473424475fa87309fd2a1fc37447d06738488a9fd6a95112990439f4ea3fa5e8a8107d5084f4a895099418614aa261e1093a87d43cbd2e043d26123ea5c1ecc221f3d43a84758416125a8fb4743e7a43cf637487cf5051099abf50e953f84cc9c184ea7301961275818eb9a80fe59809ce473d095848eb44cbc213233fc153f1b07f2f81fd0244917331f52e1150c2813f9e44d5160c2815aa24f94a83ca540f3113fad4894fc348a81e4fe4f9863612f1121ef922d1913e4aa265e233351358cc94097358a13fc95199cc8c3e850a1c7f9c891d252f330dd4c9224a8919852e184b54fcbdeeff040a0cc22728112f2566a409ed16102b522c455165a9ecfe4cc8f9fee74b80fe651a672f703adf29541912611ee3dcf64487c975069905d4892a3dc953f82e92b4741ad53e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block232 : Impossible (0x200c000a01400080000000000000000000, 0x10291feaa0000000000000000000000) :=
  checkBlock 8 8 15 0xa912e9ac344cbfc7d8f69d043666791fc7e978734c8f624a494e737274ff7087b1fc91923758c20be5b499327384a54144c61fcf6548425227504a96e720ec92bf612549843acfe99398991114bc94b51039296b197fa840fe931ee1a0a99b9848cbec3f86e9d4a14992b0939ab45692251cff4e9520a27305193a06910b6892a40372ca54e60ea549432b36a4e122320e67584cac12273454ea54c4454a9422a7b0549b4a23f4f27316c6e937d83fce69d4c96a8f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block233 : Impossible (0x2004000a01400080000000000000000000, 0x90291feaa0000000000000000000000) :=
  checkBlock 9 9 16 0x7ea946c4c9d67f1277da4c1f2833a926a1045bade6116eb32a244991288889459325aa3c9a89d24a9196a8f8185aa0c1d606a123e362240a6733aa846d3755246c8da1a832848b2d5d68707ea2c22df2ff4988b2321b612935693a0f9509d43ee324c919455f25aa75060b6652743f5fe9313aeb44820df2a12b42964efb1e68b0f3459f61e68b3ed5275a24448ff508ff1cd16478f9222fd7da4cf223c8308f8486e98d32892741065b509094491e4eaa43e53a8dbad0f2f0709e4898d85b18de61272522af37d9230f6795a88d9fd3212e7b1fc3d935809d61331b3f8509ed267309193a3e1242448a3c6107c9861a849fc22a92a0c7f1edf29d09d7c86599846d359b9948f848509fd32091d263681965095ac04328754e89d9291b848f65abac0f6730593ca3c9d1b87307f3993af330a4e7a22af91fa1fb35236eb39831a452347c243acca8902ebe50644886be5f60a3395aa741069d3fe667587ed04a18481ce4f454cd097da4e5e9507cc250d398529e41e5064ca5484ab63619475c3446e028f4483ca54448917dc343e4da28a9584a3d260a55ac9d1b25c1165181c648185d0e2a593a32f901945d25934e7a3a6447cba9189ca2dce890919291220725266462061f7192d506593e54a49a3c126fb7c9125aa553b05 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block234 : Impossible (0x2004000a01400000000000000000000000, 0x10291feaa0080000000000000000000) :=
  checkBlock 9 10 15 0x1ff33095c1e1a24a4f8d9ee7f045bf4ea25efd4e84c98cfe830919c848ce43d9fc753c879c348abfdf29520a4a84a9d44c9fcc608b3a9023e8ecf68f089318465ff034381d4654498c1d512931064c91e0939791f3d8a9e444a1e8a7b810d31a24be2364598d072f03765e6344bfc05f449acc68f99aa413273498ea1f5224e844a64448eb097e92f04cbf65e7323c449260fa919ec0c1d4e6245fe4788f3fbe4f204998d2b9e9fc224ca398fd4ecbc3e51613a53818445fb3597bfd0e1417ec243ed0948be43c8617c88d92e127f08f7ca752a04ca3c9e7b24c266ff30a120cb2537532630fe0e72f0ea8f1fcc64e84ecbc7f49cac92c0deea108298cfe04a98cea1f5261126308b1f68a48a4cbf2f1279591b81c7c414c63dd263e9fce60fa9307d7ba0a7f47c1fa9397a0a3dc22cc32f9997c0fe63309f6958683ca2c8a9fa0f2fd459f72f3ddfe1ba375124886ea260a212754a98c01e6932f88d14ea3f9ed1ead (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block235 : Impossible (0x2014000a01000480000000000000000000, 0x10291fec80000000000000000000000) :=
  checkBlock 8 9 14 0xa91162450e1852b2d0f3969fc4bc9ebce5aa70a736a0424429d0f2d2066e07574841bae0a92c9c049cd54ee9496062332596cdcda8f08704bcbcc29596bfc74a0a3ec8abcd2a0fe49df62ba0c7da3d261e43cd262146d2465b2f3ac24e4e8aba41168f75a04969571269108347bae4f0553c3493836964de1b4eb4583ad167dc9d258289b9d50e0a703079bad1692c9d157486112792ba4459f60e32d40d2792c151e116f31d41c64e12738cb479bae1b0506d30a1c21aeb93a068aba54e9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block236 : Impossible (0x2014000a01000080000000000000000000, 0x10291fec80400000000000000000000) :=
  checkBlock 9 10 16 0x24c3aba474a3ca11d64c85d4084965b2f7f81bdd24d1070d3fcfeb3096c14e9268f225b053f882bcdd63684f3a48c9d21d68b1fcca5d0e9829b50212dab88acf5d24d1020cb152d9e66e04148175cf68a4d2442af033ac202730be9320c9ec21944bc9e7343892a330314720828cf5458294327749b51e24e07f277590e7908c9765a091329764f2f2460ff238aa5e08f40944e193ba448dd60eb278a2c8c2ea4c81749347993c161aa70734c9fe1253792386cf4fe079318fe3f3cc1053aa4c1226f93cb65e1bc93799479b9cc1ce4e0e64d0e6939ea04214b616d26415d616c42a4e6e2140489d4e7478490b374165a13dab96c416470301be8b2d3a83789a509d4e618c5f1427349c9cda8f0ca3a4e23c8eb08537847944db2782875acc3ace69340c354e950408654664a837483acdee925445516455d28292a039cbcba4a9966a24e8cba505798dc418fe205d220e5e102951d6e912d2d9d70542875ba4954143a62a1d3278292f3a632817993416ceb1c8388de510ea734a854d1dd201a4b66d264e72302896d2a6f82a3d4e119759bca72449912f418913ad321354e92c141d5d605126a140fe51269ecde25e731fd4e95119758fe07f269a64a1fc9124eeb53ba5669d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block237 : Impossible (0x2004010a01000080000000000000000000, 0x110291fec80000000000000000000000) :=
  checkBlock 9 9 17 0x751113ac9c254df1b0e75a88ea55ba8da32810ad265ba283254abfc1331d7b853c751b74a329d0a54a899b754e2a4a70dd53c4453a94c62ccad0ad2564a5a9e67f1523c92a0cadd4ca9c49de69307da4d5a10f1124c3f4f24abcd4f37398569cc1cdeeb30957e9d2f30934a96a41422632f7455ba039a566327569157ed144a95a15a7f5a9f62b421ca23ca9c992d4e60a74a9d2f349cdd0211d42ad4ad0a936a94811bc13d16378730e9939bd5a750da3a4f756a2425a5b368631cc4296df63c81b64ead37a4c2652a49d5a4b4f70f2b52450aa747896d5d2f11e11254c54fd53a1c2654e449274784096c7f42821eaf19454fd6ebdc292ad23d1623d491b4715a966e91663f439ad4b374926954ecac5296656879224b34a895bf52d166112ad2cc934acccde24e794644aab4a97d8e91d29d0e90a974a0d3a49a943f5d2ad4588aa1c93c1443a748a8653ca94ad023e4e7ea4cf29523e1029529493488254f3458a91f7eba54f0d09d478e9568954896612b9ea54e97e8873a417dd23f42a5d29d41a949c941465d27eab51611b4e8256366d3f52d3aacd322af370de8f9270d1ee20b1da3926869471d2a59ba3c4983a69249c9d2b86a3296a4421a4a9e4999e90e2631f74bf54e55c102839b81e5bb3747a9c106994660a4a83d9066f74a743751e4e43494ae921d3a7fa2d6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block238 : Impossible (0x2004080a01000080000000000000000000, 0x110391fec80000000000000000000000) :=
  checkBlock 8 8 15 0x11d4a8f274a044abfc3f5d29d023cd31d5388b1018ea9d3a08da5a61538a720d3b192a54a2048dc2454a949d9e85392784a04a54a853c045395b0912744a3608153c6e32167270815692b1b849b44e84ea24692054e1a475053c6e329d52a0e0a105929b44091e932240eaa536a44474ea214ae9526d10a52c742dab4254e71f53c6c428408928838da154f0536875049c14da8156c24538815688725d4afd74cd48c8a70f353a2d4a0a98acf62216b27095538ea99053ad67a7492b373984c9d4a71d28283aab4a79b94c1d2ad4594e126ad1faa7a2874c9e6ef3408569664c88296d4e748fc29e0a4a84ac9dd2f34e82960b3911d74bf42756aa7828ba5117e93c5a85ace60a4a8459b4b574c9d1f2b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block239 : Impossible (0x2004000a01000080000000000000000000, 0x110b91fec80000000000000000000000) :=
  checkBlock 9 9 18 0x1431921c8f15b0d1269ca5503021e73352a64a86923232ad23254a3cde23d6af70892750e0da4164e12d8ca44414ea50a64e654b7449cc611d31ba4fd046d27279bcea2025550a64e69524e22c20d33051b9fa9d5387304ec64ba49d1b84c142051220612950464ea7382829cea7322c9540ba55a464408464bb2f4e8fe8b3a445a84ad254284854bd0e2760a2744ec14813493974a9d4a14f09232a510f111274255a12a7912709538254eaa74c8e91424643f4baa11d54e9910f119b9cc2d52a1e449e13050fe41612950829b64e8aba55a03ac164e09993c15193ee8a213451fc912d4fd9b9cc1b64e414871e68a0e6794be6e8b53a043a52a24f052544164ee95694a265392a519454fd0a597844c9e0a54a2d4e9d95939045a9d225ac9d1908b569525a82792a7322d4f1f1fa039a554f3511253a053274821d16a7029a2d4e8152cdc20aad8496a12a65082934794292a7e96a730829cc8136905294815aa0d4f1b099418265fa8314a8b538894a848a9cb5028c6506a58285396a830835292705505d29d8191b0a7978ad7492a7e81d64aa9cf33904f5d6a79cba63a81046d0a7953c441d693a09f613a815a8244c62f9bc215227584a98e6a5d1a44d4e69c89123ee91e60646dd6812069353c140eb9ea0c713ca325691b455d225efb0fe953a50523274ab5264141f68182c64a908145ba53a1267901967a79a6a3a0798da3b4f82ce5111f620c4d4db03106eb1e60a49c64102838f855e76838d89381a2ae953a961af3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block240 : Impossible (0x2004000a01200400000000000000000000, 0x10291fec80080000000000000000000) :=
  checkBlock 7 8 12 0x871058c853c9cf214f1f23f27455d2e114910e4ec6443a64fa0de8329c418838fc351624dff0304597c4e50e1fa6781984fb7fa5421e792f85f0e14ecad0e0ceff0677fa4c185fe874a8873a48a90f4c91f86b8506a90675389720b073f82a64ea79bc74a0b0f0419bca6a74e85252596a55fef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block241 : Impossible (0x2004000a01000c00000000000000000000, 0x10291fee80080000000000000000000) :=
  checkBlock 9 9 17 0x1ac70a3c3cdc3370f20eb828f2699c91d09dc7e37050279ac838dcbe3221425c9d2790b1b267157488ace41058d98c96e924d2a3f51508ece5d67ec7c186324662a7ecbd161f47ea549780ca48a765b2f47d17190a2a4a320f3153f52a11999c5423e912bc9d16e970c342450208343cc4e90a627a042730531a56364ac1d26d8288cc150649cee1a0b5828994a9ac1bcda9322e3e3cc8fa1e8110a215024aa3c87a3e21c854783ccc68123d2b3710623f052463248ca790593a3c19d1622d071f74c35c30303acbd1614c87a2a4bcbcc60a14594d0e4bc4a90f9798c81a1e6a53d2f798f32228ca0624e819967a6d1033acde8783a5164a98c879b9f5022072513992a47051d642cdc4e61e038cae1e3f98e0a43903122388ff394a8384d6632566f2d1d23a4075d84834f9ac164e03ad3e0b254644950f37818264ce7599481a842075d91c167a0c692c8e5a6d048e5a8736916126318f46f4a88cba4874092e7d47825f353ce6f2d10541c9c479053784f43d0f031d613e5e070cce326f7980718acbc9f0f2066f41a04415d20fae11d505978245c26b0cb05478464bf2f798f309f2f099994a70f43a2d3a0c66b0c6e90eb4089136c1495074c54c67f0254ce6321e2a4543864e91cf4244eb93c149c9338a86324e4ee937d3c194d60ca6b25d2a22b1974826863116eb9c837bac134de6d74c9e0a8f031ce4ca1169182843d2427a544ba329398c489498ca2e5a4f44e69e6329e8b8acbe1af9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block242 : Impossible (0x2004000a01000400000000000000000000, 0x10291fee80880000000000000000000) :=
  checkBlock 8 9 14 0xe907b3f8f73e90604d748f27f4a84665e5f05f43bfc4be66ad02fbfd0e749c23851e195069d45c3422e3e132913f5c211d7e8c28b254f77fc0c0dee921cfa4a841b84799c2e94e83fceb3543495843bfd1639d1e41a766649aa440e7a254095a4bee5eff9689925e1ad1e8b0e937841454ba4de8b47c9c8311e7fc0d3a12d31a3c97bfc08797bfcf33e90693037cad523cc4bcbe873a51604d35a2d1e41a766612d478ff4a902754352208f4ac9447837d052a7dc349d3fc508953a47d3fd1e79c54fef9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block243 : Impossible (0x2004010a01000000000000000000000000, 0x10291fec80480000000000000000000) :=
  checkBlock 9 7 17 0x833e9166d073a7475249124a81f657331253e9ba8f22d76a92d48a845a14950fe7d0de88bf52d8684ec3448d2a8f22c204a610a814dd1f0f81825e879e51647a1445a741ce5e79828a747d47a55f20810a26ea769e6f04ea0c9e7bcbc20d1d4e842a572d11d91c0cdd2da3c374a61027d2551e1ba5301a6625b1ae468f4ec3d52a702ee4a0759692481998da7d5492204556a816ed1497c354e14e8906186ba4f90116fda2cbcce7306710d329847d9987f5396a814aacc275f2043a243dcde8f36c0c830494f27d21d1e21f0341aa5765a8338f33fa048f087cbc673ccfd4086f479ac3f9fa7390a7304ac9e8a7ba6624add2752d87aa41be1e09d43c3d522748ca4410a4ec16730f3f50303020b4593cf52a96896cdc1bd1ea9254813e882a053af9538952d424a877bcac43c6cf907e93d4e9d14e46e064bc7c1fa75224e62047ea55ba5a895097359d4bb0439b437662fd2d69f038d8f912d3f68a0fb038d825e5b332d44bbf446666f94ae5e6b08329cdda296b054e9bc22e92116894a83f4fa4e81d64add7bd24f94b83f52a6e9850eff59a6423ee986856c35527c83d8e9479b41d30d1ed16ad0e94e845a151221ef7568fb1e4dd2651ea95d81fa9595c7c232913f63e20b2b40e1e8103a50aa924e9537874ab456aa4819fa74a548b12a74bce3f0d05699c7ca150237427274d3e068a96c26bf420a6f819f30f4a88e9bb0f0b6879ba95042ba495289baad54a3d4e93 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block244 : Impossible (0x2004000a01000000000000000000000000, 0x10391fec80480000000000000000000) :=
  checkBlock 8 9 15 0x7c8834acfa6ecbd1f03f49e3f9ac9340847e8b31424e623f1d12a12a465ba6397a3f355491b0376631d8d93a6d082c9d028da44fd0de3f4244ea7e9bd025492a49c7e0620a20a639ec9d2d4ac36893cf4fa8104d82a74829fc04ac15024ed164f2f7ca9cb513a23d4e28aa74c829cf3113a41165392b1d2050e15a8174cd429cfa43d0e23d2a99549452743f4c25489c9bd3b0f2021841fa6196a1d2a3a93aff12a5385d94e6f10f53a068a20f054ecad66e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block245 : Impossible (0x2004004801210000000000000000000000, 0x10293fe800000000000000000000000) :=
  checkBlock 9 11 17 0x1bc929061bd1e9703f9cc39a3d7a7d088bbd5a3e81cd5a599fc8f3ec1fdaa7d5ea440ff11308838f68d9067f3981f5d67f6a83ea4c7b028b9517499fc1862eb747a54398fa10f30c5d0e2dcea1bc7d1d5661d5de9d09d9884d9f41f6029d599ca0e147ab49b27425d223e819d367d6a87b24c6f1f4e14eacc355363ed2e1f65d48af4e5a49a4385118d8e14789b037a5c9ba4c6c930446926f4d90f1f526d559810e8f56c45ca23d11184888445aa61599f65691e97087c45aa262e14451e935e9e447847ab5ca4a9aa0ef3ea3c26dd6d546d7a09bcd62e9b07349847a4e2e4baf4958088bc1412f1b24649a3cd58eaf5c28913346d2e46c1c244ab491378fb0320d1e0489ef3541506479bcb74e83ea6c4b9223ec6c9303da4cfa3ab541225f3d92e0be7b1c27d4987d20c126ad308fb35073418fa5937a756612e499e447a447504cc91aea3cd581c5c2250e3dc1ee1ed50aa0fe419c4f28f499f57b1907b9bd061bd1e10f91a6c3ca3d7a1cc3562e6f24c125328fcde8306aa3c3562e8330a1d3a0fe63041a1d0f9a96e49c5c0fed531bed2a047c8d3613733449bc23d2643e2ebd0733790e12320cb687479f42768b9c4de039c5e6a45daa6f418fa03d2ccd41bd06919f50e9d8c823c89a6994194c643841a3d7a7d08f72a1e11226687d351e65274de1128f49820cff1b0df0f24d6f1780840d17969bc77a3c0aa934791544af41f68d99487a3cde3190e7d0196626f4190e3e8a89f4658aa75c2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block246 : Impossible (0x2004080801210000000000000000000000, 0x102d3fe800000000000000000000000) :=
  checkBlock 9 8 18 0x749f418d0e3f83fadd270f1432d823709329436a88d994e65d3f90e0e6329fc426b2af0fa0d53e9fc46e86af84913354194a275271713215b1b318424ff5692b1b2752e12b0909544837a944ca54ba384fb1b0489be1e8d85d4aa7506ef12b498a514a650e18dbbd060a56a8e7171fe6aa241ccc24c887cd61280a565a1de9904343bfc4183ac5d32733e8219f4730be9303ea1e3221e87848eb4250f46e2e1c31546d0977a0d3aa912e11b70cb5114c89709732952854494a07332c052a03fcb5c2ff56b9446d123e884ab431b54730633ea64a90d546ca232893994828cad53180bb098d994e6953f823e734a984426368393b230fa1e532ff4387f9fc63123319c2d50ea246d531a5474a121df337fab52e19c3acbe43a641fd2a3bd2f1b00fcfe5d21d2a1fc5f4c9cc18d173f8972455e48d358789ac5dd648ca3a475345d3584b54123a2c24eb8f843d4d172661e1742ea65de9d41af447c3e9bd324890e0fa8725c5ebbc3785e95b334392ee543dfe19c3e9bc1d687a647e49875a64933381fc3c75a3e733bc7d384405099a9c274aa4de83037c3cef428e141a5d3a27448d7b1f1321354452a871bc9d0952266a9724e870f088c3d2a47c5f0a93786f84a7437a65061e46f49badaab3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block247 : Impossible (0x2004000801210008000000000000000000, 0x10ad3fe800000000000000000000000) :=
  checkBlock 9 9 17 0x56bec206ad3d88dccc3dd3a4144cca31956c0cde21f3d041a961f1b2b414a569be330d31bbc2b64a4c8ad23c4295b2508f7cbecb611f250833aa6456847ab64a11e754cc8c49e1a24dfe47becfee509d4391e3f8ea27425a877f91f03395f22067521a634142867520d3a86a1dd21df1b0611230396b54ad0ef3190620b1b3548f819ec12395a069d3095a8784820f0d354fe879f2637da5420e0626c9520c77c6e1e244690ca1a51e1ed5a790e90e987a751b355061e55a18c276828720d2a61928532468712a7b09526c89318f63bc91a1e3fa5480a24cb1b10629a3c194a63bd0620d2a26c8343a74930a64992707f9aa549b318224c67512a7b24e564182555f3549606d5848354c67f0ef40cf214c77994f68f02f994ba444f643881b549d49a0d32044b561e63106937daf40c6878d9de0e931c6e1e2f42f5fe793549d0ca4ea1417a871d47f24dfe6a841a4d3a619280fe31cccca852660be852261a55d1112d99c0ce543c439c31b7fab45250d1c28cc0c44c3e66d511b0cb0f42a74de1113bcc6bd1bcad08349a74878754e9123f8939fd1f044c6e6b0f5eb56120de1bc9186887a367ba1a5f1bdfe8510e23f4586843cca797faf48f9fe1ff3381a12126831e57a4d45ec052587b5421e931bd0a41a7532b3 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block248 : Impossible (0x2024000801210000000000000000000000, 0x10ad3fe800008000000000000000000) :=
  checkBlock 7 8 14 0x14a8309947820f31424ba7f3196e044cde870f1ef0d4450925a2674d86a1e4ebe50695047c466e7c899be53a7fa1a2dc1fd328f3549d848e17b8d503563b318ba0c9d02dc5ce10f7384de9d2551e5ba4e1ea913141841c355e4d90f0e20b70f454f29347af44ae662f62a1fe5a049af6672507f3acb5fe1fc0e733299bc24c5295a7fa795f0d0ad92bfc45cde3f83fa14bd49a3dc2e5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block249 : Impossible (0x2404000801210000000000000000000000, 0x210ad3fe800008000000000000000000) :=
  checkBlock 8 8 14 0xad14a048c651f0318d5a4ebbc355260d549a14754c8329ec879d6854eacc568a521aad7787cab44350a99244935988ba4409a8f92a4c43cca48d6649a657a7925413245d4b0d23c24b197ba75de3541f30d21ad526a64135849265f3d9090ef2fbad0f37a756622e9d1cd0d049c0d3ae908f5b8495f28f1cc5b8759860659b565a24af711f2308ba3cb687a1c184ce934ec2411f2308f33a4c40e3e77a1eb726a652a2549911e8721221d324781ec613291f090ca994a9090654ca1d3b3520687821ed54a922631d68784847a1e871fc7b4cc8c1e51e43d0326309495aa21e614ea4d7a83 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block250 : Impossible (0x2004000801210000000000000000000000, 0x4210ad3fe800008000000000000000000) :=
  checkBlock 9 8 17 0x8bbac06f7b965364c8244de5ba651e08d9bd112ca6c2deba991354ca141f517aea2aa5868a506175a36122997bcd409986ccdd6f94ebbc077cee666f425174787316e654c81d70d269bcb706547926851d5aa434215aa329bd4a0a53298c194c6075279cc654c832a651e6f1d60b781a2e5b47a36873e891c2442503a9ccc1df57309d2eb02796ce91bcc226aeb0be4796cfa87081a1dd2934eaa47582fa64185aa931bd0a3a8436221d67315285379aa991aa933e886909779225f0eb2fa4c436368490309939d3c33a36ef998ef061329cc7d759bd3ab304898c873e848a1c7f4c87d8a82d9f606132650fa871ec3ea4e12bd056c6c37a3dde1254d9264c8ad7cbfcd559893055134de8f0caa5021cde8547966d513646dfe0ef25c0d1e7d5487d0433ea3c3e83f9f51e7fa4c8892611b92a1d66086871ec9347a657a15f0316e98aa41ec999aaf41bd324a8a95bbbc175de07f3190e612652a3c8849f48ca12b309a94a5bcf52a2943e9c26f2dd531704c9766a5485b94b1712a54c05350429766a54c267aef0874d9323faf4cb1b12224c1d24128870cb49a6f013d0f353bcb78d9f5522472d0ea499842a49a993bc7796e7d4a89308ca44f67d21c2a50e49a657a8f02f4cb091f4999a94a132bd3bd1e2cc2f4e28f1f52606174c0d093e48d827c6cfaa907b46cc246e4649af50e22f01264489358dc64f923c264a18f6472facc4c90a21c9b1f8871f4ef478f7384b345c8493d779668b9c24f8daa4de9d0264c3318b8276030307d4e933350992f9093fa55664b437a7470c0c52852b84de5bc5c995487d11184a54a9264276121f51e4255e4c9ec444c24ca1c0fb113ca128c9199aa06935eb55070f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block251 : Impossible (0x2004180801600000000000000000000000, 0x10293fe810000000000000000000000) :=
  checkBlock 8 8 13 0x9791984a72dc3e899967494b8fe2665994d165396eff07f5493550847d16a91275794e95041adcfe8fa84e610e41c7c918f65bc3d3b0908954847d16835284594d4204199516a908b5794e9510620c4a9fcc22a54e45a84e623a2864a610b79aa9c4c63e254a192a3a1d5668b7f84bc942863a8b29c43e4e2864b094ebf4254ad4b94e21dfe1ff2314273091a964a5494e4f3f884a5492a66ff12aaf3183cabcff0a557a3e83014b253693d0613b2314ea5878538edfe87a98ff14e0a33557a3e732922955e879ff330af848a9152af47e6a47c26e5749d1f9a9fcaf52a0d171b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block252 : Impossible (0x2004100801600000000000000000000000, 0x10a93fe810000000000000000000000) :=
  checkBlock 9 8 17 0x12aa50a791853a1c99853a9a2d4b1b08da54fe294a94594eff24c7f9265794e8f0934a887a4c21e574aa951610f45ab48f25421e634a90e44c8c43c958da954f0514e14e899aa461167f2bd4a22c438a932a247d09347a76120e20da9354d4c1b4ca47abc53c7e0629c16ea728aa4a5728610c61fd4a8b14a28a9c53845a9449a74a723cdb030af9ba1a4ebac32849abcb74a849a3d3b09828a920a1f48b81a940af4a976a608e944e14583ea9ea65752c6c3e884a4d5253a3c5390e22ca752a4611e1ed6682d4cf940d269d87a0c1f55e0faff53830a0c2363fcf23b318f6a720a14f0586a1e2370f1e5feb34a85798c7f05798c933087ed05130d0fa059cccc253c8cf229e32ff2321fb033da3d5a116831f43e87d43857a2c9aa9cc6206832547d32c6c1f6467ec3424cfa539caff52859845acd26539d448d2a4d9034192626d168712a5391e7b4ea5c7e824e6e7f26eff5050f8e8970838195c23c83a3a0ab708f3c8da3a87b9d4714ea4c0e53fc6e324e60b3b12e1667f26cae20d6e4142071f2fa74f93fd26273059d9864a049a3cce3f9d4266758c84656e8f1fc890226328f3aa4e6e2de4a11f7e849a761f5307547c0d06530f653d1f3983aa4cb71ed3a1fc3fc6c44a74d20654bcdc8da542dce68328986122128902dcdae53ae3e1ca9312b49adcfe7305298cff1b04ad6e9325e6e4a88cd1c9792bfcfa1ec294ff1b1cc9d02073743e3e9d2f92e3fa4c8f11b294fe20d1e0f6932951b8795c56933729258191b25e3223b334961eff4589508b3dc7c40e3e2961f1b0be87a461ed6e9d045a0c53e6b0343cae9183ac9c3aa062068391887a06758c944a95ba3c2a7338e87bc7646929350db033de3287bfd4ea1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block253 : Impossible (0x200c000801600000000000000000000000, 0x11293fe810000000000000000000000) :=
  checkBlock 9 9 17 0x1366314a0c659abe366a88da94ad29c49636b343854bbc10cfb2329d1e08f579546a91e9949526294b32b41b4ca3ad2a21e953bd6652a64174a53d90e47a9c09a8f4c821d1f2353c660a23c0ce6d47811ee12dcad5e52a4ca77d9e4232ff09531abe462b47d499de2bc0a73acd5252588988c650559829cf69d1d43da543fcea89103539261cb19529f40f6af3fe460faad27527452d831abc7d81ed5e933ec341f4998cbfc3e92ad52468f48844a4dfa21c0fa9ba4a8642657230d53e95a933bc49636b387a5c7f8750ff2666f03479663983ea54891257fa6c328ef2370f24433bfcf297318a1a464e85f59c3ca1848a5e06398446333549566ef0ef88a3cf603dc24fb2fc3c2541e52f2533bfc4ddf63ee568186d24a7913a369525f2984252b2b225328f49a8424d5a25cfa5481ec73449364790f3553877823ceb4956c94fb11e4392549aa443e46a770839bbd0f087c8d27258a940d268f08f53b5612dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block254 : Impossible (0x3404000801600000000000000000000000, 0x91293fe810000000000000000000000) :=
  checkBlock 9 8 16 0x1065504597ca73d8fe652363f87f329842bca19fcc6398236e7319fc93139539667b28a2c96e83268117453f85994f453d9445151ef99e857a2c48d5e4996e830af39873286af16e838d9261173e68aaf6a9fcc29503ace6952cdce1d687994b72550635447a5c6508b328ba4996e8326883272095509067f12b3fc7e8a730a99fe724e445e6eaf47e8a92c6c12a731f72353b54c216f1f22f1b1539a9270f14e0738badd064b88d9842731b30a55427f9ea648ca4a5b86eacc83284e6142731a51e2bdaa1425d2dc832728f166509ce7a910a73190e3d93712ba2c7c1d7373f9df39398932dc3bd4339479350874195e9143d458d826e7faece45385396e4d175062d92f456aa24818e70a14796c2863e47a44eb398ef26ab310f4a84a9951e77a5c237452de3e8784b985dea13d824632390918fa1ee748c2451e2875345e1e8705f48827974254ba558791e27b1f4e525779ec254f647a4d069d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block255 : Impossible (0x2404000801600000000000000000000000, 0x10091293fe810000000000000000000000) :=
  checkBlock 9 9 18 0x955994a50d74143474c84196e9945a3ca714e92a1a07936994954c8b744abc2be7a92a730114a06341cd49ac94514586d0ca1133536c7c2b4f244abd4e0790b739a0ca7a3a3ca2c7c496a69aabd33190898b877a75374c841a764a16f176a8286d5989328980852cdc57cac294a9c6c508f28f354da1a53b252368e88e91e932966e9e83c9426d2764a46c4ec95019a850d4c1e4a13693b25079479aa959584ed0c2766b2577a642ccd211e4ecad3d2884d54241d4cef809aaa79c8931272b095ce5332303bca7a2a84f64392347d069d095ce53253b55f30f04de2e89a190f4c8a705ba853245879539b42dd3245a442b4f220c7948abc0f6b792bbc9e86d928994e841adc939b84ec95ab0f9c89d22423d164c9e48b94e29dde5b06ac7c8f8b91b27441abc8f458a55384d1dea14c9b42651e918c8990b792a573927a92c8c24c87a3e7b5084cc8c9313d36c7c50c3d069d0958b84f646834c893a4c48ade4ad57cc0c15f035294216eef3987ca55aa4e89508383a2440e4af98b850886a1c3da54f3391aa2cd239ca241ab3d919363564af95392545c4e49ca4cf957833a4c875981ed5f0d1cd4e7914a1039b994d545cf98784ec95de830f60619c85bc9cda1ed2a7f39a8532eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block256 : Impossible (0x4000002004000801600004000000000000000000, 0x4091293fe810000000000000000000000) :=
  checkBlock 8 9 16 0x57ccc3555f0310e7d0fe40cf6a707b4e91b4e46abe48b093478499d53b0905bc26366aa64a205d28c24991332308b449f24cadca532822ccb1b0f94594ed503f9066132a1c46d4a84903539ed2e2931b3540b31b3191b5991e53c441328f57a4c4e636a53cc3c08f2bd06f928824e1aaf23cf21268f126af2de1207947c449d2940ca8f35506b787bec8d9aa0a53cc6d32196020eb4ea8283054d5f1b274b328a8347057c6c8da74b328cd4b784b9c1fe0240e1203dcde131f07e0caa73d9fce610737084b9e3e919fc222579ca2e2dd1184c3e360ea3d96e9a91f43e8309093878aa5bbe53a2dc7c8b7328f27b0e63c84997c733f96e9922d1ea1035439a36a73cc469243c88843e22636a8ca39a9d1214e8f0a72e89b5bc6c5b847a4e2e8fa874111e07359a450f8dc4612dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block257 : Impossible (0x2004000801600004000000000000000000, 0x40000004091293fe810000000000000000000000) :=
  checkBlock 9 8 16 0x87d0409652c8cfe4b8e743d413751621b3b539e40d531c3d2e12eb310f46e6aa773a243ac30b9cf20e6eb43c1deeb39875a36733fcfe6150a643766a3746525d125083f5ce91a1ea14cc0453813a5150693350236a731944fe03da4c6e1f233ed2e0f70f3bc2a70f8da9cad0d50f7238783da75deb32ddce48c24cfe779cc146461d55a4996e8f137a39319196f1b11799849c3e56166538e662d56e937049d0e6695d141268f87a369ba473501fe662c9d515398b70919fc8a5b9d51e2dc5b9ec734ed0446c593f839dfa731fe029950c241ab093f84550947d054213a9348c53c561e1ab0f3fdf6f911b3fd07438f610c53acc22e8f57966931f21674346d0e3da5c274f622cea494f22dc24d5e8f2764e2368724c126d557932b730a0e1e13580a6539424ff2121fcfd4c8993d94a23d6e8307ec05329c89a94612931278482de3e7f8eea62641d6128f274ff7c8499fd67230f61333526a7b48ca52dd060be9d59822cbe9d0389548a8f49c3d4213a7fa1c35612529327f08b5783bcfea14c94e1fc2866afd49e0213b4111607e7f22d5e53994538fe40532a1849cc1ecf23ad3221c7b2643d932a12be120674594f094e81ee6b0f0e645abdaab37384c4b34922429d4139828527332a72326327479270b7a6a47318d9330a71ccc5ab096e848a2c13b4345c3c8791e08b5ba0ca14cbf428e7528692a4c99c34ff8abe493883a383aa3d6e23caf43d2749c25f74b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block258 : Impossible (0x2004000801600000080000000000000000, 0x4091293fe810004000000000000000000) :=
  checkBlock 8 7 16 0x9947a4c8da9445ab4a71aab3039a4453b963e05ba461272a641525b27a9d1e10947cdcd51012753215d4e47c2ea333511e4ec8c0ca99273258da949f530a1cd42651e930d59aadcaa50e37170d54cace1e8310f918ad4983951b1d9f41ee1e7ea0c9b27841cfa934581332520e6b0f1fc20e367ec3413335878fed559a5c021bfcfa538ee462743fe36a739887b5566e7084c3c27a9c97448539fc116b31ccff1b07353a3d5a1cc368fa8f0a79188f499e4498895391e2465ba3cfa8354b7424cfa1f56640e3e1129d0b74c94a0c29b4e99435481a7441a94ca970a508329ea71145e360faa9478f90ba2a51253c4676798785988da9e469925c709235389923e87975069d2a41c31b3e83ae3e2a61e4f41a95ce08336aa41071140c1071b2dcdaa92ce76a74248b245bb3d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block259 : Impossible (0x2004000801600000000000000000000000, 0x4091293fe810004080000000000000000) :=
  checkBlock 9 8 15 0x99bec3bd2ead0e277a84578a7236a14185f2bd16152dd1398da84264a6ef2bc1331b419ca8fa388f4548b08b539cdfe10d46cff29a2c3ee1a8791914e8bc3c918da0d4a5716614e831c2dd0ef989f2a12e82649e83089538af4cace4620c25c83a1c6d0d48d4a7b0af75a1e4948d9ff1d11259b5692455de1ec17e6659a2c8925dca0a67f29c8b0a53fe3b490738da2aef9883fd2ea5244b315e5494e29cf68970b9c1c5258c9ba20e4e3fc837d8494fe2cdf2d509c84cce63255a98709562e8f878599fcaf758ff093c5caa16d523e9328f25dca9308f549664c87cc94dd50857c6c508e73863715434ba35446d42489524c9fc2450653abc10f47abca14c88aa8451539ec4b9124748dcc532e79184352f2314edd0af7d9233ed1e6e86ed2637151baeb1062a4b3a494e14e57778830f6a129ca94787d11ea925cb36ac3e2210f6a8fe970fe0db0f3745521e9947aa47584c9547547a846a8837d9d61f43ea3e1eaf498e12222230f458e14b87395d0622f0f1ec9cb9d4e14f314e5431b0a78a8f97dc354b3d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block260 : Impossible (0x2004000801280000000000000000000000, 0x10293fec10000000000000000000000) :=
  checkBlock 9 8 16 0x2944890f529b423f1bab86ac7e068b814b178d9bc16d4ed587aa43954e499124e823d0b3104ec5d1e44887a9d0649b5552dd11e4e847c9443ca6a711ea14c8275ab251378795e21542999c93710e99043a76aea706aa74c22262e2754e4ca3c2262e21532af8c8a1a0c13b2529d42eb12529c2854e9db084ec95ab037c86ea3c26ca14284ca3c914e89d759cc5093a1bd1f0302ea649b42848c354a8303ad3a4ca3ca1a190629427632a702161aa73791e99819b5de10f4eb742be2e13aef13add1ce918494e730af9b8af80a3205d4da24992461226c0de654294aef1aaf987a0c931324e848a751e4d8af0879754e57a149910f9c9398d898bbcaf86a95070345c143fc7fa1f2b3f8d5257053d932439361ba851328f1ec872187fbe5090424f94ea9cf61b5328f818444a2ff41454b5402fb5657094e952dd1093a8fa444f90673a92b272e53f9fa997f83fc2422be47502f9b4fd3fa651ea149881abc0ce2baa516a510f77a642a43be122bd17113a90907f2be1317828571de548a973a0a8b5284595c2b9d47d0ef2f995331b0445fa99294fe2955e0af45c0e0b0d07b848fb0da439848b7c81fd5f093a90f02f9d5fa610ca8b0a1308be7f4ca3c425527da1a1fc19cfea51d51642454b74fb0f9579530f8b80f9369855f0581b5506951f222c4363f034554a07ec954b038787ecac3e89294e8f3fceae501d4f641c0ce59ba944abe54224c4594e22d4aa973887a9c0df375281d5429d53c0c10d57a0e06047cde066f4ea2c11e8b29cda8e824b033aa853a86a560ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block261 : Impossible (0x2004000c01200004000000000000000000, 0x10293fec90000000000000000000000) :=
  checkBlock 9 8 16 0x12b4b85f4188323cfb0910f212dd3fe068b1ce21e8b1fa2228387c24be21e8b11784916dd3facc0c60e2971fe6387cae4611195a242125f95b74e61358794729323445bb093e48959a9c236175668882fcd552618788307b458fa3fd37031f247e121fe0a22420e6b0910af987acd2e20c46d12a7021f2b88ccd092d906a91fe10f23984a7448835481ee1e8f92e12b37383facc8929c53aa423f47968732ea23096ea1c3ed1195887acc30cb418613053ed06047c3d52611f49b05b9590f458faaf3ecf201ee1e5f9591f090eb3fa3e8791f43d112566184acc9b10f98aa5ba930c61cd4e4d81b60686abc47bec498f64742155f0581c3c3693912705879f6f903fcbeb34f61f013c83e6470f24c07b4997e1eb34184f61e93cac57c250145dce992362bc45cc517031a2d531b41896896a2ca73190ef91e52e1367f07f25e870f3dcff7d822d0e8baa420cca9910f11405cea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block262 : Impossible (0x2004000c01200000000000000000000000, 0x10293fec90004000000000000000000) :=
  checkBlock 9 8 17 0x14a41c6c87be423b0f4790621e8352926a903abad2625ce71f30f4cacc21e7d94c99528af4d85921e7d26c23e1e73abd160f975a1e3da4c09326a5df29959824dd6e706f9c88f4994b0f375533d1d68d94a26493599f20499846f4e9b43eacc4c8dea9818a50ea45dd68daa424cdeb3a58f9206a50714288b9b51259aa40de6d29df21269959881c940de9d309324f22237a9d52838789b03dc3e0640d368b1f221a654c8fe44886a644cc250314f99a1632404328fa992261eb34b887a9ca509d2d8de0a58b93d060de730de8353aa411735879fa10689538224dafd3ad0f22c43e56931faff4c8369644ca0c89112a754acdce21ea71473e90f45a7b0310f4b94eb3117308de0c244c654e4f50a20c479cc891364794e4b0832c9126f24d3aa96ea1c4181651f199288c9c28f4c8931254da655e080a64f26d0da1b522830eb92821e0687984fb41a740df0f4c891cac20d2337bacdaa77c83da2420e061066f87a3c43a9c9b087c0c0798d9b4de9b4c92648abd160973ac251710f3da9c037c3c8a869ed4e499368906d8f841be61e20675c9487c25269d1f24348cc0cda2631749c29d0aaf75813b2b92ce5174044264624d3af987a65670502655f2582821e4a4ca12264ca8303f4e68f4c8495c2794988f86bec81935539258490f49b7552f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block263 : Impossible (0x2004000801200400000000000000000000, 0x10297fec90000000000000000000000) :=
  checkBlock 9 9 16 0x22d0e973ec7488babcef82bac21e8b828339bd0e22d0353865029cdb1f819de50d4145e1f052a4819038f8a711f82a2ca987ba5069d13d41a0a414837790f0837ba6d5206f77a6c568ad81c147e9331ee7d2b5de72a5c20b2d8791941445e0a6d2a606152571194ca4af74f5de12d3c9ef1972a0e3639477c54930835792672a5cfb08329cef4bcf48a8246e53e9074f04ccf5cb1f4ba1c06d81a2a838cba496847d0653a2c04ccf6ae6f8fbbe07058680e987c0cfa10593c0cef37a0cfb10f3e9de25d4e1057cc3cef19c43dde1f30f749bd068b03a6628aa5a7bc3d06a94eb843f5198b83a5068b03acd50695549de20c1fd3295106e106545cfa07574a2c4f4ae21dc31741aa44f63e4ab941b48ac467a0da0ae8b265073d7082e83f975333d27b114abbe3621e8324c0de4309e2364f8b9d28343aa4a73bd3ae703e6668b8aa1e053a2ca7330ce9325dca77826d5202b4ce433eb9dcb231169343861030cb66248df2a1093309cae70fefb08d9844392ee59187288a99df68b49d2d2a10f4aa5c9c8ad0266326136c754181823a6d9bce5caa17b833a841c27d73aa50d3e49887556a4a21e8b4b875254f950c0c254ea3f45393348ceb1d50b95d2ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block264 : Impossible (0x2004010801200000000000000000000000, 0x10297fec90400000000000000000000) :=
  checkBlock 9 8 18 0x3da2c42b948b82265a0511d6b2749863282a0c225198bb76060879ff494bc0c6ea6c6ea9d169d1ba105819bdf2133819fa88a5c2762edd39d1625dcaad0dd011b2c8ee922fbfcea9726d5a53912b314e46c8f3e88f053cb6068ba75060fa53a2c48cfa449069d7388786f45c6ca70de1bd0687843e2b1713d2da9e068f24608398a7b4f81843d370320c6f8ba75baa908f21a47be4e522d0a12e7d12eff598730e7749ee21e8f11523e899b9bc8b3ca144550add54872c3445b9c43cdedd08f81c1487846517033e49bc352e3f5cee91ba11efb72a0659bdd5a3a50507b9d3194150622e873ddbb0310d749ba1fa465d29739cdd4155a8b0ff7b8de7e822d2e829bc8374acc11f176e90608fa49ba6f7b9d2a94ea4c2ccfa08f77aa4f9878474ea3eccc6d7283bdcf1b0ba2cc933e8dae59e8653fc1cf3d599f4a7214459529d4383eb949d09d77acc0a941d349d77c3c4e831c3dde819ca9711d3c93a0859b9bc2866f39abc1526f95a3dcafb7b8328794d94eaf014d123288cbddde6f47837c3440cde21b0341912ef4594e06548c0d1b59a760a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block265 : Impossible (0x2004000801200000000000000000000000, 0x10397fec90400000000000000000000) :=
  checkBlock 8 9 16 0x1d29506933aa4598285d275548a14aa74074ccdfa673ed5241d6652dcaff0959d52a72889022a5199b955a59a1dff1103fa852a21e8b0de87acd3b0503bd4f1b3ad52029cdb119ec6c7facc223398d8e67faa4fa047dff01509b51d2cc7d077c04ca39cf5ca1061fe6320cfaa90ff3e87d0898d9cc8353b940cae53684b4dae57f8fab34390f122ef0dab346c8790977877c249cc3d669d8287795e6320c057a86865d1073fbae2e9585995e47d060cf2b5097495a4d117e896a2301728394fd50abc9321c1763e425de444935487d17488bf4935799c222e545cef509ee6e730a7084a84e645abc98bbc83394ba91830a84794f6231b2220f6b324e1e4adfa0735387959cb42847d999fb114754172bfd2a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block266 : Impossible (0x2004080c01020000000000000000000000, 0x10293fea00000000000000000000000) :=
  checkBlock 9 8 19 0x9512a10536a564e8b04e9625524a5c4bc7c0ca9936848cea409257a1d453a4e5a24f1782abc4c884c7c6f4a84ac4c67a13a3a92d2b2737d3d1612b379117fccd1f0e14067a1c2814ac9d2e24c88a027911199854c5c204ea1e527279ea555efd1121026b415324044cc15174253a3bc45e4e7522e9d2252a2241093d9328535a54a9284133399e93982a744c93a2124ca550a48c42646952249d54ac506224378dd58912a90fd44a8440a650e21c152dd2732530850cc4a9143394c8df2b4981531d4394c498a924ca143893c2424cbe470329d48998aa44cbbd2a27424e726ea4b2b09d40c5c2726d92a2eef8299c2252a0894acc65640a0a12a9d1054e9be2e10536a9c9527440a65de7b20a1a444c154e4995204accb4f0eaa998a022f6124b4aadd160815ea544991287212232bd12a53a14872266613354984a741ac415132ac5ba14f58b7525255ff2b2222c6320b18ca46679985ea74752668b2c64a53bbd2e08132a644c880cf4ea2a5267910606b3ca4e224c8998084097b3545e1295084a04ea2654e14f39255270557c3c0ce5ba549d127272c51937849aa424e9654a555e41443a0aa704cabcca419433104ec144168e5ba564b095e842a9c43d4e49a1c9d11223ea9538a72262205ba9cc24ec961295084a0e1e49a3e16f0f47d4eb19a853a244c9521e6339951253a54878939bd33050bd4386737854b753253ac453833a64a758c645382153331828989d49aaf457bcd2a1bd350bd4aa1ca758c262eeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block267 : Impossible (0x2044004c01020000000000000000000000, 0x10a93fea00000000000000000000000) :=
  checkBlock 7 7 13 0x49c265e0e14253a45a049354852d1b98c7c4d6630f0973fe360e7319a92695cbd326b0a970a227922206f809266d1f53224d52870fe12f88a0cfa1074f4591b13a3a9cc70c0c3d88badc753fc9cde24c1bc93a4c452d384f210f4990f315482570f30832cf54e49c2064e87caceb31098c3cce45841cd46f39927014c84bc444be232721e9792f2b040953453784acc3455bc5e1295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block268 : Impossible (0x2004204c01020000000000000000000000, 0x410a93fea00000000000000000000000) :=
  checkBlock 7 7 15 0x4aaf40eaa1275de136b12149da49a40a737a048b21c83b29173bc18cea53a544d506b1a7877a0c29c724d9bce69906529d024c8994a9264387307331a549d58aa41629b24c25f5d8da4e95a480fe95939274924aef3cc443a89b24d5220aa712d3ca0a754c93a0a937a6c1d5328321c4e8fa9307d4d90e4998c4c9267958c642a49a25e614390303f9ce2f3113b2f8291f1058da5e968858798d2b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block269 : Impossible (0x2004004c01020000000000000000000000, 0x412a93fea00000000000000000000000) :=
  checkBlock 9 8 17 0x2dc7913a53a548fc144184c9ecb726cdeb106f4d9064394e50875058d152a3acc43ac6437a47014c92416e9d06f43a665e4660a1528702fcc54e3aa652a6d04a9e4ea1e48713212a9d708f288cf5de829fe8b0a94a8955886f1113e8359bd32266631bd4e4997858ccdfe111464932f3fe6a266b10b18ca9c99098cf5324a899a04e1589bc8777a5c588399bc834a85898cd218e32037a55629e98c22e9531b8519548939494b97ab10f65ea5488a8470aa4f27f09b08520663052460f66d37a54a5945829452469526c49c4ac4692a29b65f1b39882a54874580e66b9792499cad2e1278bc1420b1b0df27a7a2e953fc2447e0213275276322561211d708794a8750eb0108324b85626f092ac632ef3fe6624c10e779e696992a49d2120499e4ea99276330502a52751133264df018ea5a84a54db030854c82167a998281ee62995884ebbc42a5e41516162ff4b8216466725dde9945c588a709d41ac5de8baa417b3d4cc051112625c2054e8508b9390a4ba6425e5650c93c5e6292a760b0926849ca940532b10993d88354a9c1bd0a54a4c5092a24c95549fc8c8654c9524a8549333fd3253cc49787520563191318290e97c265614e4d4814ccc42f5631977a5cc60b15ea5c5ea642c45ea5c8b2a6560bd9999c25e86870bd33ac60693095429250bd92bbd334bc442333381c04f30f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block270 : Impossible (0x2404000c01020000000000000000000000, 0x10ad3fea00000000000000000000000) :=
  checkBlock 9 8 20 0x8fbe65a29d7a1fd2e4d13125a989b4df271098f857b85098b8a712f8b9bc08970a031737a2c3a84a9bd4eaf368419742854e84c8c8112a0971be9f3953c3424ee144a13173fc6c1be1212d849bd328c8135326f20c16e6f9c9c2954482bc9a9922457936950af84a0c264953789949519579e5264ec0c20526126bd4c92e1b4429129322c24c7f928474ce3692d121273fc5ca77c927057d364f2d84a5445d1245e029c87f7ca129d024df27b29c953381b4f640c9c1f2a7404d64aa155e45c2552739404274be2bd26473bd1699029d1331265de84a2e2473d7c85393293246f90992764a53bbe72025a252ab708b29d124cbbc1ed2a498934c93af94284ca4c9d2468bbe60683058a04aa1027ccacbd49a5c9a50849cfe9524d1b093849097c9de45c9942a0c15ea72e92529d7aa124a50c4bd02bd8494e12b25265de0a749a6450e5b097ca5cc64ac9384ad342f5331d8181ecde4d95a4cef06f77857a542caf527250db0145c17a999e84a9fe2ef93cc3c58845dde894d88924c4da2c49a142249e439266d4c82052598a331708598bbd3a0e622d0b1708bcb4da4b61a9901356e8b4492739096cc62f0903fc5e5a03d33cf64a16e7f24c999393af94a82de728c9f2850b12dd1210d93a15322648909992bbe724b61243410b3d20c9d257c9354e0857cc2403fbe62f3d37a548b098c251937919779f222d7a9d12d81885779f2262b124e1a0de734e87792c4ea0433a4d7a990af8d840abd0f3bc6e1bc46e730d03799e62ef09996be49aa74188ba1c992f41f285379de57a9c1bdf29d0bd92932635089524c1bd2a50c9426a6477a4a4cc6421a814a875509321742664ebd49be4f2eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block271 : Impossible (0xa004000c01020000001000000000000000, 0x4010ad3fea00000000000000000000000) :=
  checkBlock 8 8 15 0x2f42bc675e90e9381ce426424e071d1333941c642250e4a8534993d0af4a9d44baf46f21d1658c440ea954052e07557a541113eaf52a7f2642f5f2778bd4ca5cc607f4a952811f20d68b3a962993784b4ea404ef3fa84448acc65de8891680a5c9943819e067caf42f60606f33cae222572d2f5f2951f30149ccc4f6728883386f4ca54872f42f52e54c44b105ecbcea2f56319958254da3ea64bd040d0ca1a4e961f56296a73190ea254da3ec060606d549425e96319037cf52a509330107d2f52f1177c94132818ca0317 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block272 : Impossible (0xa004000c01020000000000000000000000, 0x4010ad3fea00000001000000000000000) :=
  checkBlock 9 7 19 0x990bd4987d4cac424ca77c8274939c88108b37aa5de2a499cb5017ccf4d61ec5b9d49d24c30af4274f64c97a24b3922ef94256e51015f1ba78898bcc454c44f99e845add7a651322dc3d96eef98a1222f3d47df32d4a8498898b9526704c952673293a25499808a988bbc1124c99e7b03589342c4ce2c42be5e438bd58cd442952f949858af47d08943962eb4c8849fc674044985ea4cce17a935787caf4ff3922e212b1224de1f4fe3395e8509924cb19a89ecb5f2a94a98c2124ca552f9aa2e202990958b887044c6cc2959ac26962249ec44a1a630929f175493581bf42f45ea24a9265621332f0852fac44088da2c81255523f9bc4bcd60a996cad62932690e16221d2a42853be4a9264a20d244932ef4d429e22f932cf484885226321128724a53ac4425629595844a1dde10699214957ccb44cd4e4ca4b1d14e26432a250e14ef90a732c24894a8538834ac24892641d4818493244cac405328cbbd62bd318499ac8708b5e94f2261254a55012665394509d9aa561288cad037ea5c7c833a4d4e8b8bd1f42725d1f4ce4ba24a70f93e8935e9fd0e2a41bc9933a4caf25c1ec7d3392ea70a75e8fa7f4a8a70ca256930ce754aa6424c894cc0511029ceb2b4a89588aa5faa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block273 : Impossible (0x2004000c01020000000000000000000000, 0x84010ad3fea00000000000000000000000) :=
  checkBlock 9 9 15 0x116539274348fbbcde1df337fcc44484be1b335893a0ea4e9bd32e11c3031620c609539be64b2f47c921269d3fc243fd0e10d329ad321ff3308fc0cca4ea65c21272784bf44949929dd60feef08977baca93f42a4c64c824e4e997ea56621e41de8724cea5393aeb1fdf2a1077ac444a72bd30877ac42c4d244af54e1e4b14c8790ef80ac43c83c9a562e110d2a90d589521526b3ca64de06337a649312f5ea54264de3182766b2d2f65e8fac61226a6f0d60f94aa1a92994de2c5ff338181be6617a7f31a545e9e41de67075379de792be670350c8c1424c9cd064b8434c2a7142174bd4bccc6d3184c8c73509d4c97a978484c98c77a85d6112a11b41df334c837ccd4236c0c2f4ea08984cbc5ebbe66970a950bac2f52e06f39a84435123fa5e3608997a85d663438bd0b739c6c37c0c5389d152993790e17d262143ea64c6eb0ef7992d43666434fe47c7f848274deef81a5d6208739a6407f77a1d7a54a842f6225885d1f488af47f778b11fe1a9714f0caef998fa3693b10150817a93a799d5e4b50d112bd77ccc499b6960bd4bbbd63030af498931f5320ea1de757c9128724ca950bacf319 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block274 : Impossible (0x2004080801020040000000000000000000, 0x10297fea00000000000000000000000) :=
  checkBlock 9 8 14 0x2131f0b73d9bc22ee9414f6132b1414e95ba7c4c8e97f9de1ac953a42563a4ca0ab72131f93a2c5e9c249ce1a285ec64e90cee199870af56a0bd4fccc0d66fa79245ead44caa48f8bd2c666ef848e110270827e6b092257a9506f3fc9f3a90270ba5fa9703e8fd0210a548fd32378779ac1d63a1be0ab7095849d2bd3d8b112741c144a874c5c758e917589844a9bc0f6611059ccacd69949840ac4832644caa412cbe2c4df43074a4c3aac4264b540af6924ed052f66a0d6b12f5de246b126552674b83a62f1d09574a724292f0520a0858294497498de9920a17d02bd02060a4a9325f498815e9ec1d63a3a57a4c89ccacef82add170f08fc257a8e91d16a22e9f47e1244af52a04ac25179aa4e6f09399cb792c3c213199a89993a2e9f8291f0ba3997c2a482cd63293a3e8b9bc79a4c4c850cc333106998ca2e26a8bc651f84a7d62eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block275 : Impossible (0x2044000801020040000000000000000000, 0x10a97fea00000000000000000000000) :=
  checkBlock 7 9 12 0x4244365e4056a405ba9903a61e955485484fc9c49cd5326b6eadc49808b3793692995a8f70ff8d92795a0646dee99255bae11260c2934a830a4dd21ee1168497dd23fa4c654b87b81d4c29525d265bc241ec7f5b8a0c252549ba542264358897ba1e24e92c24894aa04e93fd6abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block276 : Impossible (0x2004000801020040000000004000000000, 0x410a97fea00000000000000000000000) :=
  checkBlock 9 7 17 0x3ac133237c86112299499526708d8ddd6339bc154b13382a892985d6671fd26bd1e64956e589321098bd141018badce1a2a2c213175b9c27f8da0604cbe4f66704cd14ce4749945a06b787893c0c851f24c90a9f0f92e92a4c90a132f90ba732168ab71f274840ba5093e50ab17591b1312fc0c434f937bacef11b3f90375809997c9dd7457ca7c1bd3213291819eee10fe1fe3624e1e27dd61234fc244fa2439a054e4591b02fc9e068da4449c3c7c892c2606eb4caf41f267429021d65f4f88d9cd03131848428f9398ce3974bacde2069310f3ad7a7c994869f2854cac5070511ba281fe13052647993384a06f94f89327c84a147c835a7c931bd3323040d2e127bc142830537a120ba6b19c3a63a6f3bd0a19d070f58839bfc7f0ca1953230893c24fe44a7c1fd270f2367b90924ca73fa1f055ea5c1a4de424818553793f053bd014c840e0ae90ce40cf741882c0d1699708831ec9f07b8f874974fe779327089713c12535bad034192e9f1fe821ec3d9fc3fa7c4f932830ba9782d1c07ef70a4a6e970f33909224e93f87f1ec1cd063d8953fc953f2303a53e7391bfd7ab516e10398a640e6513690a1646d20532b78285abdc7baa50506f9882d6633d8183696b2f46c8113136903057ba65c20c2378838b9e620d33310655490396b842cc1562dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block277 : Impossible (0x2004000801020040000000000000000000, 0x410a97fea00000000000004000000000) :=
  checkBlock 9 9 18 0x1230553a0c6f0bd27d062f4f6b516af700ca9948a0c6f8286f6e82d4f6bd24cb17b816ea737907050835ead4dd7599c2dc0ea8358bacde488e90a78dc14808ff53af5421229910935adc9509f16e99759c254ac5ba12a9f11f279fe254e912a74c8d3ebd5a9cc25a835897a099969bab1058c6cde49b84bd089708855897aff9981def382a641cd023bd06bd5aa5c70841c65d25e82672d7c9d2975884baf4b11237496217a7310a195621957a409fc27d7ab582c9e12099588bd1254f9c2b191a32971c20e69958b744d63e4f9ba435172131f1060b26f3f90d4ba7e7a17a4d5333917a24b352f4ff090b145cfe1067f25d3ee993c16361d2b5020d333558b7420e4a41ce98b81069f84cf63611b5893283074ac499329bd0a22eb708392be424cfe08ba0d6265204de5aba64f05758213354cac41fc9f1ec9b5ead40a99a9953207399a4719415c2dd7b9170614f82fbcc998a94ca2e6f0734c8de46cf330a7dd6b10f98f87328a1012e9cd6e589be363bc4280be7332a0c950f94aa156212a77a2d6e6f759ef0511b3ad320954fc6cf770875a9c75bbcf73fc05974a0ce67ba7d7ab50eb82846d326b1358d8ef75c156e12b154143fcef4c93ef770826cde41c6c246ef3393ef70829bd024981ce324c9526f24c4ca7d06eb58b744f9330dd4aa7cb1708935e85ead40ef4cac53f3384810d35cf5c2385624d9bc91a320de8520ce14b5629f8da5ed637 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block278 : Impossible (0x208c000801020000000000000000000000, 0x10297fea00040000000000000000000) :=
  checkBlock 8 7 16 0x10f49929f4ad1033ec64fd0954393e27cfe53ad4043926fda1c9533af85aa1c53a64132611d4a9a4c94264eb19456460754cc6c184fa264613ac948cc0d154bb748da6621d5a072c3e371d03c986468cab52e04bc764a7929c15b4992a1ca90e65492e152653ca644889b2643fa4cf3190a29e6461fc918c9318a848c973a8fb4992b85bab11433f8734891d3c818e932570858846cff49514c32505892b4992a9dd225612e6327e4b395096a2232508739a9c9914eb521a0939293349488fe5a82c6574f4bd4e978c8498b14c89e870959c9fc1e50e13349672633f926a129c8aad40be4393658dbe4a0309669e638d81e4c26321e5e0c25398e6a0185d34953e87250b5a1c6656287354bc2847992ba5ca9787824c9191c942c4e68a92e25e060e64b98e6a5143ea5d0307592d0e5697c65babd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block279 : Impossible (0x2084000801020000000000000000000000, 0x90297fea00040000000000000000000) :=
  checkBlock 9 9 17 0x21c4965af94ba7c1ce971fd0e255f26eb841843a8ef9696a6eb8493050be646bd4bcbc2f4e13c83cbe541079a49497c9c32d2765e854b85dedd0acc1e6288b9d2eb1097cb497b74e970870c1c0e13ea4d0e9704c57b1d4bba5cefd17a13ee15a9620bd88ac5ba0894c926e745b94918e90913a94e1cae93fc8c8b5e8a701e6b287709d27f22d6a2f45e8b72f4993a94f2f037309ca0654c924deb103caf4e19183853679589fc8b6e81fa7d308757783f6932d72a1c438ad8c9fa918996e9194b49f2644cb75de3f5ca25aef44cbce92628083ea03496e831d24912d63209ac94c21854e7296b2374af424ae570a020bda4ba41fe3a5697a2b4bd70892a3b497498417ae992b9646222bd2b6320e1444926f6eac52f1b0956e8dd14224c952849b053d24f31d3e4c2e94557a24421d5a3e87d49922538dd1f5527958893132953a4132e74aa5e74adcf9024cf2872de5e0b54a9364374af5161121bd26873a42b6fd4384cc95333188714e24ca7409124389929cf263889ca08d9e663330b20f2614ac9409681137252d495a1caca4b94a73e5d2bd28617a799782fcbe668d92f088ab4f997a3a6eccc24a7498511a49cb1b3780d64b26a144d4e542c743ab74bd21d32037b76b72f53ac52f0f04b6667e9f41b552dd2d5c25b84c61e6eaf4236fd4cc24d53156e96ae12dd2a0ad919195ab84b70a74b9265a84594e6d14eb525e3209392a5cb512a4b9368b29e1ebd748438f699017a874cc3c913c93e0e14f94f33244e6dd04292b439988ec940f2873866648ab47ca62bd1231b9181be862a5c333245ba8c81031d374df4387a5d6303 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block280 : Impossible (0x6004000801060000000000000000000000, 0x810297fea00040000000000000000000) :=
  checkBlock 8 7 14 0x4660a81444819d62563a026a2caf3982a22991d21414aba44ca048cc44d6041c6e728ca46391197bc440aa7b1852a813f848e0a9b0ce9907f31932970812224099d2e1fb2f4ca0c0ce871cd3244443c8d360f73398c33a1d2eef07b4583fced064b87ecc40c3153dccf41415023de2291a551207b4a9134b075ced123ea0c972063e9128ac8c46636759ef1103cd2cca3dd2e049cc6af3387f3d9e52a52c0ca4b339d6954148744a054ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block281 : Impossible (0x6004000801020000000000000000000000, 0x810297fea40040000000000000000000) :=
  checkBlock 9 9 17 0x4fb843adf225ef34c96e08d996669f07f3ad3e6f16e2de06195ee1945497cf90ab92d1132bbdd699096a66eb2dd031e4caa758a144556e4c8b74445b8ef7ba060c66b75a641fdee75a4d627d15e07d57a449f0e9998fe88a9e360673c9d33381af4232990b73f95ea742815ea736a642c64ee11c21fd62e94a8464895ba9c9314e16ea738532132e12dd1295818b10f9268ef07c9356e7497d623bd129f24c4c8991d2b10e619d32b724ef926a9c41c53ce56e58833c9c8da4e8903393493a256f312c532040a247f93adc8ea6ab17484285395d6e4cc9df29575829de71b053bcd3e0be7ca7c9326562eb11777916ad384206759bc24e0629dd6997988909936c0dc2950954593207b579fd4e266060959cd14930fea77b829e8e8bc751b08dc5ca73f8a74fc9dd6bd3c81bd4e1d6894c926f3097a9c7f9c88926606b7083bac7f4f877bad32488f716e49a447792d49df2eb1fd4eb1093b844d636e93e62e40d163dc7c962eb4ca542dd161024c9134553899818950b14f9de99045ba5023bd3212726ba53944a9dd6bd41c1415a939990323229d0a48849a46067ea65e61fa8906f9191f7e88fa9cf2932043f9128708982a547e8894f87eba50549ab5c221c4f98c319fc0f2658cbbc10e2fcccc66f096c6e662224d063464ba65489f299017d272f3bc8e378fea703f98d527483e65b331fcde8288dbcc7c8f782a466353a540c7494292a1fd0303098d0a4487ccb52b3337ab5620e95894e2250e4903a5274124c0cf9053cbc29e5e589e5f31512f449d25889322453ba4b18183bcfb338a844a1c58a64224c6a77bc640fea79c9d245846522997ba07053f57a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block282 : Impossible (0x202004004801420000000000000000000000, 0x40810297fea00040000000000000000000) :=
  checkBlock 8 7 14 0x98b8421d2f110fe05120cfe634a810333308815a98c2064a874b887a9c5a8f73f96e9b0e61fd1540a0297348a58b18792a979de8148c4f50f4a8ef43d2f5390e14e634bc44f3491d624a7325d621068792eb14f6220979ea1ee580a640f27f2c4a60f7779ac409fd36073439ad3207f409e41ca798191f3bce6995392f16a539017998c5a916874bc6481891264977782656e7325e5e12e489d43fa1e29e5e6343848d273f89787897222ef43e7a25c4bc3d239798d2a4944b92a5096e0fe40d1cb753cf60b09 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block283 : Impossible (0x20a004000801420000000000000000000000, 0x408102d7fea00040000000000000000000) :=
  checkBlock 7 8 12 0x4a994fe53ce41366128440ce4fe20b2314e2056a3cce55e7b07f212fd9aa220813fce4a5bf56a4183fce453932811127b94f113ca1c1fd06b723214f113c8fe9a935287114f488b94ca0fe57a124d9843f859579094dc4430cd4999117b92a9ebbd021fb3511711099425fa445ca1125898dde65077ad49b30a2245a050e97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block284 : Impossible (0x202004000801420000000000000000000000, 0xc08102d7fea00040000000000000000000) :=
  checkBlock 9 8 16 0x793f9015795c3fa1c03f9a54f398aa6225cef1fe025d0ef9c89ca9c186727f3ca122623f7ea0424f49288404924f978a726479084a9ca32f0204c25394692f75783fa9d33265de0f32f06b3ea664cbbd0e1321d5225113279266495093f9953e0e97b924910449250e4893e9721272a0212e6122431a9dde0c2539b53e7313e1274fce5ee4aa12395d22227d3c9fd420c69710e1117ba7a4065e634bbbc4c4b28489774949424e93d8849d263438284b263779fc1027f2c8a797825d03497b8265ee6b1fc890ba7ba6ca73dabc1e4e9424fe57812a599ea12285d27f0a19c92f849330139a7d6b2309f3992229d5e20c7ba44a71224051206d88cbc41a7d4e735084fa9c74abcf75a82c5e6831ac8496a874b844ba4f71b84c8e553cbc4f92353bdc7f14e3a55e3f9eeb509157a0c1325d5885aa45ee3ce2272a5cc613f4910e4fa9cef10e4fc8c41850a9c419d44194e892c4ba0a757a0d0214e7b21c2d5ee9f2c6475324613e5d265061125d53844a5dc2e5106224a73995e29c894b84cbbcb529dee25d63113cc642bd3228479041d1cf28b0830632c9ce8e40ad4fe20c952dc13eeba2a6457a06b54481ed2a791039ea641cd3e1e4fe75a848953827ca1369fcaf2c427d6a2054344962830834c90226b1f5089958912a78c81cd0691a44b72041064d4885ba0cb54a9433d0974c8634650250a9c4a87f27a9529d6a508971328b2841cc9ab741a241fe4a0634acd4814bac6120c7351121e5d65a8b1398b54ba7c4b88b4196a2548907b45a054eaf09f418af9aa46409fdd211f27d074748c06d2d64f3d44c5e0305 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block285 : Impossible (0x202004000801030000000000000000000000, 0x40810297fee00040000000000000000000) :=
  checkBlock 9 7 15 0xeb09f39884c5dd64ca147f0953fa12ad1020fa56a1c7b08753936eb0fa569fe1e791353294909932cd65a548f31e6993e83e89142a9c394ca990a975830899424ca4f0ca7f31a561e084add3f17265350fe3ac7384a02749329582a0c29cfe3a61e232ef0632ecd474b94269073294e81428a71bc1bd127493e5d0ff1d14e494a72a5099ea3b0f23b05043d5261a48a780cb52a213270fe1fd0e12a7f4f874934de7356a5c0de7308a9bc833f922634a86f0613ac952e06f56a6ca7088a9cea97349110653486543a9c06f88ab6929b20a0a73ad24d2973c81e50e31a9c3e81fdc26f99a6c378a748911408f2978c81cce13e9bc1fd029721c3ace607f53cd491c046f06f3fb84c69554821f112452e631ec6f2dc41a5410f231bcb70f3194449e153352dc2466b1941449d23117583786f9acc5114b99451662889ca759314641bdc32d394196461f4de630e5328fa7997888a1c3ae623ad5280a22709bc1f46eb78f9cd32dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block286 : Impossible (0x202004000801020000000000000000000000, 0x40810297fee10040000000000000000000) :=
  checkBlock 9 8 17 0xad4096b1927249e6a0de6d23e7f3ad4e5ac149aa021952e15f4b5a8224fa3696a874be32097979de21e33351019ec45ba0a157c2519374488254db3d84a326e96b034060a9901ccfe44a455a13c3c8729e56a7f22536113050c67e8379fd52dd4a8f308c9f4953787f5a9bb4f03a9f492489fa6e96b2f07e9bcb5a7c0c48e4a1956a45b942c830ad4ad8c9520f27d374ad2447bad4d2ef4b8374be2d5ca4bcbc8c88148dba5abbc2047b5aabc0f6af25d6a8c85f12398a32ef6e984398798287e9bc7eb952e07397a0c4bdfa0b24acf5051cd166f26618d223ddfa976e9d440e0a1f52e894c8448f29701e4feb5368b556c643f96a0fe7539889818514914ac5cb540c153ee10892686d0eb39a254e1024d09a449b53240c11f819367b091fd014a8871114a899075548854ca5e6b2221bd329545c3c3f91922e449cd03539161cd322127f4ac15063bc82bac4c8539226d3ae0a7308ec065afd508a90952a6631d2122052a4d9431111197885445ca0809765efd0779367a8b3a821e3e4648b9ca9abf511979de7353a6403fc9e7b098bc15bab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block287 : Impossible (0x40000002004080801020000010000000000000000, 0x2040810297fea00040000000000000000000) :=
  checkBlock 8 8 15 0x444a93a4e7273bc16b11a497a1173377a5c385260a7a59e4955e9d2af1de264ef0fa282bd7793e6eccd2e2f491a621cd6a951195eba50557c240992549f399d64e13247d7a7093e750de8fa9d2e0a4c5509998a739a542b526e957bf406517a8337666b14a93205d7ea543a63282ab4830a99aa0a4ca12dd498254c7110833a962bd0849857a212bd58cd43084257a2e99d6253bbc256128c8f27486ea152653882a548cb7418cc253af4a95892d2e22ea70973aaf412b059e95a11742944f6935780daa7298f6bd0446665f569056e92e1d25f3da4c48add170f1054c856c153e17a79222994252a213350ad308dd42d052615e9921e0c2734c9265311f1b89ac5d5ef305e9ae4ab75390905f3090a931092b50a6e879374e69f2a562eb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block288 : Impossible (0x40000002004000801020000010000000000000000, 0x2040810a97fea00040000000000000000000) :=
  checkBlock 9 7 17 0x31a9cbab13847d25e12b393c89acccaf84a4e18c5247331abc7f13931bbdeebd0eb5896e15f155e8f70a758857ba4b184a221327913353933117baf47d4bc643c87c9952e18425d0aa72e8464ce633e86f568112957e99d6e1124a962112a78a99caf22c21ce92c477a54ce45833a4c7b579844c8459ec935384aa9c8b8a84ae67390fe16433a552653cc43bcf792849a54a774933410b209a931263fa54a7a49df11309e40f757d0479308894c884888cbcf3493bc4acef33d042be5f279981fc8929ccc990ea3a484994c288bf4194c24c9167943824a79298fa4ca334322c4499d26975ec3c09f39a0caf8487b9cd4e4c839a0cba0deeb0369bdd6f3075a549ab72c50a1c26f2c55a21e991060f30f4c94f39077bad4e58893bad067312f4c845cacef9c9d2126a77b90f09a32a24b123f3d84a5d7b050939fd3e0798a8c25d2b5c21130515e950f6f7030bdd32184894b843a254e0ff232bc09315a0a0b090619192e82bdceb08ace4fe538673ad1284c3d2a630993280a2679ca9c2b9153d9fd2a795ead493885033a9e629975a2a3f44d5fa265163f822d328582c3c548339953225f1784a32eb5b85aa54970eb979e4174c227a30a4d2e4582dcc239a9dd6990879def78ac647781fcc24bbdc244e6309ac9a25c4a8954ba0b0f08787a462d62a4cc994152ef73acc7095e9350634baa44cd2e454a90ef32a5e1e3bc328fa4d9226327c3094e797b8a926a99a6ca727dd71958849d3e4997a792a43f8999392efd0b516a5ec96921df1507f4998632061929065a9239592f2f12e9f4cbddc2dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block289 : Impossible (0x2004000801020000010000000000000000, 0x400002040810297fea00040000000000000000000) :=
  checkBlock 9 9 17 0x255ba7f058c14e78f96a2dcb14f837c151637412ab55ec14b13fc9c049c14da48af50620a18d2abd27d6a2f4b50b5368935697b0504997a492468229d6a95117498895e92a56ba5ceaf01fe96955e93e70899116297333fb84b76e83a5164fc9c0793acf5324f8e954a4eaf73bf41bd164395e53887015287415165f5689395e3cbf4ad4a90667498650838ea542a5067d0f2ad0f6126dd30952429fd621cea70b54a9624e54e670673d9ce0f2930cea79cabc418794996a1128b73884c5cf72701ed5e9329c29cf27396a8715e126673c82c99d6a959c96214ee720c19d066ea5432ac612106950f293073c254e4da2c0f27b539410ce7942526af749857a088a54a97e9ce831094a9fc42454a1dba7389b74a2d6f0f1de122a78288cbbc4ca7c0f287539fdba13f270af4c93e615a887a9c8482a4cf0f3ea0c2a54e1fc39a449f8cb75622729927205394d263dc748730c3c1e50e246ef39848e129524cfedd0ef4c8fe1de8721e7f4a9090f68921d4eb55ebdc8e8b114e4cc75171d221e73255e9f23e42563ab11e62b562126e911624d3253ce57a798283bd12424873cd0f53af49f5a91126631c6432aa41fd364387f4994c92a223bd328781ac87a5c953384af42c4a793e37cc64ef311d878fd438939fd2a1cca958addba099459bc5891193a2e2549910e0bead3396e93116a792c3c2c4de10942a4e7524c5686f6eac4860de162b76e93275254a739a7c4f97a14ebd444f209383c952a2725ec95191318ba328582abdceeb (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block290 : Impossible (0x2004000801020000000000000000000000, 0x2040810297fea00040010000000000000000) :=
  checkBlock 9 9 19 0x25424e8575c14286461329772827a8550cbc264a74292a83759742d6222922bceb84a5441dd7053a4ea538af11157b9447dca3ac1432572c0509213411d7114aa7a3ae0a7503c9ed5e9984294dd6a74cb9c3762a4bd1f7e96a0fd4b9bc7392eef1fe660ad92a5c6ea546ea9dee0444ba7573a5415efd4b8222fd4aa7a757396ae51252472b6e9ca25d5ef74c83cb74750889d5ce1fdbafd0fe0df2d132e793b94375324452ef74fb840fadd979d28289783e53e4d2660a6f2321bd32dd13ee775adc47cef3a873bbc7f438979de0dd48cc72f3be124f89f7ea5c3766a7f99818d2a3c912b5053a54992256a8ca0a0653aa549973c24112b5979d2e53f55e13e1fd42f9111a4ad4e737427dd23c96efd14988844683255a9ce6eb964e25e5bc9c2850e47d4e4fad41e54e28612dd10e284794a85ba7d1f53b9dd614f190c25383949f2f0953094e9f089308faef9185f111538faef27cf27ea84439194244c8e548c94a191a6add03a9e4445de893184c98c264d69f488fe7ea5deebd1ba1cf4b13e258de061968758cccd5a39c48e9e97ccd115ec2473b952e2a4254de4fb9c255c2dd1f209a752b65a5e84ca4441a54bd739bae593817a7f4f83faf632971195ec143c9234c83c9332f27dc217c244c63ca7e32dd7b87d12a29c27b2f41cde958b84fc9d7a56c1416e7d4d8631bd2a0794fa0c1f47918cbe6f2dd32dd043aa63e0ce75378445cb1f1318b9273ea5a17dba6f2dd3205ea646ea550645d0a5f0ba3192a0f25d5e9d4b74fb9dd6b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block291 : Impossible (0x2004000801440060000000000000000000, 0x10293fea20000000000000000000000) :=
  checkBlock 8 7 15 0x20c41a1c1072f939ee0ce83879e64f08343bbc4582e9ccfe12f2f11b84c14e97987f5882e9e67f4bc81a3cf622eeb25c283093a4bafd40c3be068f43d1c27892c0ceb8f84193c8da5ca7878f70f7a486913d2b84a3244934fe0717b92e49202893a51e09f534acef0ef328da81a3d0f231391317eba4d214c8f40c4c5d2fd43bfc12327cbcba1fae94492a0e93893c358737e9a5164792310581c3c748e938881ba4e68f3d883c8c1b6068f3f50eb70832c8691172f0972cc16727b90e1c26520a5904f81a1e3d8fe40dee718c815cb26507f329a445cfe1173fc3cf727816e2e8f819c5d2a5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block292 : Impossible (0x2084000801440020000000000000000000, 0x10293fea20040000000000000000000) :=
  checkBlock 7 7 13 0x8c9f411b8ca94fe97872c3c7f25c23a697ec0c4cd2e87cbd12870734c84ce5e730e28708b39a6512951254ce2213744c0d238cbdc07147a250e3493e206731fd32b112e207318d881cc6461334b92b9c96325030ccd2a12a892c60731878a50faa70c618d4e892c632e9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block293 : Impossible (0x6004000801440020000000000000000000, 0x810293fea20040000000000000000000) :=
  checkBlock 8 7 19 0x99822517370af31a549f21ce98da0a81882a25d73908744a2f1903fc65de418419fe2e4587ec5d3207f74944282fd74c5d2a0e28f1038cbbcfa4b0ef46dd622a589f63227c47e830349c4fbadd32307b9f6324f448dd6b13dd32162a73bc2674997bf45893d91bacf744c441d2fd39874bf55e1f5173bcaf8d846e46ef3cdd61a4749f47307b57bae0647c43bbc9f53adc1df038c9d221c99233050718dba4f73f82a28a9f49319022cae6b9c9a42a2691a847ea2693eba54ea5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block294 : Impossible (0x2004000801440020800000000000000000, 0x40810293fea20040000000000000000000) :=
  checkBlock 8 6 14 0x11981a647110e3a4e2a5206206712c84f53e39445221166d0a5369641235b9cc9ba47039ea5e654cc042988894b4304893c6b2c8289b46b4c9d3233d9fc359050718cbdce910335c04c605b819b50e2365b22c972589704c9ae023e9ec3bdee87a068791825e7b010ef87a1c2788777bde2213d329cc2bce61de6d1ad33053a4875ba2420299399123890e0fa5b1fc970978dc0c96073a496493a06e9046e92593a4e67b21c42519398f69906539867438c687a2426a02424fa35912207254f838519265012c9cc6b3da46460c64f9cc25cf6911f41ec9e959de11b999cc4b8e66504f1cc9a7d31a2622b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block295 : Impossible (0x202004000801440020000000000000000000, 0x40810293fea20040800000000000000000) :=
  checkBlock 9 8 15 0x25c2dd164bc7c0c6eb30845a1c634bc3c1e67d53888a252e07bc8c866329412a6b3194a9743bbc1c489458fa1274c884ac52e6345c4666e163013a67b033dabc7488ca2cda1ed2a5092211739106b7445120e93f94e8312a979d282bce4e12a1163fcdd3e3cd5f490a5999067bbbe2a0958888316d4eeb1374fbdc1f4c6af14b3dce97e9fcc22dc5bbbc06d45a954e7ba7c4de8eaf8195c2d88ba0d5e4592f3a6722468babc6d0f32b9fe4e4442be62993843953e2648777ce427e46e930845a0c8c858912833182c666632950eef4b80a745cde7a749ee9f0832d92e3dd4a5bbbc232919ec63249165babe066509918d5e3f89ea552f212b125f193a53e0fc54d1758916af14e58a7c25e3e0493ea9d5e3f88b2853f472e853bbc1627d31abc7f2129883d932951094a932b13a64a50a7e463bc3f5326b12f1fc9fa4849424899185398dba9506357a3e3f8912653eb18883f5323e9ac15f018bc156e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block296 : Impossible (0x2004000801440020000000000000000000, 0x2040810293fea20040800000000000000000) :=
  checkBlock 8 8 14 0x2bd0f080c24fa22d3226463448f3979ac14a7f27e6614a88ccc4b98c2dd128387852a9c5ba25d6246632dc8c932a581a1c3f8a0a233d84881a1d32206918e44adfa87c44339d64595eb744a5427e3221c7f27e6625e4649c22666973193d29b1949606f707f1a43f90e3da561240c20d2f1148caf44833a0c87175114cac4256720ef31a5488ac5128c83f89e9fd3e77ccc448b113e952dc89269321627d264c6af84899125a3a4ee94444c88988ac5ca08b93cef97a251f27c48e5e3a53eb1758af0992b884c043f4f96e1d723979ac5086b4488ba260616eef75c144ce124e60675877a24538fe7b09184a7c9991849d1291266221327f22c15e6384a9cba9503fc25032e884abcc622e81c7c4f1fc818baaf3d880c9caf40c3f88493523254fac66e73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block297 : Impossible (0x2004004801400020800000000000000000, 0x10293fea60000000000000000000000) :=
  checkBlock 8 7 14 0x992260645a7c398fe4b8264e70322d3e27ddea90ef27ce64bcbcad05099e1e264204b69314254a2606871322de32133018784dd1319818a12069308b4f96e8984c1406d5680fe4b3949a815494e4a0caa94c843d524f8fb25054c953efb70818c9328aa449a7c4093e2851220b2549c0c153259981fe66a940bbe12f70e61526525d0227c99a3735112932062e43cf725df61fc194ce39922890d21338196cc643aa4fa40421cce48c31924e68799532b1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block298 : Impossible (0x2004004801400020000002000000000000, 0x10293fea60000800000000000000000) :=
  checkBlock 8 8 15 0x894bccc42446503332452f1b122f7111588b143bac11999a9d2e09933ac4a9759ef354ac5494e0b6a92c47b87da673758a5c4bc9ea7408b11ee0f79293d0e45aa42c64a8494e978dc3c19d4e05496cc28a92f0f4ce5e26495a9c12e43d534992a32e1285eeff03ae228950848e066708192a5d623542dc0d0f1aa670d54a923818225c323205ee73051636d5408ff1198db550f44a5d4eef081a24a9368892a50545858a644ca448b24ce607353932f722dfe9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block299 : Impossible (0x2004004801400020000000000000000000, 0x10293fea60000800002000000000000) :=
  checkBlock 9 7 16 0x2250e2b4893093e6d1623bc36c3cd53fd0e4faa43dc7bb54a977a1e3ddfe6703eac52224426522f73ad3e7307b8f77f94cf39584cde64192c8777a5c1ec2a5ee9f298265de7b1169f819e61071720a12717589ee7f2dc7bbbc1d6654ca1254832c95629f0eb828e512679bad627b87b77a5e4247baa4950b132a653f37398970819ec8b24d4e20a45d156f0f1121cc91bac999d639d154e246eb5bbbc1d679a9e0a26f0f0f6ef7b8a9589fd021fc328834c8894bac45702bd9d2f77a1ea707377a1eb78d807198ac50575a127b9fc29d2e3996e264732a5d62c6067bbbdaa3709998881a28d51f6308834bd16123fc8d92f094662a42408b4cc043faa66e9f0994f83fa6448cfe3aca932a054eef0798e67d2054e759272f3591d1370a732bac9bc0e6299053bbc9181c645155a49d1b40ceb12575a06ef145919270f5389f4881d681369063fa9c9f4c92f1ec9321e77adc9f44c260a0912a4fe9f24c1fd52810a93f90244a647d03fa04ff2589b9ec9372a9c8e88aa9d120574091249d45522b41ccff44902a78cb841de9f4891207f3bcf6a740840aa41fe46819ec4acfe9324a9f9b87f6ac25ee132eb1033acf6ef24d0f05b3e88949bfc7d8879a519409129709e12e7b879031194b9edde0fa6725c737fa9c7f834a44e675a7d624d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block300 : Impossible (0x2004000801400120000000000000000000, 0x102d3fea60000000000000000000000) :=
  checkBlock 9 8 16 0x20c1953e6a92e6304bbce6e1166a95d06fd21e1ec7320cce4fa4c184fb7ea7421e6725cef4489713d3a07f49c7c4cbfc4493224e1280c3dfa0fd455fe8d9fd4a0ce892029d4783ad271f0ce8f0fe9f09d8f91e46e0e1fd3f231018d93a1a51f0f9e880c3c77bac83083308fa9708330a74133309c4ce355d69397a1c4060e7788d897879d6534e841cbcef0d52ea447793eeb06720e6e77d141953e6d1aa9331836845c64998d9fd4a24a4ec9c16e9d3992e080a650945cf64f3fc6c48c21cb729a748918c9f0f13210e534e9270347c14918a514a651cc7d1b4618d88dc8d0f7f8479b4ff49821dfa4794c614e88ba946104961f337f9fa47a4c495fa9d3891227c5287344c6c9306d06749bf47f299169d41ba41ab054c933889f6a090f3f6122943f87f8c9527d0c2126574e93e093979b65681c247613c32a7c3fd4a7d1033ea1c40d1e264e6438fa93103438f624d1e9d21e7f88f499ca21e7b2782b526ff958a54f9fe4a3fc5498430a948f0ff23d264ec644e84ed04c23eba4e20879cc940d533a24c6529f40e689444c647c2446cc21aa671fc7344a65def7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block301 : Impossible (0x2004000801400028000000000000000000, 0x102d3fea60100000000000000000000) :=
  checkBlock 9 8 19 0x549f48914f0f3ec53a3281119408feb110725681ac4fd2e82d9052c49539cac2be0b0340853a942368953ac458bec20d5e2be362bcef81c1496f301a6132f4886a87d9952ab1418a93a487841e472f57d0484c143548c9249a1a60a13c99cbc43e3282c6c2a666279fa657b90f5050574882899cbd05289ab0909191ca243e0ae94aa9c1df1543cb2123a18fb2670f4acde1243dd210f9190f3ee2274aa4496461523729e1f0932857cc42be86e982848c940a6a932a9c3de5e87bee32b1408810fb7b90f7499423e46828818786ac2440a3c47c3df6b104923205d6aa0417516654193e5e205fe354445627bc6481c150f77a9d126306b579110fea50d632a74164e9408d21a522b1043d5ef72c457ba50210f26a953a56984237238782be471b354d67d9288cc54610a29952a4dd02415aa1d30543d3a0c208f2ac45224092f1fd2a56c8d19a4887bbd06b106aa44d60d51b90f32a0562af848b13dc41c3c7b8b1399e6af7d852cf73fa1f23102194fd57a1e6311f3981f4e68157a1f2b08dbcc3e49323a28fe87bbc7ea1f03539ec2b4fa0495d30f99cac2764a102a90ceb199bbca62743861eb141889081878650c2950a68177ac4ad318a97e87fa1f3908c925de1df237f9ac254c20ca45632492a4fa7f0961de591df333091640a754a87 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block302 : Impossible (0x2004000801400020020000000000000000, 0x102d3fea60108000000000000000000) :=
  checkBlock 9 9 17 0x45c206b744a1c0c245add129515e444f6439c2b10694481c4fee9288449625b2bc7f1c33904f4396274932610a731aa4cb1b08497492ba55e0e957c24a953845dd2af2a40ae8b97a9c1855eb1328061a2ba54e8b10910931a5526448818dd620614994e58d4dd2afa0a04195d21941fe2ee90ce8b52813d02e903f4c25b32a1c7b538194f61ec67439847f58a7427d5e938af10d98c9d177e851692812761e2bc0b78ba04935793e892752a13e731334f887c5d0239a1aaf58bec112a987833bbc1953a49c3d4a0fb84abc5790188c6c8b888a2e728ac3c33a1e5e0fa12f40c9612af15e132734f8c6778ff1b08715e81276968ac3c488af19c9d49c0d6213e730733eabc29d02087a9cda16e8b0b7a99b55e814351b4484fc6d0f5891b1fd0f4e8dc548815392f1530f4481f4b6a919d6263014e713f8e6364092614e3fc6c22ea6549f24e6070f4ea95d31908b8f8b13f93e1626513e892441e68b3687358912498269b64e8108ba5b555e00b66345a9c9f2f24a7f1321a434a249945811689264ba91934748d2a53fa7c07145d154e49492c251929d6213f0929c22e8127c9a8b44abe360995396244d2c496023a48984a731b49c11b2b93d4e4996208e61194952c42c493a9ba48957a04224e95394a0ce3da9cb193a729d8787c8573f89f1722c24e574589bd2e2f0f006e81309ee2e45abc43d098b8994e47ca9e46ef1321626329452c5e3649c52a9c9922e1a9f7581b53e57c6d0d35421e4a45a743183dbbd0f91843d02612455e438eb4fac43a5d61d30f27d4a212ef4ea9c4e84ccde1e0e987922814355e4fa4e0705 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block303 : Impossible (0x2004000801400020000000000000000000, 0x102d3fea60108020000000000000000) :=
  checkBlock 6 7 11 0x8f27e8e91c24fd11e1279ba253e2672f7e9ca8b09f91879cbd27958b1728798e689424a97eabc99857a252a538af589530f091a3cc607b3987354a3c39abe56222891ec0fd35aa51e4a9cd3ef7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block304 : Impossible (0x2004004c01000020000000000000000000, 0x10293fee20000000000000000000000) :=
  checkBlock 8 8 15 0x84c9e5e731fc0c7094b84bbfdee0408df2739cbc7f8ba548b13a1067f4c84a90e898884bcbe3218c1071b2790a990999889992b85ee13426a649521443c651175bbc09da4cc5d609747ccceb81a2219c88bac1e4898da5c07da4cce33030894b8877584792f33819ee8177877c6ceb080c5e5e445de631317b84049265399d63fa652ab1284103273ae2e22e7304669aa791baddeb704cd024c9adde1fea7318979ac95093ac62e979cd230919bd025890eef759fa0a740962630da7ea644cdff2b21c43932ef7b85898c264f21fd6243bbc12679a589d0259951e77ccd6303053a250e0c6379956297bae321329504cd1f0392bdc3ddfa4792b44a1e120813f843cb4b103f9acdf3177c6c8d8810fe499b64a7ea3af70779ff2d99c0dc2a9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block305 : Impossible (0x2004000c01000020000000000000000000, 0x102d3fee20000000000000000000000) :=
  checkBlock 9 8 17 0x42414eef8da94b72bc2bd263f9e424c27aa4a77587911f3bd3aa581a1c998eb8b83cd5f333ae060ff1b03e93a671bcaf99c0dde2240df03998ff0d3ac8190386a941cce29d54ac4868f70e7171330d4a898d2d3909293646eb778911271cc9aeb7c848ddef722d173e40e68177bad061d649607192070913a46606ef0de4b53280848c9c41a761295588245f27322f1b053c8dde8bbac2131f2691e58c0c8b8ef212b124e06835b88b10958a04f90812066d26a641024d9296e24f0940df21fc814ca5404a9360709498932054e425628304ad26952c4de45822e722066d436327c935014c9e55f0503f995ee0894acb50e24622c9523e07330633be66f73f499809596cccde3ec6dde7f2320e27b90e6f548a910f033f5169d5295e25412646ef1def7044aa5c30309d77895c75ee25452c66072513a23e57cb41232d57a3f034a88949c2da747f54c25620927ca543be322252a4660a20af92a6120919589299444c15df237ba04fd020d172f25a10b338cbbe367b92a7ca947b84b6370d23e57c252a1132b1ef0d02698d12955488090d8cc6d0577ac54e97058c9cde11f33548931fc22e5e12e9d1fe4ea72ddf21174aaa49ea3c49c12e79a4c461a8bcbdfa0e6a70b1849326f24c4264624a4ea3a6d09da4bf51ea92229c849cbd4e52441662955884c5332b039d7cde2651e6354c35eefb1d61124e965de0f93ca95160fd23c267399b931449f28c9bc8b4ea1d52a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block306 : Impossible (0x20040008010c0020000000000000000000, 0x10297fee20000000000000000000000) :=
  checkBlock 8 8 15 0x7e81130d459cafd889d2690369cd0d5384a9161de732370336c253a0ef4892aa7036badde8190f1e6ef45d034aa74bb050eb828dd72847c1419e0a2bc733ac79a1d030e63ae1b0536bbc3cdde21a6f10a6d82a068b042a2d06758eb7983ade66708b818f340cca6f1de065819bc6745a0c9a22c8ebcc194df037ea551299099729e60eb7782da1ce9819b43a5069f0439f6321fe7d748511d2f334a2d4e46423c5bacba42da1c4151e43bbc24f1f7987d08798ba50581a2d3aa50c2106af2761e4149975813a4f9d9bc992bc57a0e061d2710e674a444051e3750e2ca65ca1deeb2bc0deaf8da1a831d6f31093e9033d84c99c32a1aaf419352a3a424606579ec06952c0cb68301fc6d03328395ba654790323c175326503ce3672816e9a4f81cdd23a493522389cd3eb1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block307 : Impossible (0x2004000801080020000000000000000000, 0x10297fee60000000000000000000000) :=
  checkBlock 9 9 17 0x1025b2bc22e3621a9f75bcc1d6f9224ca1b6362648986c0c7c89287cc95d6ef4ae464586d22f1b3bc9292577a1a8bbace63bde608136d5c36c3c58a3e069d0f987852ddeeb46e4621b1b79827d026d0494db578c9f274a74b181a94828938784fc54e504aa2d12f324d5efb0489960a46c15f1b8ba1a8193410e1e10387837c3dde4d3f516990de814a8254ce2553e87c0c0fae921e9541502af4994a2370f1cc294baef0e93ea0442882a14e69f105052c14478da4e9f43cba14a9f74a2d4e123032470f10339832a44731f6f3048c263287c5d5e810103449361e86994ce0cb1b0ca82a04103091e877c24f930840c3e064d57a543bd0f81a95628305d42843c47be5d2829b5261df0501226f939cc13e0a8f36be53a52a847e8b172897a0aa72c53e25505458fd162e5040c4447a64d6ef04467af320dde7fa2e364148cb9420a9d409624ac5c4e962ef0b14e9fe6720a0ef8da25068b8783ce4e6d091995327313e2c5e68481f91e810732da7d2717058c44d22549309f39ac532e5072a5a690b143a2282c6414cda23ce6429629991bbdd6dd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block308 : Impossible (0x2004040801050020000000000000000000, 0x10297feea0000000000000000000000) :=
  checkBlock 7 8 15 0x11b3992e4d09f1f8c613f3b86a3a0e73311f2746dba79294950730fe951071d2e8958684798423dd72724e759498d9cdba991272783ad0e4cc8e1a878ef10f49e6e8dd34254632ac75ba89048c25dde87c6cba52cf6b30123608d9c51e398d34906fac9e407f39965220ff593c81ccc6594c9765a04fc6e923c9cc8f8eb8448c16ce222e634ad061ae9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block309 : Impossible (0x2004000801050020000000000000000000, 0x10697feea0000000000000000000000) :=
  checkBlock 9 8 17 0x8f25c4662a4b8978194af308aa3c7a3852e11e4bb849912e11f4d7b9d60fae126636539183ebdceb06175a2b0d46c7f12587a0a7ba368aa750613a8310d3c92e5307d274b68f0510fae1a49331b819bc758dd43888c55035782ccf4dd4b852a0c2bcf25d06f25dc225ceb88b744382c9f55e6e8a713d9babc998185d374912bd2e658d89710f708f740ceb38481d34af8c82cc54a6c0d12849f429319448674cb751e10391d3491c6c7b875c8e37111114b841511a8985d60ce8da0dee2a3418aa07198698c7b8829e643a2439a64a4a828fba4ff86829ce67b21c13c5d328eb4e892c6ceb424e66f8b89905d434ca4ea0cf3778212af19cef418fa2bd32f30e12c83385d3993a5906132a65061031cc7e4c995126f082c252e798e63ac75a24993de1a27419d06eb10975a36738b8399bc274de8dc2489264a7819ec9a12e83222dd06f96825dde81a0cbb092643ae2e1f60606f75c5e5e3a509579cc3784b4ca831f421249418fb0357a1e1ba8920c0972ea1f3d849ba4c995df1b067418f60924b0e66f0ef75c45124453224e3f2832f103a0abdd30d31a5452896892cb61273939090958a9cd5e11591cdc8ebfdee2360ba37c6d5e46dd6651194265a2563a26f1b2e895379ce2e1bb151ba8f3fdde2334d079419746f2940f274a325b41c6c4b532ff07fa649e06f9b9fe79294b68f20248ce60f3014784ca540b295379cc4cbfc0de91964f27f94a48d328f968958e848c65bb25818759e4a54443bdd63f8e699282e9079888610ff2ca444b6367b9e6321ef2b0e72774d448c8222f33c9863693888d24e97b88ad05054b51981cee1a9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block310 : Impossible (0x2004004801011020000000000000000000, 0x10297feee0000000000000000000000) :=
  checkBlock 8 8 17 0x43c13f17a189f7983bce28f1fc40cc622e5b4fa4681a6ccc1bd238d8a70def725ca2a7d0283081a7ce6879d63791b41a641ee8331a54107358b8877ba469d12e0c72b12e3fa05031e54e928eb8b875a3d3208177a9c25a6517a686309f9da3c9da2e832666a25a92c0d0f10e4cbdc5389610f3acaa6f4083c99506195334d011f33448fcde23d0e0f799a3c7bc3cc64ccd41bce6878759bc43e2e4f47891a1dff1d3e8144de79a6b3345d3b1911e0739ab950f1fcde43c2474d32a3c9d8193e106651f42068f329cc9f4c87f9f421e639aa064f9954e0654791b43a1e891031fcca24881cd4e66f24c9f8bc0425cc67f87b9fc8f4f8819cd0f236834c88b9bc3fe670346c4f54e8bc55122066f0de730e63fc6c3fa1e8f099bdd0f92a0623e2aff3e83298c184e68dc54ff4752a06f4190e6119443d272d08f8bc553ae1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block311 : Impossible (0x2004004801010020000000000000000000, 0x10297feee1000000000000000000000) :=
  checkBlock 9 9 16 0x99881cd52246d2e651221125b206913e95a8f0ba0de3fab4e60fead0ad3f974733c8a58ba44c3e32122286978793456a3c1fe47cccca7908792847a1dfe25c3dcf28f9986f23d22758959ec539748f2261f198183ad15999e49d08da9e1e75c4443841c3c43bdc3088343bae960f7319e7332752e0a72e9e49d1f4eb133245ef518182b4f23f92c244c6798fb418ac65de81099d34f2236eb11e7f9cd324087598c418c6a721c3ace69944829c639ea227902b27337cccc618c9bcd62e890449ccde87891a1c4d62f0f3fc9e998083cd255ae50799e62a202e5939072641229998cd441bbce57b89912347c9c1ca9945d1e737581d68153932729e4464799993272a4606222204d2730e63cc7340c5b3ad020e6a7729e55a9f0b63cd2e339fe22e6f3fce629c07e6f8d8279bca74b99446e1e8122e194de73318065319265e4f9ccff1fd3295 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block312 : Impossible (0x2004000801010028000000000000000000, 0x102d7feee0000000000000000000000) :=
  checkBlock 9 8 17 0x539ec6f20487070974de4165673212833cc4080e6af81cb482a05e61cc81a04de0ff95bec43df62070f53be4398511def34166e3be37093d9347c81fa44e61350205b26a24a93a4f9868849ef4546c99896a66a71be367b9f70d9787da0c20e6b1b106206839ea0a3963a81878831061133d409347cc35de0c28309210991d04ba8e91d82a1a815798c1bc3bd06f931820cbb2d4a92d549231ca87c74f7408f93bc4960672cdc91a06f73851e2540f26f2ebbc3bc9b250464c65d779caa78d810ea9309cb03206103919bd0f1d7f83a493031cafb0e13a492a707f9df1546e46799fc1194098ce121cde00ecb7193098d1e1f315959fe232749bcff81881a2a709f32377cce1aa5043c6505379f63a52a0a58ac650926621273378fe48e1e957c870a9438a3c8106152a1cf35487bc6443e32f921e1bc879ec9a9508f37a761fde643cf72550ea99589da04282e99191f01ccc2a98cbfcb7251053791f090134e68f204de0de8f21dff33125438f6294de47c3e0629443870c6ca6819bcf30f61f2a543a0a4148290f197bc9421dee79a0b0977a743864643e0639870c8c7340e4a21e1464b490618cc0c1e497333cdde7d81bd227323c47a5a3ca1ee507b86891478f2ef3187f93a6f031a44e643c249687da761e828829ccff48be47f10943ce5a0a0a30ba52aad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block313 : Impossible (0x2024000801010020000000000000000000, 0x102d7feee0008000000000000000000) :=
  checkBlock 8 8 16 0x4acde478ad4fccc12a657c84ebe49f849ca910f98683e61af35291e23ca572a121e42327c9c4a679a94950e152b95094f815a9f9b8f624d1e295e60f2ad72be427c8f7cc264e7f0937f9024e8a91ca54b851e22e830793d91e933fc3c8b8f987a1216c43e2e6f5490f42422e83106810fe73379334fcdd0d4aabc56905475c221247552409bd3a475ca10723cde9798ca089549a672b051a49322a54a56a7e1af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block314 : Impossible (0x2404000801010020000000000000000000, 0x2102d7feee0008000000000000000000) :=
  checkBlock 8 8 14 0x20e1af9049d0671869fc8110d8c9f2791037ba1e8b88b848c96068d9ee0eb39c5df21171ea0c20741869c5d21f27320e126f40a7440dde1cd3e184939fc13f03a190940e2e734087b9d681102489d703117a8a0ef93cab43ace64088ec6d0f40dd2848264f66520681125849d610d759ed072bdf273268731178da06e94255a20683c5c3ace649ba422f271bc253a087409271704f8f62ee903acce651cc7a1d70d1d69d74840c97bac9b177c9bc27c3ace6449bc248f68124c9bcb49a3bd030879bc9b313a53b0903ae1a6f1249326a650695 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block315 : Impossible (0x2004000801010020000000000000000000, 0x42102d7feee0008000000000000000000) :=
  checkBlock 9 9 19 0x1d70d1221e60c7231866f5d2c9f246d0304f8d8c248e067ba2a21d113cd24246a688cdc1e5d63f95e7ba06185119b9941f26729cc24ee063ac5b2bcca6386bbc4c85798dee0af8d98d030889e50e3e4deef06f29cc64c9961a09a6f39aa43187b9d64f1cd4e1d618d224f1ccde0dc84c5c0c3337cbcc117869eea927879a36351ecc2445226357a043c87d7ca362072d5481d6672cbbc1fe2a75a069f08b9fd2f0de9f3be66a9868a707d438dea940a941039d8f792945173790e030bae2e4394a6f4087c8eb8ba766f1fc870fa43833cccde8ba95529d22202590d0e8f7791b1f277a3c7fc0c5798d521ca54c6c38492aa65aff2054a088bbe36591174787f3787f53a055a04d338fe6f0889de67378319bcbb3d081c05313788aa066f2ecb40e14a99c7f37a94488709bd521112e9c2593e452aa5de7d037934a5a58a504ccf4ca95185de0fe957283fa945783e9ee4f1fcde6554c6c1846f5788baa54a2e81f89a4f031aa49ea705d1f81ec6e612a4650593d8ba9131abc873ea047c867049aa4cee18b8494ce6f1c287778424f6952a445dd681822f2d7ca129510399a3aa9339bc9a204a90f72c83ea1ce145d526f52a75070f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block316 : Impossible (0x2004010801000420000000000000000000, 0x10297feeb0000000000000000000000) :=
  checkBlock 9 8 15 0x3bc74879bbd2e7f96a21afb3fc977e82a52afb2d5cb331d212a42bbd2e45e0a02bbbe32610e53ca0a74a7c8b5ac6c7785494c95bfcce04bbbc6543d64e98d877a0b2d2b495c56461fb170a933bbc96895779cb1b41c3c3a44f5cafb8682660a799fb0d3fe06071819ca548674a9e41b60a8f20e1e930b529915798395df0d0793956aff4582672f869fe4cc7cc35df153952e25425e6e56a041172d2b5f222a9572bfe1e0fa831e63cd2a0fd2993d0337039507573f63e12f3377c3409533932798787b3a52eff81a9c10530be61e8d80ce7d438870ce6f8ba0c092878c87174ad6060834382da0dd31911787a370540820e1a1070d8da1e1df03828249f4a743c641df198a841cbc4b4cb0587be416a6f0b5464b67d24ba51622f2d025c5ccae910e1039ba1ce920cef99a5c87bed529d0b591a66266b52a5fe4e895c3cfb2d40b59ba3d1b3e95b197289d097928ad87a331b0974784ecce6e08753632232613fad4978dc8c4641b6326f2d45aa7e362a53a53a0dde1ff330814ec64264a79bc142644192f1b275de23c1064ed763731464da72ad606f7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block317 : Impossible (0x20040108010000a0000000000000000000, 0x10297feeb0400000000000000000000) :=
  checkBlock 8 7 13 0x10d22dd27b8e93dd4e8504aa0c895793724aef7b849a0c8d89153a5453ab607051074a89572839a5420f334ab955e47440857a4ce69511e39ab44de3a4dc4cabc8f2a4ad92b95eefb07f8a91522cf24a8459273d12208ba049f3b9b9fea72b606206810ff3990232a148aa548cab423e3a7f89bbbcfb92aa5eedd0e63952a3c9fa4dc4ab94fd579fe1e420cde950e7053a4223374649aef0733592a3cb96363fc14e6e7f9fc1fe5b9bc0d4e23c4ce4aff08599bbc7f83c9332547456c64c2e50dd8aa0a8ec0deeb5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block318 : Impossible (0x2004010801000020000000000000000000, 0x10297feeb0480000000000000000000) :=
  checkBlock 9 8 16 0x12a890de16c678b8fa9d07d3f91279044cb4793e896bf53a972361f421eef91bde4a81840c3d1b0a1c3e2a98a747f8bb74266f73587ea5c43c8199c7f8b916dd4eab40fef78284e96c2ea3a3f53a5694c7b878276465b09d77bdc8b07b879ff036ea9c48dca22a8f3fe061ca0fa638dc6479021646618ca3dde12ae9061728da793f879072c3d16ff2554e4e48f05b21c0c81a2c3f4ba954ead4878ff0fd7fbdd0f4a90203f52b333fbed0f40c4388ebdc87c66064ab755a12a74a7411f1d428da790e54a81453a9587887cadeefb0fd4a8a713a9522a053ac96c7f4392b178787f053cc4ceff7b843dfa7998447a1f1704abf5fea781b755240d0d08ba061e20687c152a791054292a25502831ca0737ea550f1029b91ef79584ac3e2efb57a4c1fc4ac747d262fd3ca5a04d254f27f0f21fa8e9e5caf77d917095378f31b0ef919070f0ff8783cbfe069308dbbc81c7430a0e920654790f8dbbd2b98bddba1f6e50a9418630c6957f829a04ff0f07d07ebfccf0f3c89582819e6f0f09533bfdbb03126398dd7f90f1baff5482673740c3cff72a0677bdd4e152fd12ae53dc7e87b93454bf47b8fe8784962f1b43c44c0cdb054a9bc08698502933cc9a40cf71fc24c8b959f286bec3f5030f4a9e55e3fc10e9520cc2e5085998858dbbc8c83dabe364edff030e60f71b8b8f70479b495308e71b77830bdc730617ea55ca459fd6a99 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block319 : Impossible (0x2006000801000420000000000000000000, 0x10397feeb0000000000000000000000) :=
  checkBlock 8 9 14 0x24f1122f0111999880a32b525d0553c0c5a822d6b1f538a1414feeb09f8289ebf5f63a449dd7053ec8b9058183fc15d73753a048180ca8b50836bbd6a87117508ef96cf4e9414fe202ef036ba6060494bcbddf19020e068b4f8fe08b97c65deb51060b58cc7e070553c6c969f646dd27583a5164cc7c4fbae0a206e91d7053ed260a4c64fb7cc5420a6f20e3e2d48c9d213e8582a0d16031a0c9f2f0618cbbd2f1b08b8c89ac65d2414b522d3e267312d5df030e95a88ccde0aeb53c341bd1675877c0ceb4388bbad1b23f03748f921a4cdf277a2c86aa420d1612f3a4b66f11b97bbe67194b92f7d822e0739025e36ef97c64e95a853a2c117277cbacef23e7788cc7cef5ac0e0a9d (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block320 : Impossible (0x2004000801000420000000000000000000, 0x30397feeb0000000000000000000000) :=
  checkBlock 9 9 16 0x7b06781a4c2054e3f90349944508e580a6425e1a29dca0b58d9cb237792607187a4cef116a781a1c14491a06972669643ce525df69504362a8b999238d93909d9192b49aa61f2f206728e55096a25c3e9fb0f21a728e553ad6a22d53ae90a93965608799cac0613199e67034b83f4c6610da47519504c3031fa4de3a4dd2b99b949950899cac4c4c2232614fc0c4ce22e55abdc4384ebeca10537d8ff4391e8b9fc7f8ef3fcc605494cde7f9de9d43a5e6649c3fd4e132813fcff337284ba9c285268f12eff0974e8874f8671d2977f831a5d1f3381804399e666d9ca5f3d105a18993ee732d1373bca6a19051338a9e55a111268fa97cf41fcf2ad53a0499891c14e93f819e0a569bd268f025ea32f9689711681c555aff08397919748215065d8b903232813bc20d021ff0120cef99a5d0e25a8b11681a9c4f52d37c5e0a9d8788b9b456a0421d4e21d023a61a0858cc5d3a8306340e5a368299fd0209a9347824e4ee98683be46611030322d3a07f29e726d10336a049cc34f21bc77c349f10f9ba9c93086c5e4e43e0677a7507050da1d26d47a85d6f9 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block321 : Impossible (0x2004000801000020000000000000000000, 0x10397feeb0400000000000000000000) :=
  checkBlock 9 7 16 0x1f43fbec1ccfe80b7497875a043be063991b3f86f75a560a04ac24e7277d91701bdde5492a4939c6c8dc0ceb6ea9ca11de42449d177ea55f6284fb10323836a2440a1af9379f69582abc223377788f881c14de8b21caf086c1487818878dbbc75886c463e19dde1d64f086d052d4149a8b1ccde222730829bc9a8b57a55124344f5de45c6cfeb50b53c85ac6d0e7480f31b77a1ab5284dd15a0ff1b434eb5a9ba870af7d9ba958888d80e6b59ba9e0675820d4e4498e6a5d0509ce1286816b199ba9e0614ead206b58d9bc4de06435d657a4e0a1fc1bb113981bccb3712a7f9da9caf28440d1613d77c6d0d3fad53212a3ac40ceb3ca554e3ac40ceb3ca9d0956c142b5164a88ea0b2b9383ca149557bec22dd681a2a21d5244893c4493a2e20b199bc0d151039888b8bbad4edd40857beca10e9419333ac39a0d5e3a40a39ee1a8375a070525e1ca7993a0afb539428509b8f339a1afb9383990d939edd6818eb4dd0d0f33f824ef324c99cdc9b3d40a1afb57a540fe1fcf295126a19990d75ab5f29f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block322 : Impossible (0x2004000801080002000000000000000000, 0x10293fea20020000000000000000000) :=
  checkBlock 9 9 18 0x4fbec355622c4fe1f42daa4a72640c2994a90e58a3e2f0f162548539534745d1e14eb1030a54b147903054f83a4952f55258a3c54b561e17ae92c4d505ea9e1a6ac1435552539330f33c0c2c5ca819fa1530f04163b0f4a8da254e90898bc157a6113987898c3d273f62e4fbec0289857a471aea68b90f21b177d89117a8bc3d15123038c9f5021525ec3d1722efb087a560a255058b9843685f4a881c35627d478425f25ec3c4157a4882471f4dcdb0584c0daaaf01d61ea74a9d21fa1fd2a2bd07271054a927478e60c2954ebad3e4543a5fb27099588ff20ae90ea74a0a5b4ac3e5610ab10a94a9d41f41f4fd88a54b128a65cae704ca54b17297a2c5064dc3ed2a53952ff274d51117f93a7f1621fafb0d54ec24e74a885152d55396e562a4424a99890e29c959b9fa671fc264a94a96244a3c0b13ea048e9d8b83554f0521c152d5265fa262ff73a551615258b9454854af4e587a2c978fe0a95e86753c3d2f1fd020b1a09f53a162812a49547c5c11e5b8b91617b231534745d4e9f75b7427cba739fa2a4e527c0828ed1f0936827cbe617eaf5d22f42f4610da5ea64739f72b45d1e7e93e6aa54738e74e85ec251747ba4fe152fd0e28f1fa3695217ae93e4874151f171f27284e9b65614e2e670a93941b51ebd7490e2644cb9cd545c264c22665620a74c9d152a62e8f4a9fe1e3a487b547327c21e7faf44ca56960ff27ce735749aafd0715e836c145ea6ea714f238787ea1c29d05369fae939a3e0623b0f4bc81b549f05f4bc05f30ba57a9d8ba064fbf4e70a9438da1f26d0a69d7481fc8a4c90c5b4aa3dd6a1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block323 : Impossible (0x2004000c01008002000000000000000000, 0x10293feaa0020000000000000000000) :=
  checkBlock 9 8 16 0x359d64e6301d47263309620c66d81903127958ce386068518440c9a309b53218453887b84611fd324d12d8183f8da759390308533a5f0f9594e637ca5436899cbdf20634cce46140d7a2644caf4a902cce57a4289954cac7085ed2cb14c8fb0347823e3b39132f925a265f23f5c28881bd3325132f91fa9ec443f5eee135cac0ce599caf52a10f40d7a36a641b5f28181b5330f4948784967a6f9cb844ca4af99584ac9a994943ae8a92be57a95829e47b93747c11f96c14da4ac3df21c30f5488fc141b6721ecc22c5530f3f57a4643de1ea92540c305758848fa91084ce65ea787be4123098283e9e5050f282a5458aa61ebd318204952a67a6b2c42f6727c9c21acfa790a9308799ecbd58c643e57a244de4b41d50a6d25424a8124672bd84c1606830548f30f5e891848f30731acf2bd204fa0fd86a04a911940932bd1093a87cc14b1408979ad521d482a047d5ecac3ccbd0a93a97a6b97a0a8b53a5c444f2264e14283cc9dfa3cc29d624c41e5c2fd4acad52e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block324 : Impossible (0x6004000801008002000000000000000000, 0x10297feaa0020000000000000000000) :=
  checkBlock 8 8 15 0x3e5d2e1099c553e47825a9d52b11d6075be4c66122a9140a467d3941c303395d28a9ee245620daf32c4fa2066d3954ea514e0f33e853955d33381af42f94e08b70a54f241870ab4a714e7908153a0d220a78ca14992949caf5ee29c79a5422d7a17b174a91e0b1819ad4e790bd83848e0681538de8375c143cd4a45d620256833383b85ca12af37e85492a3f27c997b841dc24cdee7ed4c12af3162e1294bd3e6669f4188b94b79be40fb4d7cac44cd3ebd111978a570bf45493e12f95c649f5ebdcf2fb1c2385f6067998f248a054e4481338cc0dd2e13e55a3e8f90ad489ec70a0b0703a5c2fd45952495284fa0c2c5023e8833cccc27df6910539326b3389e9f52282c0c3ecf2464fa5685b4cd4ef708997bf57a97 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block325 : Impossible (0x2004000801008002800000000000000000, 0x40010297feaa0020000000000000000000) :=
  checkBlock 9 8 15 0x74c5c81aa63b0f20629c30c0e3a7e90f40c6d8281cdef2b45cfd7da5420aa7035a9d1787aa50ab10710a936954811d814ea93695c166732b153170574f4b11dc0e6e0aa7d2c51729df22c495bdd17089264da58c0e0a1530f10f9b8b18cbdc8785b1cdee97a0a0b6f743d632b125879fb177daf410aa7828f91d219d4ea906753952a5035a16122a40f4c682c8cf730a5410b03319ee7d5882c49587a1418c3e60a3f8792a4e98ea549a3a872a0685081ba60a7da54da61072a94c60d70f54a9dc243d1715303266fb02a9461e16d622547f748f27d06d359033c87d135d240cf9036c650f388fae9529190da38ba410391904da0ce35d2c9a795488b96c6758a9d7a83042c15d2589063c842ba4797088a94482ba499074bf4b242945879e42b60a758eb414f215b052d9094190539856a9c99132fd455c3174a8e122e256794c84c9e4a770a540e65f53870944834a8389854ab10f20a2ad2c4c2107172c54ee95481b532592241c2a93094e405329502965ae126ac5cae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block326 : Impossible (0x2004000801008002010000000000000000, 0x40010297feaa0020800000000000000000) :=
  checkBlock 9 9 18 0x3e60a6b1cd6206b879ecf37087d9ac879f62666f2f20af3137368e643dc27b5e9347d87ebede6132fb40c7da1e81c74265f6fd708164ce610ce30a640cea721e999c86174c1454e2210f30d153270bed7a950eb1337cbed2a0daf721e395f67ea54a770831c5c22eeb455f20c66181c640cf038783e4c24d82a54e558831c2430ba4a92120553e8fc674a912206375886174d041c27b0b267309e42a61e7e9150f2e18ba12fb04be2efb40c588f2a7a58134db093941f4be224da87c0dd31911274874c5dd60678b8e44a833c3cc29398e1218419cc725053ce6a70f244eb81c157a831c21750a7e8fa0ba6104d1d48e1d5168907bcacba0f70f749f47983ccc65d0f3399e4b1958978f65d3e9123ec7dbcd051ed16a75e81ed628513321f03424c27d8426570f0268fc7b95bdc1ee1ee93e825e8b3de8a8791ca940d120c6818fc67073269ed4ebd9ba5c8c874bcc1e72784c153e0fab10e199cdc137889c33d4a952fd07ea652a568f70f958ad0f3538fd4555ae9054e67419e861415d270a54224c23cd6274887c14eb4a96c8a83ce127598515063a09d2674aa0c3984c9c33d09970bf52a798b84ad05192c5cae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block327 : Impossible (0x2004000801008002000000000000000000, 0x40010297feaa0020810000000000000000) :=
  checkBlock 8 11 16 0x939bdc32b4a8a75ebdc0ecba3e4849fa95415e63f449e56f7708fd08bbf52ae13e4a589f4adee93888bddfabd3cbec4483f53ef3568fa119414a91e6568908cbdcea3ea0aad3f43192b7b83de572f2d9faa75ea5c3e8b17293e5483eac4e14144c612729fa45c8bac4e596943829bc7082633d70cadfa794ab9c135621c2957b97a8189507b7bb841fd2a3eac4998254bd70cac9f7b82caf5fa797d870ab4264c603e9123f4147ba2cadee16267818a1ccc1f426a247b2c656f72d84fbddfabd4b813e549b612852663381be568b99dfa8aa55cf37 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block328 : Impossible (0x200400080100080a000000000000000000, 0x10293feaa8020000000000000000000) :=
  checkBlock 8 7 15 0x11f70962e5073b94eaa90f30996ea0b2f2faf4978ad549162061fb4b9797d7b37021eb126a15f20fd709d5ca256318be829bb2f24f1f03ecbcbe33c3d7a23e23e87c0dc2990be3dac41ef2f47e8a7e845cbe1ebd9ba04091588715298cde0f37ca940ad31be62a549cab12324cdee445fabd978385230322cfd8fc3412599cbdf2088b748b99cbd1f5e8549acbd7e85481f98cfd5ecbc6f7b84ccbc1ba8120e5e0f6b13dd0595af43781d4c645cb450a765d2f65e1ee0af987b543e62a1aaf9394375333ecbabd878a11f30f395d2152d529448dd28ca22374ce29af5ee031b55f25483cb757a2a4bd58c3c43daa0f212e327e99d7a869caf7958878fb99cbc738f9879cae945852a2ca915226675748f2bd2c4548bd43d166121e589d26eb941f50221e81729ee06ff (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block329 : Impossible (0x2004000801000802200000000000000000, 0x10293feaa8028000000000000000000) :=
  checkBlock 8 8 13 0x2da6e0e597ccdf69f3fc122537087b102204f6e14bc40af5ff0f043a0479a7cd5759fe23a414e9568853c9fe813543a5026a9ee1ee701e64740bace18f8408bd40de67913781c153e6a86a99c3d8cf037f80f317239525310e3caf424481c14a63390ee10675e8f60f65e9e43da55c2ff0894288954b561edd1e61fa5f0fd7da7d7a7381e4955290e07929d2d2f5ecc5fe152ff2622a4f94a8549c4694391d82c3daaa1 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block330 : Impossible (0x2004200801000802000000000000000000, 0x10293feaa8028200000000000000000) :=
  checkBlock 8 9 12 0xe70a9479e41e51e7308f828f92261e21a20d0ae90dd4a94af315a038a3cdf054aac4212dd8f87987af4cf171e63746eaf4b18f8212bd2c5bb1f0833384966e530799b99d7b0f4082c63e8386841506509b43752a41887a15521528374ac51f031ba73835b9d27799423746e9ce419ec24f059abcc7c88bbcdce7340852ba4f70254f2813dc161a0295066da7c14a145c7b8f90e27910d42ba60a2b5bab139d1e9f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block331 : Impossible (0x2004000801000802000200000000000000, 0x12293feaa8028200000000000000000) :=
  checkBlock 8 9 14 0x3547ca441632b27d1e354952c44abcc8292a58a3c245626acbc3e6129f37bec394da0fd4fa55e613e03a945d26d47c24e509f74a5efd5e92b6aa8427c4368e8f244b61e66d15a9137806f4ca55e7373fc8f8f34f891c9d1e1d2677faf54204a9d5e61fa671c2f38f85e9c256de6374fcdc35a3c3382563efd7085e96c9158bfdbb030b6162bd2153e48828a9595a1a8196c6d37823dc213338ac4fd2557a9f10d4a886c15aa729c21c27b4bd3e6f7d93507ecbcbe0e57f90e3fe06554785f1fa7b0a91e4aa8f4faf54213ead2a427d5b190214de9595b54224b692a5e0f69f09f28a3e12bd04a9532b7f92b4f91e1123cd145b5eb85baf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block332 : Impossible (0x2004000801000802000008000000000000, 0x12293feaa8028200200000000000000) :=
  checkBlock 9 8 17 0xdad50379b45b479022041d4df056a88f56be43851e385fee50dd6a82a5bb2f3a5fe0a17492b0937441ac51ebd1376e812b095ea84b11055880acc636c15f26f478852a4222dd1e5c25ea541e552b17f8429230505b82a54a911144842a54b15497add09caf60a1f27120a754aa85ab2b12a12ae1414b16e90607e9d3372daf422ac4284795e90a891624aa0a0693cc74ad2f48374b851f170836a841506d52961a10247b8452ac5ca3ec9a8e16ebfd0f20443d422d9f68f5e806d5ecbc5ec3dba8120a7d94209a8ae5ea15ea3c2730f8281be62952f54210a950dea96eb543954a7e97a22443d7aa9508e52f410ad5988fd1032570aa5baff95bdc17a830914cb763e05f3dcdc838783dcb141c64384bd7496217a831bc5f82c7e1a22f053dcb126edd06d378fd8ba0c2f4f2529ee106630835e9b60a0838baf54212afd12ab12f5bb4f10602a495a7c74f26ea14a5708835e856ba482b8495106b13783a512bd05e9e5d2e10a9158e970a0e2f0f4782a5c24a9622c57b311524754a4a9626b2967b87512b315ea84254b13dd7a12afd70b75ff03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block333 : Impossible (0x2004000801000802000000000000000000, 0x12293feaa8028200208000000000000) :=
  checkBlock 8 8 17 0x1064f89ed3c435d21234fa14a582852a7cbd036a1a9f4294b05a78061589d2854f9521b57b199ba0c0fa794183eac495a78a91fae14142a64abd27e6edd478dc5e8708bd588ddbaff0da22a6312ab1043a85523caf65e40c40c8595a54f610306f45e0a3590ef9529b4142f952962414e737439606959e5c29507fc0dd24381f6572ad2cb11caff3e4f2bd08b95b1d43821e4685589f20ad439d285255c22c487224588ae792b43a4da3cbfcf95eaa51e1054491e85095318750db2f021d0b31739428f95aa4958376568754af421d524292b3580db2b429bca182be5ab0f0bd7da0a12b729bc3f65e1e472a572f5ea841e5621edc2dd7f81f682a7d0ab10819e52a4fb8444881ba54210d4393e7fc0d153caf51e10a215ba50a55aaf7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block334 : Impossible (0x2004200801000002000000000000000000, 0x10293feaa8820000000000000000000) :=
  checkBlock 8 9 15 0x22ef90e93dd3a47a941846f428289bc1ee2e7c9177483d8dde6614eac420f17869024781b61a4ea3c1ec9a11726a143a62e954784aba5093e53ab13795a10d478714e8fef903e4e28547886ba47c830c9dd3171f3094eac412f0e2e98b855849853abd41c1422d7a294ad47a8445873095399bd62548284db0922d7add1094a90505b56c1c4a856ac62ef34090510982ab4a92c484879ac5064ac5d3a2c458c5c1ac79254b130839ac4a937c9d1ee7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block335 : Impossible (0x2004000801000002000000000000000000, 0x12293feaa8820000000000000000000) :=
  checkBlock 9 9 18 0x40a247f850c243ca32e57dcbc295061babd39ca514a5e839d4a5ed25fa7c87fbe5cb070a57d9ba50839965fa2f612f34a8465f2850a90fb529cf1538a74e50837ca12425ce6ea5420e9531879c55097382f64b156eab5627f1073c9074e9022f5424483f5fea5056bfc9d9289d84be420df21baa10c29d84886c45fabd97897be42961a1c5f29d2045ea242750d2f6928c89d7c912ad1021e65ea0d3b0958a5c488951f2ad2a422aa94297a7e8fd4a9e5f61fa8f7383a5e6ad0e97eaf54214afb1e6e70424f939a55f674a0aad0b17d873ac4e91f3054ea0c4aa84fe17a7907cbecde82ab43681e4e2fb5ea851605f30af42f65e829620f958c54fd9bab442a0422afb4192d3f4e94155b0d2663f9d21fe121ace97e87cba40f91b9c62ab14155a9d4bc9c0434966138a14a5478479853a06d5e94a8f4349d7481d28558a3d0d1d29d2460a041af51ee92550550881054a3cdee10799eaf4ff08ba3d524883494d3ab16e8790de8f2b42c5059b848c16122c458ab4dedd0ad7c97aa139856c1415a6f39a8516116bd1faad162810b139c342867996d623a5fa9d15a2b4a174bfd2f03074a85193781ca8337a942754b05092aa4dedd0a52d81e5528f3749539856a043da3dcafb7084ce1a8524a9d3840c29d43506125a69c23fc655a97024607258c9121fc40c9a47a761305071418971fd5a5488aa329d0e14e92b33494e537b744dcb63f82b62351282526225492f8ccce1a489cafb588ad1119b9117fa842a51e0ea8f1fd424e92e05f9b9d227274cddfea1414c32506ea5d5a099bf4ea3b5084496ca905b29a851e4ec241152d9e61a0f679212ad25c12afd84a8454812538ccd62548dcf250a3ce64ebed7af7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block336 : Impossible (0x2004200801080000200000000000000000, 0x10293fea20022000000000000000000) :=
  checkBlock 7 8 13 0x1013bcaf10d818e66a8f34e9340e93a9366e6a93a21aa52bd1b275e695044a7ca51d29d81a3c11e77d0e0a4392a2a42553253895549fc82a7de6dd099398810af79881c3c6f82a5e994489f074a24de4f97a733bc1f46f26884c15de4f81b5d2a52651f034e88f21a9b88f879df033cd4eb513e1fc29e0a9f2bc13e898292a57af5e6e7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block337 : Impossible (0x2004200801080000000000000000000000, 0x10293fea20022200000000000000000) :=
  checkBlock 9 10 17 0x8704350e6d4e858a753e8f093a1606089a3c8dde2043e51b84a32850b1aba3d3ea70653e84b51eb17287f5e8265ca4eac50508db95625ea0aa74fb9c1fa874483f50e894e93e1aa6b2121b4ca37a644388899562e5032a64d61174e9bc3a89acc4ca9958a7c0ca99356461c50e04f9947d9aa640ca6f98c5d62a94791707f549cab10b14c849ccab121d5291a3c48e0a045cd32d479d5629f0de23ca91130521e468bbbd4edd1de1b420a6d77849e22b172a651e035964e94ec148b8244b31740499132dd3790d0dd32a650540e4673ac53e0b1162e5a79bc749034348f2060a1ce710289bce7a9a360cb1986a1423c9a32a45629f2f45e843633238291e43bbd4eb51ca4154e2453e21cf340dfa26424f373a93303132184daef099539ba9f0464ea4c93dca54a1c09f939d5ca09e9d4db0382829dca6d7cba51e73a842754223dca1430f5e8425ba9d778588a71d2954795eb510514e8f3549d50be4255ce46c8f5082550eb15ab94508a13f8d505093d2a74d4c9d8788957af423d42204b108f9ac14de1cf352f61220ab1274a15aa7c3e53a19d4e44836a3c7d294a72bd421424f040c653a449426124a856ebbe46213050dd8ba04f916abd037a04bda782260add77a9c4bdca7784e91ef90febd3bcda8ea8420ae94e834b748b90d48ad5621175aac41d5621941f34f1d9344ea3e0b2353882a443a54e8f509ce9f3983a53e9d35411f172c53a9510d4a9aa4ea243989d06d9ba54818790f435de4fa9c14b0547839a3d4e074c9e0a8f3bcbd4e8d50d58292a8f8e836c155ea114a1d26f074a74db378284dd4a810144df49a6a0a8ea556225b174349d50d3e23a8f162812f4274a521825562529024347cde1e2f40fa914093eb157ad6067b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block338 : Impossible (0x2004200801008000020000000000000000, 0x10293feaa0022000000000000000000) :=
  checkBlock 9 8 17 0x10d798112e79aa1a8582994255ce8296a810ea1d5051ac16d4e7b47863273058684be333514b4163220a8b53c35e62029508b47b950545dcea5074b95221ca63117978ce6f4a90510f84a1419612475d2610852e874c162e5aa7c212e74762e3eaa422e859e8855aa323ebbe3642446e2e77a0705095308e53bd032129529c9f5a9742d53e236b54ac748485acf51b4894a549f5024447c88d9bd174fa1429d22a514a27c26ae930a54a58b94f051224fa22102a72551229a7993c614463213331a54a527dd2b58681f50317052bbcb2117779f4868e2b5409ec213234352a3bcf91030310aa90f988888a04ef52840a225f43cf954c644d552e73e824632395d35d1de850849d29124c0d6a6347ac4528a55a8279d45d074c3d52272793a54a8b030b9cea52903162b51748b31a54529125882c61254cd5ce5a845c161a9f328b12a47b224a70955888953c142544ac247958813d62a744ad41e54e4a88ba9e0a54884a54912a562e740af42955208f40985de1de4260a73a54a9095379160f28b54a94fe2f42a4c62a5ce82a54415f2a13a8ef39c4097b051def753884a9c73aa40fa81848f2910e75489198c39cbb172a50384a5562d5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block339 : Impossible (0x2004200801008000000000000000000000, 0x10293feaa0022020000000000000000) :=
  checkBlock 8 8 16 0xa550cdc3dd422657a7c81e4f750b550a58c3c1eea1778b55e9ce4fd0c538a77793e23c85588e710158b942b4c64faf42657a2654258bbe8627c2f532319e42f49f9eb9c11e63588635e93eb535c8c37899538f95088929c4494ebd27d6a2369f053ce4f2bd73bcc5e8a74091e6a858a3c890814353247a9c14a81539be0a0a747a947cb549f508a70714494ebd03894f3143d021d28923c2051f0f9b8749261ab15ac0c3554223dce12a794140596a97b1b4a8fa12ad55091e12ae7285527f05ec6c8f8296a266bd1255e9322f6666ac1c8f739acc620ad5018e6f0f5e9aa7b1aa8f81829e5ad514eb512f8ca370522e09998b552a82b9de68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block340 : Impossible (0x2004200c01000800020000000000000000, 0x10293feaa8022000000000000000000) :=
  checkBlock 7 7 13 0x47c2850e2060af90e7589ee119479b50ea9082cc56221eb14153250af43ce3e2134b8792d11e87a0487af60a11e5299c730e639e12bd0112bd7399439b766210a6f20632a958c5c3e61e21e8182a2c4e50223d52152816e97a14b40c8e0a20a811028f29452d027b7b81ecce810992691ea95891b11996a3ca54cd0eef (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block341 : Impossible (0x2004200801000800020000000000000000, 0x10297feaa8022000000000000000000) :=
  checkBlock 9 8 16 0x1bc39b9c21de6a93bce53e43a632119748969c60a8f023cc35782c350a47c10a939ec9a1d27147c14874e82d49f1f09d6ea5a50cf410d3e6771f8cba409cc34c33b8c840be53593c15e60dadd2748d872c6c9d8ea233d08ca74899ac15ce9f0a1465053689f071829d3274e872c0c43a2e50cf48b1394793a43893c3c6f4088f45c148fa1e20a50cf47d4792740d3ae99b80793da7e4f058688cc5c8fc0c13a7137a0482a2c3e67a7489dc6c8dc9e0a9f79834a3d1b20b1710e09e879c90ae573a941cc9a1d31726e86c0d0e7388710ef90873c847489e60534794a6f3ccce1bce7170fa1ee1e8f91f4661a0b53d90e3947c0c14e1a4783e9bcce4351981bbd020878dc3c0e66f86a1e4791773a141be1a0f27393cca45c86877c8cb6871bd1e7d0de46d3279840c5d034d63240e0240c8d837ced1f193eb75520dd549e64f01f25d27c5de6730f22d8e626a4b1bd0a3bd4a7c8415f2779528506f42ad4276a932b768a8f0e78b917529de72842bbce55a87f1cf172a4ef394eb1b09abbc9601c51f4f9992c135a7d5e47057c92740c8c92d415f285529ca2764d26614a859dc6423e76e95ac353eb1102376064f4224ae2853b43ad41e50239636dd2362967284846d12a958b9c9e08b25c1412e36dd046d12652763ee73f8b10ce8b1ec22c4e532673c9d20a53c8e94094d0e3dcdc22e8195dd29d26a08127a1c43ac48b07940ba5531b8784c9e492c1421b4b3c8811e5622470d0c29d829ec40e1a8d846cf34587a1dde0dd93a6a82a3e88bcc13584b9e7a247453cc4d4f6295e72740e0a9d09cc7cb1a09450f7033ce0b0d142272791cb1f23e0caa984ac5ce45d3582c6d3ebd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block342 : Impossible (0x2004200801000800000200000000000000, 0x10293feaa8022020000000000000000) :=
  checkBlock 9 8 16 0x3e66e951454391f1fc6f207014452add014327819f34f378ff0509c901389e6460f27b1de8f50881c9c0ea794a89982b74f92d4a179a7c08f04d9192d8bbe50342a54de2042049a6f11e952b53e1d48ba2487032a3e069523624f538890ee5099144de43aa407591a2f533d91711749cbe6f0eb234451e79a7dba1126f02ea44dee523c45c74a1d1e37a5455c8f999193a64637a7d6ab108f2f89193993d3df208940d3c8f096be50a958b811ef996c5c1f28526c8dde3bc4eaa48b043a751ef9508991052c68b19424fd04ca3e62952328f86f0fe87232b18baa48b1ee8287bc6c4660a7b2687b21d1eef6eb5448d257781d31b308f958c8d3e2471f27c265de2f888c7d0e7981de3b8dc8d3e791092ebf5421d2f3246870a599caeef079918b10b13cc8d0e45a7d6a09a7f11779858cc50981c7c1ee3c985324490eef09991a7dbabd0dd5890e21d050f340a370902c64685478874153a8d9a458aa53e2146a89bac4d58f8254b1a2d3d3ef346c8f135849324d46f54858bcc7b47d020b179d4d3e7f8b843a05112542788f46c47ccd1143899c051b4aa644ce22b17281462e7f11779c7c4d62e99a3e9183d9e709264a94e9394c51f8da7d7ae7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block343 : Impossible (0x2004200801000800000000000000000000, 0x10293feaa8022020200000000000000) :=
  checkBlock 8 9 16 0x3a51e49d2ab114a2c40a54ca04953f9be0a08f3fa9542f907481e60a531acb1309fd1f1daf45887ca55aa03c9accf4b5e86ad14868996e8d550af4c243c40842c1442a05bad52c420672265babd29bbc9f0de5082da3d3e4c8990e95ac348f0b69f10f9da0a12add33a056226a91c7d0f2941ba953c8895a84c9e4ce8113e7789f5ac343f5429d5ec0c2f882b9d3e0f21552a414815283762e956a9bc4dd0a0bd2c5bb37436071f338992729526e09cd7e6ea53564ef904c9e60a265babd14a2152a5e858c65ba17a6173c5c1f281434de73a7cfef30876a97a07b879e447a7c1ba5acde3e4d44166e74a0452a761e4faf6067391b20abd052a060a9f3541f2a10a550af4dd8fcdc272bd8f843a0a812742b4694093a6b4fb9de68b (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block344 : Impossible (0x2004200801010000020000000000000000, 0x10293feaa8822000000000000000000) :=
  checkBlock 9 8 18 0x1fc1cf3d26a141d4e6bd0b6215f2102732a4be9d11d4788d9e67bccce9868389521ce46409d41ed03173cc2373b206f33e6660f6818b9341f33b25a6a3bcea55cf7439351d6128ba3d3a27446e7a5e89ac652346d3b09828438549d6129d1742e90208179c253b1708dc5ce613b4346c5d84af4e5739843f84d25b1b11796a3c23e6611b77cce767c8e98bc350a1f20a09361b3b3e4ca0e98690d7c9c44347a14738288d91b8b9ca8512d8d91e445ca4d05f4282c9d4e65d7382a4e63fd15ba1de40c55e6a81861778ff339dc6423cd677be50901ccc32f8c9bb1725e8d871478428d54a1cdba4d5ce75040e8697d063224f0309ea964e8dc5dd222e7797cf984c153a6f0445cae72e8ca375522f5f23a813cba852f4a90752e97a738d81cc28a5f9888bd1632a932b749547899c44549117797c7306599a6a969def903bcca4d428f95ec161a0619ac641ce618c9ba5f10d30bbc0de851d42c8868de6a658c8736eaa42c917739fd3a9904162e5ec6c0ca818c9d30d06f2063217a4b74a74c210d749847993820633171d30d082a7496409c4e60dd77a3c3965a82c6c26622748e982a5a206812943be22858cc3417a4b0de8f308ef0a54796c799d30d81a7676b5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block345 : Impossible (0x2004200801000000020000000000000000, 0x10293feab8822000000000000000000) :=
  checkBlock 8 10 15 0x3aba4874ea1b19054cbc1647137c153a1274ec161aa51d2102e921d3a1332f6e8e913a2751774a2c8693b05529420998b94a24f3b81a756af313a1198d93b358292a4448cc1482a748f45845e3647a2c26a9d30a1d52e712a082cc52ae7049cf27591a0aa1309164c96a2648ba4a1e5161167384b9cb5074a54999a9178481434598ccb3544a03058d84d48b3e532528991e68b4496b0586893a64494c223e5d294e286ba509109979d3231474d4a984b9c91923748988f940cb2496124b084d15f32326846d259ac25ce0e2e952c153abd (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block346 : Impossible (0x2004200801000000000000000000000000, 0x10293feaa8822020000000000000000) :=
  checkBlock 9 9 16 0x10ee72f4c3251ba509cf0913a4a88f6e8dd5e9ce50a6411eb17297ab516a16b275e893af5ce48c91ad61a093ad5632316ae74798c4760a5a81325a9ae0ab18683e5626f162b54e80e94ea54a53bcde04ec66866f6e86b5aac51f031ba5a84ead4de508b617a8bc6c2b50a93a75cef303ccf305568f35086eaf4285f30318c20a9d6e96a50bccb614382a3c50bccde0d68f15a87105448b54798c41482a755a13a49d5b3535bcdce8b08088eba445c9a4c53a8dc24994a9bd621172d9855a2b448d2abd23c0c66f264b212a328ea990a9264ca1279a9652a0b2633a9bd1e56ac5ba102ad1ba06e9d91af4436223a438c34dd918de22f093a45e9d3231bd2ab15a84a8ef43c8c254095929e57b2323cc2379d44a8254c28daf6467e8de7f5084ead42d5ca4d4e59682a47130cd53a105938793a9bc32a64265cab56eac4265ca0ea6f123172d43965a5a888b95ba990874153a96899c6c237592ebce2f095881178d96692162654ccc420b3548cb6194dd414b52e8f64cc257a95084a557a1234a90ebd3fa85ce73 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block347 : Impossible (0x2006000801008000200000000000000000, 0x12293fea20022000000000000000000) :=
  checkBlock 9 9 16 0xe6ad4bcbd051fa738e75e837c14e76aa36950fd5e96e103529e505408266ef3c8e154a949682953f3597c641961245cef3cb9c81c163612f8caf5aa830a520e1a14aad22ea1070c34a152a0e360c6a505d4f82f4cae70fb8ac354a6aa0c40636a19e9394044f8bd419de50c260a0b586c5414b4b5a8a1828a515abd73873af41966a86a2ea541c6dd22945ead5050a55eb9c1c2793a5ce829175b87398d7a8317a0b7a7ce60a1f2fb8a9fb0d1fa17b1b829172f44257a8373b552a7f07d9d57a4c909073c9cef84c14515062f60a73ba50212a3caf420abd0995aadc9a3cc0c4c84acf5f65abf61a086a560a5a902b704be32750ba9f32873aa502bd8da244260a4a882a0c45dce0e9119a7c1606633bd071b0b51d86d0709e65a74a0a63418fd7dc3446636d552845dd297a0c40cf224e811020da811e4c71b40d0705089959092974525d022952b86a36204464ca6341ad48ba6645e2a02328141ba5059ad5d178da567eb9c45e2a97a4e7ebed7aa7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block348 : Impossible (0x2006000801080000200000000000000000, 0x12293fea28022000000000000000000) :=
  checkBlock 8 8 15 0xf9254e904abe5f65a9ce9d095cdcde0954e9bdf617b370958287da7d7a9d5a84ea7c4e8834faf5cf090dd9a8992a46ea751f4abf41fd6a4141cd0eb5539ce20a9d036a64bd5a94a6e909739fc5e8bd739ba82c7d2a2541fd7a135dedd0953781334f9ece4fe22a7f5e8294fa53cf4957793eb514e27a829fc82a7d7a14f1114ea526452a55dee7358888a52657a7f16a2d532202b52154aef053a95ce9f0b54c94a264a57789917ae72d4fe951320c3194253e132529fca7a7c1fd324d53e0ca7f52c661b0541c6c1b53e0954ca24a52740a786c65de1b53e838290510d82bbc12b0577a749f10923e41ba53e2330577a9d6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block349 : Impossible (0x2006000801000800200000000000000000, 0x12293feaa8022000000000000000000) :=
  checkBlock 9 9 15 0x3be062d5fb4b1dee71fa1018dc5dba41825e3215319416127ea065e06b8ca048709521d1798a32e777b544363221ab57ea0a1d2b5031a0e724556a8cc36361070d10d34bf4105464c70d4184bc34bf1b97a061071b10f038f8107192d61a73ccc21e9641c0cd508bcc65a0873ccc5ce027a0c963dcbc39cfe878cc6ddea5093c5e9641882a4e65318f63ec49e0b4513193bf493ad4939274b94209786a12fb7ea2a5f9785495c1e48cc14e9369fc102b52bc0cfd8faf44356a1e5ba8c93d0a943a75ce7d8fb039d3b159e9ac3bdce8784895a2a8bcf486cbdfa4143a488ad61337070a05ba9b8a574a5e5085aa060a830f9978f22754a82bee4e12f5a9d3191e49ac145287e94b355089c9e48c939889d30d45d6b3703f4ae5d5e94a202bd45c4054b2d5a8869535eba6320216135736cbc3189d52a02bd0a50a2e9abc360a8308c85384d5c9bc5d0e5e839a0c4d4e6bd45dd20e64094c3a60a8311974a0abd8f82133540a233d77b9e3617a0b5a79760a40c6c6e96a1e44054ab53767a29452ad4797481e4e2319226d02b9767a4ead4a582cdc3982031b2e9e4815a8796e8409e41cc9d2e902b582850a0a7327423f05294bab574a0e069f (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block350 : Impossible (0x2006000801000000200000000000000000, 0x12293feaa8822000000000000000000) :=
  checkBlock 8 8 18 0x222b53f57a992a41e5fa2e896c0e36a505ecbd521d28296c93a0654bf40a9359d23c8d45d2d8e77ec6c1e5051a9d281529d410d34c4486a656a5483ee2b0d20a22ab5348de0bd2e9e443632e90f30532c6d4a7f05d5e9fa1f6f95287790d7e9f26b2f41f254a5e5a8c9f6a5978164ba4d0e2bd206a582816a7338af45a9bc8109bc5d0d8da068296aa574a7445c748714eb9cdd074c0e3208393cdc4260a9d739bb351bb115ea242f61205d3f4bebd44880a94ef0a574a0abd04195d7a898d8e6a109d84a2a222ef01c5527f1ad02e7286364b87094b2d08193beca12d65e13536cdcb5086d3cda2f6131b0425026d8ca827c96b0382826b37829425ac241e6920819aa1a6d4745e90d8292f4521a15281739427f2d66f1b23209aa049d9b9b60a5ac0dd2ad (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block351 : Impossible (0x2204000801000800200000000000000000, 0x32293fea20022000000000000000000) :=
  checkBlock 9 8 21 0x15b05023e0a854181ecba36a154256cdc9d3fc2325310f4392aa1232b525e9610b0f12ea1097a0ad5d22b44163e42cdc19c8f829174fa0cff043a0b3996a84579fe036a3e0a74a0c11ea14f8a11430592857a0ca174cdc4bbfe6a637ca94102ff8788abfc9d5a84c6a6810fd4ae1eff6e846502b50e97f96c3a48f40a0d3e033c3c3a61e8f2b93e830851f51e524814ead425493ba60a10e82d5c99ba6330d0f61ca7b4b8729e4e95abfd4ae10ff01ca5f8ca4b53409ff0f2989e57872a04ff4781c2818791e5f2bcf61fa2756a6ec7cff14a2a5022853a7fc3d0e0809753e632727ca948f098a04f30f03ece4e13c81f4f3393863e448630fa8127c8784ad44251b2e95210e5ac7c3ca3d0f40b767a0a5479ff333f43fcf27c92f0f08f2be8e7fad446d127fb752a46c36a3c1b6a244bf48da94ff0630a59ba7caf47d064b8408abcd53e57a3e8325dcb1903493749506814c4ae2941ec294ce832b90e818fc3c23caf11e7b529fe2331b2969bbfc1b4799c9c23da963e84ad5d2106631ec2766a52a7c2b4c63d8878f841a955e04e974a5ab9453e6d12540840c7dd2479f22942963e8bba4dd4d4f99bc3c5780f2af9cc6c4253e9d2e91e225020f33918d4ab582af48b8a9294814f82f53740d2d1f8788109f0ea8f46c82852444793e3a61a8da960a21c1f4658c9170874e9ff1f74a941ff19528894252a4251904fc262f3174af429b093a64e42636232ef86c156ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block352 : Impossible (0x2204000801000000200000000000000000, 0x32293fea20822000000000000000000) :=
  checkBlock 9 10 15 0x50816a9d419132d0874e8835ab75c208f4ead4405121ad1edd5ecf47e834b8441af56a2841c29d5281ca759acdd7a83070a744493abd419b4910a57097ab58cba42755a4888cc746d1de0e9479b52d0da9d4195aa5099418994794a40ad5c22131b4348f2441326d244c73501c5065d26a6a9d2957b05014b4b9ead57a106bd08796b3d31a951e047a952a2045ea3c2051e41b54f30f0e18d84f57b373548f3c83e66ea54aa5c47852a3c132959ea5b1b7082661e48a3c956ac14ea11b4ac1486a369f039902995a838ad4f6123054faf512af0244cb373549d3a836a643a4da9f0e626874a449f43e4a389de21e1d26d93a452a9d4790f057a54da87a649127c9d1323bd3a8f448991328f35427ca5408103410fd409bc8f9ba961ee906d4f847c3d321372ec64e952c140bd354fd9ba561e2648790f4c8814f9224d82a2506059378ef36a641b486809b2d9c9fb4d329bd32953a40da875281bd32349351209c9b60a4d4a81d2653d8e636af4990265224a964de49c43e7b2521aef254da17a9f1bce30547a756ab7 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block353 : Impossible (0x2004000801000000200000000000000000, 0x2032293fea20022000000000000000000) :=
  checkBlock 8 10 16 0xe108f7c8dd5ec542262208f2764a6b7c8bd7e88c97a7572cbc4e814af92f4d68f9981bdcae12f42f4369faa52d4d68f4183950d7084ec25f3339788f82c9c152956a97a0d52f51f0f3fc9f0524a986c45fa384ff21a7fa9423cff92af5ca08f4b8d57caf49f84cbe6623cff04ac24c60f697d1d1e12f72ccdfebd010ae12f4f2e54265e23c1f2e52a68f2f93a0a9f3987ea3c97c3c3f872870c3df2739ad1ea525e2042944094a6335cbd0f47a0abd17a49e5e82a7d06a7020532132f93582a4a59b8a56ac5c265f26b4ac3d0541adc23dce4a873a3d4a12a8911ee75e81bd2a2551286bf4112957e88172b9c7ea7c538713d9ce1337ec2622bd39841502f904e51ee59ea0ae70e54267abd22e07cb94ea811c25ec360e0e1408bd86cce5e82a7c5283a9154257b3d3585297a3f61b370a2395093aa3d2a82add06af (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block354 : Impossible (0x2006000801008000020000000000000000, 0x12293fea20022200000000000000000) :=
  checkBlock 9 8 16 0x212e78ba540fe3e9d52abd25cb707cba50a1bd2a7e87f10537c24fd3a822abd1d4b65a985629f0494a839e665aa551253816b3d8bccc2f56a73c9d620fa9127c2f52252c1406399c256244ad6060fa17ab53ed12957e84cd3efb2c477ad41dee7465627d073b862e0b17396b3377af445d2a1ce754f94e0c6b50b54a9f5620fa912329711773a0a5aa557b091177d94efda2a0416a9f5284fbed2a7482f632e13ecb52dd123e474a0425cf2bd538a70a5bbd4e3ec6429666fb0b78cad56212f99becb57e8829bcbd17ab529651dd247e0a23e975ea9c1f4a78c8464c6a74888fba56ab181c3405b9752ab12962e2960604892a3f2de4f1740d7a77870a7c3e886ad4fe0ef319e54ea514e3856ab1968b529c1f4a79caf4e10a7529c21d57b2f1c227c40a9d4a0a752d457ae916a4cdde4b5334be1a4cd2f5eac63225f3d09ca043a5629f5ac342c5222454e25ab129d6b030953f9120a53f8ed6a2254e80af60a01d67b0515782a56129f294a713e04a9967a7520ab7848548ea9753af40256b2b199c252d4467a8cbbc294bd988a5032c257a529274cdc33d4a85395984a5a5d294e1589274cdd31773c6c232bd4252e8283cb9d054a8a50bd73a55053f877a5c8c9f4466670322e45d2a5484c636e74657b095882f4ef4bc648caa43e523093f54ed5 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block355 : Impossible (0x2006000801080000020000000000000000, 0x12293fea28022200000000000000000) :=
  checkBlock 8 8 14 0x9f1621fe2e39c152bd0bd739fc80ad4b19bc253e7e9cc2a4bd8fa2e0e74c9adde2d429e6b051058689bc5d6ab14f8b112d5a9ba425ce95084ad52d3752b170132414aad432b9d2d9e85ac356229c29e730d4260a9f3fc6c5a8bd539521422154e6d254de09182a648da84be1d31722e47d3714a815aac40593a96a852685aa9dd208ccb63686a6eb5589cd3e29448ac49502c53253c363305053c14e626e9f58ad5df03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block356 : Impossible (0x2006000801000800020000000000000000, 0x12293feaa8022200000000000000000) :=
  checkBlock 9 9 15 0x58a7cef1d29d052bbd625e93e2f4a55a9f70d22a18ca90e7399aabd589d30911521a6b9ebf42f49f8485aa0abd2a41f26b9ea0a9f4e81baa97ea6422e819795345cfebd0dd3ee8a26b05284b58483766b3d7ea7ce72726610d8accca593e5e8f92f027a6386a948108cc365e73ac6671547dde9703549319278739be2e1356ecbc1b50e6f5492f5e84ea041196e9ce6b4091f43b540e79e8dcaebd778369a4b111940a742a66abd22240ad45e9de4bce92a4da274bd0a936ba4b173a0a7e9d45a97aa14f818d32b104cb75372867a21b478287913a4c93e3ebd031a94d5374265ba295cebd9e8739f50d2d4bd37562ef17a295628882f6773717ae90bab15a85e879529ac1ccbab113539ba5ce5084266e939d23a63f352764edd29cc360a9f3f88ca0a132a98fc3437505318fd8f8febd25a0bd84d5dce025c65cf5758a964b4dd0c65e9eca50d50639ac64dd4c8286326352886c64dd5892e5eef4bc6c0638c9fa5a93d0e82891123052d44899d4a11b98b74a51398c9196eb847eaa46d04153a3f3696abd8f82f4998290e4cd6209198c153a1c35125a82a3252a763f5316a828e116abd294a3a1c4c53b5297b0504099e665aac6330d10e21c975286ecf57a4c5631b77822ee914b05374fd4e9026d096c666e8690274ad426ee921c4ec14a1368dd7e8bd5a9cd3f03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block357 : Impossible (0x2006000801000000020000000000000000, 0x12293feaa8822200000000000000000) :=
  checkBlock 9 8 19 0x2743e54b0d10d5abf5090a15a94a1c25ead4a58aa54738f98683e5f6a54e87397612b102c53aef162bd8c9117e8f93bc2d4dd77a04102612d4a577a743bcc27dc362a9713384882cd43e62aa54e899c242a4ea58a042f4d64aa0a4247f295f29d4b8e90f94eac4bd2227f1d2b510217ae7414a13684ddcf35444fe5ac2417b4597bf4e72709d3a4ea13ae9739421fa6125f191171e40c2a92866ae93ab9d055e88ba044457a2062e5b588232814e9115897b515a83a66abd2944acb4042bbe033b45e7a11177a1b3b589d214b175084a9bc3867aa596ad4295de5e8b574c640a528af4792867a38439af4a5748275de5d2f562e70272e952ad61a0d2a55ec14fe20415319779c288ac473af47e84eac4bd8c83a66a0bd9eccddf5773a0b0917a2f4fe7e8bd88902990889d3374b61a10e34a94811195888c9954a889033b77942b54bc6c232614e89d7488bba422f19749ba8293a7ecd57a04eba6331752884c64dd2328129409dacc64dd2d8dd4094b33265620bd3280952dcde36529750d22a815883a49526974811397492d4e632a54eced6b03 (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block358 : Impossible (0x2006000801000000000000000000000000, 0x12293fea20022220000000000000000) :=
  checkBlock 9 9 17 0x4242b62a7e9128105aa05ce528f9254de9d2121099aab53a40a5c4c8975888bac56a17a7f50874d1412b05379422756b0909d1d52afd569cc2c60a2f56a21ab55693739d421bc5683a4eb378b932e72223a5055697ab50821bce72f4e6a13f8222a15e95b09088ab61ab54bc6c424b54b8fd5091202855b3725e6a753984896ab140858b749712ab5132fd2953b0303ee8b2f2f8fd12ad537840bf40992fb75fa5a9bc1fb2b40bed3e1d273112dd3ec13efb7ca749582c656f927df62f56a50c2414afb374a14f839a644ec5c4094a9f4a97afd3f811186ad53e8bcdcef1fa255aa1faa14f9bc109abcd5174f84ad5ddee702f66ea1202dd8b81e5bb4b778a14f84654b050514ac5c4a8816ebbc7490d82873295429f378050cf613571d236c7e6a8ba7c12b099a88ccee3e8bbbdce7f8d83c9b4fd20aa50369fadd2866e14282a64df1f0a54ea1aef04abf63e1b5de5a8254da3cb74b54f8fd0957ea7cb5379ce061f21aa95105254b1849fe572708da04c72f47c588de1bdfa5ac0c8185ecbc8c88ccbc795e9aa4a96218c889e4b14c9244a884a3f3d255ce7f8dbbd2ea7040ad56213e970bd829d21cee94f9fd5a14aef0e6414e93fa7c82b55420e72b8b54c9f6bd214a1056c6cfb2f9429f448d529414a6a9c6560b18dd5dde971326d20604d52c15324291b212f90b18ca0aef40c3cbf41c562b54ba045a9f67387ebec82b9d32354425aa812941624984a06653f4b51d27d4baf54eaf (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem block359 : Impossible (0x2004000801000000000000000000000000, 0x32293fea20022200000000000000000) :=
  checkBlock 9 10 17 0x73b94529aa434869ca8f5898c0798acf4c60c68ba65c210d1237ca1272a3cc67f5897b272669711e0c71154a5e0993788147c75aa11e97b85caf706e9e5c20deb15481f51e06f9bcb51d5894a4752540b85ca037d5e5a938479fd626b25d2f7c88882791e57a59627925d2f5ec3c02551e9996be4bd2320994482650a54d0cff314a854b54102a52a69e8f054cc51e1baa96a9fd631787adc848f923248d19708eae526608137cdc96c3df23844787ca3ca52a5c32d4351d72ac414a7f4a887a1285588eab708f87892a4709739fa5baf6a62048f41415295379fc21ef936a9c06547a9d0229d4a415cebd137434bd2a66221ae123c817285e9ec2d4f6389528187ac44082a4ea44c3c47be52a828a93e42a51e254b51f31540c3c40b9562b78babc3e60e2952a03aa953a39a1af941c4ec2439a1ae55892f1620bb2f8494a7ea7413b2f84be48ac352e0753caa41bdca99b84e711e9196abd28a2bea799848d3b095e9fa70cbc47c144268e10d97be4e154886a472d5aac421aa57082d50b0d0f952a7472c1d6282882c356e7f1093f53a213331fdf225f3348e1a1632372a5e4e4cc45d058383c92a5b12a829bcea1cb33589cc7ea4e109a2a55f20d64a9d4b172a0412f99a25c217b0714ae5589f25bc355e277070a214b1154ccc22263a4a32b504782a9cc8f3784c9bca940c95190df1d70b95ee9f (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checked : Impossible (0x2004000801000000000000000000000000, 0x1029140000000000000000000000000) :=
  (branch 100 (branch 99 (branch 97 (branch 88 block0 (branch 123 block1 (branch 130 block2 (branch 74 block3 block4)))) (branch 105 (branch 123 block5 (branch 74 block6 block7)) (branch 89 (branch 126 block8 (branch 60 block9 (branch 49 block10 block11))) (branch 73 (branch 88 block12 (branch 95 block13 (branch 74 block14 block15))) block16)))) (branch 101 (branch 127 block17 (branch 134 (branch 88 block18 block19) (branch 71 (branch 94 block20 block21) (branch 141 block22 (branch 64 block23 block24))))) (branch 97 (branch 105 block25 (branch 123 block26 (branch 129 block27 (branch 135 (branch 119 block28 block29) (branch 141 block30 block31))))) (branch 103 (branch 77 (branch 117 block32 block33) block34) (branch 95 (branch 73 block35 (branch 88 block36 (branch 63 block37 block38))) (branch 91 (branch 88 block39 (branch 116 block40 (branch 74 block41 (branch 130 block42 block43)))) (branch 89 (branch 106 (branch 88 block44 block45) (branch 127 block46 (branch 134 (branch 94 block47 (branch 90 block48 block49)) (branch 141 (branch 79 block50 (branch 61 block51 (branch 55 block52 block53))) (branch 64 (branch 162 block54 block55) block56))))) (branch 77 (branch 88 (branch 74 block57 block58) (branch 83 (branch 116 block59 block60) (branch 73 block61 (branch 68 block62 (branch 63 block63 block64))))) (branch 87 (branch 73 (branch 106 block65 (branch 71 block66 block67)) (branch 117 block68 block69)) (branch 83 (branch 105 (branch 134 block70 block71) (branch 73 block72 block73)) (branch 79 (branch 105 block74 block75) block76))))))))))) (branch 99 (branch 97 (branch 105 (branch 83 block77 block78) (branch 90 block79 (branch 110 block80 (branch 80 (branch 123 block81 block82) (branch 75 block83 (branch 125 block84 block85)))))) (branch 94 (branch 105 block86 (branch 101 block87 (branch 73 block88 (branch 77 block89 block90)))) (branch 106 (branch 89 block91 (branch 73 block92 block93)) (branch 88 (branch 101 block94 (branch 89 block95 (branch 73 block96 block97))) (branch 112 (branch 82 (branch 105 block98 block99) (branch 79 block100 block101)) (branch 82 (branch 121 block102 (branch 124 (branch 105 block103 block104) block105)) block106)))))) (branch 101 (branch 98 block107 (branch 97 (branch 123 block108 (branch 129 block109 (branch 135 block110 block111))) (branch 103 (branch 90 block112 (branch 115 block113 block114)) (branch 94 (branch 88 block115 (branch 116 block116 (branch 123 block117 (branch 130 block118 (branch 151 block119 (branch 158 block120 block121)))))) (branch 88 (branch 90 block122 (branch 110 block123 (branch 115 block124 (branch 125 block125 (branch 130 block126 block127))))) (branch 112 (branch 82 block128 (branch 79 block129 block130)) (branch 82 block131 block132))))))) (branch 98 (branch 103 (branch 77 block133 block134) (branch 95 (branch 124 block135 (branch 129 block136 block137)) (branch 88 (branch 77 block138 block139) (branch 123 block140 (branch 130 (branch 79 block141 block142) (branch 67 block143 (branch 60 block144 block145))))))) (branch 97 (branch 103 (branch 93 block146 (branch 123 block147 (branch 129 block148 (branch 135 block149 block150)))) (branch 105 (branch 129 (branch 90 block151 (branch 126 block152 (branch 135 block153 block154))) (branch 124 block155 (branch 134 block156 (branch 94 block157 block158)))) (branch 93 (branch 110 block159 (branch 80 block160 (branch 75 block161 (branch 125 block162 (branch 130 block163 block164))))) (branch 123 (branch 119 block165 (branch 129 block166 (branch 114 block167 (branch 134 block168 block169)))) (branch 129 (branch 90 block170 (branch 110 block171 (branch 80 block172 (branch 75 block173 block174)))) (branch 135 (branch 75 (branch 114 block175 (branch 124 block176 (branch 149 block177 block178))) (branch 69 (branch 130 block179 block180) (branch 63 (branch 88 block181 block182) (branch 51 (branch 106 block183 block184) block185)))) (branch 141 (branch 75 (branch 114 block186 block187) (branch 69 block188 (branch 63 block189 block190))) (branch 75 block191 block192)))))))) (branch 103 (branch 93 (branch 94 block193 (branch 114 block194 (branch 74 block195 block196))) (branch 77 (branch 95 block197 (branch 80 block198 (branch 75 block199 (branch 125 block200 block201)))) (branch 117 (branch 69 block202 (branch 65 block203 block204)) (branch 69 (branch 129 block205 block206) block207)))) (branch 95 (branch 124 (branch 117 block208 (branch 135 block209 (branch 105 block210 block211))) (branch 129 (branch 88 (branch 89 block212 block213) (branch 106 block214 block215)) (branch 134 (branch 74 block216 (branch 65 block217 (branch 155 block218 block219))) (branch 139 (branch 93 block220 block221) (branch 89 (branch 154 block222 block223) block224))))) (branch 105 (branch 91 (branch 116 block225 (branch 130 block226 (branch 74 block227 (branch 67 block228 block229)))) (branch 94 (branch 93 block230 (branch 89 block231 (branch 79 (branch 123 block232 block233) block234))) (branch 79 (branch 124 (branch 82 block235 block236) (branch 112 block237 (branch 115 block238 block239))) (branch 82 (branch 93 block240 (branch 83 block241 block242)) (branch 112 block243 block244))))) (branch 93 (branch 88 (branch 110 block245 (branch 115 block246 (branch 75 block247 (branch 125 block248 (branch 130 block249 block250))))) (branch 94 (branch 116 (branch 115 block251 block252) (branch 123 block253 (branch 130 (branch 132 block254 block255) (branch 74 (branch 158 block256 block257) (branch 67 block258 block259))))) (branch 91 block260 (branch 106 (branch 74 block261 block262) (branch 82 block263 (branch 112 block264 block265)))))) (branch 89 (branch 106 (branch 115 block266 (branch 110 (branch 126 block267 (branch 117 block268 block269)) (branch 130 block270 (branch 135 (branch 60 block271 block272) block273)))) (branch 78 (branch 115 block274 (branch 126 block275 (branch 38 block276 block277))) (branch 127 (branch 123 block278 block279) (branch 134 (branch 90 block280 block281) (branch 141 (branch 94 (branch 110 block282 (branch 135 block283 block284)) (branch 88 block285 block286)) (branch 64 (branch 162 (branch 115 block287 block288) block289) block290)))))) (branch 77 (branch 94 (branch 90 (branch 78 block291 (branch 127 block292 (branch 134 block293 (branch 71 block294 (branch 141 block295 block296))))) (branch 110 (branch 71 block297 (branch 49 block298 block299)) (branch 80 block300 (branch 75 block301 (branch 65 block302 block303))))) (branch 106 (branch 110 block304 block305) (branch 91 (branch 90 block306 block307) (branch 88 (branch 90 (branch 114 block308 block309) (branch 110 (branch 84 block310 block311) (branch 75 block312 (branch 125 block313 (branch 130 block314 block315))))) (branch 112 (branch 82 block316 (branch 79 block317 block318)) (branch 82 (branch 121 block319 block320) block321)))))) (branch 73 (branch 91 block322 (branch 87 (branch 106 block323 (branch 134 block324 (branch 71 block325 (branch 64 block326 block327)))) (branch 83 (branch 75 block328 (branch 69 block329 (branch 117 block330 (branch 57 block331 (branch 51 block332 block333))))) (branch 117 block334 block335)))) (branch 117 (branch 91 (branch 69 block336 block337) (branch 87 (branch 65 block338 block339) (branch 83 (branch 65 (branch 106 block340 block341) (branch 57 block342 block343)) (branch 65 (branch 88 block344 block345) block346)))) (branch 69 (branch 121 (branch 87 block347 (branch 91 block348 (branch 83 block349 block350))) (branch 129 (branch 83 block351 block352) block353)) (branch 121 (branch 65 (branch 87 block354 (branch 91 block355 (branch 83 block356 block357))) block358) block359)))))))))))))))

theorem forced (c : ℕ → Bool)
    (h102 : c 102 = false) (h113 : c 113 = false) (h104 : c 104 = false)
    (h111 : c 111 = false) (h107 : c 107 = true) (h120 : c 120 = false)
    (h108 : c 108 = false) (h96 : c 96 = true) (h122 : c 122 = true)
    (h133 : c 133 = true) : Goal 201 c := by
  by_contra hn
  apply checked c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 201, (0x2004000801000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 96 ∨ i.val = 107 ∨ i.val = 122 ∨ i.val = 133 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl
    · exact h96
    · exact h107
    · exact h122
    · exact h133
  · intro x hx h
    have bits : ∀ i : Fin 201, (0x1029140000000000000000000000000 : Nat).testBit i.val = true →
        i.val = 102 ∨ i.val = 104 ∨ i.val = 108 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h104
    · exact h108
    · exact h111
    · exact h113
    · exact h120

end OMA.APpair39b

/- The shorter prefix cannot suffice. Bit i of the constant is the color at i. -/
namespace Tightpair39b

def c (i : ℕ) : Bool := (0x20100408600820034142008010100c0022101206008400412 : ℕ).testBit i

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem witness :
    c 102 = false ∧ c 113 = false ∧ c 104 = false ∧ c 111 = false ∧
    c 107 = true ∧ c 120 = false ∧ c 108 = false ∧ c 96 = true ∧
    c 122 = true ∧ c 133 = true ∧
    (∀ a d : ℕ, 0 < d → a + 2*d < 200 → ¬ ∀ t ≤ 2, c (a+t*d) = true) ∧
    (∀ a d : ℕ, 0 < d → a + 14*d < 200 → ¬ ∀ t ≤ 14, c (a+t*d) = false) := by
  have h3 : ∀ (a : Fin 200) (d : Fin 100),
      0 < d.val → a.val + 2*d.val < 200 →
      ¬ ∀ t : Fin 3, c (a.val + t.val*d.val) = true := by decide +kernel
  have h15 : ∀ (a : Fin 200) (d : Fin 15),
      0 < d.val → a.val + 14*d.val < 200 →
      ¬ ∀ t : Fin 15, c (a.val + t.val*d.val) = false := by decide +kernel
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro a d hd ha h
    exact h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))
  · intro a d hd ha h
    exact h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd ha (fun t => h t.val (by omega))

end Tightpair39b

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H3_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h123 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair39a.forced c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h123
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h133 noRed noBlue
    obtain ⟨b, a, d, hd, hlt, hall⟩ :=
      OMA.APpair39b.forced c h102 h113 h104 h111 h107 h120 h108 h96 h122 h133
    cases b with
    | true =>
      simp only [↓reduceIte] at hlt hall
      exact noRed a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
      exact noBlue a d hd (by omega) (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
