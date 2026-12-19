import OMAReductions.R_oeis_a292570_R1_H2_R2_H2_R1
import Mathlib

/-!
# A292570: five distinct low digits, digit 9 is 8 without a low zero

The bound on N is not needed. The proof also covers six distinct digits in
the last ten places provided one of them is 9. Positions start at zero.

Adding a ten-digit partner m can increment the high part N / 10^10 by at
most one. This can erase only nines and at most one more digit. Extend the
low digit set together with those two digits to a seven-element set ds.
It suffices to get every member of ds into the sum.

Split N into its high part, digit 9, and the bottom nine digits. If the
bottom nine digits are below 500000000, choose m with the same property;
otherwise choose m in the other half. This controls the carry into digit 9.
We try to put one digit of ds there and the other six at the bottom.
A 1000000-bit mask covers all possible six-place inputs simultaneously.
Bit j of a bag represents a partner ending in 999999-j. Each entry t*10^6+y
in the certificate proposes leading digit t for m and suffix y for N+m.
Shifting the doubled bag by 999999-y handles subtraction modulo 10^6.
Only the few missed inputs need explicit pairs, ordered modulo 10^9.

The masks, selections and even the coverage of the scheduled digit sets
are checked in the kernel. No external data is trusted. The digit and
carry lemmas build on PRs #319133, #319795, #319927, #319992 and #320258.
-/

namespace PositiveBands
open OMA.S_oeis_a292570

/-- Digit mask of the low r places, counting leading zeros. -/
def bits (r m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun j x => Nat.lor x (Nat.shiftLeft 1 (Nat.mod (Nat.div m (Nat.pow 10 j)) 10))) r

def base : ℕ := 10000000000

def top : ℕ := 1000000000

def valid (m : ℕ) : Bool :=
  Nat.ble top m && Nat.blt m base && Nat.beq (bits 10 m) 1023

def unionMask (ds : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ds.foldr (fun d b => Nat.lor (f d) b) 0

def grow (ds : List ℕ) (r x : ℕ) :=
  unionMask ds fun d => Nat.shiftLeft x (Nat.mul (Nat.pow 10 r) d)

def span (ds : List ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 => grow ds r (span ds r)

def has (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => Nat.lor (grow (List.range 10) r (has d r))
      (Nat.shiftLeft (Nat.sub (Nat.pow 2 (Nat.pow 10 r)) 1) (Nat.mul (Nat.pow 10 r) (Nat.sub 9 d)))

def masks := (List.range 10).map fun d => has d 6

def ones (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 n) 1

def allSix (ds : List ℕ) : ℕ :=
  ds.foldr (fun d b => Nat.land (masks[d]?.getD 0) b) (ones 1000000)

def prefix4 (a c : ℕ) (ds : List ℕ) : ℕ :=
  let l := if c == 0 then List.range 10 else (List.range 10).reverse
  l.foldl (fun x i => if i == a || ds.contains i then x else Nat.add (Nat.mul x 10) i) a

def ok (a c : ℕ) (ds : List ℕ) : Bool :=
  let h := prefix4 a c ds
  Nat.beq (Nat.div h 1000) a && Nat.beq (Nat.div (Nat.mod h 1000) 500) c &&
    Nat.blt 0 a && Nat.blt a 10 && (List.range 10).all (fun i => ds.contains i || (bits 4 h).testBit i)

def sixes := (List.range 10).sublists.filter (fun ds => Nat.beq ds.length 6)

def bag (a c : ℕ) : ℕ := sixes.foldr
  (fun ds z => if ok a c ds then Nat.lor (allSix ds) z else z) 0

def twice (a c : ℕ) : ℕ := Nat.lor (bag a c) (Nat.shiftLeft (bag a c) 1000000)

def table := (List.range 2).map fun c => (List.range 10).map fun t => twice t c

def stripe (ds : List ℕ) (lead c z : ℕ) : ℕ :=
  let t := Nat.div z 1000000
  let y := Nat.mod z 1000000
  let u := Nat.mod (Nat.add (Nat.add lead t) c) 10
  if ds.all (fun d => Nat.beq u d || (bits 6 y).testBit d)
  then Nat.shiftRight (((table[c]?.getD [])[t]?).getD 0) (Nat.sub 999999 y) else 0

def cover (ds : List ℕ) (lead c : ℕ) (l : List ℕ) := unionMask l (stripe ds lead c)

theorem bit_sound {r m d : ℕ} (h : (bits r m).testBit d = true) :
    ∃ j < r, m / 10 ^ j % 10 = d := by
  induction r with
  | zero =>
    change Nat.testBit 0 d = true at h
    simp at h
  | succ r ih =>
    change ((bits r m) ||| (1 <<< (m / 10 ^ r % 10))).testBit d = true at h
    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i, by omega, e⟩
    · exact ⟨r, by omega, h⟩

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

theorem digit_mem : ∀ (k n : ℕ), 10 ^ k ≤ n → n / 10 ^ k % 10 ∈ Nat.digits 10 n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    rw [Nat.digits_def' (by norm_num) (by simp at hn; omega)]
    simp
  | succ k ih =>
    intro n hn
    have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
    rw [Nat.digits_def' (by norm_num) hpos]
    apply List.mem_cons_of_mem
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply ih
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 10 ^ k * 10 = 10 ^ (k + 1) := by ring
      _ ≤ n := hn

theorem mem_digit : ∀ n d, d ∈ Nat.digits 10 n → ∃ k, 10 ^ k ≤ n ∧ n / 10 ^ k % 10 = d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hd
    rw [Nat.digits_def' (by norm_num) hpos] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨0, by simp; omega, by simp⟩
    · obtain ⟨k, hk, hkd⟩ := ih (n / 10) (Nat.div_lt_self hpos (by norm_num)) d hd
      refine ⟨k + 1, ?_, ?_⟩
      · have := (Nat.le_div_iff_mul_le (by norm_num)).mp hk
        calc 10 ^ (k + 1) = 10 ^ k * 10 := by ring
          _ ≤ n := this
      · rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hkd

theorem low_digit (X r j : ℕ) (hj : j < r) : X % 10 ^ r / 10 ^ j % 10 = X / 10 ^ j % 10 := by
  have h : 10 ^ r = 10 ^ j * 10 ^ (r - j) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 10 (by omega)

/-- The carry chain in H+1 erases only nines and possibly one other digit. -/
theorem lost (H : ℕ) : ∃ d < 10, ∀ a ∈ Nat.digits 10 H,
    a = 9 ∨ a = d ∨ a ∈ Nat.digits 10 (H+1) := by
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    rcases Nat.eq_zero_or_pos H with rfl | hp
    · exact ⟨0, by decide, by simp⟩
    rw [Nat.digits_def' (by decide : 1 < 10) hp,
      Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos H)]
    by_cases h9 : H % 10 = 9
    · obtain ⟨d, hd, hh⟩ := ih (H/10) (Nat.div_lt_self hp (by decide))
      refine ⟨d, hd, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Or.inl (h.trans h9)
      · rcases hh a h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · apply Or.inr; apply Or.inr; apply List.mem_cons_of_mem
          rw [show (H+1)/10 = H/10+1 by omega]
          exact h
    · refine ⟨H%10, by omega, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with h | h
      · exact Or.inr (Or.inl h)
      · apply Or.inr; apply Or.inr; apply List.mem_cons_of_mem
        rw [show (H+1)/10 = H/10 by omega]
        exact h

theorem high_in {k N : ℕ} (hk : 10 ≤ k) (hle : 10^k ≤ N) :
    N / 10^k % 10 ∈ Nat.digits 10 (N / base) := by
  have h : 10 ^ k = base * 10 ^ (k-10) := by
    change 10 ^ k = 10 ^ 10 * 10 ^ (k-10)
    rw [← pow_add]; congr 1; omega
  rw [h, ← Nat.div_div_eq_div_mul]
  apply digit_mem
  rw [Nat.le_div_iff_mul_le (by decide : 0 < base), mul_comm, ← h]
  exact hle

theorem high_out {a N : ℕ} (ha : a ∈ Nat.digits 10 (N / base)) :
    a ∈ Nat.digits 10 N := by
  obtain ⟨i, hi, rfl⟩ := mem_digit _ _ ha
  have h : 10 ^ (10+i) = base * 10 ^ i := pow_add _ _ _
  rw [Nat.div_div_eq_div_mul, ← h]
  apply digit_mem
  rw [h, mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < base)]
  exact hi

def Covers (N : ℕ) (ts : List ℕ) : Prop :=
  ∃ m, IsPandigital m ∧ m < base ∧ ∀ a ∈ ts, a ∈ Nat.digits 10 (N+m)

theorem valid_sound {m : ℕ} (h : valid m = true) : IsPandigital m ∧ m < base := by
  simp only [valid, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff] at h
  obtain ⟨⟨hlo, hhi⟩, hmask⟩ := h
  refine ⟨?_, hhi⟩
  intro d hd
  have hb : (bits 10 m).testBit d = true := by
    rw [hmask]
    interval_cases d <;> rfl
  obtain ⟨j, hj, rfl⟩ := bit_sound hb
  exact digit_mem _ _ (le_trans (Nat.pow_le_pow_right (by decide : 0 < 10)
    (show j ≤ 9 by omega)) hlo)

theorem low {N m r d : ℕ} (hN : 10^10 ≤ N) (hr : r ≤ 10)
    (hb : (bits r (N % 10^r + m)).testBit d = true) :
    d ∈ Nat.digits 10 (N+m) := by
  obtain ⟨j, hj, he⟩ := bit_sound hb
  have hh : (N+m) / 10 ^ j % 10 = (N % 10 ^ r + m) / 10 ^ j % 10 := by
    rw [← low_digit (N + m) r j hj, ← low_digit (N % 10 ^ r + m) r j hj,
      Nat.add_mod N m, Nat.add_mod (N % 10 ^ r) m, Nat.mod_mod]
  rw [← he, ← hh]
  exact digit_mem j _ (le_trans (Nat.pow_le_pow_right (by decide) (show j ≤ 10 by omega))
    (by omega))

theorem union_iff (ds : List ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (unionMask ds f).testBit x = true ↔ ∃ d ∈ ds, (f d).testBit x = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih =>
    change (f d ||| unionMask ds f).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem span_mem {N : ℕ} {ds : List ℕ} (hd : ∀ i < 10, N / 10^i % 10 ∈ ds)
    (r : ℕ) (hr : r ≤ 10) : (span ds r).testBit (N % 10^r) = true := by
  induction r with
  | zero => simp [span, Nat.mod_one]
  | succ r ih =>
    rw [span, grow]
    refine (union_iff _ _ _).mpr ⟨_, hd r (by omega), ?_⟩
    change (span ds r <<< (10^r * (N / 10^r % 10))).testBit _ = true
    rw [Nat.testBit_shiftLeft, Nat.mod_pow_succ, Nat.add_sub_cancel,
      ih (by omega), Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, rfl⟩

/-- If `has d r` contains j, a digit of j is the nine's complement of d. -/
theorem has_sound {d r : ℕ} (hd : d < 10) : ∀ j, (has d r).testBit j = true →
    j < 10^r ∧ ∃ k < r, j / 10^k % 10 = 9-d := by
  induction r with
  | zero => simp [has]
  | succ r ih =>
    intro j hj
    rw [has] at hj
    change (grow _ r (has d r) ||| ((2^(10^r)-1) <<< (10^r * (9-d)))).testBit j = true at hj
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    have hb : 0 < (10:ℕ)^r := by positivity
    rcases hj with h | h
    · obtain ⟨e, he, heq⟩ := (union_iff _ _ _).mp h
      change (has d r <<< (10^r*e)).testBit j = true at heq
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at heq
      obtain ⟨hlt,k,hk,hkd⟩ := ih _ heq.2
      have hje : j = j - 10^r*e + 10^r*e := by omega
      have hle := Nat.mul_le_mul_left (10^r) (show e ≤ 9 from by
        have := List.mem_range.mp he; omega)
      refine ⟨by rw [pow_succ]; omega, k, by omega, ?_⟩
      rw [← low_digit j r k hk, show j % 10^r = j - 10^r*e by
        conv => lhs; rw [hje, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]]
      exact hkd
    · rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_true_eq] at h
      have hle := Nat.mul_le_mul_left (10^r) (show 9-d ≤ 9 by omega)
      refine ⟨by rw [pow_succ]; omega,r,by omega,?_⟩
      have hje : j = j - 10^r*(9-d) + 10^r*(9-d) := by omega
      conv => lhs; rw [hje, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h.2, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

theorem full_bound (n i : ℕ) (h : (ones n).testBit i = true) : i < n := by
  exact of_decide_eq_true ((Nat.testBit_two_pow_sub_one n i).symm.trans h)

theorem six_sound {ds : List ℕ} {j : ℕ} (h : (allSix ds).testBit j = true) :
    j < 1000000 ∧ ∀ d ∈ ds, d < 10 → ∃ k < 6, j / 10^k % 10 = 9-d := by
  induction ds with
  | nil =>
    rw [allSix, List.foldr_nil] at h
    exact ⟨full_bound 1000000 j h, by simp⟩
  | cons d ds ih =>
    change (masks[d]?.getD 0 &&& allSix ds).testBit j = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨hj,hs⟩ := ih h.2
    refine ⟨hj, ?_⟩
    intro a ha ha'
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hh := h.1
      simp [masks, ha'] at hh
      exact (has_sound ha' _ hh).2
    · exact hs a hmem ha'

theorem bag_exists {a c j : ℕ} (h : (bag a c).testBit j = true) :
    ∃ ds, ok a c ds = true ∧ (allSix ds).testBit j = true := by
  unfold bag at h
  generalize sixes = l at h
  induction l with
  | nil => simp at h
  | cons ds l ih =>
    rw [List.foldr_cons] at h
    split at h
    next hok =>
      have hu := (Nat.testBit_or (allSix ds) _ j).symm.trans h
      rw [Bool.or_eq_true] at hu
      exact hu.elim (fun hb => ⟨ds,hok,hb⟩) ih
    next => exact ih h

def Partner (m a c : ℕ) :=
  IsPandigital m ∧ m < base ∧ m / top = a ∧ m % top / 500000000 = c

/- A bit j in a bag gives a genuine ten-digit partner, including its
leading digit and which half contains its lower nine digits. -/
set_option maxHeartbeats 1200000 in
theorem bag_sound {a c j : ℕ} (h : (bag a c).testBit j = true) :
    j < 1000000 ∧ ∃ m, Partner m a c ∧ m % 1000000 = 999999-j := by
  obtain ⟨ds,hp,hb⟩ := bag_exists h
  obtain ⟨hj,hs⟩ := six_sound hb
  simp only [ok, Bool.and_eq_true, beq_iff, Nat.blt_eq, List.all_eq_true] at hp
  let v := prefix4 a c ds
  change (((v / 1000 = a ∧ v % 1000 / 500 = c) ∧ 0 < a) ∧ a < 10) ∧ _ at hp
  obtain ⟨⟨⟨⟨ha,hc⟩,ha0⟩,ha1⟩,hd⟩ := hp
  let m := v * 1000000 + (999999-j)
  have hm : m / 10^6 = v := by dsimp [m]; omega
  have hlo : 10^9 ≤ m := by dsimp [m]; omega
  refine ⟨hj,m,⟨?_,by unfold base; dsimp [m]; omega,by unfold top; dsimp [m]; omega,
    by unfold top; dsimp [m]; omega⟩,by dsimp [m]; omega⟩
  intro d hdt
  have hh := hd d (List.mem_range.mpr hdt)
  rw [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh
  · obtain ⟨k,hk,hkd⟩ := hs d hh hdt
    have he : m / 10^k % 10 = d := by
      dsimp [m]
      interval_cases k <;> omega
    rw [← he]
    exact digit_mem k m ((Nat.pow_le_pow_right (by decide) (show k ≤ 9 by omega)).trans hlo)
  · obtain ⟨k,hk,he⟩ := bit_sound hh
    change v / 10^k % 10 = d at he
    rw [← hm, Nat.div_div_eq_div_mul, ← pow_add] at he
    rw [← he]
    exact digit_mem _ m ((Nat.pow_le_pow_right (by decide) (show 6+k ≤ 9 by omega)).trans hlo)

theorem table_sound {a c j : ℕ}
    (h : (((table[c]?.getD [])[a]?).getD 0).testBit j = true) : (twice a c).testBit j = true := by
  by_cases hc : c < 2
  · by_cases ha : a < 10
    · simpa [table, hc, ha] using h
    · simp [table, hc, ha] at h
  · simp [table, hc] at h

theorem shift_partner {N a c y : ℕ} (hy : y < 1000000)
    (h : (twice a c).testBit (999999-y + N%1000000) = true) :
    ∃ m, Partner m a c ∧ (N+m) % 1000000 = y := by
  change (bag a c ||| (bag a c <<< 1000000)).testBit _ = true at h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨hle,h⟩
  · obtain ⟨hj,m,hp,hm⟩ := bag_sound h
    exact ⟨m,hp,by omega⟩
  · obtain ⟨hj,m,hp,hm⟩ := bag_sound h
    exact ⟨m,hp,by omega⟩

/-- If the lower nine digits of N are in the lower half, use the c=0
mask. Otherwise use c=1. In either case the carry agrees with the mask. -/
theorem stripe_sound {N lead c z : ℕ} {ds : List ℕ} (hN : 10^10 ≤ N)
    (ht : N / top % 10 = lead) (hc : N % top / 500000000 = c)
    (h : (stripe ds lead c z).testBit (N%1000000) = true) : Covers N ds := by
  unfold stripe at h
  dsimp only at h
  split at h
  next hds =>
    let y := z % 1000000
    let t := z / 1000000
    change ((((table[c]?.getD [])[t]?).getD 0) >>> (999999-y)).testBit (N%1000000) = true at h
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨m,⟨hp,hb,hm,hhalf⟩,he⟩ := shift_partner (Nat.mod_lt _ (by decide)) (table_sound h)
    have hu : (N+m)/top % 10 = (lead+t+c) % 10 := by unfold top at *; omega
    refine ⟨m,hp,hb,?_⟩
    intro d hd
    have hhit := List.all_eq_true.mp hds d hd
    change (Nat.beq ((lead+t+c)%10) d || (bits 6 y).testBit d) = true at hhit
    rw [Bool.or_eq_true, beq_iff] at hhit
    rcases hhit with hhit | hhit
    · rw [← hhit, ← hu]
      exact digit_mem 9 _ (by omega)
    · obtain ⟨j,hj,hjd⟩ := bit_sound hhit
      change (N+m) % 10^6 = y at he
      rw [← he, low_digit _ _ _ hj] at hjd
      rw [← hjd]
      exact digit_mem _ _ (le_trans (Nat.pow_le_pow_right (by decide)
        (show j ≤ 10 by omega)) (by omega))
  next => simp at h

def hit (lead : ℕ) (ts : List ℕ) (r x m c : ℕ) : Bool :=
  valid m && ts.all (fun d => (Nat.lor (bits r (Nat.add x m))
    (Nat.shiftLeft 1 (Nat.mod (Nat.add (Nat.add lead (Nat.div m top)) c) 10))).testBit d)

def pair (lead : ℕ) (ts : List ℕ) (r x p q : ℕ) : Bool :=
  Nat.ble (Nat.mod p top) (Nat.mod q top) && hit lead ts r x p 0 && hit lead ts r x q 1

/-- The two partners need only be ordered modulo 10^9. -/
theorem hit_sound {N lead r m c : ℕ} (hr : r ≤ 10) {ts : List ℕ} (hN : 10^10 ≤ N)
    (he : (N+m) / top % 10 = (lead + m / top + c) % 10)
    (hv : hit lead ts r (N % 10^r) m c = true) : Covers N ts := by
  simp only [hit, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨hp,hlt⟩ := valid_sound hv.1
  refine ⟨m,hp,hlt,?_⟩
  intro d hd
  have h := hv.2 d hd
  change ((bits r (N % 10^r + m)) ||| (1 <<< ((lead + m / top + c) % 10))).testBit d = true at h
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact low hN hr h
  · rw [← h, ← he]
    exact digit_mem 9 _ (by omega)

theorem pair_sound {N lead r p q : ℕ} (hr : r ≤ 10) {ts : List ℕ} (hN : 10^10 ≤ N)
    (ht : N / top % 10 = lead) (hv : pair lead ts r (N % 10^r) p q = true) : Covers N ts := by
  simp only [pair, Bool.and_eq_true, Nat.ble_eq] at hv
  obtain ⟨⟨hord,hp⟩,hq⟩ := hv
  change p % top ≤ q % top at hord
  by_cases hc : N % top + p % top < top
  · apply hit_sound hr hN _ hp
    unfold top at *
    omega
  · apply hit_sound hr hN _ hq
    unfold top at *
    omega

/-- For an exception either give a single pair, or index pairs by digit 6. -/
def extra (lead : ℕ) (ds : List ℕ) (x p q : ℕ) : Bool :=
  pair lead ds 6 x p q || ds.all fun d =>
    pair lead ds 7 (x+10^6*d) (p / base^d % base) (q / base^d % base)

def escapes (lead : ℕ) (ds : List ℕ) (es : List (ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e b => if extra lead ds e.1 e.2.1 e.2.2 then Nat.lor (Nat.shiftLeft 1 e.1) b else b) 0

theorem escape_sound {N lead : ℕ} {ds : List ℕ} (hN : 10^10 ≤ N) (ht : N / top % 10 = lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ ds) (es : List (ℕ × ℕ × ℕ))
    (h : (escapes lead ds es).testBit (N % 1000000) = true) : Covers N ds := by
  induction es with
  | nil => simp [escapes] at h
  | cons z es ih =>
    rcases z with ⟨x,p,q⟩
    simp only [escapes, List.foldr_cons] at h
    split at h
    next hh =>
      change ((1 <<< x) ||| escapes lead ds es).testBit _ = true at h
      rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · rw [extra, Bool.or_eq_true] at hh
        rcases hh with hh | hh
        · exact pair_sound (by decide) hN ht hh
        · have hh' := List.all_eq_true.mp hh _ (hd 6 (by decide))
          apply pair_sound (r := 7) (by decide) hN ht (p := p / base^(N/10^6%10) % base)
            (q := q / base^(N/10^6%10) % base)
          rw [Nat.mod_pow_succ]
          exact hh'
      · exact ih h
    next => exact ih h

def leads : List ℕ := [8]

def allowed (ds : List ℕ) := ds.filter (fun d => !(d == 0))

def eligible (a : ℕ) (ds : List ℕ) :=
  Nat.beq ds.length 7 && ds.contains 9 && ds.contains a

def zeroCase (L : Finset ℕ) : Prop := 0 ∉ L

structure Row where
  lead : ℕ
  ds : List ℕ
  lo : List ℕ
  hi : List ℕ
  ex : List (ℕ × ℕ × ℕ)

def check (r : Row) : Bool :=
  let a := span (allowed r.ds) 6
  let b := Nat.land (cover r.ds r.lead 0 r.lo) (cover r.ds r.lead 1 r.hi)
  Nat.beq (Nat.land a (Nat.lor b (escapes r.lead r.ds r.ex))) a

theorem check_sound {N : ℕ} (hN : 10^10 ≤ N) (r : Row) (ht : N / top % 10 = r.lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ r.ds)
    (ha : ∀ i < 10, N / 10^i % 10 ∈ allowed r.ds) (hv : check r = true) : Covers N r.ds := by
  let x := N % 1000000
  have hx : (span (allowed r.ds) 6).testBit x = true := span_mem ha 6 (by decide)
  have he := Nat.eq_of_beq_eq_true hv
  change span (allowed r.ds) 6 &&& ((cover r.ds r.lead 0 r.lo &&& cover r.ds r.lead 1 r.hi)
    ||| escapes r.lead r.ds r.ex) = span (allowed r.ds) 6 at he
  have h := congrArg (fun n => Nat.testBit n x) he
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, hx, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h0,h1⟩ | h
  · by_cases hc : N % top < 500000000
    · obtain ⟨z,_,hz⟩ := (union_iff _ _ _).mp h0
      exact stripe_sound hN ht (by omega) hz
    · obtain ⟨z,_,hz⟩ := (union_iff _ _ _).mp h1
      exact stripe_sound hN ht (by unfold top at hc ⊢; omega) hz
  · exact escape_sound hN ht hd r.ex h

def schedule := leads.flatMap fun a =>
  (((List.range 10).sublists.filter fun ds => eligible a ds).map fun ds => (a, ds))

def lowSet (N : ℕ) := (Finset.range 10).image (fun i => N / 10^i % 10)

/-- No upper bound on N. Six distinct low digits are also allowed when
one of them is 9. The sole size restriction is after adjoining 9. -/
theorem assemble (rows : List Row) (hc : rows.all check = true)
    (hs : rows.map (fun r => (r.lead,r.ds)) = schedule) (N : ℕ) (hN : 10^10 ≤ N)
    (hp : IsPandigital N) (hsize : (insert 9 (lowSet N)).card ≤ 6)
    (ht : N / top % 10 ∈ leads) (hzero : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) := by
  obtain ⟨d, hd, hlost⟩ := lost (N/base)
  have hsub : insert d (insert 9 (lowSet N)) ⊆ Finset.range 10 := by
    intro a ha
    simp only [Finset.mem_insert, lowSet, Finset.mem_image] at ha
    apply Finset.mem_range.mpr
    rcases ha with rfl | rfl | ⟨i,_,rfl⟩
    · exact hd
    · decide
    · exact Nat.mod_lt _ (by decide)
  have hlim := (Finset.card_insert_le d (insert 9 (lowSet N))).trans
    (show (insert 9 (lowSet N)).card + 1 ≤ 7 by omega)
  obtain ⟨S,hin,hS,h7⟩ := Finset.exists_subsuperset_card_eq hsub hlim (by decide)
  let ds := (List.range 10).filter (fun b => decide (b ∈ S))
  have heq : ∀ b, b ∈ ds ↔ b ∈ S := by
    intro b
    simp only [ds, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Finset.mem_range.mp (hS h),h⟩⟩
  have hdsS : ds.toFinset = S := by ext b; simp only [List.mem_toFinset, heq]
  have hlen : ds.length = 7 := by
    have hn : ds.Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hn,hdsS,h7]
  have hlo : ∀ i < 10, N / 10^i % 10 ∈ lowSet N := fun i hi =>
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hinc : ∀ a ∈ lowSet N, a ∈ ds := fun a ha =>
    (heq a).mpr (hin (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))
  have hds : ∀ i < 10, N / 10^i % 10 ∈ ds := fun i hi => hinc _ (hlo i hi)
  have h9 : 9 ∈ ds := (heq _).mpr (hin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hd' : d ∈ ds := (heq _).mpr (hin (Finset.mem_insert_self _ _))
  have hlead : N / top % 10 ∈ ds := hds 9 (by decide)
  have hel : eligible (N / top % 10) ds = true := by
    simp only [eligible, Bool.and_eq_true, beq_iff, List.contains_iff_mem]
    exact ⟨⟨hlen,h9⟩,hlead⟩
  have hallowed : ∀ i < 10, N / 10^i % 10 ∈ allowed ds := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨hds i hi,?_⟩
    have hne : N / 10^i % 10 ≠ 0 := fun he => hzero (he ▸ hlo i hi)
    simpa using hne
  have hrow : (N / top % 10,ds) ∈ rows.map (fun r => (r.lead,r.ds)) := by
    rw [hs]
    exact List.mem_flatMap.mpr ⟨_,ht,List.mem_map.mpr ⟨ds,List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist,hel⟩,rfl⟩⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hrow
  have hlr : r.lead = N / top % 10 := congrArg Prod.fst he
  have hrd : r.ds = ds := congrArg Prod.snd he
  have hw : Covers N ds := by
    rw [← hrd]
    exact check_sound hN r hlr.symm (by rw [hrd]; exact hds) (by rw [hrd]; exact hallowed)
      (List.all_eq_true.mp hc r hr)
  obtain ⟨m,hm,hmb,hcov⟩ := hw
  refine ⟨m,hm,hmb,?_⟩
  intro a ha
  obtain ⟨k,hk,hka⟩ := mem_digit N a (hp a ha)
  by_cases hk10 : k < 10
  · exact hcov a (hka ▸ hds k hk10)
  have hhigh : a ∈ Nat.digits 10 (N/base) := hka ▸ high_in (by omega) hk
  by_cases hsmall : N % base + m < base
  · apply high_out
    rw [show (N+m)/base = N/base by unfold base at *; omega]
    exact hhigh
  · rcases hlost a hhigh with rfl | rfl | hh
    · exact hcov _ h9
    · exact hcov _ hd'
    · apply high_out
      rw [show (N+m)/base = N/base+1 by unfold base at *; omega]
      exact hh

private def group1 : List Row := [
  ⟨8, [0,1,2,3,4,8,9],
   [3402398,3240389,3408923,3394208,3084239,4130849,3240893,3324089,4308149,6023981,3942038,6198023,
    3840239,6239801,3089423,3420839,6802391,6980213,4349810,5809124,6321908,5981240,6382019,2298134,
    5198240,3204398,3243908,6023198,6023819,3892340,5209814,4081349,5814209,5142980,3439208,5480912,
    4034981,6092183,6908321,5812904,6813920,6082913,5829041,3890243,3294038,6839201,5241089,3840923,
    4314980,5290418,3402389,2913428,6902318,5942180,3403928,6039281,3489203,3204938,5182094,6382091,
    4038491,3238940,6203189,6092318,3823904,6389012,3239408,3948203,2931842,2918423,3402839,6083912,
    6901238,4893014,3049283,3298430,5189024,5018249],
   [3410398,3394108,3341089,3410839,3839410,3984103,3941038,3410983,3140893,3098413,4498021,3134089,
    4149820,3891340,4208149,3913408,2302984,4981204,4812049,2308492,3103894,4021894,3398410,3108943,
    2249308,3091438,2498302,1918234,3413980,2290384,3139804,2830294,2893042,2348902,4019824,4218094,
    2490328,4218409,3104389,2029348,2943028,3408931,2834029,1381924,3341980,2802493,3183940,1239184,
    2934802,2389024,2298304,2892034,4028194,3391804,4820149,1318942,2348290,3809143,1923841,2042398,
    1182349,4089421,3943108,1821394],
   []⟩,
  ⟨8, [0,1,2,3,5,8,9],
   [5201859,5018259,4391508,4509138,5258019,5801295,5529801,5021985,4508913,5280159,5598012,5825019,
    4350918,5019852,4531890,5081529,4935108,5159802,7918023,5985201,5029581,4853190,5298501,5980152,
    5801952,7821903,4830951,4895310,4091538,5982015,5015829,5102895,5298105,4385091,5501289,3098253,
    5028159,5012985,1208315,4918503,1312085,5985021,3239850,4951308,5580219,7219803,7901823,5059821,
    5819502,5580921,5821059,4305189,7832091,3985230,4083915,2351298,5051982,7208913,1810235,7208931,
    7320189,7293810,3592380,7928031,5182059,1231580,2983152,4319508,4538109,3382905,5192058,2598132,
    7028139,2312859,2891235,2159238],
   [4921508,4892150,4509218,4512089,4215098,3108539,4952108,4250918,3598103,4895210,4518920,2350289,
    3359810,3981053,4251890,3850139,3810935,2935028,1192385,4089512,4208951,4520891,3381095,1293815,
    2290358,3803519,4085291,4891520,4152908,4289150,4509182,2985302,2893502,3081359,4219508,1392158,
    4210895,4125098,4829051,3180539,1258193,4205189,4852091,2295038,3138059,4528190,3580139,1235918,
    3310859,1829135,2298305,1139285,1591832,3538109,1321985,2803295,3985103,1923815,3805391,3385109,
    2390258,1123589,3983510,9019523,1521938,2089532,2953280,1519283,1395128],
   []⟩,
  ⟨8, [0,1,2,4,5,8,9],
   [7281094,7810942,7429810,7298104,4519804,7981024,4498051,7128049,4514980,7942810,1852401,4805149,
    7281409,2142985,7984120,7108294,4810495,1051248,7482910,1280451,7809412,7298410,7094812,7982104,
    4145980,7421089,7491280,7941082,4895104,1184052,6801529,1458201,4058149,7980241,4150849,1850214,
    4980514,7824109,4419850,4159804,2914285,4098154,7801249,4954801,1185240,7120984,4815049,1208541,
    7294180,7108429,4851409,1820541,1804512,2129485,2415982,7128490,1508214,4049518,1842051,1214058,
    4904581,1584201,4498510,6510829,1120584,2481295,7918240,1845012,4950184,3984502,4581049,4051894,
    2294185,6985012,1012854,2152894,2814925,6182950,2159284,3524098],
   [2298045,3541089,2045982,2405298,3410859,2589402,2940285,2594028,2280459,3984105,2028945,2904582,
    2890452,2459802,2045829,3841059,3410985,1519824,1952418,1549281,3598410,3410598,2402859,2204589,
    2042598,2452908,1524189,1895421,1451982,1892541,1495128,2024895,1251849,1592814,2489025,1185429,
    1194852,3089415,5259801,2905428,1458219,1195284,3105489,3954108,1928514,2049852,3845019,3518940,
    9459012,1245981,1985124,1852941,2280495,1942851,1482591,3481059,2840925,5128590,1851249,1184295,
    1218954,5891502,1815294,1519248,1849125,1159842,6981402,1984521,2829045,1842159,1549128,2240859,
    1159284,1514928,1194285,1125984],
   []⟩,
  ⟨8, [0,1,3,4,5,8,9],
   [7801349,7398014,7349801,7380419,7014839,7198043,7180349,3384059,7981034,7438019,7018394,7491803,
    7803491,3059843,2531498,7810439,7148039,7139804,3398405,7983401,7380194,2189534,2351489,7801943,
    7304819,7398104,3405839,6351908,6089351,7341980,2953148,2895134,7981304,2893451,7804139,1408351,
    7901483,7948013,7301984,7349180,7413809,3340859,6510938,3854093,2318549,7041389,2931584,3403985,
    7809413,6901358,7043819,2135489,6391058,7480139,6108539,6019385,6850391,1384015,5509841,7419380,
    2439851,6519830,7803419,7941083,3489035,2984315,7391804,7480931,7489013,6903518,7843901,2193584,
    6039158,2389451,2893145,2984513,2318495,2489351,2148539],
   [2530489,2953048,2895304,2305498,2304985,2530894,1391845,2053498,2589034,1834591,1459183,2305849,
    1918453,2503489,1593841,2890534,2950348,2853049,2985304,2309584,1458391,1835941,2489350,2348905,
    2935084,2543098,1183945,4815094,1954381,1435918,1589431,2894530,4495180,2903548,1384195,2350498,
    2059834,4850941,5803195,2034958,1453891,5058319,2893054,2493805,2958034,1539418,4459081,1483591,
    1594318,2309548,1384915,6408931,1319854,2035489,1941583,4048915,2349805,5915830,4941850,2489530,
    4095814,6314890,9031954,2349580,2503894,6983401,4480951,1398145,2498530,2390584,1893451,1418953,
    1918354,1951834,4958104,1135498],
   []⟩,
  ⟨8, [0,2,3,4,5,8,9],
   [7392084,7849203,7490823,7384920,7920384,2534289,7239084,2342985,7439208,7823904,7082394,7804923,
    7920843,7824390,7284903,2398542,7908234,7492038,2342859,2589432,2432895,6529830,7243890,2428593,
    7390842,6953082,7439280,7083924,2435298,7208394,6038295,2958342,1403285,6295380,7093248,7204893,
    7249083,7389024,6539082,6980532,6053982,6580329,2324598,1240835,2928453,7902834,6309852,6839250,
    6350829,2295843,1325408,7082493,7482903,7489230,7034892,7048392,6230895,6389205,1048325,2984352,
    1428035,2842395,4308459,5594820,6023598,1530824,7839240,2239548,2354982,2439258,2935428,4854903,
    6385092,2239845,5098254,2482953,5405928,4584390,2924538,2425389,2345892],
   [3350849,3804539,3438509,3453809,3580349,3385409,3538049,1849325,3409853,1593248,3845039,1495832,
    1932584,3453980,4492805,1324985,3083495,3098453,1285934,4820594,3495803,3954083,1934852,3984530,
    4982054,1598234,3380459,3540839,1923458,3453098,3058349,1482935,1859432,1834295,1893254,1349582,
    4240895,3835409,4245980,1853249,1945832,3983450,3439580,4590824,1895324,3039845,4209845,1832945,
    4098254,6924380,3049583,3859403,4842059,6324809,6240983,9302459,1348259,3840395,3850934,4509284,
    6932408,1428593,9230549,1529438,1523489,6408923,3498035,1349285,3390548,4098452,9549302,3308495,
    5923580,6483092,3493058,3980534,1348952,1438295],
   []⟩,
  ⟨8, [1,2,3,4,5,8,9],
   [7498123,5241985,7481293,7812943,7249813,5421859,5428195,7981234,5854219,7248139,7394812,7423981,
    5598241,5985421,5194285,7812394,7942813,5982145,5815942,7128439,5859241,6513289,5842915,7184923,
    5149825,5218459,7281394,7849123,5981542,4349851,5284591,7129843,7918243,5945281,6812539,4984513,
    5429815,7193842,5814295,6398125,7243819,7924381,5942185,7384192,6298513,6958312,5295841,1835241,
    4513498,5891425,7982413,7942381,7298143,6385129,7914823,4498351,6152893,1548321,1823541,5289451,
    5581924,4895134,5498152,7183942,5458921,7238194,5214958,5291854,4351984,7281943,7842193,5184295,
    5821549,5428591,6231598,7148239,7149283,5498215,6981325,5451892,7198342,5485912,3952384,6289531,
    5429581,7429183,7941283,4834951,5895421,6829351,1235481,4981354,5142598,4391845,3934258,4593184,
    4913854,3345928],
   [2345298,3413859,3854139,4521849,2893452,2458932,4985214,2534298,3598413,2289345,2348952,3415983,
    2953428,4495218,2285934,4851249,5328159,2895342,4251984,2934528,4248519,3541389,2294358,2489532,
    3143985,2329845,2423598,3839415,3984135,4819524,4852194,2458329,2352489,2842935,5532819,4249815,
    2538942,4914852,5985321,3159843,5853219,3814593,4498215,2432958,3158439,4512489,5831925,2435892,
    5319852,2529834,2943582,3134859,5918253,2382945,5285139,4429851,3594138,5183295,4214958,5132589,
    5295831,2928345,3391485,2594382,2983425,3894513,2542893,2389542,4198524,3451839,4981452,2385294,
    9942135,4258491,2592384,4218594,2283549,2453298,5192385,3195438,2849523,4924581,2935284,4125498,
    5319825,5921583,5382195,3539184,4218459,5135829,2584932,2398542,2495832,2354982],
   []⟩,
  ⟨8, [0,1,2,3,6,8,9],
   [5861029,5610289,5986102,5261098,5108629,5126089,5298610,5618029,5129860,5812609,5601829,2369812,
    5960182,5129608,8309128,5612980,8193028,5086129,5296108,2698312,5609812,5610298,5980612,4301896,
    5981026,5061298,2381269,8891302,2312986,8890123,3809263,5896102,8901382,5089612,5816092,2328169,
    8310892,8083192,8301928,1862301,8830912,8291083,1603218,3269083,8289013,2286931,5102869,8318902,
    8923108,3082963,3039682,4961308,3296380,4690138,8023918,2318692,2361982,4130698,3290386,1208361,
    3230968,4369018,3283960,1213086,2382196,8308921,4681930,5198260,2698132,3908326,2891326,5926810,
    2931682],
   [2830296,2698302,2803269,2369802,2302986,2280369,2368029,2983026,2036982,3863910,3396810,3810963,
    3910836,4026198,3391086,3639108,3986103,2029836,4826019,2298306,4602189,4982601,3108396,1231896,
    2028369,3086391,2930682,4260198,2306982,3869103,2306829,4892061,3861039,1912368,3908163,1186923,
    3139860,2823096,3389160,3091683,3860913,4208619,4689021,2308269,7132089,3610389,4082619,1632891,
    1869231,3896310,3906813,3609183,9123069,4290186,3938061,1361892,2269830,3089613,4018296,2802639,
    3869130,3098631,2630829,1193826,3381096,4062198,1821369,4690182,1369218,2832069,1823196],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group1_ok : group1.all check = true := by decide +kernel

private def group2 : List Row := [
  ⟨8, [0,1,2,4,6,8,9],
   [6208169,6820196,8408921,6968201,3840926,6021689,6682019,4498601,8918420,6201896,4860149,3269408,
    8842091,4680194,8218940,3409286,4019864,4604981,4948061,8214098,6980216,6862019,6269801,8920841,
    6012869,3426890,3940268,6802169,6698021,6120698,4468019,6602189,8840291,4094861,3894026,3940682,
    8408219,6092681,8140892,6016289,6198206,8028941,8490821,8289041,3924608,6182069,3689402,3824690,
    6218096,8024918,6019826,3692480,6821069,4968104,6801296,1216084,3249086,6196280,4480961,3906842,
    6290168,6628190,3694208,8042198,2186429,8041892,2816924,6016928,1084621,1246018,2498612,2169482,
    2948126,8894021,2182964,2698241,3026849,4840196,2621489,2124986],
   [3410896,3694108,3140968,3869410,3941086,2864029,1189246,1246891,7281094,3689140,1892164,3698410,
    5609128,3410689,3108946,3984106,5186092,5890612,1924681,3840916,2086429,1192648,3491086,3891406,
    9014296,9160294,1924816,5901862,3841690,1216948,3416089,3169480,2628094,1912468,3486910,5192860,
    2608429,1684921,1821946,1419268,3148690,1624891,1482196,1948621,2984602,2460829,1218964,1168924,
    3109486,5928610,1849126,3198406,3460918,1912486,3041896,1921648,1846219,2286409,9902641,2098462,
    1496218,3469018,2864902,3649018,5016982,3689041,3684190,9691024,1921864,5906812,3980416,2296408],
   []⟩,
  ⟨8, [0,1,3,4,6,8,9],
   [8391084,8410389,8349108,8108934,8134089,8384910,8091348,8849103,8910483,8941308,8408139,8413098,
    8894130,8398410,8104398,8491038,6918036,3468093,8134908,8940813,8910348,8841039,5861094,8190834,
    8108493,5481609,6103896,8984103,8410983,3630894,6901386,6816903,8809413,8109438,6103689,8831940,
    8089134,6368901,6039186,8943810,8438091,3839640,8491308,8893104,3360894,8148390,2648139,2369814,
    8849310,8098341,1340186,3406389,3096483,3634098,2618349,8381409,2841369,8149083,8904813,6180693,
    8439180,1603418,8043918,5498160,5964180,3468039,5489610,5104968,8309184,8314089,3869340,6960183,
    2396148,2681349,3609483,8198340],
   [2860349,2483069,2803649,2830694,2986034,2498306,1396841,1468391,1431896,2068349,1189346,4801964,
    1816943,2069834,1893416,4108496,1469183,2834069,2498603,2603489,1469318,2304986,9396014,9349601,
    2306849,4968041,1461938,1918436,1318946,5630981,4804169,1691843,2036984,2980364,4601498,7381049,
    9930146,1839641,4469801,5831609,4904681,4608194,9496301,4190864,2360498,1894361,1846913,1384196,
    1618934,9364901,1638491,1936841,9164930,4814096,1463918,1619438,4649081,1864139,1369184,7380914,
    5963018,1438619,1946831,4681904,2349806,2964803,1694318,2380469,9904316,2480369,2046893,1916348,
    2630948,1486193,1194683,2930846,1936481,1364918,1138694,1134968],
   []⟩,
  ⟨8, [0,2,3,4,6,8,9],
   [8420389,8402398,8894023,2683429,6396820,6968203,6682093,6820936,8940238,2368429,8289403,8342089,
    8403892,6398206,6206839,6820693,1342068,8984203,6369820,6082396,6209683,8203849,6923680,8394208,
    8023948,8934028,6382069,6239806,2432986,1403268,6823906,8240398,2983642,8042893,2842369,2429836,
    6809236,6026983,5829640,6208396,8403289,8408923,8039482,2436289,6692803,2826439,1863420,2283964,
    4498036,8920384,6280936,5420968,8942038,6068239,2862439,6280369,4983064,8028943,1203486,2236849,
    1260843,5024896,8389402,1324806,2496832,2638249,2382469,6920683,2624983,6908362,8380492,8034928,
    2263498,6820396,6368209,4068493,5624089,5286409,2398642],
   [4862049,3643908,4620489,1932468,1324896,1893246,3490863,4986204,1694328,3468390,4602849,3438960,
    3364908,3684390,3908436,3389064,3396480,3890643,3096438,3639048,1489236,3904863,3863904,7849032,
    3469083,3390846,7293084,1236948,7284930,4289604,4206498,7809324,3048936,4028649,7930284,1893426,
    3960834,3906843,3068493,7483902,3648903,1923486,4460289,3490638,3403896,1492386,4896204,3893064,
    4486209,7804932,4086249,3049368,3390684,3360948,4204869,7039284,3609834,3308964,1834692,1692483,
    4604928,9263490,3468903,1689432,3846390,4986024,1234689,3869340,9063249,1348926,4684290,1293648,
    3386940,1438926,1623849,1943628,1624398],
   []⟩,
  ⟨8, [1,2,3,4,6,8,9],
   [6218396,6396821,6219683,6968213,8389142,6382196,8412893,6216839,6821963,6683921,5612948,6921836,
    5894612,6213986,8913428,6169823,8842913,6863219,6198236,8249138,6369281,6839126,5486129,8341928,
    8143892,6182693,6692183,6639821,8419238,6968321,6213698,6682139,8391284,8124938,3942638,8241893,
    8412389,4498631,6291638,8849123,6186392,6218639,6123968,6928163,4681934,6812369,8984123,6638219,
    8912843,6819236,8428913,5986412,8184293,5628419,8394128,6321986,6923681,8234918,4364819,5261489,
    5849612,4314689,5862491,4986134,5612984,6963218,6238196,5128946,5261894,3948236,6136289,1862431,
    4138496,3362894,4639814,4164938,6218963,1314268,4169384,6132689,3629438,3296843,1241863,6291386,
    3689423,3293648,4916483,1486231,8932418,8934128,5841692,8428391,4184963,6219836,4463189,5864912,
    3264389],
   [4218649,2683429,3413968,3964138,4486219,4862149,2348629,3641398,4498621,4621489,3914638,3139648,
    4649821,3468913,3389164,3639148,3891463,4219864,2836429,3896413,3946183,2364829,2834296,2298364,
    3461389,2469832,2283649,2698342,3614893,9312469,4648219,4826491,3148963,3683914,3941683,2362984,
    3394618,4264981,3138946,3413689,7431829,4864219,2832964,2624983,7312894,2298436,2486932,5963128,
    2948632,2369482,3163489,3946813,2432986,4194826,2342869,2328496,4248961,4842196,3891643,2836249,
    2463298,2294683,3638941,3439681,5839612,4648291,2263498,7142839,4169824,5893162,4468192,2849362,
    4846192,9249136,2429836,3941368,2963842,4164298,4286419,2396482,3986341,5916832,2983246,2298463,
    4186249,7493281,3149683,3938641,7248139,2468239,2934268,4628941,2326489,2634298,2293684,2249683],
   []⟩,
  ⟨8, [0,1,2,5,6,8,9],
   [8190582,7216980,7681209,8182905,7981620,7198206,8902185,7209816,8089215,7620981,7698120,7820619,
    8091258,8158290,8829015,4086951,4905186,7812690,1561208,8215908,8920158,7986210,2812659,7619820,
    7869120,8508912,1265801,7280916,7906821,1205618,1860251,4519086,7290681,8089152,7920816,1802561,
    7682091,8280195,2658129,2152986,8052891,8258901,4509681,4501869,1816502,7296810,8190825,7681920,
    1156208,4019568,4985601,1856021,7208169,1602815,4169508,4156908,7962108,8951028,2659812,7168092,
    7206981,8850192,8918520,1162085,2681529,8205819,8528901,4086195,4105968,1058621,3820956,4618950,
    7109682,8082951,3290658,4195806,4681905],
   [2058269,2805629,2268059,2680529,2269805,3098156,2059826,2059682,6210869,2698052,2205986,1951628,
    3659810,2805296,6108692,1625189,7851209,3985106,3698105,1912568,2056829,1265198,7812059,2802695,
    3685910,2096582,1251896,2280659,7598120,1621859,2829056,3859106,1892516,2965082,2580269,7981205,
    7980251,7512980,7905812,1925168,3910685,9169502,1219658,7208159,7509812,3109856,1195268,6810692,
    2296805,2605982,7185092,7120589,1829561,1986152,1685291,1251689,1915286,2598062,1965128,1569218,
    1652189,3815096,3568109,1692581,9502619,1619528,2689520,1156298,1281965,9052916,1215968,1516289,
    1851296,1189526,9910256,1126958],
   []⟩,
  ⟨8, [0,1,3,5,6,8,9],
   [8591308,8130895,8310958,8913058,8893105,8308915,8589130,8315890,8159308,8130589,8895310,5618059,
    8158930,5180659,5601598,8831905,8931058,8309158,8308591,5805619,8890315,5968105,7830169,5598601,
    8958310,5061859,8513098,8831095,8193085,7316809,7698031,8910835,8951308,5680159,3639580,3963850,
    8859130,8351098,8583109,1056831,8359018,7980136,5691805,8930851,5065981,7168039,8309581,2815369,
    5015869,8890513,5019865,8103589,1160385,8135908,3608395,3360598,8130985,3860539,7630819,2381569,
    5580961,7980631,8859031,3965380,5918065,8158093,5698015,5580619,3095386,5968501,2315986,8509183,
    3839605,5561980,2358169,3059863,2135689],
   [6108936,6369108,4508691,2835069,1589361,2530689,1638591,1561938,4690518,4195086,6910386,2350869,
    6091368,1158963,6310896,4891506,2983056,1631895,9501963,4819056,1391658,9015693,6698103,1189635,
    1619538,9013956,4150698,2085369,1389165,7538019,6691083,4689051,1593618,4509186,2305698,4901568,
    2698530,4650198,1651893,1159863,1358961,1638915,1615938,6890136,2308569,4198650,1139685,6863910,
    4506189,2853069,1361895,2895036,1165398,7380159,7195830,4190568,1563198,4501896,2805369,4869501,
    1951638,7935081,2358069,9105396,7095381,2503869,6306918,1938165,2503986,1561389,2053698,1561839,
    2893065,6891603,1135869,2809536],
   []⟩,
  ⟨8, [0,2,3,5,6,8,9],
   [8302895,8589302,8530289,8829035,8593028,8902853,8958032,5802659,8285930,8853902,8028395,8320859,
    8590283,5068259,8053289,8895032,5658029,8298530,7892036,5082965,8258903,8905832,5508629,8290358,
    8532908,8029538,7869203,5682059,8032589,8903285,5069825,7638920,8059328,5596082,8308952,5850269,
    8203598,1608235,8259038,1652308,7389206,5560829,5205986,7832906,8289503,8930258,7893620,5820596,
    1326508,8308259,8598023,8805329,1583620,2569283,7328690,8528309,4893560,5986502,5569802,4603985,
    5052896,1608352,8058923,8582930,4390658,2523968,5298506,8520389,4960358,2395628,8302985,4539608,
    2526389,2853926,2236589],
   [1368925,1936825,4965208,3639850,1689235,1259368,4896520,1923685,4520896,4652089,1859263,3963850,
    1396258,1893625,1938265,1692358,4589620,6820639,3836950,1285936,3856093,1365892,1695238,4208965,
    3938506,3850963,1683295,1592386,1628593,4506892,4625908,4596280,4892065,4890652,9369502,1623895,
    1536928,1925368,3385096,1689352,3508693,4685920,7520389,4926508,9695203,4862509,3350986,7985203,
    1832695,1635289,4825960,1639258,1689532,1958362,3695380,9052396,4890256,1589326,4608529,4982560,
    6920836,1986532,6293806,1369285,1963825,4580962,1269835,1823965,4906528,1538692,3950683,1256893,
    4528609,4685902,1832659,1935268,1398526,1239658,1358629,1295863],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group2_ok : group2.all check = true := by decide +kernel

private def group3 : List Row := [
  ⟨8, [1,2,3,5,6,8,9],
   [8589312,8593128,8913285,8315892,8891532,8329158,8832915,5615829,8358912,5861529,8291358,8582931,
    8853192,5829615,8391285,5812965,8915328,8128935,8931582,7639821,8289153,5596182,5298615,1218635,
    5681259,8318529,5659812,1385621,1215863,8912853,8283915,8839125,8925831,8831295,8312985,8358291,
    8931258,5281596,7821963,5612589,1125638,1856321,1861235,5586129,5812659,1623518,1621583,7293681,
    4896153,8928315,8185329,1158623,8192835,5156982,8132958,1612358,8328195,1832156,1362185,1253861,
    1538621,5186259,4198536,4618953,1321865,5985612,8591382,5162985,5815692,8513928,3258396,8129538,
    5218569,4581936,5658129,8193285,8915238,8132589,5965128,4568931,5526189,1153628,5861259,1563218,
    3895236,7936812,5169258,5215896,5295681,4319568,3285639,4659381,7196823,3256893],
   [2835296,4521896,2698352,2352869,2683529,4689521,2536982,4852691,2583269,4951268,4892516,4568921,
    2985326,4695128,3968153,4952186,4925168,4869251,2598326,4965218,2359826,4521689,4256891,3861539,
    2529836,2368529,4218956,2285369,3681593,2853629,3815963,2352986,2269835,4251869,4519268,9126539,
    3936815,4651928,4295186,2283596,9165239,2358269,4926851,2529368,4218695,4256981,4268519,4519682,
    4685291,9152396,2293856,4968521,4681952,6839126,2832569,7951823,2328956,2352698,3815936,2982653,
    3156983,2538629,3168593,2396852,6236819,2632985,4152689,9513692,2869352,2983256,3518396,2598263,
    2935826,2528936,3398165,7981325,2865932,4819526,9239516,2963582,2259683,2596832,3391658,3816953,
    4192856,4216589,6892163,2286953,2269358,2285936,4865129,3815369,2582396,2983562,2625893,2532698,
    3568139,7831952],
   [(811111, 3679085421, 3986175420)]⟩,
  ⟨8, [0,1,4,5,6,8,9],
   [7681049,7810496,7968104,7496810,7810649,7981064,8594108,8159408,7649810,7108469,8105948,8415890,
    8190845,7168049,7498106,8148905,8941058,7810964,7069814,8918405,7980614,8091584,6015689,7461980,
    8904815,8059148,8091458,8841590,7961480,8419085,7614980,7601498,7109684,8584910,7680914,8158490,
    6015968,7196804,8540891,7846109,8490158,7618094,8158940,6501689,8159084,8405918,7061489,8019458,
    8895140,7964810,8098415,3689450,6691508,7608419,8041895,7604981,7461098,2961548,8018594,8940581,
    7469810,3864059,3809465,7491680,8419805,3608594,2156948,3569048,8508941,2459861,2514896],
   [7810549,7981054,2560489,7549810,7598104,6401698,2605849,1946518,1489651,1651948,2604985,7485109,
    7105489,7498510,1895461,2659804,6940168,1469518,1456891,2856049,7801459,2648059,2605498,1465198,
    2064859,1541968,2860495,7958104,2986045,6401986,7180459,7849510,2568049,6840169,1189546,6894016,
    2869504,1519486,6140896,2489605,2496058,6801694,7985104,7810954,2804596,6914086,2049865,2695048,
    2649805,2054689,7185049,1465891,1854691,6186904,7048519,1195486,1561984,7580491,2590684,1148695,
    7981450,2498065,6819406,7104598,1451698,7491805,1596481,7815049,5905168,1149568,2904685,1154689],
   []⟩,
  ⟨8, [0,2,4,5,6,8,9],
   [8420598,8204589,8894205,8942058,8205948,8920485,7906824,8204895,8892045,7846290,8489025,7920684,
    7268094,7849206,7684920,7490862,8598204,8025894,8240958,1625048,6280569,6580269,8420589,2628459,
    7862094,7492086,8842059,8028945,7469082,8294058,2586429,7608294,8540298,4564980,8024859,7496820,
    6805269,7926408,6958206,8208459,8859204,4486095,8485209,8852049,7924806,8042589,4895640,7908642,
    8520489,7068924,1245608,7094628,7609248,6056829,2684259,2968425,6825096,7948062,8920845,2429685,
    7962840,6268509,7892640,7290846,4896054,7628490,8259048,2684295,2645298,7249860,2298564,1520864,
    6280659,4064598,4465089,2482695,1065428,2254968],
   [6840269,1524968,1489526,1695248,1952648,3845096,1526894,5269085,5590862,6698402,5058926,3450896,
    1549268,1269548,1896524,7548092,1652498,5286905,1568924,5865902,3540698,3954086,5902685,1526489,
    1256948,3908456,7480952,7508294,1628954,5659028,6629840,5089265,1926548,6482069,1582694,1869542,
    3684509,3496850,5086592,5589026,1869254,5928056,5265908,5609285,3648509,6982406,5908562,7805492,
    1968524,1695284,5690825,7485920,3495680,1289564,3048569,1689452,3069854,7298054,7982054,7502849,
    5258609,7094582,9965042,5890256,3458096,5692805,1649528,1862594,6284069,7940582,3850469,7894052,
    5806529,7208459,3584096,1258694,1856429,1529864],
   []⟩,
  ⟨8, [1,2,4,5,6,8,9],
   [8894215,8421598,8942158,8859421,8218945,8459218,8921458,8214598,8584219,8842195,8218459,1524186,
    8245918,8921845,1512468,8428915,8492185,1186524,8294158,8591428,1248516,8491582,8421859,8215894,
    4518694,8241985,8589412,8582941,1241568,8945821,7269814,7681294,7496812,1468521,7814629,7628149,
    7821496,8289541,4851649,4651984,6698512,8125948,8592148,6512689,8189425,8598241,8914258,7981462,
    1651248,8842519,8942815,4869514,8849215,8485921,4498516,8958421,4815496,8425891,4649851,8142895,
    1512684,4985164,4169584,8219845,8459182,4816954,1518246,6185296,7948126,4481695,8245819,1152864,
    8285419,8192458,6865129,8415928,6156829,8185942,7946182,4581946,7984621,1685124,7891246,4596481,
    7182946,7846129,8295814,8185249,6269581,3254698,6156982,4469185,3284569,6196825,4569841,7216489,
    4851694,4568149,3248569,3659482],
   [2586429,2645982,2629845,2628459,2564829,2462859,5591268,5612895,5659128,2845629,2459682,2598642,
    2684259,3698415,3841569,3984156,2648295,2964285,3415869,2296485,5126598,5586912,2982645,3145896,
    2428965,5291685,2642589,3158469,5912658,5159286,2598264,5562981,7514982,5859162,2458296,2956482,
    5156928,2965842,2268459,5912865,5296158,2986542,2482965,2824659,9429516,5856291,3169845,2429658,
    3948156,3184596,6284169,5892615,5981265,9651429,3968145,5915628,3416985,5852916,2562489,3145986,
    2452698,2456289,5912586,5681925,2495826,3986415,6126894,2985462,2549286,2864529,6296841,5582196,
    9195426,2496582,2826549,2629584,2298465,9154296,6694182,2594826,7124985,5516928,5298615,9164925,
    2256984,5518692,5859612,3456891,5129685,5895261,5581926,5862159,9542169,3469158,5659281,9625941,
    3691485,7294158,3694158,7581294,5982516,2592684,2945682],
   []⟩,
  ⟨8, [0,3,4,5,6,8,9],
   [6853906,8304895,7960384,8489305,7038496,8430598,7496803,8493058,7968034,6580693,6538906,6908536,
    7803964,8043985,7638049,2653849,7306498,7804639,8389045,7963048,7896304,8834905,6509386,8043598,
    7049683,8594308,8403859,2348569,6806953,7369804,7830649,8430958,6839056,2564398,7034986,7649308,
    7368049,2536984,6385906,7039846,7903486,8903845,2564839,7890364,7936804,8308594,7830469,6530968,
    7398604,6695083,6095836,8938405,2834956,8305489,6380596,1540386,2986354,2856349,6506893,6059368,
    8098354,5569480,6956830,8840395,2859436,7463089,5480659,7640839,6980563,5406895,2356948,2389456,
    2638594,2583694,2598364],
   [6843906,6904386,6840693,6439086,5683059,6698043,6938406,7590384,7859034,6906843,5598306,1436958,
    6869340,7985304,7304958,6048936,7530498,6890436,1459368,6384096,6408693,1593468,7038459,1345896,
    5830956,5968305,6480936,1689435,4596804,6369408,7538094,7039584,4498056,7045983,6690483,6836940,
    5596830,7084953,5983065,7503849,6694308,7034985,7385094,7053498,7854903,7308549,1943685,1894356,
    4806594,6649380,1645938,6940368,1436895,4964805,4809456,1568934,4085496,1438569,7039845,4068459,
    1435698,4465890,4480695,4096584,6364980,4948560,4968054,4896045,1359648,1834965,1689534,1435896,
    1936548,4568490,6048369,5039568,1643598,1365984],
   []⟩,
  ⟨8, [1,3,4,5,6,8,9],
   [8591348,8589134,8913485,6516938,6938516,6851693,8134895,6935168,6391856,6169385,8348915,8485913,
    6916853,6895136,7981634,6951386,6513896,3596483,6689513,5498165,6185936,8893145,7816349,6398651,
    7381496,6538916,7834619,6651938,6139658,5981645,8849135,1634518,1518643,8139548,7814963,8913458,
    6386591,8359148,1451638,3386459,5861495,7819634,6685391,6869153,6913865,6685139,5619845,6198356,
    7349816,6931658,6915386,6916538,7843196,6856913,7986314,5549861,6635918,8341895,7948631,5614985,
    3598634,7936184,8519348,6816935,3659348,8431598,6156938,5845961,6169835,5984165,5496185,7384169,
    6135968,8915438,5946158,1841653,6539168,6953861,3539648,5185964,1168543,6631598,8135894,8154398,
    5491658,7348961,8514938,6153698,5614958,6365198,8159834,1145386,6189536,5915486,3658349,3593864,
    3638945],
   [2865349,2653489,2534869,4516984,4498516,2348569,6914386,4851694,4149856,2354986,4169548,4485196,
    2985634,2569834,4519486,6894136,4951846,4518649,2683549,6491368,4486951,6168493,2356498,4869514,
    4591684,7398154,6149368,4815496,2856349,6863491,4451986,2498356,2638954,6348916,4948651,4694851,
    4965184,2365489,2498635,4185946,4594816,4489561,4581496,2835649,4918546,6893461,2983564,6968341,
    4951468,4548196,4519864,6413689,4486519,2683954,4149685,4418569,6861943,6439168,5831695,4514698,
    6391648,4651984,4491856,2356849,7981534,2563498,4561849,6648139,2649835,7593814,2634859,4819465,
    4916584,9193456,7534981,6143689,4146859,6614938,4816459,4481965,4685194,6946318,5615839,7318459,
    4451689,4964851,2395486,2698354,4561498,7948513,4194586,4548169,5163985,4964815,2986345,9465391],
   []⟩,
  ⟨8, [2,3,4,5,6,8,9],
   [6825396,7863924,5859642,6695823,5642859,5596482,6582396,6823956,5428596,8423895,7846392,7924638,
    7839264,6682539,7932684,5285964,5642985,5964825,6539826,5598246,8389425,8239584,7892463,1435268,
    7369284,7849326,8942538,8234598,5684295,8594238,6652983,8325489,5629845,7236894,6968253,5425968,
    1634528,7386924,8243859,5249685,5482956,5842695,8342598,1352468,5496825,7469238,5964285,6283596,
    5648592,4584963,6592683,4635849,6396852,8238945,5829564,7648923,6568293,8249538,5429856,5562489,
    5298456,5659428,8935428,6268395,5984562,7824963,8354298,8843295,7364892,5942856,5248569,5865294,
    7293864,8932485,5594286,5865429,4683495,6296583,8234985,6528693,8348592,5925864,7362984,8893425,
    8532894,1462358,8358249,4564398,1546238,8589234,5295846,7348926,5465982,8492358,4435698,4435986],
   [4856249,4985624,4624985,4596824,4562498,5328596,4849625,6842396,4624859,5659832,5698325,4825964,
    4962584,3539684,5856932,3485396,4682495,4249856,5832569,5329685,5569328,3864539,4498265,4652849,
    3839564,5863295,5683592,4268549,3845369,5932856,5593286,7392548,4284956,3453986,4964825,3546893,
    4825649,3698453,3469853,5583269,4659284,6926843,4498562,5325698,5258369,3954863,3945638,5328659,
    3583946,4526498,6843926,4485692,3685493,4249658,6396482,4928564,3489536,4264598,7352894,3685349,
    5285963,4485926,6684239,4498526,4469528,7259483,4854962,5269385,6924683,9395246,3465839,4459682,
    7295438,3986453,3895463,4482659,5256389,5392856,3854396,4956824,3486953,4692845,3593468,7452398,
    7832594,9293564,4958462,3649583,7524983,3869534,3396845,3563489,5285639,4659824,6438269,3536948],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group3_ok : group3.all check = true := by decide +kernel

private def group4 : List Row := [
  ⟨8, [0,1,2,3,7,8,9],
   [5702189,5210879,3023978,3798023,3082397,5872019,3239807,4108973,3028739,3987023,3389207,3203897,
    5120798,5208719,3780239,5982107,3892073,5720819,5798210,3920873,5812097,3802793,5821079,3072839,
    5208971,5082179,5897201,3980273,4170389,3078923,4937108,4310897,4107398,3978203,5972018,3397820,
    5029871,2829173,5021897,5298107,5127089,2871932,1708231,3392087,5928701,5709218,3089723,4109783,
    5297081,2178392,3739802,1237018,5209817,5192078,2197832,4817039,3809237,5810279,5820971,2927813,
    4091873,5987210,4381790,3928073,4937810,2839217,2173892,2283917,1870123,2739182,2781329,2931872,
    2127893,1123708,3839720,2287139,2392871,2712839],
   [3798013,3013987,3801397,3139807,3398107,3890137,3019873,4210897,3810739,2297830,2897302,2937082,
    3879013,3701983,3013798,4170289,3981073,3073918,4710298,3389701,4789210,4921078,2830792,3873901,
    2307928,3739018,3189073,3807391,8913028,3107839,2873029,2293087,2308729,3198703,2829307,8190328,
    8108923,3870193,2309287,2870932,3391078,3790183,3138079,4120798,9012973,2392780,8139028,1987231,
    1139782,8031298,1938721,3901873,8289031,8321908,2873902,1971823,2302789,9017293,9710239,8091238,
    3183907,2378092,8301982,9327109,1782913,1781239,2870329,4072981,1728193,3708391,1283971,1193782,
    1718392],
   []⟩,
  ⟨8, [0,1,2,4,7,8,9],
   [4498107,4107849,4810497,4107984,4481079,4079814,6270819,6287019,6298701,4810749,6702819,6729801,
    6872019,4801479,6701982,4749810,6270198,4980147,6027189,6019872,6018729,4014987,6870129,4798014,
    6297081,6189702,6701289,4801794,6978201,3274089,3972408,4180794,9849012,1208174,4498710,1748201,
    1784021,9102498,6907281,4017849,1840217,9049281,6720819,3470892,4870914,6718029,6801972,4487109,
    3897402,4148709,6207819,6987021,2794128,3298470,6920718,4481907,3729048,3420879,2781492,6021789,
    2478912,9048129,2281947,2928147,6092187,6720198,2412798,6218790,6792180,9028419,2284197],
   [3740189,3974018,3897401,5791208,3401978,1749821,5912708,1792481,1721984,5217890,3714089,5178920,
    1821749,3140798,8890214,1248197,1198274,1497821,5210978,1182497,1819724,5789120,5927108,1217984,
    3047198,5209718,1982174,1978421,1249781,1784921,2908472,1218749,1827491,8419208,3701489,1274819,
    5287091,1219847,2084792,1482791,2429087,3710894,2947802,5892071,5902187,2790284,3409871,5971820,
    5879210,1914827,1718249,1742891,2078924,8240918,2809427,1178492,2490872,9014279,1721894,1918274,
    9901724,8921840,5820791,1829714,5091278,3891704,5270981,1891247,3019874,3791084,3907418,2409287,
    1298471,1487129,2027489,1128794],
   []⟩,
  ⟨8, [0,1,3,4,7,8,9],
   [6730891,6719308,6893071,6708931,9349801,6897301,6930718,9301984,6731908,6307198,6089731,1740183,
    9018349,2179384,1184703,6973018,2917834,3403978,2789314,2134987,6307891,5809174,3470389,2348917,
    1817043,6197038,9180349,5409817,1380471,5481097,1834701,1701843,9039814,5798104,5081479,1047381,
    6318970,6730189,6173908,6189073,5791480,2781934,2498317,6309718,2493178,2981347,1378041,5981704,
    3407398,9019483,1147083,1401837,5149807,6890731,3790438,5840917,5810974,1830147,5914807,2987314,
    6903871,2178934,1347801,5178094,9980341,3908743,3943078,2138497,5897140,6301978,6890137,6983170,
    5107849,2741389],
   [4710849,8439108,2793084,8384910,4871049,2930784,8091348,8843910,8138490,2308947,2879304,8491083,
    8108934,2790834,4710498,4170984,8413890,8910483,2907834,4108749,4847109,2349087,4981704,2308794,
    4184709,4718094,1741839,1473981,1938741,1987431,2907348,4497108,4187049,8389140,8093418,2387904,
    1198473,8489103,2834790,4847019,2873094,8139084,2093487,4098714,4189470,4071849,1784391,8910384,
    1719843,5810973,1148397,2803497,1431789,1438197,2049387,8839041,4709184,2793048,2079348,4908174,
    5130987,1748319,1149378,1198743,8134098,2943807,8140938,2498307,4410897,1137849],
   []⟩,
  ⟨8, [0,2,3,4,7,8,9],
   [6823079,6730829,6983207,6798320,6832097,1827034,6370982,6709832,6982730,1320847,1234807,2398472,
    1372480,6970823,6807239,6098237,9349820,9803249,1730824,6703298,1748230,6832970,6987032,2327948,
    9032489,9348209,9480329,1837204,2394827,2839472,6239780,2948732,9832049,1473280,6308972,6320879,
    1082347,1347082,2478239,1270834,9082493,6397802,9234809,1703482,6820973,6983072,2783942,2473892,
    9304829,5948720,9209834,6083729,1830427,1842730,2984723,9204983,6809723,2897243,2834279,6729803,
    6378029,2472398,2489237,2792348,2294873,5724980,5489720,1487302,1230847,2342879,6987320,6839702,
    6903728,2824397,9432098,2748923,2793824,4370894,6397280,9039482,2247398],
   [3470389,3497083,3703498,3849703,3897034,3073894,3089473,1783249,3390748,1798234,3970348,3398704,
    3307489,1978324,3739084,4708249,3348970,3074398,3908734,3948073,1823497,3703984,4270498,3839470,
    3740839,3047389,3034897,4802749,8098423,1327984,1982473,4498702,8920384,3370849,9039724,8489203,
    3894703,1984723,5723089,8398240,3987340,3304978,9234709,3830794,3083497,8243098,1298347,3479803,
    8982043,3470893,8230948,9720439,3709834,1983274,3793048,5329870,4987024,1782349,4702849,3430897,
    4804729,4720498,8490328,5872309,8928034,3940738,3478390,8028943,1932487,8402983,5987203,3394870,
    9472039,1729348,1734829,3083974,3803974,1498273,3349807,3970483,1234789],
   []⟩,
  ⟨8, [1,2,3,4,7,8,9],
   [6723189,6872319,6897231,6319728,6328971,6327198,3742398,6287319,6932718,3423978,6298713,3247389,
    6239871,6971328,1734821,6837129,6731892,9498123,3239748,3738924,1473821,3427398,6832971,6713298,
    3924738,6397218,9149823,5218974,1273481,3847239,3972438,6328719,1482137,3243897,6982713,6719832,
    1217483,1847321,5789214,3892473,9123984,6183729,9382149,6271389,9321489,3789423,6193872,3389472,
    6972831,3284739,6723981,3839724,1821374,3472389,5749281,5827491,9138249,3274398,6287139,1813247,
    6829713,1218473,5482179,9234981,5489712,1187423,6129738,5974812,6732819,3738942,9932184,9182439,
    4148397,1784231,5189724,5912487,6197238,3423897,1381247,5714829,3274893,1471238,5479218,6312987,
    5172948,5921478,3487392,5127498,3398247,5218749,4947318,3789234,1712348,6198723,5941287,3827934,
    6382917,3943827,3743892,3492783,3823947,3897243,3234987],
   [3741389,3417398,3897413,2348792,3418973,2932784,2328497,2279348,2793284,2834927,3374189,3413897,
    3389741,3971438,2487932,2349278,8492138,8138924,2732948,2489327,3139748,2293487,3978413,3847139,
    2293748,2872934,8489213,8384921,8239184,3174389,2324879,4872149,2834792,3398471,3914738,3984173,
    2432879,3713984,3841397,2348927,8891234,2789432,3394178,2987342,4127498,2497328,9124739,3197438,
    3984713,3874193,2924837,3471398,3473981,3739418,3719843,3439871,4712849,3847391,2879234,8128349,
    3974138,3749381,3398714,3189473,9371249,4498172,2743289,2384297,3391487,8421938,4128794,2329847,
    2372489,4247198,3481739,9197432,3147398,2487239,8182439,2283947,3413789,3497813,2234897,4287149,
    8148392,3134789,2423789,2349782,2947238,9213479,2943872,3394187,2879342,2278439],
   []⟩,
  ⟨8, [0,1,2,5,7,8,9],
   [4951087,4795108,4510897,4857910,4579108,4108957,4879510,7812079,7209817,4891507,4910578,7217980,
    7821097,4789150,9598012,7809721,7982107,1257801,7097821,7280971,4150978,4581790,4517908,4791580,
    7128097,9159802,4908175,7780912,9801295,4795810,3580729,4810957,7817209,9158029,7798120,1201857,
    7721980,4508791,9102985,4918570,3985072,4178950,7172809,4150789,2719582,2971258,7972180,3258709,
    7782019,1708521,4709158,7718290,7918027,3728509,4501978,1257081,1520871,2185972,3975280,4157098,
    4109785,1051287,3087529,4180975,4807159,7279180,3287905,4981057,2195782,4089571,7712089,2785912,
    2125789],
   [6710829,6871029,1257981,2708925,6087129,8192508,2290875,2872905,6298710,1578219,1819257,6710298,
    2907582,1957821,2895702,6710982,2290758,1582197,1195827,2089572,8501892,6170289,2592870,6102789,
    6107298,2908275,2758902,2890725,1258179,3810579,6987102,6128709,2759028,2705892,2297085,8950182,
    8195028,3781059,3085719,1982571,8902518,1279581,8051928,3859701,8189250,1825791,2870592,3850719,
    6027189,6297180,2098752,1275819,2058972,3587019,1129578,2702895,1518792,3017859,2572089,1219587,
    6107829,2275908,1215879,6728091,3598107,1275981,3875019,1185792,3108597,1852791,9701529,3705891,
    2052879,1258197],
   []⟩,
  ⟨8, [0,1,3,5,7,8,9],
   [7370819,7397081,5790185,7708139,5857019,7839701,5580791,5879015,5805719,5817905,7301879,7803971,
    7183079,9013958,7810793,9189503,9350189,7391807,5015789,5870159,7178093,5819057,7108379,5501987,
    7903781,5798501,7378901,9031598,7970813,3570839,7139780,7817039,2753198,7978031,5708195,9950183,
    7790381,7918307,9859013,9013895,7083197,7790831,5087915,5785019,3307859,5179580,5981705,5901587,
    7781390,7971803,3985703,9013589,7813907,7830179,3753980,5895017,5197805,5150987,9093851,7017893,
    7819730,9918035,5980751,2179538,3587903,9805913,2893715,3079385,2197538,5097518,5951807,5189705,
    5815097,2398715,9305981,2538971,9395801],
   [4571089,4957108,4091578,4710895,4175098,4519708,4895710,4157890,4570918,6310879,4709158,4917085,
    4197508,4510987,4178950,9357019,4798510,4750891,9395701,4589107,8130859,1579183,1791853,8530198,
    1857913,4715089,4189570,4150798,4985170,9059713,4518790,8910853,2853709,6391078,4859710,8950138,
    1158793,4785910,2905378,2379508,6817930,2793058,2730598,6930871,4195087,8910583,9197035,6709183,
    1583791,4791085,1591837,4187509,1835791,2738590,4109578,6073189,4905718,4907851,9370195,4897510,
    8859031,2890357,2508739,6103879,9901357,2789503,2570938,9597103,2708359,8953081,8539810,2705938,
    8581039,1391587,9190573,9039715,1139587],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group4_ok : group4.all check = true := by decide +kernel

private def group5 : List Row := [
  ⟨8, [0,2,3,5,7,8,9],
   [7879203,7392087,7920783,7207938,7792038,7837920,7920378,5872059,7389207,7239078,7790823,7078923,
    7208793,5720859,7823907,1783205,7908273,1230857,9203859,7902387,7892073,9395802,7890237,5702598,
    1258307,5897205,5057289,9382059,5570289,9208539,7287903,7238790,4370895,7798203,9038295,5578029,
    1035827,5859702,7382790,1578230,9059823,2597328,5287059,1380257,5972805,1582307,2735892,2893752,
    2295783,7203987,9295380,9035829,9083592,1307582,9839205,7208937,1273805,7278093,7827390,2723958,
    1350782,2527398,2573298,5807952,9082935,7039278,1280357,2357892,5089257,1203875,5928075,2375289,
    2387592,2238759],
   [3850379,8503289,3785039,8530298,3798503,3807539,3538079,3380579,3503987,8895302,3085379,1832795,
    3805397,8985032,1357982,3807953,3980537,8903258,1279835,1325798,1783259,1978235,8508932,4579208,
    4927085,3503879,1375829,8893025,3850739,1823597,8035298,4792508,1935827,3850793,1597832,8895032,
    4259078,1832957,4087925,3509873,1235978,4089275,6730829,8502893,4892705,3087953,1392587,6780932,
    9072593,6973082,9239057,3057839,1792853,3837905,4789025,3573980,8925830,9590273,8938052,1378295,
    1579328,3038957,1873592,6703829,8290358,6729803,8302589,1853279,1287359,4257890],
   []⟩,
  ⟨8, [1,2,3,5,7,8,9],
   [7821793,7798213,7739821,7982173,7237981,7187923,7397281,7219378,7382791,5721859,7812397,7281739,
    7879213,7938127,5572189,7213987,7813279,9295813,7381927,7923781,7129783,7981237,7792183,7728193,
    5587219,7973821,7379812,7281397,1231785,5129857,7821973,7972813,7819723,7723819,4537918,7298137,
    9125839,4917538,4789153,7172398,5198725,7378921,9153982,9285391,9913825,7138279,5895217,5217859,
    9539812,9813592,7879321,7978231,4391578,7927381,5957218,5295781,9215398,5857921,9921358,5872195,
    5589721,5859217,5185279,4789531,7328179,5128597,5897521,5275981,9138295,3278395,9851239,4537198,
    3829573,5179825,1825731,9532189,1283175,7918327,4318957,1238517,5219785,5985712,4513798,7721398,
    7982137,5251987,7182937,3892537,7279381,9238195,4153789,3723958,4587913,3859237,3239758],
   [2893572,2728935,2935728,2297358,2289735,2357289,2735892,3815379,2729358,3798153,2358972,2573298,
    3138579,3781539,3153987,3851397,3985137,2289573,8853192,2372895,2958732,2593728,3537819,3139857,
    2879352,4789125,2273589,2752938,3581379,3513879,3185739,8928513,3758139,3739851,3538791,3798315,
    3317985,3785913,3913857,2359728,2587932,8529831,4512897,8932518,3857391,2872935,3153798,8318925,
    2573892,3571983,2728593,8859312,4791258,9152793,4925718,4891527,2329587,3138795,2875293,3978153,
    3197853,2387592,2923758,9912573,2529738,4512789,4925178,2975832,2357298,3598173,2783295,2395278,
    4518927,9731592,8195328,2273598,9157932,9371259,8531892,9257913,6879132,9327195,3517839,9573921,
    8392815,2893752,8598312,3518793,2539278,4578129,3837915,3185793,3378519,2537892,4579218,2257839],
   []⟩,
  ⟨8, [0,1,4,5,7,8,9],
   [7841079,7984107,7410879,7798410,7814097,7140897,7781409,7410987,7184079,9459801,7981047,7108479,
    7840179,9015984,7719840,7978140,6195708,7104798,6710589,6570198,7798401,7410798,1487051,7041789,
    7479810,3870459,9058419,9584019,7104987,6917058,6895710,1845071,1570481,1745801,1840517,9019845,
    6701598,7980417,7987104,7794108,9801459,6891705,3407589,6708915,7098741,6897051,7980174,6957018,
    2579148,7184097,3087459,7018497,3897405,6719508,9105849,9180495,3058749,3708945,7810974,7914087,
    6170598,9948015,7014879,3547089,7147908,9985041,9895014,6890571,9914805,1105874,1471058,2749158,
    3705894,2178594,2145978],
   [8495108,1845197,8509148,8450918,8891054,8054891,5879015,1519847,5590187,5817905,8510489,1547819,
    1451987,1798451,8489501,8195048,5901587,5587901,8105894,8148950,8459108,8951408,1985417,1451879,
    8845910,6170498,2870594,8091845,1854719,8518904,6894701,2089475,8145089,8910845,2504897,2094758,
    1549871,5190875,5019578,5791058,1517984,1754981,8049518,8541908,1814579,2759048,2970485,2897504,
    8185094,2459087,5579081,1578419,1985741,5957801,1954187,2057948,8891540,1975481,1198547,8518490,
    9740591,8951084,5078195,8804591,9459701,2905784,1415789,1584719,5785901,1918745,1148579,1574198,
    8451098,1178954],
   []⟩,
  ⟨8, [0,2,4,5,7,8,9],
   [7924087,7879240,7408927,7792408,7827940,7279408,7842790,7094278,7784092,7840927,6780295,7789420,
    7427908,6807259,6785029,6957802,7240879,9405829,6802795,9284059,7420897,7409278,9029845,7790842,
    7942078,6598027,7894207,7407892,6975802,7092748,9804592,6025789,6802957,1078254,1805274,1820547,
    7294087,7428790,7492780,7849207,7490827,9429580,6597082,2457928,7478290,1827504,9580942,4874059,
    6897052,7208794,4095847,7290478,1725804,6758092,9280954,1075824,2894572,7094872,7247890,6057892,
    6085279,4507849,9298045,4758049,7728409,9805924,6982570,7049728,2482579,2745892,4049785,2794285],
   [8520498,8895204,8952048,8204958,8502489,3745089,8024895,8905248,8052498,8859024,3705849,1579284,
    8524908,1849527,1927854,5720895,8250489,6807429,9574029,5589720,8890524,1824579,1498527,1982574,
    8549028,1485297,5708925,8209548,3540789,1784952,3870549,8902485,1827954,1257849,8590248,1854792,
    8248950,1952784,1958274,1879254,9402795,6740982,3508974,1578492,1527894,5972058,1798542,3709854,
    9029745,9047295,9059472,9259704,8489052,1245879,3507948,6498072,1985472,3598470,1284795,1948257,
    3895470,8489520,1295784,9529074,6742809,6794280,1478295,1925784,1287549,1759284,3789450,3509874,
    3750948,1245978],
   []⟩,
  ⟨8, [1,2,4,5,7,8,9],
   [7841279,1782451,7984127,7798142,7814297,9284159,1578214,1527841,1451827,9142985,9428159,9129845,
    9298415,1258174,4795814,9812945,9412859,1245817,1182754,4815479,9854129,1825417,1418257,1281547,
    6581729,1784521,9459812,9158429,1175284,1748152,1257481,9415982,9589412,1152847,1475821,6985712,
    1758241,9542981,7498127,9481295,9294581,6729581,7427981,9281459,9284195,9128459,9412589,9845129,
    4157849,1851247,7429817,9592841,1154782,7978142,9841592,1785124,1824175,9842519,1817542,7241987,
    6871529,6518729,6817295,6125789,4481597,9289541,1254187,6158279,1257814,1572841,9258941,6781529,
    9819542,1524781,9541982,9152984,1875421,7729184,1584217,7281794,1182745,6175892,1421587,4817459,
    3542798,6189725,7728941,4148795,7412798,6128957,7742981,1174825,3957824,1582714,9291548,4954178,
    6598271,7129487],
   [8519248,8492518,8248951,2578942,2429578,2759428,8925148,2895742,2794258,2942875,2475892,8189524,
    2589472,2728945,8512489,2427958,3874159,8514892,2594728,8895124,5215978,8524918,3587419,2294875,
    2974285,2427895,8452189,2489275,8851492,3741859,5278591,8948512,2594287,2587294,2749285,5892571,
    2289457,3458719,8458921,9295741,2487592,2945782,2897425,5592718,2425789,8251489,8894251,2829475,
    5957218,2784295,2542897,2789542,5895721,2482795,6498712,3817459,9241597,8952481,8589241,2459782,
    5195287,8214859,9451729,3418975,5587912,2297485,8924815,2259748,8182495,8928541,3418759,3714589,
    2489527,6984172,5187952,2872495,8812594,9941275,2287945,5712859,8849251,2792845,6714829,3798145,
    8589124,9412759,2728594,5157829,2948752,8925418,2982457,2259874,2452987,2587492,8418295,8852419,
    8841592,2478925,2958724,8854129],
   []⟩,
  ⟨8, [0,3,4,5,7,8,9],
   [7798403,7984037,7840379,7403798,7879043,7043879,7904387,7409783,7498037,7947803,7790438,7380479,
    7439807,7087943,6930875,7437980,6793085,7084397,7803794,6930587,7870439,7938047,6579830,7789403,
    7704839,7798340,6730958,6857930,6378905,7430879,7394078,6893057,7043987,7897403,2957384,2735498,
    5974580,7783904,2873495,2739584,1874305,6579308,6805937,7479803,2489357,6537908,7408973,2534897,
    7704389,2945738,7807493,2493578,1458307,5480759,1307458,7940378,7408397,7809743,2349785,9438095,
    1805743,2934857,2547398,7384709,6780953,2537849,6597308,2485379,7083497,1708543,2397458,5745809],
   [8530498,4709584,4580974,4758094,8985304,8305894,1834579,8853049,4584709,1798345,8304958,4709845,
    4958470,1378459,6784930,8489305,1459837,6930784,8849530,8058934,8093485,1845937,8348509,4498705,
    1783495,4805974,1384597,8530849,4597084,8498530,1784359,1957834,8493058,8508394,8593804,6908347,
    1437985,4750984,4859470,6498307,8034895,8548093,8895304,4780594,8983054,9359704,8509483,4947805,
    1837459,9304975,4478590,4470589,1985734,1598437,4798450,4809754,8349058,4794085,8349850,4708495,
    8483509,4745809,6940738,4095748,1938547,8495830,8843905,1584397,1947853,4475908,1973485,8583094,
    1487359,4845970,9594730,8439058,6839407,1398574,6790348,4945078,1357948],
   []⟩,
  ⟨8, [1,3,4,5,7,8,9],
   [7841379,7784139,7413879,7978413,7813497,7148397,7794813,7981347,7143987,7741839,7839741,7498137,
    6893715,1384517,7817439,5581497,9318459,5459817,5157849,7179843,5594781,9319845,7397418,7481739,
    7398174,7413798,5815947,6895371,6973158,6731895,7743981,5415978,5458197,5815794,5749815,5184597,
    9349581,9843195,6931578,6957318,5145789,5589417,7183749,7781943,7973841,9314598,1854173,6573891,
    9498351,7198743,7813479,7974183,5159874,5841597,1845137,5917845,7394178,9431985,5798154,7819743,
    7134879,5548791,1451387,6579138,1438751,7793481,6895731,5597814,5149758,7194783,5578149,6953178,
    9819534,5198475,7483197,7378491,1781345,6379518,7187439,3895743,7847391,9183945,5591847,1548713,
    9159384,7174389,5498517,3843597,5597184,7479813,9345981,3578493,6839157,6359178,3354789,3357489],
   [2789534,2795348,2534897,2895734,2578934,2953748,2493578,2357948,2489357,2349578,2935478,2573489,
    2753894,2953487,2574938,2738954,2937548,2985374,2348795,2389754,2857349,2548973,2479538,4971584,
    2934875,2875394,2348957,2534789,5839175,2897534,5718395,5815937,2357489,2958734,2853497,2539748,
    4489715,2495387,5315789,2739485,5397815,5783915,4714958,2579348,2738549,2537498,2735894,9319547,
    2897354,5935781,2498753,2893547,2873954,4978514,5831975,4987154,9351749,4517984,9351974,9591473,
    9147935,2853479,4498517,9715943,4791584,2487935,2539487,5198735,4894571,5915837,5319875,5385197,
    5379158,6719438,4175489,4891457,5513987,5918735,2375489,4894751,6398471,5783591,6849713,2839547,
    2947385,4475189,4871549,5817935,2593784,2438759,9594371,9974531,4785194,4917854,5735891,4748951,
    6791348],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group5_ok : group5.all check = true := by decide +kernel

private def group6 : List Row := [
  ⟨8, [2,3,4,5,7,8,9],
   [7879423,7942387,7794238,7927843,7923784,7784923,6832759,7849237,7278493,6983275,7392748,6579832,
    7843927,6758329,7247938,7439278,7824397,1583247,6735982,7742839,7892374,7874239,7398427,1785234,
    1832457,6598732,1357824,7283974,7428793,6987532,6738295,1274835,7793842,9324859,7384279,7492783,
    6597382,7243987,9248359,6735829,6983752,1325487,1578324,5827459,6395782,6538729,7938472,7724983,
    9382495,6829573,1348257,7972483,6985372,1782435,7397248,9483259,1478235,9542398,6327958,6598273,
    7249378,7387924,7392487,1857324,6953872,1347852,5742985,1732548,5972458,1348725,9832495,7928374,
    6325798,7479382,6859327,9359482,7493728,7349287,6975832,9845329,6538972,5542789,9482935,1384572,
    4543789,6237859,7739842,5974825,6279853,5947285,5249785,7239487,1357482,4438579,4357498],
   [3485739,3748539,3573849,3857439,3498573,3739854,3753984,6832749,3547389,3984573,3874539,3453879,
    3398745,3735489,3849753,6749832,6832974,8532498,3495783,3473985,6973824,3378549,3839574,8348952,
    6947382,4874925,3453798,3794853,4724958,3549738,3397548,3845379,3954837,6748329,3738495,6497832,
    3975483,3548973,8392485,6397284,8238945,3534987,4589274,4472589,4725894,3347895,4249857,6873249,
    8923485,5972835,3957348,3385497,8935248,4579248,6824739,4958274,8895324,6348297,3974358,4827495,
    4284975,4492758,5987235,6438972,8324589,4849725,4598472,6743289,4798245,4275849,3359784,5239875,
    3538749,6328974,4497285,8328594,4275984,4947825,3789543,3573498,3849573,4457982,6732948,4945872,
    8823954,3438579,8924538,4789425,3374598,8254893,5598732,4895472,3483957,6497283,3793854,4258947,
    6987324,5372589,8489523,3548379,3375894],
   []⟩,
  ⟨8, [0,1,2,6,7,8,9],
   [8290871,8719028,8271908,8918702,8087192,4860197,8790218,2769812,8870291,8902871,3790286,8192078,
    2762981,8187902,8728901,2297681,4019867,2768192,4798601,8092718,1260871,8029178,1086721,2812976,
    8927018,8079218,1876021,8207918,1706218,8890172,2128697,8209187,1208761,2971862,8921870,4086917,
    2718296,2186792,2628719,1762081,2192867,3279086,3872906,3908672,9026198,2629817,1286071,8172890,
    2681729,4806197,1870261,2817629,2172986,2927186,2679821,2186279,1687201,2618972,8829701,2761928,
    3079682,2167829,4681907,4890671,2781296,3029876,1267018,2619728,2197628,3278690,4807196,9612890,
    3290678,1781260,3709826,1082671,4618079,2278196,3620987,3908726,2862971,3289670,8297180,2276819,
    2728961,2867291],
   [7812097,7217980,7798120,7279810,2976082,7981207,3190786,7810927,2809762,7129807,7298107,2672980,
    2680792,7081279,2760829,7092817,7927810,3769018,7780912,2608972,3901876,7281097,2698072,7791280,
    2298760,7208197,2829076,7079182,2976802,7912780,7109287,1768219,8162908,2297608,3910768,7128079,
    2768092,7817902,7081792,2928607,3691078,1927618,3096871,7081927,7792081,1768921,7810279,2876029,
    2278609,7208791,8290861,2629870,8089261,3780196,3196087,7017829,7890721,3860917,3816790,9197602,
    9761902,1687219,3197068,1897216,1682971,1627189,2682709,7910827,3908716,9196207,2872960,7872109,
    1169782,1216987],
   []⟩,
  ⟨8, [0,1,3,6,7,8,9],
   [5861079,5986107,5610879,5798610,5108679,5618097,5679810,5781609,5981067,5810697,5798160,5681079,
    5167809,8913078,8791308,5106789,5698107,5816079,5167980,5109867,5768109,8910873,9198603,8789103,
    5796810,5960817,9180369,9036981,8713098,3890637,5160798,8371089,3608793,3937608,8910387,1736081,
    9019836,3896073,8078931,8819073,5806179,8307918,5810967,8719083,5179806,3098673,8079183,5086917,
    5987610,5819607,9039861,9803619,1683701,9680139,2978316,8879130,2813976,1376018,8718039,3089376,
    3093687,5861907,9309681,2831976,1307618,3678390,2173698,3379086,3086793,2367198,2918763],
   [7830197,7798301,7783019,7301879,7301987,4017698,7308197,4871069,7978031,4710689,7307819,7318079,
    4897016,7079831,2830976,7980317,7830179,2983076,4107896,2803769,4901768,2697830,4876901,7319807,
    4071689,7078319,2380769,7307981,1698173,4890176,8693108,1763981,2807693,2769380,7309781,7180379,
    4190687,4067189,1169873,4691807,2807369,2076983,8108936,9067931,4706819,8106893,1376819,4870691,
    1397681,2039867,2036798,1683971,7971830,1836791,4901876,9906731,4897061,7793801,4189706,4018976,
    1983761,7017389,2078369,1398167,1681739,4761890,2768309,1369187,2837069,4910678,7317890,1397618,
    4869170,2673809],
   []⟩,
  ⟨8, [0,2,3,6,7,8,9],
   [8937028,8893702,8370289,8702938,8730298,8302789,8027398,8289703,8028973,5708629,8297038,8039728,
    8032879,5726089,2829736,8370928,5872609,2298376,8870293,8789032,5976208,8023789,8728903,8890372,
    5760829,5297608,8907238,1073268,8702398,8287903,5207869,8379028,8289370,5970682,2736982,5672098,
    9023896,4390768,2729863,2867392,8703892,8902873,5820769,8897023,2728693,5876029,5068972,8970238,
    1823607,5089726,1763208,5872069,8230798,2863297,5076289,2978623,8897032,8237089,5672890,8287093,
    2937286,2682739,8798032,2982367,2786932,5029786,8389270,5986270,1068327,8237809,8308279],
   [7893207,8029368,7923078,8369028,7789320,8028936,8036892,7320789,8302968,8390268,3796083,8286903,
    8028693,8836029,7790832,8389602,4260798,3679083,4760289,8289036,3863907,7308297,1972368,7879230,
    8860293,8602983,7932087,8903628,3083967,1723689,8896302,8802693,7308927,3690387,8603829,1723896,
    3378960,7327980,4962078,4760928,3379608,8026389,3609837,4986027,1297368,7230879,7892073,8382609,
    3709638,4062978,3069783,4890762,3786390,1987623,7837290,7807932,3083679,8926803,8029386,8092638,
    1239768,1983726,1397682,3907683,3736098,1689372,1687239,4870962,3986073,3683790,3730896,1326879,
    8380629,1236789,3093678],
   []⟩,
  ⟨8, [1,2,3,6,7,8,9],
   [8893712,8937128,8372918,8912873,8291378,8729138,8137892,8871293,8913728,8189372,8738912,8287193,
    8391872,5761289,8789123,8712938,1873621,1638721,8187329,1263718,5876129,1718623,8329871,8278931,
    1167238,3263897,8319287,8329718,1712368,1186723,1721863,8128739,8791238,8192387,8928713,1736218,
    8897132,8123978,1872361,5726189,3826397,8731928,3896237,3387926,8318972,9986123,1671823,1372618,
    8789312,5612897,3237986,8931287,8231798,8397218,8793128,5862179,1623781,8928371,8293187,9963812,
    3796823,8279318,8172839,8389712,9128963,1362871,9218396,1871236,8892173,3863972,4687139,5798612,
    5129876,1632187,8872913,3238796,3782963,9213869,5761298,8289371,9198623,3237869,8291783,3839762,
    8912837,1738216,3726839,8973281,9368219,9236198,3867293,3937268,9186239,3392786,4138769,9396821,
    3328796],
   [2769832,2732986,2698372,3687913,2836729,7823197,2983672,3796138,2297836,2768329,3918637,2836972,
    3961387,3789613,2329786,2327869,2832697,3396817,7231879,3917863,3186397,3679138,2982736,3783961,
    2783296,2793682,3391678,8913268,3396187,3791863,7982317,3179386,3938617,2968732,3189637,2287369,
    3168793,3916378,3678193,2829376,2237698,3863791,2932876,3813967,7821379,3139768,3637891,2673298,
    2369872,3639718,3796813,2783629,3869137,7798213,2298736,8361928,7937281,8328691,4176289,3978136,
    7397821,3186937,3791386,3613978,2782693,3197683,2632789,3781639,3879613,4612987,3398671,2728396,
    4689217,2267839,3861793,4167892,4876129,7913287,2692378,2729863,8812963,2897263,3913768,2673829,
    3738196,7218793,3386917,2367928],
   []⟩,
  ⟨8, [0,1,4,6,7,8,9],
   [6701968,6689701,6701689,6670189,6019768,6769018,6017689,6968701,6187069,6890176,6897016,6706891,
    6071986,8417908,6608719,6170698,8178940,6869071,9846019,8194078,6018976,6067198,6981706,8871409,
    6901768,9498601,3708964,8714098,6687019,6196870,6607198,8490718,8841907,8179408,8098741,9064981,
    6967018,8941078,1480761,6016798,6908716,6790168,3670894,6019876,6078196,3746098,8908471,8879140,
    8184790,3869740,8871094,9918604,8914087,6860719,1401876,3968470,1768140,1814670,2794861,8409871,
    8709418,6987061,2861479,8974018,3046789,3648970,2781964,3684970,1471680,2947168,3867940,2187649],
   [5796108,5961087,5879160,5610897,5681790,5789610,5109678,5817960,5860917,5816790,5196087,5908167,
    5167908,5179608,7147980,5091687,5610978,7481079,7974810,5790861,7981407,5916078,5607891,5690817,
    7748109,5896107,1947681,2764809,8914086,8846091,8469108,8418690,7798140,7180947,5160879,2849067,
    8689104,7140798,5619087,5087619,8406189,1874691,8940816,5679180,8816940,8460918,5786091,7810974,
    1486971,7781094,8891460,7497810,8684910,5601978,1147869,7801479,7104897,8981640,1869714,1978416,
    5876109,7819407,2907864,9410769,5780961,1178946,1498716,8896401,7901847,1684719,1914687,7179084,
    2604798,8496810,1146978,1174698],
   []⟩,
  ⟨8, [0,2,4,6,7,8,9],
   [6820769,6682079,6708269,6980276,6698207,6802796,6207986,6769820,6782069,6027869,8420789,6820697,
    6970826,6978206,6268079,6280796,6807269,9296804,9048296,6026798,8942078,9049682,6026987,4604879,
    4860749,9498602,9469802,6982706,6078269,6706982,6798026,6269807,9498260,8792408,8708942,8240789,
    9068429,9486029,6869702,9624809,4986704,6890267,4806479,6670289,6602789,9680294,8420978,2482967,
    4607984,1047286,1276084,8408927,6780269,9824096,2986472,1472806,2964827,8478902,1072684,4064798,
    9289406,2746892,9846209,9469280,2798642,8402789,1286074,2978642,2627849,1746028,9290486,2497862,
    9960842],
   [3947068,3690748,7407892,3894076,7842790,7908247,7479082,7248907,7790842,7792480,7829074,5729608,
    7924807,3089476,3904768,7087924,3470896,8402968,7784092,8402689,3689074,8642098,5609728,5678920,
    3704896,5897260,7479208,7809247,3468970,8896402,3740968,5920876,7289407,7827904,7940782,9296470,
    3948760,3970684,8042896,9246079,7087942,7790428,7279840,3409876,7092847,5908672,3094768,9047692,
    5628970,5786920,8946208,3768490,5869207,7807924,8862094,5706928,7274908,5620789,5876920,7907482,
    7408972,3790486,3796084,7427980,8246089,3408769,7247980,1246987,5870692,9046792,7804279,1698742,
    1769284,1298476,7879042,5762908],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group6_ok : group6.all check = true := by decide +kernel

private def group7 : List Row := [
  ⟨8, [1,2,4,6,7,8,9],
   [8879241,8924178,8792418,6718269,8942187,8421798,6872169,6769821,8427891,6721689,6682719,9462981,
    8479218,8217948,6968721,6826971,1748216,8894217,8941728,8249178,4481679,8918742,6982176,9496812,
    8248791,9498162,1724816,6698271,8791248,8741928,9624981,6712986,6267189,6216897,8187924,9481962,
    6821769,1247681,8248917,9169482,8419278,8789421,9269814,9628194,1472681,6671982,4186497,3729468,
    9128496,9468129,1176824,1247168,4768149,9142986,3892476,3746892,6982761,8792184,1714826,6186972,
    9196824,9849612,6817926,1678214,6716829,6968217,8241789,4816947,9129684,8429187,6821967,8794128,
    3678924,8287941,3274896,6267198,8287419,6967821,9168942,6279618,3862479,3462798,3297846,6896271,
    1624718,4798146,3427896,6162897,3269874,3247986,3278946],
   [3914768,3746918,3891476,3897146,2864297,3478916,3689741,3741896,3168947,2928647,2847962,3789416,
    3197468,3694178,3468971,2796482,3417896,3947168,2642879,3719468,2879642,2964782,3416978,3769148,
    2648792,2496287,3471689,5791628,2642987,3467918,2782964,8624891,3694718,3841697,2829467,2649827,
    2964827,2768492,2782649,3194687,8914286,3918746,5617928,7981247,3174698,2976842,2467982,9246179,
    9619274,2682794,2847629,9142796,3479168,2289647,3169478,9627149,3897461,2798264,9196247,2784629,
    2876294,2462978,3416789,9247619,2684279,3689417,3769814,2284796,9714962,8641982,8291486,9127694,
    8862419,2826947,3678914,3697184,2946827,3498761,9496712,2697824,2849672,5781692,2796428,3947681,
    3716948,5296781,5276189,2496872,3967148,7481279,5287961,8629418,3974186,5619287,2486927,8146298,
    2624798,2246879],
   []⟩,
  ⟨8, [0,3,4,6,7,8,9],
   [8407389,8074398,8943708,8894073,8709438,8374089,8089743,8438970,8740893,8987043,5769480,8409873,
    5947680,6890736,6738906,8403978,8387940,8840739,6807693,8470938,8340798,8740389,8379408,8437098,
    5678094,6869073,6903687,5694780,8873940,8084739,2836479,8370894,8408793,6687390,6839067,5684097,
    8039478,8489370,2836947,5480976,6079368,8430789,5096847,5078469,5798640,5764809,8794038,1680473,
    5468097,8347089,6093678,6790368,5687094,6390876,8704398,5609847,6683079,5607894,1834706,5479680,
    5984607,2837649,1370684,2734986,2978463,8984037,2964873,2439678,6793608,2496837,8789304],
   [4706849,4870649,8403689,7893047,4670498,8368940,7304897,7930478,8406893,8389406,4687049,4698704,
    8043698,8864039,8403968,8068439,8640389,4470869,7879304,4987604,8940683,7380479,8896403,4704986,
    8094368,7948307,4967084,8609843,8894036,7493078,4780694,7034789,8043986,4746089,1837469,5678309,
    5369807,7307984,4748069,8698043,7907834,7430987,4649708,4870496,8684093,8068934,5973680,8364908,
    5709836,4497806,5783069,5809763,7978340,1347896,5987306,8604398,4490876,1836974,4706894,1369487,
    4679084,4047968,7980347,4806749,1874396,1834679,4068497,4968074,1398476,4769084,5697380,1367849],
   []⟩,
  ⟨8, [1,3,4,6,7,8,9],
   [6736891,6719368,8894137,8941378,6693718,6368971,8879413,6931768,6893176,8413789,6689731,8791438,
    6917386,9819634,3643897,9618349,6871936,9634981,1738416,9349861,8913874,1673841,9368149,9963481,
    3389647,6689173,9498631,8491387,6317896,6397168,8749138,9496318,3647938,6368917,9483169,6173968,
    6968731,6716983,9196834,8879134,9361984,5814967,3978463,6683971,1176843,9634819,9483619,9148369,
    6936871,9183496,6168739,6691738,5761498,8187439,9649813,8478913,9493681,5618497,8789413,6391876,
    1684173,6678931,5916784,9341986,1637184,6389671,6697318,8794381,6637891,1648173,5891647,5814796,
    6168973,9316984,6897316,9481639,3976834,3793846,8791384,5167849,6891673,6378916,5864197,6379186,
    6719863,5678914,9146389,9914683,3483967,3364798],
   [4687149,2683497,4714986,2679834,4698714,2367984,2498367,4176849,4871469,2368497,2836947,2986347,
    2483679,4814769,2796834,2869347,2963784,2349867,2834796,2978364,4981746,2793684,2836479,4817649,
    4149876,2647983,4671849,4174689,4849716,8894136,5639781,2364879,4819476,4187694,9497631,8691384,
    4746819,4648197,4481976,8468913,2768349,4671498,4178496,9473961,2637849,5978163,8641389,2947836,
    2798634,2487936,4716498,2346987,2786349,7318749,8486139,4496718,8913684,8894613,4176984,2497683,
    2378694,4967814,4168479,2478369,2698347,4971486,2483796,7749813,2649387,4479681,4196874,7174983,
    8413869,2436789,8694183,4876194,9349617,2863497,7193847,5987613,2476983,4761849,4649871,7831497,
    4984671,2634798,5136789,8461398,4678914,2789346,2794863,4749681,5831697,2739648,2846973,7148739,
    2378469,2379684],
   []⟩,
  ⟨8, [2,3,4,6,7,8,9],
   [8742398,8897423,8423789,6769823,6782369,8874239,6823976,8394728,8428973,6698237,8437298,8972438,
    6823697,6839726,1723468,1347268,6726839,6982673,8387249,8237489,8943872,8289743,6682397,8372489,
    1687234,8729438,1287346,6397826,1372486,8948723,1724836,1673248,8243798,8723894,6973826,6982376,
    1248736,1836472,6368279,8294873,8987243,6236978,9263849,8438972,1674832,5698724,8239874,6938267,
    8497283,1237486,8942387,6269837,8427398,1867324,8273984,8734928,9896324,6397682,8472389,8347892,
    1376482,8398742,9493862,6967823,8897234,6283697,1473286,8879423,1243687,8824973,1847236,4368794,
    4649738,1748623,6869732,1672348,6389726,9382496,8278439,5629748,6239867,6792638,8983427,6926378,
    1784632,5497862,5849762,1276483,5742689,1873624,1467238,6692378,9324896,6236789,4384976,4763489,
    4936478],
   [3894763,3476893,3479638,3396478,3647938,7879324,3763894,3473968,7893247,3738964,3964738,3389674,
    8423689,7478932,3639478,8642389,3937648,7749328,7324897,7932874,8684239,7327948,7932487,3389467,
    3786394,3768943,3947368,3378946,3946387,3794638,3684793,7832479,3749683,7794832,7983274,8842639,
    3863947,3893476,3496738,3769438,7924837,8364289,4762489,3973684,3847963,3896374,7748392,8239684,
    7487329,3469378,3497683,3478396,9397264,3693487,8264389,8986423,9236479,3679348,7329784,8426938,
    8839246,3847396,3894637,3736894,4827649,3476389,3943678,8489236,5238769,3783964,7247839,8869423,
    3634789,3963748,3673849,7249378,8638942,5689372,3368947,3473896,7827493,3498637,3849763,5983726,
    3743986,4769842,3438967,7274893,3734968,8496283,3649873,7478293,3769834,3367489,3689473,3487693,
    3649738],
   []⟩,
  ⟨8, [0,1,5,6,7,8,9],
   [7681079,7168079,7816097,7761809,7810679,7798160,7176809,7679810,7608179,7817609,7081697,7098167,
    7097681,7761980,7796810,7976180,7609817,7819760,8179508,9056189,7981607,7810796,1657081,8507891,
    3576089,7180967,1087651,8708951,8870915,8891570,8715908,3807956,9560189,7178096,8910758,3089765,
    8570891,3865709,7670981,9980561,8098715,8517908,7081976,9605189,1806571,3986750,8951087,8178950,
    1576801,3657809,3809567,7019687,8857190,8195708,2987165,8178905,1816750,9508619,1068571,7760981,
    2576198,1756018,3798506,1710865,7079168,8815970,3950876,3579680,2196758,7069817,3650798,8795081,
    7096178,3987506,2695187,2187956,2751869,2956718,3809675,8190875,2986751,7701986],
   [6710689,6697108,6971068,6089716,6170896,6108976,6617089,6071698,6897016,7507981,7578109,6107689,
    6870169,6698710,7815079,6907168,7519807,7158097,6169870,7801579,7805197,6689701,6961708,7810975,
    8890651,6708961,7157980,6087169,7095781,8861950,2876509,7759810,6891706,6867091,7980517,8895160,
    8609158,7051879,7975810,6716908,2790586,8089165,6671089,6170986,8650981,2987065,6769018,6706189,
    7580791,7570819,7195807,1658719,6901678,2096578,6691078,7180975,7957801,1678951,1975861,6017698,
    8519068,1867519,7581097,6169078,2765098,1796518,2876905,9179560,2875609,1186795,6986710,1578691,
    8065189,2657890],
   []⟩,
  ⟨8, [0,2,5,6,7,8,9],
   [7692087,7786920,7920867,7679208,7627890,7792068,7608927,4865790,7789206,7267908,7920678,7986207,
    7620987,4089657,7798260,8897502,7278690,7879620,4958607,7209786,4607985,7862097,4096578,7906827,
    8250789,7926087,4579860,7869207,7086792,4960857,8750892,8790528,7790682,4658907,7260879,8502978,
    7092687,8895072,9085269,8578902,7260798,9506298,8702589,1650872,7867920,9850629,4567980,7269078,
    8028957,8925708,7208697,4796085,1576280,1705628,7876209,2298576,8025789,9068952,4879065,7098267,
    8297058,8589720,2976582,4598670,4609758,2267589,4965807,7209876,2896275,7028796,2572869,8529708,
    2586972,2657289,2529786,8728590,2982765,9560289,2256897],
   [6820769,6782069,6708269,6298076,6980726,6729806,6807296,6726980,6280697,6076982,7578920,6978206,
    6802976,7795208,6806729,6082679,6769820,6097826,7925078,6068279,6269807,6982076,7209785,6679802,
    6680279,7285790,7789250,6867209,6768092,7520978,8506892,3865079,6698207,6706829,7207859,6820697,
    7257890,6680972,7892570,6082796,7250789,7208975,6829706,7892057,6976820,8502689,8985602,1758629,
    8689502,1957628,6968072,8589026,7590872,6278069,6897206,8958026,3986507,6602987,8695028,7728590,
    7895072,3968057,8290586,1279568,3057869,6207689,1275689,1625798,6780692,1725689,1789625,9672950,
    1592876,3956780,1895627],
   []⟩,
  ⟨8, [1,2,5,6,7,8,9],
   [7821697,7679821,7798216,7982167,8587291,8725918,8892571,8875192,8918752,8291758,8258917,8187592,
    7682179,8175928,8291875,8957218,8719258,7796821,8528971,1658721,4915678,8871952,8592718,4519786,
    8917528,7268197,8928715,7821976,7217869,1825761,7279681,7681927,1762581,8879125,8952871,7962187,
    1275861,7217968,7927681,7826179,8721589,4896517,8527891,8159287,8921758,4189567,4567918,8192875,
    4795168,8591782,7187926,7928167,7681297,8152798,8529718,8518279,1758261,8279158,1162758,8729851,
    7816927,8715298,4156987,9965812,8275891,4519867,4879156,7697281,1186257,7792816,9561982,8982751,
    1275681,7781692,9125869,1627518,8872519,7621987,9159682,3285769,7198726,3726985,8892175,8718925,
    9862519,8785912,1621785,9615289,3269857,3527986,3867259,3596782],
   [2765982,2658729,2829765,2682975,6871269,2298675,7821579,2687592,2297586,7579821,7982157,7798215,
    2765829,3581769,3975816,8529186,6712986,3178569,2872965,2286759,8916528,2275896,3679815,2957286,
    7812597,8689251,6987126,3815769,8526918,2758296,3681597,3157986,2589726,2698572,6127689,3719856,
    6168972,2659872,8251968,7958217,8182956,3859176,7975821,2759682,2986572,2697258,8689125,2582697,
    8892516,2856729,3816975,7297815,3587196,8219586,7257981,2986725,2895672,3796815,3968157,7529781,
    2758962,7812795,3851697,3975681,8961852,2925876,8195826,7125978,6178692,8869521,2928765,3519687,
    7581279,2287956,2697528,3671589,6871296,8652198,8258691,8896521,2629857,2856972,3756819,7821759,
    2872569,7581927,3597816,2879652,2596782,3687519,2285697,8852169,2589762,2586792,3176985],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group7_ok : group7.all check = true := by decide +kernel

private def group8 : List Row := [
  ⟨8, [0,3,5,6,7,8,9],
   [5768059,5780659,5806759,5759806,5706985,5976805,8530798,5806597,5978065,5670859,8730589,5980675,
    8350987,5598706,8795308,5805976,5068579,8587930,5607859,7789603,5857069,9538609,8597308,8359078,
    8073589,5069875,8789350,8893507,7603789,7986307,7063897,5680759,8785930,8730895,5850679,7390687,
    5067985,8593078,5698075,8357089,8973058,8753098,8837095,1865073,8879530,9605398,5605879,7679038,
    2985673,9850369,8930785,8598307,8307958,7637980,5965807,5987056,9056398,2857693,7789063,8307589,
    2576389,5690785,9360598,5860975,1650738,5970685,9085396,2953678,5056879,5780569,9396805,2657389,
    2563987,2367598],
   [6790836,6809376,4896570,4965708,6837690,6369087,4760958,6093678,6689073,4709658,6693807,6078936,
    6836907,4657098,8630589,6938076,4608975,4589706,4897065,6697380,4706895,6783096,6367908,6683970,
    7305879,6907836,4097568,6308796,6386790,7835079,8859630,6680793,4765890,4759608,8305698,8698530,
    4890765,6680937,6879306,6096873,6739086,4957068,6930786,6783906,7035987,6937860,7057839,4576098,
    7985037,4705968,8893056,4658970,8506983,6087693,1589637,4907658,6879063,6063798,6378096,1978653,
    7783950,6907386,8830956,4657089,4908765,9305679,6679380,6769083,9635970,4658790,1576398,4086579,
    1768539],
   []⟩,
  ⟨8, [1,3,5,6,7,8,9],
   [5786159,5615879,5861579,5798615,7831967,7796831,5179865,7768319,5617985,8793158,7379681,8913587,
    5861795,8789315,7783196,5168597,5185967,5978165,9518369,5589617,9536819,8931578,7683179,9683519,
    7936817,5658791,7819736,9396851,7698317,5596178,7631897,7167839,9136985,5619857,5159786,7793681,
    8357918,5981765,9185369,5865971,7967831,5976815,8579318,9351869,5896157,5158679,7813976,1386571,
    3865937,5586719,9169583,3796385,5687951,8315798,9398156,3856397,8891537,1871635,9693815,5517986,
    7893761,9519836,5786591,7638197,1318765,7819673,5857691,8591873,8895317,5681579,1386715,5961857,
    5981567,7361789,3793865,9316859,9695381,8819375,7379816,5569187,7769831,8851973,1738651,5561798,
    3358796,5865179,5197865,7968731,3597863,3789365,3593678,9389165,5651987,3756389,3358697],
   [4756918,4719568,4891756,4568971,4751896,4875691,4695178,4189576,4957168,4715689,4897516,4789156,
    4178956,4689751,4716895,4195768,4571698,4567918,4951678,2875369,7783519,4958716,4576891,7597831,
    4975186,4915876,7357981,7798351,4689517,4871596,4968751,4516978,7531987,4587196,4158976,7837159,
    6791368,4596718,7573819,4671958,6368917,9371569,7718359,7759831,7395781,7831795,4196875,2538769,
    4971568,4169587,4579168,7985371,4517689,2879356,6987136,6896713,4915768,9673195,7381795,6689371,
    7853719,4856791,9597136,6638971,7518793,8135968,4971856,8139586,4895671,6367891,2598736,6697138,
    4869715,9975163,6639718,6718963,2798536,9196753,2938567,6638917,8135896,2975836,7583179,7891375,
    2785693,7718539,4786915,6873961,8968531,9569137,2756983,4679518,4197658,6687193,2367859,2935786,
    4697851,7739518,9751693,2378569],
   [(691111, 7384296510837529641053692874108357296410526398741000000000007243698510000000000093681754200000000000, 8936247510783529641087362954108732695410872369541000000000007523698410000000000096173854200000000000)]⟩,
  ⟨8, [2,3,5,6,7,8,9],
   [8532789,5872659,5687259,8328957,7923687,5725986,8587932,7692378,7789236,8329578,5598726,8957328,
    5725869,8753298,8785329,7892367,5759862,5869725,8325897,8279358,1627835,8935872,7879623,7862937,
    5258769,5972685,7938267,8328795,8289735,1763825,8593287,8973528,5725698,8732958,5756829,5267589,
    5768295,5728659,8257893,7793682,7938627,7862793,7386927,8352879,8789532,7792386,5596872,7768923,
    8739258,7623798,1562873,8579382,5587296,8725938,7926783,5627598,8372598,1362578,5572869,1658327,
    5287569,9986253,5628975,8738592,7237689,9369852,5286795,5872956,7623879,4587963,5956287,8759283,
    1365728,4896573,8239875,1378625,9258963,8352987,7369278,8529873,4536978,5269587,7869237,4376985,
    8935728,9539268,5567829,7368279,4865397,4598673,4367958],
   [4962578,4579628,4796258,4628957,4657892,4625798,3798653,3865397,3679853,4257968,3856379,3398567,
    8532869,4892657,4765928,3385697,4678925,8895326,3685379,3956837,3537986,3796583,4592678,8698532,
    4679258,3957683,8869325,3786953,4762895,8593286,4576289,4925876,8329568,3678539,3793856,7589237,
    8325689,3657983,3839567,8532698,8952863,8326958,6369827,6837926,8283596,4862957,4628579,8935682,
    8359268,3568397,3579863,3695837,8683529,4926578,4896725,4269587,8856932,7538927,3378659,8835269,
    8268359,3695783,4295678,3963857,6368279,8682953,4976825,4987562,7359827,6798236,9236759,4627859,
    3879536,8569832,4278965,4628795,6829736,4975628,4675892,9739652,4269857,3673985,4726589,3369578,
    3958673,4569782,7952378,6936827,9629735,4568927,4798625,8536298,3853976,8329586,3735698,3357689],
   []⟩,
  ⟨8, [0,4,5,6,7,8,9],
   [6705698,6870569,6897056,6570698,7864097,6857069,7986407,7798640,7479860,6506978,6789506,7840697,
    6805769,7064798,7640789,6795068,6069857,6895706,7847960,7460978,7079648,6708569,7089467,6506897,
    8794508,9546098,6987056,9654089,8450798,6698705,7608947,7467809,7946087,6978506,6598076,6067589,
    9540986,7608497,8970548,8047958,7748609,6098756,8795084,7674980,7408796,8580794,7084697,9086549,
    9549608,7479086,6950876,9865409,9489650,8987450,2658479,7098647,6580967,1608745,7086794,7796840,
    2954678,6875096,6587069,9460589,2986745,1876054,2978645,2798546,6768950,7649807,2765489,7489607,
    6689057,2476598,1584607,2946578,6608597,7469708,2456987,2796458],
   [6704698,6897046,6970468,6046978,5659078,7540798,6074896,6689704,5675908,5708965,7089547,6047689,
    5890675,7579840,7405879,7895407,6406897,5760895,7854079,5789065,6680479,5907658,5876590,6478906,
    6740869,7504987,5069587,7408957,7984750,6068974,7879450,7840597,5760958,6698407,5086759,7954087,
    6049876,5598670,6079486,7459807,5860975,7095478,7798540,7904785,6869047,8954608,5860759,6987046,
    5607589,7947805,8456098,5078965,6709468,5598706,5790658,6098647,7840957,7895740,7940587,8058649,
    6064798,7805947,8596048,9765409,7845709,8450968,1479568,5560789,5907586,1489567,6908746,1674589,
    5589670,7978540,1546987,6094678,6409678],
   [(788889, 2349108765, 9421308765),
    (798889, 2134098765, 9432108765),
    (888889, 2134098765, 1432098765)]⟩,
  ⟨8, [1,4,5,6,7,8,9],
   [6571698,6715689,6897156,6871569,6895716,6957168,7814679,6569871,6716895,6689715,7698147,6169758,
    6751968,6587169,6158976,6697518,7798461,6768951,6516978,7841697,7146879,7781469,6971586,7984167,
    7816497,8594871,8179548,8451789,6186975,7684179,6789516,7817964,7764819,6976518,1457681,7981647,
    8487591,6519786,8879451,1854761,7149687,8459178,6156897,8745891,8951478,7761984,7617849,6719568,
    8791458,8415798,1576418,6975168,7769814,7876149,8578941,9981465,6718659,7649817,6697185,8871594,
    8789541,9614985,6867519,8458719,1584176,6175986,3486957,1784561,6517698,6198756,6869571,8948517,
    8189574,3467985,8491758,8784951,3759684,3786549,1746518,3497586,6851976,6861795,1675148,3645879,
    1465781,3758694,6597861,8857941,1814756,8847915,9154689,7194786,7946187,3457698,3685749,6615798],
   [5879615,5916587,5796158,5618795,5587961,5165897,5786195,5659187,6471689,6971468,5891657,6716948,
    5178965,5589617,5615978,7814579,5791865,5957861,7581479,5679158,5867915,5961785,6149768,6714896,
    6874169,6689471,6189746,5958617,6947168,5875961,6768941,5197658,7597814,5761589,7145798,7978145,
    2576489,2897564,7981457,5157896,6476918,6671894,2648975,6864971,2875649,6147689,6194876,5867591,
    2465789,7451897,6789146,5917865,2598764,6691748,2649758,5795618,6619874,5617589,5591678,2496578,
    2748659,7841597,6746891,5596187,6164798,8914658,5658197,6147968,2765498,5756819,6418967,5986175,
    2796548,2679845,2954768,5195687,5967815,7497581,2657894,7954781,2865479,2968574,5586917,9467519,
    6168749,6179864,9954716,5815697,6467189,6679184,2487596,6189476,6479816,6714869,6761498,6987641,
    2598476],
   [(888889, 1034987652, 9431087652)]⟩,
  ⟨8, [2,4,5,6,7,8,9],
   [6825769,6582769,6758269,6798256,6569827,6982576,4657984,4865497,6698527,6279856,6579682,6827695,
    6756829,4965784,6278569,4856479,6975826,6598276,6697852,6296785,4579864,6785296,7924867,4496857,
    6528679,8245987,7786924,6682597,4648579,8897254,8579248,6852796,7946278,6526798,7789426,7786492,
    7268794,8254789,6567982,4965847,4849657,7489276,8249578,6658297,8578924,4795864,8459728,6827569,
    8795248,8724859,7279468,7692478,8728954,6825697,9542896,6752968,8978425,8892457,6287956,8958472,
    7849267,4584796,4798645,8274895,7879246,4576849,6695782,7497628,8748925,8472598,6529687,7947826,
    9964285,9984652,7762948,8247958,9956428,7829674,8489752,4576498,4497865,4679584,7674928,4486579,
    6872569,6829756,4675894,8279845,6769582,6568297,7768942,8487529,6782965,4475896,4457689],
   [5726895,5597268,5689725,5892765,5658972,5927658,6782469,5759268,5872695,3754689,5958726,6698247,
    5275968,6824769,5596728,6476982,5572896,5289576,5695872,6748296,3895476,6829746,5876592,5672598,
    6974826,3569748,6284697,3857469,3754896,5692758,6249678,5726589,5296875,3987546,5789256,6478269,
    6268479,6469827,6297684,6842796,3457698,3548976,5897625,6694782,5965728,6947682,3695487,3698574,
    3768954,5657289,6679824,3468795,5925687,6967842,6247986,6276849,5295678,5279658,6827496,5762859,
    5972586,3574689,5725986,6968427,9542679,6294876,7942785,3869754,3497586,8245896,6472869,3589467,
    9594726,5258796,3657948,3485679,5765928,5897256,3789645,8526948,6972468,3876459,3597846,5625789,
    3875946,5729856,5956872,3468597,6628947,3564897,3954867,5762895,6872649,7895427,3479856,3794568],
   [(888889, 1024987653, 9421087653),
    (888898, 1249356780, 9420876531),
    (988889, 6123578940, 9421587360)]⟩,
  ⟨8, [3,4,5,6,7,8,9],
   [6789536,6579368,6937568,6693758,6695387,6953786,6768953,6756938,6937856,6369578,5684795,5467985,
    5598476,7863479,5659784,6935687,6875936,7634879,6358796,5784659,6869357,6793685,5846597,6387956,
    6536978,7697843,7437869,6568739,5976485,7483796,5586497,5674859,6576893,7798436,7894763,7796834,
    8754389,6679538,5876459,5648957,5967584,7483679,5498675,7436987,7984367,6859367,7796348,6537896,
    6758693,8374598,5958746,6357689,7634798,8439587,7738649,6853967,8789543,1465738,6567938,1547368,
    1453876,8589734,5869574,5978465,1745683,7743968,8473589,9489653,5468597,5847659,8543789,5469875,
    7798634,5497586,8853497,1783456,8457893,6987356,8537498,1843756,1574386,7834769,5674958,9896543,
    6759386,6396857,7637984,1357648,7479836,6685739,5867549,5596478,7769834,7689473,8457938,9436589,
    5468957],
   [6478936,4657489,5798365,5759836,5583679,6793486,5835976,4749658,4897564,4574986,6378694,6943768,
    4875496,5596837,6469378,4975864,4589674,6948736,4698754,7435897,6493687,6897346,4568974,6693478,
    4659874,4685749,5768359,5983765,6936784,4674958,7357984,4876549,6849367,4756498,7483957,5358697,
    6687934,6678493,4968574,5376859,6987436,4754896,6347968,7743589,4587649,5836597,6689347,4896754,
    4568497,6894637,6384796,4649587,6368947,4948765,5675983,7935478,7854379,6437698,4758649,7795834,
    6349678,7953847,4597486,5369587,6697843,5539867,7537489,6389746,7598437,7859437,5793658,4495876,
    4956784,4476589,6376984,4857469,6368479,5798536,4657849,4456987,4948657,5837596,7435789,4748965,
    4978456,7574389,6893674,4478569,6364789,5589637,6734869,6984367,4795684,5357896,7735948,4567894,
    4984567,8345689],
   [(798889, 9023187654, 8321097654),
    (888889, 1023987654, 9321087654),
    (888898, 1239456780, 9320876541),
    (888899, 6123098754, 4321987650),
    (888989, 7123098654, 5321987604),
    (888998, 1249876350, 5321876940),
    (889799, 6023987154, 4321986750),
    (889889, 8123097654, 6321987054),
    (889898, 1249873650, 5321879640),
    (897989, 7023981654, 5321978604),
    (898889, 9123087654, 7321980654),
    (898898, 1249837650, 5321897640),
    (979889, 8023917654, 6321897054),
    (988889, 1024398765, 4321908765),
    (988898, 1249387650, 5321987640),
    (988899, 6123578940, 9421387650),
    (988989, 9123467850, 9421587360),
    (989889, 8123467950, 9421583760),
    (998889, 7123468950, 9421538760)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group8_ok : group8.all check = true := by decide +kernel

private def rows : List Row :=
  group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++
  group7 ++ group8

private theorem checked : rows.all check = true := by
  simp only [rows, List.all_append,
    group1_ok, group2_ok, group3_ok, group4_ok, group5_ok, group6_ok,
    group7_ok, group8_ok, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem labels : rows.map (fun r => (r.lead,r.ds)) = schedule := by
  decide +kernel

theorem strong (N : ℕ) (hN : 10^10 ≤ N) (hp : IsPandigital N)
    (hsize : (insert 9 (lowSet N)).card ≤ 6)
    (ht : N / top % 10 ∈ leads) (hz : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) :=
  assemble rows checked labels N hN hp hsize ht hz

end PositiveBands

open PositiveBands in
theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H2_R1.H4 := by
  intro N hN _ hp h
  obtain ⟨hcard,hz⟩ := h
  apply strong N hN hp
  · apply (Finset.card_insert_le 9 (lowSet N)).trans
    unfold lowSet
    omega
  · simp [leads, show N / top % 10 = 8 from hz.1]
  · exact hz.2
