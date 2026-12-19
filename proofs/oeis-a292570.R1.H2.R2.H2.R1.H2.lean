import OMAReductions.R_oeis_a292570_R1_H2_R2_H2_R1
import Mathlib

/-!
# A292570: five distinct low digits, digit 9 is 7 or 9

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

namespace OuterBands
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

def leads : List ℕ := [7, 9]

def allowed (ds : List ℕ) := ds

def eligible (a : ℕ) (ds : List ℕ) :=
  Nat.beq ds.length 7 && ds.contains 9 && ds.contains a

def zeroCase (_L : Finset ℕ) : Prop := True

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
    (ht : N / top % 10 ∈ leads) (_hzero : zeroCase (lowSet N)) :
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
    exact hds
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
  ⟨7, [0,1,2,3,4,7,9],
   [5140973,5409713,5734091,5397140,5340917,5173409,5091743,4304729,5341970,4430297,5179340,5903417,
    4973042,5417390,4730429,5709341,5341709,5390741,5970413,5094173,5097341,5419037,4247309,4302497,
    5471093,6072491,5374190,4743029,5934710,5704139,6712094,5147093,5714903,5439170,4407329,4032749,
    5093471,6491702,6019274,4309742,5079143,6072914,5371049,6704921,6190724,4729304,5741903,4470932,
    5341097,5419730,6172049,5740193,5041379,5139407,5437109,4923470,6429701,7317902,5907413,4349702,
    5914703,4942730,3327941,6029714,6049172,5913407,6742019,6921704,6970142,6291047,5417039,4093274,
    6240917,4940327,7930712,4240793,3234179,3719423,5104973,5971034,7290731,6197042,6214709,6201794,
    5304917,3947321,6409712,4397204,4032479,2237410,6027194,3124937],
   [4310749,4473109,4431079,4947310,4310974,4103479,4703149,4731094,5740921,4417309,4943107,5207419,
    5142097,4794130,3720394,4109347,5921740,4149730,5174209,4304917,4741309,5792041,4930417,2123947,
    5217940,4431709,2491237,5409217,3972034,4173094,5974120,4413097,4304179,2413927,2791423,2341297,
    3203794,5140972,4493710,5217409,5042179,2239147,4309741,4371049,2379142,2293417,5420917,3497203,
    4097413,1701234,2374912,4340971,3749203,3042397,2412793,3920347,3437920,5091742,2913247,3043792,
    6207931,4197430,4147093,6029173,4730149,3742039,5172940,5907412,6732091,3039274,1402731,1023174,
    4094731,3024793,6097231,3092473,4701943,5012947,3039472,5219470,1031427,2749213,1421703,2471293,
    3024937,5742109,2924317,2934712,4107394,4493071,6073291,2497312,4317490,4341970,2213974,2947213,
    4390174,2127439],
   []⟩,
  ⟨7, [0,1,2,3,5,7,9],
   [5701539,5750139,5539701,5375019,5501973,6297510,6251097,6725109,5015739,6972510,6109752,5937501,
    5970153,5597013,6510927,5053971,6510279,6107592,6925107,6752910,6271059,5079513,4759230,6751092,
    5501397,6251709,5197503,6251970,6592710,5357019,5150379,6275091,5071359,6095127,5953701,5193750,
    6710529,6129507,5071935,4903572,5701593,5035197,3952317,4930752,8097132,5501739,6921075,3231957,
    8319270,3537219,5319705,3312579,6510792,4092735,5950173,4302975,5139570,6517029,5137059,5175309,
    6097512,6107925,6295071,4235790,2735210,4597230,6975012,3572319,6902751,8931270,8907213,5970315,
    6927150,3235179,6950217,6751209,4357902,5317950,8730921,3532197,5571093,4520937,8937102,4579230,
    8197032,2021573,4375290,4972053,3257139,3279351,5309517,2712053,5579310,3173259,3571239,5109375,
    3135729],
   [3205379,3320579,3532079,4357910,4579310,3720359,3207539,4593107,4309175,1230157,3203597,4795310,
    3520739,3925037,3359207,3792053,4179530,4135790,3735209,4910537,3053927,3503279,4315907,4931075,
    5207519,3072539,3372059,7073921,3392507,4753109,3230759,1031257,4910753,4307951,4531907,4591073,
    7217093,7720913,3052793,3972503,1023175,4731059,4951730,3932057,4310795,7029371,3379025,3079253,
    3205937,1301572,4913057,5970125,2293517,7207391,4930571,4351097,4735091,9213905,3237905,7027193,
    4537190,1102573,1730215,3375920,1205137,5795201,3205793,3957023,1302175,4305791,2259713,4309517,
    5952017,4153970,5750921,5257019,2573192,2913752,3250397,4107953,3397520,3573920,7210793,5517920,
    4917350,3035792,4159037,2791523,5971502,3037529,5291057,5901275,5975120,2173952,1325701,2597132,
    2231957,2372951,9935210,2325791,2123759],
   []⟩,
  ⟨7, [0,1,2,4,5,7,9],
   [8172094,8194720,8209471,8917204,8470921,8492170,8147209,7120975,8207194,8920714,5754091,8719024,
    8214709,8214970,8049217,7597120,5907541,8947021,7712095,8071924,5057941,5540791,5419057,5579401,
    8170294,8419720,8294701,8970142,7592710,7105972,7210759,8092471,8149270,7297105,8172409,8049721,
    5419705,7571092,8720491,7729105,8974201,5401957,7921057,8492017,7907152,8204917,8420971,4457920,
    7975120,7910725,8219704,4527940,2257410,7109275,8749012,7175902,5791540,4592407,5974015,5475091,
    8427019,5705941,8420197,7592107,7590172,8720149,8710942,7752109,4407295,5075419,5415790,7172905,
    5745901,7915270,2250741,8219047,4794025,8019472,5794051,7910572,4049257,4742509,7219570,8047192,
    5459701,8709421,4905742,2271045,5415079,7295170,3975241,3957421,4724950,8490712,2152740,3174592,
    2240157,4275094,4497250,2025741,3145972],
   [1145027,3742059,1501247,1014527,3420579,1250147,1510274,3204759,3597204,1452017,3205974,1027514,
    2914275,1751024,3427059,1274501,1401527,1025147,3974205,3259704,4415097,3057429,1450172,1402751,
    2149275,1275014,1015274,2729145,1512047,1124507,3572049,1201457,3475209,1752104,4541097,6502971,
    3720954,2127594,2591472,2791425,2491275,1714502,1150274,4594107,1075124,4154079,6195072,1102475,
    2274915,1451207,3420795,4759410,3492075,1527104,4401579,4510794,1014752,3702459,3074259,3970425,
    6071952,4941507,9542109,6502197,1210745,2172945,6029571,2942715,7410729,1072541,6270159,3274509,
    4107459,7971240,3504792,9541290,2249175,2145972,3720495,4094715,7742190,3470529,3704295,2924751,
    3507924,6275901,4495107,6091752,3092745,4590174,2217594,3750429,4954017,1175240,2574921,2154279,
    6529170,4094157,3957402],
   []⟩,
  ⟨7, [0,1,3,4,5,7,9],
   [7597013,7701395,7370159,7013975,7103759,8473109,8394710,7159703,8107394,7057139,8731049,8471093,
    7970135,7701539,7953701,8109473,8094731,8947310,7039571,7197035,7015739,8710943,8310497,7710359,
    8347109,7519703,7571039,8910734,8739104,8971340,8391074,8703149,8470391,8937014,8073194,7573019,
    7059731,7395170,8310749,8703914,8071934,8097314,7301579,7095713,2074513,2501374,8901473,6751904,
    7730195,7931057,7017395,8739410,8097143,7950173,7510397,8103947,7790153,6504917,7139705,8149730,
    7957013,8910347,8137490,7795013,7137059,3134795,8103479,2053471,8914703,8310974,8093147,2413057,
    2145037,2514730,8341970,6507491,7971530,8731940,6017945,6145970,8039174,7015397,3591437,6504719,
    6904751,8149073,6179045,8091374,3157349,3957314,4345097,7157390,3375149,8947301,3179534,4035497,
    6495017,3149753,4357409],
   [1540137,1401537,1345017,1410357,1450173,1754013,1015437,2913754,1034157,2495137,1740513,2749153,
    1503417,1175403,1401753,1104375,2491357,1154037,2497513,2139754,2574913,2951374,1517403,1034517,
    1174053,1503741,1741035,2715394,2153974,2137594,2517934,1140537,2539174,1057413,2975134,3304759,
    7403917,1574103,1043751,1105743,2791453,3430795,2513497,1341057,2349517,7094371,2479135,3035947,
    5517409,1374501,5097514,2714953,1045173,1410573,2945317,1450371,1037541,3490375,2913547,7013749,
    7409731,2549713,7943701,2531947,5790541,5704195,7407319,3437095,2457931,1017345,1041537,2317594,
    5540179,2593714,2547391,2495371,7403179,2719354,7319407,2475913,2453917,5059174,3047395,1541073,
    2195473,7301974,5957401,9193450,5579041,2537419,3097534,5905417,2549173,7491730,5490175,2134597,
    5791450,2349715,5504719],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group1_ok : group1.all check = true := by decide +kernel

private def group2 : List Row := [
  ⟨7, [0,2,3,4,5,7,9],
   [6294507,8397024,6250794,6079524,8702493,6507924,6490752,8370249,8249703,6245079,6752904,6075294,
    8497203,6907452,8972034,6492507,6902754,8493702,6079452,6529074,7392057,6509247,6450927,6792450,
    7027395,8037249,6749502,7357920,7379205,7390275,8023749,7725903,8703294,6405279,6524907,6452790,
    6295074,7207593,6509742,6294750,7573920,8039724,8204397,6504972,6950247,7937205,8243970,7937052,
    6052974,7920573,6052497,6974250,8970324,7572093,7290357,8270943,6924507,6790524,6475209,7073592,
    6249507,6752940,7290735,8943702,8074239,3249753,6029457,6427509,3975243,6570492,7329075,2427503,
    7720593,8032947,2375042,6092475,7593702,6094572,6920475,5405937,7359270,8302749,6742095,6209754,
    6740952,2502743,5395470,7592307,6294057,3947532,3279453,3572943,3239745,5703495,3237459,3235974],
   [1534027,1403257,1753402,1340527,4473095,1430275,4943075,2579243,1032457,2425793,1405327,4430975,
    1475302,6507329,2739425,4459730,1734052,2439257,4340795,4593074,2754293,2257943,4735940,6329507,
    4059437,2942753,4349705,1034572,2792435,2395742,4094357,2357924,4497305,4743059,6973250,7397402,
    1324057,6250937,1275340,1043275,2429375,1547302,4309475,6297350,1354702,6750329,4045937,1402735,
    4593470,1740352,1504327,1530274,4435970,4305749,1302754,7237904,2247593,1375402,1043527,6532790,
    2739542,4470359,2547392,2792543,2542793,4347095,4405937,4703459,6073529,7420937,2794253,6290357,
    7394072,1503742,1052347,1543027,2457923,4497053,1450732,4754390,6075329,1035742,2942735,4347590,
    2375429,2427359,6253970,9305429,7920347,4907345,1273405,6329750,6503297,2432579,1072453,7374290,
    4037495,4947503,2395724,5059724,2342579],
   []⟩,
  ⟨7, [1,2,3,4,5,7,9],
   [5419735,6514972,5735941,6729451,5417395,6714529,5934175,6529714,6954712,6547129,6495271,6745192,
    5574193,6971524,5735419,5197435,6712495,5973541,5419573,6471952,6497512,5471593,5143597,6152794,
    6519742,6472519,5435791,7129357,5759143,6195472,6452971,6491725,5359471,6172954,6725149,5574319,
    6751249,5397541,5347195,5473915,5914375,6295174,6457192,5541973,6274951,5357419,6925471,6471259,
    6129574,5971435,6294517,6451927,8917234,4754932,5341957,8271493,5194753,8731942,5741593,6152749,
    6719245,7937512,6914725,5375914,2523147,8397142,7257319,6549172,6591247,4795324,5157943,7235971,
    7125379,5394517,6912745,4975432,7215937,5431975,6597412,7531792,8219347,8143972,7172935,5471359,
    7257931,4539274,7351297,8972134,5734591,4397524,6142759,7931257,8374921,5391754,4527934,4374952,
    4235974],
   [3742539,4975314,4513497,3245397,3574239,3423975,4795134,3957423,3425739,4953147,4517349,3254739,
    4531974,3974253,4793514,3597243,4149753,3452379,4379514,3427593,5214975,4497531,6952731,3542973,
    4951374,5259741,3247359,6973251,4135794,5597421,5721549,4314957,4517934,4513749,3724395,1743251,
    5419275,3432759,3247539,4351794,3275439,3753942,3239754,3945723,4735149,6793152,4751934,5215794,
    3297543,4491357,3453927,3792453,5729415,7413297,1423157,6971325,1254317,4753194,3354279,3542397,
    4473159,4537914,1745123,4934517,1217543,5542179,6395172,3527439,4391754,4347159,3395247,3239475,
    6731952,7193427,3954273,4914735,7179234,3439752,5947215,6715329,1347521,3942735,5219754,1321754,
    5257149,5279451,6527319,4174935,4194537,7247931,3754239,3243975,4319574,4935714,3427953,7317429,
    3345792,5249715,3352497,3723954],
   []⟩,
  ⟨7, [0,1,2,3,6,7,9],
   [5106397,5610379,5107639,5761039,5376109,5107963,5601739,5397610,5971603,5796013,5637109,6976120,
    5103769,6612097,5710639,4963027,6120967,5016379,6209176,3236917,4930627,5610793,4629307,6179620,
    3637921,5693107,4976302,5639170,2731206,5769103,5031697,3263791,5069371,2720163,5796310,5160397,
    2210736,3792361,4306279,6169207,2672310,5910367,6692071,4730692,6176209,3692137,6079162,5109673,
    5631079,4793602,5103976,5713609,6916270,2123076,6172096,4973062,2126370,3923761,5019736,5169037,
    6076291,6627910,5176930,5706913,2316720,2710236,3631792,6097621,2201376,9201793,3317926,5917036,
    6210976,5013697,4230697,4679302,5176093,5971063,3239176,5173690,2621073,6690217,6219760,2027316,
    3397162,9197023,6207196,4360279,4973206,2162730,4036729,4069372,3162793,4763029,5310679,3173926],
   [1637021,1263701,1702163,3920637,4630179,3639207,1701236,2712693,1627013,3207963,2123967,1170263,
    4693017,2273916,1670231,3796320,2127936,4769301,1037162,1372016,2921376,4196307,1017263,3962037,
    2216397,5109762,3390267,4901763,2691273,2972316,1326701,2269713,1270136,5610729,2739126,8231709,
    1276103,4179630,2397126,8703291,1021736,3632097,4063917,8097123,1762013,3206937,8923170,1312706,
    2612937,2917236,2137296,1260371,8310972,8709132,5761029,3369207,1201637,1623710,2397612,4637109,
    4309671,2217639,8072391,2169327,4706319,8937201,3039276,3320796,2126739,1063721,8329710,5029176,
    1306172,1023671,2192376,3936207,2639721,4317690,2723961,5927106,9126309,3237609,2671293,9961032,
    4073619,1017632,1671032,5026197,1201763,3362079,5179062,8931720,5062719,2763912,8237019,2761239,
    4390167,8293107,2396127,2123697],
   []⟩,
  ⟨7, [0,1,2,4,6,7,9],
   [7610972,7729610,7276109,7761092,9147902,7096172,4640279,7297610,3247691,9290147,7610729,9149027,
    3716924,7129760,4402967,9029147,7109276,3924716,7706129,7126097,9102749,3192476,3749216,9279014,
    3697142,5410796,7609712,5791406,3427916,7297061,7976120,3692174,7619270,5140967,3769421,5641790,
    7612097,5916470,7927106,7679102,7710962,9017942,7061927,5691047,5967140,7107629,7069172,7916072,
    5164790,3971246,9192704,2764102,7972610,7271096,9014297,7712609,2142760,3472196,7906127,7061729,
    2746012,7127609,3274691,2126470,5907416,7176290,3476921,3412697,2276410,3216947,4402796,5079641,
    7709261,3967214,4602479,9140297,5091476,5904176,4906724,5901647,3246917,3941267,9170924,3921764,
    3174962,3147269,3746291,4470962,5640971,9410927,3126947,4276940,4046927,7970126,4049276,4476920,
    2246107,9149720,3142679],
   [1670124,3692074,3746920,1267014,1016472,3709426,1102746,1701264,3749206,3674920,6620179,3942076,
    6796201,1702614,1640172,1027164,3427096,2296147,3920746,2614927,1617024,3694207,1201476,3209674,
    3206947,8419720,1270146,1471026,3920674,1017246,3967420,1014726,2946127,6207961,2617492,3670942,
    2961247,2149627,8942170,1147026,1021647,1670214,3906724,1012674,3096742,2412796,1210647,4046197,
    3479206,1726104,1470261,2279614,3207496,1046712,3694270,1401726,8041972,1124706,8920714,6296017,
    6197620,3647209,1247601,3749620,8214970,2976214,8940217,3264709,2961427,6017629,1420176,3974026,
    1417602,4610479,3906247,1127046,1620147,1210476,3069274,4071964,3604972,3047692,6021679,8407192,
    2927614,2426179,1064271,3260794,2291674,2461927,2792146,3620497,1701426,8701249,1160724,2146729,
    2721694,2796421,3046279],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group2_ok : group2.all check = true := by decide +kernel

private def group3 : List Row := [
  ⟨7, [0,1,3,4,6,7,9],
   [7630179,7960317,9493017,9479301,7796031,4473069,9047931,6901764,4306974,7603197,9390147,4703649,
    4730694,9304791,2063147,7317609,7179630,9034917,9903174,7031769,7763019,9317490,9904317,9491703,
    6476901,6790614,9790431,2476310,7963071,7617039,9317904,6147906,2306147,6179064,9039174,7601739,
    9194307,9479031,9714903,9037149,9374901,9493170,9017394,6906417,4497306,9190473,7309617,9094731,
    9731490,9901437,6670914,6096714,7960731,6901476,6476190,6967104,7176309,7317960,2071364,6047619,
    6079146,6904671,9903714,2361704,6960471,6917406,6940761,6096174,7730961,2763104,4307694,6971604,
    9147309,9490371,6176049,9074319,7709631,9194703,2631074,3916347,9317094,6907146,7309716,6917064,
    3314679,4430679,4904763,9479130,4937046,6946701,7761903,2613704,3174639,9073194,3617493,6496071,
    6704169,4370649,6769410,9709341,3176349,2130467,3194367,3479163,3317469],
   [1401736,1174036,1436701,1017436,1670341,1734016,1370146,1043671,1640173,1701643,1014763,1647013,
    1176403,1417603,2361479,1364017,1403176,8709143,8193740,1763401,8374091,8143709,8914073,2693147,
    5409617,8439170,1601473,1461703,8734109,8413970,8941370,1140736,1417036,8710493,8740931,8371409,
    1036741,8941037,1703164,8107394,2136794,8397140,1341760,1173064,8407319,2314967,8140973,8734910,
    1170436,2479613,1760143,1406371,1367014,1047316,8371094,8491073,8097341,1740316,8971304,1307416,
    2314796,2719364,1643701,1736104,8317409,1634017,2614937,2749316,3460397,5476901,8430917,3904763,
    2936471,5617940,1034716,5916407,5196047,5640197,9149360,8409713,5176904,1137046,8710349,5690741,
    1704361,9491603,3634907,5794061,2791634,2796314,3967304,2719463,5947160,6317960,8391074,8439701],
   [(0, 2589674310, 8652974310),
    (700000, 9568274310, 8965274310)]⟩,
  ⟨7, [0,2,3,4,6,7,9],
   [5694370,5736940,5407693,5940763,5369407,5439670,5394076,9230947,5470936,5643970,5690473,5437096,
    5364709,6620479,5047639,5904736,5673904,5936407,5074693,7760932,5709643,6207964,5647093,7296307,
    5493706,9479203,2426037,5970634,9249307,9307924,9079234,7793260,9473920,7639072,5936470,9492307,
    6692074,5364097,9324790,6062947,5409763,9207394,7630792,5690734,7927630,5670493,5709436,5069347,
    5076943,6902476,9204973,7739602,5764390,9423097,7367902,7279360,5376409,5036974,2432607,6627904,
    9032497,9947230,6649207,5967034,5693740,5349067,3647329,5069734,6274906,6209746,6072496,5930476,
    7962730,3379624,6029647,5407639,5079463,5904763,9390427,5703946,5976304,5649073,2320647,2762403,
    9723904,5409736,6479026,3649372,5706943,3623749,2723046,6092674,3964723,5067439,5906734,5496073,
    5047936,3246793],
   [1302746,1473026,1730246,1304672,1047326,1467302,1032674,1670324,1673042,1430276,1674302,1326704,
    1730426,1047632,1024736,2379642,1304276,8439702,1032467,2396427,4603479,4976034,8039472,1703462,
    1647032,2639427,1327046,5940726,2246397,8397240,1360274,5407692,1704326,8403972,8970243,1426730,
    8702439,4360479,4097634,4630749,2463792,5276940,1463072,1432706,2462397,8397024,1734062,2964237,
    8943702,2792643,2423796,2279463,1230476,1603427,1672304,2294367,1364702,8372409,2267439,1607342,
    5692047,4630794,8927403,8437092,5420976,1043267,5469027,1724306,1340672,2374962,2497623,8740293,
    2694273,4640739,5069742,1270643,2243796,8942703,4379604,1702436,9362049,2643279,4476930,2237946,
    2623497,1723046,4306974,8072439,1263074,2627943,2647923,6620379,4703649,2946273,2247369,2726394],
   []⟩,
  ⟨7, [1,2,3,4,6,7,9],
   [6721694,6697214,7317962,6649721,7279631,6672149,7976312,6216947,7263197,7629317,6492716,6467192,
    6792164,7631279,6214796,6921476,6216479,7197632,6169274,6471926,6976214,6749216,7931762,7317629,
    6264971,6927146,6716492,7296137,7613297,6647129,6497621,7793261,7132976,5461397,6219674,7761932,
    6267914,7329761,6271496,2314627,2673142,6726194,6124976,6412769,7793612,7319267,6697142,9314279,
    7927631,5746139,6297416,9213974,6427619,6741269,2261347,9493127,6674912,5916347,6719642,6214769,
    7391627,9142379,2273614,9321479,2134672,4267349,7123967,4297364,7961237,6269417,6941726,7732619,
    4674329,6962174,4642793,6714296,6496217,7179362,6671492,5974613,6972164,6721469,2632147,7619732,
    4246973,4634729,6417926,9713429,5361974,5973416,4327469,4974362,4249376,6429671],
   [1742316,1673241,3642397,1236714,4316479,3479263,3796423,4631749,1467321,3947623,1324671,1647231,
    3426397,3392647,1231674,1237146,1172364,3694273,3264793,1416723,1174236,1673214,3742693,4136974,
    6721936,3276943,3937426,6216397,1423176,3679423,3429763,3769243,4367149,4316947,3763942,4397614,
    1621473,1372416,3927643,1421736,3473926,4649317,3723964,6369712,4763194,1246371,1317426,4631479,
    3394672,6169723,4479316,4749631,6296713,6271369,3342796,3269437,6367291,9129634,4743619,1723416,
    3247963,1472136,4174963,1674321,1214736,1342671,1217643,1173426,1471623,3267493,6712369,1647123,
    6967132,3496732,6326719,1231467,4947316,1732461,3372964,4963471,1267134,6169273,4369174,3467392,
    8421739,1436721,4439176,4931647,1471362,9324196,1274613,6623971,1672431,3342769,1426731,3234697,
    3632974,5264917,5247916],
   []⟩,
  ⟨7, [0,1,2,5,6,7,9],
   [8269701,8197026,8670291,8026971,8702691,8196702,8701926,8927016,2271065,8192670,8067192,8019276,
    8670219,2106275,2710562,8902716,2567102,8270196,8719062,2106752,8671902,2612705,8029716,8916270,
    2765210,8291706,8702169,8726901,8271690,9790152,8062971,2627510,8012769,4529076,3251697,8027691,
    2015726,8170926,2056712,8629017,2120765,2671052,2102576,8690712,2610527,8702961,8176209,8710296,
    2752610,8097261,8267019,2526107,8901672,3219756,3197652,8972601,8062917,2160752,3762195,2706125,
    8270961,4950762,2276510,2067125,2075612,8960172,8169270,3516972,5750691,9017529,8206917,8691720,
    9279150,3671529,8690127,3971562,8270619,3569217,9572901,8021967,3172596,8072691,8796021,3517629,
    8679201,9517290,2512670,3726519,3759216,5579061,9175290,2167520,5619570,3152697,4952706,3269175],
   [2597126,2712965,2659712,2671295,2127596,7761209,2612759,7976120,7612097,1156027,7920761,3205796,
    3250976,2961275,2759126,2597612,7297160,2615972,3920567,3695207,2296715,1602517,3697250,7216079,
    2271659,3079256,3952076,1761502,2129657,7921607,2726591,7762091,3679205,2672915,2651729,1027615,
    1610275,2571269,1275601,3592706,2126579,3520697,1601752,3052769,2291675,7607921,2927165,3067925,
    8750219,3569720,3275069,3072596,3590276,3975206,7061792,1026517,1107652,2765912,2759261,7917620,
    4576901,8901572,1752601,3056972,7179620,2572691,3609752,3627095,3276950,3629507,1627501,4761905,
    3269057,8205971,1102657,2612795,2796152,2627519,2516279,3692075,1062751,8257019,4956071,2657291,
    2569217,4095176,3029675,2619275,3759602,3659270,4769150,3520679,4795160,1675021,3276590,3970652,
    2659217],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group3_ok : group3.all check = true := by decide +kernel

private def group4 : List Row := [
  ⟨7, [0,1,3,5,6,7,9],
   [8310769,8931076,8697310,8673109,8307196,8936710,8670931,8971306,8710693,8309716,8136970,8371069,
    8130697,8913670,9519037,2153706,8310976,9517903,8097136,2506713,8169730,6690517,9159073,3635917,
    8963107,8693170,8709631,2670513,8769310,2531760,8697103,9051379,3659317,8613097,6179506,8106739,
    8710369,8167390,9790351,8796130,4590376,8930716,6951760,8631709,2501367,2071536,4359670,9930157,
    8903671,8307169,3316597,9517039,9091735,2675301,2761530,6051796,9793501,2705136,2501673,6957610,
    8639170,3576319,8690731,8610973,9501793,4369705,6507691,9150937,2517630,6975160,9759031,6170956,
    3169357,3631597,2751306,8631790,8961037,8709613,6157960,9035179,2367051,9710395,3579631,2507316,
    2713056,9375109,6506179,6165907,6695071,6917650,3735619,4076935,8709163,3356719,9095317,3157369,
    4079365],
   [1601573,2715369,2697513,1610375,2513976,1576013,1637015,1761035,1560137,7630179,1013765,2739516,
    2951376,2675139,1703615,1017635,1376105,2157396,3306597,2971536,2156973,3359607,1715603,1365701,
    8957130,7317609,1056173,3763905,1103657,3579063,1160735,8310759,2139756,3607935,1037165,3630759,
    1635017,2769531,3593607,7197360,7360719,1176035,2913756,7607139,7173609,2571396,8973510,7763019,
    2513769,7071963,1630571,2369715,8531097,2953167,7096371,3756390,1716035,2691375,1657103,7609371,
    3605793,3760395,3079563,1105637,1615703,8957310,3637950,3360795,2951673,1765013,2139675,7713609,
    5065197,3035679,1710365,2537916,2915736,1370156,3096375,9539160,3953760,1076351,2976153,7961703,
    2963751,3765390,1173605,8935017,5179056,8579103,5056719,7716930,2573916,2567139,3590637,2197356,
    3097563,8531907,2175369],
   []⟩,
  ⟨7, [0,2,3,5,6,7,9],
   [8730296,8302976,8697302,8973026,8032769,8302697,8703269,8296730,8327096,8930267,8769302,8693027,
    8670932,5705396,8267309,6520796,8309726,5397056,8073296,8326970,8230679,5650739,8027936,8709632,
    5567039,8972306,8967230,5590376,9390752,5037695,5670593,9205793,5056973,5935670,9527903,8630729,
    9529037,5356709,6520967,6692507,9209357,6950627,9052793,5905736,8269703,9375290,5036579,2520376,
    8603297,9352907,8723096,8029637,2075236,8927306,5359076,5396705,6506279,8629703,9392057,5763905,
    2503762,5960573,5053769,8730629,5076359,6675209,8069732,6750962,5057936,2350726,5537609,9352079,
    2750236,8937026,5930576,6096527,6295067,6265907,8032697,9957302,5935706,6506297,6570269,8206379,
    5673509,2375602,6590627,5709653,8903726,2052367,3659273,5079365,3629375],
   [1602735,1360275,1576302,1756032,1603257,1627035,1035762,1760352,1307562,1603572,1376025,1327605,
    1762305,4307965,1056327,4596307,1735602,1026375,1570632,1630752,4765930,1263057,4630957,4365907,
    2569723,2726953,8502973,1563270,1573062,2257693,1230765,1630527,8750329,4739605,2256739,1763502,
    1637502,2967253,1023765,4659307,4693075,2273596,8309725,2675923,1673205,1703625,5720596,1260573,
    4579630,1326057,1620375,1057632,1302675,2569273,5967205,8523970,4573609,1263705,8975032,4690357,
    4970635,8059723,4903567,1750362,8937025,9069523,2379526,2697235,2572396,1627350,1265307,2362579,
    1635720,9539260,1736205,4635097,2673952,2925736,4796305,1560237,5592706,2267359,1752630,2275693,
    2693275,1027563,2527369,4760359,2965273,4679530,8097523,2763925,2273965,4039675,5956702,2273695],
   []⟩,
  ⟨7, [1,2,3,5,6,7,9],
   [8693271,8719326,8671932,8926731,8367192,8932716,8931672,5615739,5761593,8329176,5613975,8716392,
    8172936,8372691,8297316,8693127,2312675,8673192,8719263,8326719,5756139,8763912,8196732,8731926,
    5957613,8269317,2573126,8293671,2351267,9127539,2675312,8137296,5195763,8369271,9152973,5376159,
    8276913,8926371,8312697,8167932,5651739,5165379,9395271,8791632,5639571,8316972,5153769,9351279,
    2513726,5719653,9972153,6769125,8136792,6697152,9712539,2271356,2152736,6651297,6691725,6917256,
    8391726,6512976,6126957,5671593,6567129,2315267,6265197,5591367,8619327,2317526,4795236,5957136,
    8732916,6521769,2756312,5579163,8271963,5571639,5761395,4237956,9725193,9971523,8132967,2136725,
    9153297,6697125,9951372,9531279,2612735,4235679,4679352,8193276,4927563,6269517,9739152,8137926,
    6172569],
   [1637215,1562371,1721635,1623715,1375621,1762315,1216375,1157623,1723561,3256937,1361725,1632157,
    1176235,4695317,1263175,1716253,3523697,1571623,3269537,1237561,3695237,1635721,1356271,1263751,
    7762193,7219376,8537192,1756123,3265397,1615237,1327615,1576321,3972653,3397256,8931275,1621753,
    4793516,1236715,3253769,8391572,7623917,8315792,7937621,8593172,3326597,1617523,4915367,1367215,
    1375261,3625793,3652397,7321976,3672539,8325719,1271635,8972531,1752163,8913572,7193762,8579312,
    4315697,7673921,7376129,8319275,8279153,3237569,1157263,3625937,3679523,3539267,1576213,1561237,
    9296513,3562793,1625371,8193275,8259317,8751329,1756231,5197562,8153972,3352967,4569173,1317562,
    1715623,5971625,3365729,7176329,8231759,4916375,7139276,3527639,7213796,3526397,7162793,8125739,
    5957216,5162579,3362579,3935672],
   []⟩,
  ⟨7, [0,1,4,5,6,7,9],
   [7761059,7610597,7976105,7601579,7109765,7610975,8697140,8147096,8407169,7960157,2147650,2514760,
    7597610,8169704,8671409,8094716,8170946,7796015,2476150,7157609,8416970,8946710,7015796,2106547,
    7596107,8917064,8140769,7759610,8069471,2607514,2761450,7056179,8709641,7510967,8194670,8704916,
    7765109,8649170,8491706,8901476,7610759,7971065,2715064,3964571,8970416,7059617,2150764,8701964,
    2176054,7107596,2645710,3619475,8674910,2765104,7579160,8706194,3591674,2156047,9509417,7975601,
    7605179,8109746,2751046,7961057,8974106,7106579,8910746,8147906,4790546,9941570,7067159,2615047,
    8470196,7957061,3175964,7061975,7159760,2560741,8791046,7617059,7196570,3147596,3561479,7169705,
    3175946,3457196,3197465,3416759],
   [2561497,2579614,2614975,2796514,2596147,2765149,2957614,7610479,2961475,2147965,2615794,7976104,
    1465017,2149657,2156479,1764501,2614597,3740965,1501647,2795164,7104796,3469705,7641097,1750146,
    1154067,2954761,2761459,2617549,2714956,3467059,3597406,3670495,3746590,2915647,7476019,3594670,
    7497610,1015467,2164795,7746109,2475961,3765940,2649715,2576491,3405976,8540971,3596074,3769045,
    2614759,3570469,2967154,3956704,1701465,2517964,3467095,7610794,3046759,8709541,2497615,1601754,
    2654917,3470956,1150476,2916574,7410967,6650197,7760149,2749651,2476159,2651794,8054719,3907465,
    1614057,7490761,2165974,2465791,3064579,2715964,3567940,7691074,3597046,8519470,7076149,3065947,
    2496175,3495706,3095674,9419065,3604795,3057649,2146597,6709651,2491567,8914075,1051764,2145796],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group4_ok : group4.all check = true := by decide +kernel

private def group5 : List Row := [
  ⟨7, [0,2,4,5,6,7,9],
   [8720469,8972046,8697204,8469702,8702496,7920765,9529407,8204796,8674029,7906572,8402769,8742069,
    8470269,8496720,5594076,7927560,7659207,3672594,9407952,8967024,7725960,2726405,9490752,8026749,
    5706945,9942750,8946702,9094527,9259074,9752940,8704269,7962570,9405792,8097246,3254976,7759260,
    3947256,9425079,8246709,5740956,9754092,2724605,8049726,8467209,2642075,8402697,8970426,3527496,
    9450927,7762095,7275906,7625709,9542709,9279450,8240679,9092745,9507492,8047296,5569740,3257694,
    5940576,9795420,2624507,9249570,5094756,7592607,9904725,8209746,5709465,7570629,9057249,7602795,
    3925674,5074596,5596704,7079265,8427096,7690275,5705694,8697024,8479602,3276954,9274950,5407569,
    3495726,5950764,9097542,3592746,9205749,5956407,3564279,7705296,5954706,8970264,7620957,3259674,
    3245796],
   [1647502,1560274,1602754,6502796,1475602,1756024,1027654,1465027,1504672,1750462,1275064,1045276,
    4564079,6650297,1506247,1675042,4796405,6025769,1046752,2642579,2764259,1604527,4640759,2597642,
    6296507,4657904,4607945,4076459,6950276,2245796,1702564,2642795,6502679,1027546,4407659,1467052,
    2427965,4497605,8470259,2947265,2596427,1456702,4460795,6769502,2592647,4790465,6796250,2426957,
    1074652,1254067,2964725,6507962,4065974,1625047,4694057,1502467,2659247,6250697,1750624,2427596,
    8972054,4496075,1276504,2294756,6257609,2657429,4097645,4560497,4570964,4567409,4945760,8597402,
    1725460,1670254,2624579,2659472,1467502,4964570,1460752,1042576,6650279,8945702,2742659,7729460,
    6796502,7079246,1654702,2942567,7067249,2479562,7746290,7946072,4965470,2496275,7294760,9652409,
    2456972,4456079,2259764,4945607,2267495],
   []⟩,
  ⟨7, [1,2,4,5,6,7,9],
   [7621597,8921764,8492167,8749216,8472691,7612759,8914726,8647291,8916472,7596127,7761259,8267491,
    8671942,8679421,8729146,7976215,8942176,8764921,7297615,8672194,2614572,8291674,8694217,9514279,
    8276941,8649172,8921647,7612597,5594761,9975412,8426791,7162975,8246917,7961275,9429517,9159742,
    8926714,7276915,9417952,9147592,7729615,8917246,8192476,9541297,9754129,7726195,9124975,5796415,
    8467921,9297541,8674291,7159267,5416597,9249715,7276159,8421796,4245697,2146275,7961572,8294761,
    2657142,8297146,8241967,8416729,7957261,9592714,2724615,7615792,9945127,9451792,8791462,4762945,
    8796241,7759621,8691724,9254791,7917625,9214759,7156297,4264975,8167924,4692457,7165927,5476591,
    8271694,2651742,9174952,5647915,7597621,9527194,8479216,4564279,7127695,9297415,4792645,4756294],
   [1524761,1547621,3697425,3724596,1762451,3672459,1752164,4651497,1476521,1761524,1625174,3725946,
    1216547,4516479,4795164,1647251,1165247,1621754,4679514,4516794,3269745,1715624,3472596,3759426,
    3594276,7976124,4547961,4465197,1471652,6751269,1456217,3245697,6516972,1745261,4765149,3692745,
    3945726,3974256,1624517,4149576,3429756,8942157,8947215,8915472,3597246,1172654,1256174,6512769,
    4549167,3756924,4476915,4946517,1265471,6517296,6275169,3246759,1527164,6952671,3742569,4154697,
    6271956,4794651,1452761,6651729,4167954,6169572,1546271,1512746,4561479,3576249,1215764,3924765,
    4691547,1517624,4416597,1261754,8295741,9249561,3269475,6126759,4517649,4465179,6597126,9159426,
    3492567,6657912,4675914,6751692,3572946,4619547,3467592,3597624,6971652,6529176,4614975,8725149,
    3762459,6592671],
   []⟩,
  ⟨7, [0,3,4,5,6,7,9],
   [7796035,8473069,7960357,7759603,8367049,8497306,8730496,8703649,8304976,8396704,7603957,6549067,
    8046739,8469730,6690547,8973406,8349670,8674309,6950764,6769054,7630795,8036974,8470963,6607954,
    8964703,6795460,8370469,8630749,8670394,6547906,8947036,8034697,8309746,8706439,7960735,6065497,
    8493670,8039476,7956037,6564790,2547360,6504967,2450736,6095647,2506473,8049763,6506794,6796504,
    2435607,6079465,8037649,7560379,8640739,8067439,2504763,3479635,2637504,2046753,6476950,6954607,
    8064973,6490675,6906457,9754930,8064379,7367905,2436570,8496073,6590467,9735940,8437069,6490756,
    7039765,8369407,8043769,9340795,6769540,7903576,3637945,7659037,3569374,6457960,6569047,3359476,
    3697354,8493706,7976305,7057963,8634709,3364759,3376495,6095764,3936754,3346795],
   [1403657,1764035,2479653,5579406,2654793,1640357,2965437,2647539,2537946,2796543,5405796,1043576,
    7496037,7603794,2547396,2765493,5740956,2946753,7960374,1504367,1574036,2536974,5694075,8354970,
    2453967,2695473,5675409,1037546,5409567,6507936,2479536,7760349,7603479,6679053,2549763,1430576,
    5457906,2753946,1504736,1406537,5574690,7394760,2543679,2453796,8034759,2369754,8703549,5450697,
    1436057,2754693,5095746,1750436,2645379,1463750,1576403,1360457,2794536,2954736,5490576,1634507,
    5074569,5904756,5967540,2637954,8495307,1675043,5460957,2376954,5794056,1056374,8597430,5064975,
    8039547,7473609,9605943,2457639,2793654,6069537,7063794,2693547,1053764,6036579,6579360,8490735,
    1567034,5509746,6036795,2465379,5496705,8705493,8095743,2493756,2965374,9540936,5906547,2946573,
    2564397,6790563,2674953,6379605,2396457,2679534,8490537],
   []⟩,
  ⟨7, [1,3,4,5,6,7,9],
   [6691754,6549176,6746951,6517694,6695174,6769514,7631597,6574916,7763159,6671495,6719546,7613579,
    7317659,7596317,7597631,6954671,6951746,6714965,6695471,7976135,6567149,6471956,6745196,6156974,
    6917456,7615397,7561379,7961537,6975146,9319547,6169754,6654917,9175934,6749165,6569471,6657194,
    7153796,7615739,7935617,8396714,2513647,6697514,7316597,7631759,6945716,6751694,7756319,7796513,
    9435197,7736159,6496751,9149357,7136975,6451976,9517439,7576931,9593174,6716954,4674935,7569731,
    7953761,7135796,9531497,8679134,8391467,8713946,8649173,9351794,8947136,4564973,9395147,7315976,
    7917653,4756934,6591476,7519763,6694517,6497561,7951673,7173659,7931765,4763594,6197465,6965174,
    6176459,9957314,4354796,2134756,4349675,7639157,4573694,7973156,4943576,6591746,9945731,9317459,
    4473659],
   [3674395,3739645,3596473,3643975,5614957,3964573,6739516,3745963,3436759,6695173,6953671,7361497,
    3379465,3597643,3645793,5976145,5645917,3936475,6715396,6693517,6517936,3564397,3659743,5479615,
    3576439,3463957,3394675,6369571,3437965,6791536,7613479,3963745,6937156,3794365,7617349,3459763,
    6395716,6173956,5746195,1734165,3643759,3796453,3465973,3975643,6736915,3765439,6915736,7634719,
    3376459,7197463,8791345,7763491,5146957,3657943,3764359,7761934,3643597,3639574,1657431,3594763,
    1675413,5174659,1415367,6367915,1435716,9351946,3637495,5941675,6156937,9146539,1651743,7413769,
    5764159,5764915,6715936,6597316,1364517,7143796,5467159,7461397,9154369,3943765,7163974,5179645,
    9964531,1176354,1367541,1573416,5417956,5465791,3536479,3974635,3439756,7379164,6371596,5654719,
    7461793,1136574,6179563,6736195,3435769,3357469,3357694],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group5_ok : group5.all check = true := by decide +kernel

private def group6 : List Row := [
  ⟨7, [2,3,4,5,6,7,9],
   [5596743,5643975,5437596,5759643,5674395,6526947,5967435,5439675,6479526,6752496,5643759,6795246,
    5475963,6475269,6746952,6952746,6524697,5467359,6269547,5946573,6694527,5594673,6276954,5735946,
    6527469,6945276,7629357,6469752,6452967,5564739,5569473,5947365,6526794,6254796,6796524,6952674,
    7392765,5476395,6694752,5974356,7627593,5367594,5974563,8374296,7356927,6975426,5764359,7765932,
    5697435,6695274,7925637,6679542,5743596,6967254,5469735,6429576,6947526,9354279,5793645,6752649,
    7763592,7692357,6649527,7296573,5759463,5745936,5397456,7659327,8496372,5645973,9529437,5379645,
    5547693,5965734,6795462,8923647,7635972,6267594,7563792,7697532,5569437,5549673,5657349,5375946,
    6427569,6529674,5476935,6954672,5359764,5579634],
   [4563497,4579634,4634975,5697425,5427596,4756349,4357964,5674259,4763594,5742695,4976354,5596742,
    5459726,5425967,4935764,5574296,4497635,4649735,4597364,4357649,4635947,5972456,4953647,4365794,
    4536479,5642759,5957426,6529376,5594672,4496357,4675934,6736952,6695327,5946725,5567429,4573649,
    6953267,4956734,5597246,5759642,4749365,5974265,6532697,6397526,5729456,4736495,4349675,4496573,
    7479362,5672945,4374965,5426795,4794635,6279653,1432657,5475926,6735296,4739564,4756394,4365974,
    5762459,8523947,6297536,1543276,5964572,4564793,4594736,8427935,7637429,4693475,4967543,1436275,
    5269745,6736529,7796432,4349657,4973564,8439725,4495673,7792436,4735946,5425697,8237459,4946357,
    4349567,5245796,4635749,5942765,6739526,5726945,4637495,8724359,1657234,4346597,1432675,4356947,
    4495736,4456973],
   []⟩,
  ⟨7, [0,1,2,3,7,8,9],
   [5870139,5987013,5701389,5138709,5019873,5087139,6129870,5398701,6871290,6712980,5807319,4897023,
    6287091,4239708,4023978,5708139,6098712,4970238,4702398,6297180,6978120,5739810,3812397,5013987,
    6281970,6728190,3123879,5780193,5803971,3287913,5371098,5308719,5981703,6271809,6708912,5718309,
    5031879,3238197,5981370,5098173,5309781,3192387,3291837,5871930,5301897,3879123,4398720,6089127,
    3378129,6129708,6027891,3123987,5893017,6197802,3791283,5081937,6180729,6190872,6280917,3931278,
    6871902,5938071,6807129,5108793,4238790,6279180,5137809,6297081,4097238,3378921,5079318,3829713,
    5309187,3317982,4230978,5713089,4879023,3237819,4820379,3182793,3928137,4890273,6018297,3931728,
    6172980,6078192,6291870,3871239,6201987,3238917,3927813,5308179,3192378],
   [4108973,3798023,4397108,3023987,4971038,4107389,3239807,3802397,4310789,3980237,4738910,4109738,
    3789203,4891073,3382079,4873910,3298037,4973108,4710398,3079823,3023798,3287903,3238079,3203897,
    4839710,2291783,4731089,5208719,2139287,3830279,4987103,3039872,3078329,5271809,3829073,5812709,
    4918307,2912378,3982307,4710839,3379280,4371908,3392087,3032879,3790382,5718029,2719283,3237980,
    4018793,5087129,4739108,2817923,4789310,3782039,3389027,4710983,4971830,4173089,2872913,5720891,
    4810937,2293871,1328017,2189372,3702389,3397802,3798230,2932817,3879032,1731082,3293708,4907831,
    4931087,9910823,4189703,1017283,1128703,2387192,5291870,3309278,5920187,3029783,4918370,3803297,
    3370829,9928013,5087192,3278093,2139278,2129837],
   []⟩,
  ⟨7, [0,1,2,4,7,8,9],
   [5741908,5470918,5914708,5709148,5419087,5847091,5091478,5174890,4804279,4428079,5148970,5910874,
    5489710,5784091,5917840,5718904,4098427,4247809,5479108,5891407,5418790,5087914,5790841,5140987,
    5197084,5708491,5408917,4280479,4079842,4492807,5879140,4928047,5971048,5497180,5148709,5918470,
    5084971,5049187,4247980,4984207,4809247,5841790,7789102,5109748,7729810,4980724,5791048,4402798,
    5401978,5189074,7278109,5897104,5907418,4820497,7798210,5179408,5984710,7129807,7809271,5497801,
    3894271,3427918,4049872,7712980,5198740,4208479,3892471,5874190,5417098,5194870,4248097,4974820,
    5089147,1027914,5847901,3891742,5718940,4072894,4928407,7109872,5190487,4784029,3871294,2471208,
    7109287,2128047,3429781,5940781,3294718,3927814,3491728,1049721,3148297],
   [4481079,4498107,4107984,4810479,4981047,4479810,4107849,4804197,3970248,3897024,4417809,4148079,
    4798410,3704928,3702489,3289704,4841097,4014987,4149807,4780419,4810794,1801274,3270498,4079841,
    4741980,4980174,3297048,4014879,3028974,4081497,1728014,4801947,4419780,3029748,3487029,4784109,
    3748902,3089724,6201789,1280147,1472801,4791804,4980741,4984710,3027489,2789214,4804971,3724908,
    4078419,4108497,4840179,3204897,2912784,1128074,6198702,3208749,2291784,3894207,3907482,3489072,
    3920478,3047298,4487109,3907248,2978421,3498720,4981407,1081274,6012789,3704982,4098174,1217804,
    3742809,2791428,2914827,1470281,3708492,9089421,4971804,2481927,6798021,4018794,6019782,2489127,
    4417908,2871492,2129487,2279184,1724810,2124789],
   []⟩,
  ⟨7, [0,1,3,4,7,8,9],
   [7873019,7017389,7301879,7398701,6470198,7387019,7730189,6847091,1940173,6709148,7701983,4709834,
    7870139,7038719,7019873,6890471,6784901,4834709,6974018,7801739,4847309,4987034,1794013,7703819,
    6718940,6071498,1407193,6409718,6478901,1917403,6197408,7013879,4837049,7701398,6719084,1179043,
    7897301,6149708,7198730,4304987,7170389,6790148,6017948,7037198,7031987,6897140,4984703,1439017,
    2014738,6189740,7318709,1401379,7170893,6847901,7197038,2738014,6940718,2017348,1473910,1739410,
    4498370,4743089,6789041,7137908,7380179,1431709,7318079,2078314,6719408,4843970,4470839,7891703,
    6970184,6047189,6840197,2178034,1140793,3489137,1174390,2830147,4390487,1147039,1937401,4087439,
    6489017,4347098,7319807,6078941,3179843,4789304,7038197,7183709,7701389,4047983,3914783,3143798,
    3197384,4307948,3438197,4470983,7831907,4387940,7837910,3418397],
   [2879134,1840173,2187934,1401783,2348917,1387401,2134987,2179348,2319847,2493187,1874013,2791384,
    1418703,2794831,2138794,1403871,2931487,3897304,1438170,1178403,1084173,5148097,2913478,2381794,
    1738041,1173840,1741803,6301978,5781409,2491378,2487913,6789031,5409817,1817340,3730894,1140387,
    2198374,2873194,2849317,1780341,5798104,1384017,5809741,1740138,3894037,2813497,2714938,5419780,
    5917480,2913874,1473801,5719804,1017843,6097318,1170438,2978314,2387194,6319078,5879401,3049738,
    3043897,1108473,1401837,5194087,2137894,2317984,2498137,2749183,2789413,1134780,3347089,2389147,
    3734809,1041378,3849730,3397048,2981734,2934178,5907841,5401897,2173984,6130789,2379814,6183079,
    5097841,3703489,2743819,3748903,5849107,6137809,2379418],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group6_ok : group6.all check = true := by decide +kernel

private def group7 : List Row := [
  ⟨7, [0,2,3,4,7,8,9],
   [7907328,7732908,7890732,7389072,7372890,7729038,7093728,7290378,7903872,7087293,7378902,6249807,
    7870293,6098247,7079238,2240387,7928703,6248079,7072389,6280794,7703289,7892370,7297038,2078423,
    7032897,7902738,7037928,7289307,7837290,7973028,7703928,7923087,6429780,7790238,6827490,6427809,
    7307892,6908274,2740238,7270938,6802479,7073892,2238740,7379028,2738402,3879234,7287390,1732490,
    5498730,5708394,7897032,7320789,7890723,6274980,7289730,6482790,7028793,7892307,6840729,6790482,
    7730892,6902847,7930278,6048297,2780243,3497823,7987203,2382407,6728904,6978240,2207843,7279083,
    2784203,2402783,6470829,6829047,1473092,7927083,6097842,3742398,7782309,3274839,3723984,6294708,
    3372849,6980247,7879230,3973284,2287340,3327984,3942738,2847032,3283947,3239847],
   [2879423,2942387,1803472,2423987,1348072,2927843,2842793,2794283,1734802,1480732,1728034,2279483,
    2428793,1847302,1732840,1473082,1083274,2243879,2783924,1307824,1830724,6832097,2792438,2439278,
    1730482,1274830,2398427,1834270,2827943,1807234,2982473,2483792,2874239,6320798,2289437,1327084,
    2294378,2782394,1248307,1472380,1703248,2938742,1748230,1408372,1082734,2478923,6230987,6098237,
    6283097,2274839,1037482,1830247,2347928,2287943,1082347,6079382,2427839,6208397,2823479,4930748,
    5894720,1078432,1302784,6397820,1372804,1430782,2478392,5274089,2943872,1823704,2749238,4804739,
    1284730,1437028,2947238,5742980,2794382,2924837,5807429,1842307,4083497,4307849,1278304,2793824,
    2432789,6089732,1348270,2482379,2742938,4384709,4438079,4807493,4380749,4074983],
   []⟩,
  ⟨7, [1,2,3,4,7,8,9],
   [7381297,7298137,7379812,7812973,7129783,7281379,7812397,7978132,7297813,7138279,6284971,7981273,
    6429871,7239817,7813927,2312847,6871429,7798123,7781239,7173982,6718492,7328179,7812739,7128397,
    7281937,1749231,6849721,6481972,7739281,6724819,6897214,2143287,6972481,7237981,7738129,6829714,
    7182793,7973812,7123798,6248719,6487129,7398172,7981327,7813279,7819732,6271894,1327491,6714289,
    1479321,2132487,4327849,6187249,7813792,2134872,7198273,7732891,6472198,7973281,6984271,6724981,
    2314287,2183742,7187329,7139827,7378192,7392817,6981247,6897142,1234197,1923174,2342817,6748219,
    7139872,7317982,1249731,1392174,6289741,7917382,1342971,7387912,2324178,6472819,1179342,1497321,
    6741892,4432978,2827134,4743829,5438719,2184723,2873214,4973842,4824973,4342798,4372489],
   [3742398,3897423,1821734,1237481,1482173,1748321,3427389,1374821,3974238,1723481,1217384,3274389,
    1472381,3423897,3248973,1184723,1718234,1483217,1218347,1243871,3284739,1834721,3894273,1748213,
    4713849,1832174,1321847,3723984,1172483,1148237,1823741,3789423,4817349,1347218,1387421,3247398,
    1741823,3473982,1382147,3389724,3874239,1178324,3924738,3738942,4731894,4371498,3897234,1842371,
    3389247,1218473,4138749,1734821,6982713,1271834,3842739,3423978,3972438,1473821,3843972,6389712,
    6872193,4847139,1824173,4971384,9134982,1841237,3439827,3234798,4179348,4814973,1732481,9142983,
    6387129,6932187,6897312,4149738,3782943,5248917,1418723,1487321,3984273,6812397,3724398,1784312,
    1384127,1417328,3472398,1482137,4187394,1327184,3347892,3973842,4178943,3724893,3249738],
   []⟩,
  ⟨7, [0,1,2,5,7,8,9],
   [5570198,5750189,5957018,5501978,5075891,5897501,5019758,4528790,5795018,5598701,5058971,4809257,
    4257908,5701589,5890175,5501897,5018795,4579082,4095287,5057198,4587920,5015879,5189750,4872950,
    4092578,5579018,5197058,5970518,4908527,4792085,5875019,4920875,5019587,5758019,5870159,4957802,
    5587901,5719850,5705198,4925780,5895071,4095827,8187209,5870591,3798125,4078952,4278095,4958207,
    5791508,4209578,3725819,5718905,4790825,4950278,5089157,5189705,5590781,3781529,5198570,4892057,
    4875902,8081972,4290587,4895720,5075189,4270958,4208957,3798512,8207819,4590728,8720981,2218075,
    8209781,3125879,5015978,8029871,8082791,3287519,3872159,5950187,3215978,4027958,3297185,5190875,
    4295807,5578910,5781590,5789501,4289750,5579801,8817920,3178529,5098175,1025197,3278591],
   [4578910,4910857,4591087,4157890,4109578,4879150,4791508,4815790,4859107,4910785,4087915,4781590,
    4095187,4107958,3280759,4185907,4915078,4079158,2271598,3759802,2289715,4195780,4510798,3807529,
    2897125,4957810,2128975,4578091,2719285,3297805,4809175,3085279,2598721,4789051,4091785,3820579,
    4150978,4178590,4781095,4590781,1158027,4517908,4189507,2219875,4908571,2871259,4597180,3207859,
    2598172,3280597,4791058,4905817,3975082,4751089,1182075,4879015,4510879,2192875,2159728,4798150,
    4089571,4579810,3085792,3928057,1780512,3805927,4078159,1812750,1578102,9108592,2512978,3097582,
    2159872,9901825,2285971,2185972,4085719,3025879,4715980,7271980,3205789,4089175,9815209,9159280,
    1087125,2759128,2792185,4519087,7718209,2285719],
   []⟩,
  ⟨7, [0,1,3,5,7,8,9],
   [6910578,6791058,6579108,6857910,6105978,4389570,6910857,4708953,3315987,6971085,6785910,3831597,
    4875390,6517908,3783159,6859107,6179058,6705198,6890517,4097538,6710985,6908571,3981357,3159837,
    6851790,3798315,6891705,6510798,6985710,6059178,6718590,3813759,6179850,3719835,6789051,6591078,
    3978135,3137985,6917850,3831579,3758139,3583719,3371985,6197085,2708513,6105789,4358970,3137598,
    3759813,6917058,6790518,8971830,4587309,4309758,6051897,4895037,2735018,4753890,3351978,3735891,
    4307598,6508179,6178905,3158379,6508791,6710859,6907518,2305718,4589703,6189075,3857931,4359087,
    4370958,6857091,3985731,6185097,4730985,4750389,6107895,6590718,3178539,3958371,6719085,3791583,
    6098571,6987105,1105397,6019587,3813795,2750381,3517983,1079153,2351780,3179835,3319857,4537908,
    8983071,3739158,8718093,8073819,2083715,3135879],
   [3803579,3035987,3798035,3078359,3359807,3830597,3305879,5501987,3783059,5879501,3580379,2751398,
    3057839,3830759,1780135,2897531,1581073,3538079,5807951,1378105,3379580,3790583,2753891,7370189,
    2738951,1785013,1801357,3307985,1307815,5795081,3380795,2153978,7837019,2517893,3308759,3980375,
    3837905,3037598,1105837,1573810,3085397,3957803,2935178,3578039,2971538,1013785,2375198,5805719,
    2519378,3893057,1510837,1783105,3380957,3809537,5018975,3879305,7730819,3098357,9190385,7187039,
    3803795,3807359,1051387,3053879,3398075,3985703,3970835,3035789,7718903,3780539,9351809,2531897,
    5017589,3537980,7708139,1738015,1178305,2159387,2175389,2573918,3583097,7831970,2715398,1780351,
    2317958,5019785,5180759,2371859,2739185,2918357,3793850,9850193,7980317,1178530],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group7_ok : group7.all check = true := by decide +kernel

private def group8 : List Row := [
  ⟨7, [0,2,3,5,7,8,9],
   [8730298,8302789,8897302,6250987,6925780,6829057,6790582,8302978,6278095,6057829,6798250,8873029,
    6582907,6805792,6287509,8987032,6079582,8032879,6928507,8789302,6780925,6509872,3852379,6759082,
    8027389,3523987,6095782,6982057,6907582,3253879,6079825,6570982,3985237,1279305,6508297,6809752,
    6782950,6527890,6907825,6057982,1357902,6298570,1307295,5370589,6850792,3835729,8802937,6705829,
    2570238,6890257,1293057,3379852,5357089,6805927,6280597,6295078,5075389,8702983,1023795,6987520,
    3278953,6792580,6529078,8983702,1903572,5508739,2038725,8938027,6728059,1295307,1590327,5570398,
    3537892,6057928,5798503,8780329,3795238,6928075,1307952,2572380,6750829,6270598,6520879,6259870,
    8398207,3385792,6587902,5390785,3398725,3523978,5973850,6097528,3237589,3957823,5789035,1907325,
    3538279,3237985],
   [1302857,1028357,1582307,1358027,2895723,2728953,4789035,2723895,1308275,1230785,1073285,1278035,
    1827305,2572938,1780325,1580732,2892573,2935728,4378905,1735802,2927538,2897253,2752893,1703582,
    1583072,2389725,1578302,4093578,7209387,4759308,1302785,1853207,4590387,1802375,4897035,2725938,
    2257398,2952378,2739528,1057832,4357908,2259738,4593870,1782035,1273805,4530978,4853790,4598703,
    2295738,1385207,2398572,1375802,1532780,4309875,4703859,1825730,7789203,4893507,7203789,4530789,
    4039785,4879053,4035897,2572893,4870395,1530278,2375298,2287593,4057398,4305978,2528739,2573928,
    5072589,5587209,7028937,1382750,2728395,5792508,1380752,4735890,5587029,4850739,4758903,7972380,
    5902587,2972853,2738259,2782395,9580923,5089527,7879203,2752839,1750382,2579238,1705328],
   []⟩,
  ⟨7, [1,2,3,5,7,8,9],
   [8319278,8879132,8327918,8791328,8318792,8931287,8278931,8312987,5731859,8892731,5359871,1321957,
    8193278,1592317,1235791,8138927,8873291,6597182,5713598,8728913,8389127,6859712,8287391,5371589,
    8391872,1579231,5875319,8312879,6715829,5387159,8789312,8273189,2357128,8279318,6712958,1923157,
    5938571,6985172,8731892,8927318,1359721,2573182,1197235,1231597,8372918,5315789,5587319,5198735,
    2315728,6912785,8137892,1739215,5371895,5859731,5139875,6785912,1375921,8318729,6798152,6581792,
    2735128,2382751,5597831,5719538,2873512,5871359,8973128,5593718,8327198,8187932,5187359,2731582,
    5793158,8172389,6891725,1213795,1275193,8328971,6127598,8231798,2315827,1523179,6198572,2731852,
    8278913,5358719,6178529,5378951,4359278,8239178,5975183,4253897,8837921,8932718,1513792,4328759,
    5713985,1359172,4572938,4237859],
   [1231857,1582317,1321785,1257831,1783215,1318257,1178325,3278539,3385279,1325817,1382571,1812357,
    3852739,1835721,1578231,1758321,3285397,3739825,1237581,7372819,4513978,4791538,3285739,3538297,
    7218793,3782593,3527839,1783521,1218537,4937518,1371825,3853927,3798523,3539782,4379158,1185723,
    1728135,3579832,1825371,4753918,5215789,7197823,1817235,4351798,1235871,3397285,3392857,1183275,
    4893751,9981325,4975318,4917538,5172598,1572381,4539178,1132587,9152983,3258937,1723581,3725839,
    4153789,3837592,3857329,9128935,7817239,7981372,9381529,1528173,7821937,7873219,4537189,3237958,
    4579138,4917358,4789513,1178253,1852731,5852179,3573928,7283197,7189273,4819753,9123859,3278593,
    4187359,1837125,3379582,3382597,7127938,9892315,4935187,3359827,3853972,3598327],
   []⟩,
  ⟨7, [0,1,4,5,7,8,9],
   [7105789,8471980,8498170,8087194,7810579,8719804,8170894,7109875,8094871,8480719,7758109,8189470,
    8718094,4457980,2570148,8947180,4709845,2104578,8471098,4809457,4784590,8809471,7508719,8984701,
    4957840,7871059,7715809,2517048,2701548,2015748,8194708,7875109,8714980,7879510,3587419,7958710,
    4459807,8018749,7710895,2458701,7580179,4498075,4745089,7051789,2457018,7981057,3981745,4084975,
    1574091,8781094,8471809,2071458,7108957,8948107,1945017,8780941,7187509,2851704,8490817,4945780,
    8847091,8871490,1107954,1975104,8047198,4087459,8891470,4805497,2518704,8018974,4097845,7701589,
    8071984,1194057,2810574,8019487,7178950,8897410,3147958,3874159,7051897,4470589,8419870,3749815,
    7780951,2845710,4579804,2504781,3718945,2870451,1154907,7180795,1547910,3154879,3791458,2140587,
    7058179,8017849,3418795,3145897,7857910],
   [3870459,3598704,3587049,3704598,1845017,1801547,2894715,1480157,1457801,2571948,3049875,3740589,
    2491578,3987405,3804759,2145798,2754918,3470598,3758049,2719458,1784501,2589174,1804157,2178954,
    1180547,2594871,3759804,1415078,1874051,1175480,2789415,3048759,2891754,1154807,1840175,2517489,
    2175894,1058417,7871409,3974085,3847059,2417895,2189754,7140897,2548917,1578014,2917854,3045987,
    3087459,3897045,2145879,2897541,1805174,3980475,2158794,6091875,1501847,7401978,2498175,2194578,
    1580417,1801475,1047518,2849175,3957048,1857401,1410587,9459180,1780514,2518749,3708945,2195748,
    2158479,3705489,3570498,2184597,7014798,1754081,3940875,3487059,7049718,1048751,7798104,2458791,
    2159784,2491785,9804915,6978510,1815470,2197854,6859701,3079485,3475089],
   []⟩,
  ⟨7, [0,2,4,5,7,8,9],
   [8204987,8204879,8720498,8897204,1490527,3527489,8970248,8024789,1529047,7752908,7529078,7907528,
    8820974,3857249,3572498,8987024,8024978,5704598,7720985,3257498,1507924,1052794,1294507,8249708,
    8782049,8024897,8497028,1520794,8472089,1290754,5758904,7270895,1904752,8702489,7527098,3475298,
    2420758,7059728,8047289,5075948,2274058,2874205,3725849,5489570,1547902,7257890,8972804,1279054,
    5895470,7789250,8798240,1495702,5905874,7905728,8209478,5584709,1052947,8208794,1524907,1952740,
    5490578,7879520,3987254,1907524,8249870,3752849,7892057,5854907,8974820,2784025,8492087,7587920,
    1479502,5958470,5957408,3852479,8724980,7095287,7920785,2284705,7528709,5089574,7592078,3752489,
    5705984,8824709,3297548,5984075,3927584,1495072,5095874,7570928,3259748,7758920,7872950,8047298,
    8407829,3275948,3845927,8742098,3958724],
   [1504827,1527804,1048527,4807945,1278054,1052784,4794580,1280574,4079845,2794258,4457980,1452807,
    4478095,1480527,2589472,1085274,1784502,2927458,1825074,2789425,2425978,2274598,4580947,1450782,
    6758029,2742598,6502987,4798405,1845207,1507842,1748052,1027854,7924087,1275480,1782054,4479580,
    4947805,6805729,4095847,4809457,6078529,4408579,6780259,1508274,1850742,6802597,2459728,1278504,
    7290748,4084795,1487520,2892457,1205784,1487052,4840579,6029875,1058247,2249785,6075298,4584790,
    1045782,1708524,6082579,2857492,4780594,9059482,2792845,1482507,4489075,1054872,4908754,7790248,
    4087594,7902874,1250847,9049852,7094278,2982475,9052894,1570482,2547298,2245978,4904785,2987524,
    9542809,6285079,2458927,9405298,2524798,6529708,1572840,7470298,2257948],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group8_ok : group8.all check = true := by decide +kernel

private def group9 : List Row := [
  ⟨7, [1,2,4,5,7,8,9],
   [8917248,8891724,8492178,8749218,8874921,8721894,8192487,8247918,8178924,8924718,8217489,5741958,
    8249178,8791248,8918472,5847195,8248791,5589741,5897415,1752149,5415978,1524197,8487291,8872194,
    8497218,7958127,7795812,8721498,1245179,5419785,8928714,8987421,5149758,8849271,5791458,1452197,
    8487912,8294871,8498721,8179248,1795241,5597148,5417598,7812795,5197845,1495217,8912748,8471892,
    5975841,1274519,5184597,8148792,5745981,5174895,4279854,8214987,8789124,8421789,8872491,7829517,
    1419527,8712984,8187942,4549827,8274918,5479158,1957214,7578129,1274951,5914875,5159478,5498715,
    7781295,2157284,5758194,5514789,8284791,7519287,1527419,5598741,4485279,5145879,5784195,5458791,
    7957812,7251987,1947215,5815497,5917854,2754281,1297514,4824579,5715498,5579184],
   [1782451,1245781,1527841,1451827,1824751,1578421,1518274,1182574,1257481,1824517,1472581,4814579,
    4798154,1218457,1847521,1754281,1278541,1542817,1582147,4581479,1475182,1182745,1185427,1751842,
    1458217,1825471,9598412,4149587,9415982,7841279,9129845,1478251,4759814,1842157,1254187,3428759,
    1851724,4857914,1187452,4978154,4815749,4548197,4817459,1847215,4745981,9295841,1541782,4489157,
    4985174,4791584,4574981,1817245,1184275,9481295,4497815,1781524,1725814,1271845,6957128,7784192,
    9429851,9142985,4879514,6198572,4875419,4981547,4879145,9541298,4145897,3427598,3298745,6572819,
    1572481,4954178,3572984,4157489,4985741,1815724,1851247,4584917,4854791,1152847,4459871,1528147,
    9819425,3279485,9418529,3529874,1248517,3725849,1425178,9195428,3784259,6721589,1815472,3459278,
    3247859],
   []⟩,
  ⟨7, [0,3,4,5,7,8,9],
   [7703598,7570398,7039578,7789035,7057389,7985703,2705438,8734980,7503789,7037895,7597038,8873049,
    8987304,8730498,7598703,7053987,6904875,7739058,2054738,7758903,6857940,7870539,6940587,2457038,
    7895073,8098734,6879405,7079358,7039785,6794085,8807349,8349807,6905847,7058739,2405378,7305978,
    2743850,8973804,7035798,6849057,7987350,7507938,7389507,8973480,7053879,6758490,7890735,7735089,
    8704839,2375048,8497308,7790358,6578940,8398074,2073548,7873950,6587904,2784053,6459078,6897450,
    3837495,2850374,3873459,6058497,7857309,6894057,1537940,7390578,1435907,7378059,2735804,1490357,
    1903475,3387549,2084537,3493587,1075439,7907358,3478395,7738509,7903587,2034587,3354897,6759048,
    7350879,3473598,1370945,7089753,3584973,8089734,8487093,8780493],
   [2754893,1834057,2573948,1783405,2495378,1580437,2749538,1435807,2937548,2549387,2387954,1408357,
    2875493,2948753,2894573,2789354,7740389,7987403,2953487,1783540,2537894,7874039,1578430,2594738,
    2493875,1854307,1458037,1340587,2857394,1407835,1845037,1840375,2379548,6893057,1805743,1057843,
    2453789,1084357,6793085,1540783,2489537,2478953,1435780,2395487,1830547,6937580,2875943,1054837,
    2348957,7703894,2354897,2734958,1430785,2945738,1543807,1538047,2359478,2954873,2543978,2987534,
    1805437,7784903,2748935,7439870,2793548,2879354,1374580,9439805,7807439,2748593,2578394,1874053,
    1738405,6305987,2358497,2934875,7740839,7478093,2483795,6780539,2589743,2598473,6389705,2735498,
    2348975,2894735,1547083,2358749],
   []⟩,
  ⟨7, [1,3,4,5,7,8,9],
   [8879134,7813957,8387914,7517839,8913487,7795813,8914873,8491387,8138794,7951783,7837519,8749138,
    8913748,8871394,1543917,7385179,7753819,8791348,8713894,7398751,8137948,7851397,7783951,8748913,
    8397148,8938714,8134879,7398517,7179853,8149387,8387491,8174938,7138759,7598137,6857194,2735184,
    7819753,8891473,7981537,7978351,2351748,6489715,2485317,8348719,7839157,1519437,6971854,7351978,
    8789143,8187394,2785134,8478931,1743519,7875319,1541793,1795341,7519783,1374519,8739184,2317458,
    1173954,2513784,7183975,8371948,1754391,2873145,1715943,1975143,7753189,8489137,6784915,7579813,
    6947158,2573184,2851734,7839715,8148973,7835791,8874391,2371854,2174835,4839574,7731598,1179453,
    6897451,2345871,8439718,6945718,7178539,7189375,2473158,6875419,7951837,1734591,8719348,6791584,
    4395487,4453879,4874539,2475831,1913457],
   [1438517,1517843,1784351,1451783,1185437,1378541,1543781,7813479,1413857,1814537,1578413,1853417,
    7481379,1574183,1718453,3437589,1371845,1835741,3439758,1458137,3598743,3738459,1785143,1437815,
    1581437,3574389,3345879,1745381,1417385,5798154,1841573,1541378,3759843,5581794,3847395,1178345,
    3473859,5478591,3597438,3875943,6759138,5594817,1384175,1478153,1418573,3347985,1357841,7734981,
    1345817,7179843,1784513,1843517,6915378,3483975,6957318,3754983,3874359,3984573,5948175,5781495,
    3397584,7413789,7384179,3745938,7749813,5497815,5584791,3874593,1378415,6971538,9834951,9134859,
    1174385,3384759,1415837,3798543,1518347,7483719,1481357,3758439,3459738,7918473,1173854,6385791,
    3983457,5748519,1451837,5814795,3897543,7879341,7387941,3375498,3437598,3347859,3348759],
   [(111111, 1579864320, 1985764320),
    (891111, 6239857410259468371024956837100000000000756398421083749562107365984210000000000083479562100000000000, 5429867310176985432057619843200000000000675398421078349562106735984210000000000065379842100000000000)]⟩,
  ⟨7, [2,3,4,5,7,8,9],
   [7857923,7792385,7579238,7923857,7278593,7385927,7792853,2743528,7928537,7759283,8249873,7285397,
    7927385,8723894,7539287,7392758,2453728,7385792,6749582,7879253,7239785,7397852,6478295,2327458,
    7527938,7389275,1349257,7289573,7738925,6829745,6482957,2375428,8897324,7852397,7278539,8489732,
    7792538,8739248,7895237,8397248,2734258,7853972,6457829,7987523,8284973,8247938,6574298,7593827,
    2574283,8372489,6829574,6597428,6824957,8873249,8849723,2358472,7537892,8239748,7238957,7592783,
    1942537,6982475,5537498,6859742,6429785,7758239,8498732,1532479,6974825,7753829,8273948,2873542,
    7523897,8932478,7925378,1354297,2257483,5739458,2247358,2342578,7372895,2734582,7827593,7395287,
    8497823,5753498,5479853,5384795,8824397,7253879,1325974,5374589,6528497],
   [1324857,1582347,1325784,1832457,1853247,1478325,1785324,1257834,1348527,1483257,1234785,7849273,
    6795832,7278493,7942387,7843927,1532784,6382975,1758432,1248357,1584732,1327485,1235847,7427893,
    1358274,1743285,7879234,7394827,7249378,1823574,6975382,6738295,1847235,4837495,7938742,7792483,
    7874923,1824537,1842375,1432587,1573284,1327845,4598734,7392748,7749238,7384279,7293874,1583427,
    1473582,4374859,6327589,7987423,6379582,7498237,6725983,1475832,1253487,4497538,4985743,7923478,
    1384257,4854379,6853729,7974283,6329758,1832745,1723854,7274983,9983245,6825397,1458327,4758349,
    7298374,1274835,7892374,7928347,1472385,1235487,9392584,1782435,4839754,5497825,4358974,7489372,
    6328975,4845937,7284397,7924738,6972538,1873254,4587349,4375948,9329485,4435789,4435897,4873594,
    6958237,1728345,4357489],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group9_ok : group9.all check = true := by decide +kernel

private def group10 : List Row := [
  ⟨7, [0,1,2,6,7,8,9],
   [5976108,5761089,5108976,5897610,5610897,3912876,3687912,4298607,4986027,3791286,5107968,3689127,
    5189760,4860792,3291876,5961078,4028697,3769182,4679802,5678910,3186972,5897106,5716098,3926781,
    4879062,5071698,5791608,5910768,4862907,3287691,5689170,4207986,3781962,5601789,5167098,2261807,
    3879126,4806927,3127896,5168907,3712986,4029867,3876291,5896701,3918672,3297186,3192768,5710689,
    3691287,4970286,5796810,3672981,5869710,5091786,4072968,4867029,5716908,3629178,3718629,2170862,
    5189607,4028679,5679018,3698712,2078126,4298067,5178690,3197628,5978106,2861072,4780692,2126087,
    5710869,4827096,5798160,3269718,4760289,2817602,5916870,9981702,3876921,2607182,1629170,2160827,
    2276180,5908176,2712860,3629187,2860217,4827609,5071986,3296187,3762918,3829671],
   [3876902,3902876,4860197,3287690,4601897,3869027,4019867,3690287,4786019,4198607,3690872,4018697,
    3092687,3278096,3726890,4976018,3029768,4790618,3768920,3708692,4607918,3280967,3809276,4086197,
    4067891,3702986,3679028,4987601,3780926,4107986,2276981,3870296,3628709,4861079,4670189,3289706,
    3208769,3920876,3097862,1816702,2678129,4817960,2918672,4061789,2768291,2781692,4916807,4180697,
    2298176,3826970,3268790,4189760,4760198,4091876,2927681,1076182,4608197,4860719,3892670,4879016,
    2918267,3790286,3289067,4196078,2186927,1801726,2278619,1761082,4681079,3260879,2617829,3098672,
    4180976,1670812,2129867,2986721,4018976,2812697,1218706,2976182,4790861,4879061,4807619,9026198,
    2712896,3708269,8180279,8821907,8791802,2219768,2278169,2198762],
   []⟩,
  ⟨7, [0,1,3,6,7,8,9],
   [4703698,4370689,6176908,4897036,4970368,4706389,4389706,6091768,4937068,6769108,6678910,6187690,
    4038976,6708961,6917608,4893706,6876190,4076893,6089176,6617890,4387069,6760918,4069738,4370896,
    4037698,3639187,4903768,6190678,6790861,6687091,4968703,4890376,3368917,3186397,2670381,6986710,
    6761890,3678931,6891670,4706938,3863197,6906178,3936817,6689107,1697103,3789631,6179068,3179863,
    3913786,6176098,3637891,4769803,2780136,2031876,6619078,2718306,3781963,3867931,6816970,6968170,
    3638179,2738016,3763981,3786139,1963701,3916738,9983071,3318769,2617803,6061789,1017639,6708691,
    1736901,2806713,6817096,3398716,4036978,6981067,1319670,3613987,4879306,6780916,6908617,3381796,
    6870961,3391876,4098736,1976301,1109376,3936178,2706183,3187936,3368971,3136987],
   [5810679,3879603,5681097,5168079,3396087,3637908,5679810,3960387,3796038,5798106,3608793,5109867,
    3387960,3906378,3763890,3639087,3780963,3368907,5801697,3087639,5680179,3789630,1870163,1160873,
    3603879,5069817,5107986,1687013,3860937,2317869,1618703,2813796,3360798,5786109,5169780,5798610,
    1076381,1860713,5098167,3890367,2178369,3093678,1816073,1068173,5176809,1683710,3809763,1701863,
    2698317,3379608,5617980,3930786,3603798,1671038,2917836,3690378,1817603,3379068,2389671,2981376,
    2376981,2786913,1138670,1183067,3963708,2873691,1013768,1671083,3608397,5816790,1768103,1086137,
    1630187,3890637,5918076,3086793,3098637,3839607,5076189,2137968,1360871,2136987,1716380,2976183,
    2198376,2718936,3830679,1673108,2968371,1673801,2816973,3036897,5718096,2367918],
   []⟩,
  ⟨7, [0,2,3,6,7,8,9],
   [5703698,5370689,6820967,5398706,6682097,6968207,5689370,5873069,6796820,5306879,5987306,5769830,
    5038769,5706983,5869703,5387069,2723806,6207986,5037698,1293076,1907362,5076893,6679280,6207869,
    5968730,3962387,1690732,6809627,2806723,1376902,6796280,6620798,6820679,5836970,5893706,5067389,
    2780236,5087639,3627893,1930672,2267803,5760398,6280967,6807926,5697038,6269807,5963870,6862097,
    6268790,1067932,1726930,5697803,1360792,1609732,1673092,5078369,3368927,5870639,5876309,1637290,
    1329076,5938706,1372690,6082679,5830796,6679820,5706389,5389706,2027683,5698307,1769032,9823790,
    5308679,1307629,6208796,6092867,9708293,6678209,1073629,2683720,3629837,1790632,5093876,6682079,
    1769203,3296873,2863207,3239687,9208793,2720386,3738692,3368792],
   [2769823,2823976,1873062,4360798,2239876,2768239,2782396,1730682,4936078,4607893,1687302,2276983,
    1863702,1307628,2697823,1076832,5287069,4603798,2879236,4789360,8780329,1870632,5872069,5298706,
    1362870,2392876,2768293,1306872,8803279,8029873,4389607,1036728,2397682,1708362,4793608,4306789,
    2927836,4079638,2237869,2283697,2823796,4907368,1632780,1783062,2279386,2938276,2682973,4790368,
    8739802,4903678,5627098,4708936,2782639,1807326,1826730,4730698,4687930,8289703,4760893,2682793,
    2763982,4736089,2278369,5067829,2698237,2827936,8073298,1723068,1870362,2239768,2972836,4986037,
    4396078,4789036,5069872,2628379,2829673,1732086,8903872,1372068,4906738,8798032,2862379,4907683,
    2236978,2926873,2263897,1602387,5026978,2237986],
   []⟩,
  ⟨7, [1,2,3,6,7,8,9],
   [6721869,6697218,6972186,6869721,6712689,2683712,6987216,6871269,6721698,2731286,6218976,1962371,
    6712896,6897126,2137682,2368172,1723619,6721986,1623971,1619723,2867312,2681372,6689712,1172639,
    2312876,2783126,6687129,6698721,2271836,5136789,6892716,9213879,6268719,1726193,2128376,1197623,
    1963721,6716928,9987123,6872169,2813672,1197362,2136872,1617239,6689271,6867192,2286731,1271963,
    5361798,2812736,9123978,9271398,9239871,1139726,6216897,2831267,5876139,2637128,6926871,9712398,
    9387219,1193762,2716382,1673219,5398617,6197286,9138972,6712968,2627381,6821679,5376891,2186237,
    5761389,1237619,6126978,6129687,6971628,4937628,1612739,9923871,2386271,9372189,6798126,1179623,
    4823769,5976318,9219783,1726319,1326791,1672193,4286793,9128379,4763829,5198376,9378912,1371692,
    4276389],
   [1623718,3826397,1862371,3239687,3867923,3263978,3789263,1186723,3792638,1238671,1723861,3679238,
    1736218,3796823,1387621,3692387,1871623,1367218,3627893,8893712,1217638,3978623,8371928,3267839,
    1876321,8137289,8728913,1618723,1237186,8289371,3386792,3237968,3786239,3637829,1261873,8287139,
    8391278,1873261,8392871,1623781,3298673,3897263,3678923,8913287,1721638,8871392,3872639,3923867,
    3762893,8713892,1718263,1372186,9136298,3639728,3782396,3962837,8183927,9963812,1723186,9829613,
    8231879,3678293,3326789,3839627,3398267,3278639,8129837,1712368,8871239,3368279,3239876,1687231,
    8298713,4613987,8987312,1137268,9216398,8328719,8879132,1236178,1162783,8713289,1761238,9369812,
    9912863,4938176,8138792,3839762,1168372,4163879,1376821,5126879,5671982,5716829,3682937,3297683,
    3276389],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group10_ok : group10.all check = true := by decide +kernel

private def group11 : List Row := [
  ⟨7, [0,1,4,6,7,8,9],
   [4804769,4768049,4980476,4769804,4480679,4047869,4698047,4804976,4076984,4978046,4780469,4840697,
    4476809,3897614,4706849,2648017,4680497,4684079,4798406,2876014,2781064,4049876,4847069,4697804,
    4406987,3974618,1701469,4468079,2061784,2847601,7609871,3689174,3896741,2860147,4469780,4807496,
    2480617,7681709,7867109,2014867,3897461,3764189,2607841,7108769,1701946,3187694,3671498,3476189,
    4046978,4078496,9091874,4790846,7061798,7178609,4048679,2807614,2801764,3897146,9084971,4976804,
    3748691,3746918,1690741,2167804,9018497,9019748,4087649,4760984,3169478,3417896,9479018,1016974,
    4748096,7680971,3197468,3891674,7106879,2641780,1619407,3478916,3189746,4478069,4687904,7971086,
    3964178,1741690,9174890,7796801,3146978,3918647,9784019,3148967,4467890,2706184,3416978,7169807,
    3498716,3146879],
   [3694708,3709468,3670948,3947068,3746890,6760198,2798164,2861794,2614987,2679814,3708964,6796018,
    6789601,3097648,2816497,1870146,2187964,3904768,3768940,2647981,1418706,6601789,2918647,3897460,
    2964781,2478619,3687094,1846701,3890674,2861479,1768014,6067918,2168497,6016798,1184670,3408976,
    3098746,1817046,1470816,2479861,3074689,6601978,1470681,1470168,3647089,2164879,8948170,3089476,
    1468071,2619784,1674018,8981740,3974086,1076814,6678901,3476908,3940876,1701846,3460897,1087164,
    6189706,2869147,6670189,1680471,1704681,3689074,2618479,1601487,2164978,3870946,8470981,3746809,
    6019876,1817406,3986074,3607948,3987406,6617980,6869071,6896071,2768914,3704968,8907814,2486791,
    2498617,3078964,3908467,1706481,6601897,2694817,3489067,3760498,2468917,2476189,3684970,2146798],
   []⟩,
  ⟨7, [0,2,4,6,7,8,9],
   [5409768,5768940,5689470,5894076,5847690,5470896,5940768,9728094,7792608,2642807,5407698,3689724,
    5496870,7086792,5876904,7290867,5769408,5047968,7906278,9480972,5709846,7607928,5976840,5098476,
    2864027,5890467,5684709,2680427,7789260,7267908,9028947,9927480,5690784,9472809,5874096,7678902,
    5087694,2604278,3276498,3762498,7790628,3687294,3746982,3248796,7860792,5964078,9092784,5084976,
    7629078,7869027,1720469,5097648,3924768,5670498,7079268,7290678,3274986,5079684,7729860,3268749,
    5460978,9709482,2280647,5789064,3742986,9894072,1467029,9284970,5097846,9094782,3249768,7297860,
    5708469,3694872,9470298,2082647,5409786,3496827,7908627,7902768,9207489,5984076,5496087,3724986,
    3789246,7869270,1907462,5486790,5748096,3684792,7067892,3274689,3764892,3687942],
   [4860479,4798604,4786049,4604987,4468079,4604798,4986407,4480679,4046879,4968047,4649807,1684702,
    4804769,4640789,4678049,4479860,2879642,4986074,1280476,6698207,4680497,1476802,4607849,1804276,
    2842796,1028476,1748026,4796480,4784609,1724806,1670284,1840726,4806497,1286704,1072684,4078469,
    4860794,4647980,2946287,1287046,2769842,2842967,4980647,1860274,1607284,4409876,4846079,2682479,
    1704862,4460798,9296408,4609784,6206789,4849607,1704628,1470286,9946802,1684072,1047682,9084926,
    1648702,9684290,1478026,8798024,4068497,1640872,4780694,1462780,2427869,9608294,1687024,4079846,
    1867042,8027984,2782946,1407682,1724680,2648279,2786294,1702846,9809462,4478096,2679482,2968247,
    4874069,2689742,6960728,2847692,8029784,1680427,6920687,2298746,4640879,1468270,1204867,2426789,
    4094867,2824679],
   []⟩,
  ⟨7, [1,2,4,6,7,8,9],
   [7796812,7812967,7681297,7768129,7679812,9497128,9498712,9714982,9471289,7981276,7698127,1247691,
    7812697,7179682,1769214,1762491,1624971,5894617,5617498,1197624,2816472,9124897,7978126,9298174,
    2642817,9128974,1192746,5916478,5491678,1976214,5789614,2781642,9149827,9429781,5647918,1476921,
    4682479,9849712,9297481,4786294,9281974,5479168,2841627,7612987,1492716,1627194,1714926,1176249,
    9428197,7817962,9712849,1691274,7781926,4468279,5849167,9178429,1276491,7876912,1172469,9427819,
    9182749,7918762,4269784,2764182,5961784,9147289,1216974,5467891,7769128,5876194,5684179,2621847,
    5918647,9284197,1714692,9218479,4784296,2812764,7619827,1926714,9271498,9942871,4269874,5678491,
    9748291,2184627,9214798,4267984,7129678,9189274,5861497,4278649,4879426,4467829,4246798,4479628,
    4428769],
   [3742968,1682471,3927468,1746821,3689742,3769428,1721684,4681497,3894276,4498167,1687214,3294768,
    8942178,4647981,4481679,4179864,3478926,1217684,1824716,4816479,4861749,3892746,4798614,8789241,
    3427896,1724861,1218476,4486197,1471826,4497861,1482176,4168479,8924187,4198647,1684721,3976248,
    1246871,3692478,6871269,3942768,4694817,3426978,4618749,4796814,4479681,6962718,8421789,3278946,
    1274681,6218796,1821476,4479816,1468271,6687219,4861479,6987162,4786194,3869274,3967482,1817246,
    3674289,4981467,8874192,6128679,8917842,4186497,3786942,3427968,1486271,4617894,3968472,3689427,
    3974286,3467928,3267948,4619784,3947628,8891427,4841697,9842619,4147986,6829671,3726489,9194286,
    3478692,3847926,9628419,4478916,3274986,3427689],
   []⟩,
  ⟨7, [0,3,4,6,7,8,9],
   [7306798,3763894,7793068,2603847,1739046,7730689,6904687,7689307,1947306,1473690,7768930,3938764,
    6890467,2368047,7630987,1940736,3936478,1694730,2380647,1473906,3764938,6790684,7789036,6847960,
    1704693,2067843,7036897,7963087,6468790,2384067,1907436,1690473,7760398,6479068,3637498,2647803,
    3876493,9073948,3739648,2803647,7987630,6069487,7967038,1349706,7307968,7893076,7039768,6678904,
    7893607,6946087,7987306,2640387,1047693,9493870,1743069,6608479,1709436,6064798,9094783,1769340,
    6487609,9478390,9470938,2864037,6490678,7896073,7968703,3397864,6846790,2376084,3974863,9497308,
    1397046,9839074,2706843,1769034,2480763,9890374,6689704,1043796,9407389,7398607,7076893,3687349,
    9849370,3938647,7763089,6490867,2630847,1076394,2836047,6780649,2403768,6906748,3389467,3463897,
    6486097,3397684],
   [1734068,2467983,2398467,2679843,1874306,1840736,2384697,2796483,2836947,5476980,2648379,1670438,
    2846793,8437098,2387946,8403789,2839467,2794836,1043876,8784039,8409873,5809476,2649837,1074368,
    2479683,5768094,2964783,2783964,2978643,1340768,5698470,8873409,2683497,1048736,2867943,2694783,
    1407386,2986347,1687430,5769840,8834970,2937846,2783694,6368790,5047698,1703468,2678394,8403978,
    2346987,1438706,2983476,5408796,1087346,1730486,1803746,8704398,5974680,2476839,6879603,1736840,
    2793468,8894703,9689340,1480376,6639078,8974038,1467308,2749368,2394768,1847063,1403876,6376890,
    8839074,2367849,8940783,2736984,1340687,5846097,2674983,8093487,5684970,8978340,2768943,5806794,
    2798634,8083479,5794860,2879346,5906874,2396784,6396708,2678943],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group11_ok : group11.all check = true := by decide +kernel

private def group12 : List Row := [
  ⟨7, [1,3,4,6,7,8,9],
   [6768914,6476918,7683179,6914768,6849176,6689471,6764891,7831796,6491876,6917684,6897146,7796831,
    6971648,6947168,6468971,9173984,6417896,6694178,1641739,7968137,7879631,7813679,6149768,6894716,
    9981734,6196748,6184697,6741869,6697841,6716894,1437691,9348719,6146978,1743961,9178493,1174693,
    7831967,6714968,6789164,9319874,9489731,1417369,6469187,7637981,7169837,7317986,7813796,6784916,
    6689417,7681397,2184367,6718496,1693741,9819347,6968471,9748931,9713489,9347198,6687491,1769431,
    6197468,4349678,7798361,1397416,9379184,6869714,1674391,1716943,6491678,7936817,7361897,9873149,
    6681974,9493871,1431769,2638714,7163798,6764198,4896374,6791684,9947381,7698317,9973148,4984736,
    7376189,9718394,9784319,7813976,4347968,2416873,4376948,4347986,4678394],
   [1817436,1743681,3789643,1468173,3647938,1681743,3396478,1741836,3438967,1374186,1436871,1684371,
    3879463,3964738,1174683,3946387,1843716,1387146,3643789,3467893,1738461,6769318,1418736,3678943,
    6693178,3894637,1147368,3764398,1673841,1718346,3463978,3746893,1871436,8837914,1683714,1416783,
    9186349,8913784,1184736,1713468,1867341,3479638,9948361,6371698,1437186,1641873,8891374,1473681,
    1374816,6179386,1841763,3349678,8378914,6193768,9483169,9346819,1387416,3469387,8387941,1371468,
    9819634,1761483,1346178,6916837,8143897,1481673,3947836,1138476,3749368,1864713,6687193,8713849,
    1837416,5786149,9648139,1784136,3467938,6793168,6869317,3867943,1367481,6783691,6186379,9196834,
    9314986,5487961,1176843,6983671,1138467,3643897,3748963],
   []⟩,
  ⟨7, [2,3,4,6,7,8,9],
   [7679328,7893267,7867932,7932678,7796328,7632897,2783642,7793286,7879362,6827694,2286437,2428367,
    7963287,6794826,6478269,7326879,2638427,2864372,1697324,1732496,7987632,6826479,6968274,7378926,
    7392768,2463827,7639287,1724936,7792638,2278643,1947236,6769824,7976283,7328967,2743862,6982476,
    1273496,6482697,7762893,7932786,7728639,2647382,7268397,1723469,2472863,6697842,7327896,7376982,
    1936472,1697234,7692837,1249736,7769283,7863729,1673249,7627389,1974326,2468732,2834627,1349726,
    9387249,6967284,6784629,1297346,6749682,7397682,7672983,7769832,6978426,6728946,9237498,9472839,
    9238749,6846297,6687924,6874962,2728643,1697432,6498726,7879263,6768294,5496873,7279386,9498372,
    2286374,5874936,9793824,7267398,5739864,5348976,5793486,6948762],
   [1732486,1687324,1724836,1473268,1872346,1348726,1326874,1723468,1847236,8439728,1367248,8874239,
    1482736,1234768,1832674,4386749,1327486,8742389,8427398,1268734,1374826,8439872,8897243,4738649,
    1836724,1247368,4867349,4763984,1483672,8274398,8423897,1234876,4736498,8239784,1468273,6397826,
    1273486,4647839,1487362,8728394,8389472,8729438,6682397,8243978,8374928,8423789,1672384,1648732,
    6283976,8372498,8942873,4637489,1283746,1428736,1374862,1683274,8294738,8437298,8387924,6869723,
    1264873,4976834,8298743,1637248,1736482,1728346,6739826,1682743,8489723,1368472,1732864,8387294,
    1674283,6978326,9824639,8394782,8839274,6978632,1846372,1348267,1824376,6236789,4836479,9439268,
    8397248,4964378,9294683,1463728,1726483,4397864,5429876,8284973,4849637,1248673,4389476,4478396,
    4784369,4368749],
   []⟩,
  ⟨7, [0,1,5,6,7,8,9],
   [3765981,4908756,4590876,4758690,3768159,4769508,4095768,3918675,3976815,3698175,4957086,3816759,
    3597681,4786950,3876591,4569087,3981576,3856197,4680957,4087695,4695780,3198657,3791865,4950768,
    3856917,3815796,3169875,4689507,2075681,2518706,2871560,3567819,8608971,8970861,4596708,3679185,
    3861975,4096875,2567180,4768095,8971608,2701856,2087651,2187056,1709615,8186970,8160987,2506781,
    8607918,8098671,8819760,3659178,3685917,4895076,2185706,4809576,1570961,8690718,2078165,4765908,
    3986517,3581697,8176089,1905761,2560718,1561970,4609587,1719560,8097186,9751809,2168057,8697081,
    3916758,2086715,8910876,2816075,8186097,4956078,3951687,2058716,8619870,3786591,2876051,2156780,
    3187659,1716509,8160879,8179860,9079518,2865701,3197685,4087965,9519708,3685197,3856719,9985710,
    8917086,8981760,3519678,8690187,3896157,3159786,8819067,3197568,3561879],
   [3765980,3807659,3980765,3659807,3698075,3086759,3809765,3976580,3568097,3860975,3098567,3675809,
    3579860,7706819,7608179,3678059,3806597,7760198,3796805,3857690,3670985,7781609,7160789,7876019,
    3790685,7768109,3580679,3985706,2567189,3708596,3856709,3075986,3598670,3709856,3869075,7897160,
    7186970,2891756,2756891,7198607,7170896,3958076,3580976,7178690,3065798,7718069,2568917,7098761,
    2517698,7061879,3608975,3097586,3697850,3805769,2976815,3657089,1716508,7079681,7619870,3687905,
    2689175,8158079,7860791,3069758,3780569,7176098,1681507,7819076,2751689,3607598,3098756,7716089,
    8950817,2781965,2869751,9650189,1617850,2815796,7016897,2971685,2856917,9905618,2917568,3096857,
    3578960,7981067,3609875,9865091,2198576,3968057,7196087,7781960,1805671,8081795,3508769,1068517,
    2956718,7189670,2187956,2165987],
   [(0, 4123987650, 3421987650)]⟩,
  ⟨7, [0,2,5,6,7,8,9],
   [5705698,5897056,5970568,5570689,5057698,5689705,5597068,5895706,5058976,5769058,5706895,5870596,
    5568970,5905768,3769852,3852769,3985276,5098756,5857069,5705986,5689570,5075896,3798526,3756982,
    5576908,5968705,5750689,1609752,5506789,1956072,8798602,9298570,3785269,1507962,9270985,5708956,
    3685297,3526879,1579602,2702658,1076529,3598276,1752960,2028765,8267089,5907568,9859270,1605729,
    2658720,2287065,1567902,9085972,1795602,2867025,5507896,9528790,1602957,3978652,3857926,8876029,
    5765089,1260795,5950876,5987056,2607258,9892570,8027968,5890576,9780259,3986527,9875209,5076589,
    2872065,8972860,9082597,5590867,1560729,2076285,3658279,3275869,8698072,3795268,1905762,8879062,
    3279658,2705628,5975086,3852976,5905867,8706892,9785902,3726859,3985762],
   [4659087,4906587,4865907,4079658,4587960,4608795,4790865,4657908,4786590,4960785,4879065,4908657,
    4096578,4589607,4865790,4586079,4790658,4957860,4896057,4609578,4078695,1560872,4605897,4065879,
    7692078,7208976,4796085,2572689,7798620,4807965,7769208,4978605,1705628,2598672,7920768,4760958,
    2726985,1578602,8825970,4567890,4086795,2859726,1076582,4956078,4659870,4695807,7260897,8980257,
    2725869,1870562,8025798,1602587,1586027,1056287,2287569,4560978,8028579,1526078,7869207,2896725,
    1572860,7279068,7762890,9968250,4875609,1860275,1625780,4690587,9562908,1270658,2896572,4769058,
    1258706,4895076,8857029,1675802,9809526,7709628,4857906,1052876,2682579,1578026,4859760,2295768,
    4567089,9582906,2276985,4890657,4789605,7970862,2692578,2528679],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group12_ok : group12.all check = true := by decide +kernel

private def group13 : List Row := [
  ⟨7, [1,2,5,6,7,8,9],
   [5761589,5897615,5618975,5976158,5615897,5589761,8687291,8291768,8769218,8926871,8692187,8267918,
    8876192,8928761,8192876,5617589,8179268,5167895,8761928,5598617,8619287,8718926,5896175,5719865,
    8876921,8921678,8627891,5189765,1257619,2682715,5159678,2751682,8879162,5571968,8691872,5961758,
    8168792,2671528,8268719,4895267,5576189,8792618,2658712,5765981,2172685,2267158,4968527,1725619,
    5865719,8892671,5618759,5689175,8127986,2857162,5651789,5786195,1927651,2756812,5165879,5871956,
    4952687,5759618,2615872,9718259,9298571,8296187,8268971,5957816,5679158,8927618,2715268,1516927,
    1596271,9582791,1962751,5187965,8691827,4256789,5578619,5719658,2257168,8982617,1671925,5586971,
    4892765,9715829,4279658,4685792,4576892],
   [4795168,4869517,1762518,1658721,1862571,4789156,1587261,8925871,4965187,4516978,4195678,8921758,
    1576218,3579826,4651897,7682179,3825697,7798216,4691578,4568791,4187956,8719258,1786521,1627581,
    8259178,4179568,1257861,3852769,4678951,4519687,4157968,4896517,8872591,3758269,1761852,8187592,
    4897651,1182765,3596827,4158796,7821976,1562781,8271958,1675821,1216578,8725918,3926857,1621785,
    8275189,8721598,1625178,4856791,4576918,8289571,3927586,1218765,1276581,1582671,3829756,7169782,
    1615872,3782596,8951872,4879516,3857926,8758912,1862157,1186275,1578621,8917285,3985726,1762815,
    4571986,8791825,3692785,8287159,4517869,8975128,1167285,9652981,9128956,4918657,3528976,1261857,
    4759186,3865729,4756981,1521867,3967825,3598267,7182679,1518627,3265987,9156289],
   []⟩,
  ⟨7, [0,3,5,6,7,8,9],
   [6658790,6569087,6096587,6687950,3856379,3965837,6908657,6785690,6850967,6508796,6657908,6879065,
    3798563,2503876,6968507,6690857,3863795,2708536,6879650,2685073,3837965,2853706,6509678,3783659,
    6685097,6906578,1759603,6587960,2068753,6590687,8306789,2537680,6856790,3659837,6679508,6095786,
    2875036,3386957,6560978,6059687,6765890,2870653,1907365,2587036,3653978,6890567,3637859,2357086,
    9975380,1370659,9739580,6506879,3578639,6789065,1396057,3859376,8036897,9908573,6967850,6856907,
    2365870,3378695,1903675,2085376,6798506,3857963,1065739,6057896,6865079,3985637,6579680,6856097,
    8308976,1736590,6569078,2568703,2350876,8867309,3837596,3593867,1570963,6597680,9387095,3978563,
    6780965,6987560,2506738,9537098,9053798,3896573,8683970,6769580,3357869,3576938,6680579,3386759],
   [5805769,5980576,5578069,5769805,5798056,5850679,2537698,5506987,5857069,5069857,2568973,1378605,
    2768539,2753986,5698507,1603578,2739856,2985673,5680597,2875396,5780569,1876035,5058769,5576809,
    1803765,2539687,5805697,2398756,1036578,2869753,1630785,7789603,2856739,2975368,1378560,1765803,
    8305978,1587630,2539876,5597806,1063587,7896037,2538679,2973856,1573680,5978506,1385076,5086759,
    2687953,1836570,7879036,2897653,7603879,5078596,5857906,7067893,7703968,1370658,1086357,8598370,
    1357086,8350789,8738095,8973508,1380765,1653807,7670839,7073689,2673958,1807635,1863570,1306785,
    1735860,2576893,7790638,7097368,5568097,2873695,5580697,2369587,2356879,1638057,2697358,5576980,
    7607398,2769538,2953768,2587693,5056978,5576089,1356078,8539780,5985607,8035978,2839657,2563879,
    7378609,2795683,2378965,2536798],
   []⟩,
  ⟨7, [1,3,5,6,7,8,9],
   [6589716,6697158,6715896,6971568,6859176,6591768,6917685,6568917,4897536,9398571,4875693,9571983,
    9385719,4957368,4695378,6785916,9537189,4753698,6156978,1637591,6569178,6897165,9571839,6891756,
    9538719,6791586,6157896,4756893,6917856,9358971,4739568,1596371,8876913,6689175,6768951,9857193,
    1563791,6176958,9739815,6915678,9198753,6517698,9375198,9983571,6851697,9519837,9197358,1173659,
    9937851,2387156,9791853,9379518,6576891,1659137,9817539,1615937,6159768,9597183,4689537,6971685,
    2871536,8367918,1936175,9371895,2751386,9381759,9138597,4537968,9319785,9735198,2173685,2567183,
    6879516,2361578,6716859,9953718,9875391,2685713,2837516,1793651,6917568,2536871,2718536,9517938,
    4369758,6867519,9158397,4597638,9975183,9985371,6871659,1571963,8891736,1675913,4769853,4593687,
    4685397,9891357,9913578],
   [3785963,3859637,3658793,3963857,3796385,3578639,5615879,3937865,3685937,7831679,3379685,3856397,
    3567983,3976583,3837659,1586371,7698317,7381796,3658379,5861795,7796831,7781369,1716385,3367859,
    5617958,5679815,3596783,7768319,1176358,7683197,3978365,1863571,7316879,5961587,3569837,3365978,
    1561873,7197836,8731598,5971865,3765839,3396578,1758631,8913578,1365718,8873159,3893765,7178963,
    7683719,7396781,3936857,5598167,3786593,3679358,7631978,3578396,7983176,5879561,7813976,8789135,
    5156798,7837691,1837615,5759186,7389617,5158697,1861753,5185679,5687519,7176389,5716589,3367895,
    3987635,5615987,7978136,1587163,3537986,8357189,1768351,3398675,8795138,9518963,5197586,9915863,
    5816795,3638759,3673859,3359876,7936781,3587963,7376198,5786591,3687359,1371658,7387196,3865973,
    3356798],
   []⟩,
  ⟨7, [2,3,5,6,7,8,9],
   [8789632,5873659,8632789,8327968,8963287,8679328,5659873,5687359,8896327,5736589,8326798,5598736,
    2683752,8693278,2375286,8687932,8932678,6758269,6982576,8897362,1629357,5765839,5368759,2536872,
    6582796,6825769,2725386,2753826,8278936,8369278,8296378,6769582,1937625,5869735,5957368,5736895,
    5673598,5359876,8739628,2275836,1792635,8986732,5586973,6795826,8362879,6598267,5967583,5968375,
    8728963,1237965,8869327,6257986,1326795,5853697,6576829,6826957,1579263,5378596,1659372,8387692,
    5857396,1923675,8268793,1236759,1369257,1625937,1956372,5375689,6682759,2287356,1362795,2528763,
    5935768,2863752,5763895,8893762,1352976,8738926,2637582,8283679,5385796,8389726,5398675,6769825,
    1536792,9897253,5375698,5895637,6976528,5973865,5967835],
   [4936578,1786325,4793658,4657938,1632587,1873625,4579368,4765893,1627835,4365798,5726859,4896357,
    1358762,1637258,1763285,8789532,1278635,1826375,5758629,1587632,4963587,1376258,8327589,4358967,
    7923768,5972685,4635897,1362857,7268937,8329875,4395678,5689725,7792368,8895732,4963758,8532798,
    4589673,1326578,1578362,1735862,1863257,4387965,4967538,5572869,7876923,1763825,8257983,4896573,
    8289573,8327958,8953278,1576832,7379628,7682793,8372859,1236785,4638795,5587269,8352897,5958672,
    1658273,4567983,5829765,1728635,4536978,4675938,8297538,4893675,1857632,4796385,5968725,1762583,
    4768953,4835796,8389275,4398765,5257698,4875639,9862539,1682375,1375628,5589726,7793682,5827695,
    4569837,4973568,4987635,1786253,8935287,8752389,4738965,4368795,4357689],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group13_ok : group13.all check = true := by decide +kernel

private def group14 : List Row := [
  ⟨7, [0,4,5,6,7,8,9],
   [3657498,3876549,3658974,7576098,7507689,7760598,7650789,3974865,3897654,7965708,7709568,7097658,
    3689754,3746859,7795068,7650978,3986574,7568970,7065798,7679508,3754896,7789650,2064578,7897065,
    2756048,7758960,3974658,7706589,7507968,7589706,3865974,2647580,3498756,7956078,2456708,3497568,
    7089675,3745698,7069758,7869507,3987456,2570648,7607985,2460875,8064879,3698574,7875609,2847605,
    7078965,2405867,7560897,3749685,7075896,8978064,2806475,3549876,2865470,2804657,1947560,7605789,
    3587469,3875496,7608957,8467980,9894507,2450687,1495607,8674089,7560789,7706958,3768954,7975068,
    3968745,3546897,3459768,3896754,7976580,8940867,7765098,7097586,7857690,8470896,1457096,1570946,
    2640578,7605978,3674985,7975680,2076458,3458967,7706985,7708956,3567894,3659874,3496857,9784509,
    3469587,3596874,3794586,7508796,2750684,7058796,8746980,3798465],
   [6506798,6065879,6650897,6795068,6879506,6079658,7609478,2896457,2645798,2798654,2865479,6679850,
    7604789,2965487,6057986,7460978,6506987,7709648,2796548,7748960,6067958,2579864,2564897,7760498,
    6589067,2654978,7896704,2465789,2976458,7497608,2987654,7046789,6506879,2847965,7489760,7769408,
    2786459,6978065,7678940,2974865,1548607,2789645,2658794,6695807,7407896,6865790,1475086,2958647,
    6850697,2764859,6568079,7096478,2468957,7708694,2894675,1750468,7964870,7089746,7607948,2576489,
    2964758,9648509,1456780,2986574,2869745,7876094,8945078,9540698,6680795,2497865,6095687,9609854,
    1508467,2948765,2468579,6586790,7794680,2487695,1045876,1658470,6798506,7068947,9560894,1685074,
    6708956,6679508,1804657,2985467,2486579,6896507,9068954,6908567,2457968,2568974,2845769,1074856,
    6875609,2459786,2568497,2587649,2854976,2679485,7987604,9860945,2475986,2457689,2467895,2567948,
    1567840],
   [(888889, 2034567891, 2431098765),
    (988889, 1359487620, 9431876520)]⟩,
  ⟨7, [1,4,5,6,7,8,9],
   [4769854,4798546,4685497,4854769,7681579,4549786,4756984,7815679,4985476,4478569,4548697,7968157,
    8487916,8169487,4697854,8946178,8917648,8764918,4854976,8648791,7658179,7815796,8678941,7981657,
    4576849,7598167,8617489,7679815,4546987,8167948,1465197,4975684,8876491,8761894,1517964,8468917,
    4794856,8894617,4869754,8491678,9451897,1746519,8169874,7798156,8476918,8987461,7156798,2587164,
    8879416,9841759,9475198,4584697,2716584,8749186,1967451,8619478,4469785,8691847,7596781,8786419,
    7981765,4846957,7965817,1754691,7168759,7196578,8146789,4875649,2614758,9947185,2654871,4978456,
    4796845,2854167,2471658,1671495,8764189,9497185,1496715,1146579,7159786,7859176,4584679,8189467,
    9957841,4698475,4976854,8647198,9184975,7157968,8974861,8941687,8649187,8871946,8479681,4586794,
    8746189,4598746,8679418,7651978],
   [6571698,6716958,3874659,3698745,6715689,6957168,6895716,3459768,3897465,3745986,6689571,3869745,
    6971586,3987645,8479158,6568971,1547618,3745869,6597186,3457689,6176895,6697518,3976458,7816479,
    3674598,6718965,7981467,8587941,6751896,3469875,6589716,6516897,1784651,6158976,3645978,1846517,
    1548761,6167598,7761849,7476981,6875169,7968417,3698475,3748596,3846759,6857916,7841697,3687459,
    1517846,7697814,3784695,7179648,8491587,1178465,8145789,7978614,1546178,6689751,1765184,3897456,
    7814796,3458679,8918475,1846751,3948756,3587964,8457891,8879145,7149867,1541876,3674859,1645718,
    8954187,8194875,3658974,7614897,1865417,6785691,7879614,8154789,7479816,3597864,3985764,6571689,
    6795168,8487195,9159864,8157984,3465978,7419786,6179685,6659781,7849671,9961845,3486957,3756984,
    6697581,1416587],
   [(888889, 1249567830, 1430987652)]⟩,
  ⟨7, [2,4,5,6,7,8,9],
   [5746895,5597468,5974658,5659748,5768945,5745968,5894765,5759468,5489675,5876594,5475896,5946758,
    5897645,5476958,8246798,5594678,5568974,5647589,2578642,2764285,7789526,9475289,1965274,5749685,
    8762489,1279546,2642785,5869475,5765894,8796248,1526794,8896724,9458729,7857692,5674598,2427865,
    5967458,9285974,8249678,5589746,8624978,1527649,8687249,7926857,5459768,8678924,2468275,9584729,
    7952768,7795286,8769428,9489752,8942876,9549872,8726498,2856472,5679458,9724859,8247968,9852749,
    5697584,2462587,7792685,9549827,9948572,5496587,5958746,8276849,7859276,8879624,5467589,7875629,
    9578429,9982475,1672954,7597628,9985472,7592786,1765249,7258679,8472986,9729854,9982547,2258647,
    5789465,7285796,5478695,8267984,2246875,2674285,5587694,5569748,5576948,9982754,5486975],
   [4657984,4849657,4579864,4486579,4965847,4798654,4856497,4865479,4648597,6827569,4784965,6582796,
    6578269,4647859,4796584,4498567,6756982,6957826,4564987,4984657,4649785,6278596,6695782,4596847,
    8724589,4479685,6827956,4967854,6527698,4678495,6982576,6685729,6852769,4485967,6298756,7467928,
    4865794,7769248,4564798,6968275,4548679,7892467,6275986,4587964,6569782,8872459,1625478,1875246,
    6582697,4978564,7946278,1478652,7894627,6752698,8248957,8475892,4467985,7829467,4859647,8594872,
    8479258,6526978,7792648,4794865,1247568,9598462,6586927,4785964,1654728,1524867,7426789,1647852,
    6269587,1526478,4679548,6278569,4786495,7678942,4879456,4568479,6586279,1578624,1256784,1746825,
    4765948,4896475,8258794,1586274,1845762,7948726,8725849,7284769,4649857,6652897,1567248,1426857,
    6895267],
   [(888889, 2014987653, 1420987653)]⟩,
  ⟨7, [3,4,5,6,7,8,9],
   [6789456,6587946,6695478,6945768,6469578,6954786,7536987,6894576,7798536,6548796,6857694,7853697,
    6569487,6875946,7685379,6457968,7653789,7796358,6759468,7879635,6694875,6746895,7367985,2865437,
    7679853,2485376,7578963,7379568,2365478,6786954,6468759,2653487,6697458,2453768,7985637,6698547,
    6456789,7637958,2648753,8869743,2754386,6745689,2785463,6594687,8347896,6974856,2687543,7359867,
    2854637,6768945,2543876,6458697,6947685,7795386,6895674,9354879,6695847,8738469,2436857,7956378,
    7869537,2768354,8974368,7376859,2385746,7967853,7356798,2876453,7578639,9539874,6486957,6597684,
    1976435,2745368,8473986,9985743,6967458,6574698,8379684,2645837,6867594,8497836,6846759,6469875,
    7853796,9984375,2368754,6647895,7675389,2457683,8947386,7689753,8789436,2345687,6978546,2453867,
    1463795,6754968,2764853,8368974,6687495,8647983],
   [6578936,6789356,6935876,6593768,6369578,5846795,6537968,6695378,6786953,6953786,6869537,6378695,
    5678459,7843697,5659847,5476985,7794836,5684795,6869375,7784369,7436798,7698347,5976845,5845769,
    7468379,5598476,7968437,6538796,7634789,1574368,6697853,6375896,6783596,7836479,6859736,6756938,
    7347986,7984637,5467958,6397586,6793685,1845367,5769845,6975386,6736859,1543678,6798536,5647985,
    7946783,6876593,7693487,7438769,1783645,7476983,6597836,7368497,5457869,7976348,6793568,6978356,
    6735689,5759684,1875436,7789643,1347658,5697845,6983675,1743586,6895367,7463987,6536897,7987463,
    7847639,1384657,1487536,1645378,6893576,1378465,9436895,7387946,7793864,1734658,7483679,7769843,
    9854369,5845967,5864795,1835647,6687359,7643987,6356789,7378964,5748569,9648935,5879465,6938576,
    8487935,1436587,6893756,1564837,7986734,6695783,6863579,1568374,5689745,6365978,1453768,6873569,
    6953687,1834567],
   [(687778, 2134098765, 1432098765),
    (777778, 2134098765, 1432098765),
    (777787, 2034567891, 9431087652),
    (777868, 2349567810, 9421876530),
    (777877, 2349567801, 9430876521),
    (877778, 2134598760, 1432598760),
    (877787, 2134987650, 1432987650),
    (888889, 2013987654, 1320987654),
    (888899, 1239456780, 6321098754),
    (888989, 1239456780, 7321098654),
    (889889, 1239456870, 8321097654),
    (898889, 1239457860, 9321087654),
    (988889, 2014398765, 1420398765)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group14_ok : group14.all check = true := by decide +kernel

private def group15 : List Row := [
  ⟨9, [0,1,2,3,4,5,9],
   [5352901,5239051,5590231,5025193,5392015,5053921,5901523,5305291,5519203,5193502,3304519,5021935,
    6034912,3453019,5301952,6031294,6329104,3310495,4129450,4491520,5205319,5532091,6901234,6190342,
    5950321,6340291,5320915,4152940,4541092,4925410,6432901,3530149,4120954,6139024,5903152,5035219,
    5923015,5201539,5392150,5019352,3031954,6941302,6403192,5315902,3054319,6309412,5209153,4109245,
    3495301,3304195,5023591,6490132,5915320,5153029,6912034,5091523,5523901,6294103,5213905,6049312,
    4152094,5530219,5130295,3945130,6491032,3951340,6932410,4410952,5952031,4951024,3430195,6032941,
    4149520,3350914,2203945,6109324,4291054,5051239,6019432,2452930,5523190,2435920,4429105,5235091,
    6234190,2240935,6190324,4290154,4954120,6301429,2520394,4214590,2954320,5291305,1915234,5012359,
    5905231,1149352,5123590,5159023],
   [3452019,3204519,3420159,3201945,3195204,4230951,3209451,4523091,4912305,3521409,3945201,4159230,
    3120495,4193052,4095321,4291530,4230915,4305192,3021594,4319520,3940215,3954021,3210549,3152094,
    3241059,4925310,4529130,2394510,3520194,4053912,3015942,4513209,4135290,2310594,2931045,3194205,
    4253190,5192340,2439105,4093125,3059421,5329401,2104395,2590134,2935140,3405921,3104952,3012459,
    5140293,5134029,4920351,4531029,4159302,3129405,4309125,4029513,5402913,2301459,4951302,4531290,
    3295041,4329510,3042195,3201954,5019234,3520491,4195320,2415390,2013549,3109524,4321095,2934501,
    2153904,2349015,3095412,5429013,5419230,1403295,2014359,1043925,1943205,2539140,1290354,2059431,
    1029354,1052934,4592013,2514309,5120493,3149052,1035429],
   [(0, 6578943210, 5876943210),
    (100000, 6579843210, 5976843210)]⟩,
  ⟨9, [0,1,2,3,4,6,9],
   [5106392,5310962,5293106,5629310,5109632,5361092,5296310,4260149,5109263,5931062,5962310,4264019,
    5612930,5310629,4042619,5126093,5291036,5063912,5369102,5623109,4426019,4401962,4429601,4601429,
    5103926,4640129,5239610,7930124,5126309,4196402,4940261,4019426,5312690,5093162,5610392,5231096,
    5319260,5903612,5963120,5326910,7029314,5123960,4201964,5631290,5013692,5690231,5291630,5960312,
    7193024,5639012,5923610,4024169,4120649,5936102,5603291,5910263,4420619,4962041,4219460,4146209,
    3914630,7302914,5362901,5190362,3301496,4249016,5230916,4429061,5092631,4694021,5129306,2023649,
    2436209,3630941,3640913,4640192,7319042,2039624,2409263,3463190,7943201,4041692,3461390,4694102,
    5360912,4021649,5063921,5301692,4146029,3903164,1462931,1162394,1316294,2306942,1126943],
   [4623019,4962301,4302619,4230196,4301962,4026319,4029631,3649120,4296301,4320169,4601329,4932016,
    3420916,4629301,4693021,3069214,4169302,4306219,3206914,4230619,4016932,3640921,3209461,3921406,
    4930261,3126490,4026193,3462091,4193062,3164209,3091642,4960132,3419260,3921064,4013296,3094261,
    4301692,2103964,3210946,3409216,6209341,3496120,3241690,4621930,3246910,3619204,3492106,1249306,
    4062193,2106394,3641209,3169420,2103649,6143920,6203419,3214609,4063219,6401923,4216930,3910642,
    6920134,3194206,3942610,3260914,4630129,1042936,3092164,3241096,2403196,3642901,6192043,1260349,
    1639024,2640319,3916420,3210694,6234091,2931604,1406392,2109436,1049236,2013469,2049136,3109264,
    4326901,3042169,1693042,1029436],
   []⟩,
  ⟨9, [0,1,2,3,5,6,9],
   [7520193,6261093,6109263,7935201,6392610,6610923,7352019,4526901,6236109,7195203,6912063,7209531,
    4269051,7930521,4052691,7201593,6120936,6361209,4190526,7205139,6106392,7093521,7532091,7201935,
    6263910,7520319,7092153,7219350,4205916,6136290,6639120,7053219,6210963,6391260,2695230,6096123,
    6923610,7592013,6629103,7915230,6910362,6123960,4190265,7320951,7903215,4562190,4501926,4526091,
    4015692,4165092,6293106,2320569,7152903,6910623,4905261,7952031,2652309,7513209,7902351,7052193,
    7531920,7205319,7309152,4615920,6326910,6361029,3936510,7931205,2523690,6120639,6063291,2296350,
    4925601,7521903,1196235,2502369,4162905,7923051,3059631,6601239,2205963,7519320,3506913,4061952,
    1256931,4956210,2230965,7209315,1623915,1916235,3095631,1365219,1592163,6936012,7053192,6912603,
    2325609,4290156,1261935,1163295],
   [2531069,2105369,1596023,2310569,2153096,1620395,1592603,2310956,1039625,2015396,2105693,1296035,
    1956203,1360295,1603925,2659310,1029563,2691053,2106539,2530196,1602359,3195206,2365109,1960352,
    2103956,2951306,1629035,3521609,1063592,1932605,2653109,1026395,2015639,2069153,2130596,2596310,
    1259603,2091536,2963105,3619520,1293560,6235109,1023596,1056239,1936052,2513069,1325960,3516920,
    1620539,2019536,6512093,5296103,1593260,5236019,1390652,1263905,1362059,1926305,9236501,1250369,
    2096513,2631059,1062935,5126903,3156092,5293016,1025639,1930256,2965310,5013962,1602593,1295063,
    1359602,1506329,3120659,2153960,1960523,1295630,1032965,1592063,2610593,6159230,1953026,6312950,
    6192053,1532960,3201956,5293160,9501326,1652039,1203965,2395106,2609135,1023569],
   []⟩,
  ⟨9, [0,1,2,4,5,6,9],
   [7109452,7294510,7210945,7512094,7105294,7524910,2264059,7459120,7945210,7591024,7105942,7120594,
    7105429,6401269,7429105,7491052,7251490,2426059,6012469,7095124,6041962,7910542,7245109,7205914,
    2059642,7942105,2642059,7910254,7451209,6960412,7429510,2402659,7142950,7512049,7594120,7510492,
    2204596,7921045,2596402,6016249,7104295,2625940,3591406,6496012,1194652,6024169,2064295,7251094,
    7125904,2926045,3094516,1465192,6196240,7490215,6041296,3051694,6241609,3419506,6046912,7509421,
    7120459,7254109,2260945,5651290,7249015,7495021,2096425,5926051,2562490,6124609,1615294,3619405,
    7092514,7109542,7259410,7410925,7120954,3195046,5125690,6120946,1619524,6410962,1952164,3106594,
    5950126,7059241,1452691,7129405,1526914,5065192,5659012,6092461,7210954,2095462],
   [2641059,2964105,2596410,2460159,1502694,1049526,2416059,2410596,2104659,1695024,1950264,2610459,
    1469502,2564019,2059641,1926504,2105964,1046952,1654902,2601945,2649105,2410965,2164059,1450296,
    2601594,1504926,1025694,2540961,2910645,1295046,2461095,1504269,2041659,2945601,2496105,2104596,
    1549026,1269054,2196540,2149605,1642950,2059416,2016945,2610594,2590164,2519640,2061594,1650429,
    2960415,2614905,6041925,1902465,2140659,1952046,6512940,2694105,2419650,6240951,2564910,1905624,
    1560492,6245019,6940512,2054961,5902641,2619045,2906415,6294501,4091562,1602954,1059264,6245091,
    6095241,2615904,2096145,5429106,1069524,4950162,1465092,5016294,2659140,1260459,9106542,4629501,
    9421065,1945602,5026914,1526094,1904526,1025496,1542960,1629405,1249560,1045269],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group15_ok : group15.all check = true := by decide +kernel

private def group16 : List Row := [
  ⟨9, [0,1,3,4,5,6,9],
   [7301495,7593014,7530149,7549301,7013459,2453069,6490361,2349506,6164903,7304519,2065349,7150349,
    2495306,7931504,6901436,7350194,7014935,2649530,2306954,7493051,6390614,2069534,6146093,7019354,
    6436901,7950431,2530694,7034591,6061943,6149036,6694103,6904613,7043195,7154930,6914360,7435019,
    6406193,6390146,7403159,6619034,7410395,2695034,6014693,1514396,2495063,7301549,2436950,7541039,
    2960354,2503469,2053649,7451309,7943015,7354901,7019435,6039614,6063194,1964153,2460953,6361904,
    7130954,2645309,2940653,7054319,6401369,1369451,2056934,7310459,2509634,2503496,6910643,6013946,
    2460539,6461093,2965403,7510943,2345609,5359016,7394510,6046193,7301945,1695341,2063954,1541936,
    4415069,2096543,6469013,7945103,2039456,1314659,6314096,1391654,7045391,7935014,2096354,2695430,
    1415936,1346519],
   [1403695,1594036,1956403,3619405,3409561,3614590,3560941,1569403,1403956,1695403,3941560,3195640,
    1940365,3561490,3490561,1659043,3456091,3149065,3406195,1405639,1954063,3094165,1540396,1690435,
    3164905,3590614,1065943,3460915,3609145,1340659,3156409,3640591,1934056,3091645,3905614,3415960,
    6513904,4693051,1936540,3564019,1403569,4350916,3409156,1054396,3910645,1406935,4069351,6451093,
    6190354,3519640,4193506,1634095,3059416,3615904,3156490,3940651,1904563,1943605,1463590,1695340,
    3096415,6091543,1694305,1345906,4695013,1064593,9056341,3950146,1369405,3450619,3456910,4016953,
    3046591,3654091,1960453,4916503,5106493,4093516,3194560,6301954,5943061,1095634,6509413,1365940,
    1509346,6435019,1564390,1935460,1396045,1530694,3045961,1549630,1364509,1495603,1036945],
   []⟩,
  ⟨9, [0,2,3,4,5,6,9],
   [5503926,7390254,5329506,5095326,5253096,7529034,5690352,7359204,5930526,7203954,7920354,7235490,
    5069352,5925036,5503269,7092534,5296530,7592304,5306952,5693502,7452903,5259306,5506392,7349052,
    5539026,5035296,6096423,7305924,6420396,5290653,7239054,5659032,3634950,5365902,7549203,5529630,
    6924063,7452039,7054923,7504932,6062394,7549320,5350692,7903452,6926403,7453290,5250369,7354902,
    1632549,7045392,7039524,5905623,6642903,5093562,7932054,7920543,5052693,5592630,7392045,7930245,
    4046259,1563294,5230695,4964052,5639250,4629540,7234905,6039426,7045329,7902345,5295360,1635429,
    6602493,5632905,6930642,5350296,5320659,5952630,7345290,7539240,1345269,1356942,4456029,1495623,
    4465290,3095634,1395426,7490352,5256930,6269043,1342965,6693240,3450639,4254906,4625940,4954620,
    5930256,1634529,1932654,1236459],
   [2564039,2405639,3520496,4596230,2504396,4623095,2640539,4325960,3469520,4309625,3452096,2043956,
    2450369,2596403,4560932,3692450,2964053,2409563,4962305,3495206,4609235,3546920,4592360,4069325,
    2953640,2694503,2936405,2645039,4306259,3209654,2045369,5064392,2546093,2394056,5406932,2356940,
    2369450,4059632,5693402,3496520,2340659,3065924,3250946,4259360,3924650,4392605,3592046,2436509,
    3294560,5263940,3965204,2495063,4923065,4095362,4639250,3905246,5203694,2064359,2396045,3652094,
    2690453,4935602,2059643,2350496,5423960,2465903,4603592,4695032,4926305,2605943,3645290,4025963,
    4963205,2069453,2450936,4056239,4652930,3960524,5309426,2643509,4203596,3526094,2609453,5360942,
    2634059,4503629,2039654,4230965,3042695,2035694,2304569,3496205],
   []⟩,
  ⟨9, [1,2,3,4,5,6,9],
   [5561293,5395612,5612935,5356129,5129563,5316295,5563912,5932615,5293561,5613259,5135962,5963125,
    4195264,5159362,4526194,5596132,6126943,4265149,4946521,5625931,5259613,5193625,4492651,4451926,
    5361952,4624519,6214936,5931562,6921436,5612593,6491236,4519264,4645192,6692134,5539162,5256193,
    4196524,5916352,5125639,5162953,6142369,6436912,4251964,6239146,4296451,5126395,5591632,4914652,
    5956231,6941263,3416539,5132659,6431926,4469152,4651942,6416293,5135296,6294163,4264951,4526914,
    5163592,5312965,5962513,6243169,6362914,5659312,3941653,4694521,6342691,5512963,5263915,6391264,
    4469521,3645391,5162539,4415269,5513629,4654921,6912463,6632149,6129346,5629531,2529634,7925431,
    6249136,5591362,6216493,5952316,2692345,4245619,7435219,2294653,2564239],
   [4319526,4526931,4932651,4695231,4652319,4523196,4325169,4531962,4319652,4932516,4269351,4951632,
    3421569,4263519,3642159,5613942,4953261,5394162,2314569,4693152,4526319,5416293,4296531,3216459,
    4169532,5396412,4236951,4195326,5429361,3241596,5361429,5936142,4265193,4352916,4965321,5162943,
    4693521,2631459,6429513,4569231,5134269,5629134,4652193,1956234,4193265,4362951,3924156,4635291,
    4531692,5923461,6951423,3569412,5341926,1496235,4253196,5614293,6239514,4291356,5914326,3654219,
    4529631,5493612,4216935,3412596,3469125,5329641,4532169,5941623,2549613,5426193,2495316,2134569,
    1342596,4153629,6514239,2349561,4391625,4196253,4632519,4961523,3541269,4315296,2463159,1524936,
    5432619,3145629,3152694,3569241,3941562,4125936,1235694,3526149,1364952,1593642,2416593],
   []⟩,
  ⟨9, [0,1,2,3,4,7,9],
   [5120973,5397120,5209713,5713920,5139207,5210739,5172093,4107249,4471029,5207391,4294710,5792103,
    4410297,4947102,5072139,5912037,4109742,5971320,4724109,5073921,4041279,5219073,4410729,5091723,
    5917203,4012479,5213970,5902173,4429710,5079213,5720391,5291073,5920713,5123709,5203917,5731209,
    4297104,4941072,5237190,5739021,4102497,4710249,5092371,5319720,5270913,4710429,4940127,3340179,
    5230791,3037419,5321097,5201379,5793210,5709123,4042719,3701394,5932170,3349017,5372109,4074129,
    4729410,3974301,8039124,2903427,5139702,8901243,4294170,3403197,5712093,1423917,3734019,5197203,
    2249730,2423790,4974102,1374912,4401729,4704912,1239741,2349207,8109423,3047139,3901734,8421039,
    5093217,2723094,3419703,8403291,8140923,1273491,1172349,2432790,3031479,1743921],
   [4310729,4731029,4973102,4297310,4310297,4310972,4103279,4237109,3920174,3492017,4109732,4172930,
    4729310,4107329,4931072,3201947,3479201,2309147,2793410,4102397,3794201,2391074,4123709,2179340,
    3947201,4231097,3207194,2307914,4031729,4710392,2134907,2091347,3901742,4093172,3072491,4973012,
    2149037,1402739,3204971,4029371,4793102,1497023,4710239,3172049,4073129,2109374,4321079,3197402,
    3014927,3790214,2340917,2940713,4731209,4170329,4231970,7140293,3407219,3274019,3019742,3194270,
    3490721,2413907,4793120,4913027,2749013,4027931,7309124,1704329,2934071,1024739,4210793,1203497,
    4079312,1097324,2470193,2134097,4210739,4329170,2790341,3197420,7304129,3491072,7029143,1320947,
    2349107,2074391,3270194,1273490,1972304,1709324,1024793],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group16_ok : group16.all check = true := by decide +kernel

private def group17 : List Row := [
  ⟨9, [0,1,2,3,5,7,9],
   [6723109,6231097,3305179,6310729,6297310,3501379,6972310,3053197,6310972,6293107,6107329,6079312,
    4579102,4092715,3793051,6710293,3031579,6129730,6102973,6307291,3730159,6123079,6912307,6702931,
    4091572,6971032,6731902,4105792,3307951,6790312,6309127,3597031,8195302,6793210,4970152,6237109,
    4291075,3950317,6312790,6279031,4251907,4702915,6319702,6901372,3307519,6731029,6190732,3975301,
    6310279,3051739,6927130,6731290,3973015,4752910,3735019,8503192,6173092,3301597,6102739,6923710,
    3179530,1291537,2537290,3031759,1275931,4105972,4127905,4150729,6790123,4907125,2052973,8931502,
    4210795,4910572,6037192,8319025,1213579,3053179,8923150,2092537,6127390,6123970,3519307,2329075,
    1732519,4027951,6103279,2597320,8153920,8530291,2057392,2750329,4501972,1153792,1731295,3915730,
    2725093,6031927,6072931,4529710,1915327,3537091],
   [3205179,3520197,3792051,3720519,3925017,3579201,1302759,3052179,3207519,2735910,3207951,1027359,
    3795201,3250719,3972015,3057921,3197205,2710935,3920175,2107593,3172059,3501279,3205917,2573910,
    3059217,3920751,3025719,2739105,2571093,3092517,1230975,2109735,3519720,2759310,3972501,1032579,
    3720159,5702139,2593107,2391570,5270193,2975130,2590371,2710953,1390257,3125097,2097315,1029375,
    3051792,1952307,3192075,2359107,3970251,3950217,3079521,2917053,3501927,3205791,7521903,2901537,
    2509713,2907315,2159730,2597310,3752019,7120935,1792305,9072531,2731950,7391205,3091725,7952130,
    3025971,3017259,2105973,3195207,5931207,3097251,9215073,2190573,3921057,5970231,1273095,7531920,
    1029753,2195730,2105397,9715302,1357902,2597013,2309517,5307192,1309527,1573029,1253970,1920735],
   []⟩,
  ⟨9, [0,1,2,4,5,7,9],
   [6014729,6147029,6104972,8219450,6149702,6470129,8205491,8451920,6701429,8192054,6729014,8195204,
    3597041,5579201,6017294,8054219,8504921,8920514,8194520,6710249,8512094,2942057,8120954,8214509,
    6297014,8520491,3170594,2207945,6027419,8951204,3574019,8420159,5725091,6049172,6702914,1514297,
    8092451,5507291,6024179,6210749,6972104,8945021,5920157,1512947,8924501,5201795,6142970,5905721,
    6901274,6071492,8942015,5972150,3157049,6729401,3570419,6417902,1125497,5021957,1152794,6124709,
    2429075,3197450,3594701,2745920,8950421,8149250,6129074,1145279,6749012,2094257,8542109,1279514,
    5720195,3017549,5052917,3470519,5201597,5091275,6721049,1714925,5712590,5517920,8294501,8549201,
    3710549,5905217,6219047,6290417,6409721,5170259,1549721,3105974,1724951,2297540,2405279,1574921,
    1947152,8015942,1127459],
   [1450279,1495027,1520497,1502794,1205479,1795204,1952047,1279504,1025794,1204957,4910752,2594710,
    1502947,2947105,1542079,2475910,1029547,2107594,1904527,1549702,1250974,2491057,2109475,1527904,
    1045297,1794502,2759140,1479520,4295107,4921507,7412095,2145790,1504972,4210597,1752904,2591470,
    4951072,4105792,2459710,4107952,7954120,1754029,4729510,1579024,7120945,1750294,4527910,4509127,
    4190257,1059274,4150792,1754209,2145907,1950427,1052947,1509742,4129750,4157902,7941205,4015927,
    7294051,1297504,4102795,2910745,1947502,4109257,1720954,1024597,7149052,1042759,2147095,4790152,
    2079451,4912705,5214079,4507921,2074195,2914750,5720491,1095274,4572109,4715092,7140925,1207549,
    4751902,5209741,1270549,5472091,4192057,7912504,2049517,1259470,4175920,1952704],
   []⟩,
  ⟨9, [0,1,3,4,5,7,9],
   [8345109,5390517,8451093,5503917,8510349,8310954,5517903,8104935,8134509,1413579,8495103,8954310,
    1541397,5379051,6317904,8509431,6179304,6930174,8943150,8951034,5790351,8439510,8510943,6704931,
    8351049,8153094,8309514,2537490,5179350,5351790,8035149,5759031,5150937,5519307,6031794,8915430,
    2074935,5091753,5901375,8914503,1754139,6349107,6149730,8910435,8304951,8503491,5053791,8049531,
    1794513,8945103,2950734,1451973,6049317,6437091,8193504,8431059,5059173,1795431,2935074,6743190,
    8934105,8413095,5095137,6479031,8549310,1534179,1943571,1194375,8093451,2057934,2709435,2504793,
    2905347,2490375,8139450,1739415,1457913,8105394,6790134,6903714,4957410,2793054,1143957,2973504,
    5510739,4941570,2473950,5931570,8150394,2097345,8450931,2453709,5750319,1417539,2749035,4159074,
    1341975,2735049,5307195,8415390,2574903],
   [1450379,1405397,1940537,1394057,3047159,3470195,1054397,1540739,1745039,1504379,4573109,4731095,
    1579403,4957310,1540397,3497015,1794053,1043795,1057943,4315970,1397540,1035479,4310759,4109735,
    1403579,1437905,3014975,3701459,3045719,3017594,3059471,4597310,3594701,1579043,5097413,4095173,
    7954103,7413950,1405793,1790435,4310975,3074519,4309571,3517049,4713059,1537940,7394105,7159403,
    1375409,1740593,3475901,1543079,4157309,1954037,1495037,3159740,5340791,1507439,4531097,1973405,
    1039745,1390457,7410539,3450719,4375910,7941035,4759310,7013954,4793105,4371590,4059317,4753910,
    3740159,3014759,5173940,1503947,3049715,4175309,3091574,1403759,4913507,3957140,4510739,4379051,
    4953170,1974350,3150947,4095731,3914075,9401357,1305974,5173904,1943570,3450197,1034579,1035749],
   []⟩,
  ⟨9, [0,2,3,4,5,7,9],
   [6307924,6490327,6749032,6903274,6249307,6230794,6032947,6792304,8502493,5972053,8395024,6329074,
    5397205,6327490,8035249,6097432,6947302,6374902,8023954,6073294,6032479,6294730,6243079,6730492,
    6029473,6479230,6794302,8439502,6970324,8352049,6304792,6493207,6724309,5359720,6403279,6327940,
    8250439,6930274,6302497,4409725,3549703,6349027,8503429,5397250,5970523,6423097,8502943,4542790,
    6743092,8350294,4274095,5523709,6074329,6723049,8234509,4490752,6479302,1354279,3074953,8049523,
    3540397,3379504,6207349,8945203,8039452,6234907,3795043,1745329,8025439,5720539,5507923,6493270,
    6372409,6079234,6497032,1432579,6794320,5752039,3703495,3457903,6329740,6942073,1432795,8203594,
    1435297,4254097,4275904,3309475,3493705,3954073,3045739,1724395,5537920,6927304,1274935,1475239],
   [3520749,3752049,3205749,3495207,2507943,3057249,3472059,2539407,4329705,4597032,3420579,3245079,
    4930572,2394507,2753940,2450793,3079524,3247509,3502479,2405937,4592307,4305972,4759032,2379450,
    4075932,3952074,3570249,2457903,3745209,2739540,3509724,4259730,3250794,4290375,3907524,2540973,
    2709435,7394025,2059437,4725930,4327059,2945073,3792450,2470953,3574902,2597043,4930725,2394057,
    2407395,4305927,4753290,4972530,3947250,2039745,4307592,4572903,4275309,2905743,3547029,2509473,
    7392405,4293057,9743205,2594370,7024395,3205794,2574039,2395470,4702593,2943507,9340752,5342097,
    3209745,3759024,2409753,4079325,3240759,3597204,7359402,3254970,2074953,2937405,2094537,7352940,
    2593740,4590732,3027549,3507249,3042795,5079234,3945702,2453790,3270954,3790452,2037459],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group17_ok : group17.all check = true := by decide +kernel

private def group18 : List Row := [
  ⟨9, [1,2,3,4,5,7,9],
   [5217395,5392175,6314972,5219735,6294731,6473129,5735921,6297314,5921375,5721593,6713249,5759213,
    6493172,5921753,5573921,6429731,6731924,5521973,5197235,5572391,6319472,6273194,6314729,5921537,
    6349712,4512497,5539217,5357921,6743192,6931742,8392514,5915723,5735219,6712934,8359124,5175923,
    5937215,6972314,5175392,4451297,3974153,6497312,5129573,6324971,6129734,6294713,6731429,5317259,
    4492751,5592137,5235197,8251493,6731294,6327491,4749512,8523914,5973521,8192354,6794312,5593721,
    5172539,3453971,6143279,6179432,5972153,5259173,4497521,5592173,5721935,5291753,6917324,8491253,
    2527493,5357912,5153972,5531792,4152794,2597432,6914327,8435912,5357291,4129754,4159274,3194753,
    3974513,4471295,2432957,3941375,4415792,2593427,5953721,3415379,5579231,2493275,2235794,2397542,
    2329547],
   [3742519,3574219,4513279,3421759,3257419,4753129,4973512,3724195,4931527,4531792,4517932,4795132,
    3425179,3297541,3541729,3247159,2931475,3579421,3495217,3194275,4957312,4317592,4132759,5214973,
    4279513,3459721,3725941,3954217,4539127,2314759,4751392,3519742,1523479,3217594,3241795,3472159,
    5724193,3421975,3419257,4315972,4395127,3724519,2913574,4517329,4132957,4729315,4935172,5437921,
    3219547,5217934,3257941,7412539,3974251,4953127,3472591,4719532,4397512,1324597,1497253,3741259,
    7159342,9431275,1234957,4931752,1479235,1439527,3754219,4135729,2534917,5921374,1239754,5129734,
    4753192,3571942,3249175,2147539,4239715,1724539,1235497,3251794,4295173,1249357,4513927,1593724,
    3275419,1754329,4725913,3452791,3792415,2437195,9152734,2475931,3457219,3217549,1249573,7594132,
    1475932,2513497,1273549],
   []⟩,
  ⟨9, [0,1,2,3,6,7,9],
   [7230197,8369012,7923071,7309271,8901236,7719230,2230976,8132906,4601297,7097231,7792301,8123690,
    4197602,7273091,8013296,4760192,8693102,8910632,2692073,7071932,8036912,7301792,4796012,4017692,
    8269103,8092316,3960317,2369720,7320179,7923017,8093261,7902731,8319026,4106279,8302916,7720931,
    3619037,2923706,3091637,7903172,1261739,7732019,7921730,2297630,2290763,7173209,3679301,8063192,
    4967012,2763920,1639721,1216973,1671239,8190326,3916307,8031926,8629310,4701629,7029731,7730291,
    4679012,4290671,3163097,7092173,8016329,8392601,2279360,3310967,8231096,2692370,7217309,2932670,
    4067912,1627913,3907361,4176029,4971206,8291063,4627190,2367920,8290361,7720193,8912063,2693270,
    4976102,8263190,8930126,3910763,8309126,2720963,1736291,1326917,4706129,1172396,2706293,4276019,
    8201369,1167293,4019267,1172936],
   [2310976,2769310,2693107,1720369,2376910,3206791,2107396,1627039,2130967,3179206,2679130,3920617,
    2931076,3192067,2310697,3069217,1602973,3261907,2690713,1967203,7263091,1397062,2671309,7196230,
    2936710,7619320,2091376,3206917,1739602,1270396,2109367,7230961,2137906,1972036,1362970,1037629,
    3796120,2193670,7309621,2907136,2073916,3067921,1370269,1206397,3672190,1963720,1720639,2371096,
    3079261,3179620,1736029,2637091,1032967,2713096,1273960,2170693,6203971,1693027,1276039,1029367,
    2076193,1703269,1729603,3920167,3179026,7960231,6093217,6219307,1670239,2017396,1697320,1702936,
    3260917,1263709,3201697,9321067,7916230,2607193,3620791,1027963,2039176,1329607,7923106,7962031,
    2903176,2106937,1623970,1073926,2096731,2670319,1672093,2310769,1032769],
   []⟩,
  ⟨9, [0,1,2,4,6,7,9],
   [8142096,8209641,8416920,7429710,8204169,8419206,7710942,7109472,8924016,7471092,3901746,8192406,
    8401926,8169420,7942710,8640219,1167294,7927410,7109247,1249716,3690471,7107429,8421069,3476901,
    8402619,1146729,8420196,3671490,7274109,8692041,3704916,8964201,3749016,8069241,7410729,8942061,
    8041692,5791026,8206914,1967124,7140927,3691740,7279041,5697102,8691402,1972614,8290416,7294710,
    8614209,8026941,7247109,3940671,8092164,3094671,5102796,7041279,1726914,7091724,7297140,8264190,
    7412970,8640129,7129407,5210967,5716290,8461902,7097412,7914270,8401269,7210974,3091467,3719406,
    8620914,5916702,7247910,7710492,8920641,1214697,3467091,8490612,7714092,1491267,5270916,3701496,
    5607291,2642097,5260971,8610942,1214679,2096724,7712094,1427169,1146279,8042691,1127964,1264917,
    3064791,1614927,1794612,2240976,1124697],
   [1670249,1697024,1702496,1649702,1702649,1027496,1496702,2079614,2147960,2096147,1970264,2641079,
    1467029,1702964,1064972,1270496,1049726,2610794,2061497,1297046,2476109,6420197,1704296,2109647,
    1429706,1204769,2497610,4016927,1670429,6201794,2610947,2964107,6714209,1906724,1472096,1207649,
    4061729,1074296,4012679,1497206,2976410,4106279,1029764,2647910,1046972,7109426,4012796,1976024,
    1972604,6192704,2179460,1270964,2641097,4601972,7961042,4290617,6072419,4176902,1274906,1269704,
    6019274,2649710,2064179,4069217,1907246,6427019,7629410,9276104,4106729,2709164,1690724,1260497,
    4079261,4601297,4210697,4012769,7964120,1297406,4796201,2714960,4096712,4971620,7129460,1972460,
    1469072,7142906,2917640,1640729,1704692,2691047,1942706,1026749],
   []⟩,
  ⟨9, [0,1,3,4,6,7,9],
   [8410936,8934106,8693410,8436910,8109436,8140693,8369140,1174369,8391406,8103964,8139640,5610397,
    8364109,5396017,8413690,8906413,8691043,4670149,1397641,8340619,8106349,8469103,1417369,5093617,
    5961037,7730149,8341096,8134069,8403916,8043691,8910643,8961403,5379610,8409613,1643719,1346971,
    8390146,5079631,5369107,8941063,8410369,4701694,8149306,1419763,8146903,2039647,8964310,5903167,
    8106934,7947301,7031497,8439016,8319406,5193067,1396714,5139670,5061397,5169037,1471396,5910376,
    4496701,8064931,5167390,8413069,8963104,4697014,7031749,1694137,2947630,5039167,8931064,1416973,
    1739146,5103697,4497160,5617309,7901374,4914706,4169470,1147639,1671943,5679013,5910637,1937416,
    4690741,2679430,2493076,4976401,5673091,2743609,4016974,1716439,5639710,1136794],
   [1740369,1674039,1697403,1403697,1470396,1703946,1946703,1039476,1746039,1064739,1467039,1974063,
    1403769,1694703,4769301,1037649,1760439,4930176,4963017,4173069,1769043,1043679,1479603,1974306,
    1703964,1640397,4730691,4793016,1047963,1970643,1396704,1034697,1436970,3496017,4693071,4076319,
    9176034,1937046,1960473,1704639,9147603,9034761,1976340,1497306,3470961,1390476,1403976,4316970,
    4073196,1039674,4301769,3764091,1964730,4017369,3617904,1904376,6731490,1067394,9603471,3796401,
    1473960,1906437,3197604,9046317,4731609,4130976,9370164,3946071,4063971,3076149,1469703,1463790,
    9071634,3647190,4761093,1604739,3179406,1736904,1947306,3904617,1794630,1374096,6394701,1473906,
    1497063,4376091,4019367,4376019,4160397,4736091,1396407,6701394,1430679,3104679],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group18_ok : group18.all check = true := by decide +kernel

private def group19 : List Row := [
  ⟨9, [0,2,3,4,6,7,9],
   [8420369,8402639,8264039,8640239,8396402,8024396,1473296,5236970,8942036,8402963,8694023,5692370,
    5670923,5923670,8029643,8402396,4602749,8026439,5709236,5072693,1327496,8203469,5239076,7732904,
    5207396,5369270,8940263,1346972,8269403,5920763,1693472,8639402,8394206,4476029,5390726,8406923,
    1296734,7479032,5637092,5372096,1329746,1764329,8203946,5726903,8043926,4796042,5093267,7347902,
    8296043,8240693,8603294,5239670,5720936,1269347,8423609,8964032,1324769,8326940,8204963,1479632,
    4260749,8960423,5270936,1639724,8290364,5279603,3630794,5390276,5703926,8623940,1274963,3907463,
    5906237,5209763,5096372,1476932,5236709,5972306,8392640,5679320,5296370,7749023,7304792,8042369,
    5702369,3039764,1674329,7790324,4047926,4624970,1329476,1974632,1234679,1349267,1267943],
   [4603279,2396407,4796032,4960327,2640793,4326079,2409637,2407963,4379602,2079463,4360279,4607329,
    4602937,2046397,4760293,2639407,2364097,4732609,3769204,2943607,2794360,2904376,2436907,3479206,
    4297603,4376029,4960732,4627930,4602793,3692074,4067932,4936027,2463790,4976302,2063947,2907436,
    4307692,3479620,4269307,2439076,2396047,2604397,4263079,2074639,2094367,3047926,6920347,3079264,
    3920476,4937602,4760239,4329760,4027963,4796203,2960743,2630947,2790436,2637490,2309647,4930672,
    2037694,4392760,4063297,4962370,3260794,2406379,7326904,2903467,2490637,4302967,2049376,6379024,
    2043796,2430679,3274960,2094763,2463097,4902673,4736920,2937064,9604723,9427603,2973640,3247960,
    3624790,2367094,9204736,2647903,2693074,3069247,6092473,3470692,4023967,2743096,7906243,6904273,
    2763409,4206793,2049367],
   []⟩,
  ⟨9, [1,2,3,4,6,7,9],
   [8412936,8369412,8429136,8413692,5612397,8291436,5796123,8342916,8364291,8934126,7431297,8419263,
    8391642,8926413,7294317,8136942,5729613,7417932,7743192,8264193,7329417,7913274,5961237,7493127,
    5761392,7932741,8691243,7479312,5762913,8942163,8932416,7197432,8164923,4216497,8269341,8921643,
    7431792,8192643,8164392,8139264,3761943,8193426,2349762,7341279,8246913,7431927,5192763,8394162,
    5917623,8263914,8619423,8921364,7123974,5261379,4296174,7374912,8642391,3461793,5971263,5127639,
    8649213,5912637,4647129,5621793,7274931,5713962,5239176,4617429,7149327,8426391,4714629,7321947,
    5927163,8134629,2327694,8692341,2479632,3741693,3341976,5139762,8293461,3769341,2493276,5376129,
    7943127,7712934,3946713,3396417,4271649,7719432,3793416,4791264,2627934,7437912,2293476,2324679,
    7194723,3467931,2734269,2479326],
   [1742369,3796421,1236749,1497236,3642197,1372469,1649723,1723649,3926417,2136497,1972364,2963147,
    3792641,3179426,1732496,1396724,1264973,1369742,2431697,1973426,3469217,3679241,2493167,3947261,
    1673249,4731962,1436972,4176329,3479621,3764192,1476239,3927641,3419276,1974623,4763129,3426179,
    3264791,4371629,3416927,3647921,1372649,1267349,4163297,1243769,6934721,1723496,9432617,4697312,
    6147392,1427369,3769421,1674329,1239674,4293176,6271394,2796314,6297134,2361479,1742936,6721934,
    6213749,3269147,4276139,1724369,4672931,3961742,1936472,1374296,2916347,2379164,1692374,3291647,
    6173492,2946317,1472396,7329641,4637129,3176249,3194267,6391427,1496372,3146792,7196432,7964312,
    1263497,1396472,2791436,2796143,7314692,2341679,3497126,6921734,4963127,6937124,3962174,4172936,
    1346297,1623479,1246379],
   []⟩,
  ⟨9, [0,1,2,5,6,7,9],
   [7120975,7759120,7207591,7159207,7120759,7075921,7912075,7097215,7791205,7209715,7215907,7072159,
    7721590,2627095,7120597,7915720,7207159,8265091,7592107,2072965,6610297,2596270,7920571,8501926,
    7571920,2270956,8650921,7219570,7957210,7571209,7590721,6102697,7071592,8019256,7752091,8502691,
    2267590,7259071,2729605,6710269,2592760,7092175,8195026,7157920,7209751,7125790,3795016,2726509,
    7109527,7095271,7279105,3096751,8015926,7152079,3069517,3051697,2590762,3567901,7915702,2592706,
    6621079,7275910,8901526,7902157,3697051,7059721,8192506,7705219,2057296,7751209,6791260,8561902,
    7201597,2692570,8025619,3759016,3965017,2629057,6210976,6129706,6692107,2052697,2720659,3950167,
    2907265,2672590,6271960,3591607,1126579,1275619,1597612,1197526],
   [2596710,2671095,2109675,2710965,2967105,1760259,1602759,2107596,1576029,1597602,1602975,1650297,
    2675910,2759106,1975602,2910756,2591670,2105967,7615920,2659710,7921605,1026579,1796025,7620591,
    2156709,1627059,1705629,2971560,2690715,2756091,2675109,1529760,1057629,2597106,1960275,2591076,
    2510697,2605791,2570916,7192065,1956027,2761590,2169075,7609125,2091765,2671905,7219605,7902651,
    1260597,2916705,6510279,7516092,1025967,7650921,2107659,2096157,1679052,1705269,7152960,2715609,
    7096512,2697015,1059762,2917560,7951206,1620579,1076529,2196570,7569120,1029657,2079651,2965710,
    2796105,7091526,7016259,7206915,2709156,1025769,7590621,1206957,1527609,1095276,6175902,1560279,
    2017569,2076591,1906725,1765920,1206597],
   []⟩,
  ⟨9, [0,1,3,5,6,7,9],
   [7597031,7570319,8310695,7301759,8593106,7035719,7930175,8659310,7703195,7359701,7753019,8130956,
    8310569,7730159,8931065,7973015,2739506,1613579,7301597,8105936,7903571,7157039,2953760,8596310,
    7139705,8316590,7370195,8169530,7031579,7701935,6793610,8693051,2507369,7579301,2376950,7057193,
    7593017,8631059,7537019,7790135,8561309,2537690,2695370,8930516,7570139,1173659,8956130,1761593,
    7013975,1135769,8159630,7075391,2960735,2675093,2536970,6613790,8315906,1596713,6761390,7935701,
    2796350,7593701,8069315,4195076,8931650,7350179,1971653,6367910,7015793,2073695,8691035,2530697,
    1159763,8910653,7093175,1615739,2369570,6136790,4157096,4510976,2706593,4096517,2593706,4907156,
    7503179,4690751,4076951,7590317,1567193,6197306,6713690,2069573,2096753,4709615,2305769,7735910,
    1517936,7135970,1165973],
   [1603759,1596073,1760359,1976035,1739605,1670395,1037659,1657039,1063975,1039765,3065917,3179560,
    1036579,1603597,1659703,3190657,1560739,1576309,1703965,1397605,3659017,7605931,3091765,1396057,
    1560973,1965037,3607915,1705639,1796503,1563079,3560791,3197065,1056397,3609157,6751093,1630975,
    1079635,1037596,3905617,1075963,1906375,1609735,1670539,1765903,6973510,1790365,5701369,1035769,
    5106397,1036957,3067591,5617903,1537960,1360795,3079165,9650371,3650917,1075639,5967013,3179056,
    3159760,1053967,6091537,1597630,3617059,6753910,1605379,1976503,9167503,3156097,5019376,3069715,
    1359706,7951603,3519706,3590671,1703596,6507913,3067951,6935017,9316507,3951760,5730619,1697053,
    1967503,3170659,5013679,1059376,3176590,3569170,9135607,7316905,1539706,6091573,3701659,1059736],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group19_ok : group19.all check = true := by decide +kernel

private def group20 : List Row := [
  ⟨9, [0,2,3,5,6,7,9],
   [8530269,8953026,8695302,8503296,8302569,8269530,8053269,8302695,8306952,1627359,8032956,8930526,
    7592037,8230695,1962735,8695032,7379205,8650329,8523069,4579062,1529637,7735920,7920573,8265309,
    8026593,1623579,8329650,6237960,8502639,7920357,1563297,8095326,4906275,1632957,7203795,8026935,
    8963052,4269075,8950236,8529306,4762905,7579023,7359207,4057926,8369502,8309265,1659327,1297635,
    8035296,8962530,6962037,8356029,8293056,1375962,7273905,1765329,8560293,1357692,7527390,6792603,
    6609237,7235790,7530792,8302956,8259036,1732695,1356297,1796532,7307592,1736952,8206395,8625093,
    6203967,8325690,1379562,8630925,7053927,4096527,1359672,4762509,6692307,7720359,1567932,1573629,
    7530927,1326795,1937562,4092756,6906732,1965327,6736092,4209576,4620597,1923576,3609573,8395620,
    6069372,1296375,1236597],
   [2539670,5720396,5672039,5203769,2670953,2357096,5697203,2695370,2396750,2570693,2709563,2076935,
    2507396,2735906,3526079,2390576,2956370,2375690,2906753,2637509,2569073,2753690,2590736,2097356,
    2739056,2937065,2073596,6395207,7692035,3796520,3269507,5023976,3562097,3920567,5370269,2536907,
    2756930,5207639,3509267,2967350,5037692,2563970,6352079,2067593,9752063,2069537,2953706,5369702,
    5023769,2507693,9250376,3952607,5702369,6537920,5203697,2073956,2963570,2359670,6329507,2537609,
    3279560,5967023,3096527,7362095,7620539,2659703,2670395,3576920,2509376,2560937,9075236,2053967,
    2593760,2567390,3207596,3920756,2639057,7392056,9752630,5297603,2637905,3026957,2397506,2056739,
    2735609,2905376,5063729,2075369,2570639,3907526,6935207,6297350,2395076,2593670,2053769,3690725,
    7569203,2037956,2759306,9632750,3057926,6207953,2036957],
   []⟩,
  ⟨9, [1,2,3,5,6,7,9],
   [7321597,7215937,7593217,7932175,7579321,8259316,8531926,7792135,8315692,8293165,8269531,7795321,
    7375921,8591236,8329156,7537219,7231795,8326915,7921735,7319257,7753219,7957321,8256931,8193526,
    7739215,8931652,7312579,7752193,8925316,7193752,8953126,7179235,7217953,7923571,2735269,8563192,
    8125936,8652913,8913256,7935721,8312596,8653291,7219375,8136592,7321975,6721693,6371269,7137295,
    7352179,7592173,8569123,8932651,7721395,8516329,6712369,7195237,7731952,7921357,7572139,8531296,
    7592731,6239671,7325971,8165329,7917325,7529137,8593126,2372965,4956172,7135927,7217593,2597326,
    4765291,2275936,6127369,6697123,7597231,6961273,2293657,3619537,8251639,4725916,8923165,4271956,
    6237196,6723169,7791235,2279356,2537629,2295673,4971562,6326971,7352917,2376925,3791536,3739561,
    2657392,2257693],
   [2731569,2973156,2697315,1623759,2713596,1762359,2315976,1597623,1236597,1976235,2571369,1263975,
    2159736,1657239,1639725,2697153,2715693,2759316,2913756,3695217,1962375,1723965,2369715,1265739,
    2753169,1632975,7932165,2371596,1726395,1367259,1379625,2957136,1965723,1736259,1926357,2316957,
    1725639,3521976,1563297,1326579,1257963,5961372,2736951,7659321,1239675,2517396,3567219,1759632,
    1572639,3679215,2971356,1539762,1976325,2573169,2169573,3651729,3165792,1237596,2569317,3965721,
    2356719,7596321,2715369,7621593,1592673,2697531,7962153,7612539,9375612,2593176,2375916,7952631,
    3921567,1725963,1769235,3259167,3627951,1237659,3291657,1279635,2153967,7123659,1627539,3659217,
    7169235,5397162,3967512,6123795,1265379,3275196,9675231,7159326,1276953,3197265,1273569,3162957,
    1256937,1329765,1237956],
   [(511111, 3579186420, 3976285410)]⟩,
  ⟨9, [0,1,4,5,6,7,9],
   [7104759,7410597,7741059,7597410,7410975,7974105,7105947,7140579,8169540,7571049,7059714,2475609,
    8540916,6769014,7759410,2649075,6014967,6604791,6790164,2756094,7710495,8915406,8154096,2564790,
    7057149,2560947,7497015,6601497,7471095,7104975,7410759,8416950,7970145,7017594,2509467,2749560,
    2064579,7594710,7754109,2906574,7940571,2075964,7475910,6976014,8140596,7541097,8904156,6649017,
    1954617,6047196,8506491,2576094,2495607,7401795,2604957,6960147,2645790,8954016,7105974,8091654,
    6670194,8056491,1796514,8594016,2479650,7405719,7715409,1149657,7145970,8469510,2460579,7491057,
    1476591,2649507,2907645,2954706,2790645,6047169,2657490,6961704,5695071,7914075,8194605,8650914,
    5176905,1164579,6076914,2067954,1457196,2457609,2069475,2950467,2957406,1145967],
   [1504697,1650479,1975046,1504769,1754069,7406159,6790154,1976504,1054976,1654097,7960415,1697504,
    1469507,6549017,7416095,1065479,1045796,7596014,7105946,7946105,1765049,1795406,1540679,6501794,
    1069754,7541096,7610459,6794501,7604195,7149605,1506479,1047965,1750946,7964105,7401596,7160594,
    1450769,1546709,7596140,7015649,1476950,7619405,7156409,4190576,7561940,7059641,6905147,7654109,
    1690547,4051697,6901475,7469510,4950167,1750694,1540967,4510976,7145609,1467059,6719504,1470569,
    1406957,1705469,7064159,7041659,6419750,5476901,1905476,1950764,1095647,5619047,7014695,4961507,
    6914057,5690714,5069147,6079415,7460159,1056497,7901645,1567409,5409176,1407695,1769450,1507964,
    1694057,7659410,6509147,1067954,1790465,7495601,1057946,1490657,4975061,4097516,1746509,4507196,
    1604957,9756140,1047956,1560479,4967501,1046597],
   []⟩,
  ⟨9, [0,2,4,5,6,7,9],
   [6620479,6460279,6496027,8420596,6796204,6962047,6602749,7592074,6027964,8024659,7574920,6079624,
    8205469,6246079,3075496,6024796,7749205,7920754,6762049,6204967,3746950,7594207,7490572,6062479,
    5670295,5905276,3509746,5692705,8492056,8540269,3547096,6604792,1649752,7745920,6920647,7940725,
    1479652,7924570,6972604,8902465,7729045,6976024,6029674,3495076,5925706,1456729,1746529,6694027,
    7027945,6042796,5290756,3705946,1652974,1274659,5270596,5702956,8405296,6497602,6960472,3967054,
    5069725,8640295,5675092,7254079,8902654,5957206,6947260,7924075,6204679,8096524,6460927,3054976,
    3679504,6602497,6620794,6206794,3469570,7547209,8459206,5576902,1269754,6402796,6946720,6976204,
    7027495,7492075,8490256,3965407,6627049,5720695,6469027,3907546,3469507,1726954,6760924,1692754,
    1729564],
   [4596027,4027965,4579602,4602795,2645970,2764059,2659407,2407659,2964075,4276059,2597460,4560927,
    2765940,4602579,2796405,4657902,4059762,2405796,2459670,4690257,2405967,2576409,4062597,2746095,
    6450279,4297605,2640759,6945027,6425079,2594607,4760295,6794502,4607925,2964750,2740596,7492065,
    2670945,2079465,4659072,2759460,4605972,6049725,5924670,6792054,2975640,6027549,4709625,4620597,
    5472906,5940276,4926057,4296507,5679240,7269045,2579064,4592760,4260579,2460795,6507924,2709654,
    4596702,2647095,9670425,6270549,2596470,4056792,6205497,2465970,2907645,4602957,6950427,6520479,
    9520764,2460957,7902456,2940675,2967540,6452970,2697045,2409765,4509762,6507249,7064952,2705964,
    4269507,2075649,2954670,2564709,4076925,4059672,4795026,4975062,2406597,2570964,2609475,2406579,
    2054967],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group20_ok : group20.all check = true := by decide +kernel

private def group21 : List Row := [
  ⟨9, [1,2,4,5,6,7,9],
   [6671249,6467129,6496712,8469215,6712496,8592146,6697124,6126974,3416975,6169472,6629714,8492165,
    8564921,6471296,6271469,6129746,6712649,6297146,5916275,6214976,7594127,6497261,8659214,3694175,
    6971624,7214597,6976214,8216945,8924156,6947162,8946521,6429671,6249716,7124795,5276195,6647219,
    6712964,6194672,6721469,8562491,5761925,5912765,7142957,6971426,7941275,6671492,2625794,8421695,
    6962174,8196542,6627149,7129574,8269145,6296471,8591624,8516429,2764295,3756914,8415926,3641759,
    8469512,2456279,6617249,7759124,8215694,8925416,2467925,8645921,8416952,8914256,3695417,6967412,
    5927561,7175492,3194567,3541679,6127496,3519764,2956472,2459276,7421579,7594172,2462795,3591746,
    2947625,7597412,2596247,3159746,3675941,5965721,2579462,2652479,3954671,5176259,3195764,3951764,
    6716294,2926457],
   [1652497,4516927,1765249,1976524,2614975,4651792,1597624,2761459,4679512,4795162,4165279,2614759,
    4512796,1257649,6571249,2461597,1625479,2149765,2976145,2961475,4651279,4296517,2147659,2496175,
    4519762,4961527,4791652,1524769,2614597,2647915,2596147,1672549,2975614,1956247,2497615,1247965,
    1649752,4512967,6495712,1567294,4519276,4562791,1795264,2475961,1254796,4529617,7456192,2157964,
    6475129,1569724,4279651,1264957,1752694,4165792,1476259,2146597,1245679,2915647,1269574,1974625,
    2796415,4716529,1265749,2761945,2617459,1579264,2749615,9145267,1725649,1962574,2165947,1259647,
    1547926,2615794,4219657,2564179,4691257,1476529,4172695,1275469,6194275,4975612,6429751,4197652,
    5427619,5912476,7261459,1562497,4152976,2164975,4196527,1564927,2159467,1254697,1245967,4125976,
    2465791,2164597,1247659,1296574],
   []⟩,
  ⟨9, [0,3,4,5,6,7,9],
   [6903647,6649037,8503469,8036549,5905376,6364907,8306954,5590673,6493607,8450369,5539670,8430695,
    5576903,6360794,5069537,5507693,6790364,6936047,5395076,7493057,7490375,5396750,8465309,7035794,
    1643579,8359640,8304569,5673950,5750396,5967503,6907634,8645039,8654309,7497035,5903756,8065394,
    7579034,7047935,7730459,8365049,5753906,6479306,7039475,5569307,8950436,8406359,6734906,6793604,
    6467930,7397405,7304795,5906537,8504396,6349067,6607394,8039456,5095736,6630794,6763490,5075369,
    4590746,8695403,5735690,7937045,8503946,6639407,4675940,8043659,6937604,5903765,8695034,8930654,
    6037694,7470395,6043697,7305947,4956740,5953706,4675409,1354697,5035967,1963574,5657390,8463059,
    8943056,5603759,4496075,5690753,5950376,1967345,5593067,5096375,5360579,5970563,1396745,1536974,
    6904673,1937546],
   [4730695,4693075,4906735,4597306,4735960,4576930,4607359,5790436,5437906,5069437,4573096,4709635,
    5403796,5394067,5409376,4769305,4673059,4630975,3604795,4930765,4096735,4306597,5769043,4957036,
    3549760,4359076,6503947,4307569,5679403,5940367,3495607,3976054,4567390,3479560,3749605,5376940,
    3750649,4659307,4690357,5036794,3057964,3560497,4659370,5740693,3574690,4903675,5904367,4976305,
    5764039,3957604,4736095,4036579,5906743,3546097,5743906,3957460,4590736,7059643,5436709,4073659,
    6459037,4309756,3754609,5749063,3605479,4360759,3097654,3690547,5690743,4673905,6093754,3654970,
    6049357,6537904,3549706,3946507,5493607,6437590,7305496,9607435,3907564,6370954,6490753,4735609,
    9560743,3479506,5796340,3769450,5903467,3496705,9354760,5940673,6904357,6475930,3065749],
   []⟩,
  ⟨9, [1,3,4,5,6,7,9],
   [6693714,6671934,5596137,5613795,5961375,6934671,5563917,5759613,6693471,6367194,6719346,7314597,
    6469173,5176395,6149736,6931746,5639157,6947316,6671493,5591763,6173946,7573149,6136974,6496731,
    5916357,6731694,6493176,7431597,6713964,5961537,6917364,6946713,5659317,4519764,6471396,5396175,
    5635791,6374916,7743159,6714693,5139756,8691453,6173694,7531479,5195637,6916734,5165973,7135497,
    5953617,5136597,7347159,5516397,5657931,6743196,6369714,5397651,5613759,5651793,7195374,6491736,
    6679314,6317946,6367149,6467319,7314759,6139467,7731495,7143579,7954137,8634915,4751964,5976531,
    7594731,5391567,6346971,6763491,4754916,7573941,8934165,6913674,8459136,5619537,2493675,7315749,
    7931574,4796451,5975361,5376591,4975164,2697543,6769134,7935147,4157649,4419756,2947356,5193657,
    2375496],
   [4735169,4697351,3674195,4973516,3759641,4731956,4713569,3917645,4719536,3745961,3964175,3659417,
    4593176,5796143,4935716,3647159,3596741,4731695,3764915,4517396,3459761,3194657,3417965,3645917,
    6571934,3564719,3976415,3791645,3941765,5961437,4573169,1654739,4369571,3459176,3657491,4971356,
    3965741,4695317,3916475,1456793,3164795,4195736,4697135,4936751,5379614,1379456,1574369,3974561,
    4516739,3465197,4573691,6547139,9317564,7349615,4169375,6937154,3914657,1543976,3175964,3147695,
    4937156,3596471,4957316,7615493,3579614,3641597,3617549,4137956,3457691,4693571,4713695,5179643,
    1975436,1367459,1439765,1467539,3647951,6154793,3561794,3159746,5761943,3165479,4536917,9341675,
    4371596,9465371,1963754,3594176,4163759,1597643,1694537,1367954,3659471,1395674,7196534,1965734,
    1635974,4517369,3569147],
   []⟩,
  ⟨9, [2,3,4,5,6,7,9],
   [5596723,5725963,5672593,5639725,5567239,5259673,5723596,5397265,5972365,5263975,5726395,5659372,
    6693247,5623759,6326947,4574962,5257396,5735926,5976235,4497562,5592736,6236794,5397625,6697324,
    4456297,5296573,7943257,5369275,4754629,6469732,5637259,4562749,4756492,5596372,5965723,4629754,
    6923476,5293765,5562973,4649527,5736592,5725639,6269347,6324796,4596274,4275649,5572396,5756923,
    7792435,4927564,5927356,4462975,5256739,7759324,6479236,5239756,5956237,8942536,4647952,8452693,
    4945762,5723956,7392574,4769425,5372956,4296457,5926753,7359247,6796234,6739624,3945637,5375926,
    5529763,5573692,3793645,5736925,6372694,7752493,4769254,3745639,5723569,4657429,6742963,4647592,
    4259647,6723694,7923547,5653972,6624379,8693452,4762495,3356794],
   [4975632,4596327,4632975,4763295,4795362,4536279,4632759,4357962,4963257,4753629,4579632,4325796,
    5937426,5742693,5673942,5694273,4796532,4625937,5724639,4362579,4629735,4365297,4937562,5639472,
    5972436,5439726,4627953,4259367,3952647,5427396,4579362,5429763,5267394,4793652,5976423,4956732,
    3975264,4736259,4765932,4932657,3469527,3426579,4953627,5739642,6374952,4263579,5764293,5396427,
    4567329,5936724,3546927,4635297,4329576,3245697,6952734,4562793,6493752,3697254,3976524,2479653,
    3257469,3972546,5972643,2549673,6475293,5297463,7365942,6294537,5947263,3256947,2643597,6532479,
    6349527,4562937,5723964,4359276,3972654,5496273,7359426,4765329,4973625,7425639,3942675,9372564,
    2974536,2456937,3426759,3456792,5739624,2746935,3794562,5732649,2769543,9673524,2564379],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group21_ok : group21.all check = true := by decide +kernel

private def group22 : List Row := [
  ⟨9, [0,1,2,3,4,8,9],
   [5312980,5309812,5981230,5298130,5830912,3341098,5823190,3109348,3013498,3891034,5192308,4201984,
    3349108,5129830,4820194,5812309,3310894,5182930,3490138,5913082,3431089,4498201,5390812,5238109,
    4984021,4180249,4841209,4208419,5308192,5130982,5809123,3034918,4940821,5083192,5193280,5320918,
    3489130,4421980,5123089,2039284,5921308,3913048,2029843,3910384,5318290,5081329,4982410,4021984,
    5891302,5923018,3893104,5301829,4821049,3491083,4920814,5089231,4491820,4120489,2203894,4940182,
    4108924,5098312,3403198,5238901,4918240,3190348,4021849,5190832,1129438,2843920,3180934,4149208,
    1914283,3893410,5103928,2284903,4824019,1921384,5082931,1398124,5108329,3839014,4120894,5389120,
    3031489,3318490,5109823,5820139,2204839,1384219,2380294,4428091,1139824,1213498],
   [3429108,4201839,3910248,3241098,3102894,4832019,3289410,3108942,4983201,4820193,3891024,3410892,
    4123980,3108429,4320819,3294108,3491082,2980134,3401298,2018394,4398120,4021938,4230189,4089321,
    2498013,4982013,3149820,4193802,3842910,3894210,3902418,4392081,3209148,4120398,4082139,2813490,
    4032981,3104928,3129084,2839401,4308219,3901284,2914083,2801349,4120839,4283019,2198034,1392480,
    2039814,3914028,4312089,4281093,3918240,2398104,3420891,8041293,2148390,3824109,2049183,4239810,
    4203198,1280394,1908234,3084912,1492803,2981043,3902841,4892301,2349081,3142908,2813049,9324018,
    8239104,2180439,2918403,8941032,8034219,2809413,9382041,1823904,4328109,8930142,1209843,1832940,
    8103492,9420813,3948201,8942103,9130248,1082349,1428390,2498031,9082134,9280341,1249830,1038492,
    1094832,8102349,8123094,8123409],
   [(888889, 9578432160, 8975432160),
    (888890, 9678543201, 8976543201),
    (888899, 9678543210, 8976543210),
    (888989, 9678543120, 8976543120),
    (889889, 9678541320, 8976541320),
    (898889, 9678514320, 8976514320),
    (988889, 9678154320, 8976154320)]⟩,
  ⟨9, [0,1,2,3,5,8,9],
   [4591208,4891520,4209158,4120895,4912085,4518920,4915208,6298310,4859120,4251890,6108932,4952108,
    6382910,4089125,4520918,6291083,6829103,3108539,4125908,6381290,6109382,6910832,4092158,4825190,
    4208915,6801293,6310982,6908123,6129830,3398105,4089251,3801359,4218590,6123980,3981035,4208951,
    6310829,6293108,3985310,6089312,4852910,6102398,4215089,4190528,3850139,6098132,6803912,3359810,
    3318059,3803159,3580319,4512098,6239180,3105389,6831290,3058139,9590213,4829051,6018392,6091238,
    6981023,3158093,4592081,6328190,6820931,4082195,6130982,4128905,3930518,6831209,3350819,6391802,
    4809215,3085931,3093815,6012839,1395182,2035892,3539801,4085129,4518209,2832059,2238590,3598130,
    4120859,1139582,2230598,3109853,4258091,1532189,1813529,1829315,1281539,3158390],
   [5283019,5301982,5298301,5230198,3810259,3528109,5802319,3108529,3981052,5019832,3152809,5982301,
    3851029,3125980,3298510,5301829,3980125,5023189,1938025,1390825,5329801,3985102,3280519,3801295,
    3598120,3015982,1082935,1329058,3120859,1890235,1085923,5028319,2350189,1092385,2018953,1823905,
    3512980,3810592,3529810,3102985,3098152,1039285,5302189,3205819,3958210,1593082,1382095,5198302,
    3051829,1923085,5830219,1390582,3218059,1892305,2985130,5298013,1905832,2059318,1235089,1059382,
    1598230,1032859,1023598,5893012,1538092,3298105,2518903,5013298,3921580,1380295,2358901,1802953,
    5019283,2938051,5208931,1859302,2158930,1230895,3182590,3108592,1352890,1289305,3129805,8901523,
    1532089,1035928,1508932,2310985,1205983,1805239,5192830,8351092,2385109,1920385,2850193,1052389],
   []⟩,
  ⟨9, [0,1,2,4,5,8,9],
   [6840129,6984012,6401829,6401298,6298401,5152908,5901528,5890152,6401982,6019842,5091582,5528901,
    5189025,5905218,2204589,6428019,2420598,5219058,5058291,5125890,5892501,3810459,5905182,5590218,
    6280419,5901852,5928015,5289150,6084129,5052198,5580912,3841059,5192085,2289045,5192850,1952814,
    5089215,5805921,1928154,5509128,2948205,6940182,5215908,5210895,5285091,2924058,1481952,6429801,
    6198042,6910428,2892405,1895124,6098412,5259081,2405928,3984105,1519482,2598204,5590182,5190825,
    6804129,5091258,6412980,2542098,3459810,6840912,1894521,6012984,5859210,3498015,3041985,6041829,
    2048592,5250198,2049258,2854209,1294185,5201985,5281059,1928451,5985012,6042198,1824159,5801259,
    1159482,2082459,2452890,6429810,9209514,1912458,1129458,5589012,1529148,1154829],
   [2401598,2894015,2940158,4209815,1490852,4598120,2014598,1829504,4215980,1085294,4812059,4981205,
    2018945,1490528,5901842,1524890,1098452,1528094,1952804,4985210,4582109,8205194,2104958,2491085,
    8945021,1504982,5428901,4809152,5241908,4821590,4520981,1495208,4098521,1950428,2890145,8209451,
    2015894,4195280,2089415,1285049,1049852,8194502,5024918,1920854,8152094,8241950,4205819,4180952,
    2045198,4852190,5042891,1248590,5218904,1850294,8201954,8210495,1908245,5892401,5901428,1845920,
    1928054,4095128,4809251,8905142,8219045,2158940,2589014,1549082,8152904,9105482,2051984,2540189,
    4509812,1890524,2941805,5129048,1928504,8459021,4820519,4912085,4529180,8205941,1240589,1284950,
    1498502,8420915,4519208,1948520],
   []⟩,
  ⟨9, [0,1,3,4,5,8,9],
   [6319408,2530498,2895304,6408931,6943018,6194308,6890431,6389140,6401893,6413908,6843190,2350894,
    6940138,6394018,2589034,6091348,2305498,1839415,6941308,6413089,6409318,2493508,2348950,6843901,
    1915843,1594183,6138490,2054938,1458391,5830951,6340918,6184093,6439081,2503948,5319805,6340189,
    6089341,2938504,6018943,6809134,6184930,5593801,6931840,2893054,2389450,5583091,6084319,5831590,
    6431098,2930584,1543981,5059831,2489053,1593418,2803594,6903418,6483901,2854903,5805931,6814390,
    1435918,1384591,6401938,6094813,2345098,6049138,9451930,9490315,5358019,6389401,9043195,6901483,
    2543089,1158493,2549380,2893045,4840915,5195380,4904851,5583190,6098143,1983145,5819530,5093518,
    2039458,2845093,5805193,4089541,5319058,6093184,1391854,2954380,6193840,4184509,1413895,1134598],
   [3841059,3984105,1839405,3410598,3598410,1583940,3105984,3159840,1840593,1459083,3180459,1905843,
    3104589,1908435,3418059,8945130,1390845,3098145,1938540,3014859,3140985,1943805,3459801,1843950,
    1594083,1435908,1408593,8453910,8135094,3498015,8451309,8109453,3801945,1839045,1835940,1540983,
    3859410,3480159,3405981,1940853,8134905,8495130,1493058,8094351,3180594,3594801,8394510,8510493,
    3985410,3018495,3810549,3401589,1934580,3198405,3409851,3891045,1094835,1903485,3019458,1308954,
    3401895,3084159,8193450,8310945,1054893,3598041,3015948,8491350,8435190,3048519,4809135,4930185,
    4098315,8359014,4518093,1354809,4891305,4319580,3804159,4095183,1083945,3584901,4850913,3450981,
    3015894,4935108,3105489,3851094,8519340,1038549,3081945,1435980,1085394,3804915,3109548],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group22_ok : group22.all check = true := by decide +kernel

private def group23 : List Row := [
  ⟨9, [0,2,3,4,5,8,9],
   [6409832,6340982,6283409,6298340,6340829,6834092,6938240,6829403,6094382,6804329,3348509,6382940,
    6980432,3834950,3508349,6082439,6294083,6439082,6824390,3853049,3349850,6428309,6243980,3503498,
    6098243,6940823,6809342,3083495,4209845,3985034,5230895,6832409,3034589,6983024,6403982,5823095,
    6480392,9349205,3509834,6934802,3895304,1593482,6324098,6408239,6932840,3380549,1584932,3498530,
    6043829,6498032,3538094,3350984,9320594,9592403,6390824,6840239,6248093,3358049,3803954,6408293,
    1492358,3053489,9234905,6328490,3495803,6329840,3038495,6342089,3430859,5530289,5958302,5208593,
    9203459,5920835,1932458,5930258,4824059,9094532,6492830,5308952,6048329,5853209,1348592,4982405,
    1925348,1435289,4485902,6098234,6803249,1943258,9209534,1329584,5023859,6483209,6248930,4495820,
    4509824,3543098],
   [2403895,2594038,3520849,2589403,2405983,3248509,2058943,3985024,3852049,2403589,2940385,2439058,
    3250984,3498520,2045893,2840593,3085249,2403958,3249850,3824950,2034598,3245098,8230459,3509284,
    4320985,2039458,2398405,2584390,3982450,8302495,2540398,3509824,3492850,3528049,2834059,3280549,
    2459803,3495208,3520984,2389045,3458029,2340859,4098235,8023495,8045932,2943058,3409852,3849520,
    2539840,3985240,2895403,8039524,4583209,2345089,3924580,3805492,8034952,2435890,8592304,2394508,
    3802549,3098524,2930458,2083945,8459230,2954803,2340598,2809453,3850249,4820395,2348905,2905348,
    9238045,3802945,3294805,3908254,4389205,3052498,8249305,5809432,3098254,2398045,2509438,4093285,
    3209854,4582039,2058934,2549380,3084952,4295380,5480932,4290583,2045839],
   []⟩,
  ⟨9, [1,2,3,4,5,8,9],
   [5321859,5283195,5321985,5598231,4852149,5259831,5829315,5532819,5258319,6294138,6841329,6983412,
    5923185,4985124,5231598,5813259,5981325,4498512,6298341,6813429,5315982,6139842,6429183,5213895,
    5239815,3541389,5832159,5593182,6981342,6412938,6419832,5329581,4951284,5312958,5239185,5958132,
    5831952,6341982,5219853,6928413,5582931,4152489,6438129,2529834,5235981,6842913,5198532,5391285,
    4851249,5583219,5958321,5159283,6283941,3941583,4895124,6391428,4214985,2345928,6419823,2392485,
    5382591,6412398,5852931,5895321,5581932,6418329,4251489,6134829,6192438,3145893,5325189,2432589,
    4185249,4512849,5359812,5182935,9592341,5259318,4859421,5853129,3381495,5891325,2429538,2428359,
    3895413,4258914,2329548,2243598,4594182,6423981,2234958,9253194,9129543,2854293,2254983],
   [3412859,2134598,4852139,2531489,4385219,2453198,2314985,4398521,1238945,1845923,2913458,4239851,
    3854129,1392458,2893145,1492385,1923845,2345981,3841259,4213985,4521398,2894315,2895341,1924583,
    2431895,8295134,2315948,1459238,3941285,1839524,2341598,1248593,2431958,1389245,4951238,4351829,
    3598412,2345918,8495123,1593482,2318459,8135294,2943158,4215389,4512839,1392584,1849352,4382951,
    5324198,4238519,5928431,2853491,1594238,1854923,8134952,4285391,4985213,4893215,2193485,5198342,
    5423189,1534928,8152349,4235198,1583942,2351894,3285941,2159384,4851392,8249135,1235984,5983214,
    2319485,8534912,1493825,3421985,4923518,2198345,2384591,4289153,8423951,8514923,2594183,1358492,
    1245389,3841295,1529438,3152948,8149523,1425938,8194352,4325981,8293145,1352984,1458239,1529483,
    1824395,1953428,1234598],
   []⟩,
  ⟨9, [0,1,2,3,6,8,9],
   [4620198,4201896,4896201,4962018,4260189,4689021,4201968,4968201,4820619,4018926,4892061,4189206,
    4206981,4602189,4296018,3910386,4289601,4069218,3936810,4021869,7320981,4682901,3318690,7098231,
    4980261,3368910,4906821,7823091,4012698,4920186,3691083,7831902,4206198,4629018,7082319,2820369,
    3981063,4890621,7809231,2296803,3816390,2208369,3138096,3693810,3139680,3863109,3903618,7283190,
    4021986,4062891,9123906,3813960,7198023,9239016,2286039,4680219,4061928,4192608,7290831,3890136,
    2968023,7982301,3369081,3180963,3689310,3960318,4082196,1681392,2928036,4290618,3806391,3103869,
    2209683,3369810,1912638,7830291,3689130,3896103,7928301,9063921,4286019,9013269,2620893,2983206,
    4612908,4681920,3069183,3861093,3189360,3810936,3809613,1931628,1928613,2238069,1296183,1629813,
    7280319],
   [2180369,3862910,2803169,2036819,2398016,3910862,3628910,2168039,3296108,2801396,3129680,3681290,
    2698103,3108962,3210986,1603928,3961028,3982610,6398120,2369801,6209813,3108296,1869023,2983016,
    3296810,3968210,6203981,2016983,3109628,6180923,3689120,2039681,3621098,1239068,1092638,3912086,
    2108369,6198203,3291068,8396012,3961082,3892160,3190826,6819203,2698301,3812690,3086291,6132098,
    1602398,2318069,1389062,3682091,6092381,3260918,2380196,1032986,1308926,1638290,3091682,6120389,
    6839210,1209386,6328091,1082396,1690238,6319802,3826190,3810296,3928106,3286109,2039861,1086923,
    2196803,3891602,2630981,3012968,1826093,3289610,3098216,6810923,9210368,2301689,6921083,3126908,
    1269803,6308192,1908326,6012839,1320896,1923608,1260893,2801963,6209831,3029186,1386029],
   []⟩,
  ⟨9, [0,1,2,4,6,8,9],
   [5610892,5089162,5162908,5890612,5609128,5861092,5912860,5926108,7249810,5286190,5290816,5618902,
    5891260,5129086,5901628,3894106,3140896,2648029,5210968,5298610,7108249,5261890,3419086,7948102,
    5102986,5962810,5690281,9014296,5016892,5621089,2498602,9901642,5908126,7128094,3168940,7814920,
    5169802,7801294,2986402,3914086,5896120,5628910,9429016,2804629,2860249,5190862,7098214,5819026,
    7841902,2648209,9619042,5169028,5806912,3916480,7149280,2426809,5819602,5960128,7014829,3089416,
    5968012,5216089,7810942,3610498,7290148,3081946,1264891,5602918,7108429,3419068,9402691,7914802,
    5168290,5082196,1641928,3049186,7421089,5091862,2842609,5218906,1612489,9296410,7214980,5601289,
    5910682,5621098,1296148,1981426,1964812,5186209,2840269,2206489,9190426,1624918,1462189,1129486],
   [4268019,4820169,4698201,4206819,4982016,4280196,4680219,1892064,4206981,4801269,4269801,4620981,
    1890246,4982601,4208169,4018629,4826019,4186209,4802196,4619820,1869204,1206894,1048926,4062819,
    2198604,1492608,2046198,4182069,1920684,4926801,1608924,4201698,4029681,4062189,4019862,4618209,
    4801629,1209846,4298061,1260498,1649208,1902648,6189402,4980612,1026948,1896024,6401982,8642091,
    8261940,1962048,2498016,1692480,8042961,1240689,2601849,1894260,1648920,4862019,2849601,6280149,
    1986024,1280964,2810649,6401928,9048162,8096421,8416920,6420198,6289401,1892046,1028496,8241609,
    4680192,2698410,4980126,6120984,1096842,1896420,1248906,4296801,4612098,4021986,1409682,1860924,
    6429180,1492860,6249810,9820614,1498602,8946012,1420689,4960812,2184609,1049628,1926480,1298640,
    1240698],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group23_ok : group23.all check = true := by decide +kernel

private def group24 : List Row := [
  ⟨9, [0,1,3,4,6,8,9],
   [7301498,5698310,2803649,7983014,4840169,5683109,2649803,7301849,2680394,5169830,7013489,5310986,
    2803964,2648039,9149306,1143986,4019846,9631904,2480369,5831069,1938416,1891346,2036984,7830149,
    1934168,4408169,5136809,7843019,9493016,7819304,7498301,2964803,1168943,1418396,1394681,9469031,
    4198406,5981306,7301984,2068349,2968034,9316904,9016394,1194368,9901634,1841693,4814906,9031946,
    1916843,5196830,5368109,4640819,1341869,5380916,9093164,9460319,4814069,7380149,5139680,1689314,
    9319046,9904316,5836190,7103489,4906814,4806941,1941386,1839641,7931048,9134906,4984601,5869310,
    5680913,7801493,5130869,7319840,2849603,5398016,2698304,5639810,7304819,9304961,1914836,1943861,
    9103649,5106938,5391680,7184039,7014893,5306981,2380694,4198064,7930841,4406819,1694381,4481690,
    1134698,1138469,1136498],
   [3649108,3610948,1403698,3891064,3496108,1893406,3864910,1690438,1934068,3148960,1840396,4380169,
    1869403,3106498,1394086,3109648,3861490,1089436,1068943,3461089,1486903,3610894,3906148,4368019,
    1340689,6390418,4301986,1403869,3489610,1469038,1409386,4630189,1684039,1839046,4396801,1369840,
    3164890,3961048,3096814,1698403,3149086,1406938,3091468,3986410,3096148,1683940,3609418,3864109,
    4319806,3648910,3948106,3460891,4013689,6194038,4830169,6839401,6014398,3106849,8410963,3109684,
    6390184,8049163,6098431,3810946,1843690,6308941,1368490,1389046,3061984,4603198,8139640,6490318,
    1846039,1390846,4130986,1038694,4036819,1896304,3849061,4601938,3046198,1439806,3140968,1849360,
    3618094,1643809,3890461,1489360,1038496],
   []⟩,
  ⟨9, [0,2,3,4,6,8,9],
   [7930284,7849302,7893024,7328904,7302894,7490328,7309284,7048932,7239048,7243890,7890432,5823069,
    7483902,5230698,5283096,5296830,7904832,7289034,5968230,5230986,7032849,7284390,7803492,4620489,
    7340892,7092483,5982306,7320498,9203694,7903248,7930842,7892340,7089243,5306982,4986204,7428390,
    5698302,7832904,7902384,7839042,5209836,5093682,9369204,5286309,7490283,5326089,4602849,7483092,
    7843209,7849023,5062389,5803296,5609328,5280936,5329860,5932608,4642098,5098236,5962830,9269340,
    5389206,7028349,7028493,9049263,9093624,5629038,4802469,7349280,9039462,7342908,4806249,7830294,
    9236904,7489032,9430629,1348629,5068329,5829630,5390628,5023896,7208349,1634982,3986430,5026398,
    4942086,3036984,7248930,7820934,7432908,9493062,3063849,4896420,1849263,1238496,1629438],
   [2468039,2406839,2398406,2480369,2384069,2406983,2038469,2069843,2804639,2840396,2680439,2986403,
    2698043,3489620,2803469,2940683,3209648,3624908,3862490,2046839,2803946,2398640,3962048,3896204,
    2649803,3890624,3648920,2064389,3420968,2860439,2340698,2603849,3240896,4620389,2980346,2409863,
    3026498,2964038,3906824,3892640,3908246,3284960,2049683,2498603,3096248,3208496,3462809,3640928,
    2064983,3968024,2369840,3809624,3069284,2684309,8964023,2869403,3296480,2036984,3492860,2398064,
    3408926,2906438,2804693,3206948,3928640,6394820,2098463,4806239,3498260,3082694,3024986,2603489,
    2968340,8436209,8249603,9034268,6823049,8206349,8396042,3029468,4203986,4023869,4360829,6390284,
    2894036,2093846,2604398,6329804,2386940,2946803,2046398,2804396,3269048,2940836,2304689,2034869],
   []⟩,
  ⟨9, [1,2,3,4,6,8,9],
   [5631289,5896312,5963128,7813294,7948132,7831492,7349812,7314982,7294831,7483192,7481329,5316298,
    5312896,7329481,7298134,4218649,7493812,7829314,7981234,5931862,7831924,3968413,7149832,5862931,
    7319824,5386129,3461398,7248319,9132946,7182394,5861329,7812349,3489613,7348192,9391264,7983142,
    7134829,5629138,5612938,7928314,9136924,3146893,5318629,2698432,3418963,4469821,3194638,4892164,
    7128934,7398124,3683914,3143968,7829431,7381249,7132984,7281493,9162439,2629843,7984312,7391482,
    3941386,4821649,9269314,9923146,5196328,3891463,2483296,3914683,9139462,3869143,2643289,2932864,
    5361892,3841639,9219463,3368914,9314962,4146829,4621948,9642931,4682194,4219486,4468219,3963841,
    4268419,2429683,9324961,3689341,3639184,2628349,2639842,2968234,2286349,3649183,9961432,2263489,
    4481269,2236948],
   [1893246,3412896,1932468,1238946,1489236,3891642,3964128,1923486,2318649,3416298,1869324,1324698,
    1692348,4621839,3142968,3629148,3916428,2831496,1349286,4386219,2863149,1946823,3641289,4698321,
    1239648,3896412,1492386,2183649,3289641,2649831,6398421,1234896,4261389,4832196,4862319,4238619,
    3412689,8364291,3462918,2498316,8612943,1392648,1648923,4182639,3289164,1862394,3914268,8293641,
    4683219,1264938,1892634,2631849,2319864,3296148,4862931,2346819,1243869,1482693,1289436,4321698,
    3914628,2983641,6392841,6419823,1489326,1236948,4138269,8194263,2491683,1498623,8623491,2643198,
    3142689,2963814,2684319,6839412,3649182,2834916,6491283,2938164,1682439,2461389,4218963,2814369,
    4126938,3642891,9481263,4296813,1948236,1869243,1382946,4138629,6294183,1463928,2316984,4162389,
    1293468,1624938,3841296,1246389],
   []⟩,
  ⟨9, [0,1,2,5,6,8,9],
   [7512098,7821509,7982150,7152089,7198520,2680259,3156980,7520981,3815690,3569810,6610829,3098156,
    2802659,7951208,7815209,2568029,7209851,2820569,2205986,3806915,6286109,3081569,7819520,6961082,
    7985021,7215089,7915280,3109856,3956810,2026859,6120896,6829610,1561298,2028596,7205198,3968105,
    2296805,7895120,6108692,1915628,3851096,7850912,2605829,7852019,1859261,3681590,2069825,7821950,
    2208659,3569081,2802965,6628019,2986205,1651928,2265908,3698510,6280169,3586910,6102689,7082951,
    7590821,6089612,9910265,7520189,2025986,1685291,1618295,2982056,6126089,1915862,1892615,6096182,
    7519082,1862195,1268951,3581096,1851629,2068295,3518906,6821069,3150986,6182690,2289065,3801596,
    2825960,3985160,7829105,3910685,2690825,6689120,1621985,6826091,1165289,3516980,1261598,2258069],
   [2680159,2015869,2801659,2698015,1592608,2659801,2015986,1650928,5012698,2160859,1608952,1265908,
    1526089,2106598,1560892,1509268,1895260,1529860,5061298,1890652,1089625,8260915,2986105,8196052,
    1092865,2610589,8209615,2601985,2961058,1586290,8159062,1629058,5628901,8052619,5896102,2859610,
    5980162,2019856,2058169,5610298,2051896,8160592,2018965,1659208,6510829,1289560,2086519,1268590,
    1095628,2568019,5186902,1890526,8615920,2915608,5108926,2059186,5021689,2690815,1962085,1096582,
    5016928,1920568,8956120,5901862,1509628,5190682,1296085,2698051,2105689,5691208,2518690,2819065,
    9261850,1985602,8561902,9568120,1692085,5860129,2958061,6982150,1290865,1058692,2195806,1956802,
    6985210,1580926,1590862,8906521,2581609,6980152,1026598,2069581,1502689],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group24_ok : group24.all check = true := by decide +kernel

private def group25 : List Row := [
  ⟨9, [0,1,3,5,6,8,9],
   [6369108,6108936,6610893,6891063,7835019,6910638,7350198,6386910,6109368,6638910,6391086,6689103,
    7038519,6108693,2850369,2503869,6096138,2698503,6813690,7185039,6089316,7035189,6610389,6398610,
    9193506,6136908,6139860,4569018,6931068,6683190,6863910,6106983,6896103,1598163,7019853,2503986,
    1589613,6961083,4690518,7583019,9193056,2985036,4518906,6061389,4086951,6103698,6381960,4856901,
    6609381,9016935,7589301,1893561,6691038,2058369,6908631,2568039,1519638,6098163,7980351,4901658,
    1368915,1651983,6983106,7301958,6169803,6830916,1136859,9016593,6860913,1591836,1563189,2980653,
    1365918,1918563,7508319,1516893,6631089,9605931,9139506,2035986,1196385,1956318,9956013,6986013,
    6806139,1936581,1619583,6396180,6089361,1316985,1396518,7098153,1391568],
   [1603958,1589603,1596038,3681095,1890365,3659810,3810659,1065938,1895603,1605893,3160985,3856109,
    3098615,3591680,8561309,1638905,6510398,1936508,1659038,8130956,3815960,3568109,1059368,3985610,
    3809615,1390586,3608195,6893510,1539860,3981056,1865903,1063895,8960315,3106598,1560389,1906358,
    6531908,1389560,1580936,3109856,3961580,6351890,3615809,1960538,1589063,8306915,3960851,1058963,
    3569810,1930658,3805961,1908563,3859601,3601859,3916805,1086395,3159680,1650893,3098165,3816590,
    1869035,8963150,3086159,8531960,3156098,1065389,9135086,1950863,9103586,3015986,1903568,9036518,
    8310965,6518390,6195830,1685093,1906835,3591086,8613509,6853190,3689105,1956038,1896503,1560983,
    3801659,6581093,1095368,1590836,1836950,8091635,1035968],
   []⟩,
  ⟨9, [0,2,3,5,6,8,9],
   [1659328,7520398,7895203,7952038,1635892,7503928,1935628,1893562,1589632,1368592,1592863,1365928,
    1926358,6963820,1293658,7389520,7852390,9352069,1928563,9523690,1693285,4208965,9350926,9395206,
    1863295,1689352,9265093,9236950,4658920,1932586,6823960,6382690,9092536,7520893,6608239,1856932,
    1356298,1896325,1629385,9520936,9069352,6839260,1926835,1385962,7528903,6682039,1938652,4862095,
    7390528,7239508,1635298,9253906,6698203,6263980,1683925,1963582,4620985,6690832,6096283,9039265,
    1892635,7539028,6368209,6093826,9902356,1896352,7823590,9926053,4685920,1623598,3539068,4092658,
    9536920,6603982,1983265,6208693,7903528,9962350,6639802,1269358,1628935,3985306,1295638,3903685,
    9320956,9603529,6628903,4258609,4586092,6629380,4952860,1329685,6382096,4968250,7580923,6238906,
    1326895,4859602],
   [2850369,2685039,2503698,2698503,8630259,2039856,8963025,8035629,8605329,8259630,8326059,2503986,
    5306982,5298306,8596032,8530962,5823069,8529603,8309562,2503869,2036985,8395602,2568039,8603295,
    8296053,8960352,2596803,8560239,3098526,2580396,8023965,5230689,2608539,3968250,3852690,8359602,
    5693082,2380569,8065932,8293056,8536290,5380926,3926850,6590823,5806392,2390586,5928063,8305692,
    8023596,3952680,8329605,8952603,3268509,2083956,3526809,3098652,5829306,2685390,2569803,8236095,
    5930268,2689053,2805396,2396850,2650398,2803659,3509682,2958036,3509826,8609352,9638250,2985036,
    9085236,8526093,2539068,6298350,8062395,3295680,6582039,8369052,2053968,6058239,8936052,2986530,
    3865029,5206893,5629308,6538209,5028639,9280365,2609853,6253980,8603925,8590632,2350698,2583960,
    2956380],
   [(300000, 7149623580, 9410786532)]⟩,
  ⟨9, [1,2,3,5,6,8,9],
   [4521896,7539821,7523981,9215369,4695218,4952168,7382519,9152639,9395126,9125396,7398251,7538219,
    4852691,6681293,4869521,6126983,2835269,4689251,6698123,7819523,2583296,4892156,9512693,9139526,
    9651239,9216953,2532869,7953821,6812936,2985326,4528691,9293516,4289651,9521369,9153926,6936812,
    2352986,6213968,4251869,2968352,9396512,9692153,7982351,6238916,9125639,2569832,2698532,9391652,
    6213689,4926518,4251698,4965128,9652913,6268193,9295163,7815293,6182396,9126539,6129368,2823569,
    9651392,9253196,9513926,4619825,2359286,9539126,6982613,9192356,4691852,6169283,6812369,4952186,
    7582139,7398215,4285691,7198523,9236519,4928561,7351829,7512398,4692518,6162938,4916825,4125986,
    2298635,4892516,6281693,3136589,2835962,4126958,2258693,7523819,9639512,4652198,2562983,6693821,
    2326895,9361925,2368529,7895123,4182659,2895362,2238965],
   [1625893,1892365,1923658,1596238,1258963,1639258,2583169,1589623,1623985,2318569,1239685,1865923,
    8913265,1938625,1562398,5831629,2831596,1865239,1392586,1396528,8961532,2531869,2698315,2185369,
    8612935,1826395,1623859,1258936,8361295,1689235,2531986,5612983,2316859,1862593,2596831,1259368,
    1986523,8135692,1236895,8629153,1923865,2698531,8295361,1369285,8562931,5963182,1653928,1526389,
    2315986,8635912,8319562,2169385,1563892,8931652,5361829,1839526,1368592,1893652,1598623,1982635,
    2935816,2315698,8261593,1289563,1293685,8532691,8513629,9156283,1386952,2318596,8653291,2816539,
    9568123,2139856,3182596,2395681,1235698,5298361,2183569,8192653,8915632,5831296,1638529,1685923,
    3528169,5961823,9681523,5136892,5162938,1362859,8513296,1639825,3956182,8693125,2569183,1235968,
    2938561,5839612,1356982],
   []⟩,
  ⟨9, [0,1,4,5,6,8,9],
   [7810549,6401698,7498510,7105489,6940168,7985104,7510984,7149850,7051498,2604859,6894016,7548109,
    7510498,2486059,6896401,7489150,6401986,7851049,2680459,7805149,6619408,2649805,2604598,7541089,
    2604985,2860495,7981450,6648901,2045986,7894510,2498605,7109548,6164089,6016948,7501849,7981045,
    2598064,2980564,7150984,7014859,6461908,6140896,2905486,2490865,6406819,2058649,6189046,7489501,
    1851694,2805964,7459081,7045819,2659480,7849510,1458916,1549168,6941068,1158694,7914580,7950148,
    2645908,6640189,9456901,1695418,7814509,7185490,2590648,7950481,7458190,2460859,1849165,2946085,
    6964018,6604891,1489561,2540986,5801965,7059814,6046189,6680194,6091648,6406198,1648519,1168549,
    2068594,1194856,6906184,2698450,7801459,1486195],
   [1690548,1905486,6940158,6401598,6894015,1569048,6589401,1654908,8594061,1869504,8619405,8615940,
    1890456,4198056,4805691,1546890,1904568,1695408,1054896,8094165,1486905,1540968,4506981,8409561,
    1689054,1908654,4169805,8406195,8061945,4590816,8591604,1568904,1045698,1408956,1869540,4596801,
    4908516,1694058,1056948,8069541,8156490,1940586,1094568,8641095,1905648,6409158,8059416,8405916,
    6198540,1896450,1658940,6019458,1590468,8914605,8416509,1650489,4059186,8490615,8460951,6509418,
    8154069,1589460,1546098,4681059,6415098,8491560,1685490,4801695,8956410,1890465,1054689,4519086,
    6941850,8459061,1406958,4085196,1846905,1095486,4508196,1985046,4916805,8146590,1480695,5068194,
    6809451,8049615,1890645,9408165,1649580,1856409,5098461,1908465,5906841,8614059,4850691,1068459,
    1584609,1485960],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group25_ok : group25.all check = true := by decide +kernel

private def group26 : List Row := [
  ⟨9, [0,2,4,5,6,8,9],
   [7520948,7489520,7892054,6840269,7208954,7524890,7495208,7205498,5590268,5859026,7452098,6984026,
    5902856,5685902,1854962,7289450,7894250,7249085,9265940,6824069,7482950,7589204,7908452,7504829,
    7825094,7408592,5502689,7948520,7284590,6698402,7092485,5902685,7409852,1295684,7508294,1496528,
    6982604,9409265,7425890,5068592,5590682,7950842,7259048,1294865,1549628,7048952,9426905,5695280,
    7952408,5058926,9640952,7489052,7845920,9265490,7584920,9460592,5925806,5650928,7025489,5562908,
    6680429,5069852,9429056,7592804,9629540,7092845,5506892,9450629,9290546,5659280,5695028,7584092,
    1564298,7452890,5502896,7845209,1642895,7520984,7058924,3895460,6098246,9024569,9264509,3094685,
    5589026,9046259,1529684,3084965,5658290,3408695,6064289,5506928,7089425,1285649,9960425,1428569],
   [2640589,2860459,2604598,2986405,2046859,2684059,2598640,2460598,2064589,2896045,2408659,2964058,
    2804569,2045896,2586049,2456089,4820965,2960485,2698405,2049865,2604985,4862095,2489605,2806459,
    2405968,2068459,2659840,2845609,5428906,2680495,2968045,2596804,5689240,2046598,2840695,4859620,
    2984605,2098645,4598206,8205694,2589460,2604859,2085964,5890426,4625809,8946205,2460985,2059846,
    5402896,5864902,4829605,5489026,5046928,8594620,4926805,8546092,5689042,4829065,9542608,5028469,
    5904286,5802946,8602594,4506298,8096425,4986520,2605894,2908465,5406892,9658420,9846052,4965820,
    2468095,4096285,2456980,2058649,8402569,9065482,4980526,8560249,4920568,5942806,4082596,5298460,
    6892405,9254068,2089645,2495806,5802694,2048695,5086942,6890425,9260584,5098426,4620985,2406598,
    4562980,4029856,2048569],
   []⟩,
  ⟨9, [1,2,4,5,6,8,9],
   [5859162,5685912,5612958,5862915,5659128,5561298,5591682,9514269,5915862,5129658,7549812,5691285,
    9429516,7981254,7528149,5298615,7512984,5286159,5165892,6698412,9154296,6269841,6684129,6412698,
    6418269,9426951,7598124,9694512,5162985,6198426,5628915,5912685,6841269,5516892,5156289,5591268,
    9569412,9694152,6284196,9156942,5981625,9241695,5615289,5861529,5895126,9125964,5162859,7581492,
    5528961,9169542,9425169,5596812,9159426,7812549,5261598,9451629,5158692,9412965,9245916,3415896,
    5891256,9965124,5192865,9259641,2685429,5562981,9294165,5182596,6421986,2426859,5152689,6682941,
    5298156,2498652,5529618,7851942,3954186,9542196,9459216,5916258,6412869,5965821,2254689,9142569,
    5215869,5589126,5589261,3896154,5125869,7485129,7518429,2852694,7851924,7218495,5195862,2645289,
    2926485,2264859],
   [1695248,1526948,1952468,1869524,1524896,1895264,1489526,1268954,1549268,1528694,2164859,1652489,
    8621594,4685219,4569821,1892546,4198526,1524689,4698251,8459216,5946128,4582196,1896524,8645921,
    1648952,8592461,2841659,2458619,5461298,8942165,5642918,4826951,1852694,1649528,4951826,8594216,
    1945286,1629854,1258946,5612894,5418962,8214659,1285694,2961458,2648159,2496158,8921645,1956248,
    2849615,8654291,4625198,2581649,2148596,1689254,1924568,1952684,4982516,5894162,4986521,2461859,
    8541926,1968254,8459162,1928546,1964852,5846291,2149865,5984612,6528419,8165492,5641892,1542689,
    1546289,8246591,1489652,1586924,1892456,8152649,4569182,8462195,8916254,8951642,1249685,1425968,
    5169428,5816924,9645182,1829465,4861259,9284615,1659248,1946582,1598642,2465198,2198564,1548296],
   []⟩,
  ⟨9, [0,3,4,5,6,8,9],
   [7893504,7350498,7935048,6843906,7508934,7039854,7304958,7850349,7985034,7503498,7589304,6680943,
    7053894,6938406,1895436,7034895,6906438,7593048,6096843,7098534,6439086,1589436,7548903,7950384,
    7930458,6904386,6840693,6639840,7834950,6390684,7389045,7049358,6384069,7530948,7304589,6863940,
    7483509,6906483,6486930,7045893,1869543,5983506,6908643,6368409,1936845,7549038,6809436,1493568,
    9436590,6409368,7890354,7384905,9459306,6634098,7095384,6894063,7508493,5830569,5539806,6638490,
    6398640,6069384,9306594,7509834,5305896,7835904,9390546,1643589,7504938,1689345,5695803,6430896,
    7593084,5598306,6640398,6693480,5095368,7435098,9093645,1594836,1468359,4469850,9394065,1864935,
    7943058,1695843,1893654,5806359,1496835,6340869,9095643,5658930,1693458,1983645,1483569,1348569],
   [3849560,3560984,3609854,3584960,3098564,3856094,3956480,3608495,3680954,3495680,3456809,3549608,
    3964850,3685490,3490658,6854390,6843905,3806954,3568094,3980645,3064895,3594806,3659084,6094385,
    6584093,6438590,3485609,3654908,3809456,6840593,3906584,6905843,3946805,3948650,3086495,5834069,
    3659804,6584903,3894560,3069584,6859043,3498056,3590864,3864509,4035986,8403659,8034965,3640985,
    3084569,3805694,3654980,8340695,6594038,4309856,3648095,5380496,3469058,3609485,4098356,3056498,
    6940853,5936804,3860459,3809645,8406593,5849306,3059864,6395840,5304698,4659830,8409536,3095648,
    3865940,6349058,3805946,5980346,3496850,3598640,3596084,8430596,4083695,5648309,4395806,6958340,
    4536980,3460958,3609548,4805963,5438609,6435890,5896043,4930568,8406359,3590846,3485096,5843690,
    5480693,3084659],
   []⟩,
  ⟨9, [1,3,4,5,6,8,9],
   [6894136,6941386,6413896,6389416,6168943,6841693,6916843,6694183,6869413,6134896,5863159,7381549,
    7518349,6689134,6416983,7835149,7549813,5631985,6691348,6139468,9341956,6683941,6698413,5631859,
    6349168,7813549,5983165,6941863,6893416,7534981,7195834,7981354,7349851,6164938,5835961,6493168,
    6418693,6938641,6849361,7513984,5596831,6439816,6634918,7183459,4519486,7935184,6168439,6896341,
    6891364,9564319,6491638,6913486,6489613,6946831,6861943,5816395,6438196,2986534,2348569,9963541,
    9396154,6614389,7814593,9149653,7851349,7134859,7951483,4849156,7351498,5831659,6684913,6389164,
    2956348,5968135,9359461,6618439,4548961,2683549,2953684,6346918,2536498,6918634,9945136,9954316,
    2568934,6931846,6638491,4816459,5139658,7584391,2849563,4851496,2836549,2489635],
   [3864159,3614598,3986145,1895463,1456893,3641859,1394568,4698351,4835196,1689543,3596148,4516983,
    1368945,1645893,3598614,4385169,1458963,3461598,3859641,3964815,4893516,3148965,3614895,8615934,
    1543896,4369851,3489615,3416859,1694358,4531698,1546938,1639458,1954638,1469538,1463895,3964185,
    1943586,3815964,3648591,3164895,1934658,1569843,1689345,4683951,3145986,3916458,3164589,1645389,
    8635491,1896435,6951843,1438956,1389645,3485961,4869351,1385694,3196485,3168594,6134985,3984615,
    1548693,4359186,4953816,3649815,3641985,3894165,3459861,6481935,8945631,4351896,1589436,6489135,
    1583694,6358914,6519438,1859364,9165834,6413598,6941853,1854936,9548163,1965438,4159863,1685943,
    1594683,3184659,6493185,3951648,9634158,5483619,1935648,3984561,3685914,5819364,3918456,3691458,
    1345689,6139854,1398645],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group26_ok : group26.all check = true := by decide +kernel

private def group27 : List Row := [
  ⟨9, [2,3,4,5,6,8,9],
   [6842396,5328596,5596832,6968423,7853924,7385294,5683259,6426983,5832965,6698243,6984236,7924853,
    7548392,7495238,5693285,5856329,7852493,7534928,7935284,7392548,7489523,7849532,6842639,5329856,
    7259384,7523984,6396824,6423698,7938524,7483952,5563298,7392485,5639285,4964825,5328569,5253896,
    7952438,6684392,5832659,7539248,5698532,6268439,7528493,4825649,5985326,7532849,7283945,5295638,
    4258964,4592684,6834269,5285963,6982643,7289534,5568932,5583629,5389256,7524839,7295483,5832956,
    4896254,6839246,5639852,7239548,6482369,7953248,5638259,5965238,4249658,7392854,7825439,4496852,
    5925683,4864952,7459832,5635982,5862935,5269853,4264589,6689342,7923854,5632895,7894235,9395264,
    4249586,3654893,5932568,3549638,3853964,4258649,4649285,5529863,3345869],
   [2643859,2438569,2845369,4598623,2436985,4962385,2453689,4862539,2384596,2698453,2863459,2369845,
    4625398,4825963,2543896,2986543,4386259,2859643,3485269,4623895,4239658,2694385,2536849,2468359,
    2854396,4582639,2456398,3852496,3896452,4839625,4985623,4623589,8493625,5832649,3852964,2985463,
    5349862,2564389,2984536,8459362,3698254,3968452,2548639,2569834,2345698,2438956,4638295,4986235,
    4256389,5482936,2384659,4523869,2398645,3452698,4389562,6935842,2698543,8563924,4285396,4592638,
    4268593,3689452,3942856,4856923,5694328,3269845,4295683,6284359,2685439,3925684,8963425,5248369,
    5369284,2465983,8432695,4836592,3452986,5392864,3524869,2936458,4385962,4523698,2459836,4529386,
    4352689,3968542,3459268,3952648,2945683,8952364,4259683,2968453,3956428,2968354,6329854,2436598,
    2548963,2394568,2458396,4692583,3498265],
   []⟩,
  ⟨9, [0,1,2,3,7,8,9],
   [4897102,4971028,4710298,4102978,4289710,3801397,3879013,4128907,3890137,3013987,3380197,3139807,
    4729108,4108729,4910872,3198073,4071289,2870923,4907128,3387901,3301798,2092873,3019783,4298107,
    3039187,3780139,2739280,3987103,3810379,2073928,3980317,8390812,4790182,3907813,4827910,3978130,
    3039871,3103897,2290738,3391087,2387290,8813902,8132980,4910287,8319802,8981032,2078392,3718039,
    4712890,4029718,8281093,2972803,2902387,1738192,2392078,2782930,2028937,3387019,8298310,8803192,
    8019382,3037918,8901283,2903782,2329780,4108972,2873290,1197238,8928301,2370928,4128790,3073981,
    9701923,4972108,3831907,4701289,1291873,1782913,2087293,2278309,2837092,2280793,2937820,2092378,
    1921738,1183972,4871029,2298730,1289173,1179328,1712839,2729308,1913827,1127398,2083927,2730289,
    1821973,1123789,2032987,2082739,8139028,1327918,2309872,2297380,8890123,1829731,1127839,1293178,
    1397182],
   [3798012,3801297,3012987,3980127,3129807,3297801,3279018,3780291,3019872,3029187,3198027,2739081,
    2190873,2873901,7802391,3021978,7328091,2809137,3078129,7392081,3902817,7029831,3879201,3197082,
    2780913,2871390,7023981,3820719,7831902,3807921,3082197,7190238,3172980,3801972,3218907,7398201,
    7081923,3901278,7089321,3012879,9082713,3017298,7139028,3728901,1298370,2739810,3019728,7290381,
    2870193,2913780,3970182,3972018,8290713,7913802,3198702,7238019,3720189,3297180,3201789,8037291,
    3781209,7301829,7918023,7320918,1807293,2103987,1937802,1239870,1980723,7930128,2783901,3208971,
    2017389,1729308,2387019,1098237,7289031,8713029,1392780,2398170,3079821,7098132,7018392,9702138,
    7982103,2138709,1982730,9283170,3971082,1327098,1703829,3928107,3718290,7180239,3890172,1987032,
    7021398,7321908,9310287,1207839],
   []⟩,
  ⟨9, [0,1,2,4,7,8,9],
   [5789120,5791208,5217890,5209178,5891720,5720918,5917208,5178920,5092187,5872091,5912078,5189207,
    5908721,5172908,5270891,5921870,3897401,3701894,5120897,5089721,5218970,5187290,3470198,5709218,
    5208917,5089172,3974018,3897014,5218709,5728190,3704189,5091278,5897021,5891702,5892170,3987041,
    5287910,5190872,3748901,1812749,3198704,3014798,5912780,3401978,3870149,3074918,2940287,2249087,
    8918042,1798214,5120789,5708291,9029471,9149027,1724981,9194702,8819204,1481297,5208791,5789021,
    5120978,9279041,2894027,3819740,5721809,2980427,5982710,8482901,8842019,2279480,5729108,3470189,
    8012984,1178294,1179824,3189470,2728094,5972081,1249781,2972840,2248079,5071982,9190472,8901428,
    1812497,3907841,1918427,1429718,3014789,1742981,3749081,1124789],
   [4810279,4281079,4798102,4981027,4279810,4127980,4810792,4102987,4782109,4801729,4081297,4978120,
    4928107,4298017,4980172,4810927,4120879,4792810,4129807,4108279,7841092,4297801,4098127,7298410,
    7129840,4712980,1082974,4102798,4978012,7140982,1908274,2087941,4109872,4278109,4801297,8197420,
    4180729,7809241,1820974,2490178,1748209,2901487,2178904,1824907,1097482,2419087,7182940,7089412,
    4218079,7124098,1902784,2790814,1908724,1982470,4972801,7410892,4098712,8204197,8470921,1089724,
    7281094,4198072,7891240,1284970,7142908,4809127,4108729,7029148,2487901,4817209,1872409,7402819,
    9142870,1908247,1207984,2901847,1729048,1809247,7291084,2784091,7429801,4178209,2849017,4987210,
    8724019,1249780,4780291,1092487,1472890,1048972],
   []⟩,
  ⟨9, [0,1,3,4,7,8,9],
   [5317980,8109843,8843910,5813097,8108394,5179830,8384109,5309817,5098137,8941083,5981307,5130987,
    5180793,5793180,8498103,8438910,5803917,5931780,8104983,8910834,5780931,5178309,5807391,8139408,
    8394810,8391084,8910348,2087934,2490387,5918037,4871049,5391807,2349078,8108439,8481093,5908713,
    5738190,5378019,5731809,8439801,8013849,8103948,8934108,8109384,8410398,5039781,5183970,5013987,
    4104789,4840179,8938104,2903478,2784903,8984310,2789340,8091384,9193047,2037894,5739810,8941038,
    5801739,2783490,8419083,5138097,8809134,5170938,8380914,2490873,1874193,5780319,1341789,8810439,
    9093471,5738019,5319087,1197438,5017398,1738941,2834907,2780394,5701893,4741098,8140839,2974830,
    1473981,2789403,2389704,8943018],
   [4731089,4170839,4387109,1739840,1980473,7401983,4371098,1784093,4987310,1804739,1873940,1798403,
    4398710,4710389,8107394,4837019,7340198,8139470,1409873,1840793,1984703,7389401,7843019,3047198,
    1794380,4897130,1978043,4108739,1780943,8413790,8370914,4813709,3041789,1407839,7139408,3890471,
    1394708,4701893,1940387,1437980,1079843,1098473,4103879,7408319,4870193,4970138,3017894,8107934,
    1804397,7983401,1908437,4189703,4973810,8140937,1478039,8379104,8743901,8704139,7014389,1394078,
    1783409,4317089,7031984,1943780,3198704,8470913,1834079,1398740,4708913,1390847,4398071,1703984,
    4139780,8917034,3041897,1973804,7418390,7894013,4308971,1490387,7403891,4038971,1840739,9487301,
    7140398,4180793,7914038,3470198,4307891,1084973,1908743,4189730,1340879,4701389],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group27_ok : group27.all check = true := by decide +kernel

private def group28 : List Row := [
  ⟨9, [0,2,3,4,7,8,9],
   [8802439,8498023,8024839,8380249,8204983,8239804,8840239,3307498,8248039,8023489,8982034,1847329,
    3890734,8029843,3073498,1732984,3897304,8980423,1834729,3349708,8028349,5983720,8098243,1498732,
    8398402,5372098,1834972,9234790,3907348,8408329,8402389,1782349,5723980,5897230,1984732,3034897,
    5872039,8240839,8042398,3470398,3489073,8294803,9072394,8820934,1829374,5329870,8983204,9249730,
    1783294,8348029,8803429,8843920,9207349,5972830,3397048,8324089,5823970,8382409,1948327,1974832,
    8280439,9907234,3734908,5270983,3973084,1738492,1743829,8028493,8802493,3309847,8023894,5723098,
    3304879,4748290,1297384,1497832,1839247,3087394,8348209,1873249,5287309,5098723,8089342,1849237,
    1894723,4704928,1978243,5720893,4970248,3430897,1239874,4824079,8029834,3940837,1348279,4297084,
    3974038,4927084,1273894,1283947,1284973],
   [2839407,2840793,2907843,2387940,2394087,2438790,3702894,3897024,3027498,2079483,7409328,2784390,
    2407983,3970248,3702489,3289704,2790438,2473908,2390847,3029748,2438907,3489072,7932840,8470239,
    2974083,7294308,3024879,7328940,2743809,3980724,7342908,2834097,3249078,8023974,2908473,3207489,
    2793840,2098437,2780943,2809347,2394780,3072849,2407839,7093248,2743098,3498702,3487029,2789043,
    8947023,3270894,3980472,3902748,3084927,2847309,3028794,2790834,2309478,7894032,3072489,3490287,
    7240938,2408937,2480397,7908234,7049382,2847930,7309284,2983407,8024397,2894307,3904728,2739480,
    2078934,2098743,7893042,8439720,2390784,3049827,3208497,3274908,7802943,2083479,4983027,4203987,
    3740298,8709324,2084793,2047389],
   []⟩,
  ⟨9, [1,2,3,4,7,8,9],
   [8489123,8391248,8912384,8248913,8124938,8892134,8149238,8921348,8238491,2327984,3897413,8184923,
    8839214,3413897,3974138,2793284,8912843,3389741,3741839,8384912,2432978,2479328,2293487,8213984,
    2948732,3418973,8128493,8421389,8349128,3197438,2379284,8491283,2324879,2329847,8214389,3978413,
    8843912,8392148,9123749,8439218,5821739,3741398,8291384,8819423,8348921,8283914,2987342,8492381,
    2834972,2347892,2382794,8843291,8134892,2798324,8128934,9712349,2934287,8239184,2279348,9931274,
    2923487,2342789,2934728,8312894,8238941,2874329,3941873,8231849,2329478,3847139,2972834,3471938,
    2834927,8849213,2847293,9721934,2984732,9391724,8942138,2479832,8139482,3749183,9492173,2287349,
    2372489,9197243,5187392,9412397,2297843,4489271,2839247,2738294,4127489,3384791,2284379,2894372,
    5971328,2379248],
   [2849317,2893147,2318497,2931478,7981342,3741298,2879134,3897412,2831794,2317948,2479318,2134987,
    7439812,2847931,2943178,2791384,3412789,2794318,7813942,7281394,3289741,2794831,7342981,1748239,
    2483179,7428139,2834917,7942813,8274913,7813429,2349781,3974128,2917834,1982374,7298134,1823974,
    8739214,3142897,3294187,2913847,3792418,2498317,3891742,7429831,3124789,2783491,2431897,3241879,
    7381429,1239784,2978314,7183924,2187934,1834972,8249713,2931487,7319842,3429718,1972834,3298471,
    8921347,7324198,7328419,2378149,7983412,7819432,8379124,1738924,7839124,8213974,2138497,3924178,
    8137492,2143897,7439281,2987431,2347891,2493187,2179834,8197423,2431798,3148279,9243817,3879124,
    8932471,4982173,3427189,1842379,1928374,2189437,2134798,2948317,2439178,8912734,1274398],
   []⟩,
  ⟨9, [0,1,2,5,7,8,9],
   [6871029,6710829,6987102,6108729,6012987,6129870,6701298,3758019,6298710,3580179,6970812,6807129,
    6102879,3801597,6728109,3719805,3598071,6089712,2572908,3801759,6810972,2908725,6107289,2758902,
    6098127,3085719,6109782,2895702,2890275,6180729,2907258,8198502,2927085,2597028,3180597,6129807,
    2289075,2257890,1791582,6829710,2082975,6798012,6810279,3701985,2570298,6297810,6872109,6081792,
    3805971,3781059,1125978,8529081,3978015,2259708,6908172,3975801,2290578,6281097,1795281,8250918,
    8905812,9590712,2072589,2928750,6087129,8820591,2207598,1528197,6109278,6172890,6921087,9901275,
    2059278,3158079,6127908,6871092,1825791,2890527,9129057,1815297,3179580,2589720,8192850,8829501,
    1791258,6792801,6072819,1129785,2709582,6812097,1182795,8290185,2879025,1579182,2502897,1571289,
    3917508],
   [5720198,5897201,5201897,5972018,5270189,5789021,5702189,5021978,2870591,2705918,2190758,2718905,
    2897015,5289701,5208971,2890175,2701598,2709158,5790218,5987021,2195870,2958701,2871905,5072198,
    5920718,1025987,5701982,5198702,1258097,2907518,5027891,7598120,1820579,1579802,5192078,7120985,
    2187059,5018927,5219870,1957820,2917058,1805792,5970182,5872019,2158970,2017598,2981705,5189207,
    5201879,5098271,2750891,5829701,2907581,2915708,1570982,5287901,1975280,2891570,1509827,8057219,
    7158209,8250719,1527809,2807195,8905721,8719502,1970258,1582790,2018759,2710589,7821950,1098257,
    1580297,7820915,1092875,8701295,1529780,5918270,1925870,1798025,5819207,2085197,1509872,2597081,
    8250917,1028579,1795802,2071589,5071298,9170528,2051987,8752901,1278950,1279085,7819052,1725089,
    1287509],
   []⟩,
  ⟨9, [0,1,3,5,7,8,9],
   [6789130,6317890,6913087,6109378,6791308,4708915,6879310,6310798,4915708,6093178,6731089,6378910,
    4891570,6130987,4890715,6307918,4159870,6138790,6089317,9071935,9359071,6713908,6970318,6931078,
    9370591,9905731,6137098,6893071,9357901,6918370,2078953,9901573,6873190,9957013,6389107,8850931,
    4587109,1815793,6319078,6897130,6139708,9790135,9057193,6903718,6071893,8908531,4975810,8530981,
    6879031,1713598,1387159,8503891,1159783,1813975,4759018,9053791,2507398,4705891,6391708,1783951,
    6910783,2853907,4709158,6781390,4958710,2395087,1157839,9970135,4795108,6908137,4987510,4871950,
    4508917,2739508,2509387,1318795,4598710,1173598,4198705,1983517,6189307,2837590,6791038,8150983,
    1195783,2953078,6719083,4905871,1183795,1351879,1537891,1835719,6038719,2790853,1358791,1971853,
    1137895],
   [3810579,3015987,3798015,3159807,3801597,3780159,3981057,5301987,5798301,3805719,5830197,3805971,
    3518079,3051879,3107859,3058791,3579810,1753980,5938017,3598107,5301798,5783019,5879031,3071985,
    1095837,1830795,3980571,3807195,7389501,7035189,7019853,7501389,3981705,3197805,1539807,5180739,
    8753109,1785093,1809753,3790185,8935107,1859037,5308197,5801379,7805139,5398170,8351079,1795380,
    3507981,5017398,5987013,7013589,8507913,5097813,1780953,3817059,5893017,1398507,3580791,1978305,
    1037895,7835019,3809175,5370819,3015879,3907815,5793810,9075318,7159083,1387950,1908375,8537109,
    5390187,8513097,1839507,7953801,3197580,7590381,1387905,3780519,8915307,3195807,3078591,3701895,
    7950138,9075831,9731805,8753190,1837905,7185039,1730589,3857910,1783059,1378095,5318790,1308597],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group28_ok : group28.all check = true := by decide +kernel

private def group29 : List Row := [
  ⟨9, [0,2,3,5,7,8,9],
   [8530298,8503289,8835029,8983502,6793082,6829307,8350289,6930782,3798503,6807932,6978230,8895302,
    6237809,8302859,3503987,6328790,6823097,6079382,6287930,6809237,6830927,6738092,8985023,6297380,
    6709832,3805379,9235790,6098237,6073829,9059273,6790832,6308297,3578039,6782309,8028359,6923780,
    6273098,4589702,4728905,6032987,8832509,4209785,6790328,6082973,3039857,6380729,4890572,6098732,
    6892307,3785039,9590273,6398027,8309528,9359720,3793508,6328079,1823795,8985032,1235987,8025839,
    6937802,3879503,6923807,8350982,1958327,8850392,4892075,3850379,6827390,4258907,6230978,1329578,
    6873209,6087293,9729053,3508379,6329807,3035978,3935807,6972830,9237509,3903758,3375809,1279358,
    3895037,6308972,1832957,3807539,6283970,3083597],
   [3852079,3502987,3820579,3507829,2905738,3798502,3250798,8750329,3985027,3982507,2957038,2890753,
    3580279,3285079,2703598,3850297,2389750,8975032,2570893,3798520,3025879,3857029,2589703,2895073,
    3502879,2057893,2875903,3208579,3520987,3578029,3057289,2897035,2938750,3985270,8957302,3205789,
    2790538,2893570,3879502,2037598,2038975,3052798,5702389,2758903,3978052,2075389,2750938,5230789,
    9582073,2508793,7023589,3795028,2539078,2580973,3758092,7085293,8509732,3780259,2507938,9028375,
    8052739,2370589,7920385,2537089,8597230,5270839,2387095,9038725,2078953,2590387,8950372,3972805,
    2935708,2890573,3279508,2905873,7028935,2958730,2870395,3570298,5239807,8302759,3850972,3920857,
    8253709,3892750,9870253,2589730,3570982,5938207,2780593,3087952,5297380,3209857,7295083,2035798,
    2950378],
   []⟩,
  ⟨9, [1,2,3,5,7,8,9],
   [8531892,8529318,8318952,8892531,8893152,8352918,8325189,8931528,8853291,8195328,8289513,8918532,
    8528931,8389125,9259713,8912853,9257139,8985312,8513928,2293578,8189352,9251379,8319258,8391852,
    6783129,8913285,8153892,9137259,8285931,6839712,9712593,6718329,3785193,8315892,9597123,8253198,
    9125973,6712398,8593128,2297358,8851392,8859132,8258913,9513972,6398712,9725913,8983152,3981537,
    3138579,9152793,9139725,8192538,8328519,2953728,3978153,8928351,8931258,4512789,8135289,8523198,
    8591283,3783519,3398571,8138925,3513987,8513892,2938725,8892513,6831729,2873592,6319728,9593712,
    4285179,8512938,8185392,4912578,9391257,2875329,8952318,4197528,2375928,3519378,2328795,2827593,
    8823951,4915872,3397158,6817293,3395781,9971532,2798532,8928531,2295378,2397285,2732895,2279835,
    2753892],
   [2935718,2897135,2917358,2731895,2895731,2759318,1798325,1823795,1359827,1982357,1832597,2189735,
    2597318,2357189,2731958,2713598,1978235,1283597,1237985,2973158,3815279,2318975,7825193,3798152,
    2573189,3579812,1379582,2893571,3578129,2951378,1925837,2891753,1832759,3297851,7839521,1958327,
    7953821,2753198,1587923,3185297,2893715,3198572,3192785,3918527,3781295,1589237,2789531,1238957,
    7521839,1823579,2589713,2351978,7952381,2875931,1235798,3781529,7983215,1839275,1957823,1593827,
    1239587,1523897,2973518,3285179,1325987,2871539,8532917,8927513,7358129,3782519,8752931,8793152,
    2518793,1598273,8729153,1827359,2859137,2913587,2571398,7523981,3972185,8925317,1527983,1723895,
    1859372,3175289,1598237,3185927,7219385,2593871,5718329,2157938,2751389,3258719,3519827,9381752,
    1879352,1287935,1387952],
   []⟩,
  ⟨9, [0,1,4,5,7,8,9],
   [5879051,5790581,5587901,5058791,8198054,5901857,5580197,8509814,2705948,8805194,5189057,8154809,
    5051987,5905781,8980514,8150894,5518790,5958017,2490875,2578904,5890517,8810954,8149508,5915807,
    8095184,8085149,2759048,8154980,2905478,5095817,8948105,2097548,5785091,6401789,8495108,2048957,
    8051498,8945810,5519078,5157890,2475908,5019587,2498705,8451089,5978501,2570894,8498510,2594087,
    8915084,8809541,2879045,5518907,8108945,8510489,1845179,6497018,8489150,6910748,2708594,6704891,
    5579081,8519804,1184579,1981574,2490758,5950871,8501849,2875904,8540981,8850419,8598014,5507819,
    1791584,2807549,2957048,2945087,2890457,8981504,1987154,2874509,5190578,5185097,2709854,2048975,
    6740891,1187954,8985041,6914708,1918745,1471895,1179458],
   [4759810,4581097,4715980,1805497,1798054,4981570,4578109,7410589,4157980,4109857,5487901,8509471,
    1549807,1980457,4079815,5049187,4815709,4108579,1784509,1948057,4598170,5479018,1504987,1054879,
    1950847,4798105,1497850,1580794,4857109,1579480,4985710,8914750,8471950,5789401,1840579,1847950,
    4810597,4098157,4781059,4510978,5790418,4791085,8950471,1508794,1540879,8491507,1879504,4517809,
    1954087,7984105,4907185,1078945,1798540,1584079,1087954,4908715,1478059,4850971,1945780,5041987,
    4781950,1854790,4759180,4195807,5904178,1940587,4179850,4105798,4971580,8197450,4157089,8475019,
    1495087,1790548,1098745,5174908,8940715,5189740,1597480,8017945,4081759,4570918,5780194,1405987,
    7084159,8597104,7105498,1057498,1074589,1095874],
   []⟩,
  ⟨9, [0,2,4,5,7,8,9],
   [6840279,8520498,6798402,6784029,6402987,8502489,8852049,8204859,6407829,6948027,6479802,8985204,
    1827954,6029487,6804297,8204985,3705498,3570489,6042879,6802794,6294807,9459072,6824079,8549820,
    5720895,6029874,6940782,1849527,6987402,3895704,1527894,9245790,9594072,9074925,8048529,5897025,
    1794852,9079425,6024798,6497280,9095742,6082497,8450289,6028749,8892054,1948752,1492785,5907258,
    5708952,8452098,8245089,9725490,8495208,5702589,9470925,5890572,6874902,9725904,3497850,6298074,
    5572098,9457902,8820495,9542970,3798504,6480729,8520984,9902745,6729480,1728594,1285479,3980547,
    5972085,5872509,6907482,9579240,9407592,8582049,9905724,6207498,8509428,9792405,1852479,5792850,
    6298047,1495827,1247598,6074829,1529487,6980247,1879542],
   [2789405,4207985,4820795,4579820,2894057,4792580,4598207,2940578,2890745,2907458,8520497,4209857,
    2745908,2740895,4582097,2759048,2078945,8720954,2897405,2589470,2407895,4905827,8795204,2904587,
    2790458,2094578,7420589,4725980,4059872,4258097,2748590,2458907,4809725,2578940,2974058,2594708,
    4582079,4758209,2079458,7840592,2470895,8495720,2708945,2957408,4802975,4095782,2740589,7892540,
    4528790,2945708,2059487,4279805,4807925,8950724,8254970,5809274,9408527,8972504,9257840,2789045,
    2405798,5742098,4085297,4879052,4705928,9728405,9458270,8497205,4097825,8970254,8592704,2904785,
    2587904,2459078,5724089,4205798,4098275,8527094,2489570,2450897,7584920,2590487,4287905,2984705,
    4287059,9058724,5790248,2574098,2705498,2748095,2409587,4052978,5297084,2489057,2840597,4509827,
    2580947],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group29_ok : group29.all check = true := by decide +kernel

private def group30 : List Row := [
  ⟨9, [1,2,4,5,7,8,9],
   [8519248,8492518,8248951,8925148,8521489,8251894,8895124,8951248,8189524,5217598,8514892,8452198,
    8894251,8948512,5598721,6871429,5912578,5872195,9274159,5185927,5192785,8245189,9297415,5791258,
    9741295,6712849,9412975,5592178,8524918,5725891,5587912,9471259,8951428,8892541,5219758,6187429,
    8485219,5875912,8815492,5215978,8824519,5789152,8518294,6418729,8291548,9129574,5258917,9957142,
    6847129,9417592,9712954,5891527,9571942,5289571,5829175,5927158,8945218,9125749,9254197,9471295,
    5721589,8924815,8819524,5895271,5957281,5189257,6714289,2487295,9415279,6741829,5879215,6197842,
    8214985,3745819,9294751,8491285,2952874,5592817,5728195,5782915,8152489,3578419,3819475,8549281,
    8492851,2587924,6478291,2248597,5218795,6428719,2245879,3817459,2942578,2258479],
   [1824957,1798524,1852497,1578249,1549827,1957824,1527984,1985247,4512987,1482579,4785129,1827549,
    1982457,1254987,1795284,4851279,1285497,1825794,1984527,1258479,1798245,2891475,1849752,1752849,
    1279548,1497852,8745921,4978512,2579418,2489175,8951742,1582794,1495827,1875492,2758914,5927184,
    2175948,1479825,1259784,4821579,2417985,1452978,4581729,8492517,1529874,1254798,1952784,8275194,
    4158297,5427918,8915724,8172954,1245879,1784259,8917254,1754892,2147598,1792584,1958274,1247958,
    2791458,4179582,8257491,8251749,2198475,4298157,2148957,2187495,8792451,1725498,5791428,2451978,
    5719824,4128579,1978524,9842571,5972841,4598271,5218974,1429587,4982751,1945278,4195278,1725984,
    5917842,1254879,2759184,1754829,2758941,7594281,4281795,1547982,1495782,2419758,1489527,1287549],
   []⟩,
  ⟨9, [0,3,4,5,7,8,9],
   [8830549,8483509,8498350,8509834,6930487,6789304,8350984,8548309,8983054,6093487,6904837,8835049,
    6837904,6487930,8504983,6308947,6834790,6893047,1584379,8349850,1598437,8984530,6879340,8950834,
    6308794,1795843,8398054,6793084,8054839,8580349,6483097,8843059,6908374,6348079,6894307,6309478,
    6084937,1834597,8083954,8304589,8380495,8453098,8058394,6934708,6390874,9735940,8549380,1783945,
    8095483,8035984,1453987,6493780,4809745,1579843,8805439,8304958,1834579,6347908,9593704,6097348,
    9934075,6984370,4470589,8938504,6730894,1597834,6804379,8809354,5879305,8305849,6973048,6049378,
    9537094,6840973,8034895,1937845,8903485,1754983,6738094,5830597,6470893,1478953,6890734,5573980,
    1435879,1759348,8453809,1738954,5395807,1738495,8504398,1957438,5785930,1347598,1394875,1349875],
   [3758049,7894035,3049875,3870549,7589403,7940358,3987054,3805749,7403598,3054987,3048759,3780459,
    3957804,3704589,3498057,3075498,8349750,7958403,3579804,3598704,3480579,8374950,7403985,7054398,
    8497350,8350497,4873059,4735980,4587309,3578049,7583940,7438905,3795804,8507934,7940583,8735094,
    3057849,7590843,8053974,3405879,3540789,4098735,4378095,8347509,3908574,7389540,4395780,3754980,
    8450973,4859730,3495708,3075984,3570894,7935840,3078945,3780594,3890457,8975340,7354089,7094385,
    7308954,3905784,4958370,3087954,4379805,8359704,8705493,8340975,3098547,3950478,7358904,8054739,
    5873094,8430759,3890574,3057948,7954308,8079534,7304985,7493805,8409573,7043958,3795480,3897045,
    3495087,5804937,3754098,7980453,8937450,4370985,4859037,4537890,8794350,4398057,4859370],
   []⟩,
  ⟨9, [1,3,4,5,7,8,9],
   [8389514,8513894,8495138,8891354,8138954,8854913,8913485,5781935,8391548,8951483,8149538,8589134,
    8935148,5837915,5795831,5598317,9457319,8938514,5318795,8491385,5759183,9459731,6731489,2578934,
    8913854,5783159,2895734,5831795,5918375,5793581,8915438,5315987,8485913,9345971,5839751,9597341,
    9319475,9394715,5179385,9473195,9713945,5385791,2549378,8851394,9941735,2357948,8354891,8895143,
    5591837,9351749,8159348,8493851,2953748,5178359,9431579,5857931,8514839,8135894,9439571,5831957,
    8358914,9149573,5931875,6734891,5137958,6749138,6473918,5185739,8514983,9193754,5983175,5317598,
    9459713,2739584,4489175,6189374,2745893,2375489,8149385,4175498,4498517,8534918,2438975,5817395,
    2394587,5957831,5193857,6734198,2493785,9734195,9395174,5398571,4571849,9547913,4485179,2835947],
   [1839457,1845793,1783945,3741598,1794583,1458397,1384597,3874159,1978453,7159843,1957843,3897415,
    8951347,1845379,3415978,1397845,1459783,1547839,1784539,8495137,8513794,3741985,3415789,1945837,
    3174598,1589437,7843519,8937145,8379514,1984357,1543978,3589741,1837945,7451983,4571389,8751394,
    1879543,3941587,1478593,1379854,4895713,1345987,4539718,3981745,3471859,3147589,3487159,1578943,
    1398547,3189457,7514839,3594178,1584793,3458719,8135479,1857394,4351789,1537984,3541897,8739154,
    5874391,1934857,1593487,4753891,4389715,3417985,7958134,1938475,5139784,7538419,3975418,1437859,
    8375194,1435798,5813974,1385947,7548391,1894735,7539841,9731584,8715394,3458791,3985741,5194387,
    8917534,8491375,4871593,1398475,5948317,8931457,3594187,1854793,5379481,5183974,3784519,4731598,
    1394587,3148795,3978451,3487915,1374589],
   []⟩,
  ⟨9, [2,3,4,5,7,8,9],
   [8532498,8895324,8953248,6832974,6748329,8523489,8248953,8495238,8324958,6832749,8352489,6983274,
    8389524,8852394,8234895,6974832,8925348,8498532,6849732,8489253,6497382,6483729,8948523,8523894,
    8253498,8592348,8349852,8892534,8285349,6973824,6329847,6324789,8238594,8893245,8325984,6829473,
    8854923,8834952,6874329,6798324,8358492,6348972,8985234,5972385,5597283,9724593,3584973,6497832,
    6987342,6327498,8549238,5729835,8849325,8923485,6473289,8283945,6379482,9257439,8382495,8453982,
    9734259,8534928,8328954,8925384,3784539,8492835,9425973,5237598,9945723,6283749,6982347,6873492,
    8234985,9947235,9594372,6749382,8493285,5872359,4548792,3493875,9295437,6394872,6839742,8932854,
    8543928,3935478,8859234,3735489,3387549,3548937,4879245,3439758,3859734,9257394,8392548,6823479,
    3543897],
   [2743895,2897435,2974358,2459738,3527489,2378945,3852749,2437958,2934578,3752498,2945738,3785249,
    2597348,2435897,3498527,2793458,2589473,2473589,3257498,3895274,3498752,3574289,7859243,2894537,
    2957438,3879524,7398425,3857429,3274859,7584293,2893745,3582479,7842359,7825943,7924385,2537894,
    3854279,3749852,2543798,7492583,3952784,2495378,3524987,8249573,2389457,3248579,7258493,7942835,
    2759483,2458973,2579438,3275984,2594738,2745983,3789254,2438795,2897543,2439578,7429835,7495823,
    3987524,2784593,3928574,2849375,4758932,7349285,2943857,2384579,2357948,8495723,3254789,7529384,
    2473895,4928573,8594273,2794538,8397425,7928453,3294875,8324597,8472359,3289547,3974285,4795238,
    4852739,2387594,4597283,7438592,2957348,2348597,2378459,7348952,4928375,3948275,7859432,7594328,
    9238547,2357849],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group30_ok : group30.all check = true := by decide +kernel

private def group31 : List Row := [
  ⟨9, [0,1,2,6,7,8,9],
   [3876901,3190876,3719086,3901876,3769018,3687190,7812970,7098712,7129780,3708691,3790186,7781920,
    7087291,7291870,3918760,3671908,7970812,3197086,7809127,7709812,7127908,3690781,7917280,7278091,
    3867910,3096718,7192807,7280971,7871290,3198670,3019876,2867029,7190278,7708129,7812709,7781092,
    3768901,3681970,3169807,7279180,7907128,2967802,7829170,3908617,7128709,8860219,7210897,3078196,
    7718902,3619078,3986710,2729860,7092781,7971028,2082976,3801967,7289071,7182790,7807291,3709681,
    9910726,1286719,8608219,3871096,2928076,3968107,7982170,7091728,2289670,1298716,7870192,7820917,
    7971082,2869270,7172809,2872960,7092187,8896120,7980712,2298607,1827196,3861790,7207918,9976012,
    7271980,1286917,1781269,1972681,2678290,2608972,2960827,1691287,2768209,8081296,7120879,7790812,
    9709621,1927618,1279168,1681729,1621978,1671892],
   [6870219,6218709,6987021,6702189,6120879,2976801,2678019,6781209,2198670,7912860,2768091,6209871,
    2809716,6271809,2968170,2801976,6217089,6192708,2691780,2780196,2760819,6807921,2816079,7092681,
    7260891,2180976,7619280,6098217,6972180,2819670,2681709,2079816,6178029,7126809,6027189,2608197,
    2917806,7908612,7086129,2097861,6210987,2670981,2167809,7809162,6018972,2179860,2861790,1702896,
    6182079,6827019,6701298,2981067,6728109,2719086,1967028,2076981,8297016,6298701,8970216,1986702,
    7601928,2607891,6892071,2608719,6127980,9817062,1028796,6170892,6918720,6021897,1972608,2980167,
    1268790,1298607,9721608,1897026,2180697,1897260,2098716,2718960,2806791,6190782,1702986,6709812,
    8092671,1287069,1689072,2198067,8760921,2601987,2981706,2078196,6279801,6789201,2801679,7189026,
    1026879,2816709,2961078,7986120,1029786,6072198,6107289],
   []⟩,
  ⟨9, [0,1,3,6,7,8,9],
   [4701698,4897016,7873019,7301987,4970168,7987301,4706891,4017689,4869701,7730198,4198706,4687019,
    7301879,4670189,4019876,7708319,4967018,4170698,8369810,4701869,4890176,7031789,7798301,8610839,
    8396180,8913680,7870319,4689071,4701986,7380197,8360981,7730819,8136089,4197068,2937680,4891706,
    4819670,8089613,4987061,7973801,8906831,7013879,7930187,7301798,1681973,8398106,8861093,8109836,
    2807396,9379601,8689130,9017693,8891063,7713089,4689710,7037981,9763901,8310896,4069718,8681039,
    7178309,1867139,8061398,4016987,4970681,7189307,2386790,2379068,1179638,2807369,8938610,4897601,
    2396807,2938067,2680937,4907186,8813906,2908673,1971863,9637190,8839016,8863910,4719806,1698731,
    8961830,1789316,8391860,2890637,7791803,8361098,1619783,2876930,8806193,4980176,8389061,4709186],
   [3879601,3896017,3960187,6317908,3817960,3619087,6173908,3601987,6038917,6891730,6089173,3796081,
    6137890,6791038,3190867,6709138,6318790,3189607,6730891,7031986,7968031,3681790,3608791,6903178,
    1673980,1986703,3960817,6789013,1609873,7698301,7301689,3096187,7806319,6913708,3178960,7683019,
    3876190,6791308,6179038,6198370,6389710,3790681,1936870,7308169,3079618,1039876,6103897,6817390,
    3607918,3761980,3897601,3860179,7069831,1837069,1987360,3018967,7608319,3961780,6738910,6013798,
    3087961,3780196,6109783,6039178,6803971,6390187,6378091,1987036,6190783,6890371,1098736,1369870,
    1807693,6397108,6907318,1870936,3691078,6130978,6089713,8073619,3761908,6379180,7301896,7936180,
    1763089,3081679,1369078,1736809,6809713,3710869,7631980,1708936,1739806,3769810,7013689,1679830],
   []⟩,
  ⟨9, [0,2,3,6,7,8,9],
   [8803629,8628039,7923078,8680329,8369802,7307928,7732890,7789032,8036298,8062839,8603982,8982603,
    8836029,8029683,7792308,7328790,7890327,8398062,4607892,8028369,8360289,4296078,7078932,7309287,
    4602798,8629803,8283069,8039862,8802963,1632987,7390728,8980362,7038927,1768329,7230798,8036982,
    7932708,8298603,8368029,8396280,1893672,8829630,7378920,8032689,9239607,8690283,8386209,9276390,
    7302897,8803692,1987632,8293860,4897206,1837629,4260978,1326789,1732968,7289730,8083962,7897230,
    8960328,8860293,1367298,4029678,8380269,1798632,4908267,8326980,7902783,1769328,8028963,8263089,
    3089376,8289360,4806279,8698023,3306879,8069832,3690873,9672039,1698327,3089367,7208397,8068293,
    1629873,3976038,1627839,1392678,1693827,1963872,3903678,1629378,8026839,1678329],
   [2398076,2807693,2739806,2803976,7689230,2380769,7892306,2867903,2768390,2839076,2076983,7923068,
    2683907,3096287,7630928,6320987,2369807,2680793,3862790,2396870,8036297,2790386,2037869,7069328,
    2709683,2803769,6798230,2697380,2906837,2083697,3269078,7890632,3826907,3689027,2938760,7629308,
    2068379,7320698,8062973,3879062,3290687,2968037,7306892,8032796,3627890,2078396,3780962,7693208,
    2973680,2098736,3092678,8376029,8230769,2697803,2906873,2738609,8630279,3902687,2089376,2369087,
    2783069,7603298,2390768,6379820,6793820,8639702,2683970,3809627,2398067,6207839,2937806,2678930,
    6732089,3089267,3206987,8690732,2309678,6798302,7623089,2638079,3962807,6872093,2807639,2973068,
    9286703,3902786,2978603,7869320,8069732,7926380,2839607,2306987,2690378,3029687],
   []⟩,
  ⟨9, [1,2,3,6,7,8,9],
   [7823197,7798231,7982317,7832179,7319827,8291368,8368912,8639128,7327981,2729836,7238197,8391286,
    8362891,7278319,8913628,2698372,2736982,7937821,3687913,7821937,8289136,2768329,8392618,7879321,
    7793182,8631892,8891263,8628391,7983217,7321879,7981732,8926138,8319268,8628913,8163892,8316289,
    2837296,7239817,8839162,2376829,8128693,3813796,7298173,8861932,3179683,8893612,7273198,7923781,
    8892361,8129386,7389721,7182793,7372981,7398217,8291683,7793821,2297836,2689732,3689137,3976813,
    7397812,7827139,8368129,3138976,7723189,4976128,2287963,7719823,7813927,8936812,2368792,4196728,
    2798632,3637891,8239618,7812397,8286931,8619283,7381297,3183967,7832917,3713869,3186397,8289631,
    2369827,2289367,2726983,8816293],
   [2798136,2813697,2369817,2781369,2317986,2983176,2831796,2698317,2179836,2976831,2368179,7631982,
    1867239,2836971,2183679,7826319,2683197,3789162,2918367,2869731,2983716,3612978,3796218,7632819,
    2317698,1897623,7319826,7982631,1237869,2831679,2936817,3261897,3678912,7963281,2697813,6893721,
    7693182,7829631,2813976,7316982,3691278,3186297,1689723,2769318,3912678,3167928,2317869,2381697,
    1682739,3892167,3617892,2931786,3298617,2768193,1982673,2361798,3218796,7318296,2189376,1973268,
    7968312,6387219,3816279,3287691,2876319,2971683,7319628,7823691,2736981,8137629,6398721,2398167,
    3192867,1376289,2718639,2786913,3179682,1738692,1623978,2638179,2681739,2697183,8279316,2683791,
    2789316,3619827,1976382,3916872,6823719,3786291,7193682,8619732,2381976,2938761,1367298],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group31_ok : group31.all check = true := by decide +kernel

private def group32 : List Row := [
  ⟨9, [0,1,4,6,7,8,9],
   [5687910,5691087,5816790,5869107,5879610,5910867,5109678,5168790,5796108,5781690,5167908,5790816,
    5609187,5817960,5086917,5961087,5091786,2649807,5789160,2809764,5908176,8941680,2764980,8416809,
    5681790,5679108,5180967,8406981,5816907,5796180,2097864,5967810,2608479,5107986,8864091,2987604,
    8984061,8069841,5910687,8814069,5078169,2648097,7801497,2498760,8840916,1781946,9094761,8698140,
    5178960,8406198,5169078,8140698,7807914,9764901,5698107,2078694,7710498,5960781,5106879,7701489,
    2604978,2798604,8918406,5091768,5671098,5860917,8186094,1876914,7987041,1718964,8894016,5817690,
    2648790,7480719,5916780,9497061,9749061,1149786,2906847,9907614,5087961,5179086,9470619,1179684,
    2470896,1891647,2460789,7084719,1418976,1176498,1489716],
   [4801769,4768019,4780169,4769801,4198076,4980176,4018769,4801976,4698017,4180697,4978016,4697801,
    4801697,4017986,4068197,4076819,4187069,4019867,4806179,4986701,4706981,4971806,6017498,6478901,
    6014978,6749018,4819706,4170689,6701894,8409176,4761980,4780619,6890471,6490187,4176980,4817069,
    6074189,4097681,6187904,4981067,7468109,4198706,6189740,4709816,1469870,6049871,6789401,4681709,
    4978061,4810679,8607941,1089764,6840791,6019748,6891704,8764910,8407169,8197406,8419760,6470981,
    4016879,6704891,6847019,8091476,4987016,6904178,7018964,4870196,8914607,4701869,1740968,9867014,
    7941068,4167809,8416790,1897046,4768091,1098674,1609478,4918706,1089476,4069718,7498160,4719806,
    4087691,1784096,6489170,7401968,8610749,1467089,1467908],
   []⟩,
  ⟨9, [0,2,4,6,7,8,9],
   [5768920,5892076,5920768,5207896,5769208,5689702,5697028,5827690,5072968,5720896,5089276,7407928,
    7904278,8640289,7789402,5682970,5896720,5269870,7287904,9746092,5908276,7789240,8824069,9260794,
    8402689,8698402,5970286,9497260,7790428,5967082,5209768,5728096,7924087,9279460,5672098,8864029,
    7248790,9296074,9607942,9094627,7427908,7078924,7904782,7840792,5028967,9294760,5276098,5076829,
    5768290,7890274,5027689,3874906,7409287,9064972,7470289,5760982,7278940,3786904,5869720,5972086,
    9726409,7792804,9290674,9476920,7402978,5296708,5762098,1687924,5809672,5729860,3084769,7047289,
    5680729,9729064,3867094,7790482,9497602,3789460,1472896,7784902,9762490,1942678,5609872,1428679,
    3697480,8468092,1289467,5907826,5287069,1264879,3780496,1792846,5720689,3046879,1496728,1286497],
   [4860279,4786029,4798602,4602987,4680297,4628079,4260789,4602798,4029867,4968027,4296807,4986072,
    4982607,7640892,4067829,4279860,4769802,4802769,6498207,4026789,6240798,6820794,7890642,7864092,
    2678409,4086279,4602879,4798260,4807962,7906428,4928607,4267980,4807629,7289640,7064298,7408926,
    7894260,4280679,2869407,7429608,2967840,4962780,2476809,6748209,4609827,4798026,6940287,7629480,
    4627809,2796480,6794820,2846097,9487260,2946807,4928067,4062897,4620987,9082746,4872609,4280796,
    7460892,2468097,2904687,7894026,7264089,7604892,2986407,6207984,7296048,2409687,7492860,7248906,
    4790286,2974806,7902468,2980467,4876290,7864029,4796082,7648902,4082967,6482079,2096784,6879420,
    7806249,7890264,6028479,4867902,6089427,7624908,2467890,6720489,7829604,2679048,2409768,2084679,
    2608974,9840726,2684097],
   []⟩,
  ⟨9, [1,2,4,6,7,8,9],
   [8689241,8924618,8642891,8896421,8924186,7794812,7981247,8864291,8891642,8294168,5629178,8916248,
    8641928,8469218,9162749,8826941,8892164,5912678,8428691,9714629,5678912,8624198,9149627,7812947,
    7179482,5961278,8692418,2796284,8426918,8861924,8419268,5617892,8941682,5268917,9176294,9497261,
    8289461,8189426,2928647,9164279,9671492,9129467,8249186,7948127,9296174,7481927,5789126,9427619,
    7927814,2964287,8842196,9612479,7781294,9192647,5789612,5162798,9491762,7147982,3691748,9917462,
    5896127,8692184,2429786,8142698,9614972,9961472,7478192,8869412,8168942,8946218,7982417,9674291,
    2684792,7812974,8284619,9249167,5627891,9429716,2982764,2798642,3987461,8684921,8921648,5791268,
    2972468,9142976,2268794,2847926,8491826,7871429,3498716,3968471,7278194,2867492,5618972,3476819],
   [1872496,1698724,1724986,1687249,1249768,1976824,4268179,1982476,6842719,2961847,1762489,4812679,
    4679821,2819647,1249876,2978461,1824769,6872149,2786194,1768924,4681297,2948167,2784619,2781964,
    4627981,7469812,1489726,1728496,6982471,1972684,2796814,2164897,6824971,8692417,4678219,1768249,
    2618479,1684972,8417692,6724198,2864791,4169827,4286197,8426917,6247891,6987142,1894726,1967284,
    1692478,4816792,4186729,4281679,1497628,8241976,6721489,8791624,2641987,1248796,4817926,2846917,
    4127986,1724968,6197248,4928167,4798621,7691842,2614978,1289674,4297681,2648791,7684129,6941872,
    4679182,4768192,8476192,9461728,4681972,2798164,1497286,1829476,4261798,4178962,4612879,8921467,
    7492681,7641298,2796148,6947812,1246978,6928741,1462897,1492786,2671849,1479268,2786491,7296814,
    6891472,4279168,2498671,1246798],
   []⟩,
  ⟨9, [0,3,4,6,7,8,9],
   [8609843,8840639,5736980,8684039,7304789,5768390,7930478,8604398,8398406,5683790,8436809,5976830,
    5369780,7034798,5807936,8406983,7947038,7307948,8843960,8960843,8084369,5098367,8608439,5709683,
    7789304,8968430,8894603,5980736,5873096,5937680,8803694,8364089,7790438,5689370,5368907,8340968,
    5793806,7793048,5768309,5670983,8460398,8369840,5386970,8039684,5830697,8384609,7904378,8806943,
    7430789,8396408,1738469,4867049,1894673,5390876,8836409,8346809,8083649,5680937,5796830,9763490,
    9907634,5079386,8043869,5680973,8638940,8963840,1674389,8340689,7703894,5370986,5783069,5936087,
    7730498,4467089,4674098,5306879,7970483,1697384,1976348,5879036,7084793,1379468,4467908,4940687,
    5809367,8480936,1649873,1396874,1368974,1634789,1397486],
   [4703689,3760894,3789064,3907648,4687039,4670398,3879604,3607894,4873069,3890764,3906478,3497608,
    4736089,4987306,3790648,8403967,4038976,3649708,4073698,3067948,4306879,3768904,4370689,8409763,
    7036894,8604379,8976403,4897036,4698703,8963740,8043679,8796043,7930684,3479068,3089647,4068739,
    4970368,3894670,3476908,3687904,4830769,3046798,7304968,4389706,4063789,8739640,6438907,6479083,
    4870639,3904876,4706398,3876094,7890346,4706839,4863709,6790834,3079468,3490687,4087639,4397068,
    3609748,3906784,4308769,6749830,8907364,4096387,3890476,7304896,3047968,8076439,8640973,3684907,
    3678940,8943607,9786430,8609437,6937804,4978603,8369074,7034698,8964073,3490876,9478360,4693087,
    3697048,4876309,6038794,6798340,4038679,8034769,6387094,7603489,8460937,6097384,4037869,3476089,
    3407869],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group32_ok : group32.all check = true := by decide +kernel

private def group33 : List Row := [
  ⟨9, [1,3,4,6,7,8,9],
   [8941368,8894136,8869413,8413689,7834179,8691384,7798314,9617349,9349617,7483197,7314987,5816397,
    8649138,7381479,8913846,9196347,9473619,9164973,5938167,8689143,8613948,8986413,9479631,9634719,
    9196473,8961438,5986137,7783419,2368794,7431987,8846913,8891634,5839617,7378194,9341967,2836794,
    2498367,7437819,7794831,8491683,7418379,8614893,9397461,7983174,4871496,8684913,2637984,5879361,
    8948613,9346971,4716498,9741369,8936184,8698413,8894163,9367914,8143869,5813796,7798341,9319764,
    9639147,8614389,9461379,8639418,7319487,9967341,9176493,5136879,5681793,5698137,5379861,2968347,
    5796318,9314697,8146398,5396817,7849317,8846139,2739864,9619473,9196437,9163749,8916384,2964837,
    5169378,9467931,2947683,7918437,5931867,2843679,4468917,8148936,8964813,4196874,2349768,2683497,
    5768139,2497683,2348967],
   [3946178,3894617,1698743,1743869,3461798,1987436,1869743,3796418,4871369,3961478,3879641,1974683,
    3891467,1437698,1473986,3914768,1846973,4387169,3418967,3467918,4183769,3789461,4169837,3641897,
    3617948,1697438,6489371,1784396,4716983,1398476,6937184,3789146,6719348,4638719,3964187,3614789,
    1739468,1468973,3194678,4698371,3178964,1687493,3896147,1943768,3746189,3687941,1437689,1694387,
    4371689,1873946,3879416,8146937,1984673,3946817,1439867,3894761,4719386,3674189,3894176,3468791,
    4197368,3416978,6731894,8674913,1476893,3189764,4781639,1749683,3469178,1786943,1938476,1847693,
    9481637,3891647,1394876,3147698,3796841,1739846,7831964,4968317,6749381,6784913,6379148,6718934,
    3476198,7983641,1987463,4681973,1476389,1384769,3641978,1348769,1387694,3978641,4987316,1674398,
    7186394,1489637],
   []⟩,
  ⟨9, [2,3,4,6,7,8,9],
   [7479328,7893247,7932478,8642398,7847932,7789324,8426389,8423896,7327948,8864239,7328497,7832794,
    8264398,8896423,8389642,7794832,8694238,7493278,7948327,8243968,8842639,8236894,8398426,7829374,
    7879432,3638947,7732849,8243689,3947638,8394628,8638429,7924837,3396748,8428963,8624893,8364289,
    9623974,7748392,8894362,8423698,8486239,8936428,7478932,3497368,7937284,8368924,8238649,7324789,
    8362894,8289436,7378249,3649738,5387269,8962348,7873492,7934728,8684923,7324897,9624739,3849763,
    8436982,7382974,9236479,7742839,7872943,7942387,7439278,9364972,8249836,7478293,7329874,9432769,
    8943826,9726394,8362498,7489732,7283794,9497362,8462893,8489623,3984376,9976324,4972468,7294387,
    9347692,8289463,9492637,7249378,7327849,4867924,3463897,3637849,3346789],
   [2843679,2984367,2798436,2369847,2467983,2684379,2483697,2946837,2836947,2378469,2794683,2679843,
    2843796,3729648,3647289,3267894,3896472,2839467,3764928,2978643,3478926,2637984,7932864,2783946,
    7948326,3479268,2796843,3792648,2864397,3249687,3926478,7846932,3647892,2379684,2436798,2986437,
    3472968,7632849,3649278,8276439,2836479,2439786,2849637,7329468,3692478,7468329,2368497,3796284,
    3289764,7293486,7649832,2479836,2698347,3964872,3264798,2463789,2347968,7286493,7683294,6839724,
    3746298,2963847,8762439,3789246,7364982,2834697,7482936,3294786,2497863,2978436,3874962,8423796,
    8473926,8437269,3498726,3296874,2678493,3762489,2367849,2479368,3968472,2497368,7286934,7832469,
    9276438,2739864,2486379,7684932,2837964,2934876,2398674,2694387,8372946,2784963,3496728,2349678],
   []⟩,
  ⟨9, [0,1,5,6,7,8,9],
   [6761098,6976108,6897610,6610897,6109768,6768910,6701689,6617089,6789160,7158709,7570189,7097581,
    6891760,6609178,7705819,6170896,6106897,6910876,6079168,6167908,7987051,6089716,7508719,2970658,
    6916078,6716890,2897065,6891607,2658970,7580971,6689701,2976580,7051879,7197058,2756809,6607891,
    7071589,6709618,7815097,6670918,2068975,8518960,2870695,6796108,2560789,6108967,6867109,2957086,
    8198650,8865091,2589670,8915680,7501897,2657098,6091678,9095761,1678195,2708695,6760891,6068791,
    6176089,2609857,8086159,6678910,7185709,8501986,8168905,2906587,8816509,6908716,9790165,8159860,
    6710986,6607189,1967581,7859170,2087965,1981765,8156089,8561908,8896501,8185096,1968517,1876951,
    9569107,6908761,9507691,7981570,1587196,2706985,7150978,8091685,7071859,7517098,1198567,8861059,
    1971685,8596810,1571698],
   [6109758,5601987,6758910,5860197,6579108,6107589,5798601,6510897,6897105,6150798,6710589,6791058,
    6175890,5017986,6589170,5698017,5601798,7086519,7165089,5801679,5980167,6057891,6105879,7518609,
    6570918,5987601,5916078,7096158,7158960,7650189,7089651,6197508,5798160,6895710,7508961,5196087,
    6071598,6057918,7605189,6015789,7860519,7058169,5609817,1876509,5769801,1976085,7650819,7156809,
    6910758,7096581,6108795,1089765,5180679,1957608,1987560,7061589,7681950,1879650,7605891,1609587,
    1860975,7915608,1856079,1598760,5918607,7160958,6175908,7980615,7689015,7015968,5791860,1895607,
    7069815,8609751,8765091,8590671,6891075,7516089,1659870,7609518,7158096,6719805,6051897,1670589,
    7615809,8701965,7196508,1607895,6079185,1568709,7810695,1896057,5068917,1650897,7581609,8795061,
    9786510,7961508,1678905,7859160,1905876,7590168,1068795,1568097,6501879,1875906,9016587,6019785],
   [(0, 2134987650, 1432987650),
    (111111, 1239786540, 8321796540),
    (800000, 2349187650, 9421387650),
    (900000, 2034198765, 5431298760),
    (990000, 2349108765, 5431928760),
    (999000, 2349810765, 5431982760),
    (999900, 2349871065, 5431987260),
    (999990, 2349876105, 5431987620),
    (999999, 2034567891, 9431876502)]⟩,
  ⟨9, [0,2,5,6,7,8,9],
   [6268079,6082679,6826079,6678209,6607982,7578920,7892570,6098267,6079826,6807629,6296807,6982607,
    7795208,6860279,6802796,6798062,6627809,7257890,7920758,7592078,6968027,7752089,6680279,6260789,
    7089257,6069782,7895720,6286097,8569802,8028569,7209785,6962780,3859076,8025689,6760829,3796850,
    6976280,7789205,3850976,8586029,6628097,3856709,6602798,6829607,9675290,3085769,8026859,7792508,
    6806927,6879260,3968570,7520897,1872965,8608259,1875629,6207869,3670859,7890275,3589076,8052896,
    6780692,7589720,3068597,7879520,1982756,7897250,6927680,8260985,6672890,7287590,9297065,8529860,
    6607928,9250796,3758609,6802967,7870952,6298706,9097652,3597806,3695780,6926807,6706289,1295786,
    1786529,1287659,6276980,3675809,3796805,1827659,7857290,1526987,1679528,8280965,1657928],
   [5702698,5897026,5970268,5289706,5028976,5270689,5706892,5027698,5297068,5768902,5892706,5072968,
    6258079,6598207,5706289,6782509,5769028,6079852,7920658,6507829,5689270,6825079,5870296,6852097,
    2865970,6527980,6802795,6798052,5290768,5672089,2658709,2598670,2709865,5067289,2076598,5702986,
    6028579,5629708,6978025,5890672,6285079,2570896,5687029,7256908,5087926,2986570,5720896,2098765,
    6850279,6980257,6052798,6280759,7652890,6795820,2670598,5208769,5627089,2876059,7869250,6205798,
    7589062,5807269,5826790,7065892,2670859,7952068,2689750,2597860,2578906,5968270,7682095,8725609,
    2896705,5682709,6795208,6905827,6289057,5670829,7250698,6209875,5890276,2908576,6592807,2680795,
    6087259,6879502,2870965,2078956,2089567,7586902,5260879,6079285,2089765,2569087,7092865,2567098,
    2068579],
   [(0, 3124987650, 2431987650),
    (900000, 1349087652, 5421398760)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group33_ok : group33.all check = true := by decide +kernel

private def group34 : List Row := [
  ⟨9, [1,2,5,6,7,8,9],
   [7821579,7982157,7798215,7579821,6871269,8259186,8518692,6712986,6987126,8286951,8692518,6712869,
    8192586,6127689,8529168,2829765,8891652,7812597,8869521,8651928,8916825,8265918,2675982,7527981,
    6689712,6827169,8692185,8516928,8169258,2597286,7279815,8865192,8928651,8826591,6271689,7852179,
    6768129,6816972,7785219,8216895,6698271,6169872,8925186,8691582,8285691,6281769,8921685,6712698,
    7957281,2768952,7185297,7598127,8289651,7972815,8591826,7819527,2582796,8912568,8516289,2275968,
    8852961,7821957,6687219,2276589,6729816,8915682,2958726,8918562,2765829,9126957,2689275,7815792,
    7928157,8852619,8921568,2286759,2529687,8569182,8689152,8829165,8916852,3819675,8219568,2752968,
    3175986,6186972,8926815,2692875,2682759,3578691,2758692,2958672,2259867],
   [2687159,2715986,2871596,5761298,2689715,5897612,2971865,5976128,2169758,1862579,6712589,2659871,
    1625789,2597186,2168975,2658719,2819765,1986257,7218596,2981675,2896715,6587129,2756981,5617928,
    7821659,2571698,5189762,1879625,1258679,5176289,2698175,7582196,2589671,2187596,2671985,1657982,
    7569821,7925681,5691728,5972618,1876259,5179628,2759816,5789612,7965812,1265897,2967158,7819256,
    5612798,5287961,7852169,2167859,7982165,6271589,2917586,2758691,1586729,1892657,6715829,5821769,
    2175689,2816579,6781259,1968527,6987125,2957681,1876295,7219685,5126897,5961782,7695812,9287615,
    1259768,2675918,7165982,8196572,1926578,1782965,1529876,2976158,7298165,8651279,1528967,1986572,
    8572619,1579682,6985712,1672598,8197625,2567891,2769185,2691875,1925876,1527869,7261958,2587619,
    5128769,1256987,8659127,1867952,1285697],
   []⟩,
  ⟨9, [0,3,5,6,7,8,9],
   [4706958,6879360,6687930,6368790,6609387,4670895,6793680,6908637,6936078,4895706,4759068,6093867,
    4765890,6368907,4897065,6637908,6078936,6796308,4589670,6379608,8830659,8658309,6683790,6860793,
    8305869,8863509,6837960,6930867,6360978,4958706,6607893,7790358,6863097,6086793,6839607,7035798,
    6396780,4089765,4870695,6693078,6908367,6789306,6786930,6067938,6379860,7037895,6796083,8305698,
    6678390,6683907,8083659,8698350,6387609,8630958,7589703,1635789,6967830,4768905,8580639,6690873,
    4057968,4890576,6907683,6896037,6738609,8650389,7709835,7359708,8365089,6639087,7705398,6389067,
    6790836,4970586,4758960,9576093,9965073,9097563,6837690,1587936,4657980,9053679,7389570,9973605,
    4657098,6860937,6873096,1587693,6376089,1983765,1786593,6709368,7395087,4759608],
   [5803769,5780369,5798036,5739806,5378069,5980376,5380697,5036987,5680739,3657980,5698073,6537890,
    5069837,5803697,6853790,3985607,5068379,3560987,3856079,3798560,5697803,6357908,6935780,6395087,
    6093578,5806973,5038769,6509387,3579860,5973806,3560879,6785390,3809657,3087965,3605798,3608579,
    6893057,3879605,6589037,6795308,3658097,6379058,3960857,5376980,6350789,3978650,6930578,5396807,
    6058793,5803976,3587609,5768039,6578390,6907853,6758930,6835907,5786930,3780659,5807396,3059687,
    5870693,5073698,5309876,6053897,5680397,3657809,3785906,3705986,6375890,5830679,5306879,5769803,
    3978506,7036859,3786059,5783960,3967850,6759083,3870569,8653079,6930785,5096783,6083759,3659807,
    3789056,5709368,6580793,3058679,5378609,3965078,8950736,3879065,5780396,5890673,3096758],
   [(0, 4123987650, 3421987650),
    (900000, 1249087653, 5321498760)]⟩,
  ⟨9, [1,3,5,6,7,8,9],
   [6891376,6937168,6789136,6689713,6716893,7798351,6893716,6137896,7835179,7783519,6391768,7759831,
    6713689,6138976,9751639,6897136,6176938,7819537,7853197,6368917,6971368,4751968,6371698,6913768,
    7758319,6679138,9397156,7319785,6839716,9157369,6968713,7751983,7375819,4568971,6697318,7793581,
    6691387,6387916,7983751,8593186,9516739,6693178,9693715,7385971,4576891,6718936,6913876,7537981,
    7853719,9167539,9195637,7958137,7351879,7957381,9937516,7731859,9593671,6731698,7539871,9736951,
    6917386,6836791,9569371,4175968,7817539,9351796,6671389,9561739,6869137,9397516,9179653,2698573,
    4891567,7817395,2398756,6938716,6689371,7518397,9196735,2356897,6687319,9975361,7357189,9651379,
    4751689,6719368,6876913,4578916,2385796,4691875,7781539,2397658,2698537,8938651,6736918,4657981,
    2583679],
   [3865917,3791865,5861379,3918657,3786591,3967815,6971358,3681597,3615978,3768159,3796185,5318679,
    6713958,6713589,6571398,3816795,3798615,3961587,3619785,3857961,6759138,6897135,3617859,3165798,
    3658719,1859763,3879165,7583196,5631987,1637895,1789635,3765981,5978631,3986157,7831659,1639578,
    5361789,1587639,3196587,6871593,3156879,3658791,3598176,3691857,5683179,3815697,7659831,6893715,
    1679385,3579618,1657938,3581967,5613798,3618579,7316985,5361897,5719836,7851639,3917685,6895137,
    6375918,6517893,5319867,7168539,7358169,1867395,1596873,6859137,1387956,1856379,1973865,3186795,
    3851679,1793658,5918367,8657931,5183697,1367958,1576389,3576189,3876519,1963578,3679158,3859671,
    1367598,8769315,5816793,1389765,1897356,7865319,9561873,7581369,1857963,1593786,1639785,5173968,
    3165789,5837619,1536879,1953867,1895736,1365798,1356789],
   [(691111, 8396247510938527641093762854109367285410945387621000000000009345876210000000000092376854100000000000, 3859276410893527641078362954107832695410764389521000000000009534876210000000000039672854100000000000)]⟩,
  ⟨9, [2,3,5,6,7,8,9],
   [8532968,7589237,7923587,8895326,7857923,8653289,8326958,8689532,7379258,8532689,8953268,8965328,
    7792385,8329586,7792538,7935827,8325689,8586329,8628953,6938276,8536298,8269358,8328695,7829357,
    8932856,3398567,8693258,7792853,8365892,8896532,6382679,3685397,8395628,8258693,8685329,6968237,
    8629538,7257938,6827936,6679823,7293857,8683592,7925783,8586932,8328569,8859326,7235987,6279836,
    8392586,8692835,8352698,7378952,7895237,6768239,6837692,8638295,9256739,6697283,8853962,7523789,
    8396852,7387925,8295368,8869523,9539762,6692738,8963285,4592867,4659278,3853697,8583926,7928537,
    3579683,4827965,9953726,3369857,8632598,6692783,3397865,8593286,6937862,9569327,7729358,8829365,
    4629875,3698357,6829736,8326589,4567928,6962873,4927685,6276839,3678593],
   [2753698,3798256,3825679,2758369,2589736,2975836,3679852,2836975,2873596,3685279,3567982,2697583,
    2983756,3968527,8769532,5372689,2753986,3658297,3782569,5726839,3825796,2573869,2387569,3829567,
    8327695,2869375,3956827,5738629,3527869,2358976,8953276,3978265,3695782,3582679,8326597,8732659,
    2698735,2937586,5736982,8279653,2597386,2735896,6739825,5697238,2367589,3598267,8265793,5987263,
    8632957,7856923,2369857,3269785,8932576,5683297,3568279,2695873,2897536,8396527,2375698,8532796,
    2768359,8753269,5372986,2398576,5968723,6823759,2586973,7923568,3865297,2689753,6239857,2736958,
    5869732,5378269,6357982,3895276,6832795,2836759,5389762,2357896,8529367,8365279,7936825,5678923,
    7639285,2576839,3285976,3987256,2596837,2953768,6528739,2679385,9738526,6295378,2563897,8352967,
    2785936,2375896,2578369,8526739,7569238,2356978],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group34_ok : group34.all check = true := by decide +kernel

private def group35 : List Row := [
  ⟨9, [0,4,5,6,7,8,9],
   [6604798,6860479,6046879,6986047,5590876,6798604,5768950,6804679,5957086,6798046,5905876,6478069,
    5587690,5569087,5809576,7954708,7894507,6049867,7540789,5695078,6064897,5758906,5078695,7740598,
    7589740,6780469,7547908,5780956,5876905,7705489,6497860,6648079,7079548,7457089,6680947,7897450,
    5057689,6460987,5567809,5895706,5057968,7985470,6480679,5687095,6679804,6607948,7589407,5790586,
    7875094,6760498,6048796,7408579,7054789,7507894,7475980,7574089,5509786,7745890,7758409,7459708,
    7970458,5907856,6879460,5789065,7097485,7847059,9079465,9645907,1975648,7498750,5869075,9764095,
    5896507,9604579,9409765,5678095,8068945,6894670,9576409,8094865,1864795,8896405,8540896,8680459,
    8964508,8509864,5856970,5765098,9094657,6408697,1968754,7084579,1468957,1489567,5687950,1548769,
    1947568],
   [4765980,4807659,4598076,4769805,6045789,4980765,5790486,5468907,6054987,4659780,4785609,6580479,
    4678059,6795048,4097865,6504798,5946807,4976580,4568097,5879046,4580967,5478690,5748096,6405897,
    6894057,5809467,4086597,6908547,4796805,6047895,5704689,4806975,6978405,5076948,4609875,4760859,
    6458079,6587940,4780596,4985670,6847905,7695408,6475908,4079685,6940587,6479850,4906785,4768509,
    7490658,5908746,5406879,7589406,5984076,4967058,7904568,4690785,7495086,6879504,4085796,7896045,
    7408659,6589047,4675809,5840769,4598760,6548079,5469870,4087569,5694870,6057984,4986507,5680794,
    5096847,7684905,7489056,4096578,4760895,5640978,4067859,7469508,7405698,6079845,8765904,6507894,
    6578409,5784096,5890647,7860459,5470986,5648709,4087695,4965078,5409786,5467098,5467809,5674809],
   [(0, 1023987654, 4321987650),
    (9, 1239456780, 9420876531),
    (90, 1239876504, 4321987560),
    (900, 1239876054, 4321986750),
    (9000, 1239870654, 4321978650),
    (90000, 1239807654, 4321897650),
    (900000, 1239087654, 9320187654)]⟩,
  ⟨9, [1,4,5,6,7,8,9],
   [5879615,5916587,5796158,5618795,5587961,6714698,6471689,5861957,5786195,6716948,7814579,5591678,
    5165897,7798145,5659187,6947168,5619578,6489716,5958617,5178965,6194768,6768941,6971468,6674189,
    5867915,6146978,5791586,5865791,6897416,6698714,5917865,6174869,6419768,6871694,6687149,5759861,
    8654918,6741896,5981657,5195867,5589617,6169487,5678591,5859167,6617489,7597814,5958761,5691857,
    8549168,7584197,8561489,5567819,9715964,6987164,5196785,6896471,6416897,5178659,5856197,6874169,
    7715984,9594671,6698174,5795816,9146579,7781549,6148976,7597184,8516498,8869415,5658719,6864971,
    9456917,5869751,6694871,5596187,7498157,8691458,7871459,5186597,8589164,5789615,2847965,5619785,
    9476915,8645189,2947658,7814795,6947861],
   [4851697,4798516,4785169,4769851,4516987,5894617,4579816,4978156,4851976,5916478,5791648,4697851,
    4519786,4981576,5864791,5946187,4685197,5879461,4756981,4178569,4698157,5617948,4815679,5648917,
    6715489,4518697,4581769,5917864,5486179,4758196,4175986,4976851,4567819,6947158,4795816,5791864,
    5618479,4968517,6459871,5164978,5978614,4169785,4819576,5647891,4951786,7498165,4817956,1546978,
    5641987,1654987,5961847,6871549,4968175,4856917,5679814,5461978,6547918,5798461,7814596,7946815,
    5941678,5849761,4875691,1895476,5614897,6897154,1679845,5419768,4157968,6175498,1965874,4591687,
    5478916,5196478,4598167,4176958,6458197,1948765,5169847,6975148,8519674,5468971,4678591,4987615,
    9145687,9167584,1467589,4579681,1487659,1845769,1976485,5186947,4185679,4761958,4657189,1469587],
   []⟩,
  ⟨9, [2,4,5,6,7,8,9],
   [5726895,5597268,5972658,6824769,5896725,5658972,5692758,5765928,5589726,5275896,6482679,5729586,
    6748269,5872965,6698427,6782469,5897256,6476982,5289675,6269847,6697482,6678249,6826974,6746829,
    5927658,6468279,5758692,5659728,6974826,5867295,5672589,6967842,5896572,5276598,6482796,6829746,
    6298476,5569278,6982476,5752968,6284967,6796824,6247698,5675892,7487952,5279568,5572896,5295768,
    7854927,3547869,5592687,5678925,5528976,8256489,5972586,5576298,6782946,5258967,5859672,8468952,
    7478592,7245879,3685749,6968247,9425967,7792485,3576948,6429876,3457698,6847296,6764829,8862954,
    3869754,6742986,3765489,3475896,3497568,5586927,5697258,3678954,7245897,7294587,3769854,6678294,
    5276985,6782496,3458679,3475689],
   [4862579,4986257,4627985,4598627,4579862,4965827,4798265,4826597,5692748,4862957,4796582,5896724,
    4265879,4625798,4658297,5947268,5748962,4679825,4957862,4982567,5679248,4586279,5764928,4865792,
    4279685,5472689,4962785,4798652,5289746,6278459,5726498,4586927,4829567,5469287,4268597,4782965,
    5697428,6582749,5924876,4576829,5427968,2647589,4786295,6984572,6459782,5972648,2589467,4928765,
    4295687,4978625,5728946,2456987,6745829,4759682,5268974,4258796,4652789,6482597,5267498,4859267,
    6275849,2465789,2596478,2796845,5894267,4896527,5897462,4286579,6872549,5847296,4298576,5946728,
    8946572,8496275,6297485,2685947,2984675,4527986,5492867,7825946,2876594,2746895,4758926,6578492,
    6972845,2479865,4578296,2768459,6498527,7659842,7824695,2894675,2486975,2948576,4286957,6789425,
    2468597],
   []⟩,
  ⟨9, [3,4,5,6,7,8,9],
   [6478936,6893746,6369478,5683759,5836597,6869347,5798365,6694378,6936874,6394786,6786943,6873694,
    6689437,6468793,6948376,5965837,6934768,6793486,5597683,5768359,7435987,6743968,6937846,6483697,
    6349687,5587639,6479368,5759836,5736859,6867493,5576983,5683597,6897436,6968734,6748693,7874359,
    5835976,5739685,6437689,6674938,7354798,5658397,7537948,7479583,5379865,7984375,7953478,7385947,
    7493785,4758964,6934687,7347958,6397468,4856749,7875439,5853967,5359786,4574869,7357894,8896345,
    5768395,5865973,8369548,7783594,4897654,4876954,7843579,7894573,4764985,5378596,4746598,5697835,
    5756983,7938547,4759648,7859473,6983674,8356489,5967538,9497653,6897364,4687459,4487659,6693874,
    7359478,4548976,7794538,5783956,6637489,4568497],
   [4573689,4736958,4957368,4589736,4735869,5749836,4987356,4873596,5836794,3647589,5683479,4375986,
    4369758,4698573,3796548,6894375,4973865,4697385,5843697,5968347,4659873,6378594,3856479,6593487,
    3564897,6935748,6875934,4635897,5798436,4658739,3758964,6793458,6579483,4587369,4865973,6489357,
    3986754,5783649,5834976,4359786,3657948,4968735,4836975,3789645,3648597,6587934,5679834,3579648,
    6574389,3748659,7369584,6437985,5396784,3465789,4387659,5374869,6784593,7438965,4397586,4593876,
    6457938,4983576,3859674,7654398,3456798,3698754,3975864,5684739,4859736,4896357,5847963,4653987,
    3947586,4368579,3594867,5837496,3659784,6493785,6537948,4598367,4756398,4759386,3986547,3647985,
    6384795,6473859,6978345,7468395,7369548,3685947,3675489,3645798,3457896,3458967,6754938,3458679,
    7983645,3897645,7946538,3954768,3467895],
   [(888889, 9123087654, 4321987650),
    (888898, 9023876541, 9321876540),
    (988889, 9123467850, 5421398760)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group35_ok : group35.all check = true := by decide +kernel

private theorem joinChecks {xs ys : List Row} (hx : xs.all check = true)
    (hy : ys.all check = true) : (xs ++ ys).all check = true := by
  rw [List.all_append, hx, hy]; rfl

private def rows : List Row :=
  (((((group1 ++ group2) ++ (group3 ++ group4)) ++ ((group5 ++ group6) ++ (group7 ++ group8))) ++ (((group9 ++ group10) ++ (group11 ++ group12)) ++ ((group13 ++ group14) ++ (group15 ++ (group16 ++ group17))))) ++ ((((group18 ++ group19) ++ (group20 ++ group21)) ++ ((group22 ++ group23) ++ (group24 ++ (group25 ++ group26)))) ++ (((group27 ++ group28) ++ (group29 ++ group30)) ++ ((group31 ++ group32) ++ (group33 ++ (group34 ++ group35))))))

private theorem checked : rows.all check = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks group1_ok group2_ok) (joinChecks group3_ok group4_ok)) (joinChecks (joinChecks group5_ok group6_ok) (joinChecks group7_ok group8_ok))) (joinChecks (joinChecks (joinChecks group9_ok group10_ok) (joinChecks group11_ok group12_ok)) (joinChecks (joinChecks group13_ok group14_ok) (joinChecks group15_ok (joinChecks group16_ok group17_ok))))) (joinChecks (joinChecks (joinChecks (joinChecks group18_ok group19_ok) (joinChecks group20_ok group21_ok)) (joinChecks (joinChecks group22_ok group23_ok) (joinChecks group24_ok (joinChecks group25_ok group26_ok)))) (joinChecks (joinChecks (joinChecks group27_ok group28_ok) (joinChecks group29_ok group30_ok)) (joinChecks (joinChecks group31_ok group32_ok) (joinChecks group33_ok (joinChecks group34_ok group35_ok))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem labels : rows.map (fun r => (r.lead,r.ds)) = schedule := by
  decide +kernel

theorem strong (N : ℕ) (hN : 10^10 ≤ N) (hp : IsPandigital N)
    (hsize : (insert 9 (lowSet N)).card ≤ 6)
    (ht : N / top % 10 ∈ leads) (hz : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) :=
  assemble rows checked labels N hN hp hsize ht hz

end OuterBands

open OuterBands in
theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H2_R1.H2 := by
  intro N hN _ hp h
  obtain ⟨hcard,hz⟩ := h
  apply strong N hN hp
  · apply (Finset.card_insert_le 9 (lowSet N)).trans
    unfold lowSet
    omega
  · change N / 10^9 % 10 ∈ [7, 9]
    simpa using hz
  · trivial
