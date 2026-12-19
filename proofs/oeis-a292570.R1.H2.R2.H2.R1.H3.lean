import OMAReductions.R_oeis_a292570_R1_H2_R2_H2_R1
import Mathlib

/-!
# A292570: five distinct low digits, digit 9 is 8 with a low zero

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

namespace ZeroBands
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

def allowed (ds : List ℕ) := ds

def eligible (a : ℕ) (ds : List ℕ) :=
  Nat.beq ds.length 7 && ds.contains 9 && ds.contains a && ds.contains 0

def zeroCase (L : Finset ℕ) : Prop := 0 ∈ L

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
    exact ⟨⟨⟨hlen,h9⟩,hlead⟩,hinc 0 hzero⟩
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
  ⟨8, [0,1,2,3,4,8,9],
   [5124980,5812490,5981240,5098124,5409812,5241908,5824109,5192804,5249180,5091842,6239801,5420981,
    5918042,4180349,5482091,5124098,5982410,5819204,5841290,4109834,5298140,6980123,3023498,5924810,
    6219083,4430819,3209348,5920841,6190823,6802193,4109483,6382190,5092418,6198230,6023981,5210984,
    3902384,4348019,5280491,4381409,6829301,3349208,4198340,5081924,5412980,5809142,5148209,6183902,
    4093841,6019832,5209418,5294108,3340892,5241809,5820914,5410928,3089432,5084291,6021893,6839021,
    3942083,5041982,6912308,6398012,3493082,3892034,4894130,5219048,6291380,3849203,3903248,3032489,
    4318094,4984031,6021938,5490812,2423198,3038294,6390128,6329081,5812094,5924018,4089314,4481390,
    2138924,6301298,3092384,3284309,5480129,6318029,3492830,5921084,1083142,2384192,2143982,6801923],
   [3349108,4201849,4842019,3108934,3910348,3103498,4201984,4984201,3389410,3491083,3310894,4208419,
    3341089,4082149,3483910,3134890,3931084,4420819,4498120,3849310,3139048,4820194,3891034,3493108,
    5128309,4208941,3013948,2028394,5930812,4029481,3910483,3894103,4401298,5823091,4218049,3081394,
    3384901,4941820,3093418,3849031,4012984,4109428,3413098,2489023,2803429,2029834,4120894,1839124,
    5923180,2802493,5298130,4412809,4924081,4014289,4149208,5130982,4098421,5983012,4814920,3104938,
    4218490,4941802,4219804,4498201,4491280,2392084,4142980,4091842,5190328,5038912,5830921,2023849,
    4420918,2920384,5302819,4820941,5183290,5830192,2429083,4904821,1841329,3439810,1149238,5209138,
    1439821,4128490,5028319,1124983,2893024,1234819],
   []⟩,
  ⟨8, [0,1,2,3,5,8,9],
   [5285019,5298501,5501982,5019852,5850219,5015289,5801529,4531890,5528019,5280195,5952801,5201859,
    5580129,4915308,4891503,5985201,5021985,4908315,5198025,5980152,5150298,4903158,5012598,5829501,
    4518903,5501298,5018295,4089531,5028159,5529081,4091835,4350918,5159802,5250189,7201893,5180259,
    5208519,7093821,4153890,4190358,5015982,4053198,5815029,5519820,5985012,7209183,7182093,5851920,
    5820159,5028951,3823059,4589103,4385190,7819203,4835910,5918502,4531089,7198320,5502918,5598201,
    4350891,4890153,4913085,5051829,4089315,5502189,3538209,4195830,4591038,5205198,4359180,3982305,
    5821950,5298015,7032891,5805219,1812035,2293518,4319058,5528109,2382195,1823501,7083921,4530819,
    5281509,5295180,4038159,5950281,4593108,7089312,5590218,2352819,1302185,2318952,2295183],
   [4521908,4891520,4915208,4912085,4589120,4209158,4120895,4251890,4518920,4091258,4952108,4825190,
    4208951,3398105,4891205,3359810,4852910,3580139,4089521,4218590,4159082,4185920,4521089,4290518,
    3038159,4120958,4092185,3598013,3318059,3105983,4590821,3319805,6910832,4089152,4109528,4508291,
    4215908,4189025,4185290,3810593,4920851,3108359,6102893,4859021,2052389,4591208,4951820,3805193,
    2023895,3981305,3531980,6382901,3138095,4190852,4829105,3598103,3530819,4859201,2529038,4089215,
    3310985,6108392,2305289,4895120,1213859,2502389,6893012,3185309,1285913,6829130,2308952,9350192,
    1812935,2258930,4905182,2859302,4815209,3805931,2905238,4215980,1182395,1538129,1583192,4519820,
    2298350,1135982,2083529,6801392,1123895],
   []⟩,
  ⟨8, [0,1,2,4,5,8,9],
   [7109482,6801529,7421098,6958012,6015829,6580129,7298410,7941082,7210948,4415980,7824109,6295801,
    7108294,7942108,7482910,7249810,6801952,6501298,4541980,7109824,6295018,6081259,7984120,6280195,
    6019582,7248109,6529801,4841590,4809415,4180459,6985012,7948210,7294108,7812094,6950128,4458091,
    6152980,7829140,6082951,6012985,1821504,4198054,7981024,6129508,6801295,4480915,4981504,2412859,
    1450812,4805419,7082941,1825014,7428910,1812045,6982501,4584091,6108952,6051982,7498102,6280519,
    7924180,7189204,7412890,3504982,4098145,2198524,1102845,7214809,2489512,2941258,4594180,6298501,
    6508219,7018942,7891042,4819450,4910854,7801249,4149085,6015298,6598012,7980412,6021589,2142598,
    3049852,6029815,4418095,6821950,4194805,3059428,2982145,6012895,4159840,2192845,4815049,2291485,
    2249815,1504182,3204589,2845192,2958124],
   [2204598,2289045,2420598,2059428,2042895,2894205,1512948,6840129,2942058,1489152,2045982,1518294,
    5190582,2890425,2458902,2029845,2205948,1491528,2240589,1894512,1192854,1549128,3410985,5905218,
    2904285,3108459,2402589,1528491,2045829,1485129,2429058,1249518,1285491,6401298,2280459,1891254,
    2920458,1945182,2209485,2259804,1849251,3981045,1928154,6019842,3410859,1819452,1198524,1548912,
    2248905,2459208,3984105,2892045,2984025,3854109,1284519,5285910,2208954,3159840,1584921,1819524,
    1281594,5159082,2094528,2854029,3894150,6940281,5298015,2859420,2045928,3014985,3541098,1182495,
    2428590,5258901,6918402,2985042,2294580,1851294,2582904,5290851,3598410,1145892,1458219,6942801,
    5128950,5190825,2049825,1914825,2094285,3048519,1928451,9219504,1295814,1125489],
   []⟩,
  ⟨8, [0,1,3,4,5,8,9],
   [7018439,7480139,7834019,7401839,7014983,7198034,7019834,7801394,7398401,7984013,7180493,6315908,
    7401983,7340198,6389015,6051893,7013849,7498013,7014398,6390518,7140389,3304598,2819534,2351984,
    6501938,2538914,2385149,2513498,3098345,2489351,6893051,1840513,7348019,7983401,7394810,2148953,
    2534981,6518390,6910358,6059138,7184039,6935018,7819403,6519308,7108349,2389514,6593108,6851309,
    6139058,6189350,7049813,6903851,2813954,7841039,7804193,7193804,7981304,6031985,6903185,6805391,
    2489135,6019538,2498513,6890135,5980451,2318954,6158903,2894153,5180945,6350198,3384095,6185309,
    6518093,7109843,2891534,7913408,7419830,3594380,6539801,3840395,7039481,2835194,3805943,5154809,
    3349805,1150384,7840139,2581394,2819453,5851409,1831450,7314089,2359841,3809435,2483591],
   [2530498,2895304,2953048,2305489,2053894,2349508,2890534,2348950,2905348,2489053,2534890,1915843,
    1438915,1841593,1594183,1839541,2053489,2950384,1458391,2035894,2985034,2054938,1918435,1345891,
    2839054,2948503,2903584,1381594,2089534,2395084,2308945,1934158,2805493,2049853,1843915,1193458,
    1583941,2390548,1459318,2538094,2380954,2849350,2398504,2509348,6940831,2453908,6309184,1598341,
    1415938,2584903,2058394,4094581,1491853,2349058,1834591,4145980,1859143,2905834,2830549,4509841,
    2945308,1934815,1189354,4514098,1419835,2983504,6091834,6189430,4108594,6430891,2580394,1914583,
    4045819,4185409,2054983,2438950,4908451,1439158,1384915,1831945,2980345,1418953,1145983,2480539,
    5310958,4485190,1315849,4198540,2308594,2490853,4589140,2359804],
   []⟩,
  ⟨8, [0,2,3,4,5,8,9],
   [7239048,7490238,7423908,7849023,7243890,7392084,7084923,7920384,7238904,6329580,2423895,7489203,
    7039284,7892043,6395802,6359082,6509832,7208493,7824390,6938025,6832950,7902834,6083295,6590382,
    7092438,2842395,6598230,2584239,7390824,6295083,6805293,7409238,6950823,7438920,7920438,7234098,
    7902348,2283945,7329084,6958302,6803952,6098325,6382590,6908235,6380529,7290483,7482390,7203948,
    7489032,2293854,7384209,7028439,7842903,1845302,7340289,6925803,2398245,1340852,7280394,7328904,
    7940328,6395280,5982045,2392485,2428539,7439082,7923804,6982530,2243589,6809532,7308429,1280543,
    7240938,6958032,1230584,6508329,6982503,2524398,7230849,6923085,2389542,6532908,6829053,6302985,
    6203859,6359208,4394580,5240985,6325980,1520483,1325048,7298304,2593284,5928504,7293480],
   [3350849,1832945,3508349,1845932,3530984,1593284,1495832,1834592,1459328,3485309,1349582,1329458,
    3853049,3498530,1584932,1958432,3348509,1283495,3309854,1592348,3384950,3503849,3495380,3538094,
    3549830,3809534,1483592,1934852,3983450,1325948,1932485,3345098,3830459,1849325,1432958,1583294,
    3083954,3098534,1948352,3045839,3805349,1359248,1923584,1482935,3938045,1859342,6802439,1834529,
    1324895,1493258,3395084,1328459,3834950,3453980,3980354,4854920,3509483,3984530,3490835,1345982,
    3098345,6049382,4285409,1495328,4982045,4842905,3539408,6082943,6382904,6840329,1354982,1934258,
    5298035,1392458,1589243,4458209,1832495,1395824,6289304,3058349,3984305,1429583,5935802,4094825,
    1298534,1549328,3495308,5238509,6948302,4098245,9920435,4042985,1839524,1259834,1423958,1384952,
    1489253],
   []⟩,
  ⟨8, [0,1,2,3,6,8,9],
   [5108629,5861029,5610298,5106982,5680129,5069812,5986102,5298106,5129860,5810692,4301896,5012986,
    4389601,5681092,4193068,5102869,4930186,4896013,5298610,4698301,4013689,5261098,4863901,4901386,
    4603198,5086129,5801269,5128069,4960138,3908263,5810629,4089631,5629810,5981026,5869102,4016398,
    5108962,5160289,5601928,5109286,4306819,4689013,4863019,4031689,5918062,4936018,5196082,5981602,
    8038192,4893601,5698012,4390861,5126980,5018692,4130896,8182903,2136829,5106298,5629108,3362908,
    4061398,3908623,3826390,4819306,3290683,4631890,5028961,3923806,5816029,3639280,5610829,5921608,
    3098632,8982031,3803692,3369082,2691832,3968230,5962810,2618239,8830291,5028196,2132986,2362891,
    2182639,4183906,3096328,3839260,4689301,1630218,3629083,8082391,3920386,2216839,2123968],
   [4620198,4201968,4260189,4896201,4962018,4201896,2802369,4689021,4012698,4826019,4068921,4189206,
    4892061,4982601,4601289,4208619,2369802,4206981,3910836,2268039,4018962,4120689,4296018,4619820,
    4026189,2380269,3109863,3863109,4698201,2682039,3638910,2280396,3309681,4021869,4018296,3396810,
    2980236,2368209,3961083,3931608,2039628,4829601,3986310,2296803,4189620,2983026,3813906,2298306,
    4960821,3691308,3316908,3968130,2823069,3108936,2803296,1391682,3861930,2029683,3638091,3683910,
    3086391,2028396,2698320,2238069,1192683,2296830,3683091,4268901,4289016,2329086,9169023,3019836,
    4291806,3391068,4620981,4918206,3893016,9302196,1986312,4291086,1198236,3318096,1639821,2809263,
    1129368,1631892,4610982,9930126,2962830,2069832],
   []⟩,
  ⟨8, [0,1,2,4,6,8,9],
   [6620189,6201698,6896201,6208169,4468019,6820196,6962018,6968201,4801649,6021986,3208946,3946820,
    4498601,4604819,3869420,6016298,6682019,6098621,4649801,6280169,6986021,3894206,6062189,4046981,
    6928016,3862094,6019682,6201869,6860129,4698041,4048619,3820946,6601892,4018469,6219860,3489206,
    6692801,3648920,4186049,4196804,6289601,6920618,6296018,6169820,3692480,4419806,4468091,3940682,
    3694028,4604981,8209418,3890426,8240819,8894120,4180469,6609821,8918402,8024189,4198064,3084269,
    6016829,4064819,1026148,6680921,3264980,4086194,3849206,6892061,1410628,3462098,6812069,6601289,
    3029486,6182096,1814026,2219846,6196820,6816209,4618049,3920468,3906824,6201968,4609481,6268019,
    3826409,6980126,4064198,3209846,3492086,3904628,3846029,2284619,2849162,3642089,3689402,8942810,
    4041869,1140862,2296418,3240986,2819642,3426098,6182069,3026498,3026849],
   [3694108,3869410,3410896,3140968,3689140,3941086,3109486,3481690,3946810,3094816,3891406,2860429,
    3186940,1892164,2984602,3914068,3618904,3168094,3468910,3906148,3489061,3086194,1189246,3614890,
    3108649,2498602,1648921,3490618,3689014,3416908,2286049,2640289,3904681,3089416,1921864,2649802,
    5289610,3841690,1918642,3169840,2860249,1268914,2986420,5190862,1128964,1294618,2486209,3406189,
    2802649,3481906,3014986,3689401,1192486,7124980,3098164,3860914,1624918,2462098,3641908,5968210,
    3189460,7824190,3940618,5896012,1492681,2609824,3069481,1864921,2986402,1941826,2960284,5092186,
    3196480,2692840,3408196,5816209,5609128,3061984,7901482,2498026,1261948,5918602,5280169,1148629,
    1428619,2068294,3901648,1216498,1468921,1194826,2240698,5209816,3914086,1419682,1126489],
   [(800000, 3579186420, 5732498610)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group1_ok : group1.all check = true := by decide +kernel

private def group2 : List Row := [
  ⟨8, [0,1,3,4,6,8,9],
   [6890361,8398410,6903618,6861903,8410983,6619038,8410839,6603891,8341098,8984103,8841039,8109843,
    6390168,6036198,6061938,6690318,8104389,6093681,6368901,6386190,5469810,8980413,8834910,6039861,
    6389016,6198603,6196038,6016893,6869031,3364890,6190386,6618903,6908361,8438091,6183906,5481069,
    8893410,6903186,5946810,6819063,8148093,6890631,8089431,6086913,6901683,8143980,8108943,6169803,
    8814093,2831496,2968134,6038619,6139086,2314986,8403819,6083961,8093148,3368490,8930481,8843109,
    8981340,2138649,6318906,8410398,6369018,2384619,6106938,2198346,6069183,5609481,1038146,6938016,
    1364801,5961408,5684910,6309681,8130489,8039814,1603841,6096831,6139068,2831964,2146398,3098364,
    5046981,1836410,5419086,5640198,3680394,2143698,2631894,8839104,2461983,3439068,2861439,2386941],
   [2803649,2649803,2468039,2980364,4840169,1893416,1934168,1341698,2036849,1869341,4408196,2380649,
    1389146,2498603,1416983,2803964,2069834,1438916,1189436,4864019,4406819,1694183,2698034,2068349,
    1143869,2483069,4698401,1436891,7301489,1169843,4984016,2034986,1394681,1841936,2380496,2039684,
    4061984,1913468,1418396,1681493,1489316,1164389,2860349,1684931,1436189,1894136,2036498,2803496,
    4406981,1968413,1391468,1164938,4186409,1193864,4014896,4840619,4198406,1138964,1381946,2349806,
    4869401,7130849,4986041,7890314,9340961,7183049,1968143,1468931,4419806,2308649,1186493,4084619,
    4640189,1683419,2836904,4108469,1369418,2346098,1694138,4041986,4916804,1391846,2490638,1496138,
    4489061,1461398,5318690,1816943,5869310,2038649,1164983,1934861,1389614,1381496,1493816],
   []⟩,
  ⟨8, [0,2,3,4,6,8,9],
   [8240398,8402389,8284039,6682093,8298403,2468239,5296840,5824096,8984023,8039842,6820936,8840392,
    5248096,8203849,8894203,8842039,5826940,8024389,5280469,5264098,2862439,6820693,5240986,5968402,
    5098246,6396820,5924680,5289640,8038249,2426839,8403982,5096824,2824369,5082964,6963820,1684302,
    6209683,5024698,5294806,8340289,8034829,1304268,6680239,6938206,5096482,2834629,1630248,1043286,
    1406328,5869240,8829403,2398624,5480296,6369802,8498203,2642893,8249803,2348296,8208394,5246809,
    2283964,2489623,8928340,8920348,1682034,6986203,6968023,4463809,6620938,5806429,6826093,5098642,
    1023486,5682940,2834962,2926843,8243980,5802946,5804692,5049682,5609284,2894236,5428960,6063892,
    6083269,1468320,4980643,6203698,8329804,2983624,5809246,6082639,8439280,5698240,5804926,2624389,
    2643829,2942863,2369248,2364928,2384269,4946083],
   [1436928,1693428,1342896,1934268,1289436,4862049,1689342,4620498,1483692,3863904,3384960,1468932,
    1369284,4986204,1894632,3390684,1294368,3639084,1946832,3849630,3038964,1492836,3364890,1234698,
    3684390,4460289,3496038,1843296,1928346,3609348,7308492,3906438,7439028,7092843,3490863,1296834,
    1923486,7930284,3904836,4862409,3836490,3490638,1289364,3938604,5982306,3643908,4498620,1329846,
    3093648,3368094,7082394,3490386,7902834,1862943,5230869,7392804,3680934,3089643,1629438,3098436,
    5806932,7248930,3096384,1946328,7892340,5263098,7423089,7230489,5206389,1268349,3643089,3836904,
    4604289,5983062,4698204,7248309,4069824,5208639,9203694,9329406,1962348,4420896,4648209,7489203,
    5320689,1932468,4986420,5039682,1286394,4208469,1236948,1238649,7234809,1286943,1349628,1369842,
    1963482],
   []⟩,
  ⟨8, [0,1,2,5,6,8,9],
   [8259801,8580192,7612098,7982160,7120986,7698120,8928015,3526980,7206819,8205981,8190825,4685901,
    8801592,8159082,7819620,7861209,3269850,2821569,8821905,3852690,8052819,4901856,8582019,8291580,
    2126589,7986210,8280915,4190568,4569018,8029581,2268159,7621980,8018529,2915682,7209186,8982051,
    8258190,4186590,4561890,1125608,7129806,8108295,2961285,4819065,4586901,4950861,8219058,4859601,
    8182095,4680591,7098621,2829615,2158269,4501968,7216890,8890521,8158920,7820196,4851960,2186952,
    3908265,4180695,1105268,1850126,7209861,4590186,8809152,8102589,2291865,8591820,4560918,8892015,
    4056189,8215809,1082561,4189560,7209168,8852910,8025918,1261508,4801695,3209658,8980215,2625198,
    1580162,4189056,4059816,7021986,2285691,3805269,2965812,4869105,2528691,8815902,7192086,7268910,
    3956280,3659802,2295186,3286590],
   [2802659,3098156,3156980,2680259,3569810,1615892,3581096,3698510,3815906,1652918,2205698,2820569,
    3109856,2268059,2058269,1915268,1561928,2659802,3510986,7851209,1926518,3108569,2605829,1651298,
    2068295,1861592,1619528,3815690,3910856,3156809,1529861,3109685,2598260,2052986,2982056,1612598,
    7152089,3685091,2298065,6961082,2605982,1859126,2205869,3698105,7281950,1891652,2026859,2856029,
    1628915,1856291,2680295,2029865,3985106,7098521,2095862,7095128,1258916,7209815,1192568,1156289,
    1896152,1126895,1568912,1516892,7520981,2602589,2259680,3158096,2950862,3508196,1952186,1296581,
    6102689,3816059,2259068,6286109,2986205,2526809,7051829,1652198,2598062,3190685,1219658,2820965,
    1691825,1985621,2892560,7298501,1196825,1581692,1859216,1125968,7981520,1162598],
   []⟩,
  ⟨8, [0,1,3,5,6,8,9],
   [8598310,8831095,8310958,8583109,8159830,5680159,7638019,7963801,3638095,7801963,8301598,7630198,
    7983016,3380965,3596380,7986301,1601538,7603819,8309581,8358109,5698015,5569801,8315809,7801639,
    7863019,8130985,1516038,8931580,5168059,8908315,5056981,8891305,7016839,5806519,1385601,5518069,
    7301986,1160358,2853169,3580639,3839605,5810569,5801695,3963085,5685019,1618053,7601389,8531980,
    7036198,8308915,8035981,7096381,3536809,3563980,7816039,8809351,5650981,1013856,5061859,3095863,
    8831059,2815369,7039816,8839150,8815930,8098531,5850916,8903851,7108369,3506893,3953680,3908365,
    8805391,3385960,2835169,2683195,3603589,8581039,7306819,8593801,8093185,7389601,3805936,5105986,
    7803196,3035689,3596083,8985013,5109685,7081639,1301685,3305869,5968105,2583619,7630189,5809651,
    2516389,8081593,5185609,5961805,8150839,2158693],
   [2850369,1615893,2685039,2503698,2698503,4568901,1396158,1159638,4189056,1589361,1361895,4890516,
    1398615,4569018,1158963,2053689,4905186,1618935,1193865,2985306,4016958,1865913,4519086,6109863,
    4690851,1918653,1631598,1619538,1853961,4190568,1863159,1935618,2098536,1163589,1659381,6136890,
    4590681,2085369,1936185,2530986,6839106,2053896,1861395,4018695,4581906,6891063,6109368,1589163,
    1186593,1961583,4095186,1389615,6689310,6910836,4186950,2653089,4069518,4901568,1895631,1963815,
    7580319,2538069,2850936,4590186,9901356,4560198,4695180,1918365,1865193,1861539,1593618,1963185,
    2503869,4819056,1396581,1839561,6681930,6096138,4809651,6913608,4658901,1581369,6103896,2036859,
    1835691,1183659,6130968,1593168,4189506,1916853,1186359,1563981,4950816],
   []⟩,
  ⟨8, [0,2,3,5,6,8,9],
   [8830259,8302859,8983025,8598302,8580329,5069852,8053289,8329805,8032598,8958032,5298506,4589603,
    8308529,8805932,8985302,8028359,1068325,8980235,5082569,8803295,1562308,5850269,8059823,8598230,
    1305628,8853029,8023895,7892306,1823065,8398025,8530982,8283059,1582630,8309582,1563082,5508296,
    5850692,1260385,8802359,5902856,1630825,5268950,5285069,8320985,7863920,8035298,7260398,8528930,
    1036258,5826905,8025983,5026589,7892360,4609538,8230589,5805926,5052986,1236085,5085629,5698502,
    5506829,5869025,1856032,5250896,2269853,1650382,5095268,4305896,1086352,8829305,2936852,8982530,
    8529308,5926850,4098635,4358960,4953608,8298053,4306895,7628903,8209835,8058392,2385296,2658239,
    7368290,2259638,4086935,2239856,7289036,4560983,4803596,2563289,2635829,5658092,2523896],
   [1659328,1635892,1895632,1365928,1863592,1926358,1589362,1592638,1936285,1893265,1562893,1963528,
    1386592,1928635,1293586,1685932,4589620,4620958,1938562,1295863,1289356,1369285,1932856,1652938,
    1635289,1293658,1829365,1528963,4209658,1862935,4258906,1358692,3850963,4859260,4520698,1932568,
    1389652,1395286,4598206,3908536,9392506,1836925,4956820,4092568,4208695,1593826,1326589,4682095,
    1835692,1935628,9239506,4205896,6962380,3365098,1289563,1236958,4596280,1695328,4806952,1329586,
    1896352,3958306,6682390,9523906,3639850,1265389,1569328,4962085,4825960,7285390,1296385,4682590,
    3396850,4260598,1623859,1653298,1963285,1582396,1895236,3503689,9239065,9905263,6068239,1628593,
    4820596,1235869,3308965,1958362,7328590,1239568,1382695,7238950,4869502,1253986],
   []⟩,
  ⟨8, [0,1,4,5,6,8,9],
   [7104986,7698104,7810469,7681049,7104869,7649810,7108649,7610498,7968014,7801496,7806149,7496810,
    8409815,7149680,7461089,8158409,2648159,2165489,8594081,2581649,2519864,7981064,8458190,8840915,
    7496108,7984610,8481905,7086914,6051698,7948106,3594806,3459086,7046189,2564819,7610849,7049618,
    2561984,7961804,3684590,8914805,6590168,6901568,3659480,7106498,7890614,8598140,8189405,2498615,
    7601984,2614589,7091648,2485169,8094851,6895016,8590418,2496518,2854619,2964581,6850169,8549081,
    1468150,2859164,7810964,6089561,3649805,2645981,3405986,7486109,6905618,7614098,6956801,8948015,
    8180594,2169458,3586409,6058196,7018946,2481695,7460819,2648915,2598614,3694085,6150689,1641508,
    6058619,6591068,8805941,2861945,2158964,3085496,6956081,6891506,2546981],
   [2856049,2604859,2560498,2598604,2980564,2604985,1894516,2049865,2659804,1945168,2680459,2805649,
    1654891,2986045,2648059,1951648,2056489,7485109,2964805,2605498,1486951,2860549,1951486,2564980,
    1865194,1458916,2048659,1695418,2496058,1519486,1451968,1915684,2056984,2865904,7509814,2095486,
    1895146,7910485,2649805,2985604,1189564,7108945,2598046,1891654,6619408,7014589,7489501,1865419,
    1561948,1489165,2086594,2690485,7980145,7058149,7894105,2560489,7498510,1169548,1541869,7145098,
    1895461,2805469,2968054,7081954,2048596,1145986,2059684,1458961,2496805,2604598,1549186,1854169,
    1914658,6106894,2089456,7850914,2098654,7895014,2980456,1486591,5618950,1198546,1841965,1594168,
    1468915,2648950,1968415,5689150],
   []⟩,
  ⟨8, [0,2,4,5,6,8,9],
   [8482059,8420589,8204598,8498205,7246098,7862490,7948620,7924860,7894206,8820594,8205849,8048259,
    7462098,7620948,2586429,7946208,7860924,2462859,7924608,7289460,8205984,7892064,8824059,8598024,
    6568029,8594802,8042598,7206489,7492608,8480529,8259804,7860294,1854602,7624098,2264589,7906284,
    8240859,7086249,6580269,1850462,7849206,7460892,7908462,2456289,7284609,7902648,7826094,7248960,
    7264890,2842965,2642589,8024958,2458629,2628459,2564298,8980425,1045628,7498260,8945802,7268094,
    8259480,7984062,1625084,6629805,8982045,8980254,7920684,7894620,8498025,7829604,4845609,7692048,
    6865029,7486029,6029658,1058624,2289645,7480692,8409825,7894260,8825940,8284905,7984206,4809456,
    8950824,7694820,8892450,2589624,8420958,7496082,4904856,6562980,6280659,7869240,2826495,2296845,
    4085964,4489605,4054689,2549862],
   [1652948,1489652,1496528,1564892,1548962,1892654,1526894,3485069,1895264,1285496,5589026,1628954,
    1452896,3480956,7245890,3548096,1954628,3549680,1269548,3968054,3695480,1894526,3504986,1269485,
    1852694,1659428,3806954,1945268,1526489,5068592,1896452,3805496,1954862,7425908,1528946,1286549,
    7590248,3850469,7485920,1546298,1492586,7584290,1495628,1562984,5680592,5065928,3549806,1485692,
    5902658,1492865,1456982,3086945,3508649,1968542,3956804,1692458,7482590,1869254,7409852,1529648,
    9924065,3049658,1865249,3496850,3590684,9609452,5659280,5026589,1248695,3480596,5268059,6024986,
    1296548,5569208,3409685,6948026,3945086,1468592,9294056,1249568,9624905,3548069,3560498,7248590,
    7094285,1265498,9429560,3058496,1824965,7290854,3850946,9649025,6608294,6208649,1862954,1284569],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group2_ok : group2.all check = true := by decide +kernel

private def group3 : List Row := [
  ⟨8, [0,3,4,5,6,8,9],
   [7896304,7304986,7630498,7693048,7039864,7489603,7496038,7304698,7036984,6853906,7903486,8483059,
    6685903,7603894,7860394,7689034,2654839,2845369,6906853,8498305,7046398,7938604,7034896,8305984,
    6839056,8430985,7863049,7490368,8035849,7038946,2564983,7680349,2396584,8094835,8308459,6390856,
    7390486,2356498,7034689,6539068,6659083,8038495,1403865,8834095,7469038,7906348,2543869,2698453,
    8493805,2369548,2468395,7938460,7346908,7604398,1043658,1504386,8540983,6638590,8980435,8309854,
    7086493,8403859,6506938,6895360,8034985,1436058,6965083,1506843,7948036,7063489,6038569,2469853,
    2438956,8983045,7849360,6369580,7463908,8854390,2485369,7034968,2536498,1356048,1054863,8509384,
    7463089,7608493,2865439,2645983,1685403,8058349,8549308,2548936,1345068],
   [1436958,1594368,1689345,1369458,1458936,1934586,1695438,1438695,7935048,1943568,6906843,7859304,
    7304598,1896435,1568943,1845936,6409386,7893054,6840693,7509348,1589436,6938406,1894356,7503498,
    1869543,1694583,7098534,7854903,1945638,1439865,1386945,1956438,7049358,7930548,7385049,7538904,
    1695843,7903854,7490385,1864395,1643589,1439586,1359684,6839046,7035894,6684903,6409836,1586934,
    7590483,4598406,7354890,7948503,7054839,1436985,4840596,1835694,1589643,1396458,6649380,1465938,
    6943086,7035489,4059846,1345968,4409685,7048593,7304985,6046983,6498360,1543689,4986540,1493865,
    7984305,7950348,7549038,1349586,7385094,1483596,5305986,6496803,7485930,1546893,1956834,4068495,
    4649850,4680945,4458069,1435968,1368945,6386904,4504698,4089465,5605983,1359486,1639584,6394806,
    1683594,1954386,1369584],
   []⟩,
  ⟨8, [0,1,2,3,7,8,9],
   [5870219,5702189,5987021,5208719,5021879,4108973,3798023,3023987,4971083,4310897,5781209,3980237,
    5198207,3802397,5209871,5812079,4107389,5897201,4389107,5072198,4839710,4173908,5180729,5217809,
    3379802,4891037,3238907,3978203,5120897,5720198,5819720,4937108,4109738,3290783,5210987,4398170,
    5972018,5718029,5820971,4073891,3390287,2917823,2872913,3279038,4390718,5270189,5719802,4817903,
    5192870,4089173,4710938,4789310,4108397,5298071,2298713,1780123,5702891,3072983,3790382,3807923,
    5012789,2382917,4893107,4983710,5207198,2978123,3872039,4790138,5078921,5791208,3809237,2817392,
    5208179,4387091,5720819,3039872,2123879,3728309,5980271,3083927,5027918,2971382,3207389,2318927,
    2182973,4790813,2739812,4839071,2387129,1320817,4180397,5971820,2713829,3039728,2172839,2283971],
   [3801397,3013987,4897102,4971028,4289710,4710298,4102978,3980137,4128970,3798013,3319807,4120897,
    4701289,3198037,4910872,3873019,3830179,3837901,4097128,4298701,4271089,3901783,3307981,2280973,
    3083197,4029718,4792108,2092873,3078391,3978103,4891207,4872910,3813079,3803917,3031879,4129087,
    4107298,3138907,4810729,4708921,3381907,4098712,4287109,4729810,3807193,2890237,2907823,2723908,
    3039187,1782913,3071983,3798031,3079318,4029871,2378902,4981702,2029738,2387029,4912087,4178029,
    4189072,2738092,2980723,4920178,4891720,1981372,3189307,1179283,1281739,2308297,3187093,4970281,
    1912738,1923817,9937210,8329081,3301798,4791082,3038971,1718392,2209378,2790238,8908321,3803197,
    2389702,2208739,3190738,9723901,3103978,2782930,1197283],
   []⟩,
  ⟨8, [0,1,2,4,7,8,9],
   [4481079,4498107,4810479,4107984,6728019,4981047,6019872,4810794,6018729,4107849,4479810,3270498,
    4801497,4780149,6201987,6872019,6801972,6187029,3897024,6297801,6280197,4978410,6017289,6021879,
    6198702,4417980,4148079,6270819,4980417,4804179,3704928,3970248,6072981,6782901,4978104,6819702,
    4184709,3289704,6021798,3470289,3207498,3702489,3089742,3024978,6987201,4798014,4714809,6780192,
    4741980,2284791,6027891,3702894,6790281,3498720,4749810,1127804,2124798,4149780,6820719,6197208,
    4048197,6192870,3974280,2912847,6902187,6708219,1741280,6208971,3890472,3829074,6702198,2241978,
    2891247,6981702,4781940,4784019,6729180,6971820,3402798,2417928,2792841,4109478,1847102,4980147,
    3790842,2271984,6219087,2178294,2794128,9481290,2421987,6120879,2192487,1081247,6901278],
   [5720918,3470198,3701894,5209178,3497018,5791208,3894701,5178920,3017498,3740189,5208791,5271908,
    3970418,3018749,3748901,5897210,3189704,3701489,3987041,3847019,5921870,5872091,5192087,2879024,
    3419708,1918274,2487902,3701948,1281749,3189470,5127890,2249087,1817924,5891720,5217089,3190748,
    5890172,3074918,2809427,1429781,3897401,2902487,3890714,3018974,1981247,1172894,1249817,2428097,
    3174098,3419870,5912708,1187249,2789042,2079428,2794028,1824719,2790284,2084792,1497281,3049718,
    2789420,1278194,2947802,1827194,1291847,5709821,2428907,1982174,3897104,5908721,1497128,1249781,
    5270891,1482791,1927814,8082149,1847129,1847921,2074289,1481297,2407289,5819207,1794812,2409827,
    2042897,1918247,5801972,1194728,2890274,3071498,1421987,1842971,5028917,1192847,2028974],
   []⟩,
  ⟨8, [0,1,3,4,7,8,9],
   [6731908,5417980,5179804,5798140,6897301,5809417,5148097,6189730,6301978,5941780,5180479,5780941,
    1840173,6930187,5094817,6793018,5981047,6908731,6789301,5814097,5981470,6389071,6730891,1701843,
    2178934,5049817,1784013,5798014,1417803,5980417,6371890,5419807,5817904,6901738,5104987,5814709,
    5978041,5174098,2138794,2913487,5908174,6031897,5147980,5187094,6097318,5791804,5840917,5479810,
    2379148,6319870,5094187,6390178,6873019,5407819,6019738,5078149,5740981,5904781,2493871,5840197,
    1384017,2917834,5408791,2973184,3730498,5079841,6719038,6137890,3047398,3890347,6738901,5801974,
    9890314,5408917,2479318,5470918,3387094,5709814,5019487,5714908,6013789,2749183,1418037,3837049,
    5819470,2917843,3843079,6891730,2834917,2149738,2139847,2483719],
   [2349087,2087934,2879304,2903487,1739841,4471089,4847109,2783904,1841739,4710849,2308794,1741983,
    2890347,1419873,1873941,1384179,4417098,2790483,2789034,8410983,4894170,2379048,5317980,1398417,
    8109843,2049378,2930874,8839410,2837904,4108749,1814397,2384790,4987104,4170984,2038947,2478903,
    5739180,2347908,4941708,2809374,4418709,4871409,5390817,5798310,5973180,2493078,2478390,2097348,
    4718940,2890734,8891430,2903874,2734890,5801397,1918743,1943781,9173490,4971804,8394810,8318094,
    1947813,5780193,5730918,5908317,2079483,9017394,2493087,1481397,5073891,1849713,2048397,1147839,
    4704891,2093784,4471809,5139708,4947108,5091378,4874019,1487139,1847193,1978143,5098731,8981340,
    5931087,1793841,4174890,1134987],
   []⟩,
  ⟨8, [0,2,3,4,7,8,9],
   [6823079,6982307,6798230,6308279,6230987,6309827,2879423,6832097,2428793,2394287,6780329,1473082,
    2942387,6230798,2827943,1703482,1348072,6732809,1840732,6327980,6923807,6083297,2792483,2278439,
    5948720,2487923,1734082,2239487,6782390,9082349,6098327,1847302,1083472,2283947,1302784,2427839,
    6930782,6987230,5897204,6097823,1304872,6328097,6279380,6073982,2794238,1720834,6302897,2378924,
    5284970,2924873,1347280,6802379,6078239,1823470,2874239,6029837,5497082,2427398,2892347,2798243,
    6873290,1870324,2794823,6209873,5849270,2482397,2842937,6370298,2947283,6738029,2342789,9209834,
    9423089,5084279,2273894,2924387,5247089,2287493,6987302,1082734,2493728,2497283,6809237,6320879,
    6298307,4038974,6092837,2472893,4793840,5209847,6037298,2428397,2432879,1370248,2948723,5470982,
    2237489],
   [3703498,3897304,1728349,3307489,1984732,3890734,1732984,8498023,8024839,8380249,1834972,1749832,
    1823479,3037498,1487329,1798234,3970348,1983472,3730894,1834729,3304978,3783049,3789034,3348907,
    3390748,3309874,3734908,1972834,1497832,3073894,3874930,3348790,1829734,3087934,1347982,3370498,
    8249803,3937048,1398472,3308749,1973482,3903874,1837294,8240983,8402398,3873490,1298347,8248039,
    3034897,3389704,8082394,1483279,8043982,4072489,4874029,3079348,8048293,1843729,5398720,1482973,
    3894703,3498307,8802349,4089724,3034978,1328479,1327894,1439782,3907384,3483970,4948072,1948732,
    5397208,1329847,1892374,3473098,3093847,4728094,4807942,8089234,1472983,1274938,3034789,3748309,
    8093248,4749280,5983702,4879024,5723089,5980237,3078934,1428793,3430978,1894732,1423798,4240987,
    1728394],
   []⟩,
  ⟨8, [0,1,2,5,7,8,9],
   [4857910,4591087,4910857,4781590,4795108,4578910,4109578,4915780,4879150,4159087,4087915,4891507,
    4108795,4150978,4958107,4790815,4185790,4815907,4509187,4908175,4091857,4517890,3802975,7271980,
    4087159,7129870,4789510,2259718,3980572,4879015,7198720,2718592,4851790,4578091,7712098,7872109,
    3580729,4810597,4951078,4580917,3708529,3987052,4758190,4187950,2972185,2752918,2291785,7120987,
    9518902,7719820,3728059,4079185,3207985,4159780,3870259,3027589,7807192,4780951,3805729,2189752,
    3820579,3597802,2125798,2571289,9281905,4089157,4185079,3705982,7897120,7128709,2591728,4510798,
    9902851,7097218,2271589,4581079,7781902,7198207,3975802,4790518,4859701,9295810,2287519,3859027,
    3075289,4158079,7109287,2829175,7108792,3975280,4180597,9291085,2192758,7190872,3809275,9281059],
   [3805719,3780159,3759801,3578019,3980571,2708925,3701859,3018579,2928705,2897025,3198057,2289075,
    2720895,2702598,3801975,3850179,2059728,6287109,6128709,6102879,3019875,1579182,2572890,6871029,
    1257981,3087519,2758902,1195827,3798501,3985017,2902875,1529817,2897205,2925870,3051879,3580719,
    6710289,3198705,3175089,1178295,1917825,3805197,1879125,3085971,6071298,3857019,6097812,8501892,
    1152987,6918072,2702958,1918257,2870529,6298710,3750198,1291785,3971805,3179850,3701589,6107289,
    1981725,9071952,3598170,3785091,6987210,3175809,1518297,6891702,8290518,2752890,9127590,1281579,
    2205987,1129587,1287195,1519287,1527891,2508729,3097518,1521987,8198502,2759082,1978125,2902578,
    1875912,9025791,2587209,1157982,2078592,1182579,2892750,2079285,1819752,2725980,3019785,1187592,
    6791028],
   []⟩,
  ⟨8, [0,1,3,5,7,8,9],
   [5501987,5780519,5798051,5805197,5518079,5051879,5519807,5879501,7370189,5805719,5980157,5580791,
    3783059,5857019,5791805,9158093,5507819,7987013,5059817,5790581,7037198,9590138,7398701,5809517,
    5780951,5978015,3503798,5018597,7708139,7870319,1578103,5957801,7013789,5185079,9093815,3357809,
    5019785,3907835,1810573,2738951,7701893,5197850,7197083,2897531,5580179,9085193,3803759,5598017,
    2713958,7183970,5108579,2753891,9059183,7189073,5758091,9081953,2539178,5157980,3087539,7817093,
    9190583,3805379,2573198,9015398,3378509,3578039,9018935,5718059,9190358,9589013,5098175,9915380,
    7983701,9851903,5078195,7903871,3398750,3780395,5970851,5589071,9380159,2157938,2571938,2578913,
    3738095,5758019,9013589,9180935,2159837,1108357,5795081,7731980,2531798,3930875,2187953,2791385],
   [4709158,4715890,4891570,4089715,4158970,4571098,4915708,4597108,4870915,4157089,1798135,4710598,
    4890751,1815793,2789053,4571890,1539817,4951087,4907518,2507893,1135798,4598710,4179508,4750891,
    1981357,4157908,1798513,4510987,6087931,2790538,4589071,1381597,1193857,6109387,1839157,4975108,
    6318907,1835917,1139875,2893507,9179035,4751980,4570918,4918570,1375981,4791058,1518397,2908735,
    6913087,1951783,1975813,4508971,2539078,2907385,1813975,2509738,4715908,4587190,4195078,2873950,
    4879150,2905378,1397581,4785910,4987501,1139587,2389507,9570193,6789301,4089157,9190573,6983107,
    4950718,1781539,2857093,4905178,2895703,1913785,4718590,1379815,4851079,2397850,1138795,4759108,
    6783019,9370519,6173098,2985730,8309851,6190387,1351978,1718539,1819753,1813597,1153987],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group3_ok : group3.all check = true := by decide +kernel

private def group4 : List Row := [
  ⟨8, [0,2,3,5,7,8,9],
   [7920378,7789203,7892037,7207938,7078923,5720598,7239078,7902873,7203789,9593820,7790238,5872059,
    7890723,1280357,2573892,7379028,9382095,9209583,7738920,1730285,5057289,5570298,1378025,7902387,
    1072835,1583072,2957238,9208359,5702859,4358790,9290385,1305782,9908523,9829053,7720893,9385920,
    7920783,9085293,9238095,9093825,1578302,7827093,7702398,1073582,7238907,4587930,9390852,2839725,
    1857320,1308572,7397208,7208793,9805923,4037958,4789035,4705983,4859730,4873905,1358270,1823075,
    2298753,4078935,5982705,4903857,2923578,2987253,4975308,2579283,5895207,2289573,5705829,4038597,
    5897520,1027835,1783205,9239850,7279038,4970538,7792308,4795803,7890273,4597308,4357980,9925803,
    5728059,7278039,5709825,5289507,1830572,5087295,4759038,2528937,1720835,5520897,2725389,4907358,
    2287539,2539782,2375298],
   [3850379,3798503,3985037,3503987,1829357,1378295,1857932,1793582,3538079,3503798,1359782,3507839,
    3085379,1795832,1783259,1732985,3380579,3035789,3875039,3053879,1327985,3379850,4789025,3350798,
    1973285,1278359,1583297,6780932,1932857,1598237,6320987,4590278,4725890,4279085,4897205,4759208,
    3980537,3805397,1832795,1297385,1589327,1579832,4297058,4890725,4592870,4257890,4579028,4875920,
    6073829,8328509,3758039,6329087,4289705,6928037,3079853,1593827,4587092,1375829,4209587,6793280,
    4782905,4520978,9759023,3950783,1295837,3573980,4907285,1982573,3805739,4905782,9250739,4728950,
    4025798,1953827,1785329,4582790,3985703,9923075,9527390,6307982,1378925,1935782,4908257,1592873,
    1859327,8825309,3980753,3579308,1238759],
   []⟩,
  ⟨8, [0,1,4,5,7,8,9],
   [3870459,7741089,3598704,7874109,3587049,7410879,3704598,3049875,7987410,2175894,2571948,7140798,
    1457801,2491578,1840157,7407189,3704985,2157948,2715948,6015789,7798410,1578014,7840719,7987104,
    7984017,2891475,2947158,1804517,2549718,7140987,6701958,6570198,9945801,6789501,7871094,1784051,
    6071598,7104879,9019458,2758491,6057198,1780145,7791408,6508971,2517894,2589174,7719840,9918045,
    2489715,7981740,6079158,2917584,9491805,7948710,2879514,7718049,1804175,3048795,9195840,3745809,
    1805741,7980471,2874915,2154789,6780519,7198047,1054718,1875140,2758914,6857019,7401978,1854107,
    9184095,3470598,2185479,7897401,6801759,6958701,2981457,7408917,1580417,2849175,3590874,7807149,
    3784590,2947581,7401789,6897510,2794158,2597814,3874095,9450981,6109857,6871590,7718904,6891507,
    3748095],
   [2759048,2578904,2490578,2904875,2057894,2705948,2549708,2897054,1845179,1984517,1819547,2870594,
    1541987,2589470,5508791,2489057,2905478,2089754,2475908,2894705,5058197,5875091,5790185,5587901,
    2058947,1485197,1457819,2904758,5519087,5905187,2890547,8185094,5095781,1198457,2054978,8051489,
    2570948,2487590,8180945,2847905,8809514,1478951,8510498,1549817,1981457,8450981,1415987,2945708,
    1987451,8194850,5978051,2095748,2875904,5019857,5189750,5590817,1481579,8941850,2049587,1895741,
    8891504,2509487,2407598,8145890,8984501,1154798,2458970,2589704,2587940,5081795,2509874,2890475,
    5805791,1418795,2758904,2048975,2508497,2570489,1481957,1958147,5917580,2709854,8149508,5917805,
    1798514,1945178,2085749,2950874,1948517,5951708,1714985],
   []⟩,
  ⟨8, [0,2,4,5,7,8,9],
   [6802579,6580279,6759802,6502987,6798025,6025987,7894207,6875029,6950782,6052879,6807952,7879420,
    6780295,6829507,7427890,6078259,1480527,6597802,6987502,7249078,6507829,7894072,1504827,6075298,
    6780529,7270948,6807259,6028795,1528074,6057982,4759480,6298057,2789245,6802795,6280759,7487092,
    6850279,7872940,7790248,7942087,7897240,6582709,6027589,6980257,6295078,6295807,7940728,7297408,
    2894725,7902748,6957082,1054827,6705982,6798502,7478920,6805297,7724908,6259780,7079428,9085924,
    9485290,1570284,6827059,6208759,7409278,9840529,4098475,2974285,9058429,4790584,4059487,7079842,
    1278054,6780952,4870594,9502498,9829540,1580724,6875902,1054278,4405789,6805279,7420978,9984052,
    4579084,7904782,7907428,2247859,2274958,2542789,4047985,4497850,2542897],
   [3705498,3570489,1849527,3857049,1795284,1487952,3985704,1528794,3057498,3705849,1952784,1798452,
    1529847,1854792,3897054,6402987,1485297,1782954,3704985,3498750,1547982,3975048,1452879,1928574,
    8204958,1297854,1582479,3504879,3487059,1279584,3087549,3045789,9074925,3890574,3507894,5792058,
    1257984,1845279,1879254,1792845,1849752,3789054,1784529,3957084,9092754,1498572,8598204,1452798,
    1947825,6024789,3489705,9940572,1945782,1295847,6078429,6827904,5897205,3489570,1985472,1978524,
    5572089,1587294,9204597,3950487,8549028,9579402,5728950,3049857,6279804,9427590,5589720,9904527,
    9290745,5789250,3478950,3790548,6702984,8258049,3547890,6024978,1549287,1275849,3495708,1954782,
    6284097,5082795,1475829,8405289,1972548,6248907,5972058,1257498],
   []⟩,
  ⟨8, [0,3,4,5,7,8,9],
   [7740398,7403789,7897403,7974038,6893057,6879305,7043987,7870439,6905837,6930578,7704389,7398740,
    6578930,2537948,7407398,2894753,7987043,1805437,1578340,1840357,2495738,7403978,7389704,2754893,
    1357840,1437805,7038974,2489375,6530987,7789403,2573894,7708943,2749538,6057983,6389057,7034789,
    2394875,7074398,9359480,6379085,6583790,1580437,2493587,6357908,7498073,2785493,6907583,2957348,
    6089537,7840379,6903875,1084357,7870493,2879354,7439708,2495387,1305784,6379580,6537890,2847539,
    6790835,7409873,7803497,7734890,1738405,1805743,2549378,7839740,7748039,2548973,2837594,5758490,
    7307948,2374958,6058397,5978045,7894073,7498703,6708395,2957843,6957308,2354987,9843590,7794038,
    5875904,2375984,2359478,2493758,2957384,5408597,2345789],
   [1843579,1598437,1837945,1984357,1945837,1458379,1834597,1579843,1435987,8498350,1783459,8830549,
    8983054,1483597,8509834,1978345,8354980,6879304,1583794,1359847,6930487,1584379,1859437,1795843,
    4874095,1479385,8504839,6493087,4459708,4097584,1843795,8058394,4598470,8450983,4749580,4975840,
    4485970,4705894,4894705,4489075,4587409,1397845,1849357,4749805,1584937,8348059,1937584,1473859,
    1758493,4780945,1573984,4408975,6348907,1834957,4945780,6380749,8983405,8045983,1349785,1375948,
    1784539,8398045,1954873,8508394,4704589,6308497,4740958,6749083,6079348,8805934,4095874,1948357,
    8953804,1845397,5059783,4098745,4857490,1389457,1943587,5078359,8548309,4094587,1439758,4549870,
    6374908,1987345,1735894,5908537,8809435,4584790,1984573,8380459,1749385,6980734,1347859,5083975,
    8389054,1453879,1435798],
   []⟩,
  ⟨8, [0,1,2,6,7,8,9],
   [3876902,3902876,4860197,4798601,3790286,4019867,4601987,3769028,4786019,3286907,4018697,3087692,
    3628790,4879061,3297086,3690872,3087926,3762908,3809267,3028976,4780196,4601879,8870291,2197862,
    2817629,3879026,8802971,4190687,3768092,4806917,4069781,2819762,3792680,3689702,3087269,3276890,
    3902768,8028719,3908276,3086297,3270968,4670819,2729816,3978602,2182967,4760189,8287091,3872096,
    8298071,2167829,2782916,4790618,3980726,3608972,8192807,2678192,4107986,8017928,8709281,8918207,
    8280179,4861907,2918672,8271809,3967280,2287619,2871962,2298761,3926078,8987012,1072618,3920687,
    8817290,8092178,3906782,4867019,2762981,2179286,2627198,2297816,8802719,2978261,8089712,2718629,
    2786192,3076298,8982701,2918726,2826179,2298617,2829617,2672981,9621908,4198067,8927810,1187260,
    4768190,3896720,4760819,2876219,2287961,9980261,1812670,9602981,2167289,2617289],
   [3190876,3876901,3719086,3901876,3687190,3769018,3087691,3671908,3816970,3708196,3908761,3196780,
    3078916,3019678,3187096,3769180,3690718,3967081,3916807,3701968,7870912,3169708,3790168,7218709,
    7709812,7182970,3871690,3867109,7120987,2298670,7097821,3091768,7128790,3086917,3890671,7721980,
    7129870,7209187,3971086,3697810,3817906,7297180,3918670,7071289,3780961,3876019,3670189,7178092,
    3908617,7981207,7291870,2872609,3170968,7912708,3689701,7079128,3908176,3980716,1916287,2607829,
    7189072,7718029,1729861,3960871,3018796,3076198,1672891,8089621,1167289,8921806,1268719,2760289,
    8619028,3197086,2792680,7107928,2608792,2078269,7281907,1761892,8102896,7921708,3716098,7028971,
    1978261,3786091,1829167,1978612,3879160,1629718,1698217,1286791,8286109,1826719,3716809,1827196,
    1172986],
   []⟩,
  ⟨8, [0,1,3,6,7,8,9],
   [5810679,5681079,5798106,5981067,5679810,5167980,5786109,5069817,5107869,5801697,5168097,5608179,
    3960387,5106798,5810796,3879063,5978610,5180697,5698017,3638790,5816097,3793608,5081769,5617809,
    5861079,3907863,1187603,5017986,1701638,1867013,5176809,3687903,9390681,3906378,5987160,5068179,
    3809637,3836907,5780619,5109786,5761098,5796810,1637081,3068793,5680179,3367890,2769831,5106987,
    8813970,3963087,1871036,1760183,2837619,8371980,1703816,9803916,5097681,5986017,5798061,8983701,
    3603978,1038671,2368197,2981376,9186390,5180967,2698371,5160879,8391870,9019386,3730689,8839710,
    5801967,5618079,3306789,9689013,2186973,5796108,5879106,9361908,3789063,8379180,3093786,1610873,
    8831790,1130678,2169738,2169783,2981763,5107689,9908163,2137689],
   [4701698,4897016,4170689,4198706,4970168,4706891,4017698,4869701,4687019,4197068,4018976,4701986,
    4967018,4890176,4701869,4670189,4069871,7987301,4871069,4768901,4018769,4689710,7301789,4981706,
    8913680,7830179,4970681,4706189,1867139,7730198,4186970,4901768,1819763,1176398,4016897,7870319,
    4069718,4807196,1397681,4189706,2087936,2768093,2976803,8109386,2367980,1981673,4076918,8398106,
    4871906,1739816,7783019,2809376,4619870,7031987,1716839,1137986,7301879,4679018,4916708,2369870,
    4091876,1861739,4817690,7980731,2930678,8908631,2378069,4698710,4670198,7019837,8613809,1687391,
    1817693,4790816,2396807,4608791,4167089,7380971,9391760,2078396,2968703,1618793,1693187,7793081,
    4987061,1678931,1671398,2063879,1916783,2309876,9016973,1168739],
   []⟩,
  ⟨8, [0,2,3,6,7,8,9],
   [5287069,8780329,5720698,5872069,8302987,5207689,8978302,8032879,8037298,1706832,5068729,5829706,
    8028973,5708269,5987026,8728039,5076982,8739802,8893702,8023789,5209876,5970826,8370289,2279683,
    5298670,8830297,2697823,1306728,1630782,5682970,8802739,5270986,8703982,5069782,1768302,8897032,
    5807296,8378029,8970238,2238769,2397286,2823976,2692783,4603798,5072896,1736028,2927386,1678032,
    5698702,2382796,2627983,8297803,2968723,8039728,5097268,8973802,8890372,2782639,2827693,8798032,
    5086729,5026879,8083927,4789630,4678903,5987602,5072689,8279830,8870293,4389607,8983072,8327809,
    2932876,8839072,4306897,5762098,1280367,1078326,5680729,2382976,2928763,8203879,9986203,8037928,
    5907268,2896237,4763089,1830276,2863729,2937268],
   [4602798,4789602,1736298,4960278,4796028,1873629,4260789,4062897,1328769,7730928,4076289,7278930,
    3903687,3687903,1329876,1987362,1698732,4607289,1732689,7892307,1369728,3790368,4627890,3836907,
    1936872,4097628,7893270,7307892,8968032,8039862,7327098,1289736,1768932,4029678,3639087,8036982,
    8830269,3796083,1892736,3679038,1372986,4286079,4089762,3368790,1732968,1987623,4026879,4760289,
    1879362,3096387,4789260,7309287,4607928,4982607,8083296,4790628,8869023,1836792,7872930,7902738,
    1293768,8380692,3368079,9276093,1739286,7729038,4970628,3609387,8629380,8683092,3938067,3306978,
    7702893,4978260,1672389,7283790,1796832,1687329,4062789,1368972,3390687,1873296,3036897,1279368,
    3798036,8698302,3876903,3879306,7789023,1672893,4892760,1876239,1263879,1927368],
   []⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group4_ok : group4.all check = true := by decide +kernel

private def group5 : List Row := [
  ⟨8, [0,1,4,6,7,8,9],
   [6760198,6601978,6019768,6897601,6076198,3706894,3947068,6768901,3694708,6789061,3709468,3670948,
    6679018,6018976,6876019,3870694,6607189,2861497,6701689,2798164,6790618,2647981,6016897,6189706,
    2986147,1701486,3864970,6876901,2817649,3970468,6607891,6701968,2796481,6067918,3470689,6901876,
    6860719,8407819,1870146,8417098,2187964,2498617,6690187,1014786,1418706,6061987,8149870,2816479,
    2179486,1840671,8947810,6980761,3468970,3904768,2619784,6601798,2498176,6170698,2648917,1764801,
    8978410,2816947,8708914,8809714,2476819,3974608,6798016,3098764,2786194,2478691,6689071,8081947,
    6198067,6179608,1017864,8897140,2461879,6190786,8189740,9980146,8174908,2846179,3089647,2816974,
    3970864,8981704,8748109,2918647,3498706,8048179,2169478,3498670,6068791,2864791,2491768,2146798],
   [5687910,5691087,5168790,5879160,5910867,5796108,5109678,2649807,2807964,5789610,2786094,5816790,
    2079864,2647980,5167908,2498607,2608479,5961087,5790816,2764809,2964780,5618907,2098764,2980647,
    2609487,2796480,5968107,1469871,5810967,5096781,2860794,2806497,2064987,2486079,5089176,1187946,
    5786910,2987604,5679108,8169840,2478690,2870649,1768914,7147809,5106879,8691840,2760498,2480967,
    2809647,5901678,1847691,8084619,1674189,1917684,2679480,8416809,8940861,2948067,1894176,5619078,
    2798460,2690784,5087961,5910768,1174896,2864970,1491876,2806479,1416978,2084769,2948076,2607894,
    7497810,1987164,1174689,1846719,5680791,1971648,1791486,7978410,1719648,2476098,1468917,5906817,
    2086497,2078964,5701689,2976804,9914670,1489761,7410897,1879146,2068794,1184796,8916840,1467819,
    1698741],
   []⟩,
  ⟨8, [0,2,4,6,7,8,9],
   [6682079,6820769,6968027,6802796,6206879,6698207,4786049,4860479,4798604,6268079,6679820,6026798,
    4604789,6207986,9628094,6980276,6269807,6620987,6986207,6802679,1684702,6078269,6260789,6978620,
    4804967,9860294,9086294,6798026,4480796,9496280,6627809,9480962,4640798,9948602,9094862,9046982,
    4964807,6680297,6029867,9429680,6892607,9068249,6786092,6982067,6280679,4960784,1768042,6807269,
    8840297,6798260,1827046,1467802,6082769,8402978,6678029,1720864,6960278,1840276,9809624,1670482,
    4649780,8897420,6207896,6928607,9926084,1802764,2946827,6879062,4648709,9264908,9462980,6069287,
    1628704,6826079,8972408,1280746,6208697,6769802,6896027,4840976,6607829,2782649,4407896,9294860,
    9920648,9246809,1782604,6602798,6028679,8208497,2789462,8298074,2874629,8240879,2869427,2987624,
    6297860,9249068,6978206,1260784],
   [3074968,3890674,5768920,3689074,3904768,3706894,3697048,3489706,3749680,3748096,3876904,5208976,
    5920876,3674890,5679208,3094876,7407928,3907486,3087694,3790468,5692087,5687902,1298476,1274689,
    3609478,3947068,8698402,3096748,3876940,3760948,3968704,7408792,8824096,5027896,1674298,3467908,
    7092478,3746809,7489027,3670489,5896720,5702689,1486729,3476098,1947682,5902876,3648970,7780924,
    3067489,8968024,5682970,5290768,9492607,8842069,1849726,3906487,1872469,7240897,1284976,3049768,
    5076892,5680972,8684029,5972086,1429867,3890764,7879240,1948276,5876209,5807296,3748906,5097286,
    9796402,3407689,9704629,3697408,1629748,9946072,1824769,1926487,3648790,3487609,5268970,7980724,
    1249876,3049687,3496078,9260479,7907824,1879462,5902768,1647298,1726948,7048729,3098467,1298764,
    1248679],
   []⟩,
  ⟨8, [0,3,4,6,7,8,9],
   [5476980,5809476,8407389,8874039,8398740,8740398,8403897,5847690,8439870,5804769,5780946,5948076,
    8987403,5476809,5478096,5680479,8097843,8984370,8374098,5794806,2968347,8840397,2647839,5709846,
    5780694,8403978,6793068,1837046,8740983,2468793,2398467,8708439,5946807,8340789,6390687,8970438,
    5698470,8089743,5796840,2768394,8894073,6638790,2379864,6789063,5409867,6068937,5794680,8798403,
    1483706,5846970,2386479,2486397,2934786,5470986,1684703,2863794,8837049,6378906,5967084,2983647,
    6903687,2839647,2783964,2639784,9943608,8703849,2789436,1406873,1673048,5048976,1460738,5087496,
    5468079,2368947,1730684,6063978,5647980,5864790,6367890,2987643,8790843,8809347,8498703,5097486,
    5604987,6309678,2938467,5987604,2346798,2463879],
   [4704689,4687049,4870469,1473698,1894736,4047698,1987436,1738946,8843960,1689473,4698704,1438769,
    4670498,1947368,8069843,5368097,8406983,4406789,5809376,4876049,1943876,1436897,1697438,5690783,
    1874396,8460839,4746089,1374689,4897064,5837690,5097836,1369784,4974068,1947683,1876943,5683970,
    1394768,5768390,4984706,1487369,1347896,4467089,7730894,5830967,1398476,4980476,1368974,7389047,
    1946738,1783469,5369807,1743986,4048679,4689740,5078396,5098763,1687394,5806937,1497386,4498760,
    4809764,5096837,7304798,8603984,5673908,4049768,8398406,4607849,4406978,7387409,7890374,1467938,
    5389076,7738490,1673489,1789346,4046879,4479860,5083967,1734698,4879046,4987604,1397684,1968437,
    4894760,5073689,4846790,4978406,8039468,4984076,8968304,7970384],
   []⟩,
  ⟨8, [0,1,5,6,7,8,9],
   [3765980,3809765,3680759,7876019,7087619,3698075,7618709,7760819,3807659,3580976,7716089,7168079,
    7781609,3976580,3567809,3658097,3098576,7817960,7701896,7670981,7980761,7687109,3985670,3759806,
    3086975,7189760,7608179,7160978,7897016,7098167,7816709,7970186,3597680,7601789,3857069,7076819,
    3976805,3609875,3085796,3908567,3967085,7068971,2891765,8570891,3867590,7801679,7718069,3675809,
    7816097,3850967,7180769,3586079,7167089,7170896,7897601,8791508,2576189,3068759,7198706,8850791,
    3796085,9185609,2516987,7970618,3860975,7986071,8751098,1817065,2679518,8715890,3980657,2985716,
    7097681,3789605,7796801,1518760,7078169,3809756,2561789,7107869,1051876,3798056,8705198,3756809,
    8751980,7176890,1876015,7697180,1856701,8908751,1685710,2719586,2986751,7179068,8190785,8517908,
    3809675,3895076,2196758,9801596,9956108],
   [6761089,6976108,6897610,6610897,2658709,6109768,2970865,6106789,2589760,6791608,2657098,2708965,
    2870659,6617089,7571809,7875019,6071689,2897056,2075896,6689170,6891760,6089617,6608791,2865970,
    2956708,2705689,6716098,6107896,2570968,2097568,2987065,2970586,6896107,7570189,6879160,2589706,
    2069875,2968570,7051879,1198765,6170698,6607918,2067589,7508197,7057981,2765890,7798501,2687059,
    2605798,8089165,2760985,2896750,8156098,7197085,1719856,1561897,7185079,7587091,2985706,8918560,
    7159708,1617985,2670598,7095781,2675890,2068957,6168970,7759801,8691850,2876509,2967058,8096518,
    1679158,6670981,1687195,7089571,1957681,8905186,2807596,9509716,2675089,6061978,6790681,8095618,
    1769185,2508679,2056789,8861905,2698750,1916875,2089576,2759086,7079815,6180967,1698157,8168509,
    1791586,2578096,7810579,7590187,8569081,1687519,2950867,1197856,1195678,1561987],
   [(0, 3124987650, 2431987650),
    (900000, 3024198765, 2430198765)]⟩,
  ⟨8, [0,2,5,6,7,8,9],
   [4659087,4865907,4906587,4790865,4587960,4908657,4786590,4607895,7768920,7792068,4589607,4078965,
    7679208,7267908,7620978,4860795,7726890,8702859,4096578,7897620,7208967,8028579,8857029,4896057,
    9652980,4879605,8025798,4586079,8502789,7076892,7962078,7869270,7278690,8870529,4958760,7920867,
    4609578,8798052,4859076,8270859,7276098,4690587,9560892,2972685,8705289,4657908,8897502,8805972,
    8982570,4068957,1056782,7720986,4095687,8579802,7790628,7687920,8970285,8958027,7206978,1768502,
    1602587,7089267,2659728,8298057,4609857,4960875,7862097,8025879,8758290,2256897,8507982,4789065,
    7780926,1705682,4796085,7287906,9285609,2782659,4956780,7679082,2975862,4670985,1028765,7270896,
    7286907,2762589,8507928,9826590,2925768,1268750,1528067,2856729,1265807,2657829,4587690,1587260,
    7860792],
   [3850769,6268079,3769850,3098576,6680279,3785096,6782609,6269807,3509876,3576809,6607982,6826079,
    3978506,6798260,3085769,7758920,3856790,3850976,6806927,3768509,6298067,3907856,3857096,6028679,
    7592078,6820796,3076985,6679802,6082697,3986750,3567980,6978026,1865729,6960782,6609827,3507698,
    6078269,7572890,3079856,3985076,8802569,7589207,6207869,3950687,1589762,1567289,6026879,3580796,
    6796082,7720598,3697850,6279680,6682079,6780269,1768592,6806792,7905728,8650289,6698207,3659708,
    6068927,3590876,9927065,3096857,7752908,6926807,3568097,6076298,9659270,1625789,7287590,1597682,
    3506897,7528907,8586029,1678952,3850967,6082967,8520689,1986572,8502968,1967285,1627985,7270598,
    7892570,1762985,3508697,6968720,3578069,9657920,3956807,3780596,8895026,1258697,7782590,7598720,
    3059687,3607859],
   [(0, 4123987650, 3421987650)]⟩,
  ⟨8, [0,3,5,6,7,8,9],
   [5805769,5768059,5780569,5769805,5798506,5057869,5506987,5985076,5850679,5587069,5978056,5570698,
    5805976,5859706,5976805,5068579,5706859,5805697,2539876,7796038,2753689,5970685,5069857,5857096,
    2537698,5698075,7960378,8598730,8785309,2568973,5580769,1876035,2867539,5680597,5708569,1785603,
    8530879,2689753,8073589,5856709,8873059,7307896,8975830,8357809,2896573,7367089,5697850,2875396,
    8987350,5059687,8809735,7607389,9685390,7703698,5975068,1078365,7679038,9658093,1356078,1560738,
    1536807,5506879,9053968,9538609,2756893,2398756,5758069,9369850,5569780,9905638,7638970,9568093,
    5780596,9695803,8035897,1650378,7938067,5056978,2573896,9350896,9386509,5675980,9380695,8975083,
    7806379,9389056,8953708,9963085,7907863,9603895,2387965,9609583,2589673,2893756,2356798],
   [4706958,4670895,4897065,4689570,4659708,4895706,4759068,4765890,4708965,4970658,4096758,4706589,
    4576098,6683790,4590768,4068975,4957608,6368907,6609387,4870965,4087695,4958670,6796380,4675908,
    6768093,4890675,6860937,6836790,6387906,4589076,4907586,4095876,4568790,6907863,6936078,6093687,
    4067958,4905768,8630589,4708695,4870596,6687930,6609873,1365789,4596870,6908637,6789360,8865309,
    8358069,6693807,4809576,6079386,4758906,6380967,4869075,6369087,4059687,4857096,6603879,6780936,
    6637908,1387659,4570986,4875960,6860379,6903867,8385069,9975360,1396587,6690387,1879635,6086937,
    6896307,4658097,6063987,8093865,9950376,4568709,4608795,1763598,8509683,6789603,8835960,6708639,
    1687953,1978365,7597803,6876903,1375896,1389567,7735980,1675983,1356789],
   [(0, 1249387650, 4321987650)]⟩,
  ⟨8, [0,4,5,6,7,8,9],
   [6605798,6860579,6986057,6506987,7460978,6056879,6798605,6065897,7640789,7746098,7897640,6798056,
    6850697,7609748,7794608,6785069,7489760,6890567,6679850,7648970,2765489,6067985,7467098,6569807,
    6985607,6698507,7964870,7970468,2987654,7704689,6950678,6069587,6607958,7604897,2879654,7760948,
    7479608,2857964,7896047,7408976,2946578,2564798,7987046,7089467,9450986,6695087,6586790,1507846,
    7847609,2476859,8097548,2764895,1456078,8845097,7986470,6056798,6796580,1085746,6809765,8478950,
    7609874,1478560,8780594,8790845,9546809,9680549,1650487,9654089,6958067,8058794,6679805,7876904,
    2457896,2647985,6650897,9895406,6567980,2796485,1568470,6876950,8985074,1076854,1860457,6859706,
    7648709,9456809,2954867,8598740,6506798,2576489,6796085,2495876,6805796,6806579,2486795,1854067,
    2467958,6875069,7940687,2457869,6086975,2475896],
   [6604798,6046879,5790568,5769058,5876950,6406987,6896047,5587690,6860497,5568907,6049867,5809576,
    6064789,5875096,7089547,6067948,7579408,5507896,6479860,5950876,6784069,6690487,5756908,7059478,
    7407589,5795086,6980647,7508947,6648079,7789504,7945078,7450798,6894607,7098754,6064897,6806479,
    5689570,7745890,6469807,7987054,7847509,1654879,6790846,7984570,5058976,7750894,1698547,7475098,
    5905687,7548790,6867904,1965487,6684097,5895706,9547609,7970458,7409785,6048697,6460978,7704589,
    8468950,6894760,6098467,6946807,6690874,7407958,1675894,1759468,7478509,8450869,1798456,5509867,
    5580967,7057489,6768409,9096547,7574890,9950746,7840579,9465709,6086974,6094768,7958740,1478965,
    1546798,7570948,8654089,8860549,1896457,1956478,7908547,6740968,1546897,9509674,9976054,1658794,
    6748609,1589746,1985674,6074698,8890456,1476985,1479586,7504978,1487659,6890467,7798540,1469857],
   [(0, 2013987654, 1320987654),
    (788889, 2349108765, 9421308765),
    (798889, 2134098765, 9432108765),
    (888889, 2134098765, 1432098765)]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem group5_ok : group5.all check = true := by decide +kernel

private def rows : List Row :=
  group1 ++ group2 ++ group3 ++ group4 ++ group5

private theorem checked : rows.all check = true := by
  simp only [rows, List.all_append,
    group1_ok, group2_ok, group3_ok, group4_ok, group5_ok, Bool.true_and]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem labels : rows.map (fun r => (r.lead,r.ds)) = schedule := by
  decide +kernel

theorem strong (N : ℕ) (hN : 10^10 ≤ N) (hp : IsPandigital N)
    (hsize : (insert 9 (lowSet N)).card ≤ 6)
    (ht : N / top % 10 ∈ leads) (hz : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) :=
  assemble rows checked labels N hN hp hsize ht hz

end ZeroBands

open ZeroBands in
theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H2_R1.H3 := by
  intro N hN _ hp h
  obtain ⟨hcard,hz⟩ := h
  apply strong N hN hp
  · apply (Finset.card_insert_le 9 (lowSet N)).trans
    unfold lowSet
    omega
  · simp [leads, show N / top % 10 = 8 from hz.1]
  · exact hz.2
