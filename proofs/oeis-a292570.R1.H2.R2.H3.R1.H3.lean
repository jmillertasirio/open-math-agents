import OMAReductions.R_oeis_a292570_R1_H2_R2_H3_R1
import Mathlib

/-!
# A292570: six distinct low digits, digit 9 is 8 with a low zero

Extends the six-place approach from #323608 to seven-place suffixes.
The bound on N is not needed. The proof also covers seven distinct digits in
the last ten places provided one of them is 9. Positions start at zero.

Adding a ten-digit partner m can increment the high part N / 10^10 by at
most one. This can erase only nines and at most one more digit. Extend the
low digit set together with those two digits to an eight-element set ds.
It suffices to get every member of ds into the sum.

Split N into its high part, digit 9, and the bottom nine digits. If the
bottom nine digits are below 500000000, choose m with the same property;
otherwise choose m in the other half. This controls the carry into digit 9.
We try to put one digit of ds there and the other seven at the bottom.
A 10000000-bit mask covers all possible seven-place inputs simultaneously.
Bit j of a bag represents a partner ending in 9999999-j. Each entry t*10^7+y
in the certificate proposes leading digit t for m and suffix y for N+m.
Shifting the doubled bag by 9999999-y handles subtraction modulo 10^7.
Only the few missed inputs need explicit pairs, ordered modulo 10^9.

The masks, selections and even the coverage of the scheduled digit sets
are checked in the kernel. No external data is trusted. The digit and
carry lemmas build on PRs #319133, #319795, #319927, #319992 and #320258.
-/

namespace ZeroEight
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

def masks := (List.range 10).map fun d => has d 7

def ones (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 n) 1

def allSeven (ds : List ℕ) : ℕ :=
  ds.foldr (fun d b => Nat.land (masks[d]?.getD 0) b) (ones 10000000)

def prefix3 (a c : ℕ) (ds : List ℕ) : ℕ :=
  let l := if c == 0 then List.range 10 else (List.range 10).reverse
  l.foldl (fun x i => if i == a || ds.contains i then x else Nat.add (Nat.mul x 10) i) a

def ok (a c : ℕ) (ds : List ℕ) : Bool :=
  let h := prefix3 a c ds
  Nat.beq (Nat.div h 100) a && Nat.beq (Nat.div (Nat.mod h 100) 50) c &&
    Nat.blt 0 a && Nat.blt a 10 && (List.range 10).all (fun i => ds.contains i || (bits 3 h).testBit i)

def sevenes := (List.range 10).sublists.filter (fun ds => Nat.beq ds.length 7)

def bag (a c : ℕ) : ℕ := sevenes.foldr
  (fun ds z => if ok a c ds then Nat.lor (allSeven ds) z else z) 0

def twice (a c : ℕ) : ℕ := Nat.lor (bag a c) (Nat.shiftLeft (bag a c) 10000000)

def table := (List.range 2).map fun c => (List.range 10).map fun t => twice t c

def stripe (ds : List ℕ) (lead c z : ℕ) : ℕ :=
  let t := Nat.div z 10000000
  let y := Nat.mod z 10000000
  let u := Nat.mod (Nat.add (Nat.add lead t) c) 10
  if ds.all (fun d => Nat.beq u d || (bits 7 y).testBit d)
  then Nat.shiftRight (((table[c]?.getD [])[t]?).getD 0) (Nat.sub 9999999 y) else 0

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

theorem seven_sound {ds : List ℕ} {j : ℕ} (h : (allSeven ds).testBit j = true) :
    j < 10000000 ∧ ∀ d ∈ ds, d < 10 → ∃ k < 7, j / 10^k % 10 = 9-d := by
  induction ds with
  | nil =>
    rw [allSeven, List.foldr_nil] at h
    exact ⟨full_bound 10000000 j h, by simp⟩
  | cons d ds ih =>
    change (masks[d]?.getD 0 &&& allSeven ds).testBit j = true at h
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
    ∃ ds, ok a c ds = true ∧ (allSeven ds).testBit j = true := by
  unfold bag at h
  generalize sevenes = l at h
  induction l with
  | nil => simp at h
  | cons ds l ih =>
    rw [List.foldr_cons] at h
    split at h
    next hok =>
      have hu := (Nat.testBit_or (allSeven ds) _ j).symm.trans h
      rw [Bool.or_eq_true] at hu
      exact hu.elim (fun hb => ⟨ds,hok,hb⟩) ih
    next => exact ih h

def Partner (m a c : ℕ) :=
  IsPandigital m ∧ m < base ∧ m / top = a ∧ m % top / 500000000 = c

/- A bit j in a bag gives a genuine ten-digit partner, including its
leading digit and which half contains its lower nine digits. -/
set_option maxHeartbeats 1200000 in
theorem bag_sound {a c j : ℕ} (h : (bag a c).testBit j = true) :
    j < 10000000 ∧ ∃ m, Partner m a c ∧ m % 10000000 = 9999999-j := by
  obtain ⟨ds,hp,hb⟩ := bag_exists h
  obtain ⟨hj,hs⟩ := seven_sound hb
  simp only [ok, Bool.and_eq_true, beq_iff, Nat.blt_eq, List.all_eq_true] at hp
  let v := prefix3 a c ds
  change (((v / 100 = a ∧ v % 100 / 50 = c) ∧ 0 < a) ∧ a < 10) ∧ _ at hp
  obtain ⟨⟨⟨⟨ha,hc⟩,ha0⟩,ha1⟩,hd⟩ := hp
  let m := v * 10000000 + (9999999-j)
  have hm : m / 10^7 = v := by dsimp [m]; omega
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
    exact digit_mem _ m ((Nat.pow_le_pow_right (by decide) (show 7+k ≤ 9 by omega)).trans hlo)

theorem table_sound {a c j : ℕ}
    (h : (((table[c]?.getD [])[a]?).getD 0).testBit j = true) : (twice a c).testBit j = true := by
  by_cases hc : c < 2
  · by_cases ha : a < 10
    · simpa [table, hc, ha] using h
    · simp [table, hc, ha] at h
  · simp [table, hc] at h

theorem shift_partner {N a c y : ℕ} (hy : y < 10000000)
    (h : (twice a c).testBit (9999999-y + N%10000000) = true) :
    ∃ m, Partner m a c ∧ (N+m) % 10000000 = y := by
  change (bag a c ||| (bag a c <<< 10000000)).testBit _ = true at h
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
    (h : (stripe ds lead c z).testBit (N%10000000) = true) : Covers N ds := by
  unfold stripe at h
  dsimp only at h
  split at h
  next hds =>
    let y := z % 10000000
    let t := z / 10000000
    change ((((table[c]?.getD [])[t]?).getD 0) >>> (9999999-y)).testBit (N%10000000) = true at h
    rw [Nat.testBit_shiftRight] at h
    obtain ⟨m,⟨hp,hb,hm,hhalf⟩,he⟩ := shift_partner (Nat.mod_lt _ (by decide)) (table_sound h)
    have hu : (N+m)/top % 10 = (lead+t+c) % 10 := by unfold top at *; omega
    refine ⟨m,hp,hb,?_⟩
    intro d hd
    have hhit := List.all_eq_true.mp hds d hd
    change (Nat.beq ((lead+t+c)%10) d || (bits 7 y).testBit d) = true at hhit
    rw [Bool.or_eq_true, beq_iff] at hhit
    rcases hhit with hhit | hhit
    · rw [← hhit, ← hu]
      exact digit_mem 9 _ (by omega)
    · obtain ⟨j,hj,hjd⟩ := bit_sound hhit
      change (N+m) % 10^7 = y at he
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

/-- For an exception either give a single pair, or index pairs by digit 7. -/
def extra (lead : ℕ) (ds : List ℕ) (x p q : ℕ) : Bool :=
  pair lead ds 7 x p q || ds.all fun d =>
    pair lead ds 8 (x+10^7*d) (p / base^d % base) (q / base^d % base)

def escapes (lead : ℕ) (ds : List ℕ) (es : List (ℕ × ℕ × ℕ)) : ℕ :=
  es.foldr (fun e b => if extra lead ds e.1 e.2.1 e.2.2 then Nat.lor (Nat.shiftLeft 1 e.1) b else b) 0

theorem escape_sound {N lead : ℕ} {ds : List ℕ} (hN : 10^10 ≤ N) (ht : N / top % 10 = lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ ds) (es : List (ℕ × ℕ × ℕ))
    (h : (escapes lead ds es).testBit (N % 10000000) = true) : Covers N ds := by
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
        · have hh' := List.all_eq_true.mp hh _ (hd 7 (by decide))
          apply pair_sound (r := 8) (by decide) hN ht (p := p / base^(N/10^7%10) % base)
            (q := q / base^(N/10^7%10) % base)
          rw [Nat.mod_pow_succ]
          exact hh'
      · exact ih h
    next => exact ih h

def leads : List ℕ := [8]

def allowed (ds : List ℕ) := ds

def eligible (a : ℕ) (ds : List ℕ) :=
  Nat.beq ds.length 8 && ds.contains 9 && ds.contains a && ds.contains 0

def zeroCase (L : Finset ℕ) : Prop := 0 ∈ L

structure Row where
  lead : ℕ
  ds : List ℕ
  lo : List ℕ
  hi : List ℕ
  ex : List (ℕ × ℕ × ℕ)

def side (r : Row) (c : ℕ) : Bool :=
  let a := span (allowed r.ds) 7
  let b := cover r.ds r.lead c (if c == 0 then r.lo else r.hi)
  Nat.beq (Nat.land a (Nat.lor b (escapes r.lead r.ds r.ex))) a

def check (r : Row) := side r 0 && side r 1

theorem check_sound {N : ℕ} (hN : 10^10 ≤ N) (r : Row) (ht : N / top % 10 = r.lead)
    (hd : ∀ i < 10, N / 10^i % 10 ∈ r.ds)
    (ha : ∀ i < 10, N / 10^i % 10 ∈ allowed r.ds) (hv : check r = true) : Covers N r.ds := by
  let x := N % 10000000
  have hx : (span (allowed r.ds) 7).testBit x = true := span_mem ha 7 (by decide)
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hv
  let c := if N % top < 500000000 then 0 else 1
  have hc : side r c = true := by unfold c; split <;> assumption
  have he := Nat.eq_of_beq_eq_true hc
  change span (allowed r.ds) 7 &&& (cover r.ds r.lead c (if c == 0 then r.lo else r.hi)
    ||| escapes r.lead r.ds r.ex) = span (allowed r.ds) 7 at he
  have h := congrArg (fun n => Nat.testBit n x) he
  rw [Nat.testBit_and, Nat.testBit_or, hx, Bool.true_and, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨z,_,hz⟩ := (union_iff _ _ _).mp h
    have hhalf : N % top / 500000000 = c := by unfold c top; split <;> omega
    exact stripe_sound hN ht hhalf hz
  · exact escape_sound hN ht hd r.ex h

def schedule := leads.flatMap fun a =>
  (((List.range 10).sublists.filter fun ds => eligible a ds).map fun ds => (a, ds))

def lowSet (N : ℕ) := (Finset.range 10).image (fun i => N / 10^i % 10)

/-- No upper bound on N. Seven distinct low digits are also allowed when
one of them is 9. The sole size restriction is after adjoining 9. -/
theorem assemble (rows : List Row) (hc : rows.all check = true)
    (hs : rows.map (fun r => (r.lead,r.ds)) = schedule) (N : ℕ) (hN : 10^10 ≤ N)
    (hp : IsPandigital N) (hsize : (insert 9 (lowSet N)).card ≤ 7)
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
    (show (insert 9 (lowSet N)).card + 1 ≤ 8 by omega)
  obtain ⟨S,hin,hS,h7⟩ := Finset.exists_subsuperset_card_eq hsub hlim (by decide)
  let ds := (List.range 10).filter (fun b => decide (b ∈ S))
  have heq : ∀ b, b ∈ ds ↔ b ∈ S := by
    intro b
    simp only [ds, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨Finset.mem_range.mp (hS h),h⟩⟩
  have hdsS : ds.toFinset = S := by ext b; simp only [List.mem_toFinset, heq]
  have hlen : ds.length = 8 := by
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

private def row1 : Row :=
  ⟨8, [0,1,2,3,4,5,8,9],
   [65291083,59152840,58502419,62589310,72438190,65029318,60831592,63129850,49183540,63258910,
    69850312,62351908,63190852,74198230,62503819,58205491,52908541,62915380,40481395,73420891,
    65198302,73204819,70438291,74910283,63298051,52540981,69328501,79802431,61295830,68931052,
    60398512,62391085,78023914,71980342,58214509,62350189,68219305,60538129,74102839,68029135,
    54902185,74132890,50849521,48314590,61905328,71320894,60983512,60198523,68130529,54951820,
    73984201,54025891,78912340,68953012,62059183,54219058,52041985,55108942,51258049,61052893,
    72904813,65123890,78294031,73219480,72013849,65108293,60531289,68351290,72380419,51495028,
    60183295,65018329,54029185,51489250,41859430,72908341,79048312,62158093,69285130,60831259,
    28953421,72130498,45309184,74120389,50495281,52541809,74908132,71389420,63102958,25149382,
    62815309,69235108,70923184,50518492,68315902,55210984,63502891,68019523,59054821,74801923,
    55098142,68935102,44153980,71829340,52981045,61928350,61589032,60239815,68310952,54921058,
    68359012,73281049,71482093,68302915,72419380,63910258,50258491,50952418,69381025,49054831,
    71948023,63081295,23924185,13851204,68925031,63091825,72094183,60918253,55284190,54059218,
    72319048,72804139,10543812,51945208,74389210,79280134,70184923,50215894,52019854,71320498,
    32453098,65013928,39235048,74093821,72180394,65289310,72801349,51428095,74809213,32534980,
    40853194,50845219,74928013,73194802,69052138,59520841,62503918,62305891,65019382,65893021,
    79082413,58219405,74892103,71493802,51890452,71280493,70912438,78349201,54519208,78410923,
    73419820,72489103,51954280,63510928,78042913,71208349,63210598,63152890,58154209,74902381,
    50921854,70812394,58194205,23892154,62519830,73018294,65183029,72341098,70189243,74109823,
    73490218,78439021,32380594,65192380,70193842,70193284,71342809,69803125,63012985,69081523,
    60932851,73291840,69251380,54509821,79204183,62859031,70913824,61839502,35342908,62501938,
    79341208,51402895,71248390,68012395,79340821,33284905,61905832,65912830,74381902,65981032,
    73908214,63502981,65983120,70834912,63298015,50914528,79021483,63290185,58529104,70349821,
    68210935,70183492,70391428,21345928,72839104,78901423,79413208,72308194,60283951,73984120,
    71438920,73412089,72819403,51842095,59584021,13045218,79014823,71840293,14235018,70139842,
    50984251,68310259,70243918,71240839,61259380,12051348,78291430,29418352,65312980,59285041,
    65083192,54890521,71934028,54218095,71802943,78491032,68523901,52459081,55182049,39508234,
    72109483,30592834,60523189,18512304,70413982,68305192,73249810,60325198,58295014,22158934,
    30524389,73128049,50452189,39430285,29431528,59240851,35238409,59804521,70134289,59815042,
    70421938,50185249,79041283,73810942,60159328,71203948,72498103,55918042,60192538,73948102,
    58541920,33285940,38054329,63291805,69318052,52459810,73289140,61208539,72038914,52198045,
    79842031,70934281,71904283,69081235,73829014,71208934,61025398,60185932,60932518,18205413,
    40945831,34823509,18012354,72390184,50451892,52809415,61389025,69850123,51420598,51524908,
    78201943,68531029,60153928,78093421,41059348,15412038,60281593,71832049,33802459,52548190,
    65930812,39543082,72913480,74938210,68253019,74213809,59820415,15328140,63508129,50594218,
    62593108,65903182,34985032,63108592,71423908,72048913,28932154,39582034,68015932,79324018,
    61095328,69032581,51924085,58490125,78390412,18524310,49038154,65280139,52085419,79840213,
    62301985,51208945,39824350,74923108,61259038,73024198,78410293,74180392,73891240,71243980,
    72981304,62591038,58091254,74192380,71029348,35028349,71308942,63820159,73912048,74910238,
    74093812,59041582,79012834,49140853,70241839,12310845,68325019,21289453,71084923,45349810,
    48093451,70398421,63825091,78921043,79128403,58451902,54250189,70349128,15401382,69581302,
    69823105,23425981,79801423,73902184,58594210,79402813,33804529,65192803,68952301,78340129,
    68109253,73821940,68503291,79842013,58451029,69520183,74018239,28951432,13205418,69218530,
    33985402,70921348,78321904,41809345,68901253,61528930,78031249,61392850,69153802,70284139,
    45134098,59421580,68521309,39834205,61083259,73198402,79308214,69830152,38204359,60235918,
    74390182,49853401,65302981,54082195,65302189,25329841,72183940,78092143,69523081,70129384,
    69031285,73942018,70239148,60819235,78094321,48143509,79128043,55028419,13240581,70489123,
    74308192,50218459,50854291,52095841,59120548,78910324,38390524,59458201,70431829,74120938,
    70281943,35438092,41983405,22195438,28391542,32530849,50524198,48950431,79104382,72034189,
    38092435,50851924,60193582,61039285,39420385,48105934,68951230,65892130,78412039,52195480,
    79310482,25234198,78924301,33809245,49581430,72840193,38934250,62801935,55294801,14150283,
    70921843,70843912,18214503,74128093,32308549,71803924,63902581,59408125,34598023,39230548,
    73918240,61395028,60329518,72891304,69105382,69182305,74398012,60138295,71849023,68935120,
    61308295,70214389,63925081,65209831,71482930,63095128,65102389,69035128,30954328,73194280,
    32305894,61802953,71032948,23954812,72480319,22394851,54809125,60192385,60291358,22815493,
    74123809,18031425,39423805,43458109,52581409,78012439,21349852,62098315,69315820,58901245,
    50492851,25823491,43180954,70328941,38524390,12084153,72130984,24589123,14213508,72803914,
    74821930,73921048,74239801,65028913,58509412,79132048,71420983,63581092,72431980,49310584,
    41483059,73189024,73840129,18152430,74389120,78429310,21932458,63092518,68293150],
   [29248503,44201895,20549283,28402395,23450298,42098541,14289351,35134809,29405238,35984013,
    59518032,24358902,31305489,41842095,40814259,31384059,22053984,48592140,24935208,48209541,
    39015438,20298534,24320985,34985310,31045398,35438109,24895032,34301589,31805349,49410285,
    45148920,38134059,42594810,22589304,33845109,41894205,15291834,13854192,13845921,40891524,
    42918045,20429358,35830941,35804139,23920854,49210854,38341059,34310859,12384159,30539841,
    20345289,44218950,29084523,52531890,19452381,11394285,35431089,49120548,40952184,20948235,
    61829340,42154908,11934528,44981052,25308924,41240985,23298450,15241893,64012983,38451039,
    25024389,30981543,49804521,23894052,31049835,28905234,11385924,25920438,25389024,42905814,
    42548910,11958423,29258034,35093481,18492513,13184295,33105984,45981420,28953402,42095184,
    14912835,15918324,12913854,13582914,48194520,34580139,31830459,11283945,25083249,19284153,
    18192453,29402358,33041598,29084235,39058341,13948125,31054983,33580194,38103594,33094518,
    29230458,22504839,12519348,18921453,11835942,33450819,28594230,31094358,19854132,41485209,
    35819304,33480951,25934028,12385491,23402589,24308592,14925183,12195483,22304859,11893452,
    48914205,24390528,22940538,25042893,44980251,15291348,25283904,23852049,35840319,38413095,
    39340815,18451923,31309584,13289145,48021954,11492835,24285903,42518940,41820594,29028435,
    12143958,23498205,18342159,22439058,30953418,38159403,60941832,11928435,63184029,49508421,
    19421583,34019385,18352941,48542019,39581304,25394208,25849032,49421850,29502438,25843920,
    30513498,14128593,31048593,15914832,19245318,30435819,61294308,30594138,12198534,14815293,
    49815420,44982510,49842510,35413089,18549213,24290538,40945281,62893401,12549138,48215094,
    11923854,42841509,20829345,20534892,29485320,50195283,11859324,49204851,34908531,30834195,
    28503294,41492085,49584120,23504928,23592048,11254839,24890253,29582043,35831409,30895134,
    35498310,13425189,30183495,22943085,25209384,20238459,25384290,22903548,18391254,22584930,
    13194528,39831045,38095341,39184530,28423905,13521894,42154089,20238945,61208934,11498352,
    28543902,39431058,29043528,14398512,39085314,18153429,68943012,15318942,49418520,19514238,
    59301825,19231584,13914582,35493801,12841953,23485902,25392084,24530289,68023194,35103849,
    19342185,62903481,35301984,19158432,63012849,35183049,19132485,24952308,44190825,19284531,
    12819534,44219508,13459182,23294058,63428190,20489532,19348512,12859134,13951824,39514830,
    39854310,24209835,42091548,23895402,12184953,11532489,44852910,34395108,13945281,23549802,
    39108534,61840923,22038459,45084921,23905824,20348952,29085243,12415839,20352849,22053498,
    12519384,25904382,38301549,18435912,64380129,33045819,29023458,39803514,29024538,29240385,
    51308295,18524913,18359412,25893024,25820493,34938105,59312850,28534029,11923548,51530298,
    11245983,15248391,42084591,44159208,60983124,19831524,31598304,11539482,42089451,22308954,
    29453028,25930284,11548392,19345281,23204859,20482359,23490285,69408312,35098413,22459038,
    30491538,25024938,28203945,25280439,28935402,48452091,33150948,24253890,31384509,48214590,
    19432518,15429381,48240159,44951208,40954821,30418359,12589314,13185249,18421935,44198205,
    28942053,41085492,19325814,31083549,20235948,69482301,40214985,14823915,44028951,19514823,
    20245938,11845329,30158349,14293851,48152490,38149350,18215934,18534912,22904385,14213598,
    15841392,23082459,29204583,41259048,41240589,42819540,12854391,39354108,38901345,22853904,
    20239584,33105498,15942813,14539281,24532908,30583419,23904285,38509431,45219084,24093285,
    12498315,51259830,15249138,14318925,20289543,14593812,23520489,11489253,14218539,18325419,
    38951340,34983105,13945182,24920358,34015839,18135492,19143582,11234895,13918254,18541239,
    44958021,49450821,23045298,14913258,45910842,19154823,11285394,35301894,33541098,62408913,
    22059834,29548203,28305492,12315948,52051839,63412098,64183092,30314598,24892350,14928531,
    61940283,20354928,23295084,33941085,19842315,40521498,64198302,61389240,29250348,38345019,
    22345890,41420895,23824905,29405382,33049581,19182345,18413925,20592384,38530491,44125098,
    30354189,13285914,42018945,38390154,68139402,29258304,51980325,13541982,31853094,22895043,
    22409358,44150928,11852349,18934125,22035948,50581923,63194280,34389501,24923805,24095382,
    15124938,69804123,31058439,68312940,15418239,69083412,19143825,29834205,11942538,29043825,
    24392085,44521890,12458931,52319508,29403825,34051389,25032498,13598241,61293804,68402139,
    50523189,51293580,13524891,22043895,15894123,35043198,33894051,48902541,30485913,25430298,
    50185329,18543291,23058429,15342918,29520483,18295314,11842593,45918204,25094238,15419832,
    28420539,38451390,39318045,20293458,23402598,19421853,13891425,40984251,28430952,61409283,
    52085931,61983402,15143892,24280935,12438195,12845193,94301259,19425831,14129538,53810952,
    68923041,58130295,15983214,19325148,20239854,39031485,11529438,61849230,22045839,61403982,
    38945130,61893042,11894253,42049815,14921583,22459083,60348192,59083521,52839015,18249513,
    18125394,42059184,19534182,48254190,22590438,61284390,49012845,31038954,45019842,33541809,
    30389451,59185023,29235048,14598132,48410592,48952410,31390458],
   [(8888889, 7581234960, 9865432170), (8888890, 1782345690, 9876543201), (8888899, 7689543210, 6879543210), (8888989, 7689543120, 6879543120), (8889889, 7689541320, 6879541320), (8898889, 7689514320, 6879514320), (8988889, 7689154320, 6879154320), (9888889, 7681954320, 6871954320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert1 : { r : Row // check r = true } := by
  have lo : side row1 0 = true := by decide +kernel
  have hi : side row1 1 = true := by decide +kernel
  refine ⟨row1, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group1 := [cert1.val]

private theorem group1_ok : group1.all check = true := by
  change (check cert1.val && true) = true
  rw [cert1.property]
  rfl

private def row2 : Row :=
  ⟨8, [0,1,2,3,4,6,8,9],
   [51842906,59042861,62806193,66189023,60698213,66983201,69168023,81932840,63860192,58192046,
    56140982,68201369,56491280,60186239,51029864,51926804,52694180,69608321,59628104,52109648,
    84301928,54286910,60621839,60362891,83840192,58210964,58104296,60193682,62369180,60962183,
    54162890,56809421,61902836,49860431,56891042,69360218,69081632,51024689,51826940,58162490,
    69316028,56281490,62019863,62013896,46014893,39043628,62031698,88139402,89802431,56412089,
    58961042,62893601,61239860,58621409,83924108,51860429,56810942,60261389,63820916,50429168,
    82841903,56108249,61692803,59142680,50962841,69618032,58429016,34326098,80148239,66819320,
    58461029,50924618,69023861,58941026,83291408,88013942,38642390,81342980,68612093,23621498,
    59064128,50641928,63216908,33892046,62081963,59426810,68391620,36482903,60382196,63620981,
    81829403,60289361,54182906,32689340,80438129,82389140,62096318,54601289,62381609,60983162,
    50241968,43894601,51046982,66201938,62601839,66231908,61629380,61836290,66901823,88190243,
    60928136,62086193,36203894,52819640,52184690,56409182,66139208,88920143,50984612,54160829,
    88091423,60293618,80914238,69680213,84320189,80423981,30926438,69632180,88210439,60938621,
    59168240,50819264,69182063,82430819,61982036,43648019,69083621,69026381,63201896,60219836,
    62916038,89413802,60126893,18234016,62068913,63892061,82948130,50841692,60391628,61230689,
    63860921,80412389,60982316,46034981,54298106,58641920,80281394,84128903,69361820,69032186,
    60219683,51098264,60368921,51206498,83891240,61908623,63192860,88204931,81438920,54129680,
    38694302,48934016,60896213,81409283,68602319,54162098,52918064,52480691,32906384,62186039,
    62680391,62130968,39234086,66290318,14083216,40194836,63096218,89480123,52604891,81240983,
    69812306,69320816,39340682,61839206,66082139,56428190,62038961,84810239,22139864,80892314,
    89238401,66389120,59420186,63620891,36834290,33462908,66802391,89340821,84082139,68136920,
    60182963,54681092,66839210,81084239,59164082,88120394,33640928,89208341,68902163,51089462,
    62908163,59640182,33986420,88910342,63926801,80283914,80184392,46948301,84103829,62138069,
    60389621,62683019,59864102,80918423,80182439,69206138,34289306,61293806,39046823,84023189,
    58491062,59814260,80842139,66198320,68291036,24183296,84189302,60183629,62908631,60839126,
    59086124,83984021,81980432,89401382,44360189,84298103,54208169,88194023,38934602,88032149,
    62108396,21982643,84819023,68206391,66820193,66210893,32430986,63692018,51098624,83942801,
    34986320,88429103,43089641,62093861,60139628,89140382,51046298,52940816,66328019,81042389,
    44301869,80824391,68396201,83982401,84239810,36328490,33629408,81029843,81839402,43019864,
    69620831,58129640,66821930,52869401,89830241,80298143,51264890,89038124,82813490,51648092,
    81428093,69236810,54610892,84280913,88241093,82813904,62810396,88904213,83218409,83941208,
    84082319,89128340,39832460,16834120,69206381,36492308,33894620,68093216,69803621,83981420,
    16418302,60683291,38346290,38263409,80139482,84028931,88409312,66392801,48601943,88243910,
    61920386,63896021,68913206,81029483,84102389,66938021,68320196,58629410,89214083,54810962,
    66891203,88134092,61980623,83849012,89421803,89413820,84802391,34209638,84203891,61809263,
    54069128,54109862,50419682,36902438,58964210,68013926,59806412,39308426,61092638,84290813,
    38624930,50894126,39634820,62069138,81340892,13428106,50892461,16301284,56849021,89013428,
    68960213,52891064,52960481,80981234,14203186,56124098,48369104,62693081,62196803,81034829,
    60398126,66092381,50481296,54216089,83814092,66920183,81398420,51402968,62809613,60812639,
    34230896,60916823,56210489,58069124,89218034,38932064,10423816,82834091,84023819,60381962,
    61360289,61962803,50416892,62368091,61863920,66021398,63619820,69863210,88401293,81403892,
    84128093,80134289,84201893,38290463,56840912,66920813,51062849,62610893,58462091,81294038,
    80342918,83402198,80984132,62180936,88943012,61263908,36408923,69012368,66312089,60196283,
    88923041,60169283,81023498,38234069,38064932,62308196,84820931,82018943,62031986,84089213,
    61839620,48610349,51289640,84018392,68162039,34260938,62190863,82413980,48306941,56491802,
    88024193,28193642,13120468,68039612,66120389,66032198,60321968,56912804,56041289,68163290,
    83298140,66982103,14268310,88401392,84210398,61863209,38409236,28264193,51094682,69032681,
    83204198,88493201,80839142,83940128,82098413,39308264,63216098,50124869,66821309,63620189,
    51024698,54610829,66018392,60192368,51089624,80841392,82308149,28621493,39084362,82408193,
    13042681,43486019,58609412,12643108,58490261,63028619,88419032,88432190,36892340,81390842,
    81924083,13680124,58694012,36439082,89128430,88304291,58642910,22896314,66209318,83902814,
    69106328,51960248,28349216,66819203,34362890,59864120,43048691,63829061,13084612,61386920,
    69821603,48940316,10236814,11203846,52941086,16218430,51268940,81894320,16234108,11836240,
    62836091,61862093,54682910,33249806,39428603,13064128,56049812,66290381,81493820,80341982,
    88041239,23148629,82419038,63218960,62309816,13286410,84189203,66123089,16824013,29341628,
    83489102,68209316,14102386,61823960,84328109,66910283,66029831,82930418,14813260,80243189,
    34963820,50164298,60316289,62309681,30384962,16280134,48043691,61230986,89402183,30823649,
    60896123,49816043,62398061,21489236,43481906,89142830,63680921,32096483,29864321,38620493,
    50462189,46941308,49836140,54028961,88029413,30263489,23918462,51048962,80189234,89314028,
    10324618,32608493,81824039,14120836,43618904,54182690,88243901,49463081,60691823,88043129,
    24861329],
   [33698140,40218649,36130948,28349602,30413968,38961340,14389126,18491236,28406239,11493268,
    12168493,13168942,31043968,42846019,49426081,14829316,18914362,20239486,20634829,40164829,
    51290638,49820164,36431980,23804629,31094386,49806421,18692431,38964130,24230698,19143286,
    39164083,46420198,16934182,34693108,11269438,31390684,12864931,46140829,48612049,22498036,
    16812934,28063249,42014869,36083149,48419062,31906834,48640219,19386412,13924168,39468310,
    52931086,34810396,34619308,11482936,40641928,42019864,51063892,36103498,31493680,13241968,
    38913406,36094813,33486190,42801469,12136948,19241386,31349068,13416892,33940816,39143068,
    12314689,13891264,49648201,11432689,44896021,90134296,23802496,36489013,44061928,46049821,
    26289304,39846103,38614903,36014938,31890436,46189420,22460398,18246913,40821946,39460831,
    34863901,26982403,59836102,11238469,19284136,33869140,18629143,31398604,30491386,34689310,
    30984136,46419820,11936248,49624018,23406982,38419036,33081946,24386029,41682049,44280196,
    13691428,42061894,39148360,19681243,41986402,33910648,38603194,12849163,36394108,36831940,
    31089463,49482016,56182309,46219840,41486290,38310946,23960482,29802463,22803964,42816409,
    39103864,16432891,12316948,36103894,23246980,44269801,38614390,46849102,11296348,42198064,
    26029834,29820364,16921384,33146089,33164089,41982064,20362984,11268943,31649308,30319864,
    23240869,71230984,74381902,22809643,38109634,42614098,23298046,28369042,49620148,44920681,
    33160984,38410963,22380649,51306982,49642018,29438026,40829416,33149608,23980462,11893246,
    13189642,24396280,36381490,31093648,36418930,13926481,20628439,34896130,30986314,28602349,
    24239806,19142683,23084629,14283961,11326894,18614293,14168932,16312489,36389410,30961348,
    14931628,22498360,14916283,26348029,71084932,46240198,33169048,20283649,14912683,29806432,
    41824690,13416829,19234618,26038429,44018629,34316908,49640182,38340691,49421806,46821904,
    33684901,11689234,40296418,12381469,16849321,30368941,49864201,11438692,30863914,30189436,
    14961238,16289431,38916043,18693124,38649103,22843069,40498261,38409163,24238096,12894163,
    12364918,14931286,12194863,49428601,18943216,11289634,20462839,13624189,13629148,13128496,
    12489316,18142369,49620841,14893162,92093146,12938614,33964108,26834029,19286143,39046813,
    28403629,36408931,14129386,28026349,26398042,33849061,24096823,53019862,20648293,73014892,
    28420396,42806149,18361492,26328049,48246019,14816923,12391846,36839104,11863492,42016489,
    48269401,19184326,39304816,11239486,24390862,36391840,19128436,13428916,28023649,22463980,
    20936842,39031684,16893412,30698314,29843206,11946328,16914238,40862419,14312896,48420961,
    33419068,53290861,39163408,39468103,16239148,22083964,13892146,33190846,18324196,36438910,
    36849130,14169328,26328094,23206849,22648039,26940283,12894316,34681390,16312894,13421698,
    38094613,28326409,20436298,24829036,26483092,16813294,18314269,33019648,71930842,41820469,
    23968420,30896134,23496802,31694380,31469308,48216940,12491386,20429863,39168034,44016289,
    14923618,50819236,31368490,34968310,31609843,13689214,34318960,72304981,31340896,18612394,
    22349806,90643912,12348691,71809324,51098362,24203986,33601489,28203694,48942106,18416923,
    42064189,23840629,91264930,49240681,28623409,34691083,46420189,33108964,26498203,12914683,
    38916430,22840639,19312684,39683140,20246839,23486209,12384916,71390824,49064821,19231864,
    11923468,16219438,22698034,16924183,42468019,38639041,11362948,51630982,19412638,16419283,
    12916843,11483296,20623849,29864032,36194308,18361924,34813690,38910364,38493016,42198640,
    42094681,28039624,28402639,13912468,14392168,29803264,16321894,26932804,33410689,24830269,
    18126943,11924836,14283691,11932648,19261438,31930684,39846310,22904863,13269184,26234809,
    14293186,46209841,39386104,31983604,39064138,40842169,48046192,31638904,29280634,79403281,
    38631409,13429186,11342869,14391682,36384190,48920164,51280936,29408362,49486201,13418269,
    23620498,11328946,12318946,11428963,38493106,26948023,26403298,11296438,40214698,96912043,
    16342891,26239480,49468210,12193486,19243168,14613298,23629804,31063498,31630498,51286093,
    24983062,40246189,19634218,31046839,51283609,20289643,14169238,23690284,14612938,23029648,
    73148092,11348296,24938206,28296304,52930681,23908642,36184903,39631480,50169832,70498132,
    20392486,18926413,30163489,29603482,12136894,99261340,22430698,26029483,71492083,26940382,
    41980246,22084963,28394620,48962401,50936821,14391286,26408329,18234916,31936804,53908612,
    12864391,38309461,33691480,28390264,19341628,29420863,41826940,79213408,23429806,50319862,
    23968024,39648130,46028194,30614893,33961840,70934218,78301942,49421068,41462089,16943821,
    42086941,23260984,22946803,16482913,56329810,73209418,14218936,28064293,42689014,29632840,
    44298610,19836124,34031689,23208946,34089631,20283946,46482091,13269148,56013289,39104683,
    29043862,46012984,33061984,19238461,36318094,38109643,13619842,92931406,13648921,49812460,
    18291364,48410692,23028496,20683492,79481230,42861940,46901284,13284691,19864123,30498361,
    72943801,23460829,39368410,91329406,20632984,13926418,99043621,79308124,18936142,93649021,
    19428361,91932460,51289630,24286093,16128943,29842036,16983124,79230481,12934861,53219608,
    39601438],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert2 : { r : Row // check r = true } := by
  have lo : side row2 0 = true := by decide +kernel
  have hi : side row2 1 = true := by decide +kernel
  refine ⟨row2, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group2 := [cert2.val]

private theorem group2_ok : group2.all check = true := by
  change (check cert2.val && true) = true
  rw [cert2.property]
  rfl

private def row3 : Row :=
  ⟨8, [0,1,2,3,5,6,8,9],
   [80538219,80391285,82985310,85802931,89530182,85218930,80915832,56082519,40581936,85923108,
    73690821,83581092,81823059,51260589,51506829,82930581,51052896,71963208,82305189,89152803,
    79832016,80139528,56180259,50526819,43856091,16230185,51286950,33258096,51985026,52185609,
    52856109,16320158,80315982,50652891,89823051,59856102,88310529,56512890,41908635,59602851,
    83289105,56018529,50816529,72019386,85890312,89083152,58965012,55018692,88015293,59618502,
    50269851,83298015,81590283,71638209,43516098,59561028,83592810,85980213,56815902,73198620,
    81832590,82538910,56895012,70821369,59012685,12381560,76083219,52580169,80829531,88532019,
    76120398,48639015,73019628,22895316,79263180,50691852,80853291,50591286,72369801,50812569,
    78103926,76921830,81305892,81230598,50829156,55986012,83258190,56580192,46539018,51982065,
    80832915,79016823,39683520,80153298,50895216,55901862,78169320,85031892,80398512,52860951,
    85981302,73968201,82598103,79312068,52601985,81035829,81302859,82953081,46931580,83159082,
    70218963,82803195,45360198,89813205,59810562,71968320,46385901,33826590,72680319,50912586,
    51062895,58695201,79821306,50695218,82583901,71089236,50815692,59816250,85913082,88031259,
    76829130,88130925,51209658,45083691,10156283,80358129,55680219,52198065,52901586,83195280,
    40659183,83125908,81305982,59206518,80183952,71960238,52916508,56298501,80952831,76238901,
    48659301,89301528,88312095,55068912,81095382,12310568,82930518,78096213,85891032,85230981,
    58196502,79382601,50182596,50126859,13860215,89305821,50125968,85302198,51285906,89810325,
    51068925,80318295,78209361,85319082,73219806,88239015,71230986,85283091,45908361,12085136,
    55298610,81280395,58029615,76381920,55016289,89258310,78932061,71693820,50586912,50612958,
    51658290,39265308,82519380,81295830,70328916,85192830,58269501,58901256,85918302,49863015,
    22391685,81328905,81580239,72960831,58506129,89082315,51502698,79680213,89382015,71680329,
    72319680,72190863,81509832,89280135,71893206,85910328,85902318,51856029,81952830,80239158,
    78692301,51520968,88190352,83925801,70986213,71203698,89508132,81392805,10512638,51295068,
    49065318,55698102,56102859,51820659,88912305,88321509,82931508,89302581,73210986,10216385,
    81958230,78930126,55296018,89531820,70638192,56015289,83519028,32683095,82103958,50659812,
    83280915,76391280,79863120,89528031,73206918,85821309,76130928,82530198,88095321,55801269,
    71860293,72019863,55068219,12581603,73982016,85831029,79186032,78162093,49608153,70986231,
    45193086,81598230,72180396,50128965,82031589,32536980,59581062,71608239,89320158,55290186,
    71892063,18601235,59826501,18360125,73829601,81830259,18526013,81593028,89851032,83015982,
    83198052,22568139,83082915,71208639,73861902,73920816,80512983,89213058,88931052,51952680,
    80325819,12630158,15261038,81892530,81238590,52985061,70698231,88301952,70321896,50169825,
    79268013,50982561,85328091,78219603,79836201,15182603,49163508,43650189,46031895,50615298,
    80183529,76380921,52598601,82908513,71298603,73061928,81380592,58590162,71932086,83801925,
    58965021,55960128,73092168,72061398,76980231,41658903,58026195,56950128,71362089,78623109,
    76123809,88529310,72168039,85923180,80592831,83021598,81593280,78963012,88091235,51250689,
    72803961,82531908,88259301,50198652,59218650,79632810,51056298,78601293,79160823,78620391,
    80153289,70638921,56120589,50568129,50561289,79683210,38609523,78026931,80381259,83028519,
    72860139,49156083,59801265,48910653,16023581,55081962,89012835,73208169,89135028,70286319,
    38239560,72390618,89805312,55601829,88591032,78290316,18610325,80185329,89183025,51806529,
    51268509,88152930,88019352,73109826,88231905,73286901,80598312,72318609,76231890,76123098,
    85309218,16103852,79601832,85082931,89831502,50265981,76109238,79068231,72603198,88302591,
    72130968,21598326,89103825,88013925,83108529,81589320,85298031,76201389,55206819,76032189,
    82819503,72036981,50685129,89130285,52980615,73186290,52501968,80358192,79631208,16281530,
    52159806,49560381,82109385,58561029,78291630,80389125,81582093,81023589,46913508,88310592,
    72068319,88592130,10562831,72906813,82809315,81928350,82593018,50129856,83190258,59158260,
    72896103,88523190,85289013,38235906,85829103,83829501,81935802,81852903,50128659,88925301,
    58016592,85309812,76328901,89530821,78932160,89328015,56819025,72968301,72903681,79621083,
    12613058,81295803,82951038,15163280,76182039,52960581,78920163,82089531,78619320,72109863,
    82158930,76983102,82309815,76209318,79802361,51820695,56501298,80825391,18126503,32598306,
    45019368,12810635,83105892,70632198,85093821,73961280,52915068,80529813,26951832,45138690,
    70236981,83190528,89831025,13681025,72189630,81293058,29831652,79186302,22513986,78602319,
    81385209,85312908,88329051,38269350,71023698,51026985,39862350,81580293,56098125,25621893,
    83128905,81382059,16108523,76309821,83098521,46953018,81930582,80982135,38652093,23925618,
    78963021,85231089,78319062,73902816,72860931,38635290,71603892,89153028,25683912,45036918,
    82019835,59602518,83180592,79286013,73189260,72381960,79102836,79310826,76031928,12518360,
    89583120,83921805,80591382,50859126,12801365,81809253,56298510,79316028,73816029,83895201,
    13105628,85830912,85309182,50159286,72690183,33895206,52906815,50852619,71893602,12130865,
    39230658,82583019,80815923,36258903,40953186,70298163,39536280,50261859,88390152,55801296,
    29685132,89053821,76801923,50529168,48059631,46138059,23295168,58652109,82910385,25293168,
    71293806,76139082,21396852,26153289,78326910],
   [46108925,48962051,20698352,12516389,31385960,40195268,13815962,49682051,39815360,42519068,
    15961283,13185692,48920561,29802536,11963528,46590218,15293861,38156930,49058621,19128563,
    12163589,26980352,11258639,35968130,66380912,15629138,16592381,15861392,19128635,12916358,
    11286395,12391865,38610953,13926815,18613259,15631928,48201569,12936185,20235869,46820591,
    16923518,11235896,39108536,29658203,42906851,25306982,20583269,16123985,38936150,13126985,
    38953016,31053986,18165932,11938652,42659801,31536908,36081395,20352986,22038965,48951620,
    30368159,11865239,45906218,38396510,11258963,41208695,16352198,19268315,16295381,48216905,
    48196520,49068251,45286901,11692358,35638910,19158362,12615983,13961852,45208961,46051289,
    23895026,22685039,13568192,20398256,41586920,16125893,19685312,19536128,31980356,19236158,
    13869512,18362915,28302956,35061983,45290618,20582693,31309865,38531069,12698315,23095286,
    49620581,66928310,15139268,99125603,26385029,46512098,35691083,18239156,40586291,13562981,
    35068139,38539610,19382165,29823056,39053816,41890265,33598610,11369258,18596123,90923516,
    18562931,12639158,11689235,45206891,33915086,42095681,26532980,16158923,23056829,26509283,
    11392586,29680523,40895216,39531680,40268519,13561928,46902518,15912386,39581063,19135862,
    41052968,18963125,19381652,15928163,28025369,11326589,18312965,31836590,42509681,49260851,
    23850629,42185906,49802156,26852390,25938026,42185690,15896312,12953618,31853096,45608921,
    49081526,61038296,11826593,11628593,13219568,39815603,29528306,16912358,15913826,11596328,
    40521986,91523960,40825691,15623981,19386521,48619052,62106398,20362589,20529386,22859603,
    19612538,13961285,16385912,20295638,16598312,31593860,19132685,61382096,96501239,19512368,
    35081963,18623159,16259831,11638925,46589012,42018956,29065382,18291635,35386109,12369518,
    16582319,31803659,16312958,68102396,11865932,15263189,31095836,19851263,19238561,13958621,
    29650283,39108563,20529836,11893625,26529803,20359268,19253186,16129385,42189065,39538160,
    46091582,12189635,28352609,11356928,31569803,70985213,19283651,18693215,29652308,33809615,
    19631258,63961280,62913086,20598623,28652309,41965820,20963852,39531086,22098356,41958206,
    11635829,18356192,36510398,39156083,41869520,30653981,12569183,22809653,13592861,28263950,
    18592613,13891256,40291586,15839612,16139258,16352981,12638591,31930685,28026593,28290536,
    15681923,28320596,18536291,63196208,23506892,13192856,25028396,20538692,15891632,20283569,
    46182590,20268395,22853069,20698325,18329156,30158396,31986305,11689325,20832695,18659231,
    39815036,35198630,35163809,23980562,20629538,19683125,15312896,36538109,91932056,99015263,
    12185936,16192538,19318562,13896215,13816592,40128695,62396108,20965823,18691325,12891563,
    15812963,40982615,11592638,38109653,16328915,19261835,41209568,13856192,26038529,12361895,
    13265918,18935126,22096538,79520831,45260981,28250396,12915863,62609813,25603829,19215863,
    40251968,61263809,12596318,18523916,20256893,22305986,15298613,29830652,46281905,49560128,
    75321890,18921356,41589206,40958261,48902165,26938502,15386192,61069328,18359216,39630815,
    11835629,63198602,40218659,12159863,22035968,11293568,16582391,13285916,31365809,49026581,
    69610823,18395261,16938125,45201968,11386259,38109365,36801593,33168059,15189263,16159283,
    28503926,30836195,15891326,33581609,15362819,26085239,12938615,22058639,35609831,19326158,
    39816530,12518936,38593016,63289106,22038596,33980165,60219863,18635921,23285069,12896531,
    20238569,13196825,16123589,60986123,19186325,46925810,36958130,12591836,16328195,42601895,
    30985631,38691503,45218690,25892036,20536982,11263895,13189652,18615932,40128956,13628195,
    28320569,16293158,11329658,18692135,25830926,16251983,15196238,13859126,25023689,19832615,
    29063852,45189026,16931852,26980523,15621893,40189562,28502963,49016528,28205396,31530896,
    25039862,36853190,45186920,11236958,23205698,13826951,12391658,26980253,49506281,23952086,
    12918536,13918652,90396512,39316805,28235906,18562319,13865291,38650319,45619208,26058239,
    26093852,28529630,68209613,19185326,23568029,46825091,29586032,41865290,29653082,22059683,
    22580369,45860921,73890152,18156293,12691358,79850321,48956021,25986203,39805631,79850312,
    46829051,13612958,61260893,38160593,35810936,18635129,15319862,45169820,35931680,45912608,
    29582036,11396582,78135029,23250689,42190586,18623951,48015926,49256018,15921638,25803296,
    35938601,28526903,38069531,20258369,11683925,72139058,49568201,18953612,28035269,25820396,
    20823956,29256083,23269850,18593612,28569032,66318290,38160539,49206581,93601529,16189532,
    18632951,19865213,49180526,48612950,61609328,71895032,28352096,38196350,63106829,13859261,
    12891635,42895016,63861920,22560983,46520189,42689051,12963158,70531829,36058319,15629381,
    20935826,13186529,39536801,40685291,20256938,36983051,16912835,11965283,61392860,19326518,
    72893150,45068921,48526910,28203956,16182359,60319682,33096581,99132650,23865902,29603285,
    33518096,41652908,12365819,18639512,39653801,62091683,12189356,31369085,11962538,63912860,
    13896125,11536928,41905286,49128650,78091325,15631982,49160582,41865902,41659082,29280536,
    72850913,49208561,48261590,75103982,35083196,60368192,49158206,72859130,20856239,23589206],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert3 : { r : Row // check r = true } := by
  have lo : side row3 0 = true := by decide +kernel
  have hi : side row3 1 = true := by decide +kernel
  refine ⟨row3, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group3 := [cert3.val]

private theorem group3_ok : group3.all check = true := by
  change (check cert3.val && true) = true
  rw [cert3.property]
  rfl

private def row4 : Row :=
  ⟨8, [0,1,2,4,5,6,8,9],
   [84908215,79814620,30945286,79642810,71268049,74106829,71284069,88195204,72081496,80819254,
    79128604,70482196,82149085,81284095,72610849,69850162,70968124,79108462,18516024,82980415,
    30542986,88219405,88410925,85840219,76812094,85948201,85984021,79420618,72149608,61920586,
    71048269,41968540,81804925,78421096,81402589,85194082,71206894,76149280,72819046,70896214,
    74628091,71462908,71462098,70194862,88542091,21982654,72641980,89182045,79461280,79046812,
    85942081,70892164,76804912,89412805,28562149,66208159,60215869,46540918,66801259,79608142,
    80921548,61952806,72019468,74269810,78126049,76029814,76214980,81942805,88120594,84821905,
    26218945,71024689,10548126,82589014,79104682,74602198,76109842,85820914,28215649,71642809,
    72196804,81054829,76498210,69256801,35968420,84819520,80285941,72486190,78194206,81580249,
    18625104,80452189,82581940,74089261,78491260,70914862,84298051,74162890,18450162,32694580,
    72801946,82048195,29846152,60218659,25981642,70126498,82198045,79128460,15204168,80581492,
    79864210,18612540,29264815,89845021,71908426,62980561,74968210,76908214,68615029,82019548,
    78469201,78014269,78291064,61590682,89820451,76810294,72649810,69526801,89480215,81459208,
    70689412,68106529,82018549,70819462,84529801,81420589,88950241,80284519,46850941,82091458,
    10415268,78120694,84058921,45906841,79102846,89452081,71649280,74620189,85408291,88512904,
    60269185,89024581,85198240,79812460,81208945,89524180,81892540,74982106,22615894,66580219,
    60158629,60169852,71049286,78601942,76210498,79184026,81598420,88291540,65189602,71089246,
    89428501,76248109,89082145,74861029,72894610,84025891,74109862,84182059,79621048,71296084,
    78942160,80495821,72849106,76281940,76820149,82019584,78261094,70824619,81829045,24682159,
    74982610,88452019,24216589,88095241,76429180,15128604,88594120,79281064,82401859,72869014,
    78402169,72940861,71480269,89120845,68951602,12104586,70984621,66098521,82450819,85219048,
    84209581,70142986,11206485,61802956,76821904,79461082,78416092,70964218,88091425,78102964,
    78946021,62198506,88491205,76081492,84982015,70849621,72490816,79806241,79281604,18261450,
    62081569,70264981,89821504,35086942,76824910,81952084,72104869,85842019,72809146,76120894,
    82054819,80854192,79821064,85412089,89518204,69028156,82054891,61695028,14251608,80584912,
    82091584,76184290,82089451,82594801,71294860,70182946,81825904,71890624,82589401,74120698,
    61985026,82405918,89415208,72496810,15246801,74180962,72648109,89284051,61580962,60825169,
    81892054,70186249,70861294,80254891,89485021,70241698,82901458,74906218,85024198,79280416,
    84208159,71082469,88205149,80259184,74690821,81205489,88541920,76912804,79840612,74961208,
    71096428,81948520,81825094,81402985,81820954,81905842,79610284,72806914,18164502,72149680,
    76918240,89082514,74098612,76198024,68012569,60185296,29264158,60569821,72961480,68219605,
    65186209,71986024,11648502,74819206,10452168,74289106,70812964,78904621,82581490,89415820,
    79810426,82908154,81598042,71908264,82195804,78294610,89208154,69280561,16480251,69682015,
    70194628,79164208,85982410,16204518,48049561,72106498,11562480,89402815,82094158,69825016,
    28425961,88024159,88905421,89018425,29258641,76489120,68260519,71094268,71048926,32945680,
    74068129,69802651,79062814,60259681,76421098,65810269,85498021,82510948,72184960,88014925,
    80182495,81205948,71842690,89082451,78940126,74692081,71029864,84021589,81259480,89812054,
    15012648,80482195,79426108,72069841,16854021,89852401,68526019,84820951,49401568,65621098,
    80421985,60156982,76241089,60126895,10682154,80249815,84209518,88149520,78162490,71460982,
    76021849,60519628,74980162,79486102,74810926,84598201,78602149,70641829,82041598,16250148,
    85924081,79846120,78961420,60526189,76801924,74190268,89201485,60152869,38920654,88592014,
    71046829,81259804,85218409,21265984,82915804,72614890,78649120,60286519,80942185,82840591,
    74610982,89205814,84958012,15120864,71246089,84890215,72096184,70961428,14150628,71920648,
    88240591,79862041,18045612,72048619,60852691,15012684,12806154,70682149,76014298,72460891,
    89125840,89280145,78610249,66502198,78410629,68569012,70492861,22145968,89401582,88159024,
    32694058,71098264,70681249,80541289,82548901,85820194,76421089,74862109,78026194,76109482,
    10618524,60168529,72418906,89842105,60812695,62819650,74208196,78946210,74098162,16425018,
    80825941,16480512,78914260,12650814,18146520,74891062,79812046,21824596,34596208,18216504,
    11024865,24692815,78046219,66298015,71482960,40498516,21295648,78910462,81890452,12801546,
    72804619,80429185,22956418,84018952,29654281,46849051,78126409,88420159,88514209,28256149,
    85829401,44615089,12510468,82194850,84590218,78640921,82145809,62065918,84591820,76120984,
    82190854,71489062,49168054,15480126,79820641,62690518,71069824,76280914,74928106,18140652,
    68129506,89041528,79824601,71294806,69652018,81908245,66205891,71692804,89420185,60895216,
    16281405,71609824,72186490,65291860,81248590,89541208,60291658,65280916,69065821,69285601,
    25461298,82149580,88194025,65692180,84902185,79216048,10684251,68120659,74908261,38640592,
    38945602,66015982,32850964,72816490,79210846,71926408,25294186,89045281,71809624,26152849,
    81940825,38054269,74806921,21984256,26192845,28521649,66820519,82541098,46940158,10641852,
    72418609,71024986,76982140,70492816,39082465,76289410,78149026,60681925,45418096,79261084,
    85821409,11024586,12481560,24895621],
   [11589246,52895160,26085942,12165498,35610894,38946105,26405298,29264058,34058169,26058429,
    16154928,30591468,30568914,25862940,16918524,29402685,14518926,19458126,31546980,22659840,
    20589426,16894521,11895264,35819406,18651492,14951286,24269805,12514968,12948615,11524689,
    28246059,24620985,36890145,11529648,19652148,15216489,18495216,29604825,29820465,58910652,
    19125468,16248915,11962485,25962804,25064829,18941652,19528146,20642598,16154289,35908146,
    24658902,31695408,38951640,14592681,19648512,22695804,35196840,14618952,12649158,35498106,
    12196548,26084259,18526194,29824065,26280945,28642509,28209654,79105842,31804695,50259168,
    16425918,62089416,28620459,28059642,74812509,26042859,20648592,35401896,14961528,18926145,
    26204895,19285164,28045962,25908264,19546821,12465918,31584690,20245698,25498620,22046589,
    78420519,11652948,75421098,12945168,39540168,71824950,22405689,15289146,22598064,25602948,
    20428965,22960485,12691854,14521869,18916524,30891456,29802564,15489216,25982406,15248916,
    20286549,74502819,24826059,20456982,26804592,15128694,26049285,15268941,14192685,25406298,
    24289056,39108456,31095864,19154286,25846029,59028516,26049825,19516248,12184956,59015682,
    11652489,15492168,18915462,15891624,34150896,19485261,12986451,25940862,31405698,22860459,
    72108954,22698045,26402895,38549160,71054982,39816450,22568409,11942856,26028954,22546098,
    26295048,24285609,30948156,31408956,24859062,19168524,71084529,16521489,20289564,12489165,
    25964028,39541680,28604259,25298460,16514892,16489512,26250849,28452069,19154628,26042985,
    22485609,16489251,22580649,26024895,26025849,71298450,11492658,60924168,18915264,20986245,
    24685209,15182964,16851249,11856492,12915486,29650482,38410596,20594682,22804659,14256891,
    16928154,18924516,16512498,28604925,25984260,15126489,39081654,22098654,19124658,11289654,
    19268145,15162894,24605829,18269541,11456928,22564980,16285914,26842095,38105946,18962514,
    25946082,19461852,11246985,20586429,28402659,20248596,26459820,51906528,29640258,31685094,
    22408569,16194528,24895206,12514896,31084596,14926158,24029865,22064958,19512864,24062985,
    38645910,24205896,18546921,14925618,14951268,34968501,79251084,16852149,12845196,25920468,
    25864902,20542689,24206958,11458692,28624095,30695481,55106982,38451096,11568924,28096425,
    15281496,18526491,38951406,16451892,15941628,34510869,36841950,16548912,11946852,26208459,
    79210845,34986510,29825604,29865204,22049658,39014856,79850124,18594612,78241590,28652049,
    11892456,29860542,24029856,50598612,15186492,74821905,38694105,19546128,15241698,14591268,
    12596184,26598024,22056849,31594068,11468925,29280465,74281095,34195086,20598624,71495082,
    70921584,30618459,16485291,24280659,26458029,26425809,39081546,22049865,28549602,31954806,
    34501986,35104689,35968014,71205984,36910584,34098615,20246895,26894025,31058496,11925486,
    34619850,18945261,22094685,16524891,79108245,19518462,20495826,28592640,28296045,22896045,
    39418650,29564802,15261489,15124986,30946815,56290158,28205649,15429618,20856249,26840592,
    20965482,28956402,12451986,20482965,24856209,36589410,35108964,29802645,39804516,16452918,
    25896042,29642805,39148605,24208965,22069845,25680492,20596842,19156482,20862495,74512089,
    24028596,24602958,28240596,19654218,14892165,11469285,36941085,18521964,29648025,36954081,
    36815940,18619254,22604589,29860425,20698425,11952864,29862045,12895614,20264589,24860259,
    16589241,20658429,22804596,18645192,20264598,39146850,16145298,29468205,19254168,22086495,
    30168459,12815469,25926408,19215486,20645829,30584916,79584210,12654918,14568912,35841690,
    22605894,22496508,12845619,31608945,12189564,18152694,14528691,34015896,15498162,34695810,
    28042695,14862951,20829564,29628405,38106549,14165892,15619248,25824609,30549681,50516982,
    22468590,12486951,26452089,19152648,38469105,35649801,14865291,66820941,11298654,19261584,
    38109564,24059628,31469508,56921058,11954862,18912645,79450281,11286459,28645920,26480259,
    20498526,34815690,24958620,11589264,71045928,18925641,20649582,14562918,36810594,71542098,
    11859426,66942018,19615428,30859146,18916452,96501492,15861249,11468592,90512946,14852916,
    78091542,18945126,38169450,38649015,79045812,75048912,11962854,20684259,15492186,11954628,
    14895162,25604289,14289561,12165849,34905681,91946250,71584920,20845296,36098154,15291468,
    35681094,24860295,25902648,28964250,99401526,24026598,14526981,11529486,30845691,19145268,
    29402568,75928014,72159048,36580149,39564108,25026894,99142056,29048265,75981420,75912408,
    34586109,16451928,29465208,70845912,12916548,30965184,11895246,29845026,38065941,28256094,
    26984205,28256409,31865409,75049281,34065981,24205968,36890415,15916428,75028194,24026958,
    26580924,12491865,12459186,38409615,31984560,12416895,95460192,78195042,26240589,16481529,
    34859016,22496058,25426890,38569410,66241980,24608952,11824569,16182954,78150294,12865419,
    29546082,39045168,90956142,16258149,66081294,16951482,22560984,24689205,60261894,52609185,
    12158946,20942586,95102496,62014986,75284091,18265194,18429165,11465982,74920518,19152864,
    74215809,78519420,30956814,66840219,68612940,26428950,94210596],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert4 : { r : Row // check r = true } := by
  have lo : side row4 0 = true := by decide +kernel
  have hi : side row4 1 = true := by decide +kernel
  refine ⟨row4, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group4 := [cert4.val]

private theorem group4_ok : group4.all check = true := by
  change (check cert4.val && true) = true
  rw [cert4.property]
  rfl

private def row5 : Row :=
  ⟨8, [0,1,3,4,5,6,8,9],
   [39658043,88941035,54951860,60351698,66801935,79438061,65138906,88309145,74836019,73601984,
    63910658,69051683,74986301,80931458,68539061,85948013,63560918,68961503,28395164,88359410,
    73860914,71904638,70438169,83198045,65390168,69361508,69186053,66910853,60693851,74639801,
    61398560,73184609,76183049,73980461,84098315,84381095,89345081,65861903,63015986,83108549,
    66513908,68630951,24865139,84095813,66901538,89408153,88451309,89810534,69358016,88541093,
    69103586,66190583,78631049,76309841,73408196,71460398,69615308,76319048,63601895,79318046,
    70136984,24698513,70364819,61958036,78310496,71830496,66983051,68536190,60163958,74691380,
    61653908,89518430,65891036,15168340,88139405,74083619,26831954,70196438,65369018,79301648,
    81340859,70396184,73804169,70148639,26534819,81983045,79816304,70169843,71308469,73104698,
    80539814,74603198,65960138,70468319,79830461,88953401,73064918,73498601,78601349,78396014,
    83415809,80815943,76483109,65906813,78196304,33658490,63061859,59085461,83485910,66095318,
    79863014,68650319,63186059,71698034,63689015,70843961,25369814,74961038,65910836,79314806,
    85493810,73014869,79380461,83091458,83410589,83459108,35984036,61350986,55490618,61390568,
    66890315,84081359,68651039,73180469,78416039,80834159,60953816,79680143,78013946,79638104,
    60516839,36439508,68165093,66591803,73149608,61053698,74916830,70839614,66150938,69063518,
    68509316,79648013,80348915,61508963,78496130,89038154,85918304,71963048,80548391,85809143,
    73648019,81084359,81398540,76104938,89015834,35843960,65109386,89413850,73046981,60385961,
    84381905,13140568,69305618,60398165,73816049,63590861,65389601,58169540,74603189,83948150,
    73096814,81493085,85410983,78901463,10436815,81089354,29653481,63958061,71960843,63601958,
    85819304,85980413,66935108,81095483,80984315,85190843,61690835,73148960,68965103,74930816,
    80581493,69351068,73960184,88043915,78134096,85130948,54806591,81305894,84891530,88103954,
    60916358,60615938,84589310,84853910,89105384,28359146,33849560,78369104,63906185,83810945,
    71304896,70894316,76308491,70683149,84591038,85489130,85380914,74308619,76019384,70486391,
    61903568,78014639,88094351,88154390,74938601,74981603,84958013,15401683,88495301,65093681,
    88493105,88309451,60896153,79684310,60391856,80483915,88135094,79804631,78319064,85183094,
    84301598,68651390,69385601,78316409,89435810,79614830,84810395,85840139,68016593,89358140,
    61683509,88309541,76810934,16518043,71430869,61586903,69058361,89845310,79034618,36843590,
    81430985,79036481,60961853,66510983,81054839,15618403,60569318,66138950,79860134,63968510,
    89053814,79483061,85938410,66081953,83140985,68591063,79803146,65189063,73049168,83089145,
    81083594,68913605,73619840,36430895,81493805,70489631,60639158,70841963,68901356,89534108,
    83480591,61850639,65136890,78301496,71360489,65903618,59680415,73018694,74630918,25316849,
    60695183,71936084,89384015,68351906,81593048,79641308,68095613,88394051,60365198,88315409,
    81059384,83159480,76381049,88953014,81039548,88945130,80594183,60935168,73089461,73046189,
    76048931,70164983,76891304,84315980,81098345,81340598,71980634,85408139,88041935,88145903,
    88930514,60619583,34586093,66853190,60561983,84153908,89458310,81395840,83058941,84835190,
    63890516,74361980,73810469,15041638,78301964,68059136,60358619,68619503,61390658,38054963,
    74186039,10648153,71693084,81803945,28649531,88914305,83591084,76840319,61690358,69068513,
    78043169,39346058,63519608,18435061,76108349,70846139,89130584,85981043,35368094,81349580,
    38340956,60389165,60865913,76980134,13450186,70618943,89451380,55491680,85894310,89084153,
    88354109,80189435,70631984,61589063,61093865,63850691,76481039,16541803,60185693,23614958,
    76430189,15416803,61058936,78463019,88341509,79031486,66389510,23645891,61635098,73961804,
    68501693,63068915,78064139,76103489,81349805,63690851,89018543,83409158,85843910,84859130,
    66813950,24986531,63085169,85908431,88013594,88439510,66853901,81409583,85931084,89154083,
    18351406,13845601,83954081,76908314,83590814,71093468,88059134,24981536,79468013,74160839,
    85908134,78930164,25849361,68613590,68910365,29368154,70186349,66395081,63501689,65618390,
    60593168,84105389,84059831,71934860,88430915,78049316,73104689,23648519,76490318,60391568,
    14653108,63519068,54651980,89513084,73186094,63061589,70319684,70349861,16410538,15183064,
    81980435,66983150,74091863,39358064,69160853,71496308,84310985,18654031,29156843,14153068,
    18403615,71038469,70184369,60869351,55046981,89014853,73680149,73491806,71964830,15614083,
    68035169,71638094,88039154,71694380,71834690,71089643,70831964,89583401,59804651,85843109,
    13816540,85019834,10584163,78136940,73619480,36548903,76813409,70489163,84019835,88095341,
    80983415,66150389,66819035,89841305,71849603,63865901,15840136,76308914,26158394,15816304,
    65069813,74380169,61605398,26891543,84089135,71638049,14658103,51456089,83481059,70463819,
    88459031,84803159,80513498,73941860,39063458,71804693,79168304,30946583,16401835,89301584,
    74918063,70983146,78413690,68365091,60591638,60915386,35630489,83094815,24198536,80194853,
    21635894,66830915,26193845,61958360,15864103,89435081,55164908,35430698,65031896,84310958,
    89418035,38349056,84350189,59145806,24395168,84508319,81493508,84835910,65138690,28149563,
    15140638,25134869,76943801,73406819,15148063,85198340,78496301,60958631,61839065,38349506,
    10645831,88140593,54561908,35908463,79401386],
   [48196540,28460539,29036584,13891456,25603498,24836950,20638954,29805643,64913680,13419568,
    16938415,44168059,15134689,20659483,11658934,18519436,20354869,19145683,24968305,24958630,
    26385049,14569183,19635418,40416859,16581943,19458631,24085369,68941630,13495168,24950863,
    24950836,16815394,15164839,11349586,19416583,11695384,16418935,44196805,91490536,19345186,
    26503984,26498053,14391568,18451693,20538469,20853964,16354891,28560349,18916354,14589361,
    23458069,24635098,26803495,63816094,13689541,15438169,79438015,14168935,28069453,16413958,
    20385649,13941658,24306589,14318956,29546038,14589136,19361485,14395861,11654938,13894651,
    20835649,29386504,66840931,40459186,61608943,28603549,19156843,19415368,13946815,48695401,
    15189463,11869435,26489503,66319408,48469015,46845019,15941836,14563891,24983056,25486309,
    28053946,41985406,19541863,11963845,15814936,15136489,25386490,44051896,25036849,44680159,
    11689435,45690481,28095346,20469538,26580349,16193584,28053649,40846951,18394615,15896341,
    11859364,15894613,16843915,19614538,15846913,14359186,28439650,68904136,29358046,28369450,
    15968431,16518943,11589346,11648593,26548309,60968143,28596034,46914085,20563498,11486935,
    16854193,19436518,29568034,24906853,49168405,13968514,14861539,15964183,19164385,14865391,
    25094863,15649318,13948156,26508349,74351809,11435869,23506849,28549603,23658904,13841596,
    20456389,25369408,41498056,23908654,11496358,20539684,53059816,61860439,13964158,25980364,
    15461938,23086945,48694150,23065489,46045981,20398645,15896143,29850364,14685913,66139840,
    16914538,28465093,40945816,24638509,15468913,29860453,45489016,26453809,48954061,25439806,
    25396048,26895304,70594831,14189356,20938456,15936841,79035481,15364198,29683405,23985460,
    16931845,73819504,16451893,20489536,18639154,14589613,23450869,24960538,20346859,18954316,
    20685493,16593148,40154986,24853069,24850396,20398456,40954681,78490351,20835496,18945136,
    13186459,20648395,25640389,25603489,15863419,19143586,41495806,11946385,14586391,11958463,
    29465083,18946513,29304568,16435981,28496530,29684503,29803645,14836195,45940186,46450819,
    53195086,28536409,14136589,60689314,13951486,19138654,78049513,25036498,14316598,24983650,
    26453098,44908561,16419385,28365094,29864503,79853014,46980415,15368941,13915864,15638194,
    16195438,26098354,26845903,29805436,78501934,26534809,18159463,13468591,28360495,25483906,
    19481563,13546891,11389564,26048953,29856304,19385416,61836409,28903465,45480196,48401695,
    63684910,19634158,23048965,49460185,14639518,68409361,14893651,26350984,15936418,25490368,
    20398546,15918463,20634598,28495036,11368459,16945183,14158693,25860394,74031895,25430986,
    18419365,26893054,45194806,18931564,16894351,63864190,23680594,70948531,20386594,11435896,
    11546893,13169854,11594863,29530846,40984561,13496581,29485603,40569814,11659438,15418693,
    24503986,25308694,26953804,24905386,24508396,25408369,11396458,29568340,16893514,16194538,
    14593618,19561438,19453168,18569431,18649351,71385094,14956183,18543691,29603854,14193568,
    15618934,13915846,24865039,44019865,29684350,29530648,68190634,13564819,29038654,16845931,
    25093648,18435691,20456983,19184653,23850649,49145806,16583914,20369548,13659841,23648509,
    25986304,18613945,40864519,14185936,79835104,23059864,20385469,93901564,28639504,23065984,
    49854016,23489065,26305498,23549608,28496305,20468539,13819645,63149068,19148356,20943685,
    41095468,69034168,13845691,75801934,19185634,18341659,11586493,28034695,23480569,25693804,
    28509634,23508964,46094851,13859461,23906485,25360489,25469830,28396504,20635849,23968504,
    16159348,16318954,16851943,28346059,75038419,15834961,28530694,14136859,26985304,13641895,
    20354986,13416958,16589143,28069534,11384956,29506834,41986540,20986453,15691843,25098346,
    24935068,16384591,25048369,18935461,23694508,14351968,25069843,11458639,25438096,11943586,
    29504368,71985430,41695048,90194653,13584916,45804196,20863594,60934186,45681940,13645918,
    11893645,26358490,15916843,64936081,14196385,14561398,48159046,18493165,29480356,60146398,
    40865914,46408951,26503849,15893164,26835904,15134896,24806935,18634195,11469385,78901435,
    26043859,19851436,49806451,25096834,15914368,14386915,13965148,28365049,20369854,20549386,
    70348195,50593681,19613458,60194836,25069483,24985063,15843916,20495683,20854369,78340915,
    18145396,69018634,11543986,29840563,78093541,29835046,75139804,48496501,61093486,45840196,
    20869453,95136904,20683549,29053864,15891634,26948035,13589641,23840569,68106943,28359604,
    48415096,11863549,14158639,11653894,61698403,16984153,79853140,59105368,28605394,23069845,
    18614359,70453819,14918365,23059468,94609315,28045936,63406918,45106849,25803694,28046953,
    24903568,46814059,16384159,61639048,29053684,70135948,66439081,28950346,15436918,18453619,
    24836590,13461589,44186950,20384965,73504819,15893461,69431608,14185639,26908534,18461953,
    71953048,40561894,75043189,48406951,25809463,28634950,20468359,91605943,66498301,28950643,
    78190354,29538604,25486903,29345068,23946508,63084169,11563948,46951480,19631584,18165394,
    29580364,60984136,25069384,68349601,11896453,11643598,26405389,24980536,13869451,28036459,
    41649805,25309864,73109548,19148563,70913845,56109358,26938450,11495638,29865304,19831654,
    40641985,23980465,29604853,60183469,25630948,16439815,90593164,74981530,24930658,40948156,
    59681053],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert5 : { r : Row // check r = true } := by
  have lo : side row5 0 = true := by decide +kernel
  have hi : side row5 1 = true := by decide +kernel
  refine ⟨row5, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group5 := [cert5.val]

private theorem group5_ok : group5.all check = true := by
  change (check cert5.val && true) = true
  rw [cert5.property]
  rfl

private def row6 : Row :=
  ⟨8, [0,2,3,4,5,6,8,9],
   [79062843,65628039,79032648,73629048,84039582,58045926,84209538,88439025,82034985,70628493,
    84583902,66283905,70246398,74892036,72039468,76209348,56850492,59654280,58092456,80398254,
    68056923,23954628,65680329,54809562,56490582,72694038,73924860,13504628,79083624,88054932,
    63826095,70943628,84032859,73462089,83802495,72948063,65026983,73846920,60825396,88250934,
    55028496,65283609,80584329,70486329,50284956,82945803,59504268,88034295,83082945,73204968,
    89435820,73460892,50692845,69825603,60569823,80354928,74890632,82940538,69580623,62098536,
    78436920,76302894,74608392,73460928,60823956,83420895,65908263,68259630,68963502,83024958,
    88023549,78206934,73402986,56820945,50854629,79208436,74086392,82385409,72384690,80549382,
    80253984,78962034,80423589,68065392,85942308,18643025,79308624,78490236,66803925,78620493,
    88950423,54025986,78094623,80328549,68529063,52964085,83429805,80389425,69235806,88230459,
    65820936,73062948,54089652,78693402,76429038,62689503,50245689,85029384,89830542,72390684,
    56925840,89802345,83250489,16302584,74630982,70362948,55048269,59548206,79820634,88345029,
    89805324,52856409,66328059,18645302,16283405,52456098,52940685,65362809,83094825,82035489,
    89304285,76248930,89348502,74938620,79063248,66590823,78903246,74320968,80948253,56589240,
    85320849,58209654,65382960,63520968,74360298,78630249,65083296,23926854,89380254,72638940,
    76832904,68239065,73296084,52968054,76932084,70236489,82430589,82409835,78346290,70932486,
    82803459,24285396,72903864,54596820,10324658,78934206,79632840,80249583,74839260,72490863,
    62560839,70846293,83940285,28352649,52405689,23984562,73849206,80325498,80382459,60392586,
    76893024,76892043,73264098,84823059,89840235,73094862,50592684,88305429,76248039,73049628,
    83890425,58096542,60682593,72349068,83459802,73084629,83498502,62309586,60526893,15830426,
    28423965,83240985,76902483,70489263,79482063,80985243,80958423,74236098,89204853,60238695,
    76034892,85203849,74293068,73608942,84029583,79628304,46084935,62805963,55849602,89582043,
    76324890,70248693,76039248,78460329,78920643,74392086,74983026,74902638,80524839,72384906,
    70892346,72893460,56402589,79048632,85834092,76043892,55084629,76320948,62063859,85428309,
    13504862,72836490,80592483,74029386,70693284,74902386,79240683,70869234,84302985,70289364,
    85980432,84028359,89482035,29824563,78649320,76093482,78639204,16428350,85230984,68293506,
    83425980,89584023,83048295,73209486,22564398,12840536,74862903,79203648,82539804,66358209,
    50469285,60835962,78904326,85298304,76984203,82589430,12586304,65298360,65396820,63580692,
    89408523,80394528,26542983,22698543,55298406,13264058,89824305,80238459,18532064,84058329,
    79620348,73682094,76832940,76092834,76920348,74389206,70862394,85980324,15630428,26295384,
    62639805,66903852,70346928,85942038,80543892,79304826,82598034,14032586,89280543,70628349,
    79843062,79024863,63829560,72830964,72068943,78602934,73492608,73842069,78263049,70694823,
    79423068,73946208,76423908,58605492,84928035,73690482,80354829,66835902,84593028,63962850,
    85983024,68260593,85824039,59406852,80284593,66328590,89834025,89538402,73290468,76390284,
    89825403,72486390,58452906,79043826,59840256,79632048,79604328,85032498,74086923,13054862,
    83892504,68690352,79063284,50528964,60638925,89803452,79832460,78362094,24539826,50956482,
    78364920,89302854,76930428,74690238,76894203,24586293,13420586,66098523,83598420,74620398,
    76490328,15860342,25964238,72086349,76983240,79460832,89523804,78623049,82085934,76928034,
    60862953,88042395,80423598,89438052,54580269,76032849,89540283,78906324,88520394,80298453,
    82405983,70623489,60635298,18534602,62506983,73468209,84930258,29524368,10563284,72896043,
    79286304,85849023,72634890,62835069,78493260,66925803,74683920,89538024,68063529,24239856,
    68026395,83804592,72098436,69856230,89520384,69268035,16325048,82954083,70462398,52584069,
    72930846,80324958,15648032,84920385,76024938,12853406,28942365,82043859,82035894,84392805,
    78920634,83840295,16250438,84230598,62638950,82403985,89324058,83209845,63895206,80239485,
    14206358,88059243,83095842,63208956,84895203,78960423,83289054,83249805,83895402,82938045,
    73062498,15302468,82845309,63692085,78962403,10634285,18046352,89258430,89354208,50856492,
    60635829,73260984,79238046,79240638,70893624,84830259,63506298,63825690,80958234,29456238,
    74260938,78692340,80329584,16508342,24328695,79402368,73289460,74382960,69265083,29624853,
    29856243,68306529,82934580,25936842,70628439,16534082,76348902,68203965,74869032,56589204,
    69563082,74623890,79206483,83984205,22895643,80524398,84028395,14835026,12045683,12804635,
    22684359,78326409,89548302,46908543,23458926,22453896,50429685,60629853,18024365,85294380,
    80928354,88942530,22398465,69803265,79203468,85239840,12084563,76490283,85809243,83428590,
    63956820,28962543,66539802,22598643,22543698,26258394,50968542,82854903,72839064,16530482,
    72063489,62695083,78624930,79328064,68905263,23846952,83405289,84083259,56254098,13286405,
    85094283,23856249,52504968,14823560,45986403,78940623,62358609,70423896,16802543,65968302,
    49638540,24283695,88325940,52089546,26234985,82384905,72946830,13068542,23285496,70389624,
    63056928,85394208,88354209,18654320,84985230,70368492,26285943,55940268,83085429,89350284,
    73968240,78903264,18320456,73068924,63860592,83520489,80254398,70926384,29348256,65602938,
    68609523,13864205,16483502,52864905,85409328,29364528,46895403,50495682,40364985,56842950,
    28246593,70428693],
   [14328956,18295643,19263584,49460825,38906534,34509863,74238590,16493258,16328945,16354928,
    15634892,15386942,13542986,15924368,34690538,13465928,35849063,36809453,49065824,75293048,
    16329458,13245698,18594326,13689452,19643528,19384562,18642953,39584630,38390654,14632985,
    36845390,12958436,34530968,34560839,13295864,39583064,18693542,38063549,45892046,44982605,
    30538694,45604928,78953240,33658049,18529463,46925804,40658249,19234568,14385296,14965328,
    42409685,12369854,14392856,15324986,40965482,14293568,19328645,30963548,16532498,39054836,
    13948625,35498036,13652894,35843069,16253498,15369248,15836924,30349586,15648932,48245906,
    38530649,18946235,18392645,45948620,18256394,92694530,52839650,33864950,39543860,33094856,
    12568493,48245960,48409265,50953862,18596234,40246895,12463958,12934685,19483625,38653049,
    14925638,33846509,45640829,49486025,39048563,70532948,16534829,68064392,42859604,75384092,
    46095284,70839524,19245683,12546938,36305489,19458326,39546380,13462859,30683954,40958624,
    34850936,46208945,35603894,18635429,15436928,42895640,39460583,39365084,48459062,40256948,
    40942586,15364892,34690385,19485632,33456809,14269358,15462389,15928634,14835926,18953264,
    46802495,16925348,14953628,33485690,18534269,30985634,13946852,33805496,12659348,72903548,
    38650394,12538946,14689325,16934258,36084953,13426985,12968354,36435098,18534692,16394285,
    13452698,33085496,38503964,19648325,34396580,42049865,19645832,39534806,30456398,16295348,
    39043856,38549630,44856209,13849256,14538962,34590683,50895236,15329648,34698530,39506834,
    14589263,38960453,39830546,53269850,49862405,19683254,36359804,49586402,15926483,62964380,
    35409638,16934285,63849062,35396804,34865390,15896324,34805369,38304956,44602958,16395428,
    12849563,39685304,14583692,14953862,36853940,19562483,45894206,49620485,53905682,13864592,
    14529368,30983456,40265984,19543628,19285364,35463809,19268435,18692453,12564938,16293845,
    35630498,16543892,39683450,14628935,39068453,40984625,38409653,45604298,33960485,39843056,
    38469305,33085649,39635048,15936428,33695084,38935046,16593428,14692835,36094853,15694382,
    44862095,78504932,68240396,38346905,18529634,52583690,13286495,19483562,13842965,16895243,
    12634598,13468592,13452689,19263548,35094638,33958640,40486259,35384609,35034986,14265938,
    18352946,42658409,68342069,15492836,14896325,18459326,13482956,13249568,18369425,19832645,
    12453896,36538049,18659342,19326458,19352648,15286943,15496328,16582934,33495608,18269354,
    33854960,13628594,53506982,12894365,12369584,73048952,45960824,13942658,30849365,36098543,
    35306984,15368294,33948065,13956428,14892356,18926354,14362958,44962058,53590862,12863945,
    72438905,73290845,19584623,15943268,19328546,44802965,79032854,36085493,38654930,18536942,
    44206859,18934652,16892534,33964508,36309584,34853690,16845932,13294856,35480963,16829345,
    15493682,18945632,18632954,14369582,38354690,34895360,35893064,46259840,33806594,48095624,
    33059684,12653948,15843962,36495308,34639850,44269580,70892345,36350984,39463850,69402836,
    13946258,13294586,36845309,13629845,14893526,19654328,15392684,33896540,13625948,19538264,
    19432658,13826549,42640598,12936854,12638594,12359486,16483592,34906835,12968543,15932486,
    19468253,15328469,46820945,18425936,18569243,14328659,33659480,75902483,18465923,35360849,
    18432596,30458369,18925463,38493560,16943582,49048265,34586093,16854329,14982365,34356980,
    16592348,38049653,30356498,45280694,14586932,13645982,14935862,35068394,12893456,39056483,
    14356892,18345269,42590864,45642890,13486952,19428563,42586049,16928534,12954836,30896354,
    49586240,30536984,69268043,16942853,12863954,15269483,13458692,13496285,19653482,33504968,
    16289534,19635284,18594632,48240695,30658934,14258936,16834952,39865340,79502843,72304859,
    60849263,16549328,52830695,75023498,14856293,13869254,12893654,18546923,39348065,46024859,
    42896405,33456908,38659304,30563849,72389504,63248960,35480639,12856493,14689532,45268094,
    42456089,12596438,49658204,39635480,39453680,16458923,15843692,13548692,35389640,38450963,
    14829356,49482056,16293584,92340965,38063954,16349528,46258049,30493856,48490625,14952683,
    33065489,49208465,19432865,15684932,30935648,62639804,16435892,14593862,16489235,18254693,
    72945830,33608459,44980625,14635289,44026958,16389452,14698532,19432586,14953286,63986420,
    13456829,13285946,12869543,15923486,35038649,39546308,12964853,16943285,30389465,45496208,
    38634509,73850294,15846932,68402963,15269384,45064928,36850439,55926830,16584923,33580469,
    12634589,92945306,34569380,18349526,53956280,30349865,45629804,18563492,52068953,33649805,
    79254830,62936084,96935240,12549683,18536924,69436820,14832965,12364895,74932085,30895436,
    18325649,49458602,12348596,14659238,16349258,12859436,40485926,99506432,12586349,19563842,
    72304985,74902358,70259834,19652834,33865904,14392568,39480563,30846953,13569428,12896534,
    64392086,15896342,42905648,60364829,74329850,59685302,13254896,39368540,12865394,19284365,
    19865234,34863950,19345682,19356248,16932548,30684539,13695284,38309564,14532869,16598234,
    74289035,14856239,30358694,44859026,30498365,35649803,95693042,36309854,96049523,36480395,
    45428609,59850632,36853049,45924086,45942068,15869324,72380954,13694825,70438295,35936480,
    72458930,42468095,18234956,75239408,64680392,96402359,72849503,63248690,56980352],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert6 : { r : Row // check r = true } := by
  have lo : side row6 0 = true := by decide +kernel
  have hi : side row6 1 = true := by decide +kernel
  refine ⟨row6, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group6 := [cert6.val]

private theorem group6_ok : group6.all check = true := by
  change (check cert6.val && true) = true
  rw [cert6.property]
  rfl

private def row7 : Row :=
  ⟨8, [0,1,2,3,4,7,8,9],
   [67029831,68130927,57129804,52089714,52791048,57920481,58102947,61309827,37924308,28214397,
    51094872,60928731,51872094,67298013,62938017,49710834,62781930,62309187,62193078,62198307,
    51702489,54712098,54092781,54709218,63071982,54218790,34970328,60783129,51784920,52719480,
    67208931,67920813,59214087,68901732,51048927,60798123,69173028,38972043,68709132,67239081,
    54207819,58470921,67231980,60187329,62301978,57921840,67930128,51428097,29238471,57148209,
    68392701,68173290,61023798,60839217,43981074,40781394,51497082,54718209,61879230,68302197,
    69187320,51942087,59481027,39038427,63279180,28921374,37398204,59241780,54280971,63018729,
    24379128,62830791,43984170,37240389,47143089,59174820,59708241,61837029,57849210,62130879,
    68037921,14123807,58127409,58927140,32937408,50928714,50948721,62970318,27384912,68792301,
    59271408,62038791,69238701,63089217,60123897,30789423,28913247,62173089,68079231,27839124,
    68720931,69870123,39403287,69082317,37082394,60723198,52184907,62013987,68097132,93984201,
    33420897,61283709,61980273,63219708,51290748,51207498,54892710,52081974,63798201,57810294,
    61829073,61372890,50479821,50297814,67213089,30394728,24271983,30973248,59174280,63978102,
    58941207,50419728,58192047,28491273,52748910,60732891,59021784,69307821,67398021,67208319,
    58701924,38790234,11803472,57109284,37234908,41807349,51420978,52470891,62087931,52098147,
    50874219,54217809,68917302,68270139,58104972,59472180,11023874,68321970,57204891,69278301,
    32703894,51908742,62873190,60732819,63029187,68017329,62791308,51278409,69820317,60192783,
    69073182,24219387,49481703,93901824,38729043,61389027,67982130,50842179,58742910,57412809,
    54297018,63289701,50812794,54209718,60832971,63197280,69731280,63910287,59207184,67813902,
    61823097,62730918,60871932,32740398,50982417,63871029,27413928,50982174,49410738,63127908,
    68302719,98349102,67280193,52098417,57418209,51720894,62301789,61297038,60321789,54210987,
    62790183,67832019,13780421,44079138,52471098,63891270,37894302,54182079,43798410,60197832,
    22317948,18234017,33902784,62308971,61380972,60973281,94923108,54219870,69023781,69812307,
    18341027,69310872,60912873,58209471,69781302,63082719,99430812,60712389,49813470,32470389,
    24738192,50917824,59421807,50917248,51827094,39047823,50821974,63092178,69713028,60897231,
    93892104,98049321,24137928,63197802,67032189,59142087,60238917,34382907,62890371,62803719,
    61798230,27932184,63180279,51798204,17821340,60293187,92319084,24213978,62137980,69183072,
    14178203,68790132,32073948,67032198,68072913,18320741,93249081,99134802,52940718,57012489,
    67320198,59714208,69130278,62980731,63128709,11234807,63208197,94980321,68293071,12380174,
    93912048,39024873,37902483,33204897,57819204,98910234,60279813,18123047,18017423,39870243,
    54720819,60329781,61798032,18024713,38973420,59782104,61973028,63187920,59120478,39427803,
    57098241,51028479,52749810,67102389,62913708,99142038,48730149,32034897,99218430,51987420,
    67832091,51794820,47914038,93189024,60183927,34028973,12810374,94839210,62931780,59748120,
    63902718,17034281,62380197,67298301,68913027,52791840,67932810,69320718,62970183,51209784,
    67021938,52140987,69180327,67321980,91230489,60391872,29284137,52097148,57490218,38932704,
    90813249,52178094,61803927,60981732,47831094,61938702,49431078,69782013,99208134,99018324,
    69127830,61329708,57210948,94031829,68327091,22387914,61987302,17201834,54708912,50821947,
    39237804,18107324,63281907,62091837,58042791,32304798,69183702,62930178,99283014,50894712,
    69873021,23827914,67091328,50214987,38934072,28173942,69203871,68702931,62308197,60928173,
    22384791,68297301,67819032,61039872,67189302,63012978,14817230,68092731,18032714,69218307,
    61798320,69730182,69273081,48013479,52179408,69783201,68392017,58297104,98492130,30738924,
    58107249,63019287,92348910,60328179,69718302,61982730,61237890,67829301,12480137,63018972,
    68731029,60372198,91392048,69807231,52419078,32743908,61789032,62179380,10413782,99841230,
    33894702,22871394,90134298,63097218,69123087,54912087,67391082,61823907,49301874,51204978,
    67891320,24829317,17218034,51497208,62079318,17281340,98140923,12108347,62789301,21437982,
    69270381,60283197,18413207,62309817,98192034,67012398,39207348,94231890,59804172,61309872,
    60198732,54780192,12017384,34879023,62803917,90239148,99438120,60219837,33804729,51829740,
    23917842,69130782,29318472,18402173,59170284,69230187,11824073,32079483,34890723,27423891,
    69108273,23782491,93284019,13278140,49830147,13408271,63072918,39723048,14308217,68307912,
    18317204,91289430,67193082,99180324,23247891,32379804,68732190,14801237,67092813,39724380,
    51824970,62389071,24832791,99842310,18042137,21972834,32974083,94109328,23947821,41893074,
    92140938,54291780,63782091,67328019,68021793,63120987,69271038,93921084,37430982,21497238,
    94398012,22391847,22871439,68071932,69720318,27439281,68130297,91089234,58472109,93842091,
    93210849,17801342,34892073,37893024,11472083,92490813,61378920,63207891,17382401,23792418,
    94238091,60319782,69728130,90421389,90389241,37203849,18134270,93908241,60987213,68173092,
    37203984,59874210,68910273,51708249,93091482,11738204,67928130,54970182,91083294,61978203,
    39832074,62793081,58709241,10132847,59087124,99102834,11382704,58102497,57910824,54972810,
    37329048,94831029,48940713,94093218,51748209,59724108,48947130,90941823,63719028,30738492,
    17218304,58712409,17081423,18013427,21394872,22789314,40814397,63907812,21497382,24829713],
   [39013478,33149087,20379482,47982410,34107398,39734108,20748392,41874209,23920487,30349817,
    24890273,50721938,40984127,48129704,23872490,39041873,12147839,24783920,28234097,88142039,
    44087129,27234890,22789403,27483920,23780942,30193874,37041398,40417829,38403179,22870943,
    57098123,22349780,44710289,33147098,17294183,24382790,28902347,18742913,91230974,17281934,
    34038719,29348207,42104897,20942873,34370189,29804327,49748012,23089274,20283947,44012798,
    47104829,17428913,48472109,14837219,39017348,47481029,39873041,40941287,17198234,34703189,
    48927410,34309871,11723984,22347908,27840923,27908243,57382190,11274839,23078924,12473819,
    47241089,24380927,41082749,31983407,27934082,47801249,44980127,38310749,37031984,37419308,
    24928307,49810274,33074189,13914728,28794302,49714802,29723048,47849012,27942830,27943802,
    31974830,11298734,49280174,22037849,20348279,27902384,33014897,29208437,20892347,28024397,
    48741029,42741809,27839420,27028943,20429738,28407932,29230784,40124987,18741239,29483027,
    30739418,12934781,42809741,28249073,23902874,81243890,23824790,42980714,38973014,41029748,
    17248391,24290873,27328904,29024738,49417082,40712849,41027489,23904278,39017483,34318970,
    27204983,13729184,41097428,34793018,12391784,41498720,33041987,20482397,49870124,14971283,
    33410978,20728934,20498723,18912374,51872039,34198703,28340927,22094387,30341978,12798431,
    34891730,17439821,13491872,47421809,17249813,20297483,20829473,29340782,49807421,41409287,
    22397840,49847120,23074928,27984203,24703892,37430198,27089423,38917304,24279308,42841970,
    29748302,22487903,28249037,44782910,23948072,22734890,48201749,28790234,17319842,47291048,
    28793024,20278394,39874031,29082437,30189347,19217834,22498307,23248907,11294837,27803429,
    37489310,39731804,23207984,11794823,27423890,34971308,22907483,31843970,17392814,22340897,
    24293780,22839074,23498027,39743081,17921348,20849237,18432719,24083927,51390872,27439028,
    41042978,23970428,37043918,44079812,13819247,41270498,28079342,27830942,24739028,31408973,
    80892413,12784139,30389741,23872049,17413982,88123940,30714389,19824137,13849172,34173890,
    24792380,38910734,19718423,24829037,28923470,41807942,18291734,33701849,47409182,27923408,
    31347089,33784091,29023784,31907438,20783249,47180249,28934702,83210984,28079234,20497283,
    22378094,24329078,49401728,29430728,23792840,24739280,11834927,38941703,47108492,13927841,
    14397821,18341972,12813974,27243908,14278193,41209784,28032479,18437129,28273904,28420937,
    20394287,30134897,34890713,24792038,29423087,47140289,33871904,39418703,29078423,13974281,
    23789024,40741298,11284397,20283497,22749803,19842731,14238197,33194087,40124798,31943708,
    33419870,38914703,28903472,22340879,12473198,34017389,33701948,34907813,48709412,14982317,
    44871029,38740391,17981243,31730489,38793104,27894023,22934078,33879410,22834097,33479108,
    30731894,17321849,31489307,23029784,22409783,49870421,47109824,41924078,84081392,41209847,
    19724831,51827903,17428139,23807924,29432087,18413297,22384079,30147398,20928743,28409327,
    20287349,42410798,51827390,27803294,44271089,13847291,12387194,39704183,24923780,20293487,
    18497321,30719348,22493087,11783924,18143729,20824937,83920184,22890374,30197384,42108749,
    31397084,30398471,20472983,80814923,12179834,28732094,23489207,23842097,27824930,22734809,
    38701439,44089127,28932074,19184723,22398047,20342789,42984701,22803497,29034278,33019748,
    39073841,82108439,13827914,20847239,17134289,18174392,42849710,20743892,27234908,29802374,
    20923874,18247193,23928047,48712049,29234087,13481297,22789043,27924380,34013987,37013948,
    12398714,30173498,20372894,42409871,17149283,23290847,17498123,39814730,48724019,19847312,
    39083417,44917208,49210487,24083792,42987140,30431789,38703491,14182397,23497082,29208347,
    24382097,14283971,30473189,40247198,37491803,29384207,14738921,44821079,31347890,14972138,
    48974012,18472391,18134972,12894317,29487302,81802439,44108729,39371048,27048932,31849730,
    42401987,88490213,27083942,80839412,20438927,37043891,47082914,30718394,82048913,29284703,
    14918372,89034812,38947013,20872934,24307298,17289143,23280794,41297804,38071934,30473891,
    28043297,92497103,29723840,57213809,23042798,27904832,19423781,17148329,31948730,19732841,
    48407291,39143078,12879431,11984273,49841027,48714092,23497028,42849071,47201498,31097843,
    12749138,93270194,51279083,17283491,23248097,40294781,41842907,28720934,11382479,31904738,
    11832794,40417982,22084793,18239741,28920347,29784032,14198327,38471039,99130724,51039872,
    39143708,14913278,24879023,93094172,49017842,18431297,38307419,51839207,31879304,27840392,
    18741293,82893410,90273419,27984320,30873194,52031897,27324809,38394107,47192480,11749283,
    13719284,49472801,37930184,29720438,24329807,31834790,82843091,28432079,44281709,38743901,
    23478209,52178930,37918043,91794032,99412703,12978413,82180493,18429713,42897140,57213980,
    11389274,34019837,37389014,89410382,37194308,58091732,12134798,30843179,99701324,51392708,
    53721908,41940782,12379184,42107489,91204739,34370891,83180294,11389742,50237189,58721093,
    50389127,48297401,94219703,99274031,53987102,57139082,22483709,93207941,42498107,19187342,
    11327948,44729180,44910872,42089714,31807439,41078249,58971320,88921034,99743120,84901832,
    31739480],
   [(7777778, 9584327160, 8954327160), (7777779, 9685432710, 8965432710), (7777788, 9685432710, 8965432710), (7777878, 9685471230, 8965471230), (7778778, 9685431720, 8965431720), (7787778, 9685413720, 8965413720), (7877778, 9685143720, 8965143720), (8777778, 9681543720, 8961543720), (9390000, 6293541780, 5309648721), (9939000, 6291354780, 5309864721), (9993900, 6291735480, 5309876421), (9999390, 5024789631, 5309872641), (9999939, 5021478963, 5309872164)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert7 : { r : Row // check r = true } := by
  have lo : side row7 0 = true := by decide +kernel
  have hi : side row7 1 = true := by decide +kernel
  refine ⟨row7, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group7 := [cert7.val]

private theorem group7_ok : group7.all check = true := by
  change (check cert7.val && true) = true
  rw [cert7.property]
  rfl

private def row8 : Row :=
  ⟨8, [0,1,2,3,5,7,8,9],
   [57580192,77390218,59802715,78792031,72089713,51059827,72370891,57180295,50917285,51987502,
    79217380,71820793,58029751,45091873,79207183,52185709,70871239,77019328,57890215,33598702,
    73917208,91058293,77019823,55208197,50285971,93918025,79082713,77830219,70398217,38275039,
    93591280,57205189,59751802,37985203,57920185,52108579,55872019,71208973,52018975,77198032,
    57518209,71087239,55720198,55219870,70219873,95912803,55179802,99085123,72871903,78920137,
    50975812,77382109,43170958,79083721,92301958,58079512,90592381,91092538,48935017,57925801,
    57082519,51725980,48791035,51902587,91590823,72910873,79073218,71983027,98190253,77138920,
    52158097,50172589,58270951,58521970,59587210,72708319,50982571,78319720,73781920,58207159,
    45701938,51827059,59507821,50258719,70392187,72703891,38309527,51570298,23891752,41395708,
    77912038,72083971,90395812,70897321,77890321,70937218,51098257,52975081,59270185,72719830,
    73820719,23251897,17810235,72083917,58520197,99120835,51890275,72031978,28927315,72908371,
    77218390,47530891,98590321,91958203,59701285,33207895,73172809,55892017,79803271,98032195,
    72178390,45093187,51895027,50795281,71872039,59810752,90821395,73192708,47091583,32509783,
    49135078,58501729,93958102,58591207,79120783,73897012,72193870,52019578,78320719,72790138,
    11738025,55017829,43758910,59875021,71208397,91835902,58597021,41890753,58920715,72370189,
    59205718,49310875,51950278,73270918,92938051,73712089,98093125,71738209,25728913,50857129,
    72389017,58205917,13025817,52180579,78071923,49073185,38072359,52078951,50721859,95903182,
    91023589,79028173,71780923,55102789,58209157,38735209,55207981,78293701,58175209,91203859,
    78370912,91523809,92901583,28913572,40351789,70192378,10357218,58057912,52089715,78039271,
    98291053,79732018,51920758,79817320,51207589,72309781,77290183,45370918,70182397,99853201,
    70872139,47318905,70239718,32037859,77819203,59570821,59208517,50752189,72198073,91389025,
    55087219,71928073,35738902,52087519,57198502,93208915,52087159,70289137,70387219,79102873,
    90213958,72019783,90251983,39520378,50718529,49713508,78709231,79018237,37239580,95981023,
    77219038,92015839,70897132,43578910,57950128,55029718,72738091,50581792,39735802,50895217,
    50198725,47935108,77301829,93985210,93029185,45893710,37980253,47895310,71982073,50189725,
    79203781,11278035,73972801,58250179,18321057,49578031,72189703,50182957,71708932,72137089,
    70783921,70238197,72013789,72970183,30385972,57891520,48315970,99821053,51870952,21872935,
    48573109,50598271,41875390,59501287,41709358,33780529,77318029,38025397,79720138,38035972,
    25172893,77213089,50721598,79831270,25873291,90352918,59758021,73819270,59021785,39875302,
    49385107,91529038,73187902,41089573,73978021,71720398,47039185,52187095,11032875,71879023,
    22791538,73192087,59210578,95820139,59528017,79082371,72038791,72901378,72108937,52095187,
    52701895,52701859,50257198,51290578,77209831,37985320,55019287,39857230,55801729,57502981,
    78207931,59821750,50981257,79238071,52057891,93120598,13851207,70329178,55792081,95809123,
    50712985,98519320,70123978,72938017,91239805,57952180,92389105,99381025,33028759,78921703,
    78721093,77290813,73879120,47851093,92958031,12081357,43789015,78317902,57512089,92198305,
    92801395,71920378,39387052,77902381,73892017,70879213,50852791,73721908,91380295,79170238,
    93819205,50728195,33079582,55928701,51507928,79183702,71239087,78072319,70317289,38532079,
    70927138,99538120,78721390,51287059,33502987,71027398,50821957,33057298,59520817,30829357,
    55720981,50215897,33028597,35782093,92589031,18750123,79013782,50192758,52578109,77392180,
    78390271,52015987,79173820,58912075,70791832,95913820,58572019,78203971,77280913,73920718,
    55789012,52978015,98352091,39280537,70823197,95029813,51802975,73809721,71273980,58097521,
    72017893,51502798,73907281,55982017,50218597,57512098,41908537,43189750,70921873,79732081,
    59807251,72791803,79803217,52970851,78197230,71972083,70372891,72073891,71237890,93209158,
    92803915,73789021,92098531,50875219,79037281,73892071,99358210,99210385,73107829,33905278,
    35023978,57289105,70782319,73172089,98059123,71932087,73091827,71809273,78231907,70231789,
    39738205,70827913,33598207,58950712,78039127,79208713,72903781,38305792,78179023,58792150,
    71870392,70127893,70371928,79182037,57059281,77180239,30785239,50517982,72179038,78702193,
    50187952,50297851,22583917,77908123,92158039,12510837,79718230,52795018,52150798,25298713,
    30259738,50271958,58091752,15783012,93918520,59572081,78012793,25831972,72801973,71290837,
    92183509,59720581,58072591,79281703,95139028,11357820,41897530,77089321,18032157,15382107,
    41385097,17238150,93892105,52597018,22159378,78237190,32873059,59180257,55987201,78092713,
    78137920,79381207,52019857,57519082,32087953,92910385,47931805,10871235,18032715,18270135,
    37920853,70923178,91582930,30538729,57852910,77280391,17230581,40579318,90851923,45190378,
    98320159,79781230,29153287,59158072,50728591,13580127,72390817,57085219,73921807,73182907,
    40157398,13210875,71093872,70891327,51985207,91280953,71837290,91832095,30972835,93805921,
    98031952,52750189,77931208,77139280,78739120,43710895,13152780,38032579,18312075,72081397,
    90913258,51205897,30759832,32530879,55817290,29512873,13178520,71392087,77218039,71738029,
    72089371,57589210,22835917,33285079,27198253,17153280,41857309,37392508,57059218,25318927,
    45098137,79810723,28371592,15187230,51970285,10285731,78017932,18257301,15218073,17301528,
    28952317,95832190,71830729,32853970,58719502,22139857,35973802],
   [12578319,35397810,20578923,12587193,49512078,45079128,30198573,30851739,40791582,13597812,
    17952831,37985031,38105379,42957018,33107859,30815397,13198275,12519837,17285913,15913782,
    41792085,45170892,27903258,80398251,31350879,13581927,19378251,22753089,30597318,83025189,
    35083197,48719052,41578920,40591728,40915287,40952718,37831509,30817539,37581039,27089523,
    19187325,30813597,42097518,63091872,49107285,29537280,37350189,20973528,67930218,28759023,
    82389501,47510289,48295170,33185097,11982753,41592870,37103598,28527093,12831795,45721098,
    42891570,41290758,38570139,27259308,25293078,47582910,45210798,12178593,27389502,29057238,
    11287935,63097182,22908537,19172385,48925107,23572890,35381079,39813057,31830579,42179508,
    17315829,63128790,27038952,20972835,38501397,47208951,37319805,47091258,25237890,18317259,
    41529078,40987125,30583719,41279085,49021578,39853017,31805739,42975180,62971803,48901257,
    47152908,12357981,31390875,28902375,19253187,47152098,30351897,38079513,29325870,28523907,
    38071935,85081293,18217395,49570218,39875013,22953708,15892317,11238597,30183957,38935017,
    45721089,45891027,30197538,35731809,19135782,15798231,12957813,39175803,37138059,45187920,
    11785329,39375801,18123957,11298375,41087259,62310978,40872519,20852973,27095382,38059317,
    49178502,60318972,11879352,18372519,37931580,69283071,39158037,13579821,30789513,11382957,
    38753109,37801395,81850329,30578931,20927538,12185379,45718920,31975803,33081795,48970215,
    28902753,68270931,39350187,39351807,49082571,48509127,48905712,33970581,15821937,31780359,
    38057319,17918325,13829175,19831257,23059278,27209538,39358017,92739105,39815730,42891075,
    33705198,17298135,28539702,11573982,28752093,35301978,19837152,18239175,37983501,13817925,
    12183975,17921583,48520971,47258190,41057928,17823159,38539710,25790238,49217058,27582093,
    23952078,11753298,39780135,19758213,29520873,13798512,31038795,22759380,20325789,27203589,
    13218759,45872910,19281753,20873952,41892750,25209738,15381297,17829315,20528793,33851907,
    23902785,13179825,42951087,11328957,42190785,33759801,40589271,12179835,35739810,17583291,
    62309718,19817532,13958217,12598137,18291357,19783215,60917382,27390852,31837590,19235817,
    48725190,17921835,11295873,11539782,18127953,17598213,12159387,38035179,11823795,12793158,
    35013789,61730982,15398172,49051278,30579831,38150379,29738205,18231975,15932187,82850931,
    38310579,12758139,61873290,39801537,37930518,30315987,25278930,60173298,22890753,48275091,
    45879120,67892130,13819527,22357089,35081739,49250718,33179805,30183579,35807319,25709283,
    30139857,49120857,18251937,11257398,30751839,18179532,42058917,27205893,27938502,29270358,
    17519382,12319785,25893207,12317958,49517208,13295718,11583297,47105892,11237895,61087329,
    35013978,12759831,81350892,15789123,30731958,31985307,15378291,38930751,40759128,23875902,
    11378259,13592781,28920573,29273805,61083729,20923785,25928370,19823715,13251798,11827593,
    38379015,17125839,62793081,29857302,11538927,23708295,18351297,42185907,30537981,67231089,
    47210895,61729830,30351987,42107958,20389752,38795103,12978135,13195827,19138275,42157890,
    35719803,31095387,60723891,18215739,23879025,22087953,29025738,45289071,48297510,12975318,
    27328590,28932705,11328597,20752389,33780519,25072938,29703258,42859710,31983057,12175983,
    37198053,39870315,60187392,19285173,20375928,61089732,11978253,15213987,40279851,33079185,
    39857031,63027918,18279513,30318579,42901578,15782913,31580397,15971283,17913825,37839051,
    42795108,82309851,30195873,42917508,28973520,42905187,25729038,13829571,12983715,37815309,
    17915832,29273850,13529187,38519730,35907813,13178295,23289057,19158327,20793285,49087521,
    11793285,31798530,49271085,38705139,15391827,38307519,45019278,63082971,29207538,19578321,
    37503819,27023895,61782930,17825193,39531078,20897352,29702853,23087295,22590873,20273589,
    12931875,22875390,63781290,18512973,20275389,39807513,17132859,11975382,38093517,37903158,
    13928157,37859301,19537821,38593017,45907182,63108972,13795182,37591803,63102978,35109837,
    60792318,19812735,48507291,15837921,38350791,13182597,35180973,15879231,30958173,38930571,
    42108795,81950823,11798325,41520897,13521978,29587320,35180739,11378925,62871309,12583791,
    89513280,62713098,93109275,35701839,20957238,15813927,13217895,45789012,37193805,31593078,
    25893072,83201589,19237581,48295701,62907183,33078519,47891520,23859207,28703259,17835921,
    45290781,28953270,80985132,20357298,11293857,82130985,12153897,15783192,83190528,41285790,
    45078192,30758913,28502739,41875209,29350782,40918572,30317895,95127903,27928530,48791520,
    93071952,45029781,82159308,27289530,41975208,20297358,11537289,28705392,13875921,40971582,
    29387520,33578091,61029837,35738901,30375819,39158307,11859327,23207598,11725983,29753028,
    23957820,63127890,68102937,69082713,39701538,39538701,15312897,48291750,28597023,42195087,
    33798150,49087251,91530792,20835729,28972035,38053791,42908751,38135079,62819730,18217953,
    27589320,60132897,35813097,20235879,62839107,20852397,47058192,31905783,27905283,39780351,
    12918735,83829051,61738092,45179028,17582319,35193870,30759831,38793015,60372891,61739802,
    25238907,19285713,11927358,22785093,67910823,89210385,23872905,60123897,23957082,95107932,
    20523879,17531298,20539728],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert8 : { r : Row // check r = true } := by
  have lo : side row8 0 = true := by decide +kernel
  have hi : side row8 1 = true := by decide +kernel
  refine ⟨row8, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group8 := [cert8.val]

private theorem group8_ok : group8.all check = true := by
  change (check cert8.val && true) = true
  rw [cert8.property]
  rfl

private def row9 : Row :=
  ⟨8, [0,1,2,4,5,7,8,9],
   [71240978,60571982,40987415,74970281,61508279,65780129,65082719,74182790,60275981,92819045,
    62780951,67058291,90281594,14581720,15810724,99284015,79104728,65179802,78941027,94198052,
    35042987,71402897,15178402,90592814,38972045,41579480,41807594,74087129,38045972,32408975,
    99045812,61985702,77024189,60718925,14081752,95928140,40948157,69758021,12801475,91289405,
    10254781,78794210,91842905,67980215,67851209,49105487,71870492,45810974,60298571,77109482,
    15127048,90459182,69857120,79487120,60719582,90159284,67852019,44581097,77108249,37504892,
    74107298,79271048,61975082,15280471,78429710,99458012,94125098,44798150,62081795,92894015,
    18051274,21972458,90958124,15740812,17802514,72918704,70918247,71098427,14805217,72089471,
    65087192,61780259,10718542,48574109,74172908,98290145,72894710,95819402,99804125,60871259,
    98240519,71097842,68102579,62870519,91582940,60175298,12458017,78479012,71047289,98421059,
    78094721,77280941,72748109,71208794,72740819,61970852,10184572,45781049,67028159,68279501,
    68570129,41045789,91045892,74108972,95824109,17841502,69871025,71274980,65972801,72807941,
    61702958,74120879,79274180,77108924,72409187,74127980,21748592,61089752,41450789,67089125,
    61927580,79874021,78724091,72704198,78124097,94029185,60185972,70829741,60178295,14825701,
    77289140,94192805,78942170,77429108,61280795,48109745,90942581,17812054,77089412,35029748,
    62519870,74281079,18021457,69857012,41540897,95418092,12108574,61072985,98591402,74871920,
    79871402,65801729,47984105,68017592,47591084,70291478,79742180,67890152,91290854,67051928,
    60971582,94981205,14278051,77924018,98019524,79401287,61825970,62579018,69850127,60815729,
    21572894,71428079,68120795,49805417,35972048,72049817,99124805,35978024,90124589,69807152,
    70471829,65702189,18072154,79421078,61052798,10152847,79417280,95892041,61952780,60287159,
    22758194,77491082,91958042,92804159,79107842,77412089,71294087,67210589,98054192,67185902,
    68791052,41079854,60127859,38745209,78297140,74978102,69510782,94081529,79804712,15048217,
    25187924,91280549,72914087,90981425,25194278,15012847,45148097,65280197,49058417,78124709,
    65870129,78140729,79728140,90412985,65798120,78407219,95412809,95941280,72987410,62805971,
    67589102,70849127,67150289,72487109,67502891,62801759,92140958,68275019,67510982,32987054,
    78921407,77412098,79702148,78072419,60257891,70947182,67259108,24917258,18104257,77218940,
    74791208,60978512,92095148,74281709,44915780,71409872,60987125,71298740,92801954,72108497,
    71098274,68912750,68195027,98940125,78712940,79187240,71709842,68975102,27185492,61750982,
    95904812,62815097,79241780,99054281,94298015,70728941,74187092,79082417,62910578,62580719,
    10487251,67905128,69128507,65980217,94902815,65810297,74782109,61728059,45908147,79721084,
    79871240,77104298,60819572,74192780,17520481,60519728,92910854,29541278,72871409,90859142,
    25781492,62957801,17458210,72409718,78749102,39025874,70914782,12810574,67120985,71940287,
    41985407,11048275,60985712,62109578,72478910,62750198,71789240,60125798,65982710,60158729,
    62508197,94819250,95294180,94280915,61257980,71204789,61872950,48915407,65108792,14721850,
    70814972,72410789,78021794,11205478,77908412,71742809,62789015,28719425,74297801,71024897,
    78701942,77918240,78904172,70214879,95912804,60715892,17052841,71872409,29712485,68972510,
    10527814,69812570,71724890,99458102,71279840,65109728,27945821,71097482,99452801,74108927,
    78920741,77928410,78409217,60819257,15718204,92485910,11470582,68915072,91248590,79782410,
    71092874,17815204,38579042,90925814,74021987,94128590,60527198,68725019,62907518,41058974,
    49410875,72418790,72140897,39874205,74082971,25874912,48479150,60295187,98401529,70981247,
    79072481,61572089,65801972,90158942,11582047,72109784,74879210,65287019,65719280,78974012,
    77410892,92590184,18150724,91905428,15812704,72890417,67129850,67981025,91029854,72197048,
    72084197,14801527,71279408,78147290,70192487,62795810,95420189,61025987,61082597,69825107,
    17285104,69701285,94910582,69718052,61087529,61502879,77194820,77842901,27941528,68012957,
    77198420,72741098,78097412,67281950,10745281,78294107,65018279,70481792,15470128,70872419,
    94920581,79241807,74817920,72710948,15782014,78740921,68710952,67281509,74920817,78927410,
    17058214,72809417,14815720,90248159,92480159,61580792,72840791,72798140,15028714,60298157,
    79780214,24752891,68297051,98129045,22194578,60125897,74920178,17820145,60582719,65182079,
    71428709,98012945,72971480,98154290,79814072,74792081,38450279,71024987,78792104,74218097,
    27281945,62017859,77109428,12785410,37580942,95019842,74102987,74287190,78974201,99041258,
    68027195,12718054,11502748,67901582,90892451,77098124,14517280,15427810,95429018,34789205,
    68509271,98245901,78107924,70129847,22598417,98201594,95489102,72978140,77418209,69085217,
    67095182,21892574,71498027,22571948,60198572,79471802,77049128,69280751,98029415,49154807,
    65078129,74720819,72817490,92415809,60718259,48451790,71802479,49150748,99582014,34298705,
    79817042,72418970,77402918,34027598,18271504,78194702,77498210,62075189,71074892,60572981,
    45798410,17401852,32459780,70981724,17150428,37042859,68091527,14718025,79128740,72847109,
    60571829,91980452,12417805,69782051,91082954,65089271,60219785,70147892,91950428,60189527,
    40845719,35740298,74712980,92154890,49478105,25712948,74201978,10172854,94819025,25142897,
    91294085,35729480,37049528,41875094,60528917,65027819,67581290,91458209,62178059,68907152,
    40478915,12781045,18270451,15104827],
   [19258174,17824159,18149257,15249781,24829705,19781425,24278905,12489517,17194582,15481279,
    12851479,89285104,17842951,34985701,30417589,17982154,14798512,82509184,24957820,82198504,
    34710859,37015948,89185024,97092451,15297814,34897051,12581497,18257491,24587092,27204589,
    19184527,31870549,17981245,15948127,34015879,51890257,58750192,11895247,14251987,18192547,
    31804975,15872914,11854792,17294851,15471892,18915247,39705841,35401798,24258790,28920574,
    25487209,15429187,28209745,22587904,82045189,24590287,27054928,20897245,15794821,81850942,
    17952418,84201958,59520178,14957281,14819572,14825917,15784129,15827149,12981574,20574928,
    30578419,19785412,37501489,18421957,29208745,52075891,25907248,15182974,57205981,27589204,
    17951824,22789405,12514879,29420875,27425890,30714589,11248975,18195472,31894570,11287549,
    82198045,57520918,60782419,37195408,39048715,17985241,24789052,82084951,38170459,15819247,
    24280975,25094278,19851724,14981752,12984175,89518042,18759421,80189524,85084192,11978254,
    80198254,15289147,19581247,81892450,35871904,29270485,19527814,67412980,18517924,11254798,
    14529871,11529784,11984527,85019824,39701584,22089754,80854291,12715498,59501872,14982517,
    15817492,24572098,19457821,82895401,24089275,37580491,25792408,50752918,15128479,28904257,
    29042587,88951204,15179248,89508421,15981427,14179528,38450719,25942078,19548271,20789245,
    89450182,19718254,38470159,34701985,27892054,67012489,52097851,12749581,39158704,28457290,
    20587942,11598247,22879045,12785491,84902815,14825197,20259478,24075928,82518940,30891574,
    57280591,17542981,12175849,24920875,19574281,11849527,15129847,25049872,19485271,27049258,
    30491875,80894512,17584912,20894725,19281547,29084257,14281579,24589072,20429758,12715849,
    20427895,52895071,22059487,19782145,22859074,34708159,15291874,17918452,24205987,38475109,
    15148297,18754912,19128457,84918520,12941857,38051749,17418529,11245987,11548927,15192784,
    11524879,39870145,24720958,18491527,52957018,39701548,38159740,38041795,30875149,12541879,
    20925874,12754198,19278514,19517482,25724908,22904785,29058247,34970158,90415297,58972051,
    11852749,12784519,37054819,29504278,12798541,19521847,19748251,14928751,68014297,51590728,
    37084915,14975182,15129478,38547019,51507298,17914285,84950821,81052498,20895472,22409578,
    17952481,15814927,17812594,50728951,85421098,39584701,67289014,55217908,88219450,14598127,
    25748920,20742895,20572894,34890571,18127549,35470198,19147852,20458972,27028594,11527948,
    15197824,25042897,17814952,22408957,37054891,29458720,29042758,20287954,14918275,62041879,
    18479512,14175289,11497582,24952087,11952847,17952814,28924705,24970528,25920847,22475908,
    11785429,27490285,17841259,39180754,50792185,11825749,24908572,15297184,25890247,15247918,
    57215098,27284905,30174895,17521498,18729451,81052984,11795482,15278914,18124759,24827590,
    12917854,31570498,22049875,18175492,28702459,20947285,59208751,62987410,24572908,25824097,
    12549817,20297584,15187294,20258947,85120498,22087945,20924578,11528497,28594207,85408912,
    20257894,11542798,11824957,22495708,25794028,29057482,12184975,11542987,15284179,25908274,
    19128574,14952178,30594718,20852974,17528194,27580429,30741958,60719482,11427985,80912845,
    27402859,19587214,34598710,55092718,22758490,11947825,14279581,14789251,18245179,58920175,
    24907528,18157924,27490528,18512794,39840157,51897502,11945287,28270594,39450718,11729854,
    12514987,11295487,17815429,20425789,39874015,27892405,11297548,27208945,15271849,19152847,
    14715982,24729085,29084725,38954170,15218497,12754981,18729154,55890721,89850421,17948215,
    17295148,50195782,27248590,27290485,37485019,18749512,14219758,15279184,20874925,17425981,
    19471852,29420758,18912574,30145789,18952147,15281794,35978014,52157098,27905842,27502894,
    22058749,85498021,19814257,28904275,25784920,20247958,38970451,28790245,18195724,38410975,
    61478920,39508174,68497120,25489072,29728054,12495781,61047829,15784291,38701459,37089154,
    84158092,18712495,55129708,17849125,39715084,22845907,14528917,84205189,20487259,64901872,
    15149872,88945201,24758209,19425178,59210857,24285790,60872194,37549801,52897510,34189750,
    29472085,89180452,20842597,31457098,35981074,38701594,82549081,39105478,67801249,34985071,
    27924085,27290458,20475892,60829471,12178954,94905712,28752409,27405928,17941852,64972018,
    35740819,11485792,29270548,39470581,92175490,15187942,18251497,85042918,15197284,84085291,
    99127504,28097245,34187950,24287509,62109478,52185079,88910254,22074589,27209485,19172845,
    11278549,84098152,88950124,20498275,14527981,18279541,92715904,25920487,88412059,64819027,
    69480271,89085214,27459208,14715298,38941750,57128905,31854079,24879205,95402917,27902458,
    19824571,60879412,11827954,30785194,82859014,14985217,27849025,19214785,27528904,50591827,
    25029478,15217849,20978524,24082597,89012845,62794801,20457298,14279851,11458792,24725908,
    29872054,61087249,69781402,20245798,97592104,27958240,67401298,19754281,15871294,19872145,
    50819527,18219475,61908427,18251794,50192578,59580721,51590872,17582149,51725890,64028791,
    17958124,60971824,89415082,81250984,89852140,89820154,91590427,82490185,82458910,22504798,
    51752980,24709258,81984502,84210589,60821947,94957012,64217908,25478209],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert9 : { r : Row // check r = true } := by
  have lo : side row9 0 = true := by decide +kernel
  have hi : side row9 1 = true := by decide +kernel
  refine ⟨row9, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group9 := [cert9.val]

private theorem group9_ok : group9.all check = true := by
  change (check cert9.val && true) = true
  rw [cert9.property]
  rfl

private def row10 : Row :=
  ⟨8, [0,1,3,4,5,7,8,9],
   [51058497,77403198,78017943,71970438,65819730,93084195,58017549,90958314,70143789,57801945,
    21753498,14015783,69130785,59875140,61578930,70134798,73184079,74071389,50584179,70813479,
    14780153,27134589,95431980,10184537,61759038,24517398,60897531,10847135,70187439,79780143,
    73940871,55490817,24781953,79301487,74091783,63750891,57805941,77148039,54108579,55870194,
    93914058,60315897,70487319,55801794,27154938,51549780,77408139,74039817,69501783,58915740,
    55807914,29845371,59451870,28571934,15384017,98394015,50981745,74017983,50489517,78193740,
    65891307,65893710,11407583,69713085,73974018,67351890,74807139,23498517,71798403,93185904,
    90413598,51754809,71834079,68931057,77084319,91835904,74309871,50178549,55487091,77418903,
    59547180,79387410,73879401,74739081,15384071,63017859,70473891,65703891,71437809,70384719,
    11043857,74803719,79487103,78701349,77194083,70478391,90159438,58740951,99318405,78934071,
    74018397,28791354,73840197,99450381,58490175,99058431,58950417,63089715,67310985,73048971,
    93901845,70941738,67018539,99158304,78074139,70471983,98435190,78740391,93940815,71879043,
    57584901,90415389,77041839,94093581,50487951,78413079,71304987,79871034,79407138,28793451,
    91809453,60783915,18401357,69057138,59054871,23498751,54789051,60793185,90983145,58017495,
    71840739,14107853,67301589,25739148,77340189,99583401,23874951,68915307,90439581,61597308,
    67519038,33074859,71370489,67038591,70417893,94589013,73987140,38943705,58471095,74197380,
    58045197,24719538,90341958,74390718,68715930,68903157,79738014,61035879,69307815,78194703,
    50178954,29354817,71847039,61593078,77481039,73970148,79183407,63807195,57498105,15381407,
    78940173,24935781,74098713,24195387,69107538,57594180,57540198,50879541,73710498,93015849,
    57458091,71480397,55408791,73714098,18715043,77194038,29451378,90135948,73948701,58095741,
    71430897,71783904,25134978,54157809,94318590,73410789,15340817,38304579,67931508,95984130,
    21357849,51985470,79180473,77180943,95890143,69180357,77401938,10418375,11458073,70147893,
    73987401,78019437,55719480,58417950,90954813,14578301,90584319,71973804,71398704,98093541,
    67905138,63579018,79704381,59018457,77183409,17405183,68351709,70418739,68307915,73987041,
    78743019,51597840,25738941,71980374,65731908,61058793,98059431,90319584,78379410,79140387,
    78170943,59578140,90954831,51045987,95814390,79184037,74173980,94359018,78974103,73841097,
    90583491,94318059,71890743,95490381,77041389,77391408,67983015,50871495,73014978,99015843,
    50489175,54017958,70497381,63910758,13781045,93190485,65870931,18510437,77198034,18073451,
    69850137,71704893,79408317,79478013,98041593,25749183,21753984,70743198,79418703,65987130,
    98045931,77109843,15417803,57895410,55491780,59481057,70418973,78349071,98301954,77894013,
    74830179,77391840,55479801,78703914,69517308,77013984,77843910,95198043,13801745,74039718,
    79143780,65190873,67308519,73984107,63758901,74103987,63708915,23987514,74308179,77834901,
    78394710,61857390,99034581,61895073,17541083,57841509,77384019,71479803,25391748,60931758,
    54795081,79837104,79807431,78401397,21593784,68310597,71789043,23149875,27493851,65178903,
    69305178,63097158,71307948,65308197,77083941,71039784,77014839,99480315,38430579,73481709,
    94503189,65197830,78794301,54095817,68901537,91803954,11085437,79847013,51805794,79731840,
    78714039,63059178,95819034,24587913,15087413,10483517,50798451,70349817,71043978,73018749,
    17418035,94138905,70184397,71403798,94930581,77913480,17805413,71384079,74970813,50159874,
    18340157,71370849,78103794,60513879,78407319,71834970,70194378,93501948,74037189,68591730,
    65730189,51987405,77893401,54958107,74380179,28953714,30487593,54751980,21457938,90493815,
    90358491,59180457,78017349,14137580,60913785,68573091,29153784,25347918,25913487,69013875,
    94391580,69035187,60891375,77139840,79708143,91830945,18154307,25179384,67319805,74389710,
    54908157,73140978,79170438,73870419,11540783,18103457,79103847,74083197,71379408,60185793,
    69071835,27985134,70973841,77938401,54179850,78103479,57549108,74897103,79178403,58057941,
    93598140,99351804,67058913,61983507,29318754,98035914,67815093,74701839,94395801,30459783,
    63019758,50974158,10834571,90543918,65031897,51497580,15013784,99153048,77901348,77901834,
    77038941,63190857,95389041,70483791,50418759,65173890,73491087,63518709,29715384,71980743,
    65713098,90931584,17504138,51940875,74798031,70841397,90915834,18041537,93418905,65908731,
    70849173,79830417,79437018,74398170,77019843,99431085,27518493,59750418,78390417,15047813,
    27849315,21758349,54510987,10743851,21375984,57085194,28134759,58175094,69517830,21543897,
    61038957,78401379,59408571,67859301,93159840,65179380,38970345,74870319,61509378,60573189,
    11830475,11578034,60513987,17341850,57851940,68739501,70497183,71493870,59817540,95830149,
    21359748,17140385,17310485,59745180,67051398,79317048,50154789,74078193,29487351,99034185,
    98045913,60538719,74918370,77804139,65930178,98305491,93549810,98309514,61973058,73840791,
    18357014,90481539,14708351,71098437,73194087,17485103,77390814,77439108,34879530,74813907,
    54197580,60951378,15843170,59814075,68150973,18357104,51758049,50578491,74017839,79018347,
    51057489,29187453,57951840,29348571,21348795,21978345,15801473,95813904,69103578,70139487,
    21349875,13501784,63915078,73914870,70371489,23895417,39508743,11034857,11845073,77483019,
    35083497,57984510,38790534,78490317,58741950,11053847,70781943,39487305],
   [14395817,19541837,47591840,19478513,57598301,14317985,23548790,88315940,24873590,25473890,
    29504738,20548973,15839417,23509487,84098153,24905378,29078354,28509374,15389741,27093485,
    24789035,11458397,11945738,18435197,14387951,17914358,29087534,17918453,25490873,14153798,
    19157483,18149753,17839541,19478351,13941587,18143579,14578139,58019753,19185437,19578314,
    19148375,28950734,13459817,29387045,50813795,88153094,11837945,27438950,19458137,81348059,
    49875410,23957048,24903758,11975843,15783491,14537891,18159347,29375084,28957304,19514378,
    23947508,11578943,18743951,23745098,85314098,45817409,24789530,29074538,20754839,29075348,
    15184379,18314579,47901845,20938754,20895437,23790854,17854391,41487059,25708493,24890753,
    18431579,28437509,15983417,41409785,11958437,11783954,24375908,80915834,17138459,13975418,
    49840715,18391547,19813745,20534987,27305894,18751439,24795308,24530897,25348907,24879350,
    13497815,83890145,18457139,17941835,20497538,20537984,15798134,25378904,11497385,25704938,
    25378094,23497508,20573498,11834795,85391480,20587934,24853079,49074815,24780593,11384795,
    19483517,14981753,29530478,23497850,15413978,15738419,97349015,24950387,24957380,28573490,
    18541793,25487093,19843751,44758910,29053748,11874359,19584371,57380519,14187593,23894570,
    48794105,27085394,28745309,11945783,27490583,89105348,14183597,19817453,11398547,23058947,
    11549873,28537490,20795384,24895370,15439781,20349785,23589047,19473581,11954783,15794831,
    18734915,14791583,24953078,50813597,29047853,17859143,14139758,24908357,84983510,14985137,
    15941378,13981457,14783915,20735489,63194087,49870541,28534790,11594837,13859417,15897413,
    14598173,28395074,83580491,28937504,28473059,14591387,28947350,85104839,20759348,27034958,
    20348579,90519473,49057481,45984710,25083947,25094738,49084571,17948135,20395478,40471589,
    27893504,23985074,29035478,25439708,48570914,48170459,11759483,29758034,17139845,44108579,
    27398540,99573041,27935804,14135789,20789354,84109358,17914583,14513879,17849153,48415709,
    45471098,27534908,24970583,23975084,25783904,41754890,40845719,85138094,18514379,11845397,
    24357908,28750493,88430951,27508934,63748901,25489037,25847930,29047538,20874395,50513789,
    19875413,20934857,49485170,19341785,20953874,24983750,23789450,47149580,28730594,27354098,
    13817954,83549810,14915837,29350487,29480735,18439157,18473915,27398504,85483109,23890754,
    18915734,13498751,23908574,20753894,28570349,29875034,27985304,29054873,27893054,13451798,
    48741509,13781594,17945381,13785941,47081459,17951483,28790435,85194830,47815940,11984375,
    19375841,23750489,97190435,14573981,23507498,48957140,80983451,29754380,15947138,13984751,
    48451709,20945738,28794053,80398514,29385704,19143785,11438957,53597801,24935087,24978305,
    28705934,14837591,28590347,49074158,80851394,59173805,18341957,24973508,28549370,20357894,
    25043879,29048735,25748903,28350974,28539047,18179543,19815437,15891437,25097834,68301947,
    28593074,81480935,24785390,19431857,24750938,18174593,25304789,25034897,23059784,14751398,
    18547391,47489150,17394158,48915407,19841375,85849301,20975348,14937581,29475830,13978154,
    19781543,19518437,47594108,13914587,24853907,15341798,17593418,24938507,19781534,25780934,
    15834197,41048795,24905387,11743589,27509384,68170394,15794183,27354089,20974538,11839457,
    29830574,25378490,29305748,19845173,29530784,24790358,67849130,28507349,18459317,89531804,
    13795481,28943705,23857904,18394157,24705893,48945170,25374809,20357489,23078945,15874193,
    27905348,17394815,24903875,11375894,47158940,49571408,20354987,25039478,83104895,48410759,
    29735048,20493857,20734958,11395784,11457839,17158394,27305489,17549183,13794815,11839745,
    44710598,48574190,25809374,45798410,27854903,20894735,17341895,20394587,25873904,27539804,
    19413857,44109875,28495073,23047895,25048793,61387409,23578904,84809153,13847915,23859704,
    29358740,68794031,28049537,11437598,93459701,41095748,49857104,28745093,60479138,11457983,
    23490578,23749508,13895417,27084935,19813574,90741359,17198453,27849035,48095174,58903517,
    29785340,50137895,23049758,13945871,23849750,18319457,47409815,15783419,19145387,13841795,
    80913458,25439807,67309148,28794350,14198537,83508194,20489573,11495783,60137948,13781945,
    19457183,28054973,60834971,27938054,11853497,88094531,18541739,11785349,18479531,19834571,
    25079483,69783140,49107845,23504897,89541083,19138745,28740539,27345098,81590438,15834917,
    13975841,58135079,47014895,11794853,27398450,29053874,89138504,48791054,15831794,67094183,
    41589074,60384917,59501387,20758943,13951847,18537491,27485903,27384905,19517843,40587149,
    81394508,24579038,81530498,27380549,13589417,29034857,23457908,14358791,67890341,50739185,
    47918504,19153784,14571983,50975381,19718453,40547981,63914708,15138974,19853741,27053948,
    25873940,83549180,20973548,28754093,89348105,23950748,11347958,18315497,15319487,11347985,
    17345981,48094715,85104389,61903874,49145078,24398057,44591708,18954173,29380574,19187345,
    19718354,44817059,11584397,45097184,18395741,41579048,60174389,15194387,48715940,27590834,
    11547389,17453819,53805179,88043915,95143709,91793405,58013579,59307158],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert10 : { r : Row // check r = true } := by
  have lo : side row10 0 = true := by decide +kernel
  have hi : side row10 1 = true := by decide +kernel
  refine ⟨row10, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group10 := [cert10.val]

private theorem group10_ok : group10.all check = true := by
  change (check cert10.val && true) = true
  rw [cert10.property]
  rfl

private def row11 : Row :=
  ⟨8, [0,2,3,4,5,7,8,9],
   [67829035,65932780,63809257,62985730,24587923,72087943,69580372,62753809,69783250,74098372,
    60753982,70398724,72984073,14372850,74203978,63807592,67829350,78940372,79340728,77893204,
    74923708,65309827,92349085,63057928,77492038,60573829,74039782,74789230,70384792,69830572,
    74870923,15283470,67530289,15302784,63082759,62309758,70928437,65983027,69783205,67359802,
    93829504,68790532,78904237,72039478,93254809,62758093,68093752,73872490,27459283,70274893,
    79840732,74378290,43809574,73907284,65280739,74072893,68072953,62830795,70378942,79038472,
    77209348,67908325,95839420,67382509,69583027,98543290,78734209,93805924,62785309,72738940,
    54270985,69235078,79072483,60732859,78940723,62857309,22579348,95893240,78942370,60327985,
    67523980,68079532,72038794,58490725,79847203,73729408,65380729,78792403,67932850,63205987,
    72874390,68572309,69825307,73927840,29732458,62385907,90295834,92358409,18043527,60579382,
    67385029,78740932,70872394,77209384,68279530,60783295,74078239,65293807,23745289,70748293,
    60538792,78902437,12348570,72493780,62837950,65908732,72974083,68302579,68523079,79028743,
    79437208,93809245,79270843,63570982,72903487,65783902,79073824,68307952,77234089,27243895,
    68097532,68392057,78390274,47594380,22358974,17823450,73920487,77420983,65790382,77240398,
    77894023,79720438,69325087,77304298,69057832,73920748,77408932,73894072,72947038,65978023,
    65837902,55489720,95824093,70892743,63278059,74093728,99208435,69802537,95089342,78732490,
    98035924,78237094,62538097,79420873,14702835,67820953,94092358,70972348,69358207,73402978,
    62587930,70734928,60528739,50987254,63925807,99842035,63752908,18253407,69258307,60392587,
    72489307,18473052,29475238,24782953,62953078,72037948,94295308,78204793,95942830,78724390,
    60823957,27429853,13802745,79203748,79047823,79074238,72987403,73902748,70482937,18735402,
    79407832,18357402,17854230,72704398,79207483,54587209,69380527,77408923,70723894,62379580,
    94925830,22389547,69753082,15834702,99085324,10347852,63097285,73409278,73427890,74297083,
    67958320,99358024,68259370,74720839,79348702,17403528,79740283,67302598,14380572,60795283,
    93459082,79742038,78792034,78097243,17583240,14758302,70724398,62539780,17483520,18037542,
    68079352,73290748,77042938,78943702,73407289,60238597,68095273,70278439,98420953,78794023,
    65279380,73789402,77843902,93805429,65928370,74837290,74270938,63079258,72407938,73894720,
    63520987,70428379,94582309,69502837,60823597,77394208,99582340,69583702,95938240,65237809,
    94830925,74372890,99345820,94058293,77429038,77849023,13207854,70942738,63052897,98359402,
    62809537,78943270,62057983,70749328,68237950,67958203,73740892,99358240,10483572,72408793,
    74239078,70978432,15340782,74930287,77329840,63875902,79074382,95349208,69503872,99208354,
    50985742,70249738,94092835,15830742,73092478,65280937,70849723,70247983,77280493,63907582,
    92590384,77294380,17803245,70724938,72047938,17345280,73792048,77049238,70284397,60395782,
    62957830,73847920,63082975,74789023,77902438,63297580,67980325,67523809,69278530,72390784,
    67259830,92043598,72490837,99582430,10537842,74397802,92093485,62098537,69705382,78923740,
    67983502,79037428,65073298,72408739,79372840,98540329,69873052,72473980,94823095,99435280,
    79827043,69205837,60839257,78923074,65832907,94293580,70789423,68729305,73428709,93405829,
    60739852,13580472,65807923,94392085,17345082,70294738,60732895,60579328,52897045,78709342,
    74027983,68375209,94593820,10358742,70438972,70897243,60573298,72738490,77384902,77920384,
    99438205,60879532,98234095,74930872,78702943,24237598,98204539,72038947,74938720,25492378,
    69752380,60782935,72394078,18724035,98495320,93458209,77042398,99234580,60538279,98352094,
    18423075,93829540,62350978,79423870,72430978,62307985,98032945,67825390,60798325,77842093,
    74703892,98320459,68273095,78932407,70423978,77243890,74283790,72389407,93584092,73478920,
    60782359,62938057,67295803,70923478,72794038,28425793,62937805,68507932,78073429,65327908,
    17820543,72439870,12087435,67280359,93280459,74892073,59572084,78329470,62793580,63285097,
    79437028,99523804,27489235,22438957,62978305,78437209,79327408,99845320,78397420,74028793,
    79274038,70942873,65082379,79083274,23248975,79078243,62509873,60783592,99423085,59802574,
    68027593,98430295,94930582,60283795,12048357,78279043,78920743,63029785,60892357,70972834,
    58042957,72873049,92485930,79473820,58270549,67352980,58297054,55972480,73892047,12807354,
    90483592,99045382,79204387,62780539,28724953,74089273,25984723,67328905,60523789,94298305,
    17804253,70793284,93204985,48390475,14530827,93502948,99853204,63057982,78379042,99453802,
    99243580,92390845,98403295,72748390,98953240,94893520,63827950,77839204,77908243,29275483,
    70947382,60527938,74793820,63078925,65708329,70238497,69283507,95294083,92435809,74389720,
    77230948,50427859,79432807,54958702,68093257,69032857,93209845,72340789,15430782,12307845,
    65209873,65937280,99084352,95942308,65382790,94923580,27254938,27283954,68907235,14053872,
    79342087,15387402,99248053,72387904,94390825,72970483,74708293,62735089,52097458,67932058,
    95043829,17438502,50279485,14738025,63098257,78932740,62873509,67982035,60937582,90594382,
    68793205,90893245,22973845,72874093,49843075,60953728,79834270,62579083,90842395,92340859,
    95349820,22495738,59870524,12078534],
   [30793845,39457803,14597832,12853794,19834527,48249705,42790845,37548309,35047389,17493285,
    34739850,13782945,34850793,30497583,30897534,44579208,80235498,12783459,44970825,15789324,
    13279845,34798350,69320784,13245978,18435927,17935842,62347908,34573809,33970548,42408579,
    17329584,82053894,30354987,47240985,62830947,15932847,12957483,88950324,62793084,17952843,
    15823479,19843275,35307489,14379582,12943785,47409825,33590874,13582794,48290457,18279345,
    12479835,38549037,35049378,60739482,63978042,13827945,17834259,19725384,35704893,12785934,
    35084739,39503874,44280795,47849250,38073549,19784325,12597348,14835279,37980345,18254937,
    49524780,33805749,39537840,30453798,13498257,33740895,42574890,82348059,15832947,14928357,
    12984735,38957034,34905378,37805394,13529478,38974530,17435829,17358294,63278049,17358942,
    13458792,12793548,15278493,85329840,82394508,34980357,37839504,49472580,17342598,38903754,
    19827435,30485379,12984357,34708539,14298537,15324987,34980537,34983750,15348279,12758349,
    37305498,17894532,84853029,38397504,19437582,34987035,15234978,68049327,15743982,14752983,
    14583297,30845739,13452978,34937508,13548279,34075398,13294857,14839572,17432985,48704295,
    37503498,39347805,34795038,12973485,42459870,47042895,48027594,15943287,39730548,35398704,
    42490578,83802459,12874359,14357829,55972083,30537984,38573049,34703859,52085739,64738092,
    37598304,18345297,18473529,12584379,19345782,15497328,35037984,13489275,18954732,13872954,
    30983574,35498703,34530879,44097582,19725834,38035794,15327849,67482930,34908753,30953748,
    88495203,13258794,18329547,17982534,13584927,47402598,12594783,38945730,33504897,39485037,
    15928437,37083954,88235940,39875340,19347825,19548372,82098354,33074589,82938504,12345879,
    39708543,18257934,19325874,30978543,13795482,13259847,44098725,13549287,13249578,44097285,
    49407528,39783054,30739854,33798540,38374950,33489507,15482937,67490328,64830972,15297834,
    83094528,30359784,45897204,30854973,14583729,39345078,83948520,18297453,80483295,64970382,
    17953482,13829457,13245987,18493257,38037945,40972485,34078395,12893574,13584792,68092734,
    38703549,33504987,19853472,18234597,13248597,35439807,15897432,18243759,30785349,35870439,
    12843975,49745082,49457082,30378594,19437825,49805724,33984705,18324957,14938275,37054839,
    18297345,18347259,38470359,44589720,30387549,30849537,15278934,13278549,35790348,15829743,
    13297485,89823450,35947380,47524908,44705982,12347859,49405827,30349578,38503479,30539784,
    47245890,18359247,17394825,13472589,18495327,38937450,13798524,34759803,12845379,90754923,
    14372859,15924837,18592347,47205984,18597432,14837295,30398475,19574832,13928754,85238049,
    19847253,19285734,93920574,49084752,17283945,82043598,35890374,19832745,37985034,38530497,
    19435287,63980247,18579432,15832974,38074953,39057384,18352794,35078349,30349857,12795843,
    33748950,33847059,33495078,60823749,37035498,19345287,39730485,38037549,14579382,13284597,
    35304798,18324579,90579423,40875924,12394857,47829045,15829347,49470825,44027859,18439752,
    17943528,14382579,34873950,19258374,13825497,48720945,39783504,13859742,15274938,40957428,
    42587409,35097834,60893247,15493827,12345798,48742095,37049835,14297583,34950738,34793580,
    35873094,12457839,15973248,15934782,62304978,90794235,37935084,13245879,34859703,12537984,
    64078293,15983427,39735084,13285749,35370489,62839047,13457289,62380794,14529783,15873492,
    39853704,35703498,30837954,14835927,99543720,37304589,80498235,37480359,39458307,13729485,
    15398742,17384295,38754930,18342597,18934572,12783495,34875309,13478592,15978324,33748905,
    17945328,37059843,30573849,15432897,64972830,30497385,19584732,13587294,19582374,33705948,
    12593487,30435789,30498573,17459832,38709453,34738950,14328597,33875409,15749328,60824937,
    50859723,39837045,39487035,18347925,80234589,49078254,13257984,37534098,15289473,38934570,
    14278359,18724539,19874532,12598437,17598342,37459308,14932587,12537849,44857290,18372954,
    39350487,38957304,17429358,33450798,34830597,39804375,38503794,14589273,19482753,59572308,
    34370895,33549708,49780254,64809732,37350948,49427058,14732958,30458379,17285394,30985743,
    33859074,19732845,19785432,34958307,39830574,37385049,39578043,83529480,33897054,49740258,
    83520894,97209534,39547380,18973254,12589734,19235847,30534897,13475982,37035894,95973024,
    33497580,18324795,15783249,38407359,13247859,62049837,15982374,48205749,39470385,35804739,
    64973802,30493578,12837459,64293780,37903485,62809437,45782940,15832749,12378594,80529384,
    44982570,80385249,69487302,30379458,95074932,19847325,35347809,85328904,49450872,44708592,
    38053479,17325498,89053482,49570284,49804725,15927348,37590438,40597284,12374958,12935487,
    17958432,14592837,14972583,18593274,17532984,42098475,60874932,35804397,48709254,40745892,
    42759840,84985032,18427935,33458970,17893245,49205874,12378459,63098742,38049537,33857490,
    19824357,49278045,18254379,60932748,35084973,15347982,17258943,93547092,45804972,19283574,
    35849703,30534987,39087354,14273598,35347098,39073548,84239805,44870925,49275480,97309452,
    17328495,18329745,69738240,49524708,42408795,60397824,12987345,18453297,97392045,83582049,
    39358470,17328459,17482593,38735490,40849725,67489302,12859347,33750849,15793824,99524370,
    38705934,19453728,44057298,37345098,39875304,14758329,42074598,49402785,47049582,63074928,
    17328954,19345827,63749082,38435970,12974538,47250984,47048259,30347589,59305278,60479328,
    15382974,35470938,12534987,64803972,15982437,45270894,17824359,89305842,30973458,19542873,
    94309725,45947820,52805739],
   [(3888889, 6571984320, 5761984320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert11 : { r : Row // check r = true } := by
  have lo : side row11 0 = true := by decide +kernel
  have hi : side row11 1 = true := by decide +kernel
  refine ⟨row11, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group11 := [cert11.val]

private theorem group11_ok : group11.all check = true := by
  change (check cert11.val && true) = true
  rw [cert11.property]
  rfl

private def row12 : Row :=
  ⟨8, [0,1,2,3,6,7,8,9],
   [57160982,59286710,52871960,41309768,80378219,57128069,59816027,56801279,50216789,41307698,
    56810972,59710862,40678913,56970281,56290187,52987106,37980632,21983726,39263087,57680129,
    80381297,88017239,57621098,82801973,41869703,58106792,23712986,22813967,59821067,56291078,
    57128960,30932687,51069872,57098162,88371290,59108627,92398016,50692871,32306897,57986102,
    43096718,51079268,51027986,56710289,52710968,82790138,36387920,18201736,33297680,82371908,
    57210869,26837912,10128673,80732819,88913027,38962307,51876092,50186297,51987602,47106938,
    28139726,57628109,56012798,29718326,89801372,89318702,30396872,33902687,82870139,81329708,
    37829063,38907326,51076829,49376018,59176208,83108729,80738192,49087136,80283971,92639801,
    58791620,98021639,58902761,82981037,83078192,89837102,87392810,29123876,83028719,48930617,
    59278610,56028179,83710829,48960731,81903782,46319078,56108792,39063278,58701296,52861097,
    96980123,81297083,50796812,80287193,33087962,83827901,50216897,83709281,32907683,56829701,
    52061978,58972106,82830971,87903812,59018267,51807269,82371980,57029816,32069387,51620789,
    51768029,83280179,58127690,89273108,98012369,88293107,26937281,81072398,87328019,50698127,
    51206879,52796801,43891607,22813976,58102679,87290183,38203697,87913280,81730298,81238709,
    30879236,58607129,88701329,41796308,39260378,29712836,22398617,58712096,16871203,88019723,
    89173820,88139027,89271038,22738691,88137902,52601798,38976230,33290876,56910728,39087632,
    38927360,52017689,81032798,13182670,89102783,51806729,56098712,88072319,30237896,87231908,
    81039287,50628719,83187029,28692713,89078312,17120683,81803792,82890731,51068729,56120897,
    21376982,88130297,43789601,39208637,89081273,80927813,32086937,32690378,82379108,87091832,
    57610829,89807123,80217983,83018972,89032781,33280967,88971023,52897610,27138269,13268071,
    59801762,83792801,59761028,58261079,50218679,30287963,50782916,28263917,23968712,99608123,
    32396078,99823106,23182796,51802976,80132987,51670892,52810697,80197328,89178023,96921380,
    87309182,50217698,80892371,29782316,91390862,39276380,18670312,58671920,81893702,57681290,
    82971083,89702831,58197062,51276089,87289130,22389716,37369208,33769082,82718903,30268793,
    39038762,87029813,37968203,27813296,50629817,87128093,80781932,99620381,80738291,81703892,
    83107928,38690237,58096217,52806179,52978016,89183702,23981672,36789230,57108629,87908231,
    81897032,89280713,80823791,82781903,99860321,56297810,82309781,37623908,57698210,56071829,
    58790612,82873901,51269870,80189327,50261798,80139872,81082973,33067298,52980716,58029167,
    91368902,88719302,27238196,91968230,87081392,36378902,50786129,30296387,83102798,81092837,
    17016823,82973810,82973081,83270189,28172396,30238967,83971208,57129086,57108296,83780192,
    83820179,47061938,83129870,81982307,93960812,83109287,58721069,87198320,50167289,57692018,
    49306781,81807932,39860273,36890327,89182037,87931082,50176982,88137290,18127630,89807312,
    57291086,36079238,21867392,16837021,36903728,88210793,80279381,82091783,83018297,80971382,
    93921068,18712063,51062879,50681279,27921386,52706918,29273816,21937826,29687321,81829730,
    58602917,52761089,89301827,89038127,58710692,39703268,88913072,89280173,23671298,28321976,
    80129873,21823769,56297081,38769023,87301829,87893012,37362890,81287930,51069782,59872610,
    82910387,51986072,82791380,59817062,30376829,43791068,81073982,88230719,23978621,59671082,
    87189302,83182970,80812793,81870932,48796310,83198702,23218976,88729013,51762809,50298176,
    50182679,18170632,28721693,17618023,17806123,89138072,33629087,81907823,26729138,39672803,
    18670123,51270698,81207389,87829031,57168920,81927803,23879126,50918726,83728109,81897320,
    48901376,83170829,18671230,26931278,37983260,33790268,36290783,58102697,56298017,83701298,
    22817639,22719386,88192073,18710623,50672819,17236180,88031972,50197862,88370219,83179028,
    83928017,87039281,30879623,37906238,27291836,87318092,50721689,87390128,56107829,93901628,
    59718602,37902368,91293860,88123709,81927038,80398172,58297160,51980276,39763802,81293078,
    50687912,50968217,39832076,92836190,58269107,99201368,80728913,40613798,52681970,58926107,
    56012987,89312780,56129780,88291703,50127698,28763921,27263918,18027136,52179860,16370812,
    37089623,22873619,43601978,36892370,82938701,83782910,50719628,80728391,90382961,18613702,
    59862107,87802931,56978102,27862913,27961823,52967108,52108769,90962381,80237918,38092637,
    18210673,51028976,50826971,26172839,18312076,30832976,89870132,80289173,27398261,90196283,
    59781026,51687209,58912670,33720986,98302196,90831296,87028193,52860719,52701986,17063182,
    82309718,83927108,50871269,80123987,83198207,52079618,52670189,11237086,49613078,52971068,
    29362871,51072986,58267910,16273081,43689017,93902168,80783129,56279810,96201839,29836721,
    82971830,58206971,27821396,11387026,13806712,93209618,89781302,18267031,93916028,88127903,
    17210836,89318207,98629031,22187396,82107389,26187239,38369702,81397802,32867093,21927368,
    88732910,96231890,18160273,90983612,33620897,40398671,36390728,12810376,88103972,57612980,
    23781962,50176892,82981307,13716280,83172089,47096831,87029318,22687319,80917238,56809712,
    91069283,40937618,80123879,90138629,47809361,29718263,50289761,82703189,23892617,39860237,
    33078629,17210386,99821036,39683027,23861729,27863192,22938716,96082391,33862970,87139802,
    26392871,90219836,56792810,32908637,22971863,37029863,16378201,38926730,39607823,82103978,
    96208139,82701893,88013927,50179286,21293678,21628973,10318672,50617289,33829760,40637891,
    52708169,89218703,21286937,27296831,29638172,21639287,29386271,23976128,88097132,12038176,
    88290731,37298036,51629078,49703681,30628739,37296038,30968372,23972816,12387061,37028396,
    12387016,21673928],
   [19172863,48967012,20732869,33791860,31068397,33190786,16937218,20932876,36380179,17231689,
    33769180,28736029,27028396,33790681,30981376,27820936,28693027,30689317,31730986,42819760,
    28093672,78217093,37913086,19782163,11897236,39638017,40291768,22306987,39631807,38193076,
    26983702,28270396,23698702,29783206,30138697,47296018,33891607,49610728,22967083,39078631,
    29237680,37381960,31639078,30367918,29862307,27698023,27028639,39613087,77190328,16729813,
    20963782,40278961,31379068,30896137,23862079,39310768,40167892,86108329,26780239,23609872,
    48601972,29726803,18163297,47928601,31986307,49672018,46728901,27268309,27698230,38703961,
    46701298,41029768,33901867,36901783,30897361,30386917,40761928,47018962,33907618,22739806,
    37986301,42970618,11876239,18172369,23682709,27068923,23089276,38379106,20869237,39106873,
    33179608,13829176,49806271,38970136,11862739,40798261,39186037,33678091,36187930,40762981,
    80328169,20739682,20962387,36391078,70291873,38367901,41260798,30819637,47016928,28037926,
    23782096,39176083,11632789,47692801,39086371,78073219,27023986,22680793,40198762,28206739,
    26329078,22083697,40167289,26829730,47180926,92963701,23682970,26937820,39036178,20938276,
    27680392,46910278,17186392,26873092,71798032,26783920,33168097,72093187,23809726,41976208,
    38139067,26978023,27092836,20237869,37901386,18367129,27230869,20987236,27869302,18721936,
    18691732,29738026,23806297,13729618,19372618,30967813,38013976,80132986,23867920,38613907,
    19672183,23806792,28029376,28769032,20398267,46879021,11987632,17369812,26289307,22803679,
    11736298,17681239,23279068,33617980,37869103,20279683,38716039,39603178,36190837,28379206,
    33869107,20329786,36791308,17691283,29827063,36379018,29203786,42610879,77023198,36018793,
    28706392,29672380,27328096,26978320,42189076,26397208,23920876,12867139,70893271,31960837,
    72908731,48027691,29807326,48607129,23802769,40712896,18916732,39730861,13962871,12639718,
    18976312,73782019,31738960,28293760,22870936,33961087,77193820,72897130,20862397,31673809,
    47620198,19187362,20836927,30193867,26908273,36178039,33786109,29703628,49621078,27830269,
    33978601,18263719,37086913,46712908,89860132,22938760,31308976,12918736,33187906,72807931,
    47602891,17812396,17213698,39071368,13768921,33089176,36731809,27269803,46871920,38901367,
    11372896,27368092,20923678,73089721,29708632,30136978,31398067,20968327,27803926,29736280,
    23620987,49276081,28769230,22038697,79870312,22980736,36910783,30893617,37163098,80639281,
    36739081,19738612,71930287,20679823,28723609,30631987,42087961,39163807,16327189,16729138,
    70297831,37908613,29027638,27902368,41908762,22367098,28372096,17268391,20637928,13987126,
    40127689,26023789,39081763,31760389,18729631,27082693,22376809,49871260,36081937,47921860,
    37609183,49682107,17163829,31806793,28360279,11672938,26830792,12176389,36083197,30693781,
    31360978,36908317,22089736,22067983,36378901,22837069,28370629,11296873,41289607,12976318,
    30687913,27360982,27239086,38607931,47906128,28236790,16819372,12973861,39703186,31863790,
    78072931,22689370,16371298,12961873,78912370,38906317,36108397,20823976,20392687,22783609,
    39103867,28620397,38973601,26097832,48761029,30716398,36037891,37916038,36378190,38630179,
    36309187,48210796,29823706,11397628,23278069,29308762,49178602,42869107,26803279,18173629,
    30168793,28369720,28067239,11236897,23987206,29820673,28302967,42017896,33198670,19781263,
    39310687,22968703,33618790,13917268,72879013,48697102,39063781,23782906,11389726,13197628,
    36807391,38791630,18713269,28076932,39308167,20986273,37639801,31098673,40628719,37891306,
    22376980,47120689,28032697,27692038,46921087,41907628,20728936,39073618,26789023,36319807,
    18963712,20983627,11238769,22930678,20873296,39068317,26702938,27926803,41682970,13197268,
    37839601,20283967,29280376,31370689,31638907,11386729,19361872,29237608,37961380,23798026,
    23928607,19287136,23980726,71879230,40189627,31360897,39603781,37801963,48920716,77039821,
    80638912,23796820,29862073,11769238,22369708,28097263,29207863,18396217,23208697,23708962,
    71897302,12987361,23720869,20236798,30183976,48960217,28203769,36019387,23267908,22809763,
    22906873,39637810,41206879,29273806,22678903,16713928,27896320,22390867,11376982,37803691,
    30819763,27036829,27208396,42689701,77932180,36301879,17938621,40179862,16238791,28706329,
    36930178,90627193,41720986,23629780,16923817,26087239,72197380,73871902,48290671,42170698,
    26270389,22069873,81602389,73970182,89286301,37306198,83096218,40618729,41280697,72701389,
    72713089,42890176,46297801,93129760,17632918,79281037,70832971,33608179,18217369,99710263,
    18962173,27269380,36138790,89312860,16279831,30378916,23068729,39601378,19718632,49760128,
    79302817,20768239,28673902,70139278,27236908,41870629,16317298,29806732,20237986,37693180,
    17132698,31738096,17316289,80361829,42709618,22098736,19187326,40126879,31673098,89136028,
    18792361,38069137,27302896,20267893,80283169,73207198,77392081,17321698,70387291,18972136,
    26983072,49107286,79803217,30961783,33186097,11386279,18297631,31689307,27962083,40821769,
    20379826,30867931,11683279,31907863,39187036,26802937,29273680,39186307,90619372,16293718,
    73708219,47690128,72891037,33789016,12376198,71972380],
   [(7778788, 9678542310, 7869542310), (7877788, 9678254310, 7869254310), (7878778, 9678351420, 7869351420)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert12 : { r : Row // check r = true } := by
  have lo : side row12 0 = true := by decide +kernel
  have hi : side row12 1 = true := by decide +kernel
  refine ⟨row12, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group12 := [cert12.val]

private theorem group12_ok : group12.all check = true := by
  change (check cert12.val && true) = true
  rw [cert12.property]
  rfl

private def row13 : Row :=
  ⟨8, [0,1,2,4,6,7,8,9],
   [60126879,60697218,69286701,66908217,67168920,84081972,61206879,44067189,34709826,60267819,
    68960271,46978014,60186972,98102946,47984601,34267098,66207198,62807169,32890674,46480179,
    66782109,91286049,67196208,68201967,66720198,92481096,66728019,89207814,68760219,68672109,
    12467018,88241907,68276019,69812067,66218970,61982067,69802761,69201678,61602789,36902748,
    87240918,68217609,99810462,96948102,68021976,22147689,67291860,60276981,61872960,68726019,
    66078219,36974028,32048697,66297018,87021984,37068924,62071698,61798026,61927086,66987201,
    67962180,62180796,38694720,90241968,90164298,46814097,89187240,66017982,30892746,29824617,
    18672014,84078921,88049217,62719806,68967021,82401798,81840297,84219780,92849016,94918026,
    34062978,60218967,69870261,69680217,94296180,68162079,87840219,82491870,41980647,98169042,
    22794861,66170289,39072864,89702184,60761289,68120697,99860124,84072198,21846729,68172096,
    96180924,46198047,18014726,82178094,40618479,88471902,37948206,87402198,84879201,17021684,
    88209714,69726081,32468970,46947180,91906824,90419286,96149028,99180246,60196827,34780926,
    39207684,69012786,40619874,94280961,81984702,94829601,49180476,88904217,60721689,94982160,
    17028164,39687204,62106987,61967208,69820176,38704692,89820471,61806279,67860921,46840719,
    68762091,84179280,67920618,61026798,32407698,61062987,66021897,40861479,89807142,69718206,
    10128674,60287196,91048296,87940821,60786921,67218096,62670198,28479261,44618709,94890126,
    39046872,67019268,68270169,88097142,66982017,66879210,17102486,60219768,62078916,89842071,
    61702869,99264801,88417902,67802691,80789241,38697042,62907861,62081679,22964187,68627019,
    96098124,88092417,16728104,92901846,89427081,40978164,39704268,44097681,38709426,87489210,
    60872619,90982416,18601724,88219740,38472906,81794082,17068241,91492680,67892061,82194087,
    84198207,34729680,29647812,88741920,12810674,26147829,96429018,69620817,88420971,41649807,
    39074862,68120976,37024968,90916842,62680971,69027816,99184602,84209187,87248019,44978016,
    88194027,48410769,99148062,88297401,62018967,41478690,67861209,90246189,34879026,98192640,
    60678192,17216084,21624789,96192804,60861972,36704982,14068721,96294081,60198726,66871920,
    62716089,62789601,98912064,81720489,39682407,41748069,81874092,62760189,60692178,34679208,
    82874019,46804791,94082691,62091687,89740281,62091876,68697201,88217049,32694807,91249086,
    61207986,66801927,30987426,87918204,89842710,49810647,60671982,11270486,28924167,92819640,
    40687149,67069281,90624891,69678012,67026189,96248091,48140796,91489260,89217408,82408791,
    90296841,88174920,89704821,38760294,69027168,14726801,30892674,66290781,84170298,87428091,
    39274806,36809274,89874120,61879602,99806214,67821906,82409817,62069718,60761829,62086791,
    27298641,68602917,60129678,66028791,66721980,16821407,81920874,84980721,67280619,61978602,
    30742968,49186047,68920761,46780419,30248769,89201748,30429786,62780196,69780162,84817029,
    60261897,94018296,61827690,68069721,41780964,92904681,62169870,61689720,68926017,98649021,
    60281796,38690247,91890642,82980147,48914076,12146870,94690281,68190267,37268940,61908627,
    67026981,60728196,60286179,27918624,41804769,68602719,24819267,98041269,88971204,34968072,
    66810792,60187962,39062478,36940827,92846091,39042768,28167942,37689042,94680912,99126804,
    27821496,62671809,87184209,82087419,67608219,61982670,96012849,16702481,17801462,61679820,
    89240817,87401982,94108629,61628097,61862079,87804192,81789204,89714028,69708621,89847201,
    69217068,61079268,87908421,99481026,32049876,99016284,61207968,37694208,62169087,98014926,
    69620178,61962807,12681740,67620189,87280491,68027961,69816207,69876012,92814069,94682109,
    68276901,38946702,94018962,22617849,60976218,92698014,12140768,39407268,89421708,62180769,
    10482167,60198762,39827460,96921084,60698271,62819760,84192087,34706298,62978061,87104289,
    69821607,67198206,26981472,66792801,67906281,87409821,24276891,61892706,96281904,46901784,
    89207418,16872104,38269074,68712069,61896207,32490876,60168279,92610849,48601479,62798061,
    34278960,66128709,61790682,81780942,82187904,87984120,34792068,27921864,21684297,89187024,
    68027691,98496012,69602187,30874296,80972841,87084192,36970248,48740169,28214697,87420819,
    94928601,17641082,66278901,84197802,98946102,61798620,68620197,80798142,92106498,80798214,
    90946812,60217986,67801926,90816294,84207891,16174802,34760892,84720819,84120789,26128974,
    92681490,22796184,66897102,84021879,17681240,62701698,67980261,60197862,60768192,66082197,
    96148902,30697428,60869721,67160892,62106978,80879124,84270918,90281946,12807146,27894612,
    66280179,66819027,61609872,32064897,32879406,37086492,89401782,84201897,82981407,87180924,
    12846017,49468017,61280679,99106482,80928714,16870214,30628749,32046879,30274968,61908276,
    22781469,17406128,98962410,88419270,68729601,98640192,81078429,84978120,61268907,89718240,
    92901648,29216847,12710648,47816049,17416820,61609728,60287961,82497081,66182079,30487296,
    37842690,22864719,90482619,88970421,99041682,98460129,66701892,21829674,94019628,84092871,
    68206791,37409286,39274860,27216894,38742096,22679148,66012978,62708196,46179048,88041279,
    98026194,69208761,68921760,84978201,90642198,66178902,68192076,39726480,92869104,60862791,
    38926740,99810264,17801264,80782491,12704186,61780926,24987216,37862049,28197624,98106492,
    17162840,47981604,89802147,26749812,82410978,80179284,90492681,82980741,40981467,82041798,
    98641092,81948702,38274609,61782906,68169207,30698247],
   [11689724,18249716,14928167,29824607,24627098,22968407,26284790,39170684,38091746,14729618,
    39401678,31746980,19487216,37164890,30891674,34790681,97091462,86082419,91462907,12176489,
    22976804,36970418,34170896,37046819,22489067,30894716,31706948,12761984,82608941,36189470,
    89408126,14712869,59671082,31704896,37490618,31974068,37619408,30897146,34078961,39687410,
    81482069,84102698,24726089,16849721,34671890,27809426,18671924,39874061,29068427,39406817,
    16497218,37189064,26842907,36810947,18742196,31468970,12169748,37408196,58291760,14927186,
    29204678,16847291,14861972,22609874,16721948,22798640,34017698,31068947,78047192,29748062,
    20862749,29684270,57910268,38167094,16972481,16184972,27482609,17284916,39410768,29604827,
    82408169,31790468,37849016,71247809,37096418,30176948,12497186,20978264,17286491,39074816,
    11892647,11726849,29076824,36487091,24087962,39704861,14126897,19182476,11467298,26029487,
    28624790,38694701,56720891,26402978,38016974,38690714,18417296,34918670,34196780,20967842,
    79871042,14682971,30691748,38790461,20897642,34781690,22496807,38769104,14682719,31970486,
    39106874,30978146,29820647,18192674,22847906,28624097,12987164,39671048,27864290,90917624,
    14789216,56987102,27820964,38940716,38619470,20962487,12874916,31869047,78429170,17891246,
    16472819,31976408,38906714,28076249,11249768,24687920,36847190,26478290,38670941,17219846,
    34698701,16178924,36081794,30491876,29840267,30148796,20684279,24802967,26280974,38914076,
    36901874,20264798,11729486,37408961,37469801,26782049,24026879,22947806,34910876,82968140,
    27860492,37180496,36874190,29462807,38907461,70782149,19674128,51609278,36741908,39106478,
    27892064,24802796,17216849,28029647,24260987,28976042,17169824,26927840,17498126,11824796,
    17842916,19142867,56079128,39147086,12964781,30967814,24092867,31074689,37048169,38674091,
    84986021,18249671,29428067,36910748,34869170,27904862,50192687,36704918,51690827,29082467,
    31489706,22607894,26480792,18912674,12794681,27842096,29086247,34870169,36891074,30867941,
    16917824,79418270,57891260,14128796,26427980,38947016,36817094,37189046,16927481,38169074,
    17946128,36971480,37164908,56120879,38714906,14876912,14671289,30968741,24267089,19241786,
    20469287,38074196,56708912,31469708,51029678,17129468,99127460,18749126,24620987,31894607,
    90627914,29426780,16912487,84062198,28642097,12891467,11678492,11469872,22478609,50291768,
    27809462,79872401,27906824,16872149,56912078,37601489,18761249,34718690,27809642,12967418,
    28094726,39614708,26047892,11824976,30867491,19281674,24208697,29876024,38974016,24280796,
    22607948,39018476,30478196,11498276,27690428,14821679,24280976,28602749,28024967,17968124,
    39810476,19271468,82869014,39617084,59108762,37064198,37496108,28962074,16172498,72470981,
    26728409,37460189,52879106,31890764,26874920,84906218,11687924,31407689,30479168,34176890,
    18746921,16914728,20649782,20682794,26279048,81862409,34091768,70471289,19768142,38904761,
    18719624,56091728,22478960,18972416,90196472,84206981,34160798,26079842,30416978,29642807,
    50781962,80429618,36940781,22649087,34706891,37109486,14976821,88692401,37968410,82096418,
    20648927,52769180,26879402,22809647,88940621,70149278,78710294,31086974,30974861,28706249,
    74289710,38461709,29642087,16928174,29076482,29026478,38164709,22984706,11784269,82086941,
    38690174,29802467,16981274,22804697,30769184,17269184,11869742,14729816,14671298,37619480,
    31476089,27294608,14978126,56782910,20498267,20786492,34917068,38417690,79078142,27948620,
    12976148,31876094,39607148,31076984,18467219,30897461,11647892,28042796,14821769,16249187,
    29604872,28906427,14978216,20927648,31487096,34071689,31079468,27624809,37061948,26908427,
    51678920,36790814,29087624,28247960,11296748,29846027,71084297,12167984,79724801,34169087,
    39048761,34891706,84820691,36104798,24789602,31847069,26478092,11648729,51208697,39706481,
    18712964,30416897,71284709,28049762,77098421,52610798,78109274,77824910,16487921,36709148,
    12781496,37406918,27469802,16819274,37649108,36749801,31894067,28096427,19168472,12876914,
    14789261,39870461,14871629,31948670,38679014,31684709,52691078,24926807,31478690,34708196,
    22460789,31904876,16814729,18649217,30946718,22864097,31970648,20629847,26027948,17182469,
    39640178,80826419,96942071,50127968,20829467,81940862,39187046,29476082,59017286,36784901,
    24627890,30749168,12974816,12461798,11987264,11872649,38791460,24792860,11249876,38076491,
    36794108,28760294,79102487,14872691,57092168,30879641,29027864,34781906,18296714,70729418,
    91647209,38147690,20647298,91604279,86491280,11986724,18219476,22978460,38946710,19846721,
    26270489,29760482,12496871,92069417,27964028,17689214,11487692,19741286,37869014,31069874,
    30916874,26042897,36749081,36891047,14827619,22846790,27624098,34106987,36408971,17148692,
    99246170,92764910,31460897,27268049,72074819,74178092,18694217,30619874,38907146,70792814,
    36178049,11269784,31897046,28602947,88021649,79278041,72407891,89401826,90264791,16724981,
    96471920,22968704,12681947,14962178,36718904,19167284,72784190,34701986,94619027,36714980,
    11678249,22604978,17489621,96419027,72807419,29064872,79041782,77209814,18149672,72784019,
    24698072,36894071,77982410,27642098,80419826,37691408,94617920,28076294,72148790,96042917,
    90671492,16917482,57961028,17921684],
   [(8000000, 3591876420435298761097138654209751864320000000000086359742100000000000845697321093758642106453987210, 3592876410345298761059418763203925876410000000000057498632100000000000756984321054798632109583764210)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert13 : { r : Row // check r = true } := by
  have lo : side row13 0 = true := by decide +kernel
  have hi : side row13 1 = true := by decide +kernel
  refine ⟨row13, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group13 := [cert13.val]

private theorem group13_ok : group13.all check = true := by
  change (check cert13.val && true) = true
  rw [cert13.property]
  rfl

private def row14 : Row :=
  ⟨8, [0,1,3,4,6,7,8,9],
   [10418736,67196308,84137890,57610498,57984061,81098437,81740398,68690173,37039486,83407189,
    87081493,88943710,68793016,58091467,67316908,50941876,93846019,89487103,58104769,58496107,
    83908417,80839417,89840173,87938401,84810379,54109786,68937061,69073618,61376890,54908617,
    66178093,67190638,89143870,88194370,59401687,84017389,83917408,57469810,84739810,84097831,
    81389740,38706394,11468703,81403897,89710438,60936718,60397681,56481790,80814397,56798410,
    84087391,58614790,60931687,80849713,59708461,61789063,50981647,88714390,68631097,81890743,
    88793401,96803419,59814760,68679013,18407316,29831647,58416709,56980174,58074916,80478193,
    80987431,96018439,50146789,96314809,87091384,88741039,66078931,91869034,83974108,88974310,
    66019837,81780349,84170983,66319870,81470839,60176938,50918674,94693180,54917680,56791804,
    66073198,50748169,56709814,54086179,98360491,87349108,54817960,88937104,93160489,81378409,
    63197608,50416798,83871409,60387691,54610897,51798640,57940816,84371980,61836790,81380974,
    87843910,51084976,16703841,66910387,51678490,81497803,66879301,16847103,68903176,60376198,
    56784091,81438709,21796834,63876190,67389601,16401738,57468190,69038761,51807649,90348169,
    51709864,56791840,83481907,99318406,87410893,90836491,58147096,58107964,58417690,99063184,
    60693871,91936840,17041683,67963081,57860914,83491087,99618430,99380461,66037891,51460978,
    80197843,54180679,89347180,81798043,80897143,60617893,57901648,81038479,84309817,18347016,
    87409138,50967418,54097816,59147680,80738194,56804179,58690741,94819603,69130786,81843790,
    16803741,60763189,57861049,51069874,61867903,63879061,80487139,50981746,87981403,67360891,
    66897301,81873940,58149067,37890364,28146937,58690147,83910487,81038947,89847310,69618703,
    54791068,54691780,88109374,61673890,66093817,83841097,84079318,51679480,88374109,61387906,
    89108734,84103798,87104389,84081973,51794680,88934107,68391760,51804967,18016473,94690138,
    50417986,88713049,24617839,63071968,67631908,98691340,93194860,94960183,89801743,54910678,
    87809314,69370168,81973804,98061394,89813407,89378140,88019743,69706183,93819064,54618097,
    81740983,50869741,26149873,88197403,67068931,99061834,89384017,83891407,18670143,88370941,
    59168047,99163480,88410739,87198430,51794806,56109847,88714093,33960748,58147609,83197840,
    66903718,54176809,58179604,30986473,68769031,84071398,63791860,61069387,98031469,84138907,
    56941087,63108976,84980713,89814073,59861470,98314906,69180673,98019346,81987403,90136984,
    67063918,84390781,68637091,88741093,56479018,54061879,88379140,81097348,69371608,54716980,
    83874019,84319078,81438970,61730896,14716803,87109348,69106783,66179038,68076391,60691378,
    14036718,87439180,87814039,94836901,66783901,67906381,63068791,21364789,56108479,57846109,
    98016934,11407368,59481706,60396718,89108743,87381049,18063741,63861907,63087961,50641798,
    90186394,87841390,50614987,81370984,84109738,68971360,66907831,83784190,87184390,24986317,
    99604813,51647809,51864790,56974810,67093681,58106497,63768901,68317096,67389016,89874310,
    83790418,96930148,84109387,18671403,88973104,61890673,88401379,88137409,13706184,94690381,
    91803964,63690871,60396817,94681903,94309681,89784130,51796480,84390718,90816493,10713846,
    87134089,63689170,60739186,99310684,98069314,26314978,68970361,18173046,51647980,67869031,
    84897103,54178069,14867013,99164803,80143987,89734018,61689703,89408713,18467103,18170436,
    87410983,80918437,57468109,60879136,56978104,89841037,60319687,63179068,60873691,27968341,
    90139648,21693874,60698731,63190678,63601879,89483710,99180346,14768103,94803691,83189704,
    81397840,60769381,69761308,68367901,80743819,84103879,98439601,88937410,50817946,63908671,
    84013897,66791308,87804139,87901438,87034891,94630891,84098713,66783019,81374098,60983167,
    89107384,80894713,90168349,87410938,89873410,89043187,51679804,83741098,39436087,88143907,
    68736901,83974081,98093146,59748106,61379068,94396801,61986073,83987140,67018369,66907318,
    59140687,10371846,90361849,13401768,54196870,84139780,89713840,98064193,63876901,58047691,
    88437109,69013768,60183796,96148093,88149703,83984107,83974810,23847619,99634801,60731968,
    89134078,69763081,60189736,96489130,13160874,93691804,81340879,50941687,84709831,83941807,
    30687394,81084793,66701938,57486190,84039781,68731906,84190873,18173406,59814067,91948630,
    36304789,60793168,93810496,90398164,93801694,50189674,60917386,81348097,89730814,13807641,
    94139806,90394186,87481390,50184769,16801473,96019834,80143798,54679810,96380194,80971843,
    80394781,56789104,54908176,39047368,63901678,58094167,88149073,87481930,17634108,87109843,
    84310987,54981067,50174869,67309618,83179048,69081736,90613984,91968304,93904168,59876140,
    21836947,54817096,87143980,89430781,61389670,56184079,28496713,68603197,50684917,18037641,
    58914706,23798146,66809731,88190473,87841903,60678391,37348069,87048193,57049186,98031694,
    60861379,11038476,34897306,87903418,99840631,37098643,50461798,29846317,84108379,68603971,
    23168794,17318046,80741398,11680374,50481796,18614037,56017984,30973468,83874190,38603479,
    58190746,81903748,98094361,28173649,51094786,87431890,98314960,29836714,18143076,96193408,
    57940861,17064183,18461037,63098617],
   [80413968,18741963,11739468,40496718,40169847,28764930,49780146,20793486,19471863,20649873,
    41768409,88369041,49087416,13741896,44870169,19176843,17639814,73014798,53678019,20678394,
    11738496,89436108,53607981,14681739,47084169,24079386,49847061,86981430,40486971,14769813,
    18697413,88914063,11846793,49460178,47984016,47406819,44071689,13971486,83109846,13674819,
    46948701,17641398,19783416,49470816,19374168,81068394,27809346,58170936,26098374,40178694,
    20987364,40184769,26930487,47069814,19864371,48976041,51806379,14693781,40691748,16419873,
    11698473,27936840,59783106,84098136,18417693,44697081,19368741,26904378,18674391,14683719,
    46847019,14716839,14386179,24793068,29760834,49841706,14193678,46897410,23896047,47081694,
    86438190,44016978,24986073,18197346,23980647,84631098,14176983,28076349,24968037,13986741,
    17968413,20694783,27964830,70147839,40761498,93760194,13497168,17386941,48174096,19138467,
    74713089,28309647,28034976,14893176,58093176,74301798,24796083,49607841,11984736,20384697,
    41490687,41468709,17369841,18371469,14739168,47601948,28903764,40687419,41046789,19348716,
    14189376,27963804,17346198,27380964,88964103,48691704,40176984,24879603,18319746,48014769,
    44170896,40917846,27836049,23648907,86483910,46704918,18716439,11479386,11473896,44017869,
    17143968,16719843,16834719,17841396,16387149,13971684,11496873,48910476,11968743,17198436,
    20478369,17468139,16498731,41967804,46980714,44718096,84061389,46987104,27960483,58036197,
    28364970,49687014,47146980,11678943,17364189,47168049,20498637,11738946,53967810,41706984,
    28079364,23490678,18971346,13418967,13187496,48460719,20934876,11398476,20768349,49470681,
    26783904,58136790,26780439,23847690,11374698,47168409,16789413,59316807,23670498,28649037,
    96341790,18164739,26398704,94901367,18791643,17438916,13847169,26798304,23470968,19176384,
    40167849,18471936,23786490,17389164,49784601,19384671,48469701,26908347,27836490,14138976,
    19168743,81840693,16917483,16931478,16874139,41976084,19684173,80839461,11874396,19743816,
    47496108,11879463,13748619,99304761,81306894,26790483,17431689,29804637,50891367,19764138,
    29807634,17439168,13698147,47014698,41987406,11463987,51683907,16843971,86984310,29378064,
    94736019,11497368,28460937,46981740,18417369,89840163,47168904,19436187,48961470,24803697,
    13416879,16174893,27836904,16731849,28679304,47690148,11987346,20346987,26047938,18741369,
    26349807,40498671,44810976,44068971,16713984,27648093,14798613,19416738,47140698,81640983,
    13741869,13914687,13867914,11843697,20796384,14167398,13974816,48409716,14183769,13694178,
    14389716,27803649,14973681,11976843,41708469,44068791,47460981,19836714,19346871,17641938,
    20438679,26479803,93164790,11643978,19841367,20368794,28047963,24839076,20487693,56738091,
    20483796,19467381,28604397,49047186,17436819,74301879,17846139,20638947,14198673,29837064,
    18743916,29630478,88104693,27830649,40694187,47180469,16897134,11469837,19876413,19186743,
    47014986,16891437,26390748,18136947,14138769,23806749,81384690,18714369,23460987,27683490,
    29084376,19743618,27094836,46940178,23478096,81490836,80961384,28796403,18943671,24690837,
    14698317,26789043,46948107,13716984,14869173,28460379,48760149,18419637,23769840,78497301,
    59301687,24967803,14967381,18416793,24980736,47480169,29738064,11867439,13718469,49814706,
    18913746,46790184,13418769,29086437,26708394,24780369,29678034,14197368,29340786,13946781,
    24608739,18149736,19814376,23480679,11384679,80186439,19738416,28306974,17139684,83918064,
    18671493,29360874,88610943,26487903,89341068,14731698,17896341,49708164,18794163,14397681,
    20634798,11346897,26379804,20984763,47869401,40689714,16371849,46407981,26394807,24369807,
    46407198,19178436,20947863,13981746,83086941,28063794,51309786,17684139,26803794,20394678,
    23067849,70413897,13714986,46198740,16413978,48670149,18964371,23879064,29068473,41096478,
    40976814,29063478,48701496,47814069,41486970,26038479,13869741,19831746,27983064,49768401,
    23907684,18437691,46897041,29748360,49871406,40417689,89861043,27680934,16971438,24903678,
    19318476,23947608,20847936,83406981,14718936,26497830,91793046,16987143,27398046,49067148,
    17913846,23086749,40697841,49741860,23780496,26843907,40786419,81438096,19684137,16187934,
    51038697,27349086,14371896,48971640,20748693,47014968,23794806,16819437,96031794,14763981,
    14173968,14368197,11763948,19741683,41469087,49401768,27489630,26934807,84306819,23648790,
    88936140,24608973,28097643,58039761,27839406,99317064,14879316,73894710,48079416,51038679,
    46041879,27693840,14137689,20679843,24798630,20869347,29036478,49746108,50967381,59167830,
    46781490,11769384,27680349,18761943,17698341,14316798,70318479,48901476,19468317,89403681,
    16918743,29843067,28306479,44817690,86310849,23906847,48047169,51869037,18164973,20483967,
    71938704,90749316,83609481,16719834,71048379,23768049,24830679,13894716,27846930,80318496,
    88496103,17819643,74817093,97604319,40719648,26037849,94396170,96139074,18473691,57986310,
    48471069,14961378,56793801,51783609,24396708,84913860,24693780,18763914,26483097,16893471,
    47096814,71430978,53906178,73704981,18431796,44108967,24739086,71980734,59701368,50916738,
    56071893,48071694,70943817,29647038,58306791,18713649],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert14 : { r : Row // check r = true } := by
  have lo : side row14 0 = true := by decide +kernel
  have hi : side row14 1 = true := by decide +kernel
  refine ⟨row14, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group14 := [cert14.val]

private theorem group14_ok : group14.all check = true := by
  change (check cert14.val && true) = true
  rw [cert14.property]
  rfl

private def row15 : Row :=
  ⟨8, [0,2,3,4,6,7,8,9],
   [60832796,82074389,69782036,58209746,87420893,57024968,56928740,50864729,89847023,99064823,
    83408279,82403978,63980627,84290837,29427683,22937846,84980723,24798236,27984362,54796208,
    82870439,83840279,96082493,84023789,54289670,58469702,88203497,67832960,68236709,89742380,
    84039872,58079462,68096237,84082739,80398472,52968740,58067294,90948632,59728460,89482703,
    93820946,27683942,99348260,84298073,88794032,26289374,57096842,10723486,54720986,98396240,
    80384972,80723498,58267904,50846972,92603849,69678203,82807439,84829703,52867094,58046792,
    80473829,68790623,82890743,84032978,60396278,80729843,66397820,69620783,54096872,29826473,
    84938027,99684320,92389064,18432706,17483026,84278039,68392076,54097682,22648397,99230684,
    99864230,50278649,80734289,96489230,96438092,84389207,80482379,69236807,60823679,56947820,
    68327690,56782094,13702684,50249867,66279380,26794283,60876239,47386049,87892403,67982063,
    16803472,82397408,52094768,66023879,96302489,87234098,83879402,58924076,83742098,54628709,
    57692840,88407329,84283079,27438962,63679820,69327806,52764980,54697802,84208397,18406732,
    58490267,67820639,63920786,23482967,80247398,56827049,87038249,94638920,88397024,68273609,
    58420769,28673429,88940327,87824039,98094623,82048739,83402789,83428970,58672904,99640832,
    87042389,87240839,17304628,26283479,50964872,82894370,83472809,93906248,56972084,12847306,
    83870429,52470968,89470283,50274968,69823760,84837209,56728094,84027839,27468923,92946083,
    84279803,93690824,27693824,83802497,88403972,14628370,52047896,82740839,59708426,13472680,
    22364879,66097832,56280974,87983420,99248036,99482360,68760293,63796082,57029846,88039724,
    57064829,87204398,16380472,58294670,80298473,88394702,59872640,57206489,83948072,84097823,
    54670829,62837960,96398024,83784902,87028943,29437862,96230849,82037489,69328067,60937826,
    82709483,99608324,17302846,54276908,62309678,68790263,18734062,99843062,52864790,80384729,
    67906823,62370896,13072846,80432987,57428096,69208637,67863209,88920743,60368927,23769482,
    93968204,56947280,80742839,92469830,52487096,66279083,67968320,59048726,92906384,89720438,
    28263479,83980274,50427698,62608379,90823496,89703482,50467298,29683427,93284960,56420978,
    82487039,62798063,62609783,88037942,94830962,67360892,54780926,67283960,56804792,17234806,
    24679283,82748039,87240398,58072469,68230967,63082697,56982407,28247693,17048326,18467320,
    83974802,80437982,87024398,89837042,88340279,60823697,96820934,84038927,82409387,84392087,
    13074682,60987326,88970243,89872403,63809627,80243879,89748203,13402876,80897234,59687420,
    50947286,58927640,90832964,94629380,98260394,60237986,68062379,50762894,60792683,82803749,
    60968327,16874302,62879603,66379802,98236940,23682974,89024387,66923780,17082346,87084392,
    17460832,98264930,27982436,60278936,54267098,88027349,23829647,60382796,13704268,50968247,
    59048276,67820693,59682740,87480392,90936842,54209867,84087923,88970423,89723804,80279843,
    87408239,57408629,52407689,89732840,98309462,63809762,17234860,93426089,62638790,68073962,
    60287369,87924038,66089237,60627389,89837024,87804329,50987246,87802439,94362980,68769230,
    93609248,90462938,98239046,62830796,69830267,67826930,24982367,84289703,99823064,83278940,
    99830426,56480927,89784032,63098267,84029738,82834079,23867942,18704632,88372094,96832094,
    80749328,57028649,82437098,67620938,52947608,62096873,50479826,69083267,82407983,93498206,
    62083679,14768302,98962304,62068397,62036798,52784906,29342867,80974238,17346802,58640792,
    89804237,17468320,69368207,80347298,80239478,88724309,62908367,88974023,89842073,16708243,
    83704892,50674289,94923680,89087243,26239847,89287403,18360724,22983476,62367980,82978403,
    80329748,87840329,62697803,62936078,88927403,87403829,80497283,26894327,23624879,27896423,
    56892470,62783609,60976832,87238409,28739642,88734209,88043972,67986230,93489620,88742039,
    23249678,24638279,69270368,88072439,82347089,63209786,59840672,82074839,68602793,67936802,
    66830729,87403928,90629834,84980237,96480923,83470289,87042983,80498327,52840976,83748092,
    27842369,63796820,67938026,54267980,10734286,58249706,12307648,66983207,67280936,99382604,
    68720369,87238940,90983624,66928307,83289740,58907462,52094867,98923064,17426308,84207389,
    62639807,62368079,67980263,63279680,82948703,96249830,17620834,89827034,48409763,93628094,
    59247680,89724083,94260398,17234680,28679423,93096248,12734806,48697043,96930284,82740398,
    88934027,62068793,88207439,66280937,50724896,66739082,93280649,18324706,17240368,93496280,
    88239470,90962834,62086937,87409238,88497203,14830276,17408362,18702463,94683092,67928630,
    13478602,84098723,87489023,52467908,16870432,23946827,13720486,87842039,67639208,62863970,
    22683947,50967824,66802793,80829734,18230764,60938672,93492806,50762489,68396720,92069483,
    22798364,98490326,49368074,29267834,99023468,83498027,89704328,84739280,99806234,12376840,
    60867923,60672398,67208369,54270698,18746023,87984203,18763042,82473809,83724098,87203894,
    94960832,69802763,90924863,93246809,66072938,52876940,83980247,68207963,63806927,50964827,
    62907863,84903278,94298306,59684207,18273604,90849236,22374869,94320689,67320698,26937842,
    29463827,63967082,99468203,27843962,93490826,87098243,12806347,23276894,67936082,48096473,
    67326809,69672830,46394780,29726843,90639824,54782096,84928073,59420876,54982076,69280637,
    83789402,56498027,92348096,43760489,93986420,52470869,50698742,82789034,67683092,92084693,
    24679832,88927034,23472869,27482369,88203947],
   [13497268,88026439,34673908,14928673,16934872,12367894,14372896,14689372,14672938,18429736,
    13849726,17342698,12794836,34709638,83960284,79043287,86298043,16872934,53027986,19763428,
    39360748,84236809,19874326,13628794,16987234,18432976,19273468,34390678,14936287,13472968,
    48046729,77249308,86890423,80236894,30968374,19832476,34963708,17486932,39876430,12938674,
    46028497,16328749,39437068,33046978,49824706,13982764,13687249,37489036,38903467,83820469,
    33048796,30739468,36378094,13268479,13862974,19682347,17692384,30673894,37036948,38367094,
    78439720,33960748,17236849,72493078,18746392,39734860,17346829,16382974,17249386,30387964,
    82439806,17329468,17468329,36739084,46279480,18749623,80294386,40267948,34807369,47986024,
    16874392,74932087,14273689,12347968,78974302,33469087,19724368,13672498,47604982,37083496,
    42860479,40624879,34893607,50897623,40248796,38637490,18364927,40762948,19367284,14932768,
    19483726,57236890,14783926,82960438,46270498,30489673,33498607,97294063,16289734,33076894,
    30964387,89640283,38906734,13487692,74293780,17632849,18934726,49467802,14726893,30697348,
    44670829,82069438,38063479,34630987,19746328,12348976,12867934,12867349,33704968,40729684,
    84680923,47964802,36470938,17284396,39730486,73024879,80396842,37396048,48079264,36390784,
    46204879,14769382,79840732,89836420,14368729,36039478,39376048,72307849,33846970,14326897,
    48942076,78792430,97920364,70487923,42789604,34836790,79048372,33487906,38974360,19287436,
    19743682,14298763,47406289,12487369,36730894,14798326,39706348,18374296,13296847,13497826,
    33408679,16748932,83964028,12938746,36349078,12369748,78947302,14987326,34890736,78430297,
    78920734,79308472,16724839,37490386,18739246,12793846,80286394,40287649,79430872,88396402,
    82640398,14738296,14769823,17694823,42874069,12346879,17368942,36789034,16947328,73079284,
    39863074,38690743,80246983,30973468,36098374,16987432,38309746,34890367,17429836,30937648,
    88402369,44678092,36879340,13967482,39038764,13729486,18294736,19732684,19672834,33678490,
    38647093,33890647,18674329,13429678,12879436,37649038,30349687,49462087,39367408,48746029,
    14673982,19473286,30987634,17234698,74879302,34087369,13428769,48642709,83869240,18724396,
    37036984,38497630,38093647,46240789,16798432,38069347,13867429,73902847,89264038,37069483,
    13249768,12697834,12976483,38490673,36348907,38760934,16893274,18293674,38970643,47902864,
    13698472,86403982,34308697,46209874,49847260,16329478,13286749,18273496,38479360,36087934,
    44298706,34897306,12693748,13274986,73892740,33906478,79732480,39047386,17836942,19346872,
    39037864,13896742,12736948,17294683,70234789,84203986,18432769,42987604,92649307,12948376,
    12734896,30649378,16743298,36748903,30693487,14637928,44706298,16783249,16347289,40624987,
    19732846,19847236,34836907,30479368,17483629,19684732,17369482,30849763,97209463,13748269,
    33907648,16928734,36948703,37394608,12843769,80823694,39067384,14369872,14968732,17243869,
    37830469,34980637,37049836,49872640,44760289,13297468,13467892,48976420,33064897,37830649,
    16827439,18469732,12896437,18324679,38734096,49604278,39680734,30348769,12348697,37609384,
    46804927,34869370,46870429,13284976,49602478,47984620,14769832,39736084,18934762,84386029,
    37638940,47086429,89824036,80264839,82839640,19762483,83968042,13684729,12873649,40472869,
    33067498,33984706,14682739,37496380,38943670,33087694,49240768,19834726,80283964,36347890,
    33490867,48274609,16973482,34703689,13872694,49846072,47428960,16739482,14367298,13478296,
    34869073,50986273,30763894,19837462,37360894,80238649,84062389,30748639,30976843,79487320,
    40864729,34076893,17968342,18672943,13472986,14827396,19287364,37493806,97320946,38904763,
    18476932,36790483,13627498,33687904,13496728,14693278,37486390,12683479,37384609,14329687,
    83629408,18274369,16743289,39607834,38634907,77034928,82436980,12694387,18927436,12689473,
    96392470,82408936,38360497,13469782,46024789,33896047,13694872,14289673,18396274,16498327,
    99302467,18793462,94732069,36489037,37064839,33678904,18723694,37849063,80642983,39764803,
    42704869,33047869,93409672,39346780,79023874,33469807,39086437,36387940,13697284,34936780,
    37498063,14876329,46208749,38096473,77029348,13276984,34976083,19234867,52763980,17298436,
    34736980,33906847,13924876,39648307,82406983,12764389,84039862,17362849,16943728,12368974,
    88946203,80983462,19672348,48249067,48760429,16498723,99246730,49408276,37903486,70342798,
    34789360,30483769,70892743,44289067,16793824,70389724,86893420,14978632,73248079,19863724,
    44628097,37306849,90429376,49726480,12964837,38906473,12683794,94923076,36748093,16732498,
    58762093,83840926,38396074,84820639,12738694,74389207,97263904,36087439,92734609,12478963,
    47082649,13267849,12974683,33846907,37098634,17632489,83240986,14687239,34863079,30367489,
    17296834,88462903,17926483,46972084,42896704,12498637,46248097,34986307,30493786,90436729,
    78723409,34967308,82364809,16934782,77243890,74278039,13269847,12698734,12738946,39738604,
    39463870,36470398,38407693,79072834,30847369,13482769,48674092,37683904,38734690,36390874,
    33607489,96239470,40249876,36374980,84283960,39386074,77039284,39047863,19246378,86498302,
    99320647,14923678,37480396,13824796,82438069,30839476,36803749,33806794,44892067,39483067,
    13649287,89048362,34389706,72470839,18239764,50763829,36390478,97042639,39843607,18497632,
    16328974,47862094,79347208,16472389,16928347,73924807,48647290,80492386,42980746,39768340,
    44897620,78073942,38974630,13269487,77203948,57386209],
   []⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert15 : { r : Row // check r = true } := by
  have lo : side row15 0 = true := by decide +kernel
  have hi : side row15 1 = true := by decide +kernel
  refine ⟨row15, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group15 := [cert15.val]

private theorem group15_ok : group15.all check = true := by
  change (check cert15.val && true) = true
  rw [cert15.property]
  rfl

private def row16 : Row :=
  ⟨8, [0,1,2,5,6,7,8,9],
   [15812607,26759128,70987621,98651290,88527019,72106897,80825917,89501872,46589017,72819076,
    78927610,76892710,89175082,71972860,77629108,78721096,45089167,82750189,76791820,32679850,
    39806275,79720681,41690875,46780591,80927518,89508217,79217086,38502967,26712598,70679812,
    85981270,70826179,72190867,96891025,10781625,80257198,85987120,87921850,17025618,77182609,
    99506281,39280657,76871920,72068791,70687291,78710926,87289051,76210987,80759182,77209861,
    41069587,27126859,70876219,45076891,87295801,78671209,76098721,72096871,36928057,30258679,
    27659812,41658907,41809675,21756982,78207619,78672190,45601879,85970281,36785029,88917250,
    71279680,36598207,85927081,21572689,72178096,45816079,38062579,82507918,76719208,71860927,
    21627895,79027168,82185079,99180265,47590168,70981627,25769281,72706819,39578260,72781096,
    89520781,28965712,21586972,45190876,78621097,77620918,71298670,79261708,72918760,79276108,
    88192507,82759801,81907825,77820691,78270169,49560178,45169780,26859721,11805672,22971865,
    88159702,87805192,32768059,95168290,78976120,70912678,22971685,76120798,82715890,29712856,
    82579081,78719620,79127806,87189520,76208971,78120976,11608275,28597261,85029187,77198260,
    80257819,70782169,85178209,72879610,76912870,49051867,22718965,78607921,40819567,49178506,
    80589271,18260751,72108796,79872601,72106789,88091572,98012695,16052871,87021589,76781209,
    89802571,88927051,99286015,35806729,85280179,72169708,77809612,72198067,37058269,71609827,
    87519802,71267089,38257096,39726805,85708192,46581907,79218706,81798025,80852971,35968270,
    77896210,18016572,82018957,29285671,87910825,25872916,22617598,71792068,72819706,77968120,
    25782196,70279186,17502618,81890275,72976810,88759021,17026581,89071528,76901287,79082617,
    46791058,32708695,77820961,27269815,30785926,87258901,35780269,88051972,77926180,72170968,
    79061287,36590782,71029876,77962810,89857021,22687159,21759268,21689752,81785092,85279108,
    88901725,79781602,78692017,82908517,76917208,72987610,21927586,76187209,71278960,10862175,
    72196708,78291706,78269107,30569728,36952807,28271965,85802197,71870296,88721950,79076182,
    91290865,76207189,11275860,22915687,70726981,71960782,70691278,40158967,72786901,72980617,
    48610795,89025718,82981057,82705981,78726019,71768920,89172058,71906872,71267809,21896752,
    85910782,95980126,85817290,79821067,27268591,76092178,77098621,72197860,22178695,72689107,
    85270891,79120876,22681975,80925871,71862079,81857902,78109276,81780529,88207951,27518926,
    80875921,98291605,85129870,79718260,30975862,85702819,88951270,70186792,29657128,18150762,
    25987612,21579628,79082761,38502679,21726598,29526718,72061897,71092867,29568712,32965708,
    85829701,72198607,38057692,21862795,88512790,78902167,39207685,79810672,18615072,88017529,
    35987206,70167928,82085791,70621789,36297580,72107986,35867029,81870592,30928765,80817259,
    39685720,81598072,78609127,87052891,76720819,25812967,88197052,12685107,79082716,38509627,
    78967210,78760219,39265807,32795680,76907128,77621890,80928751,82095178,71872906,87901852,
    47865091,46801957,41560897,72176980,78702691,79761820,95086921,79210867,77209186,78769201,
    81958702,38276905,79627081,87125089,87850921,22675198,76102987,47698015,76170982,76817902,
    98501692,49056187,45769018,15786210,16280175,45081967,76081297,15810762,90159682,80278519,
    77619820,82719580,47869501,72768109,79610782,79206781,40196857,30298657,85187092,40695817,
    46190578,77289160,12670851,79812067,87251809,40791856,39507826,88751092,27216589,79806271,
    79186027,27186295,80892517,78209716,88017952,89157280,28129675,72076189,80829715,72768910,
    80952718,28965271,71692087,72109768,35290867,27589162,37650829,87029581,77096281,88512970,
    77261980,87809152,89271085,36850297,78706912,71879062,79201678,71972086,70716928,72069178,
    99561208,30796285,76287091,82879501,29217658,72710869,11287605,21582679,37596802,77916082,
    16517802,71967208,35608297,78760912,27629518,99628015,25892761,48765901,39205768,88709215,
    70921687,87091825,70968721,80958172,78916720,30529867,96028951,82519807,79216078,26218975,
    12718650,70678129,17581620,72186970,35072986,76817029,81785290,47150968,95012869,28127659,
    99086251,21957628,70862197,26891275,85189027,17068152,49056718,85019872,71286079,26178529,
    46597810,89528071,21978265,72087619,77918620,76128970,12108657,96592810,82809157,79781260,
    81950287,81572890,77860129,79281760,79028167,38627950,85721908,70912786,47891056,21896527,
    77601892,46519870,78127609,47865190,88790152,18027516,90256189,36528907,18602175,38209657,
    35689702,89870152,25782961,40168579,22968751,15216708,76190728,38706259,76127890,15162807,
    29162587,71028976,76792801,79126807,37285096,91689205,77190268,85021978,79820716,39568207,
    45078196,30789526,49807165,95108926,87521980,28129576,16175820,89258701,35769802,40597681,
    77921086,17682105,22516978,88971502,71620978,78097216,17162508,87152980,29562871,78716209,
    29856217,30782956,30276895,82815907,89178502,26971258,10762581,22697185,16782015,80892715,
    88091725,87019258,12870615,30579268,22785169,16021587,47895601,88279150,12651708,91950628,
    17856210,70189672,32987560,89287501,79710826,82597801,81928705,76098217,71927860,26158927,
    22768519,72786910,82591087,48751690,32960578,38529607,95680219,27865291,39780652,38602957,
    26728159,49156780,88725019,21956287,17256108,47916850,91980652,21786529,45896017,37056892,
    10862715,35089726,88790512,35289670,16287501,10756821,82750981,46751098,48915076,38607592,
    91065892],
   [20592876,37869150,61260897,26587092,26709582,29768205,28720596,72097185,67102698,25897620,
    31576890,71970852,17219658,36790851,29057268,69608271,29568702,28925706,29207865,30791568,
    18129657,25267089,31985076,28962075,26758902,16789125,27092568,75810729,31698507,30518697,
    28607592,28590726,37698015,30769851,37918056,26072598,18762519,29675802,37580916,25208769,
    18915672,61986027,22859670,37091856,26970258,28705269,27280596,20572689,37805196,37680519,
    36850917,38156907,37019685,35701986,71507289,28097265,28756092,28056279,67109862,12198765,
    17625819,30976851,36750819,31680975,15298716,38065791,27086592,38105796,39576081,38791506,
    22057869,37815690,62167980,22957086,26528709,12678951,60176829,30689175,11976528,27862059,
    30751986,36875109,18976152,31069785,19627158,37819560,11289675,20257896,27802596,22875690,
    35971680,20569827,37568091,28792605,69726081,38075169,38701695,27609825,75817920,25926870,
    70895712,31769580,22685709,29250876,30815967,20685972,29026758,15617892,62768109,71250798,
    39580167,29720568,28602759,29286570,25897206,25670829,36875901,29876502,75720891,31708569,
    39786501,72187590,27028596,19862571,37569018,31785690,16251789,37158690,22860975,31578096,
    20862795,71785209,25627098,27289560,19715286,72157098,19286751,15962817,35781069,37805169,
    12589761,67618029,20726859,16197852,38657019,77120598,20987652,35806971,27059286,68169702,
    78970215,27829065,72915078,38951067,39058176,39768501,88195620,26859027,20982765,66170982,
    28069725,28905762,38506917,22068579,75901827,30971586,12685197,22605897,71527890,19162578,
    22075986,15268917,28569270,66120789,39806157,38597061,36750981,36759810,79218570,25698720,
    25720689,12879615,61798602,18561927,37698051,16715298,22709568,38109756,28257609,25298607,
    36908157,18679215,22906758,66102798,37815906,30581796,28605972,22978056,60298617,35098176,
    15826179,25697028,75192870,11865972,79187520,15629871,27529806,31096857,80265198,26790285,
    66798210,17261859,85629180,26298705,37516890,37659081,25976208,79785210,39865017,30916758,
    30785619,37695081,28970526,37108659,20659287,22670589,79572108,26589207,11297685,11526897,
    22067598,16157289,22987506,16918527,38091576,78507192,25298670,27029568,69821706,11752869,
    36957180,16821975,18765921,30571869,22697085,25870926,20876295,67601298,20576982,66820179,
    26025789,36579180,12715689,38016795,25706298,25687209,20589267,39580671,30967185,20528976,
    15178962,35918076,20867529,28259706,72087915,72091857,17891265,27096582,36197805,35867091,
    19568217,20295786,29756802,80259168,31579068,28725609,38695710,27095826,71208579,26098752,
    35079618,38165097,29827065,27098562,29028675,16975128,39567810,80825169,37650198,25706928,
    27986205,27256089,28972560,38967501,26892075,37016985,77098215,81589026,39016875,62716890,
    39165780,60861729,36578019,31567809,31057968,37968015,29658270,25708629,38501769,66281079,
    30619857,39875016,77592108,25076829,35081697,19587612,36098571,20682597,29860725,12871965,
    25672809,20592867,17625891,27650928,25702896,62107869,29275860,19758612,22569078,38675910,
    67601289,31059687,27269085,20872569,72508917,28596207,35190867,22970568,36709185,28902657,
    79582071,20297865,16295178,27852960,19762185,30617598,36975018,22098675,29025687,22058796,
    35067891,27620598,26079825,19872615,30517869,38059167,39187056,27520968,37596801,71907582,
    35017986,36805719,39085617,25287690,39087516,35980176,37980561,78902175,20726958,27982065,
    30186975,60687129,30815697,39708561,39067815,31850796,30758196,22768590,15618279,30189756,
    22607589,19271865,35981607,29258607,12591678,20958726,72891507,16721589,29065872,20895762,
    66071892,39516780,27058962,36971805,35786910,22768905,36851907,30685791,35716809,68210679,
    36780159,20962587,38510697,77058921,29726850,19152867,26592078,25690872,61026987,27289056,
    20659827,11759628,72095718,25928760,39681570,39750816,28076259,18527196,95712906,86128950,
    17852916,35710896,68601792,39801765,36850197,20657289,38017659,80869251,61609728,35196780,
    28950672,30815769,35708691,31876590,77210859,11967852,61760928,28760952,26570892,17856192,
    31890567,36170859,31768059,22960857,67298106,22968570,72908751,30896517,26870529,12897561,
    71892570,29752068,66921087,28729065,18921765,37198056,79758021,26875029,18297615,26875902,
    22705896,12958671,39507816,25608972,62910678,20968572,36859710,25869702,66187902,66107829,
    60278691,22690758,72150879,29620785,29586027,71570289,25870296,26587920,19257186,25268709,
    26207598,12618579,19125678,61960278,31697580,26052987,80892165,28276590,36179850,15186297,
    20967258,39617580,15619287,62180679,17956281,35789160,25892706,16598127,75270981,85801269,
    81856209,11927865,25286970,20925768,68216079,68296710,78205971,20672985,27065892,11862579,
    11798256,61029678,31967805,61027986,18759612,12856179,78927510,75071298,67829106,69126780,
    20275968,75018729,70798512,18279651,36901875,62960718,78712059,70819752,35079186,71972085,
    29752806,69782610,20528697,35016789,16978521,88691502,22786059,31850769,27629058,26925870,
    31576089,19526781,20628957,38975061,31675980,16529718,71078259,15671982,75078129,77219508,
    36581790,77028915,27096258,70892157,92619570,70928571,18275916,18526719,29760582,28670925,
    88901265,29576082,69017628,31706895,36081579,68921670,36905718,90761952],
   [(0, 4239876510, 3429876510), (1111111, 4123987650, 3219876540), (5888889, 4135987620, 3415987620), (8000000, 4123987650, 2314987650), (9000000, 4132987650, 3412987650), (9900000, 4139287650, 3419287650), (9990000, 4139827650, 3419827650), (9999000, 4139872650, 3419872650), (9999900, 4139876250, 3419876250), (9999990, 4139876520, 3419876520), (9999999, 3042567891, 3419876502)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert16 : { r : Row // check r = true } := by
  have lo : side row16 0 = true := by decide +kernel
  have hi : side row16 1 = true := by decide +kernel
  refine ⟨row16, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group16 := [cert16.val]

private theorem group16_ok : group16.all check = true := by
  change (check cert16.val && true) = true
  rw [cert16.property]
  rfl

private def row17 : Row :=
  ⟨8, [0,1,3,5,6,7,8,9],
   [57981560,37608395,56790518,59810675,21795836,50651879,70318967,70137896,16138075,37639085,
    95819036,50187569,77018369,78301796,51068795,90516398,56978501,99518603,73781609,57580619,
    17086135,50179685,79830761,21385769,55679018,70937816,73981706,93590186,90683915,56805791,
    56719850,55197806,77019863,70187963,10137865,81530978,71379608,55671809,51758096,50591678,
    78013769,59706581,57806915,39375860,81759830,71603978,50659817,55817096,39035678,50685917,
    36398750,29873156,36809537,57061985,56758019,70176938,76173809,58605197,95610938,59785061,
    57850169,85709831,73167980,93951608,15861703,18567013,59586701,80789135,56981057,91509836,
    37605983,76038197,15801673,50568197,58057619,51078569,87513890,90386915,81078359,51865097,
    83710598,38503967,90593186,51098576,57865019,77089361,89735180,55098167,55179086,77031869,
    73196087,55916807,79180736,98091356,55107986,81537908,37905863,50698157,56501789,98105693,
    76793801,88713059,51506879,78731906,98396015,87301859,56058971,89718530,36589037,55180697,
    81807953,85913078,96351809,80793158,88351907,87308915,98951603,95896031,78196370,55980176,
    81350897,55186790,95036981,55789601,99150683,78693071,56901857,95013896,71968037,51598067,
    99081563,11605837,29815376,58076159,70716839,73760891,78397016,87831095,96358901,55967801,
    55760189,99503861,76870391,88135709,57806519,89783510,50569178,81358709,79871603,85189307,
    96815309,83108597,89871305,95083961,89103758,58017956,73970168,81059387,93890516,81593078,
    77860193,76317089,36580793,78370196,87350981,10615837,78037691,98590163,57856091,56170859,
    29735168,76980731,71796083,96903581,95681903,99036581,57810596,57805169,70387169,27698513,
    59068175,33059786,56579810,51769805,27531698,87093158,87913085,50856197,93581069,88197530,
    56051987,21976538,89075318,88930751,79306871,71976830,88713509,78039671,50785691,93915806,
    71986037,95936018,90169835,93519680,57986105,73601879,80831957,81953087,38056937,73876019,
    93965810,59876150,87350189,89075831,36375908,18160573,70396781,51509768,91853960,56975801,
    99381650,78379061,85971083,89158730,39638057,73819706,81357980,93968051,16108735,77869031,
    70873196,78139706,15813067,87058139,88531079,80913578,33068957,59601785,85308917,79013867,
    15768013,88570931,51697805,58175906,88597310,80897315,83790851,89350718,51978506,58501976,
    89857130,59580167,81785930,33860957,76937018,51798650,76031798,98193560,89810357,56170985,
    50781956,30987653,85738109,98013695,76039781,80135798,80598731,87319580,77603891,99058163,
    26735198,25319768,85108793,91650398,58067519,50985761,30798365,83798501,88930175,98160593,
    78760319,73017968,93805196,89837510,25369871,98619053,99038516,21573689,58067915,37639580,
    29157368,89853170,80371598,89731850,56958107,29865713,87098315,87501398,51795860,81075389,
    56780159,73016798,78196307,88503719,71630798,58506197,33806597,70671983,73079681,95061893,
    99560381,35906387,70817936,88930517,70983671,83957108,98069153,71860379,95803916,16805713,
    95391860,89135807,50158967,77936180,79830167,50795681,57690185,13657180,38065973,88315097,
    56987501,73076198,99160853,51905678,56105879,70639871,17038165,37605938,83178095,58709165,
    83180759,85730981,73687019,21536987,55806719,17165803,70716389,78716039,79713806,99185360,
    90869351,77389601,99650138,81395870,70168397,79736801,21985376,73098716,90183596,38690357,
    96390158,78179036,95691380,99506138,98953610,89087513,77196038,21386795,85907831,36580937,
    96135089,78361970,36903785,93698510,96908351,99658031,37893605,90695831,78096713,70319768,
    71960387,98901365,51569807,83089175,81387095,58591067,50581679,55687901,50517986,76398170,
    38963705,90138659,35783960,10756813,83158790,77863019,95836901,50695817,51056798,73986017,
    98905613,71908736,39670385,99018635,58061597,37860359,83051798,96510983,28695713,51680597,
    76019873,85873910,35768093,78790163,79803716,98391506,81589370,87130598,85138970,91395680,
    37806359,39630785,98156903,11378065,18107563,70183967,29817356,99601538,83518907,36037859,
    55910867,76803971,89710358,89130857,95619308,16073815,87931508,85871309,71830769,30389567,
    36093758,76018739,50578691,87315809,81357089,50197856,78673019,55179068,79013678,87589310,
    11865370,88705931,89038751,51980567,55167809,85970318,77196830,79308716,71098376,73679180,
    25137986,98930156,77081936,89315780,26158739,73801697,73978061,16075183,16017835,99803165,
    70367918,79786013,17568301,17136085,38795603,50175689,77819630,88793051,85893071,55798061,
    77031968,79067831,81738590,59701586,25367198,85107389,79301678,91038695,73170986,79087631,
    76897301,87109358,30658379,81378590,85713089,87105398,23671859,76307819,81097538,87158309,
    23816975,93918506,87081359,98309651,21567938,98901635,89803715,29831765,79368701,76780193,
    93590168,87390518,39307568,87918053,80783591,70398617,70193876,59570681,90369581,33987560,
    79063781,50916785,83105789,71693708,25398761,25897136,83815097,16013758,73968017,29816573,
    89137058,35890637,77906381,73987016,57951086,93098561,95380961,33957806,85819370,16783015,
    96598301,50678195,21839567,25186397,85319780,85718309,98193056,96853019,25178693,90168359,
    29153768,21598376,33907856,98935061,37930658,88759013,11073685,38765309,30836957,37836590,
    95360918,77906813,85817093,99683051,85830179,80983571,55981760,78601973,78670139,78701396,
    76789031,88513709,98039615,87109538,81538097,99068153,88150937,16317850,39583076,90596381,
    26137598,38760935,77168390,70738691,77136908,80398571,26718359,93865901,71890637,91830956,
    36785309,89581370],
   [49185706,41890576,49857106,49018756,13917685,19736158,49068571,47659018,46710895,46175098,
    17951638,45687901,11985673,49710586,15839167,47901856,48690157,46950817,27035689,29875360,
    68091367,18371659,13796185,81096358,90657193,70758931,40715896,71750398,29850736,11597386,
    18751639,68316790,17836195,48910756,15863791,19863715,45967180,23785069,47169580,25306987,
    15138967,69160873,49076518,26950738,18635971,69137860,11387695,61086739,41570968,46871509,
    13168597,49015678,17813659,18657391,45176980,45189706,13679158,41698075,45168790,18617359,
    40961578,49568701,11369785,79378501,13897561,16837591,47086915,25389607,16795813,49506871,
    41908675,20539876,47509186,48590167,45096718,45987160,63798160,41759068,48701596,45697018,
    20359768,77958031,17618593,40987156,40157689,17381965,20398567,75973018,46987051,27085396,
    25379068,23506897,11597638,47109658,40189657,18173695,16581739,15631879,46981705,77509831,
    48709516,45178096,26975038,41068759,27865390,19358617,17158963,60896713,13975861,29753806,
    83081659,77835019,75983701,15698137,47165908,46957018,20387596,28703569,70315798,13758916,
    67091638,75897013,13965781,11379856,46705891,16137589,23867509,46897105,61378960,17563891,
    27698035,67106983,23956870,48915670,13197865,41907568,11563789,11398675,48571690,13617859,
    28357096,47905186,16389157,11379658,18973165,18573916,18396571,26870953,61638907,40178695,
    15736981,66739810,15968371,17918365,40759816,63698107,11358967,49805671,68961703,13781596,
    17165983,45768091,48619750,73501987,15718369,41876905,19563178,48576901,60679138,16571398,
    18695713,13765819,41879056,28637509,25680739,68936710,83096851,25308697,11657938,28905736,
    18159763,23657890,45890176,45960187,45871069,28609537,15196387,16137958,28695037,61093687,
    45690178,15971863,46789105,48569170,41790856,29786530,77359180,20359687,16381597,83158069,
    13865719,40758691,77891035,88961350,71798530,20569378,26879053,29870563,47568910,26539708,
    13915867,23968750,26907358,11678395,40971865,15791638,20938756,15678193,29537068,25837096,
    73015987,25706938,61076983,77351089,70398175,45710689,86315890,29685370,45761890,29075683,
    23750698,61786309,15819763,69761083,40967185,47091586,48690751,63897610,19587163,25836790,
    25083796,28705639,47850691,17685391,11796853,70193587,25687903,41587690,67860931,29753680,
    11865973,26593870,18975613,16359817,28053976,17893651,25097386,27350698,40715968,13987561,
    40976581,20356789,41675890,17963158,17639851,13761589,69136870,63107968,26783095,47591068,
    11563978,47106958,28736059,47186950,28069735,27809356,47105698,28790563,48901657,13659178,
    61387609,67916380,61690837,49701865,46905178,15938176,40651897,49087516,16138579,26980753,
    28376950,16831795,47180569,11897635,45917806,11639875,48709561,13578196,17891563,47058916,
    25036879,20896573,45091768,11389765,25038769,41870659,18613975,40875916,11938765,19187653,
    26935807,11956387,77385019,27830596,17815396,63167908,11375986,40518967,27098653,45087691,
    25693780,67169083,41785690,25807369,48679501,15739861,28570369,16157398,15681379,16719835,
    20735986,16158793,60719836,19783615,20538697,47618905,23986570,16859713,18163579,49567018,
    79570813,17935861,28653907,13159687,17598631,49871056,49056781,16785139,60387691,27358906,
    28039675,47189056,27695380,23806579,19586371,16791385,25689370,46789510,70875319,25370986,
    29780536,79851370,15789613,18761593,20573698,41950687,83089156,47190568,40659187,66371890,
    15739618,17586139,20985637,23978506,48967501,29860753,13615879,19631857,26970853,19385761,
    49071865,26903875,27890356,93176590,28396750,16358179,25096873,13976815,41769085,49158706,
    17961583,11389576,18539761,11367598,29607538,47691508,11965387,20875396,49105687,19876135,
    29867053,88630915,17596813,18367915,70597318,40698715,20736958,26583970,11586397,16738915,
    13619758,11576839,77031859,69308761,90961537,11578639,16589713,27506389,28930567,29038576,
    40695718,45719086,25097836,49716850,23650978,25396780,88659130,20753896,16398715,20537869,
    26958370,20856937,77195803,11368795,26709853,17396158,45076981,20537698,20953768,23590678,
    11736589,48960517,80186935,19681573,78015793,41508976,19561387,29635087,29063578,27630985,
    79580137,26850739,27089536,40879651,66908137,63769108,25689073,11675389,25308796,23985067,
    13891675,60371968,45691870,23598706,19781653,13698571,19857361,25386907,23578069,11763895,
    49506718,66783901,49768510,29837560,75318907,49876150,73870195,13891657,23950687,46958701,
    25937680,67068319,78371509,20698573,86309851,28697530,11765893,28095736,70138957,27538069,
    47068951,41976085,18635179,25376809,77150389,48967150,49601758,93796051,17356819,41598706,
    63681907,19178365,15978631,97065931,18713659,27865309,25869370,45918706,69637108,70819735,
    71037958,20586973,13156798,27983506,86915830,23675089,79830571,29086753,48015769,77380519,
    28703965,29358076,16397581,46750891,73189570,20967583,27650389,16518379,16785193,15671938,
    71579803,29068537,41569870,29573806,17613985,26087359,49687150,47986501,45169807,61870936,
    29378065,25607389,75378109,81653908,63769810,60381697,63068917,17918536,78750139,19163857,
    27068539,73587091,90691753,16753819,16819357,48950761,27908536,95079163,13795861,20963785,
    11759683,27806953,78970351,19837516,16358917,15678913,47196058,60713869,11596378,93567091,
    81053896,23958670,66039871,78350719,96597301,78301957,18691537,20365897,86850139,99037651,
    28306795,90916357,68906731,73975810,77589031],
   [(0, 2049876531, 2419876530), (6888889, 5134678920, 9324876150), (9000000, 3124987650, 2314987650)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert17 : { r : Row // check r = true } := by
  have lo : side row17 0 = true := by decide +kernel
  have hi : side row17 1 = true := by decide +kernel
  refine ⟨row17, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group17 := [cert17.val]

private theorem group17_ok : group17.all check = true := by
  change (check cert17.val && true) = true
  rw [cert17.property]
  rfl

private def row18 : Row :=
  ⟨8, [0,2,3,5,6,7,8,9],
   [27685239,13087265,93960258,82587309,73627890,78923706,79203876,77396208,50769285,88309725,
    72689073,59857026,83250897,87802953,89873502,56298075,77826093,80328957,80278593,57069852,
    58675029,87098325,87235098,82839750,59580672,56927085,15730628,57025986,52875906,55296708,
    55680279,48596073,58692705,55029687,80293785,89358702,80539728,59870256,98209563,83825079,
    43859607,92593860,59026857,85897302,72309768,85930278,90938256,89850732,56802759,15783620,
    56750298,87803259,49560387,77690328,87950283,95830926,58965072,89832507,50278956,77206938,
    79762308,47658930,18603275,90859326,70783692,12807365,87329508,99568203,88930257,58705296,
    50269785,88973025,56058792,78903267,87035982,56708529,73872906,83275809,57982506,87093285,
    82879053,89725038,50287596,89027538,73789260,96923850,99523086,88730295,52867059,70927863,
    85702893,99052683,89703528,46078935,70678923,89035872,87598032,47308965,77690238,80327598,
    18270635,57069582,48796035,58570269,72038976,52976850,56075289,95390682,80527389,95689023,
    15830762,80385729,82703598,89327085,18603527,77920386,79237608,82708359,85079328,82037895,
    80532798,48607593,88532970,52987506,76328790,52057869,72387690,79270368,45608793,88073295,
    83280579,73690728,96059823,85297038,55207869,98529063,87089532,85708932,72807936,50567928,
    56270589,50259867,58729056,93906825,27382596,52078569,83508792,99562380,85983270,77906238,
    16780325,50297586,49835670,82875039,88057239,76237908,29623875,95328609,85308729,55697082,
    89738052,87503298,72368097,93528690,95382069,72639087,57258069,76302978,26598723,16723085,
    99305268,80738529,57856029,72073689,83805927,98092563,98293560,52570698,82579830,93826095,
    95396802,85793802,80395782,58509672,89732580,80985327,85789302,85728309,83285097,56950782,
    52065789,50892576,25867923,80853279,85730289,47685903,78902367,95230968,55968270,87230859,
    83207985,10683572,90659382,99380652,56702589,89803527,98235690,73896207,27386295,93925680,
    92095638,43789650,80897532,83572809,93520896,88973250,46758903,73769208,56790528,82530879,
    56892705,80578329,58256970,57582069,83802579,89853270,73209687,80259873,96280935,89785302,
    78720693,99250836,58720569,52087659,89802375,87250398,79876023,83057829,99608532,18237560,
    79037628,15786203,88932705,17082635,55067298,52876950,55089726,89387502,92506893,92956380,
    89058327,18230765,92389650,50295678,87305892,58620759,57065298,56870529,89582730,52568709,
    57052896,99526308,93820659,18736025,99506382,98236059,93658092,89703258,58206597,56827059,
    18375062,82537089,76789203,79086732,77089326,46305987,96359208,88279305,85289370,92093865,
    43589067,80983572,47396058,80835297,56582970,73790286,57829056,59820765,88759302,83529708,
    88503279,52698570,59205768,55972806,88975032,96098253,72903876,55702986,72893670,87530298,
    50589276,77890326,87358029,89857032,73268970,72378906,96582093,83520978,15803627,40895637,
    95839062,70789362,79367802,78076293,83208759,17360285,89827035,85702389,88295307,85829703,
    70689237,52705968,78239076,88237590,77086923,55270689,22538796,16375028,10762835,92960538,
    89307285,50286579,76279308,50698572,50758926,13578602,25826739,50725698,55879026,87380529,
    28576923,78790623,18530762,96389250,95826309,85298730,99083562,78290367,78960273,50785296,
    77963208,82930587,52708695,15627803,88273509,79862073,88259730,85029873,90369258,98529603,
    83028795,23952687,55967082,80329875,99653802,50698725,83957028,12860357,80378952,96803925,
    87850329,57029856,85302987,82780395,90968352,12576380,70926378,76892073,72630798,10736852,
    78907326,73289076,59502876,85037982,82305897,52957086,87295803,83025789,83257098,83087259,
    76790823,99230658,87053289,88307925,16503872,88935702,78620937,16830572,83972850,58970526,
    85832709,98523906,85827390,57685902,96352908,79276803,18027563,92089563,82083759,88507329,
    52805796,73867920,73269078,89237805,98209365,25273896,79230867,72793068,89380275,99632580,
    92650893,72938760,26892357,80298375,22593786,89702358,48659037,16372850,50569287,99256830,
    78976320,99028635,79362087,43578906,27938526,93920856,88793502,16053287,50692857,90896523,
    25869723,57895206,15372806,88072935,93682905,70986237,95620983,96023985,52098576,90593826,
    28295376,92085639,87302958,50572869,82985730,85729830,92538609,17035628,80328579,13872605,
    55876902,48760359,80975382,98526390,83078295,73607928,17038265,85298307,85893072,92580693,
    10735826,88570329,83795028,88032597,26598237,52650987,89052837,28253769,98609532,99358620,
    80895732,79623780,88529703,45370689,16057328,78673290,46735890,27568293,10267385,70792386,
    88375029,16380752,93968520,79682370,23972568,23268795,87382059,55027698,23879265,85290738,
    18536270,98526930,92905683,10635287,49385607,58697205,47689035,55860729,95823069,99658203,
    95096283,85087329,29376825,73720689,55086729,22658793,88035729,77903682,10356287,56825970,
    59562708,78763290,93820695,98396520,22968537,72098637,18652730,50965728,80279538,52806795,
    95236809,83579802,76902873,40356798,52685790,29875236,96823950,77298603,99365280,57052968,
    15076238,77382906,43057968,78207936,79372068,80298537,79206873,85793082,87023895,80857932,
    78302967,78623097,99820635,10376258,95630892,72367089,59867025,22869753,12368075,76723809,
    23658972,96385209,52068597,95082369,85328907,10368752,79326078,56582709,46507398,52679580,
    93256908,99062835,85730829,12083675,23976285,93862950,82075938],
   [45697028,18763592,40682975,19587326,12968357,47206598,17359862,30637985,38357960,33789506,
    13789625,16357982,30853679,48962075,42759608,40862957,19683572,30687953,40259678,19625873,
    40925867,49750268,46509278,48907625,16325897,37830695,37659380,47590628,17396852,17562983,
    38530697,47859602,46725980,30985367,15963278,17835296,46078592,49026758,13265987,39860537,
    40965782,42956708,12857936,38053697,35086379,12986357,47892560,15673298,83650298,49276508,
    30893765,49872065,45607892,17683295,17958362,48679025,38539607,15328679,48709652,63280976,
    18726935,35360978,40267958,37953806,16832975,42790658,47096825,45782960,17856329,39785306,
    15876932,38095376,12587639,37835690,36583907,19278356,46589072,19728635,46270895,42590768,
    49762058,12365798,48092657,45670928,42970658,13729865,46720958,45627908,80583629,16259387,
    48625907,46859270,39657830,18932657,45062987,16357829,48576290,12893765,46058792,66792830,
    37985603,88029536,13576892,39850367,69682073,46590278,12786593,15839276,39673850,38376950,
    13928567,35067983,13268759,45789206,83850269,15287963,15783629,47296085,42690875,38795360,
    47065892,46572908,85302896,18537692,47265908,18276395,18659732,17693582,39580736,13289657,
    47092685,49605278,13259768,38503769,42065897,16593287,45928706,18597632,39780653,16873259,
    30967853,40897652,39865037,19837265,16735298,48760295,45869027,42076589,13786592,46892057,
    49205867,40879265,42895760,86930528,37986053,35790836,49286750,39508376,45297608,17385926,
    17398625,86032589,15867293,38953607,42605978,75079238,36937850,13692857,68092763,66807932,
    16387952,48765920,40687592,12795836,35309687,47609528,16583729,38035976,40762598,18759362,
    17238659,42578906,37853096,48257906,35793680,12863975,15768329,39756803,16329587,83059628,
    12865937,47598026,47258960,16582937,49057628,19257638,19623587,47628905,13258679,13529876,
    62763809,19675832,15932786,17328695,18697235,17629538,16372859,67682039,13298576,45826790,
    13597826,83698025,49027856,36850379,12856379,18296357,49852760,85369280,12795368,47925608,
    69327680,12379865,37938065,13527689,13659728,35036879,13796285,40728695,33578069,47869052,
    83508296,12735968,15623798,39375680,47906825,18769325,42896075,40689257,70589372,18639572,
    17596832,42708695,12657938,63068297,40289675,12857369,30785693,68069237,42860579,83852960,
    40578926,39650783,49267058,12763895,47205689,17392568,18329756,12598376,19256873,47895062,
    18329675,38503697,72738905,33796508,13276589,80238596,49257068,18935672,37958306,83689502,
    88230569,48790265,18736952,85028639,49628057,19637852,40295768,15967832,15869732,13826795,
    46079528,13295867,18675329,19735628,16278935,35379860,69278036,19526378,40652789,19362758,
    19385627,15968732,17652938,17829365,18359627,16753289,13827965,46879520,13659872,49806257,
    48920756,36859307,42568709,36835079,15692738,48529067,82986035,82935806,16359872,42786905,
    12859637,49725860,82539680,49025876,49052768,13578296,17539682,40659278,15327896,38093567,
    30396785,13658927,13682795,39805367,19325678,16893275,17658293,35380679,16328579,12893576,
    48270659,36785039,17635928,36053798,40872596,48957260,12863795,15862739,13895672,93562709,
    48796025,15837629,16329785,35806937,46057289,60392867,17586329,49065827,35867930,17596382,
    13627958,13286597,13576982,12785936,46259087,16235978,17583296,82965830,49670582,18532769,
    17296358,19835726,33695078,96520739,38679530,45907628,85628390,12693758,18563279,18736259,
    13962587,16593782,13298765,38567903,17359286,39685037,12983675,38795036,15987623,13279658,
    13296578,19325876,16573289,78923075,83052698,18975362,17285936,19876352,30769358,38075693,
    33506879,39635807,45927680,18265973,66790283,37530986,37506938,15362879,19658372,48692570,
    17253689,13269875,16327598,13825769,78592073,42908765,19362587,42689057,60938267,49276085,
    16582397,15897326,79203857,15397862,17986532,33985076,18632597,17862935,63802967,30537896,
    16598237,19326875,18972635,80659832,46289075,47902586,13625879,12985763,70273859,38765093,
    15973286,16295873,18273956,19783265,37930586,33650978,86350289,39683507,15792863,97365290,
    15937268,48720596,40567298,73987502,30689753,15963872,13268795,75238970,75037928,63078692,
    79738205,40869275,13729568,67093826,39053768,70958372,70732895,18965327,67936280,12897365,
    45602879,15628973,39738650,80532986,12385679,68093726,19263857,62783960,13279586,13768952,
    80325689,33509678,66893207,36835907,30593786,13867295,80968352,49058276,40296857,15783926,
    17895362,66273089,66378290,73702895,16935827,69078632,30783569,19568273,19735682,37503689,
    82689035,16297385,82859306,62736890,15973862,40679258,49082675,35830697,47902685,38670935,
    17268539,36539087,35760839,72578930,99605237,39637058,42758069,83602985,18625739,19376582,
    35697803,79207538,49026578,63792860,12986537,17586932,60239867,12968735,85093682,12683975,
    12589367,37385069,36978305,88569032,63928760,47926085,47265890,47692058,36539870,48260579,
    30795638,45980726,49058267,15928637,83802596,49702586,33687509,40259687,39876503,75798230,
    46025879,15723896,60823697,16379258,13928675,19382576,60628379,62309867,19875623,49075628,
    39867503,13678295,18532976,62307896,36738509,80298635,17863259,62693807,47089526,16358792,
    72830795,16729538,40685927,15279386,13965782,48257960,18623975,62376980,13296875,19236758,
    42087596],
   [(0, 4129876530, 4319876520), (7888889, 5134987620, 6415987320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert18 : { r : Row // check r = true } := by
  have lo : side row18 0 = true := by decide +kernel
  have hi : side row18 1 = true := by decide +kernel
  refine ⟨row18, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group18 := [cert18.val]

private theorem group18_ok : group18.all check = true := by
  change (check cert18.val && true) = true
  rw [cert18.property]
  rfl

private def row19 : Row :=
  ⟨8, [0,1,4,5,6,7,8,9],
   [60157869,78109764,76897014,28497651,84075198,84917580,79681704,77914608,90864591,70469178,
    76140879,74861079,60579681,89708514,78471096,90561948,96950418,67690185,84097185,69860751,
    79746018,28156497,85981740,71497086,84850719,87941580,79874601,74709186,76480719,70746819,
    76794018,84809517,38407659,85789140,37684590,65179806,81705849,96980145,88014759,71608479,
    36709548,29187654,74801697,84508917,68691057,68019657,34759086,34987605,76719840,78704619,
    68671950,78610749,60571689,61785690,79870146,81940857,66051798,88495071,77846109,74768910,
    25917648,61890657,76807149,76781409,67159068,15401687,79814670,65016789,26498715,66870159,
    18650174,76798140,77896410,87954108,85709184,16745081,11065748,96801954,61589706,60561798,
    65071986,71879460,65089761,80158947,77849106,78401769,78109674,60759168,68750169,35649870,
    21485976,60615798,76194780,85471980,76710894,87815049,79674108,87510489,61067589,61970568,
    77481609,77984601,65876190,77419860,85740981,68960157,85407891,79087614,90491865,89758410,
    79681047,98695401,84798150,89105874,29867514,79167804,79410867,78609417,84158079,88190745,
    65017986,89148750,60186975,80789415,81584097,24789615,74089617,38047695,71648709,68619507,
    67958601,87198054,85174908,98516904,68795061,78016497,70817469,70478619,37086459,76104978,
    26481759,77981064,71406978,67605819,16718450,84790851,25761894,78149607,74179086,80945781,
    95046981,76104987,60159768,87084951,87859410,60689751,61576890,60768195,34875906,79176048,
    67906518,74768109,89471850,99480165,84705891,85410789,66701598,74689710,77608941,21598764,
    70917486,85918407,29617584,85098174,71048697,88059471,90658491,65901678,60165789,76079148,
    65879016,79164870,61790685,78714069,81980475,60678915,36845970,68796501,66190578,68057916,
    89507841,67658019,67986015,85087149,79408176,65701968,39846705,14871650,67065198,11547680,
    80957841,61809765,16075481,80759184,71094687,78460791,77196480,66509817,27185649,69056187,
    60189765,88075941,85987041,89805714,69650178,90941568,74891760,25467981,30964875,87184905,
    79871046,24675918,70678149,80814759,89450817,85719480,11865074,74016879,26791584,34690578,
    21954768,74810769,71670498,65190876,68659017,60968157,61956087,98569041,76804719,60675189,
    39480675,60581967,69107658,26875914,21759648,77108649,79741680,60615978,81489570,66758901,
    10658174,76947810,70147689,67195860,69067158,17146580,87154980,65619078,66851907,79718064,
    60795816,99456801,79476081,84187950,76078194,84985170,60917658,67815096,78109476,71498760,
    16015847,60876591,81745980,69750186,65968701,29486157,60175896,14657801,76079814,65071968,
    80584791,78160479,70468971,77869014,80154897,79614870,88541097,61679850,36475809,85840971,
    85871049,71604789,67680159,77168049,84109578,78047169,74897610,88401579,29156847,88951470,
    76014897,98491560,69150786,94896501,91849065,67150698,74608179,71798064,18746501,69017568,
    74106789,71709684,79804167,79840716,10148657,69570168,84510987,37085946,15647810,71976048,
    98419065,67619508,76048791,61756908,68915706,77698401,85174809,35870964,79614807,37068594,
    68675901,84581709,29815647,65091678,67018965,70987146,60957618,87094851,35967084,85187490,
    61596078,87491580,79860417,68910576,66187509,68769051,15478061,65067918,88170594,70698147,
    80971845,88159407,78601794,65791068,39586407,88091574,84958071,60519876,67096815,70196478,
    71098647,80895714,74871069,88470195,24871956,89457108,70487196,10876514,79716084,60578169,
    29478615,77046189,69015687,61860579,38754690,15017846,88740591,88947015,78794610,29175684,
    38746590,65780196,65987016,85807194,87148509,21496578,77614098,99814506,94590168,14780156,
    71460879,27615849,84791805,61987065,81574089,84708195,88907451,66015978,74796810,74108796,
    66901785,65617890,77410698,68176590,77061489,79807461,84718950,88597104,69105687,65061789,
    17804651,60891756,74019876,61069785,79876140,65076891,79706814,39807564,38609475,69867501,
    84805197,67150689,27689154,70789641,14708651,37069845,69178056,61895670,80984517,68961750,
    71497680,76871094,68051967,81478095,98096145,74108967,68571609,37054986,70981476,88450917,
    85079148,84185790,27914865,27865914,79061478,15480716,88745091,89784051,68976051,71876409,
    77468910,68579016,71087649,37598046,95460189,88045917,85410978,65860197,30847965,70476918,
    25849617,27691458,87504891,87418905,99158640,99618450,71490867,60978561,61570986,81578940,
    79140768,25198674,65018679,88179504,66089157,74186709,67509618,35674908,84589071,60158976,
    24917856,81470598,66791058,71697048,15780641,71987046,65908761,79174086,80851794,94950681,
    81958740,77849160,38469507,65601897,66815790,85014798,69601587,38659704,60179568,84871950,
    16701548,76170489,77891046,10567418,87910854,84718509,38604795,66091875,34590687,96089145,
    61807596,38597046,77619804,89087415,27961845,15804617,65670189,35879406,78970416,79741806,
    74609871,60716598,25687149,69067518,85879104,77649180,84981570,79706184,27958164,15476108,
    69506871,26547981,17654810,15478106,69805671,74980617,60671895,10781654,88104579,29875164,
    85741890,94805961,67918650,65907816,35780694,36590478,79840671,85074981,21857496,88947105,
    70967841,66859701,61750869,25614987,68901576,80754819,89714850,77814069,14608715,90941685,
    15061748,94508916,90945681,78064179,78746109,66180597,65710698,39854607,89580174,77819604,
    77104689,37095648,96810954,10865147,27951486,74789160,90186549,84807591],
   [78479510,26504978,25964087,29650847,71540987,19861457,28645709,78104579,26058479,67964018,
    26578904,24960587,26708495,60781649,19516478,20578964,71874059,27509684,29605478,26098547,
    29065784,68417906,15417689,29876405,77845109,18456179,67601498,28790456,26708954,50517896,
    18514697,77145089,20896574,27805964,25064978,67619048,27549860,17546981,17548916,26497850,
    15418796,25476098,64697108,16895147,20785964,29704856,24560789,19576481,18716549,27584609,
    18157496,60746891,27065948,60174869,88051496,28950476,28907564,79578104,70957841,14851769,
    29480765,20986754,24986507,28946705,74508719,28567094,29845076,66710498,16851947,29786450,
    27689045,55786091,71409587,51795680,20987564,24987650,95047916,20945687,69178604,29648057,
    24865790,66870419,28906475,19871546,11548967,58159670,28470965,15194678,28459607,60619748,
    20564978,28497506,58691057,51567890,27960854,59075681,24879605,26975480,50158697,20896457,
    28649075,27095846,16415798,25746089,25796048,56075891,29856074,24095867,26048759,24589760,
    67164908,81054698,57906518,69714608,18957614,77195480,51095678,20549678,59501786,16189547,
    25780946,51865079,75987014,19146758,20597648,50651879,15169487,17685491,24608795,67140689,
    58107965,20769485,18469751,24769805,25608947,57185906,56190587,27685904,79078514,19486175,
    78954071,29754860,19786154,26457980,61604897,79784501,19541867,25680479,24879650,17685149,
    84198056,25046879,26087954,27859604,77980145,26570498,70984157,50691578,61708964,27846509,
    29706584,28679540,15981467,25640798,27548609,75108974,27964580,75981047,66487109,74789051,
    29048567,16754918,24905768,17165894,20467598,77459810,28460579,20867945,26789054,20764895,
    50816957,28576049,27058964,70417958,15187694,68940176,66894701,89081645,59150687,86814950,
    55801967,56519807,28497560,20765849,27948560,20458679,70418759,26594708,20849765,85891604,
    71450798,26094857,58079165,56890517,86504189,56789015,16495178,18956174,29840657,64016978,
    14971568,15749681,29740568,20647598,25790864,84895016,77590814,77905481,27658490,56950178,
    16945187,28905647,29657408,20876594,14751896,69817406,74798510,20976548,24805976,29745608,
    28569470,51580697,84508691,29745680,90794165,60674891,27694508,18615479,24976058,29654870,
    27984605,61407689,24609875,29078645,25049768,28970645,26489705,28590647,25648907,75480971,
    84568190,66104798,78597041,51790586,24950678,79574108,24859067,28965047,29876054,24756980,
    29548706,24608759,68971460,25948670,28594670,24709658,78451097,56109578,15486719,58579016,
    25607498,29460857,26574809,14965817,19765148,55681790,20486795,27568049,77105984,24865709,
    60187469,19715486,77198450,78150794,15861974,74810795,75140987,25089467,28759046,27508496,
    11657948,18476951,58015967,28609547,28795604,64076918,57156908,27890465,18617945,26854790,
    19867514,25079864,26490785,26048957,28059647,64689170,29806547,24867950,60476198,28549760,
    80418965,61046897,17956814,27546890,25879064,71045978,15647819,70857914,20975486,27084965,
    64160897,79504178,77901584,24598076,71457098,29076548,19167548,89184056,25498670,75794108,
    24896075,27548690,28590746,81658094,85148096,27895640,14195786,19814567,24809657,79574081,
    27056498,15689471,17918654,61974806,20479658,20865479,86094185,69746018,16897451,26087495,
    18947651,15418967,16974581,28967450,29674085,27569048,68701649,26980457,29764508,24965780,
    77958140,28690574,16798514,20586974,81945860,18659417,78951074,24790685,70754981,29057468,
    24786095,20649785,88940516,24069857,79184750,69417068,25086749,58795160,88091654,27485609,
    24980576,68910647,85649810,26805497,61649078,99465017,25870469,84981560,55876901,85096481,
    64671809,19684517,24907865,50859167,26540987,55907681,70857491,20498657,29056487,24587906,
    11547869,78549071,28604759,25804796,25789460,78759104,79054817,14156798,28046759,59578160,
    26475890,74108759,16547918,24856079,15479186,29804675,20759684,26059748,28904576,28067594,
    24756908,69047168,20496587,84968051,29658704,70159874,70495871,79817540,89086541,66789401,
    56581079,70957418,14976815,28764905,25409768,89610485,25608794,16951874,75819470,14965718,
    61069784,89108465,85419086,26540879,16847195,85491086,20794658,20546789,20948675,25869047,
    68407196,14857169,58067915,14756891,78049571,29465708,71748590,55618709,19684751,20785649,
    24658097,69168047,11874596,28675094,56589710,19185476,69687401,71894057,20976485,58509167,
    17195468,29870564,15691487,15869417,74580197,14186579,75798014,64960781,71085794,29604857,
    77984501,74715089,24687095,28764509,28609754,25760489,55067981,56850197,61974608,74095178,
    71407895,70594781,89146508,50759168,50569871,25670984,90497156,91409657,28754960,70749581,
    26047859,20678594,25498760,70147985,50165978,68740196,84986105,67064891,16548197,74780591,
    20958647,85180496,88095416,25670498,20748569,24860975,27068594,89165408,20856497,26048795,
    78041579,86908145,58195670,14679185,27654809,94019576,26459870,24960875,14769851,29854760,
    69801467,15914768,78109745,81608954,18719564,89804561,17548691,25768904,24596780,28064957,
    79540781,17569418,79780415,29408567,60648179,77518940,99750641,28605974,56579180,28507964,
    57910685,81809654,61947068,11984756,18657914,95416970,19746851,18974615,77951408,69780641,
    25709486,66894071,88541960,18159467,80684195,79517804,26095784,29086457,27946850,78405719,
    29607584,24568097,16571489,75809741,88410956,71548097,16579418,94519670,56890751,64079816,
    29087564,89506814,64081697,16487159,28754096,79180547,99615047,90954761,94750961,18491765,
    90916547,26479058,50651798,81089456,91756409,61746098,81986054,70941857,24705986,19564187,
    61098746,28705946,14875196,84165809,27684059,71509847,91564709,25687409,96419750,27506849],
   [(0, 3129876540, 2319876540), (1, 2139876540, 1329876540), (9, 2391456780, 2409876531), (10, 2049876531, 2419876530), (90, 3129876450, 2319876450), (100, 2049876351, 2419876350), (900, 3129875640, 2319875640), (1000, 2049873651, 2419873650), (9000, 3129867540, 2319867540), (10000, 2049837651, 2419837650), (90000, 3129786540, 2319786540), (100000, 2049387651, 2419387650), (900000, 3128976540, 2318976540), (1000000, 2043987651, 2413987650), (6888889, 3042987651, 5314987620), (6888890, 3142567890, 9324087651), (6888899, 2134987650, 2413987650), (6888989, 9134567820, 9324871560), (6889889, 8134567920, 9324875160), (6898889, 7134568920, 9324857160), (6988889, 6134578920, 9324587160), (7888889, 2134098765, 5413987620), (7888898, 3042567891, 9416873052), (7888979, 6132987540, 2419765830), (7889789, 7132986405, 5420879361), (7897889, 8132974065, 5420893761), (7978889, 9132840765, 5420938761), (8788889, 2139408765, 5420398761), (8878889, 2139840765, 5420938761), (8887889, 2139874065, 5420983761), (8888789, 2139876405, 5420987361), (8888879, 2139876540, 2419876530), (8888888, 3045678921, 9418765302), (8888889, 3145678920, 9428765130), (9000000, 3021987654, 2301987654), (9000001, 3125987604, 1402987653), (9000010, 3125987640, 2315987640), (9000100, 3126987540, 2316987540), (9001000, 3127986540, 2317986540), (9010000, 3128976540, 2318976540), (9100000, 3129876540, 2319876540), (9688889, 6135478920, 9325487160)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert19 : { r : Row // check r = true } := by
  have lo : side row19 0 = true := by decide +kernel
  have hi : side row19 1 = true := by decide +kernel
  refine ⟨row19, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group19 := [cert19.val]

private theorem group19_ok : group19.all check = true := by
  change (check cert19.val && true) = true
  rw [cert19.property]
  rfl

private def row20 : Row :=
  ⟨8, [0,2,4,5,6,7,8,9],
   [60782695,66085279,62659807,68056729,65690827,62068579,77920648,87849205,18056274,67082965,
    62965807,46085947,67925860,68209576,98046952,94825690,77089264,69057826,67825069,95094682,
    72094687,65068297,48049657,27586429,66802957,68027569,70942687,99850462,78926740,87852049,
    74690782,92968540,77620948,94695280,62980657,72409786,99045682,70986274,72869047,70478962,
    78497260,68250976,92854690,79274680,88974052,10628547,60562798,60697852,94582690,90624985,
    78672094,62850697,90452986,70842679,95468092,96248095,60278569,66782509,89824705,74892670,
    60726859,96580492,68029765,12507648,95624098,69586207,44978605,89587024,80248975,82598047,
    82057984,96254809,88270549,62905687,76927048,78694207,70674892,78290647,92609854,69502867,
    67809625,88572490,77246098,47804659,94569082,79420678,72740968,74892607,72496078,82054978,
    98406952,62069857,62607859,65269087,66250987,74609278,76078924,98059426,96840952,98240956,
    74927860,66759802,69682075,18506472,70647289,62865079,87809254,88247059,70794826,49457608,
    69627805,80582974,95082496,72069478,44986507,78967240,78462970,79270648,29586472,96805294,
    67956028,78269470,82798405,99824056,67806295,82495780,85728049,76872490,60286957,46095784,
    90692845,45864790,84982057,65826970,77426809,82587409,72846790,27984265,70786924,65678029,
    79872604,25698742,74627908,62796058,66980572,79246708,94908256,65798260,60582679,29287645,
    94208569,66780295,66028597,65807926,87985420,69678502,70492867,72487096,72789460,10478526,
    66792805,60975826,94029685,90594682,88259704,67502986,67895062,15048627,77486290,47496805,
    79208764,95948062,66850297,80574829,67680259,15472860,79467208,84025798,74970286,68690257,
    74207896,72068947,95609824,87408295,78209467,65207968,62698705,70928467,60279586,69628057,
    84278509,22865974,95609284,65802697,77948620,95426809,69682507,65069827,76278940,95289460,
    17406582,72906748,98529460,65620879,60862597,62680957,65829706,99640528,49486057,67806592,
    76890724,87820459,78769402,68692750,90849652,92854096,78094276,29264758,77042869,66278095,
    72648907,98462905,24596872,84897025,15027684,96948025,77689420,98609452,68960275,79274068,
    92480965,74067892,66580279,60279865,67295806,62869507,60829567,60659782,92496085,72478690,
    76084792,88052497,79048762,92608945,95290846,65760829,87504298,94560289,69285067,84708259,
    62579806,18062574,90846529,17682054,89785240,70924678,89874250,60968527,65298670,89485702,
    78942760,74290687,80498725,49476580,69205678,72687940,29458267,96258409,67569208,80247859,
    15460872,16072854,74789260,70762489,94096258,70748926,87205984,99524860,94058269,89874025,
    99456082,94680529,67562809,96029854,79248067,79462708,72489760,76478902,76427098,76290748,
    99285640,98452690,66087952,69768025,62785609,68790562,82075849,77068942,96089452,17268054,
    88549702,68792056,80257498,95649082,99028465,15026784,70489267,62067598,96509824,70846972,
    77492608,29826547,72098746,78690724,62076958,77946208,78764902,69752806,44860579,87208459,
    70897462,70869427,68076925,60296875,88024579,74976028,90946582,74628097,49047685,69765280,
    70894276,65268079,89057248,94526980,80845972,10628754,72647890,89742058,95904682,99562480,
    28762459,74786209,68260597,62759860,78964270,62967805,88974205,95408962,60296758,95286094,
    76204897,95842690,70294678,99458602,60785269,72974068,82480795,74709268,98240596,66850279,
    65807269,74268790,76794082,77624890,77468920,76470928,18607542,76947820,17548602,60586729,
    90462859,74280976,70896724,80724589,99084265,17584602,65820967,69805762,99506482,67960528,
    67695028,72079684,74608792,74706928,79204687,78976420,66057289,72908647,69578260,68056792,
    89248507,60275689,95982460,69520687,67598026,99426850,96245908,68596027,78764290,78607492,
    88954702,70968724,74876920,62698507,88405297,68207965,10276854,72607948,26429578,25768294,
    60967825,15680274,76982740,77892064,66285097,92804569,89870245,92548096,98294560,99052648,
    40968574,76042879,72746089,78679420,98256940,72698074,72046978,66597802,80524789,72640789,
    66582790,76874920,84752098,85497820,96082954,62850679,90982654,76249078,76247890,96409582,
    88759024,70692478,72867490,82485970,60586792,76048927,12864570,72708649,95409826,69802657,
    15084726,79476820,79742086,94209856,74906287,68725960,98650294,70726498,60682597,18064527,
    68657029,68796025,16085274,69567820,88592407,67605298,72904786,72978406,82879450,67985062,
    77064928,70789642,76079248,99820564,62059687,92890465,60867952,22548697,68025697,76087249,
    68075269,68520769,60765892,78496072,69872065,17056284,79427806,99204586,84958207,82487059,
    77960824,87082495,48945607,72874906,24265879,72684907,74289607,88794502,69758026,78740926,
    77894062,96409825,80429785,99586402,67852690,77892460,78794206,65908276,18462705,48064795,
    25786294,78794620,80872549,60268957,65976082,88250479,77924680,90942685,72067849,85794028,
    89528470,60758269,76824079,65267908,49805476,60295687,26972845,22964785,45980467,27245986,
    79674028,68206759,69752608,84725980,69650872,88950274,18540672,77062894,79682407,77268904,
    85024879,14865702,22987465,18247650,26542978,87985402,70629847,79786240,85847290,98096452,
    65792086,96289045,60598726,24872596,88025974,88957204,72876094,45604978,82904857,76798042,
    24698275,76294078,98296450,70674928,77890426,17804562,82409857,87820549,26725984,87540298,
    70278649,24672598,15670284,99608452,18726450,70287469,24267859],
   [34598706,17456982,18674952,35497860,30567498,68462097,15284796,35809746,35986704,19652874,
    52890576,74590278,34850679,60674892,74592087,35607489,56259870,69708246,17928654,38750946,
    36097854,38569470,37650498,57905628,30768954,38479065,39670548,18945267,16954782,52708695,
    36947850,38975460,30856974,77289540,56892075,35046789,14852976,64207968,30594768,90657294,
    39745068,37094856,34768509,12798546,35069748,37659084,59056872,34970865,52970658,77842905,
    37468509,70925478,62680479,35807496,79725084,77582904,39856470,62408697,35704968,15468927,
    38695047,37056948,16827954,34967508,55970826,12547968,86982045,50875692,62804769,16829745,
    94069527,52685790,79047258,38690745,38504679,57096582,17964852,68094627,30586749,60796824,
    56790582,30574896,30984567,14786529,36750849,15498672,39576048,62980467,36987504,37850469,
    12875649,30497685,39056748,85924068,35680749,50968752,56520978,14895267,18752649,18576924,
    37498056,69802467,14965287,37506498,16785492,39847506,19728564,39754806,16859472,70279485,
    18524796,34678905,36947058,38705469,16729854,55972608,39508476,15629784,36704985,37509648,
    36795048,30789564,15294768,38750694,69682047,37609854,37465890,15279684,17269854,79570428,
    36849750,79870524,16247859,50289675,62697840,38067549,38946507,36574089,68406279,36857904,
    15692784,35680974,67902846,38705694,60429876,56907528,38490567,19526847,62748069,38560974,
    35690478,37069845,68026497,12856947,64906278,52597086,39540876,37568490,36854970,12974685,
    34805769,19786452,18759246,35704896,35746098,85980246,38960574,35096874,15497628,15726849,
    72748905,17698452,35768049,68602497,34956807,35894067,18495726,68420697,60498267,30745896,
    38546790,39570486,14659782,34789506,17268549,52870695,14576982,69870264,64798602,12654987,
    37549086,38470956,37054896,18546279,38946750,35679480,36495087,15824967,39687054,37894506,
    19487562,50296758,82065948,12754896,52507689,35674908,36950874,30548769,30468597,38049576,
    35970846,52789605,67698204,17694852,37658940,39867504,66204789,64280967,35074869,35079486,
    35098746,64978026,66279804,30564789,60428796,12796854,39504768,37506984,16492578,60286794,
    34695708,72059487,57206895,30769854,66042789,36897045,18476259,52659078,38670594,34705986,
    36475098,67604289,39507468,66920487,12945678,37089456,55092786,35869074,34795680,95964720,
    62986074,35097468,17926548,38569047,14528796,66790824,18694527,39068574,66478209,38769540,
    36947085,64692780,17654829,38597046,14972856,75874092,30894576,69824076,79485720,36549708,
    38095674,37958064,64928067,77428905,36874950,12765489,35698470,36970548,18749562,36849570,
    37905468,35704869,34967085,36978054,14685927,15467298,19867254,78942750,34507689,52769058,
    62046978,14527986,39586740,38476905,64079682,39084756,38495760,79204587,70945728,15698274,
    39067485,14827569,89206845,35678094,64826079,38950467,16524879,72759480,50589276,15924786,
    30987654,15479268,18452769,67249680,18269754,15248976,12589476,37409586,18547629,34687095,
    64687029,18952476,79074528,38974506,39850746,12674589,37058694,38075496,60982764,50925876,
    60467829,19527486,14562978,34756890,39508746,16975824,39608754,16582947,36850749,64976820,
    12857496,12685974,69068247,19548267,70789245,12487956,80429658,36907584,19672584,14568297,
    67862049,12569874,74890752,69864027,77042598,30548976,16852479,38046975,14589267,59025876,
    35049687,38756094,37946805,14657289,17982456,64860279,19452687,18295476,50267958,14978562,
    79450287,59576820,18967452,38057496,12697584,36548097,14765298,17564892,19658274,62049867,
    18954762,39476508,36084975,17529684,15428769,15648792,78594270,68947602,75924708,15472698,
    34589670,34650897,17695824,15689247,39678450,12476859,12769584,15796482,38904567,37489560,
    36857049,18754692,14982765,12754968,99047625,36709584,35904687,35047698,60649782,19628475,
    30965847,12864975,17954682,56087529,67894602,16298547,17254689,15642879,60462879,74058927,
    12796458,66798042,79705248,38476509,67968240,56597208,35486709,39705846,37680549,17246598,
    12496785,38704956,37045689,35879046,34970685,19864725,12874965,62067984,79287405,58672509,
    58925760,38569704,38549076,19862547,36485970,64782690,12795684,75289047,19285647,37568094,
    18476952,17685294,89582406,30896574,72078945,85682049,30546987,60796482,30564978,30847695,
    66978402,15647928,37056894,15672498,36957048,50789526,34057896,37985064,12569748,38754069,
    37584906,15276498,60486792,14952786,17459826,72574890,60764829,14769528,60824697,36908574,
    39458670,36850497,64702689,68469027,64206879,79254780,69806427,69264078,82459860,69480267,
    68049267,38547690,68076429,64029768,30845679,64829076,56280759,75497208,74529870,57650928,
    68064729,78957420,17482695,68962704,75790284,36945078,36598704,17496258,14625987,82864059,
    39750486,74709825,35649870,60697248,15476928,77258904,34869750,37846509,30965487,78729405,
    66084279,37508469,66247980,70875924,69408672,17846529,52569780,14258679,12987546,79425870,
    68267094,19526874,58975206,15486297,37480569,15867492,36578049,34587906,66470298,17562849,
    30785496,67946082,39478056,12476895,52506798,72704985,66728094,38697540,55267098,39467508,
    12465798,57956820,16579824,35890764,39458067,68690274,78790245,18259746,12547869,78905724,
    36498705,77204859,18257469,70478592,96402975,68270946,80825496,59827056,16782954,14987652,
    99045726,56892507,34095768,12695487,86024985,68042796],
   [(0, 2139876540971865432016987543209738654210863975421075398642100000000000634789521000000000003198765420, 1239876540981765432039287654109837654210873965421076398542100000000000543987621000000000001398765420), (7888889, 2041987653, 5314987620), (7888890, 4231987650, 3421987650), (7888899, 4132987650, 3412987650), (7888989, 6134987520, 7416983520), (7889889, 7134986520, 5419768320), (7898889, 8134976520, 5419786320), (7988889, 9134876520, 5419876320), (8888889, 4139876520, 3419876520), (9788889, 9138476520, 5418976320)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert20 : { r : Row // check r = true } := by
  have lo : side row20 0 = true := by decide +kernel
  have hi : side row20 1 = true := by decide +kernel
  refine ⟨row20, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group20 := [cert20.val]

private theorem group20_ok : group20.all check = true := by
  change (check cert20.val && true) = true
  rw [cert20.property]
  rfl

private def row21 : Row :=
  ⟨8, [0,3,4,5,6,7,8,9],
   [13408576,60379658,65360978,68607953,54697580,57580469,73068947,59587064,23894576,57409586,
    79867403,18745063,69375068,66735908,29576483,84378509,58064975,55874609,50854976,78964370,
    57459860,66789503,70974638,57098645,79730648,69065387,78796403,76870349,67936805,70974386,
    65639078,85094387,65678093,54978650,58460795,67953680,57895046,85983704,78936470,67809365,
    77690483,76340987,28547693,98403695,76947038,63780596,58406975,66097538,79843706,66790358,
    85439780,99530684,60538976,70764398,66530897,59478056,65789036,79748603,63905687,83059874,
    76480739,77630489,17340658,89784035,55470896,87054983,63950678,80437598,89870543,59670854,
    65096783,57809465,60985367,77396048,96904358,14758603,68756093,80735849,77360489,74038697,
    69630578,84798350,70389674,76398704,57480569,66578093,83075849,54805679,63976580,60368795,
    83548970,96893540,63568097,24653879,73908764,78794036,80843579,66053879,83705948,89705843,
    69385706,89374580,55680749,60879365,70784963,83704985,54679580,84570983,78037694,68379560,
    88057439,74067893,74073968,79364087,98436590,56978045,83854709,65970683,98460935,88734509,
    54579086,56845970,79603748,77938640,70347968,77904863,85304987,63065897,69053768,93980465,
    87045983,94369850,66307958,55794806,73097648,68675903,54057689,57468059,60769385,58945706,
    63906587,60657938,73487960,60538796,23765489,18657430,57580946,70836947,67058396,55846097,
    59704856,80847395,68563907,79437068,50547986,74763890,83459807,65786390,80597384,93596084,
    67506389,66793580,73647809,65037869,70376894,54870695,68753960,85738904,79638704,89735084,
    77469038,85974038,88594370,83587094,80485937,65369078,25934768,84987035,74690738,70637489,
    60679358,74703986,87053849,50695478,73687490,88409753,89078435,69680735,50958467,77896034,
    57054698,68367905,85498073,70368749,68903675,84035789,65093678,57594680,84350987,13604758,
    85309748,73879640,77693048,99506348,78049736,83745098,28975643,69068537,83597804,68659370,
    85740398,59547860,56804597,68350796,87094385,95934608,78604379,87389405,76378940,85984730,
    65039786,83580479,57954068,74873960,77648390,66890735,83984705,99548630,99435806,67980365,
    87349508,63765908,54560798,87409835,70896473,55469807,88730549,65389067,89483570,88034795,
    68076935,89538407,50587649,76407389,77689403,74603798,79376048,78973046,80973854,63579086,
    80483597,87083459,80398457,70634897,78760943,84570398,95930864,68359607,70869347,50978456,
    29536487,50598467,23795684,63678095,68503769,66305798,59568047,28357649,78739046,77846093,
    54675890,60953867,95380946,59067845,60567938,83549708,96854930,89578430,68395607,50768459,
    88394075,65378690,74736890,84597038,70436978,85308974,83840975,87358049,73986074,65039687,
    73840967,76039487,74397608,57509684,89584307,56987450,79634078,65906783,56785904,70498763,
    79038467,54068759,63609587,68693057,60689357,25684739,85487309,26945378,88349507,69035678,
    26497583,80589743,94395680,87850394,84973805,67935086,63560978,83854097,50697584,76048973,
    68379506,80859473,65908367,74873096,77089346,67869053,55804769,60937865,77389604,60675938,
    99480653,80794835,79360847,80574398,69076358,85073498,77960384,73940876,66905837,63850796,
    83850479,87358409,58075694,85948073,63689507,24867539,67093658,87034958,18634057,73879604,
    17605843,76084379,60795683,84937850,58067954,67653890,67836590,67809536,77439608,55847609,
    16743850,76047893,85709483,65807936,66573890,83058497,66503987,74089673,65398760,73086497,
    80473589,76734089,76837094,54806975,78470369,99348065,58095746,84308597,60385697,83475980,
    96905483,88354790,60593687,50984675,99056843,69368570,80835749,84708953,88057493,84897503,
    89453078,80597843,78694307,68936750,88035497,10457836,79403867,85479380,87435809,76403798,
    68930657,76903487,87039458,66395087,67693805,70397486,89730485,66978503,78306479,79834607,
    70346897,68537906,74869730,70963784,93548906,85703894,69380765,74670389,27896543,88549370,
    54857096,63685790,14058763,88370495,60685739,70384976,26579384,77489306,65089367,10865347,
    59804657,84379850,87584903,68079563,58049657,65398607,60865793,78947603,16745038,56097458,
    74893607,59850647,85847039,60836597,65679380,50874596,98954603,79307486,15437860,85803794,
    60793586,67958603,83598407,70463987,88974305,74967803,69506837,93604859,14736580,89875043,
    89853470,54095876,89804537,58764905,84958370,26854739,74607398,84397085,80439785,77094638,
    67390568,27589463,18734560,60856793,69865037,77803946,15438076,87893450,23954867,66590837,
    66780935,15047368,50495687,79806473,73406789,95843609,78093674,17685403,63590786,59048675,
    73069487,66908357,80479835,69638057,84893057,56584970,63097685,70678349,70973864,70793846,
    80948735,65907386,69708356,68539067,63789560,74876903,83504798,63958076,84578039,29574863,
    65097836,26935847,77036489,60596783,76379084,60593876,74986370,10836574,65079368,65807369,
    84983570,93860954,70478639,66390758,16807354,87983405,83985407,88497035,84870359,67938506,
    89043785,55890674,66087935,94635809,85940873,16784053,18360754,57496805,76740389,68356790,
    73097486,24759638,78946073,76940738,57450968,70643987,58760945,16350748,78467930,65978306,
    77630948,54869075,85470398,77046938,79063874,28659473,25467893,14587036,63768590,79304768,
    57596840,13740586,96890543,89038457,69563087,54085976,54076985,54507896,89470583,56957804,
    23756849,16457308,60387965,84785309,17580364],
   [45986704,68649037,13568794,64690387,69437860,47058694,59357806,48704596,48460957,46789045,
    69064837,70837954,70543789,47085649,40845769,46704859,14367895,14359687,79874503,67834906,
    47569408,68479063,49658740,40584796,45698704,46807495,55697038,58079365,40749865,16597438,
    47096485,40764958,49705684,48574096,50697853,45867490,49476085,44705689,48940675,17398546,
    18594673,69436780,40967485,74578903,14367598,45860749,48946705,47068459,15879643,53790856,
    46487590,40649758,80954836,40478695,14568379,13754698,48409765,48659704,47865940,19785436,
    75947038,19435687,18964357,18654397,55683790,68079643,63890647,46740985,78305479,48596074,
    13947586,13695874,18796534,58065379,50569837,44069578,68697043,50653879,45874906,63804967,
    17486935,49705864,44708695,49046875,64738906,18946357,74735098,53698057,40864597,68390467,
    48456709,14368759,13456978,49760584,47469058,66079348,49607845,44780695,45948670,17349586,
    19435876,45978406,55709368,49564708,13684759,18735496,40894675,46597840,15846379,46459870,
    45674980,46498570,48470596,66743908,17394568,69043687,73945807,64907386,47450986,17649385,
    40475869,45674098,47546809,70458793,46754089,60947368,44590678,59578036,58397056,40698475,
    97960435,63904876,44987506,14396785,19843675,46580974,40976584,79478305,49874065,66870934,
    48457069,46759084,45874609,79354078,75078439,73075849,63769480,57036895,15946783,64638790,
    17549368,19834756,13478965,40867459,16895347,58539706,18957346,77045893,68904637,16945837,
    16893574,48049756,46947580,73908754,60379864,46748950,47056849,68764903,59683570,15793846,
    49805746,47846905,14538769,67684390,70574389,49704658,13675984,49047856,84508639,56897350,
    48065974,18967543,15469378,63679408,66748039,40974685,58053967,14657938,19546738,19584367,
    19578346,17436859,15473968,74893705,56908375,46784905,49604578,16495738,14378956,46897405,
    68369047,45809674,47084569,18463579,44987065,63794068,15974386,53069857,16574893,48950674,
    63468709,17386594,44980675,49407586,18673459,63480796,13954687,66309487,40748956,70473598,
    60678493,75348970,46805974,16859437,47045986,47485069,45407896,14869573,18465739,64768309,
    15736894,49670548,15763489,16539784,53059768,16879453,67890436,75870493,14593867,44670589,
    49708645,48097465,40459768,67069483,19543678,47490586,47486095,48694075,49407658,17859346,
    48069475,49745806,53856907,55083679,14739658,44806975,15698437,86803459,15983476,16753984,
    46495807,79470358,70379845,44856970,19857436,63798460,14356987,15637489,15483697,49758460,
    60467398,64093687,17894365,60948637,18753469,67840693,45964708,56937850,77589430,74873590,
    64609378,44690857,49845670,19458763,40495687,17956438,75740389,15437689,47506984,44075896,
    47459680,17896354,49785460,18359746,15978463,46984705,16795843,44807659,48675940,13975468,
    16784593,13768549,94035769,19367548,19487356,63074689,80536894,74385970,70487935,57380569,
    14658973,40574968,44968705,45608749,13968745,16783459,56075983,49586470,85834069,16437958,
    14756938,48475609,60436987,14659837,48745609,83809645,18674359,18643597,17843659,59036578,
    73589047,74305789,63498670,67839064,74350879,19647583,45089476,74570938,46940587,48045769,
    45849607,19784635,44698570,79537048,16987543,47659840,85098643,18439657,46478095,46849750,
    13845769,49547086,70394758,18375946,49057468,16498735,64708693,17543869,47096584,46809457,
    70748935,13649857,66098347,48904675,49074658,46957048,53085967,48794065,60796348,16758943,
    17934856,83568409,13584697,13746859,77305894,17683549,78593407,46078495,70359478,49807456,
    17869453,47584906,40597468,15387649,17958436,64360897,19364857,18745369,16453879,19476583,
    70793458,74735980,15396478,79358704,46840597,64607839,75480973,19473685,60789463,77085439,
    60934687,13976845,13985764,14936758,15984673,13987465,48764059,75894037,94396507,80849356,
    15638479,18639754,84503896,15879436,14837695,69863407,64386790,17369845,19846537,14589736,
    15743698,13768945,15947863,17643985,63096487,19735468,73079584,44076958,53086759,68049367,
    60476389,18357964,64768093,18943567,16985473,79087354,67693840,78973540,63078946,17346589,
    15873649,79054387,78937504,49084675,75074983,69346087,40457689,59506873,18369745,16859743,
    64693780,14379865,60679843,73754890,45408697,44975086,69364780,16945378,49065748,16594783,
    89836405,17698543,45706849,68340697,13596748,17834569,49054876,14968357,86345809,47086945,
    64086793,93695407,64879360,80986543,13457896,18563947,73570894,68936470,73740958,45794608,
    17569384,19463587,17938465,44098567,70895374,40958746,45867940,66734098,77948305,79807543,
    66984037,74037958,49740865,77089435,15493867,48704965,66430789,47465980,18497635,60698374,
    53798506,67904368,16789435,74980357,89658304,47809546,89854036,19657438,15846793,17856943,
    44058769,84096835,77049538,60738469,50387569,79358047,68470693,60789436,45967840,60978634,
    19873465,95439607,70789354,50389567,69607483,68930764,63069874,58097653,73074895,18746953,
    73098475,97596403,17934586,64369087,16534798,99503467,16735948,13579648,64783906,63067948,
    19753846,79403758,56587093,64706983,19836457,49047685,56893750,79350784,40854967,66893047,
    96347059,13974856,16954873,77905348,99637450,75847309,44958067,64760983,66308947,73407985,
    16473985,53596807,69847630,17396485,70984573,78509734,13597486,99470653,79437085,86540893,
    53706859,77485309,83465890,68964073,13847569,80985436,49740658,69076483,60897463,73540879,
    64673098,16938457,77985340,64763089,99405376,64089673,79358740,83698540,49570684,45907846,
    17934658,79540783,68073649,70375948,18537496,88356094,83408965,70983745,79734085,64376098,
    79785340,73047589,56359078,44587096,77984305,93459607,60479836,60948763,14368795,89605483,
    88045639,74970853,85086934,85630984,70475389,67364908,66430897,63648097,79805347,99340765,
    16347598,64876930,74735890,60438769,88903546,85694830,60794683,70897435,69480763,67468930,
    79457308,13679854,83098564,66874309,86435089,84386059,68940367,58957630,90975436,83456089,
    86895430,73089745,73470985,90937645,89354806,75430798,79845703,60893647,89683054,55389076,
    68947036,97543609,88639045,77098354,16458739,89406835,57608935,66834709,99306574,69630748,
    69083674,99740365,99673540,75790834],
   [(0, 2019876543, 1209876543), (788889, 7135689420, 9413587620), (7888889, 2031987654, 9213087654), (7888890, 2041987653, 4321987650), (7888899, 6123098754, 5321987604), (7888900, 5231987640, 5421987630), (7888909, 5132987640, 5412987630), (7888989, 7123098654, 6321987054), (7888990, 9231567840, 9421876350), (7888999, 6132987540, 4329765810), (7889089, 6135987420, 6415987320), (7889889, 8123097654, 7321980654), (7889890, 8231567940, 9421873650), (7889899, 7132986540, 4329768510), (7889989, 7135986420, 5419768320), (7890889, 7136895420, 9415873620), (7898889, 9123087654, 8321907654), (7898890, 7231568940, 9421837650), (7898899, 8132976540, 4329786510), (7898989, 8135976420, 5419786320), (7899889, 9136758420, 9417863520), (7908889, 7136859420, 9415837620), (7988889, 2130987654, 9321087654), (7988890, 6231578940, 9421387650), (7988899, 9132876540, 4329876510), (7988989, 9135876420, 5419876320), (7989889, 9136578420, 9418763520), (7998889, 8136579420, 9418736520), (8088889, 7136589420, 9415387620), (8798889, 9032187654, 4320987651), (8888889, 2130987654, 1320987654), (8888890, 1234567890, 9418765203), (8888898, 2034567891, 9410876532), (8888899, 2139876540, 1329876540), (8888979, 9124567830, 9320876451), (8888988, 2394567801, 9408765321), (8888989, 5139876420, 5419876320), (8889789, 6129875304, 4320986751), (8889798, 6039875241, 4318769250), (8889889, 9135678420, 9418763520), (8897889, 7129863054, 4320978651), (8898889, 8135679420, 9418736520), (8978889, 8129730654, 4320897651), (8988889, 7135689420, 9418376520), (9788889, 9128307654, 4318976520), (9788890, 1238976540, 8329176540), (9788899, 9138276540, 4328976510), (9788989, 9138576420, 5418976320), (9789889, 9135678420, 9417863520), (9798889, 8135679420, 9417836520), (9888889, 6135789420, 9413876520), (9888898, 2139876540, 1329876540), (9888979, 2135987460, 1325987460), (9889789, 9134678520, 9415873620), (9897889, 9135786420, 9416837520), (9978889, 8135769420, 9417386520)]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def cert21 : { r : Row // check r = true } := by
  have lo : side row21 0 = true := by decide +kernel
  have hi : side row21 1 = true := by decide +kernel
  refine ⟨row21, ?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨lo, hi⟩

private def group21 := [cert21.val]

private theorem group21_ok : group21.all check = true := by
  change (check cert21.val && true) = true
  rw [cert21.property]
  rfl

private theorem joinChecks {xs ys : List Row} (hx : xs.all check = true)
    (hy : ys.all check = true) : (xs ++ ys).all check = true := by
  rw [List.all_append, hx, hy]; rfl

private def rows : List Row :=
  ((((group1 ++ group2) ++ (group3 ++ (group4 ++ group5))) ++ ((group6 ++ group7) ++ (group8 ++ (group9 ++ group10)))) ++ (((group11 ++ group12) ++ (group13 ++ (group14 ++ group15))) ++ ((group16 ++ (group17 ++ group18)) ++ (group19 ++ (group20 ++ group21)))))

private theorem checked : rows.all check = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks group1_ok group2_ok) (joinChecks group3_ok (joinChecks group4_ok group5_ok))) (joinChecks (joinChecks group6_ok group7_ok) (joinChecks group8_ok (joinChecks group9_ok group10_ok)))) (joinChecks (joinChecks (joinChecks group11_ok group12_ok) (joinChecks group13_ok (joinChecks group14_ok group15_ok))) (joinChecks (joinChecks group16_ok (joinChecks group17_ok group18_ok)) (joinChecks group19_ok (joinChecks group20_ok group21_ok)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem labels : rows.map (fun r => (r.lead,r.ds)) = schedule := by
  decide +kernel

theorem strong (N : ℕ) (hN : 10^10 ≤ N) (hp : IsPandigital N)
    (hsize : (insert 9 (lowSet N)).card ≤ 7)
    (ht : N / top % 10 ∈ leads) (hz : zeroCase (lowSet N)) :
    ∃ m, IsPandigital m ∧ m < 10^10 ∧ IsPandigital (N+m) :=
  assemble rows checked labels N hN hp hsize ht hz

end ZeroEight

open ZeroEight in
theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H3_R1.H3 := by
  intro N hN _ hp h
  obtain ⟨hcard,hz⟩ := h
  apply strong N hN hp
  · apply (Finset.card_insert_le 9 (lowSet N)).trans
    unfold lowSet
    omega
  · simp [leads, show N / top % 10 = 8 from hz.1]
  · exact hz.2
