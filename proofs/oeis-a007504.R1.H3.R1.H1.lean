import OMAReductions.R_oeis_a007504_R1_H3_R1
import Mathlib

/-!
# Sums of initial primes plus practical products: the sharp index is 164

For every 13393 ≤ n < a(1024) we give a product certificate with
1 ≤ k ≤ 164, a(k+1) ≤ n. No hypothesis on the remainder is needed.
The least index bound is 164 both for the original certificate problem
and directly for representations by a practical number and a prime sum.
Only n = 1284635 needs k ≥ 164. At 13392 no index works.

Credit: @jmillertasirio
-/

open Finset OMA.S_oeis_a007504 OMA.R_oeis_a007504_R1_H3_R1

namespace PracticalCover

def G (b : ℕ) : Prop := 0 < b ∧
  ∀ d ∈ b.divisors, d ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < d), e

def ProductAt (n k : ℕ) : Prop :=
  ∃ b t : ℕ, n - a k = b*t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + ∑ e ∈ b.divisors, e

lemma step (k : ℕ) : a (k+1) = a k + Nat.nth Nat.Prime k := by
  unfold a
  rw [sum_Icc_succ_top (by omega)]
  rfl

lemma increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [step]
  exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime k).pos

/- Only trial divisors through 90 are needed. Start at the small end. -/
def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => d*d > n || (n % d != 0 && trial n (d+1) k)

lemma trial_iff (n d k : ℕ) : trial n d k = true ↔
    ∀ m : ℕ, d ≤ m → m < d+k → m*m ≤ n → ¬ m ∣ n := by
  induction k generalizing d with
  | zero => rw [trial]; exact iff_of_true rfl (by intros; omega)
  | succ k ih =>
    rw [trial, Bool.or_eq_true, Bool.and_eq_true, ih, decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro (h|⟨h,g⟩) m hm hmax h2
      · exact absurd ((Nat.mul_le_mul hm hm).trans h2) (not_le.mpr h)
      · by_cases e : m=d
        · subst m; exact mt Nat.mod_eq_zero_of_dvd h
        · exact g m (by omega) (by omega) h2
    · intro h
      exact or_iff_not_imp_left.mpr fun le => ⟨fun e => h d le_rfl (by omega) (not_lt.mp le)
        (Nat.dvd_of_mod_eq_zero e),fun m hm hmax => h m (by omega) (by omega)⟩

def isP (n : ℕ) := decide (2 ≤ n) && trial n 2 89

lemma isP_iff (n : ℕ) (hn : n < 8281) : isP n = true ↔ n.Prime := by
  have h : n.sqrt < 91 := Nat.sqrt_lt.mpr hn
  rw [isP, Bool.and_eq_true, decide_eq_true_eq, trial_iff, Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ => ⟨fun a m hm hsq => a m hm (by omega) (Nat.le_sqrt.mp hsq),
    fun a m hm _ hsq => a m hm (Nat.le_sqrt.mpr hsq)⟩

/-- The count, the sum, and the first 164 nonempty initial sums in reverse order. -/
abbrev Record := ℕ × ℕ × List ℕ

def readPrime (i : ℕ) (s : Record) : Record :=
  if isP i then
    (s.1+1, s.2.1+i, if s.1 < 164 then (s.2.1+i) :: s.2.2 else s.2.2)
  else s

def walk : ℕ → ℕ → Record → Record
  | 0, _, s => s
  | k+1, i, s => walk k (i+1) (readPrime i s)

def Valid (i : ℕ) (s : Record) : Prop :=
  s.1 = Nat.count Nat.Prime i ∧ s.2.1 = a s.1 ∧
    ∀ x, x ∈ s.2.2 ↔ ∃ k, 1 ≤ k ∧ k ≤ 164 ∧ k ≤ s.1 ∧ x = a k

lemma update {i : ℕ} {s : Record} (h : Valid i s) (hi : i < 8281) :
    Valid (i+1) (readPrime i s) := by
  obtain ⟨hc, hv, hl⟩ := h
  by_cases hp : i.Prime
  · have he : s.2.1+i = a (s.1+1) := by rw [hv, step, hc, Nat.nth_count hp]
    simp only [readPrime, (isP_iff i hi).mpr hp, if_true, Valid,
      Nat.count_succ_eq_succ_count hp]
    refine ⟨congrArg (· + 1) hc, he, fun x => ?_⟩
    split
    · rw [List.mem_cons,hl,he]
      constructor
      · rintro (hx|⟨k,hk,hb,hs,hx⟩)
        · exact ⟨s.1+1,by omega,by omega,le_rfl,hx⟩
        · exact ⟨k,hk,hb,by omega,hx⟩
      · rintro ⟨k,hk,hb,hs,hx⟩
        by_cases e : k = s.1+1
        · exact Or.inl (e ▸ hx)
        · exact Or.inr ⟨k,hk,hb,by omega,hx⟩
    · rw [hl]
      exact ⟨fun ⟨k,hk,hb,hs,hx⟩ => ⟨k,hk,hb,by omega,hx⟩,
        fun ⟨k,hk,hb,hs,hx⟩ => ⟨k,hk,hb,by omega,hx⟩⟩
  · rw [readPrime,if_neg (mt (isP_iff i hi).mp hp)]
    exact ⟨(Nat.count_succ_eq_count hp).symm ▸ hc,hv,hl⟩

lemma walking (k : ℕ) {i : ℕ} {s : Record} (h : Valid i s) (hi : i+k ≤ 8281) :
    Valid (i+k) (walk k i s) := by
  induction k generalizing i s with
  | zero => exact h
  | succ k ih => rw [walk,show i+(k+1)=i+1+k by omega]; exact ih (update h (by omega)) (by omega)

private def shifts : List ℕ :=
  [72179,71208,70241,69288,68341,67400,66463,65534,64615,63704,62797,61910,61027,60146,
   59269,58406,57547,56690,55837,54998,54169,53342,52519,51698,50887,50078,49281,48494,
   47721,46952,46191,45434,44683,43940,43201,42468,41741,41022,40313,39612,38921,38238,
   37561,36888,36227,35568,34915,34268,33625,32984,32353,31734,31117,30504,29897,29296,
   28697,28104,27517,26940,26369,25800,25237,24680,24133,23592,23069,22548,22039,21536,
   21037,20546,20059,19580,19113,18650,18189,17732,17283,16840,16401,15968,15537,15116,
   14697,14288,13887,13490,13101,12718,12339,11966,11599,11240,10887,10538,10191,9854,
   9523,9206,8893,8582,8275,7982,7699,7418,7141,6870,6601,6338,6081,5830,
   5589,5350,5117,4888,4661,4438,4227,4028,3831,3638,3447,3266,3087,2914,
   2747,2584,2427,2276,2127,1988,1851,1720,1593,1480,1371,1264,1161,1060,
   963,874,791,712,639,568,501,440,381,328,281,238,197,160,
   129,100,77,58,41,28,17,10,5,2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem sweep1 : walk 4519 0 (0,0,[]) = (613,1281192,shifts) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
private theorem sweep2 : walk 3643 4519 (613,1281192,shifts) = (1024,3875933,shifts) := by decide +kernel

lemma start : Valid 0 (0,0,[]) := by simp [Valid, a]

lemma first : Valid 4519 (613,1281192,shifts) := by
  rw [← sweep1]; exact walking 4519 start (by decide)

lemma endpoint : a 1024 = 3875933 := by
  have h : Valid 8162 (1024,3875933,shifts) := by
    rw [← sweep2]; exact walking 3643 first (by decide)
  exact h.2.1.symm

lemma audit164 : Valid 977 (164,72179,shifts) := by
  have e : walk 977 0 (0,0,[]) = (164,72179,shifts) := by decide +kernel
  rw [← e]; exact walking 977 start (by decide)

lemma limit : Nat.nth Nat.Prime 164 = 977 := by
  have eq : 164 = Nat.count Nat.Prime 977 := audit164.1
  have hp : Nat.Prime 977 := (isP_iff 977 (by decide)).mp (by decide +kernel)
  rw [eq,Nat.nth_count hp]

lemma shift_spec (x : ℕ) : x ∈ shifts ↔ ∃ k, 1 ≤ k ∧ k ≤ 164 ∧ x = a k := by
  change x ∈ ((613,1281192,shifts) : Record).2.2 ↔ _
  rw [first.2.2 x]
  exact ⟨fun ⟨k,hk,hb,_,e⟩ => ⟨k,hk,hb,e⟩,
    fun ⟨k,hk,hb,e⟩ => ⟨k,hk,hb,hb.trans (show 164 ≤ 613 by decide),e⟩⟩

/- We can use any increasing subsequence of the divisors. The state stores
   the last divisor used and one plus their running sum. It certifies the
   prefix inequality at *every* threshold up to that running bound. -/
def deposit (d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 < d ∧ d ≤ s.2 then (d,s.2+d) else s

def Safe (b : ℕ) (s : ℕ × ℕ) : Prop :=
  s.2 ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < s.1+1), e ∧
  ∀ c ≤ s.2, c ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < c), e

lemma safe_deposit {b d : ℕ} {s : ℕ × ℕ} (h : Safe b s) (hd : d ∈ b.divisors) :
    Safe b (deposit d s) := by
  unfold deposit
  split
  · rename_i ok
    have more (c : ℕ) (hc : d < c) :
        s.2 + d ≤ 1 + ∑ e ∈ b.divisors.filter (fun e => e < c), e := by
      let L := b.divisors.filter (fun e => e < s.1+1)
      have nd : d ∉ L := fun he => by have := (mem_filter.mp he).2; omega
      have sub : insert d L ⊆ b.divisors.filter (fun e => e < c) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hd,hc⟩
        · obtain ⟨hm,hl⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hm,by omega⟩
      have hs := sum_le_sum_of_subset (f := fun x : ℕ => x) sub
      rw [sum_insert nd] at hs
      have h0 : s.2 ≤ 1 + ∑ e ∈ L, e := h.1
      omega
    refine ⟨more _ (Nat.lt_succ_self _),fun c hc => ?_⟩
    by_cases h' : c ≤ s.2
    · exact h.2 _ h'
    · exact hc.trans (more c (by omega))
  · exact h

/-- Try pairs d and b/d in nested order. No reliance on the list being complete. -/
def collect (b : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, s => s
  | k+1, d, s =>
    if b < d*d then s else if b % d = 0 then
      deposit (b/d) (collect b k (d+1) (deposit d s))
    else collect b k (d+1) s

lemma safe_collect {b : ℕ} (hb : 0 < b) (k d : ℕ) {s : ℕ × ℕ} (h : Safe b s) :
    Safe b (collect b k d s) := by
  induction k generalizing d s with
  | zero => exact h
  | succ k ih =>
    rw [collect]
    split
    · exact h
    split
    · rename_i e
      have hd := Nat.dvd_of_mod_eq_zero e
      apply safe_deposit (ih _ (safe_deposit h (Nat.mem_divisors.mpr ⟨hd,hb.ne'⟩)))
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hb.ne'⟩
    · exact ih _ h

def capacity (b : ℕ) := (collect b 193 1 (0,1)).2

lemma adequate {b : ℕ} (hb : 0 < b) (hc : b ≤ capacity b) :
    G b ∧ capacity b ≤ 1 + ∑ e ∈ b.divisors, e := by
  have h0 : Safe b (0,1) := by
    refine ⟨Nat.le_add_right _ _,fun c hc => hc.trans (Nat.le_add_right _ _)⟩
  have h := safe_collect hb 193 1 h0
  refine ⟨⟨hb, fun d hd => h.2 d ((Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors hd)).trans hc)⟩,?_⟩
  exact h.1.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _)

/-- The first w bits in positions divisible by b. -/
def comb (b w : ℕ) := (2^(b*w)-1) / (2^b-1)

/-- All certified products b*t, starting at t=2. -/
def row (b : ℕ) :=
  let w := capacity b
  if 0 < b ∧ b ≤ w then comb b (min w (3875933 / b) - 1) <<< (b*2) else 0

def pool : List ℕ → ℕ
  | [] => 0
  | b :: bs => row b ||| pool bs

def translate (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (x <<< (1000 + y)) ||| translate x ys

lemma comb_id (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b w * (2^b - 1) + 1 = 2^(b*w) := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have e := geom_sum_mul_add (2^b - 1 : ℕ) w
  rw [Nat.sub_add_cancel h1.le, ← pow_mul] at e
  unfold comb
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma comb_succ (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b (w+1) = 2^b * comb b w ||| 1 := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  rw [← Nat.two_pow_add_eq_or_of_lt h1]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b - 1 by omega)
  apply Nat.add_right_cancel (m:=1)
  rw [comb_id b hb, Nat.mul_succ, pow_add, mul_comm (2^(b*w)), ← comb_id b hb w,
    add_mul, one_mul, add_assoc, Nat.sub_add_cancel h1.le]
  ring

lemma comb_spec {b : ℕ} (hb : 0 < b) (w i : ℕ) (h : (comb b w).testBit i = true) :
    ∃ t < w, i = b*t := by
  induction w generalizing i with
  | zero => simp [comb] at h
  | succ w ih =>
    rw [comb_succ b hb, Nat.testBit_or,Bool.or_eq_true, Nat.testBit_two_pow_mul,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨hi,h⟩|rfl
    · obtain ⟨t,ht,e⟩ := ih _ h
      exact ⟨t+1,by omega,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨0,by omega,by simp⟩

lemma pool_spec (bs : List ℕ) (i : ℕ) (h : (pool bs).testBit i = true) :
    ∃ b t : ℕ, i = b*t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + ∑ e ∈ b.divisors, e := by
  induction bs with
  | nil => simp [pool] at h
  | cons b bs ih =>
    rw [pool, Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · simp only [row] at h
      split at h
      · rename_i ok
        have ⟨gb,hb⟩ := adequate ok.1 ok.2
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨t,ht,he⟩ := comb_spec ok.1 _ _ h.2
        exact ⟨b,t+2,by rw [mul_add]; omega,gb,by omega,by omega⟩
      · simp at h
    · exact ih h

lemma trans_spec (xs bs : List ℕ) (n : ℕ)
    (h : (translate (pool bs >>> 1000) xs).testBit n = true) :
    ∃ x ∈ xs, 1000 + x ≤ n ∧ ∃ b t, n - x = b*t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + ∑ e ∈ b.divisors, e := by
  induction xs with
  | nil => simp [translate] at h
  | cons x xs ih =>
    rw [translate, Nat.testBit_or,Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight] at h
    rcases h with ⟨hx,h⟩|h
    · rw [show 1000 + (n - (1000+x)) = n-x by omega] at h
      exact ⟨x,List.mem_cons_self,hx,pool_spec bs _ h⟩
    · obtain ⟨y,hy,g⟩ := ih h
      exact ⟨y,List.mem_cons_of_mem x hy,g⟩

private def bases : List ℕ :=
  [40,54,56,60,80,88,90,100,104,108,112,140,162,196,
   252,294,336,340,348,464,486,500,504,540,544,608,624,630,
   660,702,736,740,798,800,840,858,868,870,888,918,920,924,
   928,930,936,952,960,968,980,984,990,1000,1008,1014,1024,1040,
   1050,1056,1064,1080,1092,1100,1104,1116,1120,1122,1128,1134,1140,1144,
   1148,1152,1170,1176,1184,1188,1204,1216,1218,1224,1230,1232,1240,1242,
   1254,1272,1280,1288,1290,1296,1300,1302,1312,1316,1320,1326,1332,1344,
   1350,1352,1360,1368,1372,1376,1380,1386,1392,1404,1408,1410,1416,1452,
   1456,1458,1464,1470,1472,1476,1480,1482,1484,1488,1496,1500,1504,1512,
   1518,1520,1530,1536,1540,1548,1554,1566,1568,1584,1590,1596,1600,1620,
   1624,1632,1638,1640,1650,1664,1672,1674,1692,1696,1700,1710,1716,1720,
   1722,1736,1760,1768,1776,1782,1792,1794,1800,1806,1820,1830,1836,1856,
   1860,1880,1888,1900,1904,1908,1914,1932,1936,1944,1952,1960,1968,1974,
   1976,1980,1984,1998,2000,2010,2046,2048,2052,2058,2064,2072,2080,2088,
   2106,2112,2120,2124,2128,2130,2142,2156,2176,2178,2184,2190,2196,2200,
   2214,2226,2244,2262,2288,2296,2300,2320,2322,2360,2368,2380,2392,2394,
   2412,2418,2420,2430,2432,2436,2440,2442,2464,2484,2500,2548,2550,2556,
   2562,2646,2660,2680,2728,2754,2838,2840,2844,2850,2886,2898,2900,2920,
   2982,3016,3042,3066,3160,3186,3198,3204,3220,3224,3234,3256,3294,3318,
   3320,3332,3388,3408,3450,3486,3510,3560,3608,3630,3700,3724,3738,3750,
   3752,3848,3894,3976,4004,4026,4088,4100,4134,4288,4332,4420,4424,4508,
   4544,4624,4648,4664,4672,4700,4940,4998,5202,5214,5226,5238,5368,5424,
   5562,5778,5814,5874,5980,6006,6020,6104,6248,6328,6952,7592,8372,8536,
   12236,13468,13580,13624,13804,14140,19516,24426,24592,36980]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem covered :
    translate (pool bases >>> 1000) shifts % 2^3875933 ||| (2^13393-1) = 2^3875933-1 := by
  decide +kernel

/-- All inputs in this interval, including those with a good remainder. -/
theorem cover {n : ℕ} (lo : 13392 < n) (hi : n < a 1024) :
    ∃ k, 1 ≤ k ∧ k ≤ 164 ∧ a (k+1) ≤ n ∧ ProductAt n k := by
  rw [endpoint] at hi
  have h := congrArg (fun u : ℕ => u.testBit n) covered
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    hi, show ¬ n < 13393 by omega, decide_true,decide_false,Bool.true_and,Bool.or_false] at h
  obtain ⟨x,hx,hle,prod⟩ := trans_spec shifts bases n h
  obtain ⟨k,hk,hb,rfl⟩ := (shift_spec _).mp hx
  have hl := (Nat.nth_monotone (p := Nat.Prime) Nat.infinite_setOfPred_prime hb).trans_eq limit
  exact ⟨k,hk,hb, by rw [step]; omega,prod⟩

/-- The solution of H1 with a uniform extra bound K on k. -/
def Suffices (K : ℕ) :=
  ∀ m r : ℕ, 0 < m → m < 1024 → r < Nat.nth Nat.Prime m → 13392 < a m + r → ¬ G r →
    ∃ k ∈ Set.Ico 1 m, k ≤ K ∧ ProductAt (a m + r) k

lemma upper : Suffices 164 := by
  intro m r _ hm hr hn _
  have h : a m+r < a (m+1) := by rw [step]; omega
  obtain ⟨k,hk,hb,ha,hp⟩ := cover hn (h.trans_le (increasing.monotone hm))
  exact ⟨k,⟨hk,Nat.lt_of_succ_lt_succ (increasing.lt_iff_lt.mp (ha.trans_lt h))⟩,hb,hp⟩

/- To exclude q = b*c, verify that c has no nontrivial divisor up to
   1+σ(b). Then the divisors of q up to that threshold cannot sum to it. -/
def total (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total b k + (if b % (k+1) = 0 then k+1 else 0)

lemma exact_sum {b : ℕ} (hb : 0 < b) : total b b = ∑ e ∈ b.divisors, e := by
  have h (k : ℕ) : total b k = ∑ e ∈ b.divisors.filter (fun e => e ≤ k), e := by
    induction k with
    | zero =>
      have e : b.divisors.filter (fun e => e ≤ 0) = ∅ := by
        ext d
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ⟨hd,he⟩ => (Nat.pos_of_mem_divisors hd).not_ge he
      rw [total,e,sum_empty]
    | succ k ih =>
      rw [total,ih]
      by_cases hd : b % (k+1) = 0
      · have hmem := Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd,hb.ne'⟩
        have e : b.divisors.filter (fun e => e ≤ k+1) =
            insert (k+1) (b.divisors.filter (fun e => e ≤ k)) := by
          ext d
          simp only [mem_filter,mem_insert]
          constructor
          · rintro ⟨h,h'⟩; exact or_iff_not_imp_left.mpr fun ne => ⟨h,by omega⟩
          · rintro (rfl|⟨h,h'⟩)
            · exact ⟨hmem,le_rfl⟩
            · exact ⟨h,by omega⟩
        rw [e,sum_insert (by simp),if_pos hd,add_comm]
      · have e : b.divisors.filter (fun e => e ≤ k+1) =
            b.divisors.filter (fun e => e ≤ k) := by
          ext d
          simp only [mem_filter]
          refine and_congr_right fun hm => ?_
          have ne : d ≠ k+1 := by
            rintro rfl
            exact hd (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hm))
          omega
        rw [e,if_neg hd,add_zero]
  rw [h,filter_true_of_mem (fun _ he => Nat.le_of_dvd hb (Nat.dvd_of_mem_divisors he))]

def rough (c : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => c % (k+2) != 0 && rough c k

lemma rough_spec {c k : ℕ} (h : rough c k = true) (d : ℕ) (hd : d ∣ c)
    (hp : 0 < d) (hl : d ≤ k+1) : d = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rough, Bool.and_eq_true, bne_iff_ne] at h
    have ne : d ≠ k+2 := fun e => h.1 (Nat.mod_eq_zero_of_dvd (e ▸ hd))
    exact ih h.2 (by omega)

def bad (q b : ℕ) :=
  decide (0 < b ∧ q % b = 0 ∧ total b b + 2 ≤ q) && rough (q/b) (total b b)

lemma bad_spec {q b : ℕ} (h : bad q b = true) : ¬ G q := by
  rw [bad, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb,hd,hq⟩,hr⟩ := h
  intro g
  have hs : q ≤ ∑ e ∈ q.divisors, e :=
    single_le_sum (f := fun x : ℕ => x) (fun x _ => Nat.zero_le x)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, g.1.ne'⟩)
  have hp := prefix_bound (b := q) (c := total b b + 2) g (by omega)
  have sub : q.divisors.filter (fun e => e < total b b + 2) ⊆ b.divisors := by
    intro d hd'
    obtain ⟨hm,hl⟩ := mem_filter.mp hd'
    have eq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
    have div : d ∣ b * (q/b) := eq.symm ▸ Nat.dvd_of_mem_divisors hm
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul div
    have hpos := Nat.pos_of_mem_divisors hm
    have hle := Nat.le_mul_of_pos_left y (Nat.pos_of_mul_pos_right hpos)
    have he := rough_spec hr y hy (Nat.pos_of_mul_pos_left hpos) (by omega)
    rw [he,mul_one]
    exact Nat.mem_divisors.mpr ⟨hx,hb.ne'⟩
  have hs' := sum_le_sum_of_subset (f := fun x : ℕ => x) sub
  rw [← exact_sum hb] at hs'
  omega

private def splits : List ℕ :=
  [0,1,6,1,2,1,4,1,20,1,2,1,8,1,
   2,1,16,1,2,1,2,1,4,1,4,1,2,1,
   2,1,4,1,112,1,2,1,6,1,162,1,6,1,
   2,1,504,1,40,1,2,1,2,1,2,1,6,1,
   6,1,2,1,6,1,2,1,2,1,18,1,4,1,
   2,1,64,1,2,1,2,1,8,1,2,1,2,1,
   2,1,4,1,2,1,8,1,4,1,28,1,4,1,
   8,1,2,1,680,1,8,1,2,1,2,1,2,1,
   2,1,6,1,6,1,8,1,28,1,4,1,4,1,
   288,1,544,1,4,1,32,1,2,1,64,1,2,1,
   104,1,12,1,196,1,2,1,2,1,18,1,6,1,
   2,1,66,1,6,1,6,1,30,1]

/-- Exclude every shift smaller than the cutoff via its certified split. -/
def block (n cutoff : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, b :: bs => (cutoff ≤ x || bad (n-x) b) && block n cutoff xs bs

lemma block_spec {n cutoff : ℕ} {xs bs : List ℕ} (h : block n cutoff xs bs = true) {x : ℕ} (hx : x ∈ xs)
    (lt : x < cutoff) : ¬ G (n-x) := by
  induction xs generalizing bs with
  | nil => simp at hx
  | cons y ys ih =>
    cases bs with
    | nil => simp [block] at h
    | cons b bs =>
      rw [block,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp hx with rfl|hx
      · exact bad_spec (h.1.resolve_left (not_le.mpr lt))
      · exact ih h.2 hx

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem excluded : block 1284635 72179 shifts splits = true := by decide +kernel

theorem lower {k : ℕ} (hk : 1 ≤ k) (hs : k < 164) : ¬ G (1284635 - a k) := by
  have ha : a 164 = 72179 := audit164.2.1.symm
  exact block_spec excluded ((shift_spec _).mpr ⟨k,hk,hs.le,rfl⟩)
    ((increasing hs).trans_eq ha)

/-- The least bound on the certificate index in the exact hypotheses of H1. -/
theorem sharp : IsLeast {K | Suffices K} 164 := by
  refine ⟨upper, ?_⟩
  intro K hK
  have p : Nat.Prime 4519 := (isP_iff 4519 (by decide)).mp (by decide +kernel)
  have hc : 613 = Nat.count Nat.Prime 4519 := first.1
  have hp : Nat.nth Nat.Prime 613 = 4519 := by rw [hc,Nat.nth_count p]
  have he : a 613 + 3443 = 1284635 := by
    have : a 613 = 1281192 := first.2.1.symm
    rw [this]
  have g : ¬ G 3443 := bad_spec (b := 1) (by decide +kernel)
  obtain ⟨k,hk,hl,b,t,e,hb,ht,hst⟩ := (show Suffices K from hK) 613 3443 (by decide)
    (by decide) (by omega) (by omega) g
  by_contra! h
  have hf := lower hk.1 (hl.trans_lt h)
  rw [he] at e
  rw [e] at hf
  exact hf (extend (b := b) (t := t) hb (by omega) hst)


/- Brown's finite subset sum criterion. For the converse, apply practicality
   at d-1, forcing every divisor used in the sum to be strictly below d. -/
lemma subset_sums (S : Finset ℕ)
    (h : ∀ d ∈ S, d ≤ 1 + ∑ e ∈ S.filter (· < d), e) :
    ∀ m ≤ ∑ e ∈ S, e, ∃ T ⊆ S, m = ∑ e ∈ T, e := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S lt ih =>
    have nx : x ∉ S := fun h => (lt x h).false
    have hx := h x (mem_insert_self _ _)
    rw [filter_insert,if_neg (lt_irrefl x),filter_true_of_mem lt] at hx
    have ht : ∀ d ∈ S, d ≤ 1 + ∑ e ∈ S.filter (· < d), e := by
      intro d hd
      have hd' := h d (mem_insert_of_mem hd)
      rwa [filter_insert, if_neg (lt d hd).not_gt] at hd'
    intro m hm
    rw [sum_insert nx] at hm
    by_cases le : m ≤ ∑ e ∈ S, e
    · obtain ⟨T,st,eq⟩ := ih ht m le
      exact ⟨T,st.trans (subset_insert _ _),eq⟩
    obtain ⟨T,st,eq⟩ := ih ht (m-x) (by omega)
    exact ⟨insert x T,insert_subset_insert x st,by rw [sum_insert (mt (@st x) nx)]; omega⟩

theorem criterion (q : ℕ) : G q ↔ IsPractical q := by
  constructor
  · rintro ⟨hp,h⟩
    have le := single_le_sum_of_canonicallyOrdered (f := id) (Nat.mem_divisors_self q hp.ne')
    exact ⟨hp,fun m _ hm => subset_sums _ h m (hm.trans le)⟩
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    by_cases small : d ≤ 1
    · omega
    have le : d ≤ q := Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hd)
    obtain ⟨T,st,eq⟩ := h (d-1) (by omega) (by omega)
    have sub : T ⊆ q.divisors.filter (· < d) := by
      intro e he
      have he' : e ≤ ∑ i ∈ T, i := single_le_sum_of_canonicallyOrdered (f := id) he
      exact mem_filter.mpr ⟨st he,by omega⟩
    have z : ∑ i ∈ T, i ≤ ∑ i ∈ q.divisors.filter (· < d), i := sum_le_sum_of_subset sub
    omega

/-- Optimality directly for Sun's practical-number representations,
    not just for the product certificates asked for in the reduction. -/
theorem practical_sharp : IsLeast {K : ℕ | ∀ n : ℕ, 13392 < n → n < 3875933 →
    ∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ k ≤ K ∧ n = q + a k} 164 := by
  constructor
  · intro n lo hi
    obtain ⟨k,hk,lk,_,b,t,eq,hb,ht,hs⟩ := cover lo (by rwa [endpoint])
    have hq : G (b*t) := extend hb (by omega) hs
    exact ⟨b*t,k,(criterion _).mp hq,hk,lk,by have := hq.1; omega⟩
  · intro K ok
    obtain ⟨q,k,hq,hk,le,eq⟩ := ok 1284635 (by decide) (by decide)
    by_contra! h
    have no := lower hk (le.trans_lt h)
    rw [show 1284635 - a k = q by omega] at no
    exact no ((criterion q).mpr hq)

private def smallSplits : List ℕ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,2,1,8,1,2,
   1,2,1,2,1,2,1,2,1,2,1,6,1,2,1,2,1,2,1,8,1,2,1,4,
   1,2,1,2,1,2,1,56,1,28,1,4,1,8,1,8,1,32,1,4,1,2,1,40,
   1,56,1,8,1,8,1,2,1,16,1,4,1,2,1,4,1,2,1,2]

set_option maxRecDepth 65536 in
private theorem endpoint_block : block 13392 13392 shifts smallSplits = true := by decide +kernel

/-- No practical representation at the integer immediately below Sun's range. -/
theorem last_failure : ¬ ∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ 13392 = q + a k := by
  rintro ⟨q,k,hq,hk,h⟩
  have pos := hq.1
  have lt : a k < 13392 := by omega
  have ha : a 164 = 72179 := audit164.2.1.symm
  have le := (increasing.lt_iff_lt.mp (show a k < a 164 by omega)).le
  have no := block_spec endpoint_block ((shift_spec _).mpr ⟨k,hk,le,rfl⟩) lt
  rw [show 13392 - a k = q by omega] at no
  exact no ((criterion q).mpr hq)


/- With the last shift deleted, thirteen more bases suffice for all
   but the single extremal input. -/
private def expanded := [510,528,966,6474,7384,1764,1160,2478,1400,1260,4806,2408,3834] ++ bases

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem before164 :
    translate (pool expanded >>> 1000) (shifts.filter (· < 72179)) % 2^3875933 |||
      (2^13393-1) ||| 2^1284635 = 2^3875933-1 := by decide +kernel

/-- 1284635 is the only input in this range that actually needs k = 164. -/
theorem unique_worst {n : ℕ} (lo : 13392 < n) (hi : n < 3875933) :
    (∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ k < 164 ∧ n = q + a k) ↔ n ≠ 1284635 := by
  constructor
  · rintro ⟨q,k,hq,hk,lt,eq⟩ e
    have no := lower hk lt
    rw [show 1284635 - a k = q by omega] at no
    exact no ((criterion q).mpr hq)
  · intro ne
    have h := congrArg (fun u : ℕ => u.testBit n) before164
    simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow, ne.symm, hi, show ¬ n < 13393 by omega, decide_true,
      decide_false,Bool.true_and,Bool.or_false] at h
    obtain ⟨x,hx,_,b,t,eq,hb,ht,hs⟩ := trans_spec _ expanded n h
    obtain ⟨hx,lt⟩ := List.mem_filter.mp hx
    obtain ⟨k,hk,_,rfl⟩ := (shift_spec _).mp hx
    have ha : a 164 = 72179 := audit164.2.1.symm
    have lk : k < 164 := increasing.lt_iff_lt.mp (by rw [ha]; exact of_decide_eq_true lt)
    have hq : G (b*t) := extend hb (by omega) hs
    exact ⟨b*t,k,(criterion _).mp hq,hk,lk,by have := hq.1; omega⟩

end PracticalCover

theorem OMA.solution : OMA.R_oeis_a007504_R1_H3_R1.H1 := by
  intro m r hm hl hr hn ng
  obtain ⟨k,hk,_,cert⟩ := PracticalCover.sharp.1 m r hm hl hr hn ng
  exact ⟨k,hk,cert⟩
