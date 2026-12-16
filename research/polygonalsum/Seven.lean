import OMAReductions.R_oeis_a373421_R1_H2_R2
import Mathlib

-- Step oeis-a373421.R1.H2.R2.H1 of reduction oeis-a373421.R1.H2.R2
-- Credit: @jmillertasirio

/-!
# Practical numbers plus ordinary pentagonal numbers in three classes modulo seven

The finite argument uses bit positions for practical multiples and shifts by pentagonal
numbers. The interval argument adapts the paired lifts and window lemma of @xor2k for
modulo five to three different separations modulo seven and smooth scale factors.
Source: https://github.com/lefttosolve2/open-math-agents/blob/0814917f89bb9ac22acf2642d2516e2547308459/proofs/oeis-a373421.R1.H2.R1.H2.R1.H1.lean
Practical multiplication and smooth congruences come from the imported reduction.
-/

namespace PentagonalSeven
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => geom p i + p^(i+1)

/-- The set bits in this integer mark positive multiples of m through m * q.
A short recursion depth may omit terms, which is harmless for the lower bound. -/
private def column (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 <<< m
  | b + 1, q =>
    let v := column m b ((q+1)/2)
    v ||| (v <<< (m*(q/2)))

private def stripe (a b c : ℕ) : ℕ :=
  let m := 2^a * 3^b * c
  let w := geom 2 a * geom 3 b
  if Nat.ble 1 a && Nat.ble 1 c && Nat.ble c (w+1) then
    column m 13 (min (c*w+1) (2520000/m+1))
  else 0

private def practicalBits : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b,c) :: ss => stripe a b c ||| practicalBits ss

private def sumBits (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (v <<< polygonal k) ||| sumBits v ks

private def cores : List (ℕ × ℕ × ℕ) :=
  [(1,0,1),(1,1,1),(1,1,5),(1,1,7),(1,1,11),(1,1,13),(1,2,1),(1,2,5),(1,2,7),(1,2,11),
   (1,2,13),(1,2,17),(1,2,19),(1,2,23),(1,2,25),(1,2,29),(1,2,31),(1,2,35),(1,2,37),(1,3,1),
   (1,3,5),(1,3,7),(1,3,11),(1,3,13),(1,3,17),(1,3,19),(1,3,23),(1,3,25),(1,3,29),(1,3,31),
   (1,4,1),(1,4,5),(1,4,7),(1,5,1),(1,6,1),(2,0,1),(2,0,5),(2,0,7),(2,1,1),(2,1,5),
   (2,1,7),(2,1,11),(2,1,13),(2,1,17),(2,1,19),(2,1,23),(2,1,25),(2,1,29),(2,2,1),(2,2,5),
   (2,2,7),(2,2,11),(2,2,13),(2,2,17),(2,2,19),(2,2,23),(2,2,25),(2,2,29),(2,2,31),(2,2,35),
   (2,2,37),(2,2,41),(2,2,43),(2,2,47),(2,3,1),(2,3,5),(2,3,7),(2,3,11),(2,3,13),(2,4,1),
   (2,4,5),(2,5,1),(3,0,1),(3,0,5),(3,0,7),(3,0,11),(3,0,13),(3,1,1),(3,1,5),(3,1,7),
   (3,1,11),(3,1,13),(3,1,17),(3,1,19),(3,1,23),(3,1,25),(3,1,29),(3,1,31),(3,1,35),(3,1,37),
   (3,1,41),(3,1,43),(3,1,47),(3,1,49),(3,1,53),(3,1,55),(3,1,59),(3,1,61),(3,2,1),(3,2,5),
   (3,2,7),(3,2,11),(3,2,13),(3,2,17),(3,2,19),(3,2,23),(3,3,1),(3,3,5),(3,3,7),(3,4,1),
   (4,0,1),(4,0,5),(4,0,7),(4,0,11),(4,0,13),(4,0,17),(4,0,19),(4,0,23),(4,0,25),(4,0,29),
   (4,0,31),(4,1,1),(4,1,5),(4,1,7),(4,1,11),(4,1,13),(4,1,17),(4,1,19),(4,1,23),(4,1,25),
   (4,1,29),(4,1,31),(4,1,35),(4,2,1),(4,2,5),(4,2,7),(4,2,11),(4,3,1),(4,4,1),(5,0,1),
   (5,0,5),(5,0,7),(5,0,11),(5,0,13),(5,0,17),(5,0,19),(5,0,23),(5,0,25),(5,0,29),(5,0,31),
   (5,0,35),(5,0,37),(5,0,41),(5,0,43),(5,0,47),(5,0,49),(5,0,53),(5,1,1),(5,1,5),(5,1,7),
   (5,1,11),(5,1,13),(5,1,17),(5,2,1),(5,2,5),(5,3,1),(6,0,1),(6,0,5),(6,0,7),(6,0,11),
   (6,0,13),(6,0,17),(6,0,19),(6,0,23),(6,0,25),(6,1,1),(6,1,5),(6,1,7),(6,2,1),(6,3,1),
   (7,0,1),(7,0,5),(7,0,7),(7,0,11),(7,0,13),(7,1,1),(7,2,1),(8,0,1),(8,0,5),(8,1,1),
   (9,0,1),(9,1,1),(10,0,1)]

private def indices : List ℕ :=
  List.range 335 ++
    [338,350,366,372,379,385,406,411,427,429,450,498,503,511,
   584,688,693,788,846,856,1056,1063,1128,1138,1148]

private def covered : ℕ := sumBits (practicalBits cores) indices

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem checked :
    Nat.beq ((covered ||| ((1 <<< 2672)-1)) % (1 <<< 2520000)) ((1 <<< 2520000)-1) = true := by
  decide +kernel

private theorem geom_eq (p a : ℕ) : geom p a = ∑ i ∈ Finset.range (a+1), p^i := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom, ih, Finset.sum_range_succ (n := a+1)]

private theorem weight_eq (a b : ℕ) :
    geom 2 a * geom 3 b = ∑ d ∈ (2^a*3^b : ℕ).divisors, d := by
  have hc : (2^a).Coprime (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow Nat.prime_three, geom_eq, geom_eq]

private theorem column_sound (m b q n : ℕ) (hq : 0 < q)
    (ht : (column m b q).testBit n = true) : ∃ i, 0 < i ∧ i ≤ q ∧ m*i = n := by
  induction b generalizing q n with
  | zero =>
    rw [column, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at ht
    exact ⟨1, Nat.zero_lt_one, hq, by simpa using ht⟩
  | succ b ih =>
    simp only [column, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    rcases ht with ht | ⟨hle, ht⟩
    · obtain ⟨i, hi, hu, he⟩ := ih _ n (by omega) ht
      exact ⟨i, hi, by omega, he⟩
    · obtain ⟨i, hi, hu, he⟩ := ih _ _ (by omega) ht
      exact ⟨i+q/2, by omega, by omega, by rw [Nat.mul_add, he, Nat.sub_add_cancel hle]⟩

private theorem stripe_sound (a b c n : ℕ) (ht : (stripe a b c).testBit n = true) :
    IsPractical n := by
  unfold stripe at ht
  dsimp only at ht
  split at ht
  next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨ha,hc⟩,hw⟩ := h
    have hv := practical_smooth a b ha
    rw [weight_eq] at hw ht
    have hp := practical_mul hv hc hw
    have hs := sigma_mul_lower c (2^a*3^b) hc hv.1
    rw [Nat.mul_comm c (2^a*3^b)] at hs
    obtain ⟨i,hi,hu,he⟩ := column_sound _ _ _ _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _)) ht
    rw [← he]
    exact practical_mul hp hi (by omega)
  next => simp at ht

private theorem practical_sound (ss : List (ℕ × ℕ × ℕ)) (n : ℕ)
    (ht : (practicalBits ss).testBit n = true) : IsPractical n := by
  induction ss with
  | nil => simp [practicalBits] at ht
  | cons s ss ih =>
    obtain ⟨a,b,c⟩ := s
    rw [practicalBits, Nat.testBit_or, Bool.or_eq_true] at ht
    exact ht.elim (stripe_sound a b c n) ih

private theorem sum_sound (ss : List (ℕ × ℕ × ℕ)) (ks : List ℕ) (n : ℕ)
    (ht : (sumBits (practicalBits ss) ks).testBit n = true) : IsRepresentable n := by
  induction ks with
  | nil => simp [sumBits] at ht
  | cons k ks ih =>
    rw [sumBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    rcases ht with ⟨hle,ht⟩ | ht
    · exact ⟨n - polygonal k, k, practical_sound ss _ ht, Nat.sub_add_cancel hle⟩
    · exact ih ht

/-- Every integer from 2672 through 2519999, without any congruence conditions. -/
theorem small (n : ℕ) (hn : 2671 < n) (hu : n < 2520000) : IsRepresentable n := by
  have h := congrArg (fun x : ℕ => x.testBit n) (Nat.beq_eq.mp checked)
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, hu, Nat.not_lt.mpr hn, decide_false, decide_true,
    Bool.or_false, Bool.true_and] at h
  exact sum_sound cores indices n h

/-- A window describes a separation in steps of 288 and two endpoints before scaling. -/
private structure Window where
  gap : ℕ
  lo : ℕ
  hi : ℕ

private def windows : List Window :=
  [⟨3, 75264, 112896⟩,
   ⟨2, 55296, 112896⟩,
   ⟨3, 3456, 4242⟩,
   ⟨1, 13254, 14077⟩,
   ⟨3, 110976, 122738⟩,
   ⟨1, 75264, 99400⟩,
   ⟨1, 34656, 46214⟩,
   ⟨3, 1124934, 1207325⟩,
   ⟨3, 989016, 1125866⟩,
   ⟨1, 95256, 109970⟩]

private def seeds : List (ℕ × ℕ) :=
  [(252,728),(168,480),(224,504),(126,312),(672,2016),(504,1560),
   (336,992),(288,819),(1008,3224),(56,120),(84,224),(42,96)]

private def fits (x : ℕ) (w : Window) (s : ℕ × ℕ) : Bool :=
  let j := x % s.1
  Nat.ble (6 * (j+1)^2) w.lo && Nat.ble w.hi (s.1*s.2 + j*(6*j-1))

private def good (x : ℕ) : Bool :=
  windows.all fun w =>
    seeds.any fun s => fits x w s || fits (x + w.gap*288) w s

/- Both possible lifts have been considered in every window. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem good_all (x : Fin 2016) : good x.val = true := by
  let e : Fin 14 × Fin 144 ≃ Fin 2016 := finProdFinEquiv
  suffices ∀ (q : Fin 14) (r : Fin 144), good (e (q,r)).val = true by
    obtain ⟨⟨q,r⟩,rfl⟩ := e.surjective x
    exact this q r
  dsimp only [e]
  intro q
  fin_cases q <;> decide +kernel

private theorem sigma_bound (m : ℕ) (hm : 0 < m) :
    m ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self _ hm.ne')

private theorem seven_smooth (a b : ℕ) (ha : 1 ≤ a) (hm : 6 ≤ 2^a*3^b) :
    IsPractical (7 * (2^a * 3^b)) := by
  have hp := practical_smooth a b ha
  have hs := sigma_bound _ hp.1
  rw [Nat.mul_comm]
  exact practical_mul hp (by decide) (by omega)

set_option maxRecDepth 4096 in
private theorem seed_spec {s : ℕ × ℕ} (hs : s ∈ seeds) :
    IsPractical s.1 ∧ 2 ≤ s.1 ∧ s.1 ∣ 2016 ∧ s.2 ≤ ∑ d ∈ s.1.divisors, d := by
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨seven_smooth 2 2 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 3 1 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 5 0 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 1 2 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 5 1 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 3 2 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 4 1 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨practical_smooth 5 2 (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 4 2 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 3 0 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 2 1 (by decide) (by decide), by decide, by decide, by decide +kernel⟩
  · exact ⟨seven_smooth 1 1 (by decide) (by decide), by decide, by decide, by decide +kernel⟩

private theorem scaled_practical {m : ℕ} (hm : IsPractical m) (h₂ : 2 ≤ m) (a b : ℕ) :
    IsPractical ((2^a * 3^b) * m) := by
  induction b with
  | zero =>
    rw [pow_zero, mul_one]
    induction a with
    | zero => simpa using hm
    | succ a ih =>
      rw [pow_succ', mul_assoc, mul_comm 2]
      exact practical_mul ih (by decide) (by have := one_le_sigma ih.1; omega)
  | succ b ih =>
    have h := sigma_bound _ ih.1
    have hm' := Nat.le_mul_of_pos_left m (show 0 < 2^a * 3^b by positivity)
    rw [pow_succ', show (2^a * (3 * 3^b)) * m = 2^a * 3^b * m * 3 by ring]
    exact practical_mul ih (by decide) (by omega)

private theorem polygonal_even_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    polygonal (2 * a) ≡ polygonal (2 * b) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index, cast_even_index, (ZMod.natCast_eq_natCast_iff ..).mpr h]

/-- Reducing the quotient of a lifted index modulo the seed bounds the pentagonal
summand above and below by explicit multiples of `(2^a * 3^b)^2`. -/
private theorem represent_of_window (a b : ℕ) {n r x : ℕ} {s : ℕ × ℕ} (hs : s ∈ seeds) :
    let z := 2^a * 3^b
    r < z → polygonal (2 * (r + z * x)) ≡ n [MOD z * 2016] →
    (6 * (x % s.1 + 1) ^ 2) * z ^ 2 ≤ n →
    n ≤ (s.1 * s.2 + polygonal (2 * (x % s.1))) * z ^ 2 → IsRepresentable n := by
  intro z hr hroot hlo hhi
  obtain ⟨hp, h₂, hd, hw⟩ := seed_spec hs
  have hz : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hz : 0 < z := by dsimp [z]; positivity
  let j := x % s.1
  let v := r + z * j
  have hv : v < z * (j + 1) := by dsimp [v]; rw [Nat.mul_succ]; omega
  have hlt : polygonal (2 * v) < n := calc
    polygonal (2 * v) = v * (6 * v - 1) := even_index v
    _ ≤ v * (6 * v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = 6 * v ^ 2 := by ring
    _ < 6 * (z * (j + 1)) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hv (by decide)) (by decide)
    _ = (6 * (j + 1) ^ 2) * z ^ 2 := by ring
    _ ≤ n := hlo
  have hge : polygonal (2 * j) * z ^ 2 ≤ polygonal (2 * v) := by
    rw [even_index, even_index]
    have hzj : z * j ≤ v := Nat.le_add_left _ _
    calc
      j * (6 * j - 1) * z ^ 2 = (z * j) * (z * (6 * j - 1)) := by ring
      _ ≤ (z * j) * (6 * (z * j) - 1) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub_left_distrib, show z * (6 * j) = 6 * (z * j) by ring, Nat.mul_one]
        exact Nat.sub_le_sub_left (by omega) _
      _ ≤ v * (6 * v - 1) :=
        Nat.mul_le_mul hzj (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 hzj) _)
  have hred : v ≡ r + z * x [MOD z * s.1] :=
    ((Nat.mod_modEq x s.1).mul_left' z).add_left r
  have hcongr := (polygonal_even_modEq hred).trans (hroot.of_dvd (Nat.mul_dvd_mul_left z hd))
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcongr
  have he : z * s.1 * q + polygonal (2 * v) = n := by omega
  have hqpos : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at he
    omega
  have hqs : z * s.2 ≤ ∑ d ∈ (z * s.1).divisors, d :=
    (Nat.mul_le_mul_left z hw).trans (sigma_mul_lower z s.1 hz hp.1)
  have hqle : q ≤ z * s.2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hz hp.1)
    have heq : (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 =
        (z * s.1) * (z * s.2) + polygonal (2 * j) * z ^ 2 := by ring
    change n ≤ (s.1 * s.2 + polygonal (2 * j)) * z ^ 2 at hhi
    rw [heq] at hhi
    omega
  exact ⟨z * s.1 * q, 2 * v, practical_mul (scaled_practical hp h₂ a b) hqpos
    ((hqle.trans hqs).trans (Nat.le_succ _)), he⟩


private abbrev Pair (t n d : ℕ) : Prop :=
  ∀ u : ZMod 7, ∃ i : Fin 7,
    let v := u + (i.val : ZMod 7) * (t : ZMod 7)
    let w := u + ((i.val + d : ℕ) : ZMod 7) * (t : ZMod 7)
    v * (6*v-1) = (n : ZMod 7) ∧ w * (6*w-1) = (n : ZMod 7)

/-- Two lifts, with separation fixed by the target residue and the smooth scale. -/
private theorem paired_lifts (a b n d : ℕ) (hp : Pair (2^a*3^b*288) n d) :
    let z := 2^a * 3^b
    ∃ r < z, ∃ x : Fin 2016,
      polygonal (2 * (r + z * x.val)) ≡ n [MOD z * 2016] ∧
      polygonal (2 * (r + z * (x.val + d * 288))) ≡ n [MOD z * 2016] := by
  intro z
  have hz : 0 < z := by dsimp [z]; positivity
  let t := z * 288
  have ht : 2^(a+5) * 3^(b+2) = t := by dsimp [t,z]; rw [pow_add, pow_add]; ring
  obtain ⟨u, hu, hroot⟩ := even_index_surjective (a+5) (b+2) n
  rw [ht] at hu hroot
  have hcop : Nat.Coprime 7 t :=
    (((show Nat.Coprime 7 2 by decide).pow_right a).mul_right
      ((show Nat.Coprime 7 3 by decide).pow_right b)).mul_right
      (show Nat.Coprime 7 288 by decide)
  obtain ⟨i, h0, h1⟩ := hp u
  let x := u / z + i.val * 288
  have hx : x < 2016 := by
    have hq : u / z < 288 := (Nat.div_lt_iff_lt_mul hz).mpr (by simpa [t, mul_comm] using hu)
    have hi := i.isLt
    dsimp [x]
    omega
  refine ⟨u % z, Nat.mod_lt _ hz, ⟨x, hx⟩, ?_⟩
  have lift (j : ℕ) (hj : let v : ZMod 7 := (u : ZMod 7) + (j : ZMod 7) * (t : ZMod 7)
      v * (6 * v - 1) = (n : ZMod 7)) : polygonal (2 * (u + j * t)) ≡ n [MOD z * 2016] := by
    rw [show z * 2016 = 7 * t by dsimp [t]; ring]
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    constructor
    · apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [cast_even_index, Nat.cast_add, Nat.cast_mul] using hj
    · have hju : u + j * t ≡ u [MOD t] := (Nat.add_mul_modulus_modEq_iff).mpr (Nat.ModEq.refl _)
      exact (polygonal_even_modEq hju).trans hroot
  have decompose (j : ℕ) : u + j * t = u % z + z * (u / z + j * 288) := by
    have hd := Nat.div_add_mod u z
    dsimp [t]
    rw [Nat.mul_add, show j * (z * 288) = z * (j * 288) by ring]
    omega
  constructor
  · rw [← decompose i.val]
    exact lift i.val h0
  · have eq : u % z + z * (x + d * 288) = u + (i.val + d) * t := by
      rw [decompose]
      dsimp [x]
      ring
    rw [eq]
    exact lift _ h1

private theorem cover_window (a b n : ℕ) (w : Window) (hw : w ∈ windows)
    (hp : Pair (2^a*3^b*288) n w.gap)
    (hlo : w.lo * (2^a*3^b)^2 ≤ n) (hhi : n ≤ w.hi * (2^a*3^b)^2) :
    IsRepresentable n := by
  obtain ⟨r, hr, x, hroot₀, hroot₁⟩ := paired_lifts a b n w.gap hp
  have hcheck := List.all_eq_true.mp (good_all x) w hw
  obtain ⟨s, hs, hcheck⟩ := List.any_eq_true.mp hcheck
  let z := 2^a*3^b
  have useLift (y : ℕ) (hroot : polygonal (2 * (r + z*y)) ≡ n [MOD z*2016])
      (hy : fits y w s = true) : IsRepresentable n := by
    have ⟨hL, hU⟩ :
        6 * (y % s.1 + 1)^2 ≤ w.lo ∧ w.hi ≤ s.1*s.2 + polygonal (2 * (y % s.1)) := by
      simpa only [fits, Bool.and_eq_true, Nat.ble_eq, even_index] using hy
    exact represent_of_window a b hs hr hroot ((Nat.mul_le_mul_right _ hL).trans hlo)
      (hhi.trans (Nat.mul_le_mul_right _ hU))
  simp only [Bool.or_eq_true] at hcheck
  exact hcheck.elim (useLift x.val hroot₀) (useLift _ hroot₁)

/-- Each entry selects one of the ten windows and multiplies its endpoints by
the square of a smooth number. A further factor of 64 preserves the root separation. -/
private abbrev Step := Fin 10 × ℕ × ℕ

private def frame (i : Fin 10) : Window :=
  windows.get ⟨i.val, i.isLt⟩

private def chain (r : ℕ) : ℕ → List Step → Bool
  | lo, [] => Nat.ble (2520000*64) lo
  | lo, (i,a,b) :: rest =>
    let w := frame i
    let z := 2^a*3^b
    Nat.ble (w.lo*z^2) lo && decide (Pair (z*288) r w.gap) &&
      chain r (w.hi*z^2) rest

private theorem chain_sound {n r h : ℕ} (hr : n%7 = r) (hstop : n < 2520000*64*64^h)
    (ss : List Step) (lo : ℕ) (hc : chain r lo ss = true) (hl : lo*64^h ≤ n) :
    IsRepresentable n := by
  induction ss generalizing lo with
  | nil =>
    simp only [chain, Nat.ble_eq] at hc
    have := Nat.mul_le_mul_right (64^h) hc
    omega
  | cons s ss ih =>
    obtain ⟨i,a,b⟩ := s
    simp only [chain, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hlo, hp⟩, hnext⟩ := hc
    let z := 2^a*3^b
    by_cases hu : n ≤ (frame i).hi*z^2*64^h
    · have he : 2^(a+3*h)*3^b = z*8^h := by
        dsimp [z]
        rw [pow_add, pow_mul]
        ring
      have hs : (2^(a+3*h)*3^b)^2 = z^2*64^h := by
        rw [he, mul_pow, ← pow_mul, Nat.mul_comm h 2, pow_mul]
        rfl
      have ht : ((2^(a+3*h)*3^b*288 : ℕ) : ZMod 7) = ((z*288 : ℕ) : ZMod 7) := by
        rw [he, show z*8^h*288 = z*288*8^h by ring, Nat.cast_mul, Nat.cast_pow,
          show ((8:ℕ) : ZMod 7) = 1 by decide, one_pow, mul_one]
      have hn : (n : ZMod 7) = (r : ZMod 7) := by
        rw [← hr, ZMod.natCast_mod]
      apply cover_window (a+3*h) b n (frame i) (List.get_mem _ _)
      · intro u
        rw [ht, hn]
        exact hp u
      · rw [hs, ← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ hlo).trans hl
      · rw [hs, ← Nat.mul_assoc]
        exact hu
    · exact ih _ hnext (Nat.le_of_not_ge hu)

private theorem start (n r : ℕ) (hn : 2520000 ≤ n) (hr : n%7 = r)
    (ss : List Step) (hc : chain r 2520000 ss = true) : IsRepresentable n := by
  let h := Nat.log 64 (n / 2520000)
  have hpos : 0 < n / 2520000 := Nat.div_pos hn (by decide)
  have hlo : 64^h ≤ n / 2520000 := Nat.pow_log_le_self 64 hpos.ne'
  have hhi : n / 2520000 < 64^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply chain_sound (h:=h) hr _ ss 2520000 hc
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2520000)).mp hlo
  · have hu := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2520000)).mp hhi
    rw [pow_succ] at hu
    convert hu using 1
    ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem large (n : ℕ) (hn : 2520000 ≤ n) (hr : n%7 = 0 ∨ n%7 = 1 ∨ n%7 = 5) :
    IsRepresentable n := by
  rcases hr with hr | hr | hr
  · apply start n 0 hn hr
      [(6,3,0),(5,1,1),(9,1,1),(8,1,0),(7,1,0),(5,3,0),
       (0,0,2),(4,0,2),(3,0,3),(2,1,3),(0,2,1),(4,2,1),
       (3,2,2),(1,1,2),(1,3,1),(1,5,0),(5,2,2),(9,2,2),
       (8,2,1)]
    decide +kernel
  · apply start n 1 hn hr
      [(1,1,1),(1,3,0),(5,0,2),(9,0,2),(6,4,0),(5,2,1),
       (9,2,1),(8,2,0),(7,2,0),(5,4,0),(0,1,2),(4,1,2),
       (3,1,3),(1,0,3),(1,2,2),(1,4,1)]
    decide +kernel
  · apply start n 5 hn hr
      [(2,0,3),(0,1,1),(4,1,1),(3,1,2),(1,0,2),(1,2,1),
       (1,4,0),(5,1,2),(9,1,2),(6,5,0),(5,3,1),(0,0,3),
       (5,5,0),(0,2,2),(4,2,2),(3,2,3)]
    decide +kernel

end PentagonalSeven

/-- The conclusion holds throughout all three classes, with no upper cutoff. -/
theorem PentagonalSeven.all (n : ℕ) (hn : 2671 < n)
    (hr : n%7 = 0 ∨ n%7 = 1 ∨ n%7 = 5) : OMA.S_oeis_a373421.IsRepresentable n := by
  rcases Nat.lt_or_ge n 2520000 with h | h
  · exact PentagonalSeven.small n hn h
  · exact PentagonalSeven.large n h hr

theorem OMA.solution : OMA.R_oeis_a373421_R1_H2_R2.H1 := by
  intro n hn _ h
  apply PentagonalSeven.all n hn
  rcases h with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)
