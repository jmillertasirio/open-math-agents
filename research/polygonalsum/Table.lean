import TableData

/-!
# Exact finite membership in A373421

Adapted from the proof of the finite table for A373617 on the research/fourteen branch.
We certify exceptions with missing divisor sums as in the first proof at 2671.
The bit columns come from the proof modulo seven in this branch.
-/
namespace PentagonalTable
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

/-- Sum of positive divisors of p no larger than g. -/
def subtotal (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => subtotal p i + if i+1 ∣ p then i+1 else 0

theorem subtotal_eq (p g : ℕ) :
    subtotal p g = ∑ d ∈ (Finset.range (g+1)).filter (fun d => d ∣ p), d := by
  rw [Finset.sum_filter]
  induction g with
  | zero => simp [subtotal]
  | succ g ih =>
    rw [subtotal, ih, Finset.sum_range_succ (n:=g+1)]

theorem subtotal_full (p : ℕ) (hp : 0 < p) :
    subtotal p p = ∑ d ∈ p.divisors, d := by
  have h : (Finset.range (p+1)).filter (fun d => d ∣ p) = p.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun x => ⟨x.2,hp.ne'⟩,fun x => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hp x.1),x.1⟩⟩
  rw [subtotal_eq p p,h]

theorem excludes {p g : ℕ} (hle : g ≤ p) (gap : subtotal p g < g) : ¬IsPractical p := by
  intro hp
  obtain ⟨S,hS,eq⟩ := hp.2 g hle
  have h : S ⊆ (Finset.range (g+1)).filter (fun d => d ∣ p) := by
    intro d hd
    have h₁ : d ≤ ∑ i ∈ S, i :=
      Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h₁.trans_eq eq)),Nat.dvd_of_mem_divisors (hS hd)⟩
  rw [subtotal_eq p g] at gap
  exact gap.not_ge (eq.symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Nat.zero_le i)))

def miss (n k : ℕ) : List ℕ → Bool
  | [] => Nat.ble n (polygonal k)
  | g::gs =>
    let p := n-polygonal k
    Nat.ble g p && Nat.blt (subtotal p g) g && miss n (k+1) gs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem all_miss : rows.all (fun row => miss row.1 0 row.2) = true := by
  decide +kernel

theorem miss_sound {n k t : ℕ} {gs : List ℕ} (h : miss n k gs = true)
    (hk : k ≤ t) (ht : polygonal t < n) : ¬ IsPractical (n-polygonal t) := by
  induction gs generalizing k with
  | nil =>
    simp only [miss,Nat.ble_eq] at h
    exact False.elim (ht.not_ge (h.trans (PentagonalTail.pentagonal_monotone hk)))
  | cons g gs ih =>
    simp only [miss,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
    rcases hk.eq_or_lt with he | hl
    · subst k
      exact excludes h.1.1 h.1.2
    · exact ih h.2 hl

theorem listed_fails {n : ℕ} (hn : n ∈ exceptions) : ¬ IsRepresentable n := by
  obtain ⟨⟨m,gs⟩,hmem,he⟩ := List.mem_map.mp hn
  change m = n at he
  subst m
  have h : miss n 0 gs = true := List.all_eq_true.mp all_miss (n,gs) hmem
  rintro ⟨p,k,hp,hn'⟩
  have hp' := hp.1
  have hk : polygonal k < n := by omega
  exact miss_sound h (Nat.zero_le k) hk (by rw [show n-polygonal k = p by omega]; exact hp)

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
  if Nat.ble 1 a && Nat.ble 1 c && Nat.ble c (w+1) && Nat.beq (Nat.gcd (2^a*3^b) c) 1 then
    column m 13 (min (w*subtotal c c+1) (2671/m+1))
  else 0

private def practicalBits : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1 <<< 1
  | (a,b,c) :: ss => stripe a b c ||| practicalBits ss

private def sumBits (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (v <<< polygonal k) ||| sumBits v ks

private def marks : List ℕ → ℕ
  | [] => 0
  | n::ns => (1 <<< n) ||| marks ns

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem full :
    let hits := sumBits (practicalBits cores) (List.range 43)
    Nat.beq ((hits ||| marks exceptions ||| 1) % (1 <<< 2672)) ((1 <<< 2672)-1) = true := by
  decide +kernel

private theorem marked {xs : List ℕ} {n : ℕ} (h : (marks xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [marks] at h
  | cons x xs ih =>
    simp only [marks,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp (by intro h; omega) ih)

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
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨ha,hc⟩,hw⟩,hcop⟩ := h
    have hv := practical_smooth a b ha
    rw [weight_eq] at hw ht
    have hp := practical_mul hv hc hw
    have hs : (2^a*3^b).Coprime c := hcop
    rw [subtotal_full c hc,← Nat.Coprime.sum_divisors_mul hs] at ht
    obtain ⟨i,hi,hu,he⟩ := column_sound _ _ _ _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _)) ht
    rw [← he]
    exact practical_mul hp hi (by omega)
  next => simp at ht

private theorem practical_sound (ss : List (ℕ × ℕ × ℕ)) (n : ℕ)
    (ht : (practicalBits ss).testBit n = true) : IsPractical n := by
  induction ss with
  | nil =>
    simp only [practicalBits,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq] at ht
    rw [show n=1 by omega]
    exact practical_one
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

/-- Up to and including the proposed maximum, the table is exact. -/
theorem exact_table (n : ℕ) (hn : 0 < n) (hN : n ≤ 2671) :
    ¬IsRepresentable n ↔ n ∈ exceptions := by
  refine ⟨?_,listed_fails⟩
  intro bad
  have h := congrArg (fun x : ℕ => x.testBit n) (Nat.beq_eq.mp full)
  have hu : n < 2672 := by omega
  have h₁ : (1:ℕ).testBit n = false := by
    have hx : ((2:ℕ)^0).testBit n = false := by
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simpa using hx
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,hu,decide_true,h₁,Bool.or_false,Bool.true_and,
    Bool.or_eq_true] at h
  exact h.elim (fun ht => False.elim (bad (sum_sound _ _ n ht))) marked

/-- The maximum statement suffices to settle membership for every natural number. -/
theorem complete (hm : IsGreatest {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} 2671)
    (n : ℕ) : (0 < n ∧ ¬IsRepresentable n) ↔ n ∈ exceptions := by
  constructor
  · intro h
    exact (exact_table n h.1 (hm.2 h)).mp h.2
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, listed_fails h⟩
    rintro rfl
    exact (by decide +kernel : 0 ∉ exceptions) h

end PentagonalTable
