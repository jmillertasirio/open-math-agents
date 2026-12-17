import Evidence

/-!
# Exact finite membership in A373615

For each listed value, we check the small-divisor obstruction used by
@julianibarz for the final term. For all the others we construct prime
chains, then use the first reduction and @Tarard's proof of its H1.
-/
namespace HendecagonalTable
open OMA.S_oeis_a373615 Hendecagonal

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
    exact False.elim (ht.not_ge (h.trans (Nat.div_le_div_right (Nat.mul_le_mul hk (Nat.sub_le_sub_right (Nat.mul_le_mul_left 9 hk) 7)))))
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

/-- Multiplying first by c^e and then by q permits the same small c
to occur repeatedly in a witness. It need not be prime. -/
theorem valid {a b c e q : ℕ} (ha : 1 ≤ a ∨ (a = 0 ∧ b = 0))
    (hc : 0 < c) (hq : 0 < q) (hw : c ≤ geom 2 a * geom 3 b + 1)
    (hu : q ≤ c^e*(geom 2 a * geom 3 b)+1) :
    Chain (2^a*3^b*c^e*q) := by
  have hv : Chain (2^a*3^b) := by
    rcases ha with h | ⟨rfl,rfl⟩
    · exact smooth a b h
    · simpa using Hendecagonal.one
  rw [weight_eq] at hw hu
  have hs := sigma_mul_lower (c^e) (2^a*3^b) (pow_pos hc _) hv.pos
  rw [Nat.mul_comm (c^e) (2^a*3^b)] at hs
  exact (hv.power hc hw e).mul hq (hu.trans (Nat.add_le_add_right hs 1))

theorem represented {n : ℕ} (h : Covered n) : IsRepresentable n := by
  obtain ⟨m,k,⟨fs,rfl,hf⟩,he⟩ := h
  exact ⟨_,k,OMA.R_oeis_a373615_R1.chain_practical OMA.solution fs hf,he⟩

private def stripe (a b c e : ℕ) : ℕ :=
  let m := 2^a * 3^b * c^e
  let w := geom 2 a * geom 3 b
  if Nat.ble 1 a && Nat.ble 1 c && Nat.ble c (w+1) then
    column m 18 (min (c^e*w+1) (105712/m+1))
  else 0

private def practicalBits : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 1 <<< 1
  | (a,b,c,e) :: ss => stripe a b c e ||| practicalBits ss

private def sumBits (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (v <<< polygonal k) ||| sumBits v ks

private def marks : List ℕ → ℕ
  | [] => 0
  | n::ns => (1 <<< n) ||| marks ns

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private theorem full :
    let hits := sumBits (practicalBits cores) (List.range 154)
    Nat.beq ((hits ||| marks exceptions ||| 1) % (1 <<< 105713)) ((1 <<< 105713)-1) = true := by
  decide +kernel

private theorem marked {xs : List ℕ} {n : ℕ} (h : (marks xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [marks] at h
  | cons x xs ih =>
    simp only [marks,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    exact List.mem_cons.mpr (h.imp (by intro h; omega) ih)

private theorem stripe_sound (a b c e n : ℕ) (ht : (stripe a b c e).testBit n = true) :
    Chain n := by
  unfold stripe at ht
  dsimp only at ht
  split at ht
  next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨i,hi,hu,he⟩ := column_sound _ _ _ _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _)) ht
    rw [← he]
    exact valid (.inl h.1.1) h.1.2 hi h.2 (le_trans hu (min_le_left _ _))
  next => simp at ht

private theorem practical_sound (ss : List (ℕ × ℕ × ℕ × ℕ)) (n : ℕ)
    (ht : (practicalBits ss).testBit n = true) : Chain n := by
  induction ss with
  | nil =>
    simp only [practicalBits,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq] at ht
    rw [show n=1 by omega]
    exact Hendecagonal.one
  | cons s ss ih =>
    obtain ⟨a,b,c,e⟩ := s
    rw [practicalBits, Nat.testBit_or, Bool.or_eq_true] at ht
    exact ht.elim (stripe_sound a b c e n) ih

private theorem sum_sound (ss : List (ℕ × ℕ × ℕ × ℕ)) (ks : List ℕ) (n : ℕ)
    (ht : (sumBits (practicalBits ss) ks).testBit n = true) : Covered n := by
  induction ks with
  | nil => simp [sumBits] at ht
  | cons k ks ih =>
    rw [sumBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    rcases ht with ⟨hle,ht⟩ | ht
    · exact ⟨n - polygonal k, k, practical_sound ss _ ht, Nat.sub_add_cancel hle⟩
    · exact ih ht

/-- Up to and including the proposed maximum, the table is exact. -/
theorem exact_table (n : ℕ) (hn : 0 < n) (hN : n ≤ 105712) :
    ¬IsRepresentable n ↔ n ∈ exceptions := by
  refine ⟨?_,listed_fails⟩
  intro bad
  have h := congrArg (fun x : ℕ => x.testBit n) (Nat.beq_eq.mp full)
  have hu : n < 105713 := by omega
  have h₁ : (1:ℕ).testBit n = false := by
    have hx : ((2:ℕ)^0).testBit n = false := by
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    simpa using hx
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,hu,decide_true,h₁,Bool.or_false,Bool.true_and,
    Bool.or_eq_true] at h
  exact h.elim (fun ht => False.elim (bad (represented (sum_sound _ _ n ht)))) marked

theorem exact_through (n : ℕ) (hn : 0 < n) (hu : n ≤ 2592000000) :
    ¬IsRepresentable n ↔ n ∈ exceptions := by
  by_cases h : n ≤ 105712
  · exact exact_table n hn h
  exact ⟨fun bad => False.elim (bad (represented (initial n (lt_of_not_ge h) hu))),listed_fails⟩

theorem restricted {n : ℕ} (hn : 0 < n) (bad : ¬IsRepresentable n)
    (fresh : n ∉ exceptions) :
    2592000000 < n ∧ ¬Excluded (72*n+49) ∧
    (Squarefree (72*n+49) ∨ ∃ p t : ℕ, p.Prime ∧ 151 ≤ p ∧ 72*n+49 = t*p^2 ∧
      Squarefree t ∧ 3097 ≤ t ∧ t < 360*p^2 ∧ t%24 = 1 ∧ ¬Excluded t) := by
  have hl : 105712 < n := lt_of_not_ge (fun h => fresh ((exact_table n hn h).mp bad))
  exact restrict_all hl (fun h => bad (represented h))

end HendecagonalTable
