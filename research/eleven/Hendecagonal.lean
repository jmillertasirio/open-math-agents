import OMAReductions.R_oeis_a373615_R1

/-!
# Practical plus 11-gonal numbers

Write U(k) = k(9k-7)/2 for k ≥ 0 and D = 72n+49. The target H2 of
the first reduction asks for a prime chain witnessing n = m+U(k).
The cases left by restrict_all have squarefree discriminant or squarefree
cofactor after dividing out a single prime square.

* First certify all 105712 < n ≤ 2592000000 using prime chains for
  multiples. Each mask handles one class modulo a power of two.
* For larger n use both even and odd indices. A nonzero square root of
  D modulo 5, 7 or 11 suffices. For two primes we can use up to four
  even roots and four odd partners. The tests cover all pairs among
  13, 17, 19 and 23, and a simple root at one of these when 5, 7 or 11
  divides D. The lemmas rows11 and grids check the largest tables.
* If d^2 divides D, where 5 ≤ d and 5 d^4 ≤ n, one linear congruence
  modulo d gains a factor of d^2. Combining this with the modular
  restrictions excludes two repeated primes and fourth powers.

All computational inequalities are checked by the Lean kernel.
-/

/-!
# Multiplicative witnesses for practical plus 11-gonal numbers

Use exactly the prime chain required by the parent reduction. An admissible
multiplier can have many prime factors, since the divisor sum never
decreases when passing to a multiple.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Chain (m : ℕ) : Prop :=
  ∃ fs : List ℕ, fs.prod = m ∧
    ∀ i (hi : i < fs.length), (fs[i]).Prime ∧
      fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors,d) + 1

def Covered (n : ℕ) : Prop := ∃ m k, Chain m ∧ m + polygonal k = n

theorem one : Chain 1 := ⟨[],rfl,fun i hi => False.elim (by simp at hi)⟩

theorem Chain.pos {m : ℕ} (h : Chain m) : 0 < m := by
  obtain ⟨fs,rfl,hf⟩ := h
  exact List.prod_pos (fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hf i hi).1.pos)

theorem Chain.step {m p : ℕ} (h : Chain m) (hp : p.Prime)
    (hl : p ≤ (∑ d ∈ m.divisors,d)+1) : Chain (m*p) := by
  obtain ⟨fs,rfl,hf⟩ := h
  refine ⟨fs++[p],by simp,?_⟩
  intro i hi
  have hi' : i < fs.length+1 := by simpa using hi
  by_cases h : i < fs.length
  · rw [List.getElem_append_left h,List.take_append_of_le_length h.le]
    exact hf i h
  have h' : i = fs.length := by omega
  subst i
  simpa using And.intro hp hl

theorem sigma_mono {a b : ℕ} (hd : a ∣ b) (hb : 0 < b) :
    (∑ d ∈ a.divisors,d) ≤ (∑ d ∈ b.divisors,d) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  exact fun d h => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans hd,hb.ne'⟩

theorem Chain.mul {m q : ℕ} (h : Chain m) (hq : 0 < q)
    (hl : q ≤ (∑ d ∈ m.divisors,d)+1) : Chain (m*q) := by
  induction q using Nat.strong_induction_on generalizing m with
  | h q ih =>
    by_cases h₀ : q = 1
    · simpa only [h₀,mul_one] using h
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime h₀
    have hd : p ∣ q := Nat.minFac_dvd _
    have h₁ := h.step hp ((Nat.le_of_dvd hq hd).trans hl)
    have hv : q/p < q := Nat.div_lt_self hq hp.one_lt
    have ht : 0 < q/p := Nat.div_pos (Nat.le_of_dvd hq hd) hp.pos
    have hw := sigma_mono (dvd_mul_right m p) h₁.pos
    have hg := ih (q/p) hv h₁ ht (by omega)
    rwa [Nat.mul_assoc,Nat.mul_div_cancel' hd] at hg

theorem Chain.self {m : ℕ} (h : Chain m) : m ≤ ∑ d ∈ m.divisors,d :=
  Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,h.pos.ne'⟩)

theorem Chain.power {m p : ℕ} (h : Chain m) (hp : 0 < p)
    (hl : p ≤ (∑ d ∈ m.divisors,d)+1) (e : ℕ) : Chain (m*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    have hv := sigma_mono (dvd_mul_right m (p^e)) ih.pos
    rw [pow_succ,← Nat.mul_assoc]
    exact ih.mul hp (hl.trans (Nat.add_le_add_right hv _))

theorem smooth (a b : ℕ) (ha : 1 ≤ a) : Chain (2^a*3^b) := by
  have h : Chain (2^a) := by
    simpa using one.power (by decide : 0 < 2) (by decide) a
  have hs : 2 ≤ ∑ d ∈ (2^a : ℕ).divisors,d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans h.self
  exact h.power (by decide : 0 < 3) (by omega) b

theorem conclusion {n : ℕ} (h : Covered n) :
    ∃ k : ℕ, ∃ fs : List ℕ, fs.prod + polygonal k = n ∧
      ∀ i (hi : i < fs.length), (fs[i]).Prime ∧
        fs[i] ≤ (∑ d ∈ (fs.take i).prod.divisors,d) + 1 := by
  obtain ⟨m,k,⟨fs,rfl,hf⟩,he⟩ := h
  exact ⟨k,fs,he,hf⟩

end Hendecagonal

/-!
# Practical products and compact columns of their multiples

Adapted from the bit columns of our proof modulo seven for A373421,
https://github.com/lefttosolve2/open-math-agents/pull/301428.
Here every marked number comes with the prime chain required by H2.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

-- From @William7743, with earlier practical-number work by @timzbinden08-afk.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/reductions/oeis-a373421.R1.H2.R2.lean
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => geom p i + p^(i+1)

/-- The set bits in this integer mark positive multiples of m through m * q.
A short recursion depth may omit terms, which is harmless for the lower bound. -/
def column (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 <<< m
  | b + 1, q =>
    let v := column m b ((q+1)/2)
    v ||| (v <<< (m*(q/2)))

theorem geom_eq (p a : ℕ) : geom p a = ∑ i ∈ Finset.range (a+1), p^i := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom, ih, Finset.sum_range_succ (n := a+1)]

theorem weight_eq (a b : ℕ) :
    geom 2 a * geom 3 b = ∑ d ∈ (2^a*3^b : ℕ).divisors, d := by
  have hc : (2^a).Coprime (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow Nat.prime_three, geom_eq, geom_eq]

theorem column_sound (m b q n : ℕ) (hq : 0 < q)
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

theorem product (a b c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hw : c ≤ geom 2 a * geom 3 b + 1) :
    Chain (2^a*3^b*c) ∧ c*(geom 2 a * geom 3 b) ≤ ∑ d ∈ (2^a*3^b*c : ℕ).divisors,d := by
  have hv := smooth a b ha
  rw [weight_eq] at hw ⊢
  have hs := sigma_mul_lower c (2^a*3^b) hc hv.pos
  rw [Nat.mul_comm c (2^a*3^b)] at hs
  exact ⟨hv.mul hc hw,hs⟩

theorem column_product {a b c m f n bound depth : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hw : c ≤ geom 2 a * geom 3 b + 1) (he : f*m = 2^a*3^b*c)
    (ht : (column m depth (min (c*(geom 2 a * geom 3 b)+1) (bound+1))).testBit n = true) :
    Chain (f*n) := by
  obtain ⟨i,hi,hu,he'⟩ := column_sound _ _ _ _ (lt_min (Nat.succ_pos _) (Nat.succ_pos _)) ht
  obtain ⟨hp,hs⟩ := product a b c ha hc hw
  rw [← he',← Nat.mul_assoc,he]
  exact hp.mul hi (by omega)

end Hendecagonal

/-!
# Mark representations in residue classes modulo powers of two

A bit at position i denotes the integer 2^e i. The shift by floor(U(k)/2^e)
is only used in the class U(k) mod 2^e. This permits the larger computation
to check one sixteenth of the positions at a time.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

def stripe (e H a b c : ℕ) : ℕ :=
  let m := 2^a * 3^b * c
  let w := geom 2 (a+e) * geom 3 b
  if Nat.ble 1 (a+e) && Nat.ble 1 c && Nat.ble c (w+1) then
    column m 18 (min (c*w+1) (H/m+1))
  else 0

def practicalBits (e H : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (a,b,c) :: ss => stripe e H a b c ||| practicalBits e H ss

def sumBits (v f r : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks =>
    let s := if Nat.beq (polygonal k % f) r then v <<< (polygonal k / f) else 0
    s ||| sumBits v f r ks

def check (e L H r : ℕ) (ss : List (ℕ × ℕ × ℕ)) (ks : List ℕ) : Bool :=
  let bits := sumBits (practicalBits e H ss) (2^e) r ks
  Nat.beq ((bits ||| ((1 <<< L)-1)) % (1 <<< (H+1))) ((1 <<< (H+1))-1)

theorem stripe_sound {e H a b c n : ℕ} (ht : (stripe e H a b c).testBit n = true) :
    Chain (2^e*n) := by
  unfold stripe at ht
  dsimp only at ht
  split at ht
  next h =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact column_product h.1.1 h.1.2 h.2 (by rw [pow_add]; ring) ht
  next => simp at ht

theorem practical_sound {e H n : ℕ} {ss : List (ℕ × ℕ × ℕ)}
    (ht : (practicalBits e H ss).testBit n = true) : Chain (2^e*n) := by
  induction ss with
  | nil => simp [practicalBits] at ht
  | cons s ss ih =>
    obtain ⟨a,b,c⟩ := s
    rw [practicalBits,Nat.testBit_or,Bool.or_eq_true] at ht
    exact ht.elim stripe_sound ih

theorem sum_sound {e H n : ℕ} {ss : List (ℕ × ℕ × ℕ)} {ks : List ℕ}
    (ht : (sumBits (practicalBits e H ss) (2^e) (n % 2^e) ks).testBit (n / 2^e) = true) :
    Covered n := by
  induction ks with
  | nil => simp [sumBits] at ht
  | cons k ks ih =>
    rw [sumBits,Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with h | h
    · split at h
      next he =>
        rw [Nat.beq_eq] at he
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        refine ⟨_,k,practical_sound h.2,?_⟩
        have h₁ := Nat.mod_add_div n (2^e)
        have h₂ := Nat.mod_add_div (polygonal k) (2^e)
        rw [he] at h₂
        have h₃ := Nat.mul_le_mul_left (2^e) h.1
        rw [Nat.mul_sub_left_distrib]
        omega
      next => simp at h
    · exact ih h

theorem of_check {e L H n : ℕ} {ss : List (ℕ × ℕ × ℕ)} {ks : List ℕ}
    (hl : L ≤ n/2^e) (hu : n/2^e ≤ H)
    (h : check e L H (n%2^e) ss ks = true) : Covered n := by
  have ht := congrArg (fun x : ℕ => x.testBit (n/2^e)) (Nat.beq_eq.mp h)
  have hhi : n/2^e < H+1 := Nat.lt_succ_of_le hu
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_or,
    Nat.testBit_two_pow_sub_one,hhi,Nat.not_lt.mpr hl,decide_false,decide_true,
    Bool.or_false,Bool.true_and] at ht
  exact sum_sound ht

end Hendecagonal

namespace Hendecagonal
open OMA.S_oeis_a373615

/-- Produce candidate indices by lifting the even root one bit at a time.
Every shift is independently guarded by the value of the polynomial. -/
def guess (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 =>
    let k := guess r a
    if Nat.beq (polygonal (2*k) % 2^(a+1)) (r % 2^(a+1)) then k else k+2^a

def shifts (e v count r : ℕ) : List ℕ :=
  let x := guess r e
  let y := (2*2^e-v-x)%2^e
  (List.range count).flatMap fun i => [2*(x+i*2^e),2*(y+i*2^e)+1]

theorem tile_result {f : ℕ → Bool} {a b : ℕ} (ha : 0 < a)
    (ht : ∀ j : Fin b, (List.range a).all (fun i => f (a*j.val+i)) = true)
    (r : ℕ) (hr : r < a*b) : f r = true := by
  have hj : r/a < b := (Nat.div_lt_iff_lt_mul ha).mpr (by rwa [Nat.mul_comm])
  have h := List.all_eq_true.mp (ht ⟨r/a,hj⟩) (r%a) (List.mem_range.mpr (Nat.mod_lt _ ha))
  change f (a*(r/a)+r%a) = true at h
  rwa [Nat.add_comm,Nat.mod_add_div] at h

private def midSeeds : List (ℕ × ℕ × ℕ) :=
  [
    (0,0,1),(1,0,1),(0,1,1),(2,0,1),(0,0,5),(1,1,1),(0,0,7),(3,0,1),
    (0,2,1),(1,0,5),(0,0,11),(2,1,1),(0,0,13),(1,0,7),(0,1,5),(4,0,1),
    (0,0,17),(1,2,1),(0,0,19),(2,0,5),(0,1,7),(1,0,11),(0,0,23),(3,1,1),
    (0,0,25),(1,0,13),(0,3,1),(2,0,7),(0,0,29),(1,1,5),(0,0,31),(5,0,1),
    (0,1,11),(1,0,17),(0,0,35),(2,2,1),(0,0,37),(1,0,19),(0,1,13),(3,0,5),
    (0,0,41),(1,1,7),(0,0,43),(2,0,11),(0,2,5),(1,0,23),(0,0,47),(4,1,1),
    (0,0,49),(1,0,25),(0,1,17),(2,0,13),(0,0,53),(1,3,1),(0,0,55),(3,0,7),
    (0,1,19),(1,0,29),(0,0,59),(2,1,5),(0,0,61),(1,0,31),(0,2,7),(6,0,1),
    (0,0,65),(1,1,11),(0,0,67),(2,0,17),(0,1,23),(1,0,35),(0,0,71),(3,0,9),
    (0,0,73),(1,0,37),(0,0,75),(2,0,19),(0,0,77),(1,1,13),(0,0,79),(4,0,5),
    (0,0,81),(1,0,41),(0,0,83),(2,0,21),(0,0,85),(1,0,43),(0,1,29),(3,0,11),
    (0,0,89),(1,0,45),(0,0,91),(2,0,23),(0,0,93),(1,0,47),(0,0,95),(5,1,1),
    (0,0,97),(1,0,49),(0,2,11),(2,0,25),(0,0,101),(1,1,17),(0,0,103),(3,0,13),
    (0,0,105),(1,0,53),(0,0,107),(2,3,1),(0,0,109),(1,0,55),(0,0,111),(4,0,7),
    (0,0,113),(1,1,19),(0,0,115),(2,0,29),(0,2,13),(1,0,59),(0,0,119),(3,0,15),
    (0,0,121),(1,0,61),(0,1,41),(2,0,31),(0,0,125),(1,0,63),(0,0,127),(7,0,1),
    (0,1,43),(0,0,131),(0,0,133),(0,3,5),(0,0,137),(0,0,139),(0,0,141),(0,0,143),
    (0,0,145),(0,0,147),(0,0,149),(0,0,151),(0,2,17),(0,0,155),(0,0,157),(0,1,53),
    (0,0,161),(0,0,163),(0,1,55),(0,0,167),(0,0,169),(0,2,19),(0,0,173),(0,0,175),
    (0,0,177),(0,0,179),(0,0,181),(0,0,183),(0,0,185),(0,0,187),(0,0,189),(0,0,191),
    (0,0,193),(0,0,197),(0,0,199),(0,0,203),(0,0,205),(0,0,209),(0,0,211),(0,0,215),
    (0,0,217),(0,0,221),(0,0,223),(0,0,227),(0,0,229),(0,0,233),(0,0,235),(0,0,239),
    (0,0,241),(0,0,245),(0,0,247),(0,0,251),(0,0,253),(0,0,257),(0,0,259)]

private def midTest (r : ℕ) := check 8 390625 2109440 r midSeeds (shifts 8 57 22 r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem midChecked (j : Fin 8) :
    (List.range 32).all (fun i => midTest (32*j.val+i)) = true := by
  fin_cases j <;> decide +kernel

theorem midRange (n : ℕ) (hl : 100000000 ≤ n) (hu : n ≤ 540016640) : Covered n := by
  have h := tile_result (a:=32) (b:=8) (f:=midTest) (by decide) midChecked (n%256)
    (Nat.mod_lt _ (by decide))
  exact of_check (e:=8) (L:=390625) (H:=2109440) (ss:=midSeeds)
    (ks:=shifts 8 57 22 (n%256)) (by change 390625 ≤ n/256; omega)
    (by change n/256 ≤ 2109440; omega) h

private def topSeeds : List (ℕ × ℕ × ℕ) :=
  [
    (0,0,1),(1,0,1),(0,1,1),(2,0,1),(0,0,5),(1,1,1),(0,0,7),(3,0,1),
    (0,2,1),(1,0,5),(0,0,11),(2,1,1),(0,0,13),(1,0,7),(0,1,5),(4,0,1),
    (0,0,17),(1,2,1),(0,0,19),(2,0,5),(0,1,7),(1,0,11),(0,0,23),(3,1,1),
    (0,0,25),(1,0,13),(0,3,1),(2,0,7),(0,0,29),(1,1,5),(0,0,31),(5,0,1),
    (0,1,11),(1,0,17),(0,0,35),(2,0,9),(0,0,37),(1,0,19),(0,1,13),(3,0,5),
    (0,0,41),(1,1,7),(0,0,43),(2,0,11),(0,2,5),(1,0,23),(0,0,47),(4,0,3),
    (0,0,49),(1,0,25),(0,0,51),(2,0,13),(0,0,53),(1,0,27),(0,0,55),(3,0,7),
    (0,0,57),(1,0,29),(0,0,59),(2,1,5),(0,0,61),(1,0,31),(0,0,63),(6,0,1),
    (0,0,65),(1,1,11),(0,0,67),(2,0,17),(0,0,69),(1,0,35),(0,0,71),(3,2,1),
    (0,0,73),(1,0,37),(0,1,25),(2,0,19),(0,0,77),(1,0,39),(0,0,79),(4,0,5),
    (0,4,1),(1,0,41),(0,0,83),(2,0,21),(0,0,85),(1,0,43),(0,0,87),(3,0,11),
    (0,0,89),(1,0,45),(0,0,91),(2,0,23),(0,1,31),(1,0,47),(0,0,95),(5,1,1),
    (0,0,97),(1,0,49),(0,0,99),(2,0,25),(0,0,101),(1,1,17),(0,0,103),(3,0,13),
    (0,1,35),(1,0,53),(0,0,107),(2,3,1),(0,0,109),(1,0,55),(0,1,37),(4,0,7),
    (0,0,113),(1,0,57),(0,0,115),(2,0,29),(0,2,13),(1,0,59),(0,0,119),(3,1,5),
    (0,0,121),(1,0,61),(0,1,41),(2,0,31),(0,0,125),(1,0,63),(0,0,127),(7,0,1),
    (0,1,43),(1,0,65),(0,0,131),(2,0,33),(0,0,133),(1,0,67),(0,3,5),(3,0,17),
    (0,0,137),(1,0,69),(0,0,139),(2,0,35),(0,0,141),(1,0,71),(0,0,143),(4,0,9),
    (0,0,145),(1,0,73),(0,1,49),(2,0,37),(0,0,149),(1,0,75),(0,0,151),(3,0,19),
    (0,2,17),(1,0,77),(0,0,155),(2,1,13),(0,0,157),(1,0,79),(0,1,53),(5,0,5),
    (0,0,161),(1,0,81),(0,0,163),(2,0,41),(0,1,55),(1,0,83),(0,0,167),(3,1,7),
    (0,0,169),(1,0,85),(0,0,171),(2,0,43),(0,0,173),(1,1,29),(0,0,175),(4,0,11),
    (0,1,59),(1,0,89),(0,0,179),(2,2,5),(0,0,181),(1,0,91),(0,1,61),(3,0,23),
    (0,0,185),(1,0,93),(0,0,187),(2,0,47),(0,0,189),(1,0,95),(0,0,191),(6,1,1),
    (0,0,193),(1,0,97),(0,1,65),(2,0,49),(0,0,197),(1,2,11),(0,0,199),(3,0,25),
    (0,1,67),(1,0,101),(0,0,203),(2,1,17),(0,0,205),(1,0,103),(0,2,23),(4,0,13),
    (0,0,209),(1,0,105),(0,0,211),(2,0,53),(0,0,213),(1,0,107),(0,0,215),(3,3,1),
    (0,0,217),(1,0,109),(0,1,73),(2,0,55),(0,0,221),(1,1,37),(0,0,223),(5,0,7),
    (0,0,225),(1,0,113),(0,0,227),(2,1,19),(0,0,229),(1,0,115),(0,1,77),(3,0,29),
    (0,0,233),(1,2,13),(0,0,235),(2,0,59),(0,0,237),(1,0,119),(0,0,239),(4,1,5),
    (0,0,241),(1,0,121),(0,5,1),(2,0,61),(0,0,245),(1,1,41),(0,0,247),(3,0,31),
    (0,0,249),(1,0,125),(0,0,251),(2,2,7),(0,0,253),(1,0,127),(0,1,85),(8,0,1),
    (0,0,257),(1,1,43),(0,0,259),(2,0,65),(0,2,29),(1,0,131),(0,0,263),(3,1,11),
    (0,0,265),(1,0,133),(0,1,89),(2,0,67),(0,0,269),(1,3,5),(0,0,271),(4,0,17),
    (0,0,273),(1,0,137),(0,0,275),(2,1,23),(0,0,277),(1,0,139),(0,0,279),(3,0,35),
    (0,0,281),(1,0,141),(0,0,283),(2,0,71),(0,0,285),(1,0,143),(0,0,287),(5,2,1),
    (0,0,289),(1,0,145),(0,0,291),(2,0,73),(0,0,293),(1,0,147),(0,0,295),(3,0,37),
    (0,3,11),(1,0,149),(0,0,299),(2,1,25),(0,0,301),(1,0,151),(0,1,101),(4,0,19),
    (0,0,305),(1,2,17),(0,0,307),(2,0,77),(0,0,309),(0,0,311),(0,0,313),(0,2,35),
    (0,0,317),(0,0,319),(0,0,321),(0,0,323),(0,0,325),(0,0,327),(0,0,329),(0,0,331),
    (0,0,333),(0,0,335),(0,0,337),(0,0,339)]

private def topTest (r : ℕ) := check 9 1054720 5062500 r topSeeds (shifts 9 57 24 r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem topChecked (j : Fin 32) :
    (List.range 16).all (fun i => topTest (16*j.val+i)) = true := by
  fin_cases j <;> decide +kernel

theorem topRange (n : ℕ) (hl : 540016640 ≤ n) (hu : n ≤ 2592000000) : Covered n := by
  have h := tile_result (a:=16) (b:=32) (f:=topTest) (by decide) topChecked (n%512)
    (Nat.mod_lt _ (by decide))
  exact of_check (e:=9) (L:=1054720) (H:=5062500) (ss:=topSeeds)
    (ks:=shifts 9 57 24 (n%512)) (by change 1054720 ≤ n/512; omega)
    (by change n/512 ≤ 5062500; omega) h

theorem extension (n : ℕ) (hl : 100000000 ≤ n) (hu : n ≤ 2592000000) : Covered n := by
  rcases le_total n 540016640 with h | h
  · exact midRange n hl h
  · exact topRange n h hu

end Hendecagonal

/-! # The upper interval, split into 16 residue classes -/
namespace Hendecagonal
open OMA.S_oeis_a373615

private def highSeeds : List (ℕ × ℕ × ℕ) :=
  [
    (0,0,1),(0,0,3),(0,0,5),(0,0,7),(0,0,9),(0,0,11),(0,0,13),(0,0,15),
    (0,0,17),(0,0,19),(0,0,21),(0,0,23),(0,0,25),(0,0,27),(0,0,29),(0,0,31),
    (0,1,1),(0,1,5),(0,1,7),(0,1,11),(0,1,13),(0,1,17),(0,1,19),(0,1,23),
    (0,1,25),(0,1,29),(0,1,31),(0,1,35),(0,1,37),(0,1,41),(0,1,43),(0,1,47),
    (0,1,49),(0,1,53),(0,1,55),(0,1,59),(0,1,61),(0,1,65),(0,1,67),(0,1,71),
    (0,1,73),(0,1,77),(0,1,79),(0,1,83),(0,1,85),(0,1,89),(0,1,91),(0,1,95),
    (0,1,97),(0,1,101),(0,1,103),(0,1,107),(0,1,109),(0,1,113),(0,1,115),(0,1,119),
    (0,1,121),(0,1,125),(0,2,1),(0,2,5),(0,2,7),(0,2,11),(0,2,13),(0,2,17),
    (0,2,19),(0,2,23),(0,2,25),(0,2,29),(0,2,31),(0,2,35),(0,2,37),(0,2,41),
    (0,2,43),(0,2,47),(0,2,49),(0,2,53),(0,2,55),(0,2,59),(0,2,61),(0,2,65),
    (0,2,67),(0,2,71),(0,2,73),(0,2,77),(0,2,79),(0,2,83),(0,2,85),(0,2,89),
    (0,2,91),(0,2,95),(0,2,97),(0,2,101),(0,3,1),(0,3,5),(0,3,7),(0,3,11),
    (0,3,13),(0,3,17),(0,3,19),(0,3,23),(0,3,25),(0,3,29),(0,3,31),(0,4,1),
    (0,4,5),(0,4,7),(0,4,11),(0,5,1),(0,6,1),(1,0,1),(1,0,3),(1,0,5),
    (1,0,7),(1,0,9),(1,0,11),(1,0,13),(1,0,15),(1,0,17),(1,0,19),(1,0,21),
    (1,0,23),(1,0,25),(1,0,27),(1,0,29),(1,0,31),(1,0,33),(1,0,35),(1,0,37),
    (1,0,39),(1,0,41),(1,0,43),(1,0,45),(1,0,47),(1,0,49),(1,0,51),(1,0,53),
    (1,0,55),(1,0,57),(1,0,59),(1,0,61),(1,0,63),(1,1,1),(1,1,5),(1,1,7),
    (1,1,11),(1,1,13),(1,1,17),(1,1,19),(1,1,23),(1,1,25),(1,1,29),(1,1,31),
    (1,1,35),(1,1,37),(1,1,41),(1,1,43),(1,1,47),(1,1,49),(1,1,53),(1,1,55),
    (1,1,59),(1,1,61),(1,1,65),(1,1,67),(1,1,71),(1,1,73),(1,1,77),(1,1,79),
    (1,1,83),(1,1,85),(1,1,89),(1,1,91),(1,1,95),(1,1,97),(1,1,101),(1,1,103),
    (1,1,107),(1,1,109),(1,1,113),(1,1,115),(1,1,119),(1,1,121),(1,1,125),(1,1,127),
    (1,1,131),(1,1,133),(1,1,137),(1,1,139),(1,1,143),(1,1,145),(1,1,149),(1,2,1),
    (1,2,5),(1,2,7),(1,2,11),(1,2,13),(1,2,17),(1,2,19),(1,2,23),(1,2,25),
    (1,2,29),(1,2,31),(1,2,35),(1,2,37),(1,2,41),(1,3,1),(1,3,5),(1,3,7),
    (1,3,11),(1,3,13),(1,4,1),(1,5,1),(2,0,1),(2,0,3),(2,0,5),(2,0,7),
    (2,0,9),(2,0,11),(2,0,13),(2,0,15),(2,0,17),(2,0,19),(2,0,21),(2,0,23),
    (2,0,25),(2,0,27),(2,0,29),(2,0,31),(2,0,33),(2,0,35),(2,0,37),(2,0,39),
    (2,0,41),(2,0,43),(2,0,45),(2,0,47),(2,0,49),(2,0,51),(2,0,53),(2,0,55),
    (2,0,57),(2,0,59),(2,0,61),(2,0,63),(2,0,65),(2,0,67),(2,0,69),(2,0,71),
    (2,0,73),(2,0,75),(2,0,77),(2,0,79),(2,0,81),(2,0,83),(2,0,85),(2,0,87),
    (2,0,89),(2,0,91),(2,0,93),(2,0,95),(2,0,97),(2,0,99),(2,0,101),(2,0,103),
    (2,0,105),(2,0,107),(2,0,109),(2,0,111),(2,0,113),(2,0,115),(2,0,117),(2,0,119),
    (2,0,121),(2,0,123),(2,0,125),(2,0,127),(2,1,1),(2,1,5),(2,1,7),(2,1,11),
    (2,1,13),(2,1,17),(2,1,19),(2,1,23),(2,1,25),(2,1,29),(2,1,31),(2,1,35),
    (2,1,43),(2,1,47),(2,1,49),(2,1,53),(2,1,55),(2,1,59),(2,1,61),(2,2,1),
    (2,2,5),(2,2,7),(2,2,11),(2,2,17),(2,2,19),(2,3,1),(2,3,5),(2,4,1),
    (3,0,1),(3,0,3),(3,0,5),(3,0,7),(3,0,9),(3,0,11),(3,0,13),(3,0,15),
    (3,0,17),(3,0,19),(3,0,21),(3,0,23),(3,0,25),(3,0,27),(3,0,29),(3,0,31),
    (3,0,33),(3,0,35),(3,0,37),(3,0,39),(3,0,41),(3,0,43),(3,0,45),(3,0,47),
    (3,0,49),(3,0,51),(3,0,53),(3,0,55),(3,0,57),(3,0,59),(3,0,61),(3,0,63),
    (3,0,65),(3,0,67),(3,0,69),(3,0,71),(3,0,73),(3,0,75),(3,0,77),(3,0,79),
    (3,0,81),(3,0,83),(3,0,85),(3,0,87),(3,0,89),(3,0,91),(3,0,93),(3,0,95),
    (3,0,97),(3,0,101),(3,0,103),(3,0,107),(3,0,109),(3,1,1),(3,1,5),(3,1,7),
    (3,1,11),(3,1,13),(3,1,17),(3,2,1),(3,2,5),(3,3,1),(4,0,1),(4,0,3),
    (4,0,5),(4,0,7),(4,0,9),(4,0,11),(4,0,13),(4,0,15),(4,0,17),(4,0,19),
    (4,0,21),(4,0,23),(4,0,25),(4,0,27),(4,0,29),(4,0,31),(4,0,33),(4,0,35),
    (4,0,37),(4,0,39),(4,0,41),(4,0,43),(4,0,45),(4,0,47),(4,0,49),(4,0,53),
    (4,0,55),(4,1,1),(4,1,5),(4,1,7),(4,2,1),(4,3,1),(5,0,1),(5,0,3),
    (5,0,5),(5,0,7),(5,0,9),(5,0,11),(5,0,13),(5,0,15),(5,0,17),(5,0,19),
    (5,0,21),(5,0,23),(5,0,25),(5,1,1),(5,2,1),(6,0,1),(6,0,3),(6,0,5),
    (6,0,7),(6,0,9),(6,0,11),(6,0,13),(6,1,1),(7,0,1),(7,0,3),(7,0,5),
    (7,1,1),(8,0,1),(9,0,1)]

private def indices (r : ℕ) : List ℕ :=
  ((List.range 32).filter (fun i => Nat.beq (polygonal i % 16) r)).flatMap
    (fun i => (List.range 66).map (fun j => i+32*j))

private def test (r : ℕ) := check 4 65536 6250000 r highSeeds (indices r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem high_checked (j : Fin 4) :
    (List.range 4).all (fun i => test (4*j.val+i)) = true := by
  fin_cases j <;> decide +kernel

theorem upper (n : ℕ) (hl : 1048576 ≤ n) (hu : n ≤ 100000000) : Covered n := by
  have h := tile_result (f:=test) (a:=4) (b:=4) (by decide) high_checked (n%16)
    (Nat.mod_lt _ (by decide))
  exact of_check (e:=4) (L:=65536) (H:=6250000) (ss:=highSeeds) (ks:=indices (n%16))
    (by change 65536 ≤ n/16; omega) (by change n/16 ≤ 6250000; omega) h

end Hendecagonal

/-! # The interval above the proposed maximum -/
namespace Hendecagonal

private def lowSeeds : List (ℕ × ℕ × ℕ) :=
  [
    (1,0,1),(1,0,3),(1,1,1),(1,1,5),(1,1,7),(1,1,11),(1,1,13),(1,2,1),
    (1,2,5),(1,2,7),(1,2,11),(1,2,13),(1,2,17),(1,2,19),(1,2,23),(1,2,25),
    (1,2,29),(1,2,31),(1,2,35),(1,2,37),(1,3,1),(1,3,5),(1,3,7),(1,3,11),
    (1,3,13),(1,3,17),(1,3,19),(1,3,23),(1,3,25),(1,4,1),(1,4,5),(1,4,7),
    (1,5,1),(2,0,1),(2,0,3),(2,0,5),(2,0,7),(2,1,1),(2,1,5),(2,1,7),
    (2,1,11),(2,1,13),(2,1,17),(2,1,19),(2,1,23),(2,1,25),(2,1,29),(2,2,1),
    (2,2,5),(2,2,7),(2,2,11),(2,2,13),(2,2,17),(2,2,19),(2,2,23),(2,2,25),
    (2,2,29),(2,2,31),(2,2,35),(2,2,37),(2,3,1),(2,3,5),(2,3,7),(2,3,11),
    (2,4,1),(2,5,1),(3,0,1),(3,0,3),(3,0,5),(3,0,7),(3,0,9),(3,0,11),
    (3,0,13),(3,0,15),(3,1,1),(3,1,5),(3,1,7),(3,1,11),(3,1,13),(3,1,17),
    (3,1,19),(3,1,23),(3,1,25),(3,1,29),(3,1,31),(3,1,35),(3,1,37),(3,1,41),
    (3,1,43),(3,1,47),(3,1,49),(3,2,1),(3,2,5),(3,2,7),(3,2,11),(3,2,13),
    (3,2,17),(3,3,1),(3,3,5),(3,4,1),(4,0,1),(4,0,3),(4,0,5),(4,0,7),
    (4,0,9),(4,0,11),(4,0,13),(4,0,15),(4,0,17),(4,0,19),(4,0,21),(4,0,23),
    (4,0,25),(4,0,27),(4,0,29),(4,0,31),(4,1,1),(4,1,5),(4,1,7),(4,1,11),
    (4,1,13),(4,1,17),(4,1,19),(4,1,23),(4,1,25),(4,2,1),(4,2,5),(4,2,7),
    (4,3,1),(5,0,1),(5,0,3),(5,0,5),(5,0,7),(5,0,9),(5,0,11),(5,0,13),
    (5,0,15),(5,0,17),(5,0,19),(5,0,21),(5,0,23),(5,0,25),(5,0,27),(5,0,29),
    (5,0,31),(5,0,33),(5,0,35),(5,0,37),(5,0,39),(5,0,41),(5,0,43),(5,1,1),
    (5,1,5),(5,1,7),(5,2,1),(6,0,1),(6,0,3),(6,0,5),(6,0,7),(6,0,9),
    (6,0,11),(6,0,13),(6,0,15),(6,0,17),(6,0,19),(6,1,1),(6,2,1),(7,0,1),
    (7,0,3),(7,0,5),(7,0,7),(7,0,9),(7,1,1),(8,0,1),(8,0,3),(8,0,5),
    (9,0,1),(10,0,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem low_checked :
    check 0 105713 1048575 0 lowSeeds (List.range 483) = true := by decide +kernel

theorem lower (n : ℕ) (hl : 105712 < n) (hu : n ≤ 1048575) : Covered n := by
  apply of_check (e:=0) (L:=105713) (H:=1048575) (ss:=lowSeeds) (ks:=List.range 483)
  · simp only [pow_zero,Nat.div_one]; omega
  · simpa using hu
  · simpa only [pow_zero,Nat.mod_one] using low_checked

theorem finite (n : ℕ) (hl : 105712 < n) (hu : n ≤ 100000000) : Covered n := by
  by_cases h : n < 1048576
  · exact lower n hl (by omega)
  · exact upper n (by omega) hu

theorem initial (n : ℕ) (hl : 105712 < n) (hu : n ≤ 2592000000) : Covered n := by
  rcases le_total n 100000000 with h | h
  · exact finite n hl h
  · exact extension n h hu

end Hendecagonal

/-! # Smooth congruences for even indices

Adapted to the 11-gonal polynomial from the argument of @William7743
and @jh005479-sudo in the pentagonal problem, see
https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/reductions/oeis-a373421.R1.H2.R2.lean
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

theorem even_index (x : ℕ) : polygonal (2*x) = x*(18*x-7) := by
  unfold polygonal
  rw [show 9*(2*x)=18*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(18*x-7) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 7≤18*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring

/-- Even-indexed 11-gonal numbers permute the residues modulo any 2-3-smooth modulus. -/
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(18*x-7)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 18*((x+y).val:ℤ)-7
    have h2 : IsCoprime z 2 := ⟨-1, 9*((x+y).val:ℤ)-3, by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 6*((x+y).val:ℤ)-2, by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 18*(x+y)-7 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(18*(x.val : ZMod t)-7) = _
  rwa [ZMod.natCast_zmod_val]

theorem polygonal_even_modEq {m a b : ℕ} (h : a ≡ b [MOD m]) :
    polygonal (2 * a) ≡ polygonal (2 * b) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index, cast_even_index, (ZMod.natCast_eq_natCast_iff ..).mpr h]

theorem scaled {m : ℕ} (hm : Chain m) (a : ℕ) : Chain (2^a*m) := by
  rw [Nat.mul_comm]
  exact hm.power (by decide) (by have h := hm.self; have h' := hm.pos; omega) a

theorem monotone (i j : ℕ) (h : i ≤ j) :
    polygonal (2*i) ≤ polygonal (2*j) := by
  rw [even_index, even_index]
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 18 h) _)

end Hendecagonal

/-! # Both index parities fit in a common interval -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def index (odd : Bool) (v : ℕ) := if odd then 2*v+1 else 2*v

theorem odd_index (v : ℕ) : polygonal (2*v+1) = v*(18*v+11)+1 := by
  unfold polygonal
  rw [show 9*(2*v+1)-7 = 18*v+2 by omega,
    show (2*v+1)*(18*v+2) = 2*(v*(18*v+11)+1) by ring,
    Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem index_bounds (odd : Bool) (v : ℕ) :
    polygonal (2*v) ≤ polygonal (index odd v) ∧ polygonal (index odd v) < 18*(v+1)^2 := by
  have h := Nat.mul_le_mul_left v (Nat.sub_le (18*v) 7)
  cases odd
  · change polygonal (2*v) ≤ polygonal (2*v) ∧ polygonal (2*v) < _
    rw [even_index]
    exact ⟨le_rfl, h.trans_lt (by nlinarith)⟩
  · change polygonal (2*v) ≤ polygonal (2*v+1) ∧ polygonal (2*v+1) < _
    rw [even_index,odd_index]
    exact ⟨h.trans (by nlinarith),by nlinarith⟩

theorem index_modEq (odd : Bool) {m a b : ℕ} (h : a ≡ b [MOD m]) :
    polygonal (index odd a) ≡ polygonal (index odd b) [MOD m] := by
  cases odd
  · exact polygonal_even_modEq h
  · change polygonal (2*a+1) ≡ polygonal (2*b+1) [MOD m]
    rw [odd_index,odd_index]
    exact (h.mul ((h.mul_left 18).add_right 11)).add_right 1

end Hendecagonal

/-! # Lifting a successful remainder to a representation

Adapted from our pentagonal proof in PR #301428, using the paired lifts and
window idea of @xor2k, with new constants, prime powers and varying periods.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Root (n z N x : ℕ) : Prop :=
  ∃ odd : Bool, ∃ r < z, polygonal (index odd (r + z*x)) ≡ n [MOD z*N]

structure Band (n z L H : ℕ) : Prop where
  half : ∃ a b : ℕ, z = 2*(2^a*3^b)
  low : 18 * L^2 * z^2 ≤ n
  high : n ≤ 18 * H^2 * z^2

theorem Band.scale {n z L H : ℕ} (hb : Band n z L H) : ∃ a b : ℕ, z = 2^a*3^b := by
  obtain ⟨a,b,h⟩ := hb.half
  exact ⟨a+1,b,by rw [h,pow_succ]; ring⟩

theorem scaled_smooth {m z : ℕ} (hp : Chain m) (hm : 2 ≤ m)
    (hs : ∃ a b : ℕ, z = 2^a*3^b) : Chain (z*m) := by
  obtain ⟨a,b,rfl⟩ := hs
  have hv := hp.self
  have h := scaled (hp.power (show 0 < 3 by decide) (by omega) b) a
  rwa [show 2^a*3^b*m = 2^a*(m*3^b) by ring]

theorem window {n z N x m w L H : ℕ} (hb : Band n z L H) (hx : Root n z N x)
    (hp : Chain (2*m)) (hm : 2 ≤ 2*m) (hd : m ∣ N) (hw : w ≤ ∑ d ∈ (2*m).divisors,d)
    (hl : x%m < L) (hu : 18*H^2 ≤ m*w/2 + polygonal (2*(x%m))) : Covered n := by
  obtain ⟨odd,r,hr,hroot⟩ := hx
  have hlo := (Nat.mul_le_mul_right (z^2) (Nat.mul_le_mul_left 18
    (Nat.pow_le_pow_left (show x%m+1 ≤ L from hl) 2))).trans hb.low
  have hu' : 2*(18*H^2) ≤ m*w + 2*polygonal (2*(x%m)) := by omega
  have hhi := Nat.mul_le_mul_left 2 hb.high
  rw [← Nat.mul_assoc] at hhi
  have hn := hhi.trans (Nat.mul_le_mul_right (z^2) hu')
  have hz : 0 < z := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  let j := x % m
  let v := r + z * j
  have hv : v < z * (j + 1) := by dsimp [v]; rw [Nat.mul_succ]; omega
  obtain ⟨hmin,hmax⟩ := index_bounds odd v
  have hlt : polygonal (index odd v) < n := calc
    polygonal (index odd v) < 18*(v+1)^2 := hmax
    _ ≤ 18 * (z * (j + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show v+1 ≤ z*(j+1) from hv) _)
    _ = (18 * (j + 1) ^ 2) * z ^ 2 := by ring
    _ ≤ n := hlo
  have hge : polygonal (2 * j) * z ^ 2 ≤ polygonal (index odd v) := by
    refine le_trans ?_ hmin
    rw [even_index, even_index]
    have hzj : z * j ≤ v := Nat.le_add_left _ _
    calc
      j * (18 * j - 7) * z ^ 2 = (z * j) * (z * (18 * j - 7)) := by ring
      _ ≤ (z * j) * (18 * (z * j) - 7) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub_left_distrib, show z * (18 * j) = 18 * (z * j) by ring]
        exact Nat.sub_le_sub_left (by omega) _
      _ ≤ v * (18 * v - 7) :=
        Nat.mul_le_mul hzj (Nat.sub_le_sub_right (Nat.mul_le_mul_left 18 hzj) _)
  have hred : v ≡ r + z * x [MOD z * m] :=
    ((Nat.mod_modEq x m).mul_left' z).add_left r
  have hcongr := (index_modEq odd hred).trans (hroot.of_dvd (Nat.mul_dvd_mul_left z hd))
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcongr
  have he : z * m * q + polygonal (index odd v) = n := by omega
  have hqpos : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at he
    omega
  obtain ⟨a,b,he'⟩ := hb.half
  let t := 2^a*3^b
  have htm : z*m = t*(2*m) := by rw [he']; dsimp [t]; ring
  have hch : Chain (z*m) := htm.symm ▸ scaled_smooth hp hm ⟨a,b,rfl⟩
  have hqs : t*w ≤ ∑ d ∈ (z*m).divisors,d := by
    rw [htm]
    exact (Nat.mul_le_mul_left t hw).trans (sigma_mul_lower t (2*m) (by dsimp [t]; positivity) hp.pos)
  have hqle : q ≤ t*w := by
    apply Nat.le_of_mul_le_mul_left _ hch.pos
    have heq : (m*w + 2*polygonal (2*j))*z^2 =
        2*(z*m*(t*w)) + 2*(polygonal (2*j)*z^2) := by rw [he']; dsimp [t]; ring
    change 2*n ≤ (m*w + 2*polygonal (2*j))*z^2 at hn
    rw [heq] at hn
    omega
  exact ⟨z*m*q,index odd v,hch.mul hqpos ((hqle.trans hqs).trans (Nat.le_succ _)),he⟩

theorem seed_formula {a b q j : ℕ} (ha : 1 ≤ a) (hq : q.Prime)
    (hc : (2*3).Coprime q) (hl : j = 0 ∨ q ≤ geom 2 a * geom 3 b + 1) :
    let m := 2^a*3^b*q^j
    Chain m ∧ 2 ≤ m ∧ geom 2 a * geom 3 b * geom q j = ∑ d ∈ m.divisors,d := by
  dsimp only
  rw [weight_eq] at hl ⊢
  have hc' : (2^a*3^b).Coprime (q^j) :=
    ((hc.of_dvd_left (dvd_mul_right _ _)).pow_left a).mul_left
      ((hc.of_dvd_left (dvd_mul_left _ _)).pow_left b) |>.pow_right j
  refine ⟨?_,?_,?_⟩
  · rcases hl with rfl | h
    · simpa using smooth a b ha
    · exact (smooth a b ha).power hq.pos h j
  · have h : 2 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    exact h.trans ((Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^b)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _)))
  · rw [Nat.Coprime.sum_divisors_mul hc',Nat.sum_divisors_prime_pow hq,geom_eq]

end Hendecagonal

/-! # Propagating possible remainders between different periods

A successful representation rules out any remainder giving it. To move a
set of possible failures from period t to period p, keep all residues
modulo gcd(t,p) that occur in it, then take their full preimage modulo p.
Only the inclusion from actual failures to marked bits is required.
-/
namespace Hendecagonal

def lowBits (w : ℕ) := (1 <<< w) - 1

theorem lowBits_test (w x : ℕ) :
    (lowBits w).testBit x = decide (x < w) := by
  rw [lowBits,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

def spread (m v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => spread m v i ||| (v <<< (i*m))

def gather (m v : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => gather m v i ||| (v >>> (i*m))

def transfer (t p v : ℕ) :=
  if Nat.beq t 1 then lowBits p else
  let g := Nat.gcd t p
  spread g ((gather g v (t/g)) &&& lowBits g) (p/g)

theorem spread_hit {m v i j r : ℕ} (hj : j < i) (hr : v.testBit r = true) :
    (spread m v i).testBit (j*m+r) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inl (ih h)
    · right
      simpa only [Nat.testBit_shiftLeft,Nat.le_add_right,decide_true,Bool.true_and,
        Nat.add_sub_cancel_left]

theorem gather_hit {m v i j r : ℕ} (hj : j < i) (hr : v.testBit (j*m+r) = true) :
    (gather m v i).testBit r = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [gather,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr hr

theorem transfer_hit {t p v X : ℕ} (ht : 0 < t) (hp : 0 < p)
    (hx : v.testBit (X%t) = true) : (transfer t p v).testBit (X%p) = true := by
  unfold transfer
  split
  · exact (lowBits_test _ _).trans (decide_eq_true (Nat.mod_lt _ hp))
  let g := Nat.gcd t p
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ht
  have dec (d : ℕ) (hd : g ∣ d) (h : 0 < d) :
      (X%d)/g < d/g ∧ X%d = ((X%d)/g)*g + X%g := by
    constructor
    · rw [Nat.div_lt_iff_lt_mul hg,Nat.div_mul_cancel hd]
      exact Nat.mod_lt _ h
    · have hh := Nat.mod_add_div (X%d) g
      rw [Nat.mod_mod_of_dvd _ hd, Nat.mul_comm g, Nat.add_comm] at hh
      exact hh.symm
  obtain ⟨h₁,h₂⟩ := dec t (Nat.gcd_dvd_left _ _) ht
  obtain ⟨h₃,h₄⟩ := dec p (Nat.gcd_dvd_right _ _) hp
  rw [h₂] at hx
  rw [h₄]
  apply spread_hit h₃
  rw [Nat.testBit_and,lowBits_test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨gather_hit h₁ hx,Nat.mod_lt _ hg⟩

/-- Repeat a successful interval by doubling. Only soundness is needed,
so a short repetition can never create an incorrect certificate. -/
def repeatBits (m v : ℕ) : ℕ → ℕ
  | 0 => v
  | i+1 =>
    let u := repeatBits m v i
    u ||| (u <<< (m*2^i))

theorem repeatBits_sound {m v i y : ℕ} (h : (repeatBits m v i).testBit y = true) :
    ∃ u, v.testBit u = true ∧ u ≡ y [MOD m] := by
  induction i generalizing y with
  | zero => exact ⟨y,h,Nat.ModEq.refl _⟩
  | succ i ih =>
    simp only [repeatBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hy,h⟩
    · exact ih h
    obtain ⟨u,hu,he⟩ := ih h
    refine ⟨u,hu,he.trans ?_⟩
    rw [Nat.modEq_iff_dvd' (Nat.sub_le ..),Nat.sub_sub_self hy]
    exact dvd_mul_right _ _

end Hendecagonal

/-! # Read intervals in either direction

The reverse coordinate for a quotient x is -1-x. It takes [lo,hi) to
[m-hi,m-lo) modulo m and avoids having to reverse a large bit mask.
-/
namespace Hendecagonal

def Locates (rev : Bool) (p y x : ℕ) : Prop :=
  if rev then y+x+1 ≡ 0 [MOD p] else y ≡ x [MOD p]

theorem Locates.reduce {rev : Bool} {p y x m i : ℕ} (h : Locates rev p y x)
    (hd : m ∣ p) (hi : i ≡ y [MOD m]) : Locates rev m i x := by
  cases rev
  · exact hi.trans ((show y ≡ x [MOD p] from h).of_dvd hd)
  · exact ((hi.add_right x).add_right 1).trans ((show y+x+1 ≡ 0 [MOD p] from h).of_dvd hd)

theorem locate_interval {rev : Bool} {m x i lo hi : ℕ} (hu : hi ≤ m)
    (he : Locates rev m i x)
    (ht : (lowBits (hi-lo) <<< (if rev then m-hi else lo)).testBit i = true) :
    lo ≤ x%m ∧ x%m < hi := by
  rw [Nat.testBit_shiftLeft,lowBits_test,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ht
  cases rev
  · simp only [Bool.false_eq_true,↓reduceIte] at ht
    have hx : x%m = i :=
      Eq.trans (show i ≡ x [MOD m] from he).symm (Nat.mod_eq_of_lt (by omega))
    omega
  · simp only [↓reduceIte] at ht
    have h : i+(m-1-i)+1 ≡ 0 [MOD m] := by
      rw [show i+(m-1-i)+1 = m by omega,Nat.modEq_zero_iff_dvd]
    have hc : x ≡ m-1-i [MOD m] := Nat.ModEq.add_left_cancel' i
      (Nat.ModEq.add_right_cancel' 1 ((show i+x+1 ≡ 0 [MOD m] from he).trans h.symm))
    have hx : x%m = m-1-i := Eq.trans hc (Nat.mod_eq_of_lt (by omega))
    omega

end Hendecagonal

/-! # Admissible multipliers for a smooth number

A triple (c, f, r) means that multiplying m by c gives another prime
chain with divisor sum at least f times as large whenever m is a smooth
even number with divisor sum at least r-1.
-/
namespace Hendecagonal

abbrev Seed := ℕ × ℕ × ℕ

def Valid (s : Seed) : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → s.2.2 ≤ geom 2 a * geom 3 b + 1 →
    let m := 2^a*3^b*s.1
    Chain m ∧ 2 ≤ m ∧ geom 2 a * geom 3 b * s.2.1 ≤ ∑ d ∈ m.divisors,d

def powerSeed (q j : ℕ) : Seed := (q^j,geom q j,if Nat.beq j 0 then 0 else q)

theorem power_valid {q : ℕ} (hq : q.Prime) (hc : (2*3).Coprime q) (j : ℕ) :
    Valid (powerSeed q j) := by
  intro a b ha hs
  have ht : j = 0 ∨ q ≤ geom 2 a * geom 3 b + 1 := by
    by_cases h : j = 0
    · exact .inl h
    right
    simpa only [powerSeed,Nat.beq_eq,h,↓reduceIte] using hs
  obtain ⟨hm,h₂,he⟩ := seed_formula ha hq hc ht
  exact ⟨hm,h₂,he.le⟩

def gridSeeds (q r : ℕ) : List Seed :=
  [(1,1,0),(q,q+1,q),(r,r+1,r),(q*r,(q+1)*(r+1),q)]

theorem grid_valid {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hc : (2*3).Coprime (q*r)) (hd : q.Coprime r) (he : r ≤ q^2) :
    ∀ s ∈ gridSeeds q r, Valid s := by
  have hq' := hc.of_dvd_right (dvd_mul_right q r)
  have hr' := hc.of_dvd_right (dvd_mul_left r q)
  simp only [gridSeeds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  refine ⟨?_,?_,?_,?_⟩
  · exact power_valid hq hq' 0
  · simpa [powerSeed,geom,add_comm] using power_valid hq hq' 1
  · simpa [powerSeed,geom,add_comm] using power_valid hr hr' 1
  intro a b ha hs
  change q ≤ geom 2 a * geom 3 b + 1 at hs
  obtain ⟨hm,h₂,hw⟩ := seed_formula (j:=1) ha hq hq' (.inr hs)
  simp only [pow_one,geom,zero_add,add_comm 1 q] at hm h₂ hw
  have hrm : (2^a*3^b*q).Coprime r :=
    (((hr'.of_dvd_left (dvd_mul_right _ _)).pow_left a).mul_left
      ((hr'.of_dvd_left (dvd_mul_left _ _)).pow_left b)).mul_left hd
  have hrw : r ≤ (∑ d ∈ (2^a*3^b*q).divisors,d)+1 := by
    rw [← hw]
    have := Nat.mul_le_mul_right (q+1) hs
    nlinarith
  dsimp only
  rw [← Nat.mul_assoc (2^a*3^b)]
  refine ⟨hm.step hr hrw,h₂.trans (Nat.le_mul_of_pos_right _ hr.pos),?_⟩
  rw [Nat.Coprime.sum_divisors_mul hrm, ← hw, ← Nat.mul_assoc]
  have hh : (∑ d ∈ r.divisors,d) = r+1 := by
    have hh : (∑ d ∈ (r^1).divisors,d) = geom r 1 := by
      rw [Nat.sum_divisors_prime_pow hr,geom_eq]
    simpa [geom,add_comm] using hh
  rw [hh]

end Hendecagonal

/-! # Certified intervals for a single period

Only the inequality at the proposed lower endpoint is trusted after
checking it. Monotonicity takes care of the rest of the interval.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

def cut (V : ℕ) := if Nat.beq V 0 then 0 else (7 + (49 + 72*(V-1)).sqrt)/36 + 1

def interval (rev : Bool) (L H N a b : ℕ) (c : Seed) : ℕ :=
  let m := 2^a*3^b*c.1
  let s := geom 2 (a+1) * geom 3 b
  let w := s * c.2.1
  let lo := cut (18*H^2 - m*w/2)
  let hi := min L m
  if Nat.ble c.2.2 (s+1) &&
      Nat.beq (N%m) 0 && Nat.ble (lo+1) hi &&
      Nat.ble (18*H^2) (m*w/2 + lo*(18*lo-7)) then
    lowBits (hi-lo) <<< (if rev then m-hi else lo)
  else 0

def Candidate (rev : Bool) (n z N X : ℕ) := ∃ x, Root n z N x ∧ Locates rev N X x

theorem Root.front {n z N X : ℕ} (h : Root n z N X) : Candidate false n z N X :=
  ⟨X,h,Nat.ModEq.refl _⟩

theorem interval_sound {rev : Bool} {n z N x L H a b y : ℕ} {c : Seed}
    (hc : Valid c) (hb : Band n z L H) (hx : Candidate rev n z N x)
    (hy : y ≡ x [MOD 2^a*3^b*c.1])
    (h : (interval rev L H N a b c).testBit y = true) : Covered n := by
  unfold interval at h
  dsimp only at h
  split at h
  next hh =>
    simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hh
    obtain ⟨⟨⟨hs,hN⟩,_⟩,hw⟩ := hh
    obtain ⟨hm,h₂,hsig⟩ := hc (a+1) b (by omega) hs
    rw [show 2^(a+1)*3^b*c.1 = 2*(2^a*3^b*c.1) by rw [pow_succ]; ring] at hm h₂ hsig
    obtain ⟨x',hx',hr'⟩ := hx
    have hr := hr'.reduce (Nat.dvd_of_mod_eq_zero hN) hy
    obtain ⟨hl,hu⟩ := locate_interval (min_le_right _ _) hr h
    apply window hb hx' hm h₂ (Nat.dvd_of_mod_eq_zero hN) hsig (lt_min_iff.mp hu).1
    have hc' := monotone _ _ hl
    rw [even_index] at hc'
    exact hw.trans (Nat.add_le_add_left hc' _)
  next => simp at h

/-- First join all intervals with a fixed seed, doubling the
current mask on each step up the powers of two. -/
def stack (rev : Bool) (L H N b : ℕ) (c : Seed) : ℕ → ℕ
  | 0 => interval rev L H N 0 b c
  | a+1 =>
    let m := 2^(a+1)*3^b*c.1
    if Nat.ble (18*H^2) (m*(geom 2 (a+2)*geom 3 b*c.2.1)/2 + 18*(min m L)^2) then
      interval rev L H N (a+1) b c |||
        repeatBits (2^a*3^b*c.1) (stack rev L H N b c a) 1
    else 0

theorem stack_sound {rev : Bool} {n z N x L H A b y : ℕ} {c : Seed}
    (hc : Valid c) (hb : Band n z L H) (hx : Candidate rev n z N x)
    (hy : y ≡ x [MOD 2^A*3^b*c.1])
    (ht : (stack rev L H N b c A).testBit y = true) : Covered n := by
  induction A generalizing y with
  | zero => exact interval_sound hc hb hx hy ht
  | succ a ih =>
    simp only [stack] at ht
    split at ht
    case isFalse => simp at ht
    rw [Nat.testBit_or,Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact interval_sound hc hb hx hy h
    · obtain ⟨u,hu,he⟩ := repeatBits_sound h
      have hd : 2^a*3^b*c.1 ∣ 2^(a+1)*3^b*c.1 :=
        by exact ⟨2, by rw [pow_succ]; ring⟩
      exact ih (he.trans (hy.of_dvd hd)) hu

def success (rev : Bool) (L H N p A b : ℕ) : List Seed → ℕ
  | [] => 0
  | c :: cs =>
    let m := 2^A*3^b*c.1
    let v := if Nat.beq (p%m) 0 then
      repeatBits m (stack rev L H N b c A) ((p/m).log2+2) else 0
    v ||| success rev L H N p A b cs

theorem success_sound {rev : Bool} {n z N x L H p A b y : ℕ} {cs : List Seed}
    (hc : ∀ c ∈ cs, Valid c) (hb : Band n z L H) (hx : Candidate rev n z N x)
    (hy : y ≡ x [MOD p]) (ht : (success rev L H N p A b cs).testBit y = true) :
    Covered n := by
  induction cs with
  | nil => simp [success] at ht
  | cons c cs ih =>
    simp only [success,Nat.testBit_or,Bool.or_eq_true] at ht
    rw [List.forall_mem_cons] at hc
    rcases ht with h|h
    · split at h
      next hp =>
        rw [Nat.beq_eq] at hp
        obtain ⟨i,hi,he⟩ := repeatBits_sound h
        exact stack_sound hc.1 hb hx (he.trans (hy.of_dvd (Nat.dvd_of_mod_eq_zero hp))) hi
      next => simp at h
    · exact ih hc.2 h

end Hendecagonal

/-! # A finite test for all quotient residues in a band

A single prime uses two positions X and X+D. Two primes can require
a rectangle of four positions. A zero shift repeats a position.
-/
namespace Hendecagonal

def Quad (rev : Bool) (n z N X D E : ℕ) : Prop :=
  Candidate rev n z N X ∧ Candidate rev n z N (X+D) ∧
    Candidate rev n z N (X+E) ∧ Candidate rev n z N (X+(D+E))

/-- Cap the exponent to limit the size of the periods. The selected
fraction affects efficiency only. The check certifies every interval. -/
def top (H b : ℕ) :=
  let n := 21*H/(10*3^b)
  if Nat.beq n 0 then 0 else n.log2 + 1

def advance (rev : Bool) (cs : List Seed) (L H N Q D E b : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let A := top H b
  let p := 2^A*3^b*Q
  let v := success rev L H N p A b cs
  let ok := v ||| (v >>> (D%p)) ||| (v >>> (E%p)) ||| (v >>> ((D+E)%p))
  (p, transfer s.1 p s.2 &&& (lowBits p ^^^ ok))

def track (rev : Bool) (cs : List Seed) (L H N Q D E : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (1,1)
  | b+1,start => advance rev cs L H N Q D E start (track rev cs L H N Q D E b (start+1))

def Marked (X : ℕ) (s : ℕ × ℕ) := 0 < s.1 ∧ s.2.testBit (X%s.1) = true

theorem advance_miss {rev : Bool} {cs : List Seed} {n z N X L H Q D E b : ℕ} {s : ℕ × ℕ}
    (hq : 0 < Q) (hc : ∀ c ∈ cs, Valid c) (hb : Band n z L H)
    (hx : Quad rev n z N X D E) (hn : ¬Covered n)
    (hs : Marked X s) : Marked X (advance rev cs L H N Q D E b s) := by
  let A := top H b
  let p := 2^A*3^b*Q
  let v := success rev L H N p A b cs
  have hp : 0 < p := by dsimp [p]; positivity
  have h₁ : v.testBit (X%p) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hn (success_sound hc hb hx.1 (Nat.mod_modEq X p) h)
  have shift (d : ℕ) (hy : Candidate rev n z N (X+d)) :
      v.testBit (d%p + X%p) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have hmod : d%p + X%p ≡ X+d [MOD p] := by
      rw [add_comm]
      exact (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
    exact hn (success_sound hc hb hy hmod h)
  refine ⟨hp,?_⟩
  change (transfer s.1 p s.2 &&& (lowBits p ^^^
    (v ||| (v >>> (D%p)) ||| (v >>> (E%p)) ||| (v >>> ((D+E)%p))))).testBit (X%p) = true
  simp only [Nat.testBit_and,Nat.testBit_xor,lowBits_test,Nat.testBit_or,
    Nat.testBit_shiftRight,h₁,shift D hx.2.1,shift E hx.2.2.1,shift (D+E) hx.2.2.2,
    transfer_hit hs.1 hp hs.2,decide_eq_true (Nat.mod_lt _ hp)]
  rfl

theorem track_miss {rev : Bool} {cs : List Seed} {n z N X L H Q D E : ℕ} (B start : ℕ)
    (hq : 0 < Q) (hc : ∀ c ∈ cs, Valid c) (hb : Band n z L H)
    (hx : Quad rev n z N X D E) (hn : ¬Covered n) :
    Marked X (track rev cs L H N Q D E B start) := by
  induction B generalizing start with
  | zero => simp [Marked,track,Nat.mod_one,Nat.testBit_zero]
  | succ b ih => exact advance_miss hq hc hb hx hn (ih (start+1))

end Hendecagonal

/-! # Two roots, measured in steps of a smooth modulus -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Split (n Q q : ℕ) : Prop :=
  ∃ u v, polygonal (2*u) ≡ n [MOD Q] ∧ polygonal (2*v) ≡ n [MOD Q] ∧ ¬ u ≡ v [MOD q]

theorem lift_one {t Q : ℕ} (hQ : 0 < Q) (hc : t.Coprime Q) (s u : ℕ) :
    ∃ i < Q, s+t*i ≡ u [MOD Q] := by
  have : NeZero Q := ⟨hQ.ne'⟩
  let r := ZMod.unitOfCoprime t hc
  let z : ZMod Q := ↑r⁻¹ * ((u : ZMod Q) - s)
  refine ⟨z.val,ZMod.val_lt _,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  change (s : ZMod Q) + ↑t * (↑r⁻¹ * (↑u - ↑s)) = ↑u
  rw [← ZMod.coe_unitOfCoprime _ hc, ← mul_assoc]
  rw [show (↑r : ZMod Q)*↑r⁻¹ = 1 by simp,one_mul,add_sub_cancel]

theorem short_arc {i j Q q : ℕ} (hi : i < Q) (hj : j < Q)
    (hd : q ∣ Q) (hs : ¬ i ≡ j [MOD q]) :
    ∃ a d, 0 < d ∧ d ≤ Q/2 ∧ ¬ q ∣ d ∧
      ((a ≡ i [MOD Q] ∧ a+d ≡ j [MOD Q]) ∨ (a ≡ j [MOD Q] ∧ a+d ≡ i [MOD Q])) := by
  wlog hij : i ≤ j generalizing i j
  · obtain ⟨a,d,h₁,h₂,h₃,h₄⟩ := this hj hi (fun h => hs h.symm) (by omega)
    exact ⟨a,d,h₁,h₂,h₃,h₄.symm⟩
  have hne : i ≠ j := fun e => hs (e ▸ Nat.ModEq.refl _)
  by_cases h : j-i ≤ Q/2
  · refine ⟨i,j-i,by omega,h,fun h' => hs ((Nat.modEq_iff_dvd' hij).mpr h'),Or.inl ⟨.refl _,?_⟩⟩
    rw [Nat.add_sub_of_le hij]
  have hh : i+Q ≡ i [MOD Q] := by simp [Nat.ModEq]
  refine ⟨j,i+Q-j,by omega,by omega,?_,Or.inr ⟨.refl _,?_⟩⟩
  · intro h'
    have ht := (Nat.modEq_iff_dvd' (by omega : j ≤ i+Q)).mpr h'
    exact hs (ht.trans (hh.of_dvd hd)).symm
  · rwa [Nat.add_sub_of_le (by omega : j ≤ i+Q)]

def PairRoots (n z N x D : ℕ) : Prop :=
  ∃ r < z, polygonal (2*(r+z*x)) ≡ n [MOD z*N] ∧
    polygonal (2*(r+z*(x+D))) ≡ n [MOD z*N]

theorem PairRoots.toRoots {n z N x D : ℕ} (h : PairRoots n z N x D) :
    Root n z N x ∧ Root n z N (x+D) := by
  obtain ⟨r,hr,hx,hy⟩ := h
  exact ⟨⟨false,r,hr,hx⟩,⟨false,r,hr,hy⟩⟩

theorem pair_lifts {n z M Q q : ℕ} (hz : ∃ a b : ℕ, z = 2^a * 3^b)
    (hM : ∃ a b : ℕ, M = 2^a * 3^b) (hQ : 0 < Q) (hd : q ∣ Q) (hc : (2*3).Coprime Q)
    (hs : Split n Q q) :
    ∃ x d, 0 < d ∧ d ≤ Q/2 ∧ ¬q ∣ d ∧ PairRoots n z (M*Q) x (M*d) := by
  obtain ⟨a,b,hz'⟩ := hz
  obtain ⟨A,B,hM'⟩ := hM
  have hp : 0 < z := by rw [hz']; positivity
  let t := z*M
  have ht : 2^(a+A)*3^(b+B) = t := by dsimp [t]; rw [hz',hM',pow_add,pow_add]; ring
  have hc' : t.Coprime Q := by
    rw [← ht]
    exact ((hc.of_dvd_left (dvd_mul_right _ _)).pow_left _).mul_left
      ((hc.of_dvd_left (dvd_mul_left _ _)).pow_left _)
  obtain ⟨s,_,hse⟩ := even_index_surjective (a+A) (b+B) n
  rw [ht] at hse
  obtain ⟨u,v,hu,hv,hdif⟩ := hs
  obtain ⟨i,hi,hui⟩ := lift_one hQ hc' s u
  obtain ⟨j,hj,hvj⟩ := lift_one hQ hc' s v
  have hdiff : ¬ i ≡ j [MOD q] := by
    intro h
    exact hdif ((hui.of_dvd hd).symm.trans (((h.mul_left t).add_left s).trans (hvj.of_dvd hd)))
  obtain ⟨k,d,hd₁,hd₂,hd₃,hk⟩ := short_arc hi hj hd hdiff
  have make (l : ℕ) (hl : polygonal (2*(s+t*l)) ≡ n [MOD Q]) :
      polygonal (2*(s%z+z*(s/z+M*l))) ≡ n [MOD z*(M*Q)] := by
    rw [Nat.mul_add z,← Nat.add_assoc,Nat.mod_add_div,← Nat.mul_assoc z M l,← Nat.mul_assoc z M Q]
    refine (Nat.modEq_and_modEq_iff_modEq_mul hc').mp ⟨?_,hl⟩
    exact (polygonal_even_modEq (show s+t*l ≡ s [MOD t] from Nat.add_mul_mod_self_left ..)).trans hse
  have root (l : ℕ) (hl : l ≡ i [MOD Q] ∨ l ≡ j [MOD Q]) :
      polygonal (2*(s%z+z*(s/z+M*l))) ≡ n [MOD z*(M*Q)] := by
    apply make
    rcases hl with h | h
    · exact (polygonal_even_modEq (((h.mul_left t).add_left s).trans hui)).trans hu
    · exact (polygonal_even_modEq (((h.mul_left t).add_left s).trans hvj)).trans hv
  refine ⟨s/z+M*k,d,hd₁,hd₂,hd₃,s%z,Nat.mod_lt _ hp,root _ (hk.imp And.left And.left),?_⟩
  rw [Nat.add_assoc,← Nat.mul_add]
  exact root _ (hk.symm.imp And.right And.right)

end Hendecagonal

/-! # An odd-indexed partner for every even-indexed pair

Put U(k) = k(9k-7)/2. The two factors in
U(2v+1) - U(2u) = (2v+1-2u)(9(u+v)+1)
can carry different parts of a smooth modulus. In the part coprime
to three, the same reflection exchanges the two roots.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

theorem swap_index {u v m : ℕ}
    (h : 9*(u+v)+1 ≡ 0 [MOD m] ∨ 2*v+1 ≡ 2*u [MOD m]) :
    polygonal (2*v+1) ≡ polygonal (2*u) [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [odd_index,cast_even_index]
  push_cast
  rcases h with h | h
  · have hh := (ZMod.natCast_eq_natCast_iff ..).mpr h
    push_cast at hh
    linear_combination (2*(v : ZMod m)+1-2*u)*hh
  · have hh := (ZMod.natCast_eq_natCast_iff ..).mpr h
    push_cast at hh
    linear_combination (9*((u : ZMod m)+v)+1)*hh

theorem partners {u T W R : ℕ} (hw : 0 < W) (hr : 0 < R) (hc : W.Coprime R)
    (h₉ : Nat.Coprime 9 W) (h₂ : Nat.Coprime 2 R) (ht : R ∣ T) :
    ∃ v, 9*(u+T+v)+1 ≡ 0 [MOD W] ∧
      polygonal (2*v+1) ≡ polygonal (2*(u+T)) [MOD W*R] ∧
      polygonal (2*(v+T)+1) ≡ polygonal (2*u) [MOD W*R] := by
  obtain ⟨i,_,hi⟩ := lift_one hw h₉ (9*(u+T)+1) 0
  obtain ⟨j,_,hj⟩ := lift_one hr h₂ 1 (2*u)
  obtain ⟨v,hv,hw'⟩ := Nat.chineseRemainder hc i j
  have h₁ : 9*(u+T+v)+1 ≡ 0 [MOD W] := by
    rw [show 9*(u+T+v)+1 = 9*(u+T)+1+9*v by ring]
    exact ((hv.mul_left 9).add_left _).trans hi
  have h₂' : 2*v+1 ≡ 2*u [MOD R] := by
    rw [add_comm]
    exact ((hw'.mul_left 2).add_left 1).trans hj
  have addT (x : ℕ) : x+T ≡ x [MOD R] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right x T)).mpr (by simpa) |>.symm
  refine ⟨v,h₁,?_,?_⟩
  · exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨swap_index (.inl h₁),swap_index (.inr (h₂'.trans ((addT u).mul_left 2).symm))⟩
  · refine (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨swap_index (.inl ?_),swap_index (.inr ((((addT v).mul_left 2).add_right 1).trans h₂'))⟩
    rwa [show u+(v+T) = u+T+v by ring]

def Common (n z N X D : ℕ) : Prop :=
  ∃ odd : Bool, ∃ r < z, polygonal (index odd (r+z*X)) ≡ n [MOD z*N] ∧
    polygonal (index odd (r+z*(X+D))) ≡ n [MOD z*N]

theorem reflected {n z K R X D : ℕ} (hz : 0 < z) (hk : 0 < K) (hr : 0 < R)
    (hc : (z*K).Coprime R) (h₉ : Nat.Coprime 9 (z*K)) (h₂ : Nat.Coprime 2 R)
    (hd : R ∣ D) (hs : PairRoots n z (K*R) X D) :
    ∃ Y s, Common n z (K*R) Y D ∧
      0 < s ∧ s < 18 ∧ ¬ 3 ∣ s ∧ 9*(X+D+Y)+s ≡ 0 [MOD K] := by
  obtain ⟨r,hr',hx,hy⟩ := hs
  rw [← Nat.mul_assoc z K R] at hx
  rw [← Nat.mul_assoc z K R,Nat.mul_add z,← Nat.add_assoc] at hy
  obtain ⟨v,hv,h₁,h₂'⟩ := partners (u:=r+z*X) (Nat.mul_pos hz hk) hr hc h₉ h₂
    (dvd_mul_of_dvd_right hd z)
  let Y := v/z
  have ht : 9*(r+v%z)+1+z*(9*(X+D+Y)) ≡ 0 [MOD z*K] := by
    rw [show 9*(r+v%z)+1+z*(9*(X+D+Y)) = 9*(r+z*X+z*D+(v%z+z*(v/z)))+1 by
      dsimp [Y]; ring,Nat.mod_add_div]
    exact hv
  have hz' : z ∣ 9*(r+v%z)+1 :=
    (Nat.dvd_add_left (dvd_mul_right _ _)).mp
      (Nat.modEq_zero_iff_dvd.mp (ht.of_dvd (dvd_mul_right z K)))
  obtain ⟨s,he⟩ := hz'
  refine ⟨Y,s,⟨true,v%z,Nat.mod_lt _ hz,?_,?_⟩,?_,?_,?_,?_⟩
  · change polygonal (2*(v%z+z*(v/z))+1) ≡ n [MOD z*(K*R)]
    rw [Nat.mod_add_div,← Nat.mul_assoc z K R]
    exact h₁.trans hy
  · change polygonal (2*(v%z+z*(v/z+D))+1) ≡ n [MOD z*(K*R)]
    rw [Nat.mul_add z,← Nat.add_assoc,Nat.mod_add_div,← Nat.mul_assoc z K R]
    exact h₂'.trans hx
  · by_contra! hs
    rw [show s = 0 by omega, Nat.mul_zero] at he
    omega
  · apply (Nat.mul_lt_mul_left hz).mp
    have := Nat.mod_lt v hz
    omega
  · intro h
    have hd' : 3 ∣ z*s := dvd_mul_of_dvd_right h _
    rw [← he] at hd'
    omega
  · rw [he,← Nat.mul_add] at ht
    rw [Nat.modEq_zero_iff_dvd] at ht ⊢
    rw [Nat.add_comm]
    exact (Nat.mul_dvd_mul_iff_left hz).mp ht

end Hendecagonal

/-! # Comparing two sets of missed residues by a circular shift -/
namespace Hendecagonal

def disjointShift (p v w k : ℕ) : Bool :=
  Nat.beq (v &&& ((w ||| (w <<< p)) >>> (k%p))) 0

theorem collision {p v w X Y k : ℕ} (hp : 0 < p)
    (hx : v.testBit (X%p) = true) (hy : w.testBit (Y%p) = true)
    (he : Y ≡ X+k [MOD p]) (ht : disjointShift p v w k = true) : False := by
  let t := k%p+X%p
  have hm : Y%p = t%p := by
    rw [show Y%p = (X+k)%p from he,Nat.add_mod,Nat.add_comm (X%p)]
  rw [hm] at hy
  have hh : (w ||| (w <<< p)).testBit t = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_ge t p with h | h
    · rw [Nat.mod_eq_of_lt h] at hy
      exact Or.inl hy
    · right
      have hb : t-p < p := by
        have hh := Nat.mod_lt X hp
        have hk := Nat.mod_lt k hp
        dsimp [t]
        omega
      rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt hb] at hy
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨h,hy⟩
  have h := congrArg (fun a : ℕ => a.testBit (X%p)) (Nat.beq_eq.mp ht)
  rw [Nat.testBit_and,hx,Nat.testBit_shiftRight,hh,Nat.zero_testBit] at h
  contradiction

theorem flipped_coordinates {K R X Y D I s : ℕ} (hk : 0 < K) (hr : 0 < R)
    (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD K]) (hs : 0 < s)
    (hxy : 9*(X+D+Y)+s ≡ 0 [MOD K]) :
    ∃ V, V ≡ X+(I*s-1) [MOD K] ∧ V+(Y+D)+1 ≡ 0 [MOD K*R] := by
  let V := K*R*(Y+D+1)-(Y+D+1)
  have hv : V+(Y+D)+1 ≡ 0 [MOD K*R] := by
    rw [Nat.add_assoc]
    dsimp [V]
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.mul_pos hk hr)),
      Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  refine ⟨V,?_,hv⟩
  have hd : X+D+Y+I*s ≡ 0 [MOD K] := by
    have h := hxy.mul_left I
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_zero] at h
    have ht := (hinv.symm.mul_right (X+D+Y)).add_right (I*s)
    rw [Nat.one_mul] at ht
    exact ht.trans h
  have hv' := hv.of_dvd (dvd_mul_right K R)
  apply Nat.ModEq.add_right_cancel' (Y+D+1)
  rw [show X+(I*s-1)+(Y+D+1) = X+D+Y+I*s by
    have := Nat.mul_pos hi hs
    omega,← Nat.add_assoc V]
  exact hv'.trans hd.symm

def separate (K I : ℕ) (e o : ℕ × ℕ) :=
  Nat.beq (K%e.1) 0 && Nat.beq o.1 e.1 &&
    (List.range 17).all (fun j =>
      Nat.beq ((j+1)%3) 0 || disjointShift e.1 e.2 o.2 (I*(j+1)-1))

theorem separate_sound {K I X V s : ℕ} {e o : ℕ × ℕ} (hs : 0 < s) (hu : s < 18)
    (h3 : ¬3 ∣ s) (hv : V ≡ X+(I*s-1) [MOD K]) (he : Marked X e) (ho : Marked V o)
    (ht : separate K I e o = true) : False := by
  simp only [separate,Bool.and_eq_true,Nat.beq_eq] at ht
  have h := List.all_eq_true.mp ht.2 (s-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hs,Bool.or_eq_true,Nat.beq_eq] at h
  have ho' := ho.2
  rw [ht.1.2] at ho'
  exact collision he.1 he.2 ho' (hv.of_dvd (Nat.dvd_of_mod_eq_zero ht.1.1))
    (h.resolve_left (fun h' => h3 (Nat.dvd_of_mod_eq_zero h')))

end Hendecagonal

/-! # Testing pairs and rectangles of quotient residues -/
namespace Hendecagonal

def trial (A B I Q : ℕ) (cs : List Seed) (L H D E : ℕ) : Bool :=
  let K := 2^A*Q
  let N := K*3^B
  let e := track false cs L H N Q D E B 0
  Nat.beq e.2 0 || separate K I e (track true cs L H N Q D E B 0)

def gridLine (A B I q r L H d : ℕ) : Bool :=
  (List.range (r/2)).all (fun j =>
    trial A B I (q*r) (gridSeeds q r) L H (2^A*3^B*r*d) (2^A*3^B*q*(j+1)))

def gridRow (A B I q r : ℕ) (single : Bool) (L H : ℕ) : Bool :=
  if single then gridLine A B I q r L H 0
  else (List.range (q/2)).all (fun i => gridLine A B I q r L H (i+1))

def powerSeeds (q J : ℕ) : List Seed := (List.range (J+1)).map (powerSeed q)

def pairedCheck (A B I q J L H i : ℕ) : Bool :=
  Nat.beq ((i+1)%q) 0 ||
    trial A B I (q^J) (powerSeeds q J) L H (2^A*3^B*(i+1)) 0

def row (A B I q J L H : ℕ) : Bool :=
  (List.range (q^J / 2)).all (pairedCheck A B I q J L H)

def runs (test : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | L,U,[] => Nat.ble U L
  | L,U,H::ts => test L H && runs test H U ts

abbrev covers (A B I q J : ℕ) := runs (row A B I q J)

end Hendecagonal

/-! # Mixing two shifts by the Chinese remainder theorem -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Cross (z N D E : ℕ) : Prop :=
  ∃ u v : ℕ, u.Coprime v ∧ z*N = u*v ∧ u ∣ z*D ∧ v ∣ z*E

theorem Common.middle {n z N X D E : ℕ}
    (hc : Cross z N D E) (hp : Common n z N X (D+E)) : Root n z N (X+D) := by
  obtain ⟨u,v,huv,he,hd,ht⟩ := hc
  obtain ⟨odd,r,hr,hx,hy⟩ := hp
  refine ⟨odd,r,hr,?_⟩
  rw [he] at hx hy ⊢
  apply (Nat.modEq_and_modEq_iff_modEq_mul huv).mp
  have hz (x y m : ℕ) (h : m ∣ z*y) : r+z*(x+y) ≡ r+z*x [MOD m] := by
    rw [Nat.mul_add,← Nat.add_assoc]
    exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa) |>.symm
  refine ⟨(index_modEq odd (hz X D _ hd)).trans (hx.of_dvd (dvd_mul_right _ _)),?_⟩
  rw [← Nat.add_assoc X D E] at hy
  exact (index_modEq odd (hz (X+D) E _ ht).symm).trans (hy.of_dvd (dvd_mul_left _ _))

theorem Common.four {n z N X D E : ℕ}
    (hc : Cross z N D E) (hp : Common n z N X (D+E)) :
    Root n z N X ∧ Root n z N (X+D) ∧ Root n z N (X+E) ∧ Root n z N (X+(D+E)) := by
  refine ⟨?_,hp.middle hc,?_,?_⟩
  · obtain ⟨odd,r,hr,h,_⟩ := hp
    exact ⟨odd,r,hr,h⟩
  · obtain ⟨u,v,huv,he,hd,ht⟩ := hc
    rw [Nat.add_comm D E] at hp
    exact hp.middle ⟨v,u,huv.symm,he.trans (Nat.mul_comm ..),ht,hd⟩
  · obtain ⟨odd,r,hr,_,h⟩ := hp
    exact ⟨odd,r,hr,h⟩

theorem PairRoots.front {n z N X D E : ℕ}
    (hc : Cross z N D E) (hp : PairRoots n z N X (D+E)) :
    Quad false n z N X D E := by
  have hs : Common n z N X (D+E) := ⟨false,hp⟩
  obtain ⟨hx,hd,he,ht⟩ := hs.four hc
  exact ⟨hx.front,hd.front,he.front,ht.front⟩

theorem Common.back {n z N Y V D E : ℕ}
    (hc : Cross z N D E) (hp : Common n z N Y (D+E))
    (hv : V+(Y+(D+E))+1 ≡ 0 [MOD N]) : Quad true n z N V D E := by
  obtain ⟨hy,hd,he,ht⟩ := hp.four hc
  refine ⟨⟨_,ht,hv⟩,⟨_,he,?_⟩,⟨_,hd,?_⟩,⟨_,hy,?_⟩⟩
  · change V+D+(Y+E)+1 ≡ 0 [MOD N]
    rwa [show V+D+(Y+E) = V+(Y+(D+E)) by ring]
  · change V+E+(Y+D)+1 ≡ 0 [MOD N]
    rwa [show V+E+(Y+D) = V+(Y+(D+E)) by ring]
  · change V+(D+E)+Y+1 ≡ 0 [MOD N]
    rwa [show V+(D+E)+Y = V+(Y+(D+E)) by ring]

theorem of_trial {n a L H A B I Q D E X : ℕ} {cs : List Seed}
    (hb : Band n (2^a) L H) (hq : 0 < Q) (hc : (2*3).Coprime Q)
    (hs : ∀ c ∈ cs, Valid c) (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*Q])
    (hd : 3^B ∣ D+E)
    (hc' : Cross (2^a) (2^A*3^B*Q) D E)
    (hxy : PairRoots n (2^a) (2^A*3^B*Q) X (D+E))
    (ht : trial A B I Q cs L H D E = true) : Covered n := by
  let K := 2^A*Q
  rw [show 2^A*3^B*Q = K*3^B by dsimp [K]; ring] at hc' hxy
  have hk : 0 < K := Nat.mul_pos (by positivity) hq
  have h3q : Nat.Coprime 3 Q := hc.of_dvd_left (dvd_mul_left _ _)
  have h3 : Nat.Coprime 3 (2^a*K) :=
    ((show Nat.Coprime 3 2 by decide).pow_right _).mul_right
      (((show Nat.Coprime 3 2 by decide).pow_right _).mul_right h3q)
  have hr : 0 < 3^B := by positivity
  by_contra hn
  have hm := track_miss B 0 hq hs hb (hxy.front hc') hn
  simp only [trial,Bool.or_eq_true,Nat.beq_eq] at ht
  rcases ht with h|h
  · have hm' := hm.2
    change (track false cs L H (K*3^B) Q D E B 0).2 = 0 at h
    rw [h,Nat.zero_testBit] at hm'
    contradiction
  obtain ⟨Y,s,hu,hs₁,hs₂,hs₃,hmod⟩ :=
    reflected (by positivity) hk hr (h3.symm.pow_right _) (h3.pow_left 2)
      ((show Nat.Coprime 2 3 by decide).pow_right _) hd hxy
  obtain ⟨V,he,hV⟩ := flipped_coordinates hk hr hi hinv hs₁ hmod
  exact separate_sound hs₁ hs₂ hs₃ he hm (track_miss B 0 hq hs hb (hu.back hc' hV) hn) h

end Hendecagonal

/-! # Paired checks over complete ranges of scales -/
namespace Hendecagonal

theorem of_row {n a L H A B I q J : ℕ} (hb : Band n (2^a) L H)
    (hq : q.Prime) (hc : (2*3).Coprime q) (hj : 0 < J)
    (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*q^J])
    (hs : Split n (q^J) q) (ht : row A B I q J L H = true) : Covered n := by
  obtain ⟨x,d,h₁,h₂,h₃,hxy⟩ := pair_lifts hb.scale (M:=2^A*3^B) ⟨A,B,rfl⟩
    (pow_pos hq.pos _) (dvd_pow_self _ hj.ne') (hc.pow_right _) hs
  cases d with
  | zero => omega
  | succ i =>
    have h := List.all_eq_true.mp ht i (List.mem_range.mpr (by omega))
    have hv : ∀ c ∈ powerSeeds q J, Valid c := by
      intro c h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact power_valid hq hc j
    rw [pairedCheck,Bool.or_eq_true,Nat.beq_eq] at h
    have h₄ := h.resolve_left (fun e => h₃ (Nat.dvd_of_mod_eq_zero e))
    have hd : 3^B ∣ 2^A*3^B*(i+1) := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact of_trial (E:=0) hb (pow_pos hq.pos _) (hc.pow_right _) hv hi hinv hd
      ⟨1,_,Nat.coprime_one_left _,(Nat.one_mul _).symm,one_dvd _,by simp⟩ hxy h₄

theorem of_bands {n a L U : ℕ} {ts : List ℕ} {test : ℕ → ℕ → Bool}
    (step : ∀ {a L H : ℕ}, Band n (2^a) L H → test L H = true → Covered n)
    (ha : 1 ≤ a) (hl : 18*L^2*(2^a)^2 ≤ n) (hu : n < 18*U^2*(2^a)^2)
    (ht : runs test L U ts = true) : Covered n := by
  induction ts generalizing L with
  | nil =>
    rw [runs,Nat.ble_eq] at ht
    exact False.elim (hu.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ht 2))).trans hl))
  | cons H ts ih =>
    rw [runs,Bool.and_eq_true] at ht
    rcases lt_or_ge n (18*H^2*(2^a)^2) with h | h
    · exact step (a:=a) ⟨⟨a-1,0,by rw [pow_zero,mul_one,← pow_succ',Nat.sub_add_cancel ha]⟩,hl,h.le⟩ ht.1
    · exact ih h ht.2

theorem of_runs {n L : ℕ} {ts : List ℕ} {test : ℕ → ℕ → Bool}
    (step : ∀ {a L H : ℕ}, Band n (2^a) L H → test L H = true → Covered n)
    (hl : 0 < L) (hn : 18*(2*L)^2 ≤ n)
    (ht : runs test L (2*L) ts = true) : Covered n := by
  have hm : 0 < 18*(2*L)^2 := by positivity
  have hx : 1 ≤ n/(18*(2*L)^2) := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  obtain ⟨a,h₁,h₂⟩ := exists_nat_pow_near hx (by decide : 1 < (4 : ℕ))
  have hpow : (4:ℕ)^a = (2^a)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl
  refine of_bands (a:=a+1) step (by omega) ?_ ?_ ht
  · rw [show 18*L^2*(2^(a+1))^2 = 4^a*(18*(2*L)^2) by rw [hpow,pow_succ]; ring]
    exact (Nat.le_div_iff_mul_le hm).mp h₁
  · rw [show 18*(2*L)^2*(2^(a+1))^2 = 4^(a+1)*(18*(2*L)^2) by
          rw [pow_succ 4,hpow,pow_succ]; ring]
    exact (Nat.div_lt_iff_lt_mul hm).mp h₂

theorem of_covers {n A B I q J L : ℕ} {ts : List ℕ} (hq : q.Prime)
    (hc : (2*3).Coprime q) (hj : 0 < J)
    (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*q^J])
    (hs : Split n (q^J) q) (hl : 0 < L) (hn : 18*(2*L)^2 ≤ n)
    (ht : covers A B I q J L (2*L) ts = true) : Covered n :=
  of_runs (fun hb => of_row hb hq hc hj hi hinv hs) hl hn ht

end Hendecagonal

/-! # Small modular root tests -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def twoRoots (Q q r : ℕ) :=
  let us := (List.range Q).filter (fun i => Nat.beq (polygonal (2*i)%Q) r)
  us.any (fun i => us.any (fun j => !Nat.beq (i%q) (j%q)))

theorem of_twoRoots {n Q q : ℕ} (h : twoRoots Q q (n%Q) = true) : Split n Q q := by
  obtain ⟨i,hi,hs⟩ := List.any_eq_true.mp h
  obtain ⟨j,hj,hd⟩ := List.any_eq_true.mp hs
  have h₁ := (List.mem_filter.mp hi).2
  have h₂ := (List.mem_filter.mp hj).2
  simp only [Bool.not_eq_true'] at hd
  exact ⟨i,j,Nat.beq_eq.mp h₁,Nat.beq_eq.mp h₂,fun e =>
    Bool.noConfusion (hd.symm.trans (Nat.beq_eq.mpr e))⟩

end Hendecagonal

/-! # Two infinite classes modulo five -/
namespace Hendecagonal
open OMA.S_oeis_a373615

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rows5 : covers 16 9 36409 5 1 1150 (2*1150)
    [1200,1227,1319,1484,1567,1665,1811,1955,2145,2300] = true := by
  simp only [covers,runs,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
  all_goals decide +kernel

theorem split5 {n : ℕ} (h : n%5 = 0 ∨ n%5 = 1) : Split n (5^1) 5 := by
  rcases h with h | h
  · refine ⟨0,4,?_,?_,by decide⟩
    · exact (show polygonal (2*0) ≡ 0 [MOD 5] by decide).trans (by unfold Nat.ModEq; omega)
    · exact (show polygonal (2*4) ≡ 0 [MOD 5] by decide).trans (by unfold Nat.ModEq; omega)
  · refine ⟨1,3,?_,?_,by decide⟩
    · exact (show polygonal (2*1) ≡ 1 [MOD 5] by decide).trans (by unfold Nat.ModEq; omega)
    · exact (show polygonal (2*3) ≡ 1 [MOD 5] by decide).trans (by unfold Nat.ModEq; omega)

theorem five (n : ℕ) (hl : 105712 < n) (h : n%5 = 0 ∨ n%5 = 1) : Covered n := by
  by_cases hn : n ≤ 100000000
  · exact finite n hl hn
  · exact of_covers (by decide) (by decide) (by decide) (by decide) (by decide) (split5 h)
      (by decide) (by norm_num; omega) rows5

end Hendecagonal

/-! # Three infinite classes modulo seven -/
namespace Hendecagonal

def classes7 (x : ℕ) := Nat.beq x 1 || Nat.beq x 2 || Nat.beq x 4

private theorem roots7 :
    (List.range 49).all (fun r => !classes7 (r%7) || twoRoots 49 7 r) = true := by
  decide +kernel

theorem split7 {n : ℕ} (h : classes7 (n%7) = true) : Split n (7^2) 7 := by
  have ht := List.all_eq_true.mp roots7 (n%49)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.mod_mod_of_dvd n (show 7 ∣ 49 by decide),h] at ht
  exact of_twoRoots (Q:=49) (by simpa using ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rows7 : covers 16 9 2854457 7 2 1150 (2*1150)
    [1281,1357,1525,1668,1787,1859,2010,2297,2300] = true := by
  simp only [covers,runs,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
  all_goals decide +kernel

theorem seven (n : ℕ) (hl : 105712 < n) (h : n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4) :
    Covered n := by
  by_cases hn : n ≤ 100000000
  · exact finite n hl hn
  have hs : classes7 (n%7) = true := by simp only [classes7,Bool.or_eq_true,Nat.beq_eq]; tauto
  exact of_covers (by decide) (by decide) (by decide) (by decide) (by decide) (split7 hs)
    (by decide) (by norm_num; omega) rows7

end Hendecagonal

/-! # Lifting the five simple classes modulo 11 -/
namespace Hendecagonal

def classes11 (x : ℕ) :=
  Nat.beq x 0 || Nat.beq x 3 || Nat.beq x 7 || Nat.beq x 8 || Nat.beq x 9

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem roots11 :
    (List.range 121).all (fun r => !classes11 (r%11) || twoRoots 121 11 r) = true := by
  decide +kernel

theorem split11 {n : ℕ} (h : classes11 (n%11) = true) : Split n (11^2) 11 := by
  have ht := List.all_eq_true.mp roots11 (n%121)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.mod_mod_of_dvd n (show 11 ∣ 121 by decide),h] at ht
  exact of_twoRoots (Q:=121) (by simpa using ht)

end Hendecagonal

/-! # Kernel checks for the 13 adjacent bands modulo 121 -/
namespace Hendecagonal

private theorem batch11 {f : ℕ → Bool}
    (h : ∀ i : Fin 30, (List.range 2).all (fun j => f (2*i.val+j)) = true) :
    (List.range 60).all f = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hu := List.mem_range.mp hj
  have ht := List.all_eq_true.mp (h ⟨j/2,by omega⟩) (j%2)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change f (2*(j/2)+j%2) = true at ht
  rwa [Nat.add_comm,Nat.mod_add_div] at ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem rows11 : covers 18 8 7048761 11 2 6000 (2*6000)
    [6261,6658,6934,7279,7708,8133,8672,9187,9388,10004,10567,11177,12000] = true := by
  simp only [covers,runs,Bool.and_eq_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
  all_goals
    refine batch11 ?_
    intro i
    fin_cases i <;> decide +kernel

end Hendecagonal

/-! # Orient the two sides of the rectangle independently -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Side (n q : ℕ) (single : Bool) : Prop :=
  if single then ∃ u, polygonal (2*u) ≡ n [MOD q] else Split n q q

theorem side_arc {n t q : ℕ} {single : Bool} (s : ℕ)
    (hq : 0 < q) (hc : t.Coprime q) (h : Side n q single) :
    ∃ k d, (if single then d = 0 else 0 < d ∧ d ≤ q/2) ∧
      polygonal (2*(s+t*k)) ≡ n [MOD q] ∧ polygonal (2*(s+t*(k+d))) ≡ n [MOD q] := by
  cases single
  · obtain ⟨u,v,hu,hv,hd⟩ := (show Split n q q from h)
    obtain ⟨i,hi,hui⟩ := lift_one hq hc s u
    obtain ⟨j,hj,hvj⟩ := lift_one hq hc s v
    have hdiff : ¬ i ≡ j [MOD q] := by
      intro h
      exact hd (hui.symm.trans (((h.mul_left t).add_left s).trans hvj))
    obtain ⟨k,d,h₁,h₂,_,hk⟩ := short_arc hi hj (dvd_refl _) hdiff
    have make (x : ℕ) (hx : x ≡ i [MOD q] ∨ x ≡ j [MOD q]) :
        polygonal (2*(s+t*x)) ≡ n [MOD q] := by
      rcases hx with h | h
      · exact (polygonal_even_modEq (((h.mul_left t).add_left s).trans hui)).trans hu
      · exact (polygonal_even_modEq (((h.mul_left t).add_left s).trans hvj)).trans hv
    exact ⟨k,d,by simpa using And.intro h₁ h₂, make k (hk.imp And.left And.left),
      make (k+d) (hk.symm.imp And.right And.right)⟩
  · obtain ⟨u,hu⟩ := (show ∃ u, polygonal (2*u) ≡ n [MOD q] from h)
    obtain ⟨i,_,hui⟩ := lift_one hq hc s u
    have h' := (polygonal_even_modEq hui).trans hu
    exact ⟨i,0,by simp,h',h'⟩

theorem grid_lifts {n z M q r : ℕ} {single : Bool}
    (hz : ∃ a b : ℕ, z = 2^a*3^b) (hM : ∃ A B : ℕ, M = 2^A*3^B)
    (hq : 0 < q) (hr : 0 < r) (hc : (2*3).Coprime (q*r))
    (hd : q.Coprime r) (hu : Side n q single) (hv : Split n r r) :
    ∃ X d e, (if single then d = 0 else 0 < d ∧ d ≤ q/2) ∧ 0 < e ∧ e ≤ r/2 ∧
      Cross z (M*(q*r)) (M*r*d) (M*q*e) ∧
      PairRoots n z (M*(q*r)) X (M*r*d+M*q*e) := by
  obtain ⟨a,b,hz'⟩ := hz
  obtain ⟨A,B,hM'⟩ := hM
  have hp : 0 < z := by rw [hz']; positivity
  let t := z*M
  have ht : 2^(a+A)*3^(b+B) = t := by dsimp [t]; rw [hz',hM',pow_add,pow_add]; ring
  have hc' : t.Coprime (q*r) := by
    rw [← ht]
    exact ((hc.of_dvd_left (dvd_mul_right _ _)).pow_left _).mul_left
      ((hc.of_dvd_left (dvd_mul_left _ _)).pow_left _)
  obtain ⟨s,_,hse⟩ := even_index_surjective (a+A) (b+B) n
  rw [ht] at hse
  have hq' : (t*r).Coprime q :=
    (hc'.of_dvd_right (dvd_mul_right _ _)).mul_left hd.symm
  have hr' : (t*q).Coprime r := (hc'.of_dvd_right (dvd_mul_left _ _)).mul_left hd
  obtain ⟨k,d,hk,hk₁,hk₂⟩ := side_arc s hq hq' hu
  obtain ⟨l,e,hl,hl₁,hl₂⟩ := side_arc (single:=false) s hr hr' hv
  have he : 0 < e ∧ e ≤ r/2 := by simpa using hl
  have make (i j : ℕ) (hi : polygonal (2*(s+t*r*i)) ≡ n [MOD q])
      (hj : polygonal (2*(s+t*q*j)) ≡ n [MOD r]) :
      polygonal (2*(s%z+z*(s/z+M*r*i+M*q*j))) ≡ n [MOD z*(M*(q*r))] := by
    rw [show s%z+z*(s/z+M*r*i+M*q*j) = s%z+z*(s/z)+t*r*i+t*q*j by dsimp [t]; ring,
      Nat.mod_add_div,← Nat.mul_assoc z M]
    have add (u v m : ℕ) (h : m ∣ v) : u+v ≡ u [MOD m] :=
      ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simpa)).symm
    refine (Nat.modEq_and_modEq_iff_modEq_mul hc').mp ⟨?_,
      (Nat.modEq_and_modEq_iff_modEq_mul hd).mp ⟨?_,?_⟩⟩
    · rw [show s+t*r*i+t*q*j = s+t*(r*i+q*j) by ring]
      exact (polygonal_even_modEq (show s+t*(r*i+q*j) ≡ s [MOD t] from
        Nat.add_mul_mod_self_left ..)).trans hse
    · exact (polygonal_even_modEq (add _ _ _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))).trans hi
    · rw [show s+t*r*i+t*q*j = s+t*q*j+t*r*i by ring]
      exact (polygonal_even_modEq (add _ _ _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))).trans hj
  refine ⟨s/z+M*r*k+M*q*l,d,e,hk,he.1,he.2,
    ⟨t*r,q,hq',by dsimp [t]; ring,⟨d,by dsimp [t]; ring⟩,⟨z*M*e,by ring⟩⟩,
    s%z,Nat.mod_lt _ hp,make k l hk₁ hl₁,?_⟩
  rw [show s/z+M*r*k+M*q*l+(M*r*d+M*q*e) = s/z+M*r*(k+d)+M*q*(l+e) by ring]
  exact make _ _ hk₂ hl₂

end Hendecagonal

/-! # A test for a specified pair of primes -/
namespace Hendecagonal

theorem of_gridRow {n a A B I q r L H : ℕ} {single : Bool} (hb : Band n (2^a) L H)
    (hq : q.Prime) (hr : r.Prime) (hc : (2*3).Coprime (q*r))
    (hd : q.Coprime r) (he : r ≤ q^2)
    (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*(q*r)])
    (hu : Side n q single) (hv : Split n r r)
    (ht : gridRow A B I q r single L H = true) : Covered n := by
  obtain ⟨X,d,e,hd',h₁,h₂,hc',hxy⟩ := grid_lifts hb.scale (M:=2^A*3^B) ⟨A,B,rfl⟩
    hq.pos hr.pos hc hd hu hv
  have line : gridLine A B I q r L H d = true := by
    cases single
    · simp only [gridRow,Bool.false_eq_true,↓reduceIte] at ht hd'
      have h := List.all_eq_true.mp ht (d-1) (List.mem_range.mpr (by omega))
      change gridLine A B I q r L H (d-1+1) = true at h
      rwa [Nat.sub_add_cancel hd'.1] at h
    · simp only [gridRow,↓reduceIte] at ht hd'
      rwa [hd']
  cases e with
  | zero => omega
  | succ j =>
    have h := List.all_eq_true.mp line j (List.mem_range.mpr (by omega))
    have hw (v w : ℕ) : 3^B ∣ 2^A*3^B*v*w :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    exact of_trial hb (Nat.mul_pos hq.pos hr.pos) hc (grid_valid hq hr hc hd he) hi hinv
      (dvd_add (hw r d) (hw q (j+1))) hc' hxy h

theorem of_grid {n A B I q r L : ℕ} {single : Bool} {ts : List ℕ}
    (hq : q.Prime) (hr : r.Prime) (hc : (2*3).Coprime (q*r))
    (hd : q.Coprime r) (he : r ≤ q^2)
    (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*(q*r)])
    (hu : Side n q single) (hv : Split n r r)
    (hl : 0 < L) (hn : 18*(2*L)^2 ≤ n)
    (ht : runs (gridRow A B I q r single) L (2*L) ts = true) : Covered n :=
  of_runs (fun hb => of_gridRow hb hq hr hc hd he hi hinv hu hv) hl hn ht

end Hendecagonal

/-! # Simple square roots of the discriminant give distinct even-indexed roots -/
namespace Hendecagonal
open OMA.S_oeis_a373615

def Simple (t q : ℕ) : Prop := ∃ x : ℕ, ¬ q ∣ x ∧ x^2 ≡ t [MOD q]

theorem Simple.times_square {t q x : ℕ} (h : Simple t q) (hq : q.Prime) (hx : ¬q ∣ x) :
    Simple (t*x^2) q := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨u*x,fun h' => (hq.dvd_mul.mp h').elim hu hx,?_⟩
  rw [mul_pow]
  exact he.mul_right _

theorem of_discr {n q i x : ℕ} (hc : Nat.Coprime 72 q)
    (hx : x^2 ≡ 72*n+49 [MOD q]) (hi : 36*i ≡ 7+x [MOD q] ∨ x+36*i ≡ 7 [MOD q]) :
    polygonal (2*i) ≡ n [MOD q] := by
  have h₁ := (ZMod.natCast_eq_natCast_iff ..).mpr hx
  push_cast at h₁
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  apply (ZMod.unitOfCoprime 72 hc).isUnit.mul_left_cancel
  change (72 : ZMod q)*(i*(18*i-7)) = 72*n
  rcases hi with h|h
  · have h₂ := (ZMod.natCast_eq_natCast_iff ..).mpr h
    push_cast at h₂
    linear_combination h₁ + (36*(i:ZMod q)-7+x)*h₂
  · have h₂ := (ZMod.natCast_eq_natCast_iff ..).mpr h
    push_cast at h₂
    linear_combination h₁ + (36*(i:ZMod q)-7-x)*h₂

theorem simple_split {n q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 72 q)
    (hs : Simple (72*n+49) q) : Split n q q := by
  obtain ⟨x,hx,h⟩ := hs
  have hc' := hc.of_dvd_left (by decide : 36 ∣ 72)
  obtain ⟨i,_,hi⟩ := lift_one hq hc' 0 (7+x)
  obtain ⟨j,_,hj⟩ := lift_one hq hc' x 7
  rw [zero_add] at hi
  refine ⟨i,j,of_discr hc h (.inl hi),of_discr hc h (.inr hj),?_⟩
  intro he
  have ht := (hi.symm.add_left x).trans (((he.mul_left 36).add_left x).trans hj)
  rw [show x+(7+x) = 7+(2*x) by omega] at ht
  have hd : 2*x ≡ 0 [MOD q] := Nat.ModEq.add_left_cancel' 7 ht
  exact hx ((hc.of_dvd_left (by decide : 2 ∣ 72)).symm.dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp hd))

theorem single_side {n q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 72 q)
    (h : q ∣ 72*n+49) : Side n q true := by
  obtain ⟨i,_,hi⟩ := lift_one hq (hc.of_dvd_left (by decide : 36 ∣ 72)) 0 7
  rw [zero_add] at hi
  have he : 0^2 ≡ 72*n+49 [MOD q] := (Nat.modEq_zero_iff_dvd.mpr h).symm
  exact ⟨i,of_discr hc he (.inl hi)⟩

end Hendecagonal

/-! # Finite tests for the discriminant conditions -/
namespace Hendecagonal

def testSimple (t q : ℕ) :=
  (List.range q).any (fun i => !Nat.beq i 0 && Nat.beq (i^2%q) (t%q))

theorem test_iff {t q : ℕ} (hq : 0 < q) : testSimple t q = true ↔ Simple t q := by
  simp only [testSimple,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Nat.beq_eq]
  constructor
  · rintro ⟨i,hi,hn,he⟩
    exact ⟨i,fun h => hn (Nat.beq_eq.mpr ((Nat.mod_eq_of_lt hi).symm.trans
      (Nat.mod_eq_zero_of_dvd h))),he⟩
  · rintro ⟨i,hn,he⟩
    exact ⟨i%q,Nat.mod_lt _ hq,fun h => hn (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)),
      ((Nat.mod_modEq i q).pow 2).trans he⟩

theorem in_class {n q : ℕ} {f : ℕ → Bool} (hq : 0 < q) (hs : Simple (72*n+49) q)
    (ht : (List.range q).all (fun i => !testSimple (72*i+49) q || f i) = true) :
    f (n%q) = true := by
  have h := List.all_eq_true.mp ht (n%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have hh : Simple (72*(n%q)+49) q := by
    obtain ⟨x,hx,he⟩ := hs
    exact ⟨x,hx,he.trans ((((Nat.mod_modEq n q).mul_left 72).add_right 49).symm)⟩
  simpa only [(test_iff hq).mpr hh,Bool.not_true,Bool.false_or] using h

end Hendecagonal

/-! # An obstruction depending only on the discriminant -/
namespace Hendecagonal

abbrev SmallSplit (t : ℕ) : Prop := Simple t 5 ∨ Simple t 7 ∨ Simple t 11
abbrev SmallFactor (t : ℕ) : Prop := 5 ∣ t ∨ 7 ∣ t ∨ 11 ∣ t

abbrev MediumSplit (t : ℕ) : Prop := Simple t 13 ∨ Simple t 17 ∨ Simple t 19 ∨ Simple t 23

abbrev TwoSplit (t : ℕ) : Prop :=
  (Simple t 13 ∧ (Simple t 17 ∨ Simple t 19 ∨ Simple t 23)) ∨
  (Simple t 17 ∧ (Simple t 19 ∨ Simple t 23)) ∨
  (Simple t 19 ∧ Simple t 23)

def Excluded (t : ℕ) : Prop := SmallSplit t ∨ (SmallFactor t ∧ MediumSplit t) ∨ TwoSplit t

instance decSimple (t q : ℕ) [NeZero q] : Decidable (Simple t q) :=
  decidable_of_iff (testSimple t q = true) (test_iff (Nat.pos_of_ne_zero (NeZero.ne q)))

instance decExcluded (t : ℕ) : Decidable (Excluded t) := by
  unfold Excluded SmallSplit SmallFactor MediumSplit TwoSplit
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_cases : ∀ i : Fin 129, Excluded (24*i.val+1) := by
  decide +kernel

theorem first_possible : ¬Excluded 3097 := by decide +kernel

theorem small_excluded {t : ℕ} (hu : t < 3097) (ht : t%24 = 1) : Excluded t := by
  have hh := small_cases ⟨t/24,by omega⟩
  change Excluded (24*(t/24)+1) at hh
  rwa [show 24*(t/24)+1 = t by omega] at hh

end Hendecagonal

/-!
# A moving range of square divisors

The step of lifting a linear root to the square of its modulus is
adapted from @jh005479-sudo, PracticalPolygonal.lift_square in
https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/reductions/oeis-a373634.R2.lean
We use a denser family of smooth moduli and keep the divisor sums.
-/
namespace Hendecagonal
open OMA.S_oeis_a373615

theorem discr_coprime (n : ℕ) : Nat.Coprime 72 (72*n+49) := by
  rw [Nat.add_comm,Nat.coprime_add_mul_left_right]
  decide

theorem lift_square {n d x : ℕ} (hc : Nat.Coprime 72 d)
    (hr : 36*x ≡ 7 [MOD d]) (hd : d^2 ∣ 72*n+49) :
    polygonal (2*x) ≡ n [MOD d^2] := by
  obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp hr
  push_cast at hm
  have h : ((d^2 : ℕ) : ℤ) ∣ (36*(x:ℤ)-7)^2 := by
    refine ⟨m^2,?_⟩
    push_cast
    rw [show 36*(x:ℤ)-7 = -((d:ℤ)*m) by linarith]
    ring
  have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have h₂ := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h₁ h₂
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  apply (ZMod.unitOfCoprime 72 (hc.pow_right 2)).isUnit.mul_left_cancel
  change (72 : ZMod (d^2))*(x*(18*x-7)) = 72*n
  linear_combination h₁ - h₂

theorem square_core {n d m : ℕ} (hh : ∃ a b : ℕ, m = 2^a*3^b)
    (hd : d^2 ∣ 72*n+49) (hp : 0 < d) (hlo : 18*(m*d)^2 ≤ n) :
    ∃ x, polygonal (2*x) < n ∧ polygonal (2*x) ≡ n [MOD m*d^2] := by
  obtain ⟨a,b,rfl⟩ := hh
  have hc := (discr_coprime n).of_dvd_right ((dvd_pow_self d (by decide : 2≠0)).trans hd)
  obtain ⟨u,_,hu⟩ := even_index_surjective a b n
  obtain ⟨v,_,hv⟩ := lift_one hp (hc.of_dvd_left (by decide : 36 ∣ 72)) 0 7
  rw [zero_add] at hv
  have hm : (2^a*3^b).Coprime d :=
    ((hc.of_dvd_left (by decide : 2 ∣ 72)).pow_left a).mul_left
      ((hc.of_dvd_left (by decide : 3 ∣ 72)).pow_left b)
  let x := Nat.chineseRemainder hm u v
  have hx : x.val < 2^a*3^b*d :=
    Nat.chineseRemainder_lt_mul hm u v (by positivity) hp.ne'
  refine ⟨x.val,?_,(Nat.modEq_and_modEq_iff_modEq_mul (hm.pow_right 2)).mp
    ⟨(polygonal_even_modEq x.property.1).trans hu,
      lift_square hc ((x.property.2.mul_left 36).trans hv) hd⟩⟩
  have hl : x.val*(18*x.val-7) ≤ 18*x.val^2 := by
    calc
      _ ≤ x.val*(18*x.val) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = _ := by ring
  rw [even_index]
  exact hl.trans_lt ((Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left hx (by decide : 2≠0)) (by decide : 0<18)).trans_le hlo)

theorem square_product {n d m w : ℕ} (hm : Chain m) (hs : ∃ a b : ℕ, m = 2^a*3^b)
    (hw : w ≤ ∑ i ∈ m.divisors,i) (hp : 0 < d) (hl : d ≤ w)
    (hd : d^2 ∣ 72*n+49) (hlo : 18*(m*d)^2 ≤ n)
    (hhi : n ≤ (m*d^2)*(d^2*w)) : Covered n := by
  obtain ⟨x,hx,he⟩ := square_core hs hd hp hlo
  obtain ⟨y,hy⟩ := (Nat.modEq_iff_dvd' hx.le).mp he
  have ht : m*d^2*y+polygonal (2*x) = n := by omega
  have hy' : 0 < y := by
    cases y with
    | zero => simp at ht; omega
    | succ => omega
  have hc := hm.power hp (hl.trans (hw.trans (Nat.le_succ _))) 2
  have hq : y ≤ d^2*w := Nat.le_of_mul_le_mul_left (by omega) hc.pos
  have hu := sigma_mul_lower (d^2) m (pow_pos hp _) hm.pos
  rw [Nat.mul_comm (d^2) m] at hu
  exact ⟨_,2*x,hc.mul hy' (hq.trans (((Nat.mul_le_mul_left _ hw).trans hu).trans
    (Nat.le_succ _))),ht⟩

end Hendecagonal

/-! # Three bands per doubling for a square divisor -/
namespace Hendecagonal

theorem square_band {n d a r t w i j : ℕ}
    (hi : 1 ≤ i) (hr : r = 2^i*3^j) (hw : w = geom 2 i * geom 3 j)
    (h₁ : 18*t^2 ≤ 5*w^2) (h₂ : 18*t^2 ≤ 25*r*w)
    (hd : d^2 ∣ 72*n+49) (h5 : 5 ≤ d) (hs : 5*d^4 ≤ n)
    (hlo : 18*(2^a*r*d)^2 ≤ n) (hhi : n ≤ 18*(2^a*t*d)^2) : Covered n := by
  let m := 2^a*r
  have he : m = 2^(a+i)*3^j := by rw [pow_add,Nat.mul_assoc,← hr]
  have hm : Chain m := he.symm ▸ smooth (a+i) j (by omega)
  have hp : 0 < d := by omega
  have hu : 2^a*w ≤ ∑ u ∈ m.divisors,u := by
    subst r
    rw [hw,weight_eq]
    exact sigma_mul_lower _ _ (by positivity) (by positivity)
  have ht : d ≤ 2^a*w := by
    have hit : 5*d^2*d^2 ≤ 5*(2^a*w)^2*d^2 := calc
      5*d^2*d^2 = 5*d^4 := by ring
      _ ≤ 18*(2^a*t*d)^2 := hs.trans hhi
      _ = (2^a*d)^2*(18*t^2) := by ring
      _ ≤ (2^a*d)^2*(5*w^2) := Nat.mul_le_mul_left _ h₁
      _ = _ := by ring
    have hc := Nat.le_of_mul_le_mul_right hit (pow_pos hp _)
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  apply square_product hm ⟨a+i,j,he⟩ hu hp ht hd hlo
  calc
    n ≤ 18*(2^a*t*d)^2 := hhi
    _ = (2^a*d)^2*(18*t^2) := by ring
    _ ≤ (2^a*d)^2*(25*r*w) := Nat.mul_le_mul_left _ h₂
    _ ≤ (2^a*d)^2*(d^2*r*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h5 2)))
    _ = (m*d^2)*(d^2*(2^a*w)) := by dsimp [m]; ring

theorem square_range (n d : ℕ) (hn : 105712 < n) (hd : d^2 ∣ 72*n+49)
    (h5 : 5 ≤ d) (hs : 5*d^4 ≤ n) : Covered n := by
  by_cases h : n ≤ 2592000000
  · exact initial n hn h
  have hp : 0 < d := by omega
  have hm : 0 < 18*(72*d)^2 := by positivity
  have hl : 18*(72*d)^2 ≤ n := by
    by_cases hu : d ≤ 150
    · exact (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 72 hu) 2)).trans (by omega)
    calc
      _ = 93312*d^2 := by ring
      _ ≤ 5*d^2*d^2 := Nat.mul_le_mul_right _ (by
        have : 150^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
        omega)
      _ = 5*d^4 := by ring
      _ ≤ n := hs
  have hx : 1 ≤ n/(18*(72*d)^2) := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  obtain ⟨a,h₁,h₂⟩ := exists_nat_pow_near hx (by decide : 1 < (4 : ℕ))
  have lo : 18*(2^a*72*d)^2 ≤ n := by
    rw [show 18*(2^a*72*d)^2 = 4^a*(18*(72*d)^2) by
      rw [show (4:ℕ)^a = (2^a)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl]; ring]
    exact (Nat.le_div_iff_mul_le hm).mp h₁
  have up : n < 18*(2^a*144*d)^2 := by
    rw [show 18*(2^a*144*d)^2 = 4^(a+1)*(18*(72*d)^2) by
      rw [pow_succ 4 a,show (4:ℕ)^a = (2^a)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl]; ring]
    exact (Nat.div_lt_iff_lt_mul hm).mp h₂
  rcases lt_or_ge n (18*(2^a*96*d)^2) with h₃ | h₃
  · exact square_band (i:=3) (j:=2) (w:=195) (by decide) (by decide) (by decide)
      (by decide) (by decide) hd h5 hs lo h₃.le
  rcases lt_or_ge n (18*(2^a*108*d)^2) with h₄ | h₄
  · exact square_band (i:=5) (j:=1) (w:=252) (by decide) (by decide) (by decide)
      (by decide) (by decide) hd h5 hs h₃ h₄.le
  · exact square_band (i:=2) (j:=3) (w:=280) (by decide) (by decide) (by decide)
      (by decide) (by decide) hd h5 hs h₄ up.le

end Hendecagonal

/-! # Restrictions modulo 385 and from repeated factors -/
namespace Hendecagonal

theorem eleven (n : ℕ) (hl : 105712 < n) (h : classes11 (n%11) = true) :
    Covered n := by
  by_cases hn : n ≤ 2592000000
  · exact initial n hl hn
  exact of_covers (by decide) (by decide) (by decide) (by decide) (by decide) (split11 h)
    (by decide) (by norm_num; omega) rows11

def ruledOut (n : ℕ) := Nat.beq (n%5) 0 || Nat.beq (n%5) 1 ||
  classes7 (n%7) || classes11 (n%11)

theorem count_classes : ((List.range 385).filter ruledOut).length = 313 := by
  decide +kernel

theorem by_residue (n : ℕ) (hl : 105712 < n) (h : ruledOut n = true) : Covered n := by
  simp only [ruledOut,Bool.or_eq_true,Nat.beq_eq] at h
  rcases h with (h|h)|h
  · exact five n hl h
  · apply seven n hl
    simp only [classes7,Bool.or_eq_true,Nat.beq_eq] at h
    tauto
  · exact eleven n hl h

theorem ruledOut_mod (n : ℕ) : ruledOut (n%385) = ruledOut n := by
  unfold ruledOut
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 385),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 385),
    Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 385)]

theorem restrict (n : ℕ) (hl : 105712 < n) (hn : ¬ Covered n) :
    2592000000 < n ∧ ruledOut n = false ∧
    ∀ d : ℕ, 5 ≤ d → d^2 ∣ 72*n+49 → n < 5*d^4 := by
  refine ⟨lt_of_not_ge (fun h => hn (initial n hl h)),
    Bool.eq_false_iff.mpr (fun h => hn (by_residue n hl h)),?_⟩
  exact fun d h5 hd => lt_of_not_ge (fun h => hn (square_range n d hl hd h5 h))

theorem covered5 {n : ℕ} (hl : 105712 < n) (h : Simple (72*n+49) 5) : Covered n := by
  have hh := in_class (f:=fun x => Nat.beq x 0 || Nat.beq x 1) (by decide) h (by decide +kernel)
  simp only [Bool.or_eq_true,Nat.beq_eq] at hh
  exact five n hl hh

theorem covered7 {n : ℕ} (hl : 105712 < n) (h : Simple (72*n+49) 7) : Covered n := by
  have hh := in_class (f:=classes7) (by decide) h (by decide +kernel)
  simp only [classes7,Bool.or_eq_true,Nat.beq_eq] at hh
  exact seven n hl (by tauto)

theorem covered11 {n : ℕ} (hl : 105712 < n) (h : Simple (72*n+49) 11) : Covered n :=
  eleven n hl (in_class (f:=classes11) (by decide) h (by decide +kernel))

end Hendecagonal

/-! # Removing large square factors -/
namespace Hendecagonal

def Rough (x : ℕ) := ∀ p : ℕ, p.Prime → p ≤ 23 → ¬p ∣ x

theorem rough_prime {p : ℕ} (hp : p.Prime) (h : 23 < p) : Rough p := by
  intro q hq hu hd
  rcases (Nat.dvd_prime hp).mp hd with h' | h'
  · exact hq.ne_one h'
  · omega

theorem Rough.mul {x y : ℕ} (hx : Rough x) (hy : Rough y) : Rough (x*y) := by
  intro p hp hu hd
  exact (hp.dvd_mul.mp hd).elim (hx _ hp hu) (hy _ hp hu)

theorem Excluded.times_square {t x : ℕ} (h : Excluded t) (hx : Rough x) :
    Excluded (t*x^2) := by
  have lift (p : ℕ) (hp : p.Prime) (h : p ≤ 23) (hh : Simple t p) : Simple (t*x^2) p :=
    hh.times_square hp (hx p hp h)
  have a := lift 5 (by decide) (by decide)
  have b := lift 7 (by decide) (by decide)
  have c := lift 11 (by decide) (by decide)
  have d := lift 13 (by decide) (by decide)
  have e := lift 17 (by decide) (by decide)
  have f := lift 19 (by decide) (by decide)
  have g := lift 23 (by decide) (by decide)
  rcases h with h|⟨h₁,h₂⟩|h
  · exact .inl (h.imp a (Or.imp b c))
  · have h₃ : SmallFactor (t*x^2) :=
      h₁.imp (fun u => dvd_mul_of_dvd_left u _) (Or.imp
        (fun u => dvd_mul_of_dvd_left u _) (fun u => dvd_mul_of_dvd_left u _))
    exact .inr (.inl ⟨h₃,h₂.imp d (Or.imp e (Or.imp f g))⟩)
  · exact .inr (.inr (h.imp (And.imp d (Or.imp e (Or.imp f g)))
      (Or.imp (And.imp e (Or.imp f g)) (And.imp f g))))

theorem square_mod24 {n t x : ℕ} (h : 72*n+49 = t*x^2) : t%24 = 1 := by
  have hx : x ∣ 72*n+49 := by
    rw [h,pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have h₂ : ¬2 ∣ x := fun he => by have := he.trans hx; omega
  have h₃ : ¬3 ∣ x := fun he => by have := he.trans hx; omega
  have ht : ∀ i : Fin 24, ¬2 ∣ i.val → ¬3 ∣ i.val → i.val^2%24 = 1 := by decide
  have hh := ht ⟨x%24,Nat.mod_lt _ (by decide)⟩
  change ¬2 ∣ x%24 → ¬3 ∣ x%24 → (x%24)^2%24 = 1 at hh
  have he : x^2 ≡ 1 [MOD 24] :=
    ((Nat.mod_modEq x 24).pow 2).symm.trans (hh (by omega) (by omega))
  have h' := he.mul_left t
  rw [← h,Nat.mul_one] at h'
  unfold Nat.ModEq at h'
  omega

theorem cofactor_lower {n t x : ℕ} (he : 72*n+49 = t*x^2) (hx : Rough x)
    (hn : ¬Excluded (72*n+49)) : 3097 ≤ t ∧ ¬Excluded t := by
  have h : ¬Excluded t := by
    intro ht
    exact hn (he.symm ▸ ht.times_square hx)
  exact ⟨le_of_not_gt (fun hu => h (small_excluded hu (square_mod24 he))),h⟩

theorem large_prime {n p : ℕ} (hl : 105712 < n) (hn : ¬Covered n)
    (hp : p.Prime) (hd : p^2 ∣ 72*n+49) : 151 ≤ p ∧ n < 5*p^4 := by
  obtain ⟨hu,_,hs⟩ := restrict n hl hn
  have h₁ : p ∣ 72*n+49 := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  have h₂ : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    interval_cases p <;> omega
  have ht := hs p h₂ hd
  refine ⟨?_,ht⟩
  by_contra! h
  have : p^4 ≤ 150^4 := Nat.pow_le_pow_left (by omega) _
  omega

end Hendecagonal

/-! # The cofactor after removing one repeated prime must be squarefree -/
namespace Hendecagonal

theorem cofactor_upper {n p t : ℕ} (he : 72*n+49 = t*p^2) (hn : n < 5*p^4) :
    t < 360*p^2 := by
  have h : t*p^2 < (360*p^2)*p^2 := by
    rw [← he,show 360*p^2*p^2 = 360*p^4 by ring]
    omega
  exact lt_of_not_ge (fun h' => h.not_ge (Nat.mul_le_mul_right _ h'))

theorem no_two {n p r t : ℕ} (hl : 105712 < n) (hn : ¬Covered n)
    (ht : ¬Excluded (72*n+49)) (hp : p.Prime) (hr : r.Prime)
    (he : 72*n+49 = t*(p*r)^2) : False := by
  wlog h : p ≤ r generalizing p r
  · exact this hr hp (by rwa [mul_comm r p]) (le_of_not_ge h)
  have he' : 72*n+49 = (t*r^2)*p^2 := by rw [he]; ring
  have hd : r^2 ∣ 72*n+49 := by
    rw [he,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨h₁,h₂⟩ := large_prime hl hn hp (by rw [he']; exact dvd_mul_left _ _)
  have h₃ := (large_prime hl hn hr hd).1
  have hx := (rough_prime hp (by omega)).mul (rough_prime hr (by omega))
  have h₄ := (cofactor_lower he hx ht).1
  exact (cofactor_upper he' h₂).not_ge (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 2))

theorem remaining {n : ℕ} (hl : 105712 < n) (hn : ¬Covered n)
    (ht : ¬Excluded (72*n+49)) (hs : ¬Squarefree (72*n+49)) :
    ∃ p t : ℕ, p.Prime ∧ 151 ≤ p ∧ 72*n+49 = t*p^2 ∧ Squarefree t ∧
      3097 ≤ t ∧ t < 360*p^2 ∧ t%24 = 1 ∧ ¬Excluded t := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  rw [← pow_two] at hd
  obtain ⟨h₁,h₂⟩ := large_prime hl hn hp hd
  obtain ⟨t,he⟩ := hd
  rw [Nat.mul_comm (p^2) t] at he
  obtain ⟨ht',hx⟩ := cofactor_lower he (rough_prime hp (by omega)) ht
  refine ⟨p,t,hp,h₁,he,?_,ht',cofactor_upper he h₂,square_mod24 he,hx⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro r hr ⟨u,hu⟩
  exact no_two hl hn ht hp hr (t:=u) (by rw [he,hu]; ring)

end Hendecagonal

/-! # Verified grids of quotient shifts -/
namespace Hendecagonal

private theorem each_line {A B I q r L H : ℕ}
    (h : ∀ i : Fin (q/2), gridLine A B I q r L H (i.val+1) = true) :
    gridRow A B I q r false L H = true := by
  simp only [gridRow,Bool.false_eq_true,↓reduceIte]
  exact List.all_eq_true.mpr (fun i hi => h ⟨i,List.mem_range.mp hi⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 36000000 in
theorem grids :
    runs (gridRow 16 8 3313209 5 13 true) 450 (2*450)
      [502,569,637,730,823,900] = true ∧
    runs (gridRow 16 10 4951609 5 17 true) 450 (2*450)
      [503,535,593,676,741,804,844,862,871,900] = true ∧
    runs (gridRow 16 8 691769 5 19 true) 1400 (2*1400)
      [1653,1915,2131,2454,2736,2800] = true ∧
    runs (gridRow 16 8 1674809 5 23 true) 1500 (2*1500)
      [1702,1853,1874,2044,2188,2291,2487,2729,3000] = true ∧
    runs (gridRow 16 8 3313209 7 13 true) 500 (2*500)
      [574,656,690,837,1000] = true ∧
    runs (gridRow 16 8 6065721 7 17 true) 550 (2*550)
      [590,630,740,807,882,915,993,1066,1100] = true ∧
    runs (gridRow 16 8 1936953 7 19 true) 625 (2*625)
      [682,734,813,845,911,974,1014,1054,1194,1250] = true ∧
    runs (gridRow 16 8 4689465 7 23 true) 1075 (2*1075)
      [1164,1266,1365,1547,1590,1623,1808,2034,2150] = true ∧
    runs (gridRow 16 8 4165177 11 13 true) 1500 (2*1500)
      [1677,1952,2230,2689,3000] = true ∧
    runs (gridRow 16 8 2723385 11 17 true) 450 (2*450)
      [500,542,584,631,698,772,832,900] = true ∧
    runs (gridRow 16 8 10653241 11 19 true) 850 (2*850)
      [888,942,1012,1066,1189,1389,1590,1700] = true ∧
    runs (gridRow 16 8 9211449 11 23 true) 1990 (2*1990)
      [2141,2248,2523,2807,3147,3354,3641,3980] = true ∧
    runs (gridRow 16 8 1609273 13 17 false) 430 (2*430)
      [496,596,652,666,766,860] = true ∧
    runs (gridRow 16 8 14388793 13 19 false) 430 (2*430)
      [499,576,637,730,860] = true ∧
    runs (gridRow 16 8 15240761 13 23 false) 640 (2*640)
      [695,804,1011,1085,1149,1235,1280] = true ∧
    runs (gridRow 16 8 9408057 17 19 false) 575 (2*575)
      [654,766,891,1077,1150] = true ∧
    runs (gridRow 16 8 22777401 17 23 false) 640 (2*640)
      [723,818,933,1011,1091,1138,1171,1280] = true ∧
    runs (gridRow 16 9 3182137 19 23 false) 780 (2*780)
      [873,998,1085,1236,1392,1515,1560] = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [runs,Bool.and_eq_true]
  · refine ⟨?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,by decide⟩
    all_goals
      refine each_line ?_
      intro i
      fin_cases i <;> decide +kernel

end Hendecagonal

/-! # Joining the discriminant conditions to the covering certificates -/
namespace Hendecagonal

theorem of_excluded (n : ℕ) (hl : 105712 < n) (ht : Excluded (72*n+49)) : Covered n := by
  by_cases hn : n ≤ 2592000000
  · exact initial n hl hn
  have both {q r A B I L : ℕ} {ts : List ℕ} {single : Bool}
      (hs : runs (gridRow A B I q r single) L (2*L) ts = true)
      (hu : if single then q ∣ 72*n+49 else Simple (72*n+49) q)
      (hv : Simple (72*n+49) r)
      (hq : q.Prime) (hr : r.Prime) (hc : (2*3).Coprime (q*r))
      (hd : q.Coprime r) (he : r ≤ q^2)
      (hi : 0 < I) (hinv : I*9 ≡ 1 [MOD 2^A*(q*r)])
      (h₁ : 0 < L) (h₂ : 18*(2*L)^2 ≤ 2592000000) : Covered n := by
    have h₃ : Nat.Coprime 72 (q*r) := by
      exact (hc.pow_left 3).of_dvd_left (by decide)
    apply of_grid hq hr hc hd he hi hinv (single:=single) ?_
      (simple_split hr.pos (h₃.of_dvd_right (dvd_mul_left _ _)) hv) h₁ (by omega) hs
    cases single
    · exact simple_split hq.pos (h₃.of_dvd_right (dvd_mul_right _ _)) (by simpa using hu)
    · exact single_side hq.pos (h₃.of_dvd_right (dvd_mul_right _ _)) (by simpa using hu)
  obtain ⟨g5_13,g5_17,g5_19,g5_23,g7_13,g7_17,g7_19,
    g7_23,g11_13,g11_17,g11_19,g11_23,g13_17,g13_19,g13_23,g17_19,g17_23,g19_23⟩ := grids
  rcases ht with (h|h|h)|⟨ha,hb⟩|hc
  · exact covered5 hl h
  · exact covered7 hl h
  · exact covered11 hl h
  · rcases ha with a|a|a <;> rcases hb with b|b|b|b
    · apply both g5_13 a b <;> decide
    · apply both g5_17 a b <;> decide
    · apply both g5_19 a b <;> decide
    · apply both g5_23 a b <;> decide
    · apply both g7_13 a b <;> decide
    · apply both g7_17 a b <;> decide
    · apply both g7_19 a b <;> decide
    · apply both g7_23 a b <;> decide
    · apply both g11_13 a b <;> decide
    · apply both g11_17 a b <;> decide
    · apply both g11_19 a b <;> decide
    · apply both g11_23 a b <;> decide
  · rcases hc with ⟨a,b|b|b⟩|⟨a,b|b⟩|⟨a,b⟩
    · apply both g13_17 a b <;> decide
    · apply both g13_19 a b <;> decide
    · apply both g13_23 a b <;> decide
    · apply both g17_19 a b <;> decide
    · apply both g17_23 a b <;> decide
    · apply both g19_23 a b <;> decide

theorem restrict_all {n : ℕ} (hl : 105712 < n) (hn : ¬Covered n) :
    2592000000 < n ∧ ¬Excluded (72*n+49) ∧
    (Squarefree (72*n+49) ∨ ∃ p t : ℕ, p.Prime ∧ 151 ≤ p ∧ 72*n+49 = t*p^2 ∧
      Squarefree t ∧ 3097 ≤ t ∧ t < 360*p^2 ∧ t%24 = 1 ∧ ¬Excluded t) := by
  have h : ¬Excluded (72*n+49) := fun ht => hn (of_excluded n hl ht)
  exact ⟨(restrict n hl hn).1,h,or_iff_not_imp_left.mpr (remaining hl hn h)⟩

end Hendecagonal
