import Reduction

/-!
# Consequences for the original count in OEIS A240088

The conversion to the original count is adapted from the parent reduction
by @andrewleber. The binary multiplication argument comes from @deepqntm's
proof of mo-302507.R1.H2. Every theorem below is unconditional.
-/

namespace Triangular

open OMA.R_OeisA240088_conjecture_R3_H1_R1.Ordinary

private theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 4 := by omega
  have hhi : x % 4 < 4 := by omega
  have hr : (x % 4) ^ 2 % 4 = (x % 4) % 2 := by
    generalize x % 4 = r at hlo hhi ⊢
    interval_cases r <;> norm_num
  rw [hr]
  omega

private theorem odd_pair (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) : v % 2 = 1 := by
  have hmod := congrArg (fun t : ℤ => t % 4) he
  change (u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2) % 4 = (24 * (n : ℤ) + 4) % 4 at hmod
  rw [Int.add_emod (u ^ 2 + 3 * v ^ 2), Int.add_emod (u ^ 2) (3 * v ^ 2),
    Int.mul_emod 3, sq_mod_four u, sq_mod_four v, hu] at hmod
  have hw0 : (24 * w ^ 2) % 4 = 0 := by rw [Int.mul_emod 24]; norm_num
  rw [hw0] at hmod
  omega


private theorem consecutive_even (i : ℕ) : 2 ∣ i * (i + 1) := by
  rcases Nat.even_or_odd i with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact dvd_mul_of_dvd_left ⟨v, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨v + 1, by omega⟩ _

private theorem triangle_twice (i : ℕ) :
    (2 : ℤ) * (Nat.triangular i : ℤ) = (i : ℤ) * ((i : ℤ) + 1) := by
  have h := Nat.div_mul_cancel (consecutive_even i)
  unfold Nat.triangular
  exact_mod_cast (mul_comm 2 (i * (i + 1) / 2)).trans h

private theorem pentagon_twice (k : ℕ) :
    (2 : ℤ) * (Nat.polygonalNumber 5 k : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : 2 ∣ 3 * (k + 1) * k := by
      have h := dvd_mul_of_dvd_right (consecutive_even k) 3
      simpa only [Nat.mul_assoc, Nat.mul_comm (k + 1) k] using h
    have hh : (2 : ℤ) * ((3 * (k + 1) * k / 2 : ℕ) : ℤ) =
        3 * ((k : ℤ) + 1) * (k : ℤ) := by
      exact_mod_cast (mul_comm 2 (3 * (k + 1) * k / 2)).trans (Nat.div_mul_cancel hd)
    simp only [Nat.polygonalNumber, show 5 - 2 = 3 from rfl,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]

private theorem le_triangle (i : ℕ) : i ≤ Nat.triangular i := by
  cases i with
  | zero => simp
  | succ i =>
    have ht := triangle_twice (i + 1)
    have hle : ((i + 1 : ℕ) : ℤ) ≤ (Nat.triangular (i + 1) : ℤ) := by
      push_cast at ht ⊢
      nlinarith only [ht, Int.natCast_nonneg i, sq_nonneg (i : ℤ)]
    exact_mod_cast hle

private theorem insert_witness (n : ℕ) (x y z : ℤ)
    (he : x ^ 2 + 3 * y ^ 2 + 24 * z ^ 2 = 24 * (n : ℤ) + 4)
    (hx : x % 6 = 5) (hbound : -1 ≤ x) : 0 < OeisA240088.a n := by
  have hy := odd_pair n x y z he (by omega)
  let i := y.natAbs / 2
  let j := z.natAbs
  let k := ((x + 1) / 6).toNat
  have hyabs : (y.natAbs : ℤ) = |y| := Int.natCast_natAbs y
  have hiy : 2 * (i : ℤ) + 1 = |y| := by
    have hp : |y| % 2 = 1 := by rw [abs_eq_max_neg]; omega
    have hi : (i : ℤ) = (y.natAbs : ℤ) / 2 := by exact_mod_cast rfl
    omega
  have hkx : 6 * (k : ℤ) - 1 = x := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [← hkx, ← sq_abs y, ← hiy, ← sq_abs z, ← Int.natCast_natAbs z] at he
  change (6 * (k : ℤ) - 1) ^ 2 + 3 * (2 * (i : ℤ) + 1) ^ 2 + 24 * (j : ℤ) ^ 2 =
    24 * (n : ℤ) + 4 at he
  have hsumZ : (Nat.triangular i : ℤ) + (j : ℤ) ^ 2 + (Nat.polygonalNumber 5 k : ℤ) =
      (n : ℤ) := by nlinarith only [he, triangle_twice i, pentagon_twice k]
  have hsum : Nat.triangular i + j ^ 2 + Nat.polygonalNumber 5 k = n := by
    exact_mod_cast hsumZ
  have hi := le_triangle i
  have hj : j ≤ j ^ 2 := Nat.le_self_pow (by norm_num) j
  have hk : k ≤ Nat.polygonalNumber 5 k := by unfold Nat.polygonalNumber; omega
  simp only [OeisA240088.a, Finset.sum_pos_iff, Finset.mem_range]
  refine ⟨i, by omega, j, by omega, k, by omega, ?_⟩
  simp [hsum]

lemma mul_rep {m n : ℕ} (hm : ∃ t w : ℕ, m = 3 * t ^ 2 + w ^ 2)
    (hn : ∃ t w : ℕ, n = 3 * t ^ 2 + w ^ 2) : ∃ t w : ℕ, m * n = 3 * t ^ 2 + w ^ 2 := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  refine ⟨((b : ℤ) * c - a * d).natAbs, b * d + 3 * a * c, ?_⟩
  zify
  rw [sq_abs]
  ring

theorem rep_of_primeFactors : ∀ m : ℕ, (∀ p ∈ m.primeFactors, p % 3 ≠ 2) →
    ∃ t w : ℕ, m = 3 * t ^ 2 + w ^ 2 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => exact fun _ => ⟨0, 0, by norm_num⟩
  | one => exact fun _ => ⟨0, 1, by norm_num⟩
  | prime p hp =>
    intro h
    have hp3 : p % 3 ≠ 2 := h p (Nat.mem_primeFactors.mpr ⟨hp, dvd_refl p, hp.ne_zero⟩)
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1) with h0 | h1
    · have hp' : p = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      exact ⟨1, 0, by rw [hp']; norm_num⟩
    · obtain ⟨x, y, hxy⟩ := prime_rep p hp h1
      exact ⟨y, x, by rw [← hxy]; ring⟩
  | mul a b iha ihb =>
    intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, 0, by simp⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨0, 0, by simp⟩
    have hab := Nat.primeFactors_mul ha.ne' hb.ne'
    apply mul_rep
    · exact iha fun p hp => h p (by rw [hab]; exact Finset.mem_union_left _ hp)
    · exact ihb fun p hp => h p (by rw [hab]; exact Finset.mem_union_right _ hp)

def Filled (n : ℕ) : Prop :=
  ∃ u v w : ℤ, u^2+3*v^2+24*w^2=4*(6*(n:ℤ)+1) ∧ u%6=5 ∧ -1≤u

theorem insert {n : ℕ} (h : Filled n) : 0<OeisA240088.a n := by
  obtain ⟨u,v,w,e,i,j⟩ := h
  exact insert_witness n u v w (by linarith only [e]) i j

theorem billion {n : ℕ} (h : n≤1000000000) : 0<OeisA240088.a n :=
  insert (Classical.byContradiction (small h))

theorem prime {n : ℕ} (h : Nat.Prime (6*n+1)) : 0<OeisA240088.a n := by
  apply insert
  have h' := primeCase (by omega) h
  push_cast at h'
  exact h'

theorem binaryFamily {n : ℕ} (a b : ℕ) (h : a^2+3*b^2=6*n+1) : 0<OeisA240088.a n := by
  by_cases hs : Squarefree (6*n+1)
  · rcases Nat.eq_zero_or_pos b with rfl|hb
    · have eq : a*a=6*n+1 := by simpa [sq] using h
      rw [Nat.isUnit_iff.mp (hs _ (dvd_of_eq eq))] at eq
      exact billion (by omega)
    exact insert (binary (a:=a) (b:=b) (by omega) (by omega) (by omega) (by exact_mod_cast h))
  exact OMA.R_OeisA240088_conjecture_R3.nonsquarefree_represented n hs

theorem allSplit {n : ℕ} (h : ∀ p ∈ (6*n+1).primeFactors, p%3≠2) : 0<OeisA240088.a n := by
  obtain ⟨b,a,e⟩ := rep_of_primeFactors (6*n+1) h
  exact binaryFamily a b (by omega)

def primes : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,
   113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,
   233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331]

theorem squareRoot {n p : ℕ} (hp : p ∈ primes)
    (h : ∃ r : ZMod p, r^2= -2*(6*(n:ZMod p)+1)) : 0<OeisA240088.a n := by
  by_cases hs : Squarefree (6*n+1)
  · by_cases hn : n≤1000000000
    · exact billion hn
    obtain ⟨r,hr⟩ := h
    apply insert
    by_contra g
    exact sieved (q:=p) hp n (by omega) hs g r hr
  exact OMA.R_OeisA240088_conjecture_R3.nonsquarefree_represented n hs

theorem smallFactor {n p : ℕ} (hp : p ∈ primes) (h : p ∣ 6*n+1) :
    0<OeisA240088.a n := by
  apply squareRoot hp
  refine ⟨0,?_⟩
  have h' := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at h'
  rw [h']
  ring

theorem sector {n x y z : ℕ} (h : OeisA240088.a n=0)
    (he : x^2+9*y^2+18*z^2=6*n+1) (hp : y%3≠0 ∨ z%3≠0) :
    x%3=1 ∧ 3*y+6*z+7≤x ∧
     ((y%3=1 ∧ z%3=0 ∧ x+7+2*z≤5*y) ∨
      (y%3=2 ∧ z%3=2 ∧ x+7≤5*y+2*z ∧ 5*y+7≤x+2*z ∧ y%9=4*z%9)) := by
  have g : ¬Filled n := fun t => (Nat.ne_of_gt (insert t)) h
  have hl := lower g he
  exact ⟨hl.1,hl.2,narrow g he hp⟩

theorem necessary (n : ℕ) (h : OeisA240088.a n=0) :
    1000000000<n ∧ Squarefree (6*n+1) ∧ (∃ p ∈ (6*n+1).primeFactors, p%3=2) ∧
    (∀ p ∈ primes, ∀ r : ZMod p, r^2≠ -2*(6*(n:ZMod p)+1)) ∧
    ∃ x y z : ℕ, x^2+9*y^2+18*z^2=6*n+1 ∧ (y%3≠0 ∨ z%3≠0) := by
  have no : ¬0<OeisA240088.a n := by omega
  have hn : 1000000000<n := lt_of_not_ge (fun h => no (billion h))
  have hs : Squarefree (6*n+1) :=
    Classical.byContradiction (fun ht =>
      no (OMA.R_OeisA240088_conjecture_R3.nonsquarefree_represented n ht))
  have g : ¬Filled n := fun t => no (insert t)
  refine ⟨hn,hs,?_,fun p hp r hr => no (squareRoot hp ⟨r,hr⟩),seed g (by omega) hs⟩
  by_contra! h'
  exact no (allSplit h')

end Triangular
