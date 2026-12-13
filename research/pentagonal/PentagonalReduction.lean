import OMAStatements.S_oeis_a254661

-- Reduction oeis-a254661.R3 of oeis-a254661
-- Credit: @jmillertasirio

/-!
# Sun's three assertions in A254661 for repeated prime factors

Let N = 6n+1 and F_c(x,y,z) = x² + 3y² + 6c z². In the presence of a
repeated prime factor of N we prove the following unbounded statements.

* For c = 4, there are at least two representations in Sun's count,
  except at 4 and 20, where the count is one.
* For c = 2 and c = 3 there is at least one representation.

The link is (x+3y)² + 3(x−y)² + 24c z² = 4 F_c. We require x ≡ 1
modulo 3 and x+3y positive so the ordinary nonnegative indices exist.
Write N = p²m. For each c we first represent m by F_c. We then use
integral similitudes to get the desired orientation on N.

For c = 4, uniqueness would prescribe x, z² and x+3y for every
oriented point. For a prime p ≥ 90 we construct a family of quaternions
with norm p. Taking both signs of the second and third input coordinates
forces a quadratic identity if all the positive first coordinates agree.
Changing signs inside the quaternion now gives y² = 8z². Both vanish,
but the new third coordinates have different squares. The small primes
use explicit matrices tested against the Gram form. Only axis cases need
a further argument, which uses the large construction on the whole
square root of N, plus a short table when this root is below 90.

The construction for c = 2 also needs the principal ternary form of
determinant 3. We prove the requisite representation theorem below via
Dirichlet primes and a reduction of ternary forms. A value of the adjoint
modulo 3 separates the two classes. For c = 3 we use a lattice in the
ordinary three-square form and two different quaternion constructions.

We also verify every part of A254661 for every n ≤ 10^9 in this file.
All remaining hypotheses are restricted to larger n with squarefree N.

Sources and credits
* https://oeis.org/A254661 (Zhi-Wei Sun)
* https://lefttosolve.com/p/oeis-a160325 (sign idea by @wzwzwz9394)
* https://github.com/lefttosolve2/open-math-agents/pull/210530
  (three-square proof by @northwind-forge, also the starting point
  for our determinant-three argument)
-/

namespace OMA.R_oeis_a254661_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/210530
-- The proof of Legendre's theorem below is by @northwind-forge.
-- We inline its two abbreviations for the reduction format and use a new namespace.
namespace PentaSeed

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination (-(z ^ 2)) * hdet⟩

open scoped NumberTheorySymbols
open ZMod

/-- Dirichlet's construction: a positive ternary form of determinant one that represents `m`. -/
theorem of_sqrt (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl
  obtain ⟨u, v, w, h⟩ := key 0 0 1
  exact ⟨u, v, w, by rw [h]; ring⟩

/-- From a Jacobi symbol equal to one at a prime to a square root. -/
theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

/-- The symbol in the even case: `δ = 1 mod 4`, `p = 1 mod 4`, `δ ∣ p + 1`. -/
theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

/-- The symbol in the odd case: `δ = 1, 3 mod 8`, `δ ∣ 2 p + 1`. -/
theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

/-- The case `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

/-- The odd cases: with `c * m = 2 * r + 1`, `c = 1, 3 mod 8` fitting the class of `m`. -/
theorem caseO (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

theorem three_squares : ∀ m : ℕ, (¬∃ s t : ℕ, m = 4 ^ s * (8 * t + 7)) →
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact ⟨0, 0, 0, by rw [h0]; rfl⟩
    by_cases h4 : m % 4 = 0
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨u, v, w, h⟩ := ih k (by omega) (by
        rintro ⟨s, t, hst⟩
        exact hm ⟨s + 1, t, by rw [hk, hst]; ring⟩)
      exact ⟨2 * u, 2 * v, 2 * w, by rw [hk, ← h]; ring⟩
    · have h7 : m % 8 ≠ 7 := fun h => hm ⟨0, m / 8, by omega⟩
      have key : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
        by_cases he : m % 4 = 2
        · exact caseE m he
        · by_cases h3 : m % 8 = 3
          · exact caseO m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
          · exact caseO m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)
      obtain ⟨u, v, w, h⟩ := key
      refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
      apply Int.natCast_inj.mp
      push_cast [Int.natCast_natAbs, sq_abs]
      exact h

end PentaSeed

/-! ## A seed for coefficient 4 -/

namespace Pentagon

theorem square4 (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  have h : x^2%4 = x%4 * (x%4) % 4 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with he|he|he|he <;>
    rw [he] <;> norm_num <;> omega

theorem square3 (x : ℤ) :
    (x%3=0 ∧ x^2%3=0) ∨ (x%3=1 ∧ x^2%3=1) ∨ (x%3=2 ∧ x^2%3=1) := by
  have h : x^2%3 = x%3 * (x%3) % 3 := by rw [sq,Int.mul_emod]
  rw [h]
  rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with he|he|he <;> rw [he] <;> decide

theorem pair (n : ℕ) (a b : ℤ) (hn : a^2 + 2*b^2 = (n:ℤ)) (ho : a%2 ≠ b%2) :
    ∃ x z : ℤ, x^2 + 2*z^2 = n ∧ x%2=a%2 ∧ z%2=b%2 ∧ (x%3≠0 ∨ z%3≠0) := by
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases ha : a%3=0
    · by_cases hb : b%3=0
      · obtain ⟨c,hc⟩ := (show 3 ∣ a by omega)
        obtain ⟨d,hd⟩ := (show 3 ∣ b by omega)
        have he : 9*(c^2+2*d^2) = n := by rw [← hn,hc,hd]; ring
        have hn0 : 0 < n := by
          by_contra! h
          have hh : (n:ℤ) = 0 := by omega
          have h1 : a=0 := by nlinarith [sq_nonneg b]
          have h2 : b=0 := by nlinarith
          omega
        obtain ⟨x,z,hq,hx,hz,hm⟩ := ih (n/9) (by omega) c d (by omega) (by omega)
        have hq' : 9*(x^2+2*z^2) = n := by omega
        by_cases hx' : (x-4*z)%3=0
        · refine ⟨x+4*z,z-2*x,?_,by omega,by omega,?_⟩
          · rw [← hq']; ring
          · left
            intro h
            have h0 : x%3=0 ∧ z%3=0 := by omega
            omega
        · exact ⟨x-4*z,z+2*x,by rw [← hq']; ring,by omega,by omega,Or.inl hx'⟩
      · exact ⟨a,b,hn,rfl,rfl,Or.inr hb⟩
    · exact ⟨a,b,hn,rfl,rfl,Or.inl ha⟩

theorem avoid3 (a b c m : ℤ) (he : a^2+b^2+2*c^2=m) (hm : m%3=1)
    (hna : a%3 ≠ 0 ∨ c%3 ≠ 0) :
    a%3 ≠ 0 ∧ (3 ∣ b-c ∨ 3 ∣ b+c) := by
  rcases square3 a with ha|ha|ha <;> rcases square3 b with hb|hb|hb <;>
    rcases square3 c with hc|hc|hc <;> omega

theorem embed {m a b c : ℤ} (he : a^2+b^2+2*c^2=m) (ha : a%3≠0) (hp : b%2=c%2)
    (hd : 3 ∣ b-c) : ∃ x y z : ℤ, x^2+3*y^2+24*z^2=m ∧ 0<x := by
  obtain ⟨z,hz⟩ := (show 6 ∣ b-c by omega)
  have e : a^2+3*(c+2*z)^2+24*z^2=m := by
    rw [show b=c+6*z by omega] at he
    linarith
  rcases lt_or_ge 0 a with h|h
  · exact ⟨a,c+2*z,z,e,h⟩
  · exact ⟨-a,c+2*z,z,by rw [neg_sq]; exact e,by omega⟩

theorem ordered_seed {m a b c : ℤ} (he : a^2+b^2+2*c^2=m)
    (hm : m%3=1) (hp : b%2=c%2) (ha : a%2≠c%2) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=m ∧ 0<x := by
  have hn : 0 ≤ a^2+2*c^2 := by positivity
  obtain ⟨x,z,hq,_,hz,hna⟩ := pair (a^2+2*c^2).toNat a c (by omega) ha
  have he' : x^2+b^2+2*z^2=m := by omega
  obtain ⟨hx, hs⟩ := avoid3 x b z m he' hm hna
  rcases hs with hs|hs
  · exact embed he' hx (by omega) hs
  · exact embed (b:=b) (c:=-z) (by rw [neg_sq];exact he') hx (by omega) (by omega)

theorem twoOdd {m u v w : ℤ} (h : u^2+v^2+w^2=2*m)
    (hm : m%6=1) (hu : u%2=1) (hv : v%2=1) (hw : w%2=0) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=m ∧ 0<x := by
  obtain ⟨a,ha⟩ := (show 2 ∣ u+v by omega)
  obtain ⟨b,hb⟩ := (show 2 ∣ u-v by omega)
  obtain ⟨c,hc⟩ := (show 2 ∣ w by omega)
  rw [show u=a+b by omega,show v=a-b by omega,hc] at h
  have he : a^2+b^2+2*c^2=m := by linarith
  by_cases hp : b%2=c%2
  · exact ordered_seed he (by omega) hp (by omega)
  · rw [add_comm (a^2) (b^2)] at he
    exact ordered_seed he (by omega) (by omega) hp

theorem seed_from_three {m u v w : ℤ} (h : u^2+v^2+w^2=2*m) (hm : m%6=1) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=m ∧ 0<x := by
  have hp : (u%2=1 ∧ v%2=1 ∧ w%2=0) ∨
      (v%2=1 ∧ w%2=1 ∧ u%2=0) ∨ (w%2=1 ∧ u%2=1 ∧ v%2=0) := by
    rcases square4 u with ha|ha <;> rcases square4 v with hb|hb <;>
      rcases square4 w with hc|hc <;> omega
  rcases hp with ⟨hu,hv,hw⟩|⟨hv,hw,hu⟩|⟨hw,hu,hv⟩
  · exact twoOdd h hm hu hv hw
  · exact twoOdd (by linarith) hm hv hw hu
  · exact twoOdd (by linarith) hm hw hu hv

end Pentagon

namespace Pentagon

theorem forms (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {m : ℕ} (hm : m%6=1) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=m ∧ 0<x := by
  have hl : ¬∃ u v : ℕ, 2*m=4^u*(8*v+7) := by
    rintro ⟨u,v,hu⟩
    cases u with
    | zero => simp only [pow_zero,one_mul] at hu; omega
    | succ u => rw [pow_succ',mul_assoc] at hu; omega
  obtain ⟨a,b,c,h⟩ := leg (2*m) hl
  exact seed_from_three (u:=a) (v:=b) (w:=c) (by exact_mod_cast h) (by omega)

theorem triangular (t : ℕ) : 2*(t*(t+1)/2) = t*(t+1) := by
  have h : t*(t+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h|h <;>
      simp [h, Nat.add_mod t 1 2]
  omega

end Pentagon

namespace Pentagon

theorem evenPair {b c d r : ℤ} (h : b^2+c^2+d^2=r)
    (hr : r%4=0 ∨ r%8=3) : b%2=c%2 := by
  rcases square4 b with hb|hb <;> rcases square4 c with hc|hc <;>
    rcases square4 d with hd|hd <;> omega

theorem halfPair {b c d r : ℤ} (h : b^2+c^2+d^2=r)
    (hr : r%4=0 ∨ r%8=3) (he : 3 ∣ b+c) :
    ∃ i j d : ℤ, 18*i^2+2*j^2+d^2=r := by
  have hp := evenPair h hr
  obtain ⟨i,hi⟩ := (show 6 ∣ b+c by omega)
  obtain ⟨j,hj⟩ := (show 2 ∣ b-c by omega)
  refine ⟨i,j,d,?_⟩
  rw [show b=3*i+j by omega,show c=3*i-j by omega] at h
  linarith

theorem takePair {b c d r : ℤ} (h : b^2+c^2+d^2=r) (hr : r%4=0 ∨ r%8=3) :
    ∃ i j d : ℤ, 18*i^2+2*j^2+d^2=r := by
  have hp : (3 ∣ b+c ∨ 3 ∣ b-c) ∨ (3 ∣ b+d ∨ 3 ∣ b-d) ∨
      (3 ∣ c+d ∨ 3 ∣ c-d) := by
    rcases square3 b with hb|hb|hb <;> rcases square3 c with hc|hc|hc <;>
      rcases square3 d with hd|hd|hd <;> omega
  rcases hp with (h1|h1)|(h1|h1)|(h1|h1)
  · exact halfPair h hr h1
  · exact halfPair (b:=b) (c:=-c) (d:=d) (by rw [neg_sq];exact h) hr h1
  · exact halfPair (d:=c) (by linarith) hr h1
  · exact halfPair (b:=b) (c:=-d) (d:=c) (by rw [neg_sq]; linarith) hr h1
  · exact halfPair (d:=b) (by linarith) hr h1
  · exact halfPair (b:=c) (c:=-d) (d:=b) (by rw [neg_sq]; linarith) hr h1

end Pentagon

/-! ## The count and its three projections -/

namespace Pentagon

open OMA.S_oeis_a254661

theorem recover {n : ℕ} {x y z : ℤ} (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1)
    (hx : 0<x+3*y) (hr : x%3=1) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k+1)/2=n ∧
      x+3*y=6*(k:ℤ)+1 ∧ abs (x - y)=2*(t:ℤ)+1 ∧ |z|=j := by
  have hp : x%2 ≠ y%2 := by
    rcases square4 x with hx|hx <;> rcases square4 y with hy|hy <;> omega
  let t := (x-y).natAbs / 2
  let k := ((x+3*y-1)/6).toNat
  have hv : x+3*y=6*(k:ℤ)+1 := by unfold k; omega
  have hu : abs (x - y)=2*(t:ℤ)+1 := by unfold t; rw [← Int.natCast_natAbs]; omega
  refine ⟨t,z.natAbs,k,?_,hv,hu,by simp⟩
  have he : (6*(k:ℤ)+1)^2+3*(2*(t:ℤ)+1)^2+96*(z.natAbs:ℤ)^2=24*n+4 := by
    rw [← hu,← hv,Int.natCast_natAbs,sq_abs,sq_abs]
    linear_combination 4*h
  have h1 : (t:ℤ)*(t+1)+8*(z.natAbs:ℤ)^2+(k:ℤ)*(3*k+1)=2*n := by linarith
  have h2 : t*(t+1)+8*z.natAbs^2+k*(3*k+1)=2*n := by exact_mod_cast h1
  have := triangular t
  rw [show (2*z.natAbs)^2=4*z.natAbs^2 by ring]
  omega

theorem projections {n : ℕ} (h : a n ≤ 1) :
    ∃ H K V : ℤ, ∀ x y z : ℤ, x^2+3*y^2+24*z^2=6*(n:ℤ)+1 → 0<x+3*y → x%3=1 →
      x=H ∧ z^2=K ∧ x+3*y=V := by
  unfold a at h
  obtain ⟨⟨t,j,k⟩,eq⟩ := Finset.card_le_one_iff_subset_singleton.mp h
  let v := 6*(k:ℤ)+1
  let u := 2*(t:ℤ)+1
  refine ⟨if (v-u)%4=0 then (v+3*u)/4 else (v-3*u)/4,(j:ℤ)^2, v,?_⟩
  intro x y z e hx hr
  obtain ⟨T,J,L,he,hv,hu,hz⟩ := recover e hx hr
  have ht : 2*T ≤ T*(T+1) := by cases T <;> nlinarith
  have hj : J ≤ (2*J)^2 := by nlinarith
  have hk : 2*L ≤ L*(3*L+1) := by cases L <;> nlinarith
  have hh : (T,J,L) ∈ ({(t,j,k)} : Finset (ℕ × ℕ × ℕ)) := by
    apply eq
    exact Finset.mem_filter.mpr ⟨by simp only [Finset.mem_product,Finset.mem_range];omega,he⟩
  simp only [Finset.mem_singleton,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl,rfl⟩
  constructor
  · have := abs_choice (x - y)
    unfold v u
    split <;> omega
  · exact ⟨by rw [← hz,sq_abs],hv⟩

end Pentagon

/-! ## Rigidity under the four signs -/

namespace Pentagon

theorem irrational_two :
    ∀ n : ℕ, ∀ x y : ℤ, x.natAbs = n → x^2=2*y^2 → x=0 ∧ y=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hx h
    by_cases hn : n=0
    · have x0 : x=0 := by omega
      exact ⟨x0,by nlinarith [sq_nonneg y]⟩
    have h1 := square4 x
    have h2 := square4 y
    obtain ⟨u,hu⟩ := (show 2 ∣ x by omega)
    obtain ⟨v,hv⟩ := (show 2 ∣ y by omega)
    have he : u^2 = 2*v^2 := by rw [hu,hv] at h; linarith
    obtain ⟨rfl,rfl⟩ := ih u.natAbs (by omega) u v rfl he
    omega

theorem rigid_four (A B C H : ℤ) (ha : 0<A)
    (h1 : 0<A+B+C → A+B+C=H) (h2 : 0<A+B-C → A+B-C=H)
    (h3 : 0<A-B+C → A-B+C=H) (h4 : 0<A-B-C → A-B-C=H) :
    (H-A)^2=B^2+C^2 := by
  have h : B=0 ∨ C=0 := by omega
  rcases h with h|h
  · rcases (show H-A=C ∨ H-A= -C by omega) with e|e <;> rw [e,h] <;> ring
  · rcases (show H-A=B ∨ H-A= -B by omega) with e|e <;> rw [e,h] <;> ring

theorem variation {a i j d : ℤ}
    (hn : a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0) :
    ∃ I J : ℤ, I^2=i^2 ∧ J^2=j^2 ∧
      (a*d-2*a*J+2*d*I+2*I*J)^2≠(a*d-2*a*j+2*d*i+2*i*j)^2 := by
  by_contra! h
  have e := h (-i) j (neg_sq i) rfl
  have f := h i (-j) rfl (neg_sq j)
  have g := h (-i) (-j) (neg_sq i) (neg_sq j)
  have h1 : 16*a*i*(d^2-2*j^2)=0 := by linear_combination -e + f - g
  have h2 : 16*d*j*(a^2-2*i^2)=0 := by linear_combination -e + f + g
  simp only [mul_eq_zero,show (16:ℤ) ≠ 0 by decide,false_or] at h1 h2
  rcases h1 with (ha|hi)|he
  · rcases h2 with (hd|hj)|he
    · simp [ha,hd] at hn
    · simp [ha,hj] at hn
    · obtain ⟨_,hh⟩ := irrational_two _ _ _ rfl (sub_eq_zero.mp he)
      simp [ha,hh] at hn
  · rcases h2 with (hd|hj)|he
    · simp [hi,hd] at hn
    · simp [hi,hj] at hn
    · obtain ⟨hh,_⟩ := irrational_two _ _ _ rfl (sub_eq_zero.mp he)
      simp [hi,hh] at hn
  · obtain ⟨h1,h2⟩ := irrational_two _ _ _ rfl (sub_eq_zero.mp he)
    simp [h1,h2] at hn

theorem relation (a i j d : ℤ) :
    (a*d-2*a*j+2*d*i+2*i*j)^2+2*(a*d+a*j-d*i+2*i*j)^2 =
      3*(a^2+2*i^2)*(d^2+2*j^2) := by ring

end Pentagon

/-! ## The quaternion map -/

namespace Pentagon

set_option maxHeartbeats 2000000 in
theorem quartet {p e a i j d x y z N H K A B C : ℤ}
    (hp : p=9*a^2+18*i^2+2*j^2+d^2) (hs : e=1 ∨ e= -1) (hr : (e*p*x)%3=1)
    (hm : A=e*(d^2+2*j^2-9*a^2-18*i^2)*x)
    (hb : B= -e*6*(a*d-2*a*j+2*d*i+2*i*j))
    (hc : C= -e*24*(a*d+a*j-d*i+2*i*j))
    (h0 : p^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X → X%3=1 → X=H ∧ Z^2=K)
    (h : 0 < A+B*y+C*z) :
    A+B*y+C*z=H ∧ (y=0 → z=0 → ((-a*d+a*j+d*i+2*i*j)*x)^2=K) := by
  let Y := (-2*a*d-4*a*j-4*d*i+4*i*j)*x+
    (-3*a^2+24*a*i-d^2+6*i^2+2*j^2)*y+
    (24*a^2+24*a*i-8*d*j-48*i^2)*z
  let Z := (-a*d+a*j+d*i+2*i*j)*x+(3*a^2+3*a*i+d*j-6*i^2)*y+
    (3*a^2-24*a*i-d^2-6*i^2+2*j^2)*z
  have u : (A+B*y+C*z)^2+3*Y^2+24*Z^2=N := by
    unfold Y Z
    rw [hm,hb,hc,← h0,hp]
    rcases hs with he|he <;> rw [he] <;> ring
  have v : (A+B*y+C*z)%3=1 := by
    have he : 3 ∣ (e*p*x)-(A+B*y+C*z) := by
      rw [hm,hb,hc,hp]
      refine ⟨e*((6*a^2+12*i^2)*x + 2*(a*d-2*a*j+2*d*i+2*i*j)*y
        + 8*(a*d+a*j-d*i+2*i*j)*z),?_⟩
      ring
    omega
  obtain ⟨r,s⟩ := h1 _ _ _ u h v
  exact ⟨r,fun hy hz => by simpa [Z,hy,hz] using s⟩

set_option maxHeartbeats 1100000 in
theorem centered {p e a i j d x y z N H K A : ℤ}
    (hp : p=9*a^2+18*i^2+2*j^2+d^2) (hs : e=1 ∨ e= -1) (hr : (e*p*x)%3=1)
    (hm : A=e*(d^2+2*j^2-9*a^2-18*i^2)*x) (ha : 0<A)
    (h0 : p^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X → X%3=1 → X=H ∧ Z^2=K) :
    (H-A)^2=36*(a*d-2*a*j+2*d*i+2*i*j)^2*y^2+576*(a*d+a*j-d*i+2*i*j)^2*z^2 ∧
      (y=0 → z=0 → ((-a*d+a*j+d*i+2*i*j)*x)^2=K) := by
  let B := -e*6*(a*d-2*a*j+2*d*i+2*i*j)
  let C := -e*24*(a*d+a*j-d*i+2*i*j)
  have pair := quartet hp hs hr hm (rfl : B = _) (rfl : C = _) h0 h1
  refine ⟨?_,fun hy hz => (pair (by rw [hy,hz];simpa)).2 hy hz⟩
  have r : (H-A)^2=(B*y)^2+(C*z)^2 := by
    apply rigid_four _ _ _ _ ha
    · exact fun h => (pair h).1
    · intro h
      have q := quartet (y:=y) (z:=-z) hp hs hr hm (rfl : B=_) (rfl : C=_)
        (by rw [neg_sq];exact h0) h1 (by rw [mul_neg,← sub_eq_add_neg];exact h)
      rw [mul_neg,← sub_eq_add_neg] at q
      exact q.1
    · intro h
      have q := quartet (y:=-y) (z:=z) hp hs hr hm (rfl : B=_) (rfl : C=_)
        (by rw [neg_sq];exact h0) h1 (by rw [mul_neg,← sub_eq_add_neg];exact h)
      rw [mul_neg,← sub_eq_add_neg] at q
      exact q.1
    · intro h
      have q := quartet (y:=-y) (z:=-z) hp hs hr hm (rfl : B=_) (rfl : C=_)
        (by rw [neg_sq,neg_sq];exact h0) h1
        (by simp only [mul_neg,← sub_eq_add_neg];exact h)
      simp only [mul_neg,← sub_eq_add_neg] at q
      exact q.1
  rw [r]
  simp only [B,C,mul_pow,neg_sq,show e^2=1 by rcases hs with rfl|rfl<;>norm_num]
  ring

end Pentagon

namespace Pentagon

theorem two_directions {B C D E x y z F K : ℤ} (hx : 0<x)
    (hl : B+2*C=D+2*E)
    (h : F=36*B*y^2+576*C*z^2 ∧ (y=0 → z=0 → C*x^2=K))
    (k : F=36*D*y^2+576*E*z^2 ∧ (y=0 → z=0 → E*x^2=K)) :
    B = D := by
  by_contra hn
  have e : (B-D)*(y^2-8*z^2)=0 := by
    apply mul_left_cancel₀ (show (36:ℤ) ≠ 0 by decide)
    linear_combination k.1 - h.1 - 288*z^2*hl
  have he := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn)
  obtain ⟨hy,hz⟩ := irrational_two y.natAbs y (2*z) rfl (by linarith)
  have h1 := h.2 hy (by omega)
  have h2 := k.2 hy (by omega)
  have := mul_right_cancel₀ (pow_ne_zero 2 hx.ne') (h1.trans h2.symm)
  omega

set_option maxHeartbeats 800000 in
theorem two_images {p e a i j d x y z N H K : ℤ}
    (hp : p=9*a^2+18*i^2+2*j^2+d^2) (hs : e=1 ∨ e= -1) (hr : (e*p*x)%3=1)
    (ha : 0 < e*(d^2+2*j^2-9*a^2-18*i^2)) (hx : 0<x)
    (hn : a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0)
    (h0 : p^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X → X%3=1 → X=H ∧ Z^2=K) :
    False := by
  let A := e*(d^2+2*j^2-9*a^2-18*i^2)*x
  have hA : 0<A := mul_pos ha hx
  have data (I J : ℤ) (hi : I^2=i^2) (hj : J^2=j^2) :
      (H-A)^2=36*(a*d-2*a*J+2*d*I+2*I*J)^2*y^2+
        576*(a*d+a*J-d*I+2*I*J)^2*z^2 ∧
      (y=0 → z=0 → (a*d+a*J-d*I+2*I*J)^2*x^2=K) := by
    have pre := centered (a:=a) (i:=I) (j:=J) (d:=d)
      (by rw [hi,hj];exact hp) hs hr (by rw [hi,hj]) hA h0 h1
    have alt := centered (a:=a) (i:=I) (j:=-J) (d:=d)
      (by rw [hi,neg_sq,hj];exact hp) hs hr (by rw [hi,neg_sq,hj]) hA h0 h1
    refine ⟨pre.1,fun hy hz => ?_⟩
    rw [← alt.2 hy hz]
    ring
  obtain ⟨I,J,hi,hj,ne⟩ := variation hn
  apply ne
  apply two_directions hx _ (data I J hi hj) (data i j rfl rfl)
  rw [relation,relation,hi,hj]

end Pentagon

/-! ## Finding a dominant coordinate with a short table -/

namespace Pentagon

/-- Each residue row gives a gap bound g, a count m of exceptional small
multipliers and an offset into the table of four 9-bit coordinates.
The 7-bit shifts give the recommended candidate for each square-root residue.
All inequalities, divisibilities and quaternion identities are tested here. -/
theorem apply_window (n b header gaps book : ℕ)
    (test : ∀ l : Fin n,
      let idx := n*b+l.val
      let u := idx%96
      let r := 3*u+1+u%2
      let e : ℤ := if idx<96 then -1 else 1
      let recd := (header >>> (32*l.val))%4294967296
      let g := recd%128
      let m := (recd >>> 7)%1024
      let off := recd >>> 17
      (0<g ∧ 12*g*g ≤ r+288*m) ∧
      (∀ j : Fin 144,
        let i := (gaps >>> (7*(144*l.val+j.val)))%128
        let w := 144+j.val-i
        let t := r+131040-w*w
        i < g ∧ i < 144 ∧ (t%8=3 ∨ t%32=12 ∨ t%32=20 ∨ t%32=24) ∧
        ((w%3=0 ∧ (e= -1 ∨ r%3=2)) ∨ (e=1 ∧ t%9=0))) ∧
      ∀ k : Fin m, 90 ≤ r+288*k.val →
        let q := book >>> (36*(off+k.val))
        let a : ℤ := ↑(q%512)
        let i : ℤ := ↑((q >>> 9)%512)
        let j : ℤ := ↑((q >>> 18)%512)
        let d : ℤ := ↑((q >>> 27)%512)
        (↑(r+288*k.val:ℕ) : ℤ)=9*a^2+18*i^2+2*j^2+d^2 ∧
        0 < e*(d^2+2*j^2-9*a^2-18*i^2) ∧
        (a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0))
    (idx : ℕ) (h : n*b ≤ idx) (h' : idx<n*(b+1)) :
    let u := idx%96
    let r := 3*u+1+u%2
    let e : ℤ := if idx<96 then -1 else 1
    ∃ g : ℕ, 0<g ∧
    (∀ j : Fin 144, ∃ i : ℕ, i < g ∧ i < 144 ∧
      let w := 144+j.val-i
      let t := r+131040-w*w
      (t%8=3 ∨ t%32=12 ∨ t%32=20 ∨ t%32=24) ∧
      ((w%3=0 ∧ (e= -1 ∨ r%3=2)) ∨ (e=1 ∧ t%9=0))) ∧
    ∀ k : ℕ, 90 ≤ r+288*k → r+288*k < 12*g*g →
      ∃ a i j d : ℤ, (↑(r+288*k:ℕ) : ℤ)=9*a^2+18*i^2+2*j^2+d^2 ∧
        0 < e*(d^2+2*j^2-9*a^2-18*i^2) ∧
        (a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0) := by
  rw [Nat.mul_add,Nat.mul_one] at h'
  let l : Fin n := ⟨idx-n*b,by omega⟩
  have c := test l
  dsimp only at c ⊢
  have eq : n*b+l.val=idx := by dsimp [l];omega
  rw [eq] at c
  refine ⟨_,c.1.1,?_,?_⟩
  · intro j
    have a := c.2.1 j
    exact ⟨_,a⟩
  · intro k hk hlt
    have bound := c.1.2
    have hm : k < (((header >>> (32*l.val))%4294967296) >>> 7)%1024 := by omega
    have a := c.2.2 ⟨k,hm⟩ hk
    exact ⟨_,_,_,_,a⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem certified_windows (idx : ℕ) (hidx : idx < 192) :
    let u := idx%96
    let r := 3*u+1+u%2
    let e : ℤ := if idx<96 then -1 else 1
    ∃ g : ℕ, 0<g ∧
    (∀ j : Fin 144, ∃ i : ℕ, i < g ∧ i < 144 ∧
      let w := 144+j.val-i
      let t := r+131040-w*w
      (t%8=3 ∨ t%32=12 ∨ t%32=20 ∨ t%32=24) ∧
      ((w%3=0 ∧ (e= -1 ∨ r%3=2)) ∨ (e=1 ∧ t%9=0))) ∧
    ∀ k : ℕ, 90 ≤ r+288*k → r+288*k < 12*g*g →
      ∃ a i j d : ℤ, (↑(r+288*k:ℕ) : ℤ)=9*a^2+18*i^2+2*j^2+d^2 ∧
        0 < e*(d^2+2*j^2-9*a^2-18*i^2) ∧
        (a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0) := by
  have h : idx/24 < 8 := by omega
  generalize eq : idx/24=u at h
  interval_cases u
  · exact apply_window 24 0 (
      (0x4a4030c0498030c0404252a03b8131e03ac030c03a0030c0384071202f0252a02e4030c02d8030c028c131e027007120264030c0258030c020c131e01c0131e01b4030c01a8030c0114252a00c8131e00bc030c00b0030c009407120000252a <<< 0)) (
      (0xc1010074e1b3464c172c54a13244480f0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb151c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c5090404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c1010014203 <<< 0) |||
      (0x9101c305080c10100142030404029509d325488d121407cf1d386cd19305cb150a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c50916284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142031c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c50 <<< 16384)) (
      (0x8040902018040702000040500000000003014080b03010020b03014040903014040703010020500000000000800060c04000020b0400c04090080002080400002050000000000180808300180800300301c0a2f00008082f0a82c062e0181c0a2e0181c062e060080c2d07850082c06008042d048080c2c0a808002c04808042c000080c2b0182c0e2a00008042b0181c0a2a0181c062a0302c0a290600808290301c02290184004280180808280180800280600808270301c02270181c0a260181c0626000080c250d80808240000804250a80800240480804240182c0e220600804230181c0a220181c06220301c0a2100008082101840042001808082001808002000008081f0181c0a1e0181c061e0d808081c06008041d0a808001c04808041c0a82c061a00008041b0181c061a0600808190301c02190180808180180800180301c02170181c0616048080c140000804150480804140600804130181c06120000808110180808100180800100181c060e06008040d04808040c00008040b0301c02090180800080000804050000000000581804220103008210100008210580c0a200580c062001030081f01000081f0580c121c05818041e0580c0e1c058240a1c05824061c0580c021c01018081b01000041b05818041a0800c06190101804190580c06180800c06170101804170581804160101808150100004150580c02140a00c0a110581804120100008110580c061001000080f05818040e05824060c0580c020c01000040b01018040901018040701000040500000000004804040c00004040b00020020901804000800004040500000000007000060b02818060a070180607028180606028180602000000000048140214000140613078100012048140a1004814061007810080e07810000e00014060d04814020c00014020b0301004090301004070001402050000000000080008300d00c062f0500c0a2f0500c062f0980c0a2e0980c062e0e000082d040180c2d098300c2c04018042d008180c2c09800042c00818042c04030082b04000082b0980c0a2a0980c062a0500c0e29040000c29040180829040000429088000828008000828040000c270401808270400004270980c06260e0180425040300825040000825008180c240980004240081804240502412210401804230980c06220d00c06210500c0a210500c06210880008200080008200500c0a1f0500c061f0980c061e040180c1d098000c1c04018041d09800041c00818041c04000081b0980c061a040000c190401808190400004190080008180401808170400004170403008150400008150980004140081804140401804130500c0a110500c06110080008100500c060f008180c0c04018040d00818040c040180809040000409040000407008180404000000000 <<< 0) |||
      (0xc03008040b01808000a0180808060180800060000000000380008300100c0e2f010240a2f01024062f0100c022f0580c0a2e0580c062e08030082d08000082d058300c2c058000c2c05818082c05800042c0a000082b08018042b0e80c022a0580c0a2a0580c062a0a01808290100c0a290100c06290383008280380008280a01808270100c0a270100c06270580c0a260580c06260a0000825080180425058000c240581808240580004240800008230e80c02220580c0a220580c0622010240a210102406210100c0221038000820010240a1f01024061f0100c021f0580c061e08000081d058000c1c05818081c05800041c08018041b0580c0a1a0580c061a0100c0a190100c06190380008180100c0a170100c06170580c06160801804150581808140580004140580c0a120580c06120102406110100c021101024060f0100c020f05818080c05800040c0580c060a0100c06090100c060705800040400000000003028060b03004040b01804000a03020020701804000600000000002800060c0200c040b0200006090280002080200c040500000000004814062206038042100010082107838002001810082001810002000010081f048140a1e04814061e030140a1d03014061d01838041c04810041c09014021b00010041b04814061a06010081906010001901810081801810001806010001704814061609014021500010041504810041403014061304814061200010081101810081001810001004814060e03014060d04810040c00010040b0601000090181000080001004050000000000080c06140400c0613008000812008240a100082406100080c021000800080e0400c060d0080c060c0400c020b0500004090080c02080400c020500000000001808060c000080a09000080609018080208018080604000000000058000a0a0100c040b0100006090100006070100c0405000000000048200422060040a21060040621000040221000040e1f01804022006004061f00004021f04820041e03028081d03020041d018040a1c01804061c048200c1a04828081a04820041a000040a19000040619090200817018040218000040617048200416018440614018040a1401804061403020041304820041206004061100004021101804021000004020f03020040d01804060c04820040a00004060901804020801804060400000000002830102002030082102000082102830082002800082002030081f02000081f0b80c021e070240a1d07024061d0700c021d06800081c02818041c02018081b02000041b020180c19068180c180201804190280008180b8240616020180417020000c150201808150200004150281804140700c021302030081102000081102800081002000080f07024060d0700c020d02818040c02000040b0201 <<< 8192) |||
      (0x301c080b0301c000b01808020a03008060701808020600000000003800060c0801806090380c0808038000208038000604000000000048280430030040e2f06028082f06020042f03004022f0a804062e01820142c01804022e06020082d00028042d018200c2c04820082c01820042c0c020002b00020082b018040e2a0a804062a030440a2901804022a030040a29030040629078200828048280428000200c27030040a270300406270a8040626060280c25018040226000200825018200c240482008240182004240602008230002804230a8040622030040e2101804022206020042103004022104828042006028081f06020041f03004021f000280c1d01804021e00028041d04820081c01820041c00020081b0a804061a000200c1901804021a030040619048280418030040a170300406170c020001501804021604820081401820041400028041306028081101804021203004021106020040f03004020f01804020e01820040c030040a0901804020a030040607018040206000000000028000822020240a210202406210200c02210680c06200280c022002024061f0200c021f02800081e07018081d07000041d0280c0a1c0280c061c068180c1a02830081a02800081a0200c0a190200c06190680c06180280c02180200c0617028000816068240a140280c0a140280c06140700004130280008120202406110200c02110280c02100200c020f07000040d0280c060c02800080a0200c06090280c02080280c060400000000001810060c00014040b0001006090181002080001404050000000000500c080b05000020b00800020a0500c04070080002060000000000481c02140001c061301808081201808001203008001103008080f03008000f01808000e0481c020 <<< 16384))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 1 (
      (0x414030c0408030c03bc131e03a007120394030c0388030c033c131e02f0131e02e4030c02d8030c0244252a01f8131e01ec030c01e0030c01c407120130252a0124030c0118030c00cc131e00b0071200a4030c0098030c004c131e0000131e <<< 0)) (
      (0xc70d182c509101c305080c10100142030a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509 <<< 0) |||
      (0x30404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb151c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c5090404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c50916284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142031c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c1420 <<< 16384)) (
      (0x40605000040203028180830028000430020000c2f02018082f02000042f0680c0a2e0680c062e0280c022e02030082d02000082d068000c2c06818082c06800042c020180c2b068240e2a02018042b0680c0a2a0680c062a0280c022a0702406290700c0229028000c280281808280280004280702406270700c02270680c0a260680c06260280c0226068300c240201804250681808240680004240203008230200008230680c0a220680c06220280c022202018082102000042102818082002800042002018081f02000041f0680c061e0280c021e02000081d06818081c06800041c0280c0e1a02018041b0680c061a0280c021a0700c02190281808180280004180700c02170680c06160280c02160201804150680004140200008130680c06120280c021202000041102800041002000040f0280c020e06800040c02018040b0280c020a0280004080280c02060280c020209014040b03014040b01810020a03010060701810020601810020200818060c0400c040b0400006090080c04080400c04050080c04000481c0622000080c210485004200000804210480808200180804200782c0a1e00008041f0481c061e0301c0a1d00008081d07808081c07808001c06008081b0301c021b0481c061a0485004180600804190480808180180804180600804170481c06160600808150301c02150780800140000808130481c0612018080c1000008041101808041000008040f00008080d07808000c0301c020b0600804090180804080301c02050000000000380c06140100008130380008120101808110100004110380c021001000040f01000080d0380c060c01018040b0382406080380c020801018040500000000004820020c00020020b06004040901804040800020020500000000007018060b0280c080a02800020a07000020702800020600000000001810082201810002203010082100014022101834022001814022003010081f00014021f01810081e01810001e018340a1c018140a1c01814061c09010041b03010041b01810081a01810001a00014061901834021801814021800014061701810081601810001603010041501814061407838001201810081201810001200014021101814021000014020f01810000e01814060c03010040b01810000a0181402080181000060000000000082406220080c0222040000821008000c2000818082000800042004000081f008240a1e00824061e0080c021e0500c061d09818041c040000c1b04018081b04000041b00824061a0080c021a0401804190081808180080004180401804170082406160080c02160400004150500c0a130500c06130082406120080c021200818081000800041000824060e0080c020e04018080b04000040b0080c020a0080004080080c0206000000000 <<< 0) |||
      (0xa0500006070080c04060080c04020480808220180804220601c06210300804210182c06200181c02200601c061f03008041f04808081e01808041e03008081d03008001d0181c061c04850041a018080c1a04808081a01808041a0001c06190182c06180181c02180001c06170480808160180804160181c0a140181c06140300808130300800130180804120300804110181c021003008040f01808040e03008000d04808080a01808040a0181c02080180804060300800030382406220380c0222080180421038000c2005800082003800042008018041f038240a1e03824061e0380c021e01024061d0100c021d05818041c0100c0a1b0100c061b03824061a0380c021a038000c18058000818038000418038240a160382406160380c02160100c06150581804140102406130100c02130380c021205800081003800041003824060e0380c020e0100c020d0100c060b0380c020a0380004080380c02060100c020303004000d03020020b01804040a03028020701804040603004000302000020d02000060b0201806090280c0408020000605020000203048100830018100430000100c2f09014022f00010042f0a814062e01834022e01814022e06038042d00010082d0d810042c07810082c07810002c01814122a06010082b06010002b0a814062a01834022a01814022a030140a29030140629018100c28048100828018100428030140a270301406270a81406260183402260181402260601008250601000250781008240781000240603804230001008230a814062201834022201814022209014022100010042104810082001810042009014021f00010041f01834021e01814021e00010081d07810081c07810001c06010081b06010001b01834021a01814021a03014061904810081801810041803014061701834021601814021606010001507810001400010081301834021201814021200010041101810041000010040f01814020e07810000c06010000b01814020a0181004080181402060001004010081808220080004220500008210400c02210980c0220040240a1f05000081f0400c021f00818081e00800041e0980c0a1c0980c061c050000c1b05018081b05000041b00818081a00800041a0400c06190980c02180400c0a170400c0617008180816008000416050000415088000c12008000c120081808120080004120400c021105000080f0400c020f00800040e05018080b05000040b00800040a0400c060700800040600800040200008020d00008060b0601c000904808020800008060500008020301000020d01000060b03800020a010180607038000206010000203048040614060040613000040213078040a1007804061004804021004828040e06004060d00004020d00004060b0302004090480402080000 <<< 8192) |||
      (0x3008020d03008060b04808020a0302c000704808020603008020305800060c0800c08090800002090380c04080580006040380c040007804062204804022200020082107828082001820082001820002000020081f078040a1e07804061e04804021e06020041d03004021d04820041c030040a1b03004061b07804061a04804021a00028041901820081801820001800028041707804061604804021603004061504820041406020041303004021304804021201820081001820001007804060e04804020e03004020d03004060b04804020a018200008048040206030040203020240a130202406130200c0213028000412028300c0e028000c0e02818080e02800040e0200c020d0200c060b02800040a0700004070280004060200c020300010020d00010060b0601404090181404080001006050001002030080c0c0a0500c040b0080c040 <<< 16384))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 2 (
      (0x48c030c0480030c03ee24aa03a4129e0398030c038c030c0372069202e024aa02d4030c02c8030c027e129e026406920258030c024c030c0202129e01b8129e01ac030c01a0030c010e24aa00c4129e00b8030c00ac030c00920692000024aa <<< 0)) (
      (0x44070c142030404011203c70d182c5090a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15 <<< 0) |||
      (0x1407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b142 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb151c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c5090404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d12 <<< 16384)) (
      (0x8040f02018080d02000040d0700c020b0200008090281804080700c020502000040303010020d03010060b01814040a04814080601814040603010020304000020d00800020c0401806090080006080400006050080002040480804300302c0a2f06008082f0301c022f0182c0a2e0182c062e0181c022e000080c2d01808102c00008042d01840042c01808082c01808002c0d81c0a2a06008042b0182c0a2a0182c062a0181c022a0301c0a29000080829048080c280a80800280480804280301c0a270000808270182c0a260182c06260181c02260180810240600804250184004240180808240180800240181c0e220000804230182c06220181c02220600808210301c02210a808002004808042006008081f0301c021f0182c061e0181c021e078080c1c00008041d01808081c01808001c06008041b0182c061a0181c021a0000808190a80800180480804180000808170182c06160181c02160600804150180808140180800140000804130181c02120301c02110480804100301c020f0181c020e00008040d01808000c0181c020a0480804080181c02060180800040380004220800c06210101804210582406200580c02200800c061f01018041f05800081e03800041e01018081d01000041d0580c061c038300c1a038000c1a05800081a03800041a0100008190582406180580c02180100008170580008160380004160580c0a140580c06140101808130100004130380004120101804110580c021001018040f03800040e01000040d05800080a03800040a0580c020803800040601000040300004040d01804000c0000408090480404080600404050180400040700c080b07000020b0280c040a0700c04070280c04060280c040203010081300014021301810041203010041104814021003010040f01810040e00014020d00014060b01810040a048140208018100406000140203008180430040000c2f04018082f04000042f09824062e0980c022e0e018042d04030082d04000082d08830082c08800082c00800082c040180c2b0980c0e2a04018042b09824062a0980c022a0d00c06290500c0a290500c0629008180c280980004280081804280500c0a270500c06270982406260980c0226040180c250080010240401804250880008240080008240403008230400008230982406220980c0222040000c2104018082104000042109800042000818042004018081f04000041f0980c021e04030081d04000081d08800081c00800081c098240a1a04018041b0980c021a0500c0a190500c06190980004180081804180500c06170980c02160883008140401804150080008140400008130980c021204018081104000041100818041004000040f04000080d00800080c04018040b0500c0609008180408040180405040000401 <<< 0) |||
      (0x60080006020601c06130300804130480804120781c06100481c02100a808000e04808040e03008040d0001c060b04808040a0300800090300800070300804030580004300a018082f0100c0a2f0100c062f058240a2e05824062e0580c022e0a000082d08018042d0c800082c03830082c03800082c08030082b08000082b0580c0e2a058240a2a05824062a0580c022a010240a290102406290100c0229058180828058000428010240a270102406270100c02270582406260580c02260800008250c80008240383008240380008240a0000823080180423058240a220582406220580c02220100c0a210100c06210581808200580004200100c0a1f0100c061f05824061e0580c021e08018041d03830081c03800081c08000081b058240a1a05824061a0580c021a0102406190100c02190580004180102406170100c02170580c02160383008140380008140801804130582406120580c02120100c06110580004100100c060f0580c020e03800080c05824060a0580c020a0100c02090100c02070100c060103004040d03028020b04804040a0300400090300400070300404030200c040d02800020c0200c080902000020902000020702800020404814022206010082106010002101838042004810042006010081f06010001f07814061e04814021e09014021d00010041d01810081c01810001c03014061b07814061a04814021a00010081901838041804810041800010081707814061604814021603014061501810081401810001400010041304814021206010001104810041006010000f04814020e00010040d01810000c04814020a0481004080481402060181000040080c02140400c02130081804120500004110080c061005000040f00818040e0400c020d0080c020c00818040a0080c06080081804060080c02040182c040c01808020c0600806090000802090000802070180802040100c040d01018060b0380c040a0100002090100002070100c0403018200022000040a21000040621018040a20018040620000040a1f00004061f01820081e01820001e018040e1c0a804061c030200c1b01804021c03020041b01820081a01820001a060040619000040219018040618060040617000040217018200016030200415078200c1201804021401820081201820001200004061101804061000004060f01820000e03028080b01804020c01820000a000040209000040207018040204020180c210f80004200201804210680008200281804200b80c0a1e02018041f020300c1d020000c1d02018081d02000041d02800081c07024061b0700c021b068001018020300819020000819068000818028180418020000817070240a150702406150700c0215028000814020180813020000413028180c100201804110281804100201 <<< 8192) |||
      (0x301c000d0302c000b01808060a0300802090300802070180806020380c080c03800020c0800c04090380006080380c0804038000204018200430000200c2f030040a2f03004062f01844062e018040a2e01804062e0c020002d00020082d048280c2c07820082c04828042c000280c2b06020082b00028042b01844062a018040a2a01804062a060280829060200429030040229048200828018200428060280827060200427030040227018040a260180406260602008250002804250782008240482804240c0200023000200823018440622018040a22018040622030040a21030040621048200820018200420030040a1f03004061f018040a1e01804061e00020081d07820081c04828041c06020081b00028041b018040a1a01804061a060200419030040219018200418060200417030040217018040616000280415048280414000200813018040a1201804061203004061101820041003004060f01804060e04828040c00028040b01804060a0300402090300402070180406020281804220200c0a210200c06210280c0a200280c06200200c0a1f0200c061f06800081e02818041e0280c0e1c0680c0a1c0680c061c0280c021c07000041b06800081a02818041a0202406190200c02190280c06180202406170200c02170281804160700004150680c06140280c02140680008120281804120200c06110280c06100200c060f02818040e0680c060c0280c020c02818040a0200c02090200c02070280c020400014040d01810020c00014080900010020900010020701810020405000020d05000060b00800060a05018060700800060 <<< 16384))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 3 (
      (0x3fc030c03f0030c03a6129e038c06920380030c0374030c032a129e02e0129e02d4030c02c8030c023624aa01ec129e01e0030c01d4030c01ba0692012824aa011c030c0110030c00c6129e00ac069200a0030c0094030c004a129e0000129e <<< 0)) (
      (0xd325488d121407cf1d386cd19305cb150a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e182840608080101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c50916284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142031c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f <<< 0) |||
      (0xb3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c5090a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a1220386040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038616284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c101001420316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1 <<< 16384)) (
      (0x0040e00004060d04804020c00004020b048040608018200406000040205068000430070240a2f07024062f0700c022f068240a2e0280c0a2e0280c062e020180c2d02818102c02018042d028000c2c02818082c02800042c02030082b02000082b068240a2a0280c0a2a0280c062a020000c29020180829020000429068180828068000428020000c270201808270200004270280c0a260280c0626020300825020000825028000c240281808240280004240680c0e220201804230280c0a220280c06220702406210700c022106818082006800042007024061f0700c021f0280c0a1e0280c061e028300c1c02018041d02818081c02800041c02000081b0280c0a1a0280c061a0201808190200004190680004180201808170200004170280c06160200008150281808140280004140201804130280c06120700c02110680004100700c020f0280c060e02018040d02800040c0280c060a02000040902000040702800040403014040d018100a0a01810060a0301002090301002070301404030400c040d0080c040c0400c08090400002090400002070080c04040481c02220a8080c200600804210780808200780800200481c0e1e06008041f0781c061e0481c021e06008081d0301c021d04808081c01808041c00008081b0781c061a0481c021a0184008180000804190780800180781c0a160000804170481c02160000808150480808140180804140301c02130481c021206008041107808001006008040f0481c020e0301c020d01808040c0481c020a0000804090000804070180804040380c02140101804130580004120380c0a100380c061005818080e05800040e01018040d0380c020c05800040a0100004090100004070380c020400020020d01804040c0002806090000404090000404070180404040b00c040b0700c040b02800060a070000607028000606028000602048100422000140a21000140621018140a20018140620000140a1f00014061f01838041e04810041e09010041d03010041d01834021c01814021c048100c1a01838041a04810041a0301008190001402190181406180301008170001402170481004160a814061401834021401814021403010041304810041200014061101814061000014060f04810040e03010040d01814020c04810040a0001402090001402070181402040080c0622098180c20040180421098180420040180c1f008240e1e04018041f0080c0a1e0080c061e04018081d04000041d00818081c00800041c0500c061b0080c0a1a0080c061a0400008190981804180403008170400008170080c0a160080c06160500c06150081808140080004140400004130080c06120401804110880c0a0e04018040f0080c060e04000040d00800040c0080c060a0400008070080c0606008000404 <<< 0) |||
      (0x60200c020500010060d01814040c00010020b0001404090001404070001002050500c040d05018060b00818060a0500002090500002070500c04030780800220001c0a210001c06210181c0a200181c06200001c0a1f0001c061f07808081e07808001e0181c0e1c0182c0a1c0182c061c0181c021c03008081b03008001b07808001a0601c06190300804190181c06180601c06170300804170780800160300808150300800150181c02140780808120780800120001c06110181c06100001c060f07808000e0182c060c0181c020c03008000b0300804090300804070300800050380c0622080000821058180c200a0180c1f05818042008000081f0c80c061e0380c0a1e0380c061e0100c0a1d0100c061d05800081c03800041c01024061b0100c021b0380c061a080180419080180c170581804180801804170380c0a160380c06160102406150100c02150380004140100c06130380c061208030080f0581804100380c0a0e0380c060e0100c060d03800040c0100c020b0581804080380c06060100c020503020020d03004080b03004000b03004040903004040703004000502000060d0280c040c02000020b0200c04090200c0407020000205078100030060100c2f030140a2f03014062f018340a2e018140a2e01814062e01838102c06010082d06010002d018100c2c04810082c01810042c06038042b00010082b018340a2a018140a2a01814062a000100c29090140229000100429078100828078100028000100c27090140227000100427018140a26018140626060380425000100825018100c24048100824018100424060100823060100023018140a22018140622030140a21030140621078100820078100020030140a1f03014061f018140a1e01814061e06010081d06010001d04810081c01810041c00010081b018140a1a01814061a09014021900010041907810001809014021700010041701814061600010081504810081401810041406010001301814061203014061107810001003014060f01814060e06010000d01810040c01814060a000100409000100407018100404050180c210400c0a210400c06210980c0620050180c1f0400c0a1f0400c061f09818041e050000c1d05018081d05000041d0980c021c098180c1a05000101909818041a040240a190500008190400c0219040240a170500008170400c0217098240a140982406140980c02140501808130500004130400c0a110400c06110400c0a0f0400c060f05018080d05000040d09818040a0500008090400c02090400c020705000040300008060d04808020c00008020b04808060806008060500008020501000060d0100c080b01000020b0100c04090100c040701000020504804021400004061301820041203020041104804061003020040f0182 <<< 8192) |||
      (0x3008060d0302c040b03008020b0301c00090301c00070300802050580c080c0380c040c0800006090580006080800c04050380c040404804062206020082100028042104828082004820042006020081f00028041f048040a1e04804061e030040a1d03004061d01820081c01820001c06020041b03004021b04804061a000200819048280818048200418000200817048040a1604804061606020041503004021501820001403004061304804061200028041104820041000028040f04804060e03004060d01820000c03004020b0482004080480406060300402050200c0a130200c061306800041207000041107018080f07000040f06800040e0200c060d02024060b0200c020b06818080606800040 <<< 16384))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 4 (
      (0xa24030c09ce15a0093a252a09020e1a08f6030c08d4089408b8071207a0463a0794030c0752109c0706131e053c72ca0530030c04da15a0048e131e034c50be0340030c031e0894028a252a023415a00228030c01e6109c01ca0712000072ca <<< 0)) (
      (0x582f5cb562b54a54274c95223448501f0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c1628488284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb1514244070c14203040401f3c74e1b3464c172c54a13244480f1c3460b14244070c1420304040030404011203c70d182c509101c305080c101003460b14244070c142030404011203c70d182c509101c305080c101000c101007cf1d386cd19305cb15284c911203c70d182c509101c305080c1010054a13244480f1c3460b16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509244480f1c3460b14244070c14203040400f1c3460b14244070c142030404049911e345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101003c70d182c509101c305080c1010095223448501f3c74e1b3464c172c54a13 <<< 0) |||
      (0x9305cb15284c911203c70d182c509101c305080c1010054a13244480f1c3460b0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038606080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e18284101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101003c70d182c509101c305080c101000400f1c3460b14244070c142030404001003c70d182c509101c305080c101000400f1c3460b14244070c142030404049911e345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d32516284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142033c74e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100b562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100f5e3b74e5c376cd5a3364c <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488900404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c1010014203182c509101c305080c10100244070c142030404011203c70d182c509101c305080c1010064c172c54a13244480f1c3460b14244070c142030404009101c305080c1010064c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100244070c142030404019305cb15284c911203c70d16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808012203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c101001420314244070c14203040401f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040403970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101007cf1d386cd1 <<< 16384)) (
      (0x008007d87808002daa004001aab810007d86004007d84808001bab804007d830040074908040048a400800758f00400629b0040050a1010005a9e00400758d8080050a100800748d80c00639980400748d80400758c004007589014006c9380400758a808003fa4010006b938040023a880c0075890040023a8804006298004002da70040035a5808007586004007487804006c90804007583004006296808007484804005a998100074818040012a8808005a99808002da5808001aa7014006c8d804006b8d80c00639380c006b8d804006393804001aa7004005a980040024a580c006c8a8040024a58040023a5804006b8a80400509b008006292004006c87804006b8780c006390804006b87804006c84804006b8480c006c81804006b84804002da2808006b8180400628f00400628d81000638d804005a9380800628d808005098008001aa400400479b00800638a80c00628c00400638a8040012a400400628a8080048950280008a4008005a90808006387804001ba280400628780800628600c006384804006286004006381804001aa1014006283004005a8d80800359c810001aa100c005a8c00c001aa1004005a8c004002d9e00400239f804005a8a8080012a1004005a8900c005a87810005a890040000a100800359b004002d9c80800508f010005a86004005a8480800508f008005a8300400239c814003599808002d9b00c00249c80c002d9b00400249c80400239c80400508c008003f9500800129e004003598004001b9c80c002d99808001b9c804002c9980400488f00800508601000478f00800129c808005086008002d96818002d9800400508300800249980400239980400359500400478c00800249681c00129b004001b9980c002c96804001b99804003f8f008004789008002d9500c004786010002d9500400249680c003592004002496804002396804004783008002d93808003590808002c93804001298004000098010001b96804003f8900800358f004003f8601000249380c001296808002493804002393804001a95004002c90804002d8c01c00358c004001b9380c002d8f004001b93804001a92014000895008002d8d808003589004002c8d804003587808001a92004002d8c004003586004003584808002d8a808003583004002c8a80400248d804002d89004000092008002d87808001a8f004002c87804002d86004002d8480800248a804002d8300400128d810002c8180400088f008001a8c004002487804002387804001b8a80400238480c002484804002384804002481804002381804001b87804001a8600c001b8480c001a86004001b84804001287808001b81804000089008001286004001284808001601800011283004000086008000d03c0201088300800008300800050240201000000000 <<< 0) |||
      (0x01d8c01000148f004002a86008001d8c00800218a80400268780400028f00800268480c00218780c00268480400218780400268180400218480c00148a808002184804001d86008002181804001489004001d8300800068a80400148600c000b89004001486004001484808000b8600c001483004000b86004000b84808000206000010b83004000283008000681804000000000000905c04010305c04010903806010303806010781400020000000001a87802001a86c0400098a806001a85404001a84802001287802001a81802000089002001285404001284802001183c04001281802000086002000983c04000883002000083002000000000003192808004685004004684004004680808003191808004089804004385008004088804002e9180800348e01000199600400318e01400289280400139600800019700400408080400289180400318e004000496008000196004003789804002e8e004003788804001f9180c002e8d004001f91804001991810002b8d00800318980800199180800378080400109280400348400800109180c000792804001091804003185004003184004000791804001c8e008002e85004002e84004002888804002b8500800168e00400198d00400270740201168d00400138d008001f89804002880804001f8880400018d00c00198980800018d004001988808001c84010001688808001c85008001f8080400198400c001985004001984004001685004001684004001680808001502c0201108080c00018500c00108080400018500400018400400078080400000000000298cc02003286c0600159140600328540600298b402003283c02003282402002989c0600158fc0200298840a002988406001e8cc0200298540e002986c0200058fc02002985402002983c06002982406002980c0200058e402001e8840a000e8cc0200058cc0a00058cc06001e86c02001589c02001e85402001e83c06001588402001e80c02001586c06000589c02001585406000e8540e001583c02001582402000e85402000e83c06000e82406000e80c02000583c02000582402000000000000486802001080404000d82002000a82002000482802000000000002b07802012f01802011d0cc0401190d802012b0480201190cc04012b0180201190b40c011d0a80201190b404010b0d80201190a802010b0cc0401070cc04011d07802011d06c04010b0b404011907802011d0480201070a802011d0180201190480201070780e011901802010b07802010707802010706c04010b05404010b04802010704802010b01802010701802010000000001c83406001387c02001087c06000487c0e001385c02001085c06000487c02001381406001083402001081402000a83800020783402000781402000000000007d890040008ad <<< 8192) |||
      (0x3c02001b8240200088840a00088840600008840600088540e000886c02000086c02000885402000085402000882406000880c02000000000001081c08000785006000485002000484002000182c04000000000003700c00011312002013503002013500c0001131140001250cc0001011200201230cc0001250b40801250b40001230b40801230b40001130f00201110f00201250900201130cc1001230900201010f002012506c0001130cc00012505400012306002012305400012500c0001110b400012300c0001010c00201010b40801010b40001110900201130600e011306c08011306c00011106c00011305400011105400011303002011300c00011100c00010105400010583c00020103002010000000000192402003184402000191c02003180402002e84c06002e84402002588c0e002e80402002589402002588c0200168d406002289402002288c02000d8dc06000a8dc06002584c02000a8d402002580406002284c02001988c06002280406001688c06000d8940e00198440e001984c0a000d89402001984402000a88c02001980402000d84c0e001680402000d8440a000d84c02000a84c02000d8040600018440200030280401000000000658c008004a9b008004e998040069848040065890100069818040053968080026a280400419c80c003c9e00400419c80400459b0080021a2804002aa1008005395004006583008005c8f004005c8d810004e96804005c8c014005c8d8080014a2808000ba281000339e004005390818005c8c004001da100800539200400419980400269f804005c8900c0014a100c005c890040014a100400219f804005c8600c003c99808005c8600400538f00400538d810005c8300400538c01400339b004004595008004e90804003c98004004a9200800538c00400538901400269c80400538a80800029e018003c96808002a9b00800538900400149c818005387808004a8f008004193804005386004003c9500400269981400538300400149c80800458f01000269980c004a8c008002699804004e8780400069c804004190804003c9200c004e84804003c92004004e81804000b9b00c00458c008000b9b004004a8600800269082c00418d804004a83008003c8f00c002696804003c8f004002a9500800418a80c00339200400418a804003390810001498004004583008003390808003c8c004004187804000298008003c8a808002693804004184804003c87810004181804000b9680800219380400069680400218d824003c86004003c8480800338c004003c8300400269080400338a808001d9200800338900c003387810003389004000b9380800338780800069380400149200400338600400338480800268a81400338300400149080800218d804002a8900800218a81400268a8040 <<< 16384) |||
      (0x001981008001083810000788004000a8580c000d85804000a85804001081004000a83804000c010000107810040000000000050a34020050a1c1a00639bc0e006c9740a006c9740600639bc020074914060047a4c02003fa640a003fa64060000ac4060050a1c0600748fc02001baac0a00639a402006b95c02006c9440e00748e40200748b416006c944020024a940600748cc06006b944020063974160008aac02002ca7c02007489c0e006b92c0a006b92c06007489c02006397406006c9140600748840200509ec02003fa34020023a7c02007485406006c8fc02007483c02007482402006b8fc020047a0406006c8e40200509d402003fa1c0a006b8e402006c8cc060024a64020023a6402006b8cc0600489ec02006392c0600479ec02006b8b406006c89c02001ba6402003fa0406006c88402006c86c0a006c86c06006b88402006c8540600479d402006c83c02006c824020000a6406006b83c02006b8240200638e40200489bc06005098c0200479bc0600638cc06005097412002ca1c0200638b40a00638b406003f9d402005097402001ba3406006389c020023a1c0e002ca040e0063884020023a1c02002ca0402003f9bc06004898c02001ba1c0e006383c02006382402001ba1c020050944060008a1c160024a0402004897402005092c0e004797402002c9d416005092c020008a1c060000a1c06001ba0402004795c0a003f98c0200509140200508cc1e003f9741200489440a00489440600508fc06004794406003f9740200249d40a00249d406002c9bc02004892c0200508cc0e004792c02003f95c0600508cc02001b9d40a00489140200009ec0200508b40200239bc02003f94406005089c0600478fc0a00478fc0600508840600488e40a001b9bc02005086c0200239a402005085402005083c0600488cc02005080c0200478cc02002c9740600488b402002398c0600478b402004889c06004789c0a004789c06004888406002c95c02004788406004886c0200009a406004885402004883c06004785402004880c02004782406004780c02003f8b402000898c02000098c02003f89c0600239440e003f8840a002494402002394402002c9140a003f86c02000097402003f85402003f83c06003f82406003f80c02002c8fc02000895c06000095c06002491406002391406002c8e40200248fc0e00089440a00089440600248fc0200238fc02001b91406002c8b40a002c8b40600248e40200238e402000092c02002c89c0200248cc0600238cc06002c88402000891402001b8e40200238b406002c85406001b8cc0a002c83c02002c8240200088f008022488402002388402002486c06002386c06002485406001b89c02002483c02002482402002382402001b86c0a001b86c0600088b40200008b402000889c0a001b8 <<< 24576) |||
      (0x07806010d0480a010d04806010d03c04010d02404010503c0401050240401000000000048ac02001c82c02001387402001386406001382c0e001086402000787406001382c02000786402001081c02000782c0a000782c06000781c02000000000005f8a80400569081000399c808005492008005690808001ea1004005f8780400279f804003b9b008004498008005f8480400568d810005f8180400299e00c00209f80400299e00400309c8040003a100800299982800568c00400399980800179f80400568a80800548c008004495008003b9800800568900400279c804005687808003998004005489008005686004005684808003996810005683004005486008000e9e00400449200800548300800179c80c003b9500800179c804002999808004b8c008003995004002799804002099814004b8901000448f00800299800c003096804002998004002099804003b9200800448c010000e9b004001e98014003992004004b83008001799804001e9800c002796804001e98004000e99808003093804003b8c01800299500400299201c00398f004004486008000e9800c000398010000e98004003b8c00800039800800279380400309080400398c004003989014002992004003b89008002990810002093804001e93808003989004003b8600800308d804002790804003b8300800398600400298f00400298d810003983004000e9380800308a804001e90808000c8f02000278d80400308780c00298c004003087804001e8f00400298a80800278a80c00308480400278a804003081804000e8d81800298780800298600c001e8c00400298600400208a804001e8a80800298300400278480400208780c00278180400208780400178a804000e8c004000e89014002084804001e84808002081804001e83004000e87810000e89004001c01800011784804000e8600c001781804000e86004000e84808000386008000e83004000804800010383008000801800010000000000f04400010f02006010f00400010304400010900400010000000000b9080200188e404002689006002a86002001d8c002002189c08002a8300200028f00200148cc04002683c08000b8d802001d8900200148b404001889c0400148a802002183006001d86002001887806000b8a802001d83002001487802001486c04001883c04000289002001484802000b86c04001481802000f83c04000b84802000683c08000b8180200028300200000000000258c80400109100400318100800288a004000791004001f8c808002e8100800288800400288101400108e808002885808000d8e804001f8a00400198a01000288100400108c808002583804002285804000a8c804002283804001988008001f8380800108a004001f8100400108800c00078a004001088004 <<< 32768) |||
      (0x786400020f02c04010f00802010902c0401090080201000000000298cc0400308840800208f00600328480a000c92002003283c0400298a802003083c0800158fc04001e8d80200278900a001e8cc04002987802002986c0400058fc04000c8f002002984802001e8a802002981802000e8d80200058d80a000e8cc0400208600a001e87802000c8c002001589c0400038c002001e84802001588404001e81802001786006000c89002001783c08000e87802001583c04001582404000c86002000e84802000386002000e81802000583c04000383002000000000002b94804001398804000a99004000d98808000a98808004386804000498804003d8b00400348f804004382804003a8b808004082010003a8b004003d8700c004082008003d8700400378b008003a86810003d8200c003d82808003d82004001394804002290014000d94808003a82808003a82004000d94004000a9400400229000400378200800348680400228b01c002b8b804001c8f80c003482804001c8f80400288b00800109001000258b80800138f80c00258b00400138f804002b8680400228b004002887008001f8b008002b82804001c8b804002587004002882008001f8701000228700400258280800258200400228200c002282808002282004001c86804000a8b004001c8280c001087010001c82804000d86810001386804000a8700c000d87004000a87004001382804000486804000d82808000d82004000a82004000482804000000000002a83c06002189c02002a80c02002685406002188402002683c02002682402001d8840600218540600028cc02002183c02002182402001d8540200028b402001d82406001d80c02000689c02000286c1200028840a000688402000686c0a000686c06000286c02000685406000285402000683c02000682402000000000001083802000785802000d81006000783802000781404000000000001f04806011f03c04011f02404010d09c04010d0840c010509c04010d08404011703c040117024040105 <<< 40960))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 5 (
      (0xd1c030c0cc615a00c7a131e0c420e1a0c36030c0c1408940bc8131e08e8b85e08dc030c089a109c0806252a078e1e260782030c072c15a007100712061c3d360610030c05ee089405a2131e048a463a047e030c043c109c03f0131e0000fc6e <<< 0)) (
      (0x42030404019305cb15284c911203c70d0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284881c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f386cd19305cb15284c911203c70d182c509101c305080c101004480f1c3460b14244070c14203040400d182c509101c305080c101000c101003460b14244070c142030404003040400d182c509101c305080c101004480f1c3460b14244070c14203040403970ddb3568cd93160bd72d58ad529509d325488d121407cf1d16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f6cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040400f1c3460b14244070c142030404001003c70d182c509101c305080c10101b766bd5a7467cd97263c58705fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c37 <<< 0) |||
      (0x3a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038606080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e18284284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15003c70d182c509101c305080c101004c911203c70d182c509101c305080c101003c70d182c509101c305080c1010095223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040400f1c3460b14244070c142030404013244480f1c3460b14244070c14203040400f1c3460b14244070c14203040400116284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a101820200182101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509182c509101c305080c10100d5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030404009101c305080c10100d5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c1 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a942648890101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509080c101004480f1c3460b14244070c142030404011203c70d182c509101c305080c101004480f1c3460b14244070c142030404019305cb15284c911203c70d182c509101c305080c101004480f1c3460b14244070c142030404011203c70d182c509101c305080c101004480f1c3460b14244070c142030404009101c30516284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808012203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a0404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142035cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c101003460b14244070c142030404011203c70d182c509101c305080c1010176e5bb566c57ad56a5 <<< 16384)) (
      (0x0080008ad004007d87804005a9f8040050a2808007590804007d84804001aab804007d8180400758d8140048a4004003fa58100047a40040051a1008003fa580800758d8040050a100400758a81400629980c0035a581c0062998040048a2808002da582400758a8040008aa014003fa400c00509f808003fa4004003ea40080075878040008aa0040035a58040009a702800758480400599b00800758180400629680400509e004003fa2808005a9980c0012a8804005a99804002da580400489f8080000a880800479f80800509c80800359f82c00629380c0035a281400629380400599800800489e00c00519b00800489e0040035a280400509b004005a968040000a7004001aa580c003f9f808001aa580400629080400489c80800509980800479c808002da280400519801000628a81c0008a5808005198008005a9380400628d80400509800400628a81400479b00400599201000359f8040011a400800599200800628a8040048998080008a4004005a9080400628780c001aa280400628780400598f010005095004004896818006284804003e9b008006281804005a8d80400509380800359c80c00598c01000359c80400519200800598c0080000a1014005a8a804002d9c81400489500c00369b0080048950040000a1004005a87804002d9c80400518f00800508f00c005a8480400508f004005a8180400598300800359980400508d80800518901800489200400508c00c00479200400508c004003f9500400489080800508a808005189008002d99804001a9c80400508900400488f00400518600800478f00400129c804005086004005084808003f92004005083004003f9081000488c00400488901400478c00400488a808002d9680400478a80800099b008004889004003f8f00400478900400488600c004787808004886004004884808004786004004883004000099808004783004002d93804003590804003f8a808001a9680c00368f008001a96804003f89004000098004003f87808003f8600c001296804003f86004002d9080400368c008003f83004003e83008002d8d81400119500800129381400358a804003689008000895004002d8d80400358780c00129380400358780400118f020000893808003683008003584804002d8a80400358180400089200c000992008000892004000092004002d87804000090810002d8480c000890808002d84804001a8d804002d8180400088f00c00098f00800088f00400128d804001a8a80c00128a814001a8a80400118c00800040c01001128a80c00098c00800128a804001a8780400008901400118900800008a808001a84804001287804001a8180400008900400088780800128480400118300800128180400008600400098300800088300400008300400000000000 <<< 0) |||
      (0x051b90080087aa00c0047ba8080087aa0040090a5810002dbd8040086aa0080090a580800aa938040036bc0100098a1004008fa58080008bf0040062b4804003fba81000a2998040087a8808003fba8080059b6008007dab81400aa908040050b78080075ae804007dab80c008fa4004007dab80400999e00800a19800800aa8d80c0012bd80400aa8d80400a2968040008bd8080086a7008005ab4804008fa280800aa8a80c003fb900400aa8a80400a1950100050b60040090a100c00a1950080090a100400aa8780400a29380400aa8480c008fa100400aa848040011bc00800aa818040036b90080075ab804007da88040000bc0040087a4004008f9e01c00a2908040098998080047b60040035b781c00a28d81400999800800a18f01000909e00400a28d80c00a18f00800a28d804008f9e0040012ba8040035b780c0098968100035b780400909c808003fb600400a28a8040047b48080099950080087a1004007da58040075a880400a28780400989500400909b00400a18601000a2848040059b000800a28180400989380800989201400a1830080090998080048b30040000b90040047b3004009892004001ab781400879e00c00909800c00879e00400909800400998f008001ab7804007da2804008f980040051b000800988f0040012b78040050b00040062ab80400998c008008f9680800879b01400988c00c00998901000988c00400879b00c00998900800879b004008f9500400988900c0090938080098890040050ae808009887808007d9f8040087998080098860040090920040008b6004009883004007e9e008008f92004009090808008f908100087980040051ad0080062a8804001ab480400908f0040048ae808008f8f00c003fb0004008f8f004008f8d810007d9c8040059aa008008f8d80800908c00400908901400879500400908a808008f8c004002db18040048ad00c0090890040048ad004009087808005aa8804008f89004009086004009084808008f8600c009083004008f860040000b3004008692008008f830040050aa0040047ab8100048ab808003fad00c00759c804003fad00400878f0040012b180c0047a88280012b180400878d808007d968040008b18080050a8808007e9500800878c004005aa58040048aa00400878a8080062a280400878900c008787810008789004007d9380c008787808007d9380400759681c0087860040087848080008b0004008783004007d908140047a8808008683008003faa004003eaa0080035ab804007d908040075968040050a5808005aa280400629f8040048a700c007d8a81c0048a70040000ae8080047a7004007d8d8040036aa0080051a400800759380c007e890100075938040059a1008007e89008007d8a8040048a58080048a401c0047a5808007e86 <<< 8192) |||
      (0x3c0600209bc02005480c02004491402004b8cc02003b9440a00039d40200448fc0a004b8b40200279741a00209a402004b89c0600448e40a003b92c02004b8840600039bc06003095c02004b86c0200448cc02004b85402004b83c06004b82406004b80c02003094402003b8fc06004489c06002097406002795c02004488406003b8e40600448540e004486c0200179740a004485402003b8cc02004482406004480c02003b88416003b8b402000c97402002792c0600308fc02003b86c12003b8840a003b8840600279140a00308e402003b86c02001794402003b85402003b83c06003b82406003b80c0200209140600308b40600039440600208fc0e00278e402003089c0200208fc02000c92c02003088402000392c02003086c0600208e40200308540600178fc02003083c02003082402002789c02000c8fc0a00178e40200278840200038fc06002786c0600178cc06002089c0200038e40a002783c02002782402002086c0a000c8cc0200208540a001789c0200038b40e002083c0200208240200038b402001786c0600178540a001785406000c88406001783c02001782402000c86c0200038540e000c85402000c83c06000385402000c80c02000382406000000000000d84c04001082002000d82802000a82802000782002000000000002f03c00012f02400012b06006010b0fc0001070fc00012b03c00012b0240001190c006010b0e40001070e400011d09c00011d09006011d08408011d0840001190900601070c006011908400010709c10011d03c08011d03c00011d02400010709c00011903c00011902400010708400010b0600a010b06006010706006010b03c08010b03c00010b02400010702400010000000002e87c0600258c40200318340200318140200228c402000a8c41e002e83402002e81402002587c0e00228a402000d8ec06002587c0200168c40a00018ec02002585c0200258340a002583406002285c02000d8c402000a8c402002281406001987c06001687c0a000d8a402000a8a40200018a406001685c06001983402001981402001683402001681402000d85c02000a85c02000d83406000d81406000a8140600018340200000000000bd8480c0035c080400bd848040075b480c00bd818040075b4804003fbf0040087ae8080047bd81000aa9c8040051bc0080098a7004007db18040050bc0040011c20080090aa00c0008c200c0090aa0040008c20040000c20040036bf008008faa0040090a88180087ad004007eb000800aa9980c00a29f80400aa998040048bc00c001ac080c0048bc004001ac08040047bc0040075b1814008fa8808005ab781c0098a40040087ab8080090a70140075b180400a19e00800aa9680c0090a700c00aa968040090a7004005ab780c00a29c804005ab7804008fa70040 <<< 16384) |||
      (0x001380402001080406000784c02000484402000780406000480402005c84804004a93808005c8180400459500c00538d804004595004004a9200c001d9e00c004a92004001d9e00400578600800459380800538a804005783008003c96804002a9b00400538780c000f9e008005387804004a8f00400538480c00029e004005384804004a8d80800538180400149c804004a8c00c003895008004a8c00400458f00400029c808004a8a808002a9800400458d808004a87810004a89004001d99808004a8780800458c004002a96808004a86004004a84808003393804004a83004004587810004589004003c8a81c002a95004001898008001d96810004586004004584808001d9680800458300400339080400029800c003c8a80c000298004003c8a804001496804002a92004000b9680c003c8780c000b96804003c87804002a90808001d93808003889008003c84804002a8f00c003c81804002a8f00400338a804001d92004002a8c014003883008001892008000b93804003387804001490814002a8c004000f92008003384804002a8a808003381804001490804002a87810002a89004002f83008000b90804000290808001d8c00c002a86004001d8c00400028f00c002a8300400028f004000b8d80c001d8900c000b8d804001d89004000f8c008001d8780800148a804002203004011d86004001d84808000b8a804001d8300400148780400028900c001883008000289004001484804000287808001481804000f83008000b84804000284808000b81804000283004000201800010f03408010f03400010f01400010903400010901400010301400011289c0800088b40400008b40400118900200008a802001b82404000989002001286006001186002000887802000087802001183002000885404000884802000983002000881802000081802002b8980800228d008002b88808003180804001c8e004002e8080c002b8500c002e80804002b85004002b8400400138e00400138d00c000d8e00800138d00400258500800048e004000a8d008002285008001989804002400804011988804001389808001688804001c85004001c84004001c80808000489808000189804001980804001385004001680804001380808000d84008000a84008000485004000484004000781c02020000000004b97402005492c02005f89c02003b9bc0a003b9bc06005f88402004498c02005491402005f8540a0020a0402000ca1c06005f83c02005f82402003b9a40600449740200279d4160017a040200548e40600209ec0a00209ec06004495c0a004b92c0200548cc020003a0406004b9140e00179ec0a00548b402004b91402004494406005489c06003b9740200548840a00279bc02003b92c2200039ec02005486c0200179d40600548540200548 <<< 24576) |||
      (0x00404010304404010900404010480400022f83002002a8780200029080200148e408000f8f002002a84802002189c04002a81802001d8a802002188404002683c0400268240400028d802000f8c002001d87802001889002002182404001d85404001d8480200068a806001d81802000689c04001486006001883002000688404000f86002000287802000286c04000f83002000285404000284802000682404000281802004685808002e9300c004683808002e9300400468100400378e80c002b9300800378e804001f9580400438100800408580c002e9100400408580400378c80400408380400318e80800109580c002e8c818001095804002e8e80800348a01000079580400199300c00348a008001993004002e8c80800169300400378580400318a00400378380400318800c00288c80c00318800400288c804001691004003185808002e88004003183808002e8381000318100400198e808000191004001f8c804002e8100400108e80c00288580c00108e80400288580400168c808002883804001c8a00800198a00c00108c80400198a004001c8800800168a004001f85804001988004001f83804001688004001985808001c8100800018a004001b01402011981004000488008001681004001381008001083804000785804000c03800010783804000901402010301402013e86c0200358cc06003e85402002d8fc0200368b402003e80c02003689c0a003689c06002d8e402003589c02003688406002d8cc0a003588402003686c02003586c06003685402001192c02003682406003680c02003582402002d89c02001291406001a8fc02002d88402002d86c0a000991402002d8540a001a8e402001a8b416002d83c02002d82402001a8cc0600128e40200128b416001a8b40a001a8b40600128cc0600118cc0200118b40e001a89c0200098cc0200118b402001a88402001a86c0a001289c02001a8540a001a85406001288402001a83c02001a82402001186c02001285406001185402001283c02001282402001180c02000983c06000982406000980c02000400c02011380802000d84002000a84002000184006000781c0400048080200370180201350480201131140c01350180201131140401230d80201250a81201131080201111080201250b40401230a80e01250a80201011080201230a80201250780e01110d80e012506c0c01250780201110d80201230780201250540401250480201010d80201250180201110b40401230180201110a80201010a80e01010b40401110780e01010a802011307802011107802011106c04011305404011304802011104802011301802011101802010105404010104802010383002020101802011c84402001088c02001c80402000789402000788c02001384c06001384402001084c02 <<< 32768) |||
      (0x4006699814004ba4004005d9e0080071938040054a1004000eab814006699804003ba283000569f80c000eab80c00569f804000eab804004ba28080003ab808007a830080071908040029a880c001ea881c0029a8804004da100800669680c005d9b00800669680400718d80c004ba100400718d804000caa0040005aa0080003aa004001ea880400569c804003ba40040044a101400718a80400549c808005d9801000669380400718780c0044a1004007187804004d9e0080042a1008003ba280800718480400549b0040071818040039a2804000ca7014006690804005499810005d95010000ca700c005499808000ca7004003ba1004001ea580400668d80c00449e00c00668d80400449e00400668a81400549800400429e008000ea580c005696804000ea580400668a8040032a100800399f804004b9981000668780c0005a40180066878040015a400800668480c003b9e004006684804005d8f008006681804001ea28040003a4004004b98004005493808005d8c010003b9c808004b96810005d8c00800549200c00399c804005492004005690804004d95008003b9b00c005d89008003b9b004004498004004b950040003a1014005d86008001e9f80c00568d804001e9f804004b938080003a100400548d808003b9801400399980400329b00800568a80400548c004004495004003b9800400548a808004295008005687804004d8f00800548900400159e00800568480400548600c005681804005486004003996804004492004005483004004490810003b95004004b8c00c002999804004b8c00400039c810000e9c804004b8a80800039c80800448f004004b87810004b8900400428f008004b87808003b92004000398024004b86004004b8480800448c004004b8300400428901800448a808000e9980c003990804000e99804004489004000399808004487808004289008003b8d808004486004004484808003b8c00c004483004003b8c004000398004004283008003b8a80800328f008003b8900c000e96804003b89004000396808003b87808001e93804002990804003b86004003987804000c95004003b83004000395004003984804000e9380c003981804000e9380400298d804001e9080400298a814000c90818003286008001e8d814000c9200400328300800298a804001e8d80c000390810001e8d80400158f008000390808002987804000c8f00c00298480c000c8f004002984804001e8a804002981804000e8d80400038c01400038d808000c8c00c001e87804000c8c00400058c00800038c004001e84804001586010001e81804000c87810000c89004000589008000e87804001583008000387808000c86004000e84804000386004000e81804000583008000383004000380c02020f04404010f02806010f <<< 40960) |||
      (0x88841600188b402000f8cc0200148b406001889c06001886c12000f8b402001489c02000f89c0a000f89c06001886c02000b89c02001885402001883c06000b88402001880c02001483c02001482402000f83c06000f82406000f80c02000b82402000283004020281800021381002001081006000185802000483408000183802000481002001f0540001050b40801050b400011f00c00011706c00011706002011705400010509002011703002011700c00010d06002010d05400010506002010505400010d00c00010503002010500c00012e8740a001690402003182c06003181c0200168f40600258ac02002e82c06002e81c0200228ac02000d8f402000a8f40200018f40600258740200198bc0200198ac0a002287402002286406002582c02000d8bc0a000d8bc06002282c0200198740a000d8ac02000a8ac02001986402001981c0e001686402001982c06001981c02000d87402001681c02000a86406001202c02010186402000d82c02000a82c02000182c06000181c02008a9e008009398004009c8f004009c8d810000cb90040005b9008009e8a804009595008009396808009c8c00c009e8780c009c8c004009e878040044b3004009c8a8080039b4804009e84804009c87810009e81804008a9b008009c87808009c8600c000eb7804009c8600400819f80400839e00c009c8300400839e00400958f0100093920040071a580c00958f0080071a5804008c968100093908080029b480c008c968080029b480400938f00c0066a880400938f004000cb60040032b30080054ad004008c95004003bb180800839b004009589008001eb480400938c004008c93808008a950080095860080056ab804008399808009583008009389004008c92004000eb480400938600c0003b48080093860040081998040083980040093830040066a5804008c8f00c008396810008c8f0040029b180c0083968080029b18040054aa004005da7010000cb300c008a8f008000cb3004008c8c0040083950040056a880c008c8a8080056a8804001eb1804008c87810008c890040054a8808008c87808004daa008008a89010008c86004008c84808008392004008c83004003bad004007a980080056a581c008a860080054a700c00719c8040054a700400838f00c005da400800838f0040029ae804008190804004ba88080044aa0040056a58040054a5810000cb00040005b000800838c00400818d80c004ba701400818d804004da4028007199804004ba700c008389004004ba700400838780800838600c00818a8040083860040054a400400669c8140083830040044a701400818780400669c80c00818480c00669c8040081848040044a70040081818040054a28080042a70080039a880c000cad00c0039a8804000cad0040005ad0080003ad00 <<< 49152) |||
      (0x906400010306400010f01c00010304006010901c00010301c00011592002000c92c04003088404003286002001e8f00600208e40400328300200178fc04003083c04003082404000c9080200158f00200039080200278840400298600600208a806002983c0800058f002002784806002783c0400158c00200208780600038d802000e8c006001789c0400208480600058c002001589002000c8a802000e8900a00038a802000e88408001586002000589002000c87802001583002000387802000c85404000c84802000385404000c8180200058300200038180200228b81400288b00400318200800258b80400228b80c00109000400228b80400288700c000d8f804002887004001f8b00400258680c00288200c00258680400288200400258280c002286804002582804001f87004000a8b80c002282804000a8b804001f82808001f8200400168700800108681000108700c001982008001087004001682008000d86804000a86804001082808001082004000d82804000a82804000782004000480402020f8e40a00188cc0200148cc0a000b8e402001 <<< 57344))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 6 (
      (0xa0e030c09ba1520092824aa08f00e1a08e4030c08c4081408aa06920792463a0786030c0744109c06fa129e0532724a0526030c04d015a00486129e0346503e033a030c03180894028624aa023015a00224030c01e2109c01c806920000724a <<< 0)) (
      (0x54274c95223448501f3c74e1b3464c170a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030c142030404011203c70d182c509101c305080c101000c101007cf1d386cd19305cb15284c911203c70d182c509101c305080c1010054a13244480f1c3460b14244070c14203040401f3c74e1b3464c172c54a13244480f1c3460b14244070c1420304040030404011203c70d182c509101c305080c101003460b142440716284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101003c70d182c509101c305080c1010095223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040400f1c3460b14244070c142030404049911e345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325 <<< 0) |||
      (0x70c14203040403970ddb3568cd93160bd72d58ad529509d325488d121407cf1d0a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038606080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e182841c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f003c70d182c509101c305080c101000400f1c3460b14244070c142030404049911e345890e14180fdf3d78edd3970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101003c70d182c509101c305080c101000400f1c3460b14244070c14203040400116284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001821c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f2c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100f5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100b562b54a <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a942648890284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15080c1010064c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c10100244070c142030404019305cb15284c911203c70d182c509101c305080c10100244070c142030404011203c70d182c509101c305080c1010064c172c54a13244480f1c3460b14244070c142030404009101c30516284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808012203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509386cd19305cb15284c911203c70d182c509101c305080c101007cf1d386cd19305cb15284c911203c70d182c509101c305080c1010054a13244480f1c3460b14244070c14203040401f3c74e1b3464c172c54a13244480f1c3460b142440 <<< 16384)) (
      (0x804007e86004007e848080036a8808007e830040050a2804006c950180009ab81800639b0080024aa01000748f010006c950100024aa00800748f0080051a1004003fa580400599e0040036a70040047a281400748c010001baa00800519f8100048a2804003ea40140047a280400639800800748901000509f8040009aa00c003ea40040009aa00400748601000639501800599b00c00748600800599b0040024a7010007483008006c8f008003fa2804006395008006b8f0080036a400400599980800489f8040000a880400479f80400509c80400519b014006b89018006b8c008006c8901000599800400639200800519b004002ca4008006c860100009a700400489c814006c8600800479c814003f9f804006c8300800509980c00489c80400509980400479c8040059950040008a580c0009a58080008a5804005198004001ba4008003e9e00400599201400369f8080048998140011a400c0051968080011a400400599200400509680400489980400509381c0047998040063860080051950040024a100800638300800598f00c0011a280800598f004003e9b0040009a28080008a280400509380400489680c00519200c00489680400519200400598c0040051908100011a100400598a80800519080800369b00400598781000598900400249e008003e9800400518f00400518d81000598600400598480800479380400598300400089f80400508d804002c9b00800518c00400369800c00119e00c00369800400119e00400489080400508a80400518900400249b008005187808003f93804003e9380800518600400518480800508480c00518300400508480400478d80400508180400478a814003f9080c00488a80c003f9080400488a80400369380800478a80400099b00400488780c002c95010004887804003f8d80c004787804003f8d804004884804000999808004881804000099804004781804003e8c004003e89014003f8a804003e8a80800368f004000998004002c92008003e89004003f87804003e87808001b9500800368c00c003f8480400368c004003f81804003e8300400368a80800119500400368900c003687810003689004000893814003687808001b9200800238f01000368600400368480800089380400368300400118f01c00119200400099200c00248c010000992004001b8f00800248c00800238c00800089080c002c8600800089080400009080400118f00400248900800238900800098f00400118d80800008a81c00248600800238600800088d80400118c004002383008001b8601000098c004000989014001b8600800098a80800118900400008a80400118780800098900400088780c00118600400088780400008780400118300400098480800088480400098300400088180400008180400 <<< 0) |||
      (0x02f86004002f8480800188f004002f83004002a8780400029080400188d808000f8f004002a8480400068f008002a81804001d8a80400218601000268300800188a80800028d804000f8c004001d87804001889004000f8a808001887808001d84804000f87810001d81804001884808000f8780800188300400028780c000f86004000287804000686008000f83004000f80c02020284804000702402030281804000f0140c010f0380201030580201090380201030380201030140401118a802001289c04001b8600200098a802001288404001b83002001187802001186c04000088408000987802001184802001282404001181802000984802000883006000981802000401802013491804004388804002296004003a8e004001f96008000d97014003a8d00400378e008002b9280400438080400378d008000d97004002b91804003a88810003a89808003d8500c000d96004003d85004003d84004003d80808003a8500c002291808003a85004003a84004003489804001c9180c003488804001c91804000d9281000139280400288d00800258e004000a92808001391804003480804000d91808002b8980400228d004002b88804001f8d008002b80814002588810002589808002885010002588808002289808002b80804002884008000d8e004000a8e004002585004002584004000a8d004002285004002284004002280808001f84008001389804000d88810001388804000a89808001c80804000489804001084010000488804001085008001084008001380804000d84004000a84004000a80808000901c0201048080400298cc0600328540e003286c02001591402003285402003283c06003282406003280c02002989c02000591402001e8cc0a002988402000e8fc02002986c0600058fc06002985406001e89c0e002983c02002982402001e89c02000e8cc0a000e8cc06001e88402001e86c0a00058cc02001589c06001e8540600158840a001e83c02001e82402000589c0a001586c02000e88402001585402001583c06001582406001580c02000586c02000e83c02000e82402000583c06000582406000580c02000786802001082802000784c04000484404000782802000182002002f03c04012f0240401190d80a010b0fc0401070fc04012b03c04012b02404011d0a80a010b0e40401070e404011d09c0401190a80601070a816011d08404011d07806010709c14011908404011907806011d04806011d03c04011d02404010709c04011903c04011902404010708404010707806011482400020b0480a010b04806010b03c04010b02404010702404010281802021c83402001c81402001087c02001385c06000487c0a001085c02001383402001381402000785c0200078340a0007834060004834020004814020047a5 <<< 8192) |||
      (0x0c0200088b40a001b86c0200008b406001b85402001b83c06000889c02001b80c02001704800010888402000088402000886c06000086c06000885406000085406000883c02000882402000082402001084002000186404000785002000d80802000a80802000181c0400370240001250e400013503c00013502400012509c1801011200a01011200601250c00601230c00a01230c00601130fc0001110fc0001130f006012509c00012509006012309c0001250840001010f00601230840001250600601010e400012306006012503c00012502400012303c0001230240001010c006011309c00011109c00011109006011308400011108400010109c00011306006011106006010108400011303c00011302400011102400010e82400020103c08010103c00010102400013184c02000191c06003180406002e8440a002e84c02002e8040a002e8040600258940600198d40200228940a00168d402002288c0600258440e000d8dc02000a8dc02002584402002284c0a002580402002284402001988c02002280402001688c02001984c0e000d8940a000d89406001984c02000a88c06001684c02000188c02001680406000d84c0a000d84c06000d84402000a84402000d80402000a804020003020000169860080002a580c00459c8040002a580400658a80400608f00400608d810002fa100400658780c00608d8080065878040006a4010000fa400400389e00c00658480400389e00400658180400579200400419b00800608900c004599804006089004005790808006087808002a9f8040002a280c0060860040002a280400578f0040060830040018a100400578c01400578d808000fa100c00389b004000fa100400459680400578c00400269e008003899810004a93804002f9b01400389980800219e008005789004000f9f808005787808002f9b004004e8f00800578600400459380400389800400578300400069b028000f9e00c002f99808000f9e004001d9c80400389680800219b01000189c808004e89010004a8d804004192008002f98004000f9c80800389500400029c80c004a8a80c00029c804004a8a804002f9680800458d804001d9980c00418f008001d99804004a8780400069b008002a96804003892004004a84804003890810004a8180400418c008003890808002f9380800458780400189800400458480c002695008004584804001d9680400458180400388c01400388d808004186008000f96810002f9080800418300800388c00400189500c002f8f00c001895004002f8f004002a90804001d93804003889004000f95004003887808000695008002f8c00c003886004002f8c00400268f008003883004001892004002a8a814001d9080400218f008002f89004000f92004002f87808002a8a8040002908140 <<< 16384) |||
      (0x00138a004001c85808000d8a008001c83808001985804001c81004001983804001385808001683804000488004001383402021381004000485808000185804000a81008000183804000481004007492c02006c9740e006b9741200639bc0a006c974020047a4c0a007491402006b974020050a1c0e003fa64020000ac4020050a1c0200639a40a00639a406001baac0200748e40a00748e406006c9440a006c94406006398c0e0024a940200748cc02006398c020008aac06002ca7c0600748b402006c91412007489c0a006b92c02007486c12006397402006c9140200509ec06003fa3406007486c02006c8fc0a007485402007483c06007482406007480c02006c8e40a0047a040200509d406006b8e40a006b8e406003fa1c02006c8cc020023a640600489ec0a006b8cc02006c8b402006392c0200509bc02006b8b402001ba6406006c8840a003fa0402006391402006b8840a006c86c020023a4c02006c85402006b86c02006c82406006c80c020000a6402006b82406006b80c02005098c0a00489bc0200509741600479bc0200638cc02002ca1c06001ba3412003f9d40a00638b40200509740600489a402001ba340200479a40200638840a0063884060023a1c06002ca0406006386c02003f9bc02006385402006383c06006382406006380c02005092c160050944020024a0406004897406003f9a402004797406005092c0a005092c06004895c0e0008a1c020000a1c02004895c02003f98c06004795c02002c9d40200489440e00508fc0e00479440e00489440200508fc02004794402001b9ec02002c9bc0a00249d40200508e402004792c0a004792c0600508cc0a003f95c0200489140a004891406001b9d40200508b40600239bc06005088412003f94402005089c0200478cc1a00478fc02005088402001b9bc0600488e40200239a40600478e40200488cc0a005083c0200508240200478cc0600488b40a002c97402002498c02002398c02004789c0e004889c02002397412004789c02004888402004886c0a00478840200239740200009a40200478540a004883c02004882402004783c02004782402001b97402000898c06000098c06000097416003f89c0200249440a002494406003f88402003f86c0a003f86c06002c91402003f85406000895c12003f83c02003f82402002c8fc0600249140e000895c02000095c02002491402002391402001b92c02002c8cc0e00248fc0a000894402002c8cc02002c8b40e001b9140200248e40a002c8b40200238e406000092c06002c89c06002c86c1200248cc0200238cc02000891406001b8e406002c86c0200238b402002c85402002c83c06001b8cc02002c80c02002488406002388406001b8b402002486c02002386c02002485402002385402002482406002480c0200238 <<< 24576) |||
      (0x04802010d0a802011f0180201050a802010d0780e011705404011704802010d07802011701802010507802010d05404010d04802010505404010d01802010882400020501802011c82c06001c81c02001381c12001386402001086406001382c0a000787402001381c02001082c02000785000020d80800020782c02000481c02003b9c804004d95014005d8c004005f89008004b96804000ca280400309e008004d95004005f86008005d89004005490804005f830080015a1004004d93808005d86004005d84808004b9380c005d83004004b9380400159f81000548d80400429680800159f80800329b00400209e008004d9080800548a80c000c9f80400548a804004295004004b90804004d8f00400449380400159e004005487804004d8d80800279b00800059e00c00548480400059e004005481804004d89014004292004004d8a808004490804004d8900c004b8a80c004d89004004b8a80400039c80400179b00800428f00c004d8600400428f004004b87804004d83004004b8480c00428d808004b84804000c99814004b8180400329380800448a804000c9980c001798010000c99804000599808000399804004487804004289004003b8d804004287808004484804003290808004481804000598004001596808004283004003b8a80400328f00400328d810000c96804001795008000396804003b87804002092010003b8480c00308c010003b8480400278f010003b8180400328a80800278f00800328900c00328781000328900400059380800159200400328600c00208f00800328600400328480800308600800328300400158d81800308300800178f008000c9080400158f00400039080400278601000158c01400158d80800278600800058f00400208900800278300800158c00400058d80800038d80400208600800058c00c00178900800058c004001589004000c8a80400158780800038a80400058900c001586004000589004000c87804001583004000387804001302402010c84804000584808000c81804000583004000381804000f04c00010904c08010904c00010304c00010902002010302002010b90806002f8180200218b40800268900200188d802002a83c0800188cc0400068f002002686002000f8d80200188b40400268300200188a80200218600200148a806000f8b404002183002000f8a802001887802001886c04000b89c04001885404001884802000f87802001881802001483c04001482404000f84802000686002000f81802000b8240400068300200020240001168e814003183804000a91008002e8580400198e804002e8380400168e804001c8c808002b83808002588008002b8100400018e80c00168c80400018e804001c8a00400048c81000258100800018c80c001c8800400018c804 <<< 32768) |||
      (0x906404010306404010f01c04010d80802020901c04010301c04013287802003286c0400208f002003285404003284802003086002003281802002989c0400308300200178f00200298840400278900200208b40800038fc08000c8f00600158d80200278600200298240400208900200278300200208600e00058d802001e8780600208600200038c00a001789002002083002001e83c04001e82404001587802001786002000e88404001585404001783002000c8600a001581802000586c04000e83c04000e8240400058480200038300600058180200408b804002b94008001098804004682004004086814000798804001f94814002e8f81800438200800378b81400408680400318f808001f9480400378b80c00408280400378b804001c94008002b9000800169480800199400400348b00800169400400109480400288f804002e8b81000378680400019400c002e8b808000194004003782804001f8f80c00318700c001f8f80400318700400318281000288b80400198f808002e87004003182004002886814002b87008002e82808002e82004000490008001f8b80400288680400168b014001c8b00800198b80800288280400198b00400078b81400168b00400138b008001f86804001c87008001f8280c00078b804001f8280400018b004001687004001387008001982808001982004001086804001682004001382008000786804001082804000904c02010c0280001078280400018200400028fc02002a83c02002a8240200218840a002685402001d89c02002682406002680c02001d88402002185402002183c06002182406002180c0200068b402001d83c02001d82402000689c06000289c0200068840a000688406000288402000286c0a000686c0200028540a000685402000683c06000283c02000680c02001381404000785c04000485802000d81002000a81002000481404001f <<< 40960))
      (by decide +kernel) idx (by omega) (by omega)
  · exact apply_window 24 7 (
      (0xd02030c0cae15200c64129e0c2c0e1a0c20030c0c0008140bb6129e08d6b85e08ca030c088a101c07f824aa07801e260774030c072015200706069206143cb60608030c05e80814059e129e0486463a047a030c043a101c03f0129e0000fc6e <<< 0)) (
      (0x460b14244070c142030404009101c3050a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c16284880e18284060808026488901e3868c16284880e1828406080801e3868c1628488101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c5090c142030404003040400d182c509101c305080c101004480f1c3460b14244070c14203040403970ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c101004480f1c3460b14244070c14203040400d182c509101c305080c101000c101003460b142440716284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080801a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e1a3058a12203860a1018202003860a101820200d9a3260b962a50992224078e0404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c1010014203003c70d182c509101c305080c10101b766bd5a7467cd97263c58705fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c14203040400f1c3460b14244070c142030404001 <<< 0) |||
      (0xb14244070c142030404011203c70d182c509101c305080c101003460b14244070a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a122038606080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e1828406080803668c982e58a9426488901e3868c16284880e1828406080800e182840404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c10100142030404029509d325488d121407cf1d386cd19305cb15284c911203c70d182c509101c305080c1010014203244480f1c3460b14244070c14203040400f1c3460b14244070c142030404013244480f1c3460b14244070c14203040400f1c3460b14244070c142030404001003c70d182c509101c305080c101004c911203c70d182c509101c305080c101003c70d182c509101c305080c1010095223448501f3c74e1b3464c172c54a1316284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e1828406080800200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a1018202001820200f9e3a70d9a3260b962a50992224078e1a3058a12203860a101820200182040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203040400b14244070c142030404011203c70d182c509101c305080c101002c509101c305080c1010014203080c10100d5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b14244070c142030404019305cb15284c911203c70d182c509101c305080c10100d5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3 <<< 8192) |||
      (0xa10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203860a10182020058a12203861e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901e3868c16284880e18284060808006080803e78e9c3668c982e58a9426488901c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404011203c70d182c509101c305080c1010074e1b3464c172c54a13244480f182c509101c305080c101004480f1c3460b14244070c142030404011203c70d182c509101c305080c101004480f1c3460b14244070c142030404009101c305080c101004480f1c3460b14244070c142030404011203c70d182c509101c305080c101004480f1c3460b14244070c142030404019305cb15284c911203c70d16284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808016284880e18284060808012203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a12203860a10182020078e1a3058a12203860a101820200992224078e1a3058a1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f1c3460b14244070c142030404005080c10100142030404005080c1010074e1b3464c172c54a13244480f0c142030404011203c70d182c509101c305080c1010176e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e5c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460 <<< 16384)) (
      (0x004007e8480c002daa008007e848040036a8804007e8180400599f804007d8300800749080800639b00400758f00800629b00800748f00c0024aa00400748f004006c950040009ab804003ea5804006b9500400758c008006398014001baa004006c9201400748c004006b9380800519f8040063980040023a8808006c92004002da7008007489004006b92004007487808006c90808007583008007486004007484808006c8f00c007483004006c8f0040024a7004006395004006b8f004006c8d80800599980400519c804006b8d808006393808006c8c004005a980080023a5810006b8c0040024a58080023a5808006392004006c89004002ca4004006c87808006b89004006390808006c86004006c8480800638c01c006c83004006b8480800638f004006b830040011a58040009a580c00638d8080009a5804001ba400c00638c00c001ba400400638c0040012a401000369f80400638a8080012a40080051968040063878100063890040024a1014003e9c804001ba28080062860100063860040063848080024a100400638300400598d8140011a28040009a280c0051938040009a2804002d9e01000598d804005a8c008002d9e00800239f808002c9e004003e9980400598a80c00519080c00598a80400519080400359b00800249e00c00598780c00249e00400598780400119f80c005a8300800119f80400598480400518d804005981804003e9680400249c808002c9b00400359801000518a80c00129e00800518a804002c99810003e93814001b9c808002c9980800249b004005187804003696804003e9380400369381c005184804002d98008005181804002c98004002399808003595008002498014002c9681000129b00800369380c003e90804003693804002498004002398004003e8d814003592010002d95008002396810002c95004002496808003e8d804000999804001298010003690804002c93808001298008003e8a80c002495004003e8a80400358f008002493810002c92004003e8780c00368d804003e87804001b95004002c90808000996804003e8480400368a80c003e8180400368a804002c8f004002c8d810001a8f020003589008002c8d808003687804001b92004002d8c00800358600800368480400238f004003681804002c8a80800248d808002d89008001b8f00c002c89004001b8f00400248c00400238c004002389014002c86004002d8300800248900c002c8300400248900400238900400248780800118d804001b8a808002486004002386004002384808002483004002383004001b8780800118a80400098a80c001b8600400098a80400118780c001b8300400118780400128600800118480c00098780400118480400098480c00118180400098480400040480401098180400040180401 <<< 0) |||
      (0x0b38780800b48300400a19c80400b38600400b384808006bb300400b383004007dad0100012bf00800ab8f01c00ab9200400aa9201000ab90810005ab601000aa9200800ab90808005ab600800999f804006cb180800ab8f00c00a19980400ab8f004007eab80400a29800800ab8c01400ab8d8080063b300c002cbc0040063b3004006cb001400ab8c0040036ba80c006bb00140036ba80400aa8c008006cb000400a19680400ab89004006bb000400ab8780800ab8600c0074ad00400ab8600400ab84808001bbc00400ab8300400aa860080086a580400a19380c00aa8300800a19380400a2920080074ab810006bae8080051b480c0099998040051b4804006bad01c003eb78040063b000c00a19080c0063b000400a1908040062b0008002db9008009996814006cad004006bad00c0074aa00c006bad0040074aa00400999680400a18d8040009ba804007ea580c0024b9004007ea5804006cab81000a28900800999381400a18a804001bb900c0035b6018001bb9004005ab000800999380400a1878040035b60100012b9008006caa01400a184804007da400800a18180400869f804003eb4804006caa004006baa00c009990804006baa0040009b781c007ea2804002db60080011b78140059ae804007e9983c00998d80c0063ab80800998d8040011b78040074a58080024b600c0009b78040024b600400869c804007da100800998a804007e9f814002cb48100075a400800998780c001bb6004009987804007e9f8040062aa0080011b4824009984804003eb180c009981804003eb18040024b48080023b4808008699804007d9e0100059ab804006ca5808007d9e008002db3008006ba5808002cb30040036b180c007e9c80c0036b1804007e9c8040074a100c0011b48040074a10040063a700c0086968040063a7004001bb3014006ba4004007d9b0100051ab804001bb300c007d9b008001bb30040023b18180063a5810006ca280800869380c007e9980400869380400759e0080024b18080023b1808002cb001400749e004008690814006ca100c002db0008006ca1004002cb000400749c810008690804007e9680c00749c808007e96804006c9f8100011b18040023b000c0051a88040023b0004001bb001400868d8040063a280800749b004007d950080059a5804001bb00040035ad008007e9380400868a804006b9e00c007499808006b9e0040024ae8080063a1004008687804007598008007d92008006c9c808008684804007e908040086818040051a580c0059a28140051a5804007d8f010006c9b00c007496808006c9b0040059a2804007e8d804006b9b004007e8a81400749500c002cab808007495004003ea8804001bad004007e8a804006b998080024ab8100074938080012ad0080024ab808007e87804006c98 <<< 8192) |||
      (0x540a00179d402004b8e402005483c02005482402004491406004b8cc0600039d40a00039d406003b94402004b8b40600448fc0200209a40600448e40e004b89c02003b92c0600448e402004b8840200039bc02004b86c0600448cc06002098c02002797402004b83c02004b82402000c9a40200209740e003b8fc02004489c02002097402003b8b41a004488402003b8e402004486c0600448540a004485406001797402004483c02004482402003b8b40a003b8b406000c9740600308fc0a002792c02003b89c02002092c1200279140e003b8840200308e406002791402002092c02000395c0200308b412003b83c02003b8240200039440e00209140200308b40200039440200278e406003089c0600208fc06000c92c0600179140200278cc0200208e40a003086c0200178fc0a003085402003083c06003082406003080c0200178e40a00178e406000c8fc0200208b40200038fc02002786c0200178cc02002785402002783c0600038e402002780c02000c8cc06002086c02001789c06002085402002083c06002082406002080c0200178540e001786c02001786000021785402000c88402001782406001780c02000c8540a000c8540600038540a000c83c02000c82402000383c02000382402001382002000186802000a84404000d80404000a80404000482002002f03002012f00c00011d0cc00012b05400011d0c00201190cc00012b00c0001190c00201190b40801190b40001070c012011d09002010b0cc0001070cc00011909002011d06c00010b0b400011d05400011906c00011d03002011d00c00010b09002011903002011900c00010b06c08010b06c00010706c00010b05400010705400010b03002010b00c00010700c00012e87c02003183406003181406002e85c02000a90c02002e83406002e8140600228a40a00228a406002587c0a000d8ec0200198c40200018ec0600168c40200258140e002285c0a00258340200258140200168a402002283402002281402001987c02000d8a406001687c02001985c0200018a402001685c02001981406001683406001681406000187c02000a85c06001201402010d83402000d81402000a814020006014020136c080400bc8900400b49500400bd8300800ab9c8080063b900400bc8600400b39500400b49380800bc830040086ae80c0012c20100086ae80400b39380800ab9b00400b492004006cb6004006bb600c00aa9b008006bb600400b39200400a29e02000ab998080063b780800b48f00c00b39080800b48f004003ebd80c007db0008003ebd80400b48d80800b38f00400b38d810006cb480800b38c01400b48c00400a29e0080011c080400b48a808007eae80c00b38c004007eae80400b48900400b38a8080099a28040023bf00400ab9500400b48600400b4848080 <<< 16384) |||
      (0x000789406000489402000488c02001384c02001084c06001084402000784c0a00108040200078440200090280001078040200269e004004e9081000578a80400219e00c00389980400219e00400578780c000f9f80400578780400269c808004e8f004005389010005784804004e8c014005781804002f9980c005386010002f99804004193808004e8c004003896804000f9c81400189c80400419200c00219b004004192004004e89004000f9c804004e8780800069c808004190808004e86004004e84808002f96804004e8300400219801400418f004000b9b00800189980c00069b004001899804002198004001498018002696808003c8f00800418c004003890804002f9380400418a80800269500c001498008002695004004189004003c8c00800418780800418600c00388d804004186004004184808002f90804004183004000f9680400219380800069680800388a804003c8600800269081000338c008003c83008002f8d80400388780400069500400388480c00268f00c00388480400268f004003881804002f8a80400149200800338600800218f004002f8780c001890804002f8780400268c004002f8480c00148f010002f8480400188a81c002f8180400188d80c00268900400188d80400268780800268600c00068f004002686004000f8d80400218780800268300400188a804002186004002184808000f8a80c002183004000f8a80400188780400068a80800188480c000b89008001884804000f87804001881804001483008000b86008000f84804000686004000f81804000b02406010683004000700c02010905c08010905c00010305c00010d81400020901006010481404021b86c0400118900a001a86002001b84802000889c04001b8180200098840800128600200008840400008780600128300200088480a000884806000883c04000882404000082404000d91804001f8e004001f8d00c002e85008001f8d00400288880800288401400258980400198d00800258880400228980400288500400288400400288080800108d00400258080c00198501800258080400228080c001f8400c002280804001f84004001f80808000a8980c000d89804000a89804000d88804000a8880400108500c00108400c001085004001084004001080808000785004000d80804000a80804000600804014b97406005492c0600309ec02005f86c12005f8840a003b9bc02004498c06005491406005f86c020020a0406005f85402000ca1c0200309d402005f80c02003b9a402004b944020017a040600209ec0e00548e402004495c0e00209ec02004b92c06004495c0200279d4020003a040200548b40a00548b40600179ec02005488412004494402005489c0200279bc0a00279bc0600548840200039ec06005486c0600548 <<< 24576) |||
      (0x81804000806008010e83008000a04804010584804000803000010581804000906802010306802010f02802010304c04010902802010302802012a8780600148f00200218b404000f8f00600218a802002687802002a82404001d8a806002685404002684802002187802002681802001d88404002185404002184802001888408002181802001489002001d83c0400068a802001486c08000b89002001486002000f8600a000288404001483002000b86002000f83006000685404000b83002000283c04000681802001c97804003a8e808003d8c80800408a008002295808000d97810004385804004088008004383804003d8a004001c9580400348e804003a8a00c003d88004003a8a00400348c80c00229300400348c804003a88004000a95808003d81004002591004003788008002b8e804002291004003a81004001f91008002b8c80c001093008002b8c804000d9300400348580400228e80800348380400288801800258c808001091008000a9100c001c8e804000a9100400258a00c002b8580c00258a004002b85804001c8c804002b83804002588004001f8a00800138c80c00228800400138c80400258380800228580800258100400228380800048c80400228100400108a008001c85804000d8a004001c8380400108800800138580c000d88004001385804001205800011383804000a85808001081008000485804000d81004000a81004000601004013e86c06003e8540a00358cc02001195c02003e83c02003e8240200358b402002d8e40a003689c02003589c06001194402003688402003588406002d8cc0200368540a003586c02001292c02003683c02003682402003582406003580c02001a8fc0a001291402002d8840600099140a000991406002d86c02001a8e406002d85402002d83c06002d82406002d80c02001a8cc0200118e40200128cc0e001a88416001a8b40200128cc02001a89c0a001a89c0600098cc0600128b402001a88406001289c0a001289c06001a86c0200128840a001a85402001188402001a82406001a80c02000988402001285402001283c06001183c02001280c02000e02406010983c02000982402000402402011381c04001082c0400108080200018500200018400200078080200250e404013503c0401350240401230d80a01230d80601131080a01131080601111080601110fc0c01130fc0401110fc04010110806012509c0401250840c012309c0401250840401250780601230840401230780601010e404012504806012503c04012502404012303c0401230240401110a806011309c04011109c0401010a80a011308404011108404010109c0401010840c01130480a010108404011303c0401130240401110240401010480a010104806010103c04010102404011088c06001c80406 <<< 32768) |||
      (0x8005d9f80c00689b004005d9f804007a8d80c006f96808007a8d80400669b00800788f0040056a1008006899808006f9500c00788d808006f95004007a8a80400788c00c0017ab80800788c0040015ab804006898004007a87804005d9c80c007a8480c005d9c804007a84804001eaa008007a81804005f9b004006f908100078860040078848080017aa0040078830040030a7004006895004005f9980800718c010006f8f004006f8d81000718c008006893808005d99804005f9800c0032a5804005f980040030a5808006f8c004006892004007186010006f8a8080005a880c0020a70040005a8804006f89004007183008006f878080027a5808005d96804006f86004005f9500400668f010006f8300400688d80800429f8040039a1010005f9380800569800800688c0040068890140027a400400688a808005d93804005f920040068878100068890040030a10140020a4004005f908080005a58040068860040068848080030a1004006883004005f8f00400668600800399e0100029a101000668300800399e00800329f804005f8c00c00309f808005f8c004005d8d804005692008004d968040015a2804005f8900c005f87810005f89004001ea1008005d8a80400309e004004d93814005f86004005f848080017a1004005f8300400309c810004d9380400299e008005d8480400159f814005d8180400568c00800429680c00179f80800429680400159f804004d9080c00209e004004d9080400279c80800568601000059f80400329980c005686008003299804000e9e01000568300800279b00c004d8d80400279b00400179c81000179b01c000e9b02000179c808004d8a80c003098004004d8a80400279980800429080c00059c80c00429080400059c804004d8780400179b004002099808002796818004d84804000e9b008004d8180400399200800428d80400179980800329380c00209800400329380400299501000309380800059980c00428a80400059980400179800400279500400428780c00309200400428780400309081000329080400279380800428480400159680400428180400299200800308f00c00179500c00308f00400179500400328d80400308c01400308d80800279080800208f01c00209200400298f00800308c00400328a80400278f00400308a80800059380c00179200400059380400328780400298c00800208f004001e8f00800328480400308600400328180400278a80800308300400178f004002986010002789004001e8c00800298600800208a80800158d80400278600400278480800208900400278300400208780800058d804000e8c008002086004002084808001789004002083004001e8300800178600c001587804001786004001784808000809000011783004000e860080015 <<< 40960) |||
      (0x382808001382004000186804000d82008000a8200800090040603048200400188cc0a00188cc06000f8e402000b8e40600148cc0200188b406000f8cc0600188841200148b402001889c02000f8b406001489c06001888402001886c0a000f89c02000b89c06001885406001486c02001883c02001882402001483c06000b86c02001480c02000f83c02000f82402000b82406000b80c02000701800010d85802000a85802001081002000a83802000a81404000781002001f03c08011f03c00011f02400010d09c00011706006010509c00010d08400011703c00011702400010d0600601050600a010506006010d03c00010d02400010503c00010502400011690406002e87402003182c0200258ac0a00168f40200228bc02002e82c0200228ac06000d8f406000a8f40600258740a00018f40200198bc0600258640200228740600198ac02002286402002581c02002282c0a000d8bc02002281c02000d8ac06001987402001986406001687402001686406001981c0a001982c02000d87406001682c02000d86402000a86402000186406000d82c06000d81c02000a81c02000182c020042b4804009596804009e8c008007aa5804005dae80c0068ab808005dae8040056b00080068aa01c009e890080020b7808008a9c804004db18040081a1008009e86008009593804005fad004009e830080068aa00c0015b78040068aa0040095908140078a40040005b780c006fa700c0005b7804006fa70040095908040030b4808008a99804005fab80800819e0100039b30080078a28080042b180400958d80c005dab80400958d804006fa58080027b4808000eb60080071a4010004dae80c00958a80c004dae80400958a8040030b30040068a70040032b181c007a9f80400819b0100095878040066a700800819b0080029b30080095848040068a5810009581804005fa8808008a938040032b18040005b4804006fa2808007a9c814005da88040039b000800789e0040071a1008006fa1014007a9c804008198008008a908040068a40040027b1808006fa100400789c808006f9f8180066a4008005da581c0030b00040020b1808008a8d8040081950100068a2808006f9f80800789b0040032ae814007a9980400719e008008a8a804005da58040056a70100032ae8040078998080056a7008008a878040042ab804005fa4004008192008008a848040066a1008008a81804007898004007a968040017b000400689f80800818f01000719b008005fa280800818f0080030ad004007a938140020ae80800669e018006f9b004007a9380c00689e004007a9380400818c0080056a4008005fa10040027ad0040032ab8040078938080042a8804008189008004da580c0005ae804004da5804007a90804007892004006f9800400789081000818300 <<< 49152) |||
      (0x307400010f04002010f02c00010904002010902c00010302c0001278d80200179140400298c002003087802001e8f00200328300600308540400308480200278a80200308180200158f006000390806000c8fc04001e8c00200298600200208a80200178cc0400298300200278480200038e40400278180200208780200178a802000e8c002002085404002084802001589006002081802001e83002001786c04000e89002001785404001784802000c87806001781802000e86002000c8480a000c84806000e83002000c82404000383c0400038240400318280c00198f80400318280400168f80400138f808002b87004002e82804001c8b810000490004002b82808002b82004002587008001c8b00400198b80400228700800168b804002582008001c8681000138b004002282008001c87004000a8b00800018b804001986804001c82808001c82004001387004001982804000d87008001682804001 <<< 57344))
      (by decide +kernel) idx (by omega) (by omega)

end Pentagon

/-! ## The large multiplier estimate -/

namespace Pentagon

theorem squareMod288 (u v : ℕ) (h : u%144=v%144) :
    (u*u)%288=(v*v)%288 := by
  have t : ∃ a : ℕ, u=144*a+v%144 := ⟨u/144, by omega⟩
  obtain ⟨a,ha⟩ := t
  let b := v/144
  have hb : v=144*b+v%144 := by dsimp [b];omega
  have h1 : u*u=288*(72*a*a+a*(v%144))+(v%144)*(v%144) := by rw [ha];ring
  have h2 : v*v=288*(72*b*b+b*(v%144))+(v%144)*(v%144) := by
    conv => lhs; rw [hb]
    ring
  omega

theorem near_square {p g i : ℕ} (hp : 12*g*g≤p) (hi : i<g) :
    let L := p.sqrt-i
    i≤p.sqrt ∧ L*L≤p ∧ p<2*(L*L) := by
  let L := p.sqrt-i
  have h := Nat.sqrt_le p
  have ht := Nat.lt_succ_sqrt p
  have hl : p.sqrt.succ ≤ L+g := by dsimp [L]; omega
  have hk : p<(L+g)*(L+g) := lt_of_lt_of_le ht (Nat.mul_le_mul hl hl)
  have hb : 17*g<7*L := by
    by_contra! he
    have hh : 7*(L+g)≤24*g := by omega
    nlinarith only [hp,hk,Nat.mul_le_mul hh hh,sq_nonneg g]
  have hL : L≤p.sqrt := Nat.sub_le _ _
  refine ⟨by unfold L at hb;omega,le_trans (Nat.mul_le_mul hL hL) h,?_⟩
  change p<2*(L*L)
  have hq : 17*(L+g)≤24*L := by omega
  nlinarith only [hk,Nat.mul_le_mul hq hq,sq_nonneg L]

set_option maxHeartbeats 1000000 in
theorem choose_gap {p : ℕ} (hp : 90≤p) (ho : p%2=1) (ht : p%3≠0)
    {e : ℤ} (hs : e=1 ∨ e= -1) :
    (∃ a i j d : ℤ, (p:ℤ)=9*a^2+18*i^2+2*j^2+d^2 ∧
        0 < e*(d^2+2*j^2-9*a^2-18*i^2) ∧
        (a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0)) ∨
    (∃ L R : ℕ, L^2+R=p ∧ R<L^2 ∧
      (R%8=3 ∨ R%32=12 ∨ R%32=20 ∨ R%32=24) ∧
      ((L%3=0 ∧ (e= -1 ∨ R%3=2)) ∨ (e=1 ∧ R%9=0))) := by
  let idx := p%288/3 + if e=1 then 96 else 0
  have idx_lt : idx<192 := by unfold idx;split <;> omega
  have hr : 3*(idx%96)+1+idx%96%2=p%288 := by
    have eq : idx%96=p%288/3 := by unfold idx;split <;> omega
    rw [eq]
    have table : ∀ k : Fin 288, k.val%2=1 → k.val%3≠0 →
        3*(k.val/3)+1+(k.val/3)%2=k.val := by decide +kernel
    exact table ⟨p%288,by omega⟩ (by dsimp;omega) (by dsimp;omega)
  have he : (if idx<96 then (-1:ℤ) else 1)=e := by
    unfold idx
    split_ifs <;> omega
  have q := certified_windows idx idx_lt
  dsimp only at q
  rw [hr,he] at q
  obtain ⟨g,hg,hu,hv⟩ := q
  by_cases h : p<12*g*g
  · left
    have hh := hv (p/288) (by omega) (by omega)
    rw [show p%288+288*(p/288)=p by omega] at hh
    exact hh
  right
  obtain ⟨i,hi,h144,h1,h2⟩ := hu ⟨p.sqrt%144, by omega⟩
  dsimp only at h1 h2
  let L := p.sqrt-i
  let w := 144+p.sqrt%144-i
  let R := p-L*L
  let t := p%288+131040-w*w
  obtain ⟨hle,hl,hb⟩ := near_square (by omega : 12*g*g≤p) hi
  change L*L≤p at hl
  change p<2*(L*L) at hb
  have eq : L%144=w%144 := by dsimp [L,w];omega
  have hw : w*w≤131040 := by
    have he : w≤287 := by unfold w;omega
    have := Nat.mul_le_mul he he
    omega
  have ht : R%288=t%288 := by
    have := squareMod288 L w eq
    unfold R t
    omega
  refine ⟨L,R,by unfold R;rw [sq];omega,by unfold R;rw [sq];omega,?_,?_⟩
  · change t%8=3 ∨ t%32=12 ∨ t%32=20 ∨ t%32=24 at h1
    omega
  · change (w%3=0 ∧ (e= -1 ∨ p%288%3=2)) ∨ (e=1 ∧ t%9=0) at h2
    have h3 : L%3=0 → R%3=p%3 := by
      intro hh
      have hq : (L*L)%3=0 := by rw [Nat.mul_mod,hh]
      unfold R
      omega
    omega

end Pentagon

/-! ## Constructing the three other coordinates -/

namespace Pentagon

theorem admissible (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {R : ℕ} (hR : (R%8=3 ∨ R%32=12 ∨ R%32=20 ∨ R%32=24)) :
    ∃ b c d : ℤ, b^2+c^2+d^2=(R:ℤ) := by
  have hleg : ¬∃ u v : ℕ, R=4^u*(8*v+7) := by
    rintro ⟨u,v,hv⟩
    cases u with
    | zero => simp only [pow_zero,one_mul] at hv; omega
    | succ u =>
      rw [pow_succ',mul_assoc] at hv
      cases u with
      | zero => simp only [pow_zero,one_mul] at hv; omega
      | succ u =>
        rw [pow_succ',mul_assoc,← mul_assoc] at hv
        omega
  obtain ⟨b,c,d,h⟩ := leg R hleg
  exact ⟨b,c,d,by exact_mod_cast h⟩

theorem two_nonzero {R : ℕ} (hR : (R%8=3 ∨ R%32=12 ∨ R%32=20 ∨ R%32=24))
    {d i j : ℤ} (he : d^2+18*i^2+2*j^2=(R:ℤ)) :
    (d≠0 ∧ i≠0) ∨ (d≠0 ∧ j≠0) ∨ (i≠0 ∧ j≠0) := by
  have hh (a : ℤ) : (R:ℤ) ≠ a^2 ∧ (R:ℤ) ≠ 2*a^2 := by
    have table : ∀ k : Fin 32,
        let u := k.val*k.val%32
        (u%8≠3 ∧ u≠12 ∧ u≠20 ∧ u≠24) ∧
        ((2*u)%8≠3 ∧ (2*u)%32≠12 ∧ (2*u)%32≠20 ∧ (2*u)%32≠24) := by
      decide +kernel
    have h := table ⟨(a%32).toNat,by omega⟩
    dsimp only at h
    have hq : a^2%32 = ↑((a%32).toNat*(a%32).toNat%32 : ℕ) := by
      rw [sq,Int.mul_emod]
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
    omega
  by_cases hd : d=0
  · right;right
    constructor
    · exact fun hi => (hh j).2 (by rw [← he,hd,hi];ring)
    · exact fun hj => (hh (3*i)).2 (by rw [← he,hd,hj];ring)
  by_cases hi : i=0
  · exact Or.inr (Or.inl ⟨hd,fun hj => (hh d).1 (by rw [← he,hi,hj];ring)⟩)
  exact Or.inl ⟨hd,hi⟩

theorem convert_triple {b c d r : ℤ} (h : b^2+c^2+d^2=r)
    (hr : r%4=0 ∨ r%8=3) (hd : 3 ∣ d) (hp : 3 ∣ b+c ∨ 3 ∣ b-c) :
    ∃ a i j : ℤ, 9*a^2+18*i^2+2*j^2=r := by
  have ha := evenPair h hr
  obtain ⟨a,ea⟩ := hd
  rcases hp with hp|hp
  · obtain ⟨i,hi⟩ := (show 6 ∣ b+c by omega)
    obtain ⟨j,hj⟩ := (show 2 ∣ b-c by omega)
    refine ⟨a,i,j,?_⟩
    rw [show b=3*i+j by omega,show c=3*i-j by omega,ea] at h
    linarith
  · obtain ⟨i,hi⟩ := (show 6 ∣ b-c by omega)
    obtain ⟨j,hj⟩ := (show 2 ∣ b+c by omega)
    refine ⟨a,i,j,?_⟩
    rw [show b=3*i+j by omega,show c=j-3*i by omega,ea] at h
    linarith

set_option maxHeartbeats 800000 in
theorem positive_triple (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {R : ℕ} (hR : (R%8=3 ∨ R%32=12 ∨ R%32=20 ∨ R%32=24))
    (hs : R%3=2 ∨ R%9=0) :
    ∃ a i j : ℤ, 9*a^2+18*i^2+2*j^2=(R:ℤ) := by
  have hr : (R:ℤ)%4=0 ∨ (R:ℤ)%8=3 := by omega
  rcases hs with hs|hs
  · obtain ⟨b,c,d,h⟩ := admissible leg hR
    have ht : (3 ∣ d ∧ (3 ∣ b+c ∨ 3 ∣ b-c)) ∨ (3 ∣ c ∧ (3 ∣ b+d ∨ 3 ∣ b-d)) ∨
        (3 ∣ b ∧ (3 ∣ c+d ∨ 3 ∣ c-d)) := by
      rcases square3 b with hb|hb|hb <;> rcases square3 c with hc|hc|hc <;>
        rcases square3 d with hd|hd|hd <;> omega
    rcases ht with ⟨hd,hp⟩|⟨hd,hp⟩|⟨hd,hp⟩
    · exact convert_triple h hr hd hp
    · exact convert_triple (b:=b) (c:=d) (by linarith) hr hd hp
    · exact convert_triple (b:=c) (c:=d) (by linarith) hr hd hp
  · obtain ⟨b,c,d,h⟩ := admissible leg (R:=R/9) (by omega)
    have he : (3*b)^2+(3*c)^2+(3*d)^2=(R:ℤ) := by
      have hq : 9*(((R/9:ℕ):ℤ))=(R:ℤ) := by omega
      linarith
    exact convert_triple he hr (by omega) (by left;omega)

end Pentagon

namespace Pentagon

theorem both_centers (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hp : 90≤p) (ho : p%2=1) (ht : p%3≠0)
    {e : ℤ} (hs : e=1 ∨ e= -1) :
    ∃ a i j d : ℤ, (p:ℤ)=9*a^2+18*i^2+2*j^2+d^2 ∧
        0 < e*(d^2+2*j^2-9*a^2-18*i^2) ∧
        (a*i*d≠0 ∨ a*i*j≠0 ∨ a*d*j≠0 ∨ i*d*j≠0) := by
  rcases choose_gap hp ho ht hs with h|⟨L,R,he,hb,hr,hq⟩
  · exact h
  have hp' : (L:ℤ)^2+R=p := by exact_mod_cast he
  have hb' : (R:ℤ)<(L:ℤ)^2 := by exact_mod_cast hb
  have hL : (L:ℤ)≠0 := by intro h;rw [h] at hb';norm_num at hb';omega
  rcases hs with hs|hs
  · obtain ⟨a,i,j,h⟩ := positive_triple leg hr (by omega)
    have hh := two_nonzero hr (d:=3*a) (i:=i) (j:=j) (by linarith)
    refine ⟨a,i,j,L,by linarith,?_,?_⟩
    · rw [hs]; linarith [sq_nonneg j]
    · simp only [ne_eq,mul_eq_zero,not_or] at hh ⊢
      clear * - hh hL
      tauto
  · obtain ⟨a,ha⟩ := (show 3 ∣ (L:ℤ) by omega)
    have ha' : a≠0 := by omega
    obtain ⟨b,c,d,h⟩ := admissible leg hr
    obtain ⟨i,j,t,hk⟩ := takePair h (by omega)
    have hh := two_nonzero hr (d:=t) (i:=i) (j:=j) (by linarith)
    rw [ha] at hp' hb'
    refine ⟨a,i,j,t,by linarith,?_,?_⟩
    · rw [hs]; linarith [sq_nonneg i]
    · simp only [ne_eq,mul_eq_zero,not_or] at hh ⊢
      clear * - hh ha'
      tauto

theorem large_square (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hp : 90≤p) (ho : p%2=1) (ht : p%3≠0)
    {x y z N H K : ℤ} (hx : 0<x) (hN : N%3=1)
    (h0 : (p:ℤ)^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X → X%3=1 → X=H ∧ Z^2=K) : False := by
  have h : ((p:ℤ)*x)^2+3*((p:ℤ)*y)^2+24*((p:ℤ)*z)^2=N := by
    linear_combination h0
  have hh := square3 ((p:ℤ)*x)
  obtain ⟨e,hs,hr⟩ : ∃ e : ℤ, (e=1 ∨ e= -1) ∧ (e*p*x)%3=1 := by
    by_cases he : ((p:ℤ)*x)%3=1
    · exact ⟨1,Or.inl rfl,by rw [one_mul,he]⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_mul,one_mul,neg_mul];omega⟩
  obtain ⟨a,i,j,d,he,ha,hn⟩ := both_centers leg hp ho ht hs
  exact two_images he hs hr ha hx hn h0 h1

end Pentagon

/-! ## The small primes -/

namespace Pentagon

set_option maxHeartbeats 600000 in
theorem gram_test {p x y z N H V : ℤ}
    (h0 : p^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V)
    (a b c d e f g h i : ℤ)
    (good : a^2+3*d^2+24*g^2=36*p^2 ∧ b^2+3*e^2+24*h^2=108*p^2 ∧
      c^2+3*f^2+24*i^2=864*p^2 ∧ a*b+3*d*e+24*g*h=0 ∧
      a*c+3*d*f+24*g*i=0 ∧ b*c+3*e*f+24*h*i=0)
    (integral : (a*x+b*y+c*z)%18=6 ∧ 6 ∣ d*x+e*y+f*z ∧ 6 ∣ g*x+h*y+i*z) :
    0 < a*x+b*y+c*z+3*(d*x+e*y+f*z) →
      a*x+b*y+c*z=6*H ∧ a*x+b*y+c*z+3*(d*x+e*y+f*z)=6*V := by
  intro hpos
  rcases good with ⟨ha,hb,hc,hd,he,hf⟩
  obtain ⟨X,hX⟩ := (show 6 ∣ a*x+b*y+c*z by have := integral.1;omega)
  obtain ⟨Y,hY⟩ := integral.2.1
  obtain ⟨Z,hZ⟩ := integral.2.2
  have eq : (a*x+b*y+c*z)^2+3*(d*x+e*y+f*z)^2+24*(g*x+h*y+i*z)^2=36*N := by
    linear_combination x^2*ha + y^2*hb + z^2*hc + 2*x*y*hd + 2*x*z*he + 2*y*z*hf + 36*h0
  rw [hX,hY,hZ] at eq
  obtain ⟨eq1,eq2⟩ := h1 X Y Z (by linarith only [eq]) (by omega)
    (by have := integral.1;omega)
  omega

end Pentagon

namespace Pentagon

-- Each row is the numerator of an integral image after division by six.
-- The conditions come from equality of the first coordinate and x+3y.
-- All matrices and implications are checked directly.

set_option maxHeartbeats 3000000 in
theorem small_5 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 5^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · rcases (show (y+z)%3=0 ∨ (y+z)%3=1 ∨ (y+z)%3=2 by omega) with ht|ht|ht
    · have r0 := gram_test h0 h1 6 0 144 0 30 0 6 0 (-6) (by decide) (by omega)
      have r1 := gram_test h0 h1 6 0 (-144) 0 30 0 (-6) 0 (-6) (by decide) (by omega)
      have r2 := gram_test h0 h1 6 48 48 0 (-10) 80 6 (-2) (-2) (by decide) (by omega)
      clear h0 h1
      omega
    · have r0 := gram_test h0 h1 (-6) 48 48 16 2 32 2 4 (-26) (by decide) (by omega)
      have r1 := gram_test h0 h1 (-30) 0 0 0 30 0 0 0 30 (by decide) (by omega)
      have r2 := gram_test h0 h1 18 24 96 8 (-26) 16 4 2 (-22) (by decide) (by omega)
      exfalso
      clear h0 h1
      omega
    · have r0 := gram_test h0 h1 6 0 144 0 30 0 6 0 (-6) (by decide) (by omega)
      have r1 := gram_test h0 h1 (-30) 0 0 0 30 0 0 0 30 (by decide) (by omega)
      have r2 := gram_test h0 h1 6 0 (-144) 16 10 16 2 (-10) 2 (by decide) (by omega)
      have r3 := gram_test h0 h1 (-18) (-24) (-96) (-8) (-14) 64 (-4) 8 2 (by decide) (by omega)
      have r4 := gram_test h0 h1 6 0 144 0 (-30) 0 (-6) 0 6 (by decide) (by omega)
      exfalso
      clear h0 h1
      omega
  · rcases (show (y+z)%3=0 ∨ (y+z)%3=1 ∨ (y+z)%3=2 by omega) with ht|ht|ht
    · have r0 := gram_test h0 h1 30 0 0 0 30 0 0 0 30 (by decide) (by omega)
      have r1 := gram_test h0 h1 30 0 0 0 10 (-80) 0 (-10) (-10) (by decide) (by omega)
      have r2 := gram_test h0 h1 (-6) 48 48 0 (-10) 80 (-6) (-2) (-2) (by decide) (by omega)
      have r3 := gram_test h0 h1 (-6) 0 (-144) 0 30 0 6 0 (-6) (by decide) (by omega)
      clear h0 h1
      omega
    · have r0 := gram_test h0 h1 30 0 0 0 30 0 0 0 30 (by decide) (by omega)
      have r1 := gram_test h0 h1 (-6) 0 144 16 10 16 2 (-10) 2 (by decide) (by omega)
      have r2 := gram_test h0 h1 18 24 96 (-8) (-14) 64 (-4) 8 2 (by decide) (by omega)
      exfalso
      clear h0 h1
      omega
    · have r0 := gram_test h0 h1 30 0 0 0 30 0 0 0 30 (by decide) (by omega)
      have r1 := gram_test h0 h1 18 (-24) (-96) 8 (-14) 64 4 8 2 (by decide) (by omega)
      have r2 := gram_test h0 h1 (-6) 0 144 0 30 0 (-6) 0 (-6) (by decide) (by omega)
      have r3 := gram_test h0 h1 (-6) 0 (-144) 0 30 0 6 0 (-6) (by decide) (by omega)
      exfalso
      clear h0 h1
      omega

set_option maxHeartbeats 3000000 in
theorem small_7 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 7^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 42 0 0 0 42 0 0 0 42 (by decide) (by omega)
    have r1 := gram_test h0 h1 6 72 0 24 (-6) 0 0 0 (-42) (by decide) (by omega)
    have r2 := gram_test h0 h1 6 (-72) 0 24 6 0 0 0 42 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 (-6) 72 0 24 6 0 0 0 42 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-42) 0 0 0 42 0 0 0 42 (by decide) (by omega)
    have r2 := gram_test h0 h1 30 0 144 0 42 0 6 0 (-30) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_11 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 11^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 42 72 (-144) 24 (-6) 144 6 (-18) (-30) (by decide) (by omega)
    have r1 := gram_test h0 h1 (-66) 0 0 0 66 0 0 0 66 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-66) 0 0 0 (-42) 144 0 18 42 (by decide) (by omega)
    have r3 := gram_test h0 h1 42 (-72) 144 24 6 (-144) 6 18 30 (by decide) (by omega)
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 66 0 0 0 66 0 0 0 66 (by decide) (by omega)
    have r1 := gram_test h0 h1 66 0 0 0 42 (-144) 0 18 42 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-42) (-72) 144 24 (-6) 144 6 (-18) (-30) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_13 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 13^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 78 0 0 0 78 0 0 0 78 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-30) (-72) 288 24 42 144 12 (-18) (-6) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 66 (-72) 0 24 66 0 0 0 78 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-78) 0 0 0 78 0 0 0 78 (by decide) (by omega)
    have r2 := gram_test h0 h1 30 72 (-288) 24 42 144 12 (-18) (-6) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_17 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 17^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 6 144 (-288) 48 30 144 12 (-18) (-66) (by decide) (by omega)
    have r1 := gram_test h0 h1 (-102) 0 0 0 102 0 0 0 102 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-30) (-72) 432 24 78 144 18 (-18) 6 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 102 0 0 0 6 288 0 36 (-6) (by decide) (by omega)
    have r1 := gram_test h0 h1 30 72 (-432) 24 78 144 18 (-18) 6 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_19 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 19^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 114 0 0 0 114 0 0 0 114 (by decide) (by omega)
    have r1 := gram_test h0 h1 78 (-144) 0 48 78 0 0 0 114 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 (-78) 144 0 48 78 0 0 0 114 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-114) 0 0 0 114 0 0 0 114 (by decide) (by omega)
    have r2 := gram_test h0 h1 102 72 (-144) 24 (-30) 288 6 (-36) (-42) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_23 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 23^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 6 216 288 72 (-30) 144 12 18 (-114) (by decide) (by omega)
    have r1 := gram_test h0 h1 (-138) 0 0 0 138 0 0 0 138 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-66) (-144) 432 48 42 288 18 (-36) (-30) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 138 0 0 0 138 0 0 0 138 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-6) 216 288 72 30 (-144) 12 (-18) 114 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-6) (-216) (-288) 72 (-30) 144 12 18 (-114) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_29 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 29^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 150 0 432 0 174 0 18 0 (-150) (by decide) (by omega)
    have r1 := gram_test h0 h1 (-174) 0 0 0 174 0 0 0 174 (by decide) (by omega)
    have r2 := gram_test h0 h1 (-30) (-216) 576 72 66 288 24 (-36) (-78) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 174 0 0 0 174 0 0 0 174 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-150) 144 (-144) 48 114 (-288) 6 36 138 (by decide) (by omega)
    have r2 := gram_test h0 h1 30 216 (-576) 72 66 288 24 (-36) (-78) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_31 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 31^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 (-138) 216 0 72 138 0 0 0 186 (by decide) (by omega)
    have r1 := gram_test h0 h1 78 288 144 48 (-66) 432 30 (-18) (-102) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 138 (-216) 0 72 138 0 0 0 186 (by decide) (by omega)
    have r1 := gram_test h0 h1 138 (-72) 576 (-24) 150 288 24 36 (-102) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_37 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 37^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 222 0 0 0 222 0 0 0 222 (by decide) (by omega)
    have r1 := gram_test h0 h1 78 360 0 120 (-78) 0 0 0 (-222) (by decide) (by omega)
    have r2 := gram_test h0 h1 78 (-360) 0 120 78 0 0 0 222 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 210 72 (-288) 24 78 576 12 (-72) 66 (by decide) (by omega)
    have r1 := gram_test h0 h1 210 (-72) 288 (-24) 78 576 12 72 (-66) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_41 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 41^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 150 144 (-864) 48 174 432 36 (-54) 78 (by decide) (by omega)
    have r1 := gram_test h0 h1 150 (-144) 864 (-48) 174 432 36 54 (-78) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 246 0 0 0 246 0 0 0 246 (by decide) (by omega)
    have r1 := gram_test h0 h1 246 0 0 0 138 (-576) 0 72 138 (by decide) (by omega)
    have r2 := gram_test h0 h1 138 288 576 96 (-174) 144 24 18 (-210) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_43 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 43^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 258 0 0 0 258 0 0 0 258 (by decide) (by omega)
    have r1 := gram_test h0 h1 150 72 (-1008) 120 6 432 6 (-90) (-30) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 66 432 0 144 (-66) 0 0 0 (-258) (by decide) (by omega)
    have r1 := gram_test h0 h1 30 432 288 144 (-42) 144 12 18 (-246) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_47 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 47^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 150 72 (-1152) 120 114 432 24 (-90) 30 (by decide) (by omega)
    have r1 := gram_test h0 h1 150 360 (-576) 24 114 720 48 (-54) 30 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 282 0 0 0 282 0 0 0 282 (by decide) (by omega)
    have r1 := gram_test h0 h1 246 216 (-288) 72 (-150) 576 12 (-72) (-186) (by decide) (by omega)
    have r2 := gram_test h0 h1 (-150) (-72) 1152 120 114 432 24 (-90) 30 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_53 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 53^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 294 144 (-432) 48 30 864 18 (-108) 6 (by decide) (by omega)
    have r1 := gram_test h0 h1 114 504 288 24 (-78) 864 60 (-36) (-66) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 318 0 0 0 318 0 0 0 318 (by decide) (by omega)
    have r1 := gram_test h0 h1 210 (-72) (-1152) 120 186 432 24 (-90) 150 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_59 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 59^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 (-246) 360 720 120 282 (-144) 30 (-18) 318 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-138) 72 1584 168 174 288 30 (-108) 102 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 (-222) 432 576 144 246 (-144) 24 (-18) 330 (by decide) (by omega)
    have r1 := gram_test h0 h1 30 576 576 192 (-66) 288 24 36 (-318) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_61 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 61^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 366 0 0 0 366 0 0 0 366 (by decide) (by omega)
    have r1 := gram_test h0 h1 222 (-504) 0 168 222 0 0 0 366 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 (-42) (-288) 1584 192 114 288 30 (-108) (-138) (by decide) (by omega)
    have r1 := gram_test h0 h1 (-42) (-432) 1296 144 174 576 54 (-72) (-150) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_67 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 67^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 402 0 0 0 402 0 0 0 402 (by decide) (by omega)
    have r1 := gram_test h0 h1 366 288 0 (-96) 366 0 0 0 (-402) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 390 72 (-432) 24 258 864 18 (-108) 246 (by decide) (by omega)
    have r1 := gram_test h0 h1 390 (-72) 432 (-24) 258 864 18 108 (-246) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_71 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 71^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 (-30) 576 1296 240 78 (-144) 18 (-90) 330 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-426) 0 0 0 426 0 0 0 426 (by decide) (by omega)
    have r2 := gram_test h0 h1 222 288 1584 192 (-246) (-288) 30 108 (-258) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 426 0 0 0 426 0 0 0 426 (by decide) (by omega)
    have r1 := gram_test h0 h1 102 (-504) 1440 (-24) 294 864 84 36 (-42) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_73 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 73^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 438 0 0 0 438 0 0 0 438 (by decide) (by omega)
    have r1 := gram_test h0 h1 330 288 1152 (-96) 402 (-144) 48 18 (-366) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 138 720 0 240 (-138) 0 0 0 (-438) (by decide) (by omega)
    have r1 := gram_test h0 h1 210 360 (-1584) 24 354 720 78 (-54) 150 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_79 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 79^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 438 72 (-864) 24 426 576 36 (-72) 390 (by decide) (by omega)
    have r1 := gram_test h0 h1 438 (-72) 864 (-24) 426 576 36 72 (-390) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 426 360 0 (-120) 426 0 0 0 (-474) (by decide) (by omega)
    have r1 := gram_test h0 h1 426 (-360) 0 120 426 0 0 0 474 (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_83 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 83^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 474 72 (-720) 24 426 720 30 (-90) 402 (by decide) (by omega)
    have r1 := gram_test h0 h1 474 (-72) 720 (-24) 426 720 30 90 (-402) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 498 0 0 0 498 0 0 0 498 (by decide) (by omega)
    have r1 := gram_test h0 h1 (-114) (-576) 1728 192 210 864 72 (-108) (-174) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

set_option maxHeartbeats 3000000 in
theorem small_89 {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z)
    (hu : x%3≠0)
    (h0 : 89^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  rcases (show x%3=1 ∨ x%3=2 by omega) with hr|hr
  · have r0 := gram_test h0 h1 330 (-144) (-2016) 240 138 864 12 (-180) 150 (by decide) (by omega)
    have r1 := gram_test h0 h1 438 432 (-864) 144 (-114) 1296 36 (-162) (-210) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega
  · have r0 := gram_test h0 h1 534 0 0 0 438 864 0 108 (-438) (by decide) (by omega)
    have r1 := gram_test h0 h1 498 (-216) 720 (-72) 102 1440 30 180 (-66) (by decide) (by omega)
    exfalso
    clear h0 h1
    omega

end Pentagon

namespace Pentagon

set_option maxHeartbeats 2000000 in
theorem small_prime {p : ℕ} (hp : p.Prime) (hl : 5≤p) (hb : p<90)
    {x y z N H V : ℤ} (hx : 0<x) (hy : 0≤y) (hz : 0≤z) (hu : x%3≠0)
    (h0 : (p:ℤ)^2*(x^2+3*y^2+24*z^2)=N)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=N → 0<X+3*Y → X%3=1 → X=H ∧ X+3*Y=V) :
    y=0 ∧ z=0 := by
  have table : ∀ q : Fin 90, q.val.Prime → 5≤q.val →
      q.val=5 ∨ q.val=7 ∨ q.val=11 ∨ q.val=13 ∨ q.val=17 ∨ q.val=19 ∨ q.val=23 ∨ q.val=29 ∨ q.val=31 ∨ q.val=37 ∨ q.val=41 ∨ q.val=43 ∨ q.val=47 ∨ q.val=53 ∨ q.val=59 ∨ q.val=61 ∨ q.val=67 ∨ q.val=71 ∨ q.val=73 ∨ q.val=79 ∨ q.val=83 ∨ q.val=89 := by decide +kernel
  have h := table ⟨p,hb⟩ hp hl
  dsimp only at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact small_5 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_7 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_11 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_13 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_17 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_19 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_23 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_29 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_31 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_37 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_41 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_43 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_47 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_53 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_59 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_61 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_67 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_71 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_73 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_79 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_83 hx hy hz hu (by push_cast at h0;exact h0) h1
  · exact small_89 hx hy hz hu (by push_cast at h0;exact h0) h1

end Pentagon

/-! ## The square axis -/

namespace Pentagon
open OMA.S_oeis_a254661

set_option maxRecDepth 8192 in
theorem small_axis {q : ℕ} (h : 5≤q) (hb : q<90) (ho : q%2=1) (ht : q%3≠0)
    (h5 : q≠5) (h11 : q≠11) :
    ∃ a b c d e f : ℤ, a^2+3*b^2+24*c^2=(q:ℤ)^2 ∧ 0<a+3*b ∧ a%3=1 ∧
      d^2+3*e^2+24*f^2=(q:ℤ)^2 ∧ 0<d+3*e ∧ d%3=1 ∧ a≠d := by
  have table : ∀ u : Fin 90, 5≤u.val → u.val%2=1 → u.val%3≠0 → u.val≠5 → u.val≠11 →
    let t := 0x8f9c8d9098870000000000000000000000000000000000008e9c8d8f94990000000000008d8cb18f946f00000000000000000000000000000000000089a05d9084870000000000008c9c758e947b0000000000000000000000000000000000008d8c638e80990000000000008a9c6f8b90a50000000000000000000000000000000000008a98938d8c810000000000008d84758d808d0000000000000000000000000000000000008b90878b88990000000000008594578690ab00000000000000000000000000000000000088946f8a8099000000000000888c638a8493000000000000000000000000000000000000898c7b8a808100000000000085906388849900000000000000000000000000000000000087849988887500000000000086908786889900000000000000000000000000000000000083889f878881000000000000878481878087000000000000000000000000000000000000858093868487000000000000848c7b858887000000000000000000000000000000000000838493848887000000000000828c8183887500000000000000000000000000000000000080888d80809300000000000082888183847b00000000000000000000000000000000000080808d82847b000000000000000000000000000000000000000000000000000000000000808481808087000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (48*u.val)
    let a : ℤ := (↑(t%256):ℤ)-128
    let b : ℤ := (↑((t >>> 8)%256):ℤ)-128
    let c : ℤ := (↑((t >>> 16)%256):ℤ)-128
    let d : ℤ := (↑((t >>> 24)%256):ℤ)-128
    let e : ℤ := (↑((t >>> 32)%256):ℤ)-128
    let f : ℤ := (↑((t >>> 40)%256):ℤ)-128
    a^2+3*b^2+24*c^2=(u.val:ℤ)^2 ∧ 0<a+3*b ∧ a%3=1 ∧
      d^2+3*e^2+24*f^2=(u.val:ℤ)^2 ∧ 0<d+3*e ∧ d%3=1 ∧ a≠d := by
    decide +kernel
  exact ⟨_,_,_,_,_,_,table ⟨q,hb⟩ h ho ht h5 h11⟩

theorem no_axis {q : ℕ} (h : 5≤q) {n : ℕ} (hn : n≠4) (hn' : n≠20)
    (he : (q:ℤ)^2=6*(n:ℤ)+1) {H K V : ℤ}
    (hr : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=6*(n:ℤ)+1 → 0<X+3*Y → X%3=1 →
      X=H ∧ Z^2=K ∧ X+3*Y=V)
    (h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=6*(n:ℤ)+1 → 0<X → X%3=1 → X=H ∧ Z^2=K) :
    False := by
  have ho : q%2=1 := by have := square4 q;omega
  have ht : q%3≠0 := by have := square3 q;omega
  by_cases hb : q<90
  · have h5 : q≠5 := by
      intro eq
      rw [eq] at he
      norm_num at he
      omega
    have h11 : q≠11 := by
      intro eq
      rw [eq] at he
      norm_num at he
      omega
    obtain ⟨a,b,c,d,e,f,ha,h1',h2,hd,h3,h4,hne⟩ := small_axis h hb ho ht h5 h11
    exact hne ((hr a b c (ha.trans he) h1' h2).1.trans (hr d e f (hd.trans he) h3 h4).1.symm)
  exact large_square PentaSeed.three_squares (by omega) ho ht (x:=1) (y:=0) (z:=0)
    (by decide) (by omega) (by simpa using he) h1

end Pentagon

/-! ## The unbounded multiplicity theorem -/

namespace Pentagon

open OMA.S_oeis_a254661

theorem prime_factor {n : ℕ} (hn : n%6=1) (hs : ¬Squarefree n) :
    ∃ p m : ℕ, p.Prime ∧ 5 ≤ p ∧ p%2=1 ∧ p%3≠0 ∧ m%6=1 ∧ n = p*p*m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,m,he⟩ := hs
  have hd : p ∣ n := ⟨p*m,by rw [he,mul_assoc]⟩
  have hr : p%2=1 ∧ p%3≠0 := by
    have h2 : ¬2 ∣ p := fun h => (show ¬2 ∣ n by omega) (dvd_trans h hd)
    have h3 : ¬3 ∣ p := fun h => (show ¬3 ∣ n by omega) (dvd_trans h hd)
    omega
  have hl := hp.two_le
  have hm : m%6=1 := by
    rw [he,Nat.mul_mod,Nat.mul_mod p p] at hn
    have hh : p%6=1 ∨ p%6=5 := by omega
    rcases hh with hh|hh <;> rw [hh] at hn <;> norm_num at hn <;> omega
  exact ⟨p,m,hp,by omega,hr.1,hr.2,hm,he⟩

/-- Exactly two exceptional arguments are possible in the nonsquarefree case. -/
theorem repeated_factor {n : ℕ} (hs : ¬Squarefree (6*n+1)) (hn : n≠4) (hn' : n≠20) :
    1 < a n := by
  by_contra! h
  obtain ⟨H,K,V,hr⟩ := projections h
  have h1 : ∀ X Y Z : ℤ, X^2+3*Y^2+24*Z^2=6*(n:ℤ)+1 → 0<X → X%3=1 →
      X=H ∧ Z^2=K := by
    intro X Y Z he hX h3
    have hh := hr X |Y| Z (by rw [sq_abs];exact he)
      (by have := abs_nonneg Y;omega) h3
    exact ⟨hh.1,hh.2.1⟩
  obtain ⟨p,m,prime,hp,ho,ht,hm,he⟩ := prime_factor (by omega) hs
  obtain ⟨x,b,c,hq,hx⟩ := forms PentaSeed.three_squares hm
  have hu : x%3≠0 := by have := square3 x;omega
  have h0 : (p:ℤ)^2*(x^2+3*|b|^2+24*|c|^2)=6*(n:ℤ)+1 := by
    rw [sq_abs,sq_abs,hq,sq]
    exact_mod_cast he.symm
  by_cases hb : p<90
  · obtain ⟨hy,hz⟩ := small_prime prime hp hb hx (abs_nonneg b) (abs_nonneg c) hu h0
      (fun X Y Z e f g => ⟨(hr X Y Z e f g).1,(hr X Y Z e f g).2.2⟩)
    rw [hy,hz] at h0
    have hxx : (x.toNat:ℤ)=x := by omega
    apply no_axis (q:=p*x.toNat) _ hn hn' _ hr h1
    · exact le_trans hp (Nat.le_mul_of_pos_right p (by omega))
    · push_cast
      rw [hxx,mul_pow]
      simpa using h0
  exact large_square PentaSeed.three_squares (by omega) ho ht hx (by omega) h0 h1

end Pentagon

/-! ## Positive ternary forms of determinant three -/

namespace PentaSeed

/- For determinant three, the auxiliary value of the adjoint modulo three
distinguishes the two reduced forms. -/
set_option maxHeartbeats 3000000 in
theorem red_three : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 3 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ U V W R : ℤ, R%3=1 →
    (b*c-d^2)*U^2+(a*c-e^2)*V^2+(a*b-f^2)*W^2 +
       2*(e*f-a*d)*V*W+2*(d*f-b*e)*U*W+2*(e*d-c*f)*U*V=R →
    ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + 3 * w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn U V W R hr he
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, hk1, hk2⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      specialize key (V+k*U) U W R hr (by rw [← he];ring)
      intro x y z
      obtain ⟨u, v, w, h⟩ := key y (x - k * y) z
      exact ⟨u, v, w, by rw [h]; ring⟩
    · by_cases h2 : 12 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, hk1, hk2⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = 3*a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        specialize key U (W+k*V) V R hr (by rw [← he];ring)
        intro x y z
        obtain ⟨u, v, w, h⟩ := key x z (y - k * z)
        exact ⟨u, v, w, by rw [h]; ring⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          have h4 : a < 3 := by nlinarith
          have : a=2 := by omega
          nlinarith
        subst ha1
        have hA2 : 1*b-f^2≤2 := by
          by_contra! h
          nlinarith
        rcases (show b-f^2=1 ∨ b-f^2=2 by omega) with hb|hb
        · have hbe : b = 1 + f^2 := by linarith
          subst hbe
          intro x y z
          exact ⟨x+f*y+e*z,y+(d-e*f)*z,z,by linear_combination (-(z^2))*hdet⟩
        · exfalso
          have hbe : b = 2 + f^2 := by linarith
          subst hbe
          have eq : 2*R=6*U^2+3*(V-f*U)^2+(2*(W-e*U)-(d-e*f)*(V-f*U))^2 := by
            rw [← he]
            linear_combination (2*U^2+(V-f*U)^2)*hdet
          have := Pentagon.square3 (2*(W-e*U)-(d-e*f)*(V-f*U))
          omega

end PentaSeed

/-! ## Dirichlet primes for the two congruences -/

namespace PentaSeed

open scoped NumberTheorySymbols
open ZMod

theorem jacThree {d p : ℕ} (hd : d%12=1) (hp : p%4=1)
    (ht : d ∣ p+3 ∨ d ∣ 3*p+1) :
    J(-(d:ℤ) | p)=1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hd4 : d%4=1 := by omega
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo,χ₄_nat_one_mod_four hp,one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hd4 hpo]
  have h3 : J(3 | d)=1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four hd4 (by decide : Odd 3)
    have hh : J((d:ℤ) | 3) = J(1 | 3) := by
      apply jacobiSym.mod_left'
      norm_num
      omega
    rw [hh,jacobiSym.one_left] at h
    simpa using h.symm
  rcases ht with ht|ht
  · have h : J((p:ℤ) | d) = J(-3 | d) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      rw [Int.modEq_iff_dvd]
      rw [show -3-(p:ℤ) = -((p+3:ℕ):ℤ) by push_cast;ring]
      exact (dvd_neg).mpr (Int.natCast_dvd_natCast.mpr ht)
    rw [h,jacobiSym.neg _ hdo,χ₄_nat_one_mod_four hd4,one_mul,h3]
  · have h : J(3*(p:ℤ) | d) = J(-1 | d) := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.eq
      rw [Int.modEq_iff_dvd]
      rw [show -1-3*(p:ℤ) = -((3*p+1:ℕ):ℤ) by push_cast;ring]
      exact (dvd_neg).mpr (Int.natCast_dvd_natCast.mpr ht)
    rw [jacobiSym.mul_left,h3,one_mul,jacobiSym.at_neg_one hdo,
      χ₄_nat_one_mod_four hd4] at h
    exact h

theorem detThree (m e d p : ℕ) (hp : p.Prime) (hp4 : p%4=1) (hd : d%12=1)
    (ht : d ∣ p+3 ∨ d ∣ 3*p+1) (he : 4*d*m=e^2*p+3) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=m := by
  obtain ⟨t,s,h⟩ := sqrt_of_jac d p hp (jacThree hd hp4 ht)
  have hpos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hδ : (0:ℤ)<4*d := by omega
  have hs : 0<s := (mul_pos_iff_of_pos_left hpos).mp (by linarith [sq_nonneg t])
  have hA : 4*s*p-(2*t)^2=4*d := by linarith
  have he' : 4*(d:ℤ)*m=(e:ℤ)^2*p+3 := by exact_mod_cast he
  have key := red_three _ (4*s) p m 0 e (2*t) (by omega) (by rw [hA];exact hδ)
    (by linear_combination (m:ℤ)*hA + he') le_rfl 0 0 1 (4*d) (by omega)
    (by simpa using hA)
  obtain ⟨u,v,w,h'⟩ := key 0 0 1
  exact ⟨u,v,w,by simpa using h'⟩

theorem prime_progression {r m : ℕ} (hm : 0 < m) (hr : r<4*m) (co : r.Coprime (4*m)) :
    ∃ p j : ℕ, p.Prime ∧ p=4*m*j+r := by
  obtain ⟨p,-,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q:=4*m) (by omega) co
  have h := Nat.div_add_mod p (4*m)
  rw [hmod,Nat.mod_eq_of_lt hr] at h
  exact ⟨p,p/(4*m),hp,h.symm⟩

/-- The determinant-three form represents every number prime to three. -/
theorem prime_to_three {m : ℕ} (hm : m%3≠0) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=m := by
  let r := 4*m-3
  have er : (r:ℤ)=4*(m:ℤ)-3 := by dsimp [r];omega
  have cop : r.Coprime (4*(12*m)) := by
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.Coprime.mul_right
    · rw [show (12:ℕ)=4*3 by decide]
      exact Nat.Coprime.mul_right (cop4 _ (by omega)) <|
        Nat.Coprime.symm ((Nat.prime_three.coprime_iff_not_dvd).mpr (by omega))
    · apply Nat.isCoprime_iff_coprime.mp
      obtain ⟨a,k,hk⟩ : ∃ a k : ℤ, a*(m:ℤ)=1+3*k := by
        rcases (show m%3=1 ∨ m%3=2 by omega) with h|h
        · exact ⟨1,((m:ℤ)-1)/3,by omega⟩
        exact ⟨2,(2*(m:ℤ)-1)/3,by omega⟩
      refine ⟨k,a-4*k,?_⟩
      rw [er]
      linarith
  obtain ⟨p,j,hp,h⟩ := prime_progression (by omega) (by omega) cop
  have eq : 4*(12*j+1)*m=p+3 := by
    have hr : r+3=4*m := by omega
    rw [h,add_assoc,hr];ring
  apply detThree m 1 (12*j+1) p hp (by rw [h,Nat.mul_assoc];omega) (by omega)
  · exact Or.inl ⟨4*m,by rw [← eq];ring⟩
  · simpa using eq

theorem one_mod_three {m : ℕ} (hm : m%3=1) :
    ∃ u v w : ℤ, u^2+v^2+3*w^2=3*m := by
  let r := (4*m-1)/3
  have er : 3*r+1=4*m := by dsimp [r];omega
  have cop : r.Coprime (4*(4*m)) := by
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.Coprime.mul_right (cop4 r (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    exact ⟨-3,4,by omega⟩
  obtain ⟨p,j,hp,h⟩ := prime_progression (by omega) (by omega) cop
  have eq : 4*(12*j+1)*m=3*p+1 := by rw [h];linarith
  have h0 := detThree (3*m) 3 (12*j+1) p hp (by rw [h,Nat.mul_assoc];omega) (by omega)
    (Or.inr ⟨4*m,by rw [← eq];ring⟩) (by linarith)
  push_cast at h0
  exact h0

end PentaSeed

/-! ## A seed for coefficient 2 -/

namespace Pentagon

theorem parity3 {x y : ℤ} (h : x%2=y%2) :
    ∃ a b : ℤ, (2*a)^2+3*(2*b)^2=x^2+3*y^2 := by
  by_cases he : x%2=0
  · obtain ⟨a,ha⟩ := (show 2 ∣ x by omega)
    obtain ⟨b,hb⟩ := (show 2 ∣ y by omega)
    exact ⟨a,b,by rw [ha,hb]⟩
  rcases (show 4 ∣ x-y ∨ 4 ∣ x+y by omega) with h|h
  · obtain ⟨b,hb⟩ := h
    exact ⟨b+y,b,by rw [show x=4*b+y by omega];ring⟩
  · obtain ⟨b,hb⟩ := h
    exact ⟨b-y,b,by rw [show x=4*b-y by omega];ring⟩

theorem form2 {m : ℕ} (hm : m%6=1) :
    ∃ x y z : ℤ, x^2+3*y^2+12*z^2=m ∧ 0<x := by
  obtain ⟨u,v,w,h⟩ := PentaSeed.one_mod_three (m:=m) (by omega)
  have hu := square3 u
  have hv := square3 v
  obtain ⟨b,hb⟩ := (show 3 ∣ u by omega)
  obtain ⟨c,hc⟩ := (show 3 ∣ v by omega)
  rw [hb,hc] at h
  have e : w^2+3*b^2+3*c^2=m := by linarith
  have hh : ∃ x y z : ℤ, x^2+3*y^2+12*z^2=m := by
    rcases (show 2 ∣ c ∨ 2 ∣ b ∨ w%2=b%2 by
      have := square4 w
      have := square4 b
      have := square4 c
      omega) with hd|hd|hd
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨w,b,d,by linarith⟩
    · obtain ⟨d,rfl⟩ := hd
      exact ⟨w,c,d,by linarith⟩
    · obtain ⟨a,d,eq⟩ := parity3 hd
      exact ⟨2*a,c,d,by linarith⟩
  obtain ⟨x,y,z,q⟩ := hh
  have hx : x ≠ 0 := by have := square3 x;omega
  exact ⟨|x|,y,z,by rw [sq_abs];exact q,abs_pos.mpr hx⟩

theorem residual2 {m : ℕ} (hm : m%6=5 ∨ m%6=1) :
    ∃ c d j : ℤ, c^2+3*d^2+4*j^2=(m:ℤ) := by
  obtain ⟨u,v,w,h⟩ := PentaSeed.prime_to_three (m:=m) (by omega)
  rcases (show 2 ∣ u ∨ 2 ∣ v ∨ u%2=w%2 by
    have := square4 u
    have := square4 v
    have := square4 w
    omega) with hd|hd|hd
  · obtain ⟨d,rfl⟩ := hd
    exact ⟨v,w,d,by linarith⟩
  · obtain ⟨d,rfl⟩ := hd
    exact ⟨u,w,d,by linarith⟩
  · obtain ⟨a,b,he⟩ := parity3 hd
    exact ⟨v,2*b,a,by linarith⟩

end Pentagon

/-! ## A seed for coefficient 3 -/

namespace Pentagon

theorem choose_sign {x : ℤ} (hx : x%3≠0) :
    ∃ a : ℤ, a^2=x^2 ∧ a%3=1 ∧ a%2=x%2 := by
  by_cases h : x%3=1
  · exact ⟨x,rfl,h,rfl⟩
  exact ⟨-x,neg_sq x,by omega,by omega⟩

set_option maxHeartbeats 800000 in
theorem embed3 {m u v w : ℤ} (h : u^2+v^2+w^2=6*m) (hm : m%6=1)
    (hu : u%2=1) (hv : v%2=1) (hw : w%2=0) :
    ∃ x y z : ℤ, x^2+3*y^2+18*z^2=m ∧ 0<x := by
  have h3 : (u%3≠0 ∧ v%3≠0 ∧ w%3≠0) ∨ (3 ∣ u ∧ 3 ∣ v ∧ 3 ∣ w) := by
    have := square3 u
    have := square3 v
    have := square3 w
    omega
  rcases h3 with ⟨ha,hb,hc⟩|⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  case inr =>
    have eq : 9*(a^2+b^2+c^2)=6*m := by linarith
    omega
  obtain ⟨a,ea,ha,hpa⟩ := choose_sign ha
  obtain ⟨b,eb,hb,hpb⟩ := choose_sign hb
  obtain ⟨c,ec,hc,hpc⟩ := choose_sign hc
  have he : a^2+b^2+c^2=6*m := by rw [ea,eb,ec,h]
  have hh (u : ℤ) (hu : u%3=1) : 9 ∣ u^2-2*u+1 := by
    obtain ⟨d,hd⟩ := (show 3 ∣ u-1 by omega)
    exact ⟨d^2,by rw [show u=1+3*d by omega];ring⟩
  have h1 := hh a ha
  have h2 := hh b hb
  have h3 := hh c hc
  obtain ⟨x,hx⟩ := (show 6 ∣ a+b-2*c by omega)
  obtain ⟨y,hy⟩ := (show 6 ∣ a-b by omega)
  obtain ⟨z,hz⟩ := (show 18 ∣ a+b+c by omega)
  rw [show a=x+3*y+6*z by omega,show b=x-3*y+6*z by omega,
    show c= -2*x+6*z by omega] at he
  have eq : x^2+3*y^2+18*z^2=m := by linarith
  have hx' : x≠0 := by have := square3 x;omega
  exact ⟨|x|,y,z,by rw [sq_abs];exact eq,abs_pos.mpr hx'⟩

theorem form3 (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {m : ℕ} (hm : m%6=1) :
    ∃ x y z : ℤ, x^2+3*y^2+18*z^2=m ∧ 0<x := by
  have hl : ¬∃ u v : ℕ, 6*m=4^u*(8*v+7) := by
    rintro ⟨u,v,hu⟩
    cases u with
    | zero => simp only [pow_zero,one_mul] at hu; omega
    | succ u => rw [pow_succ',mul_assoc] at hu; omega
  obtain ⟨a,b,c,h⟩ := leg (6*m) hl
  have he : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=6*m := by exact_mod_cast h
  have hp : ((a:ℤ)%2=1 ∧ (b:ℤ)%2=1 ∧ (c:ℤ)%2=0) ∨
      ((b:ℤ)%2=1 ∧ (c:ℤ)%2=1 ∧ (a:ℤ)%2=0) ∨
      ((c:ℤ)%2=1 ∧ (a:ℤ)%2=1 ∧ (b:ℤ)%2=0) := by
    have := square4 a
    have := square4 b
    have := square4 c
    omega
  rcases hp with ⟨hu,hv,hw⟩|⟨hu,hv,hw⟩|⟨hu,hv,hw⟩
  · exact embed3 he (by omega) hu hv hw
  · exact embed3 (by linarith) (by omega) hu hv hw
  · exact embed3 (by linarith) (by omega) hu hv hw

end Pentagon

/-! ## The remaining explicit similitudes -/

namespace Pentagon

theorem vary (b y : ℤ) : ∃ v : ℤ, v^2=y^2 ∧ 0≤b*v := by
  rcases le_or_gt 0 (b*y) with h|h
  · exact ⟨y,rfl,h⟩
  · exact ⟨-y,neg_sq y,by rw [mul_neg]; omega⟩

theorem scaled_row (k p a b c : ℤ) (ha : 0<a) (ha3 : 3 ∣ a+p) (hb : 3 ∣ b) (hc : 3 ∣ c)
    (h : ∀ x y z : ℤ, ∃ Y Z : ℤ,
      (a*x+b*y+c*z)^2+3*Y^2+k*Z^2=p^2*(x^2+3*y^2+k*z^2)) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+k*Z^2=p^2*(x^2+3*y^2+k*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  intro x y z hx
  obtain ⟨v,hv,hv0⟩ := vary b y
  obtain ⟨w,hw,hw0⟩ := vary c z
  obtain ⟨Y,Z,hq⟩ := h x v w
  refine ⟨a*x+b*v+c*w,Y,Z,by rw [hv,hw] at hq;exact hq,?_,?_⟩
  · have := mul_pos ha hx
    omega
  · rw [show a*x+b*v+c*w+p*x=(a+p)*x+b*v+c*w by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha3 _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)

set_option maxHeartbeats 1600000 in
theorem scale2 {p c d i j : ℤ} (he : p=3*d^2+12*i^2+4*j^2+c^2)
    (ha : 4*j^2+c^2<3*d^2+12*i^2) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+12*Z^2=p^2*(x^2+3*y^2+12*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  apply scaled_row 12 p (3*d^2+12*i^2-4*j^2-c^2)
    (24*(i*j)-6*(d*c)) (24*(i*c)+24*(d*j))
    (by omega) (by omega) (by omega) (by omega)
  intro x y z
  refine ⟨(8*i*j+2*d*c)*x+(3*d^2-12*i^2+4*j^2-c^2)*y+(8*j*c-24*d*i)*z,
    (2*i*c-2*d*j)*x+(2*j*c+6*d*i)*y+(3*d^2-12*i^2-4*j^2+c^2)*z,?_⟩
  rw [he]
  ring

set_option maxHeartbeats 2000000 in
theorem scale3 {p i j w u : ℤ} (he : p=9*i^2+u^2+(3*j-u)^2+9*w^2)
    (ha : p < 18*i^2+3*(j-2*w)^2) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+18*Z^2=p^2*(x^2+3*y^2+18*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  apply scaled_row 18 p (18*i^2+3*(j-2*w)^2-p)
    (18*(i*j)+18*(i*w)-9*j^2+18*(j*w)+6*(j*u)-12*(w*u))
    (54*(i*j)-36*(i*u)+18*j^2-18*(j*w)-36*w^2)
    (by omega) (by omega) (by omega) (by omega)
  intro x y z
  refine ⟨(-6*i*j-6*i*w-3*j^2+6*j*w+2*j*u-4*w*u)*x+
    (9*i^2-6*j*u-9*w^2+2*u^2)*y+
    (18*i*j-36*i*w-18*j^2-18*j*w+12*j*u+12*w*u)*z,
    (-3*i*j+2*i*u+j^2-j*w-2*w^2)*x+
    (-3*i*j+6*i*w-3*j^2-3*j*w+2*j*u+2*w*u)*y+
    (9*i^2-3*j^2+12*j*w+6*j*u-3*w^2-2*u^2)*z,?_⟩
  rw [he]
  ring

end Pentagon

namespace Pentagon

set_option maxHeartbeats 2000000 in
theorem scale3_unit {p i j k u : ℤ} (he : p=i^2+u^2+(u+3*j)^2+(u+3*k)^2)
    (ha : 2*i^2+3*(j-2*k)^2 < p) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+18*Z^2=p^2*(x^2+3*y^2+18*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  apply scaled_row 18 p (p-2*i^2-3*(j-2*k)^2)
    (-6*(i*j)-6*(i*k)-6*(i*u)+9*j^2-18*(j*k))
    (-18*(i*j)-18*j^2+18*(j*k)-18*(j*u)+36*k^2+36*(k*u))
    (by omega) (by
      refine ⟨2*u^2+4*u*j+6*j^2+4*u*k+6*k^2-(j-2*k)^2,?_⟩
      rw [he];ring) (by omega) (by omega)
  intro x y z
  refine ⟨(-2*i*j-2*i*k-2*i*u-3*j^2+6*j*k)*x+
    (i^2-6*j*u-9*k^2-6*k*u-3*u^2)*y+
    (6*i*j-12*i*k-18*j^2-18*j*k-18*j*u)*z,
    (-i*j+j^2-j*k+j*u-2*k^2-2*k*u)*x+
    (-i*j+2*i*k-3*j^2-3*j*k-3*j*u)*y+
    (i^2-3*j^2+12*j*k+6*j*u-3*k^2+6*k*u+3*u^2)*z,?_⟩
  rw [he]
  ring

end Pentagon

/-! ## Finding a multiplier for coefficient 2 -/

namespace Pentagon

theorem get2 {p : ℕ} (hp : 13≤p) (hr : p%6=5 ∨ p%6=1) :
    ∃ c d i j : ℤ, (p:ℤ)=3*d^2+12*i^2+4*j^2+c^2 ∧ 4*j^2+c^2<3*d^2+12*i^2 := by
  by_cases hl : p<108
  · have tab : ∀ k : Fin 108, 13≤k.val → (k.val%6=5 ∨ k.val%6=1) →
        let t := 0x205400000000000001540000214500000000000031410000105400000000000000540000204500000000000030410000105200000000000000520000104500000000000000450000213400000000000002140000204100000000000010430000113400000000000001340000104100000000000000410000103400000000000000340000212100000000000011230000103200000000000000320000112100000000000001210000111200000000000001120000102100000000000000210000000000000000000000000000000000000000000000000000 >>> (16*k.val)
        let c : ℤ := ↑(t%16)
        let d : ℤ := ↑((t >>> 4)%16)
        let i : ℤ := ↑((t >>> 8)%16)
        let j : ℤ := ↑((t >>> 12)%16)
        (k.val:ℤ)=3*d^2+12*i^2+4*j^2+c^2 ∧
          4*j^2+c^2<3*d^2+12*i^2 := by decide +kernel
    exact ⟨_,_,_,_,tab ⟨p,hl⟩ hp hr⟩
  let i := (p/12).sqrt
  have h1 : i^2≤p/12 := by rw [sq];exact Nat.sqrt_le _
  have h2 : p/12<(i+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have hi : 3 ≤ i := by
    by_contra! h
    have := Nat.pow_le_pow_left (show i+1≤3 by omega) 2
    omega
  have h3 : p<24*i^2 := by nlinarith [show p<12*(i+1)^2 by omega]
  obtain ⟨c,d,j,he⟩ := residual2 (m:=p-12*i^2) (by omega)
  have he' : c^2+3*d^2+4*j^2=(p:ℤ)-12*(i:ℤ)^2 := by
    rw [he,Int.ofNat_sub (by omega)];push_cast;rfl
  have hh : (p:ℤ)<24*(i:ℤ)^2 := by exact_mod_cast h3
  exact ⟨c,d,i,j,by linarith,by linarith [sq_nonneg d]⟩

theorem multiplier2 {p : ℕ} (hl : 5≤p) (hr : p%6=5 ∨ p%6=1) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+12*Z^2=(p:ℤ)^2*(x^2+3*y^2+12*z^2) ∧
      0<X ∧ 3 ∣ X+(p:ℤ)*x := by
  rcases (show p=5 ∨ p=7 ∨ p=11 ∨ 13≤p by omega) with rfl|rfl|rfl|hp
  · apply scaled_row 12 5 1 (-6) (-12) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨2*x+3*y-4*z,x-y+3*z,by ring⟩
  · apply scaled_row 12 7 5 6 (-12) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨2*x+y+12*z,x-3*y-z,by ring⟩
  · apply scaled_row 12 11 1 6 (-36) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨6*x+3*y+4*z,x-5*y-3*z,by ring⟩
  obtain ⟨c,d,i,j,he,ha⟩ := get2 hp hr
  exact scale2 he ha

end Pentagon

/-! ## Coefficient 3 when p is 5 modulo 6 -/

namespace Pentagon

theorem short_legendre (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {r : ℕ} (hr : r%4≠0) (h7 : r%8≠7) :
    ∃ u v w : ℤ, u^2+v^2+w^2=(r:ℤ) := by
  have hl : ¬∃ i j : ℕ, r=4^i*(8*j+7) := by
    rintro ⟨i,j,h⟩
    cases i with
    | zero => simp only [pow_zero,one_mul] at h;omega
    | succ i => rw [pow_succ',mul_assoc] at h;omega
  obtain ⟨u,v,w,h⟩ := leg r hl
  exact ⟨u,v,w,by exact_mod_cast h⟩

theorem sign3_pair {a b c r : ℤ} (h : a^2+b^2+c^2=r)
    (ha : 3 ∣ a) (hbc : 3 ∣ b+c ∨ 3 ∣ b-c) :
    ∃ i j u : ℤ, j≤0 ∧ 9*i^2+u^2+(3*j-u)^2=r := by
  obtain ⟨i,rfl⟩ := ha
  rcases hbc with ⟨j,hj⟩|⟨j,hj⟩
  · rw [show c=3*j-b by omega] at h
    rcases le_total j 0 with ht|ht
    · exact ⟨i,j,b,ht,by linarith⟩
    exact ⟨i,-j,-b,by omega,by linarith⟩
  · rw [show c=b-3*j by omega] at h
    rcases le_total j 0 with ht|ht
    · exact ⟨i,j,b,ht,by linarith⟩
    exact ⟨i,-j,-b,by omega,by linarith⟩

theorem signed3 {r : ℤ} (hr : r%3=2) {a b c : ℤ} (h : a^2+b^2+c^2=r) :
    ∃ i j u : ℤ, j≤0 ∧ 9*i^2+u^2+(3*j-u)^2=r := by
  have ht : (3 ∣ a ∧ (3 ∣ b+c ∨ 3 ∣ b-c)) ∨
      (3 ∣ b ∧ (3 ∣ a+c ∨ 3 ∣ a-c)) ∨ (3 ∣ c ∧ (3 ∣ a+b ∨ 3 ∣ a-b)) := by
    have := square3 a
    have := square3 b
    have := square3 c
    omega
  rcases ht with ⟨ha,hbc⟩|⟨ha,hbc⟩|⟨ha,hbc⟩
  · exact sign3_pair h ha hbc
  · exact sign3_pair (b:=a) (c:=c) (by linarith) ha hbc
  · exact sign3_pair (b:=a) (c:=b) (by linarith) ha hbc

theorem cut3 {p : ℕ} (hp : 1764≤p) (hr : p%6=5) :
    ∃ w r : ℕ, p=9*w^2+r ∧ p<12*w^2 ∧ r%3=2 ∧ r%4≠0 ∧ r%8≠7 := by
  have h1 := Nat.sqrt_le p
  have h2 := Nat.lt_succ_sqrt p
  let q := p.sqrt/3
  have hq : 14≤q := by
    by_contra! h
    have ht : p.sqrt.succ≤42 := by unfold q at h;omega
    have := Nat.mul_le_mul ht ht
    omega
  obtain ⟨w,hw,hw',hm⟩ : ∃ w : ℕ, w≤q ∧ q≤w+1 ∧
      ((p%4=3 ∧ w%2=1) ∨ (p%4=1 ∧ w%2=0)) := by
    by_cases h : (p%4=3 ∧ q%2=1) ∨ (p%4=1 ∧ q%2=0)
    · exact ⟨q,by omega,by omega,h⟩
    exact ⟨q-1,by omega,by omega,by omega⟩
  have h3 : 9*w^2 ≤ p := by
    have hle : 3*w ≤ p.sqrt := by unfold q at hw; omega
    nlinarith only [Nat.mul_le_mul hle hle,h1]
  have h4 : p < 12*w^2 := by
    have hle : p.sqrt.succ ≤ 3*w+6 := by unfold q at hw';omega
    have lt := lt_of_lt_of_le h2 (Nat.mul_le_mul hle hle)
    nlinarith only [lt,show 13≤w by omega]
  have hh : w^2%4=w%2 := by
    have h := square4 w
    have k : ((w:ℤ)^2%4:ℤ)=↑(w^2%4:ℕ) := by push_cast;rfl
    omega
  exact ⟨w,p-9*w^2,by omega,h4,by omega,by omega,by omega⟩

set_option maxRecDepth 8192 in
theorem get3 (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hp : 11≤p) (hr : p%6=5) :
    ∃ i j w u : ℤ, (p:ℤ)=9*i^2+u^2+(3*j-u)^2+9*w^2 ∧
      (p:ℤ) < 18*i^2+3*(j-2*w)^2 := by
  by_cases hb : p<1764
  · have tab : ∀ l : Fin 294, 0<l.val →
        let t := 0x83a1585a427fa1579a4477a4485a2485a3371a6283a248b81683a3389a047fa247da247fa4285a0483a047da427da3391a0079a3379a4285a1385a2283a137d8547fa1379a407fa3189a027fa227da2279a3185a0283a0289a0083a117da207fa1185a0083a00898328f6067f8347f8437d83477646798348f803858148362683814778437f8147f62683832838238b81283606898037f8237d8238b6338580383803798327d635858128382183812856157f8127f8217d8217f61585801838017f8108563371662836247d43683633896047f6247d6247f64285604836047d6427d633916007963379642856138562283613794547f613796407f631896027f6227d62279631856028360289600836117d6207f6118560083600794348f403854147325583414774437f4148b21583432834238b4127f235894037f4237d4237923585403834037943283215854128342183412772447f4127f4217d4218322485401834017f4107f2247d2247f24285204832047d2427d2339120079233792428521385222832137d0257f213792407f231892027f2227d22279231852028320289200832117d2207f21185200832007f0147ce3583032830238b01284e15890037f0237d0237ee1585003830037903284e3385012830218301282e337f0127f0217d0217ee4285001830017f0107ce3390e0078e3378e4284e1384e2282e137ec347ee1378e407ee3188e027ee227ce2278e3184e0282e0288e0082e117ce207ee1184e0082e0088c037ec237cc2382a2484c0382c0378c327ea2484c1282c2182c1282a047ec127ec217cc2178a3384c0182c017ec1082a13848147ea1378a407ea3188a027ea227ca2278a3184a0282a0288a0082a117ca207ea1184a0082a00788327c633848128282182812846137e8127e8217c8217e61384801828017e8107e6227c62278631846028260278432826117c6207e61184600826007e4127e4217c4217823184401824017e410822117c2207e211840018220000000 >>> (20*l.val)
        let i : ℤ := ↑(t%16)
        let j : ℤ := -↑((t >>> 4)%32)
        let w : ℤ := ↑((t >>> 9)%16)
        let u : ℤ := (↑((t >>> 13)%128):ℤ)-64
        (↑(6*l.val+5:ℕ):ℤ)=9*i^2+u^2+(3*j-u)^2+9*w^2 ∧
          (↑(6*l.val+5:ℕ):ℤ) < 18*i^2+3*(j-2*w)^2 := by decide +kernel
    have ht := tab ⟨p/6,by omega⟩ (by dsimp;omega)
    dsimp only at ht
    rw [show 6*(p/6)+5=p by omega] at ht
    exact ⟨_,_,_,_,ht⟩
  obtain ⟨w,r,he,ha,h3,h4,h8⟩ := cut3 (by omega) hr
  obtain ⟨a,b,c,h⟩ := short_legendre leg h4 h8
  obtain ⟨i,j,u,hj,hq⟩ := signed3 (by omega) h
  have h1 : (p:ℤ)=9*(w:ℤ)^2+r := by exact_mod_cast he
  have h2 : (p:ℤ)<12*(w:ℤ)^2 := by exact_mod_cast ha
  exact ⟨i,j,w,u,by linarith,by nlinarith [sq_nonneg i,sq_nonneg j,
      mul_nonpos_of_nonpos_of_nonneg hj (Int.natCast_nonneg w)]⟩

end Pentagon

/-! ## Coefficient 3 when p is 1 modulo 6 -/

namespace Pentagon

set_option maxRecDepth 16384 in
set_option maxHeartbeats 14000000 in
theorem shifts3 : ∀ p s : Fin 72, p.val%6=1 →
    ∃ d : Fin 10, let u := 72+s.val-d.val
      let r := p.val+20736-u^2
      r%4≠0 ∧ r%8≠7 ∧ r%3=0 ∧ r%9≠0 := by
  decide +kernel

set_option maxHeartbeats 700000 in
theorem cut3_unit {p : ℕ} (hp : 3025≤p) (hr : p%6=1) :
    ∃ u r : ℕ, p=u^2+r ∧ 2*r<u^2 ∧
      r%4≠0 ∧ r%8≠7 ∧ r%3=0 ∧ r%9≠0 := by
  have h1 := Nat.sqrt_le p
  have h2 := Nat.lt_succ_sqrt p
  have hq : 55≤p.sqrt := by
    by_contra! h
    have ht : p.sqrt.succ≤55 := by omega
    have := Nat.mul_le_mul ht ht
    omega
  obtain ⟨d,ht⟩ := shifts3 ⟨p%72,by omega⟩ ⟨p.sqrt%72, by omega⟩ (by dsimp;omega)
  dsimp only at ht
  let u := p.sqrt-d.val
  let v := 72+p.sqrt%72-d.val
  have h3 : u^2 ≤ p := by
    have hu : u≤p.sqrt := Nat.sub_le _ _
    exact le_trans (by rw [sq];exact Nat.mul_le_mul hu hu) h1
  have h4 : 2*p<3*u^2 := by
    have hl : p.sqrt.succ ≤ u+10 := by unfold u;omega
    have hh := lt_of_lt_of_le h2 (Nat.mul_le_mul hl hl)
    nlinarith only [hh,show 46≤u by unfold u;omega]
  have he : u^2%72=v^2%72 := by
    rw [Nat.pow_mod u,show u%72=v%72 by dsimp [u,v];omega,← Nat.pow_mod]
  have hv : v^2≤20736 := by
    have := Nat.pow_le_pow_left (show v≤144 by dsimp [v];omega) 2
    omega
  have heq : (p-u^2)%72=(p%72+20736-v^2)%72 := by omega
  refine ⟨u,p-u^2,by omega,by omega,?_⟩
  change (p%72+20736-v^2)%4≠0 ∧ (p%72+20736-v^2)%8≠7 ∧
    (p%72+20736-v^2)%3=0 ∧ (p%72+20736-v^2)%9≠0 at ht
  omega

end Pentagon

namespace Pentagon

theorem sign_to {u x : ℤ} (hu : u%3≠0) (hx : x%3≠0) :
    ∃ v : ℤ, v^2=x^2 ∧ 3 ∣ v-u := by
  by_cases h : x%3=u%3
  · exact ⟨x,rfl,by omega⟩
  exact ⟨-x,neg_sq x,by omega⟩

theorem get_order {p u v w i : ℤ}
    (h : p=i^2+u^2+v^2+w^2) (hv : 3 ∣ v-u) (hw : 3 ∣ w-u)
    (ha : 6*i^2+(u+v-2*w)^2 < 3*p) :
    ∃ i j k u : ℤ, p=i^2+u^2+(u+3*j)^2+(u+3*k)^2 ∧ 2*i^2+3*(j-2*k)^2 < p := by
  obtain ⟨j,hj⟩ := hv
  obtain ⟨k,hk⟩ := hw
  rw [show v=u+3*j by omega,show w=u+3*k by omega] at h ha
  exact ⟨i,j,k,u,h,by linarith⟩

set_option maxRecDepth 16384 in
theorem get3_unit (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hp : 7≤p) (hr : p%6=1) (h43 : p≠43) :
    ∃ i j k u : ℤ, (p:ℤ)=i^2+u^2+(u+3*j)^2+(u+3*k)^2 ∧
      2*i^2+3*(j-2*k)^2 < (p:ℤ) := by
  by_cases hb : p<3025
  · have tab : ∀ l : Fin 504, 0<l.val → l.val≠7 →
        let t := 0xd4d285d4b2c2c9124bd51448d4d281d0c285d4e282d4f2c8d0b2c5c8c242d4c2c1d0e287d50308d4d2c4c8d245d4d2c2d4c304d0f284d4e2c1d4d348d0d2c7d4f348d4f305d0c307d4d301d0f30ac8f241d4d344d4e345d0e2c4d4f385d4f342d0f2c1d4f3c2d4e382d0d304c50241d0d302c8f2cbc90285d0d345d0e301c8d2c7d10344d0d341c8e2c8bce241d0e342c4e284d0f384c8d2c1c8d308d0f3c1c8e2c4c8f2c5bd33d4c5234dc902c2bcd281c8d304c4c304b90242c8d347c8e305bce284c90305c8d345bd53cec4d305c8f302bd1285c91408c4d301bcd2c4c8f345c8e342bce2c7c90342c8f341bcf2c8c50304c8e381bcd307c8f382c4e345bcd34ac8f3c1c51344bd02c5c4f344c4f387bd12c2c50341b9330abd234bc51444c50384bd3348c4f381c4f3c4bcf305c4f3c2c503c1bd34c8bcf301b9440dbd0302bd1348b0f2c5b90307bce341b8f304bd2388bcf344b93347bcf342bce384b90301bd0341bcf3c8b112c1bd13c8bd1385b9138abcf381ad12c4b8f341bcf3c4bd03c5b90342bd1405bd13c2b1134bbd1442bd0402b8f382b0f347a512c4b8f3c5b90381ad0304b923c4b8f3c1ad334ab0f341b903c2ad1301b91404b11345acf344b91441b12342ace384b0f384ad0345a5744eb0f3c7b10385ad0341b12385b0f3c5ad1342a52302b11382acf381b13488ad1387ad13cab113c5b103c2ad0382b123c2b113c1acf3c2a4f385b10401ad03c5b11402ad4447ad33c4b11441ad13c4ad1407a14344ad23c1a553c8a50382ad34c4ad2404a4f3c2ad1401ad1444a51381ad1442ad2441a533c8952347a11384a503c1992342a54408a513c4993341a513c2a50404995388a523c1a51448954341a53448a53405991382a51401a123c49933cba51444a52445992381a53485a53442952384a534c2a524829943c8a11445a124019913c1a14444a114419923c49933c5a12442950404a134849523c5991404a134c19553c49914479924059514059944059914459514489514019934029534079955088173cb8d144a9934459924429544049944429934419554ca9524459924819564c79934828133c59534449934c18924059544418d14428914459555449544848944079534819534c48153c19534c29544c18954048d64888d34448934478d34428d24848924878d44418d34c881544b8d54c88d54858944448d34818944428954418d34c48d44c58934848d55058d54c28134418d55428d45028944818154458964c48934c18164427544478944c27d44418955048134c78144858955418164858134c57534ca7d54878154827564458175887d44827574428154c58144c27584cb8164c28154c17594c87d85478145017554858155027d55077596488155417154847564827d75c47d65047174847d55017d55447585087d55427d65417554c275450471750a7564c17555487154c17575487575057164c27555016554c46954c17555447565457155027575857575427155457575c27565827185447155416574c269554771654265550171758469554565754a7175c16975026565026996086585046555426975456965426565456985426975416595445d75016965816575876975826585415985016975c16596446585845d75446575816575c45d65846575c26585c15d75c85175415d95c85d95855185445d75815975844d85415d75c45d85c55175845d96055d95c25175c75d96425d860251a5855175c55985c24d85825996044da58451b6885996414db64a5195c55185c24dc64751a5c25195c14d95c44d96075186014da5c15196023995c14db6c451964141a5c44d96014d964441b5c14d96424da64141960445960141960239964745964445a64541a60145b68545b64241964145b6c245a68241a64235a64541b68439b64539a64241b6c139c64239b6412db64235c64139a6812dc64139b68235c6842dd6c839b6c135b6c42db68135b6c235c6c12db6c42dc6c529e6c42dd7052dd6c221d6c52dd7422dc70229d70421d6c116174229d74121c7011de70421d7021dd7011dd74421d7411dd7421de74115f74200000015f7c215e78209f78211f7c105f7c209f7c1000000 >>> (24*l.val)
        let i : ℤ := ↑(t%64)
        let j : ℤ := (↑((t >>> 6)%64):ℤ)-32
        let k : ℤ := (↑((t >>> 12)%64):ℤ)-32
        let u : ℤ := ↑((t >>> 18)%64)
        (↑(6*l.val+1:ℕ):ℤ)=i^2+u^2+(u+3*j)^2+(u+3*k)^2 ∧
          2*i^2+3*(j-2*k)^2 < (↑(6*l.val+1:ℕ):ℤ) := by decide +kernel
    have ht := tab ⟨p/6,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    dsimp only at ht
    rw [show 6*(p/6)+1=p by omega] at ht
    exact ⟨_,_,_,_,ht⟩
  obtain ⟨u,r,he,ha,h4,h7,h3,h9⟩ := cut3_unit (by omega) hr
  obtain ⟨i,b,c,h⟩ := short_legendre leg h4 h7
  have hu : (p:ℤ)=(u:ℤ)^2+r := by exact_mod_cast he
  have hn : (u:ℤ)%3≠0 := by have := square3 u;omega
  have h0 : b%3≠0 ∧ c%3≠0 := by
    have hh : (b%3≠0 ∧ c%3≠0) ∨ (3 ∣ i ∧ 3 ∣ b ∧ 3 ∣ c) := by
      have := square3 i
      have := square3 b
      have := square3 c
      omega
    rcases hh with hh|⟨⟨t,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
    · exact hh
    have hz : 9*(t^2+j^2+k^2)=(r:ℤ) := by linarith
    omega
  obtain ⟨v,ev,hv⟩ := sign_to hn h0.1
  obtain ⟨w,ew,hw⟩ := sign_to hn h0.2
  have eq : (p:ℤ)=i^2+(u:ℤ)^2+v^2+w^2 := by linarith
  have ha' : 2*(r:ℤ)<(u:ℤ)^2 := by exact_mod_cast ha
  by_cases he' : 6*i^2+((u:ℤ)+v-2*w)^2 < 3*p
  · exact get_order eq hv hw he'
  apply get_order (i:=i) (by linarith) hw hv
  nlinarith only [hu,eq,ha',he',sq_nonneg v,sq_nonneg w,
    sq_nonneg ((u:ℤ)+v+w),sq_nonneg (v+w)]

theorem multiplier3 (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hl : 5≤p) (hr : p%6=5 ∨ p%6=1) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+18*Z^2=(p:ℤ)^2*(x^2+3*y^2+18*z^2) ∧
      0<X+3*Y ∧ 3 ∣ X+(p:ℤ)*x := by
  intro x y z hx
  by_cases h : p=5
  · subst p
    refine ⟨-2*x-3*|y|+18*|z|,x+4*|y|+6*|z|,x-|y|+|z|,?_,?_,?_⟩
    · push_cast
      linear_combination 75*(sq_abs y)+450*(sq_abs z)
    · have := abs_nonneg y
      have := abs_nonneg z
      omega
    · omega
  have hh : ∃ X Y Z : ℤ, X^2+3*Y^2+18*Z^2=(p:ℤ)^2*(x^2+3*y^2+18*z^2) ∧
      0<X ∧ 3 ∣ X+(p:ℤ)*x := by
    rcases hr with hr|hr
    · obtain ⟨i,j,w,u,he,ha⟩ := get3 leg (by omega) hr
      exact scale3 he ha x y z hx
    by_cases ho : p=43
    · subst p
      refine scaled_row 18 43 11 72 0 (by decide) (by decide) (by decide) (by decide)
        ?_ x y z hx
      intro X Y Z
      exact ⟨24*X-11*Y,43*Z,by ring⟩
    obtain ⟨i,j,k,u,he,ha⟩ := get3_unit leg (by omega) hr ho
    exact scale3_unit he ha x y z hx
  obtain ⟨X,Y,Z,he,ha,hd⟩ := hh
  exact ⟨X,|Y|,Z,by rw [sq_abs];exact he,by have := abs_nonneg Y;omega,hd⟩

end Pentagon

/-! ## Turning the lifted points into nonnegative indices -/

namespace Pentagon

theorem plus_form {n c : ℕ} {x y z : ℤ} (h : x^2+3*y^2+6*(c:ℤ)*z^2=6*(n:ℤ)+1)
    (hx : 0<x+3*y) (hr : x%3=1) :
    ∃ t j k : ℕ, n=t*(t+1)/2+c*j^2+k*(3*k+1)/2 := by
  have ht : 6*(c:ℤ)*z^2 = 6*((c:ℤ)*z^2) := by ring
  have hp : x%2 ≠ y%2 := by
    have := square4 x
    have := square4 y
    omega
  let t := (x-y).natAbs / 2
  let k := ((x+3*y-1)/6).toNat
  have hv : x+3*y=6*(k:ℤ)+1 := by unfold k;omega
  have hu : abs (x-y)=2*(t:ℤ)+1 := by unfold t; rw [← Int.natCast_natAbs];omega
  refine ⟨t,z.natAbs,k,?_⟩
  have he : (6*(k:ℤ)+1)^2+3*(2*(t:ℤ)+1)^2+24*c*(z.natAbs:ℤ)^2=24*n+4 := by
    rw [← hu,← hv,Int.natCast_natAbs,sq_abs,sq_abs]
    linear_combination 4*h
  have h1 : (t:ℤ)*(t+1)+2*((c:ℤ)*(z.natAbs:ℤ)^2)+(k:ℤ)*(3*k+1)=2*n := by linarith
  have h2 : t*(t+1)+2*(c*z.natAbs^2)+k*(3*k+1)=2*n := by exact_mod_cast h1
  have := triangular t
  omega

theorem lifted {c : ℕ} (k : ℤ) (hk : k=6*(c:ℤ))
    (seed : ∀ {m : ℕ}, m%6=1 → ∃ x y z : ℤ, x^2+3*y^2+k*z^2=m ∧ 0<x)
    (turn : ∀ {p : ℕ}, 5≤p → p%6=5 ∨ p%6=1 → ∀ x y z : ℤ, 0<x →
      ∃ X Y Z : ℤ, X^2+3*Y^2+k*Z^2=(p:ℤ)^2*(x^2+3*y^2+k*z^2) ∧
      0<X+3*Y ∧ 3 ∣ X+(p:ℤ)*x)
    {n : ℕ} (hs : ¬Squarefree (6*n+1)) :
    ∃ x y z : ℕ, n=x*(x+1)/2+c*y^2+z*(3*z+1)/2 := by
  obtain ⟨p,m,_,hp,ho,ht,hm,he⟩ := prime_factor (by omega) hs
  obtain ⟨x,y,z,hq,hx⟩ := seed hm
  have h0 : (p:ℤ)^2*(x^2+3*y^2+k*z^2)=6*(n:ℤ)+1 := by
    rw [hq,sq]
    exact_mod_cast he.symm
  have h : ((p:ℤ)*x)^2+3*((p:ℤ)*y)^2+k*((p:ℤ)*z)^2=6*(n:ℤ)+1 := by
    linear_combination h0
  have h3 : ((p:ℤ)*x)%3≠0 := by
    have := square3 ((p:ℤ)*x)
    have hd : 3 ∣ k*((p:ℤ)*z)^2 := by
      refine ⟨2*c*((p:ℤ)*z)^2,?_⟩
      rw [hk];ring
    omega
  by_cases hr : ((p:ℤ)*x)%3=1
  · apply plus_form (x:=p*x) (y:=|(p:ℤ)*y|) (z:=p*z) _ _ hr
    · rw [← hk,sq_abs];exact h
    · have := mul_pos (show (0:ℤ)<p by omega) hx
      have := abs_nonneg ((p:ℤ)*y)
      omega
  obtain ⟨X,Y,Z,eq,ha,hd⟩ := turn hp (by omega) x y z hx
  exact plus_form (x:=X) (y:=Y) (z:=Z) (by rw [← hk,eq,h0]) ha (by omega)

theorem repeated_other {n c : ℕ} (hs : ¬Squarefree (6*n+1))
    (hc : c=2 ∨ c=3) :
    ∃ x y z : ℕ, n=x*(x+1)/2+c*y^2+z*(3*z+1)/2 := by
  rcases hc with rfl|rfl
  · refine lifted 12 (by decide) form2 ?_ hs
    intro p hp hr x y z hx
    obtain ⟨X,Y,Z,h,ha,hd⟩ := multiplier2 hp hr x y z hx
    exact ⟨X,|Y|,Z,by rw [sq_abs];exact h,by have := abs_nonneg Y;omega,hd⟩
  · exact lifted 18 (by decide) (form3 PentaSeed.three_squares)
      (multiplier3 PentaSeed.three_squares) hs

end Pentagon

/-! ## Finite range

For c in 2, 3, 4 the mask A encodes sums of a triangular and a second
pentagonal number. For residue r at row l, bit t of B witnesses the target c((b+l)²+t)+r
with a middle index at most b+l. Each residue modulo c is checked independently,
so the shift to the next row is the gap between consecutive squares. Intersecting with A at that
new row witnesses a second representation with a different middle index.
D stores these certificates.
All numerical checks use Lean kernel reduction.
-/

namespace PentaFinite
open OMA.S_oeis_a254661

/- A direct count in a common box, using the method of the second reduction. -/
set_option maxHeartbeats 6000000 in
theorem initial {n : ℕ} (hn : n<196) : 0 < a n ∧
    (a n=1 ↔ n ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ)) := by
  let f := fun t : ℕ × ℕ × ℕ =>
    t.1*(t.1+1)/2+(2*t.2.1)^2+t.2.2*(3*t.2.2+1)/2
  have eq : a n = ((Finset.range 20 ×ˢ Finset.range 7 ×ˢ Finset.range 12).filter
      (fun t => f t = n)).card := by
    unfold a
    congr 1
    ext ⟨x,y,z⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,f]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨⟨?_,?_,?_⟩,h⟩
      · by_contra! h'
        have : 20*21≤x*(x+1) := Nat.mul_le_mul h' (by omega)
        omega
      · by_contra! h'
        have : (2*7)^2≤(2*y)^2 := Nat.pow_le_pow_left (by omega) _
        omega
      · by_contra! h'
        have : 12*37≤z*(3*z+1) := Nat.mul_le_mul h' (by omega)
        omega
    · rintro ⟨_,h⟩
      have ht : 2*x≤x*(x+1) := by cases x <;> nlinarith
      have hy : y≤(2*y)^2 := by nlinarith
      have hz : 2*z≤z*(3*z+1) := by cases z <;> nlinarith
      exact ⟨by omega,h⟩
  have tab : ∀ u : Fin 196,
      let v := ((Finset.range 20 ×ˢ Finset.range 7 ×ˢ Finset.range 12).filter
        (fun t => f t = u.val)).card
      u.val ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ) → v=1 := by
    unfold f
    decide +kernel
  by_cases h : n ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ)
  · have he := tab ⟨n,hn⟩ h
    rw [eq,he]
    exact ⟨Nat.zero_lt_one,iff_of_true rfl h⟩
  have cert : ∀ u : Fin 196, u.val ∉ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ) →
      let w := 0x3c8a28a62b22b03982a61b21a60b20b029800710c9000b015c2b00789a454c55c174d5c09667a384b1c8869a444c47a22c78856a67a1a437a0a064c3032929884a422ab4c2964a414c1a408834c03c4a245a79636a48829282c59628818678806a3961a229602c4a033c1a213c0a20a026a12c36a01c4a015a5a000c42c201146d1c32c17842c05a40c36871c274a9430c21c15a31c09420c17820c05a29417819405a17809245a064b8627491a88468619238604892a738a76644d9224a39036849213a59204a29022a67654a19014a09008263a43896821a67648436813a368030e44c7638424873a22a48413a18408053a08247612a37605681a41894868232a26487271a32a18222a00a38035818215808208021a17261a00a18010a080066374346870662856666274202d50a66174166074028670572448146748062738426964570472328556408638354772264470338272128472070238156238060670156170064256000042928264114a640183281624280447083000182507463082181544180462081622080603461621460364620309602525542265601541600229540328505524362165264444361065360504523029263164443406522503262442521261520441260063440162501424500062161245160343061423060000207325342244422403341421340305420243402206144126401242400304323143241106240043322303142000321141320302140223041301040005300024222000203123221000220023202000122103201121200003120102021000020002101000100000001000000 >>> (24*u.val)
      let a := (w%32,(w >>> 5)%8,(w >>> 8)%16)
      let b := ((w >>> 12)%32,(w >>> 17)%8,(w >>> 20)%16)
      f a=u.val ∧ f b=u.val ∧ a≠b := by
    unfold f
    decide +kernel
  have mem {t : ℕ × ℕ × ℕ} (he : f t=n) :
      t ∈ ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
        (fun t => f t = n)) := by
    refine Finset.mem_filter.mpr ⟨?_,he⟩
    obtain ⟨x,y,z⟩ := t
    simp only [Finset.mem_product,Finset.mem_range]
    dsimp [f] at he
    have ht : 2*x≤x*(x+1) := by cases x <;> nlinarith
    have hy : y≤(2*y)^2 := by nlinarith
    have hz : 2*z≤z*(3*z+1) := by cases z <;> nlinarith
    omega
  have two : 1 < a n := by
    obtain ⟨ha,hb,ne⟩ := cert ⟨n,hn⟩ h
    exact Finset.one_lt_card.mpr ⟨_,mem ha,_,mem hb,ne⟩
  exact ⟨by omega,iff_of_false (by omega) h⟩

end PentaFinite

namespace PentaFinite
open OMA.S_oeis_a254661

set_option maxHeartbeats 1800000 in
theorem streak {two : Bool} {c b k i x j d r : ℕ} (onlyFour : two → c=4) (pos : 0<c) :
    let tri := fun t : ℕ => t*(t+1)/2
    let pen := fun z : ℕ => z*(3*z+1)/2
    let width := fun y : ℕ => 2*y+1
    let low := fun r : ℕ => (1 <<< r) - 1
    let T : ℕ → ℕ → ℕ := fun u => Nat.rec 0 (fun l t =>
      if tri l%c=u then t ||| (1 <<< (tri l/c)) else t)
    let select := fun u : ℕ => if u=0 then T 0 (x+1) else if u=1 then T 1 (x+1)
      else if u=2 then T 2 (x+1) else if u=3 then T 3 (x+1) else T u (x+1)
    let residue := fun l : ℕ => (c+r-pen l%c)%c
    let delta := fun l : ℕ => (pen l+residue l-r)/c
    let P : ℕ → ℕ := Nat.rec 0 (fun l t =>
      if pen l+residue l=c*delta l+r
      then t ||| (select (residue l) <<< delta l) else t)
    let A := P (j+1) &&& low ((d+c-1)/c)
    let B : ℕ → ℕ := Nat.rec A (fun r t => A ||| (t >>> width (b+r)))
    let D : ℕ → ℕ := Nat.rec 0 (fun r t =>
      (t >>> width (b+r)) ||| (A &&& (B r >>> width (b+r))))
    let ok : ℕ → Bool := Nat.rec true (fun r h =>
      let w := low (width (b+r))
      (decide (r<k) || (w &&& (if two then D r else B r)) == w) && h)
    ok i → ∀ n : ℕ, c*(b+k)^2≤n → n<c*(b+i)^2 → n%c=r →
      if two then 1<a n else ∃ t y z : ℕ, n=t*(t+1)/2+c*y^2+z*(3*z+1)/2 := by
  intro tri pen width low T select residue delta P A B D ok
  let hit := fun n y : ℕ => ∃ t z, tri t+c*y^2+pen z=n
  have ts (u l n : ℕ) (h : (T u l).testBit n) : ∃ t, tri t=c*n+u := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show T u (l+1)=(if tri l%c=u then T u l ||| (1 <<< (tri l/c))
        else T u l) from rfl] at h
      split at h
      next hv =>
        rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · exact ih h
        · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
            Nat.testBit_one_eq_true_iff_self_eq_zero] at h
          exact ⟨l,by rw [show n=tri l/c by omega,← hv,Nat.div_add_mod]⟩
      next => exact ih h
  have choose (u : ℕ) : select u=T u (x+1) := by
    unfold select
    split_ifs <;> first | rfl | (subst u;rfl)
  have ps (l n : ℕ) (h : (P l).testBit n) : ∃ t z, tri t+pen z=c*n+r := by
    induction l with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show P (l+1)=(if pen l+residue l=c*delta l+r then
        P l ||| (select (residue l) <<< delta l) else P l) from rfl] at h
      split at h
      next hv =>
        rw [Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        · exact ih h
        rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,choose] at h
        obtain ⟨t,ht⟩ := ts (residue l) (x+1) (n-delta l) h.2
        refine ⟨t,l,?_⟩
        have he : c*(n-delta l)+c*delta l=c*n := by
          rw [← Nat.mul_add,Nat.sub_add_cancel h.1]
        omega
      next => exact ih h
  have pa {n : ℕ} (h : A.testBit n) (y : ℕ) : hit (c*(y^2+n)+r) y := by
    rw [show A=P (j+1) &&& low ((d+c-1)/c) from rfl,
      Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨t,z,he⟩ := ps (j+1) n h.1
    exact ⟨t,z,by rw [Nat.mul_add];omega⟩
  have jump (y n : ℕ) : c*(y^2+(width y+n))+r=c*((y+1)^2+n)+r := by
    unfold width;ring
  have pb {l n : ℕ} (h : (B l).testBit n) : ∃ y ≤ b+l, hit (c*((b+l)^2+n)+r) y := by
    induction l generalizing n with
    | zero => exact ⟨b,le_rfl,pa h b⟩
    | succ l ih =>
      rw [show B (l+1)=A ||| (B l >>> width (b+l)) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · exact ⟨_,le_rfl,pa h _⟩
      · obtain ⟨y,hy,e⟩ := ih h
        rw [jump] at e
        exact ⟨y,by omega,e⟩
  have pd {l n : ℕ} (h : (D l).testBit n) :
      ∃ y y' : ℕ, y<y' ∧ hit (c*((b+l)^2+n)+r) y ∧ hit (c*((b+l)^2+n)+r) y' := by
    induction l generalizing n with
    | zero => change Nat.testBit 0 n at h;simp at h
    | succ l ih =>
      rw [show D (l+1)=(D l >>> width (b+l)) ||| (A &&& (B l >>> width (b+l))) from rfl,
        Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,
        Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
      rcases h with h|h
      · have e := ih h
        rw [jump] at e
        exact e
      · obtain ⟨y,hy,e⟩ := pb h.2
        rw [jump] at e
        exact ⟨y,b+l+1,by omega,e,pa h.1 _⟩
  have count {n : ℕ} {y : ℕ} (hc : c=4) (e : hit n y) :
      ∃ t z, (t,y,z) ∈ ((Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ
        Finset.range (n+1)).filter fun r =>
          r.1*(r.1+1)/2+(2*r.2.1)^2+r.2.2*(3*r.2.2+1)/2=n) := by
    obtain ⟨t,z,h⟩ := e
    unfold tri pen at h
    rw [hc,show 4*y^2=(2*y)^2 by ring] at h
    have ht : 2*t≤t*(t+1) := by cases t <;> nlinarith
    have hy : y≤(2*y)^2 := by nlinarith
    have hz : 2*z≤z*(3*z+1) := by cases z <;> nlinarith
    exact ⟨t,z,Finset.mem_filter.mpr ⟨by
      simp only [Finset.mem_product,Finset.mem_range];omega,h⟩⟩
  intro hc
  induction i with
  | zero =>
    intro n hn he hr
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show b+0≤b+k by omega) 2)
    omega
  | succ i ih =>
    rw [show ok (i+1)=((decide (i<k) ||
        (low (width (b+i)) &&& (if two then D i else B i)) == low (width (b+i))) && ok i)
        from rfl,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    intro n hn he hr
    by_cases hi : n<c*(b+i)^2
    · exact ih hc.2 n hn hi hr
    have hk : ¬i<k := by
      intro g
      have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show b+(i+1)≤b+k by omega) 2)
      omega
    have hlo : (b+i)^2≤n/c := by
      rw [Nat.le_div_iff_mul_le pos,mul_comm]
      omega
    have hhi : n/c<(b+i+1)^2 := by
      rw [Nat.div_lt_iff_lt_mul pos,mul_comm]
      rw [← Nat.add_assoc] at he
      exact he
    let s := n/c-(b+i)^2
    have ht : s < width (b+i) := by
      have hw : (b+i+1)^2=(b+i)^2+width (b+i) := by unfold width;ring
      unfold s
      omega
    have low_bit : (low (width (b+i))).testBit s = true := by
      rw [show low (width (b+i))=(1 <<< width (b+i))-1 from rfl,
        Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true ht
    have eq := congrArg (fun u : ℕ => u.testBit s) (hc.1.resolve_left hk)
    simp only [Nat.testBit_and,low_bit,Bool.true_and] at eq
    have hn' : n=c*((b+i)^2+s)+r := by
      rw [show (b+i)^2+s=n/c by unfold s;omega,← hr,Nat.div_add_mod]
    rw [hn']
    split
    next ht =>
      rw [if_pos ht] at eq
      obtain ⟨y,z,hy,h1,h2⟩ := pd eq
      obtain ⟨a,b,ea⟩ := count (onlyFour ht) h1
      obtain ⟨f,g,ef⟩ := count (onlyFour ht) h2
      refine Finset.one_lt_card.mpr ⟨(a,y,b),ea,(f,z,g),ef,?_⟩
      exact fun h => hy.ne (congrArg (fun m : ℕ × ℕ × ℕ => m.2.1) h)
    next ht =>
      rw [if_neg ht] at eq
      obtain ⟨y,_,t,z,h⟩ := pb eq
      exact ⟨t,y,z,h.symm⟩

end PentaFinite

namespace PentaFinite
open OMA.S_oeis_a254661

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000000 in
theorem certified : ∀ n : ℕ, n≤1000000000 →
    (196≤n → 1<a n) ∧ (∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2) ∧
      (∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2) := by
  have b4_0 : ∀ n : ℕ, 196≤n → n<12348196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=0) (k:=7) (i:=1757)
        (x:=933) (j:=540) (d:=434531) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_1 : ∀ n : ℕ, 12348196≤n → n<49196196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=1707) (k:=50) (i:=1800)
        (x:=1010) (j:=842) (d:=1289137) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_2 : ∀ n : ℕ, 49196196≤n → n<110544196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=3465) (k:=42) (i:=1792)
        (x:=1837) (j:=1062) (d:=1686216) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_3 : ∀ n : ℕ, 110544196≤n → n<150405696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=5201) (k:=56) (i:=931)
        (x:=1146) (j:=1273) (d:=2713777) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_4 : ∀ n : ℕ, 150405696≤n → n<196392196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=6074) (k:=58) (i:=933)
        (x:=1345) (j:=1494) (d:=3121688) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_5 : ∀ n : ℕ, 196392196≤n → n<248503696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=6954) (k:=53) (i:=928)
        (x:=1598) (j:=1332) (d:=3111366) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_6 : ∀ n : ℕ, 248503696≤n → n<306740196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=7821) (k:=61) (i:=936)
        (x:=1708) (j:=1642) (d:=4044844) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_7 : ∀ n : ℕ, 306740196≤n → n<371101696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=8698) (k:=59) (i:=934)
        (x:=1522) (j:=1691) (d:=4355404) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_8 : ∀ n : ℕ, 371101696≤n → n<405539044 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=9583) (k:=49) (i:=486)
        (x:=1837) (j:=1531) (d:=3800528) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_9 : ∀ n : ℕ, 405539044≤n → n<441588196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=10016) (k:=53) (i:=491)
        (x:=1778) (j:=1710) (d:=4397453) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_10 : ∀ n : ℕ, 441588196≤n → n<479084544 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=10452) (k:=55) (i:=492)
        (x:=1872) (j:=1560) (d:=4695363) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_11 : ∀ n : ℕ, 479084544≤n → n<518199696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=10897) (k:=47) (i:=485)
        (x:=1957) (j:=1631) (d:=4268806) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_12 : ∀ n : ℕ, 518199696≤n → n<558755044 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=11332) (k:=50) (i:=487)
        (x:=1888) (j:=1815) (d:=4660968) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_13 : ∀ n : ℕ, 558755044≤n → n<600936196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=11767) (k:=52) (i:=490)
        (x:=2105) (j:=1754) (d:=5046617) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_14 : ∀ n : ℕ, 600936196≤n → n<644550544 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=12205) (k:=52) (i:=489)
        (x:=2210) (j:=1842) (d:=5252734) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_15 : ∀ n : ℕ, 644550544≤n → n<666982276 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=12636) (k:=58) (i:=277)
        (x:=2092) (j:=1743) (d:=6052774) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_16 : ∀ n : ℕ, 666982276≤n → n<689797696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=12865) (k:=48) (i:=267)
        (x:=2329) (j:=1941) (d:=5064049) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_17 : ∀ n : ℕ, 689797696≤n → n<712890000 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=13082) (k:=50) (i:=268)
        (x:=2026) (j:=1688) (d:=5323748) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_18 : ∀ n : ℕ, 712890000≤n → n<736471044 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=13291) (k:=59) (i:=278)
        (x:=1859) (j:=2066) (d:=6431505) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_19 : ∀ n : ℕ, 736471044≤n → n<760435776 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=13505) (k:=64) (i:=283)
        (x:=1770) (j:=1967) (d:=7049378) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_20 : ∀ n : ℕ, 760435776≤n → n<784784196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=13724) (k:=64) (i:=283)
        (x:=1672) (j:=2143) (d:=7194455) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_21 : ∀ n : ℕ, 784784196≤n → n<809402500 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=13948) (k:=59) (i:=277)
        (x:=1778) (j:=1975) (d:=6769507) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_22 : ∀ n : ℕ, 809402500≤n → n<834516544 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=14161) (k:=64) (i:=283)
        (x:=1843) (j:=2048) (d:=7421880) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_23 : ∀ n : ℕ, 834516544≤n → n<860014276 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=14388) (k:=56) (i:=275)
        (x:=2231) (j:=1859) (d:=6595491) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_24 : ∀ n : ℕ, 860014276≤n → n<885895696 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=14612) (k:=51) (i:=270)
        (x:=2080) (j:=2000) (d:=5992482) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_25 : ∀ n : ℕ, 885895696≤n → n<912040000 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=14827) (k:=55) (i:=273)
        (x:=2001) (j:=1924) (d:=6744788) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_26 : ∀ n : ℕ, 912040000≤n → n<925254724 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=15026) (k:=74) (i:=183)
        (x:=1989) (j:=2210) (d:=9002617) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_27 : ∀ n : ℕ, 925254724≤n → n<938687044 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=15166) (k:=43) (i:=153)
        (x:=2273) (j:=1894) (d:=5350005) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_28 : ∀ n : ℕ, 938687044≤n → n<965717776 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=15264) (k:=55) (i:=274)
        (x:=2143) (j:=2061) (d:=6822423) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_29 : ∀ n : ℕ, 965717776≤n → n<993132196 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=15477) (k:=61) (i:=280)
        (x:=2114) (j:=2033) (d:=7651755) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b4_30 : ∀ n : ℕ, 993132196≤n → n<1000077376 → 1<a n := by
    intro n hl hu
    have split : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases split with ht|ht|ht|ht <;>
      exact streak (two:=true) (c:=4) (b:=15700) (k:=57) (i:=112)
        (x:=1948) (j:=2165) (d:=7223433) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_0 : ∀ n : ℕ, 0≤n → n<36750000 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=0) (k:=0) (i:=3500)
        (x:=762) (j:=635) (d:=655930) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_1 : ∀ n : ℕ, 36750000≤n → n<147000000 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=3465) (k:=35) (i:=3535)
        (x:=1726) (j:=998) (d:=1489108) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_2 : ∀ n : ℕ, 147000000≤n → n<330750000 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=6959) (k:=41) (i:=3541)
        (x:=1512) (j:=1260) (d:=2515031) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_3 : ∀ n : ℕ, 330750000≤n → n<450187500 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=10459) (k:=41) (i:=1791)
        (x:=1432) (j:=1377) (d:=2943526) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_4 : ∀ n : ℕ, 450187500≤n → n<588000000 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=12210) (k:=40) (i:=1790)
        (x:=1841) (j:=1534) (d:=3233349) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_5 : ∀ n : ℕ, 588000000≤n → n<744187500 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=13966) (k:=34) (i:=1784)
        (x:=2516) (j:=1454) (d:=3162716) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_6 : ∀ n : ℕ, 744187500≤n → n<918750000 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=15709) (k:=41) (i:=1791)
        (x:=2045) (j:=1704) (d:=4140759) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b3_7 : ∀ n : ℕ, 918750000≤n → n<1000063692 → ∃ t y z : ℕ, n=t*(t+1)/2+3*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
    rcases split with ht|ht|ht <;>
      exact streak (two:=false) (c:=3) (b:=17454) (k:=46) (i:=804)
        (x:=1896) (j:=1823) (d:=4978496) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_0 : ∀ n : ℕ, 0≤n → n<24500000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=0) (k:=0) (i:=3500)
        (x:=625) (j:=521) (d:=400323) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_1 : ∀ n : ℕ, 24500000≤n → n<98000000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=3462) (k:=38) (i:=3538)
        (x:=998) (j:=832) (d:=904451) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_2 : ∀ n : ℕ, 98000000≤n → n<220500000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=6957) (k:=43) (i:=3543)
        (x:=1208) (j:=1007) (d:=1649030) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_3 : ∀ n : ℕ, 220500000≤n → n<392000000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=10457) (k:=43) (i:=3543)
        (x:=1414) (j:=1178) (d:=2079286) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_4 : ∀ n : ℕ, 392000000≤n → n<612500000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=13959) (k:=41) (i:=3541)
        (x:=1648) (j:=1373) (d:=2744539) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_5 : ∀ n : ℕ, 612500000≤n → n<741125000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=17460) (k:=40) (i:=1790)
        (x:=1800) (j:=1500) (d:=3050311) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_6 : ∀ n : ℕ, 741125000≤n → n<882000000 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=19202) (k:=48) (i:=1798)
        (x:=1600) (j:=1538) (d:=3960351) (by decide) (by decide) (by decide +kernel) n hl hu ht
  have b2_7 : ∀ n : ℕ, 882000000≤n → n<1000028642 → ∃ t y z : ℕ, n=t*(t+1)/2+2*y^2+z*(3*z+1)/2 := by
    intro n hl hu
    have split : n%2=0 ∨ n%2=1 := by omega
    rcases split with ht|ht <;>
      exact streak (two:=false) (c:=2) (b:=20954) (k:=46) (i:=1407)
        (x:=1672) (j:=1608) (d:=4090857) (by decide) (by decide) (by decide +kernel) n hl hu ht
  intro n hn
  refine ⟨?_,?_,?_⟩
  · intro hl
    by_cases h0 : n<12348196
    · exact b4_0 n (by omega) h0
    by_cases h1 : n<49196196
    · exact b4_1 n (by omega) h1
    by_cases h2 : n<110544196
    · exact b4_2 n (by omega) h2
    by_cases h3 : n<150405696
    · exact b4_3 n (by omega) h3
    by_cases h4 : n<196392196
    · exact b4_4 n (by omega) h4
    by_cases h5 : n<248503696
    · exact b4_5 n (by omega) h5
    by_cases h6 : n<306740196
    · exact b4_6 n (by omega) h6
    by_cases h7 : n<371101696
    · exact b4_7 n (by omega) h7
    by_cases h8 : n<405539044
    · exact b4_8 n (by omega) h8
    by_cases h9 : n<441588196
    · exact b4_9 n (by omega) h9
    by_cases h10 : n<479084544
    · exact b4_10 n (by omega) h10
    by_cases h11 : n<518199696
    · exact b4_11 n (by omega) h11
    by_cases h12 : n<558755044
    · exact b4_12 n (by omega) h12
    by_cases h13 : n<600936196
    · exact b4_13 n (by omega) h13
    by_cases h14 : n<644550544
    · exact b4_14 n (by omega) h14
    by_cases h15 : n<666982276
    · exact b4_15 n (by omega) h15
    by_cases h16 : n<689797696
    · exact b4_16 n (by omega) h16
    by_cases h17 : n<712890000
    · exact b4_17 n (by omega) h17
    by_cases h18 : n<736471044
    · exact b4_18 n (by omega) h18
    by_cases h19 : n<760435776
    · exact b4_19 n (by omega) h19
    by_cases h20 : n<784784196
    · exact b4_20 n (by omega) h20
    by_cases h21 : n<809402500
    · exact b4_21 n (by omega) h21
    by_cases h22 : n<834516544
    · exact b4_22 n (by omega) h22
    by_cases h23 : n<860014276
    · exact b4_23 n (by omega) h23
    by_cases h24 : n<885895696
    · exact b4_24 n (by omega) h24
    by_cases h25 : n<912040000
    · exact b4_25 n (by omega) h25
    by_cases h26 : n<925254724
    · exact b4_26 n (by omega) h26
    by_cases h27 : n<938687044
    · exact b4_27 n (by omega) h27
    by_cases h28 : n<965717776
    · exact b4_28 n (by omega) h28
    by_cases h29 : n<993132196
    · exact b4_29 n (by omega) h29
    exact b4_30 n (by omega) (by omega)
  · by_cases h0 : n<24500000
    · exact b2_0 n (by omega) h0
    by_cases h1 : n<98000000
    · exact b2_1 n (by omega) h1
    by_cases h2 : n<220500000
    · exact b2_2 n (by omega) h2
    by_cases h3 : n<392000000
    · exact b2_3 n (by omega) h3
    by_cases h4 : n<612500000
    · exact b2_4 n (by omega) h4
    by_cases h5 : n<741125000
    · exact b2_5 n (by omega) h5
    by_cases h6 : n<882000000
    · exact b2_6 n (by omega) h6
    exact b2_7 n (by omega) (by omega)
  · by_cases h0 : n<36750000
    · exact b3_0 n (by omega) h0
    by_cases h1 : n<147000000
    · exact b3_1 n (by omega) h1
    by_cases h2 : n<330750000
    · exact b3_2 n (by omega) h2
    by_cases h3 : n<450187500
    · exact b3_3 n (by omega) h3
    by_cases h4 : n<588000000
    · exact b3_4 n (by omega) h4
    by_cases h5 : n<744187500
    · exact b3_5 n (by omega) h5
    by_cases h6 : n<918750000
    · exact b3_6 n (by omega) h6
    exact b3_7 n (by omega) (by omega)

end PentaFinite

open OMA.S_oeis_a254661

/-- All three assertions hold in the finite range and on every nonsquarefree N. -/
theorem covered (n : ℕ) (hn : n ≤ 10^9 ∨ ¬Squarefree (6*n+1)) :
    (0 < a n ∧ (a n=1 ↔ n ∈ ({0,1,2,4,9,11,13,20,35,69,75,188} : Finset ℕ))) ∧
    ∀ c ∈ ({2,3} : Finset ℕ), ∃ x y z : ℕ, n=x*(x+1)/2+c*y^2+z*(3*z+1)/2 := by
  by_cases hb : n ≤ 10^9
  · obtain ⟨ha,h2,h3⟩ := PentaFinite.certified n (by omega)
    constructor
    · by_cases hl : n<196
      · exact PentaFinite.initial hl
      have := ha (by omega)
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    · intro c hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl
      · exact h2
      · exact h3
  have hs := hn.resolve_left hb
  constructor
  · have := Pentagon.repeated_factor hs (by omega) (by omega)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    exact Pentagon.repeated_other hs hc

/-- Multiplicity for the squarefree part above one billion. -/
def H1 : Prop := ∀ n : ℕ, 10^9<n → Squarefree (6*n+1) → 1<a n

/-- The coefficient 2 case on the remaining squarefree arguments. -/
def H2 : Prop := ∀ n : ℕ, 10^9<n → Squarefree (6*n+1) →
    ∃ x y z : ℕ, n=x*(x+1)/2+2*y^2+z*(3*z+1)/2

/-- The coefficient 3 case on the remaining squarefree arguments. -/
def H3 : Prop := ∀ n : ℕ, 10^9<n → Squarefree (6*n+1) →
    ∃ x y z : ℕ, n=x*(x+1)/2+3*y^2+z*(3*z+1)/2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254661.main := by
  intro two first second
  refine ⟨?_,?_,?_⟩
  · intro n
    by_cases h : n ≤ 10^9 ∨ ¬Squarefree (6*n+1)
    · exact (covered n h).1.1
    push Not at h
    exact lt_trans Nat.zero_lt_one (two n h.1 h.2)
  · intro n
    by_cases h : n ≤ 10^9 ∨ ¬Squarefree (6*n+1)
    · exact (covered n h).1.2
    push Not at h
    have := two n h.1 h.2
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · intro c hc n
    by_cases h : n ≤ 10^9 ∨ ¬Squarefree (6*n+1)
    · exact (covered n h).2 c hc
    push Not at h
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · exact first n h.1 h.2
    · exact second n h.1 h.2

end OMA.R_oeis_a254661_R3
