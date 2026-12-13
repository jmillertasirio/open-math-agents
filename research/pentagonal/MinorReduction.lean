import OMAReductions.R_oeis_a160325_R1

-- Reduction oeis-a160325.R1.H2.R1 of step oeis-a160325.R1.H2
-- Credit: @jmillertasirio

/-!
# Ordinary pentagonal numbers and the squarefree part of 6n+1

Write F(x,y,z) = x² + 3y² + 24z² and N = 6n+1.
Every such N has an integral representation by F. We prove here that
if N has a repeated prime factor, it has representations with *positive*
first coordinate in each of the two unit classes modulo 3. This suffices
for the required nonnegative index, via the identity

   (x+3y)² + 3(x−y)² + 96z² = 4 F(x,y,z).

To see the key step, write N = p²m and start with F = m. Scaling by p
gives one residue. For the other, use a similitude of multiplier p²
with positive leading coefficient and first row congruent to (−p,0,0)
modulo 3. Signs of y and z ensure positivity.

For p ≥ 3600 take a among six consecutive numbers ending at ⌊√p/3⌋.
A calculation modulo 32 guarantees r = p−9a² is a sum of three squares
of like parity, with 0 ≤ r < 9a². After signs and permutation the first
two roots have sum divisible by 6, so r = 18i²+2j²+d². The explicit
quaternion identity below now gives the desired row. Small multipliers
use checked witnesses and eight individual identities.

The remaining sign problems concern only squarefree N with a seed in
the narrow cone x > 3y+1. H1 singles out those for which −2N is a
nonzero square modulo 5 or 7. These admit extra integral reflections
on a three-square model. H2 treats the remaining residue classes.

Sources
* https://oeis.org/A160325 (Zhi-Wei Sun)
* @wzwzwz9394's 2026-12-12 note on https://lefttosolve.com/p/oeis-a160325
  suggests using a first-row congruence and signs for the p² case.
  The uniform construction here uses only the three-square theorem.
* Legendre's theorem is adapted with attribution below.
-/

namespace OMA.R_oeis_a160325_R1_H2_R1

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

/-! ## From three squares to F -/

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

/-! ## Finding a quaternion with dominant real part -/

namespace Pentagon

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem residues32 :
    ∀ p j : Fin 32, p.val%2=1 → ∃ i : Fin 6,
      let r := (p.val + 65536 - 9*(32+j.val-i.val)^2)%32
      r%8=3 ∨ (r%4=0 ∧ (r/4)%4≠0 ∧ (r/4)%8≠7) := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem cut {p : ℕ} (hp : 3600 ≤ p) (ho : p%2=1) :
    ∃ a r : ℕ, 9*a^2+r=p ∧ r < 9*a^2 ∧
      (r%8=3 ∨ (r%4=0 ∧ (r/4)%4≠0 ∧ (r/4)%8≠7)) := by
  let j := p.sqrt/3
  have hs := Nat.sqrt_le p
  have ht := Nat.lt_succ_sqrt p
  have hj : 20 ≤ j := by
    unfold j
    by_contra! h
    have q : p.sqrt.succ ≤ 60 := by omega
    have := Nat.mul_le_mul q q
    omega
  have ho' : (p%32)%2=1 := by omega
  obtain ⟨i,hi⟩ := residues32 ⟨p%32,by omega⟩ ⟨j%32,by omega⟩ ho'
  dsimp only at hi
  let a := j-i.val
  have ha : 15 ≤ a := by unfold a; omega
  have h1 : 9*a^2 ≤ p := by
    have hle : 3*a ≤ p.sqrt := by unfold a j; omega
    rw [show 9*a^2=3*a*(3*a) by ring]
    exact le_trans (Nat.mul_le_mul hle hle) hs
  have h2 : p < 18*a^2 := by
    have hle : p.sqrt.succ ≤ 3*a+18 := by unfold a j; omega
    apply lt_of_lt_of_le ht
    apply le_trans (Nat.mul_le_mul hle hle)
    nlinarith
  have h3 : a%32 = (32+j%32-i.val)%32 := by unfold a; omega
  have h4 : a^2%32 = (32+j%32-i.val)^2%32 := by
    rw [Nat.pow_mod a, h3, ← Nat.pow_mod]
  have h5 : 9*(32+j%32-i.val)^2 ≤ 65536 := by
    have hle : 32+j%32-i.val ≤ 63 := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  have h6 : (p-9*a^2)%32 = (p%32 + 65536 - 9*(32+j%32-i.val)^2)%32 := by
    clear hi
    omega
  rw [← h6] at hi
  refine ⟨a,p-9*a^2,by omega,by omega,?_⟩
  clear h5 h4 h3 h6 ho' hp ho h1 h2 hs ht ha hj
  omega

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

theorem largeQuat (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ}
    (hp : 3600 ≤ p) (ho : p%2=1) :
    ∃ a i j d : ℤ, 9*a^2+18*i^2+2*j^2+d^2=(p:ℤ) ∧
      d^2+2*j^2 < 9*a^2+18*i^2 := by
  obtain ⟨a,r,he,hb,hr⟩ := cut hp ho
  have hleg : ¬∃ u v : ℕ, r=4^u*(8*v+7) := by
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
  obtain ⟨b,c,d,h⟩ := leg r hleg
  obtain ⟨i,j,d',hq⟩ := takePair (b:=(b:ℤ)) (c:=(c:ℤ)) (d:=(d:ℤ)) (r:=(r:ℤ))
    (by exact_mod_cast h) (by omega)
  have he' : 9*(a:ℤ)^2+r=p := by exact_mod_cast he
  have hb' : (r:ℤ)<9*(a:ℤ)^2 := by exact_mod_cast hb
  refine ⟨a,i,j,d',by linarith,?_⟩
  linarith [sq_nonneg i]

end Pentagon

/-! ## The explicit similitude and the first row -/

namespace Pentagon

theorem swing (b y : ℤ) : ∃ v : ℤ, v^2=y^2 ∧ 0≤b*v := by
  rcases le_or_gt 0 (b*y) with h|h
  · exact ⟨y,rfl,h⟩
  · exact ⟨-y,neg_sq y,by rw [mul_neg]; omega⟩

theorem row (p a b c : ℤ) (ha : 0<a) (ha3 : 3 ∣ a+p) (hb : 3 ∣ b) (hc : 3 ∣ c)
    (h : ∀ x y z : ℤ, ∃ Y Z : ℤ,
      (a*x+b*y+c*z)^2+3*Y^2+24*Z^2=p^2*(x^2+3*y^2+24*z^2)) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+24*Z^2=p^2*(x^2+3*y^2+24*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  intro x y z hx
  obtain ⟨v,hv,hv0⟩ := swing b y
  obtain ⟨w,hw,hw0⟩ := swing c z
  obtain ⟨Y,Z,hq⟩ := h x v w
  refine ⟨a*x+b*v+c*w,Y,Z,by rw [hv,hw] at hq;exact hq,?_,?_⟩
  · have := mul_pos ha hx
    omega
  · rw [show a*x+b*v+c*w+p*x=(a+p)*x+b*v+c*w by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha3 _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)

set_option maxHeartbeats 2400000 in
theorem from_quat {p a i j d : ℤ}
    (hp : 9*a^2+18*i^2+2*j^2+d^2=p) (h : d^2+2*j^2 < 9*a^2+18*i^2) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+24*Z^2=p^2*(x^2+3*y^2+24*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  apply row p (9*a^2-d^2+18*i^2-2*j^2)
    (6*(a*d)-12*(a*j)+12*(d*i)+12*(i*j))
    (24*(a*d)+24*(a*j)-24*(d*i)+48*(i*j))
    (by omega) (by omega) (by omega) (by omega)
  intro x y z
  refine ⟨(-2*a*d-4*a*j-4*d*i+4*i*j)*x+
    (-3*a^2+24*a*i-d^2+6*i^2+2*j^2)*y+
    (24*a^2+24*a*i-8*d*j-48*i^2)*z,
    (-a*d+a*j+d*i+2*i*j)*x+(3*a^2+3*a*i+d*j-6*i^2)*y+
    (3*a^2-24*a*i-d^2-6*i^2+2*j^2)*z,?_⟩
  rw [← hp]
  ring

end Pentagon

/-! ## Small multipliers and assembly of the uniform sign change -/

namespace Pentagon

set_option maxRecDepth 24576 in
set_option maxHeartbeats 20000000 in
theorem smallQuat {p : ℕ} (hp : p < 3600) (hp' : 5 ≤ p) (ho : p%2=1) (hn : p%3≠0)
    (he : ¬(p=5 ∨ p=7 ∨ p=23 ∨ p=25 ∨ p=41 ∨ p=59 ∨ p=67 ∨ p=77)) :
    ∃ a i j d : ℤ, 9*a^2+18*i^2+2*j^2+d^2=(p:ℤ) ∧
      d^2+2*j^2 < 9*a^2+18*i^2 := by
  let book : ℕ := 0x18b0930000004030933080930000001090d30051130000002860d31821130000000890d31811130000001031130041130000000401923020d30000000831133010d30000001001130cd1120000002060d30021130000000801130011130000003830933ce0120000002830d318b01300000040005300a0930000003800933050930000002800d30070d300000040001318a0530000001060d31850d30000002030d33070130000000860d31880930000003830531840d30000002000d33020930000005031513010930000003800530050d30000002060931820d30000005001511810d30000001030d30040d30000002830933c21120000000830d31880530000001000d33040130000002800930020d30000000800d30010d30000001060931850930000002030931870530000000860930080530000001401521840930000002000931870130000004061510080130000003401120050930000002800531820930000002c90d21810930000001030930040930000002030530070130000000830930c81120000001000931840530000002000530020930000000800930010930000003460d20050530000002000131820530000004001511810530000001030530040530000004430921820130000000830531810130000001000530040130000000461120020530000000800530010530000001000130c51120000000461d00020130000000800130010130000001431120c41120000000490d20cb0920000005060d130a1110000001401123041510000000431120c21120000002c30d20c11120000001401d02450d20000000401123021510000002c00d224809200000010c1112440d20000002061510c70d20000002c60920081510000001460d23c40120000002831512420d20000004031112410d200000034009200e0d10000000460d23c20120000001c30d22480520000001061510c50d20000002031513071110000001c00d20c80920000001430d20c40d20000002001512470520000002c009230a0d10000001400d22440920000000430d20c20d20000004060d10c10d20000001460920041510000000400d22420920000002c30522410920000001001512450520000000460920021510000001c30920c80120000001461900c50920000004401500c70520000001c00923011110000001430920c40920000002061112420520000004000d124105200000014009200d0910000000430920c20920000001c30520c10920000001431900c50520000000400920071110000001c00523c11500000001430520c40520000002031110c21900000001c001200a0d10000001400520c40120000000430520c20520000004030910c10520000001400120051110000000400520c20120000000890d10c10120000001031110041110000000400123020d10000000831113010d100000010011118e14f0000002060d10021110000000801110011110000003830912451500000002830d118b01100000040005100a0910000003800913050910000002800d10070d100000040001118a0510000001060d11850d10000002030d13070110000000860d11880910000003830511840d10000002000d13020910000001c31503010910000003800510050d10000002060911820d10000001c01501810d10000001030d10040d10000002830913c70d00000000830d11880510000001000d13040110000002800910020d10000000800d10010d100000010609118509100000020309118705100000008609100805100000038614f1840910000002000911870110000002c311000801100000014c18e0050910000002800511820910000002c01101810910000001030910040910000002030510070110000000830913c10d000000010009118405100000020005100209100000008009100109100000038014f0050510000002000111820510000001c311018105100000010305100405100000028614f1820110000000830511810110000001000510040110000000490d000205100000008005100105100000010001118e0cf00000004311000201100000008001100101100000058308f2450d000000004011018b10f0000002c00d024809000000038610f2440d000000028014f0c70d00000002c609048a04f0000001460d03c401000000020314f2420d000000008614f2410d000000034009018414f0000000460d03c20100000001c30d024805000000038310f0c50d000000044314e18214f0000001c00d00c80900000001430d00c40d000000044014e2470500000002c009048804f0000001400d02440900000000430d00c20d000000008014f0c10d000000014609048508f0000000400d02420900000002c30502410900000003860cf24505000000004609018710f0000001c30900c801000000014018e0c509000000028310f0c70500000001c009018a0cf0000001430900c409000000028010f2420500000002c614e24105000000014009018510f0000000430900c20900000001c30500c10900000003800cf0c505000000004009018b08f0000001c005030808f0000001430500c40500000002860cf18210f0000001c001018110f0000001400500c40100000000430500c205000000008310f0c105000000014001024414e0000000400500c201000000008010f0c101000000038308f3c410e00000004001018b00f00000040004f00a08f00000038008f30508f0000002800cf0070cf00000040000f18a04f0000001060cf1850cf0000002030cf30700f0000000860cf18808f00000038304f1840cf0000002000cf30208f0000002c610e30108f00000038004f0050cf00000020608f1820cf00000040014d1810cf0000001030cf0040cf00000028308f54200e0000000830cf18804f0000001000cf30400f00000028008f0020cf0000000800cf0010cf00000010608f18508f00000020308f18704f00000008608f00804f0000003460ce18408f00000020008f18700f0000005060cd00800f00000014610e00508f00000028004f18208f0000001c90ce18108f00000010308f00408f00000020304f00700f00000008308f24a08e00000010008f18404f00000020004f00208f00000008008f00108f00000014310e00504f00000020000f18204f00000040310d18104f00000010304f00404f00000004310e18200f00000008304f18100f00000010004f00400f00000004010e00204f00000008004f00104f00000010000f2440ce00000020014d00200f00000008000f00100f0000001460ce3c400e00000004618c2420ce0000004060cd2410ce00000034008e00414d0000000460ce3c200e0000001c30ce24804e00000010014d0c50ce00000028610d00214d0000001c00ce0c808e0000001430ce0c40ce00000004318c24704e0000002c008e30110d0000001400ce24408e0000000430ce0c20ce0000004000cd0c10ce00000014608e00d08d0000000400ce24208e0000002c304e24108e00000034014c24504e00000004608e00710d0000001c308e0c800e00000010610d0c508e00000020310d0c704e0000001c008e00a0cd00000014308e0c408e00000020010d24204e00000040308d24104e00000014008e00510d00000004308e0c208e0000001c304e0c108e00000010310d0c504e00000004008e3020cd0000001c004e3010cd00000014304e0c404e0000002060cd00210d0000001c000e00110d00000014004e0c400e00000004304e0c204e00000040004d0c104e00000014000e30508d00000004004e0c200e00000040000d0c100e0000001060cd1850cd00000004000e30700d0000000860cd18808d00000038304d1840cd0000002000cd30208d0000002c90cc30108d00000038004d0050cd00000020608d1820cd0000002c310c1810cd0000001030cd0040cd00000028308d0cb0cc0000000830cd18804d0000001000cd30400d00000028008d0020cd0000000800cd0010cd00000010608d18508d00000020308d18704d00000008608d00804d00000058308b18408d00000020008d18700d0000001c310c00800d0000003430cc00508d00000028004d18208d0000001c010c18108d00000010308d00408d00000020304d00700d00000008308d18a10b00000010008d18404d00000020004d00208d00000008008d00108d00000038310b00504d00000020000d18204d0000002c00cc18104d00000010304d00404d00000004318a18200d00000008304d18100d00000010004d00400d00000028610b00204d00000008004d00104d00000010000d48508b0000000460cc00200d00000008000d00100d0000003860cb0c50cc00000020610b18710b0000001c00cc0c808c0000001430cc0c40cc00000028310b24704c0000002c008c18a0cb0000001400cc24408c0000000430cc0c20cc0000002c014a0c10cc00000014608c18510b0000000400cc24208c0000002c304c24108c0000003800cb24504c00000004608c18b08b0000001c308c0c800c0000001090cb0c508c0000002860cb0c704c0000001c008c18110b00000014308c0c408c0000004c608a24204c00000008310b24104c00000014008c0c414a00000004308c0c208c0000001c304c0c108c00000038308b0c504c00000004008c18b00b0000001c004c00a08b00000014304c0c404c0000002800cb0070cb0000001c000c18a04b00000014004c0c400c00000004304c0c204c0000000860cb0c104c00000014000c1840cb00000004004c0c200c0000002c010a0c100c00000038004b0050cb00000004000c1820cb0000004031091810cb0000001030cb0040cb00000028308b24210a0000000830cb18804b0000001000cb30400b00000028008b0020cb0000000800cb0010cb00000010608b18508b00000020308b18704b00000008608b00804b00000014310a18408b00000020008b18700b0000004060c900800b00000014010a00508b00000028004b18208b0000002c30ca18108b00000010308b00408b00000020304b00700b00000008308b24808a00000010008b18404b00000020004b00208b00000008008b00108b0000001460ca00504b00000020000b18204b0000004000c918104b00000010304b00404b0000000460ca18200b00000008304b18100b00000010004b00400b00000028010900204b00000008004b00104b00000010000b0c40ca00000020310900200b00000008000b00100b0000001400ca24408a0000000430ca0c20ca0000004030890c10ca00000014608a0051090000000400ca24208a0000002c304a24108a00000010310924504a00000004608a3020c90000001c308a0c800a0000001001090c508a0000002060c90c704a0000001c008a00110900000014308a0c408a0000002830c924204a00000040004924104a00000014008a30508900000004308a0c208a0000001c304a0c108a0000001060c90c504a00000004008a3070090000001c004a18808900000014304a0c404a0000002000c93020890000001c000a30108900000014004a0c400a00000004304a0c204a0000001c31080c104a00000014000a0040c900000004004a0c200a0000000830c90c100a0000001000c930400900000004000a0020c90000000800c90010c90000001060891850890000002030891870490000000860890080490000003860c71840890000002000891870090000002c00c80080090000003461060050890000002800491820890000002c60881810890000001030890040890000002030490070090000000830892410c80000001000891840490000002000490020890000000800890010890000003800c70050490000002000091820490000001c00c81810490000001030490040490000002860c71820090000000830491810090000001000490040090000000430c80020490000000800490010490000001000092451060000000400c800200900000008000900100900000038308724504800000004608818b0070000001c30880c80080000003800870c50880000002800c70c70480000001c008818a0470000001430880c40880000002030c72420480000000860c72410480000001400881840c70000000430880c20880000001c30480c10880000003800470c50480000000400881820c70000001c00481810c70000001430480c40480000002830870c21060000001c00081880470000001400480c40080000000430480c20480000000800c70c10480000001400081850870000000400480c20080000000860870c10080000001460c61840870000000400081870070000004030850080070000003400860050870000002800471820870000001c30c61810870000001030870040870000002030470070070000000830870c80860000001000871840470000002000470020870000000800870010870000001400c60050470000002000071820470000001c31041810470000001030470040470000000400c61820070000000830471810070000001000470040070000000460860020470000000800470010470000001000070c50860000002000c50020070000000800070010070000001430860c40860000002060852420460000002c00c42410460000001400860040c50000000430860c20860000001c30460c10860000001000c50c50460000000400860020c50000001c00460010c50000001430460c40460000002030851870450000001c00060080450000001400460c40060000000430460c20460000001c00c40c10460000001400060050850000000400460c20060000002c00840c10060000001030850040850000000400060070050000000830850c10c40000001000851840450000002000450020850000000800850010850000001460c20050450000002000051820450000001c30841810450000001030450040450000002830831820050000000830451810050000001000450040050000002800830020450000000800450010450000001000051850830000000430840020050000000800050010050000001400c20c50440000000400840c20c20000001c00440c10c20000001430440c40440000000400c21820830000001c00041810830000001400440c40040000000430440c20440000000830830c10440000001400041840430000000400440c20040000000800830c10040000001430820050430000000400041820430000001c30801810430000001030430040430000000430821820030000000830431810030000001000430040030000000400820020430000000800430010430000001000030c40420000000430800020030000000800030010030000001400420000000000000430420c20420000000000000c10420000001400020000000000000400420c20020000000830410c1002000000100041000000000000040002002041000000080041001041000000000000000000000000040040002001000000080001001001000000000000000000000000000000
  have h : ∀ k : Fin 3600,
      let r := k.val
      5 ≤ r → r%2=1 → r%3≠0 →
      ¬(r=5 ∨ r=7 ∨ r=23 ∨ r=25 ∨ r=41 ∨ r=59 ∨ r=67 ∨ r=77) →
      let e := book >>> (24*(r/2))
      let a : ℤ := ↑(e%64)
      let i : ℤ := ↑((e >>> 6)%64)
      let j : ℤ := ↑((e >>> 12)%64)
      let d : ℤ := ↑((e >>> 18)%64)
      9*a^2+18*i^2+2*j^2+d^2=(r:ℤ) ∧ d^2+2*j^2 < 9*a^2+18*i^2 := by
    unfold book
    decide +kernel
  exact ⟨_,_,_,_,h ⟨p,hp⟩ hp' ho hn he⟩

theorem flipSign (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {p : ℕ} (hp : 5 ≤ p) (ho : p%2=1) (hn : p%3≠0) :
    ∀ x y z : ℤ, 0<x → ∃ X Y Z : ℤ,
      X^2+3*Y^2+24*Z^2=(p:ℤ)^2*(x^2+3*y^2+24*z^2) ∧ 0<X ∧ 3 ∣ X+p*x := by
  by_cases he : p=5 ∨ p=7 ∨ p=23 ∨ p=25 ∨ p=41 ∨ p=59 ∨ p=67 ∨ p=77
  case neg =>
    have hq : ∃ a i j d : ℤ, 9*a^2+18*i^2+2*j^2+d^2=(p:ℤ) ∧
        d^2+2*j^2 < 9*a^2+18*i^2 := by
      rcases lt_or_ge p 3600 with hl|hl
      · exact smallQuat hl hp ho hn he
      · exact largeQuat leg hl ho
    obtain ⟨a,i,j,d,h1,h2⟩ := hq
    exact from_quat h1 h2
  rcases he with h|h|h|h|h|h|h|h
  · subst p
    apply row 5 1 (0) (24) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((-5)*y),((1)*x+(-1)*z),by ring⟩
  · subst p
    apply row 7 5 (0) (24) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((-7)*y),((1)*x+(-5)*z),by ring⟩
  · subst p
    apply row 23 1 (-36) (-48) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((12)*x+(5)*y+(-24)*z),((2)*x+(-3)*y+(19)*z),by ring⟩
  · subst p
    apply row 25 23 (0) (48) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((-25)*y),((2)*x+(-23)*z),by ring⟩
  · subst p
    apply row 41 25 (24) (-144) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((8)*x+(29)*y+(72)*z),((6)*x+(-9)*y+(13)*z),by ring⟩
  · subst p
    apply row 59 55 (36) (-24) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((12)*x+(-49)*y+(72)*z),((1)*x+(-9)*y+(-53)*z),by ring⟩
  · subst p
    apply row 67 65 (12) (-72) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((4)*x+(43)*y+(144)*z),((3)*x+(-18)*y+(41)*z),by ring⟩
  · subst p
    apply row 77 73 (0) (120) (by decide) (by decide) (by decide) (by decide)
    intro x y z
    exact ⟨((-77)*y),((5)*x+(-73)*z),by ring⟩

end Pentagon

/-! ## Separation, scaling and the ordinary pentagonal index -/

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

theorem separate {n : ℕ} (hn : n%6=1) (hs : ¬Squarefree n) :
    ∃ p m : ℕ, 5 ≤ p ∧ p%2=1 ∧ p%3≠0 ∧ m%6=1 ∧ n = p*p*m := by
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
  exact ⟨p,m,by omega,hr.1,hr.2,hm,he⟩

theorem both (leg : ∀ r : ℕ, (¬∃ u v : ℕ, r=4^u*(8*v+7)) →
    ∃ x y z : ℕ, x^2+y^2+z^2=r) {n : ℕ} (hn : n%6=1) (hs : ¬Squarefree n)
    {r : ℤ} (hr : r=1 ∨ r=2) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=n ∧ 0<x ∧ x%3=r := by
  obtain ⟨p,m,hp,ho,h3,hm,he⟩ := separate hn hs
  obtain ⟨x,y,z,hq,hx⟩ := forms leg hm
  have h0 : ((p:ℤ)*x)^2+3*((p:ℤ)*y)^2+24*((p:ℤ)*z)^2=n := by
    rw [he]
    push_cast
    linear_combination (p:ℤ)^2*hq
  have hh : ((p:ℤ)*x)%3≠0 := by
    have ht := square3 ((p:ℤ)*x)
    omega
  by_cases hc : ((p:ℤ)*x)%3=r
  · exact ⟨p*x,p*y,p*z,h0,mul_pos (by omega) hx,hc⟩
  obtain ⟨X,Y,Z,hq',hX,hv⟩ := flipSign leg hp ho h3 x y z hx
  refine ⟨X,Y,Z,?_,hX,by omega⟩
  rw [hq',hq,he]
  push_cast
  ring

theorem toOdd {n : ℕ} {x y z : ℤ}
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) :
    (x+3*y)%2=1 ∧ ∃ t j : ℕ, (x+3*y)^2 + 3*(2*(t:ℤ)+1)^2 + 96*(j:ℤ)^2=24*n+4 := by
  have hp : x%2 ≠ y%2 := by
    rcases square4 x with hx|hx <;> rcases square4 y with hy|hy <;> omega
  have hu : (x-y).natAbs % 2 = 1 := by omega
  refine ⟨by omega,(x-y).natAbs / 2,z.natAbs,?_⟩
  have he : 2*(((x-y).natAbs/2:ℕ):ℤ)+1=((x-y).natAbs:ℤ) := by omega
  rw [he,Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
  linear_combination 4*h

theorem triangular (t : ℕ) : 2*(t*(t+1)/2) = t*(t+1) := by
  have h : t*(t+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h|h <;>
      simp [h, Nat.add_mod t 1 2]
  omega

theorem minor {n : ℕ} {x y z : ℤ}
    (h : x^2+3*y^2+24*z^2=6*(n:ℤ)+1) (hx : x%3=2) (hp : -1≤x+3*y) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n := by
  obtain ⟨hv,t,j,he⟩ := toOdd h
  let k : ℕ := ((x+3*y+1)/6).toNat
  have hk : x+3*y=6*(k:ℤ)-1 := by unfold k; omega
  rw [hk] at he
  have h1 : (t:ℤ)*(t+1)+8*(j:ℤ)^2+(k:ℤ)*(3*k-1)=2*n := by linarith
  have h2 : t*(t+1)+8*j^2+k*(3*k-1)=2*n := by
    by_cases hk0 : k=0
    · rw [hk0] at h1 ⊢
      simp only [Nat.cast_zero,zero_mul,add_zero] at h1 ⊢
      exact_mod_cast h1
    · apply Int.ofNat_inj.mp
      push_cast [Int.ofNat_sub (show 1≤3*k by omega)]
      exact h1
  have := triangular t
  exact ⟨t,j,k,by rw [show (2*j)^2=4*j^2 by ring];omega⟩

end Pentagon

/-! ## All N with a repeated prime factor -/

namespace Pentagon

theorem nonsquare_minor {n : ℕ} (hs : ¬ Squarefree (6*n+1)) :
    ∃ t j k : ℕ, t*(t+1)/2+(2*j)^2+k*(3*k-1)/2=n := by
  obtain ⟨x,y,z,hq,hx,hr⟩ := both PentaSeed.three_squares (n:=6*n+1) (r:=2)
    (by omega) hs (by omega)
  push_cast at hq
  exact minor (x:=x) (y:=|y|) (z:=z) (by rw [sq_abs]; exact hq) hr
    (by have := abs_nonneg y; omega)

end Pentagon

open Pentagon

/-- Squarefree N with an auxiliary split prime 5 or 7. -/
def H1 : Prop := ∀ n : ℕ, 200 < n → Squarefree (6*n+1) →
    ((6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨ (6*n+1)%7 = 3 ∨
      (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6) →
    ∀ x y z : ℤ, x^2+3*y^2+24*z^2 = 6*(n:ℤ)+1 → x%3 = 1 →
    0 ≤ y → 0 ≤ z → 3*y+1 < x →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2 = 6*(n:ℤ)+1 ∧ u%3 = 2 ∧ -1 ≤ u+3*v

/-- Squarefree N in the remaining twelve classes modulo 35. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → Squarefree (6*n+1) →
    ((6*n+1)%5 = 0 ∨ (6*n+1)%5 = 1 ∨ (6*n+1)%5 = 4) →
    ((6*n+1)%7 = 0 ∨ (6*n+1)%7 = 1 ∨ (6*n+1)%7 = 2 ∨ (6*n+1)%7 = 4) →
    ∀ x y z : ℤ, x^2+3*y^2+24*z^2 = 6*(n:ℤ)+1 → x%3 = 1 →
    0 ≤ y → 0 ≤ z → 3*y+1 < x →
    ∃ u v w : ℤ, u^2+3*v^2+24*w^2 = 6*(n:ℤ)+1 ∧ u%3 = 2 ∧ -1 ≤ u+3*v

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1.H2 := by
  intro h1 h2 n hn
  by_cases hs : Squarefree (6*n+1)
  · obtain ⟨x,y,z,hq,hx⟩ := forms PentaSeed.three_squares (m:=6*n+1) (by omega)
    push_cast at hq
    have hy := abs_nonneg y
    have hz := abs_nonneg z
    have he : x^2+3*|y|^2+24*|z|^2=6*(n:ℤ)+1 := by rw [sq_abs,sq_abs]; exact hq
    by_cases hr : x%3=2
    · exact minor he hr (by omega)
    have hm : x%3=1 := by have := square3 x; omega
    by_cases hc : x ≤ 3*|y|+1
    · exact minor (x:=-x) (y:=|y|) (z:=|z|) (by rw [neg_sq]; exact he)
        (by omega) (by omega)
    by_cases hp : (6*n+1)%5 = 2 ∨ (6*n+1)%5 = 3 ∨ (6*n+1)%7 = 3 ∨
        (6*n+1)%7 = 5 ∨ (6*n+1)%7 = 6
    · obtain ⟨u,v,w,eq,r,b⟩ := h1 n hn hs hp _ _ _ he hm hy hz (by omega)
      exact minor eq r b
    · obtain ⟨u,v,w,eq,r,b⟩ := h2 n hn hs (by omega) (by omega) _ _ _ he hm hy hz (by omega)
      exact minor eq r b
  · exact nonsquare_minor hs

end OMA.R_oeis_a160325_R1_H2_R1
