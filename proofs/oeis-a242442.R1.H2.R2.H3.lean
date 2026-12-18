import OMAReductions.R_oeis_a242442_R1_H2_R2
import Mathlib

/-!
# A242442, the square class 109

We prove the required statement for every multiplier p ≥ 29 coprime to 6.

Start with a vector of squared length 218. Conjugation by an integral quaternion
of norm p gives squared length 218p². The choice of residues of the quaternion
makes the coordinate sum 6 modulo 12 after a signed permutation. Projecting to
the direction (1,1,1) and its orthogonal plane gives the ternary form.
The difference of the first two coordinates must be *positive*. We guarantee
this by averaging over four sign choices preserving the matrix modulo 12.

For p ≥ 10000 choose the real part a within 17 of floor(sqrt p), then use
Legendre on p - a². The averaging argument uses a² > 2(p - a²).
Below 10000 kernel-checked certificates give either a suitable a or both triples.

The ThreeSquares namespace reuses the proof of Legendre's theorem from
PR #210530 in this repository (Apache-2.0), nested here under PrimeRotation.
-/

namespace PrimeRotation

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d614dff6d0d852ea1a7c84b9658fae20d8c6363/proofs/oeis-a275678.R2.H1.lean#L27-L271 (via LTS Wiki)
namespace ThreeSquares

/-- The ternary form with coefficients `a b c` (squares) and `d e f` (halves of the mixed terms). -/
def Q (a b c d e f x y z : ℤ) : ℤ :=
  a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y

/-- Every value of the form is a sum of three squares. -/
def P (a b c d e f : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = Q a b c d e f x y z

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n → P a b c d e f := by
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
      exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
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
        exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩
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
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by unfold Q; linear_combination (-(z ^ 2)) * hdet⟩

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
  exact ⟨u, v, w, by rw [h]; unfold Q; ring⟩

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

end ThreeSquares

/-- The remainder will be a sum of three squares of the same parity. -/
def Good (p a : ℕ) : Prop :=
  a % 3 = 0 ∧ a^2 ≤ p ∧ 2 * (p - a^2) < a^2 ∧
    ((a % 2 = 0 ∧ (p - a^2) % 8 = 3) ∨
     (a % 2 = 1 ∧ ((p - a^2) % 16 = 4 ∨ (p - a^2) % 16 = 8)))

instance (p a : ℕ) : Decidable (Good p a) := by unfold Good; infer_instance

lemma near (p : ℕ) (hp : p % 2 = 1) (hl : 10000 ≤ p) : ∃ a, Good p a := by
  let s := p.sqrt
  have hs : 100 ≤ s := Nat.le_sqrt.mpr hl
  have step (a : ℕ) (ha : a ≤ s) (hb : s ≤ a + 17) (hc : a % 3 = 0)
      (hd : (a % 2 = 0 ∧ (p - a^2) % 8 = 3) ∨
        (a % 2 = 1 ∧ ((p - a^2) % 16 = 4 ∨ (p - a^2) % 16 = 8))) :
      ∃ a, Good p a := by
    have hsq : a^2 ≤ p := by rw [pow_two]; exact Nat.le_sqrt.mp ha
    have h1 : p < (s+1)^2 := by rw [pow_two]; exact Nat.sqrt_lt.mp (by omega : p.sqrt < s+1)
    have h2 : (s+1)^2 ≤ (a+18)^2 := Nat.pow_le_pow_left (by omega) _
    have h3 : 2 * (a+18)^2 < 3 * a^2 := by
      nlinarith [show 83 ≤ a by omega]
    exact ⟨a, hc, hsq, by omega, hd⟩
  have sq (a : ℕ) : a^2 % 16 = (a % 8)^2 % 16 := by
    rw [show a^2 = (a%8)^2 + 16*((a%8)*(a/8) + 4*(a/8)^2) from by
      conv => lhs; rw [← Nat.mod_add_div a 8]
      ring]
    omega
  by_cases h : p % 4 = 3
  · let r := if p % 8 = 3 then 0 else 6
    let a := s - ((s + 12 - r) % 12)
    have e : (p % 8 = 3 ∧ a % 12 = 0) ∨ (p % 8 = 7 ∧ a % 12 = 6) := by
      dsimp [a, r]; split <;> omega
    have ha : a ≤ s := Nat.sub_le _ _
    have hsq : a^2 ≤ p := by rw [pow_two]; exact Nat.le_sqrt.mp ha
    refine step a ha (by unfold a; omega) (by omega) (.inl ⟨by omega, ?_⟩)
    have h0 := sq a
    have ha8 : a%8=0 ∨ a%8=2 ∨ a%8=4 ∨ a%8=6 := by omega
    rcases ha8 with h8|h8|h8|h8 <;> rw [h8] at h0 <;> norm_num at h0 <;> omega
  · by_cases h' : p%16 = 1 ∨ p%16 = 13
    · let a := if s%24 < 3 then s-s%24-3 else if s%24 < 21 then s-s%24+3 else s-s%24+21
      have e : a ≤ s ∧ s ≤ a+17 ∧ (a%24=3 ∨ a%24=21) := by
        dsimp [a]; split_ifs <;> omega
      have hsq : a^2 ≤ p := by rw [pow_two]; exact Nat.le_sqrt.mp e.1
      refine step a e.1 e.2.1 (by omega) (.inr ⟨by omega, ?_⟩)
      have h0 := sq a
      have ha8 : a%8=3 ∨ a%8=5 := by omega
      rcases ha8 with h8|h8 <;> rw [h8] at h0 <;> norm_num at h0 <;> omega
    · let a := if s%24 < 9 then s-s%24-9 else if s%24 < 15 then s-s%24+9 else s-s%24+15
      have e : a ≤ s ∧ s ≤ a+17 ∧ (a%24=9 ∨ a%24=15) := by
        dsimp [a]; split_ifs <;> omega
      have hsq : a^2 ≤ p := by rw [pow_two]; exact Nat.le_sqrt.mp e.1
      refine step a e.1 e.2.1 (by omega) (.inr ⟨by omega, ?_⟩)
      have h0 := sq a
      have ha8 : a%8=1 ∨ a%8=7 := by omega
      rcases ha8 with h8|h8 <;> rw [h8] at h0 <;> norm_num at h0 <;> omega

lemma square3 (x : ℕ) : (x % 3 = 0 ∧ x^2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x^2 % 3 = 1) := by
  rw [sq, Nat.mul_mod]
  have h : x%3 < 3 := by omega
  interval_cases x % 3 <;> decide

lemma square4 (x : ℕ) : (x % 2 = 0 ∧ x^2 % 4 = 0) ∨ (x % 2 = 1 ∧ x^2 % 4 = 1) := by
  rw [sq, Nat.mul_mod]
  have h : x%4 < 4 := by omega
  rw [show x%2 = x%4%2 by omega]
  interval_cases x % 4 <;> decide

lemma arrange (m : ℕ) (h : m % 3 ≠ 0) (hm : ¬∃ i t : ℕ, m = 4^i * (8*t+7)) :
    ∃ b c d : ℕ, b^2 + c^2 + d^2 = m ∧ b%3 ≠ 0 ∧ d%3 = 0 := by
  obtain ⟨x, y, z, he⟩ := ThreeSquares.three_squares m hm
  have hx := square3 x
  have hy := square3 y
  have hz := square3 z
  by_cases e : x%3 = 0
  · by_cases f : y%3 = 0
    · exact ⟨z, y, x, by omega, by omega, e⟩
    · exact ⟨y, z, x, by omega, f, e⟩
  · by_cases f : y%3 = 0
    · exact ⟨x, z, y, by omega, e, f⟩
    · exact ⟨x, y, z, he, e, by omega⟩

lemma orient (u : ℕ) : ∃ v : ℤ, v^2 = (u : ℤ)^2 ∧ v % 2 = (u : ℤ) % 2 ∧
    (v % 3 = 1 ∨ (v % 3 = 0 ∧ u % 3 = 0)) := by
  by_cases e : u%3 = 2
  · exact ⟨-(u : ℤ), neg_sq _, by omega, by omega⟩
  · exact ⟨u, rfl, rfl, by omega⟩

/-- With these residues a simultaneous sign change of any subset of a,d
preserves the matrix modulo 12. -/
def Shape (a b c d : ℤ) (t : ℤ) : Prop :=
  (a%6 = 0 ∧ b%6 = 1 ∧ c%6 = (if t = 0 then 3 else 1) ∧ d%6 = 3) ∨
  (a%6 = 3 ∧ b%6 = 4 ∧ c%6 = (if t = 0 then 0 else 4) ∧ d%6 = 0)

lemma coeff {p a : ℕ} (hp : p%3 ≠ 0) (h : Good p a) :
    ∃ i b c d : ℤ, i^2 + b^2 + c^2 + d^2 = (p : ℤ) ∧
      2 * (b^2 + c^2 + d^2) < i^2 ∧ (Shape i b c d 0 ∨ Shape i b c d 1) := by
  obtain ⟨ha, hs, hl, hr⟩ := h
  have h3 : (p-a^2)%3 ≠ 0 := by have := square3 a; omega
  have hm : ¬∃ i t : ℕ, (p-a^2) = 4^i * (8*t+7) := by
    rintro ⟨_|_|i, t, e⟩
    · norm_num at e; omega
    · norm_num at e; omega
    · rw [pow_succ 4 (i+1), pow_succ 4 i] at e
      have : (p-a^2) % 16 = 0 := by
        rw [e, show 4^i * 4 * 4 * (8*t+7) = 4^i * (8*t+7) * 16 by ring]
        omega
      omega
  obtain ⟨x, y, d, he, hx, hd⟩ := arrange _ h3 hm
  have hpar : (a%2 = 0 ∧ x%2=1 ∧ y%2=1 ∧ d%2=1) ∨
      (a%2 = 1 ∧ x%2=0 ∧ y%2=0 ∧ d%2=0) := by
    have ex := square4 x
    have ey := square4 y
    have ed := square4 d
    omega
  obtain ⟨b, eb, hb, rb⟩ := orient x
  obtain ⟨c, ec, hc, rc⟩ := orient y
  refine ⟨a, b, c, d, ?_, ?_, ?_⟩
  · rw [eb, ec]; exact_mod_cast (show a^2+x^2+y^2+d^2 = p by omega)
  · rw [eb, ec]; exact_mod_cast (show 2*(x^2+y^2+d^2) < a^2 by omega)
  · have hb3 : b % 3 = 1 := by omega
    clear * - hpar hb3 hc hb rc hd ha
    simp only [Shape, ↓reduceIte, one_ne_zero]
    rcases rc with he|⟨he, _⟩
    · right; rcases hpar with h|h
      · left; exact ⟨by omega, by omega, by omega, by omega⟩
      · right; exact ⟨by omega, by omega, by omega, by omega⟩
    · left; rcases hpar with h|h
      · left; exact ⟨by omega, by omega, by omega, by omega⟩
      · right; exact ⟨by omega, by omega, by omega, by omega⟩

/-- An integer witness with the prescribed sign of the last coordinate. -/
def Target (D p s : ℕ) : Prop :=
  ∃ u v w : ℕ, Odd u ∧ Odd v ∧ w % 6 = s ∧ 4 * (D * p ^ 2) = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2

/-- Orthogonal change of variables. Positivity matters because of the condition on w. -/
lemma project {D p s : ℕ} (x y z : ℤ)
    (hn : x^2 + y^2 + z^2 = 2 * D * (p : ℤ)^2)
    (hm : (x + y + z) % 12 = 6) (hz : z % 2 = 1)
    (hw : 0 < x - y) (hr : (x - y) % 6 = (s : ℤ)) : Target D p s := by
  let v := (x + y + z) / 6
  have hv : x + y + z = 6 * v := by dsimp [v]; omega
  have ho : v % 2 = 1 := by dsimp [v]; omega
  refine ⟨(2 * v - z).natAbs, v.natAbs, (x - y).natAbs, ?_, ?_, ?_, ?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [Nat.odd_iff]; omega
  · omega
  · apply Int.natCast_inj.mp
    push_cast [Int.natCast_natAbs, sq_abs]
    linear_combination -2 * hn + (x + y - z + 6 * v) * hv

def X (a b c d x y z : ℤ) : ℤ :=
  (a^2 + b^2 - c^2 - d^2)*x + 2*(b*c - a*d)*y + 2*(b*d + a*c)*z

def Y (a b c d x y z : ℤ) : ℤ :=
  2*(b*c + a*d)*x + (a^2 - b^2 + c^2 - d^2)*y + 2*(c*d - a*b)*z

def Z (a b c d x y z : ℤ) : ℤ :=
  2*(b*d - a*c)*x + 2*(c*d + a*b)*y + (a^2 - b^2 - c^2 + d^2)*z

lemma rot_sq (a b c d x y z : ℤ) :
    X a b c d x y z ^ 2 + Y a b c d x y z ^ 2 + Z a b c d x y z ^ 2 =
      (a^2 + b^2 + c^2 + d^2)^2 * (x^2 + y^2 + z^2) := by
  unfold X Y Z
  ring

/-- Each entry of the matrix modulo 12 only needs residues modulo 6. -/
lemma rot_mod (a b c d x y z : ℤ) :
    X a b c d x y z % 12 = X (a%6) (b%6) (c%6) (d%6) x y z % 12 ∧
    Y a b c d x y z % 12 = Y (a%6) (b%6) (c%6) (d%6) x y z % 12 ∧
    Z a b c d x y z % 12 = Z (a%6) (b%6) (c%6) (d%6) x y z % 12 := by
  have step (u : ℤ) : u % 6 = u - 6 * (u / 6) := by omega
  rw [step a, step b, step c, step d]
  unfold X Y Z
  ring_nf
  omega

lemma choose_signs (f : ℤ → ℤ → ℤ) (a d : ℤ)
    (h : 0 < f a d + f (-a) d + f a (-d) + f (-a) (-d)) :
    ∃ i j : ℤ, (i = a ∨ i = -a) ∧ (j = d ∨ j = -d) ∧ 0 < f i j := by
  by_contra! he
  have h₁ := he a d (.inl rfl) (.inl rfl)
  have h₂ := he (-a) d (.inr rfl) (.inl rfl)
  have h₃ := he a (-d) (.inl rfl) (.inr rfl)
  have h₄ := he (-a) (-d) (.inr rfl) (.inr rfl)
  omega

lemma seed01 {p : ℕ} {a b c d : ℤ}
    (hn : a^2 + b^2 + c^2 + d^2 = (p : ℤ)) (hl : 2 * (b^2 + c^2 + d^2) < a^2)
    (hs : Shape a b c d 0) : Target 109 p 1 := by
  let f := fun i j : ℤ => (Z i b c j (-7) 5 12) - (X i b c j (-7) 5 12)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j (-7) 5 12
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j (-7) 5 12
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Z i b c j (-7) 5 12) (X i b c j (-7) 5 12) (Y i b c j (-7) 5 12) ?_ ?_ ?_ hw ?_
  · push_cast
    linear_combination h
  all_goals
    clear * - hx hy hz hs
    rcases hs with ⟨ea, eb, ec, ed⟩|⟨ea, eb, ec, ed⟩ <;>
      rw [ea, eb, ec, ed] at hx hy hz <;>
      (conv_rhs at hx => norm_num [X]) <;>
      (conv_rhs at hy => norm_num [Y]) <;>
      (conv_rhs at hz => norm_num [Z]) <;> omega

lemma seed05 {p : ℕ} {a b c d : ℤ}
    (hn : a^2 + b^2 + c^2 + d^2 = (p : ℤ)) (hl : 2 * (b^2 + c^2 + d^2) < a^2)
    (hs : Shape a b c d 0) : Target 109 p 5 := by
  let f := fun i j : ℤ => (Z i b c j (-5) (-12) 7) - (Y i b c j (-5) (-12) 7)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j (-5) (-12) 7
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j (-5) (-12) 7
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Z i b c j (-5) (-12) 7) (Y i b c j (-5) (-12) 7) (X i b c j (-5) (-12) 7) ?_ ?_ ?_ hw ?_
  · push_cast
    linear_combination h
  all_goals
    clear * - hx hy hz hs
    rcases hs with ⟨ea, eb, ec, ed⟩|⟨ea, eb, ec, ed⟩ <;>
      rw [ea, eb, ec, ed] at hx hy hz <;>
      (conv_rhs at hx => norm_num [X]) <;>
      (conv_rhs at hy => norm_num [Y]) <;>
      (conv_rhs at hz => norm_num [Z]) <;> omega

lemma seed11 {p : ℕ} {a b c d : ℤ}
    (hn : a^2 + b^2 + c^2 + d^2 = (p : ℤ)) (hl : 2 * (b^2 + c^2 + d^2) < a^2)
    (hs : Shape a b c d 1) : Target 109 p 1 := by
  let f := fun i j : ℤ => (Y i b c j (-7) 12 5) - (X i b c j (-7) 12 5)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j (-7) 12 5
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j (-7) 12 5
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Y i b c j (-7) 12 5) (X i b c j (-7) 12 5) (Z i b c j (-7) 12 5) ?_ ?_ ?_ hw ?_
  · push_cast
    linear_combination h
  all_goals
    clear * - hx hy hz hs
    rcases hs with ⟨ea, eb, ec, ed⟩|⟨ea, eb, ec, ed⟩ <;>
      rw [ea, eb, ec, ed] at hx hy hz <;>
      (conv_rhs at hx => norm_num [X]) <;>
      (conv_rhs at hy => norm_num [Y]) <;>
      (conv_rhs at hz => norm_num [Z]) <;> omega

lemma seed15 {p : ℕ} {a b c d : ℤ}
    (hn : a^2 + b^2 + c^2 + d^2 = (p : ℤ)) (hl : 2 * (b^2 + c^2 + d^2) < a^2)
    (hs : Shape a b c d 1) : Target 109 p 5 := by
  let f := fun i j : ℤ => (-X i b c j (-12) (-5) (-7)) - (Z i b c j (-12) (-5) (-7))
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j (-12) (-5) (-7)
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j (-12) (-5) (-7)
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (-X i b c j (-12) (-5) (-7)) (Z i b c j (-12) (-5) (-7)) (-Y i b c j (-12) (-5) (-7)) ?_ ?_ ?_ hw ?_
  · push_cast
    linear_combination h
  all_goals
    clear * - hx hy hz hs
    rcases hs with ⟨ea, eb, ec, ed⟩|⟨ea, eb, ec, ed⟩ <;>
      rw [ea, eb, ec, ed] at hx hy hz <;>
      (conv_rhs at hx => norm_num [X]) <;>
      (conv_rhs at hy => norm_num [Y]) <;>
      (conv_rhs at hz => norm_num [Z]) <;> omega

lemma fromGood {p a : ℕ} (hp : p % 3 ≠ 0) (ha : Good p a) :
    Target 109 p 1 ∧ Target 109 p 5 := by
  obtain ⟨i, b, c, d, hn, hl, hs|hs⟩ := coeff hp ha
  · exact ⟨seed01 hn hl hs, seed05 hn hl hs⟩
  · exact ⟨seed11 hn hl hs, seed15 hn hl hs⟩

/- Certificates for the bounded range. Each row covers 26 successive
multipliers spaced by six. A 7-bit nonzero field gives a value of a.
A zero field introduces two explicit triples, each with 18 bits per
coordinate in the order u, v, w. Fields are read least significant first. -/

def triple (p s n : ℕ) : Bool :=
  let u := n % 262144
  let v := n / 262144 % 262144
  let w := n / 68719476736 % 262144
  decide (u%2 = 1 ∧ v%2 = 1 ∧ w%6 = s ∧ 4*(109*p^2) = 3*u^2+24*v^2+w^2)

lemma triple_sound {p s n : ℕ} (h : triple p s n = true) : Target 109 p s := by
  simp only [triple, decide_eq_true_eq] at h
  exact ⟨_, _, _, Nat.odd_iff.mpr h.1, Nat.odd_iff.mpr h.2.1, h.2.2⟩

def valid (p n : ℕ) : Bool :=
  if n%128 = 0 then triple p 1 (n/128) && triple p 5 (n/2305843009213693952)
  else decide (Good p (n%128))

def rest (n : ℕ) : ℕ :=
  if n%128 = 0 then n/41538374868278621028243970633760768 else n/128

def row (p n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => valid p n && row (p+6) (rest n) k

def check (p : ℕ) : List ℕ → Bool
  | [] => true
  | n::ns => row p n 26 && check (p+156) ns

def Covers (p : ℕ) : Prop :=
  (∃ a, Good p a) ∨ (Target 109 p 1 ∧ Target 109 p 5)

lemma valid_sound {p n : ℕ} (h : valid p n = true) : Covers p := by
  unfold valid at h
  split at h
  · rw [Bool.and_eq_true] at h
    exact .inr ⟨triple_sound h.1, triple_sound h.2⟩
  · exact .inl ⟨_, of_decide_eq_true h⟩

lemma row_sound {p n k i : ℕ} (h : row p n k = true) (hi : i < k) :
    Covers (p + 6*i) := by
  induction k generalizing p n i with
  | zero => omega
  | succ k ih =>
    rw [row, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using valid_sound h.1
    | succ i =>
      rw [show p+6*(i+1) = p+6+6*i by omega]
      exact ih h.2 (by omega)

lemma check_sound {p i : ℕ} {ns : List ℕ} (h : check p ns = true)
    (hi : i < 26*ns.length) : Covers (p + 6*i) := by
  induction ns generalizing p i with
  | nil => simp at hi
  | cons n ns ih =>
    rw [check, Bool.and_eq_true] at h
    rw [List.length_cons] at hi
    by_cases e : i < 26
    · exact row_sound h.1 e
    · rw [show p+6*i = p+156+6*(i-26) by omega]
      exact ih h.2 (by omega)

def rows29 : List ℕ :=
  [31296167901478528922840697979794415363670683005690549808061408273459579680551713600944088021153339476144627038632421065224006597484211316486398981236679336459397027689133917286352460265046331480625723456403595289946533769736349636144967288178495768298432934473529961841965790875542263685504774797122112434393178156062534097223874329038186161236401558649029174336682736410160630146621757119450831167118732681117169641552838992771084257442037108865504921014072065129934878925725230728637731242775828654234746893257596966100819277579996919414727455075182277301802510256091435014237252997954124772244433050123332556603091494876144564487740602735095225385862209138743654686424494736167286325697535211055856411725122764547514016522187944512896,
   448633833008876138309734864834951334742301738983937349012548375337484850759659050090570081285399840629040398347615985002442593633504025100023682763091941905253794862657517913399830681133013648775182126292073314254596773169720289560126521542088646257822996292301106980878293084899916033243947847886272452020890853099737804804645024133096755670251113029129522077951504639563599567342469593976313214493567967202741435283743583450667319497780338037760135494372639578125668616074507932459601169131431401846522851449744942079146033357722099071173158727680455256675483581598437704634415562776518058101777041632901092071253792972838214571460334782910196922889016270367798430170496,
   151532401148440302734533393231316830480265279652499861903488264826934392663831828214624478851106764901479190425135964203826489308555217391218846490755532063510973770524105975889279125804115231971066153550955141730597019965263192875616545714927262884894902029727853511418694699113509005890258762438631818448136685288086809356849201871829339805826004403100840210059411829938213747504328411896859819287665722862826831405016657860324582695630447259133458603179768970498947157500374390549939900874486352889339516292850177473797250251477706625867007069102295324028610002526714647927598820497398544801053829454397454823881376944894970072320579456,
   3056438503301492533694823710983712045251341686753983683818560725958676597073563338361224760628996773883680146237687371040802076780561756067039140520705785424375048915178430830684147097673754299560471329640604333079503481576507586426464660164065901131114956880266138008767922609521797622293665858073780894674373012451898459208885835255684856018212964313381034409476401162488077567618386935614146421507757190377216502760432424757720075266619207159198139951545703743609337700951768436898250615077171930467567090029781558260886245733864804178245808978902256344048087681620328469,
   166577133731487357027541037128349870546519891810103590493508225102439919030175317472105432604527576278706373098528048996538204294481652620696217836183904389319186125247685776499429283900024822648062697266241075570539441014995297761685104146839187644852358258220096472849335089419950472599307688528182241267387048406224971860042039230084587004380872284787506563118522640741062831780137061768306451039332326097718548604826483591612567305321583578456167368414435451328131595130762659643022761012426952551964871701,
   66998098430591608021714824207216019557957655000675585312006413891276661033064323118762098642959218336490612309648740929142798752025543370589060684502830145979696200794391314725952219791996788114375620773511326657939064780942554793068484692278304587112064926474737192256843587976021549786341545906409756432050871114802001650780607096166898956436955620984777116292723362170203588653827587693992186683482558013268920909072393614519733547343423565156875468754681786885724500977415320701594008360126954111618742046315516390563418222980303547348096,
   140457146379904995205984774806460035704907778805255751963438677348125091309751371976146253039535236968948892823448696817232743622978825244135716724514849133877037668015350187724032637329936376338265397985359698166092936995995093314801466214417876076465906375641690850594309246376585041054909883151895354898466755897784008080779757589850238808751113986529901626100315378540427174340978195731984570616751858572864098964809403439125424587008123264,
   638005192230978507798756007371387851862560137041248029251436630123471331400756646891235412400640240563635859154251208912502465192221756168569141380792697700598086071055130416511953132878954778684010225754762560832744938504153395575280041730495212556901418659702605487699635256350121606648804405263816530836886158586171567192161301719953246441545821214033725655129678570348847571907112180312002647438108508132946407477521011967355769795320256976262032076947040707006843633510784,
   7267460702971820829819103949423003741939112856172527386968710506698221535227843054383392366128268534779131461396280567104680860284145266324297381173676600405280301075501957398666002354001447848393590354958257786541847014083957706572806069885878349348043954679798174027093813842135612099233964678357045812999811107880263764580538021838393031408124578707871821378517991563117192555322986029659825020311728431112320,
   23344457501719528369529135908715208502854514251007804693312921180332950709900306794011898734630118354084167527973109818724617977189809056915931106867464529040198569596987102005150875273200217848772269305768518131934830682256483504508870575527344892124779887556353787316233139097336051807525504548315151365419920596921675506154814148392776532018791883275138543947703062947107289918435020621237520190587782641466445727567150949960537663178007709124245778832587523508333898973217,
   2371895469645821778511932303055983826822790172327571812374428105440781589653677422982596669502134087628712074732265582035249211404368138155519421637978185309031427568625942225426083362803307655321567146432567887587473351042588761270660874515249283498393964920037949547645803883922111013422307643343925053148756962566499898665394420177160794633135790185449691268932833323743952573621849145063983422277764231820041095529867712257202241861165519399,
   248097270202037317829553109790164144581613711461632119437094808905923202383702933474909584242416932404577377730205837899323163725658564166640639764622371962470815182113872603950827123286171807260114780362398357367159371757031829732593531531107926012642148309616607454076947577849135568346309547423801097305267733888,
   2969441835684040092701400758479738709439934983297689028164405718634572818608561485603760387285149416887603124783410365191696522137701559800638247352667181162887114957945361932117480991934338364199922185073437627650135782188273908738580528872795321883757465705575502001246282227049734277120676332654127835904589215898758304933916155150432517286893652483229275476917217205459656832,
   2366360676818501046101408198612383130045499157949534176336321679301533088971902370823274100568421371993651090396369759473124127862624736840842445266905127763935382461018173573716291122011968212363196858308732791718646024610630791724895897688713319719,
   282953147449853049029256713856245444633434537445331313926341022026298235114437467004222935338845722109879262311728083235632754171716650105485668568256341698322984279502061228929986480149574504875542475442751709855184983046378484051832175148524805198562016529064333240397420176101446261021085911305095677322597285927,
   2369113953612875425012381735179617406531892373089935031222447049150022466700570413579790108619474285151980221500838166934030713165717244917300886269713151331100770052040312795766557269535663453887700437893610921450640649607918332870743678237723546925,
   878534664300266067010455110571856711583224211722326018667662586850135088463428723938566020071658992174738282226486956477793015679756815672398579386217347360694939251979328908152627612634459421155183849734618903108011270662209080815251586069574923075170373470098281450050345219659821,
   133112996582553994162482316171005817305220814920078034534482604054877641805247780663643412818538204062376530316862601902143481029584732299646623718087580149773173149575849385640235080254957301406682695055243574836014482137120511572385449182148690848996311285452807341890215248717525080858706962990855664587899961066463805759861966399811766700583077538193754198724343059542185057685121642706798015491204762311447053207751176629352946700594497328857630961730616277440663997984241878822795335961860962081371866240,
   29807418070340261840560368526881487047340456468537387866751185748801861240427111995248683825661076121621844166423277591061933215569520964608048090750314712364246757165999921664780796604009287955453885730129046815965893231563072403284256462706653027243268494449979783510580073931593195578534573055572195273493148272984389406428072602139500925761619328092562563396979110997935377792,
   3042960259326792975075552003123470395496107230570380968933616068656018301634205228688941846472377404996026566851678216190381212329133489579021550418427791042305876749553549541708041378055801720195255658930472881319373539323395799716536716392531811123,
   25708012538543823842024990187637239787353461278668798788921474178965616768460102875827283733661324689733093759504850849959527053749822135670594495100126139902343061689554924603330009139,
   2607553935599954108617494233648140351378583134007089977,
   3381216149628642578604496620122870686754126055034803048659544945427506703101233570382609301830659226984402686222508615309105209775515797612837424749171479568100984492327276299358883893970858275959561654860309676936050331349898470413843745395276562489,
   2605344282148581220601449984689919233844214509956029235,
   303818885384693579329961850810300562481067090418459429448001700337126013648004545366106248588014341716799751240958238259,
   3048245647709239694153335935756195040133383862013837463948526805618634904529736871574173461240743573169823762717031455134801348874792558406128494864626194992115849286120708443049829669845013592159520395773367127489987488074108383817428147919884540729,
   3383838287720266935154370970949642322343490980284238234476738503291369108586795172808981487742590104786624626768454343891696166436909867135290924777944112143872696033583817150864420821667433197026715542949660370855474632726647556302226225908924030527,
   1200197696394297205048558693029205900589151771361371783701906882967144308518618318817374145234178216761362044596653987273386546023112772074645991009381302222995944153722203767874516293181769517299935954059028373858672838477402273946083954682213515334895588502622465272138473169000832,
   1095072312036357340423908296768124217562498371783593074341677996727566802152645840020763677919679796486822838494102072947933036257938315909355558758486437264956194903991695275446285821414838634943181992500616942355281276149027539125952094561453415449609421486484347744751255484429952,
   3719469791936807093869055978846604631059227219180069979974125527952752073949702426161196657898143867975415636075624578245329995261288044313673750633712083293699844467946113513473843834766977772738251080480754801464130644428853275059817866329718776127,
   305110203284811405827332914283451383053416760238606270640158831147179506494463194657754615857524529732068046997173575231,
   3186764848683124700752932480130146971958893983336325445,
   2899439608735826060691899254518500586085107221996232261,
   3184555195231751812736888231171925854424525359285264703,
   3471880435179050452797921456783572240298312120625357887,
   3189044791237491577734714646671455338145163114355712325,
   3476370442232124696296252339832966361486192691890873419,
   3184555332255893091958487698037412036955434623309963583,
   1310044037435034619472956094539254714504574143716539986688592122851990422385918613301786345807485930727326118501689477350536196272710212637555731245916792530411947442652843018524008491272339271969604654035302160099629064970783259114883578349081477475438124002800035608248393162579584,
   4395978813505225728769908537152572632149505524996939602741902623998300018382621175507859593755283569709121989765914144714438869360933952642528721780647217214114175860682442298181595061274213304745561255692777402671798271512581615741119837930754598731,
   4060388797392813241816646154597006510003421180357545593447471687440245183250758700458877026732454696755953775053262507386669465152584352186413561880273193038267918190526835979368784561263403619717537575445236902760568757762283020187046659522715198539,
   4398602439798584052101182083721850376897158270829400189113610434497092516772281139816933384635358992681328244142438664302222008281330698874413706864718093190544393208647084063680999806555565135278822843227401588545367572522850474875281643432189583232,
   3478650521818996652827337501000507206665418071325467729,
   3763731032275495794772905171015676319536758589981124427,
   3476405518296641176014671742076727671894919280726402123,
   3766010837805721902987792033250409748007282451298936657,
   4053336351784576521746025462189358395649121760553658961,
   3763766108314922404872326477653932475004836208614500171,
   4051091348270584334806359068467413912525505958411266635,
   3768255704320662680324857055712373203540637958008072023,
   4055581355315295288431690586314972982066503541220108887,
   4338452075304643545037245901288213555567015348032169803,
   4051126424310010944905780375105670067993583578655353419,
   4342941534286242549243545016901224392524341647236263255,
   4736898338691071517006165761115370422545050474900641273455046441420416282000899419105324925499350987285015737258420417883758871919975190462512958001109050177436481886123371052504114913919169942435362291802393048017387136594273250068658972718889183831,
   457601566456075111492839912225726045798308120717079060639431317516062941692811118949357894833349431221590001236402638720,
   4057861434902167244962775747482513827245728920654703197,
   4342941945358666386908343417497682940117069439310359895,
   4630302259204520090034490123740100236332257300874488407,
   4345221750888892495123230279732416368587593300628172125,
   4632547264867747113881463708671365016229432609882894429,
   4342977021398092997007764724135939095585147057943735639,
   4630302261353754926941797314833356570873088102500888663,
   4347466617403833272460295302194379824120948807337307491]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked29 : check 29 rows29 = true := by decide +kernel

lemma range29 (i : ℕ) (hi : i < 1664) : Covers (29+6*i) :=
  check_sound checked29 (by exact hi)

def rows31 : List ℕ :=
  [280671341436406489648416599754496538124889573119180101240474312829492727893177464553852287693308532380289816700498022656443360942548993798860626544412037090416142084752511388416951989407740447494390389785038803415013166231603941048649255384279089439336405405024932133166794729208198020622044505416601136196852338601719798416540144458066321007888293162392182998397879780603039911652841515707956881037119504687856545584002438631390413737798645153530419141309247592500879265880414943756991823023484506386980455647080102260442102922032467226196652670214481477260204168328838187731735450088889355493269199167128893813490318690491392062412927493644819527268615237234799525975297390187629297854789334337525950617190118780679598760524089041252628851150933805300967645219553700140657757737342231053407442971264,
   65280566282941989536027536199774259354775057496774462384801104530907091101117416441111751807868315149533325961690709323807484046541465800914980881253742868773854614489399598317123338106350309018887251322090778933590282665482849049489968093910063068183698084159668720473419554547399842818938049736024878377034511314290070664580917193913115420019039172609906109325831478063421021114173280272624661012475668236130708788397854709848216727574109609873272596143081483390379102320275696833612218696185021404691434175232374488676200489498455305381311470119469717420175967834510984691175274509346194367479572731732650573387759714808735667259037618129535162841311309599046708248588,
   4940150745264387314722551785704779097671064829911580825008685454552387841518298629703558872174248207574950646604901952347159705940178872241635747265872773759461784438240855677899850353130102670595871282780489226636810517231828655319319803163523939248063729050787583273397349225726217435780157910934552085819098540691581273012580954652215166602386408507536960543329234996265548980794367227296960548421721406924434743719347422503818098260343287606679929825383429075215208020305713176826144658344679556225148014430368308654076013492589810342993370810057953719793004913456682488485267747790818144820057141035026,
   102528362355423306892726781092352810806909698503067271026812939013212767746906544045469667656187608213166459075868391437050091041448458299205980390502221583534387720549320053861369178776735121117254215116143150882192169872574415274005807146551050710141084486326739624304051821485494052150500928576183750704577452779300692089206914301691619601642503277849997163731559889225625984019065784288102496687243775195227919011415379569488169670748804727092027169072777047758135588974886416669851277747068288485286711314108368933480968294178907251972059993947022372861027215615310267884497421318222438023698856560000,
   528944875169784953906221058074666525709493222727464885348887048635771873498674843120380072810565060728505002648452037882434057326262627322437898619254129057617805888999993827649832185291007647714689526341951657892611927252621062930841405082187259629668748003357083394825295856236759901550662260056009679403955772946231018599216253828845375266825085118087312554717006012681056201138722696859792058786755813496309689709699557063950802516243319972155590501096917922318809140921971260058267360057980927172632621809447393186014449901863816563346219774988224844793102803837515617238193901059687164641422925855104,
   185858033792963464238070910719335233391362057746241922796606393850149110254332016793035928454767522867767024973045764492747716224010374860301250814840619185326349118607057154643240488020437849905260325041223712070317323440225190250363120902956956777246998271419195413226889780356706919081943012360446563994093354918206389448870237999374697021627422992903868447128912296034672712767046833098943198429804361831326378594607517761963337947144855862539386986263824014768453714767537619848133144892393570956744854936,
   36947141444897866764756388084209966976025666766721286277315079364702191953008832703998845750123995569071184302533300627416228151231653353233539844167079012880465741941829399015102034654309972937850535868189194206305990306423863666909670702919000577186174190465829726205767596839163343546941506695347567337920331860379702811245310344966832901210406686081799133698496712978723569008513539318533598133528630878404423346926342517131777972838780587235323132667367013812428825693598,
   700025786626694292085341322859777279586986448809793234858263788003820610444496459086225507052332275911778482967712377363470241396404778534995504799335822541945572535471534945866214123283693217631212090047017420051302271074406708488571120029939137619691876858067499673890505621407847135988712899236411055189888590766774312369740920050002576112866815307178874330939460687682964491970964417861541770613057662292430756008068534018564076880955492161690052737018241923756536224890240,
   6651003627325278614459372493050720588045611352926915111975357464682482706181899017619117809208023444572872480388641227709717709415863178079335636942902236384979266817435292301862909128062423186475009356859795970719039647056697419889978032552817954792132427839397980500201989897877888716596417490033339351364657751883860415615040764873721676666061716240375271129218436077110709331024374700623236254779275026108574,
   289686037280364494682458207208362186079252104992671071083551563250970101490225672702293633911984967925693422700175921834101587738065353279852883295612589347563112716311114526649257349309350619770847149706854996335805307718456141097598739220755165457160675265201876908013204251646718775418220777888176959415514320270193724346424033138074162423842756931172783677361288676725896921956779635762256592037043559861734753803110424529960073415679227703120775511420840825547723604639780,
   92335511774029004749492759555000225016434236498655407318355521921745307186314618428042916779863736480588687485226609709244412450777733341096755883177462058107976235869957015788786355904380012836922914891281811351246805358688106062866028811954559456778092047242759012113018130880212844626820083857209162192546672812781836391617535399870126055974010724885885289945235577478861105433336818203500078028183013109574569138358937105518238204253365041241188833814890364874905087207639229497306669268605122470625584768,
   713054745912474647621320798921962961132775820194043219951971205175012256701197763593625729103607472545941877330383306614346268250548267406463182191267092256337705570018996593090471825842942860673519532512466824412378347134053322230098209795986687084420081201514206120383654670635940,
   75185587796753952795462296993819998775790730125611934683841835308549228457202253698875088490566644671051957688315156270893656696383202106374594764788127944176293903236344683763714156134085551509955582263383737210289586034945652525286960967341782919596185458578800256249314174559106660990458887374132235286021119190965721355831128866930149292577706,
   817991900112418474835189916918307983126332500637639545798335555391733369150854781977300099067376672263667011017847960956692683530291058444436105669800470752895069971119329380709577601536150642629063135516691306771779383710085472880667282522312470476877768973887147149866855911831936,
   822849201448917687259850005034331261215546380662694992639871378717372210481209005261709328482438467167367915063211273408561755266300344412354601428622636107301067290815404110983244970459633299472044459567989024790953700125499061755471972491460173423551488733980551574431418439177898,
   313433552007218502753260071466160965913032392635175757713937608007146712323382937007396256930236550016944438586379431345088221692441489010242070574901068984266727569931846690745568068883359652742619280953148453264902915279827726143020313798784363969745662377106443138153060270456880,
   46236751583585959703801850236857394122264307264693123075935130909615170409166170052850874066943568672472552872237169185337087360776421293932225073493811858521508102060030142817708100866757458512103258263719441298983130122587477884438508063899270075871483421105048463743558475562510245664135238512869720758471982348021893496756280938178156653494314,
   3356443758115556135616207579205723547360428740153628855253922609184877967715789630083125277547571123598323967389328233822985453169012346257693793955758200853266320870779869764402438640473831096684994834284153772395736587819118980314244270966208552446367067575475845753943133381054811563191946606934348520219903402004147507370097679715553863592480963370222173863357728915646470256614382665836882569879015511088173513220487145466900518575536085424,
   31902076289621537992107049559158323744984068314754674287138918650550152743847939978523276973684309600723509148860104072796928168292361681308551553948159432138915508738260481068831707718528723700067915816788557544598284216231323831991684585491004441289467938923705111682607440978573947200437203523235443866072610064963532698388889739118358408932481683023779854972303640575695533184,
   152351871058142009581967692016435680165051057363316952638605903454683156561012317456443658199914655415247762694488762136673449661756099833852542192978807640474577386569710565658605423007633027133665772127073207262334463833639092528640176112464305108793773211219332298065052656877616,
   30500799520962707491770571772356930520173584353569614709006010678370326546731996687077367187547971940491452499065825808966011671565751363867343261877506239019382651982991520819698024502,
   2460541554939796738856712926146090370497871697641576880,
   2876475289019627416350191695499755197900343008739654249794198613478143218586521508940520386688020811120428636196082154228848486148551167841984576620078491251237146128161466368997188650088382746433789567717041918521070503542230220346847804502428359094,
   2752356662808738590362231292191969214724925946321542332,
   2750129471320797190815781544769975706030618598519545014,
   30782676936286333740795473674526819925728263360378920781121316847284918055376683206796076889553660754850940932304431585934072073663373722756876000805526263020396439412020730060831550358209681263223941094613674142905652895254378728635751862654336330401086146384744006968183585095740,
   217603321727775229385124615748827187999862656298802186935023820610513264411347479500060678929612017873344730495498081228572084512497178256023812372769717010394615998585104002517637938280027698031848276076613003893167651103673068029149178109008485350587125517075424513354460679487542,
   3550205570418649480676169981711451785926499186498954847883998445120132016504432272665879900887895609590448854789636638462298194931480127487396557390625274375617365236470121430872352542478135876722154777062251209581876222693629749267604741083573886908,
   3552985992724481595900643290756458905071388237066096452978810181384401255732868055128931110043446352812959958021573758217259030527726915548778790112288251857485855846043157248668116647253310258649130433887981627208306471479448141865254858850183356354,
   245523163289261458138816857056326173107196616104496736274371408947037639196581875148705758819196069525315831437593793139413983390155583311310763275193049199242553863723090726385203813475652590988280282611824064728215907729029682907193683959901098755200514893225789247805332800913468,
   350620436767365593037054630898514234757523817014968028002989834644749827123029346056705857892318266856864360370688999490,
   3039752468022967330992151172628096991078182546970812348,
   3041979659510908730538600920050090499772489894772809666,
   3331567575891909182497669538673975835305236795650777788,
   3329340384403967782951219791251982326610929447848780482,
   3044259739089221394553096866542877486388353603233423304,
   3041979934612967854673921394843088486788106979793575874,
   3618910489804328681641992413805298143574741654420104648,
   4229495527290898849836576460598249125093900839260853485859527968424128617550657236332861101357856517538715773060354293139748344633639103665427707958393151559180126597262627838759435665882263345693804469929130488214289815234217041388779170870506694082,
   210849336392811655968219222903245186054590633278473127473998895045450412590461224746943708733117427874950450439823487898210797822076621679536136017179803307452325414567579613148955432991003416346099413671132169295373577445121987514424010169022430337724176645263964428487102704369736,
   778226035406967411898907484783034018609929825793211317731441197523620383084824127344292414821027622800508665702832858513737142228895578731106279472366696414376344172169345918523340461859798733015849187765757250799321105903779677586958134912611698655228793848068975095443324022177870,
   13025123374018580500079498771747299938125758934411044744338733719538719485216529568183512151236360844101253284888143750915400283808791979239563724629879610595168952266793579548462527360895343358470692582712839951853000,
   3621190572594079322674039166532097120352800744102045134,
   3906288755928473681907180535459194555971612459907918024,
   3908551023455580354695256308775877570976645940782442702,
   3623453114152744015853516668806891511572428581372143048,
   3621190846625637343065440895490208496567395100497618382,
   3910778488975079774633107785155982455885547644980013268,
   4195911749419140510851793925812656008612730522763077838,
   3623470653242827756218248427589122875528814376533599700,
   3621190847696138446809359641325095107368417829122811342,
   4198121676919056273321727823478210898458118689236691924,
   4200401482465746603577721175509443908530043407555701722,
   256288307334845734146796407560057496897765691323050814555666145361758527115169583506900,
   509189270442603293603939921935498912917586095818584921973415072649655138387761003132954009516099352601295255471499013280319968877599176035775026833353650752863315839572197513677286109570201005266738996195658008379203303916118607349919102081973444538889114746570259110102390977118298,
   1362385449956300866431988856268306944923722506635652991442809903785043883161841294552020,
   4200401485677249914809477413014103740933111593431280602,
   4485499669011644274042618781941201176551923309237153492,
   4487761936538750946830694555257884191556956790111678170,
   4202664027235914607988954915288898132152739430701378528,
   4200401759708807935200879141972215117147705949826853850,
   4489989402058250366768546031637989076465858494309248736,
   4775122662502311102986988783379418753807721783948226266,
   4202681566325998348353686674071129496109125225862835168]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checked31 : check 31 rows31 = true := by decide +kernel

lemma range31 (i : ℕ) (hi : i < 1664) : Covers (31+6*i) :=
  check_sound checked31 (by exact hi)

lemma small (p : ℕ) (hp : p%2=1) (h3 : p%3 ≠ 0) (h : 29 ≤ p) (hm : p < 10000) :
    Covers p := by
  by_cases e : p%6=5
  · have he := range29 ((p-29)/6) (by omega)
    rwa [show 29+6*((p-29)/6) = p by omega] at he
  · have e1 : p%6 = 1 := by
      have f : p%6=0 ∨ p%6=1 ∨ p%6=2 ∨ p%6=3 ∨ p%6=4 ∨ p%6=5 := by omega
      rcases f with f|f|f|f|f|f <;> omega
    have hl : 31 ≤ p := by omega
    have he := range31 ((p-31)/6) (by omega)
    rwa [show 31+6*((p-31)/6) = p by omega] at he

end PrimeRotation

open PrimeRotation in
theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R2.H3 := by
  intro p hp h s hs
  have odd : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3 ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero e)
    omega
  have result : Target 109 p 1 ∧ Target 109 p 5 := by
    by_cases hm : p < 10000
    · rcases small p odd h3 h hm with ⟨a, ha⟩|both
      · exact fromGood h3 ha
      · exact both
    · obtain ⟨a, ha⟩ := near p odd (by omega)
      exact fromGood h3 ha
  rcases hs with rfl|rfl
  · exact result.1
  · exact result.2
