import OMAReductions.R_oeis_a242442_R1_H2_R2
import Mathlib

/-!
# A242442, the square class 1

We prove the required statement for every multiplier p ≥ 29 coprime to 6.

Start with a vector of squared length 2. Conjugation by an integral quaternion
of norm p gives squared length 2p². The choice of residues of the quaternion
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
    (hs : Shape a b c d 0) : Target 1 p 1 := by
  let f := fun i j : ℤ => (X i b c j 1 0 1) - (Y i b c j 1 0 1)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j 1 0 1
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j 1 0 1
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (X i b c j 1 0 1) (Y i b c j 1 0 1) (Z i b c j 1 0 1) ?_ ?_ ?_ hw ?_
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
    (hs : Shape a b c d 0) : Target 1 p 5 := by
  let f := fun i j : ℤ => (Z i b c j 1 0 1) - (Y i b c j 1 0 1)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j 1 0 1
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j 1 0 1
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Z i b c j 1 0 1) (Y i b c j 1 0 1) (X i b c j 1 0 1) ?_ ?_ ?_ hw ?_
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
    (hs : Shape a b c d 1) : Target 1 p 1 := by
  let f := fun i j : ℤ => (Y i b c j 0 1 1) - (X i b c j 0 1 1)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j 0 1 1
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j 0 1 1
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Y i b c j 0 1 1) (X i b c j 0 1 1) (Z i b c j 0 1 1) ?_ ?_ ?_ hw ?_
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
    (hs : Shape a b c d 1) : Target 1 p 5 := by
  let f := fun i j : ℤ => (Z i b c j 0 1 1) - (X i b c j 0 1 1)
  obtain ⟨i, j, hi, hj, hw⟩ := choose_signs f a d (by
    dsimp only [f, X, Y, Z]
    linarith only [hl, sq_nonneg b, sq_nonneg c, sq_nonneg d,
      sq_nonneg (b-c), sq_nonneg (b+c)])
  have hij : i^2 + b^2 + c^2 + j^2 = (p : ℤ) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simpa only [neg_sq] using hn
  have h := rot_sq i b c j 0 1 1
  rw [hij] at h
  have ⟨hx, hy, hz⟩ := rot_mod i b c j 0 1 1
  have ha : i%6 = a%6 := by unfold Shape at hs; omega
  have hd : j%6 = d%6 := by unfold Shape at hs; omega
  rw [ha, hd] at hx hy hz
  refine project (Z i b c j 0 1 1) (X i b c j 0 1 1) (Y i b c j 0 1 1) ?_ ?_ ?_ hw ?_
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
    Target 1 p 1 ∧ Target 1 p 5 := by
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
  decide (u%2 = 1 ∧ v%2 = 1 ∧ w%6 = s ∧ 4*(1*p^2) = 3*u^2+24*v^2+w^2)

lemma triple_sound {p s n : ℕ} (h : triple p s n = true) : Target 1 p s := by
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
  (∃ a, Good p a) ∨ (Target 1 p 1 ∧ Target 1 p 5)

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
  [31295093506102717635444668318855802282800019767625585455776044645647276912905790453472381961603442381081345578484170997133261088004021713329271722228566095369002972913280048456683730884246564109215460882436722766821120205539438005400562152063825440433065178639024102859608311365181409453015509260838915960371017729453271390543239962625530715892470428814146642749591630035124578769730897435359029265089222471619507443379311104015132726045063042176714031035263096578076746870144937982698232176308285550431220342000145451926068929757142488429058182362377409138864465247800932829539627194880512098914263635013311099918526402429387533425413132197676581671155204165229211713336106731085606711137089394789129391072906403374338761460594325327232,
   448633177672025799255294835000916314657265478244611378881185502821471354885281030541438142871565372828837731923353899030848017275433569446824217858268324764293574365834051162251088576001371205754684300021869639528289485628950192620562580346723553005297478073856858692391969598950898386204855363463543148667832227564709177352501502323636864054127859540936003830050748601867434272146830800981227911988772174790728784107344560181565060223215891070562971018368311696274431376192765952194249913367356326867079585700924982582839733328968789932838462372811107578467163275350930929715523409992930088693803735771591120467452928940747670688931721918800095019529816449031515454590336,
   28130530269048722861385911785964180000601348181254730753679789363383845621463020236672127526335110355812110239223266800106112916405799053885590022213681563575471059449273667053449140129970381997690019417083062285820734659308200863582032719150160976657831583036206471584903085948888975559719684035063835250414436657895834722577564449694382568916605502663414555132701600480734534007919231545441495688037640557903125877113992114898854391709299455993963560464543273047947898280852617939350796332884736801068375485482252385260204803498650108714234688323010754384156692616604364953280323594054010864580679680295179572250346560459655359682851456,
   182204762043902069966806285596453667530284180728841404255224912129974314657086096381856245560050188003684425177648702971115139387478731906277463547526456683587128892052248614981238477713454082172755134679858314437386147599104067275181117446486395673286397140306878325344416391980139425328180675153458900775140337000414276632003615343031996044028016278759828486078095973699786198339431663398635083246877824977392482895225948641082327218451256788484335014221251450694967450412000585918647045232084499077678763027791272300515234728583917448894490890121073318378883196137783317,
   166576907358796178193301238358532900583552772990505797200203954453123605739145731400968536856580643837949369547403141827970686989062675714138696041195691007279347784652085461417029386199599737368545531105493858646072544806236140224763407018240040449028783562988663563561173149040694731978532851938921919098515897721680148627299617216301399938876137472093977410211780982304360862923282643938068237616695221883503368032645202133934365451043377247601718113236639843124746264382987735180641238089257698342918425621,
   66994878788325609102581722256276809023495614533211274041962603203394863117145337601516811980536679117752400868619775992580921849995154261313906279862022946009813354250233453846865238746632665533816211691881945521064470118012304366516953355884809466514324228323031761988461291795789645463832500330679955750085571990771281731888480885050478293396901329563174780915265907309053483295404041004256177127170272873894499879847815986244540833689358345298951668464207825368602057538990780174231165014507003203651499173848662689834207986331929926438272,
   21022291649714678852340505464600117317053166308039656912833097682537469816789380907676351199826052657256316704435314797452569233265527232655944325453877688050480417349385702034514574569531080134608018348807584474862803096653924075966648868569579603616846904882114387559719712679917543862646199119071994594747448065050165533801360152708856542400262606081134722064432895872625646337696918652583452333326442560164864279405675622970432773320368512,
   636183040526656572195491427059894942638339840729828675599040351994055664494892598188893054598390361419431202558580692351218106175953514070181763509106191386446282633826976117921097492672326117195003697210759767202438819122753237654109425143607642514986667940956774609407283844902494635655986270902694023214968136332666547963758081215354872650655756466324931661882791336162460024767607253544833997010825116937337890176305107383212819557461077648649100178128131819489811975175552,
   7249089322002452652520606230618076245067261788933120863126666319286313302332421871203486864360968316793378256931267617687864601551564833639393726974395141300209399428349050928526576534242203371569265385552574064768933840947396091132085847182871682401348620309480509792493226010555794803041183972965107347992253593832762893746061422106656143282010450827958562452574526155268770794745665124269396668832960844224896,
   19431111984552336048287424270762109208326753846937952655986635040783777877423994819792691613886520626878075946070738814140860774749902864167414071343265161236199148680638123867361351338700538274844947775179159993482275901029379528183962071109269087094136845914912582635440626891205398209519741781491030907050865127412020052503481653222063917224088945291162725535122050552068365782300473856644462767140151650683825865231655747542105917028889919166782883823925476645583312142369,
   2371847794515938891227012981990413404884408151828300948196989724225710647439854584188409710928271592482008823004506656680041486714307303293803134384165739452885274358385369977576777714662198489328345919052250922230663420423429433219319861186983558097716310524440266455184153068412926284943202293740884183204635898978673387443719399178426121494935399420743145482152479395105079532093171057349620880985050942744364095658889560489519098235988218407,
   247456437464462755025434134002851712196188195061842514298719837327740372674133916272440183233557013060387887679853954940471776537307415993874412306361867337480308286879509418104139444875748409331473827879402283545132125312483460993235589355653275750970266462100789195389623014975907101207254475085458800273434760576,
   439524233943709792304113939539744547819287056405578676495070766369112681032689977679846971933901646008501185066053458098466119592519858779521541531010643537021926275174171466329575788747156054859602550605098677545726804815631884914707545482839792977968467595294704089915833868958818328365698614487798434003259309438860931649262674290011558926249659369509527575626548221413845376,
   2366332831159349043674938836313523636708479649619786818805163441141294676281240305051910341332383930993105539698899952976775782391395985817800477370278133505694092427646536793653665995294603563724203299837920632644488967121619089670723849806575949095,
   282823308417534411697768830672808007196032998611479547763551767396066879548356807399541308527091262516023178097122754397075360982565979628903514755956315051274646426595057577694224581650585154868361559002144389500799617250491979164209895875451507763314440869718522662082581128548288987922326747722479830872826986535,
   2369113766152731824969579991507468686660245464841849232776829953260446366061086321360792646339778754012172979969650199927992036999731971843700347855269720489096019849878857739337109143224547784036366180140550942309197366685269059404628920879129777453,
   878533109522634269869634560252865250590762055986752936196410422857060636762237098283152537436492063199617174439821929839872346255898999671181907532507418099696545628347775980599669271977791531949848704851245209904601899974788401539859144760147508949247930804305885428543221649119277,
   10115422063165697987456869268153660259615445107269029758607676380476736370588143117017997197112316648762925655232133919935651459795398407959310470837970263803013848110721437617665759956364409968626507679513664055740646906022471391958822509948162643646593600630289265036387727940457386119637813616079969147522776430324491338057656071548497823965421546495989981547467468179327368909482543156702232510615788647005035521647951960886049169725042034747592422617530403942049053826834731315383462972674660062384588160,
   29786417819588094160082936144145507497041583521953639825173867500460983961159649998156422839820271945763153148875518899446544495435990904195280549058254236287804231202762510127201125436279270523751448452062252465115394058102680225352106618558367964692971960299115198864253449375877626126620689594748870846238472652338733932307411427409782579356101520997016125263606599771316309376,
   3042960067881390278134688158269484873737009400666765360867235578444368570372149430918813278287986549393661696077502442942245757817915147516325720964877353831189051612691816253705168222891025940300292351612088944550118584074734477438970760513259887411,
   25708012538543823842024990184240241786433345397853380739059166615299304510976060075421885750802659617068768778732398587358110920488038952586391657201466912484362986618932747320271312947,
   2607553935599954108617494233648140351378583134007089977,
   3381216145488397252965725144961744213673875125023498258675670955531760952918420290137821199701747954918636770728383512059756326535635946689825649855197527337336264978643302631282524797101064156625423101803945168428196319451358209230928898502605127737,
   2605344282148581220601449984689919233844214509956029235,
   302690963780402346283078565967003002281953358265326704391842306938359848411544446661314770941728476151861522571249737267,
   3048244964289307897203130972010348765051949466723845469796406252878133152137162255460862990303319676695455313131694887274279371994122805380837556892031746196451087120721976473537846378703696151152905457333447654739765702707925623077764976508893289273,
   3383838287669335170329394712977343610542962449448897232350868308231445208887642034957549561543439512786461951134767837943741012277045070502929307931323974916690914310570242115385306055203499053576469030402412096837689734352859162753592079189368905279,
   1198361741335797585081099830948624157844121850173503753122939146338317227098020627772824411788391517754787022766048226783082549785128671978268849165503418004989081816872873628750858095099903224636967595725401272555651515353293488818117067997998364764212254960419769213892836620089728,
   1089527062546447127921470544952161405518439713877478348663171981375574684573920905557874992577633028258894955518406970509994664037920115958127886576200297412749832829732260664591373964289858715923271852224577220811698205996904958994905757275450413894725348804886013739432382598468224,
   3719469313323833627074380136304788394555720398235147435532078089192290788309063469078194832791996883935422305349908399339395440294989697327662220055438067113010998158614533382354448482089146664879281900286874421591800458914612195304879111193270149439,
   305110203284811405827332914283451383053416760114953771864932005527544240044326703283175333404384758041674321201465400895,
   3186764848683124700752932480130146971958893983336325445,
   2899439608735826060691899254518500586085107221996232261,
   3184555195231751812736888231171925854424525359285264703,
   3471880435179050452797921456783572240298312120625357887,
   3189044791237491577734714646671455338145163114355712325,
   3476370442232124696296252339832966361486192691890873419,
   3184555332255893091958487698037412036955434623309963583,
   1307400414418745873498078003843869425071010160686779401986787755573938847235311156287224353240344883623451604800844739811113055304578141012729744837192702546468645775350413100060059769560258975634114014178967566435192845438334791464067621505517180514488781562675676257476026338414208,
   4395978530166758245901665613556788868371349398558795276030338891132905698722856853994489961632555018165725414349801373006355872473762988694704384140727624596070595038978970907303635901240201020827313273591850097126729154180719993837811612764672812875,
   4060388797313847343874459114078417269060250710653149098144688341680017965644018106663820195162869641609569473415113010834117278974922851554861645035092546961185721889031430805434749737246120482395032301755867400086157431534479902188368377988408943691,
   4398602439798579910076517361872589431081325282985081401707344038429389368149016118028307339863602100855705801338056467752880745154566092366662028115712749806394865007939749605481839468948973987918366305496973060261878692000557620567550412331365545600,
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
   4736898338674183211546373446967837410953389995747733268227995118970218054122038369133261973407877333317365828512782262363247660985771427797561218750645139727227200605419664107399059894301468117664973043865873487498820486723185217327921317294536403543,
   457601566456075111492839912225726045798308120717065108791864086574208004211626673964258870117149983929107594146377593472,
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
  [18371717152563420724627915036435662501690564414442800464425505085740263150518676366652149855364689079290004820919700604412621646083445299722315199960651138577881106118198895527365377530535203658268389291350214978474415402569986798916303496412935416544574366087942022502761147498558082970512584684572373423501715011934704430309463433170240617949308722447880112786085712011180950929116542976544208247865337016194614063579703877769837590586888795206162903380166256550743068667759414678604209164863502870104712196840954614269832969595399705548243273440124165290717176041924701700750355621466936520242881002175827461642335847190094267344809991401699805948674194352422581802107518293116033676827090658687682297435109368819147169982507780066538953392598145874722795983878350234292176492023243390721430916224,
   4050566689725639667445833778959495072010797188365784480509340057942132523448865300429109630535830208810333845174384597310158983451174064447186556038411081408020798987357872704195738899176940948170057052428276875862254886865900183002336747668076027738289592821952713306141370415970872700355060030783411401993657866735640834492876341234335272000578077920135786486893348208976475690786618954592048337827116397198013338502492996679967034863432083680007577519355182363074731171508913701425765807651869935993543859072636446894909292714354922686043540613118859261301978135287080396688261315204185221759610402789417742451828574181662081185084151002116272044110672622356172947468,
   4938358583583737530258880387475541391075995290581862933815628521342192939269897111228863995867835939788770582479300368395529872569804193274594498944864424324959822515679976178248202253333148583303017046034464277923388430186044792819992218648031786984572868099194243080410068596463303796679552218680909604743855429823591178636068504341254045469741692447632421474934082458713358746155693247428542217838811775187469400499574168951174436924327091749252139020408034035201528481376356971754033643828080430581456075591205355948506826100458842466665361182495618767022936689241066231662179628401721064287878657687570,
   90128351992205939440006664452084156673617158578419363356257744334838862755756772649232395621021546819321145350562749729271984461091565427059589696375838708556245971984731220891409587739623946118878256769454962707739535589922765715691311766525245933118595499206054472131235835809772476997224455560313537991887359399327006574463181610502973814696110397601548989712862568572476020914834165038119322817960568184259721505778386626256552474936498856644450946523064486529593948254022293911003686989010448215856122944250985435097124545033018521572253313729629582456707814496682131368805826711167190517361963765632,
   88061653673329433868156032416759432982630241696593390660772195619503502989704167022337649816629438304338623630499099064183860900248172910870491948433539589471822251176205467150400422240143787299545985521032877010880573272499823518573837260048394794276641324996791515394284255607584555451957130208529268985327353194071232930356112362536277558163764557861482163680083213135830971722512806267825017445819132651904405351230162107299047478342208616117304164992711806811039014213150462390991899430684374834371117691477905725646302558945222915068627509383273278445045761640000197394785015377970656770163801606272,
   185785279745651444463078239149549864807865640495673681694537965771025262165433611406759379843147255653823913250956208986722568719771629628492298386750896421874742753139218059170193168078181137838994194198575345209789164085293980566719769787697854754656681944666611468589177453842328530481901291117843233928832862272590785263376494945603523776656084199299234615333045522394139146188517657329493975426241525337178654758786421695021854717078603904900088310738170208891551063927372058865494118417745324043061431704,
   11666959544536015999708637661885166753994128986065786533309060123287625645099235152397333389732469221441737573664742543467780996182069484458401622500293498638422868995974437182005858436882670252940970909158769412685009025626452947403770009912555170891252081013956421788100030287135853148321982193124462727086962064681797581430471382071874360459224380388546793531464929434774159895313141316341249285251399133162342673978066783344821528437493087963421889928546760043785875361182,
   699747731361066671234611135456643783693254819553457700953345870447337691355612985070095652951665898843475615761825981697093181350642170314475489552764966017434542003720056836500498028966010531379893595809807462316158984276614933003639424858142452300076768847811476848884443913531346831366686900623701410805553769869725149790535453135776431743162343328958697014631948510347421574863873938468831912507025849906475285197921053191035002587521723538875642568128946089286784184786048,
   6644741595364103134478017812926860885435881307081170292681056206347348780926502508252483106586037006572312344918173546331656694116434328735164555471438092637369055417930541685910477183217045822665571037476401996196386042676843538329476866850554196952814729234672786174055050606233085547785145566629655854514421133695371233017908463316281095986414099321610099099477017441824228599477748830687297959706034392010910,
   21542971265137226221586515756313361652033652965078441465806168782241810509957900886607480197622517371015145851277441507230174277334200357103378797500784219569839421062654809192489038494608302633674558902162934385551281894090420586607885465982428194809854672705724114701592297229357595218681075479145607812952392054499947367461025447931387574711929304122342463296732796061295595863763172242766409342507224096241057085250046765276196506234202398429765986478454375786281630253092,
   1125434553805120045494218861077097189420174740052240964172717395913566230102102625626926949595962458166213232551064325949013860975695988888523424954567424084575811623591962808785993118924259578368812361315015708666287414859369357126312355822415084033962701857419600321262251038321811227324289386842812889108412663968707694308246272570057474972205728364087725079834560557338361744465319470067056607540265839563998892520047158155344187798444274622435154271787438005341611629721178119302531149398574649315559552,
   713036741223415265145284940165157920122764377852351230462946842394827312620572420536236122496618485906007325732633537660830957571558868420607226761583375178205325739539392206898005837490652958571601418828985373795748813666642530376082894034978193987264306868035708029409622002504612,
   75185580832016218393404599045913176162625935118139741361448066601783405058963633582779437502917566596657641675811933134836067936110744745996993747660381289479899933539131754051933294548581930743881630547283030791432978737502144736767721789338645135322487696390915766774170742761688411843444436836439898418279179065192247218744853143029212521239466,
   817075792433848335564377893380894780814486505236182722995912929118414143121575844406377322645779139640079869704602284648221341463073937045076988222853118426628146527926799831297710944166082389386844248399372979016531291943713876684863328964078246443563770092315073100564501008298112,
   822849201139072767139808421424997514935592512865515461890438183272970203215991390945044425409656600237431420457322505333977064760073350869271798607530145300459736632134073706411721901962897682760815308971297241114297916085365159652379544517251517438341290791660527372017947230869162,
   26581071915557792728868392479506839158771221257954809064668487236389046344860895953868455994911475105015855122726528839410359054558907168794539915860034153480380929478732554544150108159971178707296426658224543330106446902666637586662270629522507922367076940470618571414433687617584,
   2345676281336288179003004992751707569396728182142258694789876739577511876823237174408687312037582455468868962811303474487551129847557595436394633455747562393922304558310765822755205063453790894400391185553171696519840146188673487419922219435071673826727574723021695116890002672579203146911644219486398243162993447106542518751932646420907851464746,
   3356419400691990844657381462356885125651543438983062575472708003529273654062822535919765187317413936432624542295790867139997890130315054975127473177689161322536787272871854705805750225752206153749545961027894902940526727321554591599020658478536749948551158587872416766784539888877881871420993643450941838267451248692318927790391326962754142747589065394815050503672804083867089792191622515216684527716298351848171699774999301179816076204167928240,
   31902076264279217221843895363789508884205712224643908636001006196169391626701667619086616394845036071029827754957375668752892842728666373049274356969837090702347181124551883543112982216327394662393662221255160279576074174685958516943593560263885119636842217815683293072496636218460930327647844482571173701715489039968701163163300415647955350325483048107750750434358469380301718400,
   26793826012767295825251948756233964078833860990004994171880531095721408095041148381164829037585648206405304574481590652494866104524562794500521797410918641941497053004292197186001272027982020452979500062478448810430167143040028199482920398567852235063395853634698350227782762709040,
   30500799520962707491760662731145421284043331759010034239649505504025131080193576219238906035466121298916496736715298597237570528013206916794580519106431259971950954314146208812364939318,
   2460541554939796738856712926146090370497871697641576880,
   2876475210331349221730672697932058270834904830132279388189276108294286202375787837463871563645649965752389153249913897700206880470419195205091393455541665674197150891871927385219950706245119680161069593803623719191812487612752016345191210133997230518,
   2752356662808738590362231292191969214724925946321542332,
   2750129471320797190815781544769975706030618598519545014,
   32537266648182810110238762805524922582954644750497863312310080148486408061594986213373364747954480481541566993776068677919234768072825824852288508010367203372917292628543878304740429149144987782809226666108674616979782883333670769649772241257017875437082495671089008406579947847740,
   39929265701485335479977606153282339231003028316037098115018664994235824608662043019816699099271403465295335333458710064092979595904028853997711180109743193452319044405570341733130631370059651359829336771193995531525549431800780109244026594808038399083570581244847217677318943227958,
   3550156130338694469360772525951557292128743037208541537459204656881894441321169847822330365533936960298049584760980378556104715683643697877554053176476272278823404595134129017942627325198275381618759104799659576140847340971618468469324171802785456060,
   3552985984464142482767874875414713571604593784771599400346796329275945113313068989173193221971466353786371852330278896271251175844749788714849814388094237671009431543561430386527747063965094101757641157102818691708163603091681575517157542779360845762,
   45672658799389788632446594654646929974873873184682049611123044275715098429878170006007510042097650864663042880406329096630856274183220752029274086538660357768536756673361293692247168414791600749532218584138998049354948308943360758007948505946473878737569619754458993277182078009404,
   350620436767365593037054630898514234756036176497150362231598159124492252606472436451323281608473162432202624024025448514,
   3039752468022967330992151172628096991078182546970812348,
   3041979659510908730538600920050090499772489894772809666,
   3331567575891909182497669538673975835305236795650777788,
   3329340384403967782951219791251982326610929447848780482,
   3044259739089221394553096866542877486388353603233423304,
   3041979934612967854673921394843088486788106979793575874,
   3618910489804328681641992413805298143574741654420104648,
   4229495523093876483588469763895033445483816445423729612111113932973272186643609580515394056944116406315997455162892268201871132437838582170462474990812215505104121069619347135487559412810153904702435332326258513642099555783665394003597243495717414338,
   60563077637657631694698097920738840662588310959224173415042541037875415841121916633426570169447069886694245610029343823308686794847946532185303744455674500175782561211726327018321565668784067500176453975790692050906705220918756092441179565461058356293641314681958826360906519986248,
   63806980388179892455099834973882495661385603555571070798473165490710979751016861849339040325406678372383476464452914993477476089432940857621476211389617132492639599024748294899535240599458831288764256921884316878714731952476237612201622762306340751441954933817141881043940463132750,
   13025123371864613510782602166543215185861108301341446104189031170922601941696327768491535861705810102762017006753989179576593737068789556540852024615492122484640894875664522383204445352258790532785159887957090410669512,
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
   65876291160959168771826361410525707079640888813942194533748482773216220618814448379348,
   96353150277746344827494721084182213666410516109798134615582962442506751413089836494382674981870207744321878573443961613450278817399415894526567401706375354632056618502521827371469453404393769194298955585674989015590687422867300038321759156586874829849691015169395507800738832760922,
   1362385449956300866431988856268306944923721850646984451688772970444728018033337152482260,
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
theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R2.H2 := by
  intro p hp h s hs
  have odd : p%2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3 ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero e)
    omega
  have result : Target 1 p 1 ∧ Target 1 p 5 := by
    by_cases hm : p < 10000
    · rcases small p odd h3 h hm with ⟨a, ha⟩|both
      · exact fromGood h3 ha
      · exact both
    · obtain ⟨a, ha⟩ := near p odd (by omega)
      exact fromGood h3 ha
  rcases hs with rfl|rfl
  · exact result.1
  · exact result.2
