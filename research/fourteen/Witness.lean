import Listed

/-!
# Short certificates of individual representations

The search for indices may be carried out externally. Only the elementary
conditions below need to be checked in Lean.
-/
namespace TetradecagonalTable
open OMA.S_oeis_a373617 PracticalTetradecagonal

def weight (a b : ℕ) := (2^(a+1)-1)*((3^(b+1)-1)/2)

theorem weight_sum (a b : ℕ) :
    weight a b = ∑ d ∈ (2^a*3^b : ℕ).divisors,d := by
  have hc : (2^a).Coprime (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow Nat.prime_two,
    Nat.sum_divisors_prime_pow Nat.prime_three]
  have h (m n : ℕ) (hm : 1 < m) :
      (m^(n+1)-1)/(m-1) = ∑ i ∈ Finset.range (n+1),m^i := by
    have hg := geom_sum_mul_of_one_le (n:=n+1) (show 1 ≤ m by omega)
    rw [← hg,Nat.mul_div_cancel _ (by omega : 0 < m-1)]
  exact congrArg₂ Nat.mul (by simpa only [show (2:ℕ)-1=1 by decide, Nat.div_one] using h 2 a (by decide))
    (h 3 b (by decide))

/-- An explicit product certificate. No primality tests are needed. -/
def certificate (n a b c q k : ℕ) : Prop :=
  (1 ≤ a ∨ (a = 0 ∧ b = 0)) ∧ 0 < c ∧ 0 < q ∧
  Nat.gcd (2^a*3^b) c = 1 ∧ c ≤ weight a b + 1 ∧
  q ≤ weight a b * subtotal c c + 1 ∧
  (2^a*3^b)*c*q + polygonal k = n

instance (n a b c q k : ℕ) : Decidable (certificate n a b c q k) := by
  unfold certificate
  infer_instance

theorem of_certificate (n a b c q k : ℕ) (h : certificate n a b c q k) :
    IsRepresentable n := by
  obtain ⟨hab,hc,hq,hg,hl,hu,he⟩ := h
  have hpr : IsPractical (2^a*3^b) := by
    rcases hab with ha | ⟨rfl,rfl⟩
    · exact practical_smooth a b ha
    · simpa using practical_one
  have ht : (2^a*3^b).Coprime c := hg
  rw [weight_sum] at hl hu
  rw [subtotal_full c hc, ← Nat.Coprime.sum_divisors_mul ht] at hu
  exact ⟨_,k,practical_mul (practical_mul hpr hc hl) hq hu,he⟩

end TetradecagonalTable
