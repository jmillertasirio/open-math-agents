import Indices

/-!
# Short certificates of individual representations

The search for indices may be carried out externally. Only the elementary
conditions below need to be checked in Lean.
-/
namespace PentagonalTable
open OMA.S_oeis_a373421 OMA.R_oeis_a373421_R1_H2_R2.PracticalPentagonal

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
  1 ≤ a ∧ 0 < c ∧ 0 < q ∧ c ≤ weight a b + 1 ∧
  q ≤ c * weight a b + 1 ∧ (2^a*3^b)*c*q + polygonal k = n

instance (n a b c q k : ℕ) : Decidable (certificate n a b c q k) := by
  unfold certificate
  infer_instance

theorem of_certificate (n a b c q k : ℕ) (h : certificate n a b c q k) :
    IsRepresentable n := by
  obtain ⟨ha,hc,hq,hl,hu,he⟩ := h
  rw [weight_sum] at hl hu
  have h₁ := practical_mul (practical_smooth a b ha) hc hl
  have h₂ := sigma_mul_lower c (2^a*3^b) hc (by positivity)
  rw [Nat.mul_comm c (2^a*3^b)] at h₂
  exact ⟨_,k,practical_mul h₁ hq (hu.trans (Nat.add_le_add_right h₂ _)),he⟩

/-- A separate check for a concrete list of numerical certificates. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def accepts (r : Row) : Bool :=
  let (n,a,b,c,q,k) := r
  decide (certificate n a b c q k)

theorem of_rows {rows : List Row} (h : rows.all accepts = true)
    {n : ℕ} (hn : n ∈ rows.map Prod.fst) : IsRepresentable n := by
  obtain ⟨⟨t,a,b,c,q,k⟩,hmem,he⟩ := List.mem_map.mp hn
  change t = n at he
  subst t
  exact of_certificate n a b c q k (of_decide_eq_true <| List.all_eq_true.mp h _ hmem)

end PentagonalTable
