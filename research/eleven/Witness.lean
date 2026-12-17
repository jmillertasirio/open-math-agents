import Listed

/-!
# Certificates for individual 11-gonal representations

All four factors can be specified without factoring the practical summand.
The type below is also the specification of the Python certificate checker.
-/
namespace HendecagonalTable
open OMA.S_oeis_a373615 Hendecagonal

def certificate (n a b c e q k : ℕ) : Prop :=
  (1 ≤ a ∨ (a = 0 ∧ b = 0)) ∧ 0 < c ∧ 0 < q ∧
  c ≤ geom 2 a * geom 3 b + 1 ∧
  q ≤ c^e * (geom 2 a * geom 3 b) + 1 ∧
  2^a*3^b*c^e*q + polygonal k = n

instance (n a b c e q k : ℕ) : Decidable (certificate n a b c e q k) := by
  unfold certificate
  infer_instance

theorem of_certificate (n a b c e q k : ℕ) (h : certificate n a b c e q k) :
    IsRepresentable n := by
  obtain ⟨hab,hc,hq,hw,hu,he⟩ := h
  exact represented ⟨_,k,valid hab hc hq hw hu,he⟩

end HendecagonalTable
