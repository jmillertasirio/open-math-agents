import Stamp

/-! Counting representations of a neighbour of a labelled input. -/
namespace Peaks
open SunRatio

variable {q M : ℕ} [NeZero q] [NeZero M] (B : Band q M)
variable {j : ℤ} (hj : j.natAbs ≤ B.X.sqrt) (ht : 8≤B.X.sqrt)

omit [NeZero q] [NeZero M] in
include hj in
theorem lies (a : Records B j) :
    a.1.val.1^2+3*poly (cast3 M a.2.val)-1=↑(12*j : ℤ) := by
  rw [cast_value3]
  have h := congrArg (Int.cast : ℤ → ZMod M) (unshift B hj a)
  push_cast at h ⊢
  rw [h]
  linear_combination a.1.property.2.2.2

def encode (a : Records B j) : Surface (ZMod M) (12*j) × Token (4*q) B.k :=
  (⟨(a.1.val.1,cast3 M a.2.val),lies B hj a⟩,
    compress (show 0<4*q*M from Nat.pos_of_ne_zero (NeZero.ne _)) B.hi (sized B hj ht a))

theorem encode_injective : Function.Injective (encode B hj ht) := by
  intro a b e
  have r : (a.1.val.1,cast3 M a.2.val)=(b.1.val.1,cast3 M b.2.val) :=
    congrArg (fun z => z.1.val) e
  have k : stamp (4*q) M B.X.sqrt a.2.val=stamp (4*q) M B.X.sqrt b.2.val :=
    congrArg (fun z : Surface (ZMod M) (12*j) × Token (4*q) B.k => expand z.2) e
  have u := (Prod.mk.inj r).1
  have v := stamp_unique (show 0<4*q*M from Nat.pos_of_ne_zero (NeZero.ne _)) (sized B hj ht a) (sized B hj ht b)
    (Prod.mk.inj r).2 k (nearby B hj a b) (nearby B hj b a)
  have y : a.1.val.2=b.1.val.2 := by
    have g := unshift B hj a
    have h := unshift B hj b
    rw [v] at g
    omega
  refine Sigma.ext (Subtype.ext (Prod.ext u y)) ?_
  exact (Subtype.heq_iff_coe_eq (by intro x;rw [y])).mpr v

include hj ht in
theorem neighbour_bound (h : Nat.card (Surface (ZMod M) (12*j))≤M^3) :
    Nat.card (Records B j) ≤ 49152*(4*q)^3*M^3*(B.k*B.k) := by
  apply le_trans (Nat.card_le_card_of_injective _ (encode_injective B hj ht))
  simp only [Token,Nat.card_prod,Nat.card_fin]
  exact (Nat.mul_le_mul_right _ h).trans (by apply le_of_eq;ring)

end Peaks
