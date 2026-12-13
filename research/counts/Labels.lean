import Surfaces
import Shell

/-! The central coefficient of the weighted sum and the number of labels. -/
namespace Peaks

open SunRatio

/-- The auxiliary integer k counts complete residue blocks fitting below √X/2. -/
structure Band (q M : ℕ) where
  b : ℕ
  X : ℕ
  k : ℕ
  kpos : 0<k
  cop : (4*q).Coprime M
  away : M.Coprime 12
  lo : 2*(4*q*M*k)≤X.sqrt
  hi : X.sqrt≤4*(4*q*M)*k

variable {q M : ℕ} [NeZero M] (B : Band q M)

abbrev Label := {w : ZMod M × ℕ // B.X<w.2 ∧ w.2<B.X+8*(4*q*M)*B.X.sqrt ∧
  w.2 ≡ B.b [MOD q] ∧ w.1^2+12*(w.2:ZMod M)+2=0}

def address (u : Label B) : ZMod M × Fin (8*(4*q)*B.X.sqrt) :=
  (u.val.1,⟨(u.val.2-B.X)/M,by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne M)),
      show 8*(4*q)*B.X.sqrt*M=8*(4*q*M)*B.X.sqrt by ring]
    have := u.property
    omega⟩)

theorem address_injective : Function.Injective (address B) := by
  intro u v h
  apply Subtype.ext
  have e : u.val.1=v.val.1 := congrArg (fun t => t.1) h
  have y : (u.val.2-B.X)/M=(v.val.2-B.X)/M := congrArg (fun t => t.2.val) h
  refine Prod.ext e ?_
  have a := u.property.2.2.2
  have b := v.property.2.2.2
  rw [e] at a
  have f : u.val.2 ≡ v.val.2 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime B.away
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    linear_combination a-b
  have g := Nat.lt_div_mul_add (a:=u.val.2-B.X) (Nat.pos_of_ne_zero (NeZero.ne M))
  have l := Nat.lt_div_mul_add (a:=v.val.2-B.X) (Nat.pos_of_ne_zero (NeZero.ne M))
  have r := Nat.div_mul_le_self (u.val.2-B.X) M
  have s := Nat.div_mul_le_self (v.val.2-B.X) M
  rw [y] at g r
  have h₁ := u.property.1
  have h₂ := v.property.1
  exact le_antisymm (f.le_of_lt_add (by omega)) (f.symm.le_of_lt_add (by omega))

instance finiteLabel : Finite (Label B) := Finite.of_injective _ (address_injective B)

theorem label_bound : Nat.card (Label B) ≤ M*(8*(4*q)*B.X.sqrt) := by
  simpa only [Nat.card_prod,Nat.card_zmod,Nat.card_fin] using
    Nat.card_le_card_of_injective (address B) (address_injective B)

def shifted (j : ℤ) (n : ℕ) := ((n:ℤ)+j).toNat

abbrev Records (j : ℤ) := Σ w : Label B, Reps (shifted j w.val.2)

variable [NeZero q]

theorem low_bound :
    Nat.card (Surface (ZMod M) 0)*(B.k*B.k) ≤ Nat.card (Records B 0) := by
  classical
  obtain ⟨r,hr⟩ := seed B.b q
  let A := Surface (ZMod M) 0 × Fin B.k × Fin B.k
  let t (u : A) := point B.cop r B.X u.1.val.2 u.2.1 u.2.2
  let n (u : A) := value (t u)
  have land (u : A) : (u.1.val.1,n u) ∈
      {z : ZMod M × ℕ | B.X<z.2 ∧ z.2<B.X+8*(4*q*M)*B.X.sqrt ∧
        z.2 ≡ B.b [MOD q] ∧ z.1^2+12*(z.2:ZMod M)+2=0} := by
    have bounds := point_bound B.cop r B.X u.1.val.2 u.2.1.isLt u.2.2.isLt B.lo
    have e := coordinates B.cop r B.X u.1.val.2 u.2.1 u.2.2
    have l : poly r=↑(4*n u+1 : ℕ) := by
      rw [← e.1]
      exact cast_value3 _ _
    have g : poly u.1.val.2=↑(4*n u+1 : ℕ) := by
      rw [← e.2]
      exact cast_value3 _ _
    refine ⟨bounds.1,bounds.2,?_,?_⟩
    · apply Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ)≠0)
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      rw [←ZMod.natCast_eq_natCast_iff]
      exact l.symm.trans hr
    have w := u.1.property
    rw [g] at w
    push_cast at w
    change u.1.val.1^2+12*(n u:ZMod M)+2=0
    linear_combination w
  let label (u : A) : Label B := ⟨(u.1.val.1,n u),land u⟩
  let f (u : A) : Records B 0 :=
    ⟨label u,⟨t u,by change n u=shifted 0 (n u);simp [shifted]⟩⟩
  have hinj : Function.Injective f := by
    intro u v eq
    have e : t u=t v := congrArg (fun s => s.2.val) eq
    have a : u.1.val.1=v.1.val.1 := congrArg (fun s => s.1.val.1) eq
    have g := point_injective e
    exact Prod.ext (Subtype.ext (Prod.ext a g.1)) (Prod.ext (Fin.ext g.2.1) (Fin.ext g.2.2))
  let : Fintype (Label B) := Fintype.ofFinite _
  simpa only [A,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective f hinj

end Peaks
