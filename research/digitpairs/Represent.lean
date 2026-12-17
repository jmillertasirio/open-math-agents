import Split

namespace DigitPairs
namespace Rotation

open Finset

/-- Multiplication by ten is transitive on nonzero residues modulo P. -/
theorem reach {x r : ℕ} (hx : ¬ P ∣ x) (hr : ¬ P ∣ r) :
    ∃ i : ℕ, 10^i*x ≡ r [MOD P] := by
  have : Fact (Nat.Prime P) := ⟨prime⟩
  have hn : (x : ZMod P) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hx
  have hn' : (r : ZMod P) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hr
  have ht : (10 : ZMod P) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 10 P).mp
      (by decide : ¬ P ∣ 10)
  let f := fun i : ℕ => (10 : ZMod P)^i * x
  have inj : Set.InjOn f (↑(range (P-1)) : Set ℕ) := by
    intro i hi j hj he
    have ho : orderOf (10 : ZMod P) = P-1 := order_next
    have hh := mul_right_cancel₀ hn he
    apply pow_injOn_Iio_orderOf (x := (10 : ZMod P)) _ _ hh
    · exact Set.mem_Iio.mpr (ho.symm ▸ mem_range.mp hi)
    · exact Set.mem_Iio.mpr (ho.symm ▸ mem_range.mp hj)
  have full : (range (P-1)).image f = univ.erase (0 : ZMod P) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨mul_ne_zero (pow_ne_zero _ ht) hn,mem_univ _⟩
    rw [card_image_of_injOn inj, card_range,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have hm : (r : ZMod P) ∈ (range (P-1)).image f := by
    rw [full]
    exact mem_erase.mpr ⟨hn',mem_univ _⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  refine ⟨i,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hi

def Representative (r u : ℕ) : Prop :=
  u = r*P ∨ ∃ j < P, u = r+P*j

theorem normalize_input {u r : ℕ} (hu : ¬ P^2 ∣ u) (h0 : 0 < r) (hr : r < P) :
    ∃ i v, Representative r v ∧ 10^i*u ≡ v [MOD P^2] := by
  have hn : ¬ P ∣ r := Nat.not_dvd_of_pos_of_lt h0 hr
  by_cases hp : P ∣ u
  · obtain ⟨a,rfl⟩ := hp
    have ha : ¬ P ∣ a := fun h => hu (by rw [sq]; exact Nat.mul_dvd_mul_left _ h)
    obtain ⟨i,hi⟩ := reach ha hn
    refine ⟨i,r*P,Or.inl rfl,?_⟩
    rw [mul_left_comm,mul_comm r P,sq]
    exact hi.mul_left' P
  obtain ⟨i,hi⟩ := reach hp hn
  let v := 10^i*u % (P^2)
  have hv : v < P^2 := Nat.mod_lt _ (by decide)
  have hm : v%P = r := by
    unfold v
    rw [Nat.mod_mod_of_dvd _ (by decide : P ∣ P^2)]
    exact Eq.trans hi (Nat.mod_eq_of_lt hr)
  have he := Nat.mod_add_div v P
  rw [hm] at he
  refine ⟨i,v,Or.inr ⟨v/P,?_,he.symm⟩,(Nat.mod_mod _ _).symm⟩
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < P)).mpr (by rw [← sq]; exact hv)

theorem part {R x : ℕ} (hc : (P^2).Coprime R) :
    ∃ u, x ≡ R*u [MOD P^2] := by
  let e := (P^2).totient
  have he : 0 < e := Nat.totient_pos.mpr (by decide)
  have hh := (Nat.ModEq.pow_totient hc.symm).mul_right x
  refine ⟨R^(e-1)*x,?_⟩
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
  simpa only [one_mul] using hh.symm

end Rotation
end DigitPairs
