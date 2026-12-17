import Represent

namespace DigitPairs
namespace Rotation

theorem Split.nonzero {k R x y : ℕ} (S : Split k R x y)
    (hr : 10^k ≡ H [MOD P^2]) : ¬ P^2 ∣ x := by
  intro hx
  have hm : P ∣ P^2 := by decide
  have hd := hm.trans (dvd_mul_right (P^2) R)
  have he : 10^k*x ≡ x [MOD P^2 * R] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul S.coprime).mp
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hx _)).trans
      (Nat.modEq_zero_iff_dvd.mpr hx).symm, by simpa only [one_mul] using S.fixed.mul_right x⟩
  have hy := Nat.ModEq.of_dvd hd (S.tracks.inherit S.positive he)
  have hy' : y*H ≡ y*1 [MOD P] := by
    rw [mul_comm y H, mul_one]
    exact ((hr.of_dvd hm).symm.mul_right y).trans hy
  apply S.reduced P prime hd
  refine ⟨hm.trans hx,?_⟩
  by_contra hn
  exact (by decide : ¬ H ≡ 1 [MOD P])
    (Nat.ModEq.cancel_left_of_coprime (prime.coprime_iff_not_dvd.mpr hn).gcd_eq_one hy')

/-- Four synchronized copies. Only the common digit rule, input translations,
and one relation on the outputs will be needed by the finite check. -/
def Trial (u : ℕ) : Prop :=
  ∃ R x y z : ℕ, 0 < R ∧ (P^2*R).Coprime 10 ∧
    (∀ j : ℕ, Tracks (P^2*R) (z^j*x) (z^j*y)) ∧
    (∀ j : ℕ, z^j*x+R*u ≡ x+R*(H^j*u) [MOD P^2*R]) ∧
    (y+z^2*y ≡ z*y+z^3*y [MOD P^2*R])

theorem translate {R z x u : ℕ} (hc : Nat.Coprime (P^2) R)
    (hz : z ≡ 1 [MOD R]) (hr : z ≡ H [MOD P^2])
    (hx : x ≡ R*u [MOD P^2]) (j : ℕ) :
    z^j*x+R*u ≡ x+R*(H^j*u) [MOD P^2*R] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  constructor
  · have he := ((hr.pow j).mul hx).add hx.symm
    rw [mul_left_comm (H^j), add_comm _ x] at he
    exact he
  · have he := (hz.pow j).mul_right x
    rw [one_pow,one_mul] at he
    exact he.add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right R u)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right R _)).symm)

theorem balance {R z : ℕ} (hc : Nat.Coprime (P^2) R)
    (hz : z ≡ 1 [MOD R]) (hr : z ≡ H [MOD P^2]) (y : ℕ) :
    y+z^2*y ≡ z*y+z^3*y [MOD P^2*R] := by
  have he : 1+z^2 ≡ z+z^3 [MOD P^2*R] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    constructor
    · exact ((hr.pow 2).add_left 1).trans
        ((by decide +kernel : 1+H^2 ≡ H+H^3 [MOD P^2]).trans (hr.add (hr.pow 3)).symm)
    · exact ((hz.pow 2).add_left 1).trans (hz.add (hz.pow 3)).symm
  simpa only [add_mul,one_mul] using he.mul_right y

theorem Split.trial {k R x y r : ℕ} (S : Split k R x y)
    (hr : 10^k ≡ H [MOD P^2]) (h0 : 0 < r) (hlt : r < P) :
    ∃ v, Representative r v ∧ Trial v := by
  obtain ⟨u,hu⟩ := part (x := x) S.coprime
  have hn : ¬ P^2 ∣ u := fun h => S.nonzero hr (Nat.modEq_zero_iff_dvd.mp
    (hu.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h R))))
  obtain ⟨i,v,hv,hi⟩ := normalize_input hn h0 hlt
  have he := hu.mul_left (10^i)
  rw [mul_left_comm] at he
  have hx := he.trans (hi.mul_left R)
  refine ⟨v,hv,R,10^i*x,10^i*y,10^k,Nat.pos_of_mul_pos_left S.positive,
    S.decimal,?_,translate S.coprime S.fixed hr hx,balance S.coprime S.fixed hr _⟩
  intro j
  rw [← pow_mul]
  exact (S.tracks.rotate i).rotate _

end Rotation
end DigitPairs
