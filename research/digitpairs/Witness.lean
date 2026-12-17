import Orbit
import Boundary

namespace DigitPairs

theorem nines {b : Digit} {v : List Digit}
    (he : cycleDiff (b::v) = base (b::v)) :
    base (b::v) ∣ 11*value (b::v) := by
  have hh := nine_sum b (b::v) he
  rw [List.headD_cons, show 10^(b::v).length = base (b::v) + 1 by
        unfold base; exact (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).symm,
      Nat.add_mul, one_mul, Nat.mul_add, Nat.mul_one] at hh
  apply (Nat.dvd_add_left (dvd_mul_right (base (b::v)) b.val)).mp
  rw [show 11 * value (b::v) + base (b::v)*b.val = 10*base (b::v) by omega]
  exact dvd_mul_left _ _

theorem Reduced.proper {W X Y g Q x y : ℕ} (R : Reduced W X Y g Q x y)
    (hn : ¬W ∣ 9*X) : ¬Q ∣ 9 := by
  intro hd
  apply hn
  rw [R.den,R.num,mul_left_comm 9 g]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left hd _)

theorem Reduced.not_nines {W X Y g Q x y : ℕ} (R : Reduced W X Y g Q x y)
    (hn : ¬Q ∣ 9) (hs : IsSquare Q) (he : Y = W) (ht : W ∣ 11*X) : False := by
  rw [R.diff,R.den] at he
  have hy := Nat.eq_of_mul_eq_mul_left R.gpos he
  have hc : Q.Coprime x := Nat.coprime_of_dvd fun p hp hd hx =>
    R.minimal p hp hd ⟨hx,hy.symm ▸ hd⟩
  rw [R.den,R.num,mul_left_comm 11 g] at ht
  have hh := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left R.gpos ht)
  rcases (show Nat.Prime 11 by decide).eq_one_or_self_of_dvd Q hh with h1 | h2
  · exact hn (h1.symm ▸ one_dvd 9)
  · obtain ⟨k,hk⟩ := hs
    rcases lt_or_ge k 4 with hk' | hk' <;> nlinarith

/-- Core constraints on the reduced fractions coming from the upper block.
The output numerator here has already been rotated one place. -/
structure Witness (w Q x y : ℕ) : Prop extends Pair Q x y where
  square : IsSquare Q
  proper : ¬Q ∣ 9
  width : 0 < w
  divides : Q ∣ 10^w-1

theorem Witness.big {w Q x y : ℕ} (H : Witness w Q x y) : 1 < Q := by
  have h := H.positive
  by_contra! he
  exact H.proper (by rw [show Q = 1 by omega]; exact one_dvd _)

theorem Leading.witness {b : Digit} {v hi : List Digit} {e i j : ℕ}
    (L : Leading b v hi e i j) :
    ∃ Q x y : ℕ, Witness (v.length+1) Q x y := by
  obtain ⟨hw,_,hc⟩ := base_properties b v
  obtain ⟨g,Q,x,y,R⟩ := reduce_fraction hw (value (b::v)) (cycleDiff (b::v))
  have hd : Q ∣ base (b::v) := by rw [R.den]; exact dvd_mul_left _ _
  have hc' := hc.of_dvd_left hd
  have hs := R.square hc' L.input L.output
  have h9 := R.proper L.nonconstant
  have hb : value (b::v) < base (b::v) := by
    apply lt_of_le_of_ne (value_bound _)
    intro h
    exact L.nonconstant (by rw [h]; exact dvd_mul_left _ _)
  have he : cycleDiff (b::v) < base (b::v) := by
    apply lt_of_le_of_ne (edge_bound _ _)
    intro h
    exact R.not_nines h9 hs h (nines h)
  exact ⟨Q,x,10*y,R.pair hc' ⟨b,v,rfl,rfl,rfl,hb,he⟩,hs,h9,by omega,hd⟩

theorem from_samples (H : OMA.R_oeis_a087597_R1.H2) :
    ∃ w Q x y : ℕ, Witness w Q x y := by
  obtain ⟨lo,u,mid,v,hi,a,b,ht,hw,i,di,j,dj,hdi,hdj,hs⟩ := H
  exact ⟨v.length+1,(leading_of_samples lo u mid v hi a b ht hw i di j dj hdi hdj hs).witness⟩

theorem Witness.prime {w Q x y : ℕ} (H : Witness w Q x y) :
    ∃ p : ℕ, Wieferich10 p ∧ p ∣ Q ∧ ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ p :=
  H.greatest H.big H.square

end DigitPairs
