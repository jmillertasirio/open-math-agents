import Trial

namespace DigitPairs
namespace Rotation

/-- What remains to be excluded after normalizing the input. -/
def Unresolved (r : ℕ) : Prop := ∃ v, Representative r v ∧ Trial v

theorem route {Q r : ℕ} (J : Joint Q)
    (realize : P^2 ∣ Q → ∃ q x y, q ∣ Q ∧ P^2 ∣ q ∧ Pair q x y)
    (h0 : 0 < r) (hlt : r < P) :
    (∃ p, Outside p ∧ p^2 ∣ Q) ∨ Unresolved r := by
  by_cases he : ∃ p, Outside p ∧ p^2 ∣ Q
  · exact Or.inl he
  have no : ∀ p, Outside p → p ∣ Q → False :=
    fun p hp hd => he ⟨p,hp,sq_dvd hp.1.1 hd J.square⟩
  obtain ⟨p,hp,hu,hd,_⟩ := J.large
  have heq : p = P := by
    by_contra hn
    exact he ⟨p,⟨hp,hu,hn⟩,hd⟩
  subst p
  obtain ⟨q,x,y,hq,hs,pair⟩ := realize hd
  obtain ⟨R,S⟩ := split_K J no hq hs pair
  exact Or.inr (S.trial root h0 hlt)

theorem certificate {r : ℕ} (H : OMA.R_oeis_a087597_R1.H2)
    (h0 : 0 < r) (hlt : r < P) : (∃ p, Outside p) ∨ Unresolved r := by
  obtain ⟨w,Q,x,y,W⟩ := from_samples H
  rcases route W.joint (fun hd => ⟨Q,x,y,dvd_refl _,hd,W.toPair⟩) h0 hlt with
    ⟨p,hp,_⟩|hu
  · exact Or.inl ⟨p,hp⟩
  exact Or.inr hu

theorem blocks {s : Finset Block} {r : ℕ} (hs : IsSquare (s.lcm Block.den))
    (hv : ∃ u ∈ s, ∃ d ∈ u.word, d ≠ u.units) (h0 : 0 < r) (hlt : r < P) :
    (∃ u ∈ s, ∃ p, Outside p ∧ p^2 ∣ u.den) ∨ Unresolved r := by
  obtain ⟨v,hv,d,hd,hne⟩ := hv
  have hn : ¬ s.lcm Block.den ∣ 9 :=
    fun h => hne (v.constant_of_small ((Finset.dvd_lcm hv).trans h) d hd)
  have J := joint (fun u _ => u.realized) hs hn
  have member : P^2 ∣ s.lcm Block.den → ∃ q x y,
      q ∣ s.lcm Block.den ∧ P^2 ∣ q ∧ Pair q x y := by
    intro h
    obtain ⟨u,hu,h2⟩ := one_member prime (by decide : 0 < 2) J.positive.ne' h
    obtain ⟨x,y,hp⟩ := u.realized.resolve_left (fun h11 =>
      (by decide : ¬ P^2 ∣ 11) (h2.trans h11))
    exact ⟨u.den,x,y,Finset.dvd_lcm hu,h2,hp⟩
  rcases route J member h0 hlt with ⟨p,hp,h2⟩|hu
  · obtain ⟨u,hu,hp'⟩ := one_member hp.1.1 (by decide : 0 < 2) J.positive.ne' h2
    exact Or.inl ⟨u,hu,p,hp,hp'⟩
  exact Or.inr hu

end Rotation
end DigitPairs
