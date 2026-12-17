import Balance
import Census
import Normalize

namespace DigitPairs

set_option maxRecDepth 16000 in
theorem conflicts {x : ℕ} (hx : x < maxQ)
    (hn : x ≡ 1 [MOD 487] ∨ x ≡ 487 [MOD 487^2]) :
    eliminated x = true := by
  unfold maxQ at hx
  rcases hn with hn | hn
  · change x%487 = 1 at hn
    let j := x/487
    have hj : j < 355023 := by dsimp [j]; omega
    have he := List.all_eq_true.mp (census (j/4096) (by omega)) (j%4096)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have h : 1 + 487*(4096*(j/4096)+j%4096) = x := by
      rw [Nat.div_add_mod]
      dsimp [j]
      omega
    rw [h] at he
    exact he
  · change x%237169 = 487 at hn
    have he := List.all_eq_true.mp multiples (x/237169) (List.mem_range.mpr (by omega))
    rw [show 487 + 487^2*(x/237169) = x by norm_num; omega] at he
    exact he

theorem Tracks.check {x y : ℕ} (H : Tracks maxQ x y) : conflict x = false := by
  have hc := H.four (by decide) 243 81 324
    (by decide +kernel : 10^243 ≡ 58106404 [MOD maxQ])
    (by decide +kernel : 10^81 ≡ 80004106 [MOD maxQ])
    (by decide +kernel : 10^324 ≡ 150998500 [MOD maxQ]) (by decide)
  exact decide_eq_false (Nat.not_lt_of_ge hc)

theorem Tracks.survives {x y : ℕ} (H : Tracks maxQ x y) : eliminated x ≠ true := by
  intro he
  obtain ⟨i,_,hc⟩ := List.any_eq_true.mp he
  exact Bool.false_ne_true ((H.rotate i).check.symm.trans hc)

theorem no_scaled {x y : ℕ} (H : Tracks maxQ x y) (hx : ¬487^2 ∣ x) : False := by
  obtain ⟨k,hk⟩ := normalize hx
  have ht : Tracks maxQ (10^k*x%maxQ) (10^k*y) := by
    intro j
    rw [Nat.mul_mod_mod]
    exact H.rotate k j
  apply ht.survives
  apply conflicts (Nat.mod_lt _ (by decide))
  rcases hk with h | h
  · left
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (by decide : 487 ∣ maxQ)]
    exact h
  · right
    unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (by decide : 487^2 ∣ maxQ)]
    exact h

theorem Joint.large {Q : ℕ} (H : Joint Q) :
    ∃ p : ℕ, Wieferich10 p ∧ 487 < p ∧ p^2 ∣ Q ∧
        ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ p := by
  have hq : 1 < Q := by
    have := H.positive
    by_contra! he
    exact H.proper (by rw [show Q = 1 by omega]; exact one_dvd _)
  obtain ⟨p,hp,hd,hm⟩ := H.greatest hq H.square
  refine ⟨p,hp,?_,sq_dvd hp.1 hd H.square,hm⟩
  by_contra! h
  have hu := H.small_support fun q hq hq' => (hm q hq hq').trans h
  obtain ⟨q,x,y,hq',hs,hxy⟩ :=
    H.realize (sq_dvd (by norm_num) (H.has_487 hu) H.square)
  obtain ⟨X,Y,ht,hx⟩ := hxy.scaled hs (hq'.trans (H.bound hu))
  exact no_scaled ht hx

theorem Witness.large {w Q x y : ℕ} (H : Witness w Q x y) :
    ∃ p : ℕ, Wieferich10 p ∧ 487 < p ∧ p^2 ∣ Q ∧ p^2 ∣ 10^w-1 ∧
        ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ p := by
  obtain ⟨p,hp,hp',hs,hm⟩ := H.joint.large
  exact ⟨p,hp,hp',hs,hs.trans H.divides,hm⟩

/-- Necessary condition for the specific construction in R1.H2. -/
theorem necessary (H : OMA.R_oeis_a087597_R1.H2) :
    ∃ p : ℕ, Wieferich10 p ∧ 487 < p := by
  obtain ⟨w,Q,x,y,h⟩ := from_samples H
  obtain ⟨p,hp,hu,_⟩ := h.large
  exact ⟨p,hp,hu⟩

end DigitPairs
