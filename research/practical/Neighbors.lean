import Centers

open OMA.S_oeis_a198472

namespace PracticalOrbit

namespace Gaps

/-- Bound beyond which the construction gives both orientations in
each interval. The constants favour a simple explicit formula. -/
def threshold (h H : ℕ) : ℕ :=
  let r := 2*h+H
  let L := cutoff r
  (2*h*Nat.lcmUpto L*Nat.lcmUpto L)^2 + 2*(L+r+2)

lemma threshold_size {h H : ℕ} (hh : 9 ≤ h) : 18 ≤ threshold h H := by
  unfold threshold
  dsimp
  omega

/-- Two isolated pairs at a common prescribed distance. The member of
residue 0 mod 4 is on the left in one pair and the right in the other. -/
theorem neighbors {h k H N : ℕ} (eh : h = 3^k) (hh : 9 ≤ h)
    (hn : threshold h H ≤ N) :
    (∃ X, N+2*h < X ∧ X+2*h ≤ 2*N ∧ 4 ∣ X ∧ Isolated X h (2*h+H) ∧
      IsPractical X ∧ IsPractical (X+2*h)) ∧
    (∃ Y, N+2*h < Y ∧ Y+2*h ≤ 2*N ∧ 4 ∣ Y ∧ Isolated Y h (2*h+H) ∧
      Isolated (Y/2) h (2*h+H) ∧ 3 ∣ Y/2 ∧
      IsPractical Y ∧ IsPractical (Y-2*h)) := by
  let U := 2*h
  let r := 2*h+H
  let L := cutoff r
  have big : r < L := cutoff_large _
  obtain ⟨C,cp,cl,co,_,cover⟩ := remove_three (by unfold r at big; omega : 4 ≤ L)
  change (U*Nat.lcmUpto L*Nat.lcmUpto L)^2 + 2*(L+r+2) ≤ N at hn
  have hn' : (U*C*C)^2 ≤ N := by
    refine le_trans ?_ (by omega : (U*Nat.lcmUpto L*Nat.lcmUpto L)^2 ≤ N)
    gcongr
  have uu : U^2 ≤ N := (Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right U (by omega : 0 < C)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < C))) _).trans hn'
  obtain ⟨R,A,rp,ap,dr,two,ca,rr,ra,lr,ur,la,ua⟩ := bases eh rfl cp co hn'
  have center := place_center eh (rfl : U = 2*h) (by unfold U; omega)
    (by change L+r+2 ≤ N; omega : cutoff r+r+2 ≤ N)
    cover uu rp ap dr two ca rr lr ur ua
  constructor
  · obtain ⟨X,lo,hi,px,dx,_,iso,ce⟩ := center (A-1)
    have dv : U*A ∣ X+U := by
      have h := ce.add_right U
      rw [show U*(A-1)+U = U*A by
        rw [Nat.mul_sub, mul_one]
        have := Nat.le_mul_of_pos_right U (by omega : 0 < A)
        omega] at h
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    exact ⟨X,lo,hi,dx,iso,px,good_multiple ra la (by omega) hi dv⟩
  obtain ⟨Y,lo,hi,py,dy,dm,iso,ce⟩ := center 1
  rw [mul_one] at ce
  have dv := (Nat.modEq_iff_dvd' (by omega : U ≤ Y)).mp ce.symm
  have ys : h*C ∣ Y/2 := by
    obtain ⟨g,eg⟩ := dm
    rw [eg, show U*C*g = 2*(h*C*g) by unfold U; ring, Nat.mul_div_cancel_left _ (by decide)]
    exact dvd_mul_right _ _
  have d3 : 3 ∣ h := by rw [eh]; exact dvd_pow_self _ (by intro k0; rw [k0,pow_zero] at eh; omega)
  have hy := isolated_of_multiple eh (by change L+r+2 ≤ _; omega : cutoff r+r+2 ≤ Y/2) cover ys
  exact ⟨Y,lo,hi,dy,iso,hy,(dvd_mul_of_dvd_left d3 C).trans ys,py,good_multiple ra la (by omega) (by omega) dv⟩

end Gaps

end PracticalOrbit
