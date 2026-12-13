import OMAReductions.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1

/- The periodic errors in the two local cube counts define a positive
integer gap G congruent to four modulo six. For e,f at least six the
errors force G*q^4 < 3*(r^2+r+1+q^2), whereas reduction modulo r+1
gives the opposite inequality. At e=2 a one-prime gap suffices.
We use the recurrence from OMA.CubeGap.local_counts in the ancestor
reduction. No upper bounds on the exponents are needed. -/

namespace OMA.CubeSeparation

open OMA.S_oeis_a123365 (cubes)
open OMA.CubeGap (local_counts)

/-- The three-step recursion preserves the additive error exactly. -/
theorem errorTerm (q e : ℕ) (prime : q.Prime) (res : q%3=2) :
    ∃ E, (q^2+q+1)*cubes (q^e) = q^2*q^e+E ∧
      q+1 ≤ E ∧ E ≤ q^2+q ∧ (e%3=0 → E=q+1) := by
  obtain ⟨zero, one, two, rec⟩ := local_counts q prime res
  have hq := prime.two_le
  have pred : q-1+1=q := by omega
  have sq : 2*q ≤ q^2 := by have := Nat.mul_le_mul_right q hq; grind +ring
  have sub : q^2-q+q=q^2 := by omega
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => exact ⟨q+1, by rw [zero]; grind +ring, by omega, by omega, by omega⟩
    | 1 => exact ⟨q^2+q, by rw [one]; grind +ring, by omega, by omega, by omega⟩
    | 2 => exact ⟨q^2+1, by rw [two]; grind +ring, by omega, by omega, by omega⟩
    | i+3 =>
      obtain ⟨E, eqn, lo, hi, val⟩ := ih i (by omega)
      refine ⟨E, ?_, lo, hi, by intro h; apply val; omega⟩
      rw [rec, Nat.pow_add, Nat.pow_add]
      grind +ring

theorem smallError (q e : ℕ) (prime : q.Prime) (res : q%3=2) (he : 6 ≤ e) :
    ∃ E, (q^2+q+1)*cubes (q^e) = q^2*q^e+E ∧ q+1 ≤ E ∧ 2*q^5*E ≤ 3*q^e := by
  obtain ⟨E, eqn, lo, hi, val⟩ := errorTerm q e prime res
  have hq := prime.two_le
  refine ⟨E, eqn, lo, ?_⟩
  by_cases h : e = 6
  · subst e
    rw [val (by decide)]
    calc
      _ = q^5*(2*(q+1)) := by ring
      _ ≤ q^5*(3*q) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · have sq : 2*q ≤ q^2 := by have := Nat.mul_le_mul_right q hq; grind +ring
    calc
      _ = q^5*(2*E) := by ring
      _ ≤ q^5*(3*q^2) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*q^7 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right prime.pos (by omega))


/-- Integrality of the leading gap makes the order-five error sufficient. -/
theorem gapLower (p q r G : ℤ) (qs : q%6=5) (rs : r%6=5)
    (gap : G=p*(q^2+q+1)*(r^2+r+1)-(p+2)*q^2*r^2) (pos : 0 < G) : 4 ≤ G := by
  have qmod : q ≡ -1 [ZMOD 6] := qs
  have rmod : r ≡ -1 [ZMOD 6] := rs
  have same : ∀ z : ℤ, z ≡ z [ZMOD 6] := fun _ => Int.ModEq.refl _
  have qm : q^2+q+1 ≡ 1 [ZMOD 6] := by
    simpa using (((qmod.pow 2).add qmod).add (same 1))
  have rm : r^2+r+1 ≡ 1 [ZMOD 6] := by
    simpa using (((rmod.pow 2).add rmod).add (same 1))
  have h : G ≡ -2 [ZMOD 6] := by
    rw [gap]
    simpa using (((same p).mul qm).mul rm).sub (((same (p+2)).mul (qmod.pow 2)).mul (rmod.pow 2))
  change G%6 = 4 at h
  omega

/-- From G+a divisible by r+1, deduce r^2 ≤ G*(r-1)+p*(q^2+q+1).
This keeps the analytic bound effective even when r is close to 2*q^2. -/
theorem gapUpper (p q r G : ℤ) (hq : 5 ≤ q) (hr : q < r)
    (bound : r ≤ 2*q^2) (apart : p+3 ≤ 2*q)
    (gap : G=p*(q^2+q+1)*(r^2+r+1)-(p+2)*q^2*r^2) (lower : 4 ≤ G) :
    3*(r^2+r+1+q^2) ≤ G*q^4 := by
  let a := 2*q^2 - p*(q+1)
  have aq : 0 < a := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right apart (show 0 ≤ q+1 by omega)]
  have ident : G+a = (r+1)*(p*(q^2+q+1)-a*(r-1)) := by rw [gap]; dsimp [a]; ring
  have one : 1 ≤ p*(q^2+q+1)-a*(r-1) := by
    by_contra! h
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r+1 by omega)
      (show p*(q^2+q+1)-a*(r-1) ≤ 0 by omega)
    omega
  have reduced : r^2 ≤ G*(r-1)+p*(q^2+q+1) := by
    have h := mul_le_mul_of_nonneg_left one (sq_nonneg r)
    dsimp [a] at h
    rw [gap]
    linarith only [h]
  have positive : 0 ≤ q^4-3*(r-1) := by
    have e : 25 ≤ q^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e (sq_nonneg q)]
  have poly : 6*q*(q^2+q+1)+3*(2*q^2+1+q^2) ≤ 4*(q^4-3*(2*q^2-1)) := by
    obtain ⟨x, hx, defq⟩ : ∃ x : ℤ, 0 ≤ x ∧ q=x+5 := ⟨q-5,by omega,by omega⟩
    rw [defq, ← sub_nonneg]
    ring_nf
    positivity
  linarith only [poly, mul_le_mul_of_nonneg_right lower positive,
    mul_le_mul_of_nonneg_right (show p ≤ 2*q by omega)
      (show 0 ≤ q^2+q+1 by positivity), reduced, bound]


/-- When the first exponent is two it suffices to clear the denominator at r. -/
theorem twoCase (p q r C D v F : ℤ) (hp : 7 ≤ p) (hq : 5 ≤ q) (hr : q < r)
    (bound : r ≤ 2*q^2) (apart : p+3 ≤ 2*q)
    (cap : C ≤ q^2) (low : q^2-q ≤ C)
    (vp : 0 < v) (err : (r^2+r+1)*D=r^2*v+F) (fl : r+1 ≤ F)
    (fu : 2*r^5*F ≤ 3*v) (hit : (p+2)*C*D=p*q^2*v+2) : False := by
  have rp : 0 < r := by omega
  let A := (p+2)*C
  let L := p*q^2*(r^2+r+1)-A*r^2
  have cp : 0 < C := by nlinarith
  have fp : 0 < F := by omega
  have lo : 2*(r+1) < A := by
    dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_right hp cp.le]
  have hi : 3*A < 2*r^5 := by
    have sq : 25 ≤ r^2 := by nlinarith
    have cubed : q^3 ≤ r^3 := by gcongr
    have ac : A ≤ 2*q*q^2 := by dsimp [A]; gcongr; omega
    linarith only [ac, cubed, mul_le_mul_of_nonneg_right sq
      (show 0 < r^3 by positivity).le, show 0 < r^3 by positivity]
  have clear : L*v+2*(r^2+r+1)=A*F := by
    dsimp [L,A]
    linear_combination (p+2)*C*err - (r^2+r+1)*hit
  have ll : 1 ≤ L := by
    have lt : 2*(r^2+r+1) < A*F := by
      nlinarith only [mul_lt_mul_of_pos_right lo fp, mul_le_mul_of_nonneg_left fl
        (show 0 ≤ r+1 by omega), show 0 < r by omega]
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show L ≤ 0 by omega) vp.le
    linarith only [this, lt, clear]
  have lv : v ≤ A*F := by
    linarith only [mul_le_mul_of_nonneg_right ll vp.le, clear, show 0 < r^2+r+1 by positivity]
  linarith only [mul_le_mul_of_nonneg_left lv (show 0 ≤ (3:ℤ) by decide),
    mul_lt_mul_of_pos_right hi fp, fu]

theorem largeCase (p q r C D u v E F : ℤ) (hp : 7 ≤ p) (hq : 5 ≤ q) (hr : q < r)
    (bound : r ≤ 2*q^2) (apart : p+3 ≤ 2*q) (qs : q%6=5) (rs : r%6=5)
    (ul : q^6 ≤ u) (vp : 0 < v) (dl : 0 ≤ D) (du : D ≤ v)
    (err : (q^2+q+1)*C=q^2*u+E) (el : q+1 ≤ E) (eu : 2*q^5*E ≤ 3*u)
    (err' : (r^2+r+1)*D=r^2*v+F) (fl : r+1 ≤ F)
    (fu : 2*r^5*F ≤ 3*v) (hit : (p+2)*C*D=p*u*v+2) : False := by
  have rp : 0 < r := by omega
  let G := p*(q^2+q+1)*(r^2+r+1)-(p+2)*q^2*r^2
  have ep : 0 < E := by omega
  have fp : 0 < F := by omega
  have up : 0 < u := lt_of_lt_of_le (by positivity) ul
  have clear : G*u*v+2*(q^2+q+1)*(r^2+r+1)=(p+2)*(E*(r^2+r+1)*D+q^2*u*F) := by
    dsimp [G]
    linear_combination (p+2)*(r^2+r+1)*D*err + (p+2)*q^2*u*err' - (q^2+q+1)*(r^2+r+1)*hit
  have pos : 0 < G := by
    have t : r+1 ≤ u := by
      have h : q^3 ≤ q^6 := by gcongr <;> omega
      nlinarith only [h, ul, bound, mul_le_mul_of_nonneg_right hq (sq_nonneg q),
        show 1 ≤ q^2 by nlinarith]
    have h₁ : 2*(q^2+q+1) < (p+2)*q^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg q)]
    have h₂ : r^2+r+1 ≤ u*F := by
      nlinarith [mul_le_mul t fl (show 0 ≤ r+1 by omega) up.le]
    have lt := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂ (by positivity) (by positivity)
    by_contra! h
    linarith only [lt, clear, mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ u*v by positivity),
      show 0 ≤ (p+2)*(E*(r^2+r+1)*D) by positivity]
  have lim := gapUpper p q r G hq hr bound apart rfl (gapLower p q r G qs rs rfl pos)
  have small : 2*q^5*F ≤ 3*v := by
    apply le_trans _ fu
    gcongr
  have first : 2*q^5*E*((r^2+r+1)*D) ≤ 3*u*((r^2+r+1)*v) := by gcongr
  have second := mul_le_mul_of_nonneg_left small (show 0 ≤ q^2*u by positivity)
  have combined : 2*q^5*(E*(r^2+r+1)*D+q^2*u*F) ≤ 3*(r^2+r+1+q^2)*(u*v) := by
    linarith only [first, second]
  have upper : (p+2)*(2*q^5*(E*(r^2+r+1)*D+q^2*u*F)) ≤
      2*q*(G*q^4*(u*v)) := by
    have lower := mul_le_mul_of_nonneg_right lim (show 0 ≤ u*v by positivity)
    exact mul_le_mul (by omega) (le_trans combined lower) (by positivity) (by positivity)
  linarith only [upper, congrArg (fun z => 2*q^5*z) clear,
    show 0 < 2*q^5*(2*(q^2+q+1)*(r^2+r+1)) by positivity]

end OMA.CubeSeparation

open OMA.CubeSeparation OMA.S_oeis_a123365
open OMA.R_oeis_a123365_R1 (L2_cubes_le prime_ge_seven)

theorem OMA.solution : OMA.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p q e f hp hq ps qs five apart he _ hf _ _ em fm ep fp A B r _ hr rs ord bound _ hit
  change (p+2)*cubes (q^e)*cubes (r^f) = p*q^e*r^f+2 at hit
  have seven := prime_ge_seven p hp ps
  have wide : r ≤ 2*q^2 := by
    calc
      _ ≤ _ := bound
      _ ≤ 2*q*q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = _ := by ring
  have q6 : q%6=5 := by have := hq.eq_two_or_odd; omega
  have r6 : r%6=5 := by have := hr.eq_two_or_odd; omega
  have vp := Nat.pow_pos (n:=f) hr.pos
  obtain ⟨F, err', fl, fu⟩ := smallError r f hr rs (by omega)
  by_cases h : e = 2
  · subst e
    have low : q^2-q+1 = cubes (q^2) := (OMA.CubeGap.local_counts q hq qs).2.2.1.symm
    have low' : (q:ℤ)^2-q ≤ (cubes (q^2):ℤ) := by
      have t : q^2 ≤ cubes (q^2)+q := by omega
      rw [sub_le_iff_le_add]
      exact_mod_cast t
    have cap := L2_cubes_le (q^2) (Nat.pow_pos hq.pos)
    apply twoCase p q r (cubes (q^2)) (cubes (r^f)) (r^f : ℕ) F <;> assumption_mod_cast
  · have six : 6 ≤ e := by omega
    obtain ⟨E, err, el, eu⟩ := smallError q e hq qs six
    have ul := Nat.pow_le_pow_right hq.pos six
    have du := L2_cubes_le (r^f) vp
    have dl := Nat.zero_le (cubes (r^f))
    apply largeCase p q r (cubes (q^e)) (cubes (r^f)) (q^e : ℕ) (r^f : ℕ) E F <;>
      assumption_mod_cast
