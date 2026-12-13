import OMAReductions.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1

/- Write q=1+gu and r=1+gv, where g=gcd(q-1,r-1). When both exponents
are two, coprimality produces integers h,k with huv=2+2g(u+v)-p and
kg=h(u+v). A third integer Z measures the difference between kuv and
2(u²+uv+v²). We prove Z>0 and hZ<12. Congruences force Z=1 and h in
{5,11}, and a size bound excludes both.

For e at least six the argument is independent. We reuse the periodic
estimate from the companion proof for f at least six, derived below from
the recurrence in OMA.CubeGap.local_counts. -/

namespace OMA.CubeSquares

/-- Normalize q-1, r-1 by their gcd. The cube-count equation gives two
integer parameters h and k, with c = h*u-2*g positive. -/
theorem parameters (p g u v : ℤ) (gp : 0 < g) (up : 0 < u) (vp : 0 < v)
    (cop : IsCoprime u v) (pp : 7 ≤ p) (ps : p%6=1) (apart : p+3 ≤ 2*(g*u+1))
    (qu : (g*u+1)%6=5) (rv : (g*v+1)%6=5)
    (hit : (p+2)*((g*u+1)^2-(g*u+1)+1)*((g*v+1)^2-(g*v+1)+1) =
      p*(g*u+1)^2*(g*v+1)^2+2) :
    ∃ h k : ℤ, 0 < h ∧ h%6=5 ∧ 3 ≤ h*u-2*g ∧ 3*v ≤ 2*g*u ∧
      k*g=h*(u+v) ∧ k%3=1 ∧ (u*v)%3=1 ∧ ((u+v)^2)%3=1 ∧
      h*((u+v)+g*(u*v)*(3+g*(u+v))) = 2*g*(4+3*g*(u+v)+g^2*((u+v)^2-u*v)) := by
  let X := 2+2*g*(u+v)-p
  let Y := 2*g*(4+3*g*(u+v)+g^2*((u+v)^2-u*v))
  have norm : X*((u+v)+g*(u*v)*(3+g*(u+v))) = u*v*Y := by
    apply mul_left_cancel₀ gp.ne'
    dsimp [X,Y]
    linear_combination hit
  have prod : u*v ∣ X := by
    have eq : X*(u+v) = u*v*(Y-X*g*(3+g*(u+v))) := by linear_combination norm
    apply cop.mul_dvd
    · apply cop.dvd_of_dvd_mul_right
      exact ⟨v*(Y-X*g*(3+g*(u+v)))-X, by linear_combination eq⟩
    · apply cop.symm.dvd_of_dvd_mul_right
      exact ⟨u*(Y-X*g*(3+g*(u+v)))-X, by linear_combination eq⟩
  obtain ⟨h,hdef⟩ := prod
  have hEq : h*((u+v)+g*(u*v)*(3+g*(u+v))) = Y := by
    rw [hdef] at norm
    apply mul_left_cancel₀ (mul_pos up vp).ne'
    linear_combination norm
  let k := 2*(4+3*g*(u+v)+g^2*((u+v)^2-u*v))-h*(u*v)*(3+g*(u+v))
  have kg : k*g=h*(u+v) := by dsimp [k]; dsimp [Y] at hEq; linear_combination -hEq
  have cv : (h*u-2*g)*v = 2*(g*u+1)-p := by dsimp [X] at hdef; linear_combination -hdef
  have cp : 0 < h*u-2*g := (mul_pos_iff_of_pos_right vp).mp (by omega)
  have hp : 0 < h := (mul_pos_iff_of_pos_right up).mp (by omega)
  have gu : g*u ≡ 1 [ZMOD 3] := by change (g*u)%3=1; omega
  have gv : g*v ≡ 1 [ZMOD 3] := by change (g*v)%3=1; omega
  have gs : g*(u+v) ≡ 2 [ZMOD 3] := by rw [mul_add]; exact gu.add gv
  have g2 : g^2 ≡ 1 [ZMOD 3] := by
    have ng : g%3≠0 := by
      intro bad
      change (g*u)%3=1 at gu
      rw [Int.mul_emod, bad] at gu
      norm_num at gu
    have : g ≡ 1 [ZMOD 3] ∨ g ≡ -1 [ZMOD 3] := by
      change g%3=1 ∨ g%3=2
      omega
    rcases this with t|t <;> simpa using t.pow 2
  have cancel (a b : ℤ) (t : g^2*a ≡ b [ZMOD 3]) : a ≡ b [ZMOD 3] :=
    (show g^2*a ≡ a [ZMOD 3] by simpa using g2.mul (Int.ModEq.refl a)).symm.trans t
  have uv : u*v ≡ 1 [ZMOD 3] := by
    apply cancel
    rw [show g^2*(u*v)=(g*u)*(g*v) by ring]
    exact gu.mul gv
  have ss : (u+v)^2 ≡ 1 [ZMOD 3] := by
    apply cancel
    rw [← mul_pow]
    exact gs.pow 2
  have hh : h%6=5 := by
    have mv : h*(u*v)=2+2*(g*u+g*v)-p := by dsimp [X] at hdef; linear_combination -hdef
    have hm : h ≡ 2 [ZMOD 3] := by
      have hv : h*(u*v) ≡ h [ZMOD 3] := by simpa using (Int.ModEq.refl h).mul uv
      apply hv.symm.trans
      change (h*(u*v))%3=2
      omega
    have ho : h%2 ≠ 0 := by
      intro bad
      have odd : h*(u*v)%2=1 := by omega
      rw [Int.mul_emod, bad] at odd
      norm_num at odd
    change h%3=2 at hm
    omega
  have km : k ≡ 1 [ZMOD 3] := by
    apply cancel
    rw [show g^2*k=h*(g*(u+v)) by linear_combination g*kg]
    exact (show h ≡ 2 [ZMOD 3] from show h%3=2 by omega).mul gs
  have c3 : 3 ≤ h*u-2*g := by
    have z : (h*u-2*g)*v ≡ 0 [ZMOD 3] := by change ((h*u-2*g)*v)%3=0; omega
    have t : h*u-2*g ≡ 0 [ZMOD 3] := by
      have t := z.mul (Int.ModEq.refl g)
      rw [show (h*u-2*g)*v*g=(h*u-2*g)*(g*v) by ring,zero_mul] at t
      have s : (h*u-2*g)*(g*v) ≡ h*u-2*g [ZMOD 3] := by
        simpa using (Int.ModEq.refl (h*u-2*g)).mul gv
      exact s.symm.trans t
    change (h*u-2*g)%3=0 at t
    omega
  have lower := mul_le_mul_of_nonneg_right c3 vp.le
  exact ⟨h,k,hp,hh,c3,by linarith only [pp,lower,cv],kg,km,uv,ss,hEq⟩

/-- A small positive integer Z encodes the error in the rational approximation
k ≈ 2*(u²+uv+v²)/(uv). The parameter identity gives h*Z < 12. -/
theorem remBound (g u v S P h k : ℤ) (gp : 0 < g) (up : 0 < u) (ord : u < v)
    (s : S=u+v) (pr : P=u*v) (hp : 0 < h) (hh : h%6=5) (size : 3*v ≤ 2*g*u)
    (kg : k*g=h*S) (km : k%3=1) (pm : P%3=1) (sm : S^2%3=1)
    (hEq : h*(S+g*P*(3+g*S)) = 2*g*(4+3*g*S+g^2*(S^2-P))) :
    7 ≤ k ∧ (h=5 ∨ h=11) ∧ k*P=2*(S^2-P)+1 ∧
      ((12-h)*k-2*h)*h*P=2*k^2*(k-8)+6*h*k-h^2 := by
  let Z := k*P-2*(S^2-P)
  let D := S+g*P*(3+g*S)
  have vp : 0 < v := by omega
  have sp : 0 < S := by omega
  have pp : 0 < P := by rw [pr]; positivity
  have dp : 0 < D := by dsimp [D]; positivity
  have eqZ : Z*D=2*S*(5*P-S^2)+6*g*P^2 := by
    apply mul_left_cancel₀ gp.ne'
    dsimp [Z,D]
    linear_combination P*(S+g*P*(3+g*S))*kg + P*S*hEq
  have zp : 0 < Z := by
    apply (mul_pos_iff_of_pos_right dp).mp
    rw [eqZ, s, pr]
    have low : 2*(u+v)*(u^2+v^2) ≤ 2*(2*v)*(v^2+v^2) := by gcongr; omega
    have high : 9*v^3 ≤ 6*g*(u*v)^2 := by
      have x := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) (show 0 ≤ 9*v^3 by positivity)
      linarith only [x,mul_le_mul_of_nonneg_right size (show 0 ≤ 3*u*v^2 by positivity)]
    linarith only [low,high,show 0 < v^3 by positivity,show 0 < (u+v)*(u*v) by positivity]
  have k7 : 7 ≤ k := by
    have l : 6*P < k*P := by
      dsimp [Z] at zp
      rw [s, pr] at zp
      rw [pr]
      linarith only [zp,sq_nonneg (u-v)]
    have := (mul_lt_mul_iff_left₀ pp).mp l
    omega
  have eq1 : Z*g*(3+g*S)=S*(8-k)+6*g*P := by
    apply mul_left_cancel₀ pp.ne'
    dsimp [Z,D] at eqZ ⊢
    linear_combination eqZ
  have eq2 : Z*h*(3*k+h*S^2)=k^2*(8-k)+6*h*k*P := by
    apply mul_left_cancel₀ sp.ne'
    linear_combination k^2*eq1 - (Z*(3*k+S*(k*g+h*S))-6*k*P)*kg
  have eq3 : (h*Z-12)*h*S^2+(3*k-6)*(h*Z)+12*h*P=k^2*(8-k) := by
    dsimp [Z] at eq2 ⊢
    linear_combination eq2
  have small : h*Z < 12 := by
    by_contra! t
    have r : k^2*(8-k) ≤ 49 := by
      by_cases eq : k=7
      · rw [eq]; decide
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (by omega)) (by decide)
    have a := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ h*S^2 by positivity)
    have b := mul_le_mul (show 15 ≤ 3*k-6 by omega) t (by decide) (by omega)
    linarith only [a,b,r,eq3,show 0 < h*P by positivity]
  have zm : Z%3=1 := by
    have m : k*P ≡ 1 [ZMOD 3] := (show k ≡ 1 [ZMOD 3] from km).mul
      (show P ≡ 1 [ZMOD 3] from pm)
    change k*P%3=1 at m
    dsimp [Z]
    omega
  have val : Z=1 := by have := mul_le_mul_of_nonneg_right (show 5 ≤ h by omega) zp.le; omega
  rw [val,mul_one] at small
  refine ⟨k7,by omega,by dsimp [Z] at val; omega,?_⟩
  rw [val,mul_one] at eq3
  dsimp [Z] at val
  linear_combination -2*eq3 + (12-h)*h*val

/-- The two remaining integer values of h both force incompatible bounds
on the product u*v. -/
theorem conflict (g u v h k : ℤ) (up : 0 < u) (ord : u < v)
    (hp : 0 < h) (c3 : 3 ≤ h*u-2*g) (kg : k*g=h*(u+v))
    (k7 : 7 ≤ k) (hh : h=5 ∨ h=11) (one : k*(u*v)=2*((u+v)^2-u*v)+1)
    (finalEq : ((12-h)*k-2*h)*h*(u*v)=2*k^2*(k-8)+6*h*k-h^2) : False := by
  have vp : 0 < v := by omega
  have pp : 0 < u*v := by positivity
  have kp : 0 < k-4 := by omega
  have cv : (h*u-2*g)*(k*v) = h*(2*u^2+1) := by
    linear_combination h*one - 2*v*kg
  have a : k*v ≤ h*u^2 := by
    have t : 1 ≤ u^2 := by nlinarith
    linarith only [cv,mul_le_mul_of_nonneg_right c3 (show 0 ≤ k*v by positivity),
      mul_le_mul_of_nonneg_left t hp.le]
  have b : (k-4)*u ≤ 2*v := by
    apply (mul_le_mul_iff_left₀ vp).mp
    have t := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) up.le
    linarith only [t, up, one]
  have l : k*(k-4) ≤ 2*h*u := by
    apply (mul_le_mul_iff_left₀ up).mp
    linarith only [a,mul_le_mul_of_nonneg_left b (show 0 ≤ k by omega)]
  have lower : k^2*(k-4)^3 ≤ 8*h^2*(u*v) := by
    have sq : (k*(k-4))^2 ≤ (2*h*u)^2 := by gcongr
    linarith only [mul_le_mul_of_nonneg_left sq kp.le,
      mul_le_mul_of_nonneg_left b (show 0 ≤ 4*h^2*u by positivity)]
  have hi : ((12-h)*k-2*h)*h*(u*v) < 2*k^3 := by
    have hk : h ≤ 11 := by omega
    linarith only [finalEq, mul_le_mul_of_nonneg_right hk (show 0 ≤ k by omega),
      mul_le_mul_of_nonneg_right k7 (show 0 ≤ k by omega), sq_nonneg h, k7]
  have p : 0 < (12-h)*k-2*h := by
    apply (mul_pos_iff_of_pos_right (mul_pos hp pp)).mp
    rw [← mul_assoc,finalEq]
    obtain ⟨x,xp,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ k=x+7 := ⟨k-7,by omega,by omega⟩
    rcases hh with rfl|rfl <;> ring_nf <;> positivity
  have upper : ((12-h)*k-2*h)*(k-4)^3 < 16*h*k := by
    apply (mul_lt_mul_iff_left₀ (show 0 < k^2 by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left lower p.le,
      mul_lt_mul_of_pos_left hi (show 0 < 8*h by positivity)]
  have impossible : 16*h*k ≤ ((12-h)*k-2*h)*(k-4)^3 := by
    rw [← sub_nonneg]
    rcases hh with rfl|rfl
    · obtain ⟨x,xp,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ k=x+7 := ⟨k-7,by omega,by omega⟩
      ring_nf
      positivity
    · obtain ⟨x,xp,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ k=x+23 := ⟨k-23,by omega,by omega⟩
      ring_nf
      positivity
  exact (not_lt_of_ge impossible) upper

theorem pair (p q r : ℕ) (pp : 7 ≤ p) (ps : p%6=1) (five : 5 ≤ q)
    (qs : q%6=5) (rs : r%6=5) (ord : q < r) (apart : p+3 ≤ 2*q)
    (hit : ((p:ℤ)+2)*((q:ℤ)^2-q+1)*((r:ℤ)^2-r+1)=(p:ℤ)*q^2*r^2+2) : False := by
  obtain ⟨g,u,v,gp,cop,uq,vr⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left (r-1) (show 0 < q-1 by omega))
  have qu : (q:ℤ)=g*(u:ℤ)+1 := by
    have t : q=g*u+1 := by rw [mul_comm]; omega
    exact_mod_cast t
  have rv : (r:ℤ)=g*(v:ℤ)+1 := by
    have t : r=g*v+1 := by rw [mul_comm]; omega
    exact_mod_cast t
  have gp' : 0 < (g:ℤ) := by exact_mod_cast gp
  have up : 0 < (u:ℤ) := (mul_pos_iff_of_pos_left gp').mp (by omega)
  have uv : (u:ℤ) < v := (mul_lt_mul_iff_right₀ gp').mp (by omega)
  have vp : 0 < (v:ℤ) := by omega
  rw [qu,rv] at hit
  obtain ⟨h,k,hp,hh,c3,size,kg,km,pm,sm,hEq⟩ :=
    parameters p g u v gp' up vp (Nat.isCoprime_iff_coprime.mpr cop)
      (by omega) (by omega) (by omega) (by omega) (by omega) hit
  obtain ⟨k7,hcase,one,finalEq⟩ := remBound g u v _ _ h k gp' up uv rfl rfl hp hh
    size kg km pm sm hEq
  exact conflict g u v h k up uv hp c3 kg k7 hcase one finalEq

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

/-- For e at least six one leading denominator suffices. The gap is a
positive even integer, and reducing it modulo r-1 bounds r squared. -/
theorem longer (p q r C u E : ℤ) (pp : 7 ≤ p) (five : 5 ≤ q)
    (qs : q%6=5) (rs : r%6=5) (ord : q < r) (apart : p+3 ≤ 2*q)
    (bound : r ≤ 2*q^2) (up : 0 < u) (er : (q^2+q+1)*C=q^2*u+E)
    (lo : q+1 ≤ E) (hi : 2*q^5*E ≤ 3*u)
    (hit : (p+2)*C*(r^2-r+1)=p*u*r^2+2) : False := by
  let D := r^2-r+1
  let a := 2*q^2-p*(q+1)
  let L := p*r^2*(q^2+q+1)-(p+2)*q^2*D
  have rp : 0 < r := by omega
  have ep : 0 < E := by omega
  have ap : 0 < a := by
    dsimp [a]
    nlinarith [mul_le_mul_of_nonneg_right apart (show 0 ≤ q+1 by omega)]
  have dl : q^2 ≤ D := by dsimp [D]; nlinarith
  have dp : 0 ≤ D := (sq_nonneg q).trans dl
  have du : D ≤ r^2 := by dsimp [D]; omega
  have clear : L*u+2*(q^2+q+1)=(p+2)*D*E := by
    dsimp [L,D]
    linear_combination (p+2)*(r^2-r+1)*er - (q^2+q+1)*hit
  have lp : 0 < L := by
    have t : 7*q^2*1 ≤ (p+2)*D*E := by gcongr <;> omega
    apply (mul_pos_iff_of_pos_right up).mp
    nlinarith only [t,clear,five, mul_le_mul_of_nonneg_right five (show 0 ≤ q by omega)]
  have l2 : 2 ≤ L := by
    have qm : q ≡ 1 [ZMOD 2] := by change q%2=1; omega
    have rm : r ≡ 1 [ZMOD 2] := by change r%2=1; omega
    have same : ∀ z : ℤ, z ≡ z [ZMOD 2] := fun _ => Int.ModEq.refl _
    have qmod : q^2+q+1 ≡ 1 [ZMOD 2] := ((qm.pow 2).add qm).add (same 1)
    have rmod : D ≡ 1 [ZMOD 2] := ((rm.pow 2).sub rm).add (same 1)
    have t : L ≡ -2 [ZMOD 2] := by
      simpa [L] using (((same p).mul (rm.pow 2)).mul qmod).sub
        (((same (p+2)).mul (qm.pow 2)).mul rmod)
    change L%2=0 at t
    omega
  have one : 1 ≤ (p+2)*q^2-a*(r+1) := by
    have t : L+a = (r-1)*((p+2)*q^2-a*(r+1)) := by dsimp [L,D,a]; ring
    have : 0 < (p+2)*q^2-a*(r+1) :=
      (mul_pos_iff_of_pos_left (show 0 < r-1 by omega)).mp (by omega)
    omega
  have reduced : r^2 ≤ L*(r+1)+(p+2)*q^2 := by
    have t := mul_le_mul_of_nonneg_left one (sq_nonneg r)
    dsimp [a] at t
    dsimp [L,D]
    linarith only [t]
  have low : 3*r^2 ≤ L*q^4 := by
    have mon : 6*q^3 ≤ 2*(q^4-3*(r+1)) := by
      have t : 6*q^3 ≤ 2*(q^4-3*(2*q^2+1)) := by
        obtain ⟨x,xp,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ q=x+5 := ⟨q-5,by omega,by omega⟩
        rw [← sub_nonneg]
        ring_nf
        positivity
      linarith only [t,bound]
    have nn : 0 ≤ q^4-3*(r+1) := by linarith only [mon,show 0 < q^3 by positivity]
    linarith only [reduced,mon,mul_le_mul_of_nonneg_right l2 nn,
      mul_le_mul_of_nonneg_right apart (sq_nonneg q),sq_nonneg q]
  have t : (p+2)*D*(2*q^5*E) ≤ (2*q)*r^2*(3*u) := by
    gcongr
    omega
  linarith only [t,congrArg (fun z => 2*q^5*z) clear,
    mul_le_mul_of_nonneg_left low (show 0 ≤ 2*q*u by positivity),
    show 0 < 2*q^5*(2*(q^2+q+1)) by positivity]

end OMA.CubeSquares

open OMA.CubeSquares OMA.S_oeis_a123365
open OMA.R_oeis_a123365_R1 (prime_ge_seven)

theorem OMA.solution : OMA.R_oeis_a123365_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p q e hp hq ps qs five apart he _ em ep A B r _ hr rs ord bound _ hit
  change (p+2)*cubes (q^e)*cubes (r^2) = p*q^e*r^2+2 at hit
  have seven := prime_ge_seven p hp ps
  have wide : r ≤ 2*q^2 := by
    calc
      _ ≤ _ := bound
      _ ≤ 2*q*q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = _ := by ring
  have p6 : p%6=1 := by have := hp.eq_two_or_odd; omega
  have q6 : q%6=5 := by have := hq.eq_two_or_odd; omega
  have r6 : r%6=5 := by have := hr.eq_two_or_odd; omega
  have cnt (x : ℕ) (prime : x.Prime) (res : x%3=2) :
      (cubes (x^2):ℤ)=(x:ℤ)^2-x+1 := by
    have le : x ≤ x^2 := by have := prime.two_le; nlinarith
    rw [(OMA.CubeGap.local_counts x prime res).2.2.1,Nat.cast_add,Nat.cast_sub le]
    push_cast
    rfl
  have hi : ((p:ℤ)+2)*(cubes (q^e):ℤ)*(cubes (r^2):ℤ)=(p:ℤ)*(q^e:ℕ)*(r:ℤ)^2+2 := by
    exact_mod_cast hit
  rw [cnt r hr rs] at hi
  by_cases eq : e=2
  · subst e
    rw [cnt q hq qs, Nat.cast_pow] at hi
    exact pair p q r seven p6 five q6 r6 ord apart hi
  · obtain ⟨E,er,lo,upper⟩ := smallError q e hq qs (by omega)
    have up := Nat.pow_pos (n:=e) hq.pos
    apply longer p q r (cubes (q^e)) (q^e : ℕ) E <;> assumption_mod_cast
