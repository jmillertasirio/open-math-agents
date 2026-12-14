import Barrier

/-!
# Long gaps in sums of two squares at prime fourth powers

The gaps end at 3p⁴. The prime can be restricted to any chosen
reduced residue class, and in particular can also avoid every
conic in a fixed box of parameters. This rules out any simultaneous
solution by bounded quartic shifts and bounded conic parameters.
-/

namespace FourthBarrier
open scoped NumberTheorySymbols

theorem square_divisor {q z w : ℕ} (prime : q.Prime) (cls : q%4=3)
    (dvd : q ∣ z^2+w^2) : q^2 ∣ z^2+w^2 := by
  have : Fact q.Prime := ⟨prime⟩
  have ns : ¬ IsSquare ((-1 : ℤ):ZMod q) := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four cls]
  have d (x y : ℕ) (h : q∣x^2+y^2) : q∣y := by
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e
    rw [←ZMod.natCast_eq_zero_iff]
    by_contra hy
    apply ns
    refine ⟨(x:ZMod q)/y,?_⟩
    push_cast
    rw [←sq,div_pow,eq_neg_of_add_eq_zero_left e]
    field_simp
  exact dvd_add (pow_dvd_pow_of_dvd (d w z (by rwa [add_comm])) 2)
      (pow_dvd_pow_of_dvd (d z w dvd) 2)

/-- At an auxiliary prime q which is 3 modulo 4 and for which
3c is a square, solve 3a⁴ = c modulo q. -/
theorem fourth_root {q c : ℕ} (prime : q.Prime) (big : 12+c < q) (cls : q%4=3)
    (pos : 0 < c) (e : IsSquare (((3*c:ℕ):ℤ):ZMod q)) :
    ∃ a : ℕ, ¬q∣a ∧ 3*a^4 ≡ c [MOD q] := by
  have : Fact q.Prime := ⟨prime⟩
  have h₃ : (3:ZMod q)≠0 := by
    have hn : ¬ q∣3 := fun h => (show 3 < q by omega).not_ge (Nat.le_of_dvd (by decide) h)
    simpa [ZMod.natCast_eq_zero_iff] using
      (mt (ZMod.natCast_eq_zero_iff 3 q).mp hn)
  obtain ⟨x,hx⟩ := e
  push_cast at hx
  let w : ZMod q := x/3
  let y := w^((q+1)/4)
  have hw : 3*w^2=(c:ZMod q) := by
    unfold w
    field_simp
    linear_combination -hx
  have h : 3*y^4=(c:ZMod q) := by
    unfold y
    rw [←pow_mul,show (q+1)/4*4=q+1 by omega,pow_succ,ZMod.pow_card,←sq]
    exact hw
  have r : 3*y.val^4 ≡ c [MOD q] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact h
  refine ⟨y.val,?_,r⟩
  intro bad
  have d : q∣c := (r.dvd_iff (dvd_refl _)).mp
    (dvd_mul_of_dvd_right (dvd_pow bad (by decide : 4≠0)) 3)
  have := Nat.le_of_dvd pos d
  omega

/-- Of two adjacent lifts of the root at least one has exact
valuation one. This is the opposite of the usual lifting step. -/
theorem avoid_lift {q c a : ℕ} (prime : q.Prime) (big : 12 < q)
    (unit : ¬q∣a) (e : 3*a^4 ≡ c [MOD q]) :
    ∃ b : ℕ, b.Coprime (q^2) ∧ 3*b^4 ≡ c [MOD q] ∧ ¬3*b^4 ≡ c [MOD q^2] := by
  have cop := (prime.coprime_iff_not_dvd.mpr unit).symm
  by_cases full : 3*a^4 ≡ c [MOD q^2]
  · have r : a+q ≡ a [MOD q] := by
      show (a+q)%q=a%q
      simp
    have cp : (a+q).Coprime q := r.gcd_eq.trans cop
    refine ⟨a+q,cp.pow_right 2,((r.pow 4).mul_left 3).trans e,?_⟩
    intro bad
    have v := (bad.trans full.symm)
    let t := 18*a^2+12*a*q+3*q^2
    rw [show 3*(a+q)^4=3*a^4+(q*(12*a^3)+q^2*t) by unfold t;ring] at v
    have dx : q^2∣q*(12*a^3)+q^2*t :=
      Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl (3*a^4)).add_left_cancel (by simpa using v))
    have dy := (Nat.dvd_add_left (dvd_mul_right (q^2) t)).mp dx
    rw [sq,Nat.mul_dvd_mul_iff_left prime.pos] at dy
    rcases prime.dvd_mul.mp dy with f|f
    · have := Nat.le_of_dvd (by decide : 0<12) f
      omega
    exact unit (prime.dvd_of_dvd_pow f)
  exact ⟨a,cop.pow_right 2,e,full⟩

/-- Rule out one positive shift in a residue class prime to a new
modulus, which can be taken coprime to a given positive M. -/
theorem one_shift {c M : ℕ} (pos : 0 < c) (hm : 0 < M) :
    ∃ L b : ℕ, 0 < L ∧ M.Coprime L ∧ b.Coprime L ∧
      ∀ n : ℕ, n ≡ b [MOD L] → ∀ z w : ℕ, 3*n^4 ≠ c+(z^2+w^2) := by
  obtain ⟨q,gt,prime,cls,ns⟩ := choose_prime (M+12+c) (3*c)
  have : Fact q.Prime := ⟨prime⟩
  have cl : q%4=3 := by omega
  have sq : IsSquare (((3*c:ℕ):ℤ):ZMod q) := by
    have j := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      (ns ((3*c:ℕ):ℤ) (by omega) le_rfl)
    rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four cl] at j
    apply ZMod.isSquare_of_jacobiSym_eq_one
    omega
  obtain ⟨a,unit,e⟩ := fourth_root prime (by omega) cl pos sq
  obtain ⟨b,cp,ok,fail⟩ := avoid_lift prime (by omega) unit e
  have cm : M.Coprime q := by
    apply Nat.Coprime.symm
    exact prime.coprime_iff_not_dvd.mpr fun h => (show M < q by omega).not_ge (Nat.le_of_dvd hm h)
  refine ⟨q^2,b,pow_pos prime.pos _,cm.pow_right 2,cp,?_⟩
  intro n r z w h
  have full := ((r.pow 4).mul_left 3).symm
  rw [h] at full
  have small := (full.of_dvd (dvd_pow (dvd_refl q) (by decide : 2≠0))).symm.trans ok
  have div : q∣z^2+w^2 :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl c).add_left_cancel (by simpa using small))
  have big := (Nat.modEq_zero_iff_dvd.mpr (square_divisor prime cl div)).add_left c
  apply fail
  exact full.trans (by simpa only [add_zero] using big)

def Gap (B n : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c≤B → ∀ z w : ℕ, 3*n^4 ≠ c+(z^2+w^2)

/-- Simultaneously rule out every shift in [1,B] while refining
an arbitrary reduced residue class. -/
theorem refine_class {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) (B : ℕ) :
    ∃ M A : ℕ, 0 < M ∧ A.Coprime M ∧
      ∀ n : ℕ, n ≡ A [MOD M] → n ≡ a [MOD m] ∧ Gap B n := by
  induction B with
  | zero => exact ⟨m,a,hm,ha,fun n h => ⟨h,by intro c x y;omega⟩⟩
  | succ B ih =>
    obtain ⟨M,A,hM,hA,f⟩ := ih
    obtain ⟨L,b,hL,ml,hb,g⟩ := one_shift (Nat.succ_pos B) hM
    obtain ⟨t,s,r⟩ := Nat.chineseRemainder ml A b
    have ht : t.Coprime M := s.gcd_eq.trans hA
    have hk : t.Coprime L := r.gcd_eq.trans hb
    refine ⟨M*L,t,Nat.mul_pos hM hL,ht.mul_right hk,?_⟩
    intro n h
    obtain ⟨lo,old⟩ := f n ((h.of_dvd (dvd_mul_right _ _)).trans s)
    refine ⟨lo,?_⟩
    intro c hc ec
    by_cases last : c=B+1
    · subst c
      exact g n ((h.of_dvd (dvd_mul_left _ _)).trans r)
    exact old c hc (by omega)

def LongGap (B p : ℕ) : Prop :=
  ∀ z w : ℕ, z^2+w^2 ≤ 3*p^4 → z^2+w^2+B < 3*p^4

theorem include_zero {p B : ℕ} (hp : p.Prime) (big : 3 < p)
    (h : Gap B p) : LongGap B p := by
  intro z w le
  by_contra! close
  by_cases e : 3*p^4=z^2+w^2
  · have div : 3∣z^2+w^2 := e ▸ dvd_mul_right _ _
    have d := square_divisor (by decide : Nat.Prime 3) (by decide) div
    rw [←e, sq, Nat.mul_dvd_mul_iff_left (by decide : 0<3)] at d
    rcases (Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow d) with l|l <;> omega
  exact h (3*p^4-(z^2+w^2)) (by omega) (by omega) z w (by omega)

/-- For any B, arbitrarily large primes in any given reduced
residue class have no sum of two squares in [3p⁴-B,3p⁴]. -/
theorem long_gaps {m a : ℕ} (hm : 0 < m) (ha : a.Coprime m) (P B : ℕ) :
    ∃ p > P, p.Prime ∧ p ≡ a [MOD m] ∧ LongGap B p := by
  obtain ⟨M,A,hM,hA,f⟩ := refine_class hm ha B
  obtain ⟨p,gt,hp,h⟩ := Nat.forall_exists_prime_gt_and_modEq (max 3 P) hM.ne' hA
  obtain ⟨cl,gap⟩ := f p h
  exact ⟨p,by omega,hp,cl,include_zero hp (by omega) gap⟩

/-- The two obstructions can be imposed on the same primes. -/
theorem simultaneous (P B T S D : ℕ) :
    ∃ p > P, p.Prime ∧ p%40=39 ∧ LongGap B p ∧
      (∀ d : ℤ, 0 < d → d≤D → ¬IsSquare ((-d:ℤ):ZMod p)) ∧
      ∀ t s : ℤ, |t| ≤ T → |s| ≤ S → ¬Point p t s := by
  let K := D+20+2*T^4+S^2
  let m := 40*K.factorial
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have ha : (m-1).Coprime m :=
    (Nat.coprime_self_sub_left (Nat.succ_le_of_lt hm)).mpr (Nat.coprime_one_left m)
  obtain ⟨p,gt,hp,r,g⟩ := long_gaps hm ha P B
  have h : (p:ℤ) ≡ -1 [ZMOD (m:ℤ)] := by
    refine (Int.natCast_modEq_iff.mpr r).trans ?_
    rw [Int.natCast_sub hm,Int.natCast_one,Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  obtain ⟨cl,ns⟩ := inert K hp h
  exact ⟨p,gt,hp,cl,g,fun d l hi => ns d l (by unfold K;omega),off_box T S D hp ns⟩

/-- In every decomposition into four squares, each pair of
coordinates contributes more than B. -/
theorem any_pair {B p x y z w : ℕ} (g : LongGap B p)
    (e : x^2+y^2+z^2+w^2=3*p^4) : B < x^2+y^2 := by
  have h := g z w (by omega)
  omega

theorem shift_large {B p r c : ℕ} (g : LongGap B p)
    (hr : ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r))
    (e : c+r=3*p^4) : B<c := by
  obtain ⟨z,w,hw⟩ := Nat.eq_sq_add_sq_iff.mpr hr
  have h := g z w (by omega)
  omega

theorem quartic_one {L p : ℕ} (g : LongGap (10*L^4) p)
    {r a b : ℕ} (hr : ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r))
    (e : a^4+(3*a^2-b^2)^2+r=3*p^4) : L < a := by
  have h := shift_large g hr e
  by_contra! bad
  have s : 3*a^2-b^2≤3*L^2 :=
    le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left bad 2))
  nlinarith only [h,Nat.pow_le_pow_left s 2,Nat.pow_le_pow_left bad 4]

theorem quartic_two {L p : ℕ} (g : LongGap (10*L^4) p)
    {r a b : ℕ} (hr : ∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r))
    (e : ((b^2+2*a^2)/3)^2+4*a^4+r=3*p^4) : L < max a b := by
  have h := shift_large g hr e
  by_contra! bad
  obtain ⟨la,lb⟩ := max_le_iff.mp bad
  have s : (b^2+2*a^2)/3≤L^2 := by
    have x := Nat.pow_le_pow_left la 2
    have y := Nat.pow_le_pow_left lb 2
    omega
  nlinarith only [h,Nat.pow_le_pow_left s 2,Nat.pow_le_pow_left la 4,
    Nat.zero_le (L^4)]

/-- For every size bound, unboundedly many primes force at least one
large quartic parameter in either branch of the exact residual test.
This holds simultaneously with exclusion from the finite conic box. -/
theorem no_bounded_solution (P L T S : ℕ) :
    ∃ p > P, p.Prime ∧ p%40=39 ∧ ¬IsSquare ((-53:ℤ):ZMod p) ∧
      (∀ t s : ℤ, |t| ≤ T → |s| ≤ S → ¬Point p t s) ∧
      ∀ r : ℕ, (∀ q ∈ r.primeFactors, q%4=3 → Even (padicValNat q r)) →
        ∀ a b : ℕ,
        (a^4 + (3*a^2-b^2)^2 + r = 3*p^4 → L < a) ∧
        (((b^2+2*a^2)/3)^2 + 4*a^4 + r = 3*p^4 → L < max a b) := by
  obtain ⟨p,gt,hp,cl,g,ns,box⟩ := simultaneous P (10*L^4) T S 53
  exact ⟨p,gt,hp,cl,ns 53 (by decide) (by decide),box,
    fun _ hr _ _ => ⟨quartic_one g hr,quartic_two g hr⟩⟩

end FourthBarrier
