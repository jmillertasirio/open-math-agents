import OMAReductions.R_oeis_a123365_R1_H2_R1_H1_R1

/- Complete the odd exponent branch for A123365.

Write m=p+2. The leading correction K=m(q+r-1)-2qr is one modulo six.
Estimating the next term of both local counts shows K≥7 and r>3q.
The rest of the proof has three parts.

* If one exponent is at least nine, the periodic error in the local
  recurrence gives an integral gap strictly between consecutive integers.
* At exponents three and five, inverse local counts modulo the prime
  powers supply exact integral quotients. These handle the mixed cases
  and the pair of fifth powers.
* For the pair of cubes put S=q+r and T=qr. The equation implies that
  L=(K+6)T-2S²+3K+m satisfies L*T=K*S²+m-2. The odd integer
  2L-K(K+6) must then lie strictly between -1 and 1.

All local counts refer to the original cubes function. We use the
three-step recurrence in the merged parent and the bounds in its ancestor.
-/

namespace OMA.CubeOdd

open OMA.S_oeis_a123365 (cubes)
open OMA.CubeGap (local_counts)
open OMA.R_oeis_a123365_R1 (L2_cubes_le)
open OMA.R_oeis_a123365_R1_H2_R1 (powerBounds)

/-- Separate the first term of the local count. -/
theorem localData (q e : ℕ) (prime : q.Prime) (res : q%3=2) (five : 5 ≤ q)
    (he : 3 ≤ e) :
    ∃ U c : ℤ, 0 < U ∧ 0 < c ∧ (q:ℤ)^2*c ≤ U ∧ 4*U ≤ 5*(q:ℤ)^2*c ∧
    (q:ℤ)^e=q*U ∧ (cubes (q^e):ℤ)=((q:ℤ)-1)*U+c := by
  obtain ⟨i,rfl⟩ : ∃ i, e=i+3 := ⟨e-3,by omega⟩
  have hi := Nat.pow_pos (n:=i) prime.pos
  have lo : 4*q^i ≤ 5*cubes (q^i) := by
    by_cases z : i=0
    · subst i
      rw [(local_counts q prime res).1]
      norm_num
    have t := (powerBounds q i prime res (by omega)).1
    have eq : q^(i-1)*(q-1)+q^(i-1)=q^(i-1)*q := by
      rw [← Nat.mul_succ,show (q-1).succ=q by omega]
    have prod : q^(i-1)*q=q^i := by
      rw [← Nat.pow_succ,show (i-1).succ=i by omega]
    linarith only [eq,prod,t,Nat.mul_le_mul_left (q^(i-1)) five]
  have cap := L2_cubes_le _ hi
  have low : 4*q^(i+2) ≤ 5*q^2*cubes (q^i) := by
    rw [Nat.pow_add]; linarith only [Nat.mul_le_mul_left (q^2) lo]
  have high : q^2*cubes (q^i) ≤ q^(i+2) := by
    rw [Nat.pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ cap
  refine ⟨(q^(i+2):ℕ), (cubes (q^i):ℕ), ?_, ?_, by exact_mod_cast high,
    by exact_mod_cast low, ?_, ?_⟩
  · positivity
  · exact_mod_cast (show 0 < cubes (q^i) by omega)
  · push_cast
    ring
  · rw [(local_counts q prime res).2.2.2 i,Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub prime.pos,Nat.cast_one,mul_comm]

/-- The positive correction to the first approximation is at least two.
The term c*d absorbs the constant two on the right of the equation. -/
theorem lowerK (m q r U V c d K : ℤ) (nine : 9 ≤ m) (five : 5 ≤ q) (ord : q+2 ≤ r)
    (up : 0 < U) (vp : 0 < V) (cp : 0 < c) (dp : 0 < d)
    (cl : 4*U ≤ 5*q^2*c) (dl : 4*V ≤ 5*r^2*d)
    (defK : K=m*(q+r-1)-2*q*r)
    (eq : K*U*V+2=m*(c*(r-1)*V+d*(q-1)*U+c*d)) :
    q < m ∧ 1 < K := by
  have rp : 0 < r := by omega
  have rm : 0 < r-1 := by omega
  have qm : 0 < q-1 := by omega
  have md : 2 < m*(c*d) := by
    have t := mul_le_mul_of_nonneg_left (show 1 ≤ c*d by exact mul_pos cp dp)
      (show 0 ≤ m by omega)
    omega
  have kp : 0 < K := by
    apply (mul_pos_iff_of_pos_right (mul_pos up vp)).mp
    linarith only [eq, md, show 0 < m*(c*(r-1)*V+d*(q-1)*U) by positivity]
  have mq : q < m := by
    by_contra! h
    linarith only [kp,defK, mul_le_mul_of_nonneg_right h (show 0 ≤ q+r-1 by omega),
      mul_lt_mul_of_pos_left (show q < r+1 by omega) (show 0 < q by omega)]
  refine ⟨mq,?_⟩
  have aux : U*V ≤ q*(c*(r-1)*V+d*(q-1)*U) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 5*q by positivity)).mp
    have first := mul_le_mul_of_nonneg_right cl (show 0 ≤ (r-1)*V by positivity)
    by_cases cut : 2*q ≤ r
    · linarith only [first, mul_le_mul_of_nonneg_right (show 5*q ≤ 4*(r-1) by omega)
        (show 0 ≤ U*V by positivity),show 0 ≤ 5*q^2*d*(q-1)*U by positivity]
    · have second : V ≤ 5*q^2*d := by
        have t : r^2 ≤ (2*q)^2 := by gcongr; omega
        linarith only [dl, mul_le_mul_of_nonneg_right t dp.le]
      linarith only [first,mul_le_mul_of_nonneg_right second (show 0 ≤ (q-1)*U by positivity),
        mul_le_mul_of_nonneg_right (show 5*q ≤ 4*(r-1)+(q-1) by omega)
          (show 0 ≤ U*V by positivity)]
  apply (mul_lt_mul_iff_left₀ (mul_pos up vp)).mp
  linarith only [aux,eq,md,mul_le_mul_of_nonneg_right mq.le
    (show 0 ≤ c*(r-1)*V+d*(q-1)*U by positivity)]

/-- K is one modulo six and between 1 and 2*r/q+2*q²/r².
In particular the primes must be separated by a factor greater than three. -/
theorem upperK (m q r U V c d K : ℤ) (five : 5 ≤ q) (ord : q+2 ≤ r)
    (mq : q < m) (apart : m < 2*q) (ms : m%6=3) (qs : q%6=5) (rs : r%6=5)
    (up : 0 < U) (vp : 0 < V) (cp : 0 < c) (dp : 0 < d)
    (cu : q^2*c ≤ U) (du : r^2*d ≤ V)
    (defK : K=m*(q+r-1)-2*q*r)
    (eq : K*U*V+2=m*(c*(r-1)*V+d*(q-1)*U+c*d)) (low : 1 < K) :
    7 ≤ K ∧ K%6=1 ∧ 3*q < r ∧ K*q < 3*r := by
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have km : K%6=1 := by
    have qm : q ≡ -1 [ZMOD 6] := qs
    have rm : r ≡ -1 [ZMOD 6] := rs
    have mm : m ≡ 3 [ZMOD 6] := ms
    rw [defK]
    exact (mm.mul ((qm.add rm).sub (Int.ModEq.refl 1))).sub
      (((Int.ModEq.refl 2).mul qm).mul rm)
  have k7 : 7 ≤ K := by omega
  have close : K*q*r^2 < 2*(r^3+q^3) := by
    have ud : c ≤ U := by
      have t : 1 ≤ q^2 := by nlinarith
      linarith only [cu,mul_le_mul_of_nonneg_right t cp.le]
    have gain : K*U*V < 2*q*(c*r*V+d*q*U) := by
      have t : c*(r-1)*V+d*(q-1)*U+c*d ≤ c*r*V+d*q*U := by
        linarith only [mul_le_mul_of_nonneg_right ud dp.le,mul_pos cp vp]
      linarith only [eq,mul_le_mul_of_nonneg_left t mp.le,
        mul_le_mul_of_nonneg_right apart.le (show 0 ≤ c*r*V+d*q*U by positivity)]
    apply (mul_lt_mul_iff_left₀ (show 0 < q*U*V by positivity)).mp
    linarith only [mul_lt_mul_of_pos_right gain (show 0 < q^2*r^2 by positivity),
      mul_le_mul_of_nonneg_right cu (show 0 ≤ 2*q*r^3*V by positivity),
      mul_le_mul_of_nonneg_right du (show 0 ≤ 2*q^4*U by positivity)]
  have sep : 3*q < r := by
    have t := mul_le_mul_of_nonneg_right k7 (show 0 ≤ q*r^2 by positivity)
    have large : 2*q < r := by
      by_contra! h
      have sr : q^2 ≤ r^2 := by gcongr; omega
      linarith only [t,close,mul_le_mul_of_nonneg_right h (sq_nonneg r),
        mul_le_mul_of_nonneg_left sr (show 0 ≤ q by omega),
        show 0 < q*r^2 by positivity]
    by_contra! h
    have sr : (2*q)^2 ≤ r^2 := by gcongr
    linarith only [t,close,mul_le_mul_of_nonneg_right h (sq_nonneg r),
      mul_le_mul_of_nonneg_left sr (show 0 ≤ q by omega),show 0 < q^3 by positivity]
  refine ⟨k7,km,sep,?_⟩
  apply (mul_lt_mul_iff_left₀ (show 0 < r^2 by positivity)).mp
  have sr : (3*q)^3 ≤ r^3 := by gcongr
  linarith only [close,sr,show 0 < q^3 by positivity]


theorem restrictions (m q r e f : ℕ) (hq : q.Prime) (hr : r.Prime)
    (nine : 9 ≤ m) (five : 5 ≤ q) (ord : q < r) (apart : m < 2*q)
    (ms : m%6=3) (qs : q%6=5) (rs : r%6=5) (he : 3 ≤ e) (hf : 3 ≤ f)
    (hit : (m:ℤ)*(cubes (q^e):ℤ)*(cubes (r^f):ℤ)=((m:ℤ)-2)*(q:ℤ)^e*(r:ℤ)^f+2) :
    (q:ℤ) < m ∧ 3*(q:ℤ) < r ∧
      ∃ K : ℤ, K=m*((q:ℤ)+r-1)-2*(q:ℤ)*r ∧ 7 ≤ K ∧ K%6=1 ∧ K*q < 3*(r:ℤ) := by
  obtain ⟨U,c,up,cp,cu,cl,qu,qc⟩ := localData q e hq (by omega) five he
  obtain ⟨V,d,vp,dp,du,dl,rv,rd⟩ := localData r f hr (by omega) (by omega) hf
  rw [qu,rv,qc,rd] at hit
  let K := (m:ℤ)*((q:ℤ)+r-1)-2*(q:ℤ)*r
  have eq : K*U*V+2=(m:ℤ)*(c*((r:ℤ)-1)*V+d*((q:ℤ)-1)*U+c*d) := by
    dsimp [K]
    linear_combination -hit
  obtain ⟨mq,low⟩ := lowerK m q r U V c d K (by omega) (by omega) (by omega)
    up vp cp dp cl dl rfl eq
  obtain ⟨k7,km,sep,close⟩ := upperK m q r U V c d K (by omega) (by omega) mq (by omega)
    (by omega) (by omega) (by omega) up vp cp dp cu du rfl eq low
  exact ⟨mq, sep, K, rfl, k7, km, close⟩

/-- Clear the reciprocal of the local count modulo the prime power u.
With Q*C+1=u*W the quotient h has a second convenient identity. -/
theorem inverse (m u v C D Q W : ℤ) (up : 0 < u)
    (ident : Q*C+1=u*W) (hit : m*C*D=(m-2)*u*v+2) :
    ∃ h : ℤ, h*u=m*D+2*Q ∧ h*C=(m-2)*v+2*W := by
  let h := m*D*W-Q*(m-2)*v
  have hu : h*u=m*D+2*Q := by
    dsimp [h]
    linear_combination Q*hit - m*D*ident
  refine ⟨h,hu,?_⟩
  apply mul_left_cancel₀ up.ne'
  linear_combination C*hu + hit + 2*ident

theorem invThree (m x v D : ℤ) (mp : 0 < m) (dp : 0 < D)
    (five : 5 ≤ x) (ms : m%6=3) (xs : x%6=5) (ds : D%2=1)
    (hit : m*(x^3-x^2+1)*D=(m-2)*x^3*v+2) :
    ∃ h : ℤ, 0 < h ∧ h%6=1 ∧ h*x^3=m*D-2*(x^2+1) ∧
      h*(x^3-x^2+1)=(m-2)*v-2*(x^2-x+1) := by
  obtain ⟨h,eq,eq'⟩ := inverse m (x^3) v _ D (-(x^2+1)) (-(x^2-x+1))
    (by positivity) (by ring) hit
  rw [show 2 * -(x^2+1) = -(2*(x^2+1)) by ring,← sub_eq_add_neg] at eq
  have hs : h%6=1 := by
    have xm : x ≡ -1 [ZMOD 6] := xs
    have md : m*D ≡ 3 [ZMOD 6] := by
      have t := (show m ≡ 3 [ZMOD 6] from ms).mul (Int.ModEq.refl D)
      have a : 3*D%6=3 := by omega
      exact t.trans a
    have s : h*(-1)^3 ≡ 3-2*((-1)^2+1) [ZMOD 6] := by
      apply ((Int.ModEq.refl h).mul (xm.pow 3)).symm.trans
      rw [eq]
      exact md.sub ((Int.ModEq.refl 2).mul ((xm.pow 2).add (Int.ModEq.refl 1)))
    change (h*(-1)^3)%6=5 at s
    norm_num at s
    omega
  have hp : 0 < h := by
    by_contra! bad
    have lt : 2*(x^2+1) < x^3 := by
      nlinarith [mul_le_mul_of_nonneg_right five (sq_nonneg x)]
    linarith only [lt, mul_le_mul_of_nonneg_right (show h ≤ -1 by omega)
      (show 0 ≤ x^3 by positivity),eq,mul_pos mp dp]
  exact ⟨h,hp,hs,eq,by linarith only [eq']⟩

theorem invFive (m x v D : ℤ) (mp : 0 < m) (dp : 0 < D)
    (five : 5 ≤ x) (ms : m%6=3) (xs : x%6=5) (ds : D%2=1)
    (hit : m*(x^5-x^4+x^2-x+1)*D=(m-2)*x^5*v+2) :
    ∃ h : ℤ, 0 < h ∧ h%6=5 ∧ h*x^5=m*D+2*(x^3-x-1) ∧
      h*(x^5-x^4+x^2-x+1)=(m-2)*v+2*((x-1)^2*(x+1)) := by
  obtain ⟨h,eq,eq'⟩ := inverse m (x^5) v _ D (x^3-x-1) ((x-1)^2*(x+1))
    (by positivity) (by ring) hit
  have hs : h%6=5 := by
    have xm : x ≡ -1 [ZMOD 6] := xs
    have md : m*D ≡ 3 [ZMOD 6] := by
      have t := (show m ≡ 3 [ZMOD 6] from ms).mul (Int.ModEq.refl D)
      have a : 3*D%6=3 := by omega
      exact t.trans a
    have s : h*(-1)^5 ≡ 3+2*((-1)^3-(-1)-1) [ZMOD 6] := by
      apply ((Int.ModEq.refl h).mul (xm.pow 5)).symm.trans
      rw [eq]
      exact md.add ((Int.ModEq.refl 2).mul (((xm.pow 3).sub xm).sub (Int.ModEq.refl 1)))
    change (h*(-1)^5)%6=1 at s
    norm_num at s
    omega
  have hp : 0 < h := by
    apply (mul_pos_iff_of_pos_right (show 0 < x^5 by positivity)).mp
    nlinarith only [eq,mul_pos mp dp, mul_le_mul_of_nonneg_right five (sq_nonneg x),
      show 2*x ≤ x^2 by nlinarith, five]
  exact ⟨h,hp,hs,eq,eq'⟩

theorem factThree (x : ℤ) (lo : 5 ≤ x) (xs : x%6=5) :
    0 < x^3-x^2+1 ∧ x^3-x^2+1 < x^3 ∧ (x^3-x^2+1)%2=1 := by
  have a : x ≡ 1 [ZMOD 2] := by change x%2=1; omega
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right lo (sq_nonneg x)],by nlinarith,
    ((a.pow 3).sub (a.pow 2)).add (Int.ModEq.refl 1)⟩

theorem factFive (x : ℤ) (lo : 5 ≤ x) (xs : x%6=5) :
    0 < x^5-x^4+x^2-x+1 ∧ x^5-x^4+x^2-x+1 < x^5 ∧ (x^5-x^4+x^2-x+1)%2=1 := by
  have a : x ≡ 1 [ZMOD 2] := by change x%2=1; omega
  have sq : 25 ≤ x^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_right lo (show 0 ≤ x^4 by positivity)
  have p := mul_le_mul_of_nonneg_right sq (sq_nonneg x)
  exact ⟨by nlinarith,by nlinarith,
    ((((a.pow 5).sub (a.pow 4)).add (a.pow 2)).sub a).add (Int.ModEq.refl 1)⟩

theorem lowerThree (q r m : ℤ) (five : 5 ≤ q) (sep : 3*q < r) (ms : m%6=3)
    (qs : q%6=5) (rs : r%6=5) (mq : q < m) (apart : m < 2*q)
    (hit : m*(q^3-q^2+1)*(r^3-r^2+1)=(m-2)*q^3*r^3+2) :
    17 ≤ q ∧ r^3 < 2*q^4 := by
  obtain ⟨cp,cu,cs⟩ := factThree q five qs
  obtain ⟨k,kp,_,keq,_⟩ := invThree m r (q^3) _ (by omega) cp
    (by omega) ms rs cs (by linear_combination hit)
  have rp : 0 < r := by omega
  have small : r^3 < 2*q^4 := by
    have t := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show 0 ≤ r^3 by positivity)
    linarith only [t, keq, sq_nonneg r,
      mul_lt_mul_of_pos_left cu (show 0 < m by omega),
      mul_lt_mul_of_pos_right apart (show 0 < q^3 by positivity)]
  have bound : 27 < 2*q := by
    apply (mul_lt_mul_iff_left₀ (show 0 < q^3 by positivity)).mp
    have t : (3*q)^3 ≤ r^3 := by gcongr
    linarith only [t,small]
  exact ⟨by omega,small⟩

/-- For two cubes the odd integer 2*L-K*(K+6) has absolute value below one. -/
theorem bothThree (q r m K : ℤ) (five : 5 ≤ q) (sep : 3*q < r) (ms : m%6=3)
    (qs : q%6=5) (rs : r%6=5) (mq : q < m) (apart : m < 2*q)
    (defK : K=m*(q+r-1)-2*q*r) (k7 : 7 ≤ K) (km : K%6=1) (small : K*q < 3*r)
    (hit : m*(q^3-q^2+1)*(r^3-r^2+1)=(m-2)*q^3*r^3+2) : False := by
  obtain ⟨q17,r3⟩ := lowerThree q r m five sep ms qs rs mq apart hit
  let T := q*r
  let S := q+r
  let L := (K+6)*T-2*S^2+3*K+m
  let M := 2*L-K*(K+6)
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have tp : 0 < T := mul_pos (by omega) rp
  have eqL : L*T=K*S^2+m-2 := by
    dsimp [L,T,S]
    linear_combination ((q*r)^2-(q+r)^2+3*(q*r))*defK - hit
  have eqM : M*T=K*(3*K+m-L)+2*(m-2) := by
    dsimp [M,L] at eqL ⊢
    linear_combination 2*eqL
  have low : 4*K ≤ L := by
    have t : 4*T ≤ S^2 := by dsimp [T,S]; nlinarith [sq_nonneg (q-r)]
    apply (mul_le_mul_iff_left₀ tp).mp
    linarith only [eqL,mq,five,mul_le_mul_of_nonneg_left t (show 0 ≤ K by omega)]
  have hi : L*q ≤ 2*K*r := by
    have t : S^2 ≤ 2*r^2 := by
      have h : (3*S)^2 ≤ (4*r)^2 := by dsimp [S]; gcongr ?_ ^ 2; omega
      linarith only [h, sq_nonneg r]
    have aux : L*q < 2*K*r+1 := by
      apply (mul_lt_mul_iff_left₀ rp).mp
      dsimp [T] at eqL
      linarith only [eqL,show m < r by omega,
        mul_le_mul_of_nonneg_left t (show 0 ≤ K by omega)]
    omega
  have kl : K*L < T := by
    have sq : (K*q)^2 ≤ (3*r)^2 := by gcongr
    have x : K*L*q^3 ≤ 18*r^3 := by
      linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ K*q^2 by positivity),
        mul_le_mul_of_nonneg_right sq rp.le]
    have t : 36*q < r*q := by
      nlinarith [mul_lt_mul_of_pos_right sep (show 0 < q by omega)]
    apply (mul_lt_mul_iff_left₀ (show 0 < q^3 by positivity)).mp
    dsimp [T]
    linarith only [x,r3,mul_lt_mul_of_pos_right t (show 0 < q^3 by positivity)]
  have above : -1 < M := by
    apply (mul_lt_mul_iff_left₀ tp).mp
    linarith only [eqM,kl,show 0 < K*(3*K+m) by positivity, mq,five]
  have below : M < 1 := by
    apply (mul_lt_mul_iff_left₀ tp).mp
    dsimp [T] at eqM ⊢
    linarith only [eqM,mul_le_mul_of_nonneg_left low (show 0 ≤ K by omega),
      mul_lt_mul_of_pos_left apart (show 0 < K by omega), small,
      mul_le_mul_of_nonneg_right q17 rp.le,apart,sep,five,sq_nonneg K]
  have odd : K*(K+6)%2=1 := by
    rw [Int.mul_emod, show K%2=1 by omega, show (K+6)%2=1 by omega]
    decide
  dsimp [M] at above below
  omega

/-- If the lower power is at the smaller prime, its whole coefficient
is too small to have the required residue at the larger prime. -/
theorem threeFive (q r m : ℤ) (five : 5 ≤ q) (sep : 3*q < r) (ms : m%6=3)
    (qs : q%6=5) (rs : r%6=5) (mq : q < m) (apart : m < 2*q)
    (hit : m*(q^3-q^2+1)*(r^5-r^4+r^2-r+1)=(m-2)*q^3*r^5+2) : False := by
  obtain ⟨cp,cu,cs⟩ := factThree q five qs
  obtain ⟨k,kp,_,keq,_⟩ := invFive m r (q^3) _ (by omega) cp
    (by omega) ms rs cs (by linear_combination hit)
  have rp : 0 < r := by omega
  have sq : 2*r+2 ≤ r^2 := by nlinarith
  have sm : m*(q^3-q^2+1) ≤ 2*r*r^3 := by
    refine mul_le_mul (by omega) (le_trans cu.le ?_) cp.le (by omega)
    gcongr; omega
  linarith only [keq,sm,mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
    (show 0 ≤ r^5 by positivity),mul_le_mul_of_nonneg_right sq
    (show 0 ≤ r^3 by positivity),rp]

/-- An integral reciprocal quotient h at q and a second integer J at r
have product less than 4*r. -/
theorem mixedBounds (q r m h J : ℤ) (five : 5 ≤ q) (sep : 3*q < r)
    (bound : r ≤ 2*q^2) (mq : q < m) (apart : m < 2*q) (hp : 0 < h)
    (hu : h*q^5=m*(r^3-r^2+1)+2*(q^3-q-1))
    (jEq : J*r^2=m*((q-1)^2*(q+1))-h) : 0 < J ∧ h*J < 4*r := by
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have hu' : h*q^5 < m*r^3 := by
    have sq : (3*q)^2 ≤ r^2 := by gcongr
    have h1 := mul_le_mul_of_nonneg_left sq (show 0 ≤ q by omega)
    linarith only [h1, hu, mul_le_mul_of_nonneg_right mq.le (sq_nonneg r), apart,
      show 0 < q^3 by positivity]
  have jp : 0 < J := by
    have t : h < m*(8*q) := by
      have cubed : r^3 ≤ (2*q^2)^3 := by gcongr
      apply (mul_lt_mul_iff_left₀ (show 0 < q^5 by positivity)).mp
      linarith only [hu',mul_le_mul_of_nonneg_left cubed mp.le]
    have low : 8*q ≤ (q-1)^2*(q+1) := by
      have sq : 16 ≤ (q-1)^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right sq (show 0 ≤ q by omega),sq,five]
    apply (mul_pos_iff_of_pos_right (show 0 < r^2 by positivity)).mp
    linarith only [t, jEq, mul_le_mul_of_nonneg_left low mp.le]
  refine ⟨jp,?_⟩
  have ju : J*r^2 ≤ m*q^3 := by
    have high : (q-1)^2*(q+1) ≤ q^3 := by nlinarith
    linarith only [jEq,hp,mul_le_mul_of_nonneg_left high mp.le]
  have prod := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hu' ju
    (by positivity) (by positivity)
  have s : m^2 ≤ (2*q)^2 := by gcongr
  apply (mul_lt_mul_iff_left₀ (show 0 < q^5*r^2 by positivity)).mp
  linarith only [prod,mul_le_mul_of_nonneg_right s (show 0 ≤ q^3*r^3 by positivity)]

theorem mixedEnd (q r m k : ℤ) (five : 5 ≤ q) (nine : 9 ≤ m)
    (qs : q%6=5) (mq : q < m) (apart : m < 2*q) (kp : 0 < k) (ks : k%6=1)
    (sq : (r+1)^2=m*((q-1)^2*(q+1))) (eq : (2*r+1)*k=m*(m-2)-4)
    (rp : 0 < r) : False := by
  have lo : (q^2-1)^2 ≤ (r+1)^2 := by
    rw [sq, show (q^2-1)^2=(q+1)*((q-1)^2*(q+1)) by ring]
    gcongr; omega
  have rr : q^2-1 ≤ r+1 := by nlinarith
  have small : k < 3 := by
    by_contra! t
    have s : m^2 ≤ (2*q)^2 := by gcongr
    linarith only [eq,s,mul_le_mul_of_nonneg_left t (show 0 ≤ 2*r+1 by omega),
      rr, nine,show 25 ≤ q^2 by nlinarith]
  have val : k=1 := by omega
  rw [val,mul_one] at eq
  have dvd : m ∣ 9 := by
    refine ⟨4*((q-1)^2*(q+1))-m*(m-2)^2+6*(m-2),?_⟩
    linear_combination 4*sq - (m*(m-2)-3+2*(r+1))*eq
  have t := Int.le_of_dvd (by decide : (0:ℤ)<9) dvd
  have m9 : m=9 := by omega
  have q5 : q=5 := by omega
  rw [m9] at eq
  have r29 : r=29 := by omega
  rw [q5,m9,r29] at sq
  norm_num at sq

theorem fiveThree (q r m : ℤ) (five : 5 ≤ q) (sep : 3*q < r) (ms : m%6=3)
    (qs : q%6=5) (rs : r%6=5) (mq : q < m) (apart : m < 2*q)
    (bound : r ≤ 2*q^2) (nine : 9 ≤ m)
    (hit : m*(q^5-q^4+q^2-q+1)*(r^3-r^2+1)=(m-2)*q^5*r^3+2) : False := by
  obtain ⟨cp,_,cs⟩ := factFive q five qs
  obtain ⟨dp,_,ds⟩ := factThree r (by omega) rs
  obtain ⟨h,hp,hs,hu,hc⟩ := invFive m q (r^3) _ (by omega) dp five ms qs ds hit
  obtain ⟨k,kp,ks,kv,_⟩ := invThree m r (q^5) _ (by omega) cp (by omega) ms rs cs
    (by linear_combination hit)
  have rp : 0 < r := by omega
  have dv : 2 ∣ h*k-m*(m-2) := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod,Int.mul_emod,Int.mul_emod m,show h%2=1 by omega,
      show k%2=1 by omega, show m%2=1 by omega,show (m-2)%2=1 by omega]
    decide
  obtain ⟨d,hd⟩ := dv
  let J := d*r+h
  have jEq : J*r^2=m*((q-1)^2*(q+1))-h := by
    dsimp [J]
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination h*kv + m*hc - r^3*hd
  obtain ⟨jp,small⟩ := mixedBounds q r m h J five sep bound mq apart hp hu jEq
  have jm : J%6=1 := by
    have rm : r ≡ -1 [ZMOD 6] := rs
    have zero : q+1 ≡ 0 [ZMOD 6] := by change (q+1)%6=0; omega
    have t : J*(-1)^2 ≡ m*((q-1)^2*0)-5 [ZMOD 6] := by
      apply ((Int.ModEq.refl J).mul (rm.pow 2)).symm.trans
      rw [jEq]
      exact ((Int.ModEq.refl m).mul ((Int.ModEq.refl ((q-1)^2)).mul zero)).sub
        (show h ≡ 5 [ZMOD 6] from hs)
    have u : J ≡ -5 [ZMOD 6] := by simpa using t
    exact u
  have dm : d%6=4 := by
    have t : d*(-1) ≡ 1-5 [ZMOD 6] := by
      apply ((Int.ModEq.refl d).mul (show r ≡ -1 [ZMOD 6] from rs)).symm.trans
      rw [show d*r=J-h by dsimp [J]; ring]
      exact (show J ≡ 1 [ZMOD 6] from jm).sub (show h ≡ 5 [ZMOD 6] from hs)
    change (d*(-1))%6=2 at t
    omega
  have neg : d ≤ -2 := by
    by_contra! bad
    have large := mul_le_mul_of_nonneg_right (show 4 ≤ d by omega) rp.le
    have t := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) jp.le
    dsimp [J] at t small
    linarith only [large,hp,t,small]
  have large := mul_le_mul_of_nonneg_right neg rp.le
  have hlarge : 2*r < h := by dsimp [J] at jp; linarith only [large,jp]
  have one : J=1 := by
    by_contra bad
    have t := mul_le_mul_of_nonneg_left (show 2 ≤ J by omega) hp.le
    linarith only [t,small,hlarge]
  have dt : d = -2 := by
    by_contra bad
    have t := mul_le_mul_of_nonneg_right (show d ≤ -4 by omega) rp.le
    rw [one,mul_one] at small
    dsimp [J] at one
    linarith only [t,one,small]
  have heq : h=2*r+1 := by dsimp [J] at one; rw [dt] at one; omega
  rw [one,heq] at jEq
  rw [heq,dt] at hd
  exact mixedEnd q r m k five nine qs mq apart kp ks (by linarith only [jEq])
    (by linarith only [hd]) rp

/-- For two fifth powers the product of the two integral quotients is an
odd integer strictly between m*(m-2) and m*(m-2)+2. -/
theorem bothFive (q r m : ℤ) (five : 5 ≤ q) (sep : 3*q < r) (ms : m%6=3)
    (qs : q%6=5) (rs : r%6=5) (mq : q < m) (apart : m < 2*q)
    (hit : m*(q^5-q^4+q^2-q+1)*(r^5-r^4+r^2-r+1)=(m-2)*q^5*r^5+2) : False := by
  obtain ⟨cp,cu,cs⟩ := factFive q five qs
  obtain ⟨dp,_,ds⟩ := factFive r (by omega) rs
  obtain ⟨h,hp,hs,hu,_⟩ := invFive m q (r^5) _ (by omega) dp five ms qs ds hit
  obtain ⟨k,kp,ks,kv,kd⟩ := invFive m r (q^5) _ (by omega) cp (by omega) ms rs cs
    (by linear_combination hit)
  have rp : 0 < r := by omega
  have mp : 0 < m := by omega
  have qp : 0 < q^5 := by positivity
  have gain : (h*k-m*(m-2))*q^5=2*(m*((r-1)^2*(r+1))+k*(q^3-q-1)) := by
    linear_combination k*hu + m*kd
  have sq : 2*m^2+2 < r^2 := by
    have small : m^2 ≤ (2*q)^2 := by gcongr
    have large : (3*q)^2 ≤ r^2 := by gcongr
    nlinarith only [small,large,five]
  have cap : k*r^5 < m*q^5+2*r^3 := by
    linarith only [kv,mul_lt_mul_of_pos_left cu mp,rp]
  have km : k ≤ m := by
    by_contra! bad
    have sr : q^5 ≤ r^5 := by gcongr; omega
    linarith only [cap,mul_le_mul_of_nonneg_left sr mp.le,
      mul_le_mul_of_nonneg_right (show m+1 ≤ k by omega) (show 0 ≤ r^5 by positivity),
      mul_lt_mul_of_pos_right (show 2 < r^2 by linarith only [sq, sq_nonneg m]) (show 0 < r^3 by positivity)]
  have lower : 2*m*r^3 < q^5 := by
    apply (mul_lt_mul_iff_right₀ mp).mp
    linarith only [cap,mul_le_mul_of_nonneg_right (show 1 ≤ k by omega)
      (show 0 ≤ r^5 by positivity),mul_lt_mul_of_pos_right sq (show 0 < r^3 by positivity)]
  have pos : 0 < q^3-q-1 := by
    nlinarith only [five,mul_le_mul_of_nonneg_right five (sq_nonneg q)]
  have low : 0 < h*k-m*(m-2) := by
    apply (mul_pos_iff_of_pos_right qp).mp
    rw [gain]
    have : 0 < r-1 := by omega
    positivity
  have hi : h*k-m*(m-2) < 2 := by
    apply (mul_lt_mul_iff_left₀ qp).mp
    have a : (r-1)^2*(r+1) ≤ r^3 := by nlinarith only [show 5 ≤ r by omega]
    have b : q^3-q-1 ≤ r^3 := by
      have t : q^3 ≤ r^3 := by gcongr; omega
      linarith only [t,five]
    linarith only [gain,lower,mul_le_mul_of_nonneg_left a mp.le,
      mul_le_mul km b pos.le mp.le]
  have even : (h*k-m*(m-2))%2=0 := by
    rw [Int.sub_emod, Int.mul_emod,Int.mul_emod m,show h%2=1 by omega,
      show k%2=1 by omega,show m%2=1 by omega,show (m-2)%2=1 by omega]
    decide
  omega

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

theorem tail (q e : ℕ) (prime : q.Prime) (res : q%3=2) (five : 5 ≤ q) (he : 9 ≤ e) :
    ∃ E : ℤ, ((q:ℤ)^2+q+1)*(cubes (q^e):ℤ)=(q:ℤ)^2*(q:ℤ)^e+E ∧
      (q:ℤ)+1 ≤ E ∧ 5*(q:ℤ)^8*E ≤ 6*(q:ℤ)^e := by
  obtain ⟨E, eqn, lo, hi, val⟩ := errorTerm q e prime res
  refine ⟨E, by exact_mod_cast eqn, by exact_mod_cast lo, ?_⟩
  have t : 5*q^8*E ≤ 6*q^e := by
    by_cases h : e = 9
    · subst e
      rw [val (by decide)]
      calc
        _ = q^8*(5*(q+1)) := by ring
        _ ≤ q^8*(6*q) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · have sq : 5*q ≤ q^2 := by have := Nat.mul_le_mul_right q five; grind +ring
      calc
        _ = q^8*(5*E) := by ring
        _ ≤ q^8*(6*q^2) := Nat.mul_le_mul_left _ (by omega)
        _ = 6*q^10 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right prime.pos (by omega))
  exact_mod_cast t

/-- The first two relevant local counts and a uniform lower bound. -/
theorem exactLow (x e : ℕ) (prime : x.Prime) (res : x%3=2) (five : 5 ≤ x)
    (he : 3 ≤ e) :
    (x:ℤ)^2 ≤ (cubes (x^e):ℤ) ∧ (cubes (x^e):ℤ) ≤ (x:ℤ)^e ∧
    (cubes (x^3):ℤ)=(x:ℤ)^3-x^2+1 ∧
    (cubes (x^5):ℤ)=(x:ℤ)^5-x^4+x^2-x+1 := by
  have pos := prime.pos
  obtain ⟨zero, _, two, rec⟩ := local_counts x prime res
  have low := (powerBounds x e prime res (by omega)).1
  have t : x^2 ≤ cubes (x^e) := by
    have h : x^2 ≤ x^(e-1) := Nat.pow_le_pow_right pos (by omega)
    have k := Nat.mul_le_mul_left (x^(e-1)) (show 1 ≤ x-1 by omega)
    rw [Nat.mul_one] at k
    omega
  refine ⟨by exact_mod_cast t,by exact_mod_cast L2_cubes_le _ (Nat.pow_pos (n:=e) pos),?_,?_⟩
  · rw [rec 0,zero,Nat.cast_add,Nat.cast_mul,Nat.cast_sub pos]
    push_cast
    ring
  · have sq : x ≤ x^2 := by nlinarith only [five]
    rw [rec 2,two,Nat.cast_add,Nat.cast_mul,Nat.cast_sub pos,Nat.cast_add,Nat.cast_sub sq]
    push_cast
    ring

/-- After clearing one local count, a positive integral gap L is bounded
by 6*A/(5*x^8) for exponents at least nine. -/
theorem tailGap (x C u E A B : ℤ) (five : 5 ≤ x) (up : 0 < u) (big : 2*(x+1) < A)
    (err : (x^2+x+1)*C=x^2*u+E) (el : x+1 ≤ E) (eu : 5*x^8*E ≤ 6*u)
    (hit : A*C=B*u+2) :
    0 < B*(x^2+x+1)-A*x^2 ∧ 5*x^8*(B*(x^2+x+1)-A*x^2) < 6*A := by
  let L := B*(x^2+x+1)-A*x^2
  have h : L*u+2*(x^2+x+1)=A*E := by
    dsimp [L]
    linear_combination A*err - (x^2+x+1)*hit
  have ap : 0 < A := by omega
  constructor
  · apply (mul_pos_iff_of_pos_right up).mp
    change 0 < L*u
    linarith only [h, mul_le_mul_of_nonneg_left el ap.le,
      mul_lt_mul_of_pos_right big (show 0 < x+1 by omega),five]
  · apply (mul_lt_mul_iff_left₀ up).mp
    change 5*x^8*L*u < 6*A*u
    linarith only [mul_le_mul_of_nonneg_left eu ap.le,congrArg (fun z => 5*x^8*z) h,
      show 0 < 5*x^8*(2*(x^2+x+1)) by positivity]

theorem rLarge (m q r C D u v F : ℤ) (five : 5 ≤ q) (ord : q < r)
    (nine : 9 ≤ m) (apart : m < 2*q) (bound : r ≤ 2*q^2) (vp : 0 < v)
    (low : q^2 ≤ C) (hi : C ≤ q^5)
    (er : (r^2+r+1)*D=r^2*v+F) (fl : r+1 ≤ F) (fu : 5*r^8*F ≤ 6*v)
    (hit : m*C*D=(m-2)*u*v+2) : False := by
  have rp : 0 < r := by omega
  have big : 2*(r+1) < m*C := by
    nlinarith only [five,bound,mul_le_mul nine low (sq_nonneg q) (by omega)]
  obtain ⟨pos,cap⟩ := tailGap r D v F (m*C) ((m-2)*u) (by omega) vp big er fl fu hit
  have small : m*C ≤ 2*q*q^5 := mul_le_mul apart.le hi ((sq_nonneg q).trans low) (by omega)
  have t : q^8 ≤ r^8 := by gcongr
  have sq : 25 ≤ q^2 := by nlinarith only [five]
  linarith only [small,t,cap,
    mul_le_mul_of_nonneg_left (show 1 ≤ (m-2)*u*(r^2+r+1)-m*C*r^2 by omega)
      (show 0 ≤ 5*r^8 by positivity),
    mul_le_mul_of_nonneg_right sq (show 0 ≤ q^6 by positivity),
    show 0 < q^6 by positivity]

theorem qLargeThree (m q r L : ℤ) (five : 5 ≤ q) (ord : q < r)
    (ms : m%6=3) (qs : q%6=5) (rs : r%6=5)
    (bound : r ≤ 2*q*(q-1))
    (defL : L=(m-2)*r^3*(q^2+q+1)-m*(r^3-r^2+1)*q^2)
    (lp : 0 < L) (cap : 5*q^8*L < 6*(2*q*r^3)) : False := by
  have lm : L%2=0 := by
    have qm : q ≡ 1 [ZMOD 2] := by change q%2=1; omega
    have rm : r ≡ 1 [ZMOD 2] := by change r%2=1; omega
    have mm : m ≡ 1 [ZMOD 2] := by change m%2=1; omega
    rw [defL]
    exact ((((mm.sub (Int.ModEq.refl 2)).mul (rm.pow 3)).mul
      (((qm.pow 2).add qm).add (Int.ModEq.refl 1)))).sub
      ((mm.mul (((rm.pow 3).sub (rm.pow 2)).add (Int.ModEq.refl 1))).mul (qm.pow 2))
  have poly : 96*(q-1)^3 ≤ 10*q^4 := by
    obtain ⟨x,xp,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ q=x+5 := ⟨q-5,by omega,by omega⟩
    rw [← sub_nonneg]
    ring_nf
    positivity
  have t : r^3 ≤ (2*q*(q-1))^3 := by gcongr; omega
  linarith only [cap,mul_le_mul_of_nonneg_right poly (show 0 ≤ q^4 by positivity),
    mul_le_mul_of_nonneg_left t (show 0 ≤ 12*q by positivity),
    mul_le_mul_of_nonneg_left (show 2 ≤ L by omega) (show 0 ≤ 5*q^8 by positivity)]

theorem qLargeFive (m q r L : ℤ) (five : 5 ≤ q) (sep : 3*q < r)
    (nine : 9 ≤ m) (apart : m < 2*q) (bound : r ≤ 2*q^2)
    (defL : L=(m-2)*r^5*(q^2+q+1)-m*(r^5-r^4+r^2-r+1)*q^2)
    (lp : 0 < L) (cap : 5*q^8*L < 6*(2*q*r^5)) : False := by
  let G := (m-2)*(q^2+q+1)*(r^2+r+1)-m*q^2*r^2
  have rp : 0 < r := by omega
  have ident : G*r^5=L*(r^2+r+1)+m*q^2*(r^2+1) := by
    dsimp [G]; rw [defL]; ring
  have gp : 0 < G := by
    apply (mul_pos_iff_of_pos_right (show 0 < r^5 by positivity)).mp
    rw [ident]
    positivity
  have first : 2*L*(r^2+r+1) < r^5 := by
    have a : r^2+r+1 ≤ 8*q^4 := by
      have s : r^2 ≤ (2*q^2)^2 := by gcongr
      have t : r+1 ≤ r^2 := by nlinarith only [show 5 ≤ r by omega]
      linarith only [s,t]
    have b : 24*q*(r^2+r+1) ≤ 5*q^8 := by
      have t : 5^3 ≤ q^3 := by gcongr
      linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ q by omega),
        mul_le_mul_of_nonneg_right t (show 0 ≤ q^5 by positivity),
        show 0 < q^5 by positivity]
    apply (mul_lt_mul_iff_left₀ (show 0 < 12*q by positivity)).mp
    linarith only [cap,mul_le_mul_of_nonneg_right b lp.le]
  have second : 2*m*q^2*(r^2+1) < r^5 := by
    have c : (3*q)^3 ≤ r^3 := by gcongr
    have low : 1 ≤ r^2 := by nlinarith only [show 5 ≤ r by omega]
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg r),
      mul_le_mul_of_nonneg_right apart.le (show 0 ≤ q^2*(r^2+1) by positivity),
      mul_le_mul_of_nonneg_left low (show 0 ≤ q^3 by positivity),show 0 < q^3 by positivity]
  linarith only [first,second,ident,mul_le_mul_of_nonneg_right
    (show 1 ≤ G by omega) (show 0 ≤ r^5 by positivity)]

theorem qLarge (m q r C D u v E : ℤ) (five : 5 ≤ q) (sep : 3*q < r)
    (nine : 9 ≤ m) (apart : m < 2*q) (ms : m%6=3) (qs : q%6=5) (rs : r%6=5)
    (bound : r ≤ 2*q*(q-1)) (up : 0 < u)
    (low : r^2 ≤ D) (hi : D ≤ v)
    (pair : (v=r^3 ∧ D=r^3-r^2+1) ∨ (v=r^5 ∧ D=r^5-r^4+r^2-r+1))
    (er : (q^2+q+1)*C=q^2*u+E) (fl : q+1 ≤ E) (fu : 5*q^8*E ≤ 6*u)
    (hit : m*C*D=(m-2)*u*v+2) : False := by
  have wide : r ≤ 2*q^2 := by linarith only [bound,five]
  have big : 2*(q+1) < m*D := by
    nlinarith only [five,sep,mul_le_mul nine low (sq_nonneg r) (by omega)]
  let L := (m-2)*v*(q^2+q+1)-m*D*q^2
  obtain ⟨lp,cap⟩ := tailGap q C u E (m*D) ((m-2)*v) five up big er fl fu
    (by linear_combination hit)
  have t : 5*q^8*L < 6*(2*q*v) := by
    linarith only [cap,mul_le_mul apart.le hi ((sq_nonneg r).trans low) (show 0 ≤ 2*q by omega)]
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact qLargeThree m q r L five (by omega) ms qs rs bound rfl lp t
  · exact qLargeFive m q r L five sep nine apart wide rfl lp t


theorem oddCases (m q r C D u v K : ℤ) (five : 5 ≤ q) (sep : 3*q < r)
    (nine : 9 ≤ m) (apart : m < 2*q) (ms : m%6=3) (qs : q%6=5) (rs : r%6=5)
    (bound : r ≤ 2*q^2) (mq : q < m)
    (pq : (u=q^3 ∧ C=q^3-q^2+1) ∨ (u=q^5 ∧ C=q^5-q^4+q^2-q+1))
    (pr : (v=r^3 ∧ D=r^3-r^2+1) ∨ (v=r^5 ∧ D=r^5-r^4+r^2-r+1))
    (defK : K=m*(q+r-1)-2*q*r) (k7 : 7 ≤ K) (km : K%6=1) (small : K*q < 3*r)
    (hit : m*C*D=(m-2)*u*v+2) : False := by
  rcases pq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases pr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bothThree q r m K five sep ms qs rs mq apart defK k7 km small hit
  · exact threeFive q r m five sep ms qs rs mq apart hit
  · exact fiveThree q r m five sep ms qs rs mq apart bound nine hit
  · exact bothFive q r m five sep ms qs rs mq apart hit

theorem allOdd (m q r e f : ℕ) (hq : q.Prime) (hr : r.Prime)
    (nine : 9 ≤ m) (five : 5 ≤ q) (ord : q < r) (apart : m < 2*q)
    (ms : m%6=3) (qs : q%6=5) (rs : r%6=5) (he : 3 ≤ e) (hf : 3 ≤ f)
    (bound : r ≤ (2*q-1)*(q-1)) (es : e=3 ∨ e=5 ∨ 9 ≤ e)
    (fs : f=3 ∨ f=5 ∨ 9 ≤ f) (small : e ≤ 8 ∨ f ≤ 8)
    (hit : (m:ℤ)*(cubes (q^e):ℤ)*(cubes (r^f):ℤ)=((m:ℤ)-2)*(q:ℤ)^e*(r:ℤ)^f+2) :
    False := by
  obtain ⟨mq,sep,K,defK,k7,km,close⟩ := restrictions m q r e f hq hr nine five ord apart
    ms qs rs he hf hit
  have rough : r ≤ 2*q*(q-1) := bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have strong : (r:ℤ) ≤ 2*(q:ℤ)*(q-1) := by
    have t : (r:ℤ) ≤ ((2*q*(q-1):ℕ):ℤ) := by exact_mod_cast rough
    rw [Nat.cast_mul,Nat.cast_sub (by omega)] at t
    push_cast at t
    exact t
  have wide : (r:ℤ) ≤ 2*(q:ℤ)^2 := by
    linarith only [strong,show (5:ℤ) ≤ q by omega]
  obtain ⟨cl,cu,q3,q5⟩ := exactLow q e hq (by omega) five he
  obtain ⟨dl,du,r3,r5⟩ := exactLow r f hr (by omega) (by omega) hf
  by_cases fh : 9 ≤ f
  · have el : e ≤ 5 := by omega
    have hi : (cubes (q^e):ℤ) ≤ (q:ℤ)^5 := by
      exact cu.trans (by exact_mod_cast Nat.pow_le_pow_right hq.pos el)
    obtain ⟨F,er,fl,fu⟩ := tail r f hr (by omega) (by omega) fh
    exact rLarge m q r _ _ ((q:ℤ)^e) ((r:ℤ)^f) F (by omega) (by omega) (by omega)
      (by omega) wide (by exact_mod_cast Nat.pow_pos (n:=f) hr.pos) cl hi er fl fu hit
  have pr : ((r:ℤ)^f=(r:ℤ)^3 ∧ (cubes (r^f):ℤ)=(r:ℤ)^3-r^2+1) ∨
      ((r:ℤ)^f=(r:ℤ)^5 ∧ (cubes (r^f):ℤ)=(r:ℤ)^5-r^4+r^2-r+1) := by
    rcases (show f=3 ∨ f=5 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,r3⟩
    · exact Or.inr ⟨rfl,r5⟩
  by_cases eh : 9 ≤ e
  · obtain ⟨E,er,fl,fu⟩ := tail q e hq (by omega) five eh
    exact qLarge m q r _ _ ((q:ℤ)^e) ((r:ℤ)^f) E (by omega) sep (by omega) (by omega)
      (by omega) (by omega) (by omega) strong (by positivity) dl du pr er fl fu hit
  have pq : ((q:ℤ)^e=(q:ℤ)^3 ∧ (cubes (q^e):ℤ)=(q:ℤ)^3-q^2+1) ∨
      ((q:ℤ)^e=(q:ℤ)^5 ∧ (cubes (q^e):ℤ)=(q:ℤ)^5-q^4+q^2-q+1) := by
    rcases (show e=3 ∨ e=5 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,q3⟩
    · exact Or.inr ⟨rfl,q5⟩
  exact oddCases m q r _ _ _ _ K (by omega) sep (by omega) (by omega) (by omega)
    (by omega) (by omega) wide mq pq pr defK k7 km close hit

end OMA.CubeOdd

theorem OMA.solution : OMA.R_oeis_a123365_R1_H2_R1_H1_R1.H2 := by
  intro p q r e f hp hq hr ps qs rs five ord apart bound he _ hf _ small em fm ep fp hit
  have seven := OMA.R_oeis_a123365_R1.prime_ge_seven p hp ps
  apply OMA.CubeOdd.allOdd (p+2) q r e f hq hr (by omega) five ord (by omega)
    (by have := hp.eq_two_or_odd; omega) (by have := hq.eq_two_or_odd; omega)
    (by have := hr.eq_two_or_odd; omega) (by omega) (by omega) bound (by omega)
    (by omega) small
  push_cast
  rw [add_sub_cancel_right]
  exact_mod_cast hit
