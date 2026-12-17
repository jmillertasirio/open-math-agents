import OMAReductions.R_oeis_a373617_R1_H2_R1

-- Reduction oeis-a373617.R1.H2.R1.H2.R3 of step oeis-a373617.R1.H2.R1.H2
-- Credit: @jmillertasirio

/-!
# Bounding all exceptions for practical plus 14-gonal numbers

Write U(k) = k(6k-5). The index starts at zero. We prove an explicit
upper bound for every possible exception, then reduce the sharper
maximum in A373617 to two finite problems.

* For the least K with U(K) ≥ n, use a simultaneous root K+X at powers
  of two and three. Each failed representation restricts X modulo many
  periods. The practical number lemmas and the permutation of the smooth
  residues come from the parent reduction by @jh005479-sudo.
* The lemma `central_grid` uses a kernel-checked interval calculation with
  94 periods. Consecutive residues agree in its middle. Rescaling yields
  a fixed remainder d for a range of powers of three. Rescaling also by
  c shows that every root modulo a small c coprime to six agrees with K+d.
* If U(K) is strictly above n, the positive difference U(K+d)-n is
  divisible by a product comparable to K². Hence d cannot be too small.
  Equality n = U(K) is treated separately.
* Two exchanges of powers of two and three force a period close enough
  above d to contradict failure for all sufficiently large inputs.
  Integer intervals with 448 fractional bits certify the exchanges
  without expanding the powers. All finite checks run in the kernel.

The eventual assertion is the s = 14 case of Conjecture 13 in Somu and
Tran, J. Integer Sequences 27 (2024). The two hypotheses below concern
the exact maximum, which does not follow merely from finiteness.
-/
namespace TetradecagonalTail
open OMA.S_oeis_a373617 PracticalTetradecagonal

theorem identity (x : ℕ) : polygonal x + 5*x = 6*x*x := by
  rw [index_formula]
  by_cases hx : x=0
  · subst x
    decide
  have h : 6*x-5+5=6*x := by omega
  nlinarith only [congrArg (fun y : ℕ => x*y) h]

theorem boundary_exists (n : ℕ) (hn : 0 < n) : ∃ K, (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n) := by
  have hr : ∃ k, n ≤ polygonal k := by
    have h := identity n
    have hnn : n ≤ n*n := Nat.le_mul_of_pos_right n hn
    exact ⟨n, by nlinarith only [h, hnn]⟩
  refine ⟨Nat.find hr, ?_, Nat.find_spec hr, fun k hk => Nat.lt_of_not_ge (Nat.find_min hr hk)⟩
  have h := Nat.find_spec hr
  by_contra! he
  rw [show Nat.find hr = 0 by omega] at h
  change n ≤ 0 at h
  omega

theorem monotone : Monotone polygonal := by
  intro a b h
  rw [index_formula,index_formula]
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 6 h) 5)

theorem poly_mod {x y m : ℕ} (h : x ≡ y [MOD m]) : polygonal x ≡ polygonal y [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_index,cast_index,(ZMod.natCast_eq_natCast_iff ..).mpr h]

/- Simultaneously supply all smooth congruences, using a nonnegative offset from K. -/
theorem supply (n K : ℕ) : ∃ X, (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(2^a*3^b)]) := by
  let M := 2^(4*K+1)*3^(4*K)
  obtain ⟨u,_,hu⟩ := index_surjective (4*K+1) (4*K) n
  have hk : K ≤ u+K*M :=
    (Nat.le_mul_of_pos_right K (show 0 < M by dsimp [M]; positivity)).trans (Nat.le_add_left _ _)
  let X := u+K*M-K
  have hx : K+X ≡ u [MOD M] := by
    unfold X
    rw [Nat.add_sub_of_le hk]
    exact Nat.add_mul_mod_self_right _ _ _
  refine ⟨X,?_⟩
  intro a b limit
  have ha := (Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)).trans limit
  have hb := (Nat.le_mul_of_pos_left (3^b) (show 0 < 2^a by positivity)).trans limit
  have va : a ≤ 4*K := (Nat.lt_two_pow_self (n:=a)).le.trans ha
  have vb : b ≤ 4*K := (Nat.lt_pow_self (n:=b) (by decide : 1 < 3)).le.trans hb
  rw [← Nat.mul_assoc, ← pow_succ']
  exact ((poly_mod hx).trans hu).of_dvd
    (Nat.mul_dvd_mul (pow_dvd_pow 2 (Nat.succ_le_succ va)) (pow_dvd_pow 3 vb))

theorem sigma_large (a b : ℕ) (ha : 6 ≤ a) (hb : 4 ≤ b) :
    147 * (2^a * 3^b) ≤ 50 * ∑ d ∈ (2^a * 3^b : ℕ).divisors, d := by
  have hd : 5184 ∣ 2^a * 3^b := Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
  have hp : 0 < 2^a * 3^b := by positivity
  obtain ⟨t,ht⟩ := hd
  rw [Nat.mul_comm 5184] at ht
  rw [ht] at hp ⊢
  have hw : (∑ d ∈ (5184:ℕ).divisors, d) = 15367 := by
    rw [show 5184 = 2^6*3^4 by decide,
      Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow 6 4 (show Nat.Coprime 2 3 by decide)),
      Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three]
    decide
  have hh := sigma_mul_lower t 5184 (by omega) (by decide)
  rw [hw] at hh
  omega

/- The additional factor c can be absorbed before adjoining the final cofactor. -/
theorem scaled_smooth {a b c : ℕ} (hc : 0 < c) (ha : 6 ≤ a) (hb : 4 ≤ b)
    (hs : c ≤ 2^a*3^b) :
    IsPractical (2*(c*(2^a*3^b))) ∧
    147*(2*(c*(2^a*3^b))) ≤ 50*∑ d ∈ (2*(c*(2^a*3^b))).divisors,d := by
  let m := 2^a*3^b
  have hp : IsPractical m := practical_smooth _ _ (by omega)
  have hσ : 147*m ≤ 50*∑ d ∈ m.divisors,d := sigma_large a b ha hb
  have hsc : c ≤ m := hs
  rw [← Nat.mul_assoc]
  constructor
  · rw [Nat.mul_comm (2*c)]
    have ht : 2*c ≤ (∑ d ∈ m.divisors,d)+1 := by omega
    exact practical_mul hp (by omega) ht
  · have ht := sigma_mul_lower (2*c) m (by omega) hp.1
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left (2*c) hσ).trans
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ ht)

theorem practical_congruent {n K X c m k : ℕ} (hc : 0 < c)
    (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b)
    (hu : m ≤ 4*K) (hr : k ≡ K+X [MOD 2*m]) (hk : polygonal k < n)
    (hsize : 50*(n-polygonal k) ≤ 588*m^2) :
    IsRepresentable n := by
  obtain ⟨a,b,ha,hb,he,hsc⟩ := hm
  have h := scaled_smooth hc ha hb hsc
  rw [← he] at h
  obtain ⟨hp',hs⟩ := h
  have hmod : polygonal (K+X) ≡ n [MOD 2*m] := by rw [he] at hu ⊢; exact hx a b hu
  obtain ⟨u,heq⟩ := (Nat.modEq_iff_dvd' hk.le).mp ((poly_mod hr).trans hmod)
  have ht := Nat.mul_le_mul_left (2*m) hs
  have hprod : 50 * (2*m*u) ≤ 50 * (2*m * ∑ d ∈ (2*m).divisors, d) := by
    rw [← heq]
    nlinarith only [hsize,ht]
  have hv := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hprod (by decide)) hp'.1
  have hu' : 0 < u := by
    by_contra! h
    rw [show u=0 by omega, mul_zero] at heq
    omega
  exact ⟨2*m*u,k,practical_mul hp' hu' (by omega), by omega⟩

theorem small_from_boundary {n K k : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hk : k < K) :
    n-polygonal k ≤ 12*K*(K-k) := by
  have hh := identity K
  have ht := identity k
  have hkn := hb.2.2 k hk
  have hn := hb.2.1
  rw [Nat.mul_sub_left_distrib]
  have h₁ : 12*K*k ≤ 12*K*K := Nat.mul_le_mul_left _ hk.le
  have h₂ : 12*K*k ≤ 6*K*K + 6*k*k := by nlinarith only [sq_nonneg ((K:ℤ)-k)]
  have h₃ : 6*K*K + 6*K*K = 12*K*K := by ring
  omega

/-- The main period is so large that its least index must reach K. -/
theorem cap_main {n K X c m : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hc : 0 < c)
    (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
    (bad : ¬IsRepresentable n)
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b)
    (hu : m ≤ 4*K) (hl : 5*K ≤ 7*m) :
    K + X%(2*m) < 2*m := by
  have hmpos : 0 < m := by have := hb.1; omega
  have hr := Nat.mod_lt X (show 0 < 2*m by omega)
  by_contra! hle
  let k := K + X%(2*m) - 2*m
  have hk : k < K := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    have hd : k ≡ K + X%(2*m) [MOD 2*m] := (Nat.mod_eq_sub_mod hle).symm
    exact hd.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply practical_congruent hc hx hm hu hcong (hb.2.2 k hk)
  have ht := identity K
  have hf := Nat.pow_le_pow_left hl 2
  have hn := hb.2.1
  nlinarith only [ht,hf,hn,Nat.sub_le n (polygonal k),Nat.zero_le K]

/-- For a smaller period use the distance to its next multiple. -/
theorem cap_tail {n K X c m D : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hc : 0 < c)
    (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
    (bad : ¬IsRepresentable n)
    (hm : ∃ a b, 6 ≤ a ∧ 4 ≤ b ∧ m = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b)
    (hu : m ≤ 4*K) (hd : D ≤ K) (hsize : 50*K*D ≤ 49*m^2) :
    X%(2*m) + D < 2*m := by
  have hp : 0 < m := by obtain ⟨a,b,_,_,rfl,_⟩ := hm; positivity
  have hr := Nat.mod_lt X (show 0 < 2*m by omega)
  by_contra! hl
  have hle : 2*m ≤ K + X%(2*m) := by omega
  let k := K + X%(2*m) - 2*m
  have hk : k < K := by dsimp [k]; omega
  have hkd : K-k ≤ D := by dsimp [k]; omega
  have hcong : k ≡ K+X [MOD 2*m] := by
    have ht : k ≡ K + X%(2*m) [MOD 2*m] := (Nat.mod_eq_sub_mod hle).symm
    exact ht.trans ((Nat.mod_modEq X _).add_left K)
  apply bad
  apply practical_congruent hc hx hm hu hcong (hb.2.2 k hk)
  have ht := (small_from_boundary hb hk).trans (Nat.mul_le_mul_left (12*K) hkd)
  nlinarith only [ht,hsize]

/- For K divisible by five take the last t = 5·2^a at most K and use the index K-t. -/
theorem multiple_of_five {K : ℕ} (hk : 320 ≤ K) (hm : K%5=0) :
    IsRepresentable (polygonal K) := by
  let a := Nat.log 2 (K/5)
  have ha : 6 ≤ a := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  let t := 5*2^a
  have hlo : t ≤ K := by
    unfold t
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp (Nat.pow_log_le_self _ (by omega))
  have hhi : K < 2*t := by
    have h : K/5 < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ'] at h
    unfold t
    omega
  have hs : IsPractical (2^a) := practical_two_pow a
  have hlarge : 25 ≤ 2^a := (by decide : 25 ≤ (2:ℕ)^6).trans
    (Nat.pow_le_pow_right (by decide) ha)
  have hp : IsPractical (5*t) := by
    have hsum : 2^a ≤ ∑ d ∈ (2^a : ℕ).divisors,d :=
      Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self _ hs.1.ne')
    rw [show 5*t = 2^a*25 by unfold t; ring]
    exact practical_mul hs (by decide) (by omega)
  let u := (12*K-6*t-5)/5
  have h₅ : t%5=0 := by unfold t; omega
  have he : 5*u+6*t+5 = 12*K := by unfold u; omega
  have htp : 0 < t := by unfold t; positivity
  have hu : 0 < u := by omega
  have hsum : 5*t ≤ ∑ d ∈ (5*t).divisors,d :=
    Finset.single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ hp.1.ne')
  refine ⟨5*t*u,K-t,practical_mul hp hu (by omega),?_⟩
  have hl := Nat.sub_add_cancel hlo
  have h := identity (K-t)
  have h' := identity K
  nlinarith only [h,h',congrArg (fun z : ℕ => t*z) he,
    congrArg (fun z : ℕ => z*z) hl,hl,congrArg (fun z : ℕ => t*z) hl]

theorem equal_case {K : ℕ} (h : 13100000000 ≤ polygonal K) :
    IsRepresentable (polygonal K) := by
  have hk : 320 ≤ K := by
    by_contra! h'
    have hu := monotone (show K ≤ 320 by omega)
    have : polygonal 320 < 13100000000 := by decide
    omega
  by_cases h₀ : K%5=0
  · exact multiple_of_five hk h₀
  have hc : polygonal K%5 = K%5 * (K%5)%5 := by
    rw [index_formula,Nat.mul_mod,show (6*K-5)%5=K%5 by omega]
  have h₅ : polygonal K%5=1 ∨ polygonal K%5=4 := by
    rw [hc]
    have h₁ : K%5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases K%5 <;> first | decide | omega
  rcases h₅ with h₅ | h₅
  · exact cover_1 _ (by omega) h₅
  · exact cover_4 _ (by omega) h₅

/- The middle thirteen residues are small and each successive pair agrees. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem central_grid :
  let unitSize : ℕ := 109 * 2^146
  let exponent (i : ℕ) := ((unitSize-1) / 3^i).log2 + 1
  let period (i : ℕ) := 2^(exponent i)*3^i
  let width (t : ℕ) := 7*t^2 / (20*unitSize)
  let limit (p j : ℕ) :=
    let t := p / 2^j
    t - (if j = 0 then 13*unitSize/20 else width t)
  let Screened (X : ℕ) := ∀ i ≤ 93, ∀ j ≤ 5, X % (period i / 2^j) ≤ limit (period i) j
  (∀ i : ℕ, i ≤ 93 → 6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize) ∧
  (∀ i j : ℕ, i ≤ 93 → j ≤ 5 → period i / 2^j = 2^(exponent i-j)*3^i) ∧
  ∀ X, Screened X → ∀ i, 50 ≤ i → i < 62 →
    X%period i = X%period (i+1) ∧ 20*(X%period i) < unitSize := by
  dsimp only
  let tracked (w bits x : ℕ) : Prop := bits.testBit (x / w) = true

  /- Round a closed interval out to the blocks meeting it. -/
  let strip (w l h : ℕ) : ℕ :=
    ((1 <<< (h / w + 1 - l / w)) - 1) <<< (l / w)

  have strip_tracks (w l h x : ℕ) (hl : l ≤ x) (hh : x ≤ h) :
      tracked w (strip w l h) x := by
    have h₁ : l / w ≤ x / w := Nat.div_le_div_right hl
    have h₂ : x / w ≤ h / w := Nat.div_le_div_right hh
    unfold tracked strip
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

  /- Upper bounds on a residue in each of the first count periods. -/
  let stripes (w p h : ℕ) : ℕ → ℕ :=
    Nat.rec 0 (fun n u => u ||| strip w (n*p) (n*p+h))
  have stripes_succ (w p h n : ℕ) :
      stripes w p h (n+1) = stripes w p h n ||| strip w (n*p) (n*p+h) := by rfl

  have stripes_track (w p h n x : ℕ) (hx : x < n*p) (hr : x%p ≤ h) :
      tracked w (stripes w p h n) x := by
    induction n with
    | zero => simp at hx
    | succ n ih =>
      rw [Nat.succ_mul] at hx
      unfold tracked
      rw [stripes_succ, Nat.testBit_or, Bool.or_eq_true]
      by_cases hb : x < n*p
      · exact Or.inl (ih hb)
      have hp : 0 < p := by omega
      have hd : x / p = n := le_antisymm (Nat.lt_succ_iff.mp
        ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [Nat.succ_mul] using hx)))
        ((Nat.le_div_iff_mul_le hp).mpr (by omega))
      have he := Nat.div_add_mod x p
      rw [hd, Nat.mul_comm p n] at he
      exact Or.inr (strip_tracks _ _ _ _ (by omega) (by omega))

  /- Allow either sign of a displacement and both possible roundings. -/
  let translate (w bits d : ℕ) : ℕ :=
    let q := d / w
    (bits <<< q) ||| (bits <<< (q+1)) ||| (bits >>> q) ||| (bits >>> (q+1))

  have translate_tracks (w bits d x y : ℕ) (hw : 0 < w)
      (hx : tracked w bits x) (hy : x + d = y ∨ y + d = x) :
      tracked w (translate w bits d) y := by
    unfold tracked at hx ⊢
    simp only [translate, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hy with he | he
    · have hd := Nat.add_div (a:=x) (b:=d) hw
      rw [he] at hd
      split at hd
      · rw [hd, Nat.add_assoc]
        exact Or.inl (Or.inl (Or.inr ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩))
      · simp only [Nat.add_zero] at hd
        rw [hd]
        exact Or.inl (Or.inl (Or.inl ⟨Nat.le_add_left _ _, by rwa [Nat.add_sub_cancel]⟩))
    · have hd := Nat.add_div (a:=y) (b:=d) hw
      rw [he] at hd
      split at hd
      · exact Or.inr (by rwa [show d/w+1+y/w = x/w by omega])
      · exact Or.inl (Or.inr (by rwa [show d/w+y/w = x/w by omega]))

  let move (w bits g : ℕ) : ℕ → ℕ :=
    Nat.rec bits (fun n u => u ||| translate w bits ((n+1)*g))
  have move_succ (w bits g n : ℕ) :
      move w bits g (n+1) = move w bits g n ||| translate w bits ((n+1)*g) := by rfl

  have move_tracks (w bits g n x y : ℕ) (hw : 0 < w)
      (hx : tracked w bits x) (hd : ∃ i ≤ n, x + i*g = y ∨ y + i*g = x) :
      tracked w (move w bits g n) y := by
    obtain ⟨i,hi,he⟩ := hd
    induction n with
    | zero =>
      have hi0 : i = 0 := by omega
      simp only [hi0,Nat.zero_mul,Nat.add_zero] at he
      rw [show y=x by omega]
      exact hx
    | succ n ih =>
      unfold tracked
      rw [move_succ, Nat.testBit_or, Bool.or_eq_true]
      rcases Nat.eq_or_lt_of_le hi with h | h
      · exact Or.inr (translate_tracks _ _ _ _ _ hw hx (h ▸ he))
      · exact Or.inl (ih (by omega))

  have move_three (w bits g x y : ℕ) (hw : 0 < w)
      (hx : tracked w bits x) (hxg : x < 4*g) (hyg : y < 4*g) (he : x ≡ y [MOD g]) :
      tracked w (move w bits g 3) y := by
    have hg : 0 < g := by omega
    have small (u v : ℕ) (hu : u ≤ v) (hv : v < 4*g) (h : u ≡ v [MOD g]) :
        ∃ i ≤ 3, u+i*g = v := by
      obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hu).mp h
      rw [Nat.mul_comm] at hi
      have h4 : i*g < 4*g := by omega
      have : i < 4 := Nat.lt_of_mul_lt_mul_right h4
      exact ⟨i, by omega, by omega⟩
    apply move_tracks w bits g 3 x y hw hx
    rcases le_total x y with h | h
    · obtain ⟨i,hi,heq⟩ := small x y h hyg he
      exact ⟨i,hi,Or.inl heq⟩
    · obtain ⟨i,hi,heq⟩ := small y x h hxg he.symm
      exact ⟨i,hi,Or.inr heq⟩

  have tracked_and {w a b x : ℕ} (ha : tracked w a x) (hb : tracked w b x) :
      tracked w (a &&& b) x := by
    unfold tracked
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨ha,hb⟩

  have tracked_small {w bits x b : ℕ} (hw : 0 < w) (hx : tracked w bits x)
      (h : bits < 1 <<< b) : x < b*w := by
    rw [Nat.shiftLeft_eq,Nat.one_mul] at h
    apply (Nat.div_lt_iff_lt_mul hw).mp
    by_contra! hle
    have h₀ := Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hle))
    unfold tracked at hx
    simp [hx] at h₀

  let unitSize : ℕ := 109 * 2^146

  let blockSize : ℕ := 109 * 2^133

  let exponent (i : ℕ) : ℕ := ((unitSize-1) / 3^i).log2 + 1

  let period (i : ℕ) : ℕ := 2^(exponent i) * 3^i

  let width (t : ℕ) : ℕ := 7*t^2 / (20*unitSize)

  let limit (p j : ℕ) : ℕ :=
    let t := p / 2^j
    t - (if j = 0 then 13*unitSize/20 else width t)

  let band (p j : ℕ) : ℕ := stripes blockSize (p / 2^j) (limit p j) (2^j)

  let filterMask (p : ℕ) : ℕ → ℕ :=
    Nat.rec (band p 0) (fun j u => u &&& band p (j+1))
  have filter_succ (p j : ℕ) :
      filterMask p (j+1) = filterMask p j &&& band p (j+1) := by rfl

  let mask (i : ℕ) : ℕ := filterMask (period i) 5

  let leftBits : ℕ → ℕ :=
    Nat.rec (mask 0) (fun i u => mask (i+1) &&& move blockSize u (period (i+1)/3) 3)
  let rightBits : ℕ → ℕ :=
    Nat.rec (mask 93) (fun i u => mask (92-i) &&& move blockSize u (period (93-i)/3) 3)
  have left_succ (i : ℕ) : leftBits (i+1) =
      mask (i+1) &&& move blockSize (leftBits i) (period (i+1)/3) 3 := by rfl
  have right_succ (i : ℕ) : rightBits (i+1) =
      mask (92-i) &&& move blockSize (rightBits i) (period (93-i)/3) 3 := by rfl

  let Screened (X : ℕ) : Prop :=
    ∀ i ≤ 93, ∀ j ≤ 5, X % (period i / 2^j) ≤ limit (period i) j

  have block_pos : 0 < blockSize := by unfold blockSize; decide

  /- All discrete facts about the successive periods used in the propagation. -/
  have period_check : ∀ v : Fin 94,
      let i := v.val
      let p := period i
      let g := period (i+1)/3
      6 ≤ exponent i ∧ unitSize ≤ p ∧ p < 2*unitSize ∧
      g ∣ p ∧ g ∣ period (i+1) ∧ p ≤ 4*g ∧ period (i+1) ≤ 4*g := by
    dsimp only [period,exponent,unitSize]
    decide +kernel

  /- The simultaneous masks fit into the first 400 blocks in the middle thirteen positions. -/
  have filter_check : ∀ v : Fin 13,
      let i := v.val+50
      Nat.blt (leftBits i &&& rightBits (93-i)) (1 <<< 400) = true := by
    unfold leftBits rightBits mask move filterMask band translate stripes strip limit width
    unfold period exponent blockSize unitSize
    decide +kernel

  have period_spec {i : ℕ} (hi : i ≤ 93) :
      6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize ∧
      period (i+1)/3 ∣ period i ∧ period (i+1)/3 ∣ period (i+1) ∧
      period i ≤ 4*(period (i+1)/3) ∧ period (i+1) ≤ 4*(period (i+1)/3) :=
    period_check ⟨i,by omega⟩

  have period_positive (i : ℕ) : 0 < period i := by unfold period; positivity

  have halve_eq (i j : ℕ) (hi : i ≤ 93) (hj : j ≤ 5) :
      period i / 2^j = 2^(exponent i - j) * 3^i := by
    have he := (period_spec hi).1
    have hp : period i = 2^j * (2^(exponent i-j) * 3^i) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ exponent i)]
    rw [hp, Nat.mul_div_cancel_left _ (by positivity)]

  have band_sound {X : ℕ} (h : Screened X) (i j : ℕ) (hi : i ≤ 93) (hj : j ≤ 5) :
      tracked blockSize (band (period i) j) (X % period i) := by
    have he := (period_spec hi).1
    have hd : 2^j * (period i / 2^j) = period i := by
      rw [halve_eq i j hi hj, ← Nat.mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega : j ≤ exponent i)]
    apply stripes_track blockSize (period i/2^j) (limit (period i) j) (2^j) (X%period i)
    · rw [hd]
      exact Nat.mod_lt _ (period_positive i)
    · have hv : period i / 2^j ∣ period i := dvd_of_mul_left_eq _ hd
      rw [Nat.mod_mod_of_dvd _ hv]
      exact h i hi j hj

  have mask_sound {X : ℕ} (h : Screened X) (i : ℕ) (hi : i ≤ 93) :
      tracked blockSize (mask i) (X % period i) := by
    suffices ∀ j ≤ 5, tracked blockSize (filterMask (period i) j) (X % period i) from
      this 5 le_rfl
    intro j hj
    induction j with
    | zero => exact band_sound h i 0 hi hj
    | succ j ih =>
      rw [filter_succ]
      exact tracked_and (ih (by omega)) (band_sound h i (j+1) hi hj)

  have near (X i : ℕ) (hi : i ≤ 93) :
      let g := period (i+1)/3
      X % period i < 4*g ∧ X % period (i+1) < 4*g ∧
      (X % period i) ≡ (X % period (i+1)) [MOD g] := by
    obtain ⟨_,_,_,hd,he,hp,hq⟩ := period_spec hi
    refine ⟨(Nat.mod_lt _ (period_positive i)).trans_le hp,
      (Nat.mod_lt _ (period_positive (i+1))).trans_le hq, ?_⟩
    exact ((Nat.mod_modEq _ _).of_dvd hd).trans ((Nat.mod_modEq _ _).of_dvd he).symm

  have left_sound {X : ℕ} (h : Screened X) (i : ℕ) (hi : i ≤ 93) :
      tracked blockSize (leftBits i) (X % period i) := by
    induction i with
    | zero => exact mask_sound h 0 hi
    | succ i ih =>
      rw [left_succ]
      obtain ⟨hp,hq,he⟩ := near X i (by omega)
      exact tracked_and (mask_sound h (i+1) hi)
        (move_three blockSize (leftBits i) (period (i+1)/3) (X%period i) (X%period (i+1))
          block_pos (ih (by omega)) hp hq he)

  have right_sound {X : ℕ} (h : Screened X) (j : ℕ) (hj : j ≤ 93) :
      tracked blockSize (rightBits j) (X % period (93-j)) := by
    induction j with
    | zero => exact mask_sound h 93 le_rfl
    | succ j ih =>
      have h₁ : 93 - (j+1) = 92-j := by omega
      have h₂ : 92-j+1 = 93-j := by omega
      rw [right_succ,h₁]
      have ha := near X (92-j) (by omega)
      rw [h₂] at ha
      obtain ⟨hp,hq,he⟩ := ha
      exact tracked_and (mask_sound h (92-j) (by omega))
        (move_three blockSize (rightBits j) (period (93-j)/3) (X%period (93-j)) (X%period (92-j))
          block_pos (ih (by omega)) hq hp he.symm)

  /- The middle residues lie in the first twentieth of the common scale. -/
  have middle (L R : ℕ → ℕ)
      (hc : ∀ v : Fin 13, let i := v.val+50
        Nat.blt (L i &&& R (93-i)) (1 <<< 400) = true)
      (X i : ℕ) (hl : 50 ≤ i) (hu : i ≤ 62)
      (h₀ : tracked blockSize (L i) (X % period i))
      (h₁ : tracked blockSize (R (93-i)) (X % period (93-(93-i)))) :
      20 * (X % period i) < unitSize := by
    have hf := hc ⟨i-50,by omega⟩
    change Nat.blt (L (i-50+50) &&& R (93-(i-50+50))) (1 <<< 400) = true at hf
    rw [Nat.sub_add_cancel hl, Nat.blt_eq] at hf
    rw [show 93-(93-i) = i by omega] at h₁
    have hb := tracked_small (b:=400) block_pos (tracked_and h₀ h₁) hf
    have : 20 * (400 * blockSize) ≤ unitSize := by unfold blockSize unitSize; decide
    omega
  have concentrated {X : ℕ} (h : Screened X) (i : ℕ) (hl : 50 ≤ i) (hu : i ≤ 62) :
      20 * (X % period i) < unitSize :=
    middle leftBits rightBits filter_check X i hl hu
      (left_sound h i (by omega)) (right_sound h (93-i) (by omega))

  /- Any two successive residues in the middle must agree as natural numbers. -/
  have rigid_step {X : ℕ} (h : Screened X) (i : ℕ) (hl : 50 ≤ i) (hu : i < 62) :
      X % period i = X % period (i+1) := by
    have hs := (period_spec (i:=i+1) (by omega)).2.1
    have ha := concentrated h i hl hu.le
    have hb := concentrated h (i+1) (by omega) hu
    have he := (near X i (by omega)).2.2
    have : 20 ≤ unitSize := by unfold unitSize; decide
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (by omega : X % period i < period (i+1)/3),
         Nat.mod_eq_of_lt (by omega : X % period (i+1) < period (i+1)/3)] at he
  refine ⟨?_,halve_eq,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := period_spec hi
    exact ⟨h₁,h₂,h₃⟩
  · intro X h i hl hu
    exact ⟨rigid_step h i hl hu,concentrated h i hl hu.le⟩

/- Twelve ratios, with one repeated at double the scale, cover a dyadic interval. -/
theorem twelve (K D : ℕ) (hl : 65536*D ≤ K) (hu : K < 131072*D) :
    ∃ a b : ℕ, b ≤ 11 ∧ 13*(2^a*3^b)*D ≤ 20*K ∧ 10*K ≤ 7*(2^a*3^b)*D := by
  by_cases h0 : 10*K ≤ 688128*D
  · refine ⟨15,1,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h1 : 10*K ≤ 734832*D
  · refine ⟨4,8,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h2 : 10*K ≤ 774144*D
  · refine ⟨12,3,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h3 : 10*K ≤ 826686*D
  · refine ⟨1,10,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h4 : 10*K ≤ 870912*D
  · refine ⟨9,5,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h5 : 10*K ≤ 917504*D
  · refine ⟨17,0,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h6 : 10*K ≤ 979776*D
  · refine ⟨6,7,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h7 : 10*K ≤ 1032192*D
  · refine ⟨14,2,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h8 : 10*K ≤ 1102248*D
  · refine ⟨3,9,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h9 : 10*K ≤ 1161216*D
  · refine ⟨11,4,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h10 : 10*K ≤ 1240029*D
  · refine ⟨0,11,by decide,?_,?_⟩ <;> norm_num <;> omega
  by_cases h11 : 10*K ≤ 1306368*D
  · refine ⟨8,6,by decide,?_,?_⟩ <;> norm_num <;> omega
  refine ⟨16,1,by decide,?_,?_⟩ <;> norm_num <;> omega

set_option maxRecDepth 8192 in
theorem scale_for {K b l : ℕ} (u : ℕ) (h₀ : 0 < u) (hlim : u*2^22 ≤ l*3^61) (hb : 65 ≤ b) (hs : l * 3^b ≤ K) :
    ∃ a i : ℕ, 50 ≤ i ∧ i < 62 ∧ 6 ≤ a ∧ 4 ≤ b-i ∧ 13*u*(2^a*3^(b-i)) ≤ 20*K ∧
    10*K ≤ 7*u*(2^a*3^(b-i)) := by
  let F := u * 2^22 * 3^(b-61)
  have hf : 0 < F := by dsimp [F]; positivity
  have hle : F ≤ K := by
    have h := Nat.mul_le_mul_right (3^(b-61)) hlim
    rw [Nat.mul_assoc l, ← pow_add, Nat.add_sub_of_le (by omega : 61 ≤ b)] at h
    exact h.trans hs
  let j := Nat.log 2 (K/F)
  have hpos : 0 < K/F := Nat.div_pos hle hf
  have hj : 2^j*F ≤ K := (Nat.le_div_iff_mul_le hf).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hu : K < 2^(j+1)*F := (Nat.div_lt_iff_lt_mul hf).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  let D := 2^j * u * 2^6 * 3^(b-61)
  have hd : 65536 * D = 2^j*F := by dsimp [D,F]; ring
  have ht : 131072 * D = 2^(j+1)*F := by dsimp [D,F]; ring
  obtain ⟨z,v,hv,hl,hu'⟩ := twelve K D (hd.trans_le hj) (hu.trans_eq ht.symm)
  let a := j+6+z
  let i := 61-v
  have hi : 50 ≤ i ∧ i < 62 := by dsimp [i]; omega
  have hm : 2^z*3^v*D = u*(2^a*3^(b-i)) := by
    rw [show b-i = b-61+v by dsimp [i]; omega, pow_add 3 (b-61) v]
    dsimp [D,a]
    rw [pow_add, pow_add 2 j 6]
    ring
  have ha : 6 ≤ a := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hbi : 4 ≤ b-i := by clear * - hb hi; omega
  refine ⟨a,i,hi.1,hi.2,ha,hbi,?_,?_⟩
  · simpa only [Nat.mul_assoc 13,hm] using hl
  · simpa only [Nat.mul_assoc 7,hm] using hu'

theorem factor_size {K c f u : ℕ} (hc : 0 < c) (hu : u ≤ 2^153)
    (hK : 2^153*c*c ≤ K) (h : 10*K ≤ 7*u*(c*f)) : c ≤ f := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^153*c by positivity)
  calc
    _ ≤ K := hK
    _ ≤ 7*u*(c*f) / 7 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    _ = u*(c*f) := by rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 7)]
    _ ≤ _ := by rw [Nat.mul_assoc (2^153)]; exact Nat.mul_le_mul_right _ hu

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem paired_with_grid :
  let unitSize : ℕ := 109 * 2^146
  let exponent (i : ℕ) := ((unitSize-1) / 3^i).log2 + 1
  let period (i : ℕ) := 2^(exponent i)*3^i
  let width (t : ℕ) := 7*t^2 / (20*unitSize)
  let limit (p j : ℕ) :=
    let t := p / 2^j
    t - (if j = 0 then 13*unitSize/20 else width t)
  let Screened (X : ℕ) := ∀ i ≤ 93, ∀ j ≤ 5, X % (period i / 2^j) ≤ limit (period i) j
  ((∀ i : ℕ, i ≤ 93 → 6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize) ∧
  (∀ i j : ℕ, i ≤ 93 → j ≤ 5 → period i / 2^j = 2^(exponent i-j)*3^i) ∧
  ∀ X, Screened X → ∀ i, 50 ≤ i → i < 62 →
    X%period i = X%period (i+1) ∧ 20*(X%period i) < unitSize) →
  ∀ {c : ℕ}, 0 < c →
  let Scale (K w : ℕ) : Prop :=
    (∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ w = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b) ∧
      13*unitSize*w ≤ 20*K ∧ 10*K ≤ 7*unitSize*w

  ∀ {n K X w : ℕ}, (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n) →
    (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))])
      → ¬IsRepresentable n → Scale K w → ∀ i : ℕ, 50 ≤ i → i < 62 →
      X % (w*period i) = X % (w*period (i+1)) ∧ 2*(X % (w*period i)) < K := by
  intro unitSize exponent period width limit Screened hgrid c hc Scale
  obtain ⟨hspec,halve_eq,hcore⟩ := hgrid
  have period_spec {i : ℕ} (hi : i ≤ 93) :
      6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize := hspec i hi

  have scale_pos {K w : ℕ} (s : Scale K w) : 0 < w := by
    obtain ⟨a,b,_,_,rfl,_⟩ := s.1
    positivity

  have index_modulus {K w i j : ℕ} (s : Scale K w) (hi : i ≤ 93) (hj : j ≤ 5) :
      ∃ m, w * (period i / 2^j) = 2*m ∧ m ≤ 4*K ∧
        ∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ m = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b := by
    obtain ⟨⟨a,b,ha,hb,he,hc'⟩,hs,_⟩ := s
    obtain ⟨hx,_,hu⟩ := period_spec hi
    let m := c*(2^(a+(exponent i-j-1)) * 3^(b+i))
    have h : w * (period i / 2^j) = 2*m := by
      rw [he,halve_eq i j hi hj,
          show exponent i-j = exponent i-j-1+1 by omega, pow_succ']
      dsimp [m]
      rw [pow_add, pow_add]
      ring
    refine ⟨m,h,?_,_,_,by exact ha.trans (Nat.le_add_right _ _),
      hb.trans (Nat.le_add_right _ _),rfl,hc'.trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))⟩
    have hu' := (Nat.div_le_self (period i) (2^j)).trans hu.le
    have ht := Nat.mul_le_mul_left w hu'
    rw [h,show w*(2*unitSize) = 2*(unitSize*w) by ring] at ht
    rw [Nat.mul_assoc] at hs
    omega

  have scaled_limit {K w t m : ℕ} (s : Scale K w) (ht : t ≤ unitSize)
      (hm : w*t = 2*m) : width t * w ≤ K ∧ 50*K*(width t * w) ≤ 49*m^2 := by
    have hq : 0 < unitSize := by unfold unitSize; decide
    have hw := scale_pos s
    have hd : 20*unitSize*width t ≤ 7*t^2 := Nat.mul_div_le _ _
    have hsmall : 20 * width t ≤ 7 * unitSize := by
      apply Nat.le_of_mul_le_mul_left _ hq
      have ht2 := Nat.pow_le_pow_left ht 2
      nlinarith only [hd,ht2]
    constructor
    · have h := Nat.mul_le_mul_right w hsmall
      have hz := s.2.1
      rw [Nat.mul_assoc] at hz
      rw [Nat.mul_assoc,Nat.mul_assoc] at h
      omega
    · calc
        50*K*(width t*w) = (10*K)*(5*width t*w) := by ring
        _ ≤ (7*unitSize*w)*(5*width t*w) := Nat.mul_le_mul_right _ s.2.2
        _ ≤ 49*m^2 := by
          have h := Nat.mul_le_mul_right (7*w^2) hd
          have h₂ := congrArg (fun x : ℕ => x^2) hm
          nlinarith only [h,h₂]

  have to_blocks {w X t u : ℕ} (hw : 0 < w)
      (h : X%(w*t) + u*w < w*t) : X/w%t ≤ t-u := by
    rw [← Nat.mod_mul_right_div_self]
    by_cases ht : u ≤ t
    · have h' : X%(w*t) < (t-u)*w := by
        rw [Nat.sub_mul, Nat.mul_comm t w]
        omega
      exact ((Nat.div_lt_iff_lt_mul hw).mpr h').le
    · have : t*w ≤ u*w := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm t w] at this
      omega

  have screened_of_failure {n K X w : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
      (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
      (bad : ¬IsRepresentable n) (s : Scale K w) :
      Screened (X / w) := by
    intro i hi j hj
    have hw := scale_pos s
    obtain ⟨m,he,hm,hs⟩ := index_modulus (K:=K) (w:=w) s hi hj
    unfold limit
    apply to_blocks hw
    by_cases hj0 : j = 0
    · subst j
      simp only [pow_zero,Nat.div_one] at he
      have h₁ := Nat.mul_le_mul_left w (period_spec hi).2.1
      rw [he,Nat.mul_comm w] at h₁
      have h₂ := s.2.2
      rw [Nat.mul_assoc] at h₂
      have hl : 5*K ≤ 7*m := by omega
      have h₃ := cap_main hb hc hx bad hs hm hl
      have hq : 13*unitSize/20*w ≤ K := by
        have h := Nat.mul_le_mul_right w (Nat.div_mul_le_self (13*unitSize) 20)
        have h' : 13*unitSize/20*w*20 ≤ 20*K := by
          rw [Nat.mul_right_comm]
          exact h.trans s.2.1
        omega
      simp only [pow_zero, Nat.div_one, if_true, he]
      omega
    · have htwo : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ j)
      have ht : period i / 2^j ≤ unitSize := by
        have h := (period_spec hi).2.2
        have h' := Nat.mul_le_mul_left unitSize htwo
        rw [Nat.mul_comm unitSize 2] at h'
        exact ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (h.trans_le h')).le
      obtain ⟨hk,hsize⟩ := scaled_limit s ht he
      have h := cap_tail hb hc hx bad hs hm hk hsize
      simpa only [he, if_neg hj0] using h

  /- The same small remainder occurs at each adjacent pair in the middle. -/
  have remainder_pair {n K X w : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
      (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
      (bad : ¬IsRepresentable n) (s : Scale K w) (i : ℕ) (hl : 50 ≤ i) (hu : i < 62) :
      X % (w*period i) = X % (w*period (i+1)) ∧ 2*(X % (w*period i)) < K := by
    have h := screened_of_failure hb hx bad s
    have hw := scale_pos s
    have hd (p : ℕ) : X%(w*p) = w*(X/w%p) + X%w := by
      have he := Nat.div_add_mod (X%(w*p)) w
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at he
      exact he.symm
    rw [hd,hd]
    constructor
    · rw [(hcore _ h i hl hu).1]
    · have h₁ := (hcore _ h i hl hu).2
      have h₂ := Nat.mul_le_mul_left w (show 20*(X/w%period i)+1 ≤ unitSize by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm w 20,Nat.mul_comm w unitSize] at h₂
      have h₃ := s.2.1
      rw [Nat.mul_assoc] at h₃
      have h₄ : 20 ≤ unitSize := by unfold unitSize; decide
      have h₅ := Nat.mul_le_mul_right w h₄
      have h₆ := Nat.mod_lt X hw
      omega

  exact @remainder_pair

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem stable_with_grid :
  let unitSize : ℕ := 109 * 2^146
  let exponent (i : ℕ) := ((unitSize-1) / 3^i).log2 + 1
  let period (i : ℕ) := 2^(exponent i)*3^i
  let width (t : ℕ) := 7*t^2 / (20*unitSize)
  let limit (p j : ℕ) :=
    let t := p / 2^j
    t - (if j = 0 then 13*unitSize/20 else width t)
  let Screened (X : ℕ) := ∀ i ≤ 93, ∀ j ≤ 5, X % (period i / 2^j) ≤ limit (period i) j
  ((∀ i : ℕ, i ≤ 93 → 6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize) ∧
  (∀ i j : ℕ, i ≤ 93 → j ≤ 5 → period i / 2^j = 2^(exponent i-j)*3^i) ∧
  ∀ X, Screened X → ∀ i, 50 ≤ i → i < 62 →
    X%period i = X%period (i+1) ∧ 20*(X%period i) < unitSize) →
  ∀ {c : ℕ}, 0 < c → ∀ {n K X B : ℕ}, 2^153*c*c ≤ K → (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n) →
    (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]) →
    ¬IsRepresentable n → 65 ≤ B → (2^79*c)*3^B ≤ K →
    ∃ d, ∀ b, 65 ≤ b → b ≤ B → 2*d < K ∧ ∃ a : ℕ, K ≤ c*(2^a*3^b) ∧ X%(c*(2^a*3^b)) = d := by
  intro unitSize exponent period width limit Screened hgrid c hc
  let Scale (K w : ℕ) : Prop :=
    (∃ a b : ℕ, 6 ≤ a ∧ 4 ≤ b ∧ w = c*(2^a * 3^b) ∧ c ≤ 2^a*3^b) ∧
      13*unitSize*w ≤ 20*K ∧ 10*K ≤ 7*unitSize*w

  have remainder_pair : ∀ {n K X w : ℕ}, (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n) →
      (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]) →
      ¬IsRepresentable n → Scale K w → ∀ i : ℕ, 50 ≤ i → i < 62 →
      X % (w*period i) = X % (w*period (i+1)) ∧ 2*(X % (w*period i)) < K := @paired_with_grid hgrid c hc
  have period_spec {i : ℕ} (hi : i ≤ 93) :
      6 ≤ exponent i ∧ unitSize ≤ period i ∧ period i < 2*unitSize := hgrid.1 i hi
  /- A remainder strictly below half the index bound at a period of size at least K. -/
  let SmallRemainder (X K b d : ℕ) : Prop :=
    2*d < K ∧ ∃ a : ℕ, K ≤ c*(2^a*3^b) ∧ X % (c*(2^a*3^b)) = d

  have adjacent {n K X b : ℕ} (hK : 2^153*c*c ≤ K) (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
      (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
      (bad : ¬IsRepresentable n) (hr : 65 ≤ b) (hu : (2^79*c) * 3^b ≤ K) :
      ∃ d, SmallRemainder X K b d ∧ SmallRemainder X K (b+1) d := by
    obtain ⟨a,i,hi,hi',ha,hb',hs⟩ := scale_for (unitSize*c)
      (Nat.mul_pos (by unfold unitSize; decide) hc)
      (by rw [Nat.mul_right_comm, Nat.mul_right_comm (2^79)]
          exact Nat.mul_le_mul_right _ (by unfold unitSize; decide +kernel)) hr hu
    rw [← Nat.mul_assoc 13, Nat.mul_assoc (13*unitSize), ← Nat.mul_assoc 7,
      Nat.mul_assoc (7*unitSize)] at hs
    have hc' := factor_size hc (by unfold unitSize; decide) hK hs.2
    have s : Scale K (c*(2^a*3^(b-i))) := ⟨⟨_,_,ha,hb',rfl,hc'⟩,hs⟩
    let w := c*(2^a * 3^(b-i))
    have make (j : ℕ) (hj : j ≤ 93) (r : ℕ) (he : b-i+j = r) :
        ∃ t : ℕ, w*period j = c*(2^t * 3^r) ∧ K ≤ w*period j := by
      have h := Nat.mul_le_mul_left w (period_spec hj).2.1
      have h₁ : 10*K ≤ 7 * unitSize * w := s.2.2
      rw [Nat.mul_assoc] at h₁
      rw [Nat.mul_comm w unitSize] at h
      refine ⟨a+exponent j,?_,by omega⟩
      rw [← he, pow_add, pow_add]
      unfold period
      dsimp [w]
      ring
    obtain ⟨t,ht,h₀⟩ := make i (by omega) b (by omega)
    obtain ⟨u,hu',h₁⟩ := make (i+1) (by omega) (b+1) (by omega)
    obtain ⟨he,hd⟩ := remainder_pair hb hx bad s i hi hi'
    change X%(w*period i) = X%(w*period (i+1)) at he
    rw [ht] at h₀
    rw [hu'] at h₁
    exact ⟨_,⟨hd,t,h₀,by rw [← ht]⟩,⟨hd,u,h₁,by rw [← hu']; exact he.symm⟩⟩

  have remainder_unique {X K b d e : ℕ} (h : SmallRemainder X K b d)
      (g : SmallRemainder X K b e) : d = e := by
    obtain ⟨hd,a,ha,he⟩ := h
    obtain ⟨hf,z,hz,hg⟩ := g
    rcases le_total a z with h | h
    · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_left c (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b)))
      rw [hg, he, Nat.mod_eq_of_lt (by omega : e < c*(2^a * 3^b))] at hu
      exact hu.symm
    · have hu := Nat.mod_mod_of_dvd X (Nat.mul_dvd_mul_left c (Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) (3^b)))
      rw [he, hg, Nat.mod_eq_of_lt (by omega : d < c*(2^z * 3^b))] at hu
      exact hu

  /- All the ternary layers in the indicated range have the same small remainder. -/
  have stable {n K X B : ℕ} (hK : 2^153*c*c ≤ K) (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
      (hx : (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]))
      (bad : ¬IsRepresentable n) (hl : 65 ≤ B) (hu : (2^79*c) * 3^B ≤ K) :
      ∃ d, ∀ b, 65 ≤ b → b ≤ B → SmallRemainder X K b d := by
    have hr (b : ℕ) (h : b ≤ B) : (2^79*c) * 3^b ≤ K :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)).trans hu
    obtain ⟨d,h₀,_⟩ := adjacent hK hb hx bad le_rfl (hr 65 hl)
    refine ⟨d,?_⟩
    intro b h1 h2
    induction b, h1 using Nat.le_induction with
    | base => exact h₀
    | succ b h ih =>
      have h' : b ≤ B := (Nat.le_succ b).trans h2
      obtain ⟨e,he,he'⟩ := adjacent hK hb hx bad h (hr b h')
      exact remainder_unique he (ih h') ▸ he'

  exact @stable

/- The extreme powers of two and three will be used together. -/
theorem last_layer {K : ℕ} (hk : 2^79 * 3^65 ≤ K) :
    ∃ B, 65 ≤ B ∧ 2^79*3^B ≤ K ∧ K < (3*2^79) * 3^B := by
  let B := Nat.log 3 (K/2^79)
  have hp : 3^65 ≤ K/2^79 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [Nat.mul_comm])
  have hb : 65 ≤ B := Nat.le_log_of_pow_le (by decide) hp
  have hx : 3^B ≤ K/2^79 := Nat.pow_log_le_self 3 (by omega)
  have hu : K/2^79 < 3^(B+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨B,hb,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp hx
  · have hd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^79)).mp hu
    rw [pow_succ] at hd
    convert hd using 1
    ring

theorem first_layer {K : ℕ} (hk : 2^79 * 3^65 ≤ K) :
    ∃ A, 2^A*3^65 ≤ K ∧ K < 2*3^65*2^A := by
  let A := Nat.log 2 (K/3^65)
  have hp : 2^79 ≤ K/3^65 := (Nat.le_div_iff_mul_le (by decide)).mpr hk
  have hx : 2^A ≤ K/3^65 := Nat.pow_log_le_self 2 (by omega)
  have hu : K/3^65 < 2^(A+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨A,(Nat.le_div_iff_mul_le (by decide)).mp hx,?_⟩
  have hd := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3^65)).mp hu
  rw [pow_succ] at hd
  convert hd using 1
  ring

theorem alignment {c X K d A B : ℕ} (hc : 0 < c) (ha : c*(2^A*3^65) ≤ K)
    (hf : 2*d < K ∧ ∃ a : ℕ, K ≤ c*(2^a*3^65) ∧ X%(c*(2^a*3^65)) = d)
    (hl : 2*d < K ∧ ∃ a : ℕ, K ≤ c*(2^a*3^B) ∧ X%(c*(2^a*3^B)) = d) :
    d ≡ X [MOD 2^A*3^B] ∧ d ≡ X [MOD c] := by
  obtain ⟨_,a,hp,hd⟩ := hf
  obtain ⟨_,t,_,he⟩ := hl
  have hv : 2^A ≤ 2^a := Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_left (ha.trans hp) hc) (by positivity)
  have hdv : 2^A ∣ 2^a*3^65 := dvd_mul_of_dvd_left
    (pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hv)) _
  have hx₂ : d ≡ X [MOD 2^A] := by
    rw [← hd]
    exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_of_dvd_right hdv _)
  have hx₃ : d ≡ X [MOD 3^B] := by
    rw [← he]
    exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide))).mp
    ⟨hx₂,hx₃⟩,?_⟩
  rw [← hd]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_right _ _)

/- After including c, the smooth part of the common modulus still reaches K. -/
theorem covering_scales {K c : ℕ} (hc : 0 < c) (hk : 2^185*c*c ≤ K) :
    ∃ A B, 65 ≤ B ∧ c*(2^A*3^65) ≤ K ∧ 2^79*c*3^B ≤ K ∧ K ≤ 2^A*3^B := by
  have hs : 2^79*3^65 ≤ K/c := by
    have ht : 2^79*3^65 ≤ 2^185*c :=
      (show 2^79*3^65 ≤ (2:ℕ)^185 by decide +kernel).trans (Nat.le_mul_of_pos_right _ hc)
    exact (Nat.le_div_iff_mul_le hc).mpr ((Nat.mul_le_mul_right _ ht).trans hk)
  obtain ⟨A,hA,hA'⟩ := first_layer hs
  obtain ⟨B,hB,hb,hb'⟩ := last_layer hs
  refine ⟨A,B,hB,?_,?_,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hc).mp hA
  · rw [Nat.mul_right_comm]
    exact (Nat.le_div_iff_mul_le hc).mp hb
  · have h1 := (Nat.div_lt_iff_lt_mul hc).mp hA'
    have h2 := (Nat.div_lt_iff_lt_mul hc).mp hb'
    apply Nat.le_of_mul_le_mul_left _ (show 0 < K by exact lt_of_lt_of_le (by positivity) hk)
    calc
      _ ≤ (2*3^65*2^A*c)*((3*2^79)*3^B*c) := Nat.mul_le_mul h1.le h2.le
      _ = (2*3^65*(3*2^79)*c*c)*(2^A*3^B) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (show 2*3^65*(3*2^79) ≤ (2:ℕ)^185 by decide +kernel))).trans hk)

theorem joint {K n X d A B : ℕ} (hx : (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(2^a*3^b)]))
    (ha : 2^A*3^65 ≤ K) (hb : 2^79*3^B ≤ K)
    (hf : (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^65 ∧ X%(2^a*3^65) = d)) (hl : (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^B ∧ X%(2^a*3^B) = d)) :
    polygonal (K+d) ≡ n [MOD 2^A*3^B] := by
  have hg := (alignment (c:=1) (K:=K) (X:=X) (d:=d) (A:=A) (B:=B)
    (by decide) (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hf)
    (by simpa only [one_mul] using hl)).1
  have hx₂ := hg.of_dvd (dvd_mul_right _ _)
  have hx₃ := hg.of_dvd (dvd_mul_left _ _)
  have hv₂ : 2^A ≤ K := (Nat.le_mul_of_pos_right _ (by positivity)).trans ha
  have hv₃ : 3^B ≤ K := (Nat.le_mul_of_pos_left _ (by positivity)).trans hb
  have hn₂ : polygonal (K+X) ≡ n [MOD 2^A] :=
    (hx A 0 (by simp; omega)).of_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hn₃ : polygonal (K+X) ≡ n [MOD 3^B] :=
    (hx 0 B (by simp; omega)).of_dvd (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  exact (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow _ _ (by decide))).mp
    ⟨(poly_mod (hx₂.add_left K)).trans hn₂,(poly_mod (hx₃.add_left K)).trans hn₃⟩

theorem gap_upper {n K d : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hd : 2*d < K) :
    polygonal (K+d) ≤ n+18*K*(d+1) := by
  have h := hb.2.2 (K-1) (by omega)
  have h' := identity (K-1)
  have ht := identity (K+d)
  have hs : K-1+1 = K := by omega
  have h₂ := Nat.mul_le_mul_right d hd.le
  nlinarith only [h,h',ht,hs,congrArg (fun x : ℕ => x*x) hs,h₂,hd,Nat.zero_le d]

theorem lower {n K X d A B : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
    (hx : (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(2^a*3^b)]))
    (hn : n < polygonal K) (hk : 2^194 ≤ K)
    (hal : 2^A*3^65 ≤ K) (hau : K < 2*3^65*2^A)
    (hbl : 2^79*3^B ≤ K) (hbu : K < (3*2^79)*3^B)
    (hf : (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^65 ∧ X%(2^a*3^65) = d)) (hl : (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^B ∧ X%(2^a*3^B) = d)) :
    K ≤ (2^189)*d := by
  have he := joint hx hal hbl hf hl
  have hpos : n < polygonal (K+d) := hn.trans_le (monotone (Nat.le_add_right _ _))
  have hdv := (Nat.modEq_iff_dvd' hpos.le).mp he.symm
  have hmin := Nat.le_of_dvd (Nat.sub_pos_of_lt hpos) hdv
  have hu : 2^A*3^B ≤ 18*K*(d+1) := by have h := gap_upper hb hf.1; omega
  have hkk : K*K ≤ (2*3^65*(3*2^79))*(2^A*3^B) := by
    convert Nat.mul_le_mul hau.le hbu.le using 1
    ring
  have hmul := hkk.trans (Nat.mul_le_mul_left _ hu)
  rw [show (2*3^65*(3*2^79))*(18*K*(d+1)) = K*((2*3^65*(3*2^79)*18)*(d+1)) by ring] at hmul
  have hs := Nat.le_of_mul_le_mul_left hmul hb.1
  have he' : 33*(2*3^65*(3*2^79)*18) ≤ 32*(2^189) := by decide +kernel
  have h1 := Nat.mul_le_mul_left 33 hs
  rw [← Nat.mul_assoc] at h1
  have h2 := h1.trans (Nat.mul_le_mul_right _ he')
  rw [Nat.mul_assoc 32,Nat.mul_add,Nat.mul_one] at h2
  have h3 : 32*(2^189) ≤ 2^194 := by decide +kernel
  omega

theorem coprime_smooth {c : ℕ} (ht : c.Coprime 6) (a b : ℕ) :
    c.Coprime (2^a*3^b) := by
  obtain ⟨h₂,h₃⟩ := Nat.coprime_mul_iff_right.mp (show c.Coprime (2*3) from ht)
  exact (h₂.pow_right _).mul_right (h₃.pow_right _)

theorem smooth_dvd {a b K : ℕ} (h : 2^a*3^b ≤ 4*K) :
    2^a*3^b ∣ 2^(4*K)*3^(4*K) := by
  have ha := (Nat.le_mul_of_pos_right (2^a) (show 0 < 3^b by positivity)).trans h
  have hb := (Nat.le_mul_of_pos_left (3^b) (show 0 < 2^a by positivity)).trans h
  have va : a ≤ 4*K := ((Nat.lt_two_pow_self (n:=a)).le.trans ha)
  have vb : b ≤ 4*K := ((Nat.lt_pow_self (n:=b) (by decide : 1 < 3)).le.trans hb)
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 va) (pow_dvd_pow 3 vb)

theorem lift_root {n K c r Z : ℕ} (hc : 0 < c) (ht : c.Coprime 6)
    (hr : polygonal r ≡ n [MOD c]) (hz : (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+Z) ≡ n [MOD 2*(2^a*3^b)])) :
    ∃ X, (∀ a b : ℕ, c*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(c*(2^a*3^b))]) ∧
      K+X ≡ r [MOD c] ∧ X ≡ Z [MOD 2*(2^(4*K)*3^(4*K))] := by
  have hcop : c.Coprime (2*(2^(4*K)*3^(4*K))) :=
    (ht.of_dvd_right (by decide : 2 ∣ (6:ℕ))).mul_right (coprime_smooth ht _ _)
  have hk : K ≤ r+K*c := (Nat.le_mul_of_pos_right K hc).trans (Nat.le_add_left _ _)
  obtain ⟨X,hx,hz'⟩ := Nat.chineseRemainder hcop (r+K*c-K) Z
  have hy : K+X ≡ r [MOD c] := by
    have h := hx.add_left K
    rw [Nat.add_sub_of_le hk] at h
    exact h.trans (show r+K*c ≡ r [MOD c] from Nat.add_mul_mod_self_right _ _ _)
  refine ⟨X,?_,hy,hz'⟩
  intro a b limit
  have hs := (Nat.le_mul_of_pos_left (2^a*3^b) hc).trans limit
  have hu := poly_mod ((hz'.of_dvd (Nat.mul_dvd_mul_left 2 (smooth_dvd hs))).add_left K)
  rw [Nat.mul_left_comm 2 c,← Nat.mul_assoc 2 (2^a),← pow_succ']
  refine (Nat.modEq_and_modEq_iff_modEq_mul (coprime_smooth ht (a+1) b)).mp
    ⟨(poly_mod hy).trans hr,?_⟩
  rw [pow_succ',Nat.mul_assoc]
  exact hu.trans (hz a b hs)

/- Lift r and compare the new stable remainder with the old one modulo a number at least K. -/
theorem forced_root {n K X d D : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
    (hx : (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(2^a*3^b)]))
    (bad : ¬ IsRepresentable n) (hu : K < (3*2^79)*3^D)
    (hs : ∀ b, 65 ≤ b → b ≤ D → (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^b ∧ X%(2^a*3^b) = d))
    (c r : ℕ) (hc : 0 < c) (ht : c.Coprime 6) (hk : 2^185*c*c ≤ K)
    (hr : polygonal r ≡ n [MOD c]) : K+d ≡ r [MOD c] := by
  obtain ⟨A,B,hB,hA,h₁,h₂⟩ := covering_scales hc hk
  have h₃ : 2^79*3^B ≤ K := by
    have h := Nat.le_mul_of_pos_right (2^79) hc
    exact (Nat.mul_le_mul_right _ h).trans h₁
  have hbd : B ≤ D := by
    by_contra! he
    have hu' : 2^79*3^(D+1) ≤ K :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)).trans h₃
    rw [show (2:ℕ)^79*3^(D+1) = (3*2^79)*3^D by rw [pow_succ]; ring] at hu'
    exact hu.not_ge hu'
  have hA' : 2^A*3^65 ≤ K := (Nat.le_mul_of_pos_left _ hc).trans hA
  have hd := (alignment (c:=1) (K:=K) (X:=X) (d:=d) (A:=A) (B:=B)
    (by decide) (by simpa only [one_mul] using hA')
    (by simpa only [one_mul] using hs 65 le_rfl (hB.trans hbd))
    (by simpa only [one_mul] using hs B hB hbd)).1
  obtain ⟨Y,hy,hyr,hyx⟩ := lift_root hc ht hr hx
  have hsc : 2^153*c*c ≤ K := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (show (2:ℕ)^153 ≤ 2^185 by decide +kernel))).trans hk
  obtain ⟨e,hf⟩ := stable_with_grid central_grid hc hsc hb hy bad hB h₁
  obtain ⟨he,hec⟩ := alignment hc hA (hf 65 le_rfl hB) (hf B hB le_rfl)
  have ha : A ≤ 4*K :=
    ((Nat.lt_two_pow_self (n:=A)).le.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hA')).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have hlt : B ≤ 4*K :=
    ((Nat.lt_pow_self (n:=B) (by decide : 1 < 3)).le.trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans h₃)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have hxy : Y ≡ X [MOD 2^A*3^B] := hyx.of_dvd
    (dvd_mul_of_dvd_right (Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hlt)) _)
  have hm := (hs B hB hbd).1
  have hn := (hf B hB le_rfl).1
  clear hk
  have h : d = e := (hd.trans (he.trans hxy).symm).eq_of_lt_of_lt (by omega) (by omega)
  rw [h]
  exact (hec.add_left K).trans hyr

/- One step of the outward-rounded enclosure for S times the ratio of two powers. -/
theorem next_bounds {S A B l h d e : ℕ} (hs : 0 < S) (hd : 0 < d)
    (hl : l*A ≤ S*B) (hh : S*B ≤ h*A) :
    (l^2*e/(S*d))*(A^2*d) ≤ S*(B^2*e) ∧
    S*(B^2*e) ≤ (h^2*e/(S*d)+1)*(A^2*d) := by
  have ht : 0 < S*d := Nat.mul_pos hs hd
  have hu : h^2*e ≤ S*d*(h^2*e/(S*d)+1) := by
    rw [Nat.mul_comm (S*d)]
    exact ((Nat.div_lt_iff_lt_mul ht).mp
      (show h^2*e/(S*d)<h^2*e/(S*d)+1 by omega)).le
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hs
    calc
      _ = (S*d*(l^2*e/(S*d)))*A^2 := by ring
      _ ≤ l^2*e*A^2 := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = (l*A)^2*e := by ring
      _ ≤ (S*B)^2*e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hs
    calc
      _ = (S*B)^2*e := by ring
      _ ≤ (h*A)^2*e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 2)
      _ = h^2*e*A^2 := by ring
      _ ≤ (S*d*(h^2*e/(S*d)+1))*A^2 := Nat.mul_le_mul_right _ hu
      _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certified_exchanges :
  let leftTwo : ℕ := 23864578683863467689547734808655862053169190848916649282711
  let leftThree : ℕ := 15056872748096633727230456159746698216471932090342979493702
  let rightTwo : ℕ := 2819180860846108229854450582673138992888561374536133751101
  let rightThree : ℕ := 1778705085807004305932491328424254468073112831016824627291
  let C : ℕ := 8*2^189
  ((2:ℕ)^leftTwo < 3^leftThree ∧ C*3^leftThree ≤ (C+1)*2^leftTwo) ∧
  ((3:ℕ)^rightThree < 2^rightTwo ∧ C*2^rightTwo ≤ (C+1)*3^rightThree) := by
  intro leftTwo leftThree rightTwo rightThree C
  let bound (S inc : ℕ) : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun _ _ => S) (fun _ prev a b =>
      (prev (a/2) (b/2))^2 * 3^(b%2) / (S*2^(a%2)) + inc)
  have recurrence (S inc i a b : ℕ) : bound S inc (i+1) a b =
      (bound S inc i (a/2) (b/2))^2 * 3^(b%2) / (S*2^(a%2)) + inc := by rfl
  have encloses (S i a b : ℕ) (hs : 0 < S) (ha : a < 2^i) (hb : b < 2^i) :
      bound S 0 i a b * 2^a ≤ S*3^b ∧ S*3^b ≤ bound S 1 i a b * 2^a := by
    induction i generalizing a b with
    | zero =>
      have h₀ : a=0 := by simpa using ha
      have h₁ : b=0 := by simpa using hb
      simp [h₀,h₁,bound]
    | succ i ih =>
      rw [pow_succ] at ha hb
      obtain ⟨hl,hu⟩ := ih (a/2) (b/2) (by omega) (by omega)
      have h (x t : ℕ) : (x^(t/2))^2*x^(t%2) = x^t := by
        rw [← pow_mul,← pow_add,show t/2*2+t%2=t by omega]
      have hf := next_bounds (d:=2^(a%2)) (e:=3^(b%2)) hs (by positivity) hl hu
      rw [h,h] at hf
      rw [recurrence,recurrence,Nat.add_zero]
      exact hf

  have above {S C i a b : ℕ} (hs : 0 < S) (ha : a < 2^i) (hb : b < 2^i)
      (h : S < bound S 0 i a b ∧ C * bound S 1 i a b ≤ (C+1)*S) :
      2^a < 3^b ∧ C*3^b ≤ (C+1)*2^a := by
    obtain ⟨hl,hu⟩ := encloses S i a b hs ha hb
    constructor
    · exact Nat.lt_of_mul_lt_mul_left
        ((Nat.mul_lt_mul_of_pos_right h.1 (by positivity : 0<2^a)).trans_le hl)
    · apply Nat.le_of_mul_le_mul_left _ hs
      calc
        _ = C*(S*3^b) := by ring
        _ ≤ C*(bound S 1 i a b * 2^a) := Nat.mul_le_mul_left _ hu
        _ = C*bound S 1 i a b * 2^a := by ring
        _ ≤ (C+1)*S*2^a := Nat.mul_le_mul_right _ h.2
        _ = _ := by ring

  have below {S C i a b : ℕ} (hs : 0 < S) (ha : a < 2^i) (hb : b < 2^i)
      (h : bound S 1 i a b < S ∧ C*S ≤ (C+1)*bound S 0 i a b) :
      3^b < 2^a ∧ C*2^a ≤ (C+1)*3^b := by
    obtain ⟨hl,hu⟩ := encloses S i a b hs ha hb
    constructor
    · exact Nat.lt_of_mul_lt_mul_left
        (hu.trans_lt (Nat.mul_lt_mul_of_pos_right h.1 (by positivity : 0<2^a)))
    · apply Nat.le_of_mul_le_mul_left _ hs
      calc
        _ = C*S*2^a := by ring
        _ ≤ (C+1)*bound S 0 i a b * 2^a := Nat.mul_le_mul_right _ h.2
        _ = (C+1)*(bound S 0 i a b * 2^a) := by ring
        _ ≤ (C+1)*(S*3^b) := Nat.mul_le_mul_left _ hl
        _ = _ := by ring

  constructor
  · apply above (S:=2^448) (i:=208)
    · decide +kernel
    · unfold leftTwo
      decide +kernel
    · unfold leftThree
      decide +kernel
    · unfold bound C leftTwo leftThree
      decide +kernel
  · apply below (S:=2^448) (i:=208)
    · decide +kernel
    · unfold rightTwo
      decide +kernel
    · unfold rightThree
      decide +kernel
    · unfold bound C rightTwo rightThree
      decide +kernel

/- Replace a power of two or three in a largest admissible period at most d. -/
section
variable {u v r s : ℕ}
variable (dx : (2:ℕ)^u < 3^v ∧ 8*(2^189)*3^v ≤ (8*(2^189)+1)*2^u)
variable (tx : (3:ℕ)^s < 2^r ∧ 8*(2^189)*2^r ≤ (8*(2^189)+1)*3^s)

include dx tx in
theorem next_larger (a b d : ℕ) (ha : 79 ≤ a) (hb : 65 ≤ b)
    (hl : 2*(2^a*3^b) ≤ d) (hu : (2^(80+u)*3^(65+s)) ≤ d) :
    ∃ c e : ℕ, 79 ≤ c ∧ 65 ≤ e ∧ 2*(2^a*3^b) < 2*(2^c*3^e) ∧
      (8*(2^189))*(2*(2^c*3^e)) ≤ (8*(2^189)+1)*d := by
  by_cases ha' : 79+u ≤ a
  · let z := 2*(2^(a-u)*3^b)
    have hz : 0 < z := by unfold z; positivity
    have h₀ : 2*(2^a*3^b) = z*2^u := by
      unfold z
      have h : 2^a = (2:ℕ)^(a-u)*2^u := by rw [← pow_add,Nat.sub_add_cancel (by omega : u ≤ a)]
      rw [h,Nat.mul_right_comm _ (2^u),Nat.mul_assoc 2 _ (2^u)]
    have h₁ : 2*(2^(a-u)*3^(b+v)) = z*3^v := by unfold z; rw [pow_add,Nat.mul_assoc 2 _ (3^v),Nat.mul_assoc _ _ (3^v)]
    refine ⟨a-u,b+v,by omega,by omega,?_,?_⟩
    · rw [h₀,h₁]
      exact Nat.mul_lt_mul_of_pos_left dx.1 hz
    · rw [h₁, Nat.mul_left_comm (8*(2^189))]
      refine (Nat.mul_le_mul_left z dx.2).trans ?_
      rw [Nat.mul_left_comm z, ← h₀]
      exact Nat.mul_le_mul_left _ hl
  by_cases hb' : (65+s) ≤ b
  · let z := 2*(2^a*3^(b-s))
    have hz : 0 < z := by unfold z; positivity
    have h₀ : 2*(2^a*3^b) = z*3^s := by
      unfold z
      have h : 3^b = (3:ℕ)^(b-s)*3^s := by rw [← pow_add,Nat.sub_add_cancel (by omega : s ≤ b)]
      rw [h,Nat.mul_assoc 2 _ (3^s),Nat.mul_assoc _ _ (3^s)]
    have h₁ : 2*(2^(a+r)*3^(b-s)) = z*2^r := by unfold z; rw [pow_add,Nat.mul_right_comm _ (2^r),Nat.mul_assoc 2 _ (2^r)]
    refine ⟨a+r,b-s,by omega,by omega,?_,?_⟩
    · rw [h₀,h₁]
      exact Nat.mul_lt_mul_of_pos_left tx.1 hz
    · rw [h₁, Nat.mul_left_comm (8*(2^189))]
      refine (Nat.mul_le_mul_left z tx.2).trans ?_
      rw [Nat.mul_left_comm z, ← h₀]
      exact Nat.mul_le_mul_left _ hl
  refine ⟨a+1,b,by omega,hb,?_,?_⟩
  · have h : 0 < 2^a*3^b := by positivity
    rw [pow_succ',Nat.mul_assoc 2 (2^a)]
    omega
  · have h₁ : 2*(2^(a+1)*3^b) ≤ (2^(80+u)*3^(65+s)) := by
      rw [← Nat.mul_assoc,← pow_succ']
      have grow (u v : ℕ) (h₂ : a+1+1 ≤ u) (h₃ : b ≤ v) :
          2^(a+1+1) * 3^b ≤ 2^u * 3^v :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h₂)
          (Nat.pow_le_pow_right (by decide) h₃)
      exact grow (80+u) (65+s) (by omega) (by omega)
    exact (Nat.mul_le_mul_left (8*(2^189)) (h₁.trans hu)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right (8*(2^189)) 1))

include dx tx in
theorem fine_hit {d : ℕ} (hd : (2^(80+u)*3^(65+s)) ≤ d) : (∃ a b : ℕ, 79 ≤ a ∧ 65 ≤ b ∧ d < 2*(2^a*3^b) ∧
      8*(2^189)*(2*(2^a*3^b)) ≤ (8*(2^189)+1)*d) := by
  classical
  let S := (Finset.range (d+1)).filter (fun t =>
    ∃ a b : ℕ, 79 ≤ a ∧ 65 ≤ b ∧ t = 2*(2^a*3^b))
  have hn : S.Nonempty := by
    have hm : 2*(2^79*3^65) ≤ (2^(80+u)*3^(65+s)) := by
      rw [← Nat.mul_assoc,← pow_succ']
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show 79+1 ≤ 80+u by omega))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    exact ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.trans hd)),79,65,le_rfl,le_rfl,rfl⟩⟩
  obtain ⟨hu,⟨a,b,ha,hb,he⟩⟩ := Finset.mem_filter.mp (Finset.max'_mem S hn)
  have ht : 2*(2^a*3^b) ≤ d := he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  obtain ⟨c,e,hc,he',hl,hbound⟩ := next_larger dx tx a b d ha hb ht hd
  refine ⟨c,e,hc,he',?_,hbound⟩
  by_contra! h
  have hmem : 2*(2^c*3^e) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),c,e,hc,he',rfl⟩
  exact hl.not_ge ((Finset.le_max' S _ hmem).trans_eq he)

end

/- Turn the relative error of a smooth period into a bound on a polygonal difference. -/
theorem hit_size {C K d m : ℕ} (hp : 1 ≤ C) (hk : K ≤ C*d) (hd : 2*d < K)
    (hl : d < 2*m) (hu : 8*C*(2*m) ≤ (8*C+1)*d) :
    2*m ≤ K ∧ 50*K*(2*m-d) ≤ 49*m^2 := by
  have ht : 8*C*(2*m-d) ≤ d := by
    rw [Nat.mul_sub_left_distrib]
    rw [Nat.add_mul, one_mul] at hu
    omega
  have h1 : 2*m-d ≤ d :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*C)).trans ht
  refine ⟨by omega,?_⟩
  have h2 := Nat.mul_le_mul_right (2*m-d) hk
  have h3 := Nat.mul_le_mul_left d ht
  have h4 := Nat.pow_le_pow_left hl.le 2
  nlinarith only [h2,h3,h4,sq_nonneg m]

theorem no_close {n K X B d : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n))
    (hx : (∀ a b : ℕ, 2^a*3^b ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(2^a*3^b)]))
    (bad : ¬IsRepresentable n) (hu : K < (3*2^79)*3^B)
    (hs : ∀ b, 65 ≤ b → b ≤ B → (2*d < K ∧ ∃ a : ℕ, K ≤ 2^a*3^b ∧ X%(2^a*3^b) = d)) :
    ∀ a b : ℕ, 79 ≤ a → 65 ≤ b → d < 2*(2^a*3^b) → 2*(2^a*3^b) ≤ K →
      49*(2^a*3^b)^2 < 50*K*(2*(2^a*3^b)-d) := by
  intro a b ha hb' hl hm
  by_contra! hsize
  let m := 2^a*3^b
  have hq : 2^79*3^b ≤ K := by
    have h := Nat.mul_le_mul_right (3^b) (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    omega
  have hle : b ≤ B := by
    by_contra! h
    have h1 : 3^(B+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) h
    have h2 := (Nat.mul_le_mul_left (2^79) h1).trans hq
    have h3 : 2^79*3^(B+1) = (3*2^79)*3^B := by rw [pow_succ]; ring
    exact hu.not_ge (h3.symm.trans_le h2)
  obtain ⟨_,t,hp,hr⟩ := hs b hb' hle
  have he : 2*m = 2^(a+1)*3^b := by dsimp [m]; rw [pow_succ',Nat.mul_assoc]
  have hdv : 2*m ∣ 2^t*3^b := by
    have h := hm.trans hp
    rw [he] at h ⊢
    have hv : 2^(a+1) ≤ 2^t := Nat.le_of_mul_le_mul_right h (by positivity)
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv)) _
  have hr' := Nat.mod_mod_of_dvd X hdv
  rw [hr, Nat.mod_eq_of_lt hl] at hr'
  have hfail := cap_tail (m:=m) (D:=2*m-d) hb (by decide : 0 < 1)
    (by simpa only [one_mul] using hx) bad
    ⟨a,b,by omega, by omega,(one_mul _).symm,show 0 < 2^a*3^b by positivity⟩
    (by dsimp [m]; omega) (by dsimp [m]; omega) hsize
  change d = X % (2*m) at hr'
  omega

/-- Necessary conditions on every possible counterexample with large index. -/
theorem narrow {n K : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hbnd : 2^194 ≤ K)
    (h : ¬ IsRepresentable n) :
    n < polygonal K ∧ ∃ A B d : ℕ, 2^A*3^65 ≤ K ∧ K < 2*3^65*2^A ∧
       2^79*3^B ≤ K ∧ K < (3*2^79)*3^B ∧ 2*d < K ∧ K ≤ (2^189)*d ∧
       polygonal (K+d) ≡ n [MOD 2^A*3^B] ∧
       (∀ c r : ℕ, 0 < c → c.Coprime 6 → 2^185*c*c ≤ K →
         polygonal r ≡ n [MOD c] → K+d ≡ r [MOD c]) ∧
       ∀ a b : ℕ, 79 ≤ a → 65 ≤ b → d < 2*(2^a*3^b) → 2*(2^a*3^b) ≤ K →
         49*(2^a*3^b)^2 < 50*K*(2*(2^a*3^b)-d) := by
  have hn : n < polygonal K := by
    apply lt_of_le_of_ne hb.2.1
    intro he
    apply h
    rw [he]
    have hmin : 13100000000 ≤ polygonal 100000 := by decide
    exact equal_case (hmin.trans (monotone ((by decide +kernel : 100000 ≤ 2^194).trans hbnd)))
  have hK := (by decide +kernel : 2^79*3^65 ≤ 2^194).trans hbnd
  obtain ⟨A,hal,hau⟩ := first_layer hK
  obtain ⟨B,hB,hbl,hbu⟩ := last_layer hK
  obtain ⟨X,hx⟩ := supply n K
  have hK' : 2^153*1*1 ≤ K := (show 2^153*1*1 ≤ (2:ℕ)^194 by decide +kernel).trans hbnd
  obtain ⟨d,hs⟩ := stable_with_grid central_grid (by decide : 0 < 1) hK' hb
    (by simpa only [one_mul] using hx : ∀ a b : ℕ,
      1*(2^a*3^b) ≤ 4*K → polygonal (K+X) ≡ n [MOD 2*(1*(2^a*3^b))])
    h hB (by simpa only [mul_one] using hbl)
  simp only [one_mul] at hs
  have hd := lower hb hx hn hbnd hal hau hbl hbu (hs 65 le_rfl hB) (hs B hB le_rfl)
  exact ⟨hn,A,B,d,hal,hau,hbl,hbu,(hs B hB le_rfl).1,hd,
    joint hx hal hbl (hs 65 le_rfl hB) (hs B hB le_rfl), forced_root hb hx h hbu hs,
    no_close hb hx h hbu hs⟩

/-- A pair of distinct roots is enough at this scale. -/
theorem two_roots {n K c r s : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hbnd : 2^194 ≤ K)
    (hc : 0 < c) (ht : c.Coprime 6) (hk : 2^185*c*c ≤ K)
    (hr : polygonal r ≡ n [MOD c]) (hs : polygonal s ≡ n [MOD c]) (hne : ¬ r ≡ s [MOD c]) :
    IsRepresentable n := by
  by_contra h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hf,_⟩ := narrow hb hbnd h
  exact hne ((hf c r hc ht hk hr).symm.trans (hf c s hc ht hk hs))

theorem by_index {n K D : ℕ} (hb : (0 < K ∧ n ≤ polygonal K ∧ ∀ k < K, polygonal k < n)) (hbnd : 2^194 ≤ K)
    (hl : (2^189)*D ≤ K) (hD : ∀ d ≥ D, (∃ a b : ℕ, 79 ≤ a ∧ 65 ≤ b ∧ d < 2*(2^a*3^b) ∧
      8*(2^189)*(2*(2^a*3^b)) ≤ (8*(2^189)+1)*d)) : IsRepresentable n := by
  by_contra h
  obtain ⟨_,_,_,d,_,_,_,_,hsmall,hd,_,_,ht⟩ := narrow hb hbnd h
  have hlarge := Nat.le_of_mul_le_mul_left (hl.trans hd) (by decide +kernel : 0 < (2^189))
  obtain ⟨a,b,ha,hb',h₀,h₁⟩ := hD d hlarge
  obtain ⟨hm,hsize⟩ := hit_size (by decide +kernel : 1 ≤ (2:ℕ)^189) hd hsmall h₀ h₁
  exact (ht a b ha hb' h₀ hm).not_ge hsize

theorem big_enough (u s : ℕ) : 2^194 ≤ (2^189) * (2^(80+u)*3^(65+s)) := by
  have hu : 2^5 ≤ (2^(80+u)*3^(65+s)) := by
    have ht : 2^5 ≤ 2^(80+u) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ht.trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (show (2:ℕ)^194 = (2^189)*2^5 by decide +kernel).trans_le
    (Nat.mul_le_mul_left _ hu)

theorem effective_of_exchanges {u v r s : ℕ}
    (dx : (2:ℕ)^u < 3^v ∧ 8*(2^189)*3^v ≤ (8*(2^189)+1)*2^u)
    (tx : (3:ℕ)^s < 2^r ∧ 8*(2^189)*2^r ≤ (8*(2^189)+1)*3^s)
    (n : ℕ) (hn : polygonal ((2^189) * (2^(80+u)*3^(65+s))) < n) : IsRepresentable n := by
  obtain ⟨K,hb⟩ := boundary_exists n (Nat.lt_of_le_of_lt (Nat.zero_le _) hn)
  have hk : (2^189) * (2^(80+u)*3^(65+s)) ≤ K := by
    by_contra! hu
    exact hn.not_ge (hb.2.1.trans (monotone hu.le))
  exact by_index hb ((big_enough _ _).trans hk) hk (fun _ => fine_hit dx tx)

/-- An explicit upper limit for the exceptions. -/
theorem effective :
    let u : ℕ := 23864578683863467689547734808655862053169190848916649282711
    let s : ℕ := 1778705085807004305932491328424254468073112831016824627291
    ∀ n, polygonal ((2^189) * (2^(80+u)*3^(65+s))) < n → IsRepresentable n :=
  effective_of_exchanges certified_exchanges.1 certified_exchanges.2

/-- Every sufficiently large natural number is practical plus 14-gonal. -/
theorem eventual : ∃ N : ℕ, ∀ n ≥ N, IsRepresentable n := by
  have suff {D : ℕ} (h : ∀ n, D < n → IsRepresentable n) :
      ∃ N : ℕ, ∀ n ≥ N, IsRepresentable n :=
    ⟨Nat.succ D,fun n hn => h n (Nat.lt_of_succ_le hn)⟩
  exact suff effective

/-- The set of exceptions in A373617 is finite. -/
theorem finite : Set.Finite {n : ℕ | 0 < n ∧ ¬ IsRepresentable n} := by
  obtain ⟨N,hN⟩ := eventual
  apply (Set.finite_Iio N).subset
  intro n hn
  exact lt_of_not_ge fun hu => hn.2 (hN n hu)

end TetradecagonalTail

namespace OMA.R_oeis_a373617_R1_H2_R1_H2_R3
open OMA.S_oeis_a373617

/-- Check the initial range of indices before the stable interval is available. -/
def H1 : Prop := ∀ n : ℕ, 10^8 < n → n ≤ polygonal (2^194) →
  (n%5=0 ∨ n%5=2 ∨ n%5=3) → IsRepresentable n

/-- In the remaining finite range it suffices to handle a candidate with a
specific simultaneous root at the two large prime powers. It must skip
all the indicated short intervals, and any root modulo a small integer
coprime to six must agree with that same candidate. -/
def H2 : Prop :=
  let u : ℕ := 23864578683863467689547734808655862053169190848916649282711
  let s : ℕ := 1778705085807004305932491328424254468073112831016824627291
  ∀ n K A B d : ℕ, 10^8 < n → (n%5=0 ∨ n%5=2 ∨ n%5=3) →
    2^194 < K → n ≤ polygonal ((2^189) * (2^(80+u)*3^(65+s))) →
    polygonal (K-1) < n → n < polygonal K →
    2^A*3^65 ≤ K → K < 2*3^65*2^A → 2^79*3^B ≤ K → K < 3*2^79*3^B →
    2*d < K → K ≤ 2^189*d → polygonal (K+d) ≡ n [MOD 2^A*3^B] →
    (∀ c r : ℕ, r < c → 0 < c → c.Coprime 6 → 2^185*c*c ≤ K →
      polygonal r ≡ n [MOD c] → K+d ≡ r [MOD c]) →
    (∀ a b : ℕ, 79 ≤ a → 65 ≤ b → d < 2*(2^a*3^b) → 2*(2^a*3^b) ≤ K →
      49*(2^a*3^b)^2 < 50*K*(2*(2^a*3^b)-d)) → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373617_R1_H2_R1.H2 := by
  intro small large n hn hclass
  by_cases h : n ≤ polygonal (2^194)
  · exact small n hn h hclass
  obtain ⟨K,hb⟩ := TetradecagonalTail.boundary_exists n ((by decide : 0 < 10^8).trans hn)
  have hk : 2^194 < K := lt_of_not_ge fun hu =>
    h (hb.2.1.trans (TetradecagonalTail.monotone hu))
  by_contra bad
  obtain ⟨hstrict,A,B,d,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ :=
    TetradecagonalTail.narrow hb hk.le bad
  apply bad
  apply large n K A B d hn hclass hk _ (hb.2.2 (K-1) (Nat.sub_lt hb.1 (by decide)))
    hstrict h₁ h₂ h₃ h₄ h₅ h₆ h₇ (fun c r _ => h₈ c r) h₉
  exact le_of_not_gt fun hu => bad (TetradecagonalTail.effective n hu)

end OMA.R_oeis_a373617_R1_H2_R1_H2_R3
