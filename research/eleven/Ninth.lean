import Sparse

/-!
# Quantitative scarcity of practical plus 11-gonal exceptions

Two longer exchanges give the exponent 5/9. Each path count uses a
100-bit digit with three spare bits, verified in every row. Encoding
each displacement relative to its own starting interval reduces the
constant. A separate calculation covers smaller inputs.

Theorems five_ninths and one_in_a_million are at the end of this file.
-/

/-! # Smaller digits with a checked upper bound for every row -/
namespace Hendecagonal.Sparse

def limits (w j : ℕ) : ℕ → ℕ
  | 0 => solid j
  | b+1 => let u := limits w j b
           u ||| (u <<< ((2^b)*w))

theorem cell_or (w u v i : ℕ) : cell w (u ||| v) i = cell w u i ||| cell w v i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [cell_bit,Nat.testBit_or]
  cases decide (j < w) <;> simp

theorem limits_lt (w j b i : ℕ) : cell w (limits w j b) i < 2^j := by
  induction b generalizing i with
  | zero =>
    rw [limits,cell,Nat.shiftRight_eq_div_pow]
    refine (Nat.mod_le _ _).trans_lt ((Nat.div_le_self _ _).trans_lt ?_)
    rw [solid,Nat.shiftLeft_eq,one_mul]
    exact Nat.sub_lt (by positivity) (by decide)
  | succ b ih =>
    rw [limits,cell_or]
    refine Nat.or_lt_two_pow (ih _) ?_
    by_cases h : 2^b ≤ i
    · rw [cell_left _ _ _ _ h]
      exact ih _
    · rw [cell_left_zero _ _ _ _ (by omega)]
      positivity

def within (w bits j v : ℕ) := Nat.beq (v &&& limits w j bits) v

theorem within_bound {w bits j v : ℕ} (h : within w bits j v = true) (i : ℕ) :
    cell w v i < 2^j := by
  rw [within,Nat.beq_eq] at h
  conv => lhs; rw [← h,cell_and]
  exact Nat.and_le_right.trans_lt (limits_lt _ _ _ _)

def audit (w d bits last j : ℕ) : List Layer → Bool
  | [] => within w bits j (tally w d bits last [])
  | r::rs => audit w d bits last j rs &&
      within w bits j (tally w d bits last (r::rs))

theorem audited_bounds {rs : List Layer} {w d bits last j : ℕ}
    (hw : 6*2^j < 2^w) (ha : audit w d bits last j rs = true) (i : ℕ) :
    (moves w d bits last rs i).card ≤ cell w (tally w d bits last rs) i ∧
      cell w (tally w d bits last rs) i < 2^j := by
  induction rs generalizing i with
  | nil =>
    rw [audit] at ha
    refine ⟨?_,within_bound ha i⟩
    exact (tally_bounds [] w d bits last
      (by
        simp only [List.length_nil,pow_zero,mul_one]
        have : 0 < (2:ℕ)^j := by positivity
        omega) i).1
  | cons r rs ih =>
    rw [audit,Bool.and_eq_true] at ha
    refine ⟨?_,within_bound ha.2 i⟩
    let v := tally w d bits last rs
    have ih' : ∀ k, (moves w d bits last rs k).card ≤ cell w v k ∧
        cell w v k < 2^j := ih ha.1
    let f := slide w v r.gap d
    have lb := (accumulate_bounds (w:=w) (i:=i) (f:=f) (t:=6) hw (by
      intro k _
      simp only [f,cell_slide]
      split
      · exact (ih' _).2
      · positivity)).1
    change _ ≤ cell w (accumulate f 6 &&& r.mask) i
    rw [moves]
    by_cases h : admits w r.mask i
    · rw [if_pos h,cell_keep h]
      refine (Finset.card_biUnion_le).trans (le_trans ?_ lb)
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [f,cell_slide]
      split
      · exact Finset.card_image_le.trans (ih' _).1
      · simp
    · simp [h]

end Hendecagonal.Sparse

/-! # Two more exchanges for the exponent 5/9 -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

def coreq := 2^168

def midq := 2^55

def grid (q L H : ℕ) : Plan :=
  ⟨100,17,q/2,L*q,H*q,3,period q,fun i j =>
    let m := period q i / 2^j
    let cap := m*((2^(rise q i-j+2)-1)*((3^(i+1)-1)/2))/2
    let target := 18*(H*q)^2
    if Nat.ble target cap then 0 else Nat.sqrt ((target-cap)/18)+2⟩

def supply9 := 2^182*3^106

def valid (q L H N : ℕ) : Prop :=
  let p := grid q L H
  (∀ i < N+1, 0 < p.P i ∧ p.P i / p.d + (i+4) < 2^p.bits) ∧
  (∀ i < N, let g := p.P (i+1)/3; g ∣ p.P i ∧ p.P i ≤ 4*g ∧ p.P (i+1) = 3*g) ∧
  (∀ i < N+1, ∀ j < 4,
    let m := p.P i/2^j
    let a := rise q i-j
    m = 2^a*3^i ∧ m ∣ p.P i ∧ m ∣ supply9 ∧
      18*p.H^2 ≤ m*(geom 2 (a+1)*geom 3 i)/2 + polygonal (2*p.cut i j)) ∧
  (0 < p.d ∧ q = 2*p.d ∧ p.P 0 ≤ 32768*p.d) ∧
  audit p.w p.d p.bits (failing p N) 97 (layers p 0 N) = true

instance (q L H N : ℕ) : Decidable (valid q L H N) := by
  unfold valid
  dsimp only
  infer_instance

theorem valid.route {q L H N : ℕ} (h : valid q L H N) : Route (grid q L H) N :=
  ⟨h.2.2.2.1.1,fun i hi => h.1 i (by omega),h.2.1⟩

def fees (p : Plan) (N k : ℕ) :=
  moves p.w p.d p.bits (failing p N) (layers p 0 N) k

def certified (q L H N c : ℕ) : Prop :=
  let p := grid q L H
  valid q L H N ∧ ∀ k < 2^p.bits, (fees p N k).card ≤ c

theorem valid.audited {q L H N : ℕ} (h : valid q L H N) (i : ℕ) :
    let p := grid q L H
    (fees p N i).card ≤ cell p.w (tally p.w p.d p.bits (failing p N) (layers p 0 N)) i ∧
    cell p.w (tally p.w p.d p.bits (failing p N) (layers p 0 N)) i < 2^97 :=
  audited_bounds (show (6:ℕ)*2^97 < 2^100 by decide) h.2.2.2.2 i

theorem direct {q L H N c : ℕ} (h : valid q L H N) (hu : ceiling (grid q L H) N ≤ c) :
    certified q L H N c := by
  refine ⟨h,fun k hk => ?_⟩
  exact (h.audited k).1.trans ((collapse_ge hk).trans hu)

theorem cost94 {q L H : ℕ} (h : valid q L H 94) (hu : padded (grid q L H) 94 81 ≤ 2^83) :
    certified q L H 94 (2^83-2^81) := by
  refine ⟨h,fun k hk => ?_⟩
  let p := grid q L H
  let V := tally p.w p.d p.bits (failing p 94) (layers p 0 94)
  let U := ones p.w p.bits <<< 81
  have hc : cell p.w U k = 2^81 := shifted_ones (show 81 < 100 by decide) hk
  obtain ⟨ha,hb⟩ := h.audited k
  change (fees p 94 k).card ≤ cell p.w V k at ha
  change cell p.w V k < 2^97 at hb
  have he := (cell_add (w:=p.w) (a:=V) (b:=U) (i:=k) (by
    change _ < 2^100
    omega)).1
  have hf : cell p.w V k + cell p.w U k ≤ 2^83 :=
    he.trans ((collapse_ge hk).trans hu)
  change (fees p 94 k).card ≤ _
  omega

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse.Ninth

section
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem band6455 : certified coreq 6455 6475 94 (2^83-2^81) :=
  cost94 (by decide +kernel) (by decide +kernel)

theorem band6471 : certified coreq 6471 6487 94 (2^83-2^81) :=
  cost94 (by decide +kernel) (by decide +kernel)

theorem band6483 : certified coreq 6483 6504 106 (2^93) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band6500 : certified coreq 6500 6521 106 (2^93) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band6517 : certified coreq 6517 6538 106 (2^93) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band6534 : certified coreq 6534 6553 106 (2^93) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band3260 : certified midq 3260 3600 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band3598 : certified midq 3598 3970 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band3967 : certified midq 3967 4400 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band4397 : certified midq 4397 4850 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band4847 : certified midq 4847 5400 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band5397 : certified midq 5397 5960 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

theorem band5957 : certified midq 5957 6553 35 (2^39) :=
  direct (by decide +kernel) (by decide +kernel)

end

end Hendecagonal.Sparse.Ninth

/-! # Keeping the starting interval short on a finer grid -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

def Narrow (T R : ℕ) := ∀ z : ℕ, 0 < z → Fits T z → 2*R ≤ 3*z

def Tight (T A B U c : ℕ) : Prop :=
  ∀ R, Narrow T R → ∀ lo : ℕ, ∃ ds : Finset ℤ, ds.card ≤ c ∧
    ∀ n X : ℕ, ∀ odd : Bool, Frame T n → polygonal (index odd X) ≡ n [MOD U] →
      lo ≤ X%A → X%A ≤ lo+R → changeAt X A B ∈ ds

theorem tight_id (T A U : ℕ) : Tight T A A U 1 := by
  intro _ _ _
  exact ⟨{0},by simp,fun _ _ _ _ _ _ _ => by simp [changeAt]⟩

theorem Tight.trans {T A B C U V c f : ℕ} (h : Tight T A B U c)
    (h' : Tight T B C V f) (hd : V ∣ U) : Tight T A C U (c*f) := by
  intro R hr lo
  obtain ⟨ds,hs,hs'⟩ := h R hr lo
  choose out hout hmem using h' R hr
  let follow (j : ℤ) := (out ((lo:ℤ)+j).toNat).image (j + ·)
  refine ⟨ds.biUnion follow,?_,?_⟩
  · exact (Finset.card_biUnion_le_card_mul ds follow f (fun j _ =>
      Finset.card_image_le.trans (hout _))).trans (Nat.mul_le_mul_right _ hs)
  intro n X odd hn hx hl hu
  let j := changeAt X A B
  have hl' : ((lo:ℤ)+j).toNat ≤ X%B := by unfold j changeAt; omega
  have hu' : X%B ≤ ((lo:ℤ)+j).toNat + R := by unfold j changeAt; omega
  refine Finset.mem_biUnion.mpr ⟨j,hs' n X odd hn hx hl hu,?_⟩
  refine Finset.mem_image.mpr ⟨_,hmem _ n X odd hn (hx.of_dvd hd) hl' hu',?_⟩
  unfold j changeAt
  omega

theorem of_controls {T A B U c : ℕ} (h : Controls T A B U c) : Tight T A B U c := by
  intro R hr
  apply h R
  intro z hz hf
  have := hr z hz hf
  rw [d0,Nat.mul_one]
  omega

theorem scales_close {T x y : ℕ} (h : Fits T x) (h' : Fits T y) : 2*x ≤ 3*y := by
  have hs : 18*lo0^2*(2*x)^2 ≤ 18*lo0^2*(3*y)^2 := by
    have ht : T ≤ 18*hi0^2*y^2 := by have := h'.high; omega
    rw [mul_pow,mul_pow 3]
    calc
      _ = 2^2*(18*lo0^2*x^2) := by ring
      _ ≤ 2^2*(18*hi0^2*y^2) := Nat.mul_le_mul_left _ (h.low.trans ht)
      _ = 2^2*(18*hi0^2)*y^2 := by ring
      _ ≤ _ := by
        rw [← Nat.mul_assoc (18*lo0^2)]
        exact Nat.mul_le_mul_right _ (by decide +kernel)
  have hh := Nat.le_of_mul_le_mul_left hs (show 0 < 18*lo0^2 by decide +kernel)
  exact le_of_not_gt (fun hgt => hh.not_gt (Nat.pow_lt_pow_left hgt (by decide)))

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

theorem valid.stays {n x z q L H N : ℕ} (hw : valid q L H N)
    (hb : Band n z (grid q L H).L (grid q L H).H) (hx : Root n z supply9 x) (hn : ¬Covered n) :
    ∀ i ≤ N, Stays (grid q L H) i (x%(grid q L H).P i) := by
  let p := grid q L H
  intro i hi j hj
  let m := (grid q L H).P i/2^j
  have hj' : j ≤ 3 := hj
  obtain ⟨he,hp,hd,hs⟩ := hw.2.2.1 i (by omega) j (by omega)
  let a := rise q i-j
  let b := i
  change ¬(p.cut i j ≤ x%p.P i%m ∧ x%p.P i%m < (grid q L H).L)
  have hm : 2*m = 2^(a+1)*3^b := by change m = _ at he; rw [he,pow_succ]; ring
  have hc : Chain (2*m) := by rw [hm]; exact smooth _ _ (by omega)
  have h₂ : 2 ≤ 2*m := by have := hc.pos; omega
  have hsig : geom 2 (a+1)*geom 3 b ≤ ∑ d ∈ (2*m).divisors,d := by
    rw [hm,weight_eq]
  rw [Nat.mod_mod_of_dvd _ hp]
  rintro ⟨hl,hu⟩
  exact hn (window hb hx hc h₂ hd hsig hu (hs.trans (Nat.add_le_add_left (monotone _ _ hl) _)))

theorem grid_start {lo z R q L H N : ℕ} (h : valid q L H N) (hz : 0 < z)
    (hr : R ≤ 3*(z*(grid q L H).d))
    (hu : lo < (z*(grid q L H).P 0)) :
    ∃ k < 2^(grid q L H).bits, ∀ X : ℕ, lo ≤ X%(z*(grid q L H).P 0) → X%(z*(grid q L H).P 0) ≤ lo+R →
      Near (grid q L H).d 0 (X/z%(grid q L H).P 0) k := by
  let d := (grid q L H).d
  have hd : 0 < d := h.route.size
  have hp := Nat.mul_pos hz hd
  let i := lo/(z*d)
  have hi : i < 32768 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_left_comm 32768]
    exact hu.trans_le (Nat.mul_le_mul_left _ h.2.2.2.1.2.2)
  refine ⟨i+4,lt_of_lt_of_le (show i+4 < 32772 by omega)
    (show 32772 ≤ (2:ℕ)^17 by decide),?_⟩
  intro X h₁ h₂
  have ha : i*(z*d) ≤ lo := Nat.div_mul_le_self _ _
  have hb : lo < (i+1)*(z*d) := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have h₃ : i*d ≤ X%(z*(grid q L H).P 0)/z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    rw [Nat.mul_assoc,Nat.mul_comm d z]
    exact ha.trans h₁
  have h₄ : X%(z*(grid q L H).P 0)/z < (i+4)*d := by
    apply (Nat.div_lt_iff_lt_mul hz).mpr
    rw [Nat.mul_assoc,Nat.mul_comm d z,show i+4=i+1+3 by omega,Nat.add_mul (i+1)]
    change R ≤ 3*(z*d) at hr
    omega
  rw [Nat.mod_mul_right_div_self] at h₃ h₄
  refine ⟨h₄.le,?_⟩
  change (i+4)*d ≤ X/z%(grid q L H).P 0+4*d
  rw [add_mul]
  omega

end Hendecagonal.Sparse.Ninth

/-! # Control on a subinterval of an admissible scale -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

structure Part (T z L H : ℕ) : Prop where
  low : 18*L^2*z^2 ≤ T
  high : 1001*T ≤ 1000*(18*H^2*z^2)

def Tracks (T A B U c R : ℕ) : Prop :=
  ∀ lo : ℕ, ∃ ds : Finset ℤ, ds.card ≤ c ∧
    ∀ n X : ℕ, ∀ odd : Bool, Frame T n → polygonal (index odd X) ≡ n [MOD U] →
      lo ≤ X%A → X%A ≤ lo+R → changeAt X A B ∈ ds

theorem grid_tracks {T U z q L H N c R : ℕ} (hc : certified q L H N c) (hz : 0 < z)
    (he : ∃ a b : ℕ, z = 2*(2^a*3^b)) (hw : 2*R ≤ 3*(z*q))
    (hm : Part T (z*q) L H) (hd : z*supply9 ∣ U) :
    Tracks T (z*(grid q L H).P 0) (z*(grid q L H).P N) U c R := by
  intro lo
  let p := grid q L H
  by_cases hl : lo < z*p.P 0
  · have hR : R ≤ 3*(z*p.d) := by
      rw [show z*q = 2*(z*p.d) by
        rw [Nat.mul_left_comm]
        exact congrArg (z * ·) hc.1.2.2.2.1.2.1] at hw
      omega
    obtain ⟨k,hk,hs⟩ := grid_start hc.1 hz hR hl
    refine ⟨(fees p N k).image (fun t => (z:ℤ)*t),
      Finset.card_image_le.trans (hc.2 k hk),?_⟩
    intro n X odd hn hx h₁ h₂
    have align (l : ℕ) : 18*(l*q)^2*z^2 = 18*l^2*(z*q)^2 := by ring
    have hb : Band n z p.L p.H := by
      change Band n z (L*q) (H*q)
      refine ⟨he,?_,?_⟩
      · rw [align]
        exact hm.low.trans hn.low
      · rw [align]
        exact Nat.le_of_mul_le_mul_left (hn.high.trans hm.high) (by decide)
    have hroot : Root n z supply9 (X/z) := by
      refine ⟨odd,X%z,Nat.mod_lt _ hz,?_⟩
      rw [Nat.mod_add_div]
      exact hx.of_dvd hd
    have hop := follows hc.1.route (hc.1.stays hb hroot hn.miss) (Nat.zero_add N) (hs X h₁ h₂)
    exact Finset.mem_image.mpr ⟨_,hop,(change_scaled X (p.P 0) (p.P N) z).symm⟩
  · refine ⟨∅,by simp,?_⟩
    intro _ X _ _ _ h _
    have hp := (hc.1.route.periods 0 (by omega)).1
    exact False.elim (hl (h.trans_lt (Nat.mod_lt X (Nat.mul_pos hz hp))))

theorem use_grid {T U z L H N c : ℕ} (hc : certified coreq L H N c) (hz : 0 < z)
    (he : ∃ a b : ℕ, z = 2*(2^a*3^b)) (hf : Fits T (z*coreq))
    (hm : Part T (z*coreq) L H) (hd : z*supply9 ∣ U) :
    Tight T (z*(grid coreq L H).P 0) (z*(grid coreq L H).P N) U c := by
  intro R hr
  exact grid_tracks hc hz he (hr _ (Nat.mul_pos hz (by decide +kernel)) hf) hm hd

end Hendecagonal.Sparse.Ninth

/-! # Selecting a certified interval -/
namespace Hendecagonal.Sparse.Ninth

def compatible (L H r N c : ℕ) : Prop :=
  0 < r ∧ r ≤ 168 ∧ N ≤ r ∧ c^9 ≤ 2^(5*r) ∧
  period coreq N = (2^(168-r)*3^N)*unit0 ∧
  lo0*3^N ≤ L*2^r ∧ H*2^r ≤ hi0*3^N

instance (L H r N c : ℕ) : Decidable (compatible L H r N c) := by
  unfold compatible
  infer_instance

theorem next_floor {T z H L : ℕ} (ho : 1001*(18*L^2) ≤ 1000*(18*H^2))
    (hn : ¬1001*T ≤ 1000*(18*H^2*z^2)) : 18*L^2*z^2 ≤ T := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1001)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ ho).trans
  rw [mul_assoc]
  exact le_of_not_ge hn

theorem pick {T z : ℕ} (hf : Fits T z) :
    ∃ L H r N c : ℕ, Part T z L H ∧ compatible L H r N c ∧ certified coreq L H N c := by
  have hl6455 : 18*6455^2*z^2 ≤ T := hf.low
  by_cases hu6475 : 1001*T ≤ 1000*(18*6475^2*z^2)
  · exact ⟨6455,6475,149,94,2^83-2^81,⟨hl6455,hu6475⟩,by decide +kernel,band6455⟩
  have hl6471 := next_floor (L:=6471) (by decide +kernel) hu6475
  by_cases hu6487 : 1001*T ≤ 1000*(18*6487^2*z^2)
  · exact ⟨6471,6487,149,94,2^83-2^81,⟨hl6471,hu6487⟩,by decide +kernel,band6471⟩
  have hl6483 := next_floor (L:=6483) (by decide +kernel) hu6487
  by_cases hu6504 : 1001*T ≤ 1000*(18*6504^2*z^2)
  · exact ⟨6483,6504,168,106,2^93,⟨hl6483,hu6504⟩,by decide +kernel,band6483⟩
  have hl6500 := next_floor (L:=6500) (by decide +kernel) hu6504
  by_cases hu6521 : 1001*T ≤ 1000*(18*6521^2*z^2)
  · exact ⟨6500,6521,168,106,2^93,⟨hl6500,hu6521⟩,by decide +kernel,band6500⟩
  have hl6517 := next_floor (L:=6517) (by decide +kernel) hu6521
  by_cases hu6538 : 1001*T ≤ 1000*(18*6538^2*z^2)
  · exact ⟨6517,6538,168,106,2^93,⟨hl6517,hu6538⟩,by decide +kernel,band6517⟩
  have hl6534 := next_floor (L:=6534) (by decide +kernel) hu6538
  exact ⟨6534,6553,168,106,2^93,⟨hl6534,hf.high⟩,by decide +kernel,band6534⟩

end Hendecagonal.Sparse.Ninth

/-! # Trading 168 or 149 powers of two -/
namespace Hendecagonal.Sparse.Ninth

theorem move_fits {T a b L H N r : ℕ}
    (hr : r ≤ a) (hp : Part T (scale a b) L H)
    (hl : lo0*3^N ≤ L*2^r) (hu : H*2^r ≤ hi0*3^N) :
    Fits T (scale (a-r) (b+N)) := by
  obtain ⟨hx,hy⟩ := scaled_step b N hr
  have order {i j r s t : ℕ} (h : i*r ≤ j*s) :
      18*i^2*(r*t)^2 ≤ 18*j^2*(s*t)^2 := by
    calc
      _ = 18*(i*r)^2*t^2 := by ring
      _ ≤ 18*(j*s)^2*t^2 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
      _ = _ := by ring
  rw [hx]
  rw [hy] at hp
  exact ⟨(order hl).trans hp.low,hp.high.trans (Nat.mul_le_mul_left _ (order hu))⟩

theorem step9 {a b T : ℕ} (ha : 168 < a) (hf : Fits T (scale a b)) :
    ∃ r N c : ℕ, 0 < r ∧ r < a ∧ N ≤ r ∧ c^9 ≤ 2^(5*r) ∧
      Fits T (scale (a-r) (b+N)) ∧
      Tight T (span (scale a b)) (span (scale (a-r) (b+N))) (reserve a b) c := by
  obtain ⟨L,H,r,N,c,hp,h,ht⟩ := pick hf
  obtain ⟨hr,hr',hn,hc,he,hl,hu⟩ := h
  refine ⟨r,N,c,hr,by omega,hn,hc,move_fits (by omega) hp hl hu,?_⟩
  let t := scale (a-168) b
  have h₀ : scale a b = t*coreq := by
    rw [coreq,mul_comm t]
    exact (scaled_step b 0 ha.le).2
  have h₁ : scale (a-r) (b+N) = t*(2^(168-r)*3^N) := by
    unfold t
    rw [scale,scale,show a-r=a-168+(168-r) by omega,pow_add,pow_add 3 b]
    ring
  have h₂ : t*supply9 ∣ reserve a b := by
    unfold t
    rw [scale,supply9,mul_mul_mul_comm,← pow_add,← pow_add,reserve]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  rw [span,span,h₀,h₁,Nat.mul_assoc t,Nat.mul_assoc t,
    ← he,show coreq*unit0 = period coreq 0 by decide +kernel]
  rw [h₀] at hp hf
  exact use_grid ht (scale_pos _ _) (scale_even _ (by omega)) hf hp h₂

end Hendecagonal.Sparse.Ninth

/-! # Repeated exchanges and the total displacement -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

theorem descend9 {T a b : ℕ} (ha : 1 ≤ a) (hf : Fits T (scale a b)) :
    ∃ u v c : ℕ, 1 ≤ u ∧ u ≤ 168 ∧ u ≤ a ∧ u+v ≤ a+b ∧ Fits T (scale u v) ∧
      c^9 ≤ 2^(5*(a-u)) ∧ Tight T (span (scale a b)) (span (scale u v)) (reserve a b) c := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hs : a ≤ 168
    · exact ⟨a,b,1,ha,hs,le_rfl,le_rfl,hf,by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide),
        tight_id _ _ _⟩
    obtain ⟨r,N,c,hr,hr',hN,hc,hf',he⟩ := step9 (by omega) hf
    obtain ⟨u,v,e,hu,hu',hua,hv,hg,he',hk⟩ :=
      ih (a-r) (by omega) (b:=b+N) (by omega) hf'
    refine ⟨u,v,c*e,hu,hu',by omega,by omega,hg,?_,he.trans hk (reserve_step hr'.le hN)⟩
    rw [mul_pow]
    refine (Nat.mul_le_mul hc he').trans ?_
    rw [← pow_add,← Nat.mul_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end Hendecagonal.Sparse.Ninth

/-! # Reusing the short endpoint blocks -/
namespace Hendecagonal.Sparse.Ninth

set_option exponentiation.threshold 1024 in
theorem left_balance {p r W D : ℕ} (hd : 0 < D)
    (ha : W*r ≤ 2^84*D) (hp : p^12*r^5*D^7 ≤ 2^80*W^7) :
    p^9*r^4*D^5 ≤ 2^81*W^5 := by
  apply le_of_not_gt
  intro h
  have hh := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
  apply (Nat.mul_lt_mul_of_pos_right hh hd).not_ge
  calc
    _ = (p^12*r^5*D^7)^3*r := by ring
    _ ≤ (2^80*W^7)^3*r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp _)
    _ = 2^240*W^20*(W*r) := by ring
    _ ≤ 2^240*W^20*(2^84*D) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

set_option exponentiation.threshold 1024 in
theorem right_balance {f s E : ℕ} (he : E ≤ 2^182)
    (hf : f^12*s^12 ≤ 2^155*E^7) :
    f^9*s^9 ≤ 2^162*E^5 := by
  apply le_of_not_gt
  intro h
  apply (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge
  calc
    _ = (f^12*s^12)^3 := by ring
    _ ≤ (2^155*E^7)^3 := Nat.pow_le_pow_left hf _
    _ = 2^465*E*E^20 := by ring
    _ ≤ 2^648*E^20 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ he).trans (by decide +kernel))
    _ = _ := by ring

theorem left9 {T a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 52) (hf : Fits T (scale a b)) :
    ∃ i r c : ℕ, i ≤ a+104 ∧ span (scale a b) ≤ 2^i*r ∧ 2^i*r ≤ 2*span (scale a b) ∧
      c^9*r^4*(2^(a+14))^5 ≤ 2^81*(2^i)^5 ∧
      Tight T (2^i*r) (span (scale a b)) (reserve a b) c := by
  obtain ⟨i,r,c,hi,hl,hu,hc,h⟩ := extend_left ha hb hf
  refine ⟨i,r,c,hi,hl,hu,left_balance (by positivity) (hu.trans ?_) hc,of_controls h⟩
  rw [span,scale,unit0,pow_add 2 a]
  calc
    _ = (2*3^b)*(2^a*2^14) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 3) hb)).trans (by decide +kernel))

theorem right9 {T u v : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 168) (hf : Fits T (scale u v)) :
    ∃ j s c : ℕ, j ≤ u+v+61 ∧ 4096 ∣ s ∧ (∃ y, 0 < y ∧ Fits T y ∧ span y ≤ s*3^j) ∧
      c^9*s^9 ≤ 2^162*(2^(u+14))^5 ∧
      Tight T (span (scale u v)) (s*3^j) (reserve u v) c := by
  obtain ⟨a,b,e,ha,ha',hau,hb,hf',he,h⟩ := descend hu hf
  obtain ⟨j,s,f,hj,hs,hl,hc,h'⟩ := extend_right ha ha' hf'
  have hd : reserve a b ∣ reserve u v := Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  refine ⟨j,s,e*f,by omega,hs,?_,?_,of_controls (h.trans h' hd)⟩
  · exact ⟨_,scale_pos a b,hf',hl⟩
  · apply right_balance (Nat.pow_le_pow_right (by decide) (by omega))
    rw [mul_pow,mul_assoc]
    refine (Nat.mul_le_mul he hc).trans ?_
    rw [mul_left_comm _ (2^155),← pow_mul,← pow_mul,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end Hendecagonal.Sparse.Ninth

/-!
# Encoding the paths from a known small interval

Index a change in the finite set for the starting interval. Equal
indices force equal changes as soon as the starting interval is known.
-/
namespace Hendecagonal.Sparse.Ninth

noncomputable def serial (s : Finset ℤ) (x : ℤ) : ℕ :=
  if h : x ∈ s then (s.equivFin ⟨x,h⟩).val else 0

theorem serial_lt {s : Finset ℤ} {x : ℤ} (h : x ∈ s) : serial s x < s.card := by
  rw [serial,dif_pos h]
  exact Fin.isLt _

theorem serial_inj {s : Finset ℤ} {x y : ℤ} (hx : x ∈ s) (hy : y ∈ s)
    (he : serial s x = serial s y) : x=y := by
  rw [serial,serial,dif_pos hx,dif_pos hy] at he
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext he))

-- The last quotient need only be stored modulo m if its numerator
-- is already known modulo V and lies in an interval shorter than mV.
theorem short_div {V m a b : ℕ} (hr : a ≡ b [MOD V]) (hq : a/V ≡ b/V [MOD m])
    (hl : a < b + m*V) (hu : b < a + m*V) : a=b := by
  have he : a ≡ b [MOD m*V] := by
    have hm := (hq.mul_right' V).add_left (a%V)
    change a%V=b%V at hr
    rw [Nat.mul_comm (a/V) V,Nat.mul_comm (b/V) V,Nat.mod_add_div,hr,Nat.mod_add_div] at hm
    exact hm
  rcases le_total a b with h|h
  · have hd := (Nat.modEq_iff_dvd' h).mp he
    exact le_antisymm h (by
      by_contra! h'
      have := Nat.le_of_dvd (by omega : 0 < b-a) hd
      omega)
  · have hd := (Nat.modEq_iff_dvd' h).mp he.symm
    exact le_antisymm (by
      by_contra! h'
      have := Nat.le_of_dvd (by omega : 0 < a-b) hd
      omega) h

def floorX (A R X : ℕ) := X%A/R*R

def floorY (A R X Y : ℕ) := early A X Y-(floorX A R X+R)

theorem in_cells {A R X Y : ℕ} (hp : 0 < R) :
    (floorX A R X ≤ X%A ∧ X%A ≤ floorX A R X + R) ∧
    (floorY A R X Y ≤ Y%A ∧ Y%A ≤ floorY A R X Y + R) := by
  have ht := Nat.mod_add_div (X%A) R
  have hs := Nat.mod_lt (X%A) hp
  rw [Nat.mul_comm R] at ht
  unfold floorY early floorX
  omega

noncomputable def compact (ds : ℕ → Finset ℤ) (T A B W V R m n X Y : ℕ) :=
  (X%A/R, early A X Y/W,serial (ds (floorX A R X)) (changeAt X A B),
    serial (ds (floorY A R X Y)) (changeAt Y A B),
    late B X Y/V%m,(n-T)/(W*V))

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse.Ninth

def recorded (ds : ℕ → Finset ℤ) (A B R X Y : ℕ) : Prop :=
  changeAt X A B ∈ ds (floorX A R X) ∧ changeAt Y A B ∈ ds (floorY A R X Y)

theorem uncompact {ds : ℕ → Finset ℤ} {T U A B W V R m n X Y n' X' Y' : ℕ}
    (hw : W ∣ A) (hv : V ∣ B) (hb : 0 < B) (h₉ : W.Coprime 9) (hc₂ : V.Coprime 2)
    (hr : 0 < R) (hlen : 2*R < m*V)
    (hp : Pair U W V n X Y) (hp' : Pair U W V n' X' Y')
    (hrec : recorded ds A B R X Y) (hrec' : recorded ds A B R X' Y')
    (he : compact ds T A B W V R m n X Y = compact ds T A B W V R m n' X' Y') :
    label T A B W V n X Y = label T A B W V n' X' Y' := by
  simp only [compact,Prod.mk.injEq] at he
  obtain ⟨hi,ha,hx,hy,hl,ht⟩ := he
  have hearly := recover_div ha (Nat.ModEq.cancel_left_of_coprime h₉ (Nat.ModEq.add_right_cancel
    (Nat.ModEq.refl 1) ((hp.early_mod hw).trans (hp'.early_mod hw).symm)))
  have hX : floorX A R X = floorX A R X' := congrArg (· * R) hi
  have hY : floorY A R X Y = floorY A R X' Y' := by rw [floorY,floorY,hearly,hX]
  obtain ⟨ha₁,ha₂⟩ := hrec
  rw [hX] at hx ha₁
  rw [hY] at hy ha₂
  have dx := serial_inj ha₁ hrec'.1 hx
  have dy := serial_inj ha₂ hrec'.2 hy
  have hlate : late B X Y = late B X' Y' := by
    have hm := Nat.ModEq.cancel_left_of_coprime hc₂
      ((hp.late_mod hv hb).trans (hp'.late_mod hv hb).symm)
    obtain ⟨hx₁,hy₁⟩ := in_cells (A:=A) (X:=X) (Y:=Y) hr
    obtain ⟨hx₂,hy₂⟩ := in_cells (A:=A) (X:=X') (Y:=Y') hr
    rw [hX] at hx₁
    rw [hY] at hy₁
    have hu := Nat.mod_lt Y hb
    have hu' := Nat.mod_lt Y' hb
    unfold changeAt at dx dy
    apply short_div (m:=m) hm hl <;> unfold late <;> omega
  simp only [label,Prod.mk.injEq]
  exact ⟨dx,dy,ha,congrArg (· / V) hlate,ht⟩

end Hendecagonal.Sparse.Ninth

/-! # The saving from correlated starting positions -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

theorem compact_count {a b A B T V W r s c R : ℕ} {ns : Finset ℕ}
    (hw : W ∣ 2^a) (hv : V ∣ 3^b) (hw' : 0 < W) (hv' : 0 < V)
    (hA : 0 < A) (hB : 0 < B) (ha : A = W*r) (hb : B = s*V)
    (hs : 4096 ∣ s) (hr : 0 < R) (hu : A ≤ 32768*R) (hl : 8192*R < B)
    (hc : Tracks T A B (2^a*3^b) c R)
    (ht : ∀ n ∈ ns, Frame T n ∧ 256*(n-T) < A*B) :
    16*ns.card ≤ ((r*s)*c)^2 := by
  choose X Y hxy using fun n => find_pair a b n hw hv
  choose ds hd he using hc
  have hWV : W.Coprime V := ((Nat.Coprime.pow a b (by decide :
    Nat.Coprime 2 3)).of_dvd_right hv).of_dvd_left hw
  have h₉ : W.Coprime 9 := (Nat.Coprime.pow_left a (by decide :
    Nat.Coprime 2 9)).of_dvd_left hw
  have h₂ : V.Coprime 2 := (Nat.Coprime.pow_left b (by decide :
    Nat.Coprime 3 2)).of_dvd_left hv
  have hwA : W ∣ A := by rw [ha]; exact dvd_mul_right _ _
  have hvB : V ∣ B := by rw [hb]; exact dvd_mul_left _ _
  obtain ⟨m,hm⟩ := hs
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 4096*m by
    rw [← hm]; exact Nat.pos_of_mul_pos_right (hb ▸ hB : 0 < s*V))
  have hlen : 2*R < m*V := by
    rw [hb,hm,Nat.mul_assoc] at hl
    omega
  have hrec (n : ℕ) (hn : n ∈ ns) : recorded ds A B R (X n) (Y n) := by
    obtain ⟨hx,hy⟩ := in_cells (A:=A) (X:=X n) (Y:=Y n) hr
    exact ⟨he _ n _ false (ht n hn).1 (hxy n).first hx.1 hx.2,
      he _ n _ true (ht n hn).1 (hxy n).second hy.1 hy.2⟩
  generalize hbins : 32768 = bins at hu
  let box := Finset.range bins ×ˢ Finset.range (2*r) ×ˢ Finset.range c ×ˢ Finset.range c ×ˢ
    Finset.range m ×ˢ Finset.range (r*(16*m))
  have hcard : 16*box.card = ((r*s)*c)^2 := by
    simp only [box,Finset.card_product,Finset.card_range]
    rw [hm,← hbins]
    ring
  rw [← hcard]
  apply Nat.mul_le_mul_left
  refine Finset.card_le_card_of_injOn
    (fun n => compact ds T A B W V R m n (X n) (Y n)) ?_ ?_
  · intro n hn
    have hs' := (ht n hn).2
    simp only [compact,Finset.mem_coe,box,Finset.mem_product,Finset.mem_range]
    refine ⟨(Nat.div_lt_iff_lt_mul hr).mpr ((Nat.mod_lt _ hA).trans_le hu),
      (Nat.div_lt_iff_lt_mul hw').mpr ?_,
      (serial_lt (hrec n hn).1).trans_le (hd _),(serial_lt (hrec n hn).2).trans_le (hd _),
      Nat.mod_lt _ hm',(Nat.div_lt_iff_lt_mul (Nat.mul_pos hw' hv')).mpr ?_⟩
    · unfold early
      have hx := Nat.mod_lt (X n) hA
      have hy := Nat.mod_lt (Y n) hA
      rw [Nat.mul_assoc,Nat.mul_comm r,← ha]
      omega
    · rw [show A*B = 256*(r*(16*m)*(W*V)) by rw [ha,hb,hm]; ring] at hs'
      omega
  · intro n hn l hm'' eq
    have he' := uncompact hwA hvB hB h₉ h₂ hr hlen (hxy n) (hxy l)
      (hrec n hn) (hrec l hm'') eq
    exact label_inj hwA hvB hB hWV (Nat.mul_dvd_mul hw hv) h₉ h₂
      (ht n hn).1.low (ht l hm'').1.low (hxy n) (hxy l) he'

end Hendecagonal.Sparse.Ninth

/-! # The exponent 5/9 in an admissible interval -/
namespace Hendecagonal.Sparse.Ninth

def volume9 : ℕ := 25*10^14

set_option exponentiation.threshold 1024 in
theorem combined9 {p c f W r s D E : ℕ} (hd : 0 < D) (he : 0 < E)
    (hp : p^9*r^4*D^5 ≤ 2^81*W^5) (hc : c^9*E^5 ≤ D^5)
    (hf : f^9*s^9 ≤ 2^162*E^5) :
    ((r*s)*(p*c*f))^9 ≤ 2^243*(W*r)^5 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^5*E^5 by positivity)
  calc
    _ = (p^9*r^4*D^5)*(c^9*E^5)*(f^9*s^9)*r^5 := by ring
    _ ≤ (2^81*W^5)*D^5*(2^162*E^5)*r^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hp hc) hf)
    _ = _ := by ring

set_option exponentiation.threshold 1024 in
theorem compensate9 {A k n T : ℕ} (hn : 16*n ≤ k^2) (hk : k^9 ≤ 2^244*A^5)
    (ha : A^2 ≤ 2*T) :
    n^9 ≤ volume9^9*T^5 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (16:ℕ)^9 by decide)
  rw [← mul_pow,← mul_assoc]
  calc
    _ ≤ (k^2)^9 := Nat.pow_le_pow_left hn _
    _ = (k^9)^2 := by ring
    _ ≤ (2^244*A^5)^2 := Nat.pow_le_pow_left hk _
    _ = 2^488*(A^2)^5 := by ring
    _ ≤ 2^488*(2*T)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 5)
    _ = (2^488*2^5)*T^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse.Ninth

theorem large9 {T a b : ℕ} (ht : 0 < T) (ha : 1 ≤ a) (hb : b ≤ 52)
    (hf : Fits T (scale a b)) {ns : Finset ℕ} (hn : ∀ n ∈ ns, Frame T n) :
    ns.card^9 ≤ volume9^9*T^5 := by
  obtain ⟨i,r,p,hi,ha₁,ha₂,hp,hp'⟩ := left9 ha hb hf
  obtain ⟨u,v,c,hu,hu',ha',hv,hg,hc,hc'⟩ := descend9 ha hf
  obtain ⟨j,s,f,hj,hs,⟨y,hy,hg',hb₁⟩,hh,hh'⟩ := right9 hu hu' hg
  have hd : reserve u v ∣ reserve a b := Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  have h := (hp'.trans hc' (dvd_refl _)).trans hh' hd
  have hA := (span_pos a b).trans_le ha₁
  have hB := (Nat.mul_pos hy (show 0 < unit0 by decide +kernel)).trans_le hb₁
  let z := scale a b
  have hz : 0 < z := scale_pos _ _
  have hR : Narrow T z := fun _ _ h' => scales_close hf h'
  have hl : 8192*z < s*3^j := by
    have hne : 2*z ≤ 3*y := scales_close hf hg'
    change y*unit0 ≤ _ at hb₁
    rw [show unit0=16384 by decide +kernel] at hb₁
    omega
  have hu : 2^i*r ≤ 32768*z := by
    refine ha₂.trans ?_
    rw [span,Nat.mul_left_comm 2,show 2*unit0=32768 by decide +kernel]
    exact (Nat.mul_comm _ _).le
  have hcard : 16*ns.card ≤ ((r*s)*(p*c*f))^2 := by
    refine compact_count (a:=a+104) (b:=a+b+61) (T:=T) (Nat.pow_dvd_pow _ hi)
      (Nat.pow_dvd_pow _ (by omega)) (by positivity) (by positivity) hA hB rfl rfl
      hs hz hu hl (h z hR) ?_
    exact fun n ht' => ⟨hn n ht',frame_bound hf hg' ha₁ hb₁ ht (hn n ht')⟩
  refine compensate9 (A:=2^i*r) hcard ?_ ?_
  · have he : c^9*(2^(u+14))^5 ≤ (2^(a+14))^5 :=
      (Nat.mul_le_mul_right _ hc).trans (by
        rw [← pow_mul,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    exact (combined9 (by positivity) (by positivity) hp he hh).trans
      (Nat.mul_le_mul_right _ (by decide))
  · refine (Nat.pow_le_pow_left ha₂ 2).trans (le_trans ?_ (Nat.mul_le_mul_left _ hf.low))
    rw [span,Nat.mul_comm (scale a b),← mul_assoc,mul_pow]
    simp only [← mul_assoc]
    exact Nat.mul_le_mul_right _ (show (2*unit0)^2 ≤ 2*18*lo0^2 by decide +kernel)

end Hendecagonal.Sparse.Ninth

/-! # The range before the 53 starting scales are available -/
namespace Hendecagonal.Sparse.Ninth

def middle := 18*3260^2*(2^56)^2

theorem mid_scale {T : ℕ} (ht : middle ≤ T) (hu : T < floorSize) :
    ∃ u : ℕ, 56 ≤ u ∧ u ≤ 83 ∧ Part T (2^u) 3260 6553 := by
  have hp : 0 < middle := by decide +kernel
  have h := (Nat.one_le_div_iff hp).mpr ht
  let j := Nat.log 4 (T/middle)
  have hl : 4^j*middle ≤ T :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self _ (by omega))
  have hh : T < 4^(j+1)*middle :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _)
  have he : 18*3260^2*(2^(56+j))^2 = 4^j*middle := by
    rw [pow_add,mul_pow,← Nat.mul_assoc,mul_comm _ ((2^j)^2),
      ← pow_mul 2 j 2,mul_comm j 2,pow_mul]
    rfl
  rw [← he] at hl
  refine ⟨56+j,by omega,?_,hl,?_⟩
  · by_contra! h'
    have hx : floorSize ≤ 18*3260^2*(2^84)^2 := by decide +kernel
    exact hu.not_ge (hx.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide) h') 2)).trans hl))
  · rw [pow_succ',Nat.mul_assoc,← he] at hh
    refine (Nat.mul_le_mul_left _ hh.le).trans ?_
    simp only [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide +kernel)

theorem mid_pick {T z : ℕ} (hf : Part T z 3260 6553) :
    ∃ L H, Part T z L H ∧ certified midq L H 35 (2^39) := by
  have hl3260 := hf.low
  by_cases hu3600 : 1001*T ≤ 1000*(18*3600^2*z^2)
  · exact ⟨3260,3600,⟨hl3260,hu3600⟩,band3260⟩
  have hl3598 := next_floor (L:=3598) (by decide +kernel) hu3600
  by_cases hu3970 : 1001*T ≤ 1000*(18*3970^2*z^2)
  · exact ⟨3598,3970,⟨hl3598,hu3970⟩,band3598⟩
  have hl3967 := next_floor (L:=3967) (by decide +kernel) hu3970
  by_cases hu4400 : 1001*T ≤ 1000*(18*4400^2*z^2)
  · exact ⟨3967,4400,⟨hl3967,hu4400⟩,band3967⟩
  have hl4397 := next_floor (L:=4397) (by decide +kernel) hu4400
  by_cases hu4850 : 1001*T ≤ 1000*(18*4850^2*z^2)
  · exact ⟨4397,4850,⟨hl4397,hu4850⟩,band4397⟩
  have hl4847 := next_floor (L:=4847) (by decide +kernel) hu4850
  by_cases hu5400 : 1001*T ≤ 1000*(18*5400^2*z^2)
  · exact ⟨4847,5400,⟨hl4847,hu5400⟩,band4847⟩
  have hl5397 := next_floor (L:=5397) (by decide +kernel) hu5400
  by_cases hu5960 : 1001*T ≤ 1000*(18*5960^2*z^2)
  · exact ⟨5397,5960,⟨hl5397,hu5960⟩,band5397⟩
  have hl5957 := next_floor (L:=5957) (by decide +kernel) hu5960
  exact ⟨5957,6553,⟨hl5957,hf.high⟩,band5957⟩

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse.Ninth

theorem mid_tracks {u T : ℕ} (hl : 56 ≤ u) (hf : Part T (2^u) 3260 6553) :
    Tracks T (2^(u+14)) (2^(u-55+14)*3^35)
      (2^(u-55+182)*3^106) (2^39) (2^u) := by
  let z := 2^(u-55)
  have he : 2^u = z*midq := by
    unfold z midq
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  have h₁ : 2^(u+14) = z*period midq 0 := by
    rw [pow_add,he,mul_assoc]
    exact congrArg (z * ·) (by decide +kernel)
  have h₂ : 2^(u-55+14)*3^35 = z*period midq 35 := by
    rw [pow_add,mul_assoc]
    exact congrArg (z * ·) (by decide +kernel)
  have h₃ : z*supply9 ∣ 2^(u-55+182)*3^106 := by
    rw [supply9,pow_add,mul_assoc]
  have hz : ∃ a b : ℕ, z = 2*(2^a*3^b) := by
    refine ⟨u-55-1,0,?_⟩
    rw [pow_zero,mul_one,← pow_succ',Nat.sub_add_cancel (by omega)]
  obtain ⟨L,H,hm,hc⟩ := mid_pick hf
  rw [he] at hm
  rw [h₁,h₂]
  exact grid_tracks hc (by unfold z; positivity) hz (by rw [← he]; omega) hm h₃

theorem mid9 {T : ℕ} (ht : middle ≤ T) (hu : T < floorSize)
    {ns : Finset ℕ} (hn : ∀ n ∈ ns, Frame T n) :
    ns.card^9 ≤ volume9^9*T^5 := by
  obtain ⟨u,hl,hu',hf⟩ := mid_scale ht hu
  let R := 2^u
  let A := 2^(u+14)
  let s := 2^(u-55+14)
  let B := s*3^35
  have hr : 0 < R := by unfold R; positivity
  have ha : A = R*unit0 := by unfold A R unit0; rw [pow_add]
  have hb : A ≤ B := by
    have he : A = s*2^55 := by
      unfold A s
      rw [← pow_add]
      congr 1
      omega
    rw [he]
    exact Nat.mul_le_mul_left _ (show (2:ℕ)^55 ≤ 3^35 by decide +kernel)
  have ha' : 0 < A := by unfold A; positivity
  have hb' := ha'.trans_le hb
  have hbin : A ≤ 32768*R ∧ 8192*R < B := by
    rw [ha,unit0,Nat.mul_comm] at hb ⊢
    omega
  have ht' : T ≤ 3*(A*B) := by
    have hm : T ≤ 18*6553^2*R^2 := by
      have := hf.high
      unfold R
      omega
    calc
      _ ≤ 18*6553^2*R^2 := hm
      _ ≤ 3*unit0^2*R^2 := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = 3*(A*A) := by rw [ha]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
  have card : 16*ns.card ≤ ((1*s)*2^39)^2 := by
    refine compact_count (a:=u-55+182) (b:=106) (W:=A) (V:=3^35) (T:=T)
      (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by decide))
      ha' (by positivity) ha' hb' (by rw [mul_one]) rfl
      (Nat.pow_dvd_pow 2 (by omega : 12 ≤ u-55+14)) hr hbin.1 hbin.2
      (mid_tracks hl hf) ?_
    intro n hm
    have := (hn n hm).high
    have : 0 < T := (show 0 < middle by decide +kernel).trans_le ht
    exact ⟨hn n hm,by omega⟩
  refine compensate9 (A:=A) card ?_ ?_
  · unfold s A
    rw [one_mul,← pow_add,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul_left 2 hf.low)
    rw [ha,mul_pow,mul_comm (R^2),← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (show unit0^2 ≤ 2*(18*3260^2) by decide +kernel)

end Hendecagonal.Sparse.Ninth

/-! # A power saving for the number of exceptions -/
namespace Hendecagonal.Sparse.Ninth
open OMA.S_oeis_a373615

def constant9 := 2000*volume9

theorem constant9_value : constant9 = 5*10^18 := by decide +kernel

theorem small9 {X : ℕ} {ns : Finset ℕ} (hu : X ≤ 11*middle/10)
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬Covered n) :
    ns.card^9 ≤ constant9^9*X^5 := by
  have h : ns ⊆ Finset.Icc 1 X := by
    intro n hn
    obtain ⟨hp,hl,_⟩ := hs n hn
    exact Finset.mem_Icc.mpr ⟨hp,hl⟩
  have hc : ns.card ≤ X :=
    (Finset.card_le_card h).trans (by rw [Nat.card_Icc]; omega)
  have hp : X^4 ≤ constant9^9 := (Nat.pow_le_pow_left hu _).trans (by decide +kernel)
  refine (Nat.pow_le_pow_left hc 9).trans ?_
  rw [show X^9=X^4*X^5 by ring]
  exact Nat.mul_le_mul_right _ hp

theorem assemble9 {a b m X Y : ℕ} (hm : m = a+b) (hy : 1001*Y ≤ 1000*X)
    (hl : a^9 ≤ constant9^9*Y^5) (hu : b^9 ≤ volume9^9*X^5) :
    m^9 ≤ constant9^9*X^5 := by
  by_cases h : m ≤ 2000*b
  · exact (Nat.pow_le_pow_left h 9).trans (by
      rw [mul_pow,constant9,mul_pow,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hu)
  have h₁ : 1999*m ≤ 2000*a := by omega
  have h₂ : 2000^9*1000^5 ≤ (1999:ℕ)^9*1001^5 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 1999^9*1001^5 by positivity)
  calc
    m^9*(1999^9*1001^5) = (1999*m)^9*1001^5 := by rw [mul_pow]; ring
    _ ≤ (2000*a)^9*1001^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 9)
    _ = a^9*(2000^9*1001^5) := by rw [mul_pow]; ring
    _ ≤ (constant9^9*Y^5)*(2000^9*1001^5) := Nat.mul_le_mul_right _ hl
    _ = constant9^9*2000^9*(1001*Y)^5 := by rw [mul_pow]; ring
    _ ≤ constant9^9*2000^9*(1000*X)^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 5)
    _ = (constant9^9*X^5)*(2000^9*1000^5) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem frame9 {T : ℕ} (ht : middle ≤ T) {ns : Finset ℕ}
    (hn : ∀ n ∈ ns, Frame T n) : ns.card^9 ≤ volume9^9*T^5 := by
  by_cases hu : T < floorSize
  · exact mid9 ht hu hn
  obtain ⟨a,b,ha,hb,hf⟩ := take_scale (le_of_not_gt hu)
  exact large9 ((show 0 < middle by decide +kernel).trans_le ht) ha hb hf hn

theorem chain9 {X : ℕ} {ns : Finset ℕ}
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬Covered n) :
    ns.card^9 ≤ constant9^9*X^5 := by
  induction X using Nat.strong_induction_on generalizing ns with
  | h X ih =>
    by_cases h : X=0
    · have he : ns = ∅ := Finset.eq_empty_of_forall_notMem (fun n hn => by
        obtain ⟨ha,hb,_⟩ := hs n hn
        omega)
      simp [he]
    let Y := 1000*X/1001
    by_cases hu : Y+1 < middle
    · exact small9 (by unfold Y at hu; omega) hs
    have hbase := le_of_not_gt hu
    let lo := ns.filter (fun n => n ≤ Y)
    let hi := ns.filter (fun n => ¬n ≤ Y)
    have h₁ : Y < X := by unfold Y; omega
    have h₂ : (lo.card)^9 ≤ constant9^9*Y^5 := by
      refine ih Y h₁ ?_
      intro n hn
      obtain ⟨hn,hny⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n hn).1,hny,(hs n hn).2.2⟩
    have h₃ : (hi.card)^9 ≤ volume9^9*X^5 := by
      have hu : ∀ n ∈ hi, Frame (Y+1) n := by
        intro n hn
        obtain ⟨hn,hny⟩ := Finset.mem_filter.mp hn
        obtain ⟨_,hx,bad⟩ := hs n hn
        exact ⟨by omega,by unfold Y; omega,bad⟩
      exact (frame9 hbase hu).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
    have h₄ : ns.card = lo.card + hi.card :=
      (Finset.card_filter_add_card_filter_not (fun n => n ≤ Y)).symm
    exact assemble9 h₄ (by unfold Y; omega) h₂ h₃

/-- Any collection of positive exceptions at most X has size O(X^(5/9)). -/
theorem power9 {X : ℕ} {ns : Finset ℕ}
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬IsRepresentable n) :
    ns.card^9 ≤ constant9^9*X^5 := by
  apply chain9
  intro n hn
  obtain ⟨hp,hx,hm⟩ := hs n hn
  exact ⟨hp,hx,fun h => hm (HendecagonalTable.represented h)⟩

theorem exceptions9 (X : ℕ) : (exceptional X).card^9 ≤ constant9^9*X^5 := by
  classical
  apply power9
  intro n hn
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hn
  exact ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,hb⟩

end Hendecagonal.Sparse.Ninth

namespace Hendecagonal.Sparse

/-- Uniform real estimate with the smaller exponent. -/
theorem five_ninths (X : ℕ) :
    ((exceptional X).card : ℝ) ≤ 5*10^18*(X:ℝ)^((5:ℝ)/9) := by
  refine le_of_pow_le_pow_left₀ (n:=9) (by decide) (by positivity) ?_
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (5:ℝ)/9 * ↑(9:ℕ) = ↑(5:ℕ) by norm_num,Real.rpow_natCast]
  have h := Ninth.exceptions9 X
  rw [Ninth.constant9_value] at h
  exact_mod_cast h

/-- A concrete density bound. At most one in a million positive
integers up to X can be exceptions once X reaches 10^56. -/
theorem one_in_a_million {X : ℕ} (h : 10^56 ≤ X) :
    10^6*(exceptional X).card ≤ X := by
  have hx : (10^6)^9*Ninth.constant9^9 ≤ X^4 :=
    le_trans (by decide +kernel) (Nat.pow_le_pow_left h 4)
  apply le_of_not_gt
  intro hg
  apply (Nat.pow_lt_pow_left hg (by decide : 9 ≠ 0)).not_ge
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (Ninth.exceptions9 X)).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hx).trans (by rw [← pow_add])

end Hendecagonal.Sparse
