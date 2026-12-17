import Count

/-!
# Quantitative sparsity of the exceptional set for A373615

For every positive X the number of positive integers at most X which
cannot be written as a practical number plus an ordinary 11-gonal
number is at most 10^23 * X^(7/12).

See power_saving for arbitrary finite sets, exceptional_bound for the
initial interval, quantitative for the numerical bound and density_zero for the
limit. The practical-product and window lemmas are in Hendecagonal.
The initial estimate uses the exact residue count in Count.
-/

/-!
# Counting bad smooth remainders for the 11-gonal problem

The array at one layer is stored as base 2^w digits of a natural
number. We use an upper bound on each digit to keep them separate.
-/
namespace Hendecagonal.Sparse

def cell (w v i : ℕ) := (v >>> (i*w)) % 2^w

theorem cell_bit (w v i j : ℕ) :
    (cell w v i).testBit j = (decide (j < w) && v.testBit (i*w+j)) := by
  rw [cell,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem cell_right (w v d i : ℕ) :
    cell w (v >>> (d*w)) i = cell w v (i+d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cell_bit,cell_bit,Nat.testBit_shiftRight,add_mul]
  congr 2
  omega

theorem cell_left (w v d i : ℕ) (hd : d ≤ i) :
    cell w (v <<< (d*w)) i = cell w v (i-d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have h : d*w ≤ i*w := Nat.mul_le_mul_right w hd
  rw [cell_bit,cell_bit,Nat.testBit_shiftLeft,decide_eq_true (show i*w+j ≥ d*w by omega),Bool.true_and,
    Nat.sub_mul,show i*w+j-d*w=i*w-d*w+j by omega]

theorem cell_left_zero (w v d i : ℕ) (hd : i < d) :
    cell w (v <<< (d*w)) i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cell_bit,Nat.testBit_shiftLeft,Nat.zero_testBit]
  have h := Nat.mul_le_mul_right w hd
  rw [Nat.succ_mul] at h
  by_cases hj : j < w
  · rw [decide_eq_false (show ¬i*w+j ≥ d*w by omega)]
    simp
  · simp [hj]

theorem cell_and (w u v i : ℕ) :
    cell w (u &&& v) i = cell w u i &&& cell w v i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [cell_bit,Nat.testBit_and]
  cases decide (j < w) <;> simp

theorem cell_keep {w v i m : ℕ} (hm : ∀ j < w, m.testBit (i*w+j) = true) :
    cell w (v &&& m) i = cell w v i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cell_bit,cell_bit,Nat.testBit_and]
  by_cases h : j < w
  · rw [hm j h,Bool.and_true]
  · simp [h]

theorem cell_add {w a b i : ℕ} (hl : cell w a i + cell w b i + 1 < 2^w) :
    cell w a i + cell w b i ≤ cell w (a+b) i ∧
    cell w (a+b) i ≤ cell w a i + cell w b i + 1 := by
  unfold cell at *
  simp only [Nat.shiftRight_eq_div_pow] at *
  generalize ha : a / 2^(i*w) % 2^w = x at hl ⊢
  generalize hb : b / 2^(i*w) % 2^w = y at hl ⊢
  have hx (e : ℕ) (he : e ≤ 1) :
      (a / 2^(i*w) + b / 2^(i*w) + e) % 2^w = x+y+e := by
    rw [Nat.add_mod (_+_), Nat.add_mod (a/_),ha,hb,Nat.mod_eq_of_lt (show x+y < 2^w by omega),
      Nat.mod_eq_of_lt (show e < 2^w by omega),Nat.mod_eq_of_lt (by omega)]
  rw [Nat.add_div (show 0 < 2^(i*w) by positivity),hx _ (by split <;> omega)]
  split <;> omega

theorem bit_one (i : ℕ) : (1 : ℕ).testBit i = decide (i=0) := by
  simpa only [pow_zero,eq_comm (a:=0)] using (Nat.testBit_two_pow (n:=0) (m:=i))

def ones (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let u := ones w k
           u ||| (u <<< ((2^k)*w))

theorem ones_bit {w : ℕ} (k a : ℕ) :
    (ones w k).testBit a = true ↔ ∃ i < 2^k, a=i*w := by
  induction k generalizing a with
  | zero =>
    rw [ones,bit_one]
    simp
  | succ k ih =>
    rw [ones,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih,pow_succ]
    constructor
    · rintro (⟨i,hi,rfl⟩ | ⟨h,⟨i,hi,ha⟩⟩)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨2^k+i,by omega,by rw [add_mul]; omega⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases hl : i < 2^k
      · exact Or.inl ⟨i,hl,rfl⟩
      · exact Or.inr ⟨Nat.mul_le_mul_right w (by omega),
          i-2^k,by omega,(Nat.sub_mul ..).symm⟩

theorem cell_ones {w : ℕ} (hw : 0 < w) (k i : ℕ) :
    cell w (ones w k) i = if i < 2^k then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cell_bit]
  by_cases hj : j < w
  · rw [decide_eq_true hj,Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [ones_bit]
    constructor
    · rintro ⟨t,ht,he⟩
      have ht' : t = i := by
        rcases lt_trichotomy t i with h|h|h
        · have := Nat.mul_le_mul_right w h
          rw [Nat.succ_mul] at this
          omega
        · exact h
        · have := Nat.mul_le_mul_right w h
          rw [Nat.succ_mul] at this
          omega
      subst t
      simp [ht,show j = 0 by omega]
    · split
      · rename_i hi
        simp only [bit_one,decide_eq_true_eq]
        intro h
        exact ⟨i,hi,by omega⟩
      · simp
  · simp [hj]; split <;> simp [bit_one,show j ≠ 0 by omega]

-- Fold all cells in each half onto their mates using bitwise OR.
def collapse (w : ℕ) : ℕ → ℕ → ℕ
  | 0,v => v % 2^w
  | k+1,v => collapse w k (v ||| (v >>> ((2^k)*w)))

theorem collapse_ge {w k i v : ℕ} (hi : i < 2^k) :
    cell w v i ≤ collapse w k v := by
  induction k generalizing v i with
  | zero =>
    have : i=0 := by simpa using hi
    simp [this,cell,collapse]
  | succ k ih =>
    rw [collapse]
    rw [pow_succ] at hi
    have ors (j : ℕ) : cell w (v ||| (v >>> ((2^k)*w))) j =
        cell w v j ||| cell w v (j+2^k) := by
      rw [← cell_right]
      apply Nat.eq_of_testBit_eq
      intro t
      simp only [cell_bit,Nat.testBit_or]
      cases decide (t < w) <;> simp
    by_cases h : i < 2^k
    · refine le_trans ?_ (ih (v:=v ||| (v >>> ((2^k)*w))) h)
      rw [ors]
      exact Nat.left_le_or
    · refine le_trans ?_ (ih (v:=v ||| (v >>> ((2^k)*w)))
        (show i-2^k < 2^k by omega))
      rw [ors,Nat.sub_add_cancel (by omega)]
      exact Nat.right_le_or

end Hendecagonal.Sparse

/-! # One transition between smooth periods -/
namespace Hendecagonal.Sparse

-- g is the common divisor in template units. d is one grid cell.
def advance (g d j : ℕ) : ℕ := (j*g+(d-1))/d

def retreat (g d j : ℕ) : ℕ := ((j-2)*g)/d

def dest (g d j i : ℕ) : ℕ :=
  if j < 3 then i+advance g d j else i-retreat g d j

def usable (g d j i : ℕ) : Prop := j < 3 ∨ retreat g d j ≤ i

instance (g d j i : ℕ) : Decidable (usable g d j i) :=
  inferInstanceAs (Decidable (j < 3 ∨ retreat g d j ≤ i))

-- A shift is j*g for j=0,1,2, and -(j-2)*g for j=3,4,5.
def step (g j : ℕ) : ℤ :=
  if j < 3 then (j*g : ℕ) else -(((j-2)*g : ℕ) : ℤ)

def slide (w v g d j : ℕ) : ℕ :=
  if j < 3 then v >>> (advance g d j*w) else v <<< (retreat g d j*w)

theorem cell_slide (w v g d j i : ℕ) :
    cell w (slide w v g d j) i =
      if usable g d j i then cell w v (dest g d j i) else 0 := by
  unfold slide dest
  by_cases h : j < 3
  · rw [if_pos h,if_pos (show usable g d j i from Or.inl h),if_pos h,cell_right]
  · rw [if_neg h,if_neg h]
    by_cases hd : retreat g d j ≤ i
    · rw [if_pos (show usable g d j i from Or.inr hd),cell_left _ _ _ _ hd]
    · rw [if_neg (show ¬usable g d j i by exact fun h' => hd (h'.resolve_left h)),
        cell_left_zero _ _ _ _ (lt_of_not_ge hd)]

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => accumulate f t + f t

theorem accumulate_bounds {w i t B : ℕ} {f : ℕ → ℕ} (hu : t*B < 2^w)
    (hs : ∀ j < t, cell w (f j) i < B) :
    (∑ j ∈ Finset.range t, cell w (f j) i) ≤ cell w (accumulate f t) i ∧
    cell w (accumulate f t) i ≤ t*B := by
  induction t with
  | zero => simp [accumulate,cell]
  | succ t ih =>
    rw [Nat.succ_mul] at hu ⊢
    obtain ⟨h₁,h₂⟩ := ih (by omega) (fun j hj => hs j (by omega))
    have h₃ := hs t (by omega)
    have h₄ := cell_add (w:=w) (i:=i) (a:=accumulate f t) (b:=f t) (by omega)
    rw [Finset.sum_range_succ,accumulate]
    omega

structure Layer where
  mask : ℕ
  gap : ℕ

def admits (w mask i : ℕ) := ∀ j < w, mask.testBit (i*w+j) = true

instance (w mask i : ℕ) : Decidable (admits w mask i) := by
  unfold admits
  infer_instance

def tally (w d bits last : ℕ) : List Layer → ℕ
  | [] => ones w bits &&& last
  | r::rs =>
    let v := tally w d bits last rs
    accumulate (slide w v r.gap d) 6 &&& r.mask

-- Each element is a total displacement between the two endpoint remainders.
def moves (w d bits last : ℕ) : List Layer → ℕ → Finset ℤ
  | [], i => if i < 2^bits ∧ admits w last i then {0} else ∅
  | r::rs, i =>
    if admits w r.mask i then
      (Finset.range 6).biUnion (fun j =>
        if usable r.gap d j i then
          (moves w d bits last rs (dest r.gap d j i)).image (step r.gap j + ·)
        else ∅)
    else ∅

theorem tally_bounds (rs : List Layer) (w d bits last : ℕ) (hw : 2*8^rs.length < 2^w)
    (i : ℕ) :
    (moves w d bits last rs i).card ≤ cell w (tally w d bits last rs) i ∧
    cell w (tally w d bits last rs) i < 2*8^rs.length := by
  have hw' : 0 < w := by
    have hpow : 0 < (8:ℕ)^rs.length := by positivity
    by_contra! h
    rw [show w=0 by omega,pow_zero] at hw
    omega
  induction rs generalizing i with
  | nil =>
    rw [moves,tally]
    by_cases ha : i < 2^bits ∧ admits w last i
    · rw [if_pos ha,cell_keep ha.2,cell_ones hw',if_pos ha.1]
      simp
    · rw [if_neg ha,Finset.card_empty,cell_and]
      refine ⟨Nat.zero_le _,lt_of_le_of_lt Nat.and_le_left ?_⟩
      rw [cell_ones hw']
      simp only [List.length_nil,pow_zero,mul_one]
      split <;> omega
  | cons r rs ih =>
    rw [List.length_cons,pow_succ] at hw
    have hpos : 0 < (8:ℕ)^rs.length := by positivity
    let v := tally w d bits last rs
    have ih' : ∀ k, (moves w d bits last rs k).card ≤ cell w v k ∧
        cell w v k < 2*8^rs.length := fun k => ih (by omega) k
    let f := slide w v r.gap d
    obtain ⟨lb,ub⟩ := accumulate_bounds (w:=w) (i:=i) (f:=f) (t:=6)
      (B:=2*8^rs.length) (by omega) (by
        intro j _
        simp only [f,cell_slide]
        split
        · exact (ih' _).2
        · positivity)
    change _ ≤ cell w (accumulate f 6 &&& r.mask) i ∧
      cell w (accumulate f 6 &&& r.mask) i < _
    constructor
    · rw [moves]
      by_cases ha : admits w r.mask i
      · rw [if_pos ha,cell_keep ha]
        refine (Finset.card_biUnion_le).trans (le_trans ?_ lb)
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [f,cell_slide]
        split
        · exact Finset.card_image_le.trans (ih' _).1
        · simp
      · simp [ha]
    · rw [List.length_cons,pow_succ,cell_and]
      exact lt_of_le_of_lt Nat.and_le_left (by omega)

theorem moves_card {rs : List Layer} {w d bits last i bound : ℕ}
    (hw : 2*8^rs.length < 2^w) (hi : i < 2^bits)
    (hc : collapse w bits (tally w d bits last rs) ≤ bound) :
    (moves w d bits last rs i).card ≤ bound :=
  (tally_bounds rs w d bits last hw i).1.trans ((collapse_ge hi).trans hc)

end Hendecagonal.Sparse

/-! # A finite certificate for a block of exchanges -/
namespace Hendecagonal.Sparse

structure Plan where
  w : ℕ
  bits : ℕ
  d : ℕ
  L : ℕ
  H : ℕ
  depth : ℕ
  P : ℕ → ℕ
  cut : ℕ → ℕ → ℕ

-- Every index k with lo ≤ k < hi gets an entire base-2^w digit.
def solid (t : ℕ) := (1 <<< t)-1

def bar (w lo hi : ℕ) := solid ((hi-lo)*w) <<< (lo*w)

def holes (p : Plan) (i j v : ℕ) :=
  let m := p.P i/2^j
  let edge := v*m+p.cut i j
  let a := if Nat.beq edge 0 then 0 else edge/p.d+1+(i+4)
  let b := (v*m+min p.L m)/p.d
  bar p.w a b

def unite (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => unite f j ||| f j

def failing (p : Plan) (i : ℕ) :=
  let a := p.P i / p.d + (i+4) + 1
  solid (a*p.w) ^^^ unite (fun j => unite (holes p i j) (2^j)) (p.depth+1)

def row (p : Plan) (i : ℕ) : Layer := ⟨failing p i,p.P (i+1)/3⟩

def layers (p : Plan) (i : ℕ) : ℕ → List Layer
  | 0 => []
  | k+1 => row p i :: layers p (i+1) k

def ceiling (p : Plan) (N : ℕ) :=
  collapse p.w p.bits (tally p.w p.d p.bits (failing p N) (layers p 0 N))

def unit0 := 2^14

def lo0 := 394*unit0/1000

def hi0 := 2*unit0/5

def d0 := 1

def rise (q i : ℕ) := ((251*2^6*q-1)/3^i).log2+1

-- The least power of two bringing 3^i up to (251/256)*unit0*q
-- is chosen separately for each i. Only the checked rows are used.
def period (q i : ℕ) := 2^(rise q i)*3^i

def cutoff (q i j : ℕ) :=
  let m := period q i / 2^j
  let cap := m*((2^(rise q i-j+2)-1)*((3^(i+1)-1)/2))/2
  let target := 18*(hi0*q)^2
  if Nat.ble target cap then 0 else Nat.sqrt ((target-cap)/18)+2

def model (q : ℕ) : Plan :=
  ⟨161,16,d0*q,lo0*q,hi0*q,5,period q,cutoff q⟩

end Hendecagonal.Sparse

/-! # A true failure always remains visible on the grid -/
namespace Hendecagonal.Sparse

theorem solid_bit (t j : ℕ) : (solid t).testBit j = decide (j < t) := by
  rw [solid,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem bar_hit {w lo hi i j : ℕ} (hj : j < w)
    (hit : (bar w lo hi).testBit (i*w+j) = true) : lo ≤ i ∧ i < hi := by
  rw [bar,Nat.testBit_shiftLeft,Bool.and_eq_true,solid_bit,
    decide_eq_true_eq,decide_eq_true_eq] at hit
  have h : lo ≤ hi := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,Nat.zero_mul] at hit
    omega
  rw [Nat.sub_mul] at hit
  constructor
  · by_contra! he
    have hh := Nat.mul_le_mul_right w he
    rw [Nat.succ_mul] at hh
    omega
  · by_contra! he
    have hh := Nat.mul_le_mul_right w he
    omega

theorem unite_hit {f : ℕ → ℕ} {n j : ℕ} (h : (unite f n).testBit j = true) :
    ∃ k < n, (f k).testBit j = true := by
  induction n with
  | zero => simp [unite] at h
  | succ n ih =>
    rw [unite,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨k,h₁,h₂⟩ := ih h
      exact ⟨k,by omega,h₂⟩
    · exact ⟨n,by omega,h⟩

def Stays (p : Plan) (i r : ℕ) : Prop :=
  ∀ j ≤ p.depth, let m := p.P i/2^j
  ¬(p.cut i j ≤ r%m ∧ r%m < p.L)

-- k is an upper approximation to r/d. Its error grows by at most
-- one cell at each step, including a move to a smaller remainder.
structure Near (d i r k : ℕ) : Prop where
  low : r ≤ k*d
  high : k*d ≤ r+(i+4)*d

theorem hole_good {p : Plan} {i r k j v t : ℕ} (hd : 0 < p.d)
    (h : Near p.d i r k) (ht : t < p.w)
    (hit : (holes p i j v).testBit (k*p.w+t) = true) :
    let m := p.P i / 2^j
    p.cut i j ≤ r%m ∧ r%m < p.L := by
  let m := p.P i/2^j
  let edge := v*m+p.cut i j
  let limit := v*m+min p.L m
  have hm := bar_hit ht hit
  change (if Nat.beq edge 0 then 0 else edge/p.d+1+(i+4)) ≤ k ∧ k < limit/p.d at hm
  have ha : edge ≤ r := by
    by_cases hz : edge=0
    · omega
    rw [if_neg (by simpa only [Nat.beq_eq] using hz)] at hm
    have hu := Nat.mul_le_mul_right p.d hm.1
    have hx := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (edge/p.d))
    rw [Nat.succ_eq_add_one] at hx
    rw [add_mul] at hu
    have := h.high
    omega
  have hb : r < limit := calc
    r ≤ k*p.d := h.low
    _ < (limit/p.d)*p.d := Nat.mul_lt_mul_of_pos_right hm.2 hd
    _ ≤ limit := Nat.div_mul_le_self _ _
  have h₁ : v*m ≤ r := (Nat.le_add_right _ _).trans ha
  have h₂ : r-v*m < m := by unfold limit at hb; omega
  have he : r%m = r-v*m := by
    conv => lhs; rw [← Nat.sub_add_cancel h₁]
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h₂]
  change p.cut i j ≤ r%m ∧ r%m < p.L
  rw [he]
  unfold edge at ha
  unfold limit at hb
  omega

theorem near_admits {p : Plan} {i r k : ℕ} (hd : 0 < p.d) (hr : r < p.P i)
    (h : Near p.d i r k) (hs : Stays p i r) : admits p.w (failing p i) k := by
  intro t ht
  have hu : k < p.P i/p.d + (i+4)+1 := by
    have hb := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (p.P i/p.d))
    rw [Nat.succ_eq_add_one] at hb
    by_contra! hn
    have hk := Nat.mul_le_mul_right p.d hn
    rw [show p.P i/p.d+(i+4)+1 = (p.P i/p.d+1)+(i+4) by omega,add_mul] at hk
    have := h.high
    omega
  have hv := Nat.mul_le_mul_right p.w hu
  rw [Nat.succ_mul] at hv
  simp only [failing,Nat.testBit_xor,solid_bit,decide_eq_true
    (show k*p.w+t < (p.P i/p.d+(i+4)+1)*p.w by omega)]
  suffices (unite (fun j => unite (holes p i j) (2^j)) (p.depth+1)).testBit
      (k*p.w+t) ≠ true by simp [this]
  intro hit
  obtain ⟨j,hj,ht'⟩ := unite_hit hit
  obtain ⟨v,_,hv'⟩ := unite_hit ht'
  exact hs j (Nat.le_of_lt_succ hj) (hole_good hd h ht hv')

end Hendecagonal.Sparse

/-! # Reachability of the true displacement -/
namespace Hendecagonal.Sparse

theorem junction {a b g : ℕ} (x : ℕ) (hd : g ∣ a) (hu : a ≤ 4*g)
    (hp : 0 < a) (he : b = 3*g) :
    ∃ j < 6, ((x%b : ℕ) : ℤ) = (x%a : ℕ) + step g j := by
  have hg : 0 < g := by omega
  have h₁ := Nat.mod_lt x hp
  have h₂ := Nat.mod_lt x (show 0 < b by omega)
  have hc : x%a ≡ x%b [MOD g] := ((Nat.mod_modEq x a).of_dvd hd).trans
    ((Nat.mod_modEq x b).of_dvd (by rw [he]; exact dvd_mul_left g 3)).symm
  rcases le_or_gt (x%a) (x%b) with h|h
  · obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h).mp hc
    have hj' : j < 3 := by
      by_contra! hn
      have := Nat.mul_le_mul_left g hn
      omega
    exact ⟨j,by omega,by rw [step,if_pos hj',Nat.mul_comm j]; omega⟩
  · obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' h.le).mp hc.symm
    have hj' : j < 4 := by
      by_contra! hn
      have := Nat.mul_le_mul_left g hn
      omega
    have hb : 0 < j := by
      by_contra! hn
      rw [show j = 0 by omega,mul_zero] at hj
      omega
    refine ⟨j+2,by omega,?_⟩
    rw [step,if_neg (by omega),Nat.add_sub_cancel,Nat.mul_comm j]
    omega

theorem advance_bounds {d : ℕ} (g j : ℕ) (hd : 0 < d) :
    j*g ≤ advance g d j*d ∧ advance g d j*d ≤ j*g+d := by
  have h := Nat.mod_add_div (j*g+(d-1)) d
  have h' := Nat.mod_lt (j*g+(d-1)) hd
  rw [Nat.mul_comm d] at h
  unfold advance
  omega

theorem move_near {g d i x y k j : ℕ} (hd : 0 < d) (hk : Near d i x k)
    (hy : (y : ℤ) = x + step g j) :
    usable g d j k ∧ Near d (i+1) y (dest g d j k) := by
  obtain ⟨hl,hu⟩ := hk
  have he : (i+1+4)*d = (i+4)*d+d := Nat.succ_mul (i+4) d
  by_cases h : j < 3
  · rw [step,if_pos h] at hy
    rw [dest,if_pos h]
    have ha := advance_bounds g j hd
    exact ⟨Or.inl h,by constructor <;> rw [add_mul] <;> omega⟩
  · rw [step,if_neg h] at hy
    rw [dest,if_neg h]
    have hr : retreat g d j*d ≤ (j-2)*g ∧ (j-2)*g ≤ retreat g d j*d+d := by
      have ht := Nat.mod_add_div ((j-2)*g) d
      have hs := Nat.mod_lt ((j-2)*g) hd
      rw [Nat.mul_comm d] at ht
      unfold retreat
      omega
    have hs : retreat g d j ≤ k := by
      by_contra! hh
      have := Nat.mul_lt_mul_of_pos_right hh hd
      omega
    exact ⟨Or.inr hs,by constructor <;> rw [Nat.sub_mul] <;> omega⟩

structure Route (p : Plan) (N : ℕ) : Prop where
  size : 0 < p.d
  periods : ∀ i ≤ N, 0 < p.P i ∧ p.P i / p.d + (i+4) < 2^p.bits
  links : ∀ i < N, let g := p.P (i+1)/3; g ∣ p.P i ∧ p.P i ≤ 4*g ∧ p.P (i+1) = 3*g

theorem near_small {p : Plan} {N i r k : ℕ} (hp : Route p N)
    (hi : i ≤ N) (hr : r < p.P i) (hk : Near p.d i r k) : k < 2^p.bits := by
  refine lt_of_le_of_lt ?_ (hp.periods i hi).2
  have hl := hk.high
  have h₁ := (Nat.div_lt_iff_lt_mul hp.size).mp (Nat.lt_succ_self (p.P i/p.d))
  rw [Nat.succ_eq_add_one] at h₁
  by_contra! hb
  have h₂ := Nat.mul_le_mul_right p.d hb
  rw [show (p.P i/p.d + (i+4)).succ = (p.P i/p.d+1)+(i+4) by omega,add_mul] at h₂
  omega

theorem follows {p : Plan} {N x i k len : ℕ} (hp : Route p N)
    (hs : ∀ t ≤ N, Stays p t (x%p.P t)) (hi : i + len = N)
    (hk : Near p.d i (x%p.P i) k) :
    ((x%p.P N : ℕ) : ℤ) - (x%p.P i : ℕ) ∈
      moves p.w p.d p.bits (failing p N) (layers p i len) k := by
  induction len generalizing i k with
  | zero =>
    rw [Nat.add_zero] at hi
    subst i
    have hr := Nat.mod_lt x (hp.periods N le_rfl).1
    rw [layers,moves,if_pos ⟨near_small hp le_rfl hr hk,near_admits hp.size hr hk (hs N le_rfl)⟩,
      sub_self]
    exact Finset.mem_singleton_self _
  | succ len ih =>
    have h : i < N := by omega
    have hr := Nat.mod_lt x (hp.periods i h.le).1
    have ha := near_admits hp.size hr hk (hs i h.le)
    rw [layers,moves,if_pos (show admits p.w (row p i).mask k from ha)]
    obtain ⟨hd,hu,he⟩ := hp.links i h
    obtain ⟨j,hj,hj'⟩ := junction x hd hu (hp.periods i h.le).1 he
    obtain ⟨hus,hn⟩ := move_near hp.size hk hj'
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr hj,?_⟩
    rw [if_pos (show usable (row p i).gap p.d j k from hus)]
    refine Finset.mem_image.mpr ⟨_,ih (by omega) hn,?_⟩
    simp only [row]
    omega

theorem layers_length (p : Plan) (i n : ℕ) : (layers p i n).length = n := by
  induction n generalizing i <;> simp_all [layers]

end Hendecagonal.Sparse

/-! # Verification of the periods and the divisor-sum windows -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

-- Common multiple for the verified tables. Actual periods also
-- carry a variable smooth multiplier z.
def supply := 2^104 * 3^61

structure Windows (p : Plan) (n : ℕ) : Prop where
  facts : ∀ i ≤ n, ∀ j ≤ p.depth,
    let m := p.P i/2^j
    ∃ a b : ℕ, m = 2^a*3^b ∧ m ∣ p.P i ∧ m ∣ supply ∧
      18*p.H^2 ≤ m*(geom 2 (a+1)*geom 3 b)/2 + polygonal (2*p.cut i j)

-- Closed arithmetic, including every cut, is checked in the kernel.
def Safe (q N : ℕ) : Prop :=
  let p := model q
  0 < p.d ∧ p.P 0 ≤ 32768*p.d ∧ N ≤ 53 ∧
  (∀ i < N+1, 0 < p.P i ∧ p.P i / p.d + (i+4) < 2^p.bits) ∧
  (∀ i < N, let g := p.P (i+1)/3; g ∣ p.P i ∧ p.P i ≤ 4*g ∧ p.P (i+1) = 3*g) ∧
  ∀ i < N+1, ∀ j < 6,
    let m := p.P i/2^j
    let a := rise q i-j
    let b := i
    m = 2^a*3^b ∧ m ∣ p.P i ∧ m ∣ supply ∧
      18*p.H^2 ≤ m*(geom 2 (a+1)*geom 3 b)/2 + polygonal (2*p.cut i j)

instance (q N : ℕ) : Decidable (Safe q N) := by unfold Safe; dsimp only; infer_instance

theorem Safe.route {q N : ℕ} (h : Safe q N) : Route (model q) N :=
  ⟨h.1,fun i hi => h.2.2.2.1 i (by omega),h.2.2.2.2.1⟩

theorem Safe.windows {q N : ℕ} (h : Safe q N) : Windows (model q) N := by
  constructor
  intro i hi j hj
  have : j ≤ 5 := hj
  exact ⟨rise q i-j,i,h.2.2.2.2.2 i (by omega) j (by omega)⟩

theorem stays_of_uncovered {n x z N : ℕ} {p : Plan} (hw : Windows p N)
    (hb : Band n z p.L p.H) (hx : Root n z supply x) (hn : ¬Covered n) :
    ∀ i ≤ N, Stays p i (x%p.P i) := by
  intro i hi j hj
  let m := p.P i/2^j
  obtain ⟨a,b,he,hp,hd,hs⟩ := hw.facts i hi j hj
  change ¬(p.cut i j ≤ x%p.P i%m ∧ x%p.P i%m < p.L)
  have hm : 2*m = 2^(a+1)*3^b := by change m = _ at he; rw [he,pow_succ]; ring
  have hc : Chain (2*m) := by rw [hm]; exact smooth _ _ (by omega)
  have h₂ : 2 ≤ 2*m := by have := hc.pos; omega
  have hsig : geom 2 (a+1)*geom 3 b ≤ ∑ d ∈ (2*m).divisors,d := by
    rw [hm,weight_eq]
  rw [Nat.mod_mod_of_dvd _ hp]
  rintro ⟨hl,hu⟩
  exact hn (window hb hx hc h₂ hd hsig hu (hs.trans (Nat.add_le_add_left (monotone _ _ hl) _)))

def options (q N k : ℕ) : Finset ℤ :=
  let p := model q
  moves p.w p.d p.bits (failing p N) (layers p 0 N) k

def Cost (q N c : ℕ) : Prop :=
  Safe q N ∧ ∀ k < 2^(model q).bits, (options q N k).card ≤ c

theorem options_contains {n z x k q N : ℕ} (hp : Safe q N)
    (hb : Band n z (model q).L (model q).H)
    (hx : Root n z supply x) (hn : ¬Covered n)
    (hk : Near (model q).d 0 (x%(model q).P 0) k) :
    ((x%(model q).P N : ℕ) : ℤ) - (x%(model q).P 0 : ℕ) ∈ options q N k :=
  follows hp.route (stays_of_uncovered hp.windows hb hx hn) (Nat.zero_add N) hk

theorem of_ceiling {q N c : ℕ} (hp : Safe q N)
    (hc : ceiling (model q) N ≤ c) : Cost q N c := by
  refine ⟨hp,?_⟩
  intro k hk
  apply moves_card _ hk hc
  rw [layers_length]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hp.2.2.1))
    (show 2*8^53 < (2:ℕ)^161 by decide +kernel)

end Hendecagonal.Sparse

/-! # A bound between successive powers of two -/
namespace Hendecagonal.Sparse

theorem shifted_ones {w i b k : ℕ} (hb : b < w) (hi : i < 2^k) :
    cell w (ones w k <<< b) i = 2^b := by
  have hw := Nat.zero_lt_of_lt hb
  apply Nat.eq_of_testBit_eq
  intro j
  rw [cell_bit,Nat.testBit_shiftLeft,Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,ones_bit,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h₁,h₂,t,_,ht⟩
    rcases lt_trichotomy i t with h|rfl|h
    · have hl := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hl
      omega
    · omega
    · have hl := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hl
      omega
  · rintro rfl
    exact ⟨hb,by omega,i,hi,by omega⟩

-- Adding a constant to every digit before comparing with the next
-- power of two gives the small extra saving needed in the 41-step row.
def padded (p : Plan) (N j : ℕ) :=
  collapse p.w p.bits (tally p.w p.d p.bits (failing p N) (layers p 0 N) +
    (ones p.w p.bits <<< j))

theorem padded_card {p : Plan} {j N i : ℕ} (hj : j < p.w)
    (hw : 2*8^N+2^j < 2^p.w) (hi : i < 2^p.bits) :
    (moves p.w p.d p.bits (failing p N) (layers p 0 N) i).card + 2^j ≤ padded p N j := by
  have ht : 2*8^(layers p 0 N).length < 2^p.w := by
    rw [layers_length]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hw
  obtain ⟨ha,hb⟩ := tally_bounds _ _ p.d p.bits (failing p N) ht i
  rw [layers_length] at hb
  let v := tally p.w p.d p.bits (failing p N) (layers p 0 N)
  let u := ones p.w p.bits <<< j
  have hu : cell p.w u i = 2^j := shifted_ones hj hi
  change cell p.w v i < _ at hb
  have hs := cell_add (w:=p.w) (a:=v) (b:=u) (i:=i) (by omega)
  refine le_trans ?_ (collapse_ge hi)
  change _ ≤ cell p.w (v+u) i
  rw [← hu]
  exact (Nat.add_le_add_right ha _).trans hs.1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem core53 : Cost (2^84) 53 (2^49) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem core41 : Cost (2^84) 41 (2^38-2^35) := by
  have hm : Safe (2^84) 41 := by decide +kernel
  have ht : padded (model (2^84)) 41 35 < 2^38 := by decide +kernel
  refine ⟨hm,?_⟩
  intro k hk
  have hs := padded_card (p:=model (2^84)) (j:=35) (N:=41) (by decide) (by decide) hk
  change (options (2^84) 41 k).card + 2^35 ≤ _ at hs
  have := hs.trans_lt ht
  omega

end Hendecagonal.Sparse

/-!
# Composing counts without multiplying the grid sizes

A displacement sends every input in a short interval into a translate
of that interval. The number of possible displacements for the next
block is bounded uniformly for each translate.
-/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

structure Frame (T n : ℕ) : Prop where
  low : T ≤ n
  high : 1000*n ≤ 1001*T
  miss : ¬Covered n

structure Fits (T z : ℕ) : Prop where
  low : 18*lo0^2*z^2 ≤ T
  high : 1001*T ≤ 1000*(18*hi0^2*z^2)

def span (z : ℕ) := z*unit0

def Short (T R : ℕ) := ∀ z : ℕ, 0 < z → Fits T z → R ≤ 2*(z*d0)

def changeAt (X A B : ℕ) : ℤ := (X%B : ℕ) - ((X%A : ℕ) : ℤ)

-- At most c changes are possible from *any* interval of width R.
-- They work simultaneously for all roots and both parities.
def Controls (T A B U c : ℕ) : Prop :=
  ∀ R, Short T R → ∀ lo : ℕ, ∃ ds : Finset ℤ, ds.card ≤ c ∧
    ∀ n X : ℕ, ∀ odd : Bool, Frame T n → polygonal (index odd X) ≡ n [MOD U] →
      lo ≤ X%A → X%A ≤ lo+R → changeAt X A B ∈ ds

theorem controls_id (T A U : ℕ) : Controls T A A U 1 := by
  intro _ _ _
  exact ⟨{0},by simp,fun _ _ _ _ _ _ _ => by simp [changeAt]⟩

theorem Controls.trans {T A B C U V c f : ℕ} (h : Controls T A B U c)
    (h' : Controls T B C V f) (hd : V ∣ U) : Controls T A C U (c*f) := by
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

theorem change_scaled (X a b z : ℕ) :
    changeAt X (z*a) (z*b) = z*changeAt (X/z) a b := by
  have h (k : ℕ) : X%(z*k) = X%z + z*(X/z%k) := by
    simpa only [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
      using (Nat.mod_add_div (X%(z*k)) z).symm
  unfold changeAt
  rw [h b,h a]
  push_cast
  ring

end Hendecagonal.Sparse

/-! # Applying a block at any admissible scale -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

theorem start_cell {lo z R q N : ℕ} (h : Safe q N) (hz : 0 < z)
    (hr : R ≤ 2*(z*(model q).d))
    (hu : lo < (z*(model q).P 0)) :
    ∃ k < 2^(model q).bits, ∀ X : ℕ, lo ≤ X%(z*(model q).P 0) → X%(z*(model q).P 0) ≤ lo+R →
      Near (model q).d 0 (X/z%(model q).P 0) k := by
  let d := (model q).d
  have hd : 0 < d := h.1
  have hp := Nat.mul_pos hz hd
  let i := lo/(z*d)
  have hi : i < 32768 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.mul_left_comm 32768]
    exact hu.trans_le (Nat.mul_le_mul_left _ h.2.1)
  refine ⟨i+3,lt_of_lt_of_le (show i+3 < 32771 by omega)
    (show 32771 ≤ (2:ℕ)^16 by decide),?_⟩
  intro X h₁ h₂
  have ha : i*(z*d) ≤ lo := Nat.div_mul_le_self _ _
  have hb : lo < (i+1)*(z*d) := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have h₃ : i*d ≤ X%(z*(model q).P 0)/z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    rw [Nat.mul_assoc,Nat.mul_comm d z]
    exact ha.trans h₁
  have h₄ : X%(z*(model q).P 0)/z < (i+3)*d := by
    apply (Nat.div_lt_iff_lt_mul hz).mpr
    rw [Nat.mul_assoc,Nat.mul_comm d z,show i+3=i+1+2 by omega,Nat.add_mul (i+1)]
    change R ≤ 2*(z*d) at hr
    omega
  rw [Nat.mod_mul_right_div_self] at h₃ h₄
  refine ⟨h₄.le,?_⟩
  change (i+3)*d ≤ X/z%(model q).P 0+4*d
  rw [add_mul]
  omega

theorem model_block {T U z q N c : ℕ} (hc : Cost q N c) (hz : 0 < z)
    (he : ∃ a b : ℕ, z = 2*(2^a*3^b)) (hf : Fits T (z*q))
    (hd : z*supply ∣ U) :
    Controls T (z*(model q).P 0) (z*(model q).P N) U c := by
  intro R hr lo
  by_cases hl : lo < z*(model q).P 0
  · have hq : 0 < q := Nat.pos_of_mul_pos_left hc.1.1
    have hR : R ≤ 2*(z*(model q).d) := by
      change R ≤ 2*(z*(d0*q))
      rw [Nat.mul_comm d0,← Nat.mul_assoc z]
      exact hr _ (Nat.mul_pos hz hq) hf
    obtain ⟨k,hk,hs⟩ := start_cell hc.1 hz hR hl
    refine ⟨(options q N k).image (fun t => (z:ℤ)*t),
      Finset.card_image_le.trans (hc.2 k hk),?_⟩
    intro n X odd hn hx h₁ h₂
    have align (l : ℕ) : 18*(l*q)^2*z^2 = 18*l^2*(z*q)^2 := by ring
    have hb : Band n z (model q).L (model q).H := by
      change Band n z (lo0*q) (hi0*q)
      refine ⟨he,?_,?_⟩
      · rw [align]
        exact hf.low.trans hn.low
      · rw [align]
        exact Nat.le_of_mul_le_mul_left (hn.high.trans hf.high) (by decide)
    have hroot : Root n z supply (X/z) := by
      refine ⟨odd,X%z,Nat.mod_lt _ hz,?_⟩
      rw [Nat.mod_add_div]
      exact hx.of_dvd hd
    exact Finset.mem_image.mpr ⟨_,options_contains hc.1 hb hroot hn.miss (hs X h₁ h₂),
      (change_scaled X ((model q).P 0) ((model q).P N) z).symm⟩
  · refine ⟨∅,by simp,?_⟩
    intro _ X _ _ _ h _
    have hp := (hc.1.route.periods 0 (by omega)).1
    exact False.elim (hl (h.trans_lt (Nat.mod_lt X (Nat.mul_pos hz hp))))

end Hendecagonal.Sparse

/-! # Two exchanges keep the whole input interval in range -/
namespace Hendecagonal.Sparse

def scale (a b : ℕ) := 2^a*3^b

def reserve (a b : ℕ) := 2^(a+104) * 3^(a+b+61)

theorem scale_pos (a b : ℕ) : 0 < scale a b := by unfold scale; positivity

theorem scale_even {a : ℕ} (b : ℕ) (ha : 1 ≤ a) :
    ∃ u v : ℕ, scale a b = 2*(2^u*3^v) := by
  refine ⟨a-1,b,?_⟩
  rw [scale,← Nat.mul_assoc,← pow_succ',Nat.sub_add_cancel ha]

theorem reserve_supply (a b : ℕ) : scale a b * supply ∣ reserve a b := by
  rw [scale,supply,reserve,mul_mul_mul_comm,← pow_add,← pow_add]
  exact Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow _ (by omega))

theorem reserve_step {a b r N : ℕ} (hr : r ≤ a) (hN : N ≤ r) :
    reserve (a-r) (b+N) ∣ reserve a b := by
  unfold reserve
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))

theorem scaled_step {a r : ℕ} (b N : ℕ) (hr : r ≤ a) :
    scale (a-r) (b+N) = 3^N*scale (a-r) b ∧ scale a b = 2^r*scale (a-r) b := by
  unfold scale
  rw [pow_add,← Nat.mul_assoc (2^r),← pow_add 2 r, Nat.add_sub_cancel' hr]
  constructor <;> ring

theorem fits_one {T z : ℕ} (hf : Fits T (2^84*z)) :
    Fits T (3^53*z) ∨ Fits T (2^19*3^41*z) := by
  by_cases hl : 18*lo0^2*(3^53*z)^2 ≤ T
  · left
    refine ⟨hl,hf.high.trans ?_⟩
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right z (by decide : (2:ℕ)^84 ≤ 3^53)) 2))
  · right
    refine ⟨le_trans ?_ hf.low,?_⟩
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right z (by decide : (2:ℕ)^19*3^41 ≤ 2^84)) 2)
    · refine le_trans (Nat.mul_le_mul_left 1001 (le_of_not_ge hl)) ?_
      rw [mul_pow (3^53), mul_pow (2^19*3^41)]
      simp only [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (z^2) (by decide +kernel)

theorem fits_step {a b T : ℕ} (ha : 84 < a) (hf : Fits T (scale a b)) :
    Fits T (scale (a-84) (b+53)) ∨ Fits T (scale (a-65) (b+41)) := by
  obtain ⟨hx,hy⟩ := scaled_step b 53 ha.le
  have h : scale (a-65) (b+41) = 2^19*3^41*scale (a-84) b := by
    rw [scale,scale,show a-65=19+(a-84) by omega,pow_add,pow_add]
    ring
  rw [hy] at hf
  rw [hx,h]
  exact fits_one hf

theorem apply_scale {T q N c a b i j : ℕ} (hc : Cost q N c)
    (hi : 1 ≤ i) (hf : Fits T (scale a b)) (he : scale a b = scale i j*q) :
    Controls T (scale i j*(model q).P 0) (scale i j*(model q).P N) (reserve a b) c := by
  rw [he] at hf
  apply model_block hc (scale_pos _ _) (scale_even _ hi) hf
  apply dvd_trans _ (reserve_supply _ _)
  rw [he]
  exact Nat.mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)

theorem exchange {a b T : ℕ} (ha : 84 < a) (hf : Fits T (scale a b)) :
    ∃ r N c : ℕ, 0 < r ∧ r < a ∧ N ≤ r ∧ c^12 ≤ 2^(7*r) ∧
      Fits T (scale (a-r) (b+N)) ∧
      Controls T (span (scale a b)) (span (scale (a-r) (b+N))) (reserve a b) c := by
  obtain ⟨hx,hy⟩ := scaled_step b 53 ha.le
  rw [Nat.mul_comm] at hy
  have h₀ : span (scale a b) = scale (a-84) b * (model (2^84)).P 0 := by
    rw [span,hy,Nat.mul_assoc]
    exact congrArg (scale (a-84) b * ·) (by decide +kernel)
  rcases fits_step ha hf with h|h
  · refine ⟨84,53,2^49,by decide,ha,by decide,by decide +kernel,h,?_⟩
    have e : span (scale (a-84) (b+53)) = scale (a-84) b * (model (2^84)).P 53 := by
      rw [span,hx,mul_comm (3^53),mul_assoc]
      exact congrArg (scale (a-84) b * ·) (by decide +kernel)
    rw [h₀,e]
    exact apply_scale core53 (by omega) hf hy
  · refine ⟨65,41,2^38-2^35,by decide,by omega,by decide,by decide +kernel,h,?_⟩
    have e : span (scale (a-65) (b+41)) = scale (a-84) b * (model (2^84)).P 41 := by
      have hs : scale (a-65) (b+41) = scale (a-84) b * (2^19*3^41) := by
        rw [scale,scale,show a-65=19+(a-84) by omega,pow_add,pow_add]
        ring
      rw [span,hs,mul_assoc]
      exact congrArg (scale (a-84) b * ·) (by decide +kernel)
    rw [h₀,e]
    exact apply_scale core41 (by omega) hf hy

end Hendecagonal.Sparse

/-! # Repeated exchanges and the total displacement -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

theorem descend {T a b : ℕ} (ha : 1 ≤ a) (hf : Fits T (scale a b)) :
    ∃ u v c : ℕ, 1 ≤ u ∧ u ≤ 84 ∧ u ≤ a ∧ u+v ≤ a+b ∧ Fits T (scale u v) ∧
      c^12 ≤ 2^(7*(a-u)) ∧ Controls T (span (scale a b)) (span (scale u v)) (reserve a b) c := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hs : a ≤ 84
    · exact ⟨a,b,1,ha,hs,le_rfl,le_rfl,hf,by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide),
        controls_id _ _ _⟩
    obtain ⟨r,N,c,hr,hr',hN,hc,hf',he⟩ := exchange (by omega) hf
    obtain ⟨u,v,e,hu,hu',hua,hv,hg,he',hk⟩ :=
      ih (a-r) (by omega) (b:=b+N) (by omega) hf'
    refine ⟨u,v,c*e,hu,hu',by omega,by omega,hg,?_,he.trans hk (reserve_step hr'.le hN)⟩
    rw [mul_pow]
    refine (Nat.mul_le_mul hc he').trans ?_
    rw [← pow_add,← Nat.mul_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scales_near {T x y : ℕ} (h : Fits T x) (h' : Fits T y) : x ≤ 2*y := by
  have hL : 0 < lo0 := by decide +kernel
  have hH : hi0 ≤ lo0*2 := by decide +kernel
  have hx : 18*lo0^2*x^2 ≤ 18*lo0^2*(2*y)^2 := calc
    _ ≤ T := h.low
    _ ≤ 18*hi0^2*y^2 := by have := h'.high; omega
    _ ≤ 18*(lo0*2)^2*y^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2))
    _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_left hx (show 0 < 18*lo0^2 by positivity)
  exact le_of_not_gt (fun hgt => hh.not_gt (Nat.pow_lt_pow_left hgt (by decide)))

theorem remove_cells {T z A B U c : ℕ} (hz : 0 < z) (hf : Fits T z)
    (ha : A ≤ 2*span z) (hp' : 0 < A) (h : Controls T A B U c) :
    ∃ ds : Finset ℤ, ds.card ≤ 32768*c ∧
      ∀ n X : ℕ, ∀ odd : Bool, Frame T n → polygonal (index odd X) ≡ n [MOD U] →
        changeAt X A B ∈ ds := by
  let R := z*d0
  have hp : 0 < R := Nat.mul_pos hz (by decide +kernel)
  have hr : Short T R := by
    intro y _ hy
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right d0 (scales_near hf hy)
  have he : A ≤ 32768*R := by
    apply ha.trans
    unfold span R
    rw [Nat.mul_left_comm 32768, Nat.mul_left_comm 2 z,show 32768*d0=2*unit0 by decide +kernel]
  choose parts size keys using h R hr
  let out (i : ℕ) := parts (i*R)
  generalize 32768 = bins at he ⊢
  refine ⟨(Finset.range bins).biUnion out,?_,?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ out c (fun _ _ => size _)).trans ?_
    rw [Finset.card_range]
  intro n X odd hn₁ hx
  let i := (X%A)/R
  have hi : i < bins := (Nat.div_lt_iff_lt_mul hp).mpr
    ((Nat.mod_lt _ hp').trans_le he)
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_range.mpr hi,keys _ n X odd hn₁ hx (Nat.div_mul_le_self _ _) ?_⟩
  have ht : X%A < (i+1)*R := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  rw [Nat.add_one_mul] at ht
  exact ht.le

end Hendecagonal.Sparse

/-! # Certified displacement costs near both endpoints -/
namespace Hendecagonal.Sparse

section
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem no_change : Cost (3^0) 0 (2^0) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem left_cost_11 : Cost (3^11) 11 (2^11) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem left_cost_21 : Cost (3^21) 21 (2^20) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem left_cost_31 : Cost (3^31) 31 (2^29) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem left_cost_42 : Cost (3^42) 42 (2^39) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem right_cost_17 : Cost (2^17) 11 (2^11) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem right_cost_31 : Cost (2^31) 20 (2^19) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem right_cost_45 : Cost (2^45) 29 (2^27) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem right_cost_60 : Cost (2^60) 38 (2^36) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

theorem right_cost_68 : Cost (2^68) 43 (2^40) :=
  of_ceiling (by decide +kernel) (by decide +kernel)

end

end Hendecagonal.Sparse

/-! # Short exchanges for the two ends of the path -/
namespace Hendecagonal.Sparse

-- A prefix replaces k powers of three by e-14 powers of two.
-- M is the largest b assigned to this row.
def Initial (k e f M : ℕ) : Prop :=
  let q := 3^k
  e ≤ 104 ∧ (model q).P k = q*unit0 ∧ (model q).P 0 = 2^e ∧
    q*unit0 ≤ (model q).P 0 ∧ (model q).P 0 ≤ 2*(q*unit0) ∧
    (2^f)^12*(3^(M-k))^5*(2^14)^7 ≤ 2^80*(2^e)^7

instance (k e f M : ℕ) : Decidable (Initial k e f M) := by
  unfold Initial
  dsimp only
  infer_instance

theorem initial_cases {b : ℕ} (hb : b ≤ 52) :
    ∃ k e f M : ℕ, k ≤ b ∧ b ≤ M ∧ Cost (3^k) k (2^f) ∧ Initial k e f M := by
  by_cases h10 : b ≤ 10
  · exact ⟨0,14,0,10,by omega,by omega,no_change,by decide +kernel⟩
  by_cases h20 : b ≤ 20
  · exact ⟨11,32,11,20,by omega,by omega,left_cost_11,by decide +kernel⟩
  by_cases h30 : b ≤ 30
  · exact ⟨21,48,20,30,by omega,by omega,left_cost_21,by decide +kernel⟩
  by_cases h41 : b ≤ 41
  · exact ⟨31,64,29,41,by omega,by omega,left_cost_31,by decide +kernel⟩
  exact ⟨42,81,39,52,by omega,by omega,left_cost_42,by decide +kernel⟩

-- A suffix replaces k powers of two by N powers of three.
-- M is the largest terminal exponent u assigned to this row.
def Final (k N f M : ℕ) : Prop :=
  let q := 2^k
  N ≤ 53 ∧ (model q).P 0 = q*unit0 ∧ (model q).P N = 2^14*3^N ∧
    q*unit0 ≤ (model q).P N ∧
    (2^f)^12*(2^(M-k+14))^5*(2^14)^7 ≤ 2^155*(2^(k+14))^7

instance (k N f M : ℕ) : Decidable (Final k N f M) := by
  unfold Final
  dsimp only
  infer_instance

theorem final_cases {u : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 84) :
    ∃ k N f M : ℕ, k < u ∧ u ≤ M ∧ Cost (2^k) N (2^f) ∧ Final k N f M := by
  by_cases h17 : u ≤ 17
  · exact ⟨0,0,0,17,by omega,by omega,no_change,by decide +kernel⟩
  by_cases h31 : u ≤ 31
  · exact ⟨17,11,11,31,by omega,by omega,right_cost_17,by decide +kernel⟩
  by_cases h45 : u ≤ 45
  · exact ⟨31,20,19,45,by omega,by omega,right_cost_31,by decide +kernel⟩
  by_cases h60 : u ≤ 60
  · exact ⟨45,29,27,60,by omega,by omega,right_cost_45,by decide +kernel⟩
  by_cases h74 : u ≤ 74
  · exact ⟨60,38,36,74,by omega,by omega,right_cost_60,by decide +kernel⟩
  exact ⟨68,43,40,84,by omega,by omega,right_cost_68,by decide +kernel⟩

end Hendecagonal.Sparse

/-! # Endpoint costs including the residual factors of the periods -/
namespace Hendecagonal.Sparse

theorem extend_left {T a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 52) (hf : Fits T (scale a b)) :
    ∃ i r c : ℕ, i ≤ a+104 ∧ span (scale a b) ≤ 2^i*r ∧ 2^i*r ≤ 2*span (scale a b) ∧
      c^12*r^5*(2^(a+14))^7 ≤ 2^80*(2^i)^7 ∧
      Controls T (2^i*r) (span (scale a b)) (reserve a b) c := by
  obtain ⟨k,e,f,M,hk,hm,hc,h⟩ := initial_cases hb
  obtain ⟨he,h₁,h₂,hl,hu,hw⟩ := h
  have hs : scale a b = scale a (b-k)*3^k := by
    rw [scale,scale,Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hk]
  have ht : span (scale a b) = scale a (b-k)*(3^k*unit0) := by
    rw [span,hs,Nat.mul_assoc]
  have he' : 2^(a+e)*3^(b-k) = scale a (b-k)*(model (3^k)).P 0 := by
    rw [h₂,scale,pow_add]
    ring
  refine ⟨a+e,3^(b-k),2^f,by omega,?_,?_,?_,?_⟩
  · rw [he',ht]
    exact Nat.mul_le_mul_left _ hl
  · rw [he',ht,Nat.mul_left_comm 2 (scale _ _)]
    exact Nat.mul_le_mul_left _ hu
  · have hw' : (2^f)^12*(3^(b-k))^5*(2^14)^7 ≤ 2^80*(2^e)^7 :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b-k ≤ M-k)) 5))).trans hw
    rw [pow_add 2 a 14,pow_add 2 a e,mul_pow,mul_pow,Nat.mul_left_comm _ ((2^a)^7),
      Nat.mul_left_comm (2^80) ((2^a)^7)]
    exact Nat.mul_le_mul_left _ hw'
  · rw [he',ht,← h₁]
    exact apply_scale hc ha hf hs

theorem extend_right {T u v : ℕ} (hu : 1 ≤ u) (hu' : u ≤ 84) (hf : Fits T (scale u v)) :
    ∃ j s c : ℕ, j ≤ v+61 ∧ 4096 ∣ s ∧ span (scale u v) ≤ s*3^j ∧
      c^12*s^12 ≤ 2^155*(2^(u+14))^7 ∧
      Controls T (span (scale u v)) (s*3^j) (reserve u v) c := by
  obtain ⟨k,N,f,M,hk,hm,hc,h⟩ := final_cases hu hu'
  obtain ⟨hN,h₁,h₂,hl,hw⟩ := h
  have hs : scale u v = scale (u-k) v * 2^k := by
    rw [scale,scale,mul_right_comm,← pow_add,Nat.sub_add_cancel hk.le]
  have ht : span (scale u v) = scale (u-k) v*(2^k*unit0) := by
    rw [span,hs,Nat.mul_assoc]
  have he : 2^(u-k+14)*3^(v+N) = scale (u-k) v*(model (2^k)).P N := by
    rw [h₂,scale,pow_add,pow_add 3 v]
    ring
  refine ⟨v+N,2^(u-k+14),2^f,by omega,?_,?_,?_,?_⟩
  · exact Nat.pow_dvd_pow 2 (by omega : 12 ≤ u-k+14)
  · rw [he,ht]
    exact Nat.mul_le_mul_left _ hl
  · have hw' : (2^f)^12*(2^(u-k+14))^5*(2^14)^7 ≤ 2^155*(2^(k+14))^7 :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u-k+14 ≤ M-k+14)) 5))).trans hw
    have he' : 2^(u+14) = 2^(u-k)*2^(k+14) := by rw [← pow_add]; congr 1; omega
    rw [he',mul_pow (2^(u-k)),Nat.mul_left_comm (2^155)]
    apply le_trans _ (Nat.mul_le_mul_left _ hw')
    rw [pow_add 2 (u-k) 14]
    exact le_of_eq (by ring)
  · rw [he,ht,← h₁]
    exact apply_scale hc (by omega) hf hs

end Hendecagonal.Sparse

/-! # Two offsets determine the input up to a bounded list -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

structure Pair (U W V n X Y : ℕ) : Prop where
  first : polygonal (2*X) ≡ n [MOD U]
  second : polygonal (2*Y+1) ≡ n [MOD U]
  reflection : 9*(X+Y)+1 ≡ 0 [MOD W]
  agreement : 2*Y+1 ≡ 2*X [MOD V]

theorem find_pair (a b n : ℕ) {W V : ℕ} (hw : W ∣ 2^a) (hd : V ∣ 3^b) :
    ∃ X Y : ℕ, Pair (2^a*3^b) W V n X Y := by
  have hc : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow _ _ (by decide)
  have h₉ : Nat.Coprime 9 (2^a) := Nat.Coprime.pow_right _ (by decide)
  have h₂ : Nat.Coprime 2 (3^b) := Nat.Coprime.pow_right _ (by decide)
  obtain ⟨X,_,hx⟩ := even_index_surjective a b n
  obtain ⟨i,_,hi⟩ := lift_one (by positivity) h₉ (9*X+1) 0
  obtain ⟨j,_,hj⟩ := lift_one (by positivity) h₂ 1 (2*X)
  obtain ⟨Y,hY,hY'⟩ := Nat.chineseRemainder hc i j
  have h₁ : 9*(X+Y)+1 ≡ 0 [MOD 2^a] := by
    rw [show 9*(X+Y)+1 = 9*X+1+9*Y by ring]
    exact ((hY.mul_left 9).add_left _).trans hi
  have h₂' : 2*Y+1 ≡ 2*X [MOD 3^b] := by
    rw [add_comm]
    exact ((hY'.mul_left 2).add_left 1).trans hj
  have hy := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨swap_index (Or.inl h₁),swap_index (Or.inr h₂')⟩
  exact ⟨X,Y,hx,hy.trans hx,h₁.of_dvd hw,h₂'.of_dvd hd⟩

def early (A X Y : ℕ) := X%A+Y%A

def late (B X Y : ℕ) := X%B+B-Y%B

theorem Pair.early_mod {U W V n X Y A : ℕ} (hp : Pair U W V n X Y) (hw : W ∣ A) :
    9*early A X Y+1 ≡ 0 [MOD W] := by
  have hx := (Nat.mod_modEq X A).of_dvd hw
  have hy := (Nat.mod_modEq Y A).of_dvd hw
  exact (((hx.add hy).mul_left 9).add_right 1).trans hp.reflection

theorem Pair.late_mod {U W V n X Y B : ℕ} (hp : Pair U W V n X Y)
    (hv : V ∣ B) (hb : 0 < B) : 2*late B X Y ≡ 1 [MOD V] := by
  have hx := (Nat.mod_modEq X B).of_dvd hv
  have hy := (Nat.mod_modEq Y B).of_dvd hv
  have hz : B ≡ 0 [MOD V] := Nat.modEq_zero_iff_dvd.mpr hv
  refine Nat.ModEq.add_left_cancel (Nat.ModEq.refl (2*(Y%B))) ?_
  rw [show 2*(Y%B)+2*late B X Y = 2*(X%B+B) by
    unfold late; have := Nat.mod_lt Y hb; omega]
  have h : X%B+B ≡ X [MOD V] := by simpa only [Nat.add_zero] using hx.add hz
  exact ((h.mul_left 2).trans hp.agreement.symm).trans ((hy.mul_left 2).add_right 1).symm

theorem recover_div {x y m : ℕ} (he : x/m=y/m) (hm : x ≡ y [MOD m]) : x=y := by
  have hw := Nat.mod_add_div x m
  change x%m=y%m at hm
  rwa [hm,he,Nat.mod_add_div,eq_comm] at hw

-- The first two entries give changes in the remainders. Congruences
-- recover the initial sum and final difference from entries 3 and 4.
-- The resulting two residues determine n mod W*V, leaving only entry 5.
def label (T A B W V n X Y : ℕ) :=
  (changeAt X A B,changeAt Y A B,early A X Y/W,late B X Y/V,(n-T)/(W*V))

theorem label_inj {T U W V A B n X Y n' X' Y' : ℕ}
    (hw : W ∣ A) (hv : V ∣ B) (hb : 0 < B) (hc : W.Coprime V) (hd : W*V ∣ U)
    (h₉ : W.Coprime 9) (hc₂ : V.Coprime 2) (hn : T ≤ n) (hn' : T ≤ n')
    (hp : Pair U W V n X Y) (hp' : Pair U W V n' X' Y')
    (he : label T A B W V n X Y = label T A B W V n' X' Y') : n=n' := by
  simp only [label, Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  have ha := recover_div h₃ (Nat.ModEq.cancel_left_of_coprime h₉ (Nat.ModEq.add_right_cancel
    (Nat.ModEq.refl 1) ((hp.early_mod hw).trans (hp'.early_mod hw).symm)))
  have ht := recover_div h₄ (Nat.ModEq.cancel_left_of_coprime hc₂
    ((hp.late_mod hv hb).trans (hp'.late_mod hv hb).symm))
  have hxy : X%A=X'%A ∧ X%B=X'%B := by
    have := Nat.mod_lt Y hb
    have := Nat.mod_lt Y' hb
    unfold early at ha
    unfold late at ht
    unfold changeAt at h₁ h₂
    omega
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨(show X ≡ X' [MOD A] from hxy.1).of_dvd hw,
     (show X ≡ X' [MOD B] from hxy.2).of_dvd hv⟩
  have hs := ((hp.first.of_dvd hd).symm.trans (polygonal_even_modEq hm)).trans
    (hp'.first.of_dvd hd)
  have := recover_div h₅ (Nat.ModEq.sub_right hn hn' hs)
  omega

end Hendecagonal.Sparse

/-! # Counting labels in one interval -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

theorem label_count {a b A B T V W r s c : ℕ} {ns : Finset ℕ} {ds : Finset ℤ}
    (hw : W ∣ 2^a) (hv : V ∣ 3^b) (hw' : 0 < W) (hv' : 0 < V)
    (hA : 0 < A) (hB : 0 < B) (ha : A = W*r) (hb : B = s*V)
    (hs : 256 ∣ s) (hd : ds.card ≤ 32768*c)
    (he : ∀ n X : ℕ, ∀ odd : Bool, Frame T n →
      polygonal (index odd X) ≡ n [MOD 2^a*3^b] → changeAt X A B ∈ ds)
    (ht : ∀ n ∈ ns, Frame T n ∧ 256*(n-T) < A*B) :
    ns.card ≤ 2^24*((r*s)*c)^2 := by
  choose X Y hxy using fun n => find_pair a b n hw hv
  have hc : W.Coprime V := ((Nat.Coprime.pow a b (by decide :
    Nat.Coprime 2 3)).of_dvd_right hv).of_dvd_left hw
  have h₉ : W.Coprime 9 := (Nat.Coprime.pow_left a (by decide :
    Nat.Coprime 2 9)).of_dvd_left hw
  have h₂ : V.Coprime 2 := (Nat.Coprime.pow_left b (by decide :
    Nat.Coprime 3 2)).of_dvd_left hv
  have hwA : W ∣ A := by rw [ha]; exact dvd_mul_right _ _
  have hvB : V ∣ B := by rw [hb]; exact dvd_mul_left _ _
  obtain ⟨j,hj⟩ := hs
  let box := ds ×ˢ ds ×ˢ Finset.range (2*r) ×ˢ Finset.range (2*s) ×ˢ Finset.range (r*j)
  have hcard : box.card ≤ 2^24*((r*s)*c)^2 := by
    simp only [box,Finset.card_product,Finset.card_range]
    calc
      _ ≤ 32768*c * (32768*c * (2*r*(2*s*(r*j)))) :=
        Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hd)
      _ = _ := by rw [hj]; ring
  refine le_trans (Finset.card_le_card_of_injOn
    (fun n => label T A B W V n (X n) (Y n)) ?_ ?_) hcard
  · intro n hn
    obtain ⟨hf,hs'⟩ := ht n hn
    simp only [label,Finset.mem_coe,box,Finset.mem_product,Finset.mem_range]
    refine ⟨he n _ false hf (hxy n).first,he n _ true hf (hxy n).second,
      (Nat.div_lt_iff_lt_mul hw').mpr ?_,(Nat.div_lt_iff_lt_mul hv').mpr ?_,
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hw' hv')).mpr ?_⟩
    · unfold early
      have hx := Nat.mod_lt (X n) hA
      have hy := Nat.mod_lt (Y n) hA
      rw [Nat.mul_assoc,Nat.mul_comm r,← ha]
      omega
    · unfold late
      have hx := Nat.mod_lt (X n) hB
      rw [Nat.mul_assoc,← hb]
      omega
    · rw [show A*B = 256*(r*j*(W*V)) by rw [ha,hb,hj]; ring] at hs'
      omega
  · intro n hn m hm eq
    exact label_inj hwA hvB hB hc (Nat.mul_dvd_mul hw hv) h₉ h₂
      (ht n hn).1.low (ht m hm).1.low (hxy n) (hxy m) eq

theorem span_pos (a b : ℕ) : 0 < span (scale a b) :=
  Nat.mul_pos (scale_pos _ _) (by decide +kernel)

theorem frame_bound {T x y A B n : ℕ} (h : Fits T x) (h' : Fits T y)
    (hx : span x ≤ A) (hy : span y ≤ B) (ht : 0 < T) (hf : Frame T n) :
    256*(n-T) < A*B := by
  have upper {z : ℕ} (hz : Fits T z) : T ≤ 3*(span z)^2 := by
    have h₁ : T ≤ 18*hi0^2*z^2 := by have := hz.high; omega
    rw [span,mul_pow,mul_comm (z^2),← mul_assoc]
    exact h₁.trans (Nat.mul_le_mul_right _ (by decide +kernel))
  have hi : T ≤ 3*(A*B) := by
    rcases le_total A B with hle|hle
    · exact (upper h).trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul hx (hx.trans hle)))
    · exact (upper h').trans (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul (hy.trans hle) hy))
  have := hf.high
  omega

end Hendecagonal.Sparse

/-! # The exponent 7/12 in an admissible interval -/
namespace Hendecagonal.Sparse

def volume : ℕ := 5*10^19

set_option exponentiation.threshold 1024 in
theorem combined {p c f W r s D E : ℕ} (hd : 0 < D) (he : 0 < E)
    (hp : p^12*r^5*D^7 ≤ 2^80*W^7) (hc : c^12*E^7 ≤ D^7)
    (hf : f^12*s^12 ≤ 2^155*E^7) :
    ((r*s)*(p*c*f))^12 ≤ 2^235*(W*r)^7 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D^7*E^7 by positivity)
  calc
    _ = (p^12*r^5*D^7)*(c^12*E^7)*(f^12*s^12)*r^7 := by ring
    _ ≤ (2^80*W^7)*D^7*(2^155*E^7)*r^7 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hp hc) hf)
    _ = _ := by ring

set_option exponentiation.threshold 1024 in
theorem compensate {x A m T : ℕ} (hc : m^12 ≤ 2^235*A^7)
    (ha : A ≤ 2*span x) (ht : Fits T x) :
    (2^24*m^2)^12 ≤ volume^12*T^7 := by
  have hs : A^2 ≤ 2*T := by
    refine (Nat.pow_le_pow_left ha 2).trans (le_trans ?_ (Nat.mul_le_mul_left _ ht.low))
    rw [span,Nat.mul_comm x,← mul_assoc,mul_pow]
    simp only [← mul_assoc]
    exact Nat.mul_le_mul_right (x^2) (show (2*unit0)^2 ≤ 2*18*lo0^2 by decide +kernel)
  calc
    _ = (2^24)^12*(m^12)^2 := by ring
    _ ≤ (2^24)^12*(2^235*A^7)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)
    _ = 2^758*(A^2)^7 := by ring
    _ ≤ 2^758*(2*T)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 7)
    _ = (2^758*2^7)*T^7 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide +kernel)

theorem framed {T a b : ℕ} (ht : 0 < T) (ha : 1 ≤ a) (hb : b ≤ 52)
    (hf : Fits T (scale a b)) {ns : Finset ℕ} (hn : ∀ n ∈ ns, Frame T n) :
    ns.card^12 ≤ volume^12*T^7 := by
  obtain ⟨i,r,p,hi,ha₁,ha₂,hp,hp'⟩ := extend_left ha hb hf
  obtain ⟨u,v,c,hu,hu',ha',hv,hg,hc,hc'⟩ := descend ha hf
  obtain ⟨j,s,f,hj,hs,hb₁,hh,hh'⟩ := extend_right hu hu' hg
  have hd : reserve u v ∣ reserve a b := Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 3 (by omega))
  have h := (hp'.trans hc' (dvd_refl _)).trans hh' hd
  have hA := (span_pos a b).trans_le ha₁
  have hB := (span_pos u v).trans_le hb₁
  obtain ⟨ds,hd',he⟩ := remove_cells (scale_pos a b) hf ha₂ hA h
  have hcard : ns.card ≤ 2^24*((r*s)*(p*c*f))^2 := by
    refine label_count (a:=a+104) (b:=a+b+61) (T:=T) (Nat.pow_dvd_pow _ hi)
      (Nat.pow_dvd_pow _ (by omega)) (by positivity) (by positivity) hA hB rfl rfl
      (dvd_trans (by decide : 256 ∣ 4096) hs) hd' he ?_
    exact fun n ht' => ⟨hn n ht',frame_bound hf hg ha₁ hb₁ ht (hn n ht')⟩
  refine (Nat.pow_le_pow_left hcard _).trans
    (compensate (combined (by positivity) (by positivity) hp ?_ hh) ha₂ hf)
  exact (Nat.mul_le_mul_right _ hc).trans (by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega))

end Hendecagonal.Sparse

/-! # Fifty-three starting scales cover an entire factor of two -/
namespace Hendecagonal.Sparse

def initialScales : List (ℕ × ℕ) :=
  [(46,23),(27,35),(8,47),(73,6),(54,18),(35,30),(16,42),
   (81,1),(62,13),(43,25),(24,37),(5,49),(70,8),(51,20),
   (32,32),(13,44),(78,3),(59,15),(40,27),(21,39),(2,51),
   (67,10),(48,22),(29,34),(10,46),(75,5),(56,17),(37,29),
   (18,41),(83,0),(64,12),(45,24),(26,36),(7,48),(72,7),
   (53,19),(34,31),(15,43),(80,2),(61,14),(42,26),(23,38),
   (4,50),(69,9),(50,21),(31,33),(12,45),(77,4),(58,16),
   (39,28),(20,40),(1,52),(66,11)]

def overlaps (z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => Nat.ble (scale 66 11) z
  | (a,b)::xs => Nat.ble 1 a && Nat.ble b 52 &&
      Nat.ble (1001*(18*lo0^2*(scale a b)^2)) (1000*(18*hi0^2*z^2)) &&
      overlaps (scale a b) xs

theorem checked_net : overlaps (scale 65 11) initialScales = true := by decide +kernel

def floorSize := 18*lo0^2*(scale 65 11)^2

theorem enter {a b j T : ℕ} {xs : List (ℕ × ℕ)}
    (h : overlaps (scale a b) xs = true) (ha : 1 ≤ a) (hb : b ≤ 52)
    (hl : 18*lo0^2*(scale a b*2^j)^2 ≤ T)
    (hu : T < 18*lo0^2*(scale 66 11*2^j)^2) :
    ∃ r s : ℕ, 1 ≤ r ∧ s ≤ 52 ∧ Fits T (scale r s) := by
  induction xs generalizing a b with
  | nil =>
    rw [overlaps,Nat.ble_eq] at h
    exact False.elim (hu.not_ge ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 2)).trans hl))
  | cons x xs ih =>
    obtain ⟨r,s⟩ := x
    simp only [overlaps,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨hr,hs⟩,ho⟩,ht⟩ := h
    by_cases hx : 1001*T ≤ 1000*(18*hi0^2*(scale a b*2^j)^2)
    · refine ⟨a+j,b,by omega,hb,?_⟩
      rw [show scale (a+j) b = scale a b*2^j by unfold scale; rw [pow_add]; ring]
      exact ⟨hl,hx⟩
    · apply ih ht hr hs
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1001)
      refine le_trans ?_ (le_of_not_ge hx)
      rw [mul_pow (scale r s),mul_pow (scale a b)]
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right ((2^j)^2) ho

theorem take_scale {T : ℕ} (ht : floorSize ≤ T) :
    ∃ a b : ℕ, 1 ≤ a ∧ b ≤ 52 ∧ Fits T (scale a b) := by
  have hp : 0 < floorSize := by decide +kernel
  have h := (Nat.one_le_div_iff hp).mpr ht
  let j := Nat.log 4 (T/floorSize)
  have hl : 4^j * floorSize ≤ T :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self _ (by omega))
  have hu : T < 4^(j+1) * floorSize :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _)
  have hn : overlaps (scale 65 11) initialScales = true := checked_net
  refine enter (j:=j) hn (by decide) (by decide) ?_ ?_
  · rw [mul_pow,← mul_assoc,mul_comm _ ((2^j)^2),
      ← pow_mul,Nat.mul_comm j 2,pow_mul]
    exact hl
  · rw [mul_pow,← mul_assoc,show 18*lo0^2*(scale 66 11)^2 = 4*floorSize by decide +kernel,
      ← pow_mul 2 j 2,Nat.mul_comm j 2,pow_mul,mul_comm _ ((2^2)^j),← mul_assoc]
    rw [pow_succ] at hu
    exact hu

end Hendecagonal.Sparse

/-! # A bound from the small primes below the first scale -/
namespace Hendecagonal.Sparse
open HendecagonalCount

theorem count_in_periods {d h a X : ℕ} [NeZero d] {ns : Finset ℕ}
    (p : ZMod d → Prop) [DecidablePred p]
    (hc : (Finset.univ.filter p).card + a = d)
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ (h < n → ¬p (n : ZMod d))) :
    ns.card ≤ h + (X/d+1)*a := by
  let lo := ns.filter (fun n => n ≤ h)
  let hi := ns.filter (fun n => ¬n ≤ h)
  have h₁ : lo.card ≤ h := by
    have ht : lo ⊆ Finset.Icc 1 h := by
      intro n hn
      obtain ⟨hm,h'⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨(hs n hm).1,h'⟩
    exact (Finset.card_le_card ht).trans (by rw [Nat.card_Icc]; omega)
  let S := Finset.univ.filter (fun x => ¬p x)
  have hc' : S.card = a := by
    have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
    rw [Finset.card_univ,ZMod.card] at he
    exact Nat.add_left_cancel (he.trans hc.symm)
  have h₂ : hi.card ≤ (X/d+1)*a := by
    let box := Finset.range (X/d+1) ×ˢ S
    have hb : box.card = (X/d+1)*a := by
      unfold box
      rw [Finset.card_product,Finset.card_range,hc']
    refine le_trans (Finset.card_le_card_of_injOn
      (fun n => (n/d,(n : ZMod d))) ?_ ?_) hb.le
    · intro n hn
      obtain ⟨hm,h'⟩ := Finset.mem_filter.mp hn
      obtain ⟨_,hn',hu⟩ := hs n hm
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hn')),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu (by omega)⟩⟩
    · intro n _ m _ he
      obtain ⟨hd,hr⟩ := Prod.mk.inj he
      have ht := congrArg ZMod.val hr
      rw [ZMod.val_natCast,ZMod.val_natCast] at ht
      have := Nat.mod_add_div n d
      rwa [ht,hd,Nat.mod_add_div,eq_comm] at this
  have he : ns.card = lo.card + hi.card :=
    (Finset.card_filter_add_card_filter_not (fun n => n ≤ h)).symm
  exact he.trans_le (Nat.add_le_add h₁ h₂)

theorem residue_count {X : ℕ} {ns : Finset ℕ}
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬Covered n) :
    ns.card ≤ 105712 + (X/37182145+1)*1352340 := by
  apply count_in_periods (d:=37182145) (fun x => Excluded (72*x.val+49))
    (by rw [excluded_count])
  intro n hn
  obtain ⟨hp,hl,hm⟩ := hs n hn
  refine ⟨hp,hl,?_⟩
  rw [ZMod.val_natCast]
  exact fun he hx => hm (of_excluded n he ((same_status (Nat.mod_modEq n 37182145)).mp hx))

end Hendecagonal.Sparse

/-! # A power saving for the number of exceptions -/
namespace Hendecagonal.Sparse
open OMA.S_oeis_a373615

def constant := 2000*volume

theorem constant_value : constant = 10^23 := by decide +kernel

theorem small_count {X : ℕ} {ns : Finset ℕ} (hx : 0 < X) (hu : X ≤ 11*floorSize/10)
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬Covered n) :
    ns.card^12 ≤ constant^12*X^7 := by
  have h := residue_count hs
  by_cases ht : X ≤ 10^10
  · have h₁ : ns.card ≤ constant := by rw [constant_value]; omega
    exact (Nat.pow_le_pow_left h₁ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : 26*ns.card ≤ X := by omega
  have hp : X^5 ≤ 26^12*constant^12 := (Nat.pow_le_pow_left hu _).trans (by decide +kernel)
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 26^12 by positivity)
  rw [← mul_pow,← mul_assoc]
  exact (Nat.pow_le_pow_left h₂ _).trans (by
    rw [show X^12=X^5*X^7 by ring]
    exact Nat.mul_le_mul_right _ hp)

theorem assemble {a b m X Y : ℕ} (hm : m = a+b) (hy : 1001*Y ≤ 1000*X)
    (hl : a^12 ≤ constant^12*Y^7) (hu : b^12 ≤ volume^12*X^7) :
    m^12 ≤ constant^12*X^7 := by
  by_cases h : m ≤ 2000*b
  · exact (Nat.pow_le_pow_left h 12).trans (by
      rw [mul_pow,constant,mul_pow,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hu)
  have h₁ : 1999*m ≤ 2000*a := by omega
  have h₂ : 2000^12*1000^7 ≤ (1999:ℕ)^12*1001^7 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 1999^12*1001^7 by positivity)
  calc
    m^12*(1999^12*1001^7) = (1999*m)^12*1001^7 := by rw [mul_pow]; ring
    _ ≤ (2000*a)^12*1001^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₁ 12)
    _ = a^12*(2000^12*1001^7) := by rw [mul_pow]; ring
    _ ≤ (constant^12*Y^7)*(2000^12*1001^7) := Nat.mul_le_mul_right _ hl
    _ = constant^12*2000^12*(1001*Y)^7 := by rw [mul_pow]; ring
    _ ≤ constant^12*2000^12*(1000*X)^7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 7)
    _ = (constant^12*X^7)*(2000^12*1000^7) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem chain_count {X : ℕ} {ns : Finset ℕ}
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬Covered n) :
    ns.card^12 ≤ constant^12*X^7 := by
  induction X using Nat.strong_induction_on generalizing ns with
  | h X ih =>
    by_cases h : X=0
    · have he : ns = ∅ := Finset.eq_empty_of_forall_notMem (fun n hn => by
        obtain ⟨ha,hb,_⟩ := hs n hn
        omega)
      simp [he]
    let Y := 1000*X/1001
    by_cases hu : Y+1 < floorSize
    · exact small_count (by omega) (by unfold Y at hu; omega) hs
    obtain ⟨a,b,ha,hb,hf⟩ := take_scale (le_of_not_gt hu)
    let lo := ns.filter (fun n => n ≤ Y)
    let hi := ns.filter (fun n => ¬n ≤ Y)
    have h₁ : Y < X := by unfold Y; omega
    have h₂ : (lo.card)^12 ≤ constant^12*Y^7 := by
      refine ih Y h₁ ?_
      intro n hn
      obtain ⟨hn,hny⟩ := Finset.mem_filter.mp hn
      exact ⟨(hs n hn).1,hny,(hs n hn).2.2⟩
    have h₃ : (hi.card)^12 ≤ volume^12*X^7 := by
      have hu : ∀ n ∈ hi, Frame (Y+1) n := by
        intro n hn
        obtain ⟨hn,hny⟩ := Finset.mem_filter.mp hn
        obtain ⟨_,hx,bad⟩ := hs n hn
        exact ⟨by omega,by unfold Y; omega,bad⟩
      exact (framed (by omega) ha hb hf hu).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _))
    have h₄ : ns.card = lo.card + hi.card :=
      (Finset.card_filter_add_card_filter_not (fun n => n ≤ Y)).symm
    exact assemble h₄ (by unfold Y; omega) h₂ h₃

/-- Any collection of positive exceptions at most X has size O(X^(7/12)). -/
theorem power_saving {X : ℕ} {ns : Finset ℕ}
    (hs : ∀ n ∈ ns, 0 < n ∧ n ≤ X ∧ ¬IsRepresentable n) :
    ns.card^12 ≤ constant^12*X^7 := by
  apply chain_count
  intro n hn
  obtain ⟨hp,hx,hm⟩ := hs n hn
  exact ⟨hp,hx,fun h => hm (HendecagonalTable.represented h)⟩

open scoped Classical in
noncomputable def exceptional (X : ℕ) := (Finset.Icc 1 X).filter (fun n => ¬IsRepresentable n)

theorem exceptional_bound (X : ℕ) : (exceptional X).card^12 ≤ constant^12*X^7 := by
  classical
  apply power_saving
  intro n hn
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hn
  exact ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2,hb⟩

end Hendecagonal.Sparse

/-! # Real form of the estimate and the density of exceptions -/
namespace Hendecagonal.Sparse
open Filter Topology

theorem bound_real (X : ℕ) :
    ((exceptional X).card : ℝ) ≤ (constant : ℝ)*(X:ℝ)^((7:ℝ)/12) := by
  refine le_of_pow_le_pow_left₀ (n:=12) (by decide) (by positivity) ?_
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (7:ℝ)/12 * ↑(12:ℕ) = ↑(7:ℕ) by norm_num,Real.rpow_natCast]
  exact_mod_cast exceptional_bound X

/-- Explicit, uniform estimate, including X = 0. -/
theorem quantitative (X : ℕ) :
    ((exceptional X).card : ℝ) ≤ 10^23*(X:ℝ)^((7:ℝ)/12) := by
  simpa only [constant_value,Nat.cast_pow,Nat.cast_ofNat] using bound_real X

theorem density_zero :
    Tendsto (fun X : ℕ => ((exceptional X).card : ℝ)/X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε^12 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((constant:ℝ)^12 / ε^12)
  refine eventually_atTop.mpr ⟨K+1,?_⟩
  intro X hX
  have hx : 0 < X := by omega
  have hr : 0 < (X:ℝ) := by exact_mod_cast hx
  have hk : (K:ℝ) ≤ (X:ℝ)^5 := by
    exact_mod_cast ((show K ≤ X by omega).trans (Nat.le_self_pow (by decide : 5 ≠ 0) X))
  have hb : (constant:ℝ)^12 < (X:ℝ)^5*ε^12 := (div_lt_iff₀ he).mp (hK.trans_le hk)
  have hu : ((exceptional X).card : ℝ)^12 ≤ (constant:ℝ)^12 * (X:ℝ)^7 := by
    exact_mod_cast exceptional_bound X
  have hs : ((exceptional X).card : ℝ)^12 < (ε*(X:ℝ))^12 := calc
    _ ≤ _ := hu
    _ < ((X:ℝ)^5*ε^12) * (X:ℝ)^7 := mul_lt_mul_of_pos_right hb (by positivity)
    _ = _ := by ring
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hr]
  exact lt_of_not_ge (fun h => hs.not_ge (pow_le_pow_left₀ (by positivity) h 12))

end Hendecagonal.Sparse
