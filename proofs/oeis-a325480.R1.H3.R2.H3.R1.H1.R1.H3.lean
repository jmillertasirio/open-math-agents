import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1

/-!
# A325480, width 36, offsets −20 through −16

Modified from the project's width-36 proof
proofs/oeis-a325480.R1.H3.R2.H3.R1.H3.lean
(blob 3af3e6ae3d8baa6188f73ecb5bafa41bb32a283b, Apache-2.0).
The general certificate checker through r36 is reused below.

The certificates for 15 ≤ i < 20 are new. For each seed, place 11 or 23
next, then choose the next prime separately on every branch. A class check
groups offsets that fail at the same earlier pivot. The remaining children
are checked individually, recursively if needed. The final proof uses the
coverage lemmas to recover the original fixed-order sieve result.
-/

open private A325480Modular.divisorChoices from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace A325480Modular
open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask
  candidateMask remainingChoices checkedRanks prepareTest PreparedTest calculateRank
  PreparedTest.mk PreparedTest.factor PreparedTest.modulus PreparedTest.deltaInverse PreparedTest.period PreparedTest.table
  cachedTable readRank compatibleWith remainingGap lowest highest
  from OMAReductions.R_oeis_a325480_R1_H3_R2

namespace Cert

/-- Light check: the pivot rejects every cofactor, whatever the residue mask. -/
def deadAt (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (pivot : ℕ × ℤ) : Bool :=
  (remainingChoices N state pivot.2 unsel).all fun u =>
    (checkedRanks
      (((state.filter (fun a => a.1 != pivot.1)).map
        fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod*u) []
      ((state.filter (fun a => a.1 != pivot.1)).filterMap
        fun (q,y) => prepareTest N pivot.1 q (pivot.2-y))).isNone

theorem foldl_zero {α : Type} (f : ℕ → α → ℕ) (l : List α) (h : ∀ u ∈ l, f 0 u = 0) :
    l.foldl f 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, h a (List.mem_cons_self ..)]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem candidateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    candidateMask N state pivot (remainingChoices N state pivot.2 unsel) allowed = 0 := by
  unfold candidateMask
  apply foldl_zero
  intro u hu
  have hu' := List.all_eq_true.mp h u hu
  simp only [Option.isNone_iff_eq_none] at hu'
  simp only [hu']
  split <;> simp_all

theorem foldl_kill {α : Type} (g : ℕ → α → ℕ) (hz : ∀ x, g 0 x = 0) (l : List α) (x : α)
    (hx : x ∈ l) (hk : ∀ m, g m x = 0) (a : ℕ) : l.foldl g a = 0 := by
  induction l generalizing a with
  | nil => cases hx
  | cons y l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hk]
      exact foldl_zero g l (fun u _ => hz u)
    · exact ih hx _

theorem stateMask_dead {N : ℕ} {state : List (ℕ × ℤ)} {unsel : List ℕ} {pivot : ℕ × ℤ}
    (hp : pivot ∈ state) (h : deadAt N state unsel pivot = true) (allowed : ℕ) :
    stateMask N state unsel allowed = 0 := by
  unfold stateMask
  refine foldl_kill _ (fun x => by simp) state pivot hp (fun m => ?_) allowed
  split
  · rfl
  · exact candidateMask_dead h m

theorem siftMask_nil (N : ℕ) (rem : List ℕ) : siftMask N rem [] = [] := by
  induction rem with
  | nil => rfl
  | cons p rem ih => simp [siftMask, nextMaskStates]

theorem siftMask_cons (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N (p :: rem) states = siftMask N rem (nextMaskStates N p rem states) := by
  rw [siftMask]
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h, siftMask_nil]
  · rfl

theorem nextMaskStates_flat (N p : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    nextMaskStates N p rem states = states.flatMap fun s => nextMaskStates N p rem [s] := by
  simp [nextMaskStates]

theorem siftMask_split (N : ℕ) (rem : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) :
    siftMask N rem states = [] ↔ ∀ s ∈ states, siftMask N rem [s] = [] := by
  induction rem generalizing states with
  | nil =>
    cases states with
    | nil => simp [siftMask]
    | cons s t =>
      simp only [siftMask]
      constructor
      · intro h; cases h
      · intro h; exact absurd (h s (List.mem_cons_self ..)) (by simp)
  | cons p rem ih =>
    simp only [siftMask_cons]
    rw [ih, nextMaskStates_flat]
    constructor
    · intro h s hs
      rw [ih]
      intro t ht
      exact h t (List.mem_flatMap.mpr ⟨s,hs,ht⟩)
    · intro h t ht
      obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
      exact (ih _).mp (h s hs) t ht

/-- A state is finished: its mask dies, or everything below it dies. -/
def Done (N : ℕ) (rem : List ℕ) (state : List (ℕ × ℤ)) : Prop :=
  ∀ a, stateMask N state rem a = 0 ∨ siftMask N rem [(state,stateMask N state rem a)] = []

def offsets (N : ℕ) : List ℤ := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)

def valid (N : ℕ) (state : List (ℕ × ℤ)) (x : ℤ) : Bool :=
  state.all (fun (_,y) => x != y && (x-y).natAbs < N)

theorem expand_sound {N p : ℕ} {rem : List ℕ} {state : List (ℕ × ℤ)}
    (h : ∀ x ∈ offsets N, valid N state x = true → Done N rem ((p,x) :: state)) (b : ℕ) :
    siftMask N (p :: rem) [(state,b)] = [] := by
  rw [siftMask_cons, siftMask_split]
  intro t ht
  simp only [nextMaskStates, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_filterMap] at ht
  obtain ⟨x,hx,hx2⟩ := ht
  split at hx2
  · rename_i hv
    split at hx2
    · cases hx2
    · rename_i hne
      cases hx2
      rcases h x hx hv b with h0 | h0
      · exact absurd h0 hne
      · exact h0
  · cases hx2

def chkKids (N p : ℕ) (f : List (ℕ × ℤ) → ℕ → Option ℕ) (state : List (ℕ × ℤ)) :
    List ℤ → ℕ → Option ℕ
  | [], c => some c
  | x :: xs, c =>
    if valid N state x then
      match f ((p,x) :: state) c with
      | none => none
      | some c' => chkKids N p f state xs c'
    else chkKids N p f state xs c

def deadIdx (N : ℕ) (state : List (ℕ × ℤ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match state[k]? with
  | some pivot => deadAt N state unsel pivot
  | none => false

def chkNode (N : ℕ) : List ℕ → List (ℕ × ℤ) → ℕ → Option ℕ
  | [], state, c => if c % 16 != 0 && deadIdx N state [] (c % 16 - 1) then some (c / 16) else none
  | p :: rem, state, c =>
    if c % 16 = 0 then chkKids N p (chkNode N rem) state (offsets N) (c / 16)
    else if deadIdx N state (p :: rem) (c % 16 - 1) then some (c / 16) else none

theorem chkKids_sound {N p : ℕ} {f : List (ℕ × ℤ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P s) {state : List (ℕ × ℤ)} :
    ∀ (xs : List ℤ) (c c' : ℕ), chkKids N p f state xs c = some c' →
      ∀ x ∈ xs, valid N state x = true → P ((p,x) :: state)
  | [], _, _, _, x, hx, _ => by cases hx
  | y :: ys, c, c', h, x, hx, hv => by
    rw [chkKids] at h
    by_cases hy : valid N state y = true
    · rw [if_pos hy] at h
      cases hfy : f ((p,y) :: state) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hf _ _ _ hfy
        · exact chkKids_sound hf ys c2 c' h x hx hv
    · rw [if_neg hy] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hv hy
      · exact chkKids_sound hf ys c c' h x hx hv

theorem deadIdx_done {N : ℕ} {state : List (ℕ × ℤ)} {rem : List ℕ} {k : ℕ}
    (h : deadIdx N state rem k = true) : Done N rem state := by
  unfold deadIdx at h
  split at h
  · rename_i pivot hk
    exact fun a => Or.inl (stateMask_dead (List.mem_of_getElem? hk) h a)
  · cases h

theorem chkNode_sound (N : ℕ) : ∀ (rem : List ℕ) (state : List (ℕ × ℤ)) (c c' : ℕ),
    chkNode N rem state c = some c' → Done N rem state
  | [], state, c, c', h => by
    rw [chkNode] at h
    split at h
    · rename_i hd
      simp only [Bool.and_eq_true] at hd
      exact deadIdx_done hd.2
    · cases h
  | p :: rem, state, c, c', h => by
    rw [chkNode] at h
    split at h
    · exact fun a => Or.inr (expand_sound
        (chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ h) _)
    · split at h
      · rename_i hd
        exact deadIdx_done hd
      · cases h


def seedSt (N i : ℕ) : List (ℕ × ℤ) := [(3,(i : ℤ)-((N-1 : ℕ) : ℤ)),(2,0)]

def chkRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (chkKids N p (chkNode N rem) (seedSt N i)
    ((List.range' lo (hi-lo)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)) c).isSome

/-- Every first-level offset with index in the range leads to a finished state. -/
def Cov (N p : ℕ) (rem : List ℕ) (i lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → valid N (seedSt N i) ((j : ℤ)-((N-1 : ℕ) : ℤ)) = true →
    Done N rem ((p,(j : ℤ)-((N-1 : ℕ) : ℤ)) :: seedSt N i)

theorem Cov.of {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ}
    (h : chkRange N p rem i lo hi c = true) : Cov N p rem i lo hi := by
  intro j h1 h2 hv
  obtain ⟨c',hc⟩ := Option.isSome_iff_exists.mp h
  exact chkKids_sound (fun s c c' hs => chkNode_sound N rem s c c' hs) _ _ _ hc _
    (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨h1,by omega⟩,rfl⟩) hv

theorem Cov.app {N p : ℕ} {rem : List ℕ} {i a b c : ℕ}
    (h1 : Cov N p rem i a b) (h2 : Cov N p rem i b c) : Cov N p rem i a c := by
  intro j hl hh hv
  by_cases hj : j < b
  · exact h1 j hl hj hv
  · exact h2 j (Nat.le_of_not_lt hj) hh hv

theorem Cov.seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (h : Cov N p rem i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact h j (Nat.zero_le _) (List.mem_range.mp hj) hv

theorem seed_zero {N i : ℕ} (hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]


end Cert

namespace Fast

def inP (q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight 140132362412 q) 1) 1

def dec (N j : ℕ) : ℤ := (j : ℤ)-((N-1 : ℕ) : ℤ)

def decS (N : ℕ) (a : ℕ × ℕ) : ℕ × ℤ := (a.1,dec N a.2)

def fdist (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)

def vgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.beq (Nat.mod n q) 0 then Nat.succ (vgo q f (Nat.div n q)) else 0

def vq (q n : ℕ) : ℕ := bif Nat.beq n 0 then 0 else vgo q 7 n

def lgo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, n => bif Nat.ble q n then Nat.succ (lgo q f (Nat.div n q)) else 0

def lg (q n : ℕ) : ℕ := lgo q 7 n

def tup (t : PreparedTest) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,PreparedTest.period t,PreparedTest.table t)

def finv (m q t : ℕ) : ℕ :=
  (fun di => bif Nat.beq (Nat.mod (Nat.mul di t) m) 1 then di else (t.gcdA m % (m : ℤ)).toNat)
    (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m)

def prepK (p g m t : ℕ) : Option PreparedTest :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (PreparedTest.mk g m (t.gcdA m % (m : ℤ)).toNat T tb)

def fprepK (p q g m t : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match cachedTable p m with
  | none => none
  | some (_,T,tb) => some (g,m,finv m q t,T,tb)

def fprepD (N p q : ℕ) (neg : Bool) (d : ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (fun g => (fun m =>
      fprepK p q g m ((fun t0 => bif neg then Nat.mod (Nat.sub m t0) m else t0) (Nat.mod (Nat.div d g) m)))
    (Nat.div (Nat.pow q (Nat.succ (lg q (Nat.sub N 1)))) g)) (Nat.pow q (vq q d))

def frank (c f m di T tb : ℕ) : ℕ :=
  (fun ir => bif Nat.blt ir T then Nat.mod (Nat.sub T ir) T else T)
    (Nat.mod (Nat.shiftRight tb (Nat.mul 11 (Nat.mod (Nat.mul di (Nat.mod (Nat.div c f) m)) m))) 2048)

def fcompat (T r : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (T2,r2) :: rest => (fun g => Nat.beq (Nat.mod r g) (Nat.mod r2 g)) (Nat.gcd T T2) && fcompat T r rest

def fcr (c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | known, (f,m,di,T,tb) :: rest =>
    (fun r => bif Nat.blt r T && fcompat T r known then fcr c ((T,r) :: known) rest else true)
      (frank c f m di T tb)

def fallK (g : ℕ → Bool) (q : ℕ) : ℕ → ℕ → Bool
  | 0, acc => g acc
  | e+1, acc => g acc && fallK g q e (Nat.mul acc q)

def fall (f : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], acc => f acc
  | (q,e) :: rest, acc => fallK (fun a => fall f rest a) q e acc

def flo : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => flo r (bif Nat.ble a j then a else j)

def fhi : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | (_,j) :: r, a => fhi r (bif Nat.ble j a then a else j)

def fcap (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) : ℕ :=
  Nat.sub (Nat.sub N 1)
    ((fun a b => bif Nat.ble a b then a else b) (Nat.sub jp (flo st jp)) (Nat.sub (fhi st jp) jp))

def fkn (jp : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q,j) :: r => Nat.mul (Nat.pow q (vq q (fdist jp j))) (fkn jp r)

def fguard (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) : Bool :=
  Nat.ble N 40 && st.all (fun a => inP a.1 && Nat.blt a.2 80) && unsel.all inP

def fdeadAt (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) : Bool :=
  bif fguard N st unsel && inP pv.1 && Nat.blt pv.2 80 then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else Cert.deadAt N (st.map (decS N)) unsel (decS N pv)

def fvalid (N j : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (_,i) :: r => !(Nat.beq j i) && Nat.blt (fdist j i) N && fvalid N j r

def fdeadIdx (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) : Bool :=
  match st[k]? with
  | some pv => fdeadAt N st unsel pv
  | none => false

def fkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => fkids N p f st n (Nat.succ j) c'
    else fkids N p f st n (Nat.succ j) c

def fnode (N : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | [], st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st [] (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | p :: rem, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      fkids N p (fnode N rem) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 16)
    else bif fdeadIdx N st (p :: rem) (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def fRange (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) : Bool :=
  (fkids N p (fnode N rem) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome


theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp

theorem nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt]

theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp

theorem inP_lt {q : ℕ} (h : inP q = true) : q < 38 := by
  by_contra hq
  have h38 : 38 ≤ q := by omega
  have h0 : Nat.shiftRight 140132362412 q = 0 := by
    change 140132362412 >>> q = 0
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    calc 140132362412 < 2^38 := by norm_num
      _ ≤ 2^q := Nat.pow_le_pow_right (by norm_num) h38
  rw [inP, h0] at h
  exact absurd h (by decide)

theorem inP_prime {q : ℕ} (h : inP q = true) : q.Prime := by
  have hq := inP_lt h
  interval_cases q <;> first | exact absurd h (by decide) | norm_num

theorem vgo_eq {q : ℕ} (hq : q.Prime) : ∀ (f n : ℕ), n ≠ 0 → n < q^f → vgo q f n = n.factorization q
  | 0, n, h0, h => by
    simp at h; exact absurd h h0
  | f+1, n, h0, h => by
    rw [vgo]
    by_cases hd : q ∣ n
    · have hm : Nat.beq (Nat.mod n q) 0 = true := by
        rw [nbeq, decide_eq_true_eq]; exact Nat.mod_eq_zero_of_dvd hd
      rw [hm, cond_true]
      obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := by rintro rfl; simp at h0
      have hdiv : Nat.div (q*k) q = k := Nat.mul_div_cancel_left k hq.pos
      have hlt : k < q^f := by
        rw [pow_succ'] at h; exact Nat.lt_of_mul_lt_mul_left h
      rw [hdiv, vgo_eq hq f k hk hlt, Nat.factorization_mul hq.ne_zero hk]
      simp [hq.factorization_self]; omega
    · have hm : Nat.beq (Nat.mod n q) 0 = false := by
        rw [nbeq, decide_eq_false_iff_not]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
      rw [hm, cond_false, Nat.factorization_eq_zero_of_not_dvd hd]

theorem vq_eq {q n : ℕ} (hq : q.Prime) (hn : n < q^7) : vq q n = n.factorization q := by
  unfold vq
  by_cases h0 : n = 0
  · subst h0; simp
  · have : Nat.beq n 0 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h0
    rw [this, cond_false]; exact vgo_eq hq 7 n h0 hn

theorem lgo_eq {q : ℕ} (hq : 1 < q) : ∀ (f n : ℕ), n < q^f → lgo q f n = Nat.log q n
  | 0, n, h => by
    have h0 : n = 0 := by simpa using h
    subst h0; simp [lgo]
  | f+1, n, h => by
    rw [lgo]
    by_cases hle : q ≤ n
    · have hm : Nat.ble q n = true := by rw [nble, decide_eq_true_eq]; exact hle
      rw [hm, cond_true, Nat.log_of_one_lt_of_le hq hle]
      have hlt : n / q < q^f := Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h; exact h)
      show lgo q f (n / q) + 1 = _
      rw [lgo_eq hq f (n / q) hlt]
    · have hm : Nat.ble q n = false := by rw [nble, decide_eq_false_iff_not]; exact hle
      rw [hm, cond_false, Nat.log_of_lt (not_le.mp hle)]

theorem lg_eq {q n : ℕ} (hq : 1 < q) (hn : n < q^7) : lg q n = Nat.log q n := lgo_eq hq 7 n hn

theorem small_lt {q n : ℕ} (hq : 1 < q) (hn : n < 128) : n < q^7 :=
  lt_of_lt_of_le hn (le_trans (by norm_num : 128 ≤ 2^7) (Nat.pow_le_pow_left hq 7))

theorem fallK_eq (g : ℕ → Bool) (q : ℕ) : ∀ (e acc : ℕ),
    fallK g q e acc = (List.range (e+1)).all fun k => g (acc * q^k)
  | 0, acc => by simp [fallK]
  | e+1, acc => by
    rw [fallK, fallK_eq g q e, List.range_succ_eq_map (n := e+1), List.all_cons, List.all_map]
    simp [Function.comp_def, pow_succ', mul_assoc]

theorem dc_nil : A325480Modular.divisorChoices [] = [1] := rfl

theorem dc_cons (p e : ℕ) (rest : List (ℕ × ℕ)) : A325480Modular.divisorChoices ((p,e) :: rest) =
    (List.range (e+1)).flatMap fun k => (A325480Modular.divisorChoices rest).map fun d => p^k*d := by
  rw [A325480Modular.divisorChoices]

theorem fall_eq (f : ℕ → Bool) : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
    fall f l acc = (A325480Modular.divisorChoices l).all fun d => f (acc * d)
  | [], acc => by simp [fall, dc_nil]
  | (q,e) :: rest, acc => by
    rw [fall, fallK_eq, dc_cons, List.all_flatMap]
    congr 1; funext k
    rw [fall_eq f rest, List.all_map]
    simp [Function.comp_def, mul_assoc]

theorem fcompat_eq (T r : ℕ) : ∀ known : List (ℕ × ℕ), fcompat T r known = compatibleWith (T,r) known
  | [] => rfl
  | (T2,r2) :: rest => by
    rw [fcompat, fcompat_eq T r rest]
    simp only [compatibleWith, List.all_cons, nbeq, nmod]
    congr 1

theorem rank_eq (c : ℕ) (t : PreparedTest) : calculateRank c t = (PreparedTest.period t,
    frank c (PreparedTest.factor t) (PreparedTest.modulus t) (PreparedTest.deltaInverse t)
      (PreparedTest.period t) (PreparedTest.table t)) := by
  unfold calculateRank frank readRank
  simp only [nblt, Bool.cond_eq_ite, decide_eq_true_eq]
  rfl

theorem fcr_eq (c : ℕ) : ∀ (ts : List PreparedTest) (known : List (ℕ × ℕ)),
    fcr c known (ts.map tup) = (checkedRanks c known ts).isNone
  | [], known => by simp [fcr, checkedRanks]
  | t :: rest, known => by
    show fcr c known ((PreparedTest.factor t,PreparedTest.modulus t,PreparedTest.deltaInverse t,
      PreparedTest.period t,PreparedTest.table t) :: rest.map tup) = _
    rw [fcr, checkedRanks]
    simp only [rank_eq, fcompat_eq, fcr_eq c rest, nblt, Bool.cond_eq_ite, Bool.and_eq_true, decide_eq_true_eq]
    split <;> simp

theorem inv_unique {m t di : ℕ} (hdi : di % m = di) (h : (di * t) % m = 1) :
    (t.gcdA m % (m : ℤ)).toNat = di := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.mod_zero] at h
    have hd1 : di = 1 := Nat.dvd_one.mp (Dvd.intro t h)
    subst hd1
    have ht1 : t = 1 := by simpa using h
    subst ht1
    first | decide | rfl | simp
  · have hdm : di < m := by rw [← hdi]; exact Nat.mod_lt _ hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      rw [Nat.mod_one] at h
      exact absurd h (by decide)
    have hmz : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have ha : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ℤ) = t.gcdA m % (m : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hmz)
    have halt : (t.gcdA m % (m : ℤ)).toNat < m := by
      have := Int.emod_lt_of_pos (t.gcdA m) (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      omega
    have h1 : ((di : ZMod m)) * (t : ZMod m) = 1 := by
      have : ((di * t : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [← ZMod.natCast_mod (di * t) m, h]
      simpa using this
    have hcop : Nat.Coprime t m := by
      apply Nat.coprime_of_mul_modEq_one di
      show (t * di) % m = 1 % m
      rw [mul_comm, h, Nat.mod_eq_of_lt (by omega)]
    have h2 : (t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) = 1 := by
      have hb := Nat.gcd_eq_gcd_ab t m
      rw [hcop] at hb
      have hb' := congrArg (fun z : ℤ => (z : ZMod m)) hb
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, Nat.cast_one, Int.cast_one] at hb'
      have hc : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = ((t.gcdA m : ℤ) : ZMod m) := by
        rw [← Int.cast_natCast, ha, ZMod.intCast_mod]
      rw [hc, ← hb']
    have he : (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m) = (di : ZMod m) := by
      calc (((t.gcdA m % (m : ℤ)).toNat : ℕ) : ZMod m)
          = ((di : ZMod m) * (t : ZMod m)) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m) := by rw [h1, one_mul]
        _ = (di : ZMod m) * ((t : ZMod m) * ((t.gcdA m % (m : ℤ)).toNat : ZMod m)) := by ring
        _ = (di : ZMod m) := by rw [h2, mul_one]
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) halt hdm

theorem finv_eq (m q t : ℕ) : finv m q t = (t.gcdA m % (m : ℤ)).toNat := by
  unfold finv
  show (bif Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
    then Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m else _) = _
  cases hc : Nat.beq (Nat.mod (Nat.mul (Nat.mod (Nat.pow t (Nat.sub (Nat.sub m (Nat.div m q)) 1)) m) t) m) 1
  · rfl
  · rw [nbeq, decide_eq_true_eq] at hc
    rw [cond_true]
    exact (inv_unique (Nat.mod_mod _ _) hc).symm

theorem fprepK_eq (p q g m t : ℕ) : fprepK p q g m t = (prepK p g m t).map tup := by
  unfold fprepK prepK
  cases cachedTable p m with
  | none => rfl
  | some x =>
    obtain ⟨m',T,tb⟩ := x
    show some (g,m,finv m q t,T,tb) = _
    rw [finv_eq]; rfl

theorem prepareTest_K (N p q : ℕ) (d : ℤ) : prepareTest N p q d =
    prepK p (q^d.natAbs.factorization q) (q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q)
      ((d/((q^d.natAbs.factorization q : ℕ) : ℤ)) %
        ((q^(Nat.log q (N-1)+1)/q^d.natAbs.factorization q : ℕ) : ℤ)).toNat := rfl

theorem neg_mod (a M : ℕ) : ((-(a : ℤ)) % (M : ℤ)).toNat = (M - a % M) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hle : a % M ≤ M := (Nat.mod_lt a hM).le
    have h1 : (((M - a % M : ℕ)) : ℤ) = (M : ℤ) - (a : ℤ) % (M : ℤ) := by
      rw [Nat.cast_sub hle, Int.natCast_mod]
    have h2 : (-(a : ℤ)) % (M : ℤ) = ((M : ℤ) - (a : ℤ) % (M : ℤ)) % (M : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h3 : -(a : ℤ) - ((M : ℤ) - (a : ℤ) % (M : ℤ)) = (M : ℤ) * (-(1 + (a : ℤ) / (M : ℤ))) := by
        have := Int.emod_add_mul_ediv (a : ℤ) (M : ℤ)
        linarith
      rw [h3, Int.mul_emod_right]
    rw [h2, ← h1, ← Int.natCast_mod, Int.toNat_natCast]

theorem prepareTest_nat {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ)) =
      prepK p (q ^ vq q d) (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
        (bif neg then (q ^ (lg q (N - 1) + 1) / q ^ vq q d - d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) %
            (q ^ (lg q (N - 1) + 1) / q ^ vq q d)
          else d / q ^ vq q d % (q ^ (lg q (N - 1) + 1) / q ^ vq q d)) := by
  have hna : (bif neg then -(d : ℤ) else (d : ℤ)).natAbs = d := by cases neg <;> simp
  have hGd : q ^ vq q d ∣ d := by
    rw [vq_eq hq (small_lt hq.one_lt hd)]; exact Nat.ordProj_dvd d q
  rw [prepareTest_K, hna, ← vq_eq hq (small_lt hq.one_lt hd),
    ← lg_eq hq.one_lt (small_lt hq.one_lt (by omega : N - 1 < 128))]
  generalize q ^ vq q d = G at hGd ⊢
  generalize q ^ (lg q (N - 1) + 1) / G = M
  congr 1
  cases neg
  · show ((d : ℤ) / (G : ℤ) % (M : ℤ)).toNat = d / G % M
    have : (d : ℤ) / (G : ℤ) % (M : ℤ) = ((d / G % M : ℕ) : ℤ) := by norm_cast
    rw [this, Int.toNat_natCast]
  · show ((-(d : ℤ)) / (G : ℤ) % (M : ℤ)).toNat = (M - d / G % M) % M
    have : (d : ℤ) / (G : ℤ) = ((d / G : ℕ) : ℤ) := by norm_cast
    rw [Int.neg_ediv_of_dvd (Int.natCast_dvd_natCast.mpr hGd), this, neg_mod]

theorem fprepD_eq {N q d : ℕ} (p : ℕ) (neg : Bool) (hq : q.Prime) (hd : d < 128) (hN : N ≤ 128) :
    fprepD N p q neg d = (prepareTest N p q (bif neg then -(d : ℤ) else (d : ℤ))).map tup := by
  rw [prepareTest_nat p neg hq hd hN, ← fprepK_eq]; rfl

theorem flo_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun low w => min low w.2) (dec N a) = dec N (flo st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, flo, ← flo_eq N r]
    congr 1
    show min (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : a ≤ j
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [min_eq_left this]; simp [h]
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [min_eq_right this]; simp [h]

theorem fhi_eq (N : ℕ) : ∀ (st : List (ℕ × ℕ)) (a : ℕ),
    (st.map (decS N)).foldl (fun high w => max high w.2) (dec N a) = dec N (fhi st a)
  | [], a => rfl
  | (q,j) :: r, a => by
    rw [List.map_cons, List.foldl_cons, fhi, ← fhi_eq N r]
    congr 1
    show max (dec N a) (dec N j) = _
    rw [nble]
    by_cases h : j ≤ a
    · have : dec N j ≤ dec N a := by unfold dec; omega
      rw [max_eq_left this]; simp [h]
    · have : dec N a ≤ dec N j := by unfold dec; omega
      rw [max_eq_right this]; simp [h]

theorem fcap_eq (N : ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    remainingGap N (st.map (decS N)) (dec N jp) = fcap N st jp := by
  show N - 1 - min (dec N jp - (st.map (decS N)).foldl (fun low w => min low w.2) (dec N jp)).toNat
      ((st.map (decS N)).foldl (fun high w => max high w.2) (dec N jp) - dec N jp).toNat =
    N - 1 - (bif Nat.ble (jp - flo st jp) (fhi st jp - jp) then jp - flo st jp else fhi st jp - jp)
  rw [flo_eq, fhi_eq]
  have h1 : (dec N jp - dec N (flo st jp)).toNat = jp - flo st jp := by unfold dec; omega
  have h2 : (dec N (fhi st jp) - dec N jp).toNat = fhi st jp - jp := by unfold dec; omega
  rw [h1, h2, nble]
  by_cases h : jp - flo st jp ≤ fhi st jp - jp
  · rw [min_eq_left h]; simp [h]
  · rw [min_eq_right (not_le.mp h).le]; simp [h]

theorem fkn_eq (N jp : ℕ) : ∀ (o : List (ℕ × ℕ)), (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    ((o.map (decS N)).map fun (q,y) => q^(dec N jp - y).natAbs.factorization q).prod = fkn jp o
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    rw [List.map_cons, List.map_cons, List.prod_cons, fkn,
      fkn_eq N jp r (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    show q ^ (dec N jp - dec N j).natAbs.factorization q * _ = q ^ vq q (fdist jp j) * _
    have hn : (dec N jp - dec N j).natAbs = fdist jp j := by
      unfold dec; show _ = (jp - j) + (j - jp); omega
    rw [hn, vq_eq hq.1 (small_lt hq.1.one_lt hq.2)]

theorem dsub (N a b : ℕ) : dec N a - dec N b =
    bif Nat.blt a b then -((fdist a b : ℕ) : ℤ) else ((fdist a b : ℕ) : ℤ) := by
  have hf : fdist a b = (a - b) + (b - a) := rfl
  rw [nblt, hf]; unfold dec
  by_cases h : a < b
  · rw [decide_eq_true h, cond_true]; omega
  · rw [decide_eq_false h, cond_false]; omega

theorem ftests_eq {N : ℕ} (p jp : ℕ) (hN : N ≤ 128) : ∀ (o : List (ℕ × ℕ)),
    (∀ a ∈ o, a.1.Prime ∧ fdist jp a.2 < 128) →
    (o.filterMap fun a => fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)) =
      ((o.map (decS N)).filterMap fun (q,y) => prepareTest N p q (dec N jp - y)).map tup
  | [], _ => rfl
  | (q,j) :: r, h => by
    have hq := h (q,j) (List.mem_cons_self ..)
    have ih := ftests_eq p jp hN r (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have e : fprepD N p q (Nat.blt jp j) (fdist jp j) =
        (prepareTest N p q (dec N jp - dec N j)).map tup := by
      rw [dsub]; exact fprepD_eq p _ hq.1 hq.2 hN
    simp only [List.map_cons, List.filterMap_cons, ih, decS, e]
    cases prepareTest N p q (dec N jp - dec N j) <;> simp

theorem rc_eq (N : ℕ) (st : List (ℕ × ℤ)) (x : ℤ) (u : List ℕ) : remainingChoices N st x u =
    A325480Modular.divisorChoices (u.map fun q => (q,Nat.log q (remainingGap N st x))) := rfl

theorem deadAt_fast {N : ℕ} {st : List (ℕ × ℕ)} {unsel : List ℕ} {pv : ℕ × ℕ} (hN : N ≤ 40)
    (hst : ∀ a ∈ st, a.1.Prime ∧ a.2 < 80) (hun : ∀ q ∈ unsel, q.Prime) (hp : pv.2 < 80) :
    Cert.deadAt N (st.map (decS N)) unsel (decS N pv) =
      fall (fun c => fcr c [] ((st.filter fun a => !(Nat.beq a.1 pv.1)).filterMap fun a =>
          fprepD N pv.1 a.1 (Nat.blt pv.2 a.2) (fdist pv.2 a.2)))
        (unsel.map fun q => (q,lg q (fcap N st pv.2)))
        (fkn pv.2 (st.filter fun a => !(Nat.beq a.1 pv.1))) := by
  have hfil : (st.map (decS N)).filter (fun a => a.1 != (decS N pv).1) =
      (st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N) := by
    rw [List.filter_map]; congr 1
    apply List.filter_congr; intro a _
    show (a.1 != pv.1) = !(Nat.beq a.1 pv.1)
    rw [nbeq]; rfl
  have ho : ∀ a ∈ st.filter (fun a => !(Nat.beq a.1 pv.1)), a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
    intro a ha
    have h := hst a (List.mem_filter.mp ha).1
    refine ⟨h.1,?_⟩
    have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
    omega
  have hcap : fcap N st pv.2 < 128 := by
    have : fcap N st pv.2 ≤ N - 1 := Nat.sub_le _ _
    omega
  have hl : (unsel.map fun q => (q,Nat.log q (remainingGap N (st.map (decS N)) (decS N pv).2))) =
      unsel.map fun q => (q,lg q (fcap N st pv.2)) := by
    apply List.map_congr_left; intro q hq
    show (q,Nat.log q (remainingGap N (st.map (decS N)) (dec N pv.2))) = _
    rw [fcap_eq, lg_eq (hun q hq).one_lt (small_lt (hun q hq).one_lt hcap)]
  unfold Cert.deadAt
  rw [rc_eq, hl, hfil, fall_eq]
  show ((A325480Modular.divisorChoices _).all fun u => (checkedRanks
    ((((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).map
      fun (q,y) => q^(dec N pv.2-y).natAbs.factorization q).prod*u) []
    (((st.filter fun a => !(Nat.beq a.1 pv.1)).map (decS N)).filterMap
      fun (q,y) => prepareTest N pv.1 q (dec N pv.2-y))).isNone) = _
  rw [fkn_eq N pv.2 _ ho, ftests_eq pv.1 pv.2 (by omega) _ ho]
  simp only [fcr_eq]

theorem fdeadAt_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (pv : ℕ × ℕ) :
    fdeadAt N st unsel pv = Cert.deadAt N (st.map (decS N)) unsel (decS N pv) := by
  unfold fdeadAt
  cases hg : (fguard N st unsel && inP pv.1 && Nat.blt pv.2 80)
  · rfl
  · rw [cond_true]
    simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hN,hst⟩,hun⟩,hp1⟩,hp2⟩ := hg
    exact (deadAt_fast hN (fun a ha => ⟨inP_prime (hst a ha).1,(hst a ha).2⟩)
      (fun q hq => inP_prime (hun q hq)) hp2).symm

theorem fvalid_eq (N j : ℕ) : ∀ st : List (ℕ × ℕ),
    fvalid N j st = Cert.valid N (st.map (decS N)) (dec N j)
  | [] => rfl
  | (q,i) :: r => by
    rw [fvalid, fvalid_eq N j r]
    show _ = ((dec N j != dec N i && decide ((dec N j - dec N i).natAbs < N)) &&
      Cert.valid N (r.map (decS N)) (dec N j))
    have hn : (dec N j - dec N i).natAbs = fdist j i := by
      unfold dec; show _ = (j - i) + (i - j); omega
    have hne : (dec N j != dec N i) = !(Nat.beq j i) := by
      rw [nbeq]; unfold dec
      by_cases h : j = i <;> simp [h]
    rw [hn, hne, nblt]

theorem fdeadIdx_eq (N : ℕ) (st : List (ℕ × ℕ)) (unsel : List ℕ) (k : ℕ) :
    fdeadIdx N st unsel k = Cert.deadIdx N (st.map (decS N)) unsel k := by
  unfold fdeadIdx Cert.deadIdx
  rw [List.getElem?_map]
  cases st[k]? with
  | none => rfl
  | some pv => exact fdeadAt_eq N st unsel pv

theorem fkids_eq {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {f' : List (ℕ × ℤ) → ℕ → Option ℕ}
    (hf : ∀ s c, f s c = f' (s.map (decS N)) c) (st : List (ℕ × ℕ)) : ∀ (n j c : ℕ),
    fkids N p f st n j c =
      Cert.chkKids N p f' (st.map (decS N)) ((List.range' j n).map (dec N)) c
  | 0, j, c => rfl
  | n+1, j, c => by
    rw [fkids, List.range'_succ, List.map_cons, Cert.chkKids, fvalid_eq, hf, List.map_cons]
    simp only [← fkids_eq hf st n]
    cases Cert.valid N (st.map (decS N)) (dec N j) <;> rfl

theorem fnode_eq (N : ℕ) : ∀ (rem : List ℕ) (st : List (ℕ × ℕ)) (c : ℕ),
    fnode N rem st c = Cert.chkNode N rem (st.map (decS N)) c
  | [], st, c => by
    have hb : (!(Nat.beq (Nat.mod c 16) 0)) = (c % 16 != 0) := by rw [nbeq]; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, hb, Bool.cond_eq_ite]; rfl
  | p :: rem, st, c => by
    have hk := fkids_eq (N := N) (p := p) (f' := Cert.chkNode N rem)
      (fun s c => fnode_eq N rem s c) st (2*N-1) 0 (c/16)
    have ho : Cert.offsets N = (List.range' 0 (2*N-1)).map (dec N) := by
      unfold Cert.offsets; rw [List.range_eq_range']; rfl
    rw [fnode, Cert.chkNode, fdeadIdx_eq, ho, ← hk, nbeq]
    by_cases h : c % 16 = 0
    · simp only [nmod, h, decide_true, cond_true, if_true]; rfl
    · simp only [nmod, h, decide_false, if_false, Bool.cond_eq_ite]; rfl

theorem fRange_eq (N p : ℕ) (rem : List ℕ) (i lo hi c : ℕ) :
    fRange N p rem i lo hi c = Cert.chkRange N p rem i lo hi c := by
  unfold fRange Cert.chkRange
  rw [fkids_eq (f' := Cert.chkNode N rem) (fun s c => fnode_eq N rem s c)]
  have hs : ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (decS N) = Cert.seedSt N i := by
    simp [decS, dec, Cert.seedSt]
  rw [hs]; rfl

theorem cov {N p : ℕ} {rem : List ℕ} {i lo hi c : ℕ} (h : fRange N p rem i lo hi c = true) :
    Cert.Cov N p rem i lo hi := Cert.Cov.of (by rw [← fRange_eq]; exact h)

end Fast

namespace Free
open Cert

/-! ### Rank lists: failing depends only on the set of tests -/

theorem cw_cons (r a : ℕ × ℕ) (k : List (ℕ × ℕ)) : compatibleWith r (a :: k) = true ↔
    r.2 % r.1.gcd a.1 = a.2 % r.1.gcd a.1 ∧ compatibleWith r k = true := by
  unfold compatibleWith
  simp [List.all_cons]

theorem cw_nil (r : ℕ × ℕ) : compatibleWith r [] = true := rfl

theorem cr_some (c : ℕ) : ∀ (ts : List PreparedTest) (k : List (ℕ × ℕ)),
    (checkedRanks c k ts).isSome = true ↔
      (∀ t ∈ ts, (calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true) ∧
      ts.Pairwise (fun t t' => (calculateRank c t').2 % (calculateRank c t').1.gcd (calculateRank c t).1
        = (calculateRank c t).2 % (calculateRank c t').1.gcd (calculateRank c t).1)
  | [], k => by simp [checkedRanks]
  | t :: ts, k => by
    rw [checkedRanks]
    by_cases h : ((calculateRank c t).2 < (calculateRank c t).1 ∧
        compatibleWith (calculateRank c t) k = true)
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = true := by simp [h.1, h.2]
      simp only [hb, if_true]
      rw [cr_some c ts, List.pairwise_cons, List.forall_mem_cons]
      simp only [cw_cons]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.2⟩⟩, fun u hu => (h1 u hu).2.1, h2⟩
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        exact ⟨fun u hu => ⟨(h1 u hu).1, h2 u hu, (h1 u hu).2⟩, h3⟩
    · have hb : (decide ((calculateRank c t).2 < (calculateRank c t).1) &&
          compatibleWith (calculateRank c t) k) = false := by
        rcases not_and_or.mp h with h | h
        · simp [h]
        · simp [h]
      simp only [hb]
      constructor
      · intro hh; simp at hh
      · rintro ⟨h1, _⟩
        exact absurd (h1 t (List.mem_cons_self ..)) h

theorem none_of {α : Type} {o : Option α} (h : o.isSome = true → False) : o.isNone = true := by
  cases o with
  | none => rfl
  | some a => exact (h rfl).elim

theorem not_some {α : Type} {o : Option α} (h : o.isNone = true) : o.isSome = true → False := by
  cases o with
  | none => intro h2; cases h2
  | some a => cases h

theorem cr_none_cons {c : ℕ} {t : PreparedTest} {ts : List PreparedTest}
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] (t :: ts)).isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  exact ⟨fun u hu => ⟨(hs.1 u (List.mem_cons_of_mem _ hu)).1, cw_nil _⟩, (List.pairwise_cons.mp hs.2).2⟩

theorem cr_none_perm {c : ℕ} {ts ts' : List PreparedTest} (hp : ts.Perm ts')
    (h : (checkedRanks c [] ts).isNone = true) : (checkedRanks c [] ts').isNone = true := by
  refine none_of fun hs => not_some h ?_
  rw [cr_some] at hs ⊢
  refine ⟨fun u hu => hs.1 u (hp.mem_iff.mp hu), ?_⟩
  refine (hp.pairwise_iff ?_).mpr hs.2
  intro a b hab
  rw [Nat.gcd_comm]
  exact hab.symm

/-! ### Cofactor lists -/

theorem mem_dc_cons {p e : ℕ} {l : List (ℕ × ℕ)} {d : ℕ} :
    d ∈ A325480Modular.divisorChoices ((p,e) :: l) ↔
      ∃ k, k ≤ e ∧ ∃ d' ∈ A325480Modular.divisorChoices l, d = p^k*d' := by
  rw [Fast.dc_cons]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩
  · rintro ⟨k, hk, d', hd', rfl⟩
    exact ⟨k, by omega, d', hd', rfl⟩

theorem dc_perm {l l' : List (ℕ × ℕ)} (h : l.Perm l') :
    ∀ d, d ∈ A325480Modular.divisorChoices l → d ∈ A325480Modular.divisorChoices l' := by
  induction h with
  | nil => exact fun d h => h
  | cons a _ ih =>
    obtain ⟨p, e⟩ := a
    intro d hd
    rw [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, hk, d', ih d' hd', rfl⟩
  | swap a b l =>
    obtain ⟨p, e⟩ := a
    obtain ⟨q, f⟩ := b
    intro d hd
    simp only [mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', ⟨j, hj, d2, hd2, rfl⟩, rfl⟩ := hd
    exact ⟨j, hj, _, ⟨k, hk, d2, hd2, rfl⟩, Nat.mul_left_comm ..⟩
  | trans _ _ ih1 ih2 => exact fun d hd => ih2 d (ih1 d hd)

theorem dc_mono (e e' : ℕ → ℕ) (h : ∀ q, e' q ≤ e q) : ∀ (U : List ℕ) (d : ℕ),
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e' q)) →
    d ∈ A325480Modular.divisorChoices (U.map fun q => (q, e q))
  | [], d, hd => hd
  | q :: U, d, hd => by
    rw [List.map_cons, mem_dc_cons] at hd ⊢
    obtain ⟨k, hk, d', hd', rfl⟩ := hd
    exact ⟨k, le_trans hk (h q), d', dc_mono e e' h U d' hd', rfl⟩

/-! ### The cap only shrinks, and it bounds the new exponent -/

theorem lowest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    lowest x (a :: S) = lowest (min x a.2) S := rfl

theorem highest_cons (x : ℤ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) :
    highest x (a :: S) = highest (max x a.2) S := rfl

theorem lowest_le : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S ≤ x
  | [], x => le_refl x
  | a :: S, x => by rw [lowest_cons]; exact le_trans (lowest_le S _) (min_le_left _ _)

theorem highest_ge : ∀ (S : List (ℕ × ℤ)) (x : ℤ), x ≤ highest x S
  | [], x => le_refl x
  | a :: S, x => by rw [highest_cons]; exact le_trans (le_max_left _ _) (highest_ge S _)

theorem lowest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → lowest x S ≤ lowest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [lowest_cons, lowest_cons]; exact lowest_mono S _ _ (min_le_min h (le_refl _))

theorem highest_mono : ∀ (S : List (ℕ × ℤ)) (x x' : ℤ), x ≤ x' → highest x S ≤ highest x' S
  | [], x, x', h => h
  | a :: S, x, x', h => by
    rw [highest_cons, highest_cons]; exact highest_mono S _ _ (max_le_max h (le_refl _))

theorem lowest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), lowest x S = x ∨ ∃ a ∈ S, lowest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [lowest_cons]
    rcases lowest_mem S (min x b.2) with h | ⟨a, ha, h⟩
    · rcases min_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem highest_mem : ∀ (S : List (ℕ × ℤ)) (x : ℤ), highest x S = x ∨ ∃ a ∈ S, highest x S = a.2
  | [], x => Or.inl rfl
  | b :: S, x => by
    rw [highest_cons]
    rcases highest_mem S (max x b.2) with h | ⟨a, ha, h⟩
    · rcases max_choice x b.2 with h2 | h2
      · exact Or.inl (h.trans h2)
      · exact Or.inr ⟨b, List.mem_cons_self .., h.trans h2⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem gap_cons (N : ℕ) (a : ℕ × ℤ) (S : List (ℕ × ℤ)) (x : ℤ) :
    remainingGap N (a :: S) x ≤ remainingGap N S x := by
  unfold remainingGap
  have h1 : lowest x (a :: S) ≤ lowest x S := by
    rw [lowest_cons]; exact lowest_mono S _ _ (min_le_left _ _)
  have h2 : highest x S ≤ highest x (a :: S) := by
    rw [highest_cons]; exact highest_mono S _ _ (le_max_left _ _)
  have h3 := lowest_le S x
  have h4 := highest_ge S x
  omega

theorem valid_iff {N : ℕ} {S : List (ℕ × ℤ)} {x : ℤ} :
    valid N S x = true ↔ ∀ b ∈ S, x ≠ b.2 ∧ (x - b.2).natAbs < N := by
  unfold valid
  rw [List.all_eq_true]
  constructor
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb
  · rintro h ⟨q, y⟩ hb
    simpa using h (q,y) hb

theorem exp_le {N : ℕ} {S : List (ℕ × ℤ)} {pv : ℕ × ℤ} {y : ℤ} (q : ℕ) (hp : pv ∈ S)
    (hv : valid N S y = true) :
    (pv.2 - y).natAbs.factorization q ≤ Nat.log q (remainingGap N S pv.2) := by
  rw [valid_iff] at hv
  have hlo : ∃ b ∈ S, lowest pv.2 S = b.2 := by
    rcases lowest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  have hhi : ∃ b ∈ S, highest pv.2 S = b.2 := by
    rcases highest_mem S pv.2 with h | h
    · exact ⟨pv, hp, h⟩
    · exact h
  obtain ⟨b1, hb1, e1⟩ := hlo
  obtain ⟨b2, hb2, e2⟩ := hhi
  have h1 := lowest_le S pv.2
  have h2 := highest_ge S pv.2
  have h3 := hv pv hp
  have h4 := hv b1 hb1
  have h5 := hv b2 hb2
  have hn : (pv.2 - y).natAbs ≠ 0 ∧ (pv.2 - y).natAbs ≤ remainingGap N S pv.2 := by
    unfold remainingGap
    omega
  by_cases hq : q.Prime
  · exact Nat.le_log_of_pow_le hq.one_lt (le_trans (Nat.ordProj_le q hn.1) hn.2)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

/-! ### One more prime placed keeps a dead pivot dead -/

theorem dead_step {N : ℕ} {S : List (ℕ × ℤ)} {q : ℕ} {U : List ℕ} {pv : ℕ × ℤ} {y : ℤ}
    (hp : pv ∈ S) (hv : valid N S y = true) (h : deadAt N S (q :: U) pv = true) :
    deadAt N ((q,y) :: S) U pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  rw [Fast.rc_eq] at hu
  have hu2 : u ∈ A325480Modular.divisorChoices
      (U.map fun r => (r, Nat.log r (remainingGap N S pv.2))) :=
    dc_mono _ _ (fun r => Nat.log_mono_right (gap_cons N (q,y) S pv.2)) U u hu
  by_cases hq : (q != pv.1) = true
  · have hm : q ^ (pv.2 - y).natAbs.factorization q * u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨_, exp_le q hp hv, u, hu2, rfl⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq, if_true, List.map_cons, List.prod_cons, List.filterMap_cons]
    rw [show ∀ a b c : ℕ, a * b * c = b * (a * c) from fun a b c => by ring]
    cases prepareTest N pv.1 q (pv.2 - y) with
    | none => exact h0
    | some t => exact cr_none_cons h0
  · have hm : u ∈ remainingChoices N S pv.2 (q :: U) := by
      rw [Fast.rc_eq, List.map_cons, mem_dc_cons]
      exact ⟨0, Nat.zero_le _, u, hu2, by simp⟩
    have h0 := h _ hm
    simp only [List.filter_cons, hq]
    exact h0

theorem dead_perm_unsel {N : ℕ} {S : List (ℕ × ℤ)} {U U' : List ℕ} {pv : ℕ × ℤ} (hU : U.Perm U')
    (h : deadAt N S U pv = true) : deadAt N S U' pv = true := by
  unfold deadAt at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro u hu
  apply h
  rw [Fast.rc_eq] at hu ⊢
  exact dc_perm (hU.symm.map _) u hu

theorem dead_perm_state {N : ℕ} {L L' : List (ℕ × ℤ)} {pv : ℕ × ℤ} (hL : L.Perm L')
    (h : deadAt N L [] pv = true) : deadAt N L' [] pv = true := by
  unfold deadAt at h ⊢
  have hf := hL.filter (fun a => a.1 != pv.1)
  have hk := (hf.map fun (q,y) => q^(pv.2-y).natAbs.factorization q).prod_eq
  simp only [Fast.rc_eq, List.map_nil, Fast.dc_nil, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  rw [← hk]
  exact cr_none_perm (hf.filterMap _) h

/-- Pairwise validity of a state. -/
def PV (N : ℕ) (L : List (ℕ × ℤ)) : Prop :=
  L.Pairwise fun a b => a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N

theorem PV_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {x : ℤ} (hS : PV N S)
    (hv : valid N S x = true) : PV N ((p,x) :: S) :=
  List.pairwise_cons.mpr ⟨valid_iff.mp hv, hS⟩

theorem PV_head {N : ℕ} {T S : List (ℕ × ℤ)} {a : ℕ × ℤ} (h : PV N (T ++ a :: S)) :
    valid N S a.2 = true :=
  valid_iff.mpr (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1

theorem dead_ext {N : ℕ} {pv : ℕ × ℤ} : ∀ (T S : List (ℕ × ℤ)), pv ∈ S →
    deadAt N S (T.map Prod.fst) pv = true → PV N (T.reverse ++ S) →
    deadAt N (T.reverse ++ S) [] pv = true
  | [], S, _, h, _ => h
  | (q,y) :: T, S, hp, h, hv => by
    have hv' : PV N (T.reverse ++ (q,y) :: S) := by
      simpa [List.reverse_cons, List.append_assoc] using hv
    have := dead_ext T ((q,y) :: S) (List.mem_cons_of_mem _ hp) (dead_step hp (PV_head hv') h) hv'
    simpa [List.reverse_cons, List.append_assoc] using this

/-! ### Covers -/

/-- Every full valid completion of S by the primes U is dead at some pivot. -/
def Cover (N : ℕ) (S : List (ℕ × ℤ)) (U : List ℕ) : Prop :=
  ∀ T : List (ℕ × ℤ), (T.map Prod.fst).Perm U → (∀ a ∈ T, a.2 ∈ offsets N) → PV N (T ++ S) →
    ∃ pv ∈ T ++ S, deadAt N (T ++ S) [] pv = true

theorem cover_leaf {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {pv : ℕ × ℤ} (hp : pv ∈ S)
    (h : deadAt N S U pv = true) : Cover N S U := by
  intro T hT _ hv
  refine ⟨pv, List.mem_append_right _ hp, ?_⟩
  have h1 : deadAt N S (T.reverse.map Prod.fst) pv = true :=
    dead_perm_unsel (hT.symm.trans ((List.reverse_perm T).symm.map _)) h
  have := dead_ext T.reverse S hp h1 (by rwa [List.reverse_reverse])
  rwa [List.reverse_reverse] at this

theorem cover_branch {N : ℕ} {S : List (ℕ × ℤ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ x ∈ offsets N, valid N S x = true → Cover N ((q,x) :: S) rest) : Cover N S U := by
  intro T hT ho hv
  have hq : q ∈ T.map Prod.fst := (hT.trans hU).mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨⟨q', y⟩, ha, hqq⟩ := List.mem_map.mp hq
  simp only at hqq
  subst hqq
  have hpT := List.perm_cons_erase ha
  have hrest : ((T.erase (q',y)).map Prod.fst).Perm rest :=
    List.Perm.cons_inv (((hpT.map Prod.fst).symm.trans (hT.trans hU)))
  have hLL : (T.erase (q',y) ++ (q',y) :: S).Perm (T ++ S) :=
    List.perm_middle.trans (hpT.symm.append_right S)
  have hsym : ∀ {a b : ℕ × ℤ}, (a.2 ≠ b.2 ∧ (a.2 - b.2).natAbs < N) →
      (b.2 ≠ a.2 ∧ (b.2 - a.2).natAbs < N) := by
    intro a b hab
    exact ⟨fun e => hab.1 e.symm, by omega⟩
  have hv' : PV N (T.erase (q',y) ++ (q',y) :: S) := (hLL.pairwise_iff hsym).mpr hv
  obtain ⟨pv, hpv, hd⟩ := h y (ho _ ha) (PV_head hv') (T.erase (q',y)) hrest
    (fun b hb => ho b (List.mem_of_mem_erase hb)) hv'
  exact ⟨pv, hLL.mem_iff.mp hpv, dead_perm_state hLL hd⟩

theorem cover_cons {N : ℕ} {S : List (ℕ × ℤ)} {p : ℕ} {rem : List ℕ} {x : ℤ}
    (h : Cover N S (p :: rem)) (hx : x ∈ offsets N) : Cover N ((p,x) :: S) rem := by
  intro T hT ho hv
  have e : (T ++ [(p,x)]) ++ S = T ++ (p,x) :: S := by simp
  have h2 := h (T ++ [(p,x)])
    (by rw [List.map_append]; exact (List.perm_append_singleton _ _).trans (hT.cons p))
    (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ho a ha
      · rw [List.mem_singleton.mp ha]; exact hx)
    (by rw [e]; exact hv)
  rw [e] at h2
  exact h2

theorem cover_done {N : ℕ} : ∀ (rem : List ℕ) (S : List (ℕ × ℤ)), PV N S → Cover N S rem →
    Done N rem S
  | [], S, hv, h => by
    obtain ⟨pv, hp, hd⟩ := h [] (List.Perm.refl _) (fun a ha => by cases ha) hv
    exact fun a => Or.inl (stateMask_dead hp hd a)
  | p :: rem, S, hv, h => fun _ => Or.inr (expand_sound
      (fun x hx hval => cover_done rem ((p,x) :: S) (PV_cons hv hval) (cover_cons h hx)) _)

theorem cover_seed {N p : ℕ} {rem : List ℕ} {i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : Cover N (seedSt N i) (p :: rem)) : checkOwnerSeed N i = true := by
  unfold checkOwnerSeed ownerSeed
  by_cases hx : (i : ℤ)-((N-1 : ℕ) : ℤ) = 0
  · simp only [hx, if_true, siftMask_nil, List.isEmpty_nil]
  · simp only [hx, if_false]
    have hpv : PV N (seedSt N i) := by
      unfold PV seedSt
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨by simpa using hx, by simp only; omega⟩
    rw [hr, expand_sound (fun x hx hv => ?_)]
    · rfl
    · exact cover_done rem _ (PV_cons hpv hv) (cover_cons h hx)

/-! ### The free-order checker (shifted natural offsets, as in Fast) -/

/-- Take the prime with index m out of the list of unplaced primes. -/
def gpick : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | 0, q :: r => some (q, r)
  | m+1, a :: r =>
    match gpick m r with
    | none => none
    | some (q, rest) => some (q, a :: rest)

theorem gpick_perm : ∀ (m : ℕ) (U : List ℕ) (q : ℕ) (rest : List ℕ),
    gpick m U = some (q, rest) → U.Perm (q :: rest)
  | m, [], _, _, h => by cases m <;> simp [gpick] at h
  | 0, a :: r, q, rest, h => by
    rw [gpick] at h
    cases h
    exact List.Perm.refl _
  | m+1, a :: r, q, rest, h => by
    rw [gpick] at h
    cases hg : gpick m r with
    | none => rw [hg] at h; cases h
    | some w =>
      obtain ⟨q', rest'⟩ := w
      rw [hg] at h
      cases h
      exact ((gpick_perm m r q rest' hg).cons a).trans (List.Perm.swap _ _ _)

/-- One node: digit k+1 = dead by pivot st[k]; digit 0 then digit m = place the prime with index m. -/
def gnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        Fast.fkids N q (gnode N fuel rest) st (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

def gRange (N fuel : ℕ) (U : List ℕ) (m i lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    (Fast.fkids N q (gnode N fuel rest) [(3,i),(2,Nat.sub N 1)] (Nat.sub hi lo) lo c).isSome

def gDead (N : ℕ) (U : List ℕ) (i k : ℕ) : Bool :=
  Fast.fdeadIdx N [(3,i),(2,Nat.sub N 1)] U k

theorem fkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (Fast.decS N))) (st : List (ℕ × ℕ)) :
    ∀ (n j c c' : ℕ), Fast.fkids N p f st n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      Fast.fvalid N j' st = true → P ((p, Fast.dec N j') :: st.map (Fast.decS N))
  | 0, j, c, c', _, j', h1, h2, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv => by
    rw [Fast.fkids] at h
    by_cases hj : Fast.fvalid N j st = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact fkids_cov hf st n (j+1) c2 c' h j' (by omega) (by omega) hv
    · have hj2 : Fast.fvalid N j st = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; exact absurd hv hj
      · exact fkids_cov hf st n (j+1) c c' h j' (by omega) (by omega) hv

theorem gdead_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {k : ℕ}
    (h : Fast.fdeadIdx N st U k = true) : Cover N (st.map (Fast.decS N)) U := by
  rw [Fast.fdeadIdx_eq] at h
  unfold deadIdx at h
  split at h
  · rename_i pv hk
    exact cover_leaf (List.mem_of_getElem? hk) h
  · cases h

theorem mem_offsets {N : ℕ} {x : ℤ} (hx : x ∈ offsets N) : ∃ j, j < 2*N-1 ∧ x = Fast.dec N j := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem gnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    gnode N fuel U st c = some c' → Cover N (st.map (Fast.decS N)) U
  | 0, U, st, c, c', h => by
    rw [gnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [gnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine cover_branch (gpick_perm _ _ _ _ hg) (fun x hx hv => ?_)
        obtain ⟨j, hj, rfl⟩ := mem_offsets hx
        exact fkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => gnode_sound N fuel rest s c c' hs) st _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) ((Fast.fvalid_eq N j st).trans hv)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases hd : Fast.fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
      · exact gdead_cover hd
      · have hd2 := eq_false_of_ne_true hd
        rw [hd2, cond_false] at h
        cases h

theorem seed_map (N i : ℕ) :
    ([(3,i),(2,Nat.sub N 1)] : List (ℕ × ℕ)).map (Fast.decS N) = seedSt N i := by
  simp [Fast.decS, Fast.dec, seedSt]

/-- First-level offsets lo ≤ j < hi of the prime with index m are all covered. -/
def GCov (N : ℕ) (U : List ℕ) (m i lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi →
    valid N (seedSt N i) (Fast.dec N j) = true → Cover N ((q, Fast.dec N j) :: seedSt N i) rest

theorem GCov.of {N fuel : ℕ} {U : List ℕ} {m i lo hi c : ℕ}
    (h : gRange N fuel U m i lo hi c = true) : GCov N U m i lo hi := by
  unfold gRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    refine ⟨q, rest, hg, fun j h1 h2 hv => ?_⟩
    have h3 := fkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => gnode_sound N fuel rest s c c' hs) _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega)
      (by rw [Fast.fvalid_eq, seed_map]; exact hv)
    rw [seed_map] at h3
    exact h3

theorem GCov.app {N : ℕ} {U : List ℕ} {m i a b c : ℕ}
    (h1 : GCov N U m i a b) (h2 : GCov N U m i b c) : GCov N U m i a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv
  · exact c2 j (Nat.le_of_not_lt hj) hh hv

theorem GCov.seed {N p : ℕ} {rem : List ℕ} {m i : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : GCov N (p :: rem) m i 0 (2*N-1)) : checkOwnerSeed N i = true := by
  obtain ⟨q, rest, e, hc⟩ := h
  refine cover_seed hr hi (cover_branch (gpick_perm _ _ _ _ e) (fun x hx hv => ?_))
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact hc j (Nat.zero_le _) hj hv

theorem gDead.seed {N p : ℕ} {rem : List ℕ} {i k : ℕ} (hr : ownerRemainder N = p :: rem)
    (hi : i < 2*N-1) (h : gDead N (p :: rem) i k = true) : checkOwnerSeed N i = true := by
  have h2 := gdead_cover h
  rw [seed_map] at h2
  exact cover_seed hr hi h2

end Free

namespace Cheap
open Cert Fast Free

/-! ### Class kills: one check at the parent kills a whole set of children

At a state st with the prime C still to place, a pivot pv of st and a set zs of offsets for C:
for every cofactor u allowed at st (cap of st, unplaced rest), either the tests of st already fail,
or for every z in zs the tests of the child (C,z) :: st fail. When C does not divide x_pv - z, the
known part of the child equals that of st and its cofactors are a subset, so the child is dead at pv. -/

def fbit (m j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m j) 1) 1

def fbits : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, j, m => bif fbit m j then j :: fbits n (Nat.succ j) m else fbits n (Nat.succ j) m

def ftest (N p jp : ℕ) (a : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  fprepD N p a.1 (Nat.blt jp a.2) (fdist jp a.2)

def fclass (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (pv : ℕ × ℕ) (C : ℕ) (zs : List ℕ) : Bool :=
  bif fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0) then
    (fun others =>
      fall (fun c => fcr c [] (others.filterMap (ftest N pv.1 pv.2)) ||
          zs.all (fun z => fcr c [] (((C,z) :: others).filterMap (ftest N pv.1 pv.2))))
        (rest.map fun q => (q,lg q (fcap N st pv.2))) (fkn pv.2 others))
      (st.filter fun a => !(Nat.beq a.1 pv.1))
  else false

/-- Read n class checks: digit k (pivot index), then an 80-bit mask of offsets. Returns the union mask. -/
def hcls (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, acc, c => some (acc, c)
  | n+1, acc, c =>
    match st[Nat.mod c 16]? with
    | none => none
    | some pv =>
      (fun m => bif fclass N st rest pv C (fbits 80 0 m) then
          hcls N st rest C n (Nat.lor acc m) (Nat.div (Nat.div c 16) 1208925819614629174706176)
        else none) (Nat.mod (Nat.div c 16) 1208925819614629174706176)

/-- Children of st by prime p, offsets j..j+n-1, skipping offsets in mask. -/
def hkids (N p : ℕ) (f : List (ℕ × ℕ) → ℕ → Option ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, c => some c
  | n+1, j, c =>
    bif fvalid N j st && !(fbit mask j) then
      match f ((p,j) :: st) c with
      | none => none
      | some c' => hkids N p f st mask n (Nat.succ j) c'
    else hkids N p f st mask n (Nat.succ j) c

/-- One node. Digit 0, m: place prime m, every child below. Digit 15, m, n, n classes: place prime m,
class-covered children skipped. Digit k+1: dead by pivot st[k]. -/
def hnode (N : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) → ℕ → Option ℕ
  | 0, U, st, c =>
    bif !(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then
      some (Nat.div c 16) else none
  | fuel+1, U, st, c =>
    bif Nat.beq (Nat.mod c 16) 0 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) => hkids N q (hnode N fuel rest) st 0 (Nat.sub (Nat.mul 2 N) 1) 0 (Nat.div c 256)
    else bif Nat.beq (Nat.mod c 16) 15 then
      match gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => none
      | some (q, rest) =>
        match hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
        | none => none
        | some (acc, c2) => hkids N q (hnode N fuel rest) st acc (Nat.sub (Nat.mul 2 N) 1) 0 c2
    else bif fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) then some (Nat.div c 16) else none

/-- Chunk check: children lo..hi-1 of st by the prime with index m, skipping mask. -/
def hRange (N fuel : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) => (hkids N q (hnode N fuel rest) st mask (Nat.sub hi lo) lo c).isSome

/-- Chunk check: the classes of a class node (children by prime m covered by the union mask). -/
def hClass (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (n mask c : ℕ) : Bool :=
  match gpick m U with
  | none => false
  | some (q, rest) =>
    match hcls N st rest q n 0 c with
    | none => false
    | some (acc, _) => Nat.beq acc mask


/-! ### Soundness -/

theorem fbit_eq (m j : ℕ) : fbit m j = m.testBit j := by
  show Nat.beq ((m >>> j) &&& 1) 1 = _
  rw [nbeq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]

theorem mem_fbits {m z : ℕ} : ∀ (n j : ℕ), z ∈ fbits n j m ↔ j ≤ z ∧ z < j + n ∧ fbit m z = true
  | 0, j => by simp [fbits]; omega
  | n+1, j => by
    rw [fbits]
    cases hb : fbit m j
    · rw [cond_false, mem_fbits n (Nat.succ j)]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by omega, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · subst e; rw [hb] at h3; cases h3
        · omega
    · rw [cond_true, List.mem_cons, mem_fbits n (Nat.succ j)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨le_refl _, by omega, hb⟩
        · exact ⟨by omega, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr ⟨by omega, by omega, h3⟩

theorem lgo_mono (q : ℕ) : ∀ (f n n' : ℕ), n ≤ n' → lgo q f n ≤ lgo q f n'
  | 0, _, _, _ => le_refl _
  | f+1, n, n', h => by
    simp only [lgo, nble, Bool.cond_decide]
    by_cases h1 : q ≤ n
    · have h2 : q ≤ n' := le_trans h1 h
      rw [if_pos h1, if_pos h2]
      exact Nat.succ_le_succ (lgo_mono q f _ _ (Nat.div_le_div_right h))
    · rw [if_neg h1]; exact Nat.zero_le _

theorem fcap_cons (N : ℕ) (a : ℕ × ℕ) (st : List (ℕ × ℕ)) (jp : ℕ) :
    fcap N (a :: st) jp ≤ fcap N st jp := by
  rw [← fcap_eq, ← fcap_eq, List.map_cons]
  exact gap_cons N _ _ _

theorem fcr_cons_tup {c : ℕ} {t0 : PreparedTest} {L : List PreparedTest}
    (h : fcr c [] (L.map tup) = true) : fcr c [] (tup t0 :: L.map tup) = true := by
  rw [fcr_eq] at h
  rw [← List.map_cons, fcr_eq]
  exact cr_none_cons h

theorem fclass_dead {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) {z : ℕ} (hz : z ∈ zs) :
    fdeadAt N ((C,z) :: st) rest pv = true := by
  unfold fclass at h
  cases hg : (fguard N st rest && inP pv.1 && Nat.blt pv.2 80 && inP C && !(Nat.beq C pv.1) &&
      zs.all (fun z => Nat.blt z 80 && Nat.beq (vq C (fdist pv.2 z)) 0))
  · rw [hg, cond_false] at h; cases h
  rw [hg, cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨hgu, hp1⟩, hp2⟩, hC⟩, hCp⟩, hzs⟩ := hg
  have hz2 := hzs z hz
  simp only [nblt, nbeq, decide_eq_true_eq] at hz2 hp2
  have hgu' := hgu
  simp only [fguard, Bool.and_eq_true, List.all_eq_true, nble, nblt, decide_eq_true_eq] at hgu'
  obtain ⟨⟨hN, hst⟩, hun⟩ := hgu'
  have hfil : ((C,z) :: st).filter (fun a => !(Nat.beq a.1 pv.1)) =
      (C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1)) := List.filter_cons_of_pos (by simpa using hCp)
  unfold fdeadAt
  have hg2 : (fguard N ((C,z) :: st) rest && inP pv.1 && Nat.blt pv.2 80) = true := by
    simp only [fguard, Bool.and_eq_true, List.all_cons, List.all_eq_true, nble, nblt, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hN, ⟨hC, hz2.1⟩, hst⟩, hun⟩, hp1⟩, hp2⟩
  rw [hg2, cond_true]
  simp only []
  rw [hfil]
  have hkn : fkn pv.2 ((C,z) :: st.filter (fun a => !(Nat.beq a.1 pv.1))) =
      fkn pv.2 (st.filter (fun a => !(Nat.beq a.1 pv.1))) := by
    rw [fkn, hz2.2]; exact Nat.one_mul _
  rw [hkn, fall_eq]
  beta_reduce at h
  rw [fall_eq] at h
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have hd2 : d ∈ A325480Modular.divisorChoices
      (rest.map fun q => (q, lg q (fcap N st pv.2))) :=
    dc_mono (fun q => lg q (fcap N st pv.2)) (fun q => lg q (fcap N ((C,z) :: st) pv.2))
      (fun q => lgo_mono q 7 _ _ (fcap_cons N _ _ _)) rest d hd
  have h1 := h d hd2
  simp only [Bool.or_eq_true, List.all_eq_true] at h1
  rcases h1 with h1 | h1
  · -- the tests of st already fail
    have ho : ∀ a : ℕ × ℕ, a ∈ st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1)) → a.1.Prime ∧ fdist pv.2 a.2 < 128 := by
      intro a ha
      have h := hst a (List.mem_filter.mp ha).1
      refine ⟨inP_prime h.1, ?_⟩
      have hf : fdist pv.2 a.2 = (pv.2 - a.2) + (a.2 - pv.2) := rfl
      omega
    have e1 := ftests_eq (N := N) pv.1 pv.2 (by omega) _ ho
    have e1' : (st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2) =
        (((st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).map (decS N)).filterMap
          (fun (q,y) => prepareTest N pv.1 q (dec N pv.2 - y))).map tup := e1
    rw [e1'] at h1
    show fcr _ [] (((C,z) :: st.filter (fun a : ℕ × ℕ => !(Nat.beq a.1 pv.1))).filterMap (ftest N pv.1 pv.2)) = true
    rw [List.filterMap_cons, e1']
    have eC : ftest N pv.1 pv.2 (C,z) = (prepareTest N pv.1 C
        (bif Nat.blt pv.2 z then -((fdist pv.2 z : ℕ) : ℤ) else ((fdist pv.2 z : ℕ) : ℤ))).map tup := by
      have hf : fdist pv.2 z = (pv.2 - z) + (z - pv.2) := rfl
      have hd : fdist pv.2 z < 128 := by omega
      exact fprepD_eq pv.1 _ (inP_prime hC) hd (by omega)
    rw [eC]
    cases prepareTest N pv.1 C _ with
    | none => exact h1
    | some t0 => exact fcr_cons_tup h1
  · exact h1 z hz

theorem fclass_cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {pv : ℕ × ℕ} {C : ℕ} {zs : List ℕ}
    (h : fclass N st rest pv C zs = true) (hp : pv ∈ st) {z : ℕ} (hz : z ∈ zs) :
    Cover N (((C,z) :: st).map (decS N)) rest := by
  have h2 := fclass_dead h hz
  rw [fdeadAt_eq] at h2
  exact cover_leaf (List.mem_map_of_mem (List.mem_cons_of_mem _ hp)) h2

/-- Offset j of C is covered by some class check. -/
def ClassOK (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C j : ℕ) : Prop :=
  ∃ pv ∈ st, ∃ zs, fclass N st rest pv C zs = true ∧ j ∈ zs

theorem ClassOK.cover {N : ℕ} {st : List (ℕ × ℕ)} {rest : List ℕ} {C j : ℕ}
    (h : ClassOK N st rest C j) : Cover N (((C,j) :: st).map (decS N)) rest := by
  obtain ⟨pv, hp, zs, h1, h2⟩ := h
  exact fclass_cover h1 hp h2

theorem fbit_lor (a b j : ℕ) : fbit (Nat.lor a b) j = (fbit a j || fbit b j) := by
  rw [fbit_eq, fbit_eq, fbit_eq]
  exact Nat.testBit_lor a b j

theorem fbit_zero (j : ℕ) : fbit 0 j = false := by
  rw [fbit_eq]; exact Nat.zero_testBit j

theorem hcls_sound (N : ℕ) (st : List (ℕ × ℕ)) (rest : List ℕ) (C : ℕ) :
    ∀ (n acc c acc' c' : ℕ), hcls N st rest C n acc c = some (acc', c') →
      ∀ j, fbit acc' j = true → fbit acc j = true ∨ ClassOK N st rest C j
  | 0, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h; cases h; exact Or.inl hj
  | n+1, acc, c, acc', c', h, j, hj => by
    rw [hcls] at h
    cases hk : st[Nat.mod c 16]? with
    | none => rw [hk] at h; cases h
    | some pv =>
      rw [hk] at h
      simp only [] at h
      cases hf : fclass N st rest pv C (fbits 80 0 (Nat.mod (Nat.div c 16) 1208925819614629174706176)) with
      | false => rw [hf, cond_false] at h; cases h
      | true =>
        rw [hf, cond_true] at h
        rcases hcls_sound N st rest C n _ _ acc' c' h j hj with h2 | h2
        · rw [fbit_lor] at h2
          rcases Bool.or_eq_true_iff.mp h2 with h3 | h3
          · exact Or.inl h3
          · refine Or.inr ⟨pv, List.mem_of_getElem? hk, _, hf, ?_⟩
            rw [mem_fbits]
            have hm := h3
            rw [fbit_eq] at hm
            have hj80 : j < 80 := by
              by_contra hc
              have hx : Nat.mod (Nat.div c 16) 1208925819614629174706176 < 2^j :=
                lt_of_lt_of_le (Nat.mod_lt _ (by norm_num))
                  (le_trans (by norm_num : (1208925819614629174706176:ℕ) ≤ 2^80)
                    (Nat.pow_le_pow_right (by norm_num) (by omega)))
              rw [Nat.testBit_eq_false_of_lt hx] at hm
              cases hm
            exact ⟨Nat.zero_le _, by omega, h3⟩
        · exact Or.inr h2

theorem hkids_cov {N p : ℕ} {f : List (ℕ × ℕ) → ℕ → Option ℕ} {P : List (ℕ × ℤ) → Prop}
    (hf : ∀ s c c', f s c = some c' → P (s.map (decS N))) (st : List (ℕ × ℕ)) (mask : ℕ) :
    ∀ (n j c c' : ℕ), hkids N p f st mask n j c = some c' → ∀ j', j ≤ j' → j' < j + n →
      fvalid N j' st = true → fbit mask j' = false → P (((p, j') :: st).map (decS N))
  | 0, j, c, c', _, j', h1, h2, _, _ => by omega
  | n+1, j, c, c', h, j', h1, h2, hv, hm => by
    rw [hkids] at h
    by_cases hj : (fvalid N j st && !(fbit mask j)) = true
    · rw [hj, cond_true] at h
      cases hfy : f ((p,j) :: st) c with
      | none => rw [hfy] at h; cases h
      | some c2 =>
        rw [hfy] at h
        by_cases e : j' = j
        · subst e; exact hf _ _ _ hfy
        · exact hkids_cov hf st mask n (j+1) c2 c' h j' (by omega) (by omega) hv hm
    · have hj2 : (fvalid N j st && !(fbit mask j)) = false := by simpa using hj
      rw [hj2, cond_false] at h
      by_cases e : j' = j
      · subst e; rw [hv, hm] at hj; exact absurd rfl hj
      · exact hkids_cov hf st mask n (j+1) c c' h j' (by omega) (by omega) hv hm

theorem branch_cover {N : ℕ} {st : List (ℕ × ℕ)} {U : List ℕ} {q : ℕ} {rest : List ℕ}
    (hU : U.Perm (q :: rest))
    (h : ∀ j, j < 2*N-1 → fvalid N j st = true → Cover N (((q,j) :: st).map (decS N)) rest) :
    Cover N (st.map (decS N)) U := by
  refine cover_branch hU (fun x hx hv => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_offsets hx
  exact h j hj ((fvalid_eq N j st).trans hv)

theorem hnode_sound (N : ℕ) : ∀ (fuel : ℕ) (U : List ℕ) (st : List (ℕ × ℕ)) (c c' : ℕ),
    hnode N fuel U st c = some c' → Cover N (st.map (decS N)) U
  | 0, U, st, c, c', h => by
    rw [hnode] at h
    by_cases hb : (!(Nat.beq (Nat.mod c 16) 0) && fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1)) = true
    · exact gdead_cover ((Bool.and_eq_true _ _).mp hb).2
    · have hb2 := eq_false_of_ne_true hb
      rw [hb2, cond_false] at h
      cases h
  | fuel+1, U, st, c, c', h => by
    rw [hnode] at h
    by_cases h0 : Nat.beq (Nat.mod c 16) 0 = true
    · rw [h0, cond_true] at h
      cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
      | none => rw [hg] at h; cases h
      | some w =>
        obtain ⟨q, rest⟩ := w
        rw [hg] at h
        refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
        exact hkids_cov (P := fun S => Cover N S rest)
          (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st 0 _ 0 _ _ h j (Nat.zero_le _)
          (by rw [Nat.zero_add]; exact hj) hv (fbit_zero j)
    · have h02 := eq_false_of_ne_true h0
      rw [h02, cond_false] at h
      by_cases h15 : Nat.beq (Nat.mod c 16) 15 = true
      · rw [h15, cond_true] at h
        cases hg : gpick (Nat.mod (Nat.div c 16) 16) U with
        | none => rw [hg] at h; cases h
        | some w =>
          obtain ⟨q, rest⟩ := w
          rw [hg] at h
          simp only [] at h
          cases hc : hcls N st rest q (Nat.mod (Nat.div c 256) 16) 0 (Nat.div c 4096) with
          | none => rw [hc] at h; cases h
          | some w2 =>
            obtain ⟨acc, c2⟩ := w2
            rw [hc] at h
            refine branch_cover (gpick_perm _ _ _ _ hg) (fun j hj hv => ?_)
            cases hm : fbit acc j with
            | true =>
              rcases hcls_sound N st rest q _ 0 _ acc c2 hc j hm with h1 | h1
              · rw [fbit_zero] at h1; cases h1
              · exact h1.cover
            | false =>
              exact hkids_cov (P := fun S => Cover N S rest)
                (fun s c c' hs => hnode_sound N fuel rest s c c' hs) st acc _ 0 _ _ h j (Nat.zero_le _)
                (by rw [Nat.zero_add]; exact hj) hv hm
      · have h152 := eq_false_of_ne_true h15
        rw [h152, cond_false] at h
        by_cases hd : fdeadIdx N st U (Nat.sub (Nat.mod c 16) 1) = true
        · exact gdead_cover hd
        · have hd2 := eq_false_of_ne_true hd
          rw [hd2, cond_false] at h
          cases h

/-! ### Assembly of chunk checks -/

/-- Children lo..hi-1 by the prime with index m, outside mask, are covered. -/
def HC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask lo hi : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, lo ≤ j → j < hi → fvalid N j st = true →
    fbit mask j = false → Cover N (((q,j) :: st).map (decS N)) rest

/-- Children in mask by the prime with index m are covered. -/
def CC (N : ℕ) (U : List ℕ) (m : ℕ) (st : List (ℕ × ℕ)) (mask : ℕ) : Prop :=
  ∃ q rest, gpick m U = some (q, rest) ∧ ∀ j, fbit mask j = true → fvalid N j st = true →
    Cover N (((q,j) :: st).map (decS N)) rest

theorem HC.of {N fuel : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask lo hi c : ℕ}
    (h : hRange N fuel U m st mask lo hi c = true) : HC N U m st mask lo hi := by
  unfold hRange at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q, rest, hg, fun j h1 h2 hv hm => hkids_cov (P := fun S => Cover N S rest)
      (fun s c c' hs => hnode_sound N fuel rest s c c' hs) _ _ _ lo c c' hc j h1
      (by show j < lo + (hi - lo); omega) hv hm⟩

theorem HC.app {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask a b c : ℕ}
    (h1 : HC N U m st mask a b) (h2 : HC N U m st mask b c) : HC N U m st mask a c := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hl hh hv hm => ?_⟩
  by_cases hj : j < b
  · exact c1 j hl hj hv hm
  · exact c2 j (Nat.le_of_not_lt hj) hh hv hm

theorem HC.one {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask j q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) (h : Cover N (((q,j) :: st).map (decS N)) rest) :
    HC N U m st mask j (j+1) :=
  ⟨q, rest, hg, fun j' h1 h2 _ _ => by
    have : j' = j := by omega
    subst this; exact h⟩

theorem CC.of {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {n mask c : ℕ}
    (h : hClass N U m st n mask c = true) : CC N U m st mask := by
  unfold hClass at h
  cases hg : gpick m U with
  | none => rw [hg] at h; cases h
  | some w =>
    obtain ⟨q, rest⟩ := w
    rw [hg] at h
    simp only [] at h
    cases hc : hcls N st rest q n 0 c with
    | none => rw [hc] at h; cases h
    | some w2 =>
      obtain ⟨acc, c2⟩ := w2
      rw [hc] at h
      simp only [nbeq, decide_eq_true_eq] at h
      subst h
      refine ⟨q, rest, hg, fun j hj _ => ?_⟩
      rcases hcls_sound N st rest q n 0 c acc c2 hc j hj with h1 | h1
      · rw [fbit_zero] at h1; cases h1
      · exact h1.cover

theorem CC.union {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h1 : CC N U m st a) (h2 : CC N U m st b) : CC N U m st (Nat.lor a b) := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine ⟨q, rest, e1, fun j hj hv => ?_⟩
  rw [fbit_lor] at hj
  rcases Bool.or_eq_true_iff.mp hj with h | h
  · exact c1 j h hv
  · exact c2 j h hv

theorem CC.cast {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {a b : ℕ}
    (h : CC N U m st a) (e : a = b) : CC N U m st b := e ▸ h

theorem CC.zero {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {q : ℕ} {rest : List ℕ}
    (hg : gpick m U = some (q, rest)) : CC N U m st 0 :=
  ⟨q, rest, hg, fun j hj _ => by rw [fbit_zero] at hj; cases hj⟩

theorem node_cover {N : ℕ} {U : List ℕ} {m : ℕ} {st : List (ℕ × ℕ)} {mask : ℕ}
    (h1 : HC N U m st mask 0 (2*N-1)) (h2 : CC N U m st mask) : Cover N (st.map (decS N)) U := by
  obtain ⟨q, rest, e1, c1⟩ := h1
  obtain ⟨q', rest', e2, c2⟩ := h2
  rw [e1] at e2
  cases e2
  refine branch_cover (gpick_perm _ _ _ _ e1) (fun j hj hv => ?_)
  cases hm : fbit mask j with
  | true => exact c2 j hm hv
  | false => exact c1 j (Nat.zero_le _) hj hv hm

end Cheap

theorem r36 : ownerRemainder 36 = 23 :: [11,13,5,7,17,19,29,31] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_0 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 0 4 :=
  Cheap.HC.of (fuel := 8) (c := 0x1000000000054b6fe5b74200000000000249012480023f300000000000181000003100000000007676ff7ff4026f33000000000020200040402000000000057dffb3fb7020f00000000000500000a003000000000072ffff65f7020f33000000000020310108003000000000005046823412000000000012ca9654b2031f3000000000057b5eb6bd2112f000000000037ffff7ffb110f000000000017ffff7ffd110f000000000007ffff7ffe110f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_4 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 4 6 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000000001b7ffff7fdf110f0000000000001820410610000000000f3e7df3ee9021f0000000000409084214810000000000b56f7b5ea7022f0000000000004460188c10000000000f73b9f6763025f0000000000008020014030000000000f75fdf7eaf020f0000000000200000400420000000000d7fdff3feb020f0000000000000008000230000000000f7fef77fed020f0000000000000020000130000000000f7ff5f7fee020f11000000000010384020602000000000060040040081000000000087c3b71f87030f110000000000f5fffd7bef010f000000000080000000002000000000077fffe7fef020f0000000000000800000030000000000f7f7ff6fef020f10000000000210600400c30000000000d6f9ff2de3020f00000000003245922c812000000000045ba6d5366121f000000000021084210801000000000016f7bd6f6b022f000000000000008800001000000000007ff777fee020f0000000000f15c246de2117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_6 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 6 11 :=
  Cheap.HC.of (fuel := 8) (c := 0x330000000038222a70415420000000007d5558f3aab020f000000000262004c48091000000003d95bfb333f6024f330000000003a0641f408820000000000579be03b37020f33000000001ef73def7b9e112f0000000008838020110010000000016747fdf6ce0026f000000000302548614a92000000001cf4ab796956020f33000000000004000018002000000001ff3ffbf65ff020f33333000000001ef6bdaf795e112f333000000000242002100901000000000db5fede7e6f023f3333000000000ef7bcef7ade112f30000000007b7ffff7f7f110f00000000000064085c0010000000001f79bf72380026f3330000000000240100090010000000003d3fedf76bf021f30000000002103080040c10000000001e7cf7e7bb3021f3330000000000f7bdce7b9e112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_11 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 11 12 :=
  Cheap.HC.of (fuel := 8) (c := 0x33000000002400000040002000000000000854100401000000005bd77abe37bc036f000000000040000000003000000007fb5ffff77ff220f3000000004302081040861000000003cf5e7ef3779021f000000000010400020902000000007fe7b7ff576f020f3000000001280090004a02000000006d77f6bf735f023f30000000008150610220c30000000000009000012020000000077e269ef44d3030f3000000000e3280bc640120000000001c57f4312fe020f3333000000005ed5a5af62d2112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_12 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 12 14 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000008915891a0b0020000000172e276e55480020f00000000088380201300100000001f6747fdf4ce0026f000000008610d90c05b220000000179e526f35a4d020f000000000df2b2b04f95200000001f2044d4f106a125f3300000000004018200080100000001ffb7e7cf5f7f026f10000000109248610590c200000000f69379ed06f3020f3333200000001daf4bded5a5e112f000000002000bb4000003000000005ff744bf6000020f300000000000080020100300000000fef77ffd6ee0020f00000000200000000000200000000dff7ffbf6fff020f00000000080000000000300000000f7f7ffef6fff020f000000000542180204303000000002820665040cc200000000d29581a52b03030f00000000108100200200300000000ef76ffde6dff020f000000000011030020063000000001fe6fcff4df9020f000000000084a118424010000000000735ee72daf022f000000003ef7ffa66def117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_14 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 14 17 :=
  Cheap.HC.of (fuel := 8) (c := 0x33000000050212da0625a0200000002fce525f85a40020f000000078c802f18405c2000000007357d0e63fa0020f33300000000c885c1900b8320000000037723e6e647c020f33200000003ded7bdee6bde112f400000000004000000000300000000ae03015e060020000000350b4fea139e0030f00000003c7871e3c38f1200000000387061c3070e122f3000000018b162458316210000000274e1d3a70e9d022f000000020c0102000300100000001f3f6f9ff3cff023f333000000000315638a318510000000000e29c750e3a023f33000000000004183020c12000000000013e7cf1f3c122f300000003def731ef3b98112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_17 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 17 19 :=
  Cheap.HC.of (fuel := 8) (c := 0x3400000000004000000000300000007feb7fffb7fe0220f300000004001080002110200000003ffe777fb5eef020f33322200000003def7b5eb7bda112f40000000014008128000030000000108004210100020000000663f73cc56000030f300000004000480201000100000003fef37fdd6fe0025f00000000200000000000200000007dff7ffbd7fff020f00000000080000000000200000007f7f7ffed7fff020f0000000116024224148420000000400e588014b10100000002e91035d0206b030f00000007fff7fffc7fff015f000000000184103100061000000001e73efcc7df9025f0000000000008a00010420000000000f775fd7eeb020f000000033ef7ffa47def117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_19 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 19 20 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000000377e7dfb77000200000004081020400000122f30000000002001000000030000000671b3ad956c80200000001884442621300031f000000010030f20271e0200000006fec70df50e00020f000000048b201916523220000000374d6e6e12dcd020f300000005292141424a52200000002d6d6b6b535ad021f300000005006003001a00200000002ff97fcb765ff021f3000000000200100000043000000046d23691148da20000000390d486e43721031f30000000000937141266220000000007648eb6591d020f333000000035af6b5a57b5a112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_20 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 20 21 :=
  Cheap.HC.of (fuel := 8) (c := 0x34000000010000c2000000200000000a04221c000001000000061fb51c2f7800030f33300000000100090201160200000007eff74fcf6e9f020f00000002c583122c58b11000000053a74e9c3274e022f300000000d00000a000032000000072ff7fe4f7ffc020f00000002301024402048100000005cfe7db8f5fb7020f330000000000c0f647322d100000000003709a84dc2021f0000000000113cc9664d1000000000006c32619b0021f3000000019ef798cf7bcc112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_21 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 21 23 :=
  Cheap.HC.of (fuel := 8) (c := 0x343000000042eb3283d6600200000003c144d7821800120f30000000248d0491a0923100000005b723b6a576dc024f000000003c01a00f0078100000007c3f61fb07f87021f300000004c1a60d1069831000000033e51f28f167c021f300000000008000000020200000007ff77ffb77fdf123f3333000000038ef3bd8779de112f0000000302a1e0540000100000000fd561f8b0000024f3000000073020080e6240100000000ced7f7d11da0026f00000000300400404800200000000014110021220100000007ce92ef9d25dc030f000000012024624048c4300000004d082098104132000000020f50941e3328130f300000000430208104086100000007bcf5e7cf3f79021f00000004542082841150100000003abd7755b6eaf024f300000001582002804005200000006a7d7fd4f3ffa020f000000004c8389916132100000000b374764e0ecd024f33333300000003ded6a5cf6b52112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_23 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 23 26 :=
  Cheap.HC.of (fuel := 8) (c := 0x43000000017a04bd825ec010000000684f3407d2120023f30000000404a021012809100000003fb57d8fe57f6021f3333300000003def7b9ef7bdc112f33000000014002005002802000000021850e2871400100000004a3a51c286900031f00000006dcb376ed5ba0100000001224488122440022f3300000000089600012c00100000007f761feee53ff020f00000001190430803208100000006e6f3ce7d4df7026f000000002040800200082000000001fb77efd7bf7122f3300000003daf7bced7bde112f333000000020a3214147628100000005f5c4eb6b09d7020f300000000100000000040100000007eff7fd7f7fbf024f330000000000204001020430000000007d7bf7e7d7b122f3300000003def6bd6f7b5e112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_26 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 26 27 :=
  Cheap.HC.of (fuel := 8) (c := 0x400000000200000c000003000000079ff7fb3f7800020f00000000001010403000100000007dfe7ebbf4c00020f00000000000000200000300000007eff7fbdf7e00020f00000000180008000600300000007e3f7f3ff7980124f00000001200002440000100000006ddf7f9bb7fc0020f000000008800400022003000000077777bbff5df0124f000000012c2250963128100000006d395ab694ed0022f00000000180040810204100000007e7d7bb7e7df8023f00000000000000002000300000007ffe7fbff5ffe020f00000002000000000208200000005fff6fbff7df7020f00000004290222140531100000003d6f599eb7ace022f1000000000020000040003000000040044500018b0100000003ff93a3ff274f030f00000004310008420010300000003cef7f39d7fef020f00000000408142000810100000007bf76b9fb77ef023f100000003ffd7fbff3fff010f00000000181100300200300000001e7e6fbcf5dff020f0000000018100808060430000000067e7f3f771fb124f0000000008020010000010000000037f5fbef7bff020f000000000000814000023000000000ff77abf7efd020f0000000002000884001130000000000004240000420000000005f7b13b7f6a030f0000000002040810200210000000001f3f3ef5fbd023f00000000000010a0000130000000001f7eb5f7fde020f3000000058906a3db121d117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_27 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 27 28 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000065db376ed5000100000001224481122000022f300000005026683374180100000002f99174c83e00023f00000001020400102040300000006fcf3f7ef5fa0122f5100000002e5d572fe397c1000000050a0285014280023f00000004082041020810200000001e646327913cc100000002119084846423031f3300000000210010020020200000007def7e7bd7fdf020f300000001190430803208100000006e6f3c77d4df7026f00000000224481122448200000000ddb376ed4bb7122f3333000000035ad6b5ad6b5e112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_28 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 28 29 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000020502042850002000000057af5ebd72000122f3430000000644260c885c18100000001bb91e37723e0020f00000004e080a9c115531000000031f75463e6aac020f0000000000000000020010000000001f66fbf7ddf020f0000000001f66fbf7fdf010f00000000204001020408100000007dfb66efd7bd7022f000000000000000002001000000000006efbf7dfe020f000000000000008000001000000000006ef3f7ffe020f00000000084003801092100000007f7b66c7f6f6c026f000000003c01a00f0078100000007c3f60ff07f87021f00000000c046003011801000000073fb1edcf6e7f021f00000000020088800401100000007fdf7673f7bfe026f3000000070030844c0061100000000ffc76bb17f9e026f000000005c3280b85501100000001a3c56f470afe020f331111110000000004000020400120000000000d1a3460d1a100000000022448912244032f33000000035ab4adad5a5e112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_29 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 29 31 :=
  Cheap.HC.of (fuel := 8) (c := 0x43000000004402a0150000100000007abf51fea7e00021f00000000000000002000200000007ffe7bfff5ffe020f100000001020401122860100000006fdf3b6ed579f023f00000000408102000810100000007bf76bdfb77ef023f00000000001038000070200000001ffe787ff5f8f020f0000000000042100040010000000001f39eff7bdf025f00000005afe7a7fb5fdf117f2243000000049964cf267930100000003661310d906c0021f0000000722639139489c100000000dd844ec63762023f000000044c1508983b11200000003b3e2576744ee020f3300000003b766ddab76ed100000004489102440912022f000000077f849ef7097d200000000807341007682020f00000000cd6219ac03351000000033295c6533cca024f000000000d3441a7003410000000072c39e5877cb024f333300000003ce671de7339e112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_31 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 31 34 :=
  Cheap.HC.of (fuel := 8) (c := 0x34300000000100002004000300000007ebf5fdff3f80124f00000000427421be10c0100000007bc81de416f20023f000000012a00c0495010200000006d5b53fb62fe8125f300000004000010001030200000003fff5e7ff6fcf020f3000000028081400020201000000057f74bfbf5fdf023f300000000100000000000300000007eff5fffd7fff225f00000000140056080810100000001ebf5a9f757ef026f3333000000035ab5b5ad5bda112f3233000000012dd438896ee3200000006d2228776111c025f300000004400008000211200000003bff6f77f7dee020f333300000002def6bd6f7bde112f24240000000500447a0218e0100000002feb305fd6700020f400000007eff57fff7fff215f3300000002481240120490100000005b7e53f6d7b6f021f300000007eec73efd763d2000000001130410009c2125f333300000002daf53d6d7ade112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_34 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 34 37 :=
  Cheap.HC.of (fuel := 8) (c := 0x34300000000102008602440100000007edc7f79f5b80026f300000000dc041b9003701000000072363e46f7c80024f3300000000a200004400022000000075de7febb7ffc020f30000000647810c8e1218200000001b866f3706de6020f0000000060854120010a1000000039f62bedf3ef4026f3300000001dc67bcee3bde112f23000000042c0064085c00100000003d1f39bf723c0026f3000000041421c8286b90200000003ebc237d7146e020f3330000000706914e0c229c200000000f962b1f25d63020f000000002022c94055922000000005fd136bf226d020f3000000001493a02935402000000000b605fd648bf020f3000000000001000042003000000000000998a0132200000000000266753ccc030f00000003dce3bdee71de112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_37 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 37 38 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000002234053110000100000001dc97acee0000022f4000000041202491120002000000036dd5b6ee5000124f300000004d240f9b441003000000032597064b3e00020f00000000080400120800300000007f6d3ffed77e0020f00000002108021084210100000005ef53def73dec022f00000001084090842148100000006f7956f7b5eb4022f0000000401c108034210300000001000002000104100000002fe1675fc3ce8030f00000000200000400040300000007dfd7dfbf7fbc020f00000000408100040810100000007bf56fdfb77ec023f000000008000000040003000000077fd7feff3ffc020f00000000410140020280300000007bed6bf7d7d7c020f100000007dfd7ffbf7ffc010f00000000080000000000300000007f7d7ffef7ffc020f1100000006ed10fdd221f830000000112c302255604020f00000001010082000104300000006fed77dfd7ef8020f00000000488000900000300000007b757ff6e7ffc020f00000000000400000800300000000ffd3ffff67fc020f00000000018400d600682000000001e53ff297d94124f000000000084442221001000000000053bbdd5eec021f00000000000010000004300000000001201900c802000000000045ee6f7370131f000000000000420000802000000000017bdff7f78020f0000000236d15c246de0117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_38 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 38 40 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000040160900900001000000037e176ff67000026f33300000001440000880000200000006bb77fd777ff0020f00000001200082000100200000006df777dbf7ef0020f333000000035e77bdaf7bd0112f3000000020300549010002000000057cb7ab6f6000125f300000002240091224400200000005d3b76edd3b00122f00000000280540500a80300000000028200070400200000007d430bfa87160030f300000004201200090800100000003dfa5eff677f8023f300000000020000000008100000007fdb7ffbf7ff0024f300000002b100a00162101000000054eb75ffa1de8026f3330000000356b7adab7bd0112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_40 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 40 43 :=
  Cheap.HC.of (fuel := 8) (c := 0x330000000608229c1a4500200000001f2d563e53a80020f00000001000402000a00200000006fbf2fdff7580020f3333300000003daf6bdef7b00112f333300000001040040080080200000006f9f7bdf77f40020f30000000015265cb972c020000000028d1a3460900122f00000003dcf7bdef7bc0112f30000000400e0900900001000000037e176ff67000026f3000000008e15da4478e020000000770a225bb0700125f00000002000000000800100000005fef7bfff77e0024f000000010e1085084380100000006f0e778f73c60023f00000000020088800400100000007fcf7773f7be0026f300000000108008210000300000000203540404a80200000001ce42b79e1560030f33000000035eb7bdaf5bc0112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_43 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 43 48 :=
  Cheap.HC.of (fuel := 8) (c := 0x3333330000000008000004000020000000356f7bdeb7000122f333333000000000002040000002000000039ef5b9ef7800122f3000000000403004a0400200000007daf4ffb57800020f3333000000004000002000002000000039ef7bdcf7800122f333400000002210000420000200000005cef7fbbd7e00020f333000000024000012000002000000018ef7b8cf7a00122f330000000050b0a0a37100200000007a6475f5c0e00020f00000002010048824400200000005f6e7b77d3b00021f300000001004040421200200000006f7b7bdbd6d00021f00000000122010244000200000007e5d7efcb3f00020f0000000000010000000030000000077f6ffff7700223f300000003d6e7bdef7300112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_48 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 48 50 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000018004106000001000000047df3ef9f4000021f00000000200081020000100000005dfb77efd4000023f1000000049024810400001000000016fd37edb4000021f000000006001000040002000000059d96ffdf0000127f00000000080000900000300000006b7f7ff6f6000020f00000000000000200000300000006eff7ffdf6000020f00000000c1a10c6240001000000063a56f39d2000022f000000008000010400003000000067df7fefb6000020f0000000201100a804000100000004fea7f57f2000021f100000004404200800000300000002bfb5f77f6000020f000000008034010040003000000007fc3feff0000020f000000022091542440002000000048906a3db0000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block15_50 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,15),(2,35)] 0 50 71 :=
  Cheap.HC.of (fuel := 8) (c := 0x300000002414049280000100000001b6b7b6d70000024f40000000200000c000000200000001ffd7f3ff0000020f00000000c000018000002000000033ff3fe7f0000020f33300000000124018200000300000000080520100000200000003e5b2c7cb0000030f00000000000030000000200000003d6d38deb0000122f) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem seed15 : checkOwnerSeed 36 15 = true := by
  have h := Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block15_0 block15_4) (Cheap.HC.app block15_6 (Cheap.HC.app block15_11 block15_12))) (Cheap.HC.app (Cheap.HC.app block15_14 (Cheap.HC.app block15_17 block15_19)) (Cheap.HC.app block15_20 (Cheap.HC.app block15_21 block15_23)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block15_26 (Cheap.HC.app block15_27 block15_28)) (Cheap.HC.app block15_29 (Cheap.HC.app block15_31 block15_34))) (Cheap.HC.app (Cheap.HC.app block15_37 (Cheap.HC.app block15_38 block15_40)) (Cheap.HC.app block15_43 (Cheap.HC.app block15_48 block15_50)))))
    (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_0 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 0 5 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000080000000003000000000057fffeffec220f0000000000000210842110000000000f7bdee7bce022f0000000000100000040010000000000e7ff7efbef021f0000000000110808200020000000000e6f7f6ddef020f30000000000d7bf7efdeb113f3000000000000001000402000000000077dfeeffb7020f000000000077fffeeff7010f000000000075dffeeff7114f311000000000000050000801000000000037fafeff5b024f1000000000035ff9effcb114f311000000000000050000801000000000017fafeff5d024f00000000000088000100200000000001777fefeed020f000000000015ff9effcd114f000000000007fffefffe110f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_5 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 5 9 :=
  Cheap.HC.of (fuel := 8) (c := 0x330000000004204a1064082000000000bd735ee9af7123f33333000000000de77bdef6bd112f3000000000777fffeff7f110f30000000003f5fffeffbf114f0000000000004210840020000000000f7bdee7bc0022f00000000002142840a101000000000156bd7af5c0023f0000000000001200900010000000001b7edfe6fd8021f0000000000010200604010000000001f4fdfe9f9f024f0000000001100002210020000000000e77ffcdedf020f0000000000000200004420000000001f7ddfeff9b020f10000000001f7fbfedfdf015f110000000000100000040010000000001e7ff7efbdf021f11110000000000400240100010000000001b7fdbeeddf021f0000000000008000000020000000001f77ffefedf020f0000000000104004200020000000001e7bffadf5f020f0000000000000200000010000000001f7fdfeff9f024f1000000000035581eac0f114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_9 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 9 12 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000001f00ef80700020000000020f7107e8000023f3000000007d85fed6f768200000000025201280094023f3330000000008120000102410000000077e5ffdee7db026f0000000008022284001410000000077f5dd7ae7eb026f33000000003dc77bdee7bd112f000000002133094662002000000001cc4f6b899c0020f33000000000202140400682000000003df5cbfafb97020f333333000000003de75bdef3ad112f000000000000208004001000000001bf7df7ef980024f3000000001ff6fffefdff010f1000000000040000000003000000001fb7fffe7dff020f0000000008421084200810000000007b5ef7adcf7022f000000001bf4fdfe7cff114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_12 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 12 15 :=
  Cheap.HC.of (fuel := 8) (c := 0x100000001dff7fffe8000215f300000000291620723c00200000003c6e1df8c8200020f000000032c54b972a5c0200000000d1a3468c1a00122f0000000366859b362cd8200000000993264c89320122f333000000018001020002063000000027ff6fcfebdf9020f3000000024f048c960919200000001b0f37360b6e6020f000000002051c40a1881100000001dfa63bf4877e024f33300000001ada77ad697bd112f0000000011837a18c400200000001ce7485e61800022f00000001dff7fffedfff116f0000000002841460a0001000000007d73eb9e4000021f00000000004042020000200000000f7b7bdfcef00121f300000000000000000100200000000fff77ffeeeff020f1100000000003000002000100000000ffc7fffe8fff020f00000000408204100081100000000bf75fbeecf7e021f00000000003401e00d001000000001fc3fe1ee0ff021f0000000077f53bfe8dff114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_15 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 15 19 :=
  Cheap.HC.of (fuel := 8) (c := 0x10000000040820450200010000000ebf75fbaac000021f000000000801400a000010000000fd7f6bff0fc00021f0000000000002100100010000000ffdf7defaefc0025f0000000000000000400020000000fffd7fffabffc020f3230000000feff77ffaffdf011f110000000008000000000020000000ff7f7ffeaffff020f000000002921490a0852100000003d6d6b6f0b7ad021f2220000000addd56eeab777114f3000000000b00021400003000000041010c820200020000000ae4e735c8c000030f00000003a7469d38700020000000c18b162c48800122f10000000fddf7fffcffc0215f330000000080000000020010000000f7ff7effcfdff024f30000000050004020008120000000faff7bf5cff7e020f3332300000006bde76b5cf7b5112f0000000558163af02c0020000000287e1c50e5000020f00000007dff7fffe7fff116f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_19 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 19 21 :=
  Cheap.HC.of (fuel := 8) (c := 0x33433000000050a00804a141910000000af5f37fa4ebe6026f0000000640600c80c419300000000a000214000422000000091f95d22e3ba4030f0000000000800000000030000000fff777feeffff220f0000000200004000108820000000dfff7bbeeef77020f30000000600301a880060100000009ffc7e562ff9f026f33000000000610fb087c8410000000009e704e6827b023f3300000007b5e17bcaf4bd112f3340000000fd7f7fff6ff00215f000000011c33b480f1c020000000ee1c44b760e00025f10000000fdfb7fff6fff8215f333000000038a1450c2871420000000c75e3af1478eb021f40000000fdff7fff2ffff215f1000000001c776910c3bb200000001c38096e61c44025f33300000007b5a77bd2d7bd112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_21 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 21 23 :=
  Cheap.HC.of (fuel := 8) (c := 0x10000000000008200000010000000efff77dbee000020f000000000801400a000010000000fd7f6bfb4fc00021f0000000ffdf7ffbeffc0014f0000000004040084801010000000ffbd3ff3a7fec024f3000000005202101480a410000000fadf56faa7f5b021f110000000008000000000010000000ff7f7ffaeffff020f0000000001800c002003100000003fe77f3be9ffc021f000000002000000000002000000005ff7ffbef7ff120f330000000a99954c8ea667100000000444022201110024f3440000000b5252b2d49680100000004a9a54d0a6900021f0000000e18f0d786bc00100000001e507285843c0021f30000000c8610d90c25b220000000379e526d2da4d020f330000000050004000008120000000faff7bf5eff7e020f0000000a6cd3669834d910000000593249944cb26021f332300000006b9e57b5cf6bd112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_23 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 23 25 :=
  Cheap.HC.of (fuel := 8) (c := 0x33300000000a144142c828410000000f5e93ead27d78024f330000000210028420058810000000deff53adefa77020f3300000000380054186000100000000c7f7aae68fff026f333300000007bdc73adee79d112f330000000054040028080020000000100808204110010000000ea9737d52e6c0030f000000022c47045a8e0010000000dd2b0fb2471e0020f000000020090040024002000000045a02d11688b4100000009a5452a685348031f3000000095b002b60256c100000006a4f6d41eda93024f330000000201005644020010000000dfef7a91afdff026f000000017e03f05e02fc10000000681f40f207d03021f000000000080040020012000000006a63531a88d41000000009514a864472a031f333300000007bcc67b5e673d112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_25 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 25 27 :=
  Cheap.HC.of (fuel := 8) (c := 0x10000000100000280000020000000ebff7f97ef800020f0000000000000040000010000000fdff7fbbefc00020f30000000005000800400a10000000ffaf7d3febff5021f100000000fff7fbfeefff010f30000000a1ca50a5287291000000018350c1ac60d6024f330000000f0511e0e23c00100000000f8e61d1cc3c0024f300000008ddf4f9c6eff7200000007220104381008125f30000000482240120890410000000b7dd3ecde76fb021f333333300000007bde569def6b5112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_27 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 27 28 :=
  Cheap.HC.of (fuel := 8) (c := 0x440000000000404200800010000000effb7b5fe6000020f30000000220842118420010000000dcf73d6e6bc00022f0000000400820004040030000000bfd75f7fafbc0020f00000008420084200842100000007bde773def7bc022f10000000ffff3f7feffdf016f0000000000008000010030000000010000020020010000000feff677defcff030f000000080000900001a0300000007fff727fefe5f020f000000020500000a000830000000dfaf7f3f4fff7020f0000000180000100000630000000e7ff7f4fefff9020f0000000080000000000230000000f7ff7f6fefffd020f00000006500004200019300000009aff7f35effe6020f0000000494a4a504292910000000b6b5352dad6d6021f0000000008000000000030000000ff7f7f7eeffff020f0000000002000000000030000000ffdf7f7faffff020f000000001000800400202000000002e017008805c10000000fc1f607f07f83031f00000001084211840108100000000f7b5e67adef7022f000000000006000008003000000003ff1f7fef3ff020f000000000002a014008810000000001f557eaff57021f0000000000401200802430000000000b7e5fe7fcb020f000000000000000040022000000000077f7febff5121f00000000001084200840100000000000773def7bd022f000000046de2b048dbc5117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_28 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 28 31 :=
  Cheap.HC.of (fuel := 8) (c := 0x130000000bef65b7b6fbdb100000000109008480424024f10000000040820450200010000000ebf75dbaec000021f20000000100000000040020000000ef7f7dffefb00124f30000000000000000010020000000ffff75ffefeff020f10000000200000000000810000000dfff7dbfefff7020f00000000042000080000200000003fbd7dff6bfff020f00000001884210c4011820000000077b5cf3adee7022f00000000003401e00d001000000001fc3de1ef0ff021f0000000a77f51bfe9dff114f3000000081122448810001000000076ed5ab76e000023f220000000001400002840010000000ffeb5effc7bff020f1100000001008004400201100000000ff77ebbeddfe021f230000000a10a50856842b1000000014750a3a851d4024f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_31 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 31 34 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000021eb047d6080010000000dc145b828f400025f0000000fdff5fffeffff116f120000000100200204400010000000efdd6fdfabfc0020f0000000240044810890010000000dbf72b7ee76f0024f1310000000080000000020220000000f7ff6fefefdfd020f0000000100000000020020000000efff6ffbefdff021f0000000010000000000020000000feff6ffdeffff020f33330000000bed34f69efb4f114f430000000100000200008420000000efff73dfeff7b020f00000002000600000c0820000000dfff17bfef3f7020f0000000040814004081010000000fbf763dfaf7ef023f0000000080000000000220000000f7ff77efefffd020f0000000002000000000020000000ffdf77ffaffff020f0000000000200844400020000000000d777babfef020f0000000d7ff738faffef117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_34 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 34 37 :=
  Cheap.HC.of (fuel := 8) (c := 0x230000000604003060c100200000009f3e7cf9e3e00122f333300000009162592284b24200000006e9c26dd2b4da020f33300000007b5e77bdaf7bc112f120000000403211908c80010000000bdcd2e6f63400021f00000008000210040400100000007fdf1effafbc0020f0000000480000120090020000000b7fd3fedef6fc021f30000000000000000010020000000ffff37ffefeff020f10000000400200000080010000000bffd3fefef7ff021f0000000008000000000020000000ff7f3ffeeffff020f00000000002020000040100000003ffd3dffebfbf020f000000000400290800522000000001000042000081000000006bf3d2d6f7a5030f330000000addd16eeeb777114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_37 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 37 38 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000050802034a900010000000ab7d5fcb46800026f0000000a03074460e800100000005dcd0bb9e1400024f00000004d84309b4860020000000b2594f64a79c0020f30000000c08068100f020100000003f7d07efe0fdc024f30000000941052020a504100000006bed2d7de5af8024f33000000090a0112040224300000000100200205400200000006e5d4edcaa9d8030f3333000000079dc673cef738112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_38 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 38 39 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000c004818000010000000bf3b7b7e68000020f0000000210b22520600030000000d6f05dade9000020f40000000088204430200020000000f5797bbcedc00124f0000000c0020030018002000000035512e8d64600100000000a2851428a100031f0000000080210842108010000000f7b96f7bcef00022f0000000000000002000030000000ffeb7fffcffe0020f0000000018118030230030000000fe7267fcedcf0020f000000018010c028601020000000e7f873fd69fe8124f10000000008810010060030000000ff734ffeee9f8020f0000000088004110018030000000f77b73eeefe78020f0000000204000408004830000000dfbb7dbf6ffb0020f0000000204000020408020000000dfbb7efdebf78023f000000080080060030002000000033711b0ccc668100000004c82641320990031f000000048024012009002000000034012009006801000000083f81fe0ef078031f0000000008005004002820000000273a5a130d2d010000000d84120ec22d00032f000000000c0401800030100000007f3b3fe7e7fc8025f000000018820c434221820000000277973bca9de0124f00000000000030008060300000000ffb7cffe6f98020f000000004012029014802000000003fa5fd6ee378121f000000001101042200083000000000eb6fbdcfdf0020f000000000400020000002000000000bb7fdfefef8024f00000000012647024c083000000000691b8fcb370020f0000000000002000000020000000003b7dffeffb8020f0000000b121547b62438117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_39 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 39 44 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000020040c40081003000000080401300c0200200000005f1b60bf27c00030f3330000000020000000000030000000057f7fffef700225f00000001400000a40000200000006b5e77b5af700122f300000002000010200000200000009fbf7efde8000122f33310000000400002048000010000000b7bf7dbb6ff80026f4300000000001000000800200000003b9e779def780122f333000000003080840c204010000000fcd767bf2df80021f33333300000007bde67bdef700112f333300000008000000002000100000007fef6fffedfe0024f0000000008000010110020000000ff6f77feeeee0020f33333300000007bce67bdef320112f30000000200042108420020000000def73def6bc00022f0000000000010004020020000000ffd76fffafdc0020f13110000000020002000004020000000fdf77dfbeffb0020f0000000080040000010020000000f7f73ffdefef0021f33330000000bed35f69efb40114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_44 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 44 46 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000000f1c66ff7ce000200000000439100821000125f330000000100000048000020000000edff6ffb6fc00021f0000000001040002080020000000fdef37ffcf400020f0000000904f4927e4800200000006db036580b400123f3000000044a108902100010000000b95e776bcec00024f330000000006000002000020000000719e6739cf400122f0000000023808024400010000000dcc777fda8000026f000000000000000020002000000008a850002000010000000e6572fffcc000036f300000000e15241c6a40020000000f0ca5be385a00020f330000000280004400000020000000d6ff7bafefe00020f0000000004000000000010000000febf7ff7efe00024f3300000008000304000000200000004ade47a5ef600122f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_46 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 46 50 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000480000b0000003000000087ff7f4fec000020f3110000000000210000400030000000dffd6fbfe8000020f0000000080000000000030000000d7ff7fefec000020f0000000025000480000010000000ddaf7fb5ec000025f00000000510100a0000030000000daef6ff5cc000020f000000081210429400002000000046de2b848c000127f333300000008020004000000200000006bde77bdee000122f10000000000100400000020000000d7fe7fbfec000020f11110000000040020000000020000000f3ff5ff7ef000020f10000000608400c10000020000000177b7f3ee7000020f000000010080044000001000000007f77fbbed000021f000000097ef4bf7a5000114f10000000008421084200010000000eb7b5ef7ac000022f0000000000000040000010000000f9ff7ffbef800020f111110000000001800c002000100000003be77f3fe9800021f00000000bff7fffee800010f30000000a9ff54ffaa000114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block16_50 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,16),(2,35)] 0 50 71 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000002101090840000200000005ede76f7a0000021f400000000040080080000200000007fbd77ff60000020f3300000000400080200000200000007bcc77bde0000122f30000000000000100000020000000bfdf7fefe8000024f00000009001043b200002000000027de7bc4c8000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem seed16 : checkOwnerSeed 36 16 = true := by
  have h := Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block16_0 block16_5) (Cheap.HC.app block16_9 block16_12)) (Cheap.HC.app (Cheap.HC.app block16_15 block16_19) (Cheap.HC.app block16_21 (Cheap.HC.app block16_23 block16_25)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block16_27 block16_28) (Cheap.HC.app block16_31 (Cheap.HC.app block16_34 block16_37))) (Cheap.HC.app (Cheap.HC.app block16_38 block16_39) (Cheap.HC.app block16_44 (Cheap.HC.app block16_46 block16_50)))))
    (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_0 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 0 6 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000001e3dffd7bdf100000000001420008400025f330000000000f3fffdffee114f31110000000000009000010020000000000776ffdfed7020f3000000000073dfbdefd6114f3111000000000000c004001010000000000373ff9ffcb021f3000000000033dfbdefda114f333333000000000016f7bdef79112f000000000007fffdfffe110f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_6 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 6 9 :=
  Cheap.HC.of (fuel := 8) (c := 0x3000000000f64ffed9efd100000000008300106002025f33330000000006004a40095810000000001f7b53df627024f3330000000003d6f73def7b112f300000000020111ac1a2320000000001f2ee51e59c020f30000000001000000000030000000000204cc0519920000000002d7333dae26030f0000000000404020281010000000003b7afddd7af023f30000000000008000010030000000000000010000420000000003f77dedfebb030f0000000000024000048130000000003f5bf7dfb3e020f30000000000030000060020000000003f4ffedf9bf020f000000000200c000018020000000001f73ff9fe3f020f300000000024530c9a21910000000001b2cf3459a6024f000000000255441ca88820000000001a2bbe15537020f00000000018140c0a0202000000000276bf3d5f1f123f00000000005502e817002000000000022fd15e8b7121f330000000003d26529e932112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_9 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 9 13 :=
  Cheap.HC.of (fuel := 8) (c := 0x300000000c7871e3c68002000000003070e1c18700122f33000000000ae43015e860200000000f503cfe8079e020f00000000b49056904ad21000000004b65a96da52d024f3300000000040000000010100000000fbf7ff7defef024f00000000340000280000200000000cbf7ff95efff020f000000009221124022481000000006dd6edb9cdb7024f000000002a354854629020000000055c2b7a9856f020f3330000000073c4f739e67b112f000000003024d9e050002000000000fd3261da000020f000000003ff7fffdf7ff116f3333330000000000c00c8111001000000000737f37cea7f026f3000000003bd6f7bdeb7b112f30000000018560271ac002000000000721fd8c51f0020f3330000000008400010800220000000017b7feed7dfd020f3000000000080000000021000000001f77ffedfdfd024f0000000002220604040c2000000001dd5f9f9b9f3020f333000000001b56f6adad7b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_13 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 13 18 :=
  Cheap.HC.of (fuel := 8) (c := 0x3333000000089000112010622000000076ff7cedcef9d020f3333320000000f7bd6d7bcef6b112f0000000410208104080020000000281960cb060001000000012e4172491000031f00000007bff7fffd7fff116f3433333000000014624e28409c5200000002b9d31d71b63a020f333000000036bd6f7b5af7b112f3400000000401201900c80200000001ba05d06c837410000000005c02e015008031f00000000121009080484200000000284014240a13100000001c5a3e2d1d168033f200000001bff6fffddfff215f000000008100008400422000000004004200010011000000013ef39f79cfbc033f300000001002020004044200000000ffd7ddfd9fbb020f3333333000000017bd2b5bdcd5a112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_18 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 18 21 :=
  Cheap.HC.of (fuel := 8) (c := 0x34330000000400008000100020000000023140465808c10000001bdcc37b886f70034f30000000040000000000030000001fbff77fedffff225f0000000440400080801120000001bbfb7f76d7fee020f0000001080802001004220000000f7f77deecffbd020f333330000000d7bd676adef3b112f34300000013c881ec44f60020000000c277613b10800023f43330000000088400010800220000001f77b7fee57ffd020f3500000000a3c44b750e222000000001c33b480e1dd025f330000000d6bd6f6b5ef7b112f4430000001088104608230020000000f73e7b9f1dc80124f000000000080000140003000000110000620000c420000000eff579df8bf38030f0000000080000000000230000001f7ff7fef9fffd020f10000001fdff7ffb9ffff010f400000019bf56dfc9fab620000000600a120100549126f0000000008004400220220000000077f7bbf9d5fd124f30000000cfbd7fe99f7bf117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_21 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 21 23 :=
  Cheap.HC.of (fuel := 8) (c := 0x330000000f1bb7df38dd80200000010e04020852200125f00000016f5737bbdbdc0100000009088484004200023f0000000d002003001a00200000000bd05e82d417810000001242921490a480031f300000018b54116a862d51000000074ab4e9159d2a024f330000000af5e3d7ac5ebd1000000050a142810a142022f00000001e7c79f3c5cf9100000000183060818306022f33220000000f7994f7bcce7b112f3430000000700278e404c00200000018dfd0719db000020f000000048024010009002000000110a807441a20010000000a71538a9c5480031f300000010764120cc8a4120000000f89b2df1175be020f3000000078f161c58f1e320000001870e1c3850e1c022f00000006040004080018200000019fbf7f3d5ffe7020f110000001ff7f7feddffdf014f300000014dc00698810d320000000b23f79645ef2c020f33330000000000f5ebd5af4e1000000000002140850a1022f30000000d5bd2d68de96b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_23 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 23 25 :=
  Cheap.HC.of (fuel := 8) (c := 0x3300000010bac4a0f5980020000000f05335e086000120f30000001b8505c2a4e1501000000047ab23c591ea8023f30000000920e15241c6a4100000016df14acbc395b020f300000000840420210108200000003521210d486a410000001c29e14e087853031f00000008401000802021100000017bfe7ee7ddfde020f33000000053140a60914c510000001aceb758d4eb3a024f31000000017ff7fefddffd110f3333330000000f3b94669dce33112f3300000004f0849e10938010000001b0b73616d6c00024f0000000100000040020020000001cd566af3579a01000000022a1150088450031f5000000179fc6c73cff74200000008201138410088125f0000001893031260e24c1000000076cf0ed1d1db3024f333000000013781bc4da26f100000002c87643301d90021f33330000000f7b52f73dad7b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_25 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 25 27 :=
  Cheap.HC.of (fuel := 8) (c := 0x433000000012662824dc50010000001ed91579b03af0020f300000007b22591ec8f641000000184dc26a11709a021f333000000010ca3621906c4100000002f35499e4b93b020f3000000004082001020812000000003f75fbedd77e121f330000000f7b46f3bda77b112f0000000588500028000010000000a77a7fdd40000026f330000001a82c541e4a0e01000000057c32bc195f00023f0000000004000000010020000001ffb77fdfdfef0123f30000001571a28d5c6ae310000000a8e5470a1951c021f00000019536489b454db100000006ac935449ab24023f3300000000c253218436431000000073da4dc7949bc020f000000019a24cd14268b10000000265d330e99974023f33000000000066e8317409100000000009115cc8be6023f30000000f7a56d5bd2f6b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_27 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 27 28 :=
  Cheap.HC.of (fuel := 8) (c := 0x3400000012a1c12561820010000000d4e36d29c7c00020f00000002931052e00a0010000001d68e7a51df580024f33000000110801421002c410000000ef7f695edfd3b020f00000000a0804040282020000001f5f77a7bdd7df023f0000000006440089801910000001ff9b3f7347fe6024f0000000bf75457e4b8af10000001408a3a0114750020f333330000000f6bd6c7b5ef63112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_28 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 28 29 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000040a000000010000000fffb74ffc0000020f000000045d62eb150000100000013a29504e80000021f0000000000000800000010000001bfff7e7fd8000020f10000000841460a3050001000000173eb1e5cda000021f20000000009000030000010000001fe6f7efcdfe00020f210000000410008104082010000001befd76ef9f7dc021f0000000040000080080130000001fbff3ef7df7fe020f0000000000200000440010000001fffd5effdbbff020f0000001000202000424010000000fffd6cffdbdbf020f20000001ffff7affdfffd015f0000000400000000001010000001bfff7e7fdffef020f0000001000800000200110000000fff77ebfddffe021f1000000005002800400a010000001faff56fe9ff5f021f0000000010008000002010000001feff76ff9ffdf021f0000000000900000200010000000fff67effcdfff020f3200000007fdf7effd7ffb011f123000000000001000000001000000001ff6effdfdff020f0000000000040000080010000000001f3effdf7df020f311000000000017eefcfffd010f3000000014750a3a851d4014f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_29 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 29 31 :=
  Cheap.HC.of (fuel := 8) (c := 0x33433110000000152000a40054810000001cadf795bdf2b7024f0000000090000000240020000001f6ff7b7fddbff123f33333330000000f7bd697bdeb4b112f3430000001040850160c00010000000f9f72de9d3c00026f0000000500008000140020000001aeff75ffdea00124f4000000137813c4dc26f010000000c87641b21d900021f30000000bd7a65ebd7af510000001428508140850a022f000000024a000494008920000001db5f79b69ff76020f30000001080800001004220000000f7f77defcffbd020f30000000086041021810c2000000096043024812c010000001619b0cd846c33031f0000000444f20271113c20000001bbb05dd84eec3123f000000002062804095002000000004100108000211000000039e954f3d2ade030f33330000000d4b5696a5af5b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_31 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 31 34 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000000104012049000010000001edbf4dfb4fc00021f00000000092049000812100000003f6d5b6fdb7ed021f330000001edff5fffdbfeb117f34200000004f0849e90938010000001b0b72616d6c00024f300000000200000080040200000009c6443271938c10000001619b0cd846c33031f00000000120000240000300000008000000000020200000017edf6efd9ffdf030f330000000400200100080020000000ac6563291958c1000000113980cc4c6273031f333330000000f3bd4e79dee73112f22240000000000000000010020000001ffbf77ffdfe80120f00000016080010ac1050100000009f7d76f51efac026f330000000211100804442220000001080840420210110000000d6e6373599adc031f00000012200524000a4820000000ddff25bbdf5b7020f0000000608101e081020100000019f7e761f1efdf026f330000000002003001800c20000000001d10e887403100000000002641740bb0031f30000000e73d67739ef3b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_34 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 34 37 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000009f3e7cf9c00001000000060c0030600000022f33330000000080000000020010000001f7fe7effdfdfe024f3333330000000f7bc6e7bdef72112f22200000003120246240400300000008008190410800200000014cd702998f000130f3300000014e0c229c1a45220000000b1f21d63c5bac020f30000000114002480280110000001eebf35b7dd7fe026f00000002168002d0085a10000001de973bd2df7a5024f3000000000a034300140610000001ff5f0bc7debf9026f310000001f3631f7e9b1ef20000000089c208044e10125f3333330000000e5bc2372de71b112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_37 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 37 39 :=
  Cheap.HC.of (fuel := 8) (c := 0x300000010200081000000300000007dfb77efd0000122f4333000000011f8023f0047810000001ee027dc0dfb80024f0000000b2b04f9595830200000014d4b106a4a7c8025f300000000a0804040282010000001f5f37afbdd7d8023f30000001200002000104820000000dffb7dbfdefb0020f0000000006940050801810000001ff923ff2d7fe0024f333333000000067b84e33de670112f30000001a8903d120000010000000176d42edd8000024f00000009a8857510800010000001457528aed4000024f300000002931052e00a0010000001d68c7ad1df580024f00000010c2c21858c30810000000f3d11e7a53cf4024f00000012b49056904ad010000000d4b45a96db52c024f330000000108020010040420000001ef7d5fdedfbf8020f0000000008000000002010000001ff7d7fefdffdc024f333333000000097bd0f4bdec78112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_39 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 39 40 :=
  Cheap.HC.of (fuel := 8) (c := 0x20000000000040200000010000001eff73fdfde000020f000000024d000598000030000001d3277fa65f000020f0000000000600081c00030000001fbf17ff7c3800020f0000000000008020000030000001fef777fddfe00020f110000001d5220fab4410030000000225570449be00020f1000000020420040c400030000001df957fbf1afc0020f0000000000004000008030000001ffe77bffdff60020f0000001000002000804030000000fff37dffd7fb0020f0000000102000810204010000001efd73f7eddfb0023f0000000000000000020030000001fff76fffdfdf0020f0000000421000210842010000001bde77bded7bd0022f0000001000300000604030000000fff47dffd9fb0020f0000000242120090848010000001dbd65ef6d7b70021f4000000157f47ed29fe3030000000a803012540180126f20000001dff77ffedfff0016f0000000204000408000030000000dfb77fbf4fff0020f00000002e05005c020003000000051f27fa3d5ff0020f00000000081100100200300000001f766ffedddf0020f1100000000bf77dffdeff0014f000000003f77fffdfbf0016f000000000105900009203000000001e726ffdf4d0020f000000000000880000103000000000f7777fdfee0020f000000000400102048402000000000377efddb730023f0000001624328f6c4870117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_40 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 40 43 :=
  Cheap.HC.of (fuel := 8) (c := 0x3100000000a0714144e28020000001f5886beb91d00020f0000001c40a47881c880200000003bb13877c3700020f33300000000c2f50184ea0020000000f3902fe781580020f00000000c8f12191c2002000000013306de6c1d80020f330000001000100800080020000000f7986f7bcc700122f3430000000005003801c00020000001408a0c504280010000000be05702f81600031f3330000001400001028000010000000bfdf7cfd5ffc0026f300000008a045002811401000000175db2fdd5ee80021f30000000045023811c08020000001fb8f5c7e43f40121f330000000b69d6d5b5ef40112f333000000008a20c114d18020000001f74973ee92e60020f330000000100100200210020000001efee77dfddee0020f33100000001bef7fffddfe0215f3330000000f7a9677bdcf20112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_43 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 43 45 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000082202000002000000080650100c0000100000007e925cfd00000030f3300000000a1710140e20030000000000004004000020000001f4c86beb91c00030f30000000406201101880020000001be9d7cefc7600021f3300000004208588400a0030000000002000024100020000000bcd727798e400030f30000000000010000000020000000f69d6d7bcee00122f440000000ca680197d00002000000134177e680fe00020f3300000002000204000c0020000001df7f1fbfdf300020f3300000000358018c00d0020000001fc277e53df200023f1100000017f7f3fff5ff00213f3000000000645109c980020000000011b2ef616500020f0000000080008040000020000000b63d275b5ed00122f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_45 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 45 47 :=
  Cheap.HC.of (fuel := 8) (c := 0x300000009080042401000100000016b7b7bdbde800021f330000001fbff7f7fdf800014f000000000480240100002000000003861c30c1800100000001831618f0c000031f30000000084000040000020000000f3b96f7bdc800122f30000000001000000000030000000000600100c00020000001f5e97fefd3000030f0000001040c183040c0030000000c103060c1800010000000387061c387000033f0000000000400088000010000001fdbb7ff75fc00024f0000000000000000800020000001fdfb7fffd7c00020f310000001fdff7fbfdfc00014f10000000012000004000010000001fcdf7ffd9fc00020f100000001dbf7fffddc00015f0000001753b3b9dddc00114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_47 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 47 50 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000000010000000000300000005de945bbd00002000000102063a4400000030f30000001d37b6aff9c000200000000c04150040000126f110000001dfff7ffedc000016f000000008181008100002000000147672bf6cc000127f4100000000e200f100600020000001e1df70edd8000124f0000000020200100400020000000edfd5fedda000127f40000000000000020000010000001f6ff7ffddf000020f0000000040408084800010000001f3db77f797000020f110000000008900001200020000001f7767ffecd000020f000000000010180000002000000017fe7e7fdd000020f000000010001000000002000000166df6afedd000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block17_50 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,17),(2,35)] 0 50 71 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000000c4210860000020000000f3bd6f79c0000122f3333000000008400004000002000000077bd6f7bd0000122f30000000001004210800020000001bdef7bded0000022f0000001000002000000030000000bfff5dffd8000020f00000002000000000000300000019fff7fbfd8000020f0000000080000000000030000001b7ff7fefd8000020f0000000344600e808000300000018291070500000100000000928781250000030f0000001204308a640000200000008dbc570918000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem seed17 : checkOwnerSeed 36 17 = true := by
  have h := Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block17_0 block17_6) (Cheap.HC.app block17_9 (Cheap.HC.app block17_13 block17_18))) (Cheap.HC.app (Cheap.HC.app block17_21 block17_23) (Cheap.HC.app block17_25 (Cheap.HC.app block17_27 block17_28)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block17_29 block17_31) (Cheap.HC.app block17_34 (Cheap.HC.app block17_37 block17_39))) (Cheap.HC.app (Cheap.HC.app block17_40 block17_43) (Cheap.HC.app block17_45 (Cheap.HC.app block17_47 block17_50)))))
    (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_0 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 0 7 :=
  Cheap.HC.of (fuel := 8) (c := 0x1110000000002143870e18320000000001e3c78b1c3c123f30000000003f7bbfbddbd114f10000000000008000000020000000001f77ffbfedf020f30000000001f7fdfbfedd114f000000000001040820401000000000076fbf3dfa0021f1110000000000004210840110000000000f7bdeb7bce022f3000000000075ffbaffcd114f111000000000000018000102000000000077fe7bffc7024f3000000000075ffbaffd5114f000000000037fffbfffb110f000000000017fffbfffd110f000000000007fffbfffe110f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_7 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 7 11 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000000004260c88d8182000000003b91f37323e0020f333000000000200000000003000000000151630282c62000000003ca69cf95939030f330000000037b5ef7bdaf7112f3000000001df7fffbfdff110f2000000000ff7fffbfefd114f0000000000400008800020000000003b7fff37f00020f000000000200000005002000000000577fffbfa70026f0000000004000008800020000000003b7fff37f78020f20000000007f5fffbff6f015f0000000000008008006030000000007f67ff3ff1f021f10000000001000000400220000000006f7f7fbbf7d021f111110000000000420000040010000000007b5fffb7b7f020f10000000000020200000420000000007f5fdfbfb7b020f10000000000008000000020000000007f77ffbfe7f020f0000000001004210840120000000000f7bdeb7b5e022f13000000000334b19a584d114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_11 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 11 16 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000508102040400020000000277e7dfbb3000123f000000077ff7fffb7fff116f1000000037df7fffbb000210f0000000130a1c54a2a00100000002c7563ab19500021f00000000420084210842100000003bde77bdab7bc022f110000000220d106803441200000001df26f9738bbe021f00000000011000020000200000001fee7fff99fff020f1120000000377e7bbf39df9114f33000000010480244102002000000009864cb2259201000000006213109884c0031f333300000001200100480240200000000923491a00d241000000004dc26e13509b031f3300000000f6b5ef7b5ef7112f33100000000fdf3fffbefff210f333333300000000f7b1ef7bccf7112f000000004010842100402000000003de77bdaf780022f000000000420084210842000000007bd6f7b9e77b022f10000000048000010100020000000037f7ffeb67ff026f33000000007df6fefb777d114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_16 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 16 20 :=
  Cheap.HC.of (fuel := 8) (c := 0x343300000025e112f281790020000001a1ae50d728680023f333110000002ffff7f7f3fffd213f3000000046f237911c8de20000001b90d486e03721021f33330000000ef3b5e771def3112f0000000840420210100020000001521a50d6860001000000021e10f0818000031f0000001f7ff7fff9ffff116f00000004be14cd78000030000000941e33282c000220f300000000014000a0000020000000b6ab5f55af00010000000414020a000000033f3000000000200000000003000000084831509062a0200000007b546af6a9d50030f33300000006083040820c10100000009f7c7be78f3ef021f3000000014290a10850a410000000ebd675eb2af5b023f0000000045a0e08a11c1200000003ba571f70ae3e020f300000000042121080848200000000025692b094a410000000009804c426213031f30000000c7735ee3a9ef7112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_20 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 20 22 :=
  Cheap.HC.of (fuel := 8) (c := 0x430000003e7f655fd3f0002000000010092a0080000125f3330000000002000000000030000003ffdf6ffdbffff220f330000002084414181088210000001f7bb6be1af77d026f33330000001e77b4ef1bde77112f30000000000000200000020000003efff7fdebe000020f10000003004006048000020000000fdbf79fa3fc00020f0000000a001002801400100000035ffa7fd6bebf8021f10000003ffdf77febffff210f110000000010000000000010000003feff7ffcbffff020f0000000005002801000a100000003faf7d7eabff5021f33120000002e5fb72fcb97ed114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_22 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 22 24 :=
  Cheap.HC.of (fuel := 8) (c := 0x34330000002830950612a080100000017cb62f9695f00024f30000000032d0065b00c810000003fcd07f920ff34024f300000008080200100420100000037f7f5ef6bfbdf020f0000000140010000020520000003ebff6fd7bfdfa020f00000001c3801001870010000001e3c77ef7878ff026f333330000001af395ed79cef6112f341110000001942e33281c600300000026ac14cd382800220f0000000242120000940010000003db5e5ffbb6b00026f30000002221110888444020000000c0c4063031818100000011d2869430a3a4031f3000000000302000206003000000008c108118210220000003f70e47ea1d8fd030f33000000204081020008103000000058b162c10b16220000001a3460d1a3468d132f300000000d3669b30c9a61000000002c91648b2659021f30000000007b23d91ec0f1000000000045c22a1370021f30000001ee794ef33ce77112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_24 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 24 26 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000002ff17f8b8000010000001d00e005400000021f34000000097a04bd825ec010000003684f34079a120023f300000008084040021010200000003620310d886c410000003495a4ad21692a031f30000003208160102c82010000000df7e1bcf937df024f0000000d000008000034200000032fff7e5fbffcb020f300000000040000000100200000007fbf7fdfb7eff123f30000000008404002101020000000077b7bdf9e7ef121f3330000001ef6a5ad7b56d7112f0000000000000200000010000003efff7fcfbe000020f10000000401004210840010000003bdef7bceb7800022f0000000010000020800010000003fefb7fedb7ff8020f0000000012001000802410000003fedf76efb7fdb021f11100000000412000820001100000003bed7fe79bffe020f2210000002e5b372c9b96cd100000010048002400122024f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_26 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 26 29 :=
  Cheap.HC.of (fuel := 8) (c := 0x30000002d91e48f6000001000000026e13609a0000021f3000000241aa48350900010000001b65536cab6000024f30000000fac420f5994302000000305335e0a26bc0120f3300000000280004000a0020000003fd7f7e3fbf5ff123f30000002084414181088210000001f7bb6ae3af77d026f00000001008202011404200000000512040a20081100000002ae55ad58ab7a030f333330000000e7735e73b9af3112f30000000e3ef1f78a0000100000021c10600700000021f33300000001b50036a006d410000003e4ad7c15bf928024f333300000000122440912244200000000edd3b76acdbb122f3000000000000000040022000000000077f7fbbff5121f30000000ef795e77bcef3112f30000001084200842108410000002f7bd6f3b9ef7b022f000000000c000200030020000003ff3f7f1fbfcff124f30000003dfff6f3fbfffd117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_29 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 29 30 :=
  Cheap.HC.of (fuel := 8) (c := 0x4000000000c004180000010000003df3f79e7bc000025f40000000242f00581e00030000003d3d07da7a1000020f400000000400000a0000030000003faff7df5bfe00020f0000001080210842108010000002f7bd6d7b9ef00022f0000000004200008400030000003ff9d7dff3bfc0020f0000000000000002000010000003ffef7dff9ffe0020f0000002606244c094890300000019f95393f2b760020f0000001402000800045030000002bfdf5d7fbfbaf020f00000008181210302520300000037e7e54fcbdadf020f0000002088000110008230000001f77f79eebff7d020f0000001480000800005230000002b7ff7d6fbffad020f0000000612040c000818300000039edf3d3dbf7e7020f0000001020408100240810000000fdfb75ef9dbf7023f0000000000100002000010000000fffe7dff8ffff025f00000000002000000000300000003ffd7dffbbfff020f0000000000104c0000d8300000001ffe793fbdf27020f0000000008000100002030000000011a0c231104610000000066571ccae799035f000000002040810200082000000001fb75ef9fbf7023f1000000000401080800103000000001bf6d7f3edef020f000000000200840000083000000000df75bfbfef7020f0000000000000902000230000000000f7d6f9ffed020f000000000021110888401000000000016cef377bb021f30000002c48751ed890ea117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_30 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 30 33 :=
  Cheap.HC.of (fuel := 8) (c := 0x2420000000c000080003000200000033dff67ffbcc00124f33330000002204b00258812c20000001dfb46f5a37ed3123f30000000328b606416c0c20000003cd740f9aa93f3020f333330000000ed7b4e76bde73112f0000000108421080000030000001ef7b56f780000022f310000001020400102040020000002fd7b77ef9fb00123f00000008420004210842200000037bde77bdaf7bc022f1132000000312d816c43625b10000000ec27613b09d84021f00000001001002000004100000000ffe77dfbdffb020f000000000001000000003000000001ff67ffbfdff020f130000000f77e73bf3ddf9114f20000000000000200000010000003efff7bdfbe000020f20000000100002041020010000003efbf79fbafd80021f0000000010000000002010000003feff73ffbffdf021f111300000000001400a004001000000000fe3bf5bfaff021f30000000ee36731b3b8d9100000020109008480424024f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_33 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 33 36 :=
  Cheap.HC.of (fuel := 8) (c := 0x20000000004202101000010000003bfbd3defa8000021f0000000000000001000010000003fff73fffafff0020f00000008000002001000100000037ffb3fdfbeff8021f0000003fffd3fffbfffc014f110000000010000000000010000003feff3ffdbffff020f0000000008000000000010000003ff7f3ffebffff020f0000000024012008004810000000fdbf2dff2ffb7021f33330000002bff11ff8affc5114f2220000003fffd5fffbfffc014f0000000102000810204010000003efdf1f7ebdfbf023f0000000108000200040420000003ef7f5fdebfbfb020f0000000005000008000020000001ffaf5fff1ffff020f0000000024012008004810000000fdbf4dff2ffb7021f33300000023ffd1ffe8fff4114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_36 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 36 39 :=
  Cheap.HC.of (fuel := 8) (c := 0x33330000000404800809821020000003bfb36f7f27de8020f33330000000000946b013850200000000072394fac728020f30000001ef7b4ef7bde70112f3440000000242120000940010000003db5c5fffb6b00026f0000003d00447a0298e0200000002fe9385f96700020f330000002210000420008820000001defd7bbdbff74020f110000003f7fd7effbfdfc014f0000000010000000004030000003fefd7fdfbffbc024f300000000020000000000300000007fdd7fffb7ffc220f333330000001af695ad7b5ad4112f20000000080000300000010000003e7fe7fcfbe000020f0000000000000000200030000003f7fe7fffbd000120f20000002108021080210810000001ef7a5ef7bdef0022f0000000000000000010020000003fffe77ffbfefe020f11100000000002000000000200000003ffc7fffbbffe020f33330000002e5fa72fdb97ec114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_39 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 39 40 :=
  Cheap.HC.of (fuel := 8) (c := 0x330000000012204c00a00010000003fad57b3fb5800026f0000000288008550000030000000800031001040020000003557746aaaf800030f0000003484036918160020000000b737496e3e900020f33000000202901080a405010000001fd676b7f1bfa0021f000000004050020080a010000003fbf27edfb7f50026f300000000b004814009003000000080120100250202000000374e536e99a6d0030f0000001240120480248020000000d3861c34a1a7010000002087043821c100031f3330000001e9735af4bded0112f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_40 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 40 41 :=
  Cheap.HC.of (fuel := 8) (c := 0x440000000008506040800010000003bf6a79fbb0000023f300000020200140c0000030000001f9ef6bf3bf800020f0000000002000580020020000003ff4f7fa7bfd00124f500000000600000c0800030000003f9eb7ff3b6fe0020f0000001084010842108010000002f7ad6f7b9ef60022f0000000010040020280030000003feee3ffdbd7e0020f0000000000008002090030000003ffef37ff9f6e0020f0000000000000000020030000003ffef6fffbfde0020f1000000040081000302003000000020c0004180000100000039f276f3e0fde0030f0000002200004000008030000001dfef7bbfbff60020f0000000100020000040030000003efef5fdfbfbe0020f0000000480000900000030000000040420002840020000003b3eb5f6797be0030f0000000062000080000030000003f9cf7ff3bffe0020f0000000008000000000020000003ff6f7ffebffe0020f0000000010008000002030000002400200900480020000001beed776f3b7c0131f100000002404014820020300000005beb7eb796fc0020f000000000a00058002c0200000000f4f7fa7bed20124f1510000000006f77ffbee60310f0000000000002002000030000000002f7dff9ffa0020f300000011b682e1236f00117f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_41 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 41 45 :=
  Cheap.HC.of (fuel := 8) (c := 0x300000000020000000000300000014410728920e0020000002ba4f0d769f000030f33330000000100008080000020000001ee7b56f7bde00122f30000002a141256382000200000014e3e5a9c3c000020f30000002080500028200020000001f77a7bfd3df00023f3330000000000020000010020000001ef7b5af7bde00122f430000002108061080230010000001ef3b1ef7bdc80022f0000000100200000400010000003efbd7fdfbbf80020f0000000100000000020010000003efbf7ffbbfd80021f0000000000106410300020000000003e79bebcf00020f0000001dfbb7fdbbff00117f0000000088844422000010000002f7573bbd80000021f20000000000000001000020000003ffd77fffaffc0020f0000000010000020800020000003fedb7ffdb7fc0020f0000000000000000400020000003ffdd7fffbbfc0020f1110000000048024002008010000003fb5f5bfe9ff40021f0000000ffdf7fffaffc0014f0000002bfd15ff8affc0114f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_45 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 45 49 :=
  Cheap.HC.of (fuel := 8) (c := 0x34330000000010100020200020000003eefe6ffdbc000020f3430000001008040880000020000000af7b0e57bc000122f3434330000002000500028200020000001f7fa7bfd3d000023f343430000000008000000000020000001a57b5ad6bd000122f30000000000000200000010000003ebff7fdfbe000020f10000000000020008000020000003fbbf5fff3f800020f20000003fbef7fffbf000015f1110000003fbff7ff7bf800010f000000002060004080002000000039f97ffbb3800020f30000002e3af73d7b9800114f330000002040810200080030000001f9b76fdfbf400222f330000000400200108080020000003bdfd6fef3f400021f330000000040810200080030000001f9f76fdf9f400222f30000000008000000000020000001ed3b4ef79dc00122f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_49 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 49 53 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000000000020000010000002feff7ffda0000020f0000000008800010000010000002ff777feea0000025f0000000327002002000020000002cc8f7def80000127f000000000000400000003000000000c0001800000100000035f3f7be7b0000035f000000010a078310000030000003675f07ceb0000020f00000000000000080000300000037fbf7fff30000020f00000000001000000000300000037fde7fffb0000020f00000000100000210000300000037ef77ffda0000020f00000000028080000000300000007fd777ffa0000020f000000113102e122000020000002448751ed80000127f1000000004882b009800020000003b37354ff20000026f0000003b7ff7fffb8000116f40000000000000008000020000003dfbf7fff3c000020f0000000101400202800020000003cfeb77df94000020f000000051b638d91c000200000038e494724a0000124f00000000a0826001400020000002d5b751fda8000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block18_53 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 1 [(3,18),(2,35)] 0 53 71 :=
  Cheap.HC.of (fuel := 8) (c := 0x110000000200040000000020000001dfff3fbf80000020f0000000a403108100000200000015bfc2e3e80000127f) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem seed18 : checkOwnerSeed 36 18 = true := by
  have h := Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block18_0 block18_7) (Cheap.HC.app block18_11 block18_16)) (Cheap.HC.app (Cheap.HC.app block18_20 block18_22) (Cheap.HC.app block18_24 (Cheap.HC.app block18_26 block18_29)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block18_30 block18_33) (Cheap.HC.app block18_36 block18_39)) (Cheap.HC.app (Cheap.HC.app block18_40 block18_41) (Cheap.HC.app block18_45 (Cheap.HC.app block18_49 block18_53)))))
    (Cheap.CC.zero (q := 11) (rest := [23,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_0 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 0 3 :=
  Cheap.HC.of (fuel := 8) (c := 0x1000000000014b5c2b6b910000000000224a154942024f0000000000255076b83b10000000000128f8147c0023f2000000000002000008011000000000035ffb7f7fa020f2000000000010020000081000000000027fdf7bff3020f000000000036cfb73ffb011f000000000011024181401000000000006bdb67ebd020f000000000000000100201000000000017f7f6ffdd020f000000000010020000081000000000007fdf7bff5020f000000000012404002211000000000005bfb7f5dc020f1000000000016fff7ffbd116f000000000017b7f7b7bd011f000000000000000080101000000000007fbf77fee020f000000000000100000401000000000007eff5ffbe020f000000000006318443181000000000001ce739ce6021f000000000001084220081000000000006f7b5def6024f000000000007fbf5defe011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_3 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 3 4 :=
  Cheap.HC.of (fuel := 8) (c := 0x1000000000004210062103000000000033dcf79de0221f000000000040202000803000000000027dfd7ff76226f0000000000004204d0003000000000073bdf32ff7226f000000000000200101003000000000025c9764af210000000000501680b405030f1000000000077bff7ffb7315f000000000040000100002000000000034c3a61d3010000000000031c50e2c7030f000000000021080048421000000000056f6f7b7b5020f000000000000c100208020000000000773ef79f77023f00000000000002040000200000000004484202121100000000003379d3ced6030f0000000000000c400080300000000002490049200100000000005363b36c77034f000000000004210042103000000000073def7bdc7221f000000000004210042003000000000073def7bde7221f00000000000020100402300000000000000a000141000000000007df47fbe0034f0000000000219ef7aec6110f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_4 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 4 7 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000204081020002000000000173f7e7dfb0122f3000000000356d3272ebf10000000000802cd0d100026f0000000000400800002010000000003b7f7f6ff9f020f0000000002108421080220000000001e77bd6f73d121f0000000000b6f4577a0f10000000001410ba08590023f000000000376fff6ff1f011f20000000000038101e08010000000001f43ef61f5f023f0000000000008000020010000000001f77fe7fddf020f214310000000000f5fbf7ef5f112f0000000001f73fe3ff5f011f30000000000d5fff7ffec115f110000000000028101608010000000000f43ef61f6f023f000000000082110008091000000000075eeb7f7e6020f000000000062c581162c10000000000953a74e9c3022f00000000003274e193a710000000000c58b162c48022f0000000000040080000210000000000f3ff77efed020f0000000000d7bfb5afef011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_7 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 7 8 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000404c111ab0010000000001f33ee65440020f0000000007e7fff7ff7e115f0000000004210842100420000000003d4f7b5ef7b121f0000000000020000080110000000007f5ffb7f77e020f0000000000002080000020000000004828021230010000000003755f46dc7f030f0000000001002000000020000000006f7dff3ff7f020f4000000000027fff7ff7b115f0000000005e5ffa3ff7b011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_8 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 8 9 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000000a3068d1a24620000000005c397265cb9122f0000000008421084200820000000007b56f73def7121f00000000010008841a801000000000ef7d773e47f020f000000000080000200401000000000f77eff5febf020f000000000c0332000c0010000000003f4cdd7f2ff020f000000000062003000181000000000f95ffc6fee7023f000000000055460288c11000000000fa2b9f5563e024f3000000000fd7fff7f6ff115f000000000047b9e56e8f10000000000b046129060026f00000000003337b666f31000000000004c8419808024f000000000ff34fd6d6eb011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_9 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 9 11 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000002100421080202000000001ed7bde77bdc121f3000000003de7fff7fbfe116f000000003240110011101000000000db7aef7eaef020f2000000000080100000401000000003f77eff5fbbf020f3000000003f77fff7f3ff115f22000000003fc7bf75f3ee011f0000000000000400000030000000017f7fbf7fd00123f000000001ef7fff7fde0116f000000000020040080102000000000804284108281000000001793d3b675c0030f000000001020408100042000000000fd6bf76fdfb122f0000000009d3a5469d3a100000000162458b160c5022f000000001240020000491000000000db7fdb7fdb6024f000000000d933660d9b31000000001264c993244c022f0000000000200c0050541000000001fd7f3f72dab020f000000000013def7bded100000000000421004010021f0000000016b6fdb37dfd011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_11 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 11 12 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000040f3a875d4001000000002f0457822200023f1000000007af7fff7f7e0116f000000005156e8e774701000000002e2117108380023f0000000032d7ba7265fc1000000004d0045859200026f000000003de67bd6f7bd100000000421084210042021f000000004000000020041000000003ff7fef7d7fb020f0000000008010000040020000000077f6ffd7f3ff020f0000000003c00060000f1000000007c37ff87f7f0024f000000004210842100422000000003de77bd677bd121f3000000007ef7fff7b7ff115f000000000073eff7639f100000000038410009420025f2000000006e56fec737bd011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_12 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 12 14 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000001020408100000300000000f9f3f7e7df80122f2300000001fbb7fff7dff8115f00000001020408100040200000000fdf1f7e7dfbf122f100000001eff6fff7dfff116f00000000008000020040100000001ff77eff5dfbf020f222200000001fb34ebf7dfbc011f000000000421084200003000000007bd6f7b5e000121f0000000084210842000020000000073d6f7b5ef00121f300000000fdb7fff7eff8115f100000000f7e7fff7effe116f000000008100040000203000000007ef5fbf7efdf122f000000006d57d3f36aff10000000092a00c048500025f0000000090a0a00201401000000006f574ff5eebf020f100000000106000040041100000000ef977df3efbe024f0000000016678b31c599100000000e99074c42a66023f20000000077a5cdf5efef011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_14 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 14 15 :=
  Cheap.HC.of (fuel := 8) (c := 0x1000000039ff7fff7b800116f00000002108421000200300000000e331ce739c80100000001084210842100031f00000002108421000200300000001ed73def7bdc0121f2300000001c770bb538ef9100000002188344a43106026f0000000061c1400400901000000039e369ff3bf6f020f2000000008010000000082000000037fe7fdf7bff7020f00000000056084400202100000003fa977ba7bdfd020f000000001084210002103000000006f73def7b5ef121f2200000003b8f3d5e7b7fc011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_15 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 15 17 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000008122448902000300000006edd3b766c000122f00000007ade77bd6f600100000008421084200800021f20000000c80b3f08437801000000037e440f72c860020f0000000928850510a4a2100000006d772dae65b5d024f00000004e9d3a5469d3a10000000b162458b062c5022f00000001afe735f4a6bf1000000025010ca021940024f20000000eeaf7ddf6bff7011f0000000485477831240010000000372b087c65b00020f0000000578f6be775f00100000002830141802080023f2000000041c9200020144100000003e365eff57ebb020f00000002004000010020100000005ffb7f7f67fdf020f00000000100200000801100000007eff5ffb777fe020f0000000785773f760aee1000000007a80c0807511026f00000000002000000000200000000c012b92401041000000013fc546d35efb030f22200000007f1f7e7b65ff8011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_17 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 17 18 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000084210840000030000000f7bd6f7b40000121f21000000163946c731d8e0100000009c62138c42710024f00000004000000000000200000008b82044c0160b10000001347d3bb35e9f4030f00000007da636d31f698100000018259412c40967023f0000000f7bd6b7b5ef7b100000010842108401084021f0000000f1bb7df30ddfe100000010e44020852201025f100000001376566e58cdd100000000c88299105322024f0000000003e2fbf57dba100000000001504008205023f0000000000d6f7b5ef6b100000000002108401084021f000000000033aaf5d57a100000000000455002a81023f0000000ff7733fb5dfab011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_18 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 18 21 :=
  Cheap.HC.of (fuel := 8) (c := 0x200000049c246058150001000000361db1fa66ac00020f0000000001800020000030000001aae5357c26a001000000654024a8059400034f0000006dabf27f655ff310000001254018082a00c025f20000007dfff5ffe7ffff115f00000008000000000000200000077fff77fe7ffff126f00000032ff565fa2cbfd10000004d00a1a0053402024f2220000007f8ff17fa7dd7f011f10000001dfff7fff00000116f0000003dfff7fff3c000116f00000000a8001500020030000001a07d342f268001000000254024a8019400034f1000000108851cf407b0010000002f74a630b384c0020f000000363956c733d8e0100000009c62138c02710024f10000003f7ff3fff3ffff115f211110000000ec2676133b0991000000303d101e800f46023f0000000100200000801010000003effd7fbf37fef020f0000002108421080210820000001ef7b5ef53def7121f2220000001ded737bd3fbde011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_21 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 21 23 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000392a351a200000100000006d5c2e5900000020f0000005ffff7ffb40000116f100000077ff77ffb70000113f111000000789634cb166000100000006684334218000023f0000000408102000810030000007bf3e7dfb77e80122f200000077fff6ffb7ffff115f0000000002000000000030000004400c0013300d010000003bfd37ee84ff2f030f22200000016fbf6efb7edfd011f0000000310418800c00030000002c4d166683300010000005022a011540000033f0000004a4294a5014a00300000035ad635ad6b400121f10000006ffbf7ffd7ff80116f30000002d32d7ba5265fc100000042cd0045859a00026f0000001000000000000020000006ffff3ffd7ffff126f000000298814c002620510000005677e33bd59dfa023f30000006ffff7fed7ffff116f3000000016330164059f810000000694c7e9972607020f2220000007f6bd3fad77edb011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_23 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 23 25 :=
  Cheap.HC.of (fuel := 8) (c := 0x00000042108420000000300000039ef73def78000121f0000004210842000421030000003def53def7bdec121f0000007703f2e077dc0f100000008fc011e8023f0024f0000001502110241814010000006afde6bcb67ebf020f0000004b97264cb172e510000003468d1a2468d1a022f20000004419b30e8105c210000003be644f056fa39020f220000007bffd3aed6f7ff011f20000002108421004200030000005e77b5ef73d000121f30000006763977f331ef81000000089c208044e100025f10000003fffd7ff77fffc116f0000002108421004210830000005ef7a5ef73def6121f0000000680120000c1281000000797fe5fd773ed7020f10000006ffff7ff37ffff115f2220000007d7f87fd36f3ff011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_25 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 25 28 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000000102040010000030000005efdf3f7e40000122f0000005b46a5b356d800100000024995244a12400023f0000007ee1f771f7b8c01000000011c0086004700023f200000001afe735f4a6bf1000000025010c2031940024f0000000000d6f7b5ef6b100000000002100421084021f1000000000006a4e41b0010000000000115113e4fd020f000000000004001020403000000000003f7e7dfbe122f0000005fdcf7f7f7bfec011f22220000006fff77fbf7dffe011f0000001f7fb31cf000001000000208044e1000000025f00000060c183040400003000000173e74f9f30000122f0000000080008000000020000000273801823356010000007d0c3765d4ca98030f00000000040000000100300000000d987ecc3e66110000000022701134089e033f0000000003e6bdf75e7b10000000004114000a104023f00000037ffb7fdf7ef7f011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_28 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 28 31 :=
  Cheap.HC.of (fuel := 8) (c := 0x2230000001ffff7bff5fffd115f0000000e7fd5b7f2fead100000001802208040152025f311110000000001d7bf76fddb112f20000006ff7f7bff4ffcf011f0000000408100040800030000007be7e7dfb77e00122f20000007ab8f55cf6ae60100000005460283015180023f0000000acbf55976ab2f1000000053402868054d0024f0000000000100040810220000000007e7dfb77e7d122f2000000000010004081022000000000027dfb77ef9122f0000007feaf7dff6ff73011f0000002838618f600000100000017c79660900000020f111130000007df9f7efd7bf40112f0000007e6667ccc7f998100000001998023300666024f11113100000005fbf7efd73f7e112f000000000080000000002000000001a338064022910000000065446f93f5d6030f0000000000320dc026021000000000005e237d9f9020f0000003ffde7eff777fb011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_31 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 31 32 :=
  Cheap.HC.of (fuel := 8) (c := 0x20000001428502142840030000006bc7a75eb57a00122f0000006ff7c63777bef010000001008214880410e025f11000000726d3136849b4e10000000c92c6496324b1023f10000000004100010000020000000e29802d200982100000031d26750c3f67d030f0000000222e148a0e4a010000000ddd1637561b5f020f0000000000400102040820000000001b77ef5fbd7122f0000000000604183060420000000000173e74f9f3122f00000000003337b666f3100000000000448419908024f0000007eefe77fe2ffd3011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_32 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 32 33 :=
  Cheap.HC.of (fuel := 8) (c := 0x2110000005946a4b356580010000002499524ca12400023f0000000000000000000230000007fffe6fff7fffc126f10000007ffff6bff7fffd116f0000006f7bd6f6b5ef7b100000010842008421084021f00000000408002040810300000003bf76fdf3b7ef122f000000000080020408102000000000f76fdf3f6ef122f000000000080102200002000000000140459059111000000000236aa45a6ae030f0000000000040a1428502000000000032f5e3d7ab122f0000007bdfe6bef7bebb011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_33 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 33 36 :=
  Cheap.HC.of (fuel := 8) (c := 0x220000004210802100400030000003daf73def7b800121f0000007f0c202e418aa8100000000f393d1b67550020f110000000daf50b5e236bd10000005250a24a154942024f11000000059500b0a0165410000007a6ab34d57e9aa024f20000002816019b064e94100000057e9f264e1b16b020f1000000003ff3fff7fbdf115f20000006f3fb2fdc7faff011f222000000290a5094a52800300000056b5a56b52d000121f1100000003ebb07d760fa810000006c14058281b050024f0000002108401004210830000005ef7b5ef73def7121f10000007ffff5ffe7fffb116f0000000000000060080020000000003106684320410000000004e59913c57b030f0000000000f53fb6afe91000000000000c0415006025f000000000030111061521000000000005eee79ea9020f00000000000402a592c81000000000011fd526d35020f00000039bfb5ff67ff69011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_36 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 36 38 :=
  Cheap.HC.of (fuel := 8) (c := 0x2200000008100040810200300000077ef97bf76fdf8122f20000001b69c5b466da7010000006496124b11258c023f00000000001000020000300000035ca86b951d72810000000a354146a028d4034f000000009102448112243000000036ed5bb76add8122f00000000e81401910a0c10000000017c3fe66e5f0020f200000079ff97fe73a7fc011f2000000485284a5214000300000035ad635ad68000121f331110000007be7e7dfb77e00112f1124000000002000000000003000000008000000010002000000004ae0b004031010000007f15034d73ece4040f10000007fffe7ffe7ff7e115f300000001ffe7fff7df7e115f000000003de77bd6f3bc100000000020084210842021f0000000007e7fff7ff7e115f0000000000008421084220000000000277bd6f7b8121f0000003defe7ff67db7a011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_38 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 38 40 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000004210042100000030000002def73def60000121f0000002953544a510000100000054ac23b5a6c000020f10000007fff73fff7fef0116f0000002004000010020010000005ffb777fe7fdf0020f000000298814c002620010000005677633bf59df0023f10000007fff77ff77fef0116f30000007fff77ffd7fbf0115f10000001cff236fe5f9501000000030054901002a0025f00000001377566e78cd0100000000c80299105320024f000000000001020408002000000000076fdf3f7e0122f0000006dff737b55dfe0011f220000007efc15dcf5fc0010000000101a2230203c0026f10000007fffb6fff7ff78116f0000001ce7314e739ce0100000063188631846318021f0000001c1c9200020140100000063e325eff5feb8020f30000007fffb7fdf7ff78116f00000000100088000020200000000228476a6e100100000000cd3301510ed8030f000000000000810204082000000001fb77ef5f9f0122f00000077ddb66df7edf8011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_40 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 40 42 :=
  Cheap.HC.of (fuel := 8) (c := 0x2000000404c119ab0000010000001fb1e665440000020f200000008401084210800300000077ade77bd6f600121f0000000428400500108010000007bd5b77af7ef40024f0000000400800002004010000007bfd77eff5ff80020f00000040352018900d4010000003fc8d7e567f280023f00000008401084210840300000077bde77b96f780121f00000009102448912240300000036edd3b762dd80122f00000000000000000100300000002054409444e0010000000df8b3f6b2b0c0030f100000007fdf7fff77bc0116f0000001dedf76db27fc0011f0000004080020400000030000001f7ef5fbf40000122f30000007ffed7fff7f7e0115f0000000010000040080010000007feef5ffb7f7e0020f00000000c0301006030010000007f3ec7e7f1fce0024f00000000008000400020200000003b473da35ad001000000004a04258212c0033f0000005ffed5f7f7bfe0011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_42 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 42 43 :=
  Cheap.HC.of (fuel := 8) (c := 0x20000001080210842000030000006e7bd6f7b5e000121f0000005b53e36e756c00100000024881491829000024f0000003dd156e8e774001000000422a2117108b80023f00000000c0804040300010000007f3b779fb7cf80023f0000004a5294a1214a00100000035a9635ad6b580021f0000000100000000020030000000283460944010010000000c78b1f6b2fc80030f0000007adb77dbf6ff80011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_43 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 43 44 :=
  Cheap.HC.of (fuel := 8) (c := 0x2220000002100421084200030000005ee7b5ef73de00121f0000005ef3b5ef73de00100000021004210842100021f0000003dd156e8e77400100000042262117108b00023f0000004402a20171000010000003bf515fe86ff00023f0000000080000200400010000007f77e7fdf7bf00020f0000005ad6b1ad635a0010000002521425294a500021f0000000010000040080010000007fe7f5ffb7f700020f0000002004000010020010000005ff3f77fe7fd00020f0000001002000000010010000006ff5f7bff7fe00020f0000005e3777be71bb00100000021c08041064400025f0000000400102040810030000007bf7e7dfa77e00122f0000000000000100000020000001531f6a635d40010000000ac60158c02b00034f0000000ef7b5ef72de00100000001004210842100021f00000005e4f5bc963700100000002130243614800024f00000001f0a6e7e7c100100000000075118101e00026f00000000f7b5ef73ce00100000000004210842100021f0000000002142850a00020000000005e3d7a75e00122f00000056e3213f644e00011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_44 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 44 46 :=
  Cheap.HC.of (fuel := 8) (c := 0x20000003040c18306000030000004f1f367cf1f000122f000000140850a142840030000006bc7a75eb57800122f0000006bc3e57975ac00100000014141286825000024f0000000200000801000010000007ddfb7f7f6fc00020f0000004008000020040010000003fd7f6ffd7f800020f000000055460a884140010000007a8b975573e800024f30000003fdff7fff2fc00115f0000003f47b6fdf3fc00011f20000002840a1428508003000000578f56bd72f400122f0000003248110815100010000004da7a6f7e2ee00020f0000000302141504840010000007cedc3eaf37a00020f20000005002401100340010000002fedb7aef7ca00020f30000007feff7ffd7de00116f00000008002040810200300000037efd7bf72fc00122f00000077cf973fd3fe00011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_46 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 46 47 :=
  Cheap.HC.of (fuel := 8) (c := 0x22100000077bff7fff50000115f0000006821f4185380001000000139e03e7a40000020f00000008021084210000300000075bde77bd6c000121f0000001886318c63000030000006639c67394e000121f30000007f9ff7fff77800116f0000002000810204080030000005fbb76fdf3f000122f0000000080000200400010000007f3fe7fdf7b800020f0000004c993064c1900010000003326c59b366800022f0000006187050010000010000001e38f27fe7f800020f0000000400800002000010000007bbf77eff5f800020f0000000100200000800010000007ebfd7fbf77800020f00000067a273d031e8001000000181d842ec61000023f0000004208212400900030000001534029a05480010000002883d441e22000033f000000008000020000003000000080ba7208390001000000373450dd706800030f00000003b4f3da75a8001000000000b0425821000023f00000000021084210800200000001bde77bd6d000121f000000109be56ae39800011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_47 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 47 49 :=
  Cheap.HC.of (fuel := 8) (c := 0x200000008010000040000100000076fef7dff3e000020f000000183264c9932000300000066cd933624c000122f0000001efff7fff5e000115f0000000226540844400010000000cd9a3f7b2a000020f00000002fff7fff7a000115f0000005efff7dfb4a000011f10000007f5ff7fff6f000116f0000002000008050000010000005f7bf77fa7f000020f0000007763977fb310001000000081c208044e000025f0000005a56b1ad63500030000002529425294a000021f0000000d1a3428d1a00010000007265c397265000022f0000000100200000800010000007e7fd7fbf77000020f0000000000000200000030000002849220810300010000005736d5f4e7c000030f000000456ee2b751500030000003a11154886a000023f000000000102040000003000000007ef5fbf7e000122f0000007f5bb3bad7e000011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_49 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 49 51 :=
  Cheap.HC.of (fuel := 8) (c := 0x0000006b5db5eed28000100000010224211250000023f0000006ac5a356a500001000000112a54a9528000022f0000001000004000000010000006bfdf7bff78000020f00000008000020040000100000073fef7dff38000020f0000000100000400800010000007affd7fbf70000020f0000000080000200000010000007b7fe7fdf78000020f00000008010000040000100000073fef7dff38000020f00000040002000100000300000023021180008000100000018fdc67ee70000033f0000007b6cc7def78000011f00000040108421000000300000039ef73def78000121f2000000318c6118c6000010000004c7394e731c000021f00000008010000040000100000075fef7dff3c000020f0000004107b08040c00010000003cf8477bb70000020f0000003def73de778000100000040108421004000021f00000079ffe5db77c000011f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_51 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 51 52 :=
  Cheap.HC.of (fuel := 8) (c := 0x400000000010008000000100000057fef7f7f40000021f00000000008004000000100000067ff77fbf60000021f00000000000000400000100000076fff7ffb70000021f000000000004002000001000000777ff3ffd70000021f000000002002011000001000000779ff5fee70000021f00000000000080040000100000077eff77ff30000021f00000020000240020000100000057f7f5bff50000021f00000020000080100000100000057fbf77fe70000020f00000002000209810000100000075ffb5f6760000020f100000000200000800000300000077dff3ff770000020f00000000c000001000001000000773ff5ffe70000021f00000000010000040000300000077fef7dff30000020f00000004008000020000100000073ff77eff50000020f00000020010000000000100000057fef7f7f70000021f00000000004000000000300000077ffb7fdf70000021f00000004002000000000100000073ffd7fef70000021f00000002001020000000100000075ffe7df770000021f00000004008010010000100000013ff77eff40000020f40000000623a1c4740000215f) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block19_52 : Cheap.HC 36 [23,11,13,5,7,17,19,29,31] 0 [(3,19),(2,35)] 0 52 71 :=
  Cheap.HC.of (fuel := 8) (c := 0x000000254e953a700000100000018b162c5800000022f0000001000004000000010000002ffdf7bff00000020f0000000330506600000010000003ccf8799f00000024f0000002240102000000010000001dbfe6dff00000023f0000001002000000000010000002ffdf7bff00000020f0000000400800000000010000003bff77eff00000020f0000003dfdd6aff00000011f00000048201030040000100000017dee7cff00000020f00000056b5a46b5000001000000094a5294a40000021f0000005ad6b58d600000100000005294252940000021f20000005ffef6d7f40000011f20000000010000040000010000006feff5ffb60000020f0000002240102000000010000004dbfe6dff60000023f000000298814c002000010000004677e33bf40000023f0000006fff74fbf60000011f) (by decide +kernel)

set_option maxHeartbeats 0 in
private theorem seed19 : checkOwnerSeed 36 19 = true := by
  have h := Cheap.node_cover (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block19_0 (Cheap.HC.app block19_3 block19_4)) (Cheap.HC.app (Cheap.HC.app block19_7 block19_8) (Cheap.HC.app block19_9 block19_11))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block19_12 block19_14) (Cheap.HC.app block19_15 block19_17)) (Cheap.HC.app (Cheap.HC.app block19_18 block19_21) (Cheap.HC.app block19_23 block19_25)))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block19_28 (Cheap.HC.app block19_31 block19_32)) (Cheap.HC.app (Cheap.HC.app block19_33 block19_36) (Cheap.HC.app block19_38 block19_40))) (Cheap.HC.app (Cheap.HC.app (Cheap.HC.app block19_42 block19_43) (Cheap.HC.app block19_44 block19_46)) (Cheap.HC.app (Cheap.HC.app block19_47 block19_49) (Cheap.HC.app block19_51 block19_52)))))
    (Cheap.CC.zero (q := 23) (rest := [11,13,5,7,17,19,29,31]) rfl)
  rw [Free.seed_map] at h
  exact Free.cover_seed r36 (by decide) h

end A325480Modular

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1_H1_R1.H3 := by
  intro i hi lo
  interval_cases i
  · exact A325480Modular.seed15
  · exact A325480Modular.seed16
  · exact A325480Modular.seed17
  · exact A325480Modular.seed18
  · exact A325480Modular.seed19
